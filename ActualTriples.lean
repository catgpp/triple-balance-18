import UniformRows
import TripleCosts
/- Link the local algebra to actual rows. A covered subalphabet need not
   be an initial segment; row indices and the names of all labels are kept. -/
namespace Ranking
set_option maxHeartbeats 1800000

def Covers (s : Row) (A : Table) := A.length=18 ∧ ∀ r ∈ A, s ⊆ r
def P (A : Table) (x y : Nat) := A.countP (fun r => r.idxOf x < r.idxOf y)
def Balanced (s : Row) (A : Table) :=
  ∀ x ∈ s, ∀ y ∈ s, x≠y → P A x y = 9

def line (A : Table) (x y z : Nat) := err A x y z + err A y x z + err A y z x
def trio (A : Table) (x y z : Nat) := line A x y z + line A x z y
def diff (A : Table) (x y z : Nat) := (trips A x y z : Int) - 3

theorem tr_pair (A : Table) {x y z : Nat} (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (h : ∀ r ∈ A, x ∈ r ∧ y ∈ r ∧ z ∈ r) :
    trips A x y z + trips A x z y + trips A z x y = P A x y := by
  induction A with
  | nil => rfl
  | cons r A ih =>
    obtain ⟨ha,hb,hc⟩ := h r (by simp)
    have e1 := mt (idx_inj ha hb).mp hxy
    have e2 := mt (idx_inj ha hc).mp hxz
    have e3 := mt (idx_inj hb hc).mp hyz
    have he := ih (fun v hv => h v (by simp [hv]))
    unfold trips P at he ⊢
    simp only [List.countP_cons,Bool.and_eq_true,decide_eq_true_eq]
    clear ha hb hc hxy hxz hyz ih h
    grind only

theorem diff_sq (A : Table) {a b c : Nat} (h : a≠b ∧ a≠c ∧ b≠c) :
    (err A a b c : Int) = (diff A a b c)^2 := by
  unfold err diff
  rw [ite_eq_right (by omega), Int.natCast_pow]
  have aux (n : Nat) : ((n-3+(3-n):Nat):Int) = (n:Int)-3 ∨
      ((n-3+(3-n):Nat):Int) = -((n:Int)-3) := by omega
  rcases aux (trips A a b c) with e|e <;> rw [e] <;> grind

theorem trio_eq {x y z : Nat} (A : Table) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    (trio A x y z : Int) = LocalCost.score
      (diff A x y z) (diff A x z y) (diff A z x y)
      (diff A y x z) (diff A y z x) (diff A z y x) := by
  simp only [trio,line,Int.natCast_add,LocalCost.score]
  rw [diff_sq A (a:=x) (b:=y) (c:=z) (by omega),
      diff_sq A (a:=y) (b:=x) (c:=z) (by omega),
      diff_sq A (a:=y) (b:=z) (c:=x) (by omega),
      diff_sq A (a:=x) (b:=z) (c:=y) (by omega),
      diff_sq A (a:=z) (b:=x) (c:=y) (by omega),
      diff_sq A (a:=z) (b:=y) (c:=x) (by omega)]
  omega

theorem data_from_rows {s : Row} {A : Table} (h : Covers s A)
    {x y z : Nat} (hx : x∈s) (hy : y∈s) (hz : z∈s)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (h1 : P A x z = 9) (h2 : P A y z = 9) :
    LocalCost.data (diff A x y z) (diff A x z y) (diff A z x y)
      (diff A y x z) (diff A y z x) (diff A z y x) ((P A x y : Int)-9)
      (diff A x z y + diff A z x y) (diff A x y z + diff A y x z) := by
  have a := six A hxy hxz hyz (fun r hr => ⟨h.2 r hr hx,h.2 r hr hy,h.2 r hr hz⟩)
  have b := tr_pair A hxy hxz hyz (fun r hr => ⟨h.2 r hr hx,h.2 r hr hy,h.2 r hr hz⟩)
  have c := tr_pair A hxz hxy (Ne.symm hyz) (fun r hr => ⟨h.2 r hr hx,h.2 r hr hz,h.2 r hr hy⟩)
  have d := tr_pair A hyz (Ne.symm hxy) (Ne.symm hxz) (fun r hr => ⟨h.2 r hr hy,h.2 r hr hz,h.2 r hr hx⟩)
  rw [h.1] at a
  unfold LocalCost.data diff
  omega

theorem cost_four {s : Row} {A : Table} (h : Covers s A) (b : Balanced s A)
    {x y z : Nat} (hx : x∈s) (hy : y∈s) (hz : z∈s) :
    trio A x y z % 4 = 0 := by
  by_cases hh : x=y ∨ x=z ∨ y=z
  · rcases hh with h|h|h <;> subst_vars <;> simp [trio,line,err]
  have hxy : x≠y := by omega
  have hxz : x≠z := by omega
  have hyz : y≠z := by omega
  have u := data_from_rows h hx hy hz hxy hxz hyz (b _ hx _ hz hxz) (b _ hy _ hz hyz)
  rw [b _ hx _ hy hxy] at u
  have w := LocalCost.balanced u
  have v := trio_eq A hxy hxz hyz
  omega

theorem sq_pm (t : Int) : -t ≤ t^2 ∧ t ≤ t^2 := by
  by_cases ht : 0 ≤ t
  · have b := Int.sq_nonneg t
    by_cases hh : 0 < t
    · have c := Int.mul_nonneg ht (show 0 ≤ t-1 by omega)
      have e : t*(t-1) = t^2-t := by grind
      omega
    · have he : t=0 := by omega
      subst t; decide
  · have c := Int.mul_nonneg (show 0 ≤ -t by omega) (show 0 ≤ -t-1 by omega)
    have e : -t*(-t-1) = t^2+t := by grind
    omega

theorem skew_min {s : Row} {A : Table} (h : Covers s A)
    {x y z : Nat} (hx : x∈s) (hy : y∈s) (hz : z∈s)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    2*((P A x y : Int)-9) ≤ trio A x y z ∧
    2*(9-(P A x y : Int)) ≤ trio A x y z := by
  have a := six A hxy hxz hyz (fun r hr => ⟨h.2 r hr hx,h.2 r hr hy,h.2 r hr hz⟩)
  have b := tr_pair A hxy hxz hyz (fun r hr => ⟨h.2 r hr hx,h.2 r hr hy,h.2 r hr hz⟩)
  rw [h.1] at a
  have e := trio_eq A hxy hxz hyz
  have h1 := sq_pm (diff A x y z)
  have h2 := sq_pm (diff A x z y)
  have h3 := sq_pm (diff A z x y)
  have h4 := sq_pm (diff A y x z)
  have h5 := sq_pm (diff A y z x)
  have h6 := sq_pm (diff A z y x)
  unfold LocalCost.score at e
  unfold diff at h1 h2 h3 h4 h5 h6 e
  omega

#print axioms data_from_rows
#print axioms cost_four
#print axioms skew_min
end Ranking

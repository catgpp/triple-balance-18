import DeleteCosts
namespace Ranking
set_option maxHeartbeats 1500000

theorem cut_comm (s : Row) (x y : Nat) : cut x (cut y s) = cut y (cut x s) := by
  simp only [cut,List.filter_filter]
  congr 1
  exact funext fun _ => Bool.and_comm _ _

theorem star_full {s : Row} (A : Table) (hs : s.Nodup) {x : Nat} (hx : x∈s) :
    score s A = score (cut x s) A + star s A x := by
  have z : ns (cut x s) (trio A x x) = 0 := by
    rw [ns_congr (g:=fun _ => 0) (fun i _ => by simp [trio,line,err]),ns_const,Nat.mul_zero]
  rw [split_star hs A x hx,z,Nat.add_zero]
  exact split_score hs A hx

theorem ns_saturated {s : Row} (hs : s.Nodup) {f : Nat → Nat} {k : Nat}
    (hl : ∀ i∈s, k ≤ f i) (ht : ns s f = s.length*k) {i : Nat} (hi : i∈s) :
    f i = k := by
  have u : ns (cut i s) (fun _ => k) ≤ ns (cut i s) f :=
    ns_le (fun _ hj => hl _ (cut_sub i s hj))
  have he := hl _ hi
  rw [ns_extract hs hi] at ht
  have e := ns_extract hs hi (fun _ => k)
  rw [ns_const] at e
  omega

abbrev Heavy (s : Row) (A : Table) (x : Nat) := score (cut x s) A = 12

/-- Combinatorial alternative to the matching reduction.
    If removing a heavy label always leaves cost 8 after the next deletion,
    all errors are internal to the heavy labels or internal to their complement. -/
def Saturated (s : Row) (A : Table) : Prop :=
  ∀ x∈s, Heavy s A x → ∀ y∈cut x s, score (cut y (cut x s)) A = 8

theorem pair_share {s : Row} (hs : s.Nodup) (A : Table) {x y : Nat}
    (hx : x∈s) (hy : y∈s) (hne : x≠y) :
    score s A + score (cut y (cut x s)) A =
    score (cut x s) A + score (cut y s) A + ns (cut y (cut x s)) (trio A x y) := by
  have e := split_score hs A hx
  have hh := split_star (cut_nd hs x) A x (y:=y) (cut_mem.mpr ⟨hy,Ne.symm hne⟩)
  have ht := split_score (cut_nd hs y) A (x:=x) (cut_mem.mpr ⟨hx,hne⟩)
  rw [cut_comm s x y] at ht
  omega

theorem separated {s : Row} {A : Table} (hs : s.Nodup)
    (he : score s A = 20) (sat : Saturated s A)
    (hb : ∀ y∈s, Heavy s A y ∨ score (cut y s) A = 16)
    {x y z : Nat} (hx : x∈s) (hy : y∈s) (hz : z∈s)
    (hh : Heavy s A x) (hl : ¬ Heavy s A y) : trio A x y z = 0 := by
  have ne : x ≠ y := by intro e; subst y; exact hl hh
  by_cases hz' : z=x ∨ z=y
  · rcases hz' with ex|ex <;> subst z <;> simp [trio,line,err]
  have hs1 := cut_nd hs x
  have h2 := cut_nd hs1 y
  have hy1 : y∈cut x s := cut_mem.mpr ⟨hy, Ne.symm ne⟩
  have e := pair_share hs A hx hy ne
  have h16 := (hb _ hy).resolve_left hl
  have se := sat _ hx hh _ hy1
  have hz1 : z ∈ cut y (cut x s) := cut_mem.mpr ⟨cut_mem.mpr ⟨hz,by omega⟩,by omega⟩
  rw [ns_extract h2 hz1] at e
  unfold Heavy at hh
  omega

abbrev Matrix3 := Nat → Nat → Nat → Nat
def triSum (s : Row) (f : Matrix3) := ns s fun x => ns s fun y => ns s fun z => f x y z
theorem three_perms (s : Row) (f : Matrix3) :
    triSum s (fun x y z => f x y z + f y x z + f y z x) = 3 * triSum s f := by
  have h1 : triSum s (fun x y z => f y x z) = triSum s f := by
    unfold triSum
    rw [ns_sym]
  have h2 : triSum s (fun x y z => f y z x) = triSum s f := by
    unfold triSum
    rw [ns_sym]
    apply ns_congr
    intro i _
    rw [ns_sym]
  have h3 : triSum s (fun x y z => f x y z + f y x z + f y z x) =
      triSum s f + triSum s (fun x y z => f y x z) + triSum s (fun x y z => f y z x) := by
    simp only [triSum, ns_add]
  rw [h3,h1,h2]
  omega

def marked (s : Row) (A : Table) (x y z : Nat) := if Heavy s A x then err A x y z else 0
def loadH (s : Row) (A : Table) (x : Nat) := if Heavy s A x then star s A x else 0

theorem same_mark {s : Row} {A : Table} (hs : s.Nodup)
    (he : score s A = 20) (sat : Saturated s A)
    (hb : ∀ y∈s, Heavy s A y ∨ score (cut y s) A = 16)
    {x y z : Nat} (hx : x∈s) (hy : y∈s) (hz : z∈s)
    (v : Nat) (hv : v ≤ trio A x y z) :
    (if Heavy s A x then v else 0) = (if Heavy s A y then v else 0) := by
  split <;> rename_i h1 <;> split <;> rename_i h2 <;> try rfl
  · have hn := separated hs he sat hb hx hy hz h1 h2
    omega
  · have hn := separated hs he sat hb hy hx hz h2 h1
    unfold trio line at hn hv
    omega

theorem marked_sum {s : Row} {A : Table} (hs : s.Nodup)
    (he : score s A = 20) (sat : Saturated s A)
    (hb : ∀ y∈s, Heavy s A y ∨ score (cut y s) A = 16) :
    ns s (loadH s A) = 3 * triSum s (marked s A) := by
  rw [← three_perms]
  apply ns_congr
  intro x hx
  have eq : loadH s A x = ns s (fun y => ns s (fun z =>
      if Heavy s A x then line A x y z else 0)) := by
    unfold loadH star
    split
    · rfl
    · simp only [ns_const,Nat.mul_zero]
  rw [eq]
  apply ns_congr
  intro y hy
  apply ns_congr
  intro z hz
  simp only [marked,line]
  have h1 := same_mark hs he sat hb hx hy hz (err A y x z) (by unfold trio line; omega)
  have h2 := same_mark hs he sat hb hx hy hz (err A y z x) (by unfold trio line; omega)
  rw [← h1,← h2]
  split <;> simp

theorem impossible20 {s : Row} {A : Table} (hs : s.Nodup) (hlen : s.length = 10)
    (he : score s A = 20) (sat : Saturated s A)
    (hb : ∀ y∈s, Heavy s A y ∨ score (cut y s) A = 16) : False := by
  have hr : ns s (fun x => 2*score (cut x s) A + loadH s A x) = ns s (fun _ => 32) := by
    apply ns_congr
    intro x hx
    have st := star_full A hs hx
    have al := hb _ hx
    unfold loadH
    unfold Heavy at *
    split <;> omega
  rw [ns_add,ns_mul,all_delete s A hs,marked_sum hs he sat hb,ns_const,hlen,he] at hr
  omega

#print axioms separated
#print axioms marked_sum
#print axioms impossible20
end Ranking

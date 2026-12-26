import ActualTriples
namespace Ranking
set_option maxHeartbeats 2000000

theorem cut_mem {x y : Nat} {s : Row} : y ∈ cut x s ↔ y ∈ s ∧ y≠x := by
  simp [cut]

theorem cut_sub (x : Nat) (s : Row) : cut x s ⊆ s := by
  intro y hy
  exact (cut_mem.mp hy).1

theorem cut_nd {s : Row} (hs : s.Nodup) (x : Nat) : (cut x s).Nodup := by
  rw [cut, ← hs.erase_eq_filter]
  exact hs.erase x

theorem cut_len {s : Row} {x : Nat} (hs : s.Nodup) (hx : x∈s) :
    (cut x s).length = s.length-1 := by
  rw [cut, ← hs.erase_eq_filter,List.length_erase_of_mem hx]

theorem ns_extract {s : Row} (hs : s.Nodup) {x : Nat} (hx : x∈s) (f : Nat → Nat) :
    ns s f = f x + ns (cut x s) f := by
  rw [cut,← hs.erase_eq_filter]
  exact ((List.perm_cons_erase hx).map f).sum_nat

theorem ns_mod {s : Row} {f : Nat → Nat} (h : ∀ x∈s, f x % 4 = 0) :
    ns s f % 4 = 0 := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun v hv => h v (by simp [hv]))
    change (f x + ns xs f) % 4 = 0
    omega

def star (s : Row) (A : Table) (x : Nat) := ns s fun b => ns s fun c => line A x b c

theorem split_score {s : Row} (hs : s.Nodup) (A : Table) {x : Nat} (hx : x∈s) :
    score s A = score (cut x s) A + star (cut x s) A x := by
  unfold score star line
  simp only [ns_extract hs hx,ns_add,show ∀ j, err A x x j = 0 by intro; simp [err],
    show ∀ j, err A x j x = 0 by intro; simp [err],
    show ∀ j, err A j x x = 0 by intro; simp [err],
    ns_const, Nat.mul_zero,Nat.zero_add]
  exact (show ∀ i j k l : Nat, i+(j+(k+l))=l+(i+j+k) by intros; omega) _ _ _ _

theorem split_star {s : Row} (hs : s.Nodup) (A : Table) (x : Nat) {y : Nat} (hy : y∈s) :
    star s A x = star (cut y s) A x + ns (cut y s) (trio A x y) := by
  unfold star trio
  simp only [ns_extract hs hy, ns_add, show line A x y y = 0 by simp [line,err]]
  exact (show ∀ i j k : Nat, (0+i)+(j+k)=k+(i+j) by intros; omega) _ _ _

theorem star_mod {s t : Row} {A : Table} {x : Nat}
    (h : Covers s A) (b : Balanced s A) (hx : x∈s) (ht : t.Nodup) (sub : t ⊆ s) :
    star t A x % 4 = 0 := by
  induction t with
  | nil => rfl
  | cons y ys ih =>
    have hy : y∈s := sub (by simp)
    have ss : ys ⊆ s := fun i hi => sub (by simp [hi])
    have hi := ih (List.nodup_cons.mp ht).2 ss
    have e : cut y (y::ys) = ys := by
      rw [cut,← ht.erase_eq_filter]
      simp
    rw [split_star ht A x (y:=y) (by simp),e]
    have hq : ns ys (trio A x y) % 4 = 0 :=
      ns_mod (fun z hz => cost_four h b hx hy (ss hz))
    omega

theorem score_mod {s t : Row} {A : Table}
    (h : Covers s A) (b : Balanced s A) (ht : t.Nodup) (sub : t ⊆ s) :
    score t A % 4 = 0 := by
  induction t with
  | nil => rfl
  | cons x xs ih =>
    have hx : x∈s := sub (by simp)
    have ss : xs ⊆ s := fun i hi => sub (by simp [hi])
    have hi := ih (List.nodup_cons.mp ht).2 ss
    have e : cut x (x::xs) = xs := by
      rw [cut,← ht.erase_eq_filter]
      simp
    rw [split_score ht A (x:=x) (by simp),e]
    have hh := star_mod h b hx (List.nodup_cons.mp ht).2 ss
    omega

theorem score_cut_eq (s : Row) (A : Table) (x : Nat) :
    score (cut x s) (remove x A) = score (cut x s) A := by
  unfold score
  apply ns_congr
  intro a ha
  apply ns_congr
  intro b hb
  apply ns_congr
  intro c hc
  exact err_cut A (cut_mem.mp ha).2 (cut_mem.mp hb).2 (cut_mem.mp hc).2

theorem all_delete (s : Row) (A : Table) (hs : s.Nodup) :
    ns s (fun i => score (cut i s) A) = (s.length-3)*score s A := by
  simpa only [score_cut_eq] using delete_total A hs

theorem pair_floor {s : Row} {A : Table} (hs : s.Nodup) (h : Covers s A)
    {x y : Nat} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y)
    (k : Nat) (hk : (P A x y : Int) ≥ 9 + (k:Int) ∨ (P A x y : Int) + (k:Int) ≤ 9) :
    score (cut x s) A + (s.length-2) * (2*k) ≤ score s A := by
  have hm : y ∈ cut x s := cut_mem.mpr ⟨hy,Ne.symm hne⟩
  have hlo : ns (cut y (cut x s)) (fun _ => 2*k) ≤
             ns (cut y (cut x s)) (trio A x y) := by
    apply ns_le
    intro z hz
    obtain ⟨hz,hzy⟩ := cut_mem.mp hz
    obtain ⟨hz,hzx⟩ := cut_mem.mp hz
    have t := skew_min h hx hy hz hne (Ne.symm hzx) (Ne.symm hzy)
    omega
  rw [ns_const, cut_len (cut_nd hs x) hm, cut_len hs hx, Nat.sub_sub, show 1+1=2 by rfl] at hlo
  rw [split_score hs A hx, split_star (cut_nd hs x) A x hm]
  omega

theorem low_balanced {s : Row} {A : Table} (hs : s.Nodup) (h : Covers s A)
    (hl : score s A < (s.length-2)*2) : Balanced s A := by
  intro x hx y hy hn
  apply Classical.byContradiction
  intro hn'
  have w := pair_floor hs h hx hy hn 1 (by omega)
  omega

theorem subcovers {s t : Row} {A : Table} (h : Covers s A) (sub : t ⊆ s) : Covers t A :=
  ⟨h.1,fun r hr _ hi => h.2 r hr (sub hi)⟩

/-- A skew pair excludes every nine-object remainder except costs 0 and 4.
    This reduction does not assume prior nonexistence of a perfect array. -/
theorem skew_ten {s : Row} {A : Table} (hs : s.Nodup) (hlen : s.length=10)
    (h : Covers s A) (hl : score s A < 24)
    {x y : Nat} (hx : x ∈ s) (hy : y ∈ s) (hn : x ≠ y) (hu : P A x y ≠ 9) :
    (P A x y = 8 ∨ P A x y = 10) ∧ Balanced (cut x s) A ∧
      (score (cut x s) A = 0 ∨ score (cut x s) A = 4) := by
  have hp : P A x y = 8 ∨ P A x y = 10 := by
    apply Classical.byContradiction
    intro hne
    have x2 := pair_floor hs h hx hy hn 2 (by omega)
    rw [hlen] at x2
    omega
  have x1 := pair_floor hs h hx hy hn 1 (by omega)
  rw [hlen] at x1
  have hb := subcovers h (cut_sub x s)
  have b := low_balanced (cut_nd hs x) hb (by rw [cut_len hs hx,hlen]; omega)
  have ht := score_mod hb b (cut_nd hs x) (fun _ h => h)
  exact ⟨hp,b,by omega⟩

#print axioms score_mod
#print axioms pair_floor
#print axioms skew_ten
end Ranking

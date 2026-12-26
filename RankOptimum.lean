import TenWitness
/- The same counts (trips, err) as in TenWitness, on any number of objects.
   No restriction on repeated rankings. -/
namespace Ranking

abbrev Row := List Nat
abbrev Table := List Row

def Valid (s : Row) (A : Table) : Prop :=
  A.length = 18 ∧ ∀ r ∈ A, r.Perm s

def ns (s : Row) (f : Nat → Nat) := (s.map f).sum
def score (s : Row) (A : Table) :=
  ns s fun a => ns s fun b => ns s fun c => err A a b c

theorem eq10 (A : Table) : score (List.range 10) A = energy A := rfl

theorem ns_congr {s : Row} {f g : Nat → Nat}
    (h : ∀ x ∈ s, f x = g x) : ns s f = ns s g :=
  congrArg List.sum (List.map_congr_left h)
theorem ns_const (s : Row) (c : Nat) : ns s (fun _ => c) = s.length * c := by
  induction s with
  | nil => simp [ns]
  | cons x xs ih => simpa [ns, Nat.succ_mul, Nat.add_comm] using congrArg (fun u => c+u) ih

theorem ns_add (s : Row) (f g : Nat → Nat) :
    ns s (fun i => f i + g i) = ns s f + ns s g := by
  induction s with
  | nil => rfl
  | cons x xs h =>
    change f x + g x + ns xs _ = f x + ns xs f + (g x + ns xs g)
    rw [h]
    omega

theorem ns_mul (s : Row) (c : Nat) (f : Nat → Nat) :
    ns s (fun i => c * f i) = c * ns s f := by
  induction s with
  | nil => simp [ns]
  | cons x xs h =>
    change c * f x + ns xs _ = c * (f x + ns xs f)
    rw [h, Nat.mul_add]

theorem ns_sym (s t : Row) (f : Nat → Nat → Nat) :
    ns s (fun x => ns t (f x)) = ns t (fun y => ns s (fun x => f x y)) := by
  induction s with
  | nil =>
    change 0 = ns t (fun _ => 0)
    simp [ns_const]
  | cons x xs h =>
    change ns t (f x) + ns xs (fun i => ns t (f i)) =
      ns t (fun j => f x j + ns xs (fun i => f i j))
    rw [h, ns_add]

theorem ns_le {s : Row} {f g : Nat → Nat} (h : ∀ x ∈ s, f x ≤ g x) :
    ns s f ≤ ns s g := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (by intro y hy; exact h y (by simp [hy])))

theorem ns_map (s : Row) (g f : Nat → Nat) :
    ns (s.map g) f = ns s (fun i => f (g i)) := by simp [ns, List.map_map, Function.comp_def]

theorem ns_filter (s : Row) (x : Nat) (f : Nat → Nat) :
    ns (s.filter (· != x)) f = ns s (fun i => if i = x then 0 else f i) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases e : a=x
    · subst a; simpa [ns] using ih
    · simpa [ns, e] using congrArg (fun u => f a+u) ih

theorem ns_hit {s : Row} (h : s.Nodup) {a : Nat} (ha : a ∈ s) (v : Nat) :
    ns s (fun x => if x = a then v else 0) = v := by
  have hp := List.perm_cons_erase ha
  unfold ns
  rw [(hp.map _).sum_nat, List.map_cons, List.sum_cons, ite_eq_left rfl]
  have z : ns (s.erase a) (fun x => if x = a then v else 0) = ns (s.erase a) (fun _ => 0) :=
    ns_congr fun x hx => ite_eq_right (h.mem_erase_iff.mp hx).1
  rw [show ((s.erase a).map fun x => if x = a then v else 0).sum = 0 by
    change ns _ _ = 0
    rw [z,ns_const,Nat.mul_zero]]
  omega

/-- Well-ordering, so no finite enumeration is needed to define a minimum. -/
theorem least (P : Nat → Prop) (m : Nat) (hm : P m) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : ∃ j, P j ∧ j < m
    · obtain ⟨j, hj, hlt⟩ := h
      exact ih j hlt hj
    · exact ⟨m, hm, fun j hj => by
        apply Nat.ge_of_not_lt
        exact fun hlt => h ⟨j,hj,hlt⟩⟩

def attainableAt (n e : Nat) : Prop :=
  ∃ A, Valid (List.range n) A ∧ score (List.range n) A = e

theorem hasOptimum (n : Nat) :
    ∃ e, attainableAt n e ∧ ∀ t, attainableAt n t → e ≤ t := by
  let A := List.replicate 18 (List.range n)
  have h : Valid (List.range n) A := by
    constructor
    · simp [A]
    intro r hr
    have e := (List.mem_replicate.mp hr).2
    exact e.symm ▸ List.Perm.refl _
  exact least (attainableAt n) (score (List.range n) A) ⟨A,h,rfl⟩

noncomputable def opt (n : Nat) : Nat := Classical.choose (hasOptimum n)
theorem achieved (n : Nat) : attainableAt n (opt n) := (Classical.choose_spec (hasOptimum n)).1
theorem lower {n : Nat} {A : Table} (h : Valid (List.range n) A) :
    opt n ≤ score (List.range n) A := (Classical.choose_spec (hasOptimum n)).2 _ ⟨A,h,rfl⟩
theorem upper10 : opt 10 ≤ 24 := by
  obtain ⟨A,hv,he⟩ := attainable
  have hb := lower (n:=10) (A:=A) hv
  rwa [eq10, he] at hb

/-- Rename an arbitrary list of labels to the canonical list 0..n-1. -/
theorem canon {s : Row} (hs : s.Nodup) : s.map s.idxOf = List.range s.length := by
  apply List.ext_getElem (by simp)
  intro i h _
  simp only [List.length_map] at h
  simp [hs.idxOf_getElem i h]

theorem idx_inj {s : Row} {a b : Nat} (ha : a ∈ s) (hb : b ∈ s) :
    s.idxOf a = s.idxOf b ↔ a = b := by
  constructor
  · intro he
    have hx := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
    have hy := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
    have aux {i j : Nat} (hi : i < s.length) (hj : j < s.length) (h : i = j) : s[i] = s[j] := by subst j; rfl
    exact hx.symm.trans ((aux (List.idxOf_lt_length_of_mem ha) (List.idxOf_lt_length_of_mem hb) he).trans hy)
  · intro e; rw [e]

def ren (s : Row) (A : Table) := A.map (List.map s.idxOf)

theorem idx_ren {s r : Row} {a : Nat} (hs : s.Nodup) (hr : r.Perm s) (ha : a ∈ s) :
    (r.map s.idxOf).idxOf (s.idxOf a) = r.idxOf a := by
  have h := ((hr.map s.idxOf).trans (List.Perm.of_eq (canon hs))).symm.nodup List.nodup_range
  have hx := List.idxOf_lt_length_of_mem (hr.symm.subset ha)
  have hm : r.idxOf a < (r.map s.idxOf).length := by simpa using hx
  have e := h.idxOf_getElem _ hm
  simpa only [List.getElem_map, List.getElem_idxOf hx] using e

theorem err_ren {s : Row} {A : Table} (hs : s.Nodup) (h : Valid s A)
    (a b c : Nat) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    err (ren s A) (s.idxOf a) (s.idxOf b) (s.idxOf c) = err A a b c := by
  have ht : trips (ren s A) (s.idxOf a) (s.idxOf b) (s.idxOf c) = trips A a b c := by
    unfold trips ren
    rw [List.countP_map]
    apply List.countP_congr
    intro r hr
    simp only [Function.comp_apply, idx_ren hs (h.2 r hr) ha,
      idx_ren hs (h.2 r hr) hb, idx_ren hs (h.2 r hr) hc]
  simp only [err, ht, idx_inj ha hb, idx_inj ha hc, idx_inj hb hc]

theorem min_any_labels {s : Row} {A : Table} (hs : s.Nodup) (h : Valid s A) :
    opt s.length ≤ score s A := by
  have ok : Valid (List.range s.length) (ren s A) := by
    constructor
    · simp [ren,h.1]
    intro r hr
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    exact ((h.2 v hv).map s.idxOf).trans (List.Perm.of_eq (canon hs))
  have e : score (List.range s.length) (ren s A) = score s A := by
    unfold score
    rw [← canon hs, ns_map]
    refine ns_congr fun a ha => ?_
    rw [ns_map]
    refine ns_congr fun b hb => ?_
    rw [ns_map]
    exact ns_congr fun c hc => err_ren hs h a b c ha hb hc
  exact Nat.le_trans (lower ok) (Nat.le_of_eq e)

def cut (x : Nat) (s : Row) : Row := s.filter (· != x)
def remove (x : Nat) (A : Table) : Table := A.map (cut x)

theorem before_cut (r : Row) {a b x : Nat} (ha : a ≠ x) (hb : b ≠ x) :
    (cut x r).idxOf a < (cut x r).idxOf b ↔ r.idxOf a < r.idxOf b := by
  induction r with
  | nil => rfl
  | cons y ys ih =>
    by_cases hy : y = x
    · subst y
      simp [cut] at ih
      simpa [cut, List.idxOf_cons, Ne.symm ha, Ne.symm hb] using ih
    · have e : cut x (y :: ys) = y :: cut x ys := by simp [cut,hy]
      rw [e]
      simp only [List.idxOf_cons, beq_iff_eq]
      split <;> split <;> omega

theorem err_cut (A : Table) {a b c x : Nat} (ha : a ≠ x) (hb : b ≠ x) (hc : c ≠ x) :
    err (remove x A) a b c = err A a b c := by
  have ht : trips (remove x A) a b c = trips A a b c := by
    unfold trips remove
    rw [List.countP_map]
    apply List.countP_congr
    intro r _
    simp only [Function.comp_apply, Bool.and_eq_true,decide_eq_true_eq,
               before_cut r ha hb, before_cut r hb hc]
  simp only [err, ht]

theorem remove_ok {A : Table} {s : Row} (h : Valid s A) (x : Nat) :
    Valid (cut x s) (remove x A) := by
  constructor
  · simp [remove,h.1]
  intro r hr
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
  exact (h.2 v hv).filter _

theorem delete_min {A : Table} {s : Row} (hs : s.Nodup) (h : Valid s A)
    {x : Nat} (hx : x ∈ s) :
    opt (s.length-1) ≤ score (cut x s) (remove x A) := by
  have he : cut x s = s.erase x := (hs.erase_eq_filter x).symm
  have hc : (cut x s).Nodup := he.symm ▸ hs.erase x
  have hh : (cut x s).length = s.length-1 := by rw [he,List.length_erase_of_mem hx]
  rw [← hh]
  exact min_any_labels hc (remove_ok h x)

def keep (x a b c t : Nat) := if x=a ∨ x=b ∨ x=c then 0 else t

theorem cut_score (A : Table) (s : Row) (x : Nat) :
    score (cut x s) (remove x A) =
      ns s (fun a => ns s (fun b => ns s (fun c => keep x a b c (err A a b c)))) := by
  unfold score cut
  rw [ns_filter]
  refine ns_congr fun a _ => ?_
  by_cases ha : a = x
  · subst a; simp [keep,ns_const]
  rw [ite_eq_right ha, ns_filter]
  refine ns_congr fun b _ => ?_
  by_cases hb : b = x
  · subst b; simp [keep,ns_const]
  rw [ite_eq_right hb, ns_filter]
  refine ns_congr fun c _ => ?_
  by_cases hc : c = x
  · subst c; simp [keep]
  simp [keep,err_cut A ha hb hc, Ne.symm ha,Ne.symm hb,Ne.symm hc,hc]

theorem keep_sum (A : Table) {s : Row} (hs : s.Nodup)
    {a b c : Nat} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    ns s (fun x => keep x a b c (err A a b c)) = (s.length-3)*err A a b c := by
  by_cases h : a=b ∨ a=c ∨ b=c
  · have ez : err A a b c = 0 := by simp [err,h]
    simp [ez,keep,ns_const]
  let v := err A a b c
  have eq : ns s (fun x => keep x a b c v + (if x=a then v else 0)
               + (if x=b then v else 0) + (if x=c then v else 0)) = ns s (fun _ => v) := by
    apply ns_congr
    intro x _
    unfold keep
    split <;> split <;> split <;> split <;> omega
  rw [ns_add,ns_add,ns_add,ns_hit hs ha,ns_hit hs hb,ns_hit hs hc,ns_const] at eq
  change ns s (fun x => keep x a b c v) = (s.length-3)*v
  rw [Nat.sub_mul]
  omega

theorem delete_total (A : Table) {s : Row} (hs : s.Nodup) :
    ns s (fun x => score (cut x s) (remove x A)) = (s.length-3)*score s A := by
  simp only [cut_score]
  unfold score
  rw [ns_sym, ← ns_mul]
  refine ns_congr fun a ha => ?_
  rw [ns_sym, ← ns_mul]
  refine ns_congr fun b hb => ?_
  rw [ns_sym, ← ns_mul]
  exact ns_congr fun c hc => keep_sum A hs ha hb hc

theorem deletion (n : Nat) : (n+1)*opt n ≤ (n-2)*opt (n+1) := by
  obtain ⟨A,hA,hopt⟩ := achieved (n+1)
  have hl : ns (List.range (n+1)) (fun _ => opt n) ≤
      ns (List.range (n+1)) (fun i => score (cut i (List.range (n+1))) (remove i A)) := by
    apply ns_le
    intro i hi
    simpa using delete_min List.nodup_range hA hi
  rw [ns_const, delete_total A List.nodup_range,hopt,List.length_range] at hl
  simpa using hl

def denom (n : Nat) := n*(n-1)*(n-2)
noncomputable def d (n : Nat) : Rat := ((6*opt n : Nat) : Rat) / (denom n : Rat)

theorem dpos {n : Nat} (h : 3 ≤ n) : 0 < (denom n : Rat) := by
  apply Rat.natCast_pos.mpr
  unfold denom
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)

theorem d_eq {n : Nat} (h : 3 ≤ n) :
    d n * (denom n : Rat) = ((6*opt n : Nat) : Rat) :=
  Rat.div_mul_cancel (by have := dpos h; grind)

theorem nonnegative {n : Nat} (h : 3 ≤ n) : 0 ≤ d n := by
  apply Rat.le_of_mul_le_mul_right _ (dpos h)
  rw [d_eq h, Rat.zero_mul]
  exact Rat.natCast_nonneg

theorem adjacent {n : Nat} (h : 3 ≤ n) : d n ≤ d (n+1) := by
  have hb := Nat.mul_le_mul_left (6*n*(n-1)) (deletion n)
  have hh : (6*opt n)*denom (n+1) ≤ (6*opt (n+1))*denom n := by
    unfold denom
    rw [show n+1-1 = n by omega, show n+1-2 = n-1 by omega]
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hb
  have hr := Rat.natCast_le_natCast.mpr hh
  rw [Rat.natCast_mul, Rat.natCast_mul (6*opt (n+1)), ← d_eq h, ← d_eq (n:=n+1) (by omega)] at hr
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos (dpos h) (dpos (n:=n+1) (by omega)))
  rw [Rat.mul_assoc, Rat.mul_assoc (d (n+1)), Rat.mul_comm (denom (n+1):Rat)] at hr
  exact hr

theorem monotone {n m : Nat} (h : 3 ≤ n) (k : n ≤ m) : d n ≤ d m := by
  induction k with
  | refl => exact Rat.le_refl
  | step he ih => exact Rat.le_trans ih (adjacent (Nat.le_trans h he))

#print axioms upper10
#print axioms achieved
#print axioms delete_total
#print axioms deletion
#print axioms monotone
end Ranking

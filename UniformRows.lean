import RankOptimum
/- Uniformity by relabelling. The list of all permutations is used only
   symbolically; the proofs do not enumerate n! rows on the machine. -/
namespace Ranking

def words (s : Row) : Nat → List Row
  | 0 => [[]]
  | k+1 => s.flatMap (fun x => (words s k).map (fun r => x :: r))

theorem mem_words (s r : Row) (h : r ⊆ s) : r ∈ words s r.length := by
  induction r with
  | nil => simp [words]
  | cons x r ih =>
    change x :: r ∈ words s (r.length+1)
    rw [words,List.mem_flatMap]
    refine ⟨x,h (by simp),List.mem_map.mpr ⟨r,ih ?_,rfl⟩⟩
    intro a ha
    exact h (by simp [ha])

def uniq : List Row → List Row
  | [] => []
  | x :: xs => if x ∈ uniq xs then uniq xs else x :: uniq xs
theorem uniq_mem (l : List Row) (r : Row) : r ∈ uniq l ↔ r ∈ l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [uniq]
    split
    · rename_i h
      rw [List.mem_cons]
      exact ⟨fun hr => Or.inr (ih.mp hr),fun hr => hr.elim (fun he => he.symm ▸ h) ih.mpr⟩
    · simp [ih]
theorem uniq_nodup (l : List Row) : (uniq l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [uniq]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

def pool (s : Row) := uniq ((words s s.length).filter fun r => r.Perm s)
theorem mem_pool (s r : Row) : r ∈ pool s ↔ r.Perm s := by
  rw [pool,uniq_mem,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => h.2,fun h => ⟨h.length_eq ▸ mem_words s r h.subset,h⟩⟩

theorem pool_pos (s : Row) : 0 < (pool s).length :=
  List.length_pos_of_mem ((mem_pool s s).mpr (List.Perm.refl s))

def exch (a b x : Nat) := if x=a then b else if x=b then a else x
theorem invol (a b x : Nat) : exch a b (exch a b x) = x := by
  unfold exch
  split <;> simp_all <;> split <;> simp_all

theorem invRow (a b : Nat) (r : Row) : (r.map (exch a b)).map (exch a b) = r := by
  simp [List.map_map, Function.comp_def, invol]

theorem exch_inj (a b x y : Nat) : exch a b x = exch a b y ↔ x = y := by
  exact ⟨fun h => by simpa [invol] using congrArg (exch a b) h,fun e => e ▸ rfl⟩

theorem exch_labels {s : Row} (hs : s.Nodup) {a b : Nat} (ha : a ∈ s) (hb : b ∈ s) :
    (s.map (exch a b)).Perm s := by
  have f : ∀ x ∈ s, exch a b x ∈ s := by
    intro x hx
    unfold exch
    split <;> first | assumption | split <;> assumption
  have nd : (s.map (exch a b)).Nodup :=
    List.Pairwise.map _ (fun x y h he => h ((exch_inj a b x y).mp he)) hs
  apply (List.perm_ext_iff_of_nodup nd hs).mpr
  intro x
  rw [List.mem_map]
  exact ⟨fun ⟨y,hy,e⟩ => e ▸ f y hy,fun hx => ⟨_,f x hx,invol a b x⟩⟩

theorem pool_exch {s : Row} (hs : s.Nodup) {a b : Nat} (ha : a ∈ s) (hb : b ∈ s) :
    ((pool s).map (List.map (exch a b))).Perm (pool s) := by
  have hl := exch_labels hs ha hb
  have f : ∀ r ∈ pool s, r.map (exch a b) ∈ pool s := by
    intro r hr
    rw [mem_pool] at hr ⊢
    exact (hr.map _).trans hl
  have hn : (pool s).Nodup := uniq_nodup _
  have hm : ((pool s).map (List.map (exch a b))).Nodup :=
    List.Pairwise.map _ (fun x y h he => h (by simpa only [invRow] using congrArg (List.map (exch a b)) he)) hn
  apply (List.perm_ext_iff_of_nodup hm hn).mpr
  intro r
  rw [List.mem_map]
  exact ⟨fun ⟨y,hy,e⟩ => e ▸ f y hy,fun hr => ⟨_, f r hr,invRow a b r⟩⟩

theorem exch_idx (r : Row) (a b x : Nat) :
    (r.map (exch a b)).idxOf (exch a b x) = r.idxOf x := by
  induction r with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons,List.idxOf_cons,beq_iff_eq,exch_inj,ih]

theorem trips_symm {s : Row} (hs : s.Nodup) {i j : Nat} (hi : i ∈ s) (hj : j ∈ s)
    (a b c : Nat) :
    trips (pool s) (exch i j a) (exch i j b) (exch i j c) = trips (pool s) a b c := by
  unfold trips
  rw [← (pool_exch hs hi hj).countP_eq, List.countP_map]
  simp only [Function.comp_def,exch_idx]

theorem six (A : Table) {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ r ∈ A, a ∈ r ∧ b ∈ r ∧ c ∈ r) :
    trips A a b c + trips A b a c + trips A a c b + trips A c b a +
      trips A b c a + trips A c a b = A.length := by
  induction A with
  | nil => rfl
  | cons r A ih =>
    obtain ⟨ha,hb,hc⟩ := h r (by simp)
    have e1 := mt (idx_inj ha hb).mp hab
    have e2 := mt (idx_inj ha hc).mp hac
    have e3 := mt (idx_inj hb hc).mp hbc
    have he := ih (fun y hy => h y (by simp [hy]))
    unfold trips at he ⊢
    simp only [List.countP_cons,List.length_cons,Bool.and_eq_true,decide_eq_true_eq]
    clear h ih hab hac hbc ha hb hc
    grind only

theorem uniform {s : Row} (hs : s.Nodup) {a b c : Nat}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    6 * trips (pool s) a b c = (pool s).length := by
  have h := six (pool s) hab hac hbc (fun r hr => by
    have sub := ((mem_pool s r).mp hr).symm.subset
    exact ⟨sub ha,sub hb,sub hc⟩)
  have ab := trips_symm hs ha hb a b c
  have bc := trips_symm hs hb hc a b c
  have ac := trips_symm hs ha hc a b c
  have cyc := trips_symm hs ha hb a c b
  have cy2 := trips_symm hs hb hc b a c
  simp [exch,hac,hab,hbc,Ne.symm hac,Ne.symm hab,Ne.symm hbc] at ab bc ac cyc cy2
  omega

#print axioms uniform
end Ranking

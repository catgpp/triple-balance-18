import Separated
namespace Ranking
set_option maxHeartbeats 1600000

def SmallNine (s : Row) (A : Table) : Prop := ∃ x∈s, score (cut x s) A ≤ 8

def SmallEight (s : Row) (A : Table) : Prop :=
  ∃ x∈s, Heavy s A x ∧ ∃ y∈cut x s, score (cut y (cut x s)) A = 4

/-- The counting argument uses neither a catalogue nor a nonexistence theorem. -/
theorem ten_reduction {s : Row} {A : Table} (hs : s.Nodup) (hlen : s.length=10)
    (h : Covers s A) (hl : score s A < 24) : SmallNine s A ∨ SmallEight s A := by
  by_cases u : SmallNine s A
  · exact Or.inl u
  right
  apply Classical.byContradiction
  intro v
  have b : Balanced s A := by
    intro x hx y hy hn
    apply Classical.byContradiction
    intro hu
    have hh := (skew_ten hs hlen h hl hx hy hn hu).2.2
    exact u ⟨x,hx,by omega⟩
  have cm (x : Nat) : score (cut x s) A % 4 = 0 := score_mod h b (cut_nd hs x) (cut_sub x s)
  have lo (x : Nat) (hx : x∈s) : 12 ≤ score (cut x s) A := by
    have m := cm x
    have k : ¬score (cut x s) A ≤ 8 := fun k => u ⟨x,hx,k⟩
    omega
  have sums := all_delete s A hs
  rw [hlen] at sums
  have he : score s A = 20 := by
    have k : ns s (fun _ => 12) ≤ ns s (fun i => score (cut i s) A) := ns_le lo
    rw [ns_const,hlen,sums] at k
    have d := score_mod h b hs (fun _ hj => hj)
    omega
  have hasH : ∃ x∈s, Heavy s A x := by
    apply Classical.byContradiction
    intro nh
    have k : ns s (fun _ => 16) ≤ ns s (fun i => score (cut i s) A) := by
      apply ns_le
      intro x hx
      have m := cm x
      have t := lo x hx
      have k : score (cut x s) A ≠ 12 := fun hz => nh ⟨x,hx,hz⟩
      omega
    rw [ns_const,hlen,sums,he] at k
    omega
  have sat : Saturated s A := by
    intro x hx hh y hy
    have l9 : (cut x s).length = 9 := by rw [cut_len hs hx,hlen]
    have nk := cut_nd hs x
    apply ns_saturated (f:=fun i => score (cut i (cut x s)) A) nk _ _ hy
    · intro z hz
      have nt : score (cut z (cut x s)) A ≠ 4 := fun ht => v ⟨x,hx,hh,z,hz,ht⟩
      have md := score_mod h b (cut_nd nk z)
        (fun _ ha => cut_sub x s (cut_sub z (cut x s) ha))
      obtain ⟨hzh,hzx⟩ := cut_mem.mp hz
      have kz := lo _ hzh
      have p := pair_share hs A hx hzh (Ne.symm hzx)
      unfold Heavy at hh
      omega
    · unfold Heavy at hh
      rw [all_delete (cut x s) A nk,l9,hh]
  apply impossible20 hs hlen he sat
  obtain ⟨x,hx,hh⟩ := hasH
  intro y hy
  by_cases eq : x=y
  · exact Or.inl (eq ▸ hh)
  have a := pair_share hs A hx hy eq
  have e := sat x hx hh y (cut_mem.mpr ⟨hy, Ne.symm eq⟩)
  have m := cm y
  have t := lo _ hy
  unfold Heavy at hh ⊢
  omega

/-- The necessary nine-letter classes are expressed on the reduced table itself. -/
def NineKind (s : Row) (A : Table) : Prop :=
  score s A = 0 ∨ score s A = 4 ∨ score s A = 8 ∨
    (score s A = 12 ∧ ∃ y∈s, score (cut y s) (remove y A) = 4)

theorem score_inside {s : Row} (A : Table) (x : Nat) (sub : s ⊆ cut x t) :
    score s (remove x A) = score s A := by
  unfold score
  apply ns_congr
  intro a ha
  apply ns_congr
  intro b hb
  apply ns_congr
  intro c hc
  exact err_cut A (cut_mem.mp (sub ha)).2 (cut_mem.mp (sub hb)).2 (cut_mem.mp (sub hc)).2

theorem nine_kind {s : Row} {A : Table} (hs : s.Nodup) (hlen : s.length=10)
    (h : Valid s A) (hl : score s A < 24) :
    ∃ x∈s, Valid (cut x s) (remove x A) ∧ (cut x s).length=9 ∧
      NineKind (cut x s) (remove x A) := by
  have cov : Covers s A := ⟨h.1,fun r hr _ hi => (h.2 r hr).mem_iff.mpr hi⟩
  have nl (x) (hx : x∈s) : (cut x s).length=9 := by rw [cut_len hs hx, hlen]
  rcases ten_reduction hs hlen cov hl with ⟨x,hx,small⟩|⟨x,hx,hh,y,hy,he⟩
  · refine ⟨x,hx,remove_ok h x,nl _ hx,?_⟩
    have sub := subcovers cov (cut_sub x s)
    have bal := low_balanced (cut_nd hs x) sub (by rw [nl _ hx]; omega)
    have m := score_mod sub bal (cut_nd hs x) (fun _ hi => hi)
    unfold NineKind
    rw [score_cut_eq]
    omega
  · refine ⟨x,hx,remove_ok h x,nl _ hx,Or.inr (Or.inr (Or.inr ⟨?_,y,hy,?_⟩))⟩
    · rw [score_cut_eq]
      exact hh
    · rw [score_cut_eq,score_inside A x (cut_sub y (cut x s))]
      exact he

/-- An uncompressed, finite certificate interface. Slots are labelled 0,...,9.
    A checker for flow classes still has to prove coverage of this predicate. -/
def restore (x : Nat) (B : Table) (slots : List Nat) : Table :=
  List.zipWith (fun r i => r.insertIdx i x) B slots

theorem restore_row {r : Row} {x : Nat} (hr : r.Nodup) (hx : x∈r) :
    (cut x r).insertIdx (r.idxOf x) x = r := by
  rw [cut,← hr.erase_eq_filter]
  induction r with
  | nil => simp at hx
  | cons a t ih =>
    by_cases h : a=x
    · subst a; simp
    · have ht : x∈t := (List.mem_cons.mp hx).resolve_left (Ne.symm h)
      simp [List.idxOf_cons,h,ih (List.nodup_cons.mp hr).2 ht]

theorem restore_table {A : Table} {x : Nat} (h : ∀ r∈A, r.Nodup ∧ x∈r) :
    restore x (remove x A) (A.map (fun r => r.idxOf x)) = A := by
  induction A with
  | nil => rfl
  | cons r A ih =>
    have hr := h r (by simp)
    change (cut x r).insertIdx (r.idxOf x) x :: restore x (remove x A) (A.map (fun v => v.idxOf x)) = _
    rw [restore_row hr.1 hr.2, ih (fun v hv => h _ (by simp [hv]))]

def Exhaustion : Prop :=
  ∀ x∈List.range 10, ∀ B, Valid (cut x (List.range 10)) B →
    NineKind (cut x (List.range 10)) B →
    ∀ slots : List Nat, slots.length=18 → (∀ i∈slots, i<10) →
      24 ≤ score (List.range 10) (restore x B slots)

theorem optimum_if_exhausted (checked : Exhaustion) : opt 10 = 24 := by
  apply Nat.le_antisymm upper10
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨A,hv,he⟩ := achieved 10
  obtain ⟨x,hx,hb,_,hk⟩ := nine_kind List.nodup_range (List.length_range (n:=10)) hv (he ▸ lt)
  have hm := checked x hx _ hb hk (A.map (fun r => r.idxOf x)) (by simp [hv.1])
    (by
      intro i hi
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
      have hh := List.idxOf_lt_length_of_mem ((hv.2 r hr).symm.subset hx)
      rwa [(hv.2 r hr).length_eq,List.length_range] at hh)
  rw [restore_table (fun r hr => ⟨(hv.2 r hr).symm.nodup List.nodup_range,
    (hv.2 r hr).symm.subset hx⟩),he] at hm
  omega

#print axioms ten_reduction
#print axioms nine_kind
#print axioms restore_table
#print axioms optimum_if_exhausted
end Ranking

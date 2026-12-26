set_option maxHeartbeats 20000000
def W : List (List Nat) := [
  [0,6,1,8,4,2,3,7,9,5],
  [0,7,3,4,2,1,8,9,6,5],
  [0,9,4,3,8,1,7,6,2,5],
  [1,3,0,5,9,6,7,2,4,8],
  [1,3,2,4,6,9,7,0,5,8],
  [1,4,5,0,2,7,6,9,3,8],
  [2,5,3,8,1,7,6,0,9,4],
  [2,9,6,3,5,0,1,8,7,4],
  [5,4,1,8,9,6,7,3,0,2],
  [5,4,3,7,9,6,1,8,0,2],
  [6,7,3,8,1,5,9,4,2,0],
  [6,9,2,4,8,1,0,5,7,3],
  [7,6,4,5,2,0,8,1,9,3],
  [7,9,0,5,8,1,2,3,6,4],
  [8,6,0,5,3,2,4,9,7,1],
  [8,7,2,4,3,0,5,6,9,1],
  [8,9,3,4,5,2,0,6,7,1],
  [9,2,7,1,8,5,0,4,6,3]
]
def Rankings (rs : List (List Nat)) : Prop :=
  rs.length = 18 ∧ ∀ r ∈ rs, r.Perm (List.range 10)
instance (rs : List (List Nat)) : Decidable (Rankings rs) := by unfold Rankings; infer_instance

def trips (rs : List (List Nat)) (a b c : Nat) : Nat :=
  rs.countP (fun r => r.idxOf a < r.idxOf b && r.idxOf b < r.idxOf c)

def err (rs : List (List Nat)) (a b c : Nat) : Nat :=
  if a = b ∨ a = c ∨ b = c then 0
  else let t := trips rs a b c
       (t - 3 + (3 - t))^2
def add10 (f : Nat → Nat) : Nat := ((List.range 10).map f).sum
def energy (rs : List (List Nat)) : Nat :=
  add10 fun a => add10 fun b => add10 fun c => err rs a b c
theorem legal : Rankings W := by decide +kernel
theorem exact : energy W = 24 := by decide +kernel
theorem attainable : ∃ rs, Rankings rs ∧ energy rs = 24 :=
  ⟨W, legal, exact⟩
#print axioms attainable

/- Counts centered at 3 in the order XYZ, XZY, ZXY, YXZ, YZX, ZYX.
   Each of the next assumptions is a statement about those six counts.
   This file does not assume that the representative catalogues are complete. -/
namespace LocalCost
def Q (u v : Int) := u^2 + u*v + v^2
def score (a b c d e f : Int) := a^2+b^2+c^2+d^2+e^2+f^2
def data (a b c d e f s u v : Int) : Prop :=
  a+b+c+d+e+f = 0 ∧ a+b+c = s ∧ a+b+d = 0 ∧ a+d+e = 0 ∧ b+c = u ∧ a+d = v

theorem vector {a b c d e f s u v : Int} (h : data a b c d e f s u v) :
    a = s-u ∧ b = -v ∧ c = u+v ∧ d = u+v-s ∧ e = -v ∧ f = -u := by
  unfold data at h
  omega

theorem price {a b c d e f s u v : Int} (h : data a b c d e f s u v) :
    score a b c d e f = 2*s^2 + 4*Q u v - 4*s*u - 2*s*v := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := vector h
  unfold score Q
  grind

theorem balanced {a b c d e f u v : Int} (h : data a b c d e f 0 u v) :
    score a b c d e f = 4*Q u v := by
  rw [price h]
  simp

theorem completed (s u v : Int) :
    2*s^2 + 4*Q u v - 4*s*u - 2*s*v =
    s^2 + (2*u + v - s)^2 + 3*v^2 := by
  unfold Q
  grind

theorem smallSquare (z : Int) (h : z^2 ≤ 3) : -1 ≤ z ∧ z ≤ 1 := by
  have hp : 0 ≤ z^2 + 4*z + 4 := by
    have h1 := Int.sq_nonneg (z+2)
    have e : (z+2)^2 = z^2 + 4*z + 4 := by grind
    omega
  have hm : 0 ≤ z^2 - 4*z + 4 := by
    have h1 := Int.sq_nonneg (z-2)
    have e : (z-2)^2 = z^2 - 4*z + 4 := by grind
    omega
  omega

/-- The two rows in the small-cost table of the ten-object paper. -/
theorem skewPatterns {a b c d e f s u v : Int}
    (h : data a b c d e f s u v) (hs : s=1 ∨ s= -1) (hc : score a b c d e f ≤ 4) :
    (score a b c d e f = 2 ∧ ((u=0 ∧ v=0) ∨ (u=s ∧ v=0))) ∨
    (score a b c d e f = 4 ∧ ((u=0 ∧ v=s) ∨ (u=s ∧ v= -s))) := by
  have hs2 : s^2 = 1 := by rcases hs with rfl|rfl <;> decide
  rw [price h, completed, hs2] at hc ⊢
  have h0 := Int.sq_nonneg (2*u+v-s)
  have h1 := Int.sq_nonneg v
  have ht := smallSquare (2*u+v-s) (by omega)
  have hv := smallSquare v (by omega)
  clear h h0 h1 hc hs2
  have cases : (s=1 ∧ v=0 ∧ (u=0 ∨ u=1)) ∨
               (s= -1 ∧ v=0 ∧ (u=0 ∨ u= -1)) ∨
               (s=1 ∧ u=0 ∧ v=1) ∨ (s=1 ∧ u=1 ∧ v= -1) ∨
               (s= -1 ∧ u=0 ∧ v= -1) ∨ (s= -1 ∧ u= -1 ∧ v=1) := by
    rcases hs with rfl|rfl <;> omega
  rcases cases with ⟨rfl,rfl,rfl|rfl⟩|⟨rfl,rfl,rfl|rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

#print axioms balanced
#print axioms skewPatterns
end LocalCost

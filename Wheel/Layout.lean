module
public import Wheel.Boxes
public import Wheel.Cap
public import Mathlib.Tactic.FinCases

@[expose] public section

open Finset Sum
namespace Wheel
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 2000

abbrev Place (n : ℕ) := Fin n ⊕ Fin n ⊕ Fin 7
abbrev Kind (n : ℕ) := Fin n ⊕ Fin n ⊕ Unit
variable {n : ℕ} [NeZero n]
def X (i : Fin n) : Place n := inl i
def Y (i : Fin n) : Place n := inr (inl i)
def Z (k : Fin 7) : Place n := inr (inr k)

def lastSlot (r : Fin n → Place n) (i : Fin n) (c : Place n) :=
  (∃ j, j ≠ i ∧ c = r j) ∨ c = Z 4 ∨ c = Z 5 ∨ c = Z 6

def cells : Kind n → Fin 5 → Place n → Prop
  | inl i => ![fun c => c = Z 0, fun c => c = Z 1, fun c => c = X i,
               fun c => c = Y i ∨ c = Z 3, lastSlot Y i]
  | inr (inl i) => ![fun c => c = Z 0, fun c => c = Z 2, fun c => c = Y i,
               fun c => c = X (i+1) ∨ c = Z 3, lastSlot X (i+1)]
  | inr (inr _) => ![fun c => c = Z 1, fun c => c = Z 2, fun c => c = Z 4,
               fun c => c = Z 5, fun c => c = Z 6]

lemma unique_slot (j : Kind n) (k l : Fin 5) (c : Place n) :
    cells j k c → cells j l c → k = l := by
  rcases j with i|i|u <;> fin_cases k <;> fin_cases l <;>
    simp [cells, lastSlot, X, Y, Z] <;> grind

lemma distinguish (j j' : Kind n) (h : j ≠ j') :
    ∃ k, ∀ c, cells j k c → ∀ l, ¬cells j' l c := by
  rcases j with i|i|u <;> rcases j' with j|j|v
  refine ⟨2,?_⟩; rotate_left
  refine ⟨1,?_⟩; rotate_left
  refine ⟨0,?_⟩; rotate_left
  refine ⟨1,?_⟩; rotate_left
  refine ⟨2,?_⟩; rotate_left
  refine ⟨0,?_⟩; rotate_left
  refine ⟨1,?_⟩; rotate_left
  refine ⟨0,?_⟩; rotate_left
  · simp at h
  all_goals
    intro c hc l
    fin_cases l <;> simp [cells,lastSlot,X,Y,Z] at * <;> grind

def design (n : ℕ) [NeZero n] : Scheme (Kind n) (Place n) :=
  ⟨cells, unique_slot, distinguish⟩

omit [NeZero n] in
lemma parts (f : Place n → ℝ) :
    (∑ c, f c) = (∑ i, f (X i)) + (∑ i, f (Y i)) +
      f (Z 0) + f (Z 1) + f (Z 2) + f (Z 3) + f (Z 4) + f (Z 5) + f (Z 6) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ,X,Y,Z]
  ring

omit [NeZero n] in
lemma single (f : Place n → ℝ) (x : Place n) :
    mass f (fun c => c = x) = f x := by
  unfold mass
  rw [sum_eq_single x] <;> simp; grind

lemma eitherSlot (f : Place n → ℝ) (x y : Place n) (h : x ≠ y) :
    mass f (fun c => c = x ∨ c = y) = f x + f y := by
  rw [← single f x, ← single f y]
  unfold mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  by_cases e : c = x
  · simp [e,h]
  · simp [e]

lemma lastY (f : Place n → ℝ) (i : Fin n) :
    mass f (lastSlot Y i) = (∑ j, f (Y j)) + (f (Z 4) + f (Z 5) + f (Z 6)) - f (Y i) := by
  unfold mass
  rw [parts]
  have erase : (∑ j, if j ≠ i then f (Y j) else 0) = (∑ j, f (Y j)) - f (Y i) := by
    rw [← sum_filter, ← sum_erase_eq_sub (mem_univ i)]
    congr 1
    ext; simp
  simp [lastSlot,X,Y,Z] at erase ⊢
  linarith

lemma lastX (f : Place n → ℝ) (i : Fin n) :
    mass f (lastSlot X i) = (∑ j, f (X j)) + (f (Z 4) + f (Z 5) + f (Z 6)) - f (X i) := by
  unfold mass
  rw [parts]
  have erase : (∑ j, if j ≠ i then f (X j) else 0) = (∑ j, f (X j)) - f (X i) := by
    rw [← sum_filter, ← sum_erase_eq_sub (mem_univ i)]
    congr 1
    ext; simp
  simp [lastSlot,X,Y,Z] at erase ⊢
  linarith


open Fin.NatCast
def value (f : Place n → ℝ) : ℝ :=
  let a := fun k : ℕ => f (X (k:Fin n))
  let b := fun k : ℕ => f (Y (k:Fin n))
  let D := f (Z 4)+f (Z 5)+f (Z 6)
  f (Z 0)*(f (Z 1)*row n a b (f (Z 3)) (∑ i, f (Y i)) D +
            f (Z 2)*row n b (fun k => a (k+1)) (f (Z 3)) (∑ i, f (X i)) D) +
    f (Z 1)*f (Z 2)*f (Z 4)*f (Z 5)*f (Z 6)

lemma asRange (g : Fin n → ℝ) : (∑ i, g i) = ∑ i ∈ range n, g i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp [Fin.cast_val_eq_self]

lemma succ_cast (i : ℕ) : ((i+1:ℕ) : Fin n) = (i:Fin n)+1 := by
  ext; simp [Fin.val_add,Nat.add_mod]

lemma score_eq (f : Place n → ℝ) : score (design n) f = value f := by
  unfold score value row
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_unique (ι := Unit),asRange,asRange (fun i =>
    ∏ k, mass f ((design n).slot (inr (inl i)) k))]
  simp only [design,cells, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_succ, single, lastY,lastX, succ_cast]
  have eY (i : Fin n) : Y i ≠ (Z 3 : Place n) := by simp [Y,Z]
  have eX (i : Fin n) : X i ≠ (Z 3 : Place n) := by simp [X,Z]
  simp only [eitherSlot _ _ _ (eY _), eitherSlot _ _ _ (eX _)]
  rw [← add_assoc,mul_add]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·) <;> rw [mul_sum,mul_sum] <;>
      apply sum_congr rfl <;> intro i _ <;> ring
  · ring

theorem capacity (f : Place n → ℝ) (h : ∀ c, 0 ≤ f c) :
    score (design n) f ≤ (1/3125 + 1/(n:ℝ))*(∑ c, f c)^5 := by
  rw [score_eq]
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  apply bound hn (a := fun i => f (X (i:Fin n))) (b := fun i => f (Y (i:Fin n)))
    (by simp) (fun _ => h _) (fun _ => h _) (asRange _) (asRange _)
    (h _) (h _) (h _) (h _) (h _) (h _) (h _) rfl rfl
  rw [parts]
  ring

end Wheel

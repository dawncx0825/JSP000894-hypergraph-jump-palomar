module
public import Wheel.Layout

@[expose] public section

open Finset Sum
namespace Wheel
open scoped Classical
set_option maxHeartbeats 600000

lemma colours {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} (m : I → ℕ)
    (sz : (∑ i, m i) = N) : ∃ f : Fin N → I, census f univ = fun i => (m i : ℝ) := by
  let R := Σ i, Fin (m i)
  have card : Fintype.card R = N := by simp [R,Fintype.card_sigma,sz]
  let e : Fin N ≃ R := (Fintype.equivFinOfCardEq card).symm
  refine ⟨fun v => (e v).1, ?_⟩
  funext i
  unfold census
  have h := e.sum_comp (fun z : Σ j, Fin (m j) => if z.1 = i then (1:ℝ) else 0)
  rw [Fintype.sum_sigma] at h
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  rw [h]
  rw [sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

variable {n : ℕ} [NeZero n]

def scale (n k : ℕ) : Place n → ℕ
  | inl _ => 3*k
  | inr (inl _) => 3*k
  | inr (inr i) => ![3*n*k,n*k,2*n*k,3*(n-1)*k,k,k,k] i

lemma order (k : ℕ) : (∑ i, scale n k i) = 15*n*k := by
  simp [Fintype.sum_sum_type,scale, Fin.sum_univ_succ]
  have h := NeZero.pos n
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [hm, Nat.succ_sub_one, Nat.succ_eq_add_one]
  ring

lemma surplus (k : ℕ) : score (design n) (fun i => (scale n k i : ℝ)) =
    (3*(n:ℝ)*k)^5 + 2*n^2*(k:ℝ)^5 := by
  have h := NeZero.pos n
  rw [score_eq]
  simp [value,row,scale,X,Y,Z, Nat.cast_sub h]
  ring

lemma construct (n k : ℕ) [NeZero n] : ∃ H : Finset (Finset (Fin (15*n*k))),
    H.IsUniform 5 ∧ (H.card:ℝ) = (3*(n:ℝ)*k)^5 + 2*n^2*(k:ℝ)^5 ∧
    ∀ S, ((H.hypergraphInduce S).card : ℝ) ≤
      (1/3125+1/(n:ℝ))*(S.card:ℝ)^5 := by
  obtain ⟨f,sz⟩ := colours (scale n k) (order k)
  refine ⟨graph f (design n), uniform f (design n), ?_, ?_⟩
  · have h := evaluate f univ (design n)
    rw [sz,surplus] at h
    simpa [Finset.hypergraphInduce] using h
  · intro S
    rw [evaluate,← total_census f S]
    exact capacity _ (fun i => by unfold census; positivity)
end Wheel

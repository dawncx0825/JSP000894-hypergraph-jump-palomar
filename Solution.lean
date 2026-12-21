module
public import Wheel.Realise

@[expose] public section

open Filter Finset

namespace Erdos1075

theorem erdos_1075 : ¬ Statement := by
  intro h
  obtain ⟨c,hc,hall⟩ := h 5 (by decide)
  norm_num at hc
  have gap : 0 < c - 1/3125 := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(c - 1/3125))
  have np : 0 < (n:ℝ) := (by positivity : 0 < (1:ℝ)/(c-1/3125)).trans hn
  have hn' : 0 < n := by exact_mod_cast np
  let : NeZero n := ⟨hn'.ne'⟩
  have strict : 1/3125 + 1/(n:ℝ) < c := by
    rw [add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ np,mul_comm]
    exact (div_lt_iff₀ gap).mp hn
  obtain ⟨m,hm,good⟩ := hall (1/(3*(n:ℝ))^5) (by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.1 (good.and (hm.eventually (eventually_ge_atTop 1)))
  let k := K+1
  have hNk : K ≤ 15*n*k := by
    exact le_trans (Nat.le_succ K) (Nat.le_mul_of_pos_left k (by positivity))
  obtain ⟨H,hu,he,hi⟩ := Wheel.construct n k
  have dense : (1+1/(3*(n:ℝ))^5)*(((15*n*k:ℕ):ℝ)/(5:ℕ))^5 ≤ H.card := by
    rw [he]
    push_cast
    have e : (1+1/(3*(n:ℝ))^5)*(15*(n:ℝ)*k/5)^5 =
        (3*(n:ℝ)*k)^5 + (k:ℝ)^5 := by field_simp; ring
    rw [e]
    have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
    linarith only [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2*(n:ℝ)^2 by nlinarith)
      (show (0:ℝ) ≤ (k:ℝ)^5 by positivity)]
  obtain ⟨S,hS,large⟩ := (hK _ hNk).1 H hu dense
  have ps : 0 < (S.card:ℝ) := by
    rw [hS]; exact_mod_cast (hK _ hNk).2
  exact (not_lt.mpr (large.trans (hi S))) (mul_lt_mul_of_pos_right strict (by positivity))
end Erdos1075

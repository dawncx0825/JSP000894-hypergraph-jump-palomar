module
public import Challenge
public import Mathlib.Tactic.LinearCombination

@[expose] public section


open Finset
namespace Wheel
set_option maxHeartbeats 500000

/-- Accumulated cost compensates for the potential lost on either half of a link. -/
lemma oscillation {n : ℕ} (P Q R : ℕ → ℝ) (loop : P n = P 0)
    (pos : ∀ i, 0 ≤ R i)
    (steps : ∀ i, P i ≤ Q i ∧ Q i ≤ P (i+1) + R i)
    (i k : ℕ) (hi : i < n) (hk : k < n) :
    Q i ≤ P k + ∑ j ∈ range n, R j := by
  let C := fun j => ∑ l ∈ range j, R l
  have hc : Monotone C := monotone_nat_of_le_succ fun j => by
    simp only [C, sum_range_succ]
    linarith [pos j]
  have hm : Monotone (fun j => P j + C j) := monotone_nat_of_le_succ fun j => by
    simp only [C, sum_range_succ]
    linarith [(steps j).1,(steps j).2]
  have h1 : Q i + C i ≤ P (i+1) + C (i+1) := by
    simp only [C, sum_range_succ]
    linarith [(steps i).2]
  change Q i ≤ P k + C n
  have z : C 0 = 0 := by simp [C]
  rcases le_or_gt (i+1) k with h|h
  · linarith [hm h, hc (Nat.zero_le i), hc hk.le]
  · linarith [hm (show i+1 ≤ n from hi), hm (Nat.zero_le k), hc (show k ≤ i by omega)]

noncomputable def ramp (x : ℝ) : ℝ := if x ≤ 1 then x - x^2 / 2 else 1/2

lemma ramp_le {x : ℝ} (_hx : 0 ≤ x) : ramp x ≤ x ∧ ramp x ≤ 1/2 := by
  unfold ramp
  split
  · constructor <;> nlinarith [sq_nonneg (x-1)]
  · constructor <;> linarith

lemma ramp_high {x : ℝ} (hx : 1/3 ≤ x) : 2/9 ≤ ramp x := by
  unfold ramp
  split
  · nlinarith
  · norm_num

lemma ramp_move {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ramp x ≤ ramp y + x * (1-y)^2 := by
  by_cases h : y ≤ 1
  · rw [show ramp y = y - y^2/2 from ite_eq_left h]
    unfold ramp
    split
    · have hmul : 0 ≤ y * (1-y)^2 * (2-y) := by
        have : 0 ≤ 2-y := by linarith
        positivity
      linarith only [hmul, sq_nonneg (x-2*y+y^2)]
    · nlinarith [mul_nonneg (show 0 ≤ x-1/2 by linarith) (sq_nonneg (1-y))]
  · rw [show ramp y = 1/2 from ite_eq_right h]
    exact (ramp_le hx).2.trans (le_add_of_nonneg_right (by positivity))

def price (x y d s : ℝ) := s*x*(y-d)^2

lemma step {x y α β M s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 < α) (hb : 0 < β) (hm : 0 ≤ M) (hh : M ≤ s*α*β^2) :
    M*ramp (x/α) ≤ M*ramp (y/β) + price x y β s := by
  have hz := ramp_move (div_nonneg hx ha.le) (div_nonneg hy hb.le)
  calc
    _ ≤ M*(ramp (y/β) + (x/α)*(1-y/β)^2) := mul_le_mul_of_nonneg_left hz hm
    _ = M*ramp (y/β) + M*((x/α)*(1-y/β)^2) := by ring
    _ ≤ M*ramp (y/β) + (s*α*β^2)*((x/α)*(1-y/β)^2) := by
      gcongr
    _ = _ := by unfold price; field_simp; ring

lemma modest {x y α β M s t : ℝ} (hx : 0 ≤ x) (hb : 0 < β)
    (ha : α ≤ t/2) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hh : M ≤ s*α*β^2) (hy : y/β < 1/3) :
    8*M*x/9 ≤ t*price x y β s := by
  have hy' := (div_lt_iff₀ hb).mp hy
  have hd : 4*β^2/9 ≤ (y-β)^2 := by nlinarith
  have hm : M ≤ s*(t/2)*β^2 := hh.trans (by gcongr)
  calc
    _ ≤ 8*(s*(t/2)*β^2)*x/9 := by gcongr
    _ = t*(s*x*(4*β^2/9)) := by ring
    _ ≤ _ := by unfold price; gcongr


def fee (a b : ℕ → ℝ) (α β s : ℝ) (i : ℕ) :=
  price (a i) (b i) β s + price (b i) (a (i+1)) α (1-s)

theorem circuit {n : ℕ} (hn : 0 < (n : ℝ)) {a b : ℕ → ℝ}
    (loop : a n = a 0) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {t α β M s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hr : 0 ≤ 1-s)
    (hx : 0 < α) (hy : 0 < β) (hau : α ≤ t/2) (hbu : β ≤ t/2)
    (hm : 0 ≤ M) (h₁ : M ≤ s*α*β^2) (h₂ : M ≤ (1-s)*β*α^2)
    (htop : ∑ i ∈ range n, a i ≤ t)
    (hbot : t/4 ≤ (∑ i ∈ range n, a i) + ∑ i ∈ range n, b i) :
    2*M/9 ≤ (∑ i ∈ range n, fee a b α β s i) + t^3/n := by
  let P := fun i => M*ramp (a i/α)
  let Q := fun i => M*ramp (b i/β) + price (a i) (b i) β s
  let R := fee a b α β s
  have fpos (i) : 0 ≤ price (a i) (b i) β s := by
    unfold price; have := ha i; positivity
  have rpos (i) : 0 ≤ R i := by
    refine add_nonneg (fpos i) ?_
    unfold price; have := hb i; positivity
  have links (i) : P i ≤ Q i ∧ Q i ≤ P (i+1) + R i := by
    refine ⟨step (ha i) (hb i) hx hy hm h₁, ?_⟩
    unfold Q P R fee
    linarith only [step (hb i) (ha (i+1)) hy hx hm h₂]
  have av : (∑ i ∈ range n, a i) ≤ ∑ _i ∈ range n, t/(n:ℝ) := by
    simpa [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne'] using
      htop.trans (show t ≤ (n:ℝ)*(t/n) by rw [mul_div_cancel₀ _ hn.ne'])
  obtain ⟨k,hk,ak⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr (by exact_mod_cast hn.ne')) av
  have base : P k ≤ t^3/n := by
    calc
      _ ≤ M*(a k/α) := mul_le_mul_of_nonneg_left (ramp_le (div_nonneg (ha k) hx.le)).1 hm
      _ ≤ (s*α*β^2)*(a k/α) := by have := ha k; gcongr
      _ = s*β^2*a k := by field_simp
      _ ≤ 1*t^2*(t/n) := by
        have := ha k
        gcongr <;> linarith
      _ = _ := by ring
  by_cases peak : ∃ i ∈ range n, 1/3 ≤ a i/α ∨ 1/3 ≤ b i/β
  · obtain ⟨i,hi,alt⟩ := peak
    have q : 2*M/9 ≤ Q i := by
      rcases alt with h|h
      · apply le_trans _ (links i).1
        unfold P
        linarith only [mul_le_mul_of_nonneg_left (ramp_high h) hm]
      · unfold Q
        linarith only [mul_le_mul_of_nonneg_left (ramp_high h) hm,fpos i]
    change 2*M/9 ≤ (∑ j ∈ range n, R j) + t^3/n
    linarith only [q, base, oscillation P Q R (by simp [P,loop]) rpos links i k
      (mem_range.mp hi) (mem_range.mp hk)]
  · push Not at peak
    have point (i) (hi : i ∈ range n) :
        8*M/9*a i + 8*M/9*b i ≤ t*R i := by
      have hsuc : a (i+1)/α < 1/3 := by
        rcases eq_or_lt_of_le (show i+1 ≤ n from mem_range.mp hi) with he|hl
        · rw [he, loop]
          exact (peak 0 (mem_range.mpr (by omega))).1
        · exact (peak (i+1) (mem_range.mpr hl)).1
      unfold R fee
      linarith only [modest (ha i) hy hau hs ht.le h₁ (peak i hi).2,
        modest (hb i) hx hbu hr ht.le h₂ hsuc]
    have below := sum_le_sum point
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at below
    apply le_trans _ (le_add_of_nonneg_right (show 0 ≤ t^3/n by positivity))
    apply le_of_mul_le_mul_left _ ht
    change t*(2*M/9) ≤ t*∑ j ∈ range n, R j
    linarith only [below, mul_le_mul_of_nonneg_left hbot hm]
end Wheel

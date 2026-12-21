module
public import Wheel.RingCost

@[expose] public section

open Finset
namespace Wheel
set_option maxHeartbeats 800000

def row (n : ℕ) (a b : ℕ → ℝ) (p B D : ℝ) :=
  ∑ i ∈ range n, a i * (b i+p) * (B+D-b i)

lemma balance {n : ℕ} {a : ℕ → ℝ} (b : ℕ → ℝ)
    {A B t D p : ℝ} (ha : A = ∑ i ∈ range n, a i)
    (ht : t = A+B+p+D) (hd : A+D ≤ t) (hd' : D ≤ t)
    (s : ℝ) (hs : 0 ≤ s) :
    s*row n a b p B D + (∑ i ∈ range n, price (a i) (b i) ((B+D-p)/2) s) +
      s*D*|A-t/3|^2/3 ≤ s*t^3/27 := by
  have id : s*row n a b p B D + (∑ i ∈ range n, price (a i) (b i) ((B+D-p)/2) s) =
      A*(s*((t-A)^2/4)) := by
    unfold row
    rw [mul_sum, ← sum_add_distrib, ha, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [ht,ha]
    unfold price
    ring
  rw [id,sq_abs]
  have h := mul_nonneg (mul_nonneg hs (sq_nonneg (A-t/3)))
    (show 0 ≤ 4*t/3-A-4*D/3 by linarith)
  linarith only [h]

lemma rescue {L d m : ℝ} (hl : 0 ≤ L) (hm : 0 ≤ m) (eq : d = L+m) :
    d^3/10 ≤ d*L^2/3 + 2*m^3/9 := by
  rw [eq]
  have p : 0 ≤ (L-3*m/5)^2*(L+6*m/5) := by positivity
  have q : 0 ≤ m*(L-18*m/25)^2 := by positivity
  linarith only [p,q,pow_nonneg hm 3]

lemma combine {D A B s t : ℝ} (hd : 0 ≤ D) :
    s*(1-s)*D*(|A-t/3|+|B-t/3|)^2/3 ≤
      s*D*|A-t/3|^2/3 + (1-s)*D*|B-t/3|^2/3 := by
  linarith only [mul_nonneg hd (sq_nonneg (s*|A-t/3|-(1-s)*|B-t/3|))]

lemma loss {n : ℕ} (hn : 0 < (n:ℝ)) {a b : ℕ → ℝ}
    (loop : a n = a 0) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {A B p D t s : ℝ} (hA : A = ∑ i ∈ range n, a i) (hB : B = ∑ i ∈ range n, b i)
    (hp : 0 ≤ p) (hd : 0 ≤ D) (ht : t = A+B+p+D)
    (hs : 0 ≤ s) (hr : 0 ≤ 1-s) :
    s*(1-s)*D^3/10 ≤ s*(1-s)*D*(|A-t/3|+|B-t/3|)^2/3 +
      (∑ i ∈ range n, fee a b ((A+D-p)/2) ((B+D-p)/2) s i) + t^3/n := by
  have pa : 0 ≤ A := hA.symm ▸ sum_nonneg (fun i _ => ha i)
  have pb : 0 ≤ B := hB.symm ▸ sum_nonneg (fun i _ => hb i)
  let L := |A-t/3|+|B-t/3|
  have hl : 0 ≤ L := by unfold L; positivity
  have lo := neg_le_abs (A-t/3)
  have lo' := neg_le_abs (B-t/3)
  have hsr := mul_nonneg hs hr
  by_cases far : 11*D ≤ 20*L
  · have side : D^3/10 ≤ D*L^2/3 := by
      have k : D^2/10 ≤ L^2/3 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left k hd]
    have pfee (i) : 0 ≤ fee a b ((A+D-p)/2) ((B+D-p)/2) s i := by
      unfold fee price; have := ha i; have := hb i; positivity
    have ht' : 0 ≤ t := by linarith
    linarith only [mul_le_mul_of_nonneg_left side hsr,
      sum_nonneg (s := range n) (fun i _ => pfee i), show 0 ≤ t^3/n by positivity]
  · let m := D-L
    let x := (A+D-p)/2
    let y := (B+D-p)/2
    have hm : 0 < m := by unfold m; linarith
    have mx : m ≤ x := by unfold m x L; linarith [abs_nonneg (B-t/3)]
    have my : m ≤ y := by unfold m y L; linarith [abs_nonneg (A-t/3)]
    have hx := hm.trans_le mx
    have hy := hm.trans_le my
    have ht' : 0 < t := by linarith
    have hu : t/4 ≤ A+B := by unfold L at far; linarith
    have ht1 : s*(1-s)*m^3 ≤ s*x*y^2 := by
      rw [pow_succ, mul_comm (m^2), ← mul_assoc]
      gcongr
      nlinarith
    have ht2 : s*(1-s)*m^3 ≤ (1-s)*y*x^2 := by
      rw [pow_succ, mul_comm (m^2), ← mul_assoc]
      gcongr
      nlinarith
    have h := circuit hn loop ha hb ht' hs hr hx hy
      (by unfold x; linarith) (by unfold y; linarith) (by positivity) ht1 ht2
      (by rw [← hA]; linarith) (by rwa [← hA,← hB])
    have aux := mul_le_mul_of_nonneg_left (rescue hl hm.le (show D = L+m by unfold m; ring)) hsr
    linarith only [h,aux]

theorem cubic {n : ℕ} (hn : 0 < (n:ℝ)) {a b : ℕ → ℝ}
    (loop : a n = a 0) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {A B p D t s : ℝ} (hA : A = ∑ i ∈ range n, a i) (hB : B = ∑ i ∈ range n, b i)
    (hp : 0 ≤ p) (hd : 0 ≤ D) (ht : t = A+B+p+D)
    (hs : 0 ≤ s) (hr : 0 ≤ 1-s) :
    s*row n a b p B D + (1-s)*row n b (fun i => a (i+1)) p A D ≤
      t^3/27 - s*(1-s)*D^3/10 + t^3/n := by
  have pa : 0 ≤ A := hA.symm ▸ sum_nonneg (fun i _ => ha i)
  have pb : 0 ≤ B := hB.symm ▸ sum_nonneg (fun i _ => hb i)
  have left := balance b hA ht (by linarith) (by linarith) s hs
  have right := balance (fun i => a (i+1)) hB (show t = B+A+p+D by linarith)
    (by linarith) (by linarith) (1-s) hr
  have h := loss hn loop ha hb hA hB hp hd ht hs hr
  unfold fee at h
  rw [sum_add_distrib] at h
  linarith only [left,right,h,combine (A:=A) (B:=B) (s:=s) (t:=t) hd]
end Wheel

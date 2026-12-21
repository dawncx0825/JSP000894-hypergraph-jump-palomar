module
public import Wheel.Cubic

@[expose] public section

open Finset
namespace Wheel
set_option maxHeartbeats 650000

lemma triple {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x*y*z ≤ (x+y+z)^3/27 := by
  have k : 0 ≤ (2*z-(x+y))^2 * (4*(x+y)+z) := by positivity
  linarith only [k,mul_nonneg hz (sq_nonneg (x-y))]

lemma ends {q w t : ℝ} (hq : 0 ≤ q) (hw : 0 ≤ w) (ht : 0 ≤ t) :
    w*q*t^3/27 ≤ (w+q+t)^5/3125 ∧
    13*w*q*t^3/1080 + q^2*t^3/108 ≤ (w+q+t)^5/3125 := by
  have four : w*q*t^3/27 ≤ w*(q+t)^4/256 := by
    have c : 0 ≤ w * (3*q-t)^2 * (27*t^2 + 14*q*t + 3*q^2) := by positivity
    linarith only [c]
  have five : q^2*t^3/108 ≤ (q+t)^5/3125 := by
    have c : 0 ≤ (3*q-2*t)^2*(27*t^3 + 216*q*t^2 + 76*q^2*t + 12*q^3) := by positivity
    linarith only [c]
  suffices w*(q+t)^4/256 ≤ (w+(q+t))^5/3125 ∧
      13/40*(w*(q+t)^4/256) + (q+t)^5/3125 ≤ (w+(q+t))^5/3125 by
    constructor <;> linarith only [this.1,this.2,four,five]
  generalize he : q+t = r
  have hr : 0 ≤ r := by linarith
  constructor
  · have c : 0 ≤ (4*w-r)^2*(256*r^3+203*w*r^2+88*w^2*r+16*w^3) := by positivity
    linarith only [c]
  · have c : 0 ≤ w*(w^4 + 5*w^3*r + 10*w^2*r^2 + 10*w*r^3 + r^4) := by positivity
    linarith only [c,show 0 ≤ w*r^4 by positivity]

lemma interpolate {q w t e : ℝ} (hq : 0 ≤ q) (hw : 0 ≤ w) (ht : 0 ≤ t)
    (he : 0 ≤ e) (hu : e ≤ t^3/4) :
    w*q*(t^3/27-e/10) + q^2*e/27 ≤ (w+q+t)^5/3125 := by
  obtain ⟨lo,hi⟩ := ends hq hw ht
  rcases le_total (q^2/27) (w*q/10) with h|h
  · linarith only [lo,mul_le_mul_of_nonneg_left h he]
  · linarith only [hi,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h)]

lemma mix {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ s : ℝ, 0 ≤ s ∧ 0 ≤ 1-s ∧ u = (u+v)*s ∧ v = (u+v)*(1-s) := by
  by_cases h : 0 < u+v
  · have he : u = (u+v)*(u/(u+v)) := (mul_div_cancel₀ _ h.ne').symm
    refine ⟨u/(u+v), by positivity, sub_nonneg.mpr ((div_le_one h).mpr (by linarith)),he,?_⟩
    linarith only [he]
  · exact ⟨0, by norm_num, by norm_num, by linarith, by ring_nf; linarith⟩

/-- Uniform estimate for the polynomial of the three families on a closed wheel. -/
theorem bound {n : ℕ} (hn : 0 < (n:ℝ)) {a b : ℕ → ℝ}
    (loop : a n = a 0) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {A B p u v w x y z D t r : ℝ} (hA : A = ∑ i ∈ range n, a i)
    (hB : B = ∑ i ∈ range n, b i) (hp : 0 ≤ p) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hd : D = x+y+z) (ht : t = A+B+p+D) (hr : r = w+(u+v)+t) :
    w*(u*row n a b p B D + v*row n b (fun i => a (i+1)) p A D) + u*v*x*y*z
      ≤ (1/3125 + 1/(n:ℝ))*r^5 := by
  have pa : 0 ≤ A := hA.symm ▸ sum_nonneg (fun i _ => ha i)
  have pb : 0 ≤ B := hB.symm ▸ sum_nonneg (fun i _ => hb i)
  have pd : 0 ≤ D := by linarith
  have pt : 0 ≤ t := by linarith
  let q := u+v
  have pq : 0 ≤ q := add_nonneg hu hv
  obtain ⟨s,hs,hc,h₁,h₂⟩ := mix hu hv
  let e := s*(1-s)*D^3
  have pe : 0 ≤ e := by unfold e; positivity
  have he : e ≤ t^3/4 := by
    have h : s*(1-s) ≤ 1/4 := by nlinarith [sq_nonneg (s-1/2)]
    unfold e
    rw [show t^3/4 = 1/4*t^3 by ring]
    gcongr
    linarith
  have lim := interpolate pq hw pt pe he
  have ineq := cubic hn loop ha hb hA hB hp pd ht hs hc
  have aux : u*v*x*y*z ≤ q^2*e/27 := by
    have h : u*v = q^2*(s*(1-s)) := by
      calc
        _ = (q*s)*(q*(1-s)) := congrArg₂ (· * ·) h₁ h₂
        _ = _ := by ring
    have h' := mul_le_mul_of_nonneg_left (triple hx hy hz) (mul_nonneg hu hv)
    rw [← hd,h] at h'
    rw [h]
    unfold e
    linarith only [h']
  have localSum (f g : ℝ) (h : s*f+(1-s)*g ≤ t^3/27-e/10+t^3/n) :
      w*(u*f+v*g) ≤ w*q*(t^3/27-e/10+t^3/n) := by
    calc
      _ = w*q*(s*f+(1-s)*g) := by
        change u = q*s at h₁
        change v = q*(1-s) at h₂
        rw [h₁,h₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (mul_nonneg hw pq)
  have rem : w*q*t^3 ≤ r^5 := by
    rw [show r^5 = r*r*r^3 by ring]
    change r = w+q+t at hr
    have : 0 ≤ r := by linarith
    gcongr <;> linarith
  change r = w+q+t at hr
  rw [← hr] at lim
  have loc := localSum _ _ ineq
  rw [div_eq_mul_inv (t^3) (n:ℝ)] at loc
  rw [one_div (n:ℝ)]
  linarith only [loc,aux,lim,mul_le_mul_of_nonneg_right rem (inv_nonneg.mpr hn.le)]
end Wheel

import Rainbow.Budget
import Rainbow.UpperCuts
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Integer sizes for the four-thirds upper bound

The power identity, minimum-cube choice and logarithmic comparison adapt
Rainbow/FanBudget.lean, Rainbow/BookUpper.lean and Rainbow/Transition.lean
from QingCaiA/rainbow-book-quotas at 63770dba3aa99f14d206d3d3ae99503dfb4b5ed1
(MIT, copyright 2026 QingCaiA). The reserve here has size choose(r, 2).
-/

open Filter
namespace Rainbow

noncomputable def smallScale (k : ℕ) : ℝ := (k : ℝ) ^ ((4 : ℝ) / 3)

theorem smallScale_pow (k : ℕ) : (smallScale k)^3 = (k : ℝ)^4 := by
  unfold smallScale
  rw [← Real.rpow_mul_natCast (by positivity)]
  rw [show (4 : ℝ)/3 * (↑(3 : ℕ) : ℝ) = (↑(4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private theorem choose_module (k : ℕ) (hk : 28 ≤ k) :
    ∃ r : ℕ, 4 ≤ r ∧ k ≤ r^3 ∧ r^3 ≤ 8*k := by
  have ex : ∃ r : ℕ, k ≤ r^3 :=
    ⟨k,by simpa using pow_le_pow_right₀ (by omega : 1 ≤ k) (by decide : 1 ≤ 3)⟩
  let r := Nat.find ex
  have lo : k ≤ r^3 := Nat.find_spec ex
  have hr : 4 ≤ r := by
    by_contra! bad
    have := Nat.pow_le_pow_left (show r ≤ 3 by omega) 3
    omega
  have prev : (r-1)^3 < k := lt_of_not_ge (Nat.find_min ex (by change r-1 < r; omega))
  have up := Nat.pow_le_pow_left (show r ≤ 2*(r-1) by omega) 3
  rw [mul_pow] at up
  exact ⟨r,hr,lo,by omega⟩

/-- Explicit integral sizes work for every k at least 28 and every larger order. -/
theorem module_sizes_of_ge {k n : ℕ} (hk : 28 ≤ k) (hn : 100 * smallScale k ≤ n) :
    ∃ x t r : ℕ, n = x+t ∧ 2 ≤ r ∧ t = r.choose 2 ∧
      8*k*r ≤ x ∧ k*k ≤ x*t ∧ t ≤ k := by
  obtain ⟨r,hr,lo,up⟩ := choose_module k hk
  let t := r.choose 2
  have twice : 2*t + r = r*r := Cuts.twice r
  have tk : t ≤ k := by
    linarith only [twice,up,Nat.mul_le_mul_right (r*r) hr,Nat.zero_le r]
  have tr : r*r ≤ 4*t := by
    linarith only [twice,Nat.mul_le_mul_right r hr,Nat.zero_le r]
  have fit : 9*k*r ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_trans _ hn
    have nonneg : 0 ≤ smallScale k := Real.rpow_nonneg (by positivity) _
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rw [mul_pow,smallScale_pow]
    exact_mod_cast show (9*k*r)^3 ≤ 100^3*k^4 from calc
      _ = (9*k)^3*r^3 := mul_pow _ _ _
      _ ≤ (9*k)^3*(8*k) := Nat.mul_le_mul_left _ up
      _ ≤ 100^3*k^4 := by linarith only [Nat.zero_le (k^4)]
  have enough : 8*k*r + t ≤ n := by
    linarith only [fit,tk,Nat.mul_le_mul_left k hr,Nat.zero_le k]
  have wide : 8*k*r ≤ n-t := by omega
  refine ⟨n-t,t,r,by omega,by omega,rfl,wide,?_,tk⟩
  calc
    _ ≤ k*r^3 := Nat.mul_le_mul_left k lo
    _ = k*r*(r*r) := by ring
    _ ≤ k*r*(4*t) := Nat.mul_le_mul_left _ tr
    _ = 4*k*r*t := by ring
    _ ≤ (n-t)*t := Nat.mul_le_mul_right t (by linarith only [wide,Nat.zero_le (k*r)])

theorem module_sizes : ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 100 * smallScale k ≤ n →
    ∃ x t r : ℕ, n = x+t ∧ 2 ≤ r ∧ t = r.choose 2 ∧
      8*k*r ≤ x ∧ k*k ≤ x*t ∧ t ≤ k := by
  filter_upwards [eventually_ge_atTop 28] with k hk
  exact fun _ => module_sizes_of_ge hk

private theorem scale_ratio (M : ℝ) :
    ∀ᶠ k : ℕ in atTop, M * smallScale k ≤ scale k := by
  have large : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ratio : Tendsto (fun k : ℕ => (k:ℝ)/(Real.log k)^3) atTop atTop := by
    refine ((Real.tendsto_exp_div_pow_atTop 3).comp large).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [Function.comp_apply,Real.exp_log (Nat.cast_pos.mpr hk)]
  filter_upwards [large.eventually (eventually_gt_atTop 0),
    ratio.eventually (eventually_ge_atTop (M^6))] with k hl hm
  apply Real.le_sqrt_of_sq_le
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  calc
    _ = M^6*((smallScale k)^3)^2 := by ring
    _ ≤ ((k:ℝ)/(Real.log k)^3)*((smallScale k)^3)^2 :=
      mul_le_mul_of_nonneg_right hm (sq_nonneg _)
    _ = _ := by rw [smallScale_pow]; ring

/-- Strict separation also absorbs the cost of rounding up to a whole vertex. -/
theorem smaller (M : ℝ) (hm : 0 ≤ M) :
    ∀ᶠ k : ℕ in atTop, M * (100 * smallScale k + 1) < scale k := by
  filter_upwards [scale_ratio (101*M+1),eventually_ge_atTop 1] with k hr hk
  have big : 1 ≤ smallScale k := Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
  linarith only [hr,big,mul_le_mul_of_nonneg_left big hm]

end Rainbow

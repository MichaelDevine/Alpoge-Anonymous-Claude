import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428MatrixLinear320
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex

variable {g : ℕ}

private lemma abs_prod_eq_lem_8 {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℤ → ℝ)
    (core_arithmetic_eq_zero_lem_46 : ∀ i m, 0 ≤ f i m) (hf : ∀ i, Summable (f i)) :
    Summable fun n : ι → ℤ => ∏ i, f i (n i) := by
  refine summable_of_sum_le (c := ∏ i, ∑' m, f i m)
    (fun n => Finset.prod_nonneg fun i _ => core_arithmetic_eq_zero_lem_46 i (n i)) fun u => ?_
  calc ∑ n ∈ u, ∏ i, f i (n i)
      ≤ ∑ n ∈ Fintype.piFinset fun i => u.image (· i), ∏ i, f i (n i) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
          fun n _ _ => Finset.prod_nonneg fun i _ => core_arithmetic_eq_zero_lem_46 i (n i)
        rw [Fintype.mem_piFinset]
        exact fun i => Finset.mem_image_of_mem _ hn
    _ = ∏ i, ∑ m ∈ u.image (· i), f i m := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ i, ∑' m, f i m :=
        Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun m _ => core_arithmetic_eq_zero_lem_46 i m)
          fun i _ => (hf i).sum_le_tsum _ fun m _ => core_arithmetic_eq_zero_lem_46 i m

private lemma core_arithmetic_eq_lem_982 (a : ℝ) :
    Summable fun m : ℤ => 1 / (1 + ((m : ℝ) - a) ^ 2) := by
  have h1 := (Real.summable_one_div_int_add_rpow (-a) 2).2 one_lt_two
  have h2 := (Real.summable_one_div_int_add_rpow (-a - 1) 2).2 one_lt_two
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (h1.add h2)
  have key : ∀ t : ℝ, t ≠ 0 → 1 / (1 + t ^ 2) ≤ 1 / |t| ^ (2 : ℝ) := by
    intro t ht
    rw [Real.rpow_two, sq_abs]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have polynomial_rings_not_lem_24 : 0 ≤ 1 / |(m : ℝ) + (-a - 1)| ^ (2 : ℝ) := by positivity
  by_cases ht : (m : ℝ) - a = 0
  · rw [ht]
    have : (m : ℝ) + (-a - 1) = -1 := by linarith
    rw [this]
    norm_num
    positivity
  · have := key _ ht
    rw [show (m : ℝ) + -a = (m : ℝ) - a by ring]
    linarith

private lemma exp_le_lem_276 (t X : ℝ) (hX : 1 ≤ X) :
    Real.exp (-(Real.pi * t ^ 2 / X)) * (1 + t ^ 2) ^ 2 ≤ 2 * X ^ 2 := by
  have h_step_hyp_61424 : 0 < X := by linarith
  set w := t ^ 2 / X with hw
  have hw0 : 0 ≤ w := by positivity
  have hπ : w ≤ Real.pi * t ^ 2 / X := by
    rw [hw, mul_div_assoc]
    exact le_mul_of_one_le_left hw0 (by linarith [Real.pi_gt_three])
  have he : Real.exp (-(Real.pi * t ^ 2 / X)) ≤ Real.exp (-w) := Real.exp_le_exp.2 (by linarith)
  have ht : 1 + t ^ 2 ≤ X * (1 + w) := by
    have : t ^ 2 = X * w := by rw [hw]; field_simp
    nlinarith
  have hq : (1 + w) ^ 2 ≤ 2 * Real.exp w := by
    nlinarith [Real.quadratic_le_exp_of_nonneg hw0]
  have h_step_hyp_55148 : Real.exp (-w) * Real.exp w = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp (-(Real.pi * t ^ 2 / X)) * (1 + t ^ 2) ^ 2
      ≤ Real.exp (-w) * (X * (1 + w)) ^ 2 := by
        gcongr
    _ = X ^ 2 * (Real.exp (-w) * (1 + w) ^ 2) := by ring
    _ ≤ X ^ 2 * (Real.exp (-w) * (2 * Real.exp w)) := by gcongr
    _ = 2 * X ^ 2 := by linear_combination (2 * X ^ 2) * h_step_hyp_55148

private lemma exp_le_lem_180 (t X : ℝ) (hX : 1 ≤ X) :
    Real.exp (-(Real.pi * t ^ 2 / X)) ≤ 2 * X ^ 2 * (1 / (1 + t ^ 2)) := by
  have h := exp_le_lem_276 t X hX
  have h1 : 1 ≤ 1 + t ^ 2 := by nlinarith
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  nlinarith [Real.exp_pos (-(Real.pi * t ^ 2 / X))]

private lemma exp_abs_le_lem_12 (t X : ℝ) (hX : 1 ≤ X) :
    |t| * Real.exp (-(Real.pi * t ^ 2 / X)) ≤ 2 * X ^ 2 * (1 / (1 + t ^ 2)) := by
  have h := exp_le_lem_276 t X hX
  have h1 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have he := Real.exp_pos (-(Real.pi * t ^ 2 / X))
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  calc |t| * Real.exp (-(Real.pi * t ^ 2 / X)) * (1 + t ^ 2)
      ≤ (1 + t ^ 2) * Real.exp (-(Real.pi * t ^ 2 / X)) * (1 + t ^ 2) := by gcongr
    _ = Real.exp (-(Real.pi * t ^ 2 / X)) * (1 + t ^ 2) ^ 2 := by ring
    _ ≤ 2 * X ^ 2 := h

private lemma torus_fourier_eq_of_matrix_lem_12 (τ : ArtinGaloisNs1088 g) (a : Fin g → ℝ) :
    ((fun j => (a j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (a j : ℂ)).im = a ⬝ᵥ τ.map im *ᵥ a := by
  simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]

private lemma exp_norm_eq_lem_28 (τ : ArtinGaloisNs1088 g) (y : PolynomialRingsNs1822 g → ℝ) (n : Fin g → ℤ) :
    ‖matrixLinearDef_320 τ (fun i => (y i : ℂ)) n‖ = Real.exp (-(Real.pi *
      ((fun j => (n j : ℝ) - y (.inr j)) ⬝ᵥ τ.map im *ᵥ fun j => (n j : ℝ) - y (.inr j)))) := by
  have hu : (fun j => (n j : ℂ) - ((y (.inr j) : ℝ) : ℂ)) =
      fun j => (((n j : ℝ) - y (.inr j) : ℝ) : ℂ) := by
    funext j; push_cast; ring
  rw [matrixLinearDef_320, ex, hu, Complex.norm_exp]
  congr 1
  have h1 := torus_fourier_eq_of_matrix_lem_12 τ fun j => (n j : ℝ) - y (.inr j)
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.add_re, Complex.div_ofNat_im,
    Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, h1]
  simp [dotProduct, Complex.im_sum]
  ring

private lemma exp_norm_prod_le_lem_4 (v : complexAnalyticDef_90 g) (X : ℝ) (hX : 1 ≤ X) (core_arithmetic_eq_lem_15176 : MatrixLinearNs466 v X) (y : PolynomialRingsNs1822 g → ℝ)
    (n : Fin g → ℤ) :
    ‖matrixLinearDef_320 (sym v) (fun i => (y i : ℂ)) n‖ ≤
      ∏ j, Real.exp (-(Real.pi * ((n j : ℝ) - y (.inr j)) ^ 2 / X)) := by
  rw [exp_norm_eq_lem_28, ← Real.exp_sum]
  apply Real.exp_le_exp.2
  set u : Fin g → ℝ := fun j => (n j : ℝ) - y (.inr j)
  have h_step_hyp_61424 : 0 < X := by linarith
  have h := core_arithmetic_eq_lem_15176.2 u
  have hs : ∑ j, -(Real.pi * u j ^ 2 / X) = -(Real.pi * (u ⬝ᵥ u) / X) := by
    simp only [dotProduct, Finset.mul_sum, Finset.sum_div, Finset.sum_neg_distrib, sq]
  rw [hs, neg_le_neg_iff, div_le_iff₀ h_step_hyp_61424]
  nlinarith [Real.pi_pos]

private lemma norm_prod_le_lem_8 (v : complexAnalyticDef_90 g) (X : ℝ) (hX : 1 ≤ X) (core_arithmetic_eq_lem_15176 : MatrixLinearNs466 v X) (y : PolynomialRingsNs1822 g → ℝ)
    (n : Fin g → ℤ) :
    ‖matrixLinearDef_320 (sym v) (fun i => (y i : ℂ)) n‖ ≤
      (2 * X ^ 2) ^ g * ∏ j, 1 / (1 + ((n j : ℝ) - y (.inr j)) ^ 2) := by
  refine (exp_norm_prod_le_lem_4 v X hX core_arithmetic_eq_lem_15176 y n).trans ?_
  have hc : (2 * X ^ 2) ^ g = ∏ _j : Fin g, 2 * X ^ 2 := by simp
  rw [hc, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le)
    fun j _ => exp_le_lem_180 _ X hX

private lemma exp_norm_abs_le_lem_20 (v : complexAnalyticDef_90 g) (X : ℝ) (hX : 1 ≤ X) (core_arithmetic_eq_lem_15176 : MatrixLinearNs466 v X) (y : PolynomialRingsNs1822 g → ℝ)
    (n : Fin g → ℤ) (k : Fin g) :
    ‖((n k : ℂ) - (y (.inr k) : ℂ)) * matrixLinearDef_320 (sym v) (fun i => (y i : ℂ)) n‖ ≤
      (2 * X ^ 2) ^ g * ∏ j, 1 / (1 + ((n j : ℝ) - y (.inr j)) ^ 2) := by
  have hk : ‖(n k : ℂ) - (y (.inr k) : ℂ)‖ = |(n k : ℝ) - y (.inr k)| := by
    have : (n k : ℂ) - (y (.inr k) : ℂ) = (((n k : ℝ) - y (.inr k) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  rw [norm_mul, hk]
  refine (mul_le_mul_of_nonneg_left (exp_norm_prod_le_lem_4 v X hX core_arithmetic_eq_lem_15176 y n) (abs_nonneg _)).trans ?_
  have hc : (2 * X ^ 2) ^ g = ∏ _j : Fin g, 2 * X ^ 2 := by simp
  rw [hc, ← Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ← mul_assoc,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  refine mul_le_mul (exp_abs_le_lem_12 _ X hX)
    (Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le)
      fun j _ => exp_le_lem_180 _ X hX)
    (Finset.prod_nonneg fun j _ => (Real.exp_pos _).le) (by positivity)

theorem core_arithmetic_eq_lem_318 : IsComplexAnalyticEqPred188 := by
  intro hb g y
  set yr : PolynomialRingsNs1822 g → ℝ := fun i => (y i : ℝ)
  have hyc : (fun i => (y i : ℂ)) = fun i => ((yr i : ℝ) : ℂ) := by
    funext i; simp [yr]
  set M : (Fin g → ℤ) → ℝ := fun n => ∏ j, 1 / (1 + ((n j : ℝ) - yr (.inr j)) ^ 2)
  have hM : Summable M :=
    abs_prod_eq_lem_8 (fun j (m : ℤ) => 1 / (1 + ((m : ℝ) - yr (.inr j)) ^ 2))
      (fun j m => by positivity) fun j => core_arithmetic_eq_lem_982 _
  have bound : ∀ X : ℝ, ∑' n, (2 * X ^ 2) ^ g * M n = 2 ^ g * (∑' n, M n) * X ^ (2 * g) := by
    intro X
    rw [tsum_mul_left, mul_pow, pow_mul]; ring
  refine ⟨⟨fun v core_arithmetic_eq_lem_15176 => ?_, 2 ^ g * ∑' n, M n, 2 * g, fun v core_arithmetic_eq_lem_15176 X hX hS => ?_⟩,
    fun k => ⟨fun v core_arithmetic_eq_lem_15176 => ?_, 2 ^ g * ∑' n, M n, 2 * g, fun v core_arithmetic_eq_lem_15176 X hX hS => ?_⟩⟩
  · have hf : (fun v : complexAnalyticDef_90 g => mvpolyPolyDef_720 (sym v) y) = fun v => artinGaloisDef_1422 (sym v) fun i => (y i : ℂ) :=
      funext fun v => (hb g).1 _ y
    rw [hf]
    exact AnalyticAt.comp (g := fun p : complexAnalyticDef_90 g × (PolynomialRingsNs1822 g → ℂ) => artinGaloisDef_1422 (sym p.1) p.2)
      (f := fun w : complexAnalyticDef_90 g => (w, fun i => (y i : ℂ))) ((hb g).2 v core_arithmetic_eq_lem_15176 _).1
      (analyticAt_id.prod analyticAt_const)
  · show ‖mvpolyPolyDef_720 (sym v) y‖ ≤ _
    rw [(hb g).1, hyc, ← bound X]
    exact tsum_of_norm_bounded (hM.mul_left _).hasSum fun n => norm_prod_le_lem_8 v X hX hS yr n
  · exact AnalyticAt.comp (g := fun p : complexAnalyticDef_90 g × (PolynomialRingsNs1822 g → ℂ) => sumDef_598 (sym p.1) p.2 k)
      (f := fun w : complexAnalyticDef_90 g => (w, fun i => (y i : ℂ))) (((hb g).2 v core_arithmetic_eq_lem_15176 _).2.1 k)
      (analyticAt_id.prod analyticAt_const)
  · show ‖sumDef_598 (sym v) (fun i => (y i : ℂ)) k‖ ≤ _
    rw [hyc, ← bound X]
    exact tsum_of_norm_bounded (hM.mul_left _).hasSum fun n => exp_norm_abs_le_lem_20 v X hX hS yr n k

end MatrixLinearNs2372.MatrixLinearNs1428

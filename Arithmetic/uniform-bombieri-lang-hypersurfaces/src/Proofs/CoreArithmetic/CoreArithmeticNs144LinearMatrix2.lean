import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

namespace CoreArithmeticLinearNs

open Hyperbolic Complex
open scoped ComplexConjugate ContDiff

section Linear
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def matrixDef_2 (L : E →L[ℝ] ℂ) (v : E) : ℂ := (L v - I * L (I • v)) / 2

def matrixDef_316 (L : E →L[ℝ] ℂ) (v : E) : ℂ := (L v + I * L (I • v)) / 2

theorem core_arithmetic_eq_lem_9304 (c : ℂ) (v : E) : c • v = c.re • v + c.im • (I • v) := by
  conv_lhs => rw [← Complex.re_add_im c]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

theorem core_arithmetic_eq_of_matrix_lem_616 (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) :
    L (c • v) = c.re * L v + c.im * L (I • v) := by
  rw [core_arithmetic_eq_lem_9304, map_add, L.map_smul, L.map_smul, Complex.real_smul, Complex.real_smul]

theorem core_arithmetic_eq_lem_16464 (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) :
    L (I • c • v) = c.re * L (I • v) - c.im * L v := by
  rw [smul_comm I c v, core_arithmetic_eq_of_matrix_lem_616, smul_smul, I_mul_I, neg_smul, one_smul, map_neg]
  ring

theorem core_arithmetic_eq_lem_3170 (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) : matrixDef_2 L (c • v) = c * matrixDef_2 L v := by
  unfold matrixDef_2
  rw [core_arithmetic_eq_lem_16464, core_arithmetic_eq_of_matrix_lem_616]
  have hc : c = c.re + c.im * I := (Complex.re_add_im c).symm
  linear_combination (-((L v - I * L (I • v)) / 2)) * hc + (c.im * L (I • v) / 2) * I_sq

theorem deriv_iff_lem_6 (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) : matrixDef_316 L (c • v) = conj c * matrixDef_316 L v := by
  unfold matrixDef_316
  rw [core_arithmetic_eq_lem_16464, core_arithmetic_eq_of_matrix_lem_616]
  have hc : conj c = c.re - c.im * I := by apply Complex.ext <;> simp
  linear_combination (-((L v + I * L (I • v)) / 2)) * hc + (c.im * L (I • v) / 2) * I_sq

theorem sum_mem_lem_1628 {ι : Type} (s : Finset ι) (L : E →L[ℝ] ℂ) (w : ι → E) :
    matrixDef_2 L (∑ i ∈ s, w i) = ∑ i ∈ s, matrixDef_2 L (w i) := by
  unfold matrixDef_2
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]

theorem sum_mem_lem_184 {ι : Type} (s : Finset ι) (L : E →L[ℝ] ℂ) (w : ι → E) :
    matrixDef_316 L (∑ i ∈ s, w i) = ∑ i ∈ s, matrixDef_316 L (w i) := by
  unfold matrixDef_316
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]

theorem deriv_eq_lem_72 (f : E → ℝ) (y : E) :
    fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) := by
  by_cases hf : DifferentiableAt ℝ f y
  · have h := (ofRealCLM.hasFDerivAt (x := f y)).comp y hf.hasFDerivAt
    have e : (⇑ofRealCLM ∘ f) = fun z => (f z : ℂ) := by funext z; simp
    rw [e] at h
    exact h.fderiv
  · have h : ¬ DifferentiableAt ℝ (fun z => (f z : ℂ)) y := by
      intro h'
      apply hf
      have h2 := reCLM.differentiableAt.comp y h'
      have e : (⇑reCLM ∘ fun z => (f z : ℂ)) = f := by funext z; simp
      rwa [e] at h2
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt hf,
      ContinuousLinearMap.comp_zero]

end Linear

variable {n : ℕ}

theorem sum_eq_lem_1494 (v : Space2 n) : v = ∑ j, v j • convexMeasureDef_898 j := by
  ext k
  simp [convexMeasureDef_898, Pi.single_apply]

theorem combinatorics_graph_eq_of_finrank_lem (g : Space2 n → ℂ) (y v : Space2 n) :
    derivDef_8 g y v = ∑ j, v j * derivDef_8 g y (convexMeasureDef_898 j) ∧ derivDef_32 g y v = mvpoly_poly_eq_lem_28 (deriv_sum_eq_lem_42 g y) v := by
  constructor
  · show matrixDef_2 (fderiv ℝ g y) v = ∑ j, v j * matrixDef_2 (fderiv ℝ g y) (convexMeasureDef_898 j)
    conv_lhs => rw [sum_eq_lem_1494 v]
    rw [sum_mem_lem_1628]
    exact Finset.sum_congr rfl fun j _ => core_arithmetic_eq_lem_3170 _ _ _
  · show matrixDef_316 (fderiv ℝ g y) v = ∑ j, matrixDef_316 (fderiv ℝ g y) (convexMeasureDef_898 j) * conj (v j)
    conv_lhs => rw [sum_eq_lem_1494 v]
    rw [sum_mem_lem_184]
    exact Finset.sum_congr rfl fun j _ => by rw [deriv_iff_lem_6, mul_comm]

theorem star (g : Space2 n → ℂ) (y v : Space2 n) :
    derivDef_8 (fun z => conj (g z)) y v = conj (derivDef_32 g y v) ∧
      derivDef_32 (fun z => conj (g z)) y v = conj (derivDef_8 g y v) := by
  have e : (fun z => conj (g z)) = ⇑conjCLE ∘ g := by funext z; simp
  have hfd : fderiv ℝ (fun z => conj (g z)) y = (conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ g y) := by
    rw [e, ContinuousLinearEquiv.comp_fderiv]
  simp only [derivDef_8, derivDef_32, hfd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, map_div₀, map_add, map_sub, map_mul, conj_I, map_ofNat]
  constructor <;> ring

theorem ring (f g : Space2 n → ℂ) (y v : Space2 n) (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) :
    derivDef_8 (fun z => f z + g z) y v = derivDef_8 f y v + derivDef_8 g y v ∧
      derivDef_32 (fun z => f z + g z) y v = derivDef_32 f y v + derivDef_32 g y v ∧
      derivDef_8 (fun z => f z - g z) y v = derivDef_8 f y v - derivDef_8 g y v ∧
      derivDef_32 (fun z => f z - g z) y v = derivDef_32 f y v - derivDef_32 g y v ∧
      derivDef_8 (fun z => f z * g z) y v = f y * derivDef_8 g y v + derivDef_8 f y v * g y ∧
      derivDef_32 (fun z => f z * g z) y v = f y * derivDef_32 g y v + derivDef_32 f y v * g y := by
  have ha : fderiv ℝ (fun z => f z + g z) y = fderiv ℝ f y + fderiv ℝ g y := fderiv_add hf hg
  have hs : fderiv ℝ (fun z => f z - g z) y = fderiv ℝ f y - fderiv ℝ g y := fderiv_sub hf hg
  have hm : fderiv ℝ (fun z => f z * g z) y = f y • fderiv ℝ g y + g y • fderiv ℝ f y :=
    fderiv_mul hf hg
  simp only [derivDef_8, derivDef_32, ha, hs, hm, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem deriv_iff_lem_10 (g : Space2 n → ℂ) (y : Space2 n) :
    deriv_sum_eq_lem_42 g y = 0 ↔ ∀ v, fderiv ℝ g y (I • v) = I * fderiv ℝ g y v := by
  constructor
  · intro h v
    have h1 : derivDef_32 g y v = 0 := by
      rw [(combinatorics_graph_eq_of_finrank_lem g y v).2, h]
      simp [mvpoly_poly_eq_lem_28]
    simp only [derivDef_32] at h1
    linear_combination (-2 * I) * h1 + fderiv ℝ g y (I • v) * I_sq
  · intro h
    funext j
    simp only [deriv_sum_eq_lem_42, derivDef_32, h, Pi.zero_apply]
    linear_combination (fderiv ℝ g y (convexMeasureDef_898 j) / 2) * I_sq

theorem artin_galois_prop_lem_1672 (g : Space2 n → ℂ) (y : Space2 n) (hg : DifferentiableAt ℝ g y) :
    DifferentiableAt ℂ g y ↔ deriv_sum_eq_lem_42 g y = 0 := by
  rw [differentiableAt_iff_restrictScalars ℝ hg, deriv_iff_lem_10]
  constructor
  · rintro ⟨g', hg'⟩ v
    rw [← hg']
    simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  · intro h
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ (c : ℂ) (v : Space2 n),
        fderiv ℝ g y (c • v) = (RingHom.id ℂ) c • fderiv ℝ g y v := by
      intro c v
      simp only [RingHom.id_apply, smul_eq_mul]
      rw [core_arithmetic_eq_of_matrix_lem_616, h]
      have hc : c = c.re + c.im * I := (Complex.re_add_im c).symm
      linear_combination (-(fderiv ℝ g y v)) * hc
    let g' : Space2 n →L[ℂ] ℂ :=
      { toFun := fderiv ℝ g y
        map_add' := (fderiv ℝ g y).map_add
        map_smul' := polynomial_rings_eq_of_mvpoly_poly_lem_560
        cont := (fderiv ℝ g y).continuous }
    exact ⟨g', by ext v; rfl⟩

theorem log_card_sum_le_lem (h : ℂ → ℂ) (l : Space2 n → ℂ) (y v : Space2 n) (hh : DifferentiableAt ℝ h (l y))
    (hl : DifferentiableAt ℂ l y) :
    derivDef_32 (fun z => h (l z)) y v = derivDef_32 h (l y) 1 * conj (fderiv ℂ l y v) := by
  have h_eq_hyp_6198 : DifferentiableAt ℝ l y := hl.restrictScalars ℝ
  have hc : fderiv ℝ (fun z => h (l z)) y = (fderiv ℝ h (l y)).comp (fderiv ℝ l y) :=
    fderiv_comp y hh h_eq_hyp_6198
  have hr : fderiv ℝ l y = (fderiv ℂ l y).restrictScalars ℝ := hl.fderiv_restrictScalars ℝ
  have h1 : fderiv ℝ l y v = fderiv ℂ l y v := by rw [hr]; rfl
  have h2 : fderiv ℝ l y (I • v) = I * fderiv ℂ l y v := by
    rw [hr, ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  have h3 : derivDef_32 (fun z => h (l z)) y v = matrixDef_316 (fderiv ℝ h (l y)) (fderiv ℂ l y v) := by
    simp only [derivDef_32, matrixDef_316, hc, ContinuousLinearMap.comp_apply, h1, h2, smul_eq_mul]
  have h4 := deriv_iff_lem_6 (fderiv ℝ h (l y)) (fderiv ℂ l y v) 1
  simp only [smul_eq_mul, mul_one] at h4
  rw [h3, h4, mul_comm]
  rfl

theorem log_le_lem (χ : ℝ → ℝ) (f : Space2 n → ℝ) (y v : Space2 n) (hf : DifferentiableAt ℝ f y)
    (hχ : DifferentiableAt ℝ χ (f y)) :
    diffDerivDef (fun z => χ (f z)) y v = (deriv χ (f y) : ℝ) * diffDerivDef f y v := by
  have hd : fderiv ℝ (fun z => χ (f z)) y = deriv χ (f y) • fderiv ℝ f y :=
    (hχ.hasDerivAt.comp_hasFDerivAt y hf.hasFDerivAt).fderiv
  simp only [diffDerivDef, derivDef_8, deriv_eq_lem_72, hd, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, ofRealCLM_apply, ofReal_mul]
  ring

theorem deriv_norm_le_lem_22 (f : Space2 n → ℝ) (y v : Space2 n) :
    ‖diffDerivDef f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
  set D := fderiv ℝ f y
  have ha : |D v| ≤ ‖D‖ * ‖v‖ := by simpa [Real.norm_eq_abs] using D.le_opNorm v
  have hb : |D (I • v)| ≤ ‖D‖ * ‖v‖ := by
    have h := D.le_opNorm (I • v)
    rwa [norm_smul, Complex.norm_I, one_mul, Real.norm_eq_abs] at h
  have e : diffDerivDef f y v = ((D v : ℂ) - I * (D (I • v) : ℂ)) / 2 := by
    simp only [diffDerivDef, derivDef_8, deriv_eq_lem_72, ContinuousLinearMap.comp_apply, ofRealCLM_apply, D]
  rw [e, norm_div]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have h3 : ‖(D v : ℂ) - I * (D (I • v) : ℂ)‖ ≤ |D v| + |D (I • v)| := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

theorem norm_sum_le_lem_50 (v a : Space2 n) : ‖mvpoly_poly_eq_lem_28 v a‖ ^ 2 ≤ matrixNormSumDef v * matrixNormSumDef a := by
  unfold mvpoly_poly_eq_lem_28 matrixNormSumDef
  have h1 : ‖∑ j, v j * conj (a j)‖ ≤ ∑ j, ‖v j‖ * ‖a j‖ :=
    (norm_sum_le _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [norm_mul, Complex.norm_conj]))
  calc ‖∑ j, v j * conj (a j)‖ ^ 2 ≤ (∑ j, ‖v j‖ * ‖a j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem norm_le_lem_78 (v : Space2 n) : ‖v‖ ^ 2 ≤ matrixNormSumDef v := by
  have hs : 0 ≤ matrixNormSumDef v := Finset.sum_nonneg fun j _ => by positivity
  have h : ‖v‖ ≤ Real.sqrt (matrixNormSumDef v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ j)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (matrixNormSumDef v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = matrixNormSumDef v := Real.sq_sqrt hs

theorem norm_sum_le_lem_20 (v : Space2 n) : matrixNormSumDef v ≤ n * ‖v‖ ^ 2 := by
  calc matrixNormSumDef v = ∑ j, ‖v j‖ ^ 2 := rfl
    _ ≤ ∑ _j : Fin n, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v j) 2
    _ = n * ‖v‖ ^ 2 := by simp

theorem matrix_linear_prop_lem_10 (g : Space2 n → ℂ) (y v : Space2 n) (hg : ContDiffAt ℝ ∞ g y) :
    ContDiffAt ℝ ∞ (fun z => derivDef_8 g z v) y ∧ ContDiffAt ℝ ∞ (fun z => derivDef_32 g z v) y := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ g) y := hg.fderiv_right (m := ∞) (by simp)
  have h1 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ g z v) y := hd.clm_apply contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ g z (I • v)) y := hd.clm_apply contDiffAt_const
  exact ⟨(h1.sub (contDiffAt_const.mul h2)).div_const 2,
    (h1.add (contDiffAt_const.mul h2)).div_const 2⟩

end CoreArithmeticLinearNs

theorem CoreArithmeticLinearNs : DiffSumStruct where
  coords := fun _ g y v => CoreArithmeticLinearNs.combinatorics_graph_eq_of_finrank_lem g y v
  star := fun _ g y v => CoreArithmeticLinearNs.star g y v
  ring := fun _ f g y v hf hg => CoreArithmeticLinearNs.ring f g y v hf hg
  artin_galois_prop_lem_1672 := fun _ g y hg => CoreArithmeticLinearNs.artin_galois_prop_lem_1672 g y hg
  chain := fun _ h l y v hh hl => CoreArithmeticLinearNs.log_card_sum_le_lem h l y v hh hl
  real := fun _ χ f y v hf hχ => CoreArithmeticLinearNs.log_le_lem χ f y v hf hχ
  bound := fun _ f y v a => ⟨CoreArithmeticLinearNs.deriv_norm_le_lem_22 f y v, CoreArithmeticLinearNs.norm_sum_le_lem_50 v a,
    CoreArithmeticLinearNs.norm_le_lem_78 v, CoreArithmeticLinearNs.norm_sum_le_lem_20 v⟩
  smooth := fun _ g y v hg => CoreArithmeticLinearNs.matrix_linear_prop_lem_10 g y v hg

end Arithmetic2.MilnorWood.CoreArithmeticNs144

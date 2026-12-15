module

public import Proofs.CoreArithmetic.EIdealIdeal
public import Proofs.CoreArithmetic.ECoreArithmeticEqPart19
public import Proofs.CoreArithmetic.EZmodZmod2
public import Proofs.MatrixLinear.EMatrixDetZmod
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart22

@[expose] public section

namespace AbelianHeightsNs304.E
open Corollaries hiding primeDef_196 CoreArithmeticNs3226 injDegDef prodZmodDef sumZmodDef_16 sumZmodDef_18 sumZmodDef combinatoricsGraphDef_172 combinatoricsGraphDef_58
  sumDef_356 discrDef_4 combinatoricsGraphDef_222 combinatoricsGraphDef_288 combinatoricsGraphDef_574 sumZmodDef_20 mvpolyPolyMvpolyDef_148 detSumZmodDef ComplexAnalyticNs148

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold Modular

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : primeDef_196 p}
  {F : CoreArithmeticNs30 p → matrixZmodDef_32 p → ℍ → ℂ} {ψ : CoreArithmeticNs30 p}

private lemma det_eq_of_matrix_lem_46 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := ((Int.castRingHom (ZMod p)).map_det g.1).symm
  simpa using h

private lemma det_zmod_eq_lem_2 (g : SL(2, ℤ)) (hψ : ψ.ArtinGaloisNs846 t) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).ArtinGaloisNs846 t := by
  exact hψ.idealIdealDef g

private lemma det_exp_prime_eq_lem (hψ : ψ.ArtinGaloisNs846 t) : ψ.matrix_linear_eq_of_matrix_lem_2.ArtinGaloisNs846 t := by
  exact hψ.matrix_linear_eventually_lem_2

omit [Fact p.Prime] in
private lemma exp_norm_ne_zero_lem (τ : ℍ) : ‖qParam p τ‖ = Real.exp (-2 * π * τ.im / p) := by
  rw [norm_qParam, coe_im]

private lemma core_arithmetic_ne_zero_lem_512 (c : primeDef_196 p) (ψ : CoreArithmeticNs30 p) (m₀ : ℕ) {τ₁ τ₂ : ℍ}
    (h : ∀ a d : ℕ, 1 ≤ a → a ≤ m₀ → 1 ≤ d → d ≤ m₀ → (d : ℝ) * τ₂.im ≠ a * τ₁.im) :
    prodZmodDef c ψ m₀ τ₁ τ₂ ≠ 0 := by
  unfold prodZmodDef
  refine Finset.prod_ne_zero_iff.mpr fun a ha => Finset.prod_ne_zero_iff.mpr fun d hd =>
    Finset.prod_ne_zero_iff.mpr fun b _ => zpow_ne_zero _ (sub_ne_zero.mpr fun heq => ?_)
  have hn := congrArg norm heq
  rw [norm_mul, norm_pow, norm_pow, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul,
    exp_norm_ne_zero_lem, exp_norm_ne_zero_lem, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_eq_exp] at hn
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hd₁, hd₂⟩ := Finset.mem_Icc.mp hd
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  apply h a d ha₁ ha₂ hd₁ hd₂
  field_simp at hn
  nlinarith [Real.pi_pos]

private lemma core_arithmetic_ne_zero_lem_446 (c : primeDef_196 p) (ψ : CoreArithmeticNs30 p) (m₀ N₀ : ℕ) {τ₁ τ₂ : ℍ}
    (hj : discrMatrixDef τ₁ ≠ discrMatrixDef τ₂)
    (h : ∀ a d : ℕ, 1 ≤ a → a ≤ m₀ → 1 ≤ d → d ≤ m₀ → (d : ℝ) * τ₂.im ≠ a * τ₁.im) :
    discrDef_4 c ψ m₀ N₀ τ₁ τ₂ ≠ 0 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hS : combinatoricsGraphDef_172 c ψ m₀ τ₁ τ₂ ≠ 0 := by
    unfold combinatoricsGraphDef_172
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (qParam_ne_zero _))
      (zpow_ne_zero _ (qParam_ne_zero _))) (core_arithmetic_ne_zero_lem_512 c ψ m₀ h)) (Complex.exp_ne_zero _)
  unfold discrDef_4
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hS))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) (zmod_ne_zero_lem_130 _ _))
      (mul_ne_zero (pow_ne_zero _ hp) (zmod_ne_zero_lem_130 _ _))))
    (zpow_ne_zero _ (sub_ne_zero.mpr hj))

private lemma core_arithmetic_mem_of_abs_lem {τ : ℍ} (core_arithmetic_eq_of_has_deriv_lem_2 : |τ.re| < 1 / 2) (core_arithmetic_eq_of_has_deriv_lem : 1 < τ.im) : τ ∈ 𝒟ᵒ := by
  refine ⟨?_, core_arithmetic_eq_of_has_deriv_lem_2⟩
  rw [Complex.normSq_apply]
  have h0 : (τ : ℂ).im = τ.im := rfl
  rw [h0]
  nlinarith [mul_self_nonneg (τ : ℂ).re]

private lemma core_arithmetic_ne_lem_120 {w τ : ℍ} (hw : w ∈ 𝒟) (hτ : τ ∈ 𝒟ᵒ) (core_arithmetic_eq_of_has_deriv_lem : w.im < τ.im) :
    discrMatrixDef w ≠ discrMatrixDef τ := by
  intro h
  obtain ⟨g, hg⟩ := core_arithmetic_eq_lem_25146 h.symm
  rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd hτ (hg ▸ hw) with rfl | rfl
  · rw [one_smul] at hg
    rw [hg] at core_arithmetic_eq_of_has_deriv_lem
    exact lt_irrefl _ core_arithmetic_eq_of_has_deriv_lem
  · rw [ModularGroup.SL_neg_smul, one_smul] at hg
    rw [hg] at core_arithmetic_eq_of_has_deriv_lem
    exact lt_irrefl _ core_arithmetic_eq_of_has_deriv_lem

private lemma abs_lt_lem_374 {z : ℂ} {M : ℝ} (h : dist z ((M + 1 : ℝ) * Complex.I) < 1 / 4) :
    |z.re| < 1 / 2 ∧ M < z.im := by
  rw [dist_eq_norm] at h
  have h1 := (Complex.abs_re_le_norm (z - (M + 1 : ℝ) * Complex.I)).trans_lt h
  have h2 := (Complex.abs_im_le_norm (z - (M + 1 : ℝ) * Complex.I)).trans_lt h
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at h1 h2
  rw [abs_lt] at h1 h2
  constructor
  · rw [abs_lt]
    constructor <;> linarith
  · linarith

private lemma core_arithmetic_eq_of_diff_on_diff_lem_2 {f g : ℍ → ℂ}
    (hf : DifferentiableOn ℂ (fun z => f (ofComplex z)) {z | 0 < z.im})
    (hg : DifferentiableOn ℂ (fun z => g (ofComplex z)) {z | 0 < z.im}) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ τ : ℍ, |τ.re| < 1 / 2 → M < τ.im → f τ = g τ) (τ : ℍ) : f τ = g τ := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hz₀ : ((M + 1 : ℝ) * Complex.I) ∈ {z : ℂ | 0 < z.im} := by
    simp only [Set.mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linarith
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun z => f (ofComplex z)) =ᶠ[nhds ((M + 1 : ℝ) * Complex.I)]
      (fun z => g (ofComplex z)) := by
    filter_upwards [Metric.ball_mem_nhds ((M + 1 : ℝ) * Complex.I) (by norm_num : (0 : ℝ) < 1 / 4)]
      with z hz
    obtain ⟨core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem⟩ := abs_lt_lem_374 hz
    have h_step_hyp_21172 : 0 < z.im := by linarith
    rw [ofComplex_apply_of_im_pos h_step_hyp_21172]
    exact h _ core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
  have heq := (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hU)
    (convex_halfSpace_im_gt 0).isPreconnected hz₀ matrix_linear_eq_of_mvpoly_poly_lem_12
  have h' := heq (show (τ : ℂ) ∈ {z : ℂ | 0 < z.im} from τ.im_pos)
  simpa only [ofComplex_apply] using h'

private def matrixZmodZmodDef (p : ℕ) : SL(2, ℤ) :=
  ⟨!![1, 0; (p : ℤ), 1], by simp [det_fin_two]⟩

private lemma zmod_lt_lem_4 : (matrixZmodZmodDef p).1.map ((↑) : ℤ → ZMod p) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixZmodZmodDef]

private lemma core_arithmetic_lt_lem_328 (τ : ℍ) (h : 1 < τ.im) :
    (matrixZmodZmodDef p • τ).im < τ.im := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  simp only [matrixZmodZmodDef, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    cons_val_one, Int.cast_natCast, Int.cast_one, Complex.normSq_apply, Complex.add_re,
    Complex.mul_re, Complex.natCast_re, coe_re, Complex.natCast_im, coe_im, zero_mul, sub_zero,
    Complex.one_re, Complex.add_im, Complex.mul_im, add_zero, Complex.one_im]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h2 : τ.im * τ.im ≤ p * τ.im * (p * τ.im) := by
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul hp1 hp1 zero_le_one (by linarith))
      (mul_pos τ.im_pos τ.im_pos).le]
  have hD : 1 < (p * τ.re + 1) * (p * τ.re + 1) + p * τ.im * (p * τ.im) := by
    nlinarith [mul_self_nonneg ((p : ℝ) * τ.re + 1)]
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

private lemma core_arithmetic_prop_of_det_sum_lem (hF : IsMatrixPrimeSumExistsPred) (H : CoreArithmeticNs3226 t N₀ m₀ c F)
    (ht : t ≠ 0) (hψ : ψ.ArtinGaloisNs846 t) (g : SL(2, ℤ)) {A r n : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → matrixZmodPrimeDef p} {m : CoreArithmeticNs30 p → Fin r → Fin r → matrixZmodPrimeDef p}
    {R : CoreArithmeticNs30 p → ℍ → ℍ → ℂ} (hn : 0 < n) (hb : ∀ i, PolynomialRingsNs2194 p A (b i) fun k => β i k)
    (hR : ∀ (ψ : CoreArithmeticNs30 p) τ₁ τ₂, ψ.ArtinGaloisNs846 t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂)
    (h_le_hyp_8424 : ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im →
      discrMatrixDef τ₁ ≠ discrMatrixDef τ₂ → R ψ τ₁ τ₂ = discrDef_4 c ψ m₀ N₀ τ₁ τ₂) :
    combinatoricsGraphDef_222 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ = combinatoricsGraphDef_222 c ψ m₀ N₀ := by
  have core_arithmetic_le_lem_1142 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h_poly_hyp_88 : ∀ (φ : CoreArithmeticNs30 p) τ₁ τ₂, φ.ArtinGaloisNs846 t →
      R φ τ₁ τ₂ = (n : ℂ)⁻¹ * ∑ i, ∑ i', (m φ i i' : ℂ) * b i τ₁ * b i' τ₂ := by
    intro φ τ₁ τ₂ hφ
    rw [← hR φ τ₁ τ₂ hφ, inv_mul_cancel_left₀ core_arithmetic_le_lem_1142]
  have h_step_hyp_39484 : ∀ i, DifferentiableOn ℂ (fun z => b i (ofComplex z)) {z | 0 < z.im} :=
    fun i => mdifferentiable_iff.mp (hb i).1
  have hL : ∀ φ : CoreArithmeticNs30 p, φ.ArtinGaloisNs846 t → ∀ τ₂,
      DifferentiableOn ℂ (fun z => R φ (ofComplex z) τ₂) {z | 0 < z.im} := by
    intro φ hφ τ₂
    simp_rw [h_poly_hyp_88 _ _ _ hφ]
    exact DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun i _ =>
      DifferentiableOn.fun_sum fun i' _ => ((h_step_hyp_39484 i).const_mul _).mul_const _) _
  have h_eq_hyp_2992 : ∀ φ : CoreArithmeticNs30 p, φ.ArtinGaloisNs846 t → ∀ τ₁,
      DifferentiableOn ℂ (fun z => R φ τ₁ (ofComplex z)) {z | 0 < z.im} := by
    intro φ hφ τ₁
    simp_rw [h_poly_hyp_88 _ _ _ hφ]
    exact DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun i _ =>
      DifferentiableOn.fun_sum fun i' _ => (h_step_hyp_39484 i').const_mul _) _
  have hinv : ∀ φ : CoreArithmeticNs30 p, φ.ArtinGaloisNs846 t → ∀ τ₁ τ₂, R φ (matrixZmodZmodDef p • τ₁) τ₂ = R φ τ₁ τ₂ := by
    intro φ hφ τ₁
    obtain ⟨C, hC⟩ := h_le_hyp_8424 φ hφ
    obtain ⟨Y, hY⟩ := H.zmod_lt_of_det_lem_4 ht (det_exp_prime_eq_lem hφ) (matrixZmodZmodDef p) τ₁
    obtain ⟨h', hw⟩ := ModularGroup.exists_smul_mem_fd τ₁
    refine core_arithmetic_eq_of_diff_on_diff_lem_2 (h_eq_hyp_2992 φ hφ _) (h_eq_hyp_2992 φ hφ τ₁)
      (M := max (max Y 1) (max (|C| / τ₁.im) (max (|C| / (matrixZmodZmodDef p • τ₁).im)
        (h' • τ₁).im))) (le_max_of_le_left (le_max_of_le_right zero_le_one)) ?_
    intro τ₂ core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
    simp only [max_lt_iff] at core_arithmetic_eq_of_has_deriv_lem
    obtain ⟨⟨hY', h1⟩, val_fld_5610, val_fld_1540, hw'⟩ := core_arithmetic_eq_of_has_deriv_lem
    have hj : discrMatrixDef τ₁ ≠ discrMatrixDef τ₂ := by
      rw [← core_arithmetic_mem_lem_484 h' τ₁]
      exact core_arithmetic_ne_lem_120 hw (core_arithmetic_mem_of_abs_lem core_arithmetic_eq_of_has_deriv_lem_2 h1) hw'
    have h_step_hyp_59270 : discrMatrixDef (matrixZmodZmodDef p • τ₁) ≠ discrMatrixDef τ₂ := by
      rw [core_arithmetic_mem_lem_484]
      exact hj
    have h_eq_hyp_8508 : C < τ₁.im * τ₂.im := by
      have := (div_lt_iff₀ τ₁.im_pos).mp val_fld_5610
      nlinarith [le_abs_self C]
    have h_lt_hyp_2284 : C < (matrixZmodZmodDef p • τ₁).im * τ₂.im := by
      have := (div_lt_iff₀ (matrixZmodZmodDef p • τ₁).im_pos).mp val_fld_1540
      nlinarith [le_abs_self C]
    have e := hY τ₂ hY'
    rw [zmod_lt_lem_4, CoreArithmeticNs30.matrix_linear_eq_lem_92, sub_self, zpow_zero, one_mul] at e
    rw [hC _ _ h_lt_hyp_2284 h_step_hyp_59270, hC _ _ h_eq_hyp_8508 hj, H.core_arithmetic_eq_of_det_lem_12 hF hφ _ τ₂, H.core_arithmetic_eq_of_det_lem_12 hF hφ τ₁ τ₂, e]
  rw [← sub_eq_zero]
  by_contra hk
  set K := combinatoricsGraphDef_222 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ - combinatoricsGraphDef_222 c ψ m₀ N₀ with hK
  have h_eq_hyp_2262 := det_zmod_eq_lem_2 g hψ
  let τ₂ : ℍ := UpperHalfPlane.mk (2 * Complex.I) (by simp)
  have h_step_hyp_14182 : τ₂.im = 2 := by
    change (2 * Complex.I).im = 2
    simp
  have hτ₂ : τ₂ ∈ 𝒟ᵒ := by
    refine core_arithmetic_mem_of_abs_lem ?_ (by rw [h_step_hyp_14182]; norm_num)
    change |(2 * Complex.I).re| < 1 / 2
    norm_num
  obtain ⟨C₁, hC₁⟩ := h_le_hyp_8424 ψ hψ
  obtain ⟨C₂, hC₂⟩ := h_le_hyp_8424 _ h_eq_hyp_2262
  obtain ⟨Y, hY⟩ := H.zmod_lt_of_det_lem_4 ht hψ g τ₂
  have hm₀ : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg m₀
  set M : ℝ := max (max Y (2 * (m₀ + 1) + 2)) (max (|C₁| / 2) (|C₂| / (g • τ₂).im)) with hM
  have prop_fld_1538 : 0 ≤ M := le_max_of_le_left (le_max_of_le_right (by linarith))
  have h_step_hyp_58940 : ∀ τ₁ : ℍ, |τ₁.re| < 1 / 2 → M < τ₁.im → discrMatrixDef τ₁ ≠ discrMatrixDef τ₂ ∧
      C₁ < τ₁.im * τ₂.im ∧ C₂ < τ₁.im * (g • τ₂).im ∧ Y < τ₁.im ∧ 2 * (m₀ + 1) + 2 < τ₁.im := by
    intro τ₁ core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
    simp only [hM, max_lt_iff] at core_arithmetic_eq_of_has_deriv_lem
    obtain ⟨⟨hY', h_eq_hyp_6070⟩, hc1, norm_le_lem_26⟩ := core_arithmetic_eq_of_has_deriv_lem
    refine ⟨Ne.symm (core_arithmetic_ne_lem_120 (ModularGroup.fdo_subset_fd hτ₂)
      (core_arithmetic_mem_of_abs_lem core_arithmetic_eq_of_has_deriv_lem_2 (by linarith)) (by rw [h_step_hyp_14182]; linarith)), ?_, ?_, hY', h_eq_hyp_6070⟩
    · rw [h_step_hyp_14182]
      have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hc1
      nlinarith [le_abs_self C₁]
    · have := (div_lt_iff₀ (g • τ₂).im_pos).mp norm_le_lem_26
      nlinarith [le_abs_self C₂]
  have hreg : ∀ τ₁ : ℍ, |τ₁.re| < 1 / 2 → M < τ₁.im →
      R (g.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g • τ₂) = qParam p τ₁ ^ K * R ψ τ₁ τ₂ := by
    intro τ₁ core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
    obtain ⟨hj, hc1, norm_le_lem_26, hY', -⟩ := h_step_hyp_58940 τ₁ core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
    have h_mem_hyp_4124 : discrMatrixDef τ₁ ≠ discrMatrixDef (g • τ₂) := by
      rw [core_arithmetic_mem_lem_484]
      exact hj
    rw [hC₂ _ _ norm_le_lem_26 h_mem_hyp_4124, hC₁ _ _ hc1 hj, hY τ₁ hY']
  have hq : DifferentiableOn ℂ (fun z => qParam p (ofComplex z : ℂ) ^ K * R ψ (ofComplex z) τ₂)
      {z | 0 < z.im} := by
    refine DifferentiableOn.mul ?_ (hL ψ hψ τ₂)
    refine DifferentiableOn.congr (f := fun z => qParam p z ^ K) ?_ ?_
    · intro z _
      exact ((differentiable_qParam z).zpow (Or.inl (qParam_ne_zero z))).differentiableWithinAt
    · intro z hz
      simp only [ofComplex_apply_of_im_pos hz]
  have core_arithmetic_eq_lem_7230 := core_arithmetic_eq_of_diff_on_diff_lem_2 (hL _ h_eq_hyp_2262 (g • τ₂)) hq prop_fld_1538 hreg
  let τ₀ : ℍ := UpperHalfPlane.mk ((M + 3 : ℝ) * Complex.I) (by simp; linarith)
  have h_step_hyp_46654 : τ₀.im = M + 3 := by
    change (((M + 3 : ℝ) : ℂ) * Complex.I).im = M + 3
    simp
  have h_abs_lt_hyp_16 : |τ₀.re| < 1 / 2 := by
    change |(((M + 3 : ℝ) : ℂ) * Complex.I).re| < 1 / 2
    simp
  obtain ⟨prop_fld_236, hc₀, -, -, h_step_hyp_60480⟩ := h_step_hyp_58940 τ₀ h_abs_lt_hyp_16 (by rw [h_step_hyp_46654]; linarith)
  have e₁ := core_arithmetic_eq_lem_7230 (matrixZmodZmodDef p • τ₀)
  rw [hinv _ h_eq_hyp_2262, hinv _ hψ, hreg τ₀ h_abs_lt_hyp_16 (by rw [h_step_hyp_46654]; linarith)] at e₁
  have coeff_ne_zero_of_val_lem : R ψ τ₀ τ₂ ≠ 0 := by
    rw [hC₁ _ _ hc₀ prop_fld_236]
    refine core_arithmetic_ne_zero_lem_446 c ψ m₀ N₀ prop_fld_236 fun a d ha₁ _ _ hd₂ heq => ?_
    rw [h_step_hyp_14182] at heq
    have ha : (1 : ℝ) ≤ a := by exact_mod_cast ha₁
    have hd : (d : ℝ) ≤ m₀ := by exact_mod_cast hd₂
    nlinarith [τ₀.im_pos]
  have h_step_hyp_14030 := congrArg norm (mul_right_cancel₀ coeff_ne_zero_of_val_lem e₁)
  rw [norm_zpow, norm_zpow, exp_norm_ne_zero_lem, exp_norm_ne_zero_lem,
    zpow_left_inj₀ (Real.exp_pos _).le (Real.exp_pos _).le hk, Real.exp_eq_exp] at h_step_hyp_14030
  have hlt := core_arithmetic_lt_lem_328 (p := p) τ₀ (by rw [h_step_hyp_46654]; linarith)
  have hp' : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  field_simp at h_step_hyp_14030
  nlinarith [mul_lt_mul_of_pos_left hlt Real.pi_pos]

theorem CoreArithmeticNs3226.zmod_eq_of_det_lem_4 (hF : IsMatrixPrimeSumExistsPred) (H : CoreArithmeticNs3226 t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) (hψ : ψ.ArtinGaloisNs846 t) (g : SL(2, ℤ)) :
    combinatoricsGraphDef_222 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ = combinatoricsGraphDef_222 c ψ m₀ N₀ := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ x : CoreArithmeticNs30 p × Fin 2, (combinatoricsGraphDef_288 x.2 c x.1 m₀ N₀).toNat ≤ A :=
    ⟨Finset.univ.sup fun x : CoreArithmeticNs30 p × Fin 2 => (combinatoricsGraphDef_288 x.2 c x.1 m₀ N₀).toNat,
      fun x => Finset.le_sup (f := fun x : CoreArithmeticNs30 p × Fin 2 => (combinatoricsGraphDef_288 x.2 c x.1 m₀ N₀).toNat)
        (Finset.mem_univ x)⟩
  have hA' : ∀ φ : CoreArithmeticNs30 p, φ.ArtinGaloisNs846 t → ∀ k, combinatoricsGraphDef_288 k c φ m₀ N₀ ≤ A := fun φ _ k =>
    (Int.self_le_toNat _).trans (Nat.cast_le.mpr (hA (φ, k)))
  obtain ⟨r, b, β, n, m, R, hn, hb, hR, h_le_hyp_8424⟩ := H.sum_prod_eq_of_mvpoly_poly_lem_2 hF hp ht hA'
  exact core_arithmetic_prop_of_det_sum_lem hF H ht hψ g hn hb hR h_le_hyp_8424

theorem CoreArithmeticNs3226.zmod_lt_of_det_lem_6 (hF : IsMatrixPrimeSumExistsPred) (H : CoreArithmeticNs3226 t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) (hψ : ψ.ArtinGaloisNs846 t) (g : SL(2, ℤ)) (τ₂ : ℍ) :
    ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      discrDef_4 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ τ₁ (g • τ₂) = discrDef_4 c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := H.zmod_lt_of_det_lem_4 ht hψ g τ₂
  refine ⟨Y, fun τ₁ hτ₁ => ?_⟩
  rw [hY τ₁ hτ₁, H.zmod_eq_of_det_lem_4 hF hp ht hψ g, sub_self, zpow_zero, one_mul]

theorem CoreArithmeticNs3226.zmod_lt_of_det_lem_2 (hF : IsMatrixPrimeSumExistsPred) (H : CoreArithmeticNs3226 t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) (hψ : ψ.ArtinGaloisNs846 t) (g : SL(2, ℤ)) (τ₁ : ℍ) :
    ∃ Y : ℝ, ∀ τ₂ : ℍ, Y < τ₂.im →
      discrDef_4 c ψ m₀ N₀ (g • τ₁) τ₂ = discrDef_4 c (ψ * g.1.map ((↑) : ℤ → ZMod p)) m₀ N₀ τ₁ τ₂ := by
  have h_step_hyp_63120 : (ψ * g.1.map ((↑) : ℤ → ZMod p)).ArtinGaloisNs846 t := by
    exact hψ.right (by simp [det_eq_of_matrix_lem_46])
  have hadj : g.1.map ((↑) : ℤ → ZMod p) * (ψ * g.1.map ((↑) : ℤ → ZMod p)).matrix_linear_eq_of_matrix_lem_2 =
      ψ.matrix_linear_eq_of_matrix_lem_2 := by
    rw [CoreArithmeticNs30.submodule_det_ne_zero_lem, CoreArithmeticNs30.matrix_linear_eq_lem_13380, mul_adjugate, det_eq_of_matrix_lem_46, one_smul, CoreArithmeticNs30.matrix_linear_eq_lem_92]
  obtain ⟨Y, hY⟩ := H.zmod_lt_of_det_lem_6 hF hp ht (det_exp_prime_eq_lem h_step_hyp_63120) g τ₁
  refine ⟨Y, fun τ₂ hτ₂ => ?_⟩
  have h := hY τ₂ hτ₂
  rw [hadj] at h
  rw [H.core_arithmetic_eq_of_det_lem_12 hF hψ, h, ← H.core_arithmetic_eq_of_det_lem_12 hF h_step_hyp_63120]

end AbelianHeightsNs304.E

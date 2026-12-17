module

public import Proofs.Matrix.MatrixDetRingHom25
public import Proofs.Matrix.MatrixZmodPrimeEq20
public import Proofs.Matrix.MatrixDetZmod11
public import Proofs.Matrix.MatrixDetSubmoduleEq17
import Proofs.Topology.ComplexFilterEq

@[expose] public section

namespace AuxNs3512.E
open AuxNs3019 hiding auxDef_10244 AuxNs5506 auxDef_3239 zmodComplexFinsetDef_3 zmodComplexLogDef zmodComplexLogDef_2 zmodFinsetSumDef complexExpDef_6 complexExpDef_4
  finsetSumDef_80 complexDef_141 auxDef_4210 auxDef_5660 zmodFinsetProdDef_2 zmodComplexSumDef_6 auxDef_5051 aux_sym_1679 AuxNs4997

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold Modular

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : auxDef_10244 p}
  {F : AuxStruct7 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : AuxStruct7 p}

private lemma det_eq_lem_14 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := ((Int.castRingHom (ZMod p)).map_det g.1).symm
  simpa using h

private lemma zmod_lem_11 (g : SL(2, ℤ)) (hψ : ψ.AuxStruct101 t) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).AuxStruct101 t := by
  exact hψ.aux_sym_120 g

private lemma aux_lem_3256 (hψ : ψ.AuxStruct101 t) : ψ.aux_decl_64.AuxStruct101 t := by
  exact hψ.aux_decl_76

omit [Fact p.Prime] in
private lemma norm_exp_eq_lem_3 (τ : ℍ) : ‖qParam p τ‖ = Real.exp (-2 * π * τ.im / p) := by
  rw [norm_qParam, coe_im]

private lemma aux_ne_zero_lem_752 (c : auxDef_10244 p) (ψ : AuxStruct7 p) (m₀ : ℕ) {τ₁ τ₂ : ℍ}
    (h : ∀ a d : ℕ, 1 ≤ a → a ≤ m₀ → 1 ≤ d → d ≤ m₀ → (d : ℝ) * τ₂.im ≠ a * τ₁.im) :
    zmodComplexFinsetDef_3 c ψ m₀ τ₁ τ₂ ≠ 0 := by
  unfold zmodComplexFinsetDef_3
  refine Finset.prod_ne_zero_iff.mpr fun a ha => Finset.prod_ne_zero_iff.mpr fun d hd =>
    Finset.prod_ne_zero_iff.mpr fun b _ => zpow_ne_zero _ (sub_ne_zero.mpr fun heq => ?_)
  have hn := congrArg norm heq
  rw [norm_mul, norm_pow, norm_pow, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul,
    norm_exp_eq_lem_3, norm_exp_eq_lem_3, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_eq_exp] at hn
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hd₁, hd₂⟩ := Finset.mem_Icc.mp hd
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  apply h a d ha₁ ha₂ hd₁ hd₂
  field_simp at hn
  nlinarith [Real.pi_pos]

private lemma aux_ne_zero_lem_648 (c : auxDef_10244 p) (ψ : AuxStruct7 p) (m₀ N₀ : ℕ) {τ₁ τ₂ : ℍ}
    (hj : aux_sym_10519 τ₁ ≠ aux_sym_10519 τ₂)
    (h : ∀ a d : ℕ, 1 ≤ a → a ≤ m₀ → 1 ≤ d → d ≤ m₀ → (d : ℝ) * τ₂.im ≠ a * τ₁.im) :
    complexDef_141 c ψ m₀ N₀ τ₁ τ₂ ≠ 0 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hS : complexExpDef_6 c ψ m₀ τ₁ τ₂ ≠ 0 := by
    unfold complexExpDef_6
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (qParam_ne_zero _))
      (zpow_ne_zero _ (qParam_ne_zero _))) (aux_ne_zero_lem_752 c ψ m₀ h)) (Complex.exp_ne_zero _)
  unfold complexDef_141
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hS))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) (ne_zero_of_zmod_option_lem_2 _ _))
      (mul_ne_zero (pow_ne_zero _ hp) (ne_zero_of_zmod_option_lem_2 _ _))))
    (zpow_ne_zero _ (sub_ne_zero.mpr hj))

private lemma aux_mem_lem_1178 {τ : ℍ} (aux_sym_8919 : |τ.re| < 1 / 2) (aux_sym_6739 : 1 < τ.im) : τ ∈ 𝒟ᵒ := by
  refine ⟨?_, aux_sym_8919⟩
  rw [Complex.normSq_apply]
  have h0 : (τ : ℂ).im = τ.im := rfl
  rw [h0]
  nlinarith [mul_self_nonneg (τ : ℂ).re]

private lemma aux_ne_lem_110 {w τ : ℍ} (hw : w ∈ 𝒟) (hτ : τ ∈ 𝒟ᵒ) (aux_sym_6739 : w.im < τ.im) :
    aux_sym_10519 w ≠ aux_sym_10519 τ := by
  intro h
  obtain ⟨g, hg⟩ := aux_eq_lem_16227 h.symm
  rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd hτ (hg ▸ hw) with rfl | rfl
  · rw [one_smul] at hg
    rw [hg] at aux_sym_6739
    exact lt_irrefl _ aux_sym_6739
  · rw [ModularGroup.SL_neg_smul, one_smul] at hg
    rw [hg] at aux_sym_6739
    exact lt_irrefl _ aux_sym_6739

private lemma lt_of_complex_dist_lem_2 {z : ℂ} {M : ℝ} (h : dist z ((M + 1 : ℝ) * Complex.I) < 1 / 4) :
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

private lemma eq_of_complex_deriv_lem_15 {f g : ℍ → ℂ}
    (hf : DifferentiableOn ℂ (fun z => f (ofComplex z)) {z | 0 < z.im})
    (hg : DifferentiableOn ℂ (fun z => g (ofComplex z)) {z | 0 < z.im}) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ τ : ℍ, |τ.re| < 1 / 2 → M < τ.im → f τ = g τ) (τ : ℍ) : f τ = g τ := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hz₀ : ((M + 1 : ℝ) * Complex.I) ∈ {z : ℂ | 0 < z.im} := by
    simp only [Set.mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linarith
  have aux_sym_398 : (fun z => f (ofComplex z)) =ᶠ[nhds ((M + 1 : ℝ) * Complex.I)]
      (fun z => g (ofComplex z)) := by
    filter_upwards [Metric.ball_mem_nhds ((M + 1 : ℝ) * Complex.I) (by norm_num : (0 : ℝ) < 1 / 4)]
      with z hz
    obtain ⟨aux_sym_8919, aux_sym_6739⟩ := lt_of_complex_dist_lem_2 hz
    have h_step_18726 : 0 < z.im := by linarith
    rw [ofComplex_apply_of_im_pos h_step_18726]
    exact h _ aux_sym_8919 aux_sym_6739
  have heq := (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hU)
    (convex_halfSpace_im_gt 0).isPreconnected hz₀ aux_sym_398
  have h' := heq (show (τ : ℂ) ∈ {z : ℂ | 0 < z.im} from τ.im_pos)
  simpa only [ofComplex_apply] using h'

private def auxDef_3912 (p : ℕ) : SL(2, ℤ) :=
  ⟨!![1, 0; (p : ℤ), 1], by simp [det_fin_two]⟩

private lemma zmod_eq_lem_41 : (auxDef_3912 p).1.map ((↑) : ℤ → ZMod p) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [auxDef_3912]

private lemma aux_lt_lem_535 (τ : ℍ) (h : 1 < τ.im) :
    (auxDef_3912 p • τ).im < τ.im := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  simp only [auxDef_3912, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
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

private lemma zmod_eq_of_complex_sum_lem (hF : matrixZmodPrimeDef_12) (H : AuxNs5506 t N₀ m₀ c F)
    (ht : t ≠ 0) (hψ : ψ.AuxStruct101 t) (g : SL(2, ℤ)) {A r n : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → aux_sym_540 p} {m : AuxStruct7 p → Fin r → Fin r → aux_sym_540 p}
    {R : AuxStruct7 p → ℍ → ℍ → ℂ} (hn : 0 < n) (hb : ∀ i, AuxNs6518 p A (b i) fun k => β i k)
    (hR : ∀ (ψ : AuxStruct7 p) τ₁ τ₂, ψ.AuxStruct101 t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂)
    (h_step_30175 : ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im →
      aux_sym_10519 τ₁ ≠ aux_sym_10519 τ₂ → R ψ τ₁ τ₂ = complexDef_141 c ψ m₀ N₀ τ₁ τ₂) :
    auxDef_4210 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ = auxDef_4210 c ψ m₀ N₀ := by
  have aux_sym_1930 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h_step_50592 : ∀ (φ : AuxStruct7 p) τ₁ τ₂, φ.AuxStruct101 t →
      R φ τ₁ τ₂ = (n : ℂ)⁻¹ * ∑ i, ∑ i', (m φ i i' : ℂ) * b i τ₁ * b i' τ₂ := by
    intro φ τ₁ τ₂ hφ
    rw [← hR φ τ₁ τ₂ hφ, inv_mul_cancel_left₀ aux_sym_1930]
  have h_step_34884 : ∀ i, DifferentiableOn ℂ (fun z => b i (ofComplex z)) {z | 0 < z.im} :=
    fun i => mdifferentiable_iff.mp (hb i).1
  have hL : ∀ φ : AuxStruct7 p, φ.AuxStruct101 t → ∀ τ₂,
      DifferentiableOn ℂ (fun z => R φ (ofComplex z) τ₂) {z | 0 < z.im} := by
    intro φ hφ τ₂
    simp_rw [h_step_50592 _ _ _ hφ]
    exact DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun i _ =>
      DifferentiableOn.fun_sum fun i' _ => ((h_step_34884 i).const_mul _).mul_const _) _
  have h_step_17170 : ∀ φ : AuxStruct7 p, φ.AuxStruct101 t → ∀ τ₁,
      DifferentiableOn ℂ (fun z => R φ τ₁ (ofComplex z)) {z | 0 < z.im} := by
    intro φ hφ τ₁
    simp_rw [h_step_50592 _ _ _ hφ]
    exact DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun i _ =>
      DifferentiableOn.fun_sum fun i' _ => (h_step_34884 i').const_mul _) _
  have hinv : ∀ φ : AuxStruct7 p, φ.AuxStruct101 t → ∀ τ₁ τ₂, R φ (auxDef_3912 p • τ₁) τ₂ = R φ τ₁ τ₂ := by
    intro φ hφ τ₁
    obtain ⟨C, hC⟩ := h_step_30175 φ hφ
    obtain ⟨Y, hY⟩ := H.zmod_lt_lem_7 ht (aux_lem_3256 hφ) (auxDef_3912 p) τ₁
    obtain ⟨h', hw⟩ := ModularGroup.exists_smul_mem_fd τ₁
    refine eq_of_complex_deriv_lem_15 (h_step_17170 φ hφ _) (h_step_17170 φ hφ τ₁)
      (M := max (max Y 1) (max (|C| / τ₁.im) (max (|C| / (auxDef_3912 p • τ₁).im)
        (h' • τ₁).im))) (le_max_of_le_left (le_max_of_le_right zero_le_one)) ?_
    intro τ₂ aux_sym_8919 aux_sym_6739
    simp only [max_lt_iff] at aux_sym_6739
    obtain ⟨⟨hY', h1⟩, aux_sym_9197, aux_sym_2752, hw'⟩ := aux_sym_6739
    have hj : aux_sym_10519 τ₁ ≠ aux_sym_10519 τ₂ := by
      rw [← aux_eq_lem_5892 h' τ₁]
      exact aux_ne_lem_110 hw (aux_mem_lem_1178 aux_sym_8919 h1) hw'
    have h_step_52441 : aux_sym_10519 (auxDef_3912 p • τ₁) ≠ aux_sym_10519 τ₂ := by
      rw [aux_eq_lem_5892]
      exact hj
    have h_step_48674 : C < τ₁.im * τ₂.im := by
      have := (div_lt_iff₀ τ₁.im_pos).mp aux_sym_9197
      nlinarith [le_abs_self C]
    have h_step_55722 : C < (auxDef_3912 p • τ₁).im * τ₂.im := by
      have := (div_lt_iff₀ (auxDef_3912 p • τ₁).im_pos).mp aux_sym_2752
      nlinarith [le_abs_self C]
    have e := hY τ₂ hY'
    rw [zmod_eq_lem_41, AuxStruct7.aux_eq_lem_115, sub_self, zpow_zero, one_mul] at e
    rw [hC _ _ h_step_55722 h_step_52441, hC _ _ h_step_48674 hj, H.aux_eq_lem_5548 hF hφ _ τ₂, H.aux_eq_lem_5548 hF hφ τ₁ τ₂, e]
  rw [← sub_eq_zero]
  by_contra hk
  set K := auxDef_4210 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ - auxDef_4210 c ψ m₀ N₀ with hK
  have h_step_13064 := zmod_lem_11 g hψ
  let τ₂ : ℍ := UpperHalfPlane.mk (2 * Complex.I) (by simp)
  have h_step_12504 : τ₂.im = 2 := by
    change (2 * Complex.I).im = 2
    simp
  have hτ₂ : τ₂ ∈ 𝒟ᵒ := by
    refine aux_mem_lem_1178 ?_ (by rw [h_step_12504]; norm_num)
    change |(2 * Complex.I).re| < 1 / 2
    norm_num
  obtain ⟨C₁, hC₁⟩ := h_step_30175 ψ hψ
  obtain ⟨C₂, hC₂⟩ := h_step_30175 _ h_step_13064
  obtain ⟨Y, hY⟩ := H.zmod_lt_lem_7 ht hψ g τ₂
  have hm₀ : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg m₀
  set M : ℝ := max (max Y (2 * (m₀ + 1) + 2)) (max (|C₁| / 2) (|C₂| / (g • τ₂).im)) with hM
  have aux_sym_7333 : 0 ≤ M := le_max_of_le_left (le_max_of_le_right (by linarith))
  have h_step_52168 : ∀ τ₁ : ℍ, |τ₁.re| < 1 / 2 → M < τ₁.im → aux_sym_10519 τ₁ ≠ aux_sym_10519 τ₂ ∧
      C₁ < τ₁.im * τ₂.im ∧ C₂ < τ₁.im * (g • τ₂).im ∧ Y < τ₁.im ∧ 2 * (m₀ + 1) + 2 < τ₁.im := by
    intro τ₁ aux_sym_8919 aux_sym_6739
    simp only [hM, max_lt_iff] at aux_sym_6739
    obtain ⟨⟨hY', h_step_34892⟩, hc1, aux_sym_514⟩ := aux_sym_6739
    refine ⟨Ne.symm (aux_ne_lem_110 (ModularGroup.fdo_subset_fd hτ₂)
      (aux_mem_lem_1178 aux_sym_8919 (by linarith)) (by rw [h_step_12504]; linarith)), ?_, ?_, hY', h_step_34892⟩
    · rw [h_step_12504]
      have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hc1
      nlinarith [le_abs_self C₁]
    · have := (div_lt_iff₀ (g • τ₂).im_pos).mp aux_sym_514
      nlinarith [le_abs_self C₂]
  have hreg : ∀ τ₁ : ℍ, |τ₁.re| < 1 / 2 → M < τ₁.im →
      R (g.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g • τ₂) = qParam p τ₁ ^ K * R ψ τ₁ τ₂ := by
    intro τ₁ aux_sym_8919 aux_sym_6739
    obtain ⟨hj, hc1, aux_sym_514, hY', -⟩ := h_step_52168 τ₁ aux_sym_8919 aux_sym_6739
    have h_step_52986 : aux_sym_10519 τ₁ ≠ aux_sym_10519 (g • τ₂) := by
      rw [aux_eq_lem_5892]
      exact hj
    rw [hC₂ _ _ aux_sym_514 h_step_52986, hC₁ _ _ hc1 hj, hY τ₁ hY']
  have hq : DifferentiableOn ℂ (fun z => qParam p (ofComplex z : ℂ) ^ K * R ψ (ofComplex z) τ₂)
      {z | 0 < z.im} := by
    refine DifferentiableOn.mul ?_ (hL ψ hψ τ₂)
    refine DifferentiableOn.congr (f := fun z => qParam p z ^ K) ?_ ?_
    · intro z _
      exact ((differentiable_qParam z).zpow (Or.inl (qParam_ne_zero z))).differentiableWithinAt
    · intro z hz
      simp only [ofComplex_apply_of_im_pos hz]
  have aux_sym_3246 := eq_of_complex_deriv_lem_15 (hL _ h_step_13064 (g • τ₂)) hq aux_sym_7333 hreg
  let τ₀ : ℍ := UpperHalfPlane.mk ((M + 3 : ℝ) * Complex.I) (by simp; linarith)
  have h_step_41227 : τ₀.im = M + 3 := by
    change (((M + 3 : ℝ) : ℂ) * Complex.I).im = M + 3
    simp
  have h_step_19370 : |τ₀.re| < 1 / 2 := by
    change |(((M + 3 : ℝ) : ℂ) * Complex.I).re| < 1 / 2
    simp
  obtain ⟨aux_sym_1391, hc₀, -, -, h_step_53522⟩ := h_step_52168 τ₀ h_step_19370 (by rw [h_step_41227]; linarith)
  have e₁ := aux_sym_3246 (auxDef_3912 p • τ₀)
  rw [hinv _ h_step_13064, hinv _ hψ, hreg τ₀ h_step_19370 (by rw [h_step_41227]; linarith)] at e₁
  have aux_sym_8036 : R ψ τ₀ τ₂ ≠ 0 := by
    rw [hC₁ _ _ hc₀ aux_sym_1391]
    refine aux_ne_zero_lem_648 c ψ m₀ N₀ aux_sym_1391 fun a d ha₁ _ _ hd₂ heq => ?_
    rw [h_step_12504] at heq
    have ha : (1 : ℝ) ≤ a := by exact_mod_cast ha₁
    have hd : (d : ℝ) ≤ m₀ := by exact_mod_cast hd₂
    nlinarith [τ₀.im_pos]
  have h_step_12378 := congrArg norm (mul_right_cancel₀ aux_sym_8036 e₁)
  rw [norm_zpow, norm_zpow, norm_exp_eq_lem_3, norm_exp_eq_lem_3,
    zpow_left_inj₀ (Real.exp_pos _).le (Real.exp_pos _).le hk, Real.exp_eq_exp] at h_step_12378
  have hlt := aux_lt_lem_535 (p := p) τ₀ (by rw [h_step_41227]; linarith)
  have hp' : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  field_simp at h_step_12378
  nlinarith [mul_lt_mul_of_pos_left hlt Real.pi_pos]

theorem AuxNs5506.zmod_eq_lem_87 (hF : matrixZmodPrimeDef_12) (H : AuxNs5506 t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) (hψ : ψ.AuxStruct101 t) (g : SL(2, ℤ)) :
    auxDef_4210 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ = auxDef_4210 c ψ m₀ N₀ := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ x : AuxStruct7 p × Fin 2, (auxDef_5660 x.2 c x.1 m₀ N₀).toNat ≤ A :=
    ⟨Finset.univ.sup fun x : AuxStruct7 p × Fin 2 => (auxDef_5660 x.2 c x.1 m₀ N₀).toNat,
      fun x => Finset.le_sup (f := fun x : AuxStruct7 p × Fin 2 => (auxDef_5660 x.2 c x.1 m₀ N₀).toNat)
        (Finset.mem_univ x)⟩
  have hA' : ∀ φ : AuxStruct7 p, φ.AuxStruct101 t → ∀ k, auxDef_5660 k c φ m₀ N₀ ≤ A := fun φ _ k =>
    (Int.self_le_toNat _).trans (Nat.cast_le.mpr (hA (φ, k)))
  obtain ⟨r, b, β, n, m, R, hn, hb, hR, h_step_30175⟩ := H.complex_sum_lem_15 hF hp ht hA'
  exact zmod_eq_of_complex_sum_lem hF H ht hψ g hn hb hR h_step_30175

theorem AuxNs5506.zmod_lt_lem_9 (hF : matrixZmodPrimeDef_12) (H : AuxNs5506 t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) (hψ : ψ.AuxStruct101 t) (g : SL(2, ℤ)) (τ₂ : ℍ) :
    ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      complexDef_141 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ τ₁ (g • τ₂) = complexDef_141 c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := H.zmod_lt_lem_7 ht hψ g τ₂
  refine ⟨Y, fun τ₁ hτ₁ => ?_⟩
  rw [hY τ₁ hτ₁, H.zmod_eq_lem_87 hF hp ht hψ g, sub_self, zpow_zero, one_mul]

theorem AuxNs5506.zmod_lt_lem_3 (hF : matrixZmodPrimeDef_12) (H : AuxNs5506 t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) (hψ : ψ.AuxStruct101 t) (g : SL(2, ℤ)) (τ₁ : ℍ) :
    ∃ Y : ℝ, ∀ τ₂ : ℍ, Y < τ₂.im →
      complexDef_141 c ψ m₀ N₀ (g • τ₁) τ₂ = complexDef_141 c (ψ * g.1.map ((↑) : ℤ → ZMod p)) m₀ N₀ τ₁ τ₂ := by
  have h_step_55898 : (ψ * g.1.map ((↑) : ℤ → ZMod p)).AuxStruct101 t := by
    exact hψ.right (by simp [det_eq_lem_14])
  have hadj : g.1.map ((↑) : ℤ → ZMod p) * (ψ * g.1.map ((↑) : ℤ → ZMod p)).aux_decl_64 =
      ψ.aux_decl_64 := by
    rw [AuxStruct7.matrix_eq_lem_8, AuxStruct7.aux_eq_lem_15848, mul_adjugate, det_eq_lem_14, one_smul, AuxStruct7.aux_eq_lem_115]
  obtain ⟨Y, hY⟩ := H.zmod_lt_lem_9 hF hp ht (aux_lem_3256 h_step_55898) g τ₁
  refine ⟨Y, fun τ₂ hτ₂ => ?_⟩
  have h := hY τ₂ hτ₂
  rw [hadj] at h
  rw [H.aux_eq_lem_5548 hF hψ, h, ← H.aux_eq_lem_5548 hF h_step_55898]

end AuxNs3512.E

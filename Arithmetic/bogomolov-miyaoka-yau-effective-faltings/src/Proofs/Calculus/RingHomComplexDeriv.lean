import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs2190

open AuxNs5459 Complex
open scoped ComplexConjugate ContDiff

section Linear
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def aux_decl_102 (L : E →L[ℝ] ℂ) (v : E) : ℂ := (L v - I * L (I • v)) / 2

def aux_sym_3228 (L : E →L[ℝ] ℂ) (v : E) : ℂ := (L v + I * L (I • v)) / 2

theorem eq_of_complex_lem_384 (c : ℂ) (v : E) : c • v = c.re • v + c.im • (I • v) := by
  conv_lhs => rw [← Complex.re_add_im c]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

theorem aux_eq_lem_11470 (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) :
    L (c • v) = c.re * L v + c.im * L (I • v) := by
  rw [eq_of_complex_lem_384, map_add, L.map_smul, L.map_smul, Complex.real_smul, Complex.real_smul]

theorem eq_of_complex_lem_700 (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) :
    L (I • c • v) = c.re * L (I • v) - c.im * L v := by
  rw [smul_comm I c v, aux_eq_lem_11470, smul_smul, I_mul_I, neg_smul, one_smul, map_neg]
  ring

theorem eq_of_complex_lem_138 (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) : aux_decl_102 L (c • v) = c * aux_decl_102 L v := by
  unfold aux_decl_102
  rw [eq_of_complex_lem_700, aux_eq_lem_11470]
  have hc : c = c.re + c.im * I := (Complex.re_add_im c).symm
  linear_combination (-((L v - I * L (I • v)) / 2)) * hc + (c.im * L (I • v) / 2) * I_sq

theorem aux_lem_10038 (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) : aux_sym_3228 L (c • v) = conj c * aux_sym_3228 L v := by
  unfold aux_sym_3228
  rw [eq_of_complex_lem_700, aux_eq_lem_11470]
  have hc : conj c = c.re - c.im * I := by apply Complex.ext <;> simp
  linear_combination (-((L v + I * L (I • v)) / 2)) * hc + (c.im * L (I • v) / 2) * I_sq

theorem sum_eq_of_complex_finset_lem_12 {ι : Type} (s : Finset ι) (L : E →L[ℝ] ℂ) (w : ι → E) :
    aux_decl_102 L (∑ i ∈ s, w i) = ∑ i ∈ s, aux_decl_102 L (w i) := by
  unfold aux_decl_102
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]

theorem sum_eq_of_complex_finset_lem_4 {ι : Type} (s : Finset ι) (L : E →L[ℝ] ℂ) (w : ι → E) :
    aux_sym_3228 L (∑ i ∈ s, w i) = ∑ i ∈ s, aux_sym_3228 L (w i) := by
  unfold aux_sym_3228
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]

theorem complex_deriv_eq_lem_6 (f : E → ℝ) (y : E) :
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

theorem aux_decl_758 (v : AuxStruct22 n) : v = ∑ j, v j • aux_decl_1015 j := by
  ext k
  simp [aux_decl_1015, Pi.single_apply]

theorem aux_sym_313 (g : AuxStruct22 n → ℂ) (y v : AuxStruct22 n) :
    aux_sym_310 g y v = ∑ j, v j * aux_sym_310 g y (aux_decl_1015 j) ∧ aux_sym_1609 g y v = aux_sym_352 (aux_sym_5438 g y) v := by
  constructor
  · show aux_decl_102 (fderiv ℝ g y) v = ∑ j, v j * aux_decl_102 (fderiv ℝ g y) (aux_decl_1015 j)
    conv_lhs => rw [aux_decl_758 v]
    rw [sum_eq_of_complex_finset_lem_12]
    exact Finset.sum_congr rfl fun j _ => eq_of_complex_lem_138 _ _ _
  · show aux_sym_3228 (fderiv ℝ g y) v = ∑ j, aux_sym_3228 (fderiv ℝ g y) (aux_decl_1015 j) * conj (v j)
    conv_lhs => rw [aux_decl_758 v]
    rw [sum_eq_of_complex_finset_lem_4]
    exact Finset.sum_congr rfl fun j _ => by rw [aux_lem_10038, mul_comm]

theorem star (g : AuxStruct22 n → ℂ) (y v : AuxStruct22 n) :
    aux_sym_310 (fun z => conj (g z)) y v = conj (aux_sym_1609 g y v) ∧
      aux_sym_1609 (fun z => conj (g z)) y v = conj (aux_sym_310 g y v) := by
  have e : (fun z => conj (g z)) = ⇑conjCLE ∘ g := by funext z; simp
  have hfd : fderiv ℝ (fun z => conj (g z)) y = (conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ g y) := by
    rw [e, ContinuousLinearEquiv.comp_fderiv]
  simp only [aux_sym_310, aux_sym_1609, hfd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, map_div₀, map_add, map_sub, map_mul, conj_I, map_ofNat]
  constructor <;> ring

theorem ring (f g : AuxStruct22 n → ℂ) (y v : AuxStruct22 n) (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) :
    aux_sym_310 (fun z => f z + g z) y v = aux_sym_310 f y v + aux_sym_310 g y v ∧
      aux_sym_1609 (fun z => f z + g z) y v = aux_sym_1609 f y v + aux_sym_1609 g y v ∧
      aux_sym_310 (fun z => f z - g z) y v = aux_sym_310 f y v - aux_sym_310 g y v ∧
      aux_sym_1609 (fun z => f z - g z) y v = aux_sym_1609 f y v - aux_sym_1609 g y v ∧
      aux_sym_310 (fun z => f z * g z) y v = f y * aux_sym_310 g y v + aux_sym_310 f y v * g y ∧
      aux_sym_1609 (fun z => f z * g z) y v = f y * aux_sym_1609 g y v + aux_sym_1609 f y v * g y := by
  have ha : fderiv ℝ (fun z => f z + g z) y = fderiv ℝ f y + fderiv ℝ g y := fderiv_add hf hg
  have hs : fderiv ℝ (fun z => f z - g z) y = fderiv ℝ f y - fderiv ℝ g y := fderiv_sub hf hg
  have hm : fderiv ℝ (fun z => f z * g z) y = f y • fderiv ℝ g y + g y • fderiv ℝ f y :=
    fderiv_mul hf hg
  simp only [aux_sym_310, aux_sym_1609, ha, hs, hm, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem deriv_iff_of_complex_lem (g : AuxStruct22 n → ℂ) (y : AuxStruct22 n) :
    aux_sym_5438 g y = 0 ↔ ∀ v, fderiv ℝ g y (I • v) = I * fderiv ℝ g y v := by
  constructor
  · intro h v
    have h1 : aux_sym_1609 g y v = 0 := by
      rw [(aux_sym_313 g y v).2, h]
      simp [aux_sym_352]
    simp only [aux_sym_1609] at h1
    linear_combination (-2 * I) * h1 + fderiv ℝ g y (I • v) * I_sq
  · intro h
    funext j
    simp only [aux_sym_5438, aux_sym_1609, h, Pi.zero_apply]
    linear_combination (fderiv ℝ g y (aux_decl_1015 j) / 2) * I_sq

theorem aux_sym_5811 (g : AuxStruct22 n → ℂ) (y : AuxStruct22 n) (hg : DifferentiableAt ℝ g y) :
    DifferentiableAt ℂ g y ↔ aux_sym_5438 g y = 0 := by
  rw [differentiableAt_iff_restrictScalars ℝ hg, deriv_iff_of_complex_lem]
  constructor
  · rintro ⟨g', hg'⟩ v
    rw [← hg']
    simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  · intro h
    have aux_sym_4595 : ∀ (c : ℂ) (v : AuxStruct22 n),
        fderiv ℝ g y (c • v) = (RingHom.id ℂ) c • fderiv ℝ g y v := by
      intro c v
      simp only [RingHom.id_apply, smul_eq_mul]
      rw [aux_eq_lem_11470, h]
      have hc : c = c.re + c.im * I := (Complex.re_add_im c).symm
      linear_combination (-(fderiv ℝ g y v)) * hc
    let g' : AuxStruct22 n →L[ℂ] ℂ :=
      { toFun := fderiv ℝ g y
        map_add' := (fderiv ℝ g y).map_add
        map_smul' := aux_sym_4595
        cont := (fderiv ℝ g y).continuous }
    exact ⟨g', by ext v; rfl⟩

theorem aux_decl_49 (h : ℂ → ℂ) (l : AuxStruct22 n → ℂ) (y v : AuxStruct22 n) (hh : DifferentiableAt ℝ h (l y))
    (hl : DifferentiableAt ℂ l y) :
    aux_sym_1609 (fun z => h (l z)) y v = aux_sym_1609 h (l y) 1 * conj (fderiv ℂ l y v) := by
  have h_step_35672 : DifferentiableAt ℝ l y := hl.restrictScalars ℝ
  have hc : fderiv ℝ (fun z => h (l z)) y = (fderiv ℝ h (l y)).comp (fderiv ℝ l y) :=
    fderiv_comp y hh h_step_35672
  have hr : fderiv ℝ l y = (fderiv ℂ l y).restrictScalars ℝ := hl.fderiv_restrictScalars ℝ
  have h1 : fderiv ℝ l y v = fderiv ℂ l y v := by rw [hr]; rfl
  have h2 : fderiv ℝ l y (I • v) = I * fderiv ℂ l y v := by
    rw [hr, ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  have h3 : aux_sym_1609 (fun z => h (l z)) y v = aux_sym_3228 (fderiv ℝ h (l y)) (fderiv ℂ l y v) := by
    simp only [aux_sym_1609, aux_sym_3228, hc, ContinuousLinearMap.comp_apply, h1, h2, smul_eq_mul]
  have h4 := aux_lem_10038 (fderiv ℝ h (l y)) (fderiv ℂ l y v) 1
  simp only [smul_eq_mul, mul_one] at h4
  rw [h3, h4, mul_comm]
  rfl

theorem aux_lem_29 (χ : ℝ → ℝ) (f : AuxStruct22 n → ℝ) (y v : AuxStruct22 n) (hf : DifferentiableAt ℝ f y)
    (hχ : DifferentiableAt ℝ χ (f y)) :
    complexDef_197 (fun z => χ (f z)) y v = (deriv χ (f y) : ℝ) * complexDef_197 f y v := by
  have hd : fderiv ℝ (fun z => χ (f z)) y = deriv χ (f y) • fderiv ℝ f y :=
    (hχ.hasDerivAt.comp_hasFDerivAt y hf.hasFDerivAt).fderiv
  simp only [complexDef_197, aux_sym_310, complex_deriv_eq_lem_6, hd, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, ofRealCLM_apply, ofReal_mul]
  ring

theorem deriv_norm_le_lem_11 (f : AuxStruct22 n → ℝ) (y v : AuxStruct22 n) :
    ‖complexDef_197 f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
  set D := fderiv ℝ f y
  have ha : |D v| ≤ ‖D‖ * ‖v‖ := by simpa [Real.norm_eq_abs] using D.le_opNorm v
  have hb : |D (I • v)| ≤ ‖D‖ * ‖v‖ := by
    have h := D.le_opNorm (I • v)
    rwa [norm_smul, Complex.norm_I, one_mul, Real.norm_eq_abs] at h
  have e : complexDef_197 f y v = ((D v : ℂ) - I * (D (I • v) : ℂ)) / 2 := by
    simp only [complexDef_197, aux_sym_310, complex_deriv_eq_lem_6, ContinuousLinearMap.comp_apply, ofRealCLM_apply, D]
  rw [e, norm_div]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have h3 : ‖(D v : ℂ) - I * (D (I • v) : ℂ)‖ ≤ |D v| + |D (I • v)| := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

theorem norm_le_lem_87 (v a : AuxStruct22 n) : ‖aux_sym_352 v a‖ ^ 2 ≤ aux_sym_1914 v * aux_sym_1914 a := by
  unfold aux_sym_352 aux_sym_1914
  have h1 : ‖∑ j, v j * conj (a j)‖ ≤ ∑ j, ‖v j‖ * ‖a j‖ :=
    (norm_sum_le _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [norm_mul, Complex.norm_conj]))
  calc ‖∑ j, v j * conj (a j)‖ ^ 2 ≤ (∑ j, ‖v j‖ * ‖a j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem norm_le_lem_27 (v : AuxStruct22 n) : ‖v‖ ^ 2 ≤ aux_sym_1914 v := by
  have hs : 0 ≤ aux_sym_1914 v := Finset.sum_nonneg fun j _ => by positivity
  have h : ‖v‖ ≤ Real.sqrt (aux_sym_1914 v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ j)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (aux_sym_1914 v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = aux_sym_1914 v := Real.sq_sqrt hs

theorem norm_le_lem_36 (v : AuxStruct22 n) : aux_sym_1914 v ≤ n * ‖v‖ ^ 2 := by
  calc aux_sym_1914 v = ∑ j, ‖v j‖ ^ 2 := rfl
    _ ≤ ∑ _j : Fin n, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v j) 2
    _ = n * ‖v‖ ^ 2 := by simp

theorem aux_lem_163 (g : AuxStruct22 n → ℂ) (y v : AuxStruct22 n) (hg : ContDiffAt ℝ ∞ g y) :
    ContDiffAt ℝ ∞ (fun z => aux_sym_310 g z v) y ∧ ContDiffAt ℝ ∞ (fun z => aux_sym_1609 g z v) y := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ g) y := hg.fderiv_right (m := ∞) (by simp)
  have h1 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ g z v) y := hd.clm_apply contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ g z (I • v)) y := hd.clm_apply contDiffAt_const
  exact ⟨(h1.sub (contDiffAt_const.mul h2)).div_const 2,
    (h1.add (contDiffAt_const.mul h2)).div_const 2⟩

end AuxNs2190

theorem AuxNs2190 : ComplexDerivNormStruct where
  coords := fun _ g y v => AuxNs2190.aux_sym_313 g y v
  star := fun _ g y v => AuxNs2190.star g y v
  ring := fun _ f g y v hf hg => AuxNs2190.ring f g y v hf hg
  aux_sym_5811 := fun _ g y hg => AuxNs2190.aux_sym_5811 g y hg
  chain := fun _ h l y v hh hl => AuxNs2190.aux_decl_49 h l y v hh hl
  real := fun _ χ f y v hf hχ => AuxNs2190.aux_lem_29 χ f y v hf hχ
  bound := fun _ f y v a => ⟨AuxNs2190.deriv_norm_le_lem_11 f y v, AuxNs2190.norm_le_lem_87 v a,
    AuxNs2190.norm_le_lem_27 v, AuxNs2190.norm_le_lem_36 v⟩
  smooth := fun _ g y v hg => AuxNs2190.aux_lem_163 g y v hg

end aux_sym_5167.aux_sym_7962.AuxNs289

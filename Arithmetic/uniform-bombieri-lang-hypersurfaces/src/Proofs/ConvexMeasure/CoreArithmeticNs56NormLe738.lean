import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56
open Hyperbolic (matrixNormSumDef)

private theorem norm_le_lem_738 {E : Type} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E] (q : E → ℝ)
    (supp_deg_mem_lem : ∀ v (c : ℂ), q (c • v) = ‖c‖ * q v) (matrix_linear_le_lem_250 : ∀ v w, q (v + w) ≤ q v + q w)
    (h_step_hyp_50860 : ∀ v, q v = 0 → v = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v i, ‖(Module.finBasis ℂ E).equivFun v i‖ ≤ K * q v := by
  have h_coeff_ne_zero_hyp_32 : q 0 = 0 := by simpa using supp_deg_mem_lem 0 0
  have polynomial_rings_eq_lem_1442 : ∀ v, 0 ≤ q v := by
    intro v
    have h2 := supp_deg_mem_lem v (-1)
    have h3 := matrix_linear_le_lem_250 v ((-1 : ℂ) • v)
    simp only [neg_smul, one_smul, add_neg_cancel, norm_neg, norm_one, one_mul] at h2 h3
    linarith
  let _ : Norm E := ⟨q⟩
  have core : NormedSpace.Core ℂ E :=
    { norm_nonneg := polynomial_rings_eq_lem_1442
      norm_smul := fun c v => supp_deg_mem_lem v c
      norm_triangle := matrix_linear_le_lem_250
      norm_eq_zero_iff := fun v => ⟨h_step_hyp_50860 v, fun h => by
        subst h
        exact h_coeff_ne_zero_hyp_32⟩ }
  let _ : NormedAddCommGroup E := NormedAddCommGroup.ofCore core
  let _ : NormedSpace ℂ E := NormedSpace.ofCore core
  let L : E →L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    ⟨(Module.finBasis ℂ E).equivFun.toLinearMap, LinearMap.continuous_of_finiteDimensional _⟩
  exact ⟨‖L‖, norm_nonneg _, fun v i => (norm_le_pi_norm (L v) i).trans (L.le_opNorm v)⟩

private theorem norm_exists_of_submodule_lem_12 {X : Type} (V : Submodule ℂ (X → ℂ)) [Module.Finite ℂ V]
    (q : (X → ℂ) → ℝ) (supp_deg_mem_lem : ∀ f ∈ V, ∀ c : ℂ, q (c • f) = ‖c‖ * q f)
    (matrix_linear_le_lem_250 : ∀ f ∈ V, ∀ g ∈ V, q (f + g) ≤ q f + q g) (h_step_hyp_50860 : ∀ f ∈ V, q f = 0 → f = 0) :
    ∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, W i ∈ V) ∧ ∀ f ∈ V, ∀ x, ‖f x‖ ^ 2 ≤ q f ^ 2 * cont_measurable_norm_eq_lem W x := by
  let b := Module.finBasis ℂ V
  obtain ⟨K, hK, hc0⟩ := norm_le_lem_738 (fun v : V => q v) (fun v c => supp_deg_mem_lem v v.2 c)
    (fun v w => matrix_linear_le_lem_250 v v.2 w w.2) (fun v core_arithmetic_eq_lem_15176 => Subtype.ext (h_step_hyp_50860 v v.2 core_arithmetic_eq_lem_15176))
  refine ⟨Module.finrank ℂ V, fun i => ((Real.sqrt (Module.finrank ℂ V) * K : ℝ) : ℂ) • (b i : X → ℂ),
    fun i => V.smul_mem _ (b i).2, ?_⟩
  intro f hf x
  set v : V := ⟨f, hf⟩
  have hc : ∀ i, ‖b.equivFun v i‖ ≤ K * q f := fun i => hc0 v i
  have hfx : f x = ∑ i, b.equivFun v i * (b i : X → ℂ) x := by
    have := congrArg (fun w : V => (w : X → ℂ) x) (b.sum_equivFun v)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have h1 : ‖f x‖ ≤ K * q f * ∑ i, ‖(b i : X → ℂ) x‖ := by
    rw [hfx, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)
  have h2 : (∑ i, ‖(b i : X → ℂ) x‖) ^ 2 ≤ Module.finrank ℂ V * ∑ i, ‖(b i : X → ℂ) x‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖(b i : X → ℂ) x‖)
  have h3 : Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem (fun i => ((Real.sqrt (Module.finrank ℂ V) * K : ℝ) : ℂ) • (b i : X → ℂ)) x =
      Module.finrank ℂ V * K ^ 2 * ∑ i, ‖(b i : X → ℂ) x‖ ^ 2 := by
    unfold Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem matrixNormSumDef
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.mul_sum]
  rw [h3]
  calc ‖f x‖ ^ 2 ≤ (K * q f * ∑ i, ‖(b i : X → ℂ) x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (K * q f) ^ 2 * (∑ i, ‖(b i : X → ℂ) x‖) ^ 2 := by ring
    _ ≤ (K * q f) ^ 2 * (Module.finrank ℂ V * ∑ i, ‖(b i : X → ℂ) x‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = q f ^ 2 * (Module.finrank ℂ V * K ^ 2 * ∑ i, ‖(b i : X → ℂ) x‖ ^ 2) := by ring

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def expSqrtNormDef (U : MatrixLinearNs626 X n) (φ : X → ℝ) (f : X → ℂ) : ℝ :=
  Real.sqrt (U.mass_2 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z))).toReal

omit [TopologicalSpace X] in
private theorem matrix_linear_eq_lem_2422 (U : MatrixLinearNs626 X n) (a : ℝ≥0∞) (ha : a ≠ ⊤) (g : X → ℝ≥0∞) :
    U.mass_2 (fun x => a * g x) = a * U.mass_2 g := by
  unfold MatrixLinearNs626.mass_2
  simp_rw [ENNReal.tsum_mul_left]
  exact lintegral_const_mul' a _ ha

omit [TopologicalSpace X] in
private theorem exp_norm_eq_lem_8 (f : X → ℂ) (φ : X → ℝ) (z : X) :
    ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z)) = ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-φ z)) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem exp_eq_lem_94 (a t : ℝ) (ha : 0 ≤ a) :
    ENNReal.ofReal (a * Real.exp (-t / 2)) ^ (2 : ℝ) = ENNReal.ofReal (a ^ 2 * Real.exp (-t)) := by
  rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), mul_pow, ← Real.exp_nat_mul]
  congr 3
  push_cast
  ring

private theorem norm_eq_zero_lem_20 (hL : CoreArithmeticNs134) (U : MatrixLinearNs626 X n) (φ : X → ℝ) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (hφ : U.ConvexMeasureAlgebraNs φ) :
    (∀ f ∈ U.matrix_linear_eventually_lem_2 φ, ∀ c : ℂ, expSqrtNormDef U φ (c • f) = ‖c‖ * expSqrtNormDef U φ f) ∧
    (∀ f ∈ U.matrix_linear_eventually_lem_2 φ, ∀ g ∈ U.matrix_linear_eventually_lem_2 φ, expSqrtNormDef U φ (f + g) ≤ expSqrtNormDef U φ f + expSqrtNormDef U φ g) ∧
    ∀ f ∈ U.matrix_linear_eventually_lem_2 φ, expSqrtNormDef U φ f = 0 → f = 0 := by
  have hφc : ContinuousOn φ U.Ω := ((hL.matrix_linear_prop_of_norm_lem_16 n X U hU).2.2.2.2.2.2.2.2 φ hφ).1
  have hcont : ∀ f, U.ComplexAnalyticNs154 f → ContinuousOn f U.Ω := (hL.deriv_sum_eq_of_analytic_lem n X U hU).2.2.2.2.2.1
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, hpos, hμ⟩ := (hL.mass n X U hU).1.2.2.2
  have key : ∀ h : X → ℂ, ContinuousOn h U.Ω →
      Continuous (fun x : U.Ω => ‖h x‖ ^ 2 * Real.exp (-φ x)) ∧
      U.mass_2 (fun z => ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z))) =
        ∫⁻ x : U.Ω, ENNReal.ofReal (‖h x‖ ^ 2 * Real.exp (-φ x)) ∂μ := by
    intro h hh
    have hc : Continuous (fun x : U.Ω => ‖h x‖ ^ 2 * Real.exp (-φ x)) :=
      ((continuous_norm.comp hh.domRestrict).pow 2).mul (Real.continuous_exp.comp hφc.domRestrict.neg)
    refine ⟨hc, ?_⟩
    simp_rw [exp_norm_eq_lem_8]
    exact (hμ (fun z => ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)))
      (ENNReal.continuous_ofReal.comp hc).measurable).2
  refine ⟨fun f _ c => ?_, fun f hf g hg => ?_, fun f hf h0 => ?_⟩
  · unfold expSqrtNormDef
    have : (fun z => ‖(c • f) z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z))) =
        fun z => ‖c‖ₑ ^ 2 * (‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z))) := by
      funext z
      rw [Pi.smul_apply, smul_eq_mul, enorm_mul, mul_pow, mul_assoc]
    rw [this, matrix_linear_eq_lem_2422 U _ (by simp), ENNReal.toReal_mul, Real.sqrt_mul (by positivity),
      ENNReal.toReal_pow, toReal_enorm, Real.sqrt_sq (norm_nonneg _)]
  · obtain ⟨hfH, -, hfm⟩ := hf
    obtain ⟨h_le_hyp_6738, -, hgm⟩ := hg
    have cf := hcont f hfH
    have cg := hcont g h_le_hyp_6738
    let F : (X → ℂ) → U.Ω → ℝ≥0∞ := fun h x => ENNReal.ofReal (‖h x‖ * Real.exp (-φ x / 2))
    have hF : ∀ h : X → ℂ, ContinuousOn h U.Ω → Measurable (F h) := fun h hh =>
      (ENNReal.continuous_ofReal.comp ((continuous_norm.comp hh.domRestrict).mul
        (Real.continuous_exp.comp (hφc.domRestrict.neg.div_const 2)))).measurable
    have hnorm : ∀ h : X → ℂ, ContinuousOn h U.Ω →
        expSqrtNormDef U φ h = ((∫⁻ x, F h x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)).toReal ∧
        U.mass_2 (fun z => ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z))) = ∫⁻ x, F h x ^ (2 : ℝ) ∂μ := by
      intro h hh
      have e : U.mass_2 (fun z => ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z))) =
          ∫⁻ x, F h x ^ (2 : ℝ) ∂μ := by
        rw [(key h hh).2]
        simp_rw [F, exp_eq_lem_94 _ _ (norm_nonneg _)]
      refine ⟨?_, e⟩
      unfold expSqrtNormDef
      rw [e, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
    rw [(hnorm _ (cf.add cg)).1, (hnorm f cf).1, (hnorm g cg).1]
    have hfin : ∀ h : X → ℂ, ContinuousOn h U.Ω →
        U.mass_2 (fun z => ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z))) < ⊤ →
        (∫⁻ x, F h x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≠ ⊤ := fun h hh hm =>
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) ((hnorm h hh).2 ▸ hm.ne)
    have hA := hfin f cf hfm
    have hB := hfin g cg hgm
    have hle : (∫⁻ x, F (f + g) x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
        (∫⁻ x, F f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) + (∫⁻ x, F g x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
      refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by norm_num))
        (ENNReal.lintegral_Lp_add_le (hF f cf).aemeasurable (hF g cg).aemeasurable one_le_two)
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      simp only [F, Pi.add_apply]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_pos _).le
    rw [← ENNReal.toReal_add hA hB]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA, hB⟩) hle
  · obtain ⟨hfH, core_arithmetic_eq_zero_lem_46, hfm⟩ := hf
    have cf := hcont f hfH
    have hm : U.mass_2 (fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z))) = 0 := by
      unfold expSqrtNormDef at h0
      rw [Real.sqrt_eq_zero'] at h0
      rcases (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm h0 ENNReal.toReal_nonneg) with h | h
      · exact h
      · exact absurd h hfm.ne
    have hc : Continuous (fun x : U.Ω => ENNReal.ofReal (‖f x‖ ^ 2 * Real.exp (-φ x))) :=
      ENNReal.continuous_ofReal.comp (key f cf).1
    rw [(key f cf).2, lintegral_eq_zero_iff hc.measurable] at hm
    have hz := (Continuous.ae_eq_iff_eq μ hc continuous_zero).1 hm
    funext x
    by_cases hx : x ∈ U.Ω
    · have h1 := congrFun hz ⟨x, hx⟩
      simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h1
      have hpos := Real.exp_pos (-φ x)
      have h2 : ‖f x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖f x‖]
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h2 (sq_nonneg _)))
    · exact core_arithmetic_eq_zero_lem_46 x hx

private def matrixMatrixDef_2 (U : MatrixLinearNs626 X n) (φ : X → ℝ) (f : X → ℂ) : ℝ :=
  (⨆ x ∈ U.Ω, ‖f x‖ₑ * ENNReal.ofReal (Real.exp (-φ x / 2))).toReal

private theorem exp_norm_eq_zero_lem (U : MatrixLinearNs626 X n) (φ : X → ℝ) :
    (∀ f ∈ U.core_arithmetic_eq_lem_244 φ, ∀ c : ℂ, matrixMatrixDef_2 U φ (c • f) = ‖c‖ * matrixMatrixDef_2 U φ f) ∧
    (∀ f ∈ U.core_arithmetic_eq_lem_244 φ, ∀ g ∈ U.core_arithmetic_eq_lem_244 φ, matrixMatrixDef_2 U φ (f + g) ≤ matrixMatrixDef_2 U φ f + matrixMatrixDef_2 U φ g) ∧
    (∀ f ∈ U.core_arithmetic_eq_lem_244 φ, matrixMatrixDef_2 U φ f = 0 → f = 0) ∧
    ∀ (f : X → ℂ) (C : ℝ), 0 ≤ C → (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) → matrixMatrixDef_2 U φ f ^ 2 ≤ C := by
  have hbound : ∀ (f : X → ℂ) (C : ℝ), 0 ≤ C → (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) →
      (⨆ x ∈ U.Ω, ‖f x‖ₑ * ENNReal.ofReal (Real.exp (-φ x / 2))) ≤ ENNReal.ofReal (Real.sqrt C) := by
    intro f C hC hf
    refine iSup₂_le fun x hx => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
    have he : Real.exp (-φ x / 2) ^ 2 = Real.exp (-φ x) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hm : C * Real.exp (φ x) * Real.exp (-φ x) = C := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [mul_pow, he, ← hm]
    exact mul_le_mul_of_nonneg_right (hf x hx) (Real.exp_pos _).le
  have hfin : ∀ f ∈ U.core_arithmetic_eq_lem_244 φ, (⨆ x ∈ U.Ω, ‖f x‖ₑ * ENNReal.ofReal (Real.exp (-φ x / 2))) ≠ ⊤ := by
    rintro f ⟨-, -, C, hC⟩
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound f (max C 0) (le_max_right _ _) fun x hx => ?_)
    exact (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  refine ⟨fun f _ c => ?_, fun f hf g hg => ?_, fun f hf h0 => ?_, fun f C hC hf => ?_⟩
  · unfold matrixMatrixDef_2
    simp_rw [Pi.smul_apply, smul_eq_mul, enorm_mul, mul_assoc, ← ENNReal.mul_iSup]
    rw [ENNReal.toReal_mul, toReal_enorm]
  · unfold matrixMatrixDef_2
    rw [← ENNReal.toReal_add (hfin f hf) (hfin g hg)]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin f hf, hfin g hg⟩) (iSup₂_le fun x hx => ?_)
    refine (mul_le_mul_of_nonneg_right (enorm_add_le _ _) (by positivity)).trans ?_
    rw [add_mul]
    exact add_le_add (le_iSup₂ (f := fun x (_ : x ∈ U.Ω) => ‖f x‖ₑ * ENNReal.ofReal (Real.exp (-φ x / 2))) x hx)
      (le_iSup₂ (f := fun x (_ : x ∈ U.Ω) => ‖g x‖ₑ * ENNReal.ofReal (Real.exp (-φ x / 2))) x hx)
  · have h1 : (⨆ x ∈ U.Ω, ‖f x‖ₑ * ENNReal.ofReal (Real.exp (-φ x / 2))) = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 h0 with h | h
      · exact h
      · exact absurd h (hfin f hf)
    funext x
    by_cases hx : x ∈ U.Ω
    · have h2 := le_of_le_of_eq
        (le_iSup₂ (f := fun x (_ : x ∈ U.Ω) => ‖f x‖ₑ * ENNReal.ofReal (Real.exp (-φ x / 2))) x hx) h1
      rcases mul_eq_zero.1 (le_zero_iff.1 h2) with h | h
      · simpa using h
      · exact absurd h (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    · exact hf.2.1 x hx
  · unfold matrixMatrixDef_2
    have hs : (⨆ x ∈ U.Ω, ‖f x‖ₑ * ENNReal.ofReal (Real.exp (-φ x / 2))).toReal ≤ Real.sqrt C :=
      ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) (hbound f C hC hf)
    calc _ ≤ Real.sqrt C ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hs 2
      _ = C := Real.sq_sqrt hC

theorem matrix_linear_eq_lem_13112 : IsMatrixLinearEqPred1354 := by
  intro hL n X _ U φ hU hφ
  have hw : ContinuousOn (fun x => ENNReal.ofReal (Real.exp (-φ x))) U.Ω :=
    ENNReal.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn ((hL.matrix_linear_prop_of_norm_lem_16 n X U hU).2.2.2.2.2.2.2.2 φ hφ).1.neg)
  have hadj : ((Submodule.span ℂ (U.matrix_linear_eventually_lem_2 φ) : Submodule ℂ (X → ℂ)) : Set (X → ℂ)) = U.matrix_linear_eventually_lem_2 φ :=
    (hL.mass n X U hU).2.1 _ hw
  have hbdd : ((Submodule.span ℂ (U.core_arithmetic_eq_lem_244 φ) : Submodule ℂ (X → ℂ)) : Set (X → ℂ)) = U.core_arithmetic_eq_lem_244 φ :=
    (hL.mass n X U hU).2.2.1 φ
  have hfin := (hL.val_fld_2340 n X U hU).2 φ hφ
  have := hfin.1
  have := hfin.2.1
  have artin_galois_subset_lem_58 : ∀ f, f ∈ Submodule.span ℂ (U.matrix_linear_eventually_lem_2 φ) ↔ f ∈ U.matrix_linear_eventually_lem_2 φ := fun f => by
    rw [← SetLike.mem_coe, hadj]
  have h_step_hyp_6864 : ∀ f, f ∈ Submodule.span ℂ (U.core_arithmetic_eq_lem_244 φ) ↔ f ∈ U.core_arithmetic_eq_lem_244 φ := fun f => by
    rw [← SetLike.mem_coe, hbdd]
  obtain ⟨hm1, matrix_linear_eq_zero_lem_508, prop_fld_212⟩ := norm_eq_zero_lem_20 hL U φ hU hφ
  obtain ⟨hs1, det_eq_lem_132, h_le_hyp_13608, h_le_hyp_1842⟩ := exp_norm_eq_zero_lem U φ
  refine ⟨?_, ?_⟩
  · obtain ⟨r, W, hW, hle⟩ := norm_exists_of_submodule_lem_12 (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 φ)) (expSqrtNormDef U φ)
      (fun f hf c => hm1 f ((artin_galois_subset_lem_58 f).1 hf) c)
      (fun f hf g hg => matrix_linear_eq_zero_lem_508 f ((artin_galois_subset_lem_58 f).1 hf) g ((artin_galois_subset_lem_58 g).1 hg))
      (fun f hf => prop_fld_212 f ((artin_galois_subset_lem_58 f).1 hf))
    refine ⟨r, W, fun i => (artin_galois_subset_lem_58 _).1 (hW i), fun f hf x _ => ?_⟩
    have h := hle f ((artin_galois_subset_lem_58 f).2 hf) x
    rwa [expSqrtNormDef, Real.sq_sqrt ENNReal.toReal_nonneg] at h
  · obtain ⟨r, W, hW, hle⟩ := norm_exists_of_submodule_lem_12 (Submodule.span ℂ (U.core_arithmetic_eq_lem_244 φ)) (matrixMatrixDef_2 U φ)
      (fun f hf c => hs1 f ((h_step_hyp_6864 f).1 hf) c)
      (fun f hf g hg => det_eq_lem_132 f ((h_step_hyp_6864 f).1 hf) g ((h_step_hyp_6864 g).1 hg))
      (fun f hf => h_le_hyp_13608 f ((h_step_hyp_6864 f).1 hf))
    refine ⟨r, W, fun i => (h_step_hyp_6864 _).1 (hW i), fun f C hf hC x hx => ?_⟩
    set f' : X → ℂ := U.Ω.indicator f
    have hf' : f' ∈ U.core_arithmetic_eq_lem_244 φ := by
      refine ⟨fun O σ hσ => (hf O σ hσ).congr fun ξ hξ => ?_, fun x hx => Set.indicator_of_notMem hx f, C,
        fun x hx => ?_⟩
      · simp only [Function.comp_apply, f', Set.indicator_of_mem (hσ.2.2 ξ hξ).1]
      · simpa only [f', Set.indicator_of_mem hx] using hC x hx
    have val_fld_5594 : 0 ≤ C := by
      have h := hC x hx
      have he := Real.exp_pos (φ x)
      nlinarith [sq_nonneg ‖f x‖]
    have hsq : 0 ≤ Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem W x := by
      unfold Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem matrixNormSumDef
      positivity
    have h := hle f' ((h_step_hyp_6864 f').2 hf') x
    have h2 := h_le_hyp_1842 f' C val_fld_5594 fun y hy => by simpa only [f', Set.indicator_of_mem hy] using hC y hy
    simp only [f', Set.indicator_of_mem hx] at h
    exact h.trans (mul_le_mul_of_nonneg_right h2 hsq)

end Arithmetic2.MilnorWood.CoreArithmeticNs56

import Proofs.CoreArithmetic.ConeWittSubspaceSystem
import Proofs.ArtinGalois.ConeSymm

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Arithmetic2.MilnorWood.Cone
open Hyperbolic (matrixNormSumDef)

private lemma matrix_linear_eq_lem_8074 {X : Type} [TopologicalSpace X] {n : ℕ} (U : MatrixLinearNs626 X n) : U.AbelianHeightsNs8 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' {x} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  refine ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, ?_, ?_⟩
  · exact
    { toFun := fun e => (⟨e.1, mem_univ _⟩, ⟨x, rfl⟩)
      invFun := fun z => ⟨z.1.1, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  · intro _
    rfl

private lemma polynomial_rings_eq_lem_2060 {X : Type} [TopologicalSpace X] {n : ℕ} (U : MatrixLinearNs626 X n) (c : ℂ) :
    U.MatrixLinearNs1264 fun _ => c := by
  refine ⟨fun O σ _ => differentiableOn_const c, 0, ‖c‖, fun x _ => ?_⟩
  simp

private lemma convex_measure_ne_lem_124 {X ι : Type} [Fintype ι] (W : ι → X → ℂ) (x : X) : 0 ≤ Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem W x := by
  simp only [Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef]
  positivity

private lemma matrix_linear_le_lem_710 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X n) {K : ℝ≥0∞} (hK : K ≠ ⊤) {g g' : X → ℝ≥0∞}
    (hg : ∀ x ∈ U.Ω, g x ≤ K * g' x) : U.mass_2 g ≤ K * U.mass_2 g' := by
  unfold MatrixLinearNs626.mass_2
  calc ∫⁻ ξ, ∑' x : U.abs_le_lem_6 ξ, g x ≤ ∫⁻ ξ, K * ∑' x : U.abs_le_lem_6 ξ, g' x := by
        refine lintegral_mono fun ξ => ?_
        rw [← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_le_tsum fun x => hg x x.2.1
    _ = K * ∫⁻ ξ, ∑' x : U.abs_le_lem_6 ξ, g' x := lintegral_const_mul' _ _ hK

private lemma exp_norm_le_lem_48 {k m : ℕ} (hk : 0 < k) {C₁ C h_step_hyp_25662 s P : ℝ} (hC₁ : 1 ≤ C₁) (hC : 1 ≤ C)
    {SchemesCurvesNs450 hx fx : ℂ} (hs : 0 ≤ s) (hP : 0 ≤ P) (hN : ‖hx‖ ^ 2 * (1 + P) ≤ C * (1 + s))
    (hf : ‖fx‖ ^ 2 ≤ C₁ * Real.exp (k * h_step_hyp_25662)) :
    ‖SchemesCurvesNs450 * hx ^ m‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(h_step_hyp_25662 + m * Real.log (1 + s)))) ≤
      ENNReal.ofReal (C₁ ^ (k : ℝ)⁻¹ * C ^ m) *
        (‖SchemesCurvesNs450‖ₑ ^ 2 * (ENNReal.ofReal (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal ((1 + P) ^ m)⁻¹)) := by
  have hK : 0 < C₁ ^ (k : ℝ)⁻¹ * C ^ m := by positivity
  have coreArithmeticDef_372 : ∀ z : ℂ, ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ 2 := fun z => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  by_cases core_arithmetic_eq_zero_lem_46 : fx = 0
  · by_cases hF0 : SchemesCurvesNs450 = 0
    · simp [hF0]
    have htop : ENNReal.ofReal (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) = ⊤ := by
      rw [core_arithmetic_eq_zero_lem_46, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ENNReal.ofReal_zero]
      exact ENNReal.zero_rpow_of_neg (by simp [hk])
    rw [htop, ENNReal.top_mul (by simp; positivity),
      ENNReal.mul_top (by simp [hF0]), ENNReal.mul_top (by simp [hK])]
    exact le_top
  have ha : 0 < ‖fx‖ ^ 2 := pow_pos (norm_pos_iff.2 core_arithmetic_eq_zero_lem_46) 2
  have hs1 : 0 < 1 + s := by linarith
  have hP1 : 0 < 1 + P := by linarith
  have e1 : ‖SchemesCurvesNs450 * hx ^ m‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(h_step_hyp_25662 + m * Real.log (1 + s)))) =
      ENNReal.ofReal (‖SchemesCurvesNs450 * hx ^ m‖ ^ 2 * Real.exp (-(h_step_hyp_25662 + m * Real.log (1 + s)))) := by
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ‖SchemesCurvesNs450 * hx ^ m‖ ^ 2), coreArithmeticDef_372]
  have e2 : ENNReal.ofReal (C₁ ^ (k : ℝ)⁻¹ * C ^ m) *
        (‖SchemesCurvesNs450‖ₑ ^ 2 * (ENNReal.ofReal (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal ((1 + P) ^ m)⁻¹)) =
      ENNReal.ofReal (C₁ ^ (k : ℝ)⁻¹ * C ^ m *
        (‖SchemesCurvesNs450‖ ^ 2 * ((‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) * ((1 + P) ^ m)⁻¹))) := by
    rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ‖SchemesCurvesNs450‖ ^ 2),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹)),
      ← ENNReal.ofReal_rpow_of_pos ha, coreArithmeticDef_372 SchemesCurvesNs450]
  rw [e1, e2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hA : (‖hx‖ ^ 2) ^ m * ((1 + s) ^ m)⁻¹ ≤ C ^ m * ((1 + P) ^ m)⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← div_pow, ← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [div_le_div_iff₀ hs1 hP1]
    exact hN
  have hB : Real.exp (-h_step_hyp_25662) ≤ C₁ ^ (k : ℝ)⁻¹ * (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : (‖fx‖ ^ 2) ^ (k : ℝ)⁻¹ ≤ C₁ ^ (k : ℝ)⁻¹ * Real.exp h_step_hyp_25662 := by
      calc (‖fx‖ ^ 2) ^ (k : ℝ)⁻¹ ≤ (C₁ * Real.exp (k * h_step_hyp_25662)) ^ (k : ℝ)⁻¹ :=
            Real.rpow_le_rpow ha.le hf (by positivity)
        _ = C₁ ^ (k : ℝ)⁻¹ * Real.exp h_step_hyp_25662 := by
          rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
          congr 2
          field_simp
    have h2 : 0 < (‖fx‖ ^ 2) ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos ha _
    rw [Real.rpow_neg ha.le, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ h2, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith [h1, mul_comm (Real.exp h_step_hyp_25662) (C₁ ^ (k : ℝ)⁻¹)]
  have hL : ‖SchemesCurvesNs450 * hx ^ m‖ ^ 2 * Real.exp (-(h_step_hyp_25662 + m * Real.log (1 + s))) =
      ‖SchemesCurvesNs450‖ ^ 2 * (Real.exp (-h_step_hyp_25662) * ((‖hx‖ ^ 2) ^ m * ((1 + s) ^ m)⁻¹)) := by
    rw [neg_add, Real.exp_add, ← Real.log_pow, Real.exp_neg (Real.log _), Real.exp_log (by positivity),
      norm_mul, norm_pow]
    ring
  rw [hL]
  calc ‖SchemesCurvesNs450‖ ^ 2 * (Real.exp (-h_step_hyp_25662) * ((‖hx‖ ^ 2) ^ m * ((1 + s) ^ m)⁻¹)) ≤
        ‖SchemesCurvesNs450‖ ^ 2 * ((C₁ ^ (k : ℝ)⁻¹ * (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹)) * (C ^ m * ((1 + P) ^ m)⁻¹)) := by
        gcongr
    _ = _ := by ring

theorem convex_measure_eq_lem_1060 : IsCoreArithmeticEqPred1980 := by
  intro h n r X _ U y b Λ hU hy hind hΛ h_step_hyp_29762
  set W : Fin (r + 1) → X → ℂ := Fin.cons (fun _ => (1 : ℂ)) y with hW
  have h_step_hyp_14784 : ∀ i, U.MatrixLinearNs1264 (W i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [W] using polynomial_rings_eq_lem_2060 U 1
    · simpa [W] using hy j
  have h_step_hyp_51360 : U.Indep (W ∘ (Fin.succ ∘ b)) (W 0) := by
    have e1 : W ∘ (Fin.succ ∘ b) = y ∘ b := by funext i; simp [W]
    have e2 : W 0 = 1 := by funext x; simp [W]
    rw [e1, e2]
    exact hind
  have h_step_hyp_25826 : ∀ x, Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem W x = 1 + Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem y x := by
    intro x
    simp [Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef, W, Fin.sum_univ_succ]
  obtain ⟨V, J, hh, C, h_eq_hyp_8672, h_step_hyp_9368, h_step_hyp_42278⟩ :=
    h.witt_subspace_eq_of_mvpoly_poly_lem_350.mvpoly_poly_exists_lem_94 n X U (Fin (r + 1)) W 0 (Fin.succ ∘ b) hU h_step_hyp_14784 h_step_hyp_51360
  obtain ⟨-, -, -, hcov⟩ := h.witt_subspace_eq_of_mvpoly_poly_lem_350.change n X U V J hU h_eq_hyp_8672
  obtain ⟨h_eq_hyp_6352, ⟨x₁, hx₁⟩, ⟨h', h_step_hyp_20230, h_step_hyp_53082, -⟩, h_eq_hyp_1534, -, matrix_eq_zero_lem_168, -⟩ := h_eq_hyp_8672
  obtain ⟨-, h_step_hyp_57534, -, -, hadj⟩ := hcov X id 1 (matrix_linear_eq_lem_8074 U)
  obtain ⟨-, -, -, -, -, hcont, h_cont_eq_hyp, -⟩ := h.witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X U hU.1
  obtain ⟨k, hk, f, ⟨h_step_hyp_33270, h_step_hyp_56594, C₁, hfC⟩, core_arithmetic_eq_zero_lem_46⟩ := h_step_hyp_29762
  have hf' : ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ max C₁ 1 * Real.exp (k * Λ x) := fun x hx =>
    (hfC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hfne : ∃ x ∈ U.Ω, f x ≠ 0 := by
    by_contra coeff_ne_zero_of_val_lem
    simp only [not_exists, not_and, not_not] at coeff_ne_zero_of_val_lem
    refine core_arithmetic_eq_zero_lem_46 (funext fun x => ?_)
    by_cases hx : x ∈ U.Ω
    exacts [coeff_ne_zero_of_val_lem x hx, h_step_hyp_56594 x hx]
  have h_mem_hyp_3400 : x₁ ∈ U.Ω ∧ h' x₁ ≠ 0 := by rw [h_step_hyp_53082] at hx₁; exact hx₁
  obtain ⟨x₀, h_step_hyp_7866, h_step_hyp_58944⟩ : ∃ x₀, x₀ ∈ {x ∈ U.Ω | f x ≠ 0} ∧ h' x₀ ≠ 0 := by
    have polynomial_rings_eq_lem_148 := (h_cont_eq_hyp hU.2.isPreconnected f h_step_hyp_33270 hfne).1 h_mem_hyp_3400.1
    have := mem_closure_iff_nhdsWithin_neBot.1 polynomial_rings_eq_lem_148
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ x in 𝓝[{x ∈ U.Ω | f x ≠ 0}] x₁, h' x ≠ 0 :=
      nhdsWithin_mono _ (sep_subset _ _)
        (Filter.Tendsto.eventually_ne (hcont h' h_step_hyp_20230.1 x₁ h_mem_hyp_3400.1) h_mem_hyp_3400.2)
    obtain ⟨x₀, hx₀, h_step_hyp_14928⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12.and self_mem_nhdsWithin).exists
    exact ⟨x₀, h_step_hyp_14928, hx₀⟩
  have h_mem_hyp_1546 : x₀ ∈ V.Ω := by rw [h_step_hyp_53082]; exact ⟨h_step_hyp_7866.1, h_step_hyp_58944⟩
  obtain ⟨C₂, hC₂⟩ := h.point n
  have h_step_hyp_39206 : ∀ x, Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem (fun _ : Unit => f) x = ‖f x‖ ^ 2 := by
    intro x
    simp [Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef]
  obtain ⟨F, ⟨h_step_hyp_31306, h_step_hyp_47152, h_step_hyp_54598⟩, val_fld_1424, -, -⟩ :=
    hC₂ X V Unit (fun _ => f) (k : ℝ)⁻¹ h_eq_hyp_6352 (fun _ => h_step_hyp_57534 f h_step_hyp_33270) (by positivity) x₀ h_mem_hyp_1546
      (by rw [h_step_hyp_39206]; exact pow_pos (norm_pos_iff.2 h_step_hyp_7866.2) 2)
  set φ : X → ℝ := Λ + (n + 1 : ℝ) • fun x => Real.log (1 + Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem y x) with hφ
  have hyc : ∀ i, ContinuousOn (y i) U.Ω := fun i => hcont _ (hy i).1
  have hφc : ContinuousOn φ U.Ω := by
    have hs : ContinuousOn (fun x => Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem y x) U.Ω := by
      simp only [Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef]
      exact continuousOn_finsetSum _ fun i _ => ((hyc i).norm).pow 2
    refine hΛ.add (ContinuousOn.const_smul ?_ _)
    refine (continuousOn_const.add hs).log fun x _ => ?_
    exact (by linarith [convex_measure_ne_lem_124 y x] : (0 : ℝ) < 1 + Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem y x).ne'
  set G : X → ℂ := fun x => F x * hh x ^ (n + 1) with hG
  have h_mem_hyp_394 : G ∈ V.matrix_linear_eventually_lem_2 φ := by
    refine ⟨fun O σ hs => (h_step_hyp_31306 O σ hs).mul (((h_eq_hyp_1534 hh h_step_hyp_9368).1 O σ hs).pow (n + 1)),
      fun x hx => by simp [G, h_step_hyp_47152 x hx], ?_⟩
    refine lt_of_le_of_lt (matrix_linear_le_lem_710 V ENNReal.ofReal_ne_top (K := ENNReal.ofReal
      (max C₁ 1 ^ (k : ℝ)⁻¹ * max C 1 ^ (n + 1))) fun x hx => ?_)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_step_hyp_54598)
    obtain ⟨-, -, hN⟩ := h_step_hyp_42278 x hx
    have hxU : x ∈ U.Ω := by rw [h_step_hyp_53082] at hx; exact hx.1
    have hs0 := convex_measure_ne_lem_124 y x
    have hN' : ‖hh x‖ ^ 2 * (1 + matrixNormSumDef (V.p x)) ≤ max C 1 * (1 + Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem y x) := by
      rw [h_step_hyp_25826] at hN
      exact hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    have key := exp_norm_le_lem_48 (m := n + 1) (SchemesCurvesNs450 := F x) hk (le_max_right C₁ 1) (le_max_right C 1) hs0
      (by simp only [matrixNormSumDef]; positivity) hN' (hf' x hxU)
    simp only [MatrixLinearNs626.convexMeasureDef_24, h_step_hyp_39206]
    convert key using 4
    simp [φ]
  obtain ⟨g, hg, h_le_hyp_13138⟩ := (hadj φ hφc).1 G h_mem_hyp_394
  refine ⟨g, hg, fun hg0 => ?_⟩
  have := h_le_hyp_13138 x₀ h_mem_hyp_1546
  rw [hg0] at this
  simp only [Pi.zero_apply, id, G, val_fld_1424, one_mul] at this
  exact mul_ne_zero (pow_ne_zero _ ((h_step_hyp_42278 x₀ h_mem_hyp_1546).1)) (matrix_eq_zero_lem_168 x₀ h_mem_hyp_1546) this.symm

end Arithmetic2.MilnorWood.Cone

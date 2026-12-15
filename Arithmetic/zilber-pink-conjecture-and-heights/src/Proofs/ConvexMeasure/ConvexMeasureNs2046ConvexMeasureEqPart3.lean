module

public import Proofs.MatrixLinear.ConvexMeasureNs2046BlockLinIndepZmodPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureMeasurablePart2
public import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046

open CoreArithmeticNs3666 ConvexMeasureNs34

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {L : Type}

theorem convex_measure_eq_lem_2378 {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) (h)
    (s : Finset L) (u : L → M.F) :
    ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h (core_arithmetic_prop_lem_1546 s u) = core_arithmetic_prop_lem_1546 s fun l => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h (u l) := by
  unfold core_arithmetic_prop_lem_1546; induction s.toList <;> simp_all [ConvexMeasureNs826.convex_measure_eq_zero_lem_734, ConvexMeasureNs826.convex_measure_eq_lem_1150]

theorem convex_measure_eq_lem_3942 (B : ConvexMeasureNs198 p M) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (d : ArtinGaloisStruct14 p) :
    B.F γ d = ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ (B.matrixLinearDef_900 Unit) ((B.B.convex_measure_ne_zero_lem_166 ⟨γ, hγ⟩).F d) := by
  simp [ConvexMeasureNs198.F, hγ]

theorem convex_measure_eq_lem_3220 (B : ConvexMeasureNs198 p M) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (φ : PolynomialRingsNs232 p) :
    B.H γ φ = ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ (B.matrixLinearDef_900 Unit) ((B.B.convex_measure_ne_zero_lem_166 ⟨γ, hγ⟩).H φ) := by
  simp [ConvexMeasureNs198.H, hγ]

theorem abs_le_lem_580 (B : ConvexMeasureNs198 p M) (ι : ℕ ↪ ℕ) : ∃ B' : ConvexMeasureNs198 p M, ∀ γ, ConvexMeasureNs1140 p γ →
    (∀ d, B'.F γ d = B.F γ (zmodDef_72 ι d)) ∧ ∀ φ, B'.H γ φ = B.H γ (matrixLinearDef_1534 ι φ) := by
  refine ⟨⟨B.M₀, B.mass, _, B.X.tensor_liouville_le_lem_2 ι, B.B.tensor_liouville_le_lem_2 B.mass ι, B.φ, B.matrixLinearDef_900⟩,
    fun γ hγ => ⟨fun d => ?_, fun φ => ?_⟩⟩ <;>
  simp only [convex_measure_eq_lem_3942 _ hγ, convex_measure_eq_lem_3220 _ hγ, ConvexMeasureNs1978.convex_measure_eq_lem_6600 B.B B.mass ι ⟨γ, hγ⟩] <;> rfl

def coreArithmeticDef_2112 {c : ℝ≥0} (hc : 0 < c) (γ : ConvexMeasureNs884 (p := p)) : ConvexMeasureNs884 (p := p) :=
  ⟨c⁻¹ • (γ.1 ∘ IsAbsExistsPred256 p c), (convex_measure_eq_zero_lem_632 (p := p) γ.2 hc).smul _⟩

theorem convex_measure_eq_lem_602 {c : ℝ≥0} (hc : 0 < c) {I : Set ℝ} {γ : ConvexMeasureNs884 (p := p)}
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (coreArithmeticDef_2112 hc γ).1 μ = 0 ∨ ∃ n : ℤ, (coreArithmeticDef_2112 hc γ).1 μ = μ * (p : ℝ) ^ n := by
  simp only [coreArithmeticDef_2112, Pi.smul_apply, Function.comp_apply, smul_eq_mul, h]
  by_cases hI : IsAbsExistsPred256 p c μ ∈ I
  · refine Or.inr ⟨-⌊Real.logb p (c * μ)⌋, ?_⟩
    have h_step_hyp_53306 : 0 ≤ IsAbsExistsPred256 p c μ := by unfold IsAbsExistsPred256; have := hμ.1; positivity
    simp only [Set.indicator_of_mem hI, NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal _ h_step_hyp_53306]
    unfold IsAbsExistsPred256; rw [zpow_neg]; field_simp
  · simp [Set.indicator_of_notMem hI]

theorem integral_eq_lem_340 {c : ℝ≥0} (hc : 0 < c) (γ γ' : ConvexMeasureNs884 (p := p)) (m : Measure ℝ) (n : ℝ≥0) :
    ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂(n * c⁻¹ ^ 2) • m.map (IsAbsExistsPred256 p c) =
      n * ∫ μ, ((coreArithmeticDef_2112 hc γ).1 μ * (coreArithmeticDef_2112 hc γ').1 μ : ℝ) ∂m := by
  have hmeas : Measurable fun μ : ℝ => ((γ.1 μ : ℝ) * (γ'.1 μ : ℝ)) :=
    (measurable_coe_nnreal_real.comp γ.2.1).mul (measurable_coe_nnreal_real.comp γ'.2.1)
  rw [integral_smul_nnreal_measure, integral_map (measurable_eq_lem_40 (p := p) c).aemeasurable
    hmeas.aestronglyMeasurable]
  simp only [coreArithmeticDef_2112, Pi.smul_apply, Function.comp_apply, smul_eq_mul, NNReal.smul_def, NNReal.coe_mul,
    ← integral_const_mul]
  congr 1; ext μ; push_cast; ring

theorem convex_measure_ne_zero_lem_112 (B : ConvexMeasureNs198 p M) [Fintype L] [Nonempty L] {t : L → ℕ ↪ ℕ} (ht : CoreArithmeticNs1634 t)
    {c : ℝ≥0} (hc : 0 < c) :
    ∃ B' : ConvexMeasureNs198 p M, ∀ γ, ConvexMeasureNs1140 p γ →
      (∀ d, d ≠ 0 → B'.F γ d = c⁻¹ • core_arithmetic_prop_lem_1546 Finset.univ fun l => B.F (γ ∘ IsAbsExistsPred256 p c) (zmodDef_72 (t l) d)) ∧
      ∀ φ, MatrixLinearNs2146 p φ →
        B'.H γ φ = c⁻¹ • core_arithmetic_prop_lem_1546 Finset.univ fun l => B.H (γ ∘ IsAbsExistsPred256 p c) (matrixLinearDef_1534 (t l) φ) := by
  classical
  obtain ⟨δ, hδ⟩ := core_arithmetic_prop_lem_3372 (p := p) ht Finset.univ
  have := B.B.fin
  let Y : ConvexMeasureNs884 (p := p) → L → ConvexMeasureNs34 (B.a.comp δ) := fun γ l =>
    core_arithmetic_prop_of_matrix_lem ht hδ (B.B.convex_measure_ne_zero_lem_166 (coreArithmeticDef_2112 hc γ)) l
  have h_exists_hyp_348 : ∀ γ γ' l l', (Y γ l).ConvexMeasureNs92 (Y γ' l') := fun γ γ' l l' =>
    matrix_linear_eq_lem_7902 ht hδ (B.B.convex_measure_eq_lem_100 _ _) l l'
  choose Z h_ne_hyp_228 h_step_hyp_13196 h_step_hyp_16490 hZU using fun γ => sum_eq_zero_lem_4 B.mass (Y γ (Classical.arbitrary L))
    (Y γ) (fun i j => h_exists_hyp_348 γ γ i j)
  have h_step_hyp_5020 : ∀ γ γ' l, (Y γ l).ConvexMeasureNs92 (Z γ') := fun γ γ' l =>
    ((h_step_hyp_16490 γ' (Y γ l) fun j => h_exists_hyp_348 γ' γ j l).1).symm
  have hZc : ∀ γ γ', (Z γ).ConvexMeasureNs92 (Z γ') := fun γ γ' => (h_step_hyp_16490 γ (Z γ') (h_step_hyp_5020 γ γ')).1
  let m' : Measure ℝ := ((Fintype.card L : ℝ≥0) * c⁻¹ ^ 2) • Measure.map (IsAbsExistsPred256 p c) B.B.m
  have hc' : (0 : ℝ) < c := hc
  have hsupp : m' (Set.Ico 1 (p : ℝ))ᶜ = 0 := by simp [m', convex_measure_eq_zero_lem_236 B.B.supp hc']
  have hip : ∀ γ γ', (Z γ).convex_measure_eq_lem_828 (Z γ') = ∫ μ, (γ.1 μ : ℝ) * (γ'.1 μ : ℝ) ∂m' := by
    intro γ γ'
    have hl : ∀ l, (Y γ l).convex_measure_eq_lem_828 (Z γ') = (B.B.convex_measure_ne_zero_lem_166 (coreArithmeticDef_2112 hc γ)).convex_measure_eq_lem_828 (B.B.convex_measure_ne_zero_lem_166 (coreArithmeticDef_2112 hc γ')) :=
      fun l => by
      rw [ConvexMeasureNs34.convex_measure_eq_lem_828, CoreArithmeticNs3666.convex_measure_eq_lem_500, ← ConvexMeasureNs34.convex_measure_eq_lem_828, (h_step_hyp_16490 γ' (Y γ l) fun j => h_exists_hyp_348 γ' γ j l).2]
      simp [Y, matrix_linear_eq_lem_5018 ht hδ (B.B.convex_measure_eq_lem_100 _ _), ConvexMeasureNs34.convex_measure_eq_lem_828, CoreArithmeticNs3666.convex_measure_eq_lem_500]
    rw [(h_step_hyp_16490 γ (Z γ') (h_step_hyp_5020 γ γ')).2, integral_eq_lem_340 hc γ γ' B.B.m]
    simp [hl, B.B.integral_eq_lem_164]
  refine ⟨⟨B.M₀, B.mass, B.a.comp δ, Z (ConvexMeasureNs884.const 1), integralDef_46 Z m' hsupp hZc hip
      (fun I γ hγ => hZU γ (fun i j hij => by simp [Y, matrix_linear_eq_lem_5018 ht hδ (B.B.convex_measure_eq_lem_100 _ _), hij])
        fun i => (B.B.convex_measure_prop_lem_586 B.mass _ fun μ hμ => convex_measure_eq_lem_602 hc hγ hμ).tensor_liouville_le_lem_2 B.mass (t i)),
      B.φ, B.matrixLinearDef_900⟩,
    fun γ hγ => ⟨fun d hd => ?_, fun φ hφ => ?_⟩⟩ <;>
  have h_step_hyp_53306 := convex_measure_eq_zero_lem_632 hγ hc' <;>
  have h_step_hyp_31850 := B.B.smul c⁻¹ ⟨γ ∘ IsAbsExistsPred256 p c, h_step_hyp_53306⟩ (coreArithmeticDef_2112 hc ⟨γ, hγ⟩) fun μ => rfl
  · rw [convex_measure_eq_lem_3942 _ hγ]; refine (congrArg _ (h_ne_hyp_228 ⟨γ, hγ⟩ d)).trans ?_
    simp only [convex_measure_eq_lem_2378, convex_measure_eq_lem_336, convex_measure_eq_lem_3942 B h_step_hyp_53306]
    exact congrArg _ (funext fun l => (congrArg _ (h_step_hyp_31850.F (convex_measure_ne_zero_lem_124 hd))).trans
      (ConvexMeasureNs826.convex_measure_eq_zero_lem_1064 _ _ _ _))
  · rw [convex_measure_eq_lem_3220 _ hγ]; refine (congrArg _ (h_step_hyp_13196 ⟨γ, hγ⟩ φ)).trans ?_
    simp only [convex_measure_eq_lem_2378, convex_measure_eq_lem_336, convex_measure_eq_lem_3220 B h_step_hyp_53306]
    exact congrArg _ (funext fun l => (congrArg _ (h_step_hyp_31850.H (hφ.matrixLinearDef_1534 _))).trans
      (ConvexMeasureNs826.convex_measure_eq_zero_lem_1064 _ _ _ _))

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046

module

public import Proofs.MatrixLinear.ConvexMeasureNs2046BlockLinIndepZmod
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureMeasurable
public import Proofs.CoreArithmetic.MatrixLinearNs370ConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
open CoreArithmeticNs3666 ConvexMeasureNs34
variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {L : Type}

theorem convex_measure_eq_lem_2378 {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) (h) (s : Finset L) (u : L → M.F) :
    ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h (core_arithmetic_prop_lem_1546 s u) = core_arithmetic_prop_lem_1546 s fun l => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h (u l) := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => exact convex_measure_eq_zero_lem_734 φ h
  | cons a l ih => rw [List.map_cons, List.foldr_cons, convex_measure_eq_lem_1150, ih, List.map_cons, List.foldr_cons]

theorem convex_measure_eq_lem_3942 (B : ConvexMeasureNs198 p M) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (d : ArtinGaloisStruct14 p) :
    B.F γ d = ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ (B.matrixLinearDef_900 Unit) ((B.B.convex_measure_ne_zero_lem_166 ⟨γ, hγ⟩).F d) := dite_eq_left hγ
theorem convex_measure_eq_lem_3220 (B : ConvexMeasureNs198 p M) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (φ : PolynomialRingsNs232 p) :
    B.H γ φ = ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ (B.matrixLinearDef_900 Unit) ((B.B.convex_measure_ne_zero_lem_166 ⟨γ, hγ⟩).H φ) := dite_eq_left hγ

theorem abs_le_lem_580 (B : ConvexMeasureNs198 p M) (ι : ℕ ↪ ℕ) : ∃ B' : ConvexMeasureNs198 p M, ∀ γ, ConvexMeasureNs1140 p γ →
    (∀ d, B'.F γ d = B.F γ (zmodDef_72 ι d)) ∧ ∀ φ, B'.H γ φ = B.H γ (matrixLinearDef_1534 ι φ) := by
  refine ⟨⟨B.M₀, B.mass, _, _, B.B.tensor_liouville_le_lem_2 B.mass ι, B.φ, B.matrixLinearDef_900⟩, fun γ hγ => ⟨fun d => ?_, fun φ => ?_⟩⟩
  · rw [convex_measure_eq_lem_3942 _ hγ, convex_measure_eq_lem_3942 _ hγ]
    exact congrArg (fun X : ConvexMeasureNs34 _ => ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ _ (X.F d)) (B.B.convex_measure_eq_lem_6600 B.mass ι ⟨γ, hγ⟩)
  · rw [convex_measure_eq_lem_3220 _ hγ, convex_measure_eq_lem_3220 _ hγ]
    exact congrArg (fun X : ConvexMeasureNs34 _ => ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ _ (X.H φ)) (B.B.convex_measure_eq_lem_6600 B.mass ι ⟨γ, hγ⟩)

def coreArithmeticDef_2112 {c : ℝ≥0} (hc : 0 < c) (γ : ConvexMeasureNs884 (p := p)) : ConvexMeasureNs884 (p := p) :=
  ⟨c⁻¹ • (γ.1 ∘ IsAbsExistsPred256 p c), (convex_measure_eq_zero_lem_632 (p := p) γ.2 hc).smul _⟩

theorem convex_measure_eq_lem_602 {c : ℝ≥0} (hc : 0 < c) {I : Set ℝ} {γ : ConvexMeasureNs884 (p := p)}
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (coreArithmeticDef_2112 hc γ).1 μ = 0 ∨ ∃ n : ℤ, (coreArithmeticDef_2112 hc γ).1 μ = μ * (p : ℝ) ^ n := by
  have e : (coreArithmeticDef_2112 hc γ).1 μ = c⁻¹ * I.indicator Real.toNNReal (IsAbsExistsPred256 p c μ) := congrArg (c⁻¹ * ·) (h _)
  by_cases hI : IsAbsExistsPred256 p c μ ∈ I
  · refine .inr ⟨-⌊Real.logb p (c * μ)⌋, ?_⟩
    have : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc.ne'
    rw [e, Set.indicator_of_mem hI, NNReal.coe_mul, NNReal.coe_inv,
      Real.coe_toNNReal _ (zero_le_one.trans (convex_measure_lt_lem_410 (NNReal.coe_pos.2 hc) hμ).1), IsAbsExistsPred256, zpow_neg]
    field_simp
  · exact .inl (by rw [e, Set.indicator_of_notMem hI, mul_zero])

theorem integral_eq_lem_340 {c : ℝ≥0} (hc : 0 < c) (γ γ' : ConvexMeasureNs884 (p := p)) (m : Measure ℝ) (n : ℝ≥0) :
    ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂(n * c⁻¹ ^ 2) • m.map (IsAbsExistsPred256 p c) =
      n * ∫ μ, ((coreArithmeticDef_2112 hc γ).1 μ * (coreArithmeticDef_2112 hc γ').1 μ : ℝ) ∂m := by
  have measurable_exp_eq_of_cont_lem_2 : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) := γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [integral_smul_nnreal_measure, integral_map (measurable_eq_lem_40 _).aemeasurable measurable_exp_eq_of_cont_lem_2.aestronglyMeasurable,
    NNReal.smul_def, smul_eq_mul, NNReal.coe_mul, mul_assoc, ← integral_const_mul]
  refine congrArg _ (integral_congr_ae (.of_forall fun μ => ?_))
  simp only [coreArithmeticDef_2112, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_pow, Function.comp_apply]
  ring

theorem convex_measure_ne_zero_lem_112 (B : ConvexMeasureNs198 p M) [Fintype L] [Nonempty L] {t : L → ℕ ↪ ℕ} (ht : CoreArithmeticNs1634 t) {c : ℝ≥0}
    (hc : 0 < c) :
    ∃ B' : ConvexMeasureNs198 p M, ∀ γ, ConvexMeasureNs1140 p γ →
      (∀ d, d ≠ 0 → B'.F γ d = c⁻¹ • core_arithmetic_prop_lem_1546 Finset.univ fun l => B.F (γ ∘ IsAbsExistsPred256 p c) (zmodDef_72 (t l) d)) ∧
      ∀ φ, MatrixLinearNs2146 p φ → B'.H γ φ = c⁻¹ • core_arithmetic_prop_lem_1546 Finset.univ fun l => B.H (γ ∘ IsAbsExistsPred256 p c) (matrixLinearDef_1534 (t l) φ) := by
  classical
  obtain ⟨δ, hδ⟩ := core_arithmetic_prop_lem_3372 (p := p) ht Finset.univ
  let Y : ConvexMeasureNs884 → L → ConvexMeasureNs34 (B.a.comp δ) := fun γ => core_arithmetic_prop_of_matrix_lem ht hδ (B.B.convex_measure_ne_zero_lem_166 (coreArithmeticDef_2112 hc γ))
  have compat : ∀ γ γ' l l', ConvexMeasureNs92 (Y γ l) (Y γ' l') := fun γ γ' => matrix_linear_eq_lem_7902 ht hδ (B.B.convex_measure_eq_lem_100 _ _)
  have prod : ∀ γ γ' l l', convex_measure_eq_lem_828 (Y γ l) (Y γ' l') =
      if l = l' then ∫ μ, ((coreArithmeticDef_2112 hc γ).1 μ * (coreArithmeticDef_2112 hc γ').1 μ : ℝ) ∂B.B.m else 0 := fun γ γ' l l' => by
    rw [matrix_linear_eq_lem_5018 ht hδ (B.B.convex_measure_eq_lem_100 _ _), B.B.integral_eq_lem_164]
  choose Z hF hH hV hU using fun γ => sum_eq_zero_lem_4 B.mass (Y γ (Classical.arbitrary L)) (Y γ) (compat γ γ)
  have det_eq_lem_278 : ∀ γ γ' l, ConvexMeasureNs92 (Y γ l) (Z γ') := fun γ γ' l => (hV γ' _ fun l' => compat γ' γ l' l).1.symm
  have := B.B.fin
  let S := integralDef_46 Z (((Fintype.card L : ℝ≥0) * c⁻¹ ^ 2) • B.B.m.map (IsAbsExistsPred256 p c))
    (by rw [Measure.smul_apply, convex_measure_eq_zero_lem_236 B.B.supp (NNReal.coe_pos.2 hc), _root_.smul_zero])
    (fun γ γ' => (hV γ _ (det_eq_lem_278 γ γ')).1) (fun γ γ' => ?_)
    fun I γ hγ => hU γ (fun l l' ne => by rw [prod, ite_eq_right ne]) fun l => ?_
  · refine ⟨⟨B.M₀, B.mass, _, _, S, B.φ, B.matrixLinearDef_900⟩, fun γ hγ => ⟨fun d hd => ?_, fun φ hφ => ?_⟩⟩
    · rw [convex_measure_eq_lem_3942 _ hγ, convex_measure_eq_lem_336]
      refine (congrArg _ (hF ⟨γ, hγ⟩ d)).trans ((convex_measure_eq_lem_2378 _ _ _ _).trans (convex_measure_eq_lem_5068 fun l _ => ?_))
      exact (convex_measure_eq_lem_3942 B (coreArithmeticDef_2112 hc ⟨γ, hγ⟩).2 _).symm.trans (B.convex_measure_eq_lem_2454 (convex_measure_eq_zero_lem_632 hγ hc) _ (convex_measure_ne_zero_lem_124 hd))
    · rw [convex_measure_eq_lem_3220 _ hγ, convex_measure_eq_lem_336]
      refine (congrArg _ (hH ⟨γ, hγ⟩ φ)).trans ((convex_measure_eq_lem_2378 _ _ _ _).trans (convex_measure_eq_lem_5068 fun l _ => ?_))
      exact (convex_measure_eq_lem_3220 B (coreArithmeticDef_2112 hc ⟨γ, hγ⟩).2 _).symm.trans (B.convex_measure_ne_zero_lem_106 (convex_measure_eq_zero_lem_632 hγ hc) _ (hφ.matrixLinearDef_1534 _))
  · have one : ∀ l, convex_measure_eq_lem_828 (Y γ l) (Z γ') = ∫ μ, ((coreArithmeticDef_2112 hc γ).1 μ * (coreArithmeticDef_2112 hc γ').1 μ : ℝ) ∂B.B.m := fun l => by
      rw [convex_measure_eq_lem_828, convex_measure_eq_lem_500]
      refine (hV γ' _ fun l' => compat γ' γ l' l).2.trans ?_
      simp only [prod, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm]
    rw [(hV γ _ (det_eq_lem_278 γ γ')).2, integral_eq_lem_340 hc]
    simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_natCast]
  · exact (B.B.convex_measure_prop_lem_586 B.mass _ fun μ => convex_measure_eq_lem_602 hc hγ).tensor_liouville_le_lem_2 B.mass (t l)

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046

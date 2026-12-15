module
public import Proofs.WittSubspace.CombinatoricsGraphNs618MatrixDetNe
public import Proofs.MatrixLinear.CombinatoricsGraphNs618PiMatrixLinearEq
public import Proofs.CombinatoricsGraph.FieldAbsLe292

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville NumberField

namespace WittSubspaceNs622
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : MatrixLinearNs110} (core_arithmetic_eq_lem_16174 : WittSubspaceNs622 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem matrix_log_card_ne_zero_lem_2 (hb : ∀ j, b j = (ω j : L)) (deg : ConvexMeasureNs62 A) (S : core_arithmetic_eq_lem_16174.W.M.Sub κ) (hS : core_arithmetic_eq_lem_16174.W.ConvexMeasureNs104 S) :
    ∃ C : ℝ, ∀ a : 𝓞 L, a ≠ 0 →
      A.tau_2 (matrixDef_8 ω (a • (1 : Matrix κ κ (𝓞 L)))) (core_arithmetic_eq_lem_16174.e κ S) ≤
        (Fintype.card D * ConvexMeasureNs826.matrixLinearDef_900 S) * Real.log (NumberField.house (a : L)) + C := by
  classical
  obtain ⟨c₀, hc₀, hrep⟩ := abs_le_lem_292 ω
  set H : ℝ := ∑ j, house ((ω j : 𝓞 L) : L)
  have h_ne_zero_hyp_280 : 0 ≤ H := Finset.sum_nonneg fun j _ => house_nonneg _
  set M : ℝ := c₀ * (H + 1) with hM
  have hlg : 0 ≤ (Fintype.card D : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 S := mul_nonneg (Nat.cast_nonneg _) (ConvexMeasureNs826.matrix_le_lem_220 S)
  refine ⟨(Fintype.card D * ConvexMeasureNs826.matrixLinearDef_900 S) * Real.log M +
      Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)), fun a ha => ?_⟩
  set g := matrixDef_8 ω (a • (1 : Matrix κ κ (𝓞 L)))
  have hinj : Function.Injective g.mulVec := by
    refine inj_prop_of_matrix_lem_14 ω ?_
    intro v w hvw
    have h1 : (a • (1 : Matrix κ κ (𝓞 L))).mulVec v = a • v := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 : (a • (1 : Matrix κ κ (𝓞 L))).mulVec w = a • w := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h1, h2] at hvw
    exact smul_right_injective _ ha hvw
  have h_step_hyp_6472 := deg.IsAbsExistsPred156 g (core_arithmetic_eq_lem_16174.e κ S) (core_arithmetic_eq_lem_16174.finrank_prop_lem_20 S hS) hinj
  rw [core_arithmetic_eq_lem_16174.matrix_eq_lem_570 ω hb a ha S] at h_step_hyp_6472
  have h_eq_hyp_2368 : A.tau_2 g (core_arithmetic_eq_lem_16174.e κ S) ≤ ConvexMeasureNs826.matrixLinearDef_900 (core_arithmetic_eq_lem_16174.e κ S) * Real.log (matrixMatrixDef_2 g) + matrixLogPrimeDef g := by
    linarith only [h_step_hyp_6472]
  rw [core_arithmetic_eq_lem_16174.card_eq_fld] at h_eq_hyp_2368
  have ideal_iff_lem_88 : matrixLogPrimeDef g ≤ Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)) := by
    unfold matrixLogPrimeDef
    calc _ ≤ ∑ _k : κ × D, Real.log (1 + Fintype.card (κ × D)) := by
          refine Finset.sum_le_sum fun k _ => Real.log_le_log (by positivity) ?_
          have : ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ) ≤ Fintype.card (κ × D) := by
            exact_mod_cast Finset.card_filter_le _ _
          linarith
      _ = _ := by simp
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : 1 ≤ c₀ * house (a : L) := by
    have hr : ω.repr a ≠ 0 := by simpa using ha
    obtain ⟨j, hj⟩ : ∃ j, ω.repr a j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hr (Finsupp.ext h)
    calc (1 : ℝ) ≤ |(ω.repr a j : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs hj
      _ ≤ c₀ * house (a : L) := hrep a j
  have ha0 : 0 ≤ house (a : L) := house_nonneg _
  have h_lt_hyp_1186 : 1 ≤ M * house (a : L) := by
    have : c₀ * house (a : L) ≤ M * house (a : L) := by
      rw [hM]
      apply mul_le_mul_of_nonneg_right _ ha0
      nlinarith
    linarith
  have h_step_hyp_1538 : ∀ p q, |((g p q : ℤ) : ℝ)| ≤ M * house (a : L) := by
    intro p q
    have hx : house ((((a • (1 : Matrix κ κ (𝓞 L))) p.1 q.1 : 𝓞 L)) : L) ≤ house (a : L) := by
      by_cases h : p.1 = q.1
      · simp [h]
      · have h0 : house (0 : L) = 0 := by
          have := (house_intCast (0 : ℤ) : house ((0 : ℤ) : L) = _)
          simpa using this
        simpa [Matrix.one_apply_ne h, h0] using ha0
    have h_step_hyp_61806 : house ((ω q.2 : 𝓞 L) : L) ≤ H :=
      Finset.single_le_sum (f := fun j => house ((ω j : 𝓞 L) : L)) (fun j _ => house_nonneg _)
        (Finset.mem_univ q.2)
    calc |((g p q : ℤ) : ℝ)|
        ≤ c₀ * house ((((a • (1 : Matrix κ κ (𝓞 L))) p.1 q.1 * ω q.2 : 𝓞 L)) : L) := hrep _ _
      _ ≤ c₀ * (house (a : L) * H) := by
          apply mul_le_mul_of_nonneg_left _ hc₀
          push_cast
          exact (house_mul_le _ _).trans (mul_le_mul hx h_step_hyp_61806 (house_nonneg _) ha0)
      _ ≤ M * house (a : L) := by
          rw [hM]
          nlinarith [mul_nonneg hc₀ ha0]
  have hsup : (matrixMatrixDef_2 g : ℝ) ≤ M * house (a : L) := by
    have : matrixMatrixDef_2 g ≤ ⌊M * house (a : L)⌋₊ := by
      unfold matrixMatrixDef_2
      refine Finset.sup_le fun p _ => Nat.le_floor ?_
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact h_step_hyp_1538 p.1 p.2
    exact (Nat.cast_le.2 this).trans (Nat.floor_le (by linarith))
  have diff_on_diff_exists_lem_8 : Real.log (matrixMatrixDef_2 g) ≤ Real.log M + Real.log (house (a : L)) := by
    have prop_fld_1538 : M ≠ 0 := by
      rintro h
      rw [h, zero_mul] at h_lt_hyp_1186
      linarith
    have h_ne_zero_hyp_982 : house (a : L) ≠ 0 := by
      rintro h
      rw [h, mul_zero] at h_lt_hyp_1186
      linarith
    rw [← Real.log_mul prop_fld_1538 h_ne_zero_hyp_982]
    rcases (Nat.cast_nonneg (matrixMatrixDef_2 g) : (0 : ℝ) ≤ _).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact Real.log_nonneg h_lt_hyp_1186
    · exact Real.log_le_log hpos hsup
  calc A.tau_2 g (core_arithmetic_eq_lem_16174.e κ S)
      ≤ (Fintype.card D * ConvexMeasureNs826.matrixLinearDef_900 S) * Real.log (matrixMatrixDef_2 g) + matrixLogPrimeDef g := h_eq_hyp_2368
    _ ≤ (Fintype.card D * ConvexMeasureNs826.matrixLinearDef_900 S) * (Real.log M + Real.log (house (a : L))) +
          Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)) :=
        add_le_add (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hlg) ideal_iff_lem_88
    _ = _ := by ring

end WittSubspaceNs622

end AnalyticZeroFree.Field

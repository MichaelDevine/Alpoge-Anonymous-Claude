module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CutArtinGaloisEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart8
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMapsMatrixLinearEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart9
public import Proofs.MatrixLinear.CoreArithmeticNs3200MatrixSumIffPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville
namespace ArtinGaloisNs426
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

def artinGaloisDef_728 (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun := Fin.cases (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv u := by rcases u with _ | j <;> simp

omit [NumberField L] [IsGalois ℚ L] in
theorem matrix_eq_lem_2650 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (σ : ι ≃ κ) : matrixDef_274 L σ * matrixDef_274 L σ.symm = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, matrixDef_274, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (σ.symm k')]
  · by_cases hk : k = k'
    · simp [hk]
    · simp [hk, Ne.symm hk]
  · intro i _ hi
    have : σ.symm k' ≠ i := fun h' => hi h'.symm
    simp [this]
  · simp

omit [NumberField L] [IsGalois ℚ L] in
theorem core_arithmetic_eq_lem_1238 (e : ℕ) :
    matrixDef_274 L (artinGaloisDef_728 e).symm * (matrixDef_774 Unit (Fin e)).map (Int.castRingHom L) = ConvexMeasureNs2026.matrixDef_328 (1 : L) 0 e := by
  ext i j
  simp only [Matrix.mul_apply, matrixDef_274, matrixDef_774, Matrix.map_apply, ConvexMeasureNs2026.matrixDef_328, Fintype.sum_sum_type]
  cases i using Fin.cases with
  | zero =>
    simp [artinGaloisDef_728]
    exact (ite_self _).symm
  | succ i =>
    simp [artinGaloisDef_728]
    by_cases hij : j = i
    · subst hij; simp
    · have coeff_ne_zero_of_val_lem : (i : ℕ) ≠ j := fun h' => hij (Fin.ext h').symm
      simp [hij, coeff_ne_zero_of_val_lem]

omit [NumberField L] [IsGalois ℚ L] in
theorem core_arithmetic_eq_lem_11344 (e : ℕ) :
    (matrixDef_212 Unit (Fin e)).map (Int.castRingHom L) * matrixDef_274 L (artinGaloisDef_728 e) = ConvexMeasureNs2026.matrixDef_770 ((0 : L), (1 : L)) (e + 1) := by
  ext u i
  simp only [Matrix.mul_apply, matrixDef_274, matrixDef_212, Matrix.map_apply, ConvexMeasureNs2026.matrixDef_770, Fintype.sum_sum_type]
  cases i using Fin.cases with
  | zero => simp [artinGaloisDef_728]
  | succ i => simp [artinGaloisDef_728]

theorem witt_subspace_le_lem_1076 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (e : ℕ) : h.W.ConvexMeasureNs104 (E.polynomialRingsDef_1168 e) := by
  unfold ConvexMeasureNs2026.Data2.polynomialRingsDef_1168
  exact ConvexMeasureNs2026.MatrixLinearNs1020.matrix_linear_eq_lem_3860 fun v =>
    CoreArithmeticNs170.ConvexMeasureNs104.map _ (ConvexMeasureNs2026.CoreArithmeticNs2876.matrix_linear_prop_lem_1896 fun _ => (E.fin v).2 _)

theorem log_le_lem_1012 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ArtinGaloisNs1830 k), E.MatrixLinearNs2764 (0, 1) → ∀ e : ℕ,
    h.sumDef_304 (E.polynomialRingsDef_1168 (e + 1)) ≤ h.sumDef_304 (E.polynomialRingsDef_1168 e) + h.sumDef_304 ((E.polynomialRingsDef_1168 (e + 1)).map (ConvexMeasureNs2026.matrixDef_770 ((0 : L), (1 : L)) (e + 1))) +
      c * ((e : ℝ) + 1) * Real.log (2 * ((e : ℝ) + 1)) := by
  refine ⟨1, zero_le_one, fun {k} E h₀ e => ?_⟩
  have hw := witt_subspace_le_lem_1076 h E (e + 1)
  set S := E.polynomialRingsDef_1168 (e + 1) with hS
  set σ := artinGaloisDef_728 e
  have h_eq_hyp_998 : h.W.ConvexMeasureNs104 (S.map (matrixDef_274 L σ)) := CoreArithmeticNs170.ConvexMeasureNs104.map _ hw
  have h_eq_hyp_4572 := h.toExt.log_card_le_lem_242 (κ := Unit) (κ' := Fin e) (S.map (matrixDef_274 L σ)) h_eq_hyp_998
  have core_arithmetic_eq_of_has_deriv_lem_2 : h.sumDef_304 (S.map (matrixDef_274 L σ)) = h.sumDef_304 S := h.toExt.artin_galois_eq_lem_8022 σ S hw
  have zmodZmodDef_144 : E.MatrixLinearNs2764 (0, -(1 : L)) := by
    refine ⟨by simp, fun v => ?_⟩
    have := h₀.2 v
    simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, mul_zero, zero_add, mul_one, mul_neg] at this ⊢
    exact neg_ne_zero.mpr this
  have hcomap : (S.map (matrixDef_274 L σ)).tensorLiouvilleDef_10 ((matrixDef_774 Unit (Fin e)).map (Int.castRingHom L)) = E.polynomialRingsDef_1168 e := by
    rw [CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (matrix_eq_lem_2650 σ)
      (by simpa using matrix_eq_lem_2650 (L := L) σ.symm), CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem,
      core_arithmetic_eq_lem_1238, hS]
    exact E.toData2.det_eq_lem_368 zmodZmodDef_144 e
  have mvpoly_poly_coeff_eq_lem_106 : (S.map (matrixDef_274 L σ)).map ((matrixDef_212 Unit (Fin e)).map (Int.castRingHom L)) =
      S.map (ConvexMeasureNs2026.matrixDef_770 ((0 : L), (1 : L)) (e + 1)) := by
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, core_arithmetic_eq_lem_11344]
  rw [hcomap, mvpoly_poly_coeff_eq_lem_106, core_arithmetic_eq_of_has_deriv_lem_2] at h_eq_hyp_4572
  have h_eq_hyp_2368 : 0 ≤ h.A.tau_2 (matrixDef_8 h.ω (toCoreArithmeticNs16 (matrixDef_212 Unit (Fin e)))) (h.e (Unit ⊕ Fin e) (S.map (matrixDef_274 L σ))) /
      Fintype.card h.D :=
    div_nonneg (CoreArithmeticNs3200.matrix_le_lem_216 _ (h.finrank_prop_lem_20 _ h_eq_hyp_998)) (Nat.cast_nonneg _)
  have hcard : (Fintype.card (Unit ⊕ Fin e) : ℝ) = (e : ℝ) + 1 := by
    simp [Fintype.card_sum]; ring
  rw [hcard] at h_eq_hyp_4572
  have he : (0 : ℝ) ≤ (e : ℝ) + 1 := by positivity
  have diff_on_diff_exists_lem_8 : Real.log 2 ≤ Real.log (2 * ((e : ℝ) + 1)) :=
    Real.log_le_log (by norm_num) (by nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
  have := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 he
  nlinarith

end ArtinGaloisNs426
end AnalyticZeroFree.Field

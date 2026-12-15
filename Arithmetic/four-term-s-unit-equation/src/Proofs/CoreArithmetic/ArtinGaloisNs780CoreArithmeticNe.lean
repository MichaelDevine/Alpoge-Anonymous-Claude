import Proofs.SchemesCurves.ArtinGaloisNs780AbsSumNe
import Proofs.CoreArithmetic.MatrixLinearNs126CoreArithmeticLt
import Proofs.CoreArithmetic.CoreArithmeticCoreNsCoreAbelianHeights396
import Proofs.CoreArithmetic.CoreArithmeticNs3784ArtinGaloisNe

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780.CoreArithmeticNs2938 Arithmetic2.ArtinGaloisNs780.CoreArithmeticNs2090 Arithmetic2.ArtinGaloisNs780.ConvexMeasureNs670 Arithmetic2.ArtinGaloisNs780.CoreArithmeticNs1250 Arithmetic2.ArtinGaloisNs780.MatrixLinearNs126

theorem core_arithmetic_ne_zero_lem_560 : IsSchemesCurvesEqPred4 := by
  intro K F _ _ _ _ _ _ D a la h2
  show ArtinGaloisNs1314 D → ConvexMeasureNs30 D a la → CoreArithmeticNs106 D a la
  intro hW hs G μ κ π sumDef_200 core_arithmetic_le_lem_1694 hG hμ hμ1 hsi h_step_hyp_42928 hκ hy0 hy1 polynomial_rings_eq_lem_5442
  have hπ : π ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hκ
    nlinarith [norm_nonneg (2 * κ), sq_nonneg μ]
  have hD : D (a 1) ≠ 0 := by
    have := hs.IsSubmoduleMatrixMatrixIffPred.core_arithmetic_exists_lem_1016 1 3 (by decide)
    intro h; apply this
    rw [mvpoly_poly_coeff_ne_zero_lem, hs.one, Derivation.map_one_eq_zero, h]; ring
  have matrix_linear_exists_lem_1318 : a 1 ≠ 0 := hs.IsSubmoduleMatrixMatrixIffPred.ne 1
  let Y : (F → F) → F := fun δ => (algebraMap K F κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 3 / algebraMap K F la - sumDef_200) / algebraMap K F π
  let Y' : (F → F) → F := fun δ =>
    (-(algebraMap K F κ * CoreArithmeticDefsNs.polynomial_rings_eq_lem D δ a 1) / (a 1 * algebraMap K F la) - core_arithmetic_le_lem_1694) / algebraMap K F π
  let base : Set F := {1, a 1, sumDef_200, core_arithmetic_le_lem_1694} ∪ Set.range a ∪ Set.range (fun mvpolyPolyAbsDef_78 : Fin 4 × Fin 4 => polynomialRingsDef_1072 D a la mvpolyPolyAbsDef_78.1 mvpolyPolyAbsDef_78.2) ∪
    Prod.snd '' G
  let sum_eq_lem_2612 : (F → F) → Set F := fun δ => {a 1, (a 1)⁻¹, algebraMap K F (8 * κ / π), Y δ, Y' δ, Y δ / 1 ^ 3,
    Y' δ / 1 ^ 3, Y δ / a 1 ^ 3, Y' δ / a 1 ^ 3} ∪ Set.range a ∪
    Set.range (fun mvpolyPolyAbsDef_78 : Fin 4 × Fin 4 => polynomialRingsDef_1072 D a la mvpolyPolyAbsDef_78.1 mvpolyPolyAbsDef_78.2) ∪ Prod.snd '' G ∪ (fun s : ℕ × F => s.2 / a 1 ^ s.1) '' G
  have hbf : base.Finite :=
    (((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_range _)).union (hG.image _)
  have htf : ∀ δ, (sum_eq_lem_2612 δ).Finite := fun δ =>
    ((((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_range _)).union (hG.image _)).union (hG.image _)
  obtain ⟨C, ⟨core⟩, core_arithmetic_mem_lem_832, hcov, hlast⟩ := hW base sum_eq_lem_2612 hbf htf
  have hN : ∀ x, FinPlaceDetStruct K (C.S x).polynomial_rings_lt_lem_158 := fun x => (core_arithmetic_mem_lem_832 x).2
  have hc : ∀ x, LevelSeven.IsCoreArithmeticExistsPred284 (C.S x) ∅ := fun x => (core_arithmetic_mem_lem_832 x).1
  have h1 : (1 : F) ∈ base := by simp [base]
  have polynomial_rings_lt_lem_106 : a 1 ∈ base := by simp [base]
  have hab : ∀ i, a i ∈ base := fun i => by simp [base]
  have hpb : ∀ i j, polynomialRingsDef_1072 D a la i j ∈ base := fun i j => Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have hyb : sumDef_200 ∈ base ∧ core_arithmetic_le_lem_1694 ∈ base := ⟨by simp [base], by simp [base]⟩
  have h_eq_hyp_696 : ∀ s ∈ G, s.2 ∈ base := fun s hs => Or.inr ⟨s, hs, rfl⟩
  have h_tendsto_hyp_58 : ∀ δ, a 1 ∈ sum_eq_lem_2612 δ ∧ (a 1)⁻¹ ∈ sum_eq_lem_2612 δ := fun δ => ⟨by simp [sum_eq_lem_2612], by simp [sum_eq_lem_2612]⟩
  have hcov' : ∀ w ∈ PolynomialRingsNs106 K (a 1), ∃ x, (C.S x).polynomial_rings_lt_lem_158.IsEquiv w := fun w hw =>
    hcov (a 1) polynomial_rings_lt_lem_106 1 h1 w (by rwa [div_one])
  obtain ⟨x0, hx0⟩ := combinatorics_graph_exists_lem_354 C core hN h1 polynomial_rings_lt_lem_106 (fun δ => (h_tendsto_hyp_58 δ).1) hD
  obtain ⟨θ, hθ, hF, hF'⟩ : ∃ θ < 0, ConvexMeasureNs1988 C Y (a 1) 3 θ ∧ ConvexMeasureNs1988 C Y' (a 1) 3 θ :=
    CoreArithmeticNs3784.core_arithmetic_prop_of_norm_lem_14 C core hN hs h2 hμ hκ hπ hy0 hy1 h1 hab hpb hyb fun δ =>
      ⟨(h_tendsto_hyp_58 δ).1, (h_tendsto_hyp_58 δ).2, by simp [sum_eq_lem_2612], fun i => Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))),
        fun i j => Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩)), by simp [sum_eq_lem_2612, Y], by simp [sum_eq_lem_2612, Y']⟩
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : ∀ z : C.V, ¬ IsAbsMemPred56 C (a 1) z → matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (a 1)) = 0 → ∀ d, IsPolynomialRingsIffPred48 ((C.S z).w d (a 1)) = 0 :=
    fun z hz h0 d => by rw [flat (C.S z) matrix_linear_exists_lem_1318 (fun ⟨p, q⟩ => hz (witt_subspace_prop_lem_326 _ (hN z) p q)) h0 d, norm_eventually_lem_12]
  have hsG : ∀ x, IsAbsMemPred56 C (a 1) x → (C.S x).polynomial_rings_lt_lem_158 (a 1 ^ 7 * Y (C.S x).δ0 + Y' (C.S x).δ0) ≤ 1 := by
    intro x hx
    have L := CoreArithmeticCoreNs.matrix_linear_prop_of_mvpoly_poly_lem_14 (C.S x) hx hs h2 hμ hμ1 hsi h_step_hyp_42928 hκ hπ sumDef_200 core_arithmetic_le_lem_1694
    have hs1 : (C.S x).polynomial_rings_lt_lem_158 ((algebraMap K F κ * complexAnalyticDef_42 a ^ 2 * polynomialRingsDef_1072 D a la 0 2 / 2 - a 1 ^ 7 * sumDef_200 - core_arithmetic_le_lem_1694) /
        algebraMap K F π) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hπ)))]
      exact polynomial_rings_eq_lem_5442 _ hx π le_rfl
    rw [show a 1 ^ 7 * Y (C.S x).δ0 + Y' (C.S x).δ0 =
      (algebraMap K F κ * complexAnalyticDef_42 a ^ 2 * polynomialRingsDef_1072 D a la 0 2 / 2 - a 1 ^ 7 * sumDef_200 - core_arithmetic_le_lem_1694) / algebraMap K F π -
      ((algebraMap K F κ * complexAnalyticDef_42 a ^ 2 * polynomialRingsDef_1072 D a la 0 2 / 2 - a 1 ^ 7 * sumDef_200 - core_arithmetic_le_lem_1694) / algebraMap K F π -
        a 1 ^ 7 * Y (C.S x).δ0 - Y' (C.S x).δ0) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hs1 L.le)
  have hb := core_arithmetic_le_lem_1798 hF hF' hθ matrix_linear_exists_lem_1318 polynomial_rings_lt_lem_106 matrix_linear_exists_of_mvpoly_poly_lem_80 hx0 hsG
  refine ⟨matrixDef_10 hc hcov' ⟨x0, hx0⟩, convex_measure_eq_zero_lem_160 core hN hc hcov' ⟨x0, hx0⟩ G hD h1 polynomial_rings_lt_lem_106 h_eq_hyp_696
    (fun δ => ⟨(h_tendsto_hyp_58 δ).1, (h_tendsto_hyp_58 δ).2, fun s hs => ⟨Or.inl (Or.inr ⟨s, hs, rfl⟩), Or.inr ⟨s, hs, rfl⟩⟩⟩) hlast,
    fun x => Y (C.S x.1).δ0, fun x => Y' (C.S x.1).δ0,
    core_arithmetic_prop_lem_1328 hN hc hcov' ⟨x0, hx0⟩ hF hθ matrix_linear_exists_lem_1318 polynomial_rings_lt_lem_106 (fun δ => by simp [sum_eq_lem_2612]) (fun δ => by simp [sum_eq_lem_2612])
      (fun z => (hb z).1) hlast,
    core_arithmetic_prop_lem_1328 hN hc hcov' ⟨x0, hx0⟩ hF' hθ matrix_linear_exists_lem_1318 polynomial_rings_lt_lem_106 (fun δ => by simp [sum_eq_lem_2612]) (fun δ => by simp [sum_eq_lem_2612])
      (fun z => (hb z).2) hlast,
    fun x => CoreArithmeticCoreNs.matrix_linear_prop_of_mvpoly_poly_lem_14 (C.S x.1) x.2 hs h2 hμ hμ1 hsi h_step_hyp_42928 hκ hπ sumDef_200 core_arithmetic_le_lem_1694⟩

end Arithmetic2.ArtinGaloisNs780

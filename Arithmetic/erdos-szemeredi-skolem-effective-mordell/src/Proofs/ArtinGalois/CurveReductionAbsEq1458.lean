module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart26
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticLePart5
public import Proofs.CoreArithmetic.CurveReductionCoeffSumMemPart2

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace ArtinGaloisNs1470

variable {s : ArtinGaloisNs502} {d : ℕ} {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
  {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} {C : ArtinGaloisNs1470 la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}

private theorem abs_eq_lem_1458 (c : s.σ.Γ) : CoreArithmeticNs3424 s.σ.coreArithmeticDef_362 (C.G c) := by
  have e : (C.G c).natDegree = s.σ.coreArithmeticDef_362 := (C.schemes_curves_mem_lem_198 c).coeff_nat_deg_eq_lem s.σ.two_le
  refine ⟨?_, e.le⟩
  rw [← e]
  exact (C.schemes_curves_mem_lem_198 c).artin_galois_eq_lem_3658.monic.coeff_natDegree

variable (hG : CoreArithmeticNs3170 G) (hs : s.CoreArithmeticNs3446 b) (h : C.ArtinGaloisNs30 J b)
include hG hs h

omit hs in
private theorem ArtinGaloisNs30.matrix_linear_exists_of_zmod_lem_2 (η : s.CoreArithmeticStruct60) :
    ∃ L : ArtinGaloisNs1328 Empty X.F, L.CoreArithmeticNs3446 (coreArithmeticDef_1356 X.F J) (G^[2] b) ∧ L.ArtinGaloisNs664 s.σ.coreArithmeticDef_362 (s.coreArithmeticDef_238 η) ∧
      ArtinGaloisNs1122 (C.artinGaloisDef_1550 (s.coreArithmeticDef_2152 η)) (C.artinGaloisDef_428 (s.coreArithmeticDef_2152 η)) L.G ∧
      (C.matrixDef_10 η).T = L.artinGaloisDef_50 (C.artinGaloisDef_1550 (s.coreArithmeticDef_2152 η)) := by
  rcases η with c | v
  · refine ⟨⟨C.G c, Polynomial.X, 0, 1, 1, 1, Empty.elim, Empty.elim⟩, ⟨hG.core_arithmetic_le_lem_78 2 (h.mvpolyPolyDef_636 c),
      (coreArithmeticDef_1356 X.F J).core_arithmetic_le_lem_4300 hG (i := 1), (coreArithmeticDef_1356 X.F J).convex_measure_le_lem_52 hG, (coreArithmeticDef_1356 X.F J).matrix_linear_le_lem_14 hG,
      (coreArithmeticDef_1356 X.F J).matrix_linear_le_lem_14 hG, (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.matrix_linear_le_lem_14 hG, fun c => c.elim, fun c => c.elim⟩,
      ⟨abs_eq_lem_1458 c, ⟨coeff_X_one, natDegree_X_le⟩, mul_one 1⟩, (C.schemes_curves_mem_lem_198 c).artin_galois_eq_lem_3658, ?_⟩
    simp [ArtinGaloisNs1328.artinGaloisDef_50, ArtinGaloisNs1328.mvpolyPolyDef_630, ArtinGaloisNs1470.matrixDef_10, ArtinGaloisNs1470.schemesCurvesDef_380, ArtinGaloisNs502.coreArithmeticDef_2152]
  · have coeff_ne_zero_of_val_lem : C.a v.1.2.2 - C.a v.1.2.1 ≠ 0 := sub_ne_zero.2 (C.injective.ne (Ne.symm v.2.1))
    have core_arithmetic_eq_lem_15176 : ∀ a, (coreArithmeticDef_1356 X.F J).size (C.a a) ≤ G^[0] b := h.value
    have hr : (coreArithmeticDef_1356 X.F J).size (C.a v.1.2.2 - C.a v.1.2.1) ≤ G^[1] b :=
      (coreArithmeticDef_1356 X.F J).combinatorics_graph_le_lem_32 hG (core_arithmetic_eq_lem_15176 _) (core_arithmetic_eq_lem_15176 _)
    refine ⟨⟨C.G s.σ.polynomial_rings_eq_lem_6236, C.π, C.a v.1.2.1, C.a v.1.2.2 - C.a v.1.2.1, (C.a v.1.2.2 - C.a v.1.2.1)⁻¹, 1,
      Empty.elim, Empty.elim⟩, ⟨hG.core_arithmetic_le_lem_78 2 (h.mvpolyPolyDef_636 _), hG.core_arithmetic_le_lem_78 2 h.poly, hG.core_arithmetic_le_lem_78 2 (h.value _),
      hG.up hr (by norm_num), ?_, (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.matrix_linear_le_lem_14 hG, fun c => c.elim, fun c => c.elim⟩,
      ⟨abs_eq_lem_1458 _, C.monic, mul_inv_cancel₀ coeff_ne_zero_of_val_lem⟩, (C.schemes_curves_mem_lem_198 _).artin_galois_eq_lem_3658, ?_⟩
    · show (coreArithmeticDef_1356 X.F J).size (C.a v.1.2.2 - C.a v.1.2.1)⁻¹ ≤ _
      rw [core_arithmetic_le_lem_1478]
      exact hG.up hr (by norm_num)
    · simp [ArtinGaloisNs1328.artinGaloisDef_50, ArtinGaloisNs1328.mvpolyPolyDef_630, ArtinGaloisNs1470.matrixDef_10, ArtinGaloisNs1470.schemesCurvesDef_380, ArtinGaloisNs502.coreArithmeticDef_2152,
        div_eq_inv_mul]

omit hs in
theorem ArtinGaloisNs30.core_arithmetic_le_lem_5804 (η : s.CoreArithmeticStruct60) {u : X.K} (hu : C.IsArtinGaloisEqPred1774 J (s.coreArithmeticDef_2152 η) b u)
    (hreg : (C.matrixDef_10 η).LinearRecurrenceNs u) : (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.size ((C.matrixDef_10 η).artinGaloisDef_116 u) ≤ jump G b := by
  obtain ⟨L, hL, h_coeff_eq_hyp_48, hxy, hT⟩ := ArtinGaloisNs30.matrix_linear_exists_of_zmod_lem_2 hG h η
  have hn : 0 < s.σ.coreArithmeticDef_362 := by
    have := s.σ.two_le
    unfold WittSubspaceNs8.coreArithmeticDef_362
    omega
  have hm : 0 < s.coreArithmeticDef_238 η := by cases η <;> simp [ArtinGaloisNs502.coreArithmeticDef_238, s.β.d_pos]
  exact hG.core_arithmetic_le_lem_386 (n := 2 + 120) (by norm_num)
    (ArtinGaloisNs1328.CoreArithmeticNs3446.core_arithmetic_le_lem_5804 hG hL hn hm h_coeff_eq_hyp_48 hxy hT (CombinatoricsGraphNs782.mono hu (hG.core_arithmetic_le_lem_78 2 le_rfl)) hreg)

omit hs in
theorem ArtinGaloisNs30.prod_le_of_card_lem (η : s.CoreArithmeticStruct60) {κ : Type} [Fintype κ] (hκ : Nat.card κ ≤ b) {u : κ → X.K}
    (hu : ∀ a, C.IsArtinGaloisEqPred1774 J (s.coreArithmeticDef_2152 η) b (u a)) (hreg : ∀ a, (C.matrixDef_10 η).LinearRecurrenceNs (u a)) {γ : κ → ℕ}
    (hγ : ∀ a, γ a ≤ b) : (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.size ((C.matrixDef_10 η).artinGaloisDef_116 (∏ a, u a ^ γ a)) ≤ jump^[2] G b := by
  have hH := hG.abs_le_lem_2052 1
  have hu1 : ∀ a, C.IsArtinGaloisEqPred1774 J (s.coreArithmeticDef_2152 η) ((jump^[1] G)^[1] b) (u a ^ γ a) :=
    fun a => CombinatoricsGraphNs782.pow hH (i := 0) (hu a) (hγ a)
  have hp : C.IsArtinGaloisEqPred1774 J (s.coreArithmeticDef_2152 η) ((jump^[1] G)^[2] b) (∏ a, u a ^ γ a) :=
    CombinatoricsGraphNs782.sum_prod_mem_of_mvpoly_poly_lem hH (i := 1) (hH.card_le_lem_1088 (hH.core_arithmetic_le_lem_78 1 hκ)) fun a _ => hu1 a
  have h_step_hyp_34394 : (C.matrixDef_10 η).LinearRecurrenceNs (∏ a, u a ^ γ a) := IsIntegral.prod _ fun a _ => (hreg a).pow _
  exact hG.core_arithmetic_le_lem_1664 (k := 1) (n := 3) (by norm_num) (hG.core_arithmetic_le_lem_6656 (k := 1) (l := 1) (i := 2) le_rfl
    (ArtinGaloisNs30.core_arithmetic_le_lem_5804 hG (h.mono (hH.core_arithmetic_le_lem_78 2 le_rfl)) η hp h_step_hyp_34394))

theorem ArtinGaloisNs30.core_arithmetic_le_lem_6306 (η : s.CoreArithmeticStruct60) {u : X.K} (hu : C.IsArtinGaloisEqPred1774 J (s.coreArithmeticDef_2152 η) b u)
    (hreg : (C.matrixDef_10 η).LinearRecurrenceNs u) : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size ((C.matrixDef_10 η).coeffSumDef u) ≤ jump^[2] G b := by
  have hH := hG.abs_le_lem_2052 1
  have IsPolyCoeffNatDegLePred6 : (C.matrixDef_10 η).degree_2 = s.σ.coreArithmeticDef_362 * s.coreArithmeticDef_238 η := C.finrank_nat_deg_abs_eq_lem η
  have hD : (C.matrixDef_10 η).degree_2 ≤ (jump^[1] G)^[4] b := by
    rw [IsPolyCoeffNatDegLePred6]
    exact hH.tensor_liouville_le_lem_8 (hs.model.core_arithmetic_le_lem_2126 hH (i := 0)) (hH.up (hs.deg_abs_le_lem_2 hH (i := 0) η) (by norm_num))
  have matrix_linear_mem_lem_1702 : ∀ j < (C.matrixDef_10 η).degree_2,
      (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.size ((C.matrixDef_10 η).artinGaloisDef_116 (u ^ (j + 1))) ≤ (jump^[1] G)^[6] b := by
    intro j hj
    have hp : C.IsArtinGaloisEqPred1774 J (s.coreArithmeticDef_2152 η) ((jump^[1] G)^[5] b) (u ^ (j + 1)) :=
      CombinatoricsGraphNs782.pow hH (i := 4) (CombinatoricsGraphNs782.mono hu (hH.core_arithmetic_le_lem_78 4 le_rfl)) (le_trans (by omega) hD)
    exact hG.core_arithmetic_le_lem_6656 (k := 1) (l := 1) (i := 5) le_rfl
      (ArtinGaloisNs30.core_arithmetic_le_lem_5804 hG (h.mono (hH.core_arithmetic_le_lem_78 5 le_rfl)) η hp (hreg.pow _))
  exact hG.core_arithmetic_le_lem_1664 (k := 1) (n := 7) (by norm_num) (hG.core_arithmetic_le_lem_6656 (k := 1) (l := 1) (i := 6) le_rfl
    (Frame.LinearRecurrenceNs.core_arithmetic_le_lem_6306 hG hreg (hD.trans (hH.up le_rfl (by norm_num))) matrix_linear_mem_lem_1702))

end ArtinGaloisNs1470

end Arithmetic2.CurveReduction

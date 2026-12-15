import Proofs.ArtinGalois.ArtinGaloisNs2080CoreArithmeticNs2466
import Proofs.ArtinGalois.PArtinGaloisIff

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ArtinGaloisNs2080.CoreArithmeticNs16
open Matrix Complex MvPolynomial PureShimura PureShimura.PolynomialRingsNs280 MatrixLinearNs642.B PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs806.Ab PureShimura.H
open PureShimura.ArtinGaloisNs2080 hiding PolynomialRingsNs410
open PureShimura.ArtinGaloisNs2080.P
open PureShimura.MatrixLinearNs806 (deriv_dvd_lem SL IsMatrixLinearLtPred46 IsMatrixLinearExistsPred20 core_arithmetic_dvd_lem_168 matrix_eq_lem_450 artin_galois_eq_lem_6518 matrix_dvd_lem_12 core_arithmetic_eq_lem_21510)
open PureShimura.MatrixLinearNs806.ComplexAnalyticNs158 (idealSubmoduleDef matrix_linear_mem_of_coeff_lem witt_subspace_eq_lem_746)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open scoped IntermediateField

theorem artin_galois_prop_lem_400 (kf : PureShimuraBounds.ArtinGaloisNs2080.IsGaloisExistsPred2) (g : PureShimuraBounds.ArtinGaloisNs2080.IsPolynomialRingsExistsPred296) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (cn : IsDiffAbsExistsPred) (wz : IsMatrixLinearExistsPred20) (pc : MatrixLinearNs806.TensorLiouvilleNs122)
    (hk : MatrixLinearNs806.IsMatrixLinearExistsPred430) : PureShimuraBounds.ArtinGaloisNs2080.MatrixLinearNs2598 := fun F D C R k hI matrix_linear_le_lem_842 => by
  obtain ⟨sd, -, zeta, -, c, k₀, z, y, w, -, hq, -, -⟩ := hI
  obtain ⟨θ, a1, core_arithmetic_le_lem_4728, e⟩ := (kf R sd.1).2.2.2
  have hasDerivDef_8 : IsArtinGaloisMemPred14 C θ := ⟨core_arithmetic_le_lem_4728, e.ge (IntermediateField.subset_adjoin ℚ {z : ℂ | PureShimuraBounds.PolynomialRingsNs410 R z} zeta)⟩
  have H := (g D C c k₀ w R z θ hq hasDerivDef_8 e.ge).2.2
  have B := (C.base 3 three_pos dvd_rfl).1
  have IsCoreArithmeticLePred110 : ∀ γ x, D.detDef_26 γ x ^ k = D.detDef_26 γ x ^ k₀ := by
    rcases eq_or_ne k k₀ with rfl | ne
    · exact fun _ _ => rfl
    obtain ⟨d, hd⟩ : ∃ d, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ x ∈ D.X, D.detDef_26 (IsAbsPropPred2 D γ) x ^ (d + 1) = 1 := by
      have e : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ x ∈ D.X, D.detDef_26 (IsAbsPropPred2 D γ) x ^ k = D.detDef_26 (IsAbsPropPred2 D γ) x ^ k₀ := fun γ a x b =>
        let ⟨i, hi⟩ := Function.ne_iff.1 (B.model.ne x b)
        mul_right_cancel₀ hi (((matrix_linear_le_lem_842 i).2 γ a x b).symm.trans ((mvpoly_poly_eq_lem_2286 w i).2 γ a x b))
      rcases ne.lt_or_gt with h | h <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h <;> refine ⟨d, fun γ a x b => ?_⟩ <;>
        have := e γ a x b <;> rw [add_assoc, pow_add] at this
      · exact (mul_eq_left₀ (pow_ne_zero _ (schemesCurvesDef_654 cn (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 a) b).1)).1 this.symm
      · exact (mul_eq_left₀ (pow_ne_zero _ (schemesCurvesDef_654 cn (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 a) b).1)).1 this
    obtain ⟨i₀, h0⟩ : ∃ i, mvpolyPolyDef_720 C i D.y₀ ≠ 0 := Function.ne_iff.1 (B.model.ne _ mvpoly_poly_coeff_le_lem_62)
    obtain ⟨I, hI⟩ : ∃ I, PureShimura.MatrixLinearNs806.deriv_dvd_lem c (mvpolyPolyDef_720 C ∘ I) D.y₀ ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl B c _ mvpoly_poly_coeff_le_lem_62).2
    have cs : ∀ i, ∃ a, ∀ x ∈ D.X, mvpolyPolyDef_720 C i₀ x ^ d * mvpolyPolyDef_720 C i x = a := fun i => by
      have f := witt_subspace_eq_lem_688 (polynomial_rings_eq_lem_1772 (mvpoly_poly_eq_lem_2286 w i₀) d) (mvpoly_poly_eq_lem_2286 w i)
      obtain ⟨P, a, b⟩ := (w.2 0 _).1 ⟨f.1, fun γ a x b => (f.2 γ a x b).trans (by
        rw [← add_one_mul, pow_mul, ← IsAbsPropPred2, hd γ a x b, one_pow, mul_zero, pow_zero])⟩
      refine ⟨eval 0 P, fun x h => (b x h).trans ?_⟩
      rw [← zero_smul ℂ (C.θ 3 x), MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 a, pow_zero, one_mul]
    choose a ha using cs
    haveI : IsEmpty (Fin c.N) := ⟨fun p => mul_ne_zero (pow_ne_zero _ (pow_ne_zero d h0)) hI ((matrix_det_card_eq_lem_2 c hc ce cn (F := mvpolyPolyDef_720 C ∘ I) mvpoly_poly_coeff_le_lem_62
      (polynomial_rings_eq_lem_1772 (mvpoly_poly_eq_lem_2286 w i₀) d).1.1 fun _ => (mvpoly_poly_eq_lem_2286 w _).1.1).symm.trans ((det_eq_lem_24 c (F' := fun l _ => a (I l)) (fun l => ha _)
        mvpoly_poly_coeff_le_lem_62).trans (det_eq_zero_of_column_eq_zero p.succ fun l => by simp)))⟩
    obtain ⟨G, -, e⟩ := matrix_linear_exists_lem c hc ce mvpoly_poly_coeff_le_lem_62
    have e1 : D.pm D.y₀ = 0 := e.symm.trans (Matrix.ext fun i j => by simp [mul_apply])
    have e2 : (D.mvpoly_poly_coeff_ne_zero_lem D.y₀)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ * 1 = 0 := mvpoly_poly_coeff_eq_lem_76 fun u v => by
      rw [← ComplexAnalyticNs6.ComplexAnalyticNs104.complex_analytic_eq_lem_162, ← ComplexAnalyticNs6.ComplexAnalyticNs104.complex_analytic_eq_lem_216, e1]; simp
    rw [mul_one, ((isUnit_iff_isUnit_det _).2 (det_eq_lem_170 (D := D))).mul_left_eq_zero, transpose_eq_zero] at e2
    simp [PolynomialRingsNs280.detDef_26, e2]
  refine ⟨θ, a1, core_arithmetic_le_lem_4728.isAlgebraic.extendScalars Int.cast_injective, fun σ x x' x'' u v α β e a b m m' l i j => ?_⟩
  obtain ⟨β', -, l', -, U⟩ := hk D D (MatrixLinearNs806.matrixLinearDef_1564 C) (MatrixLinearNs806.matrixLinearDef_1564 C) σ α x x' x'' u v (pc D D C C) a m m'
  obtain ⟨u', m₁, core_arithmetic_iff_lem_206⟩ := C.inv _ _ _ _ m
  have c1 : MatrixLinearNs806.CoreArithmeticNs3900 u := (C.wf _ _ _ _ m).2.2.2.1
  have c2 : MatrixLinearNs806.CoreArithmeticNs3900 v := (C.wf _ _ _ _ m').2.2.2.1
  have := MatrixLinearNs806.matrix_inj_eq_lem_12 (v := fun _ => 1) fun N p => MatrixLinearNs806.matrix_eq_lem_2002 (core_arithmetic_iff_lem_206 N p)
  rw [MatrixLinearNs806.matrix_eq_lem_62, MatrixLinearNs806.core_arithmetic_eq_lem_19852] at this
  obtain rfl : β = β' := MatrixLinearNs806.inj_tot_deg_eq_lem (by
    rw [← mul_one (MatrixLinearNs806.injDef_100 β), ← this, ← mul_assoc, ← (MatrixLinearNs806.matrix_iff_lem_62 c1 c2).1 l, (MatrixLinearNs806.matrix_iff_lem_62 c1 c2).1 l', mul_assoc, this, mul_one])
  obtain ⟨M, p, U⟩ := U 3 three_pos
  obtain ⟨s, s0, t, -⟩ := H σ u α β M e a b p (fun y y' r => (U y y' r).imp fun _ => And.left) x x' ⟨u, m, artin_galois_eq_lem_6518⟩
  rw [IsCoreArithmeticLePred110, IsCoreArithmeticLePred110, ← div_div, ← div_div, map_div₀]
  exact ((congrArg₂ (· / ·) (t i).2 (t j).1).trans (mul_div_mul_left _ _ s0)).symm

end PureShimuraBounds.ArtinGaloisNs2080.CoreArithmeticNs16

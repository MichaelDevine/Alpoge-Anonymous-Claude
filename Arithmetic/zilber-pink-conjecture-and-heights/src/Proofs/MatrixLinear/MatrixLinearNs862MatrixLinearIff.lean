import Proofs.MatrixLinear.MixedShimuraCoreArithmetic830
import Proofs.TensorLiouville.OptimalSubvarietiesPolynomialRingsMem
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq
import Proofs.PolynomialRings.CoreArithmeticNs170MatrixLinearEq
import Proofs.CoreArithmetic.MatrixLinearNs806MatrixEq2002

set_option autoImplicit false
noncomputable section
namespace MixedShimura.MatrixLinearNs862
open PureShimura CoreArithmeticNs3622 Matrix PureShimura.MatrixLinearNs806.CoreArithmeticNs170

theorem matrix_linear_iff_lem_200 (x : CoreArithmeticStruct38) {D : PolynomialRingsNs280} {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1) (U : MatrixLinearNs1520 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) :
    D.ConvexMeasureNs1540 U y ↔ D.ConvexMeasureNs1540 (U.map (submoduleDef_162 γ).mulVecLin) (arithmeticAction γ y) := by
  have f : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1, ∀ U y, D.ConvexMeasureNs1540 U y → D.ConvexMeasureNs1540 (U.map (submoduleDef_162 γ).mulVecLin) (arithmeticAction γ y) := fun γ h U y a =>
    let n := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 x.lv x.complex_analytic_eq_lem_634 (((x.lv D 1).1 γ).1 h).1 (WittSubspaceNs26.abelian_heights_eq_lem_404 a)).1
    ⟨n.1, n.2.1, WittSubspaceNs26.matrix_linear_mem_lem_124 a.2.2⟩
  have i : submoduleDef_162 γ⁻¹ * submoduleDef_162 γ = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by
    rw [γ.inv_mul]; exact Matrix.map_one _ (map_zero _) (map_one _))
  refine ⟨f γ h U y, fun a => ?_⟩
  have := f _ (inv_mem h) _ _ a
  rwa [MatrixLinearNs806.matrix_linear_eq_lem_4446, ← Submodule.map_comp, ← mulVecLin_mul, i, mulVecLin_one, Submodule.map_id] at this

theorem matrix_linear_eq_lem_12080 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (y : CoreArithmeticStruct132) (t : IsComplexAnalyticExistsPred34) : IsMatrixLinearIffPred20 := by
  intro g r B 𝔲 E₂ e₂ 𝔥 G γ δ hδ pd hγ sat
  obtain ⟨m1, log_sum_prod_exists_lem, -⟩ := a.l.val_fld_366 g r g r
  obtain ⟨β, mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406⟩ := log_sum_prod_exists_lem 1 γ (fun _ => one_mulVec _) hγ
  obtain ⟨h_step_hyp_41076, val_lt_lem_128⟩ := OptimalSubvarieties.matrix_linear_exists_lem_996 a.G β 𝔥
  have k : ∀ s, ∀ T ∈ OptimalSubvarieties.absDef_574 g r, OptimalSubvarieties.ConvexMeasureNs1540 𝔥 (OptimalSubvarieties.zmodDef_96 s T) ↔ OptimalSubvarieties.ConvexMeasureNs1540 h_step_hyp_41076 (OptimalSubvarieties.zmodDef_96 s (MatrixLinearNs2372.arithmeticAction γ.1 T)) := fun s T hT => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := ((OptimalSubvarieties.matrix_linear_dvd_lem_14 a.G a.l mvpoly_poly_eq_lem_1986 val_lt_lem_128).2.2 _ h.1).2.1 h
      rwa [polynomial_rings_eq_lem_4406 s ((m1 _ _).1.1 h.1).1 T hT, OptimalSubvarieties.core_arithmetic_eq_lem_248] at this
    · have s0 := ((m1 _ _).1.1 h.1).1
      have e := polynomial_rings_eq_lem_4406 s s0 T hT
      rw [OptimalSubvarieties.core_arithmetic_eq_lem_248] at e
      have := ((OptimalSubvarieties.matrix_linear_dvd_lem_14 a.G a.l (OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l mvpoly_poly_eq_lem_1986) (OptimalSubvarieties.artin_galois_eq_lem_822 β val_lt_lem_128)).2.2 _ h.1).2.1 h
      rwa [← e, OptimalSubvarieties.matrix_linear_eq_lem_4446 a.G a.l mvpoly_poly_eq_lem_1986 ((m1 _ _).1.2 ⟨s0, hT⟩)] at this
  have i := OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l hγ
  have k' : ∀ s, ∀ T ∈ OptimalSubvarieties.absDef_574 g r, OptimalSubvarieties.ConvexMeasureNs1540 𝔥 (OptimalSubvarieties.zmodDef_96 s (MatrixLinearNs2372.arithmeticAction γ⁻¹.1 T)) ↔ OptimalSubvarieties.ConvexMeasureNs1540 h_step_hyp_41076 (OptimalSubvarieties.zmodDef_96 s T) := fun s T hT => by
    have := OptimalSubvarieties.matrix_linear_eq_lem_4446 a.G a.l i hT
    rw [inv_inv] at this
    rw [k s _ (OptimalSubvarieties.polynomial_rings_mem_lem_578 a.G a.l i hT), this]
  obtain ⟨η, h1, -, h2, -⟩ := (t g r B).1 γ hγ δ hδ
  obtain ⟨ε, e⟩ := (y.lp _ _ _ e₂ pd).2.1 1 η
  have ac : ∀ p q, arithmeticAction ε (MatrixLinearNs806.card_abs_prod_le_lem e₂ p q) = MatrixLinearNs806.card_abs_prod_le_lem e₂ p (arithmeticAction η q) := fun p q => by rw [polynomial_rings_eq_lem_1488 e, WittSubspaceNs26.core_arithmetic_eq_lem_248]
  have l1 : ε ∈ E₂.core_arithmetic_eq_of_matrix_lem_476 1 := Subgroup.subset_closure ⟨⟨fun z => by
    obtain ⟨c, d, rfl⟩ := abs_exists_lem_418 e₂ z
    rw [e, abs_eq_lem_874, pd.1, pd.1, core_arithmetic_eq_of_matrix_lem_746, core_arithmetic_eq_of_matrix_lem_746, h1.1, Units.val_one, one_mulVec, one_mul, mul_one], Set.Subset.antisymm (by
      rintro _ ⟨z, u, rfl⟩
      obtain ⟨p, q, rfl⟩ := abs_exists_lem_418 e₂ z
      rw [ac]
      exact (pd.2.1 _ _).2 (((pd.2.1 p q).1 u).imp_right (WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 h1))) fun z u => by
      obtain ⟨p, q, rfl⟩ := abs_exists_lem_418 e₂ z
      obtain ⟨q, v, rfl⟩ := h1.2.ge ((pd.2.1 p q).1 u).2
      exact ⟨_, (pd.2.1 p q).2 ⟨((pd.2.1 _ _).1 u).1, v⟩, ac p q⟩⟩, fun _ _ => one_dvd _⟩
  refine ⟨h_step_hyp_41076, G.map (submoduleDef_162 ε).mulVecLin, fun T T' h Z u Z' u' => ?_, fun p z hz => and_congr (k _ _ hz.1) ?_⟩
  · have n := ((m1 _ _).1.1 h.1).2
    exact (k' Z Z' u'.1).1 (sat T _ ((k' T T' n).2 h) Z u _ (((OptimalSubvarieties.matrix_linear_dvd_lem_14 a.G a.l i ((a.l.val_fld_1450 g r _
      ((a.l.val_fld_346 g r).2.2.1 _ i).1).2.1 𝔲)).2.2 T' n).2.2.1.le ⟨Z', u', rfl⟩))
  · rw [matrix_linear_iff_lem_200 x l1, ac, (h2 z hz).2]
end MixedShimura.MatrixLinearNs862

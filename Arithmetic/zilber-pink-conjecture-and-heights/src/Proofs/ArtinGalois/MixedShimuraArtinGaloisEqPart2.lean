import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268
import Proofs.TensorLiouville.MixedShimuraArtinGaloisEq

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open PureShimura CoreArithmeticNs3622 MatrixLinearNs2372.F Matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r}

theorem artin_galois_eq_lem_1064 {n : ℕ} (γ δ : matrixLinearDef_768 n) (y : IsPolynomialRingsEqPred490 n ℝ) : arithmeticAction (δ * γ) y = arithmeticAction δ (arithmeticAction γ y) := by
  have : (δ * γ).1.map (Int.cast : ℤ → ℝ) = δ.1.map Int.cast * γ.1.map Int.cast := Matrix.map_mul (f := Int.castRingHom ℝ)
  simp only [arithmeticAction, this, mulVec_mulVec]
theorem artin_galois_eq_lem_8122 {n : ℕ} (y : IsPolynomialRingsEqPred490 n ℝ) : arithmeticAction 1 y = y := by
  have : (1 : matrixLinearDef_768 n).1.map (Int.cast : ℤ → ℝ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  simp only [arithmeticAction, this, one_mulVec]
theorem submodule_eq_lem_66 (x : B.P r) : matrix_linear_eq_lem_120 1 1 x = x := Prod.ext (OptimalSubvarieties.core_arithmetic_eq_lem_248 _) (artin_galois_eq_lem_8122 _)
theorem submodule_eq_lem_418 (a : CoreArithmeticStruct268) {γ γ' : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r)} (h : OptimalSubvarieties.MatrixLinearNs1276 γ) (h' : OptimalSubvarieties.MatrixLinearNs1276 γ') (δ δ' : matrixLinearDef_768 B.D.n) {x : B.P r} (hx : x ∈ B.X r) :
    matrix_linear_eq_lem_120 (γ' * γ) (δ' * δ) x = matrix_linear_eq_lem_120 γ' δ' (matrix_linear_eq_lem_120 γ δ x) := Prod.ext (OptimalSubvarieties.core_arithmetic_eq_lem_24950 a.G a.l h h' hx.1) (artin_galois_eq_lem_1064 _ _ _)
theorem norm_exists_lem_180 (a : CoreArithmeticStruct268) {γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r)} (h : OptimalSubvarieties.MatrixLinearNs1276 γ) (δ : matrixLinearDef_768 B.D.n) {x : B.P r} (hx : x ∈ B.X r) :
    matrix_linear_eq_lem_120 γ⁻¹ δ⁻¹ (matrix_linear_eq_lem_120 γ δ x) = x := by rw [← submodule_eq_lem_418 a h (OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l h) _ _ hx, inv_mul_cancel, inv_mul_cancel, submodule_eq_lem_66]
theorem core_arithmetic_le_lem_6248 (lv : F.CanonicalHeights) (D : PolynomialRingsNs280) {M' : ℕ} (h : M' ∣ M) : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ D.core_arithmetic_eq_of_matrix_lem_476 M' := fun γ u =>
  ((lv D M').1 γ).2 ⟨(((lv D M).1 γ).1 u).1, fun i j => (Int.natCast_dvd_natCast.2 h).trans ((((lv D M).1 γ).1 u).2 i j)⟩
theorem artin_galois_mem_lem_1248 {W : Set (B.P r)} {x : B.P r} (h : x ∈ W) : x ∈ abelian_heights_le_lem_94 M W := ⟨1, one_mem _, 1, one_mem _, x, h, (submodule_eq_lem_66 x).symm⟩
theorem matrix_linear_subset_lem_24 {W W' : Set (B.P r)} (h : W ⊆ W') : abelian_heights_le_lem_94 M W ⊆ abelian_heights_le_lem_94 M W' := fun _ ⟨γ, a, δ, b, x, c, e⟩ => ⟨γ, a, δ, b, x, h c, e⟩
theorem artin_galois_exists_lem_600 (a : CoreArithmeticStruct268) {W : Set (B.P r)} (hW : W ⊆ B.X r) {z : B.P r} (h : z ∈ abelian_heights_le_lem_94 M W) : ∃ x ∈ W, x ∈ abelian_heights_le_lem_94 M {z} ∧ z ∈ abelian_heights_le_lem_94 M {x} :=
  let ⟨γ, u, δ, v, x, c, e⟩ := h
  ⟨x, c, ⟨γ⁻¹, inv_mem u, δ⁻¹, inv_mem v, z, rfl, by rw [e]; exact (norm_exists_lem_180 a (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u) δ (hW c)).symm⟩, γ, u, δ, v, x, rfl, e⟩
theorem matrix_linear_eq_lem_8302 (a : CoreArithmeticStruct268) {W : Set (B.P r)} (hW : W ⊆ B.X r) : abelian_heights_le_lem_94 M (abelian_heights_le_lem_94 M W) ⊆ abelian_heights_le_lem_94 M W := by
  rintro _ ⟨γ, u, δ, v, _, ⟨γ', u', δ', v', x, c, rfl⟩, rfl⟩
  exact ⟨γ * γ', mul_mem u u', δ * δ', mul_mem v v', x, c, (submodule_eq_lem_418 a (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u') (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u) _ _ (hW c)).symm⟩
theorem artin_galois_le_lem_2424 (a : CoreArithmeticStruct268) {l : B.L r} {x : B.P r} (h : ConvexMeasureNs1540 l x) (u : OptimalSubvarieties.subsetEqualIndicator g 𝔲 ≤ l.1) : tensorLiouvilleDef_70 𝔲 x ≤ l :=
  ⟨sup_le (h.1.matrix_linear_le_lem_1848 a.l) u, sInf_le ⟨h.2.2.1, h.2.2.2⟩⟩
theorem artin_galois_mem_lem_78 (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (IsMatrixSumEqPred2 : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲) {γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r)} (h : OptimalSubvarieties.MatrixLinearNs1276 γ) {δ : matrixLinearDef_768 B.D.n} (h' : δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3)
    {x : B.P r} (hx : x ∈ B.X r) : matrix_linear_eq_lem_120 γ δ x ∈ B.X r ∧ matrix_linear_eq_lem_120 γ δ '' submoduleAbsDef (tensorLiouvilleDef_70 𝔲 x) x = submoduleAbsDef (tensorLiouvilleDef_70 𝔲 (matrix_linear_eq_lem_120 γ δ x)) (matrix_linear_eq_lem_120 γ δ x) ∧
      finrankDef_12 (tensorLiouvilleDef_70 𝔲 (matrix_linear_eq_lem_120 γ δ x)) (matrix_linear_eq_lem_120 γ δ x) = finrankDef_12 (tensorLiouvilleDef_70 𝔲 x) x := by
  obtain ⟨η, -, -, t1, t2⟩ := (poly_exists_lem_24 g r B).1 γ h δ h'
  obtain ⟨l', -, -, -, matrix_linear_le_lem_2088⟩ := t2 (tensorLiouvilleDef_70 𝔲 x)
  obtain ⟨-, -, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, matrix_linear_prop_lem_1706⟩ := matrix_linear_le_lem_2088 x (((l1 g r B).2 _ x).1 ((l1 g r B).1 𝔲 IsMatrixSumEqPred2 x hx).1).1
  rw [matrix_linear_prop_lem_1706 𝔲 rfl] at matrix_linear_lt_lem_352 matrix_linear_eq_lem_12402
  exact ⟨(t1 x hx).1, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402⟩
theorem CoreArithmeticNs3622.PolynomialRingsNs1906.move {l : B.L r} {val_fld_1926 t} {x z : B.P r} {x'} (l1 : IsFinrankIffPred4) (h : PolynomialRingsNs1906 l val_fld_1926 t x x') (hz : z ∈ submoduleAbsDef l x) : PolynomialRingsNs1906 l val_fld_1926 t z x' :=
  ⟨((((l1 g r B).2 l x).2 h.1).2.2.1 z hz).1, ⟨h.2.1.1, by simpa using sub_mem h.2.1.2 hz.1.2⟩, h.2.2.1,
    ⟨h.2.2.2.1.1, by simpa using sub_mem h.2.2.2.1.2 hz.2.2⟩, h.2.2.2.2⟩

section
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {PolynomialRingsNs272 : Set A → Prop} (n1 : WittSubspaceWeightNs10) (no : ArtinGaloisStruct628 X 𝓕)
theorem artin_galois_le_lem_576 {W Z : Set A} (h : PolynomialRingsNs272 Z) (s : W ⊆ Z) : defect X 𝓕 PolynomialRingsNs272 W ≤ dim X 𝓕 Z - dim X 𝓕 W :=
  sub_le_sub_right (by exact_mod_cast Nat.sInf_le (s := {n | ∃ S, PolynomialRingsNs272 S ∧ W ⊆ S ∧ dim X 𝓕 S = n}) ⟨Z, h, s, rfl⟩) _
include n1 no
theorem artin_galois_eq_of_abs_lem_16 {W Z : Set A} (h : IsLeast {Z | PolynomialRingsNs272 Z ∧ W ⊆ Z} Z) : defect X 𝓕 PolynomialRingsNs272 W = dim X 𝓕 Z - dim X 𝓕 W := by
  refine le_antisymm (artin_galois_le_lem_576 h.1.1 h.1.2) (sub_le_sub_right ?_ _)
  obtain ⟨Z', u, v, e⟩ := Nat.sInf_mem (s := {n | ∃ S, PolynomialRingsNs272 S ∧ W ⊆ S ∧ dim X 𝓕 S = n}) ⟨_, Z, h.1.1, h.1.2, rfl⟩
  exact_mod_cast ((n1 A X 𝓕 no).2.2.2.1 _ _ (h.2 ⟨u, v⟩)).trans e.le
theorem matrix_linear_exists_lem_1428 (PolynomialRingsNs272 : Set A → Prop) {V W₀ : Set A} (h : Subvariety X 𝓕 W₀) (s : W₀ ⊆ V) :
    ∃ W, W₀ ⊆ W ∧ Optimal X 𝓕 PolynomialRingsNs272 V W ∧ defect X 𝓕 PolynomialRingsNs272 W ≤ defect X 𝓕 PolynomialRingsNs272 W₀ := by
  have IsMvpolyPolyCardExistsPred10 : BddAbove (dim X 𝓕 '' {W | Subvariety X 𝓕 W ∧ W₀ ⊆ W ∧ W ⊆ V ∧ defect X 𝓕 PolynomialRingsNs272 W ≤ defect X 𝓕 PolynomialRingsNs272 W₀}) :=
    ⟨dim X 𝓕 V, by rintro _ ⟨W, u, rfl⟩; exact (n1 A X 𝓕 no).2.2.2.1 _ _ u.2.2.1⟩
  obtain ⟨W, ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66⟩, e⟩ := Nat.sSup_mem (by exact ⟨_, W₀, ⟨h, subset_rfl, s, le_rfl⟩, rfl⟩) IsMvpolyPolyCardExistsPred10
  refine ⟨W, complexAnalyticDef_38, ⟨abelianHeightsDef_260, complexAnalyticDef_128, fun W' u v w => lt_of_le_of_lt complexAnalyticDef_66 (not_le.1 fun z => ?_)⟩, complexAnalyticDef_66⟩
  exact absurd (((n1 A X 𝓕 no).2.2.2.2 W abelianHeightsDef_260).2 W' u v) (not_lt.2 ((le_csSup IsMvpolyPolyCardExistsPred10 ⟨W', ⟨u, complexAnalyticDef_38.trans v.le, w, z⟩, rfl⟩).trans e.ge))
end

theorem TensorLiouvilleNs24.artin_galois_exists_lem_360 (G : OptimalSubvarieties.PolynomialRingsStruct232) (k : OptimalSubvarieties.CoreArithmeticStruct312) (S : TensorLiouvilleNs24) {p : S.A} (hp : p ∈ S.X) : ∃ w ∈ S.artin_galois_eq_lem_88 AlgebraicNumbers p, S.mvpolyPolyIdealDef_142 w = 0 := by
  classical
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (S.model.ne p hp)
  obtain ⟨T, hT, h0⟩ := S.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 p hp
  obtain ⟨e, he⟩ := G.f.val_fld_5842 (Finset.univ.image (linear_recurrence_le_lem S.θ c₀ p))
  have m : ∀ c, linear_recurrence_le_lem S.θ c₀ p c ∈ Subfield.closure ((Finset.univ.image (linear_recurrence_le_lem S.θ c₀ p) : Finset ℂ) : Set ℂ) := fun c =>
    Subfield.subset_closure (by simp)
  obtain ⟨x, x1, core_arithmetic_le_lem_5742, L, f1, -, f2⟩ := he _ (linear_recurrence_le_lem S.θ c₀ p) c₀ 1 (∏ i ∈ T, MvPolynomial.X i) (div_self hc)
    ⟨⊥, inferInstance, by simp, fun c c' => IntermediateField.algebraMap_mem _ (⟨_, div_mem (m c') (m c)⟩ : Subfield.closure _)⟩
    (OptimalSubvarieties.mvpoly_poly_prod_iff_lem AlgebraicNumbers T) (by
      simp only [map_prod, eval_X, linear_recurrence_le_lem]
      exact Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 h0 i hi) hc)
  have z : ∀ P, OptimalSubvarieties.Over AlgebraicNumbers P → eval (linear_recurrence_le_lem S.θ c₀ p) P = 0 → eval x P = 0 := fun P o u => x1 P (Ideal.subset_span ⟨o, u⟩)
  have core_arithmetic_eq_lem_5790 : ∀ j (P : MvPolynomial S.κ ℂ), P.IsHomogeneous j → OptimalSubvarieties.Over AlgebraicNumbers P → eval (S.θ p) P = 0 → eval x P = 0 := fun j P u o v =>
    z P o (by rw [OptimalSubvarieties.convex_measure_prop_of_zmod_lem_308, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 u, v, mul_zero])
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := OptimalSubvarieties.tensor_liouville_exists_of_mvpoly_poly_lem (c₀ := c₀) S.model S.derivDef_10
    (by
      have := z (MvPolynomial.X c₀ - 1) (OptimalSubvarieties.schemes_curves_iff_lem.2 ⟨MvPolynomial.X c₀ - 1, by simp⟩) (by simp [linear_recurrence_le_lem, show S.θ p c₀ ≠ 0 from hc])
      rwa [map_sub, eval_X, map_one, sub_eq_zero] at this)
    ⟨T, hT, by simpa only [map_prod, eval_X] using core_arithmetic_le_lem_5742⟩ fun j P u o v => core_arithmetic_eq_lem_5790 j P u o (v p hp)
  refine ⟨w, ⟨abelianHeightsDef_260, ?_⟩, (OptimalSubvarieties.artin_galois_iff_lem_814 k.hRK (S.model.ne w abelianHeightsDef_260)).2 fun c i => ?_⟩
  · rintro _ ⟨j, P, u, o, rfl⟩ v
    have := core_arithmetic_eq_lem_5790 j P u o v
    rw [← complexAnalyticDef_128, OptimalSubvarieties.convex_measure_prop_of_zmod_lem_308, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 u] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (inv_ne_zero complexAnalyticDef_38))
  · have e1 : S.θ w i / S.θ w c = x i / x c := by rw [← complexAnalyticDef_128]; exact (div_div_div_cancel_right₀ complexAnalyticDef_38 _ _).symm
    have al : IsAlgebraic (⊥ : Subfield ℂ) (x i / x c) :=
      (IsAlgebraic.of_finite (⊥ : Subfield ℂ) (⟨_, f2 c i⟩ : L)).algebraMap
    rw [e1]
    exact OptimalSubvarieties.artin_galois_mem_lem_1392 (al.ringHom_of_comp_eq (Subfield.inclusion (bot_le (a := AlgebraicNumbers))) (RingHom.id ℂ) (RingHom.injective _) rfl)
end MixedShimura

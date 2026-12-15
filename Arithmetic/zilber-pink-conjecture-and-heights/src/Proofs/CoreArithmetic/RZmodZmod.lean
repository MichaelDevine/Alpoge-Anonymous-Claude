import Proofs.CoreArithmetic.RArtinGaloisLt
set_option autoImplicit false

noncomputable section
namespace PureShimura.R
open Matrix PureShimura.L
open MatrixLinearNs2372 (matrixMatrixDef_80 ConvexMeasureNs1494)
open scoped Kronecker
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {y z : IsPolynomialRingsEqPred490 n ℝ}

theorem zmodZmodDef (matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (witt_subspace_eq_lem_2272 : MatrixLinearNs2372.MatrixLinearNs2454) (witt_subspace_le_lem_560 : MatrixLinearNs2372.MatrixLinearNs1934) (matrix_linear_le_lem_378 : IsArtinGaloisLtPred84) : IsArtinGaloisExistsPred504 := fun D => by
  obtain ⟨c, hc, H⟩ := core_arithmetic_exists_lem_600 matrix_linear_exists_lem_470 sqrtNormIntegralDef D.n
  choose P χ w using fun y : D.X => H _ (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 y.2)
  have : Nonempty D.X := ⟨⟨_, mem_connectedComponentIn D.mem⟩⟩
  let β := fun y => (P y)⁻¹.1 * MatrixLinearNs540 D.L ℤ * ((P y).1 ⊗ₖ (P y).1)
  have hm : ∀ a b, β a = β b → MatrixLinearNs2814 D.L (P a * (P b)⁻¹).1 := fun a b e => matrix_iff_lem_24.2 (by
    have := congrArg (fun X => (P a).1 * X * ((P b)⁻¹.1 ⊗ₖ (P b)⁻¹.1)) e
    simp only [β, Matrix.mul_assoc, ← mul_kronecker_mul, Units.mul_inv, one_kronecker_one, Matrix.mul_one] at this
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Units.val_mul] using this.symm)
  have h1 := fun y => artin_galois_eq_lem_9362 (hm (Function.invFun β (β y)) y (Function.invFun_eq ⟨y, rfl⟩))
  choose Y z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 using fun y => matrix_linear_le_lem_378 _ _ _ D.mem _ ((h1 y).matrix_linear_nonempty_lem_12 (matrix_linear_eq_lem_8980 _).1 D.mem)
  have polynomialRingsDef_754 := fun y => (matrix_linear_mem_lem_616 y).symm ▸ cont_mem_lem_18 (Y y) (mem_connectedComponentIn (matrix_linear_mem_lem_1776 y))
  let f := fun y => (β y, z y, (P y).1.map (Int.cast : ℤ → ZMod 3))
  have fin : (Set.range f).Finite := ((abs_exists_lem_520 witt_subspace_eq_lem_2272 witt_subspace_le_lem_560 D hc).prod ((matrix_linear_eventually_of_mvpoly_poly_lem D.mem).prod Set.finite_univ)).subset
    (Set.range_subset_iff.2 fun y => ⟨⟨_, _, ⟨y.2, _, w y⟩, rfl⟩, ⟨matrix_linear_mem_lem_1776 y, matrix_linear_ne_zero_lem_38 y⟩, trivial⟩)
  refine ⟨c, (fin.image fun t => P (Function.invFun f t)).toFinset, hc, fun y hy => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x = Function.invFun f (f ⟨y, hy⟩) := ⟨_, rfl⟩
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ : β x = β ⟨y, hy⟩ ∧ z x = z ⟨y, hy⟩ ∧ _ := by
    simpa only [f, Prod.mk.injEq] using (hx ▸ Function.invFun_eq ⟨_, rfl⟩ : f x = f ⟨y, hy⟩)
  have a := hm _ _ e1
  have i := (matrix_linear_eq_lem_8980 (R := ℝ) (P x * (P ⟨y, hy⟩)⁻¹)).1
  have m : artinGaloisDef_1108 ℝ (P x * (P ⟨y, hy⟩)⁻¹) *ᵥ D.y₀ ∈ D.X := by
    have := core_arithmetic_mem_lem_732 (h1 x) (matrix_linear_eq_lem_8980 _).1 D.mem (polynomialRingsDef_754 x) (e2 ▸ polynomialRingsDef_754 ⟨y, hy⟩)
    rwa [mulVec_mulVec, matrixMatrixDef_80, ← matrix_eq_lem_940, e1, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at this
  have artinGaloisDef_260 : IsMatrixLinearEqPred634 D.L D.y₀ (P x * (P ⟨y, hy⟩)⁻¹) := ⟨a, Set.Subset.antisymm
    (Set.image_subset_iff.2 fun _ h => core_arithmetic_mem_lem_570 (artin_galois_eq_lem_9362 a) i D.mem m h) fun v h =>
      ⟨_, core_arithmetic_mem_lem_732 (artin_galois_eq_lem_9362 a) i D.mem m h, by rw [arithmeticAction, mulVec_mulVec, i, one_mulVec]⟩⟩
  refine ⟨_, Subgroup.subset_closure ⟨artinGaloisDef_260, fun p q => ?_⟩, P x, (Set.Finite.mem_toFinset _).2 ⟨_, ⟨_, rfl⟩, congrArg P hx.symm⟩,
    WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 artinGaloisDef_260 hy, χ ⟨y, hy⟩, ?_⟩
  · rw [Units.val_mul, ← (P ⟨y, hy⟩).mul_inv, ← sub_mul, mul_apply]
    exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).1 (congrFun (congrFun matrix_linear_eq_lem_9940 p) k).symm) _
  · have e : artinGaloisDef_1108 ℝ (P x) = artinGaloisDef_1108 ℝ (P x * (P ⟨y, hy⟩)⁻¹) * artinGaloisDef_1108 ℝ (P ⟨y, hy⟩) := by rw [← matrix_eq_lem_940, inv_mul_cancel_right]
    have k := (artin_galois_eq_lem_9362 a).matrix_linear_mem_lem_2370 i
    have t := (artin_galois_eq_lem_9362 a).matrixDef_210 (y := y) i
    convert w ⟨y, hy⟩ using 1
    change (artinGaloisDef_1108 ℝ (P x))ᵀ * -(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L (matrixMatrixDef_80 _ *ᵥ y)) * artinGaloisDef_1108 ℝ (P x) = (artinGaloisDef_1108 ℝ _)ᵀ * -(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L y) * artinGaloisDef_1108 ℝ _
    rw [t, e]
    nth_rewrite 2 [← k]
    simp only [transpose_mul, mul_neg, neg_mul, mul_assoc, matrixMatrixDef_80]
    rw [← mul_assoc (artinGaloisDef_1108 ℝ _⁻¹), (matrix_linear_eq_lem_8980 _).2, one_mul]

end PureShimura.R

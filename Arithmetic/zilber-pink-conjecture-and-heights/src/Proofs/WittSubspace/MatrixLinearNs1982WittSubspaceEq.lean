import Proofs.MatrixLinear.CoreArithmeticNs3740PolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs1048SumEq1622
import Proofs.CombinatoricsGraph.PolynomialRingsNs1000NormAbsLt

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.MatrixLinearNs1982
open Matrix Complex NumberField Module Polynomial PureShimura.L PureShimura.E.MatrixLinearNs1048 PureShimura.Z.PolynomialRingsNs1000
open W (IsPolynomialRingsNeZeroPred IsMvpolyPolyExistsPred54)
variable {D : PolynomialRingsNs280}

theorem witt_subspace_eq_lem_788 {X : CoreArithmeticNs1920 D.n ℝ} (h : X ∈ coeff_eq_lem_6 D.L ℝ) : Xᵀ * matrixMatrixDef_250 D.L D.y₀ = matrixMatrixDef_250 D.L D.y₀ * X := by
  have k : Xᵀ * matrix_linear_mem_lem_2370 D.L ℝ = matrix_linear_mem_lem_2370 D.L ℝ * X := mvpoly_poly_coeff_eq_lem_76 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, matrix_linear_mem_lem_1862 h]
  have c : Commute X (ad D.L ℝ D.y₀) := mvpoly_poly_eq_lem_914.1 h _
  have c' : X * matrixDef_210 D.L D.y₀ = matrixDef_210 D.L D.y₀ * X := (Commute.one_right X).add_right ((c.pow_right 2).smul_right (2 : ℝ))
  rw [matrixMatrixDef_250, mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, mul_assoc, c']
theorem witt_subspace_eq_of_det_lem_2 {Q T : CoreArithmeticNs1920 D.n ℝ} (h : Q.PosDef) (s : Tᵀ * Q = Q * T) {μ : ℂ} (z : (scalar _ μ - T.map ofReal).det = 0) :
    ∃ r : ℝ, μ = r := by
  obtain ⟨P, P', d, e, -, rfl⟩ := matrix_exists_lem_154 h s
  have e1 : scalar _ μ = P.map ofReal * (diagonal fun _ => μ) * P'.map ofReal := by
    rw [scalar_apply, ← smul_one_eq_diagonal, mul_smul_comm, smul_mul_assoc, mul_one, matrix_eq_lem_1016 e]
  rw [e1, matrix_eq_lem_2484, matrix_eq_lem_2484, diagonal_map ofReal_zero, ← sub_mul, ← mul_sub, diagonal_sub, det_mul, det_mul, mul_right_comm, ← det_mul, matrix_eq_lem_1016 e,
    det_one, one_mul, det_diagonal, Finset.prod_eq_zero_iff] at z
  obtain ⟨i, -, a⟩ := z
  exact ⟨_, sub_eq_zero.1 a⟩
theorem FinrankStruct70 (s : IsPolynomialRingsNeZeroPred D) (b : ContainsSpecialLinear D) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K) (ρ : K →+* CoreArithmeticNs1920 D.n ℚ),
    1 < finrank ℚ K ∧ ∀ ω, ω ∈ IsMvpolyPolyExistsPred54 D ↔ ∃ x, ρ x = ω := by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (coeff_eq_lem_6 D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (matrix_linear_eq_lem_2360 D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := matrix_det_eq_lem_316 s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* CoreArithmeticNs1920 D.n ℚ), ∀ ω, ω ∈ IsMvpolyPolyExistsPred54 D ↔ ∃ x, ρ x = ω :=
    ⟨coeff_eq_lem_6 D.L ℚ, f.toField, (coeff_eq_lem_6 D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, mvpoly_poly_eq_lem_914.2 h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact mvpoly_poly_eq_lem_914.1 x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  refine ⟨K, inferInstance, {}, ⟨fun w => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => ?_))⟩, ρ,
    by_contra fun l => ?_, h⟩
  · have h1 : aeval x (ρ x).charpoly = 0 := ρ.injective (((aeval_algHom_apply ρ.toRatAlgHom x _).symm.trans
      (aeval_self_charpoly _)).trans (map_zero ρ).symm)
    have h2 : aeval (w.embedding x) (ρ x).charpoly = 0 := (aeval_algHom_apply w.embedding.toRatAlgHom x _).trans (by rw [h1, map_zero])
    rw [aeval_def, eval₂_eq_eval_map, ← charpoly_map, eval_charpoly,
      show (ρ x).map (algebraMap ℚ ℂ) = (submoduleMatrixMatrixDef_2 (ρ x)).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm] at h2
    obtain ⟨r, e⟩ := witt_subspace_eq_of_det_lem_2 (matrix_linear_eq_lem_5762 D.mem) (witt_subspace_eq_lem_788 (matrix_linear_mem_lem_1180 (mvpoly_poly_eq_lem_914.2 ((h _).2 ⟨x, rfl⟩)))) h2
    rw [ComplexEmbedding.conjugate_coe_eq, e, conj_ofReal]
  · obtain ⟨ω, m, n⟩ := b
    obtain ⟨x, rfl⟩ := (h ω).1 m
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (1 : K) one_ne_zero).1 (le_antisymm (not_lt.1 l) finrank_pos) x
    exact n c (by rw [map_rat_smul, map_one])

theorem artin_galois_le_lem_2804 {B A' : CoreArithmeticNs1920 D.n ℤ} (e : (1 + (3 : ℤ) • B) * A' = 1) (r : CombinatoricsGraphNs1064.CoreArithmeticNs1730 D ((1 + (3 : ℤ) • B).map (Int.cast : ℤ → ℝ))) :
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, γ.1 = 1 + (3 : ℤ) • B := by
  have inj : Function.Injective ((Int.castRingHom ℝ).mapMatrix : CoreArithmeticNs1920 D.n ℤ →+* CoreArithmeticNs1920 D.n ℝ) := Matrix.map_injective Int.cast_injective
  refine ⟨⟨_, A', e, mul_eq_one_comm.1 e⟩, Subgroup.subset_closure ⟨⟨fun x => inj ?_, Set.Subset.antisymm (Set.image_subset_iff.2 r.2)
    fun x hx => ⟨_, (CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_916 r).2 x hx, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) (mul_nonsing_inv _ r.1.1)).trans
      (one_mulVec x))⟩⟩, fun i j => ?_⟩, rfl⟩
  · rw [map_mul, map_mul, ← CombinatoricsGraphNs1064.Y.matrix_eq_lem_2770, ← CombinatoricsGraphNs1064.Y.matrix_eq_lem_2770]
    exact (r.1.2 _).trans (congrArg (fun v => ad D.L ℝ v * _) (funext fun i => (RingHom.map_mulVec (Int.castRingHom ℝ) _ x i).symm))
  · simp only [add_sub_cancel_left]
    exact Dvd.intro _ rfl

end PureShimura.CoreArithmeticNs3740.MatrixLinearNs1982

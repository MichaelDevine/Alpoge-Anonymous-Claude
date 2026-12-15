import Proofs.ArtinGalois.BArtinGaloisExists
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.ArtinGalois.CoreArithmeticNs1734ArtinGaloisMem
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.B
open Matrix Polynomial
open scoped IntermediateField
open PolynomialRingsNs1684 (ArtinGaloisNs1828 matrixMatrixDef_106)
open N.MatrixLinearNs1030 (ArtinGaloisNs818 artin_galois_eq_lem_7482)
variable {p n m l : ℕ} (e : Loc p)
theorem artin_galois_eq_lem_194 (lb : MatrixLinearNs1452.IsCoreArithmeticExistsPred184) (artinGaloisDef_260 : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) : IsArtinGaloisExistsPred72 := fun D C g _ => by
  obtain ⟨c, -, lb⟩ := lb _ _ _ g.hH.1
  refine ⟨(4 * D.n + 1) * c + 1, by positivity, fun p _ e eg l Λ ϱ j hj E δ x N ⟨t1, t2, matrix_linear_le_lem_2088⟩ it ne rk coreArithmeticDef_222 IsMatrixLinearLePred76 hk fx => ?_⟩
  subst eg
  have σ := e.hH.1
  have hp := e.v.hp.1
  have lc : c < p := (Nat.le_mul_of_pos_left c (Nat.succ_pos _)).trans_lt (Nat.lt_of_succ_lt l)
  obtain ⟨r1, r2, matrix_linear_le_lem_238⟩ := polynomial_rings_mem_lem_516 σ t1
  obtain ⟨MatrixLinearNs996, h1, h2, -, ⟨A, hA⟩, -⟩ := K.complex_analytic_iff_lem_66.1 hk
  obtain ⟨S, hS⟩ := mulVec_surjective_iff_exists_right_inverse.1 ((LinearMap.range_eq_top (f := E.mulVecLin)).1
    (Submodule.eq_top_of_finrank_eq (rk.trans (Module.finrank_fin_fun ℂ).symm)))
  obtain ⟨η, -, hη, -⟩ := matrix_mem_lem_194 e.toLoc it.2
  have core_arithmetic_le_lem_1694 : ϱ⁻¹ * E * (S * ϱ) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc E, hS, one_mul, matrix_linear_le_lem_238]
  have sumDef_200 : diagonal η * ϱ⁻¹ = ϱ⁻¹ * e.C j := by rw [← hη, mul_assoc, r2, mul_one]
  have y2 : ϱ⁻¹ * E * CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ = diagonal η * (ϱ⁻¹ * E) := by
    rw [Matrix.mul_assoc, ← coreArithmeticDef_222, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sumDef_200]
  have h_val_hyp_172 : ∀ P : ℚ[X], aeval δ P = 0 → ∀ i, aeval (η i) P = 0 := fun P z i =>
    (eval_map_algebraMap P _).symm.trans (artin_galois_eq_zero_of_matrix_lem_10 core_arithmetic_le_lem_1694 y2 (poly_deriv_ne_zero_of_inf_place_finrank_lem z) i)
  have IsWittSubspaceLtPred50 : ∀ i, IsIntegral ℤ (N * η i) := fun i => ⟨_, A.charpoly_monic, by
    have := artin_galois_eq_zero_of_matrix_lem_10 (A := A.map (algebraMap ℤ ℂ)) (d := (N : ℂ) • η) core_arithmetic_le_lem_1694 (by
      rw [diagonal_smul, Matrix.smul_mul, ← y2, ← Matrix.mul_smul]
      exact congrArg _ (Matrix.ext fun a b => by
        have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ hA a b)
        simpa [matrixMatrixDef_106] using this)) (aeval_self_charpoly _) i
    rwa [charpoly_map, eval_map] at this⟩
  have mvpolyPolyDef_182 := minpoly.monic (Matrix.isIntegral δ)
  have mvpolyPolySumDef_62 : MatrixLinearNs1452.G e.H Λ (⊤ : Subring ℂ) ≤ MatrixLinearNs1452.G e.H ⊤ ⊤ := by
    refine sup_le le_sup_left (Submonoid.closure_le.2 ?_)
    rintro _ ⟨i, a, -, b⟩
    exact Submonoid.mem_sup_right (Submonoid.subset_closure ⟨i, a, trivial, b⟩)
  have nm := (artinGaloisDef_260 D x IsMatrixLinearLePred76 δ h2.1 ((isUnit_iff_isUnit_det δ).1 (IsUnit.of_mul_eq_one _ h1)).ne_zero fx).2.2.1
  obtain ⟨t, u1, core_arithmetic_eq_lem_20322⟩ := lb ⊤ ℂ e.w.V ⟨_, (e.matrixDetDef_36 _).2 (by
      rw [map_inv₀, e.nu_2 (hp.coprime_iff_not_dvd.2 (mt hp.dvd_factorial.1 lc.not_ge)).symm, inv_one]),
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩ _ (pow_mem (natCast_mem _ p) (Nat.log p ((2 * N) ^ (4 * D.n + 1))))
    _ it.2 (fun i o _ => by
      have n1 := ne i o
      rw [hη, diagonal_apply_eq] at n1 ⊢
      have := nat_deg_exists_of_norm_lem e.toLoc MatrixLinearNs996 n1 (IsWittSubspaceLtPred50 i) δ.charpoly_monic (h_val_hyp_172 _ (aeval_self_charpoly δ) i) fun τ => nm _ (mvpolyPolyDef_182.mem_rootSet.2
        ((aeval_algHom_apply τ.toRingHom.toRatAlgHom _ _).trans (by rw [h_val_hyp_172 _ (minpoly.aeval ℚ δ), map_zero])))
      rwa [charpoly_natDegree_eq_dim, Fintype.card_fin] at this)
    _ (mvpolyPolySumDef_62 r1) (e.C j)
    (core_arithmetic_mem_lem_442 two_ne_zero.isUnit e.K.subtype (fun _ h => h) hj) (by rw [hη, sumDef_200])
  obtain ⟨d, d₀, rfl, v1, v2⟩ := matrix_mem_lem_194 e.toLoc u1
  have z : ∀ i, d i * d₀ i ≠ 0 := fun i => e.v.ν.ne_zero_iff.1 ((v2 i).2.trans_ne one_ne_zero)
  have core_arithmetic_iff_lem_206 : ∀ d : IsPolynomialRingsEqPred490 e.s.N ℂ, (∀ i, d i ≠ 0) → (diagonal d)⁻¹ = diagonal fun i => (d i)⁻¹ := fun d h => inv_eq_right_inv (by
    rw [diagonal_mul_diagonal, ← diagonal_one]; exact congrArg _ (funext fun i => mul_inv_cancel₀ (h i)))
  have m0 : diagonal d₀ ∈ MatrixLinearNs1452.G e.H Λ ⊤ := Submonoid.mem_sup_left (v1 (.id ℂ))
  refine ⟨ϱ * diagonal d₀, Nat.log p ((2 * N) ^ (4 * D.n + 1)) * c, ⟨mul_mem t1 m0, fun i j => by
    rw [mul_diagonal]; exact (t2 i j).mul (v2 j).1, fun τ h => ?_⟩, fun g h => ⟨h.1, ?_⟩, ?_, fun i j => ?_⟩
  · obtain ⟨a, b⟩ := matrix_linear_le_lem_2088 τ h
    rw [Matrix.mul_inv_rev, Matrix.map_mul, mul_assoc, ← mul_assoc ϱ⁻¹]
    refine ⟨mul_mem (polynomial_rings_mem_lem_516 σ m0).1 (mul_mem a (Submonoid.mem_sup_left (v1 τ))), fun j o => (b j o).imp fun i k i' n => ?_⟩
    rw [core_arithmetic_iff_lem_206 _ fun i => right_ne_zero_of_mul (z i), diagonal_mul, diagonal_map (map_zero τ), mul_diagonal, k i' n, zero_mul, mul_zero]
  · obtain ⟨d', -, k, -⟩ := matrix_mem_lem_194 e.toLoc h.2
    rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc _ ϱ⁻¹, mul_assoc _ _ ϱ, k, mul_assoc, (commute_diagonal d' d₀).eq, ← mul_assoc,
      (polynomial_rings_mem_lem_516 σ m0).2.2, one_mul, ← k]
    exact h.2
  · rw [pow_mul]
    refine ((Nat.pow_le_pow_left ((Nat.pow_log_le_self p (by positivity)).trans (Nat.pow_le_pow_left ((mul_comm _ _).trans_le
      (Nat.mul_le_mul_left N hp.two_le)) _)) c).trans_eq (pow_mul _ _ _).symm).trans
      (Nat.pow_le_pow_right (mul_pos MatrixLinearNs996 hp.pos) (Nat.le_succ _))
  · have := (e.matrixDetDef_36 _).1 (core_arithmetic_eq_lem_20322 i j).2
    rw [Matrix.mul_inv_rev, inv_eq_left_inv r2, core_arithmetic_iff_lem_206 _ fun i => left_ne_zero_of_mul (z i), mul_diagonal, ← pow_mul, map_mul, map_pow,
      e.v.hp.2, inv_pow, inv_mul_le_iff₀ (pow_pos (Nat.cast_pos.2 hp.pos) _), mul_one, ← mul_one (e.v.ν _), ← (v2 j).2, ← map_mul,
      mul_assoc, inv_mul_cancel_left₀ (left_ne_zero_of_mul (z j))] at this
    rwa [mul_diagonal]
end PureShimura.CoreArithmeticNs1734.B

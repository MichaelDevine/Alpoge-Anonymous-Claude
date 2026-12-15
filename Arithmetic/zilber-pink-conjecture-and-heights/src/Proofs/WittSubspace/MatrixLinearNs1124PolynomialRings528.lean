import Proofs.WittSubspace.MatrixLinearNs1982WittSubspaceEq
import Proofs.MatrixLinear.MatrixLinearNs1940MatrixEq1324
import Proofs.CoreArithmetic.MatrixLinearNs806CoreArithmeticEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs806LinearRecurrenceEq
import Proofs.CoreArithmetic.LArtinGalois720
import Proofs.LinearRecurrence.MatrixLinearNs1124MatrixLinearEqPart2
import Proofs.MatrixLinear.MatrixLinearNs1124SeparableEq16

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1124
open Matrix Complex Module Polynomial NumberField PureShimura.L PureShimura.E.MatrixLinearNs1048 PureShimura.CoreArithmeticNs3740.MatrixLinearNs1982
open W (IsPolynomialRingsNeZeroPred IsMvpolyPolyExistsPred54)
variable {D : PolynomialRingsNs280}

theorem polynomialRingsDef_528 (s : IsPolynomialRingsNeZeroPred D) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K) (ρ : K →+* CoreArithmeticNs1920 D.n ℚ),
    Set.range ρ = IsMvpolyPolyExistsPred54 D ∧ finrank ℚ K ≤ D.n ∧ (discr K).natAbs ≤ (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ^ finrank ℚ K ∧ (matrix_linear_mem_lem_2370 D.L ℤ).det ≠ 0 ∧
      ∀ b, IsIntegral ℤ b → ∃ A : CoreArithmeticNs1920 D.n ℤ, A.map (Int.cast : ℤ → ℚ) = ρ ((matrix_linear_mem_lem_2370 D.L ℤ).det • b) := by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (coeff_eq_lem_6 D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (matrix_linear_eq_lem_2360 D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := matrix_det_eq_lem_316 s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  have e : IsMvpolyPolyExistsPred54 D = coeff_eq_lem_6 D.L ℚ := Set.ext fun _ => mvpoly_poly_eq_lem_914.symm
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* CoreArithmeticNs1920 D.n ℚ), ∀ ω, ω ∈ coeff_eq_lem_6 D.L ℚ ↔ ∃ x, ρ x = ω :=
    ⟨coeff_eq_lem_6 D.L ℚ, f.toField, (coeff_eq_lem_6 D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  have : NumberField K := {}
  have m : ∀ x, ρ x ∈ coeff_eq_lem_6 D.L ℚ := fun x => (h _).2 ⟨x, rfl⟩
  let z : CoreArithmeticNs1920 D.n ℤ →+* CoreArithmeticNs1920 D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  have core_arithmetic_eq_of_matrix_lem_184 : ∀ A, IsIntegral ℤ (z A) := fun A => (Matrix.isIntegral A).map z.toIntAlgHom
  have matrix_le_lem_204 : z (matrix_linear_mem_lem_2370 D.L ℤ) = matrix_linear_mem_lem_2370 D.L ℚ := Matrix.ext fun _ _ => rfl
  have d0 : (matrix_linear_mem_lem_2370 D.L ℤ).det ≠ 0 := fun q => det_ne_zero_lem_14 (R := ℚ) D.mem (by rw [← matrix_le_lem_204, ← RingHom.map_det, q, map_zero])
  have k : ∀ ξ : K, (∀ t, IsIntegral ℤ t → ∃ z : ℤ, Algebra.trace ℚ K (ξ * t) = z) → ∃ A, z A = ρ ((matrix_linear_mem_lem_2370 D.L ℤ).det • ξ) := fun ξ a => by
    have : ∀ i j, ∃ u : ℤ, (matrix_linear_mem_lem_2370 D.L ℚ * ρ ξ) i j = u := fun i j => by
      have c : ∀ i, ad D.L ℚ (Pi.single i 1) = z (D.L.c i) := fun i => by simp [ad, Pi.single_apply, z]
      obtain ⟨t, t1, t2⟩ := linear_recurrence_exists_of_matrix_lem_6 ρ (core_arithmetic_eq_of_matrix_lem_184 (D.L.c i * D.L.c j)) fun x => by
        rw [map_mul, ← c, ← c, ← mul_assoc, mvpoly_poly_eq_lem_914.1 (m x), mul_assoc, mvpoly_poly_eq_lem_914.1 (m x), mul_assoc]
      refine (a t t1).imp fun u hu => Eq.trans ?_ ((t2 ξ).trans hu)
      rw [map_mul, ← c, ← c, ← mul_assoc, mvpoly_poly_eq_lem_914.1 (m ξ), mul_assoc, ← submodule_matrix_mem_lem_6 (m ξ), ← matrix_linear_eq_lem_12614, mulVec_mulVec]
      simp
    choose u hu using this
    refine ⟨(matrix_linear_mem_lem_2370 D.L ℤ).adjugate * of u, ?_⟩
    rw [map_mul, show z (of u) = z (matrix_linear_mem_lem_2370 D.L ℤ) * ρ ξ from Matrix.ext fun i j => (hu i j).symm, ← mul_assoc, ← map_mul, adjugate_mul,
      map_zsmul, map_one, map_zsmul, smul_mul_assoc, one_mul]
  have val_iff_lem_160 := Int.natAbs_le_of_dvd_ne_zero (discr_finrank_dvd_lem_2 _ fun ξ a => (k ξ a).elim fun A q =>
    (isIntegral_algHom_iff ρ.toIntAlgHom ρ.injective).1 (q ▸ core_arithmetic_eq_of_matrix_lem_184 A :)) (pow_ne_zero _ d0)
  rw [Int.natAbs_pow] at val_iff_lem_160
  refine ⟨K, inferInstance, inferInstance, ⟨fun w => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => ?_))⟩,
    ρ, e ▸ Set.ext fun ω => (h ω).symm, ?_, val_iff_lem_160, d0, fun b i => k b fun t a => (IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace (i.mul a))).imp fun _ => Eq.symm⟩
  · have h1 : aeval x (ρ x).charpoly = 0 := ρ.injective (((aeval_algHom_apply ρ.toRatAlgHom x _).symm.trans
      (aeval_self_charpoly _)).trans (map_zero ρ).symm)
    have h2 : aeval (w.embedding x) (ρ x).charpoly = 0 := (aeval_algHom_apply w.embedding.toRatAlgHom x _).trans (by rw [h1, map_zero])
    rw [aeval_def, eval₂_eq_eval_map, ← charpoly_map, eval_charpoly,
      show (ρ x).map (algebraMap ℚ ℂ) = (submoduleMatrixMatrixDef_2 (ρ x)).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm] at h2
    obtain ⟨r, e⟩ := witt_subspace_eq_of_det_lem_2 (matrix_linear_eq_lem_5762 D.mem) (witt_subspace_eq_lem_788 (matrix_linear_mem_lem_1180 (m x))) h2
    rw [ComplexEmbedding.conjugate_coe_eq, e, conj_ofReal]
  · exact (LinearMap.finrank_le_finrank_of_injective (f := (mulVecBilin ℚ ℚ).flip (1 : IsPolynomialRingsEqPred490 D.n ℚ) ∘ₗ ρ.toRatAlgHom.toLinearMap)
      ((injective_iff_map_eq_zero _).2 fun _ q => separable_eq_lem_16 (ρ := ρ) q one_ne_zero)).trans_eq (finrank_fin_fun ℚ)
open MatrixLinearNs806.MatrixLinearNs1940 in
theorem matrix_linear_eq_lem_7170 {M : ℕ} {γ : matrixLinearDef_768 D.n} (d : 3 ∣ M) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : ∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * CoreArithmeticNs3740.matrixMatrixDef_106 γ = CoreArithmeticNs3740.matrixMatrixDef_106 γ * ω := fun ω w => by
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : Fin D.n × Fin D.n => ω p.1 p.2
  choose u hu using hq
  let f : CoreArithmeticNs1920 D.n ℤ →+* CoreArithmeticNs1920 D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  obtain ⟨z, hz⟩ : ∃ z, f z = q.1 • ω := ⟨of fun i j => u (i, j), Matrix.ext fun i j => hu (i, j)⟩
  have c : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z := fun x => Matrix.map_injective (Int.cast_injective (α := ℚ)) (show f _ = f _ by
    rw [map_mul, map_mul, hz, smul_mul_assoc, mul_smul_comm, show f (ad D.L ℤ x) = ad D.L ℚ _ from MatrixLinearNs1124.matrix_sum_eq_lem_132 (c := D.L.c) _ x, w])
  obtain ⟨a, b⟩ := ((card_abs_eq_lem_4 D M).1 γ).1 h
  have k : ∀ z, MatrixLinearNs942 (fun _ => γ.1) z (γ.1 * z * γ⁻¹.1) := fun z N _ => by rw [← map_mul, ← map_mul, mul_assoc _ _ γ.1, γ.inv_mul, mul_one]
  have := artin_galois_eq_lem_9588 MatrixLinearNs806.linear_recurrence_eq_lem_228 (matrix_linear_eq_lem_5762 D.mem) (u' := fun _ => γ⁻¹.1) (fun _ _ _ _ => MatrixLinearNs806.artin_galois_eq_lem_6518) (fun _ _ => γ.mul_inv ▸ MatrixLinearNs806.artin_galois_eq_lem_6518) (MatrixLinearNs806.core_arithmetic_eq_lem_21510 d b)
    {z | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z} (fun z c => ⟨matrix_linear_eq_lem_2678 (matrix_linear_eq_lem_3020 c) _, _, fun x => by
      rw [mul_assoc, L.MatrixLinearNs2814.core_arithmetic_eq_lem_90 a.1 γ.mul_inv x, ← mul_assoc, mul_assoc _ z, c, ← mul_assoc, a.1, mulVec_mulVec, γ.mul_inv, one_mulVec,
        mul_assoc _ _ z, mul_assoc], k z⟩) z c _ (k z)
  have : z * γ.1 = γ.1 * z := by conv_lhs => rw [← this, mul_assoc, γ.inv_mul, mul_one]
  have := congrArg f this
  rw [map_mul, map_mul, hz, ← Int.cast_smul_eq_zsmul ℚ, smul_mul_assoc, mul_smul_comm] at this
  exact (smul_right_inj (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero q))).1 this

end PureShimura.MatrixLinearNs1124

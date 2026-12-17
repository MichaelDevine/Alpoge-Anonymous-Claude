import Proofs.NumberField.NumberFieldPlacePolyEq15
import Proofs.Matrix.MatrixSubmoduleLinearMapEq25
import Proofs.Matrix.MatrixLinearMapRingHomIff3
import Proofs.Matrix.MatrixMod41
import Proofs.Matrix.MatrixSubgroupFinset
import Proofs.NumberField.NumberFieldPolyMatrix36
import Proofs.NumberField.NumberFieldMatrixFinrankEqZero5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4354
open Matrix Complex Module Polynomial NumberField aux_sym_6671.L aux_sym_6671.E.AuxNs2752 aux_sym_6671.aux_sym_10278.aux_sym_7733
open W (auxDef_194 auxDef_2239)
variable {D : AuxStruct54}

theorem aux_sym_4696 (s : auxDef_194 D) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K) (ρ : K →+* aux_sym_5046 D.n ℚ),
    Set.range ρ = auxDef_2239 D ∧ finrank ℚ K ≤ D.n ∧ (discr K).natAbs ≤ (aux_sym_9261 D.L ℤ).det.natAbs ^ finrank ℚ K ∧ (aux_sym_9261 D.L ℤ).det ≠ 0 ∧
      ∀ b, IsIntegral ℤ b → ∃ A : aux_sym_5046 D.n ℤ, A.map (Int.cast : ℤ → ℚ) = ρ ((aux_sym_9261 D.L ℤ).det • b) := by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (aux_decl_138 D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (aux_eq_lem_2951 D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := aux_sym_9457 s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  have e : auxDef_2239 D = aux_decl_138 D.L ℚ := Set.ext fun _ => aux_sym_3892.symm
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* aux_sym_5046 D.n ℚ), ∀ ω, ω ∈ aux_decl_138 D.L ℚ ↔ ∃ x, ρ x = ω :=
    ⟨aux_decl_138 D.L ℚ, f.toField, (aux_decl_138 D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  have : NumberField K := {}
  have m : ∀ x, ρ x ∈ aux_decl_138 D.L ℚ := fun x => (h _).2 ⟨x, rfl⟩
  let z : aux_sym_5046 D.n ℤ →+* aux_sym_5046 D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  have aux_sym_2279 : ∀ A, IsIntegral ℤ (z A) := fun A => (Matrix.isIntegral A).map z.toIntAlgHom
  have aux_sym_8706 : z (aux_sym_9261 D.L ℤ) = aux_sym_9261 D.L ℚ := Matrix.ext fun _ _ => rfl
  have d0 : (aux_sym_9261 D.L ℤ).det ≠ 0 := fun q => det_ne_zero_lem_7 (R := ℚ) D.mem (by rw [← aux_sym_8706, ← RingHom.map_det, q, map_zero])
  have k : ∀ ξ : K, (∀ t, IsIntegral ℤ t → ∃ z : ℤ, Algebra.trace ℚ K (ξ * t) = z) → ∃ A, z A = ρ ((aux_sym_9261 D.L ℤ).det • ξ) := fun ξ a => by
    have : ∀ i j, ∃ u : ℤ, (aux_sym_9261 D.L ℚ * ρ ξ) i j = u := fun i j => by
      have c : ∀ i, ad D.L ℚ (Pi.single i 1) = z (D.L.c i) := fun i => by simp [ad, Pi.single_apply, z]
      obtain ⟨t, t1, t2⟩ := trace_eq_of_matrix_ring_hom_lem_3 ρ (aux_sym_2279 (D.L.c i * D.L.c j)) fun x => by
        rw [map_mul, ← c, ← c, ← mul_assoc, aux_sym_3892.1 (m x), mul_assoc, aux_sym_3892.1 (m x), mul_assoc]
      refine (a t t1).imp fun u hu => Eq.trans ?_ ((t2 ξ).trans hu)
      rw [map_mul, ← c, ← c, ← mul_assoc, aux_sym_3892.1 (m ξ), mul_assoc, ← aux_eq_lem_2242 (m ξ), ← trace_eq_lem_82, mulVec_mulVec]
      simp
    choose u hu using this
    refine ⟨(aux_sym_9261 D.L ℤ).adjugate * of u, ?_⟩
    rw [map_mul, show z (of u) = z (aux_sym_9261 D.L ℤ) * ρ ξ from Matrix.ext fun i j => (hu i j).symm, ← mul_assoc, ← map_mul, adjugate_mul,
      map_zsmul, map_one, map_zsmul, smul_mul_assoc, one_mul]
  have aux_sym_3308 := Int.natAbs_le_of_dvd_ne_zero (finrank_of_trace_lem _ fun ξ a => (k ξ a).elim fun A q =>
    (isIntegral_algHom_iff ρ.toIntAlgHom ρ.injective).1 (q ▸ aux_sym_2279 A :)) (pow_ne_zero _ d0)
  rw [Int.natAbs_pow] at aux_sym_3308
  refine ⟨K, inferInstance, inferInstance, ⟨fun w => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => ?_))⟩,
    ρ, e ▸ Set.ext fun ω => (h ω).symm, ?_, aux_sym_3308, d0, fun b i => k b fun t a => (IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace (i.mul a))).imp fun _ => Eq.symm⟩
  · have h1 : aeval x (ρ x).charpoly = 0 := ρ.injective (((aeval_algHom_apply ρ.toRatAlgHom x _).symm.trans
      (aeval_self_charpoly _)).trans (map_zero ρ).symm)
    have h2 : aeval (w.embedding x) (ρ x).charpoly = 0 := (aeval_algHom_apply w.embedding.toRatAlgHom x _).trans (by rw [h1, map_zero])
    rw [aeval_def, eval₂_eq_eval_map, ← charpoly_map, eval_charpoly,
      show (ρ x).map (algebraMap ℚ ℂ) = (aux_sym_4062 (ρ x)).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm] at h2
    obtain ⟨r, e⟩ := eq_of_det_complex_lem_4 (aux_lem_13689 D.mem) (aux_eq_lem_3831 (aux_mem_lem_1184 (m x))) h2
    rw [ComplexEmbedding.conjugate_coe_eq, e, conj_ofReal]
  · exact (LinearMap.finrank_le_finrank_of_injective (f := (mulVecBilin ℚ ℚ).flip (1 : aux_sym_3583 D.n ℚ) ∘ₗ ρ.toRatAlgHom.toLinearMap)
      ((injective_iff_map_eq_zero _).2 fun _ q => aux_sym_8374 (ρ := ρ) q one_ne_zero)).trans_eq (finrank_fin_fun ℚ)
open aux_sym_2902.AuxNs4837 in
theorem aux_eq_lem_8355 {M : ℕ} {γ : aux_sym_5527 D.n} (d : 3 ∣ M) (h : γ ∈ D.aux_sym_5807 M) : ∀ ω ∈ auxDef_2239 D, ω * aux_sym_10278.aux_sym_3395 γ = aux_sym_10278.aux_sym_3395 γ * ω := fun ω w => by
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : Fin D.n × Fin D.n => ω p.1 p.2
  choose u hu using hq
  let f : aux_sym_5046 D.n ℤ →+* aux_sym_5046 D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  obtain ⟨z, hz⟩ : ∃ z, f z = q.1 • ω := ⟨of fun i j => u (i, j), Matrix.ext fun i j => hu (i, j)⟩
  have c : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z := fun x => Matrix.map_injective (Int.cast_injective (α := ℚ)) (show f _ = f _ by
    rw [map_mul, map_mul, hz, smul_mul_assoc, mul_smul_comm, show f (ad D.L ℤ x) = ad D.L ℚ _ from aux_sym_4354.aux_eq_lem_10227 (c := D.L.c) _ x, w])
  obtain ⟨a, b⟩ := ((aux_lem_8125 D M).1 γ).1 h
  have k : ∀ z, aux_sym_3535 (fun _ => γ.1) z (γ.1 * z * γ⁻¹.1) := fun z N _ => by rw [← map_mul, ← map_mul, mul_assoc _ _ γ.1, γ.inv_mul, mul_one]
  have := aux_eq_lem_15107 aux_sym_2902.aux_sym_2616 (aux_lem_13689 D.mem) (u' := fun _ => γ⁻¹.1) (fun _ _ _ _ => aux_sym_2902.aux_sym_6933) (fun _ _ => γ.mul_inv ▸ aux_sym_2902.aux_sym_6933) (aux_sym_2902.aux_sym_9260 d b)
    {z | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z} (fun z c => ⟨aux_eq_lem_3348 (aux_eq_lem_3720 c) _, _, fun x => by
      rw [mul_assoc, L.aux_sym_10576.aux_decl_130 a.1 γ.mul_inv x, ← mul_assoc, mul_assoc _ z, c, ← mul_assoc, a.1, mulVec_mulVec, γ.mul_inv, one_mulVec,
        mul_assoc _ _ z, mul_assoc], k z⟩) z c _ (k z)
  have : z * γ.1 = γ.1 * z := by conv_lhs => rw [← this, mul_assoc, γ.inv_mul, mul_one]
  have := congrArg f this
  rw [map_mul, map_mul, hz, ← Int.cast_smul_eq_zsmul ℚ, smul_mul_assoc, mul_smul_comm] at this
  exact (smul_right_inj (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero q))).1 this

end aux_sym_6671.aux_sym_4354

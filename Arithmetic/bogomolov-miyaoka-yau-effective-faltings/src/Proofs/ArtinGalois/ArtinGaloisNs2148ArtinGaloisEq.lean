import Proofs.PolynomialRings.ArtinGaloisNs2148Flat
import Proofs.CoreArithmetic.CoreArithmeticNs2818CoreArithmetic2374
import Proofs.ArtinGalois.CoreArithmeticNs2818ArtinGaloisMem

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148

open Arithmetic2.CoreArithmeticNs3662 CoreArithmeticNs2818 IntermediateField

theorem artin_galois_eq_lem_6668 : IsPolynomialRingsEqPred832 := by
  intro L Ω F _ _ _ _ hC hg σ hσ
  choose τ hτ using hσ
  obtain ⟨x, hx, -⟩ := hC.prime_spectrum_abs_mem_lem
  have hnc : ∀ c : Ω, x ≠ algebraMap Ω F c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := L.val_fld_2444 Ω F x hnc
  let X : Frame Ω F := ⟨x, D, hD⟩
  have : FiniteDimensional Ω (X.R 3 0) := L.val_fld_3990 Ω F _
  let b := Module.finBasis Ω (X.R 3 0)
  have hrep : ∀ v ∈ X.R 3 0, ∃ c : Fin (Module.finrank Ω (X.R 3 0)) → Ω,
      v = ∑ k, algebraMap Ω F (c k) * (b k : F) := by
    intro v core_arithmetic_eq_lem_15176
    refine ⟨b.repr ⟨v, core_arithmetic_eq_lem_15176⟩, ?_⟩
    have := congrArg Subtype.val (b.sum_repr ⟨v, core_arithmetic_eq_lem_15176⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Algebra.smul_def] at this
    exact this.symm
  have hτi : ∀ n c, (τ n).symm (algebraMap Ω F c) = algebraMap Ω F ((σ n).symm c) := fun n c => by
    apply (τ n).injective
    simp [hτ]
  have det_eq_lem_342 := fun n => core_arithmetic_ne_zero_lem_452 L X (σ n).toRingEquiv (τ n) (hτ n)
  have polynomial_rings_le_lem_176 := fun n => core_arithmetic_ne_zero_lem_452 L X (σ n).toRingEquiv.symm (τ n).symm (hτi n)
  have h_eq_hyp_4880 : ∀ (ρ : F ≃+* F) (d q q' : F), d ≠ 0 → q' ≠ 0 →
      ρ (q / q') = (ρ q * d ^ 3) / (ρ q' * d ^ 3) := fun ρ d q q' hd hq' => by
    rw [map_div₀, mul_div_mul_right _ _ (pow_ne_zero 3 hd)]
  have hT := L.val_fld_4056 Ω F X 3 (Or.inr ⟨rfl, hg⟩)
  let ρ : TensorLiouvilleStruct8 Ω →+* TensorLiouvilleStruct8 F := tensorLiouvilleDef_100 fun _ => algebraMap Ω F
  let : Algebra (TensorLiouvilleStruct8 Ω) (AlgebraicClosure (TensorLiouvilleStruct8 F)) :=
    ((algebraMap (TensorLiouvilleStruct8 F) (AlgebraicClosure (TensorLiouvilleStruct8 F))).comp ρ).toAlgebra
  let lift : AlgebraicClosure (TensorLiouvilleStruct8 Ω) →ₐ[TensorLiouvilleStruct8 Ω] AlgebraicClosure (TensorLiouvilleStruct8 F) := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure (TensorLiouvilleStruct8 Ω)) (AlgebraicClosure (TensorLiouvilleStruct8 F)) := lift.toRingHom.toAlgebra
  have : IsScalarTower (TensorLiouvilleStruct8 Ω) (AlgebraicClosure (TensorLiouvilleStruct8 Ω)) (AlgebraicClosure (TensorLiouvilleStruct8 F)) :=
    IsScalarTower.of_algebraMap_eq fun a => (lift.commutes a).symm
  let κ : TensorLiouvilleStruct8 Ω →+* AlgebraicClosure (TensorLiouvilleStruct8 Ω) := algebraMap _ _
  let G : TensorLiouvilleStruct8 F →+* AlgebraicClosure (TensorLiouvilleStruct8 F) := algebraMap _ _
  have hG : ∀ w, G (tensorLiouvilleDef_100 (fun _ => algebraMap Ω F) w) =
      algebraMap (AlgebraicClosure (TensorLiouvilleStruct8 Ω)) (AlgebraicClosure (TensorLiouvilleStruct8 F)) (κ w) :=
    fun w => (lift.commutes w).symm
  let abs_lt_lem_102 : F →+* AlgebraicClosure (TensorLiouvilleStruct8 F) := G.comp (prod_eq_lem_8 F)
  let h_step_hyp_60824 : F →+* AlgebraicClosure (TensorLiouvilleStruct8 F) := G.comp ((tensorLiouvilleDef_100 fun n => (τ n).toRingHom).comp (prod_eq_lem_8 F))
  have h_step_hyp_45132 : ∀ f, abs_lt_lem_102 f = G ((fun _ => f : ℕ → F) : TensorLiouvilleStruct8 F) := fun f => rfl
  have h_step_hyp_3352 : ∀ f, h_step_hyp_60824 f = G ((fun n => τ n f : ℕ → F) : TensorLiouvilleStruct8 F) := fun f => rfl
  set S := adjoin (AlgebraicClosure (TensorLiouvilleStruct8 Ω)) (Set.range abs_lt_lem_102) with hS
  set S' := adjoin (AlgebraicClosure (TensorLiouvilleStruct8 Ω)) (Set.range h_step_hyp_60824) with hS'
  have h_mem_hyp_288 : ∀ f, h_step_hyp_60824 f ∈ S := by
    refine artin_galois_mem_lem_376 _ hT h_step_hyp_60824 S (fun c => ?_) ?_
    · rw [h_step_hyp_3352]
      have e1 : (fun n => τ n (algebraMap Ω F c) : ℕ → F) =
          fun n => algebraMap Ω F (σ n c) := funext fun n => hτ n c
      rw [e1, ← tensor_liouville_eq_lem_334, hG]
      exact S.algebraMap_mem _
    · rintro t ⟨q, hq, q', hq', h_ne_zero_hyp_1986, rfl⟩
      have e1 : (fun n => τ n (q / q') : ℕ → F) = fun n =>
          (τ n q * X.D (τ n X.x) ^ 3) / (τ n q' * X.D (τ n X.x) ^ 3) :=
        funext fun n => h_eq_hyp_4880 (τ n) _ q q' (det_eq_lem_342 n).1 h_ne_zero_hyp_1986
      rw [h_step_hyp_3352, e1, tensor_liouville_eq_lem_264, map_div₀]
      have hb : ∀ k, G ((fun _ => RingHom.id F (b k : F)) : ℕ → F) ∈ S :=
        fun k => subset_adjoin _ _ ⟨(b k : F), rfl⟩
      exact S.div_mem
        (artin_galois_eq_of_sum_lem_28 (fun k => (b k : F)) (fun _ => RingHom.id F) (fun _ => RingHom.id Ω)
          (fun _ _ => rfl) G κ hG S hb _ fun n => hrep _ ((det_eq_lem_342 n).2 q hq))
        (artin_galois_eq_of_sum_lem_28 (fun k => (b k : F)) (fun _ => RingHom.id F) (fun _ => RingHom.id Ω)
          (fun _ _ => rfl) G κ hG S hb _ fun n => hrep _ ((det_eq_lem_342 n).2 q' hq'))
  have h_mem_hyp_1808 : ∀ f, abs_lt_lem_102 f ∈ S' := by
    refine artin_galois_mem_lem_376 _ hT abs_lt_lem_102 S' (fun c => ?_) ?_
    · have h1 := hG ((fun _ => c : ℕ → Ω) : TensorLiouvilleStruct8 Ω)
      rw [tensor_liouville_eq_lem_334] at h1
      rw [h_step_hyp_45132, h1]
      exact S'.algebraMap_mem _
    · rintro t ⟨q, hq, q', hq', h_ne_zero_hyp_1986, rfl⟩
      have e1 : (fun _ => q / q' : ℕ → F) = fun n =>
          τ n ((τ n).symm q * X.D ((τ n).symm X.x) ^ 3) /
            τ n ((τ n).symm q' * X.D ((τ n).symm X.x) ^ 3) := by
        funext n
        rw [← map_div₀, ← h_eq_hyp_4880 (τ n).symm _ q q' (polynomial_rings_le_lem_176 n).1 h_ne_zero_hyp_1986, RingEquiv.apply_symm_apply]
      rw [h_step_hyp_45132, e1, tensor_liouville_eq_lem_264, map_div₀]
      have hb : ∀ k, G ((fun n => (τ n).toRingHom (b k : F)) : ℕ → F) ∈ S' :=
        fun k => subset_adjoin _ _ ⟨(b k : F), rfl⟩
      exact S'.div_mem
        (artin_galois_eq_of_sum_lem_28 (fun k => (b k : F)) (fun n => (τ n).toRingHom)
          (fun n => (σ n).toRingEquiv.toRingHom) (fun n c => hτ n c) G κ hG S' hb _
          fun n => hrep _ ((polynomial_rings_le_lem_176 n).2 q hq))
        (artin_galois_eq_of_sum_lem_28 (fun k => (b k : F)) (fun n => (τ n).toRingHom)
          (fun n => (σ n).toRingEquiv.toRingHom) (fun n c => hτ n c) G κ hG S' hb _
          fun n => hrep _ ((polynomial_rings_le_lem_176 n).2 q' hq'))
  have val_fld_6544 : S' = S := le_antisymm
    (adjoin_le_iff.mpr (by rintro _ ⟨f, rfl⟩; exact h_mem_hyp_288 f))
    (adjoin_le_iff.mpr (by rintro _ ⟨f, rfl⟩; exact h_mem_hyp_1808 f))
  let j : F →+* S := abs_lt_lem_102.codRestrict S fun f => subset_adjoin _ _ ⟨f, rfl⟩
  let j' : F →+* S := h_step_hyp_60824.codRestrict S h_mem_hyp_288
  let poly_eq_lem_210 : Algebra ℂ (AlgebraicClosure (TensorLiouvilleStruct8 Ω)) :=
    (κ.comp ((prod_eq_lem_8 Ω).comp (algebraMap ℂ Ω))).toAlgebra
  let i : Ω →ₐ[ℂ] AlgebraicClosure (TensorLiouvilleStruct8 Ω) :=
    { toRingHom := κ.comp (prod_eq_lem_8 Ω), commutes' := fun c => rfl }
  let e : Ω →ₐ[ℂ] AlgebraicClosure (TensorLiouvilleStruct8 Ω) :=
    { toRingHom := κ.comp ((tensorLiouvilleDef_100 fun n => (σ n).toRingEquiv.toRingHom).comp (prod_eq_lem_8 Ω))
      commutes' := fun c => by
        show κ ((fun n => σ n (algebraMap ℂ Ω c) : ℕ → Ω) : TensorLiouvilleStruct8 Ω) =
          κ ((fun _ => algebraMap ℂ Ω c : ℕ → Ω) : TensorLiouvilleStruct8 Ω)
        simp only [AlgEquiv.commutes] }
  have matrix_linear_mem_lem_1702 : ∀ t : ℕ → F, (∀ n, Transcendental Ω (t n)) →
      Transcendental (AlgebraicClosure (TensorLiouvilleStruct8 Ω)) (G (t : TensorLiouvilleStruct8 F)) := fun t ht =>
    (Algebra.IsAlgebraic.transcendental_iff (TensorLiouvilleStruct8 Ω) (AlgebraicClosure (TensorLiouvilleStruct8 Ω))).mp
      (artin_galois_prop_lem_1228 G rfl t ht)
  refine ⟨AlgebraicClosure (TensorLiouvilleStruct8 Ω), S, inferInstance, inferInstance, poly_eq_lem_210, inferInstance,
    inferInstance, i, e, j, j', ⟨fun a => Subtype.ext (hG (prod_eq_lem_8 Ω a)), artin_galois_eq_lem_826 S j rfl,
      ⟨x, (transcendental_algebraMap_iff (algebraMap S _).injective).mp (matrix_linear_mem_lem_1702 _ fun _ => hx)⟩⟩,
    ⟨fun a => Subtype.ext ?_, artin_galois_eq_lem_826 S j' val_fld_6544,
      ⟨x, (transcendental_algebraMap_iff (algebraMap S _).injective).mp
        (matrix_linear_mem_lem_1702 _ fun n => artin_galois_prop_lem_2080 (σ n).toRingEquiv (τ n) (hτ n) hx)⟩⟩, ?_⟩
  · show h_step_hyp_60824 (algebraMap Ω F a) = _
    rw [h_step_hyp_3352, show (fun n => τ n (algebraMap Ω F a) : ℕ → F) = fun n => algebraMap Ω F (σ n a)
      from funext fun n => hτ n a]
    exact hG ((fun n => σ n a : ℕ → Ω) : TensorLiouvilleStruct8 Ω)
  · intro μ μ' h
    exact abs_eq_lem_642 (a := fun n => σ n μ) (b := fun _ => μ') (κ.injective h)

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148

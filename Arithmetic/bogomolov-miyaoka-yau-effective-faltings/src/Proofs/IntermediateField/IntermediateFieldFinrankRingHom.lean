import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly79
import Proofs.Derivation.DerivationRingHomAlgHom4
import Proofs.IntermediateField.IntermediateFieldPolyRingHomMem2

namespace aux_sym_5167.AuxNs6291.AuxNs4657

open aux_sym_5167.AuxNs6291 AuxNs4821 IntermediateField

theorem aux_lem_21289 : auxDef_7367 := by
  intro L Ω F _ _ _ _ hC hg σ hσ
  choose τ hτ using hσ
  obtain ⟨x, hx, -⟩ := hC.aux_sym_1031
  have hnc : ∀ c : Ω, x ≠ algebraMap Ω F c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := L.aux_sym_4124 Ω F x hnc
  let X : Frame Ω F := ⟨x, D, hD⟩
  have : FiniteDimensional Ω (X.R 3 0) := L.fld_1753 Ω F _
  let b := Module.finBasis Ω (X.R 3 0)
  have hrep : ∀ v ∈ X.R 3 0, ∃ c : Fin (Module.finrank Ω (X.R 3 0)) → Ω,
      v = ∑ k, algebraMap Ω F (c k) * (b k : F) := by
    intro v aux_sym_6589
    refine ⟨b.repr ⟨v, aux_sym_6589⟩, ?_⟩
    have := congrArg Subtype.val (b.sum_repr ⟨v, aux_sym_6589⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Algebra.smul_def] at this
    exact this.symm
  have hτi : ∀ n c, (τ n).symm (algebraMap Ω F c) = algebraMap Ω F ((σ n).symm c) := fun n c => by
    apply (τ n).injective
    simp [hτ]
  have aux_sym_9805 := fun n => ne_zero_of_ring_hom_alg_hom_lem L X (σ n).toRingEquiv (τ n) (hτ n)
  have aux_sym_1110 := fun n => ne_zero_of_ring_hom_alg_hom_lem L X (σ n).toRingEquiv.symm (τ n).symm (hτi n)
  have h_step_28292 : ∀ (ρ : F ≃+* F) (d q q' : F), d ≠ 0 → q' ≠ 0 →
      ρ (q / q') = (ρ q * d ^ 3) / (ρ q' * d ^ 3) := fun ρ d q q' hd hq' => by
    rw [map_div₀, mul_div_mul_right _ _ (pow_ne_zero 3 hd)]
  have hT := L.fld_1789 Ω F X 3 (Or.inr ⟨rfl, hg⟩)
  let ρ : filterDef_2 Ω →+* filterDef_2 F := ringHomDef_63 fun _ => algebraMap Ω F
  let : Algebra (filterDef_2 Ω) (AlgebraicClosure (filterDef_2 F)) :=
    ((algebraMap (filterDef_2 F) (AlgebraicClosure (filterDef_2 F))).comp ρ).toAlgebra
  let lift : AlgebraicClosure (filterDef_2 Ω) →ₐ[filterDef_2 Ω] AlgebraicClosure (filterDef_2 F) := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure (filterDef_2 Ω)) (AlgebraicClosure (filterDef_2 F)) := lift.toRingHom.toAlgebra
  have : IsScalarTower (filterDef_2 Ω) (AlgebraicClosure (filterDef_2 Ω)) (AlgebraicClosure (filterDef_2 F)) :=
    IsScalarTower.of_algebraMap_eq fun a => (lift.commutes a).symm
  let κ : filterDef_2 Ω →+* AlgebraicClosure (filterDef_2 Ω) := algebraMap _ _
  let G : filterDef_2 F →+* AlgebraicClosure (filterDef_2 F) := algebraMap _ _
  have hG : ∀ w, G (ringHomDef_63 (fun _ => algebraMap Ω F) w) =
      algebraMap (AlgebraicClosure (filterDef_2 Ω)) (AlgebraicClosure (filterDef_2 F)) (κ w) :=
    fun w => (lift.commutes w).symm
  let aux_sym_1988 : F →+* AlgebraicClosure (filterDef_2 F) := G.comp (aux_decl_431 F)
  let h_step_53820 : F →+* AlgebraicClosure (filterDef_2 F) := G.comp ((ringHomDef_63 fun n => (τ n).toRingHom).comp (aux_decl_431 F))
  have h_step_39851 : ∀ f, aux_sym_1988 f = G ((fun _ => f : ℕ → F) : filterDef_2 F) := fun f => rfl
  have h_step_2911 : ∀ f, h_step_53820 f = G ((fun n => τ n f : ℕ → F) : filterDef_2 F) := fun f => rfl
  set S := adjoin (AlgebraicClosure (filterDef_2 Ω)) (Set.range aux_sym_1988) with hS
  set S' := adjoin (AlgebraicClosure (filterDef_2 Ω)) (Set.range h_step_53820) with hS'
  have h_step_3231 : ∀ f, h_step_53820 f ∈ S := by
    refine mem_of_intermediate_field_ring_hom_lem_2 _ hT h_step_53820 S (fun c => ?_) ?_
    · rw [h_step_2911]
      have e1 : (fun n => τ n (algebraMap Ω F c) : ℕ → F) =
          fun n => algebraMap Ω F (σ n c) := funext fun n => hτ n c
      rw [e1, ← eq_of_ring_hom_lem_176, hG]
      exact S.algebraMap_mem _
    · rintro t ⟨q, hq, q', hq', h_step_53183, rfl⟩
      have e1 : (fun n => τ n (q / q') : ℕ → F) = fun n =>
          (τ n q * X.D (τ n X.x) ^ 3) / (τ n q' * X.D (τ n X.x) ^ 3) :=
        funext fun n => h_step_28292 (τ n) _ q q' (aux_sym_9805 n).1 h_step_53183
      rw [h_step_2911, e1, aux_eq_lem_4677, map_div₀]
      have hb : ∀ k, G ((fun _ => RingHom.id F (b k : F)) : ℕ → F) ∈ S :=
        fun k => subset_adjoin _ _ ⟨(b k : F), rfl⟩
      exact S.div_mem
        (aux_mem_lem_2128 (fun k => (b k : F)) (fun _ => RingHom.id F) (fun _ => RingHom.id Ω)
          (fun _ _ => rfl) G κ hG S hb _ fun n => hrep _ ((aux_sym_9805 n).2 q hq))
        (aux_mem_lem_2128 (fun k => (b k : F)) (fun _ => RingHom.id F) (fun _ => RingHom.id Ω)
          (fun _ _ => rfl) G κ hG S hb _ fun n => hrep _ ((aux_sym_9805 n).2 q' hq'))
  have h_step_22733 : ∀ f, aux_sym_1988 f ∈ S' := by
    refine mem_of_intermediate_field_ring_hom_lem_2 _ hT aux_sym_1988 S' (fun c => ?_) ?_
    · have h1 := hG ((fun _ => c : ℕ → Ω) : filterDef_2 Ω)
      rw [eq_of_ring_hom_lem_176] at h1
      rw [h_step_39851, h1]
      exact S'.algebraMap_mem _
    · rintro t ⟨q, hq, q', hq', h_step_53183, rfl⟩
      have e1 : (fun _ => q / q' : ℕ → F) = fun n =>
          τ n ((τ n).symm q * X.D ((τ n).symm X.x) ^ 3) /
            τ n ((τ n).symm q' * X.D ((τ n).symm X.x) ^ 3) := by
        funext n
        rw [← map_div₀, ← h_step_28292 (τ n).symm _ q q' (aux_sym_1110 n).1 h_step_53183, RingEquiv.apply_symm_apply]
      rw [h_step_39851, e1, aux_eq_lem_4677, map_div₀]
      have hb : ∀ k, G ((fun n => (τ n).toRingHom (b k : F)) : ℕ → F) ∈ S' :=
        fun k => subset_adjoin _ _ ⟨(b k : F), rfl⟩
      exact S'.div_mem
        (aux_mem_lem_2128 (fun k => (b k : F)) (fun n => (τ n).toRingHom)
          (fun n => (σ n).toRingEquiv.toRingHom) (fun n c => hτ n c) G κ hG S' hb _
          fun n => hrep _ ((aux_sym_1110 n).2 q hq))
        (aux_mem_lem_2128 (fun k => (b k : F)) (fun n => (τ n).toRingHom)
          (fun n => (σ n).toRingEquiv.toRingHom) (fun n c => hτ n c) G κ hG S' hb _
          fun n => hrep _ ((aux_sym_1110 n).2 q' hq'))
  have aux_sym_10652 : S' = S := le_antisymm
    (adjoin_le_iff.mpr (by rintro _ ⟨f, rfl⟩; exact h_step_3231 f))
    (adjoin_le_iff.mpr (by rintro _ ⟨f, rfl⟩; exact h_step_22733 f))
  let j : F →+* S := aux_sym_1988.codRestrict S fun f => subset_adjoin _ _ ⟨f, rfl⟩
  let j' : F →+* S := h_step_53820.codRestrict S h_step_3231
  let aux_sym_6773 : Algebra ℂ (AlgebraicClosure (filterDef_2 Ω)) :=
    (κ.comp ((aux_decl_431 Ω).comp (algebraMap ℂ Ω))).toAlgebra
  let i : Ω →ₐ[ℂ] AlgebraicClosure (filterDef_2 Ω) :=
    { toRingHom := κ.comp (aux_decl_431 Ω), commutes' := fun c => rfl }
  let e : Ω →ₐ[ℂ] AlgebraicClosure (filterDef_2 Ω) :=
    { toRingHom := κ.comp ((ringHomDef_63 fun n => (σ n).toRingEquiv.toRingHom).comp (aux_decl_431 Ω))
      commutes' := fun c => by
        show κ ((fun n => σ n (algebraMap ℂ Ω c) : ℕ → Ω) : filterDef_2 Ω) =
          κ ((fun _ => algebraMap ℂ Ω c : ℕ → Ω) : filterDef_2 Ω)
        simp only [AlgEquiv.commutes] }
  have aux_sym_6778 : ∀ t : ℕ → F, (∀ n, Transcendental Ω (t n)) →
      Transcendental (AlgebraicClosure (filterDef_2 Ω)) (G (t : filterDef_2 F)) := fun t ht =>
    (Algebra.IsAlgebraic.transcendental_iff (filterDef_2 Ω) (AlgebraicClosure (filterDef_2 Ω))).mp
      (of_ring_hom_alg_hom_lem_18 G rfl t ht)
  refine ⟨AlgebraicClosure (filterDef_2 Ω), S, inferInstance, inferInstance, aux_sym_6773, inferInstance,
    inferInstance, i, e, j, j', ⟨fun a => Subtype.ext (hG (aux_decl_431 Ω a)), aux_eq_lem_1443 S j rfl,
      ⟨x, (transcendental_algebraMap_iff (algebraMap S _).injective).mp (aux_sym_6778 _ fun _ => hx)⟩⟩,
    ⟨fun a => Subtype.ext ?_, aux_eq_lem_1443 S j' aux_sym_10652,
      ⟨x, (transcendental_algebraMap_iff (algebraMap S _).injective).mp
        (aux_sym_6778 _ fun n => aux_lem_22241 (σ n).toRingEquiv (τ n) (hτ n) hx)⟩⟩, ?_⟩
  · show h_step_53820 (algebraMap Ω F a) = _
    rw [h_step_2911, show (fun n => τ n (algebraMap Ω F a) : ℕ → F) = fun n => algebraMap Ω F (σ n a)
      from funext fun n => hτ n a]
    exact hG ((fun n => σ n a : ℕ → Ω) : filterDef_2 Ω)
  · intro μ μ' h
    exact aux_eq_lem_6750 (a := fun n => σ n μ) (b := fun _ => μ') (κ.injective h)

end aux_sym_5167.AuxNs6291.AuxNs4657

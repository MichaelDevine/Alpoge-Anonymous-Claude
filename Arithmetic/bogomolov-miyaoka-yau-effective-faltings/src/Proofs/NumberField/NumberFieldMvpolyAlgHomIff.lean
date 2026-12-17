import Proofs.Scheme.SchemeIntermediateFieldNumberFieldNeZero2

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial AuxNs3019.AuxNs3294 AuxNs5806

namespace AuxNs5191

theorem aux_iff_lem_1793 {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) (a : N × AddSubgroup N)
    (P : M) : (f.symm a.1).toMul⁻¹ * P ∈ aux_decl_258 f a.2 ↔ f (.ofMul P) - a.1 ∈ a.2 := by
  rw [aux_iff_lem_1904, ofMul_mul, ofMul_inv, ofMul_toMul, map_add, map_neg, f.apply_symm_apply, neg_add_eq_sub]

theorem of_subgroup_lem_12 {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) {Γ : Subgroup M} (hΓ : Γ.FG) :
    (Γ.toAddSubgroup.map f.toAddMonoidHom).FG := by
  obtain ⟨S, hS⟩ := (Subgroup.fg_iff_add_fg Γ).1 hΓ
  classical
  exact ⟨S.image f, by rw [Finset.coe_image, ← hS, AddMonoidHom.map_closure]; rfl⟩

end AuxNs5191

open AuxNs5191 in
theorem aux_lem_28859 : AuxNs5191 := by
  intro aux_sym_10633 aux_sym_3527 cut presentation projective K _ A X hX Γ hΓ
  obtain ⟨m, ⟨c⟩⟩ := aux_sym_10633 K A
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (aux_sym_356 c)
  obtain ⟨n', σ, h_step_47735, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := mvpoly_iff_lem_5 aux_sym_3527 presentation c
  haveI : IsAlgClosure K aux_sym_335 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := projective K r (Fin n) (Fin n') ρ hρ ω G span closed hΛ aux_sym_335
    (fun i => map (algebraMap K aux_sym_335) (σ i)) (fun i => (h_step_47735 i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map f.toAddMonoidHom) (of_subgroup_lem_12 f hΓ)
  classical
  refine ⟨s.image fun a => ((f.symm a.1).toMul, aux_decl_258 f a.2), fun P => ?_⟩
  have on : (f (.ofMul P)).aux_sym_7508 (fun i => map (algebraMap K aux_sym_335) (σ i)) ↔ Set.range P.left ⊆ X := by
    rw [← aux_sym_7477 hf hσ P]
    simp only [AuxNs3590.AuxStruct13.aux_sym_7508, aeval_map_algebraMap]
  have mem : f (.ofMul P) ∈ Γ.toAddSubgroup.map f.toAddMonoidHom ↔ P ∈ Γ := by
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  rw [← mem, ← on, hs]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, (aux_iff_lem_1793 f a P).2 h⟩
  · rintro ⟨_, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, (aux_iff_lem_1793 f a P).1 h⟩

end AuxNs4536

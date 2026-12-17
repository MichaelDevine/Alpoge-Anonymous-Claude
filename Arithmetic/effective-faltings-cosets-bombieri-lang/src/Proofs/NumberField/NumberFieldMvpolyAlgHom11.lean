import Proofs.NumberField.NumberFieldMvpolyRingHom13
import Proofs.NumberField.NumberFieldMvpolyAlgHomIff

namespace AuxNs4536.AuxNs1624

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial AuxNs3019.AuxNs3294
  AuxNs4536.AuxNs5806 AuxNs4536.AuxNs5191

theorem aux_lem_28859 : AuxNs5191 := by
  intro aux_sym_7563 aux_sym_2765 K _ G X hX Γ hΓ
  obtain ⟨r, n, c, ρ, ω, H, e, hρ, span, closed, -, -, h_step_26491⟩ := aux_sym_7563 K G
  obtain ⟨n', σ, h_step_47735, hσ⟩ := h_step_26491 X hX
  haveI : IsAlgClosure K aux_sym_335 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := aux_sym_2765 K r (Fin n) (Fin n') ρ hρ ω H span closed trivial aux_sym_335
    (fun i => map (algebraMap K aux_sym_335) (σ i)) (fun i => (h_step_47735 i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map e.toAddMonoidHom) (of_subgroup_lem_12 e hΓ)
  classical
  refine ⟨s.image fun a => ((e.symm a.1).toMul, aux_decl_258 e a.2), fun P => ?_⟩
  have on : (e (.ofMul P)).aux_sym_7508 (fun i => map (algebraMap K aux_sym_335) (σ i)) ↔ Set.range P.left ⊆ X := by
    rw [hσ P]
    simp only [AuxNs3590.AuxStruct13.aux_sym_7508, aeval_map_algebraMap]
  have mem : e (.ofMul P) ∈ Γ.toAddSubgroup.map e.toAddMonoidHom ↔ P ∈ Γ := by
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  rw [← mem, ← on, hs]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, (aux_iff_lem_1793 e a P).2 h⟩
  · rintro ⟨_, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, (aux_iff_lem_1793 e a P).1 h⟩

end AuxNs4536.AuxNs1624

module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler7

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs4487

open Polynomial AuxNs3019.AuxNs6255

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma of_poly_eval_lem_3 {G H : k[X][X]} {t y : K} (ht : Transcendental k t)
    (hG : Irreducible G) (aux_sym_8921 : 0 < G.natDegree)
    (h_step_17485 : G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0)
    (h_step_26561 : H.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0) : G ∣ H := by
  have hinj : Function.Injective (aeval t : k[X] →ₐ[k] K).toRingHom :=
    transcendental_iff_injective.mp ht
  set f : FractionRing k[X] →+* K := IsFractionRing.lift hinj
  have hf : f.comp (algebraMap k[X] (FractionRing k[X])) =
      (aeval t : k[X] →ₐ[k] K).toRingHom := RingHom.ext (IsFractionRing.lift_algebraMap hinj)
  have hprim := hG.isPrimitive aux_sym_8921.ne'
  have hirr := (hprim.irreducible_iff_irreducible_map_fraction_map
    (K := FractionRing k[X])).mp hG
  refine hprim.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing k[X]) ?_
  by_contra h_step_22107
  obtain ⟨a, b, hab⟩ := hirr.coprime_iff_not_dvd.mpr h_step_22107
  have := congrArg (eval₂ f y) hab
  rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_map, eval₂_map, hf, h_step_17485, h_step_26561, eval₂_one] at this
  simp at this

theorem aux_lem_16281 : polyAlgHomAevalDef_4 := by
  intro k K E _ _ _ _ _ _ _ G t y x h aux_sym_3024 hG hh hdvd
  set ev : k[X][X] →+* E :=
    (algebraMap K E).comp (eval₂RingHom (aeval t : k[X] →ₐ[k] K).toRingHom y) with aux_sym_398
  have hT : ev (C (X - C x)) = algebraMap K E t - algebraMap k E x := by
    simp [aux_sym_398, ← IsScalarTower.algebraMap_apply]
  have hH : ev (h.map C) = aeval (algebraMap K E y) h := by
    rw [aeval_algebraMap_apply]
    simp only [aux_sym_398, RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_map,
      aeval_def]
    have hC : (aeval t : k[X] →ₐ[k] K).toRingHom.comp C = algebraMap k K :=
      RingHom.ext fun c => by simp
    rw [hC]
  set A : Subring E := ev.range
  have hI : Ideal.span {(⟨_, C (X - C x), rfl⟩ : A), ⟨_, h.map C, rfl⟩} ≠ ⊤ := by
    intro htop
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp (htop ▸ Submodule.mem_top (x := (1 : A)))
    obtain ⟨P, hP⟩ := a.2
    obtain ⟨Q, hQ⟩ := b.2
    have hD : ev (P * C (X - C x) + Q * h.map C - 1) = 0 := by
      have := congrArg Subtype.val hab
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_one] at this
      rw [map_sub, map_add, map_mul, map_mul, hP, hQ, this, map_one, sub_self]
    have h_step_21301 : G ∣ P * C (X - C x) + Q * h.map C - 1 :=
      of_poly_eval_lem_3 aux_sym_3024.transcendental hG aux_sym_3024.natDegree_pos aux_sym_3024.root
        ((map_eq_zero_iff _ (algebraMap K E).injective).mp hD)
    set ψ : k[X][X] →+* AdjoinRoot h :=
      eval₂RingHom ((AdjoinRoot.of h).comp (evalRingHom x)) (AdjoinRoot.root h)
    have h_step_12616 : ((AdjoinRoot.of h).comp (evalRingHom x)).comp C = AdjoinRoot.of h :=
      RingHom.ext fun c => by simp
    have h_step_38832 : ψ G = 0 := by
      rw [coe_eval₂RingHom, ← eval₂_map, ← AdjoinRoot.algebraMap_eq, ← aeval_def,
        AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
      exact hdvd
    have h_step_31336 : ψ (h.map C) = 0 := by
      rw [coe_eval₂RingHom, eval₂_map, h_step_12616, AdjoinRoot.eval₂_root]
    have h_step_5607 : ψ (C (X - C x)) = 0 := by simp [ψ]
    obtain ⟨R, hR⟩ := h_step_21301
    have h_step_29662 := congrArg ψ hR
    rw [map_mul, h_step_38832, zero_mul, map_sub, map_add, map_mul, map_mul, h_step_5607, h_step_31336, map_one] at h_step_29662
    have := AdjoinRoot.nontrivial h (natDegree_pos_iff_degree_pos.mp hh).ne'
    simp at h_step_29662
  obtain ⟨O, h_step_16159, h_step_690⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hmem : ∀ p : k[X][X], ev p ∈ O := fun p => h_step_16159 ⟨p, rfl⟩
  refine ⟨O, fun c => ?_, ?_, ?_, ?_⟩
  · simpa [aux_sym_398, ← IsScalarTower.algebraMap_apply] using hmem (C (C c))
  · simpa [aux_sym_398] using hmem X
  · rw [← hT, ← ValuationSubring.mem_nonunits_iff]
    exact h_step_690 ⟨_, Ideal.subset_span (Set.mem_insert _ _), rfl⟩
  · rw [← hH, ← ValuationSubring.mem_nonunits_iff]
    exact h_step_690 ⟨_, Ideal.subset_span (Set.mem_insert_of_mem _ rfl), rfl⟩

end AuxNs3019.AuxNs4487

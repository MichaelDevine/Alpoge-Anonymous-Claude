module

public import Proofs.ArtinGalois.AbelianHeightsNs378DerivStruct10

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs378

open Polynomial Corollaries.Curves

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma polynomial_rings_dvd_of_irred_inj_lem {G H : k[X][X]} {t y : K} (ht : Transcendental k t)
    (hG : Irreducible G) (IsPolyCoeffNatDegLePred6 : 0 < G.natDegree)
    (h_tendsto_hyp_40 : G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0)
    (h_matrix_mem_hyp_2 : H.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0) : G ∣ H := by
  have hinj : Function.Injective (aeval t : k[X] →ₐ[k] K).toRingHom :=
    transcendental_iff_injective.mp ht
  set f : FractionRing k[X] →+* K := IsFractionRing.lift hinj
  have hf : f.comp (algebraMap k[X] (FractionRing k[X])) =
      (aeval t : k[X] →ₐ[k] K).toRingHom := RingHom.ext (IsFractionRing.lift_algebraMap hinj)
  have hprim := hG.isPrimitive IsPolyCoeffNatDegLePred6.ne'
  have hirr := (hprim.irreducible_iff_irreducible_map_fraction_map
    (K := FractionRing k[X])).mp hG
  refine hprim.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing k[X]) ?_
  by_contra h_dvd_hyp_104
  obtain ⟨a, b, hab⟩ := hirr.coprime_iff_not_dvd.mpr h_dvd_hyp_104
  have := congrArg (eval₂ f y) hab
  rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_map, eval₂_map, hf, h_tendsto_hyp_40, h_matrix_mem_hyp_2, eval₂_one] at this
  simp at this

theorem matrix_linear_eq_lem_6968 : IsIrredNatDegValExistsPred := by
  intro k K E _ _ _ _ _ _ _ G t y x h absDef_164 hG hh hdvd
  set ev : k[X][X] →+* E :=
    (algebraMap K E).comp (eval₂RingHom (aeval t : k[X] →ₐ[k] K).toRingHom y) with matrix_linear_eq_of_mvpoly_poly_lem_12
  have hT : ev (C (X - C x)) = algebraMap K E t - algebraMap k E x := by
    simp [matrix_linear_eq_of_mvpoly_poly_lem_12, ← IsScalarTower.algebraMap_apply]
  have hH : ev (h.map C) = aeval (algebraMap K E y) h := by
    rw [aeval_algebraMap_apply]
    simp only [matrix_linear_eq_of_mvpoly_poly_lem_12, RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_map,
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
    have h_le_hyp_5934 : G ∣ P * C (X - C x) + Q * h.map C - 1 :=
      polynomial_rings_dvd_of_irred_inj_lem absDef_164.transcendental hG absDef_164.natDegree_pos absDef_164.root
        ((map_eq_zero_iff _ (algebraMap K E).injective).mp hD)
    set ψ : k[X][X] →+* AdjoinRoot h :=
      eval₂RingHom ((AdjoinRoot.of h).comp (evalRingHom x)) (AdjoinRoot.root h)
    have h_step_hyp_14316 : ((AdjoinRoot.of h).comp (evalRingHom x)).comp C = AdjoinRoot.of h :=
      RingHom.ext fun c => by simp
    have h_step_hyp_43956 : ψ G = 0 := by
      rw [coe_eval₂RingHom, ← eval₂_map, ← AdjoinRoot.algebraMap_eq, ← aeval_def,
        AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
      exact hdvd
    have h_integrable_hyp_106 : ψ (h.map C) = 0 := by
      rw [coe_eval₂RingHom, eval₂_map, h_step_hyp_14316, AdjoinRoot.eval₂_root]
    have h_step_hyp_6410 : ψ (C (X - C x)) = 0 := by simp [ψ]
    obtain ⟨R, hR⟩ := h_le_hyp_5934
    have h_step_hyp_33678 := congrArg ψ hR
    rw [map_mul, h_step_hyp_43956, zero_mul, map_sub, map_add, map_mul, map_mul, h_step_hyp_6410, h_integrable_hyp_106, map_one] at h_step_hyp_33678
    have := AdjoinRoot.nontrivial h (natDegree_pos_iff_degree_pos.mp hh).ne'
    simp at h_step_hyp_33678
  obtain ⟨O, h_step_hyp_18290, h_step_hyp_840⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hmem : ∀ p : k[X][X], ev p ∈ O := fun p => h_step_hyp_18290 ⟨p, rfl⟩
  refine ⟨O, fun c => ?_, ?_, ?_, ?_⟩
  · simpa [matrix_linear_eq_of_mvpoly_poly_lem_12, ← IsScalarTower.algebraMap_apply] using hmem (C (C c))
  · simpa [matrix_linear_eq_of_mvpoly_poly_lem_12] using hmem X
  · rw [← hT, ← ValuationSubring.mem_nonunits_iff]
    exact h_step_hyp_840 ⟨_, Ideal.subset_span (Set.mem_insert _ _), rfl⟩
  · rw [← hH, ← ValuationSubring.mem_nonunits_iff]
    exact h_step_hyp_840 ⟨_, Ideal.subset_span (Set.mem_insert_of_mem _ rfl), rfl⟩

end Corollaries.AbelianHeightsNs378

import Proofs.IntermediateField.IntermediateFieldNumberFieldLaurentIff2
import Proofs.IntermediateField.IntermediateFieldNumberFieldLaurentLe

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.Field

namespace AuxNs353
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : AuxNs353 F K g)

private theorem aux_iff_lem_39 (R : Type) [CommRing R] [Algebra R K] (f : K) :
    f ∈ Algebra.adjoin R {D.φ.1} ↔ f ∈ Submodule.span R (Set.range fun i : ℕ => (D.φ ^ i).1) := by
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submonoid.coe_powers]
  simp

private theorem lin_indep_lem_68 : LinearIndependent D.κ fun i : ℕ => D.ρ (D.φ ^ i) := by
  have := (Polynomial.basisMonomials D.κ).linearIndependent.map' (Polynomial.aeval (D.ρ D.φ)).toLinearMap
    (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 D.aux_lem_5547.1))
  simpa [Function.comp_def] using this

theorem aux_mem_lem_14 {f : K} (hf : f ∈ Algebra.adjoin F {D.φ.1}) (hV : f ∈ D.V) :
    f ∈ Algebra.adjoin D.O {D.φ.1} := by
  exact (D.aux_iff_lem_39 _ _).2 (submodule_mem_of_alg_hom_subring_lem D.aux_iff_lem_664 D.alg_hom_mem_lem_28 D.lin_indep_lem_68
    (fun a h => (D.aux_sym_5914 a).1 h) ((D.aux_iff_lem_39 _ _).1 hf) hV)

theorem alg_hom_eq_lem_256 {f : K} (hf : f ∈ Algebra.adjoin F {D.φ.1}) :
    ∃ a : F, D.V.valuation f = D.V.valuation (algebraMap F K a) := by
  exact alg_hom_eq_lem_208 D.aux_iff_lem_664 D.alg_hom_mem_lem_28 D.lin_indep_lem_68 ((D.aux_iff_lem_39 _ _).1 hf)

theorem aux_lem_21336 {f : K} (hf : f ∈ F⟮D.φ.1⟯) : ∃ q ∈ Algebra.adjoin D.O {D.φ.1},
    D.V.valuation q = 1 ∧ q * f ∈ Algebra.adjoin F {D.φ.1} := by
  obtain ⟨p, hp, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hf
  obtain rfl | h0 := eq_or_ne q 0
  · exact ⟨1, one_mem _, map_one _, by simp⟩
  obtain ⟨a, ha⟩ := D.alg_hom_eq_lem_256 hq
  have aux_sym_6589 : D.V.valuation (algebraMap F K a⁻¹ * q) = 1 := by
    rw [map_mul, map_inv₀, map_inv₀, ← ha, inv_mul_cancel₀ ((map_ne_zero _).2 h0)]
  refine ⟨_, D.aux_mem_lem_14 (mul_mem (algebraMap_mem _ _) hq) ((D.V.valuation_le_one_iff _).1 aux_sym_6589.le), aux_sym_6589, ?_⟩
  rw [mul_assoc, mul_div_cancel₀ _ h0]
  exact mul_mem (algebraMap_mem _ _) hp

theorem alg_hom_mem_lem_62 (f : D.V) (hf : f.1 ∈ (algebraMap F⟮D.φ.1⟯ K).range) :
    D.ρ f ∈ (algebraMap D.κ⟮D.ρ D.φ⟯ D.L).range := by
  obtain ⟨⟨x, hx⟩, e⟩ := hf
  obtain rfl : x = f.1 := e
  obtain ⟨q, hq, aux_sym_6589, hp⟩ := D.aux_lem_21336 hx
  let Q : D.V := ⟨q, D.aux_mem_lem_2063 hq⟩
  have h0 : D.ρ Q ≠ 0 := fun h => ((D.aux_iff_lem_664 Q).1 h).ne aux_sym_6589
  refine ⟨⟨D.ρ f, IntermediateField.mem_adjoin_iff_div.2 ⟨_, D.aux_mem_lem_2456 (Q * f)
    (D.aux_mem_lem_14 hp (Q * f).2), _, D.aux_mem_lem_2456 Q hq, ?_⟩⟩, rfl⟩
  rw [map_mul, mul_div_cancel_left₀ _ h0]

end AuxNs353

end aux_sym_5167.aux_sym_7962.Field

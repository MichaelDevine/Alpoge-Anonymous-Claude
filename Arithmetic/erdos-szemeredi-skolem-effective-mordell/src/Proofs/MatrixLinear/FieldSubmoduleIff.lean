import Proofs.ArtinGalois.FieldIff168
import Proofs.MatrixLinear.FieldSumMem

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Field

namespace MatrixLinearNs112
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : MatrixLinearNs112 F K g)

private theorem submodule_iff_lem (R : Type) [CommRing R] [Algebra R K] (f : K) :
    f ∈ Algebra.adjoin R {D.φ.1} ↔ f ∈ Submodule.span R (Set.range fun i : ℕ => (D.φ ^ i).1) := by
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submonoid.coe_powers]
  simp

private theorem matrix_linear_eq_of_lin_indep_lem_50 : LinearIndependent D.κ fun i : ℕ => D.ρ (D.φ ^ i) := by
  have := (Polynomial.basisMonomials D.κ).linearIndependent.map' (Polynomial.aeval (D.ρ D.φ)).toLinearMap
    (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 D.artin_galois_finite_lem_16.1))
  simpa [Function.comp_def] using this

theorem core_arithmetic_mem_lem_10 {f : K} (hf : f ∈ Algebra.adjoin F {D.φ.1}) (hV : f ∈ D.V) :
    f ∈ Algebra.adjoin D.O {D.φ.1} := by
  exact (D.submodule_iff_lem _ _).2 (submodule_mem_lem_384 D.val_iff_lem_168 D.artin_galois_mem_lem_618 D.matrix_linear_eq_of_lin_indep_lem_50
    (fun a h => (D.artin_galois_mem_lem_718 a).1 h) ((D.submodule_iff_lem _ _).1 hf) hV)

theorem val_eq_lem_302 {f : K} (hf : f ∈ Algebra.adjoin F {D.φ.1}) :
    ∃ a : F, D.V.valuation f = D.V.valuation (algebraMap F K a) := by
  exact abelian_heights_eq_of_val_lem_8 D.val_iff_lem_168 D.artin_galois_mem_lem_618 D.matrix_linear_eq_of_lin_indep_lem_50 ((D.submodule_iff_lem _ _).1 hf)

theorem mvpoly_poly_ne_zero_lem_194 {f : K} (hf : f ∈ F⟮D.φ.1⟯) : ∃ q ∈ Algebra.adjoin D.O {D.φ.1},
    D.V.valuation q = 1 ∧ q * f ∈ Algebra.adjoin F {D.φ.1} := by
  obtain ⟨p, hp, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hf
  obtain rfl | h0 := eq_or_ne q 0
  · exact ⟨1, one_mem _, map_one _, by simp⟩
  obtain ⟨a, ha⟩ := D.val_eq_lem_302 hq
  have core_arithmetic_eq_lem_15176 : D.V.valuation (algebraMap F K a⁻¹ * q) = 1 := by
    rw [map_mul, map_inv₀, map_inv₀, ← ha, inv_mul_cancel₀ ((map_ne_zero _).2 h0)]
  refine ⟨_, D.core_arithmetic_mem_lem_10 (mul_mem (algebraMap_mem _ _) hq) ((D.V.valuation_le_one_iff _).1 core_arithmetic_eq_lem_15176.le), core_arithmetic_eq_lem_15176, ?_⟩
  rw [mul_assoc, mul_div_cancel₀ _ h0]
  exact mul_mem (algebraMap_mem _ _) hp

theorem matrix_linear_mem_lem_2424 (f : D.V) (hf : f.1 ∈ (algebraMap F⟮D.φ.1⟯ K).range) :
    D.ρ f ∈ (algebraMap D.κ⟮D.ρ D.φ⟯ D.L).range := by
  obtain ⟨⟨x, hx⟩, e⟩ := hf
  obtain rfl : x = f.1 := e
  obtain ⟨q, hq, core_arithmetic_eq_lem_15176, hp⟩ := D.mvpoly_poly_ne_zero_lem_194 hx
  let Q : D.V := ⟨q, D.schemes_curves_mem_lem_328 hq⟩
  have h0 : D.ρ Q ≠ 0 := fun h => ((D.val_iff_lem_168 Q).1 h).ne core_arithmetic_eq_lem_15176
  refine ⟨⟨D.ρ f, IntermediateField.mem_adjoin_iff_div.2 ⟨_, D.artin_galois_mem_lem_1240 (Q * f)
    (D.core_arithmetic_mem_lem_10 hp (Q * f).2), _, D.artin_galois_mem_lem_1240 Q hq, ?_⟩⟩, rfl⟩
  rw [map_mul, mul_div_cancel_left₀ _ h0]

end MatrixLinearNs112

end Arithmetic2.MilnorWood.Field

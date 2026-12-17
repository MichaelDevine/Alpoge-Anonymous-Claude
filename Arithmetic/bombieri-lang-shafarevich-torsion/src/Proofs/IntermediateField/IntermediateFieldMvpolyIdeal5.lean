import Proofs.General.AuxDefs10
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq15
set_option autoImplicit false

namespace aux_sym_7646.D
open MvPolynomial IntermediateField aux_sym_7646.B.AuxNs6787 in
theorem aux_lem_16251 : AuxStruct94 → AuxNs4726 := by
  intro _ N n K _ χ 𝓘 h
  classical
  let Ω := AlgebraicClosure K
  let Q := fun (P : Ideal (MvPolynomial (Fin (n + 1)) Ω)) (I : Ideal (aux_sym_123 N K)) => I ∈ 𝓘 ∧ ∃ (R : Type) (_ : Field R) (_ : Algebra Ω R) (x : Fin N → R) (t : Fin (n + 1) → R),
    BirationalCaseInternal.auxDef_3164 (I.map (MvPolynomial.map (algebraMap K Ω))) x ∧ adjoin Ω (Set.range t) = ⊤ ∧ RingHom.ker (aeval t : _ →ₐ[Ω] R) = P
  have F := (Ideal.span {MvPolynomial.map (algebraMap K Ω) χ}).finite_minimalPrimes_of_isNoetherianRing.image fun P => Classical.epsilon (Q P)
  refine ⟨F.toFinset, fun I m => ?_⟩
  obtain ⟨c0, R, _, _, x, t, f, r, g, z⟩ := h I m
  obtain ⟨m₁, R₁, _, _, x₁, t₁, f₁, g₁, k₁⟩ := Classical.epsilon_spec (p := Q _) ⟨I, m, R, _, _, _, _, f, g, rfl⟩
  obtain ⟨η, w⟩ := aux_sym_369 t₁ _ g₁ g k₁
  exact ⟨_, F.mem_toFinset.2 ⟨_, mvpoly_lem_11 t g r ((map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap K Ω).injective)).2 c0) z, rfl⟩, m₁, R, _, _, _, _, f, aux_sym_7646.B.AuxNs6787.aux_sym_8472 f₁ η w⟩
end aux_sym_7646.D

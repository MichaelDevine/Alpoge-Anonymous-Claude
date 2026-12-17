module
public import Proofs.Kaehler.KaehlerMvpolyMatrix

public section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open DirectSum

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] (𝒜 : ℕ → Submodule k A)
  [GradedAlgebra 𝒜]

private noncomputable def aux_sym_930 (u : kˣ) : A →ₐ[k] A :=
  (toAlgebra k (fun d => 𝒜 d) (fun d => (u : k) ^ d • (𝒜 d).subtype)
      (by simp)
      (fun {i j} a b => by
        simp [pow_add, smul_smul, mul_comm])).comp
    (decomposeAlgEquiv 𝒜).toAlgHom

private theorem aux_eq_lem_7438 (u : kˣ) {d : ℕ} {a : A} (ha : a ∈ 𝒜 d) :
    aux_sym_930 𝒜 u a = (u : k) ^ d • a := by
  simp only [aux_sym_930, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
    decomposeAlgEquiv_apply, decompose_of_mem 𝒜 ha, toAlgebra_apply]
  exact toSemiring_of (R := A) _ _ _ _ _

private theorem aux_eq_lem_5666 (u : kˣ) (a : A) :
    aux_sym_930 𝒜 u⁻¹ (aux_sym_930 𝒜 u a) = a := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous a =>
    rw [aux_eq_lem_7438 𝒜 u a.2, aux_eq_lem_7438 𝒜 u⁻¹ (Submodule.smul_mem _ _ a.2), smul_smul,
      ← mul_pow, Units.inv_mul, one_pow, one_smul]
  | add a b ha hb => simp [ha, hb]

theorem aux_lem_10689 : submoduleRingHomAlgHomDef_2 := by
  intro k A L _ _ _ _ _ _ _ 𝒜 _ t
  have hs : Function.Injective ((algebraMap A L).comp (aux_sym_930 𝒜 t).toRingHom) :=
    (IsFractionRing.injective A L).comp (Function.LeftInverse.injective (aux_eq_lem_5666 𝒜 t))
  exact ⟨aux_sym_930 𝒜 t, IsFractionRing.lift hs, fun d a ha => aux_eq_lem_7438 𝒜 t ha,
    fun a => IsFractionRing.lift_algebraMap hs a⟩

end aux_sym_5167.aux_sym_6953.AuxNs1443

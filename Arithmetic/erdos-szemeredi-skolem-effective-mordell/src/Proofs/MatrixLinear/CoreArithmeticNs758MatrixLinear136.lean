module
public import Proofs.SchemesCurves.CoreArithmeticNs758InjSumEq

public section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open DirectSum

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] (𝒜 : ℕ → Submodule k A)
  [GradedAlgebra 𝒜]

private noncomputable def matrixLinearDef_136 (u : kˣ) : A →ₐ[k] A :=
  (toAlgebra k (fun d => 𝒜 d) (fun d => (u : k) ^ d • (𝒜 d).subtype)
      (by simp)
      (fun {i j} a b => by
        simp [pow_add, smul_smul, mul_comm])).comp
    (decomposeAlgEquiv 𝒜).toAlgHom

private theorem matrix_linear_eq_lem_6348 (u : kˣ) {d : ℕ} {a : A} (ha : a ∈ 𝒜 d) :
    matrixLinearDef_136 𝒜 u a = (u : k) ^ d • a := by
  simp only [matrixLinearDef_136, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
    decomposeAlgEquiv_apply, decompose_of_mem 𝒜 ha, toAlgebra_apply]
  exact toSemiring_of (R := A) _ _ _ _ _

private theorem matrix_linear_eq_lem_4800 (u : kˣ) (a : A) :
    matrixLinearDef_136 𝒜 u⁻¹ (matrixLinearDef_136 𝒜 u a) = a := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous a =>
    rw [matrix_linear_eq_lem_6348 𝒜 u a.2, matrix_linear_eq_lem_6348 𝒜 u⁻¹ (Submodule.smul_mem _ _ a.2), smul_smul,
      ← mul_pow, Units.inv_mul, one_pow, one_smul]
  | add a b ha hb => simp [ha, hb]

theorem inj_eq_lem_174 : IsSubmoduleExistsPred74 := by
  intro k A L _ _ _ _ _ _ _ 𝒜 _ t
  have hs : Function.Injective ((algebraMap A L).comp (matrixLinearDef_136 𝒜 t).toRingHom) :=
    (IsFractionRing.injective A L).comp (Function.LeftInverse.injective (matrix_linear_eq_lem_4800 𝒜 t))
  exact ⟨matrixLinearDef_136 𝒜 t, IsFractionRing.lift hs, fun d a ha => matrix_linear_eq_lem_6348 𝒜 t ha,
    fun a => IsFractionRing.lift_algebraMap hs a⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs758

import Proofs.PolynomialRings.WittSubspaceNs130TotDegLe

noncomputable section
namespace Arithmetic2.FixedDegree.WittSubspaceNs130
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.AllDegreesForm
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : Data2 p α β κ)

private theorem witt_subspace_eq_lem_3422 : D.core_arithmetic_nonempty_lem ∘ Sum.inl = D.wittDef_108 := rfl

private theorem witt_subspace_eq_lem_284 (F : MatrixLinearNs166 (AlgClosureLoc6 p) D.n α) :
    ev (AlgClosureLoc6 p) (fun _ : α => D.n) D.wittDef_108 F = algebraMap _ D.Field F := by
  have h : ev (AlgClosureLoc6 p) (fun _ : α => D.n) D.wittDef_108 = IsScalarTower.toAlgHom (AlgClosureLoc6 p) (MatrixLinearNs166 (AlgClosureLoc6 p) D.n α) D.Field := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [ideal_eq_lem_354, IsScalarTower.coe_toAlgHom', wittDef_108, WittVector.map_coeff]
    simp [threeSiteGhzOrWittVar, v.2]
    rfl
  rw [h, IsScalarTower.coe_toAlgHom']

private theorem witt_eq_of_mvpoly_poly_lem_4 (P : MvPolynomial α (WittSubspaceNs46 p)) :
    wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) D.wittDef_108 P =
      WittVector.map (algebraMap (MatrixLinearNs166 (AlgClosureLoc6 p) D.n α) D.Field) (wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) (threeSiteGhzOrWittVar p _ (AlgClosureLoc6 p)) P) := by
  rw [wittMvpolyPolyDef_6, wittMvpolyPolyDef_6, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1

theorem witt_subspace_eq_lem_3476 : pull p (AlgClosureLoc6 p) D.n .inl D.coeffDef_80 = coeffDef_64 p (AlgClosureLoc6 p) D.n (β := β) D.den := by
  have h := congrArg (fun w => WittVector.coeff w 0) (Arithmetic2.V.WittSubspaceNs60.ArtinGaloisFrobeniusNs4.witt_eq_of_mvpoly_lem (p := p) (K := AlgClosureLoc6 p) D.n
    (Sum.inl : α → α ⊕ β) id D.den)
  simp only [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, id] at h
  rw [coeffDef_80, map_pow, coeffDef_64, wittMvpolyPolyDef_6, wittMvpolyPolyDef_6, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.algebraMap_eq]
  exact congrArg (· ^ p ^ (D.n - 1)) h

theorem witt_prime_coeff_ne_zero_lem : (wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) (D.core_arithmetic_nonempty_lem ∘ .inl) D.den).coeff 0 ≠ 0 := by
  rw [witt_subspace_eq_lem_3422, witt_eq_of_mvpoly_poly_lem_4, WittVector.map_coeff]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h0 => D.prop_fld_728 ?_
  rw [← witt_subspace_eq_lem_3476, coeffDef_80, h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), map_zero]

theorem witt_subspace_eq_lem_1422 : wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) D.wittDef_108 D.den * D.wittDef_94 = 1 := by
  have : CharP D.Field p :=
    charP_of_injective_algebraMap (algebraMap (AlgClosureLoc6 p) D.Field).injective p
  exact Ring.mul_inverse_cancel _ (WittVector.isUnit_of_coeff_zero_ne_zero _ D.witt_prime_coeff_ne_zero_lem)

theorem witt_subspace_eq_lem_2304 (l : β) :
    wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) (D.core_arithmetic_nonempty_lem ∘ .inl) D.den * D.core_arithmetic_nonempty_lem (.inr l) = wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) (D.core_arithmetic_nonempty_lem ∘ .inl) (D.num l) := by
  rw [witt_subspace_eq_lem_3422, show D.core_arithmetic_nonempty_lem (.inr l) = D.wittDef_94 * wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) D.wittDef_108 (D.num l) from rfl,
    ← mul_assoc, witt_subspace_eq_lem_1422, one_mul]

theorem inj_eq_lem_528 (F : MatrixLinearNs166 (AlgClosureLoc6 p) D.n α) : D.submoduleDef_28 (pull p (AlgClosureLoc6 p) D.n .inl F) = algebraMap _ D.Field F := by
  rw [submoduleDef_28, (D.prime_prop_lem_34 Sum.inl Sum.inl_injective).2.2.1, witt_subspace_eq_lem_3422, witt_subspace_eq_lem_284]

theorem submodule_inj_exists_lem : Function.Injective (ev (AlgClosureLoc6 p) (fun _ : α => D.n) (D.core_arithmetic_nonempty_lem ∘ .inl)) := by
  intro F G h
  rw [witt_subspace_eq_lem_3422, witt_subspace_eq_lem_284, witt_subspace_eq_lem_284] at h
  exact IsFractionRing.injective _ _ h

theorem submodule_prop_lem_8 (h : IsPrimePrimeEqPred p D.n D.den D.num D.ρ D.u (D.τ ∘ .inl) D.γ D.k D.len) :
    ∃ 𝒞 : ℕ → Submodule (AlgClosureLoc6 p) D.Field, D.IsSubmoduleSubmoduleExistsPred 𝒞 := by
  obtain ⟨𝒞, h𝒞⟩ := h D.Field D.core_arithmetic_nonempty_lem D.wittDef_94 D.witt_subspace_eq_lem_1422 fun _ => rfl
  exact ⟨𝒞, h𝒞⟩

end Data2
end Arithmetic2.FixedDegree.WittSubspaceNs130

module

public import Proofs.ArtinGalois.MatrixLinearNs1798Rep
public import Proofs.MatrixLinear.MatrixLinearNs1798MatrixLinearEq
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ArtinDedekindLSeries.MatrixLinearNs1798

namespace MatrixLinearNs1648

theorem matrix_linear_eq_lem_5514 {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
    (e : M ≃ₗ[ℂ] N) (g : M →ₗ[ℂ] M) (h : N →ₗ[ℂ] N) (he : ∀ x, e (g x) = h (e x)) :
    LinearMap.trace ℂ M g = LinearMap.trace ℂ N h := by
  have hc : h = e.conj g := by
    ext y
    rw [LinearEquiv.conj_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [he, LinearEquiv.apply_symm_apply]
  rw [hc, LinearMap.trace_conj']

theorem matrix_linear_eq_of_submodule_lem_76 {X : Type*} [AddCommGroup X] [Module ℂ X] (f : X →ₗ[ℂ] X)
    (U : Submodule ℂ X) (hU : ∀ x ∈ U, f x ∈ U) :
    IsSubmoduleMemPred12 U f = LinearMap.trace ℂ U (f.restrict hU) := by
  unfold IsSubmoduleMemPred12
  rw [dif_pos hU]

end MatrixLinearNs1648

open MatrixLinearNs1648 in
theorem matrix_linear_eq_of_submodule_lem_126 {X : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (f : X →ₗ[ℂ] X) (U V : Submodule ℂ X) (hU : ∀ x ∈ U, f x ∈ U) (hV : ∀ x ∈ V, f x ∈ V) :
    IsSubmoduleMemPred12 (U ⊔ V) f + IsSubmoduleMemPred12 (U ⊓ V) f = IsSubmoduleMemPred12 U f + IsSubmoduleMemPred12 V f := by
  rw [sup_comm U V, inf_comm U V]
  have hW : ∀ x ∈ V ⊔ U, f x ∈ V ⊔ U := by
    intro x hx
    obtain ⟨v, core_arithmetic_eq_lem_15176, u, hu, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup (hV v core_arithmetic_eq_lem_15176) (hU u hu)
  have hI : ∀ x ∈ V ⊓ U, f x ∈ V ⊓ U := fun x hx =>
    Submodule.mem_inf.2 ⟨hV x (Submodule.mem_inf.1 hx).1, hU x (Submodule.mem_inf.1 hx).2⟩
  have hU₁ : ∀ x ∈ Submodule.comap (V ⊔ U).subtype U,
      f.restrict hW x ∈ Submodule.comap (V ⊔ U).subtype U := fun x hx => hU x.1 hx
  have matrix_eq_zero_lem_168 : ∀ x ∈ Submodule.comap V.subtype V ⊓ Submodule.comap V.subtype U,
      f.restrict hV x ∈ Submodule.comap V.subtype V ⊓ Submodule.comap V.subtype U :=
    fun x hx => Submodule.mem_inf.2
      ⟨hV x.1 (Submodule.mem_inf.1 hx).1, hU x.1 (Submodule.mem_inf.1 hx).2⟩
  have witt_subspace_eq_lem_336 := matrix_linear_eq_of_submodule_lem_50 (f.restrict hW) _ hU₁
  have core_arithmetic_exists_lem_182 := matrix_linear_eq_of_submodule_lem_50 (f.restrict hV) _ matrix_eq_zero_lem_168
  have t1 := matrix_linear_eq_lem_5514 (Submodule.comapSubtypeEquivOfLe (le_sup_right : U ≤ V ⊔ U))
    ((f.restrict hW).restrict hU₁) (f.restrict hU) (fun x => Subtype.ext rfl)
  have t2 := matrix_linear_eq_lem_5514
    ((LinearEquiv.ofEq (Submodule.comap V.subtype V ⊓ Submodule.comap V.subtype U)
      (Submodule.comap V.subtype (V ⊓ U)) (Submodule.comap_inf V U V.subtype).symm).trans
      (Submodule.comapSubtypeEquivOfLe (inf_le_left : V ⊓ U ≤ V)))
    ((f.restrict hV).restrict matrix_eq_zero_lem_168) (f.restrict hI) (fun x => Subtype.ext rfl)
  have matrix_linear_le_lem_2088 := matrix_linear_eq_lem_5514 (LinearMap.quotientInfEquivSupQuotient V U)
    ((Submodule.comap V.subtype V ⊓ Submodule.comap V.subtype U).mapQ _ (f.restrict hV) matrix_eq_zero_lem_168)
    ((Submodule.comap (V ⊔ U).subtype U).mapQ _ (f.restrict hW) hU₁) (by
      intro q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rfl)
  rw [matrix_linear_eq_of_submodule_lem_76 f _ hW, matrix_linear_eq_of_submodule_lem_76 f _ hI, matrix_linear_eq_of_submodule_lem_76 f _ hU, matrix_linear_eq_of_submodule_lem_76 f _ hV]
  linear_combination witt_subspace_eq_lem_336 - core_arithmetic_exists_lem_182 + t1 - t2 - matrix_linear_le_lem_2088

end ArtinDedekindLSeries.MatrixLinearNs1798

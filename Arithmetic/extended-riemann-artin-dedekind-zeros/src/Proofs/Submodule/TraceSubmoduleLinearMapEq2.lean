module

public import Proofs.IntermediateField.IntermediateFieldTraceSubmodule3
public import Proofs.Matrix.MatrixTraceSubmodule11
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace aux_sym_10207.AuxNs4469

namespace TraceSubmoduleNs

theorem trace_linear_map_eq_lem_6 {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
    (e : M ≃ₗ[ℂ] N) (g : M →ₗ[ℂ] M) (h : N →ₗ[ℂ] N) (he : ∀ x, e (g x) = h (e x)) :
    LinearMap.trace ℂ M g = LinearMap.trace ℂ N h := by
  have hc : h = e.conj g := by
    ext y
    rw [LinearEquiv.conj_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [he, LinearEquiv.apply_symm_apply]
  rw [hc, LinearMap.trace_conj']

theorem trace_linear_map_eq_of_submodule_lem_3 {X : Type*} [AddCommGroup X] [Module ℂ X] (f : X →ₗ[ℂ] X)
    (U : Submodule ℂ X) (hU : ∀ x ∈ U, f x ∈ U) :
    traceSubmoduleLinearMapDef_4 U f = LinearMap.trace ℂ U (f.restrict hU) := by
  unfold traceSubmoduleLinearMapDef_4
  rw [dif_pos hU]

end TraceSubmoduleNs

open TraceSubmoduleNs in
theorem eq_of_submodule_linear_map_lem_5 {X : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (f : X →ₗ[ℂ] X) (U V : Submodule ℂ X) (hU : ∀ x ∈ U, f x ∈ U) (hV : ∀ x ∈ V, f x ∈ V) :
    traceSubmoduleLinearMapDef_4 (U ⊔ V) f + traceSubmoduleLinearMapDef_4 (U ⊓ V) f = traceSubmoduleLinearMapDef_4 U f + traceSubmoduleLinearMapDef_4 V f := by
  rw [sup_comm U V, inf_comm U V]
  have hW : ∀ x ∈ V ⊔ U, f x ∈ V ⊔ U := by
    intro x hx
    obtain ⟨v, aux_sym_6589, u, hu, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup (hV v aux_sym_6589) (hU u hu)
  have hI : ∀ x ∈ V ⊓ U, f x ∈ V ⊓ U := fun x hx =>
    Submodule.mem_inf.2 ⟨hV x (Submodule.mem_inf.1 hx).1, hU x (Submodule.mem_inf.1 hx).2⟩
  have hU₁ : ∀ x ∈ Submodule.comap (V ⊔ U).subtype U,
      f.restrict hW x ∈ Submodule.comap (V ⊔ U).subtype U := fun x hx => hU x.1 hx
  have aux_sym_5952 : ∀ x ∈ Submodule.comap V.subtype V ⊓ Submodule.comap V.subtype U,
      f.restrict hV x ∈ Submodule.comap V.subtype V ⊓ Submodule.comap V.subtype U :=
    fun x hx => Submodule.mem_inf.2
      ⟨hV x.1 (Submodule.mem_inf.1 hx).1, hU x.1 (Submodule.mem_inf.1 hx).2⟩
  have aux_sym_1323 := trace_linear_map_of_submodule_lem (f.restrict hW) _ hU₁
  have aux_sym_1492 := trace_linear_map_of_submodule_lem (f.restrict hV) _ aux_sym_5952
  have t1 := trace_linear_map_eq_lem_6 (Submodule.comapSubtypeEquivOfLe (le_sup_right : U ≤ V ⊔ U))
    ((f.restrict hW).restrict hU₁) (f.restrict hU) (fun x => Subtype.ext rfl)
  have t2 := trace_linear_map_eq_lem_6
    ((LinearEquiv.ofEq (Submodule.comap V.subtype V ⊓ Submodule.comap V.subtype U)
      (Submodule.comap V.subtype (V ⊓ U)) (Submodule.comap_inf V U V.subtype).symm).trans
      (Submodule.comapSubtypeEquivOfLe (inf_le_left : V ⊓ U ≤ V)))
    ((f.restrict hV).restrict aux_sym_5952) (f.restrict hI) (fun x => Subtype.ext rfl)
  have aux_sym_9222 := trace_linear_map_eq_lem_6 (LinearMap.quotientInfEquivSupQuotient V U)
    ((Submodule.comap V.subtype V ⊓ Submodule.comap V.subtype U).mapQ _ (f.restrict hV) aux_sym_5952)
    ((Submodule.comap (V ⊔ U).subtype U).mapQ _ (f.restrict hW) hU₁) (by
      intro q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rfl)
  rw [trace_linear_map_eq_of_submodule_lem_3 f _ hW, trace_linear_map_eq_of_submodule_lem_3 f _ hI, trace_linear_map_eq_of_submodule_lem_3 f _ hU, trace_linear_map_eq_of_submodule_lem_3 f _ hV]
  linear_combination aux_sym_1323 - aux_sym_1492 + t1 - t2 - aux_sym_9222

end aux_sym_10207.AuxNs4469

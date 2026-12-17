module

public import Proofs.Submodule.SubmoduleSubgroupPrime
public import Proofs.Submodule.TraceSubmoduleLinearMapNe
public import Proofs.Polynomial.PolySubmoduleSubgroup

@[expose] public section

namespace aux_sym_10207

open scoped Classical

open Module

theorem subgroup_complex_ne_lem {H : Type} [Group H] [Fintype H] {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W) (hirr : submoduleComplexDef_12 τ) (h_step_20500 : Function.Injective τ)
    (A : Subgroup H) (hA : A.Normal) (h_step_30459 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hnc : ¬ A ≤ Subgroup.center H) :
    ∃ (S : Subgroup H) (W' : Type) (_ : AddCommGroup W') (_ : Module ℂ W')
      (_ : FiniteDimensional ℂ W') (τ' : Representation ℂ S W'),
      S ≠ ⊤ ∧ ∀ h : H, τ.character h = subgroup_complex_aux S τ'.character h := by
  haveI := hirr.1
  have hind : iSupIndep (PolySubmoduleNs4.aux_sym_7358 τ A) := PolySubmoduleNs4.aux_lem_21682 τ h_step_30459
  have htop : ⨆ χ, PolySubmoduleNs4.aux_sym_7358 τ A χ = ⊤ := PolySubmoduleNs4.i_sup_eq_lem_77 τ h_step_30459
  letI : Fintype {χ : A → ℂ // PolySubmoduleNs4.aux_sym_7358 τ A χ ≠ ⊥} :=
    hind.fintypeNeBotOfFiniteDimensional
  letI : MulAction H {χ : A → ℂ // PolySubmoduleNs4.aux_sym_7358 τ A χ ≠ ⊥} := PolySubmoduleNs4.auxDef_183 τ hA
  set V : {χ : A → ℂ // PolySubmoduleNs4.aux_sym_7358 τ A χ ≠ ⊥} → Submodule ℂ W :=
    fun i => PolySubmoduleNs4.aux_sym_7358 τ A i.1
  have h_step_33203 : iSupIndep V := hind.comp Subtype.val_injective
  have h_step_14716 : ⨆ i, V i = ⊤ := by
    rw [← htop]
    exact iSup_ne_bot_subtype (PolySubmoduleNs4.aux_sym_7358 τ A)
  have h_step_50201 : ∀ (g : H) (i : {χ : A → ℂ // PolySubmoduleNs4.aux_sym_7358 τ A χ ≠ ⊥}),
      ∀ v ∈ V i, τ g v ∈ V (g • i) :=
    fun g i v aux_sym_6589 => PolySubmoduleNs4.mem_of_complex_lem_4 τ hA g i.1 v aux_sym_6589
  obtain ⟨i₀⟩ : Nonempty {χ : A → ℂ // PolySubmoduleNs4.aux_sym_7358 τ A χ ≠ ⊥} := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hb : ⨆ i, V i = ⊥ := iSup_of_empty _
    exact bot_ne_top (hb.symm.trans h_step_14716)
  have aux_sym_6778 : ∀ i, ∃ x : H, x • i₀ = i :=
    TraceSubmoduleNs4.aux_eq_lem_4999 V h_step_33203 τ h_step_50201 i₀ hirr (fun i => i.2)
  refine ⟨MulAction.stabilizer H i₀, V i₀, inferInstance, inferInstance, inferInstance,
    TraceSubmoduleNs4.linearMapComplexDef_25 V τ h_step_50201 i₀, ?_,
    TraceSubmoduleNs4.aux_eq_lem_13562 V h_step_33203 h_step_14716 τ h_step_50201 i₀ aux_sym_6778⟩
  intro hS
  apply hnc
  have aux_sym_3246 : ∀ i, i = i₀ := fun i => by
    obtain ⟨x, rfl⟩ := aux_sym_6778 i
    have hx : x ∈ MulAction.stabilizer H i₀ := by
      rw [hS]
      exact Subgroup.mem_top x
    exact MulAction.mem_stabilizer_iff.mp hx
  have hV : ∀ v : W, v ∈ V i₀ := fun v => by
    have aux_sym_6589 : v ∈ ⨆ i, V i := h_step_14716 ▸ Submodule.mem_top
    rwa [show (⨆ i, V i) = V i₀ from
      le_antisymm (iSup_le fun i => by rw [aux_sym_3246 i]) (le_iSup V i₀)] at aux_sym_6589
  intro a ha
  rw [Subgroup.mem_center_iff]
  intro g
  apply h_step_20500
  refine LinearMap.ext fun v => ?_
  have h1 : ∀ w : W, τ a w = i₀.1 ⟨a, ha⟩ • w := fun w =>
    (PolySubmoduleNs4.iff_of_complex_lem_103 τ A).mp (hV w) ⟨a, ha⟩
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h1, h1, map_smul]

end aux_sym_10207

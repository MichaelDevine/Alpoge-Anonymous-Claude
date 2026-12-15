module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs3894
public import Proofs.ArtinGalois.ArtinGaloisActionNs2ActionArtinGaloisNe
public import Proofs.ArtinGalois.ArtinGaloisNs3032ArtinGaloisNe

@[expose] public section

namespace ArtinDedekindLSeries

open scoped Classical

open Module

theorem artin_galois_eq_of_rep_inj_lem {H : Type} [Group H] [Fintype H] {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W) (hirr : IsRepPropPred2 τ) (h_step_hyp_23158 : Function.Injective τ)
    (A : Subgroup H) (hA : A.Normal) (h_step_hyp_34548 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hnc : ¬ A ≤ Subgroup.center H) :
    ∃ (S : Subgroup H) (W' : Type) (_ : AddCommGroup W') (_ : Module ℂ W')
      (_ : FiniteDimensional ℂ W') (τ' : Representation ℂ S W'),
      S ≠ ⊤ ∧ ∀ h : H, τ.character h = combinatorics_graph_prop_lem_596 S τ'.character h := by
  haveI := hirr.1
  have hind : iSupIndep (ArtinGaloisNs3032.norm_le_of_matrix_abs_lem_2 τ A) := ArtinGaloisNs3032.artin_galois_mem_lem_894 τ h_step_hyp_34548
  have htop : ⨆ χ, ArtinGaloisNs3032.norm_le_of_matrix_abs_lem_2 τ A χ = ⊤ := ArtinGaloisNs3032.artin_galois_eq_lem_10600 τ h_step_hyp_34548
  letI : Fintype {χ : A → ℂ // ArtinGaloisNs3032.norm_le_of_matrix_abs_lem_2 τ A χ ≠ ⊥} :=
    hind.fintypeNeBotOfFiniteDimensional
  letI : MulAction H {χ : A → ℂ // ArtinGaloisNs3032.norm_le_of_matrix_abs_lem_2 τ A χ ≠ ⊥} := ArtinGaloisNs3032.convexMeasureDef_44 τ hA
  set V : {χ : A → ℂ // ArtinGaloisNs3032.norm_le_of_matrix_abs_lem_2 τ A χ ≠ ⊥} → Submodule ℂ W :=
    fun i => ArtinGaloisNs3032.norm_le_of_matrix_abs_lem_2 τ A i.1
  have h_step_hyp_37606 : iSupIndep V := hind.comp Subtype.val_injective
  have h_step_hyp_16704 : ⨆ i, V i = ⊤ := by
    rw [← htop]
    exact iSup_ne_bot_subtype (ArtinGaloisNs3032.norm_le_of_matrix_abs_lem_2 τ A)
  have h_eq_hyp_8790 : ∀ (g : H) (i : {χ : A → ℂ // ArtinGaloisNs3032.norm_le_of_matrix_abs_lem_2 τ A χ ≠ ⊥}),
      ∀ v ∈ V i, τ g v ∈ V (g • i) :=
    fun g i v core_arithmetic_eq_lem_15176 => ArtinGaloisNs3032.artin_galois_mem_lem_58 τ hA g i.1 v core_arithmetic_eq_lem_15176
  obtain ⟨i₀⟩ : Nonempty {χ : A → ℂ // ArtinGaloisNs3032.norm_le_of_matrix_abs_lem_2 τ A χ ≠ ⊥} := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hb : ⨆ i, V i = ⊥ := iSup_of_empty _
    exact bot_ne_top (hb.symm.trans h_step_hyp_16704)
  have matrix_linear_mem_lem_1702 : ∀ i, ∃ x : H, x • i₀ = i :=
    ArtinGaloisActionNs2.artin_galois_eq_lem_3056 V h_step_hyp_37606 τ h_eq_hyp_8790 i₀ hirr (fun i => i.2)
  refine ⟨MulAction.stabilizer H i₀, V i₀, inferInstance, inferInstance, inferInstance,
    ArtinGaloisActionNs2.repDef_6 V τ h_eq_hyp_8790 i₀, ?_,
    ArtinGaloisActionNs2.artin_galois_eq_lem_8644 V h_step_hyp_37606 h_step_hyp_16704 τ h_eq_hyp_8790 i₀ matrix_linear_mem_lem_1702⟩
  intro hS
  apply hnc
  have core_arithmetic_eq_lem_7230 : ∀ i, i = i₀ := fun i => by
    obtain ⟨x, rfl⟩ := matrix_linear_mem_lem_1702 i
    have hx : x ∈ MulAction.stabilizer H i₀ := by
      rw [hS]
      exact Subgroup.mem_top x
    exact MulAction.mem_stabilizer_iff.mp hx
  have hV : ∀ v : W, v ∈ V i₀ := fun v => by
    have core_arithmetic_eq_lem_15176 : v ∈ ⨆ i, V i := h_step_hyp_16704 ▸ Submodule.mem_top
    rwa [show (⨆ i, V i) = V i₀ from
      le_antisymm (iSup_le fun i => by rw [core_arithmetic_eq_lem_7230 i]) (le_iSup V i₀)] at core_arithmetic_eq_lem_15176
  intro a ha
  rw [Subgroup.mem_center_iff]
  intro g
  apply h_step_hyp_23158
  refine LinearMap.ext fun v => ?_
  have h1 : ∀ w : W, τ a w = i₀.1 ⟨a, ha⟩ • w := fun w =>
    (ArtinGaloisNs3032.submodule_eq_lem_370 τ A).mp (hV w) ⟨a, ha⟩
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h1, h1, map_smul]

end ArtinDedekindLSeries

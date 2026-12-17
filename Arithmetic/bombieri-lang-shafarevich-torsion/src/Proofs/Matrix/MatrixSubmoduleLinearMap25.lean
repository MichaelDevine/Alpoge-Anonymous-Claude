import Mathlib
import Proofs.Convex.ConvexMvpolyPoly4
import Proofs.Matrix.MatrixDetComplex13
import Proofs.Matrix.MatrixTraceSubmoduleEq4
import Proofs.General.AuxLemmas228
import Proofs.Matrix.MatrixTraceFinrank3
import Proofs.Matrix.MatrixFinrankSubmoduleMem2
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def auxDef_12789 (t : AuxNs196 g ℚ) : Set (aux_sym_3628 g) :=
  {τ | τ ∈ aux_sym_5808 g ∧ ∀ A : AuxNs196 g ℚ, aux_sym_2941 A → A * t = t * A → aux_sym_822 τ * toR A = toR A * aux_sym_822 τ}

private lemma aux_lem_30106 (t : AuxNs196 g ℚ) (ht : aux_sym_2941 t) : ∃ 𝔠 : Lie g, ∀ τ ∈ auxDef_12789 t,
    aux_sym_5787 𝔠 τ ∧ aux_sym_822 τ ∈ aux_sym_4713 𝔠 ∧ aux_sym_4713 𝔠 ⊓ aux_sym_19 τ = ⊥ := by
  obtain ⟨hinf, ⟨𝔰, h_step_44877, h_step_54093⟩, -, hz, -⟩ := aux_lem_29848 g
  obtain ⟨h_step_33228, h_step_38365, h_step_34501⟩ := hz {t}
  obtain ⟨h_step_8767, -, h_step_24020⟩ := hz {B | aux_sym_2941 B ∧ B * t = t * B}
  refine ⟨sInf {h_step_33228, h_step_8767, 𝔰}, fun τ hτ => ?_⟩
  have hmem : ∀ A, A ∈ sInf ({h_step_33228, h_step_8767, 𝔰} : Set (Lie g)) → aux_sym_2941 A ∧ A * t = t * A := by
    intro A hA
    rw [← SetLike.mem_coe, LieSubalgebra.coe_sInf] at hA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.iInter_iInter_eq_or_left,
      Set.iInter_iInter_eq_left, Set.mem_inter_iff, SetLike.mem_coe] at hA
    exact ⟨(h_step_44877 A).1 hA.2.2, (h_step_38365 A).1 hA.1 t rfl⟩
  have hcomm : ∀ Y ∈ aux_sym_4713 (sInf ({h_step_33228, h_step_8767, 𝔰} : Set (Lie g))), aux_sym_822 τ * Y = Y * aux_sym_822 τ := by
    intro Y hY
    have hle : aux_sym_4713 (sInf ({h_step_33228, h_step_8767, 𝔰} : Set (Lie g))) ≤
        LinearMap.ker (LinearMap.mulLeft ℝ (aux_sym_822 τ) - LinearMap.mulRight ℝ (aux_sym_822 τ)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨A, hA, rfl⟩
      obtain ⟨hAs, h_step_31185⟩ := hmem A hA
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, sub_eq_zero]
      exact hτ.2 A hAs h_step_31185
    have := hle hY
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, sub_eq_zero] using this
  have aux_sym_5952 := ((aux_lem_18853 g).1 τ hτ.1)
  refine ⟨⟨hτ.1, fun A hA => (hmem A hA).1, fun A hA => ?_⟩, ?_, ?_⟩
  · have h := hcomm (toR A) (Submodule.subset_span ⟨A, hA, rfl⟩)
    rw [h, sub_self]
    exact Submodule.zero_mem _
  · rw [hinf, Submodule.mem_iInf]
    intro 𝔥
    rw [Submodule.mem_iInf]
    intro h_step_39911
    rcases h_step_39911 with h | h | h
    · rw [h, h_step_34501]
      intro B hB
      rw [Set.mem_singleton_iff.mp hB]
      exact hτ.2 t ht rfl
    · rw [h, h_step_24020]
      exact fun B hB => hτ.2 B hB.1 hB.2
    · rw [Set.mem_singleton_iff.mp h, h_step_54093]
      exact aux_sym_5952.2.1
  · refine eq_bot_iff.mpr fun Y hY => ?_
    obtain ⟨h_step_43800, h_step_46113⟩ := Submodule.mem_inf.mp hY
    have hsum : aux_sym_822 τ * Y + Y * aux_sym_822 τ = 0 := by
      simpa only [aux_sym_19, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply] using h_step_46113
    rw [← hcomm Y h_step_43800, ← two_smul ℝ] at hsum
    have h0 : aux_sym_822 τ * Y = 0 := (smul_eq_zero.mp hsum).resolve_left two_ne_zero
    have : Y = 0 := calc
      Y = -(aux_sym_822 τ * aux_sym_822 τ) * Y := by rw [aux_sym_5952.1, neg_neg, Matrix.one_mul]
      _ = -(aux_sym_822 τ * (aux_sym_822 τ * Y)) := by rw [neg_mul, Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, neg_zero]
    rw [this]
    exact Submodule.zero_mem _

theorem aux_lem_7973 : auxDef_6878 := by
  intro g
  refine ⟨?_, ?_⟩
  · have hsub : {τ : aux_sym_3628 g | aux_sym_3590 τ} ⊆ ⋃ t : AuxNs196 g ℚ, {τ | aux_sym_2941 t ∧ τ ∈ auxDef_12789 t} := by
      rintro τ ⟨hs, t, ht, hτ⟩
      exact Set.mem_iUnion.mpr ⟨t, ht, hs, hτ⟩
    have : Countable (AuxNs196 g ℚ) :=
      inferInstanceAs (Countable (Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℚ))
    refine Set.Countable.mono hsub (Set.countable_iUnion fun t => Set.Subsingleton.countable ?_)
    rintro τ ⟨ht, hτ⟩ τ' ⟨-, hτ'⟩
    obtain ⟨𝔠, h_step_815⟩ := aux_lem_30106 t ht
    obtain ⟨h_step_28412, hcx, hbot⟩ := h_step_815 τ hτ
    obtain ⟨h_step_15835, h_step_6991, -⟩ := (aux_lem_25793 g τ).2.2.2 hτ.1
    obtain ⟨-, -, -, h4, -⟩ := aux_lem_17283 g 𝔠 τ h_step_28412
    have h_step_18504 : aux_sym_179 𝔠 τ ⊆ aux_sym_179 ⊥ τ := (h4 ⊥ h_step_15835).1.mpr (by rw [hbot]; exact bot_le)
    have hmem : τ' ∈ aux_sym_179 𝔠 τ := ⟨hτ'.1, Submodule.sub_mem _ (h_step_815 τ' hτ').2.1 hcx⟩
    have := h_step_18504 hmem
    rw [h_step_6991, Set.mem_singleton_iff] at this
    exact this.symm
  · rintro τ ⟨hs, t, ht, hτ⟩
    obtain ⟨𝔠, h_step_815⟩ := aux_lem_30106 t ht
    obtain ⟨-, hcx, hbot⟩ := h_step_815 τ ⟨hs, hτ⟩
    have hmt : aux_decl_364 τ ≤ 𝔠 := ((aux_lem_29848 g).2.2.2.2 τ hs).2 𝔠 hcx
    have hrs : aux_sym_4713 (aux_decl_364 τ) ≤ aux_sym_4713 𝔠 :=
      Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr hmt))
    have heq : aux_sym_4713 (aux_decl_364 τ) ⊓ aux_sym_19 τ = ⊥ := eq_bot_iff.mpr (hbot ▸ inf_le_inf_right _ hrs)
    unfold sd aux_sym_5355
    rw [Submodule.finrank_eq_zero.mpr heq, Nat.zero_div]

end aux_sym_9078

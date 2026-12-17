module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace86

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open Polynomial IntermediateField

namespace AuxNs691

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem aux_lem_14851 (h_step_25907 : AuxNs699 k K) {s₁ s₂ : K}
    (hli : LinearIndependent k ![s₁, s₂]) : Transcendental k (s₂ / s₁) := by
  intro halg
  obtain ⟨c, hc⟩ := h_step_25907.2 _ halg
  have hs₁ : s₁ ≠ 0 := hli.ne_zero 0
  have h := (LinearIndependent.pair_iff.mp hli) c (-1) (by
    rw [Algebra.smul_def, hc, div_mul_cancel₀ _ hs₁, neg_one_smul, add_neg_cancel])
  exact one_ne_zero (neg_eq_zero.mp h.2)

theorem aux_lem_4793 (hsmooth : auxDef_5886) (h_step_26873 : kaehlerSubmoduleLinIndepDef_2) (h_step_25907 : AuxNs699 k K)
    (hg : 2 ≤ aux_sym_2928 k K) : ∃ t s : K, Transcendental k t ∧ s ≠ 0 ∧ AuxNs19 k t s ∧ AuxNs19 k t (t * s) := by
  obtain ⟨t₀, ht₀, -⟩ := h_step_25907.1
  obtain ⟨𝓑, h_step_7644, h_step_37615⟩ := hsmooth k K h_step_25907 t₀ ht₀
  obtain ⟨hli, -, -, hcard, h_step_44260⟩ := h_step_26873 k K 𝓑
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by rw [← hcard h_step_37615]; omega)
  have h_step_16059 : LinearIndependent k ![𝓑.s a, 𝓑.s b] := by
    have := hli.comp ![a, b] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
    convert this using 1
    ext i; fin_cases i <;> rfl
  have hs₁ : 𝓑.s a ≠ 0 := h_step_16059.ne_zero 0
  set t := 𝓑.s b / 𝓑.s a with ht
  have aux_sym_6778 : Transcendental k t := aux_lem_14851 h_step_25907 h_step_16059
  obtain ⟨𝓒, h_step_46022, h_step_3843⟩ := hsmooth k K h_step_25907 t aux_sym_6778
  obtain ⟨-, -, -, -, hbij⟩ := h_step_26873 k K 𝓒
  obtain ⟨s, hs⟩ := hbij.2 (𝓑.s a • KaehlerDifferential.D k K t₀)
  simp only [h_step_46022] at hs
  refine ⟨t, s, aux_sym_6778, ?_, ?_, ?_⟩
  · rintro rfl
    refine hs₁ (h_step_44260.1 ?_)
    simp only [h_step_7644, ← hs, zero_smul]
  · unfold AuxNs19; rw [hs, ← h_step_7644]; exact h_step_37615 a
  · unfold AuxNs19
    rw [mul_smul, hs, smul_smul, ht, div_mul_cancel₀ _ hs₁, ← h_step_7644]
    exact h_step_37615 b

end AuxNs691

open AuxNs691 in
theorem aux_sym_2647 : AuxNs691 := by
  intro hsmooth h_step_26873 n h_step_38297 k K _ _ _ _ h_step_25907 hg
  obtain ⟨t, s, aux_sym_6778, hs, hreg, h_step_30317⟩ := aux_lem_4793 hsmooth h_step_26873 h_step_25907 hg
  obtain ⟨𝓑, h_step_7644, h_step_37615⟩ := hsmooth k K h_step_25907 t aux_sym_6778
  obtain ⟨hli, -, -, hcard, -⟩ := h_step_26873 k K 𝓑
  let e : Fin (aux_sym_2928 k K) ≃ 𝓑.AuxNs73 := (Fintype.equivFinOfCardEq (hcard h_step_37615).symm).symm
  obtain ⟨_, G, -, h_step_6774, aux_sym_8921, -⟩ := h_step_38297 k K h_step_25907 t s aux_sym_6778 hs hreg h_step_30317 (𝓑.s ∘ e)
    (hli.comp e e.injective) (fun a => h_step_7644 ▸ h_step_37615 (e a))
  exact ⟨G, t, _, h_step_6774, aux_sym_8921⟩

end AuxNs3019.AuxNs6255

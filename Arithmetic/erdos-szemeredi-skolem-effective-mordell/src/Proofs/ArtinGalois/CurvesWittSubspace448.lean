module
public import Proofs.WittSubspace.CurvesDefsBase

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Polynomial IntermediateField

namespace ArtinGaloisNs198

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem witt_subspace_prop_lem_448 (h_mem_hyp_2010 : MatrixLinearNs232 k K) {s₁ s₂ : K}
    (hli : LinearIndependent k ![s₁, s₂]) : Transcendental k (s₂ / s₁) := by
  intro halg
  obtain ⟨c, hc⟩ := h_mem_hyp_2010.2 _ halg
  have hs₁ : s₁ ≠ 0 := hli.ne_zero 0
  have h := (LinearIndependent.pair_iff.mp hli) c (-1) (by
    rw [Algebra.smul_def, hc, div_mul_cancel₀ _ hs₁, neg_one_smul, add_neg_cancel])
  exact one_ne_zero (neg_eq_zero.mp h.2)

theorem mvpoly_poly_exists_lem_32 (hsmooth : MatrixLinearStruct164) (h_mem_hyp_2074 : LinIndepSubmoduleBijStruct) (h_mem_hyp_2010 : MatrixLinearNs232 k K)
    (hg : 2 ≤ genus k K) : ∃ t s : K, Transcendental k t ∧ s ≠ 0 ∧ LinearRecurrenceNs k t s ∧ LinearRecurrenceNs k t (t * s) := by
  obtain ⟨t₀, ht₀, -⟩ := h_mem_hyp_2010.1
  obtain ⟨𝓑, h_step_hyp_8702, h_finite_hyp_156⟩ := hsmooth k K h_mem_hyp_2010 t₀ ht₀
  obtain ⟨hli, -, -, hcard, h_bij_hyp_14⟩ := h_mem_hyp_2074 k K 𝓑
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by rw [← hcard h_finite_hyp_156]; omega)
  have h_step_hyp_18170 : LinearIndependent k ![𝓑.s a, 𝓑.s b] := by
    have := hli.comp ![a, b] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
    convert this using 1
    ext i; fin_cases i <;> rfl
  have hs₁ : 𝓑.s a ≠ 0 := h_step_hyp_18170.ne_zero 0
  set t := 𝓑.s b / 𝓑.s a with ht
  have matrix_linear_mem_lem_1702 : Transcendental k t := witt_subspace_prop_lem_448 h_mem_hyp_2010 h_step_hyp_18170
  obtain ⟨𝓒, h_step_hyp_51970, h_step_hyp_4384⟩ := hsmooth k K h_mem_hyp_2010 t matrix_linear_mem_lem_1702
  obtain ⟨-, -, -, -, hbij⟩ := h_mem_hyp_2074 k K 𝓒
  obtain ⟨s, hs⟩ := hbij.2 (𝓑.s a • KaehlerDifferential.D k K t₀)
  simp only [h_step_hyp_51970] at hs
  refine ⟨t, s, matrix_linear_mem_lem_1702, ?_, ?_, ?_⟩
  · rintro rfl
    refine hs₁ (h_bij_hyp_14.1 ?_)
    simp only [h_step_hyp_8702, ← hs, zero_smul]
  · unfold LinearRecurrenceNs; rw [hs, ← h_step_hyp_8702]; exact h_finite_hyp_156 a
  · unfold LinearRecurrenceNs
    rw [mul_smul, hs, smul_smul, ht, div_mul_cancel₀ _ hs₁, ← h_step_hyp_8702]
    exact h_finite_hyp_156 b

end ArtinGaloisNs198

open ArtinGaloisNs198 in
theorem artin_galois_eq_lem_2308 : ArtinGaloisNs198 := by
  intro hsmooth h_mem_hyp_2074 n h_step_hyp_43362 k K _ _ _ _ h_mem_hyp_2010 hg
  obtain ⟨t, s, matrix_linear_mem_lem_1702, hs, hreg, h_step_hyp_34394⟩ := mvpoly_poly_exists_lem_32 hsmooth h_mem_hyp_2074 h_mem_hyp_2010 hg
  obtain ⟨𝓑, h_step_hyp_8702, h_finite_hyp_156⟩ := hsmooth k K h_mem_hyp_2010 t matrix_linear_mem_lem_1702
  obtain ⟨hli, -, -, hcard, -⟩ := h_mem_hyp_2074 k K 𝓑
  let e : Fin (genus k K) ≃ 𝓑.WittSubspaceNs16 := (Fintype.equivFinOfCardEq (hcard h_finite_hyp_156).symm).symm
  obtain ⟨_, G, -, h_step_hyp_7706, IsPolyCoeffNatDegLePred6, -⟩ := h_step_hyp_43362 k K h_mem_hyp_2010 t s matrix_linear_mem_lem_1702 hs hreg h_step_hyp_34394 (𝓑.s ∘ e)
    (hli.comp e e.injective) (fun a => h_step_hyp_8702 ▸ h_finite_hyp_156 (e a))
  exact ⟨G, t, _, h_step_hyp_7706, IsPolyCoeffNatDegLePred6⟩

end Corollaries.Curves

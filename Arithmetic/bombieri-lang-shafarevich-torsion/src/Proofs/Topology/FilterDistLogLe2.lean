module

public import Proofs.Matrix.MatrixTendstoEventually5
public import Proofs.Matrix.MatrixTendstoEventuallyLe8
import Proofs.Finset.LogFinsetCard15

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65
open AuxNs733
set_option linter.unusedSectionVars false

variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (c : aux_sym_340 A) (n : ℕ) {δ h R : ℝ}

theorem aux_le_lem_9057 (hδ : 0 ≤ δ) (hh : 0 ≤ h) : (prodDef_48 c n δ h).aux_sym_6549 ≤ δ + h + c.aux_sym_6549 := by
  have h0 := c.aux_le_lem_8747
  refine Real.iSup_le ?_ (by positivity)
  rintro ((_ | _) | p)
  · exact norm_zero.trans_le (by positivity)
  · exact (norm_eq_lem_110 hh).trans_le (by linarith)
  · refine (norm_sub_le (c.d p.2) !₂[0, δ]).trans ?_
    linarith [c.norm_le_lem_305 p.2, norm_eq_lem_110 hδ]

theorem aux_ne_zero_lem_782 (hc : ∃ ω, c.T ω ≠ 0) {u : aux_sym_340 A} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (aux_sym_352 s (prodDef_48 c n δ h) u).T ≠ 0 := aux_ne_zero_lem_642 n 0 0 hc hu

private theorem log_le_lem_564 (hR : c.aux_sym_6549 ≤ R) : Real.pi * R * Real.log (n + 1) ≤ 7 * R * Real.log (n + 1) :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) (c.aux_le_lem_8747.trans hR))
    (Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg))

theorem log_card_le_lem_15 (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (prodDef_48 c n δ h).aux_sym_5421 F ≤ h * Real.log (n + 1) + h * Real.log (Fintype.card A) +
      n * ((aux_sym_352 (δ + h) (aux_sym_340.aux_decl_189 A) c).aux_sym_9299 F + (δ + h) * Real.log (Fintype.card A)) := by
  have _ := hδ
  have hu : ∃ ω, ((aux_sym_340.aux_decl_189 A).shift !₂[0, δ]).T ω ≠ 0 := aux_ne_zero_lem_1013
  have hd : dist (!₂[0, δ + h] : AuxNs119) !₂[0, δ] = h := by
    rw [dist_eq_norm, ← aux_eq_lem_11886, add_sub_cancel_left, norm_eq_lem_110 hh]
  have h_step_34750 : aux_decl_451 (δ + h) (aux_sym_340.aux_decl_189 A) ((aux_sym_340.aux_decl_189 A).shift !₂[0, δ]) =
      (aux_decl_451 h (aux_sym_340.aux_decl_189 A) (aux_sym_340.aux_decl_189 A)).shift !₂[0, δ] := by
    refine aux_lem_19846 (aux_decl_451 h (aux_sym_340.aux_decl_189 A) (aux_sym_340.aux_decl_189 A)) (funext ?_) rfl rfl
    rintro (v | v)
    · change (0 : AuxNs119) + !₂[0, δ + h] = 0 + !₂[0, h] + !₂[0, δ]
      rw [add_assoc, aux_eq_lem_11886, add_comm h]
    · rfl
  have h₀ := log_card_eq_lem_9 F 0 (prodDef_48 c n δ h) (aux_sym_340.aux_decl_189 A)
  have h₁ := dist_log_le_lem_41 F n (δ + h) !₂[0, δ + h] hc hu !₂[0, δ]
  have h₂ := aux_le_lem_1770 F n (δ + h) hc hu
  have aux_sym_8036 : (aux_decl_451 0 (prodDef_48 c n δ h) (aux_sym_340.aux_decl_189 A)).T ≠ 0 := aux_ne_zero_lem_642 n 0 0 hc aux_ne_zero_lem_1013
  rw [← aux_eq_lem_6430, aux_sym_10314.aux_eq_lem_397 F _ aux_sym_8036, hd] at h₁
  rw [h_step_34750, aux_sym_10314.aux_eq_lem_397 F _ (aux_ne_zero_lem_56 h aux_ne_zero_lem_1013), log_card_eq_lem_22 F hh] at h₂
  rw [log_card_eq_lem_9, aux_sym_340.aux_sym_5421]
  linarith

open Classical in
theorem log_card_le_lem_59 (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.aux_sym_6549 ≤ R) :
    (aux_sym_5631 (δ + h) (fun _ : Unit => aux_sym_340.aux_decl_151 fun _ : Fin (n + 1) => aux_sym_340.aux_decl_189 A)
        (fun i : Fin (n + 1) => aux_sym_340.aux_decl_151 fun p => if p = i then aux_sym_340.aux_decl_189 A else c) fun _ _ => 1).aux_sym_9299 F +
      (δ + h) * (n + 1) * Real.log (Fintype.card A) ≤
    (aux_sym_352 δ (prodDef_48 c n δ h) (aux_sym_340.aux_decl_189 A)).aux_sym_9299 F + δ * Real.log (Fintype.card A) +
      (δ + 7 * R) * Real.log (n + 1) := by
  have _ := hh
  have h₁ := log_card_le_lem_45 F n (δ + h) hc hR
  have h₂ := dist_log_le_lem_41 F n (δ + h) !₂[0, δ] hc aux_ne_zero_lem_1013 0
  rw [dist_zero_right, norm_eq_lem_110 hδ] at h₂
  rw [log_card_eq_lem_9, aux_eq_lem_8251]
  refine h₁.trans ?_
  linarith [log_le_lem_564 c n hR]

theorem log_card_le_lem_75 (hδ : 0 < δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.aux_sym_6549 ≤ R) :
    (aux_sym_352 δ (prodDef_48 c n δ h) (c.aux_sym_226 (h / (δ + h)))).aux_sym_9299 F + δ * Real.log (Fintype.card A) ≤
      h / (δ + h) * ((n + 1) * ((aux_sym_352 (δ + h) (aux_sym_340.aux_decl_189 A) c).aux_sym_9299 F + (δ + h) * Real.log (Fintype.card A)) +
        7 * R * Real.log (n + 1)) +
      δ / (δ + h) * (n * ((aux_sym_352 (δ + h) (aux_sym_340.aux_decl_189 A) c).aux_sym_9299 F + (δ + h) * Real.log (Fintype.card A)) +
        ((aux_sym_352 (δ + h) (aux_sym_340.aux_decl_189 A) (c.aux_sym_226 0)).aux_sym_9299 F + (δ + h) * Real.log (Fintype.card A))) := by
  have hl : 0 < δ + h := add_pos_of_pos_of_nonneg hδ hh
  have hs : 0 ≤ h / (δ + h) := div_nonneg hh hl.le
  have ht : 0 ≤ δ / (δ + h) := div_nonneg hδ.le hl.le
  have h₁ := aux_le_lem_9656 F n (δ + h) hc hs ht (by rw [← add_div, add_comm h, div_self hl.ne'])
  have hA := (log_le_lem_377 F n (δ + h) hc hR).trans (add_le_add_right (log_le_lem_564 c n hR) _)
  have hB := (aux_le_lem_1770 F n (δ + h) (u := c.aux_sym_226 0) hc hc).trans_eq (add_comm ..)
  rw [div_mul_cancel₀ _ hl.ne'] at h₁
  rw [log_card_eq_lem_9, log_card_eq_lem_9, log_card_eq_lem_9, aux_eq_lem_8251]
  exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left hA hs) (mul_le_mul_of_nonneg_left hB ht))

end aux_sym_4249.AuxNs65

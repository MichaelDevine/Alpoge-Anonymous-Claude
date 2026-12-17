module

public import Proofs.Matrix.MatrixTendstoEventually13
public import Proofs.Matrix.MatrixTendstoEventually19
import Proofs.Finset.LogFinsetCard40

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65
open AuxNs733
set_option linter.unusedSectionVars false

variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (c : aux_sym_340 A) (n : ℕ)
  {δ h R : ℝ}

theorem aux_le_lem_9057 (hδ : 0 ≤ δ) (hh : 0 ≤ h) : (prodDef_48 c n δ h).aux_sym_6549 ≤ δ + h + c.aux_sym_6549 := by
  have : 0 ≤ c.aux_sym_6549 := Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun v => ?_) (by linarith)
  rcases v with (_ | _) | ⟨p, v⟩
  iterate 2 (simp [prodDef_48, norm_eq_lem_110 hh]; linarith)
  · have : ‖c.d v‖ ≤ c.aux_sym_6549 := le_ciSup (f := fun v => ‖c.d v‖) (Finite.bddAbove_range _) v
    have := norm_sub_le (c.d v) !₂[0, δ]
    simp [prodDef_48, norm_eq_lem_110 hδ] at *; linarith

theorem aux_ne_zero_lem_782 (hc : ∃ ω, c.T ω ≠ 0) {u : aux_sym_340 A} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (aux_sym_352 s (prodDef_48 c n δ h) u).T ≠ 0 :=
  aux_ne_zero_lem_642 n 0 0 hc hu

private theorem log_le_lem_564 (hR : c.aux_sym_6549 ≤ R) :
    Real.pi * R * Real.log (n + 1) ≤ 7 * R * Real.log (n + 1) := by
  have := (Real.iSup_nonneg fun _ => norm_nonneg _).trans hR
  have := Real.log_nonneg (x := n + 1) (by simp)
  gcongr
  linarith [Real.pi_le_four]

theorem log_card_le_lem_15 (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (prodDef_48 c n δ h).aux_sym_5421 F ≤ h * Real.log (n + 1) + h * Real.log (Fintype.card A) +
      n * ((aux_sym_352 (δ + h) (aux_sym_340.aux_decl_189 A) c).aux_sym_9299 F + (δ + h) * Real.log (Fintype.card A)) := by
  have hu : ∃ ω, ((aux_sym_340.aux_decl_189 A).shift !₂[0, δ]).T ω ≠ 0 := aux_ne_zero_lem_1013
  have h1 := aux_sym_10314.aux_eq_lem_397 F (aux_decl_451 0 (prodDef_48 c n δ h) _) (aux_ne_zero_lem_642 n 0 0 hc aux_ne_zero_lem_1013) !₂[0, δ]
  have h2 := dist_log_le_lem_41 F n (δ + h) !₂[0, δ + h] hc hu !₂[0, δ]
  have h3 := aux_le_lem_1770 F n (δ + h) hc hu
  rw [aux_eq_lem_6430] at h1
  rw [dist_eq_norm, show (!₂[0, δ + h] : AuxNs119) - !₂[0, δ] = !₂[0, h] by
    ext i; fin_cases i <;> simp, norm_eq_lem_110 hh] at h2
  rw [show aux_decl_451 (δ + h) (aux_sym_340.aux_decl_189 A) ((aux_sym_340.aux_decl_189 A).shift !₂[0, δ]) =
      (aux_decl_451 h (aux_sym_340.aux_decl_189 A) (aux_sym_340.aux_decl_189 A)).shift !₂[0, δ] from aux_lem_19846 (aux_decl_451 h _ _) (by
        funext v; rcases v with v | v <;> ext i <;> fin_cases i <;>
          simp [aux_decl_451, aux_sym_307, aux_sym_340.aux_decl_189, aux_sym_340.shift, Sum.elim, add_comm]) rfl rfl,
    aux_sym_10314.aux_eq_lem_397 F _ (aux_ne_zero_lem_56 h aux_ne_zero_lem_1013), log_card_eq_lem_22 F hh, ← log_card_eq_lem_9] at h3
  unfold aux_sym_340.aux_sym_5421
  linarith [log_card_eq_lem_9 F 0 (prodDef_48 c n δ h) (aux_sym_340.aux_decl_189 A)]

open Classical in
theorem log_card_le_lem_59 (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.aux_sym_6549 ≤ R) :
    (aux_sym_5631 (δ + h) (fun _ : Unit => aux_sym_340.aux_decl_151 fun _ : Fin (n + 1) => aux_sym_340.aux_decl_189 A)
        (fun i : Fin (n + 1) => aux_sym_340.aux_decl_151 fun p => if p = i then aux_sym_340.aux_decl_189 A else c)
        fun _ _ => 1).aux_sym_9299 F +
      (δ + h) * (n + 1) * Real.log (Fintype.card A) ≤
    (aux_sym_352 δ (prodDef_48 c n δ h) (aux_sym_340.aux_decl_189 A)).aux_sym_9299 F + δ * Real.log (Fintype.card A) +
      (δ + 7 * R) * Real.log (n + 1) := by
  have h2 := dist_log_le_lem_41 F n (δ + h) !₂[0, δ] hc aux_ne_zero_lem_1013 0
  rw [dist_zero_right, norm_eq_lem_110 hδ] at h2
  rw [log_card_eq_lem_9, aux_eq_lem_8251]
  linarith [log_card_le_lem_45 F n (δ + h) hc hR, log_le_lem_564 c n hR]

theorem log_card_le_lem_75 (hδ : 0 < δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.aux_sym_6549 ≤ R) :
    (aux_sym_352 δ (prodDef_48 c n δ h) (c.aux_sym_226 (h / (δ + h)))).aux_sym_9299 F + δ * Real.log (Fintype.card A) ≤
      h / (δ + h) *
          ((n + 1) * ((aux_sym_352 (δ + h) (aux_sym_340.aux_decl_189 A) c).aux_sym_9299 F + (δ + h) * Real.log (Fintype.card A)) +
            7 * R * Real.log (n + 1)) +
      δ / (δ + h) *
          (n * ((aux_sym_352 (δ + h) (aux_sym_340.aux_decl_189 A) c).aux_sym_9299 F + (δ + h) * Real.log (Fintype.card A)) +
            ((aux_sym_352 (δ + h) (aux_sym_340.aux_decl_189 A) (c.aux_sym_226 0)).aux_sym_9299 F +
              (δ + h) * Real.log (Fintype.card A))) := by
  have hl : δ + h ≠ 0 := by linarith
  have hs : 0 ≤ h / (δ + h) := by positivity
  have ht : 0 ≤ δ / (δ + h) := by positivity
  have h2 := aux_le_lem_9656 F n (δ + h) hc hs ht (by field_simp <;> ring)
  rw [show δ / (δ + h) * (δ + h) = δ by field_simp] at h2
  simp only [log_card_eq_lem_9, aux_eq_lem_8251]
  linarith [mul_le_mul_of_nonneg_left (log_le_lem_564 c n hR) hs,
    mul_le_mul_of_nonneg_left (log_le_lem_377 F n (δ + h) hc hR) hs,
    mul_le_mul_of_nonneg_left (aux_le_lem_1770 F n (δ + h) hc (u := c.aux_sym_226 0) hc) ht]

end aux_sym_4249.AuxNs65

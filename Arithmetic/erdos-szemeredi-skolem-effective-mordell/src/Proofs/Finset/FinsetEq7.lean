module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace88
public import Proofs.Finset.FinsetCardSumEq13

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.FinsetNs5
open Finset Real

variable {Ω α α' β γ : Type}

theorem aux_eq_lem_11052 (hL : logDef_2) {μ : aux_sym_4778 Ω} (hμ : μ.sumDef_69) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (h_step_4428 : μ.auxDef_4843 Y Z) (h_step_36932 : μ.auxDef_4843 Z Y) : μ.auxDef_13926 X Y = μ.auxDef_13926 X Z :=
  le_antisymm ((hL μ X Z Y hμ).2.2.2.1 h_step_4428) ((hL μ X Y Z hμ).2.2.2.1 h_step_36932)

theorem aux_eq_lem_1209 (μ : aux_sym_4778 Ω) (X : Ω → α) (X' : Ω → α') (Y : Ω → β) :
    μ.auxDef_13926 (fun ω => (X ω, X' ω)) Y = μ.auxDef_13926 (fun ω => (X' ω, X ω)) Y := by
  unfold aux_sym_4778.auxDef_13926
  congr 1
  exact (FinsetCardNs9.aux_eq_lem_1854 μ (fun ω => ((X' ω, X ω), Y ω))
    (f := fun p : (α' × α) × β => ((p.1.2, p.1.1), p.2)) fun p q h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.2 h.1.1) h.2)

theorem aux_eq_lem_7703 (hL : logDef_2) {μ : aux_sym_4778 Ω} (hμ : μ.sumDef_69) (X : Ω → α) (X' : Ω → α')
    (Y : Ω → β) (h₁ : μ.auxDef_4843 (fun ω => (Y ω, X ω)) X') (h₂ : μ.auxDef_4843 (fun ω => (Y ω, X' ω)) X) :
    μ.auxDef_13926 X Y = μ.auxDef_13926 X' Y := by
  have e₁ := (hL μ X Y X' hμ).2.2.2.2.2
  have e₂ := (hL μ X' Y X hμ).2.2.2.2.2
  have z₂ : μ.auxDef_13926 X (fun ω => (Y ω, X' ω)) = 0 := (hL μ X (fun ω => (Y ω, X' ω)) X hμ).2.2.2.2.1 h₂
  have z₁ : μ.auxDef_13926 X' (fun ω => (Y ω, X ω)) = 0 := (hL μ X' (fun ω => (Y ω, X ω)) X' hμ).2.2.2.2.1 h₁
  have hs := aux_eq_lem_1209 μ X X' Y
  linarith

end AuxNs3019.AuxNs6261.FinsetNs5

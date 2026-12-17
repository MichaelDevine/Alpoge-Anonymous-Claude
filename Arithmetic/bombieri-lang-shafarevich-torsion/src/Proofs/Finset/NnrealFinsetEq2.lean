import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem aux_eq_lem_16437 (z : ι → ℤ) (F : AuxStruct196 dep → auxDef_263) :
    G.aux_sym_53 dep z F = aux_sym_387 (aux_sym_7135 (fun β : aux_sym_788 dep => (β, false)) (fun β => (β, true)) fun β => z (G.aux_sym_788.aux_sym_73 β)) F := by
  funext x ω
  rcases x with ⟨β, _ | _⟩
  · simp [G.aux_sym_53, aux_sym_387, aux_sym_7135]
  · simp [G.aux_sym_53, aux_sym_387, aux_sym_7135]

theorem aux_lem_12605 : AuxNs163 (fun β : aux_sym_788 dep => ((β, false) : AuxStruct196 dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

theorem le_of_nnreal_lem_37 {n : ℕ} (s t : aux_sym_788 dep → ℝ≥0) (ξ : ℝ≥0) (β : aux_sym_788 dep) (hst : s β ≤ t β) (l : ℕ) :
    aux_sym_5807 (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤ aux_sym_5807 (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold aux_sym_5807
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt]
  split_ifs <;> (try simp_all) <;> exact mul_le_mul_of_nonneg_left hst ξ.2

theorem aux_lem_5865 : auxDef_836 := by
  intro _ h_step_14868 A d n K ι _ _ dep F z s t ξ y e i m hst
  rw [aux_eq_lem_16437]
  refine h_step_14868 K (fun β : aux_sym_788 dep => ((β, false) : AuxStruct196 dep)) (fun β => (β, true)) (fun β => z (G.aux_sym_788.aux_sym_73 β)) F _ y e i m
    aux_lem_12605 fun β => ?_
  rcases hst β with h | h
  · exact Or.inr (le_of_nnreal_lem_37 s t ξ β h)
  · exact Or.inl h

end aux_sym_5167.E.AuxStruct286

module

public import Proofs.Finset.FinsetCardCoeffEq

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open Fintype (card)
noncomputable section

lemma aux_le_lem_6744 {D D' : ℕ} (h0 : 0 < D) (h : D ≤ D') (w : aux_sym_7418) : aux_sym_2804 D' w ≤ aux_sym_2804 D w := by
  unfold aux_sym_2804 Finsupp.sum
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (abs_nonneg _)
  have : (0 : ℝ) < D := by exact_mod_cast h0
  gcongr
lemma AuxNs2322.aux_sym_19 {D D' i : ℕ} {p : AuxNs841} {I : Prop} {g : optionDef_97 → aux_sym_7418} (H : AuxNs2322 D i p I g) (h0 : 0 < D) (h : D ≤ D') :
    AuxNs2322 D' i p I g := ⟨H.aux_sym_2, H.sum, H.small, H.pole, H.div, fun s => (aux_le_lem_6744 h0 h _).trans (H.norm s)⟩

end
end aux_sym_4249.AuxNs385

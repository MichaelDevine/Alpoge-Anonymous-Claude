module
public import Proofs.Finset.FinsetCardCoeffEq2

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open Fintype (card)
noncomputable section

lemma aux_le_lem_6744 {D D' : ℕ} (h0 : 0 < D) (h : D ≤ D') (w : aux_sym_7418) : aux_sym_2804 D' w ≤ aux_sym_2804 D w := by
  unfold aux_sym_2804
  refine Finset.sum_le_sum fun e _ => ?_
  have hD : (0 : ℝ) < D := by exact_mod_cast h0
  have h_step_3639 : (D : ℝ) ≤ D' := by exact_mod_cast h
  dsimp only
  gcongr
  · norm_num
lemma AuxNs2322.aux_sym_19 {D D' i : ℕ} {p : AuxNs841} {I : Prop} {g : optionDef_97 → aux_sym_7418} (H : AuxNs2322 D i p I g) (h0 : 0 < D) (h : D ≤ D') :
    AuxNs2322 D' i p I g :=
  ⟨H.aux_sym_2, H.sum, H.small, H.pole, H.div, fun s => (aux_le_lem_6744 h0 h _).trans (H.norm s)⟩

end
end aux_sym_4249.AuxNs385

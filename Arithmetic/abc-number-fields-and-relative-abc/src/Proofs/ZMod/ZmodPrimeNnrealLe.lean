module

public import Proofs.Measure.MeasureZmodPrimeLe5
public import Proofs.ZMod.ZmodPrimeNnrealEq5
import Proofs.Measure.MeasurePolyPrime2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020
variable {p : ℕ} [Fact p.Prime]

theorem card_le_of_zmod_finset_lem_4 {M : aux_sym_3844.{0} (aux_sym_7932 p)} {Ξ h_step_14826 : M.F} (h_step_53136 : aux_sym_6440.aux_sym_9799 Ξ h_step_14826) (C : Finset (OnePoint (ZMod p)))
    {x y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ C, aux_sym_6440.AuxNs5301 Ξ h_step_14826 (y v)) (h : ∀ v ∈ C, aux_sym_7087 Ξ (x v) (y v)) (s) :
    aux_sym_2804 (aux_sym_312 p C x s) ≤ aux_sym_2804 (aux_sym_312 p C y s) ∧
      (aux_sym_2804 (aux_sym_312 p C y s) ≤ aux_sym_2804 (aux_sym_312 p C x s) → 3 ≤ C.card → s ∉ C → aux_sym_7087 Ξ (aux_sym_312 p C x s) (aux_sym_312 p C y s)) := by
  obtain ⟨N, d, V', aux_sym_8744, bot⟩ := zmod_finset_le_lem_14 Ξ
  have aux_sym_1626 : aux_sym_312 p C (fun v => d.aux_sym_4638 (x v)) s = d.aux_sym_4638 (aux_sym_312 p C y s) := by
    rw [bot C y s (sum_eq_lem_458 h_step_53136 hy s).le]
    exact aux_eq_lem_16612 (fun v aux_sym_6589 => dist_eq_zero.1 ((aux_eq_lem_4816 aux_sym_8744 _ _).symm.trans (h v aux_sym_6589))) s
  have aux_sym_9635 : aux_sym_2804 (aux_sym_312 p C (fun v => d.aux_sym_4638 (x v)) s) = aux_sym_2804 (aux_sym_312 p C y s) := by
    rw [aux_sym_1626]
    exact (aux_sym_6440.aux_le_lem_396 (d.aux_sym_8744 Unit) (d.aux_sym_6370 Unit) (d.aux_sym_6579 Unit) (aux_sym_312 p C y s) 0).2
  let x' : OnePoint (aux_sym_7932 p) → M.F := fun v => x (Function.invFun (aux_sym_138 p) v)
  refine ⟨(aux_le_lem_10288 p (C.map (aux_sym_138 p)) x' (aux_sym_138 p s) d (aux_sym_138 p s)).trans aux_sym_9635.le, fun le h3 hs => ?_⟩
  rw [aux_sym_7087, aux_eq_lem_4816 aux_sym_8744, ← aux_sym_1626, dist_eq_zero]
  exact eq_of_card_lem_13 p (C.map (aux_sym_138 p)) x' d (s := aux_sym_138 p s) (by simpa using h3) (by simpa using hs) (aux_sym_9635.trans_le le)

end aux_sym_4249.aux_sym_1256

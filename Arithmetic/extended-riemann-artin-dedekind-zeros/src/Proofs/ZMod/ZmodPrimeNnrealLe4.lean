module

public import Proofs.Measure.MeasureZmodPrimeLe38

public import Proofs.ZMod.ZmodPrimeNnrealMem

import Proofs.Measure.MeasurePolyPrime4

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256

open aux_sym_10020

variable {p : ℕ} [Fact p.Prime]

theorem card_le_of_zmod_finset_lem_4 {M : aux_sym_3844.{0} (aux_sym_7932 p)} {Ξ h_step_14826 : M.F} (h_step_53136 : aux_sym_6440.aux_sym_9799 Ξ h_step_14826)
    (C : Finset (OnePoint (ZMod p))) {x y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ C, aux_sym_6440.AuxNs5301 Ξ h_step_14826 (y v)) (h : ∀ v ∈ C, aux_sym_7087 Ξ (x v) (y v)) (s) :
    aux_sym_2804 (aux_sym_312 p C x s) ≤ aux_sym_2804 (aux_sym_312 p C y s) ∧
      (aux_sym_2804 (aux_sym_312 p C y s) ≤ aux_sym_2804 (aux_sym_312 p C x s) → 3 ≤ C.card → s ∉ C →
        aux_sym_7087 Ξ (aux_sym_312 p C x s) (aux_sym_312 p C y s)) := by
  obtain ⟨N, d, _, hd, hcomm⟩ := zmod_finset_le_lem_14 Ξ
  have hgx : aux_sym_312 p C (fun v => d.aux_sym_4638 (x v)) s = aux_sym_312 p C (fun v => d.aux_sym_4638 (y v)) s :=
    aux_eq_lem_16612 (fun v aux_sym_6589 => dist_eq_zero.mp ((aux_eq_lem_4816 hd _ _).symm.trans (h v aux_sym_6589))) s
  have hfy := hcomm C y s (sum_eq_lem_458 h_step_53136 hy s).le
  have hny : aux_sym_2804 (aux_sym_312 p C (fun v => d.aux_sym_4638 (x v)) s) = aux_sym_2804 (aux_sym_312 p C y s) := by
    rw [hgx, ← hfy, aux_sym_3844.AuxStruct334.aux_eq_lem_13179]
  refine ⟨(aux_le_lem_10288 p _ _ _ d _).trans hny.le, fun heq h3 hs => ?_⟩
  have hfx : d.aux_sym_4638 (aux_sym_312 p C x s) = aux_sym_312 p C (fun v => d.aux_sym_4638 (x v)) s :=
    eq_of_card_lem_13 p _ _ d (by rwa [Finset.card_map]) (by simpa using hs) (hny.le.trans heq)
  unfold aux_sym_7087
  rw [aux_eq_lem_4816 hd, hfx, hgx, ← hfy, dist_self]

end aux_sym_4249.aux_sym_1256

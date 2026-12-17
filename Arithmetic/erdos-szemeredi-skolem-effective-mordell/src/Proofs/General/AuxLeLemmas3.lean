import Proofs.Finset.FinsetSum2
import Proofs.Computability.Computable39
import Proofs.General.AuxLemmas451

namespace aux_sym_5167.AuxNs2305.AuxNs6858

open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.aux_sym_6953 aux_sym_5167.aux_sym_6953.AuxNs110 aux_sym_5167.aux_sym_6953.AuxNs5683 AuxNs4304

variable {H : ℕ → ℕ} {b n x y z u v w p q r s t : ℕ} (h : aux_sym_8606 H)
include h

theorem aux_le_lem_1052 (hx : x ≤ H^[n] b) :
    AuxNs2315.aux_decl_865 x ≤ H^[n + 12] b := by
  unfold AuxNs2315.aux_decl_865
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351
    | apply h.aux_sym_32

theorem aux_le_lem_7868 (hx : x ≤ H^[n] b) :
    AuxNs2315.auxDef_787 x ≤ H^[n + 18] b := by
  unfold AuxNs2315.auxDef_787
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_1052 h
    | apply h.aux_sym_266 | apply h.aux_sym_32

theorem aux_le_lem_3253 (hx : x ≤ H^[n] b) :
    AuxNs2315.aux_decl_676 x ≤ H^[n + 74] b := by
  unfold AuxNs2315.aux_decl_676
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_1052 h
    | apply aux_le_lem_7868 h | apply h.aux_sym_266 | apply h.aux_sym_351 | apply h.aux_sym_32

theorem aux_le_lem_6197 (hx : x ≤ H^[n] b) :
    AuxNs2315.auxDef_629 x ≤ H^[n + 97] b := by
  unfold AuxNs2315.auxDef_629
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply aux_le_lem_7868 h | apply aux_le_lem_3253 h | apply h.aux_sym_266
    | apply h.aux_sym_351

theorem aux_le_lem_6266 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    AuxNs2315.auxDef_6241 x y z u ≤ H^[n + 12] b := by
  unfold AuxNs2315.auxDef_6241
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351
    | apply h.aux_sym_32

theorem aux_le_lem_10004 (hx : x ≤ H^[n] b) :
    aux_decl_564 x ≤ H^[n + 6] b := by
  unfold aux_decl_564
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351
    | apply aux_le_lem_62

theorem aux_le_lem_868 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    aux_sym_7746 x y ≤ H^[n + 86] b := by
  unfold aux_sym_7746
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_10004 h | apply h.aux_sym_266
    | apply h.aux_sym_351 | apply h.aux_sym_32 | apply h.aux_le_lem_55

theorem aux_le_lem_1271 (hx : x ≤ H^[n] b) :
    auxDef_4242 x ≤ H^[n + 9] b := by
  unfold auxDef_4242
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351
    | apply aux_le_lem_62

theorem aux_le_lem_3003 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    auxDef_12352 x y z ≤ H^[n + 210] b := by
  unfold auxDef_12352
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_6197 h
    | apply aux_le_lem_6266 h | apply aux_le_lem_868 h | apply aux_le_lem_1271 h | apply h.aux_sym_351 | apply h.aux_sym_32

theorem aux_le_lem_3532 (hx : x ≤ H^[n] b) :
    aux_sym_5756 x ≤ H^[n + 8] b := by
  unfold aux_sym_5756
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351
    | apply h.aux_sym_32 | apply h.aux_le_lem_55

theorem aux_le_lem_1366 (hx : x ≤ H^[n] b) :
    auxDef_12458 x ≤ H^[n + 44] b := by
  unfold auxDef_12458
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_3532 h
    | apply aux_le_lem_10004 h | apply h.aux_sym_266 | apply h.aux_sym_351 | apply h.aux_sym_32 | apply h.aux_le_lem_55

theorem aux_le_lem_7755 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_1091 x y ≤ H^[n + 63] b := by
  unfold auxDef_1091
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_1366 h
    | apply aux_le_lem_10004 h | apply h.aux_sym_266 | apply h.aux_sym_351 | apply h.aux_sym_32 | apply h.aux_le_lem_55

theorem aux_le_lem_2382 (hx : x ≤ H^[n] b) :
    auxDef_13946 x ≤ H^[n + 5] b := by
  unfold auxDef_13946
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351
    | apply aux_le_lem_62

theorem aux_le_lem_5157 (hx : x ≤ H^[n] b) :
    auxDef_8532 x ≤ H^[n + 26] b := by
  unfold auxDef_8532
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_2382 h | apply h.aux_sym_266
    | apply h.aux_sym_351 | apply h.aux_sym_32 | apply h.aux_le_lem_55

theorem aux_le_lem_6006 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_565 x y ≤ H^[n + 43] b := by
  unfold auxDef_565
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_5157 h | apply h.aux_sym_266
    | apply h.aux_sym_351 | apply h.aux_sym_32

theorem aux_le_lem_527 (hx : x ≤ H^[n] b) :
    auxDef_8725 x ≤ H^[n + 16] b := by
  unfold auxDef_8725
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351
    | apply h.aux_sym_32

theorem aux_le_lem_5467 (hx : x ≤ H^[n] b) :
    aux_sym_10477 x ≤ H^[n + 63] b := by
  unfold aux_sym_10477
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_6006 h
    | apply aux_le_lem_527 h | apply h.aux_sym_351

theorem aux_le_lem_10149 (hx : x ≤ H^[n] b) :
    auxDef_4180 x ≤ H^[n + 68] b := by
  unfold auxDef_4180
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_5467 h | apply h.aux_sym_266
    | apply h.aux_sym_351

theorem aux_le_lem_2656 (hx : x ≤ H^[n] b) :
    aux_sym_7512 x ≤ H^[n + 202] b := by
  unfold aux_sym_7512
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_10149 h
    | apply aux_le_lem_5467 h | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_512 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    aux_sym_4217 x y ≤ H^[n + 49] b := by
  unfold aux_sym_4217
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_527 h | apply h.aux_sym_266
    | apply h.aux_sym_351 | apply h.aux_sym_32

theorem aux_le_lem_5458 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_13584 x y ≤ H^[n + 16] b := by
  unfold auxDef_13584
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_351 | apply h.aux_sym_32
    | apply h.aux_le_lem_55

theorem aux_le_lem_8670 (hx : x ≤ H^[n] b) :
    auxDef_13695 x ≤ H^[n + 5] b := by
  unfold auxDef_13695
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351
    | apply aux_le_lem_62

theorem aux_le_lem_3243 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) (aux_sym_6589 : v ≤ H^[n] b) :
    auxDef_5889 x y z u v ≤ H^[n + 33] b := by
  unfold auxDef_5889
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_5458 h | apply aux_le_lem_8670 h
    | apply h.aux_sym_351 | apply h.aux_sym_32

theorem aux_le_lem_1887 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (aux_sym_6589 : v ≤ H^[n] b) :
    auxDef_3127 x y z u v ≤ H^[n + 38] b := by
  unfold auxDef_3127
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_3243 h | apply h.aux_sym_351
    | apply aux_lem_490

theorem aux_le_lem_8450 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (aux_sym_6589 : v ≤ H^[n] b) (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) :
    auxDef_12927 x y z u v w p ≤ H^[n + 152] b := by
  unfold auxDef_12927
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_8670 h
    | apply aux_le_lem_1887 h | apply h.aux_sym_266 | apply h.aux_sym_351 | apply h.aux_sym_32

theorem aux_le_lem_4724 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (aux_sym_6589 : v ≤ H^[n] b) (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) :
    aux_decl_846 x y z u v w p ≤ H^[n + 226] b := by
  unfold aux_decl_846
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_3243 h
    | apply aux_le_lem_8450 h | apply h.aux_sym_266 | apply h.aux_sym_351 | apply h.aux_sym_32 | apply aux_lem_490

theorem aux_le_lem_4820 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) (aux_sym_6589 : v ≤ H^[n] b)
    (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) :
    auxDef_2130 x y z u v w p ≤ H^[n + 326] b := by
  unfold auxDef_2130
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_1887 h
    | apply aux_le_lem_8670 h | apply aux_le_lem_4724 h | apply h.aux_sym_266 | apply h.aux_sym_351 | apply h.aux_sym_32

theorem aux_le_lem_8540 (hx : x ≤ H^[n] b) :
    auxDef_1891 x ≤ H^[n + 12] b := by
  unfold auxDef_1891
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_8670 h | apply h.aux_sym_266
    | apply h.aux_sym_351

theorem aux_le_lem_2401 (hx : x ≤ H^[n] b) :
    auxDef_6591 x ≤ H^[n + 41] b := by
  unfold auxDef_6591
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_8670 h | apply aux_le_lem_8540 h
    | apply h.aux_sym_266 | apply h.aux_sym_351 | apply h.aux_sym_32 | apply h.aux_le_lem_55

theorem aux_le_lem_10624 (hx : x ≤ H^[n] b) :
    auxDef_4773 x ≤ H^[n + 31] b := by
  unfold auxDef_4773
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_8670 h | apply aux_le_lem_8540 h
    | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_7087 (hx : x ≤ H^[n] b) :
    auxDef_7509 x ≤ H^[n + 16] b := by
  unfold auxDef_7509
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_8670 h | apply h.aux_sym_266
    | apply h.aux_sym_351 | apply h.aux_sym_32 | apply h.aux_le_lem_55

theorem aux_le_lem_3105 (hx : x ≤ H^[n] b) :
    auxDef_9154 x ≤ H^[n + 12] b := by
  unfold auxDef_9154
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_8670 h | apply h.aux_sym_266
    | apply h.aux_sym_351

theorem aux_le_lem_2755 {slope : ℕ → ℕ → ℕ} (h_step_44231 : auxDef_7806 H b 55 slope) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_6511 slope x y ≤ H^[n + 1656] b := by
  unfold auxDef_6511
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h_step_44231 | apply aux_le_lem_4820 h
    | apply aux_le_lem_8540 h | apply aux_le_lem_2401 h | apply aux_le_lem_10624 h | apply aux_le_lem_8670 h | apply aux_le_lem_7087 h
    | apply aux_le_lem_3105 h | apply h.aux_sym_266 | apply h.aux_sym_351 | apply h.aux_sym_32 | apply max_le

theorem aux_le_lem_7482 {slope : ℕ → ℕ → ℕ} (h_step_44231 : auxDef_7806 H b 52 slope) (hx : x ≤ H^[n] b) :
    finsetSumDef_90 slope x ≤ H^[n + 4992] b := by
  unfold finsetSumDef_90
  refine aux_lem_504 h 3322 ?_ fun _ _ => aux_lem_504 h 1661 ?_ fun _ _ => ?_
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h_step_44231
    | apply aux_le_lem_2755 h | apply h.aux_sym_266

end aux_sym_5167.AuxNs2305.AuxNs6858

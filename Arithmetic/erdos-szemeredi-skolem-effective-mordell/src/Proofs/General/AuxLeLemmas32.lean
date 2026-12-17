import Proofs.General.AuxLeLemmas47

namespace aux_sym_5167.AuxNs2305.AuxNs6858

open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.aux_sym_6953

variable {H : ℕ → ℕ} {b n x y z u v w p q r s t : ℕ} (h : aux_sym_8606 H)
include h

theorem aux_le_lem_8586 (hx : x ≤ H^[n] b) :
    auxDef_8464 x ≤ H^[n + 16] b := by
  unfold auxDef_8464
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351
    | apply h.aux_sym_32

theorem aux_le_lem_7402 (hx : x ≤ H^[n] b) :
    auxDef_656 x ≤ H^[n + 6] b := by
  unfold auxDef_656
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_5779 (hx : x ≤ H^[n] b) :
    auxDef_6423 x ≤ H^[n + 11] b := by
  unfold auxDef_6423
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_7402 h
    | apply h.aux_sym_266

theorem aux_le_lem_5002 (hx : x ≤ H^[n] b) :
    auxDef_9239 x ≤ H^[n + 8] b := by
  unfold auxDef_9239
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_200 (hx : x ≤ H^[n] b) :
    auxDef_9842 x ≤ H^[n + 6] b := by
  unfold auxDef_9842
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_1108 (hx : x ≤ H^[n] b) :
    auxDef_2019 x ≤ H^[n + 9] b := by
  unfold auxDef_2019
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351
    | apply h.aux_sym_32

theorem aux_le_lem_10692 (hx : x ≤ H^[n] b) :
    auxDef_5976 x ≤ H^[n + 8] b := by
  unfold auxDef_5976
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351
    | apply h.aux_sym_32

theorem aux_le_lem_6475 (hx : x ≤ H^[n] b) :
    auxDef_4793 x ≤ H^[n + 14] b := by
  unfold auxDef_4793
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_10692 h
    | apply h.aux_sym_266 | apply h.aux_sym_351 | apply h.aux_sym_32

theorem aux_le_lem_5270 (hx : x ≤ H^[n] b) :
    auxDef_8642 x ≤ H^[n + 25] b := by
  unfold auxDef_8642
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_6475 h
    | apply h.aux_sym_266 | apply h.aux_sym_351 | apply h.aux_sym_32

theorem aux_le_lem_8752 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) (aux_sym_6589 : v ≤ H^[n] b)
    (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) (hq : q ≤ H^[n] b) (hr : r ≤ H^[n] b) (hs : s ≤ H^[n] b)
    (ht : t ≤ H^[n] b) :
    NumberFieldPlaceNs8.auxDef_14102 x y z u v w p q r s t ≤ H^[n + 59] b := by
  unfold NumberFieldPlaceNs8.auxDef_14102
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_lem_1077 {FP : ℕ → ℕ} (h_step_10666 : auxDef_8520 H b 14 FP) {aux_sym_10213 : ℕ → ℕ} (h_step_43326 : auxDef_8520 H b 11 aux_sym_10213) {aux_sym_9505 : ℕ → ℕ}
    (h_step_39879 : auxDef_8520 H b 9 aux_sym_9505) {aux_sym_3875 : ℕ → ℕ} (aux_sym_2575 : auxDef_8520 H b 12 aux_sym_3875) {aux_sym_4804 : ℕ → ℕ} (h_step_10328 : auxDef_8520 H b 28 aux_sym_4804)
    (hx : x ≤ H^[n] b) :
    NumberFieldPlaceNs8.bound FP aux_sym_10213 aux_sym_9505 aux_sym_3875 aux_sym_4804 x ≤ H^[n + 146] b := by
  unfold NumberFieldPlaceNs8.bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h_step_10666 | apply h_step_43326 | apply h_step_39879
    | apply aux_sym_2575 | apply h_step_10328 | apply aux_le_lem_8752 h | apply h.aux_sym_266 | apply h.aux_sym_351 | apply h.aux_sym_32

theorem aux_le_lem_2822 (hx : x ≤ H^[n] b) :
    auxDef_4227 x ≤ H^[n + 6] b := by
  unfold auxDef_4227
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_9774 (hx : x ≤ H^[n] b) :
    auxDef_1086 x ≤ H^[n + 14] b := by
  unfold auxDef_1086
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_3689 {F : ℕ → ℕ} (hF : auxDef_8520 H b 9 F) {F' : ℕ → ℕ} (hF' : auxDef_8520 H b 17 F')
    (hx : x ≤ H^[n] b) :
    auxDef_5319 F F' x ≤ H^[n + 48] b := by
  unfold auxDef_5319
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply hF | apply hF' | apply h.aux_sym_266
    | apply h.aux_sym_351

theorem aux_le_lem_1486 (hx : x ≤ H^[n] b) :
    auxDef_5050 x ≤ H^[n + 6] b := by
  unfold auxDef_5050
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351
    | apply h.aux_sym_32

theorem aux_le_lem_6164 (hx : x ≤ H^[n] b) :
    auxDef_11427 x ≤ H^[n + 13] b := by
  unfold auxDef_11427
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_1486 h
    | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_1320 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_6967 x y ≤ H^[n + 15] b := by
  unfold auxDef_6967
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_3343 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_8476 x y ≤ H^[n + 33] b := by
  unfold auxDef_8476
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply aux_le_lem_6164 h | apply aux_le_lem_1320 h | apply h.aux_sym_266

theorem aux_le_lem_4341 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_13508 x y ≤ H^[n + 41] b := by
  unfold auxDef_13508
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_3343 h
    | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_5025 (hx : x ≤ H^[n] b) :
    auxDef_13037 x ≤ H^[n + 7] b := by
  unfold auxDef_13037
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_351 | apply h.aux_sym_32
    | apply h.aux_le_lem_55 | apply aux_lem_490 | apply aux_le_lem_62

theorem aux_le_lem_2373 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_6587 x y ≤ H^[n + 6] b := by
  unfold auxDef_6587
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_570 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    auxDef_7653 x y z ≤ H^[n + 13] b := by
  unfold auxDef_7653
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_2373 h
    | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_6251 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    auxDef_10550 x y z ≤ H^[n + 19] b := by
  unfold auxDef_10550
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_570 h
    | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_6884 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    auxDef_1674 x y z ≤ H^[n + 30] b := by
  unfold auxDef_1674
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_6251 h
    | apply h.aux_sym_266 | apply h.aux_sym_351 | apply h.aux_sym_32

theorem aux_le_lem_3400 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    auxDef_10013 x y z ≤ H^[n + 43] b := by
  unfold auxDef_10013
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_6884 h
    | apply aux_le_lem_2373 h | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_5348 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    auxDef_11951 x y z u ≤ H^[n + 87] b := by
  unfold auxDef_11951
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_3400 h
    | apply aux_le_lem_6884 h | apply aux_le_lem_2373 h | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_189 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (aux_sym_6589 : v ≤ H^[n] b) :
    auxDef_14248 x y z u v ≤ H^[n + 178] b := by
  unfold auxDef_14248
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_2373 h
    | apply aux_le_lem_570 h | apply aux_le_lem_6251 h | apply aux_le_lem_3400 h
    | apply aux_le_lem_5348 h | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_10676 (hx : x ≤ H^[n] b) :
    auxDef_12002 x ≤ H^[n + 24] b := by
  unfold auxDef_12002
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_7402 h
    | apply h.aux_sym_266 | apply h.aux_sym_351 | apply h.aux_sym_32 | apply h.aux_le_lem_55 | apply aux_lem_490 | apply aux_le_lem_62

theorem aux_le_lem_9126 (hx : x ≤ H^[n] b) :
    auxDef_10877 x ≤ H^[n + 7] b := by
  unfold auxDef_10877
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_5028 (hx : x ≤ H^[n] b) :
    auxDef_12592 x ≤ H^[n + 9] b := by
  unfold auxDef_12592
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351
    | apply h.aux_sym_32 | apply h.aux_le_lem_55

theorem aux_le_lem_957 (hx : x ≤ H^[n] b) :
    auxDef_5710 x ≤ H^[n + 41] b := by
  unfold auxDef_5710
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_5028 h
    | apply h.aux_sym_266 | apply h.aux_sym_351 | apply h.aux_sym_32

theorem aux_le_lem_3083 {F : ℕ → ℕ} (hF : auxDef_8520 H b 17 F) (hx : x ≤ H^[n] b) :
    auxDef_9444 F x ≤ H^[n + 27] b := by
  unfold auxDef_9444
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply hF | apply h.aux_sym_266
    | apply h.aux_sym_351

theorem aux_le_lem_5543 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_2487 (x, y) ≤ H^[n + 29] b := by
  unfold auxDef_2487
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_9333 {FC : ℕ → ℕ} (h_step_45528 : auxDef_8520 H b 17 FC) (hx : x ≤ H^[n] b) :
    auxDef_9677 FC x ≤ H^[n + 30] b := by
  unfold auxDef_9677
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h_step_45528 | apply h.aux_sym_266
    | apply h.aux_sym_351

theorem aux_le_lem_2494 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_695 x y ≤ H^[n + 15] b := by
  unfold auxDef_695
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_1688 {F : ℕ → ℕ} (hF : auxDef_8520 H b 281 F) (hx : x ≤ H^[n] b) :
    auxDef_11684 F x ≤ H^[n + 284] b := by
  unfold auxDef_11684
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply hF | apply max_le

theorem aux_le_lem_6269 {h_step_34927 : ℕ → ℕ} (h_step_1316 : auxDef_8520 H b 19 h_step_34927) {F₁ : ℕ → ℕ} (hF₁ : auxDef_8520 H b 149 F₁)
    {F₂ : ℕ → ℕ} (hF₂ : auxDef_8520 H b 51 F₂) {F₃ : ℕ → ℕ} (h_step_9912 : auxDef_8520 H b 58 F₃) {c₀ : ℕ → ℕ}
    (hc₀ : auxDef_8520 H b 10 c₀) {F₄ : ℕ → ℕ} (h_step_50360 : auxDef_8520 H b 278 F₄) {h_step_9000 : ℕ → ℕ} (h_step_43554 : auxDef_8520 H b 30 h_step_9000)
    {h_step_8114 : ℕ → ℕ} (h_step_19667 : auxDef_8520 H b 46 h_step_8114) {h_step_47971 : ℕ → ℕ → ℕ} (h_step_20921 : auxDef_7806 H b 33 h_step_47971) {h_step_53969 : ℕ → ℕ → ℕ}
    (h_step_31587 : auxDef_7806 H b 18 h_step_53969) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    auxDef_13640 h_step_34927 F₁ F₂ F₃ c₀ F₄ h_step_9000 h_step_8114 h_step_47971 h_step_53969 x y z ≤ H^[n + 1677] b := by
  unfold auxDef_13640
  dsimp only
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h_step_1316
    | apply hF₁ | apply hF₂ | apply h_step_9912 | apply hc₀ | apply h_step_50360 | apply h_step_43554 | apply h_step_19667 | apply h_step_20921 | apply h_step_31587
    | apply aux_le_lem_1688 h | apply h.aux_sym_266 | apply h.aux_sym_351 | apply max_le

theorem aux_le_lem_1632 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    auxDef_8559 x y z u ≤ H^[n + 1680] b := by
  unfold auxDef_8559
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | apply aux_le_lem_6269 h
    | apply aux_le_lem_8586 h | apply aux_lem_1077 h | apply aux_le_lem_5779 h
    | apply aux_le_lem_5002 h | apply aux_le_lem_200 h
    | apply aux_le_lem_1108 h | apply aux_le_lem_5270 h
    | apply aux_le_lem_3689 h | apply aux_le_lem_2822 h
    | apply aux_le_lem_9774 h | apply aux_le_lem_4341 h | apply aux_le_lem_5025 h
    | apply aux_le_lem_189 h | apply aux_le_lem_10676 h | apply aux_le_lem_9126 h
    | apply aux_le_lem_957 h | apply aux_le_lem_3083 h | apply aux_le_lem_5543 h
    | apply aux_le_lem_9333 h | apply aux_le_lem_2494 h

theorem aux_le_lem_4932 {J₀ : ℕ → ℕ → ℕ} (hJ₀ : auxDef_7806 H b 1182 J₀) {F : ℕ → ℕ → ℕ → ℕ} (hF : auxDef_6400 H b 143 F)
    {a' : ℕ → ℕ → ℕ} (ha' : auxDef_7806 H b 39 a') {p₀ : ℕ → ℕ → ℕ} (hp₀ : auxDef_7806 H b 3 p₀) {a₁ : ℕ → ℕ}
    (ha₁ : auxDef_8520 H b 5 a₁) {aux_sym_9729 : ℕ → ℕ → ℕ → ℕ → ℕ} (h_step_2179 : auxDef_9335 H b 1683 aux_sym_9729) {aux_sym_6941 : ℕ → ℕ}
    (hFc : auxDef_8520 H b 19 aux_sym_6941) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    auxDef_10571 J₀ F a' p₀ a₁ aux_sym_9729 aux_sym_6941 x y z ≤ H^[n + 3107] b := by
  unfold auxDef_10571
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply hJ₀ | apply hF | apply ha'
    | apply hp₀ | apply ha₁ | apply h_step_2179 | apply hFc | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_1336 {B : ℕ → ℕ} (hB : auxDef_8520 H b 4 B) {G : ℕ → ℕ} (hG : auxDef_8520 H b 4 G) {G₁ : ℕ → ℕ}
    (hG₁ : auxDef_8520 H b 4 G₁) {G₂ : ℕ → ℕ} (hG₂ : auxDef_8520 H b 4 G₂) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b)
    (hz : z ≤ H^[n] b) :
    auxDef_9448 B G G₁ G₂ x y z ≤ H^[n + 3110] b := by
  unfold auxDef_9448
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply hB
    | apply hG | apply hG₁ | apply hG₂ | apply aux_le_lem_4932 h | apply aux_le_lem_501 h
    | apply aux_le_lem_1560 h | apply aux_le_lem_9539 h | apply aux_le_lem_1632 h
    | apply aux_le_lem_8586 h | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_4591 {G : ℕ → ℕ} (hG : auxDef_8520 H b 7 G) {F : ℕ → ℕ} (hF : auxDef_8520 H b 8 F) {C : ℕ → ℕ → ℕ → ℕ}
    (hC : auxDef_6400 H b 3113 C) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    auxDef_8115 G F C x y z u ≤ H^[n + 3154] b := by
  unfold auxDef_8115
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply hG | apply hF | apply hC
    | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_6934 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_3247 x y ≤ H^[n + 7] b := by
  unfold auxDef_3247
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351
    | apply aux_lem_490

theorem aux_le_lem_4197 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_2122 x y ≤ H^[n + 9] b := by
  unfold auxDef_2122
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351
    | apply aux_lem_490

theorem aux_le_lem_9767 {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hC₁ : auxDef_9335 H b 218 C₁) {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (h_step_8787 : auxDef_9335 H b 3160 C₈) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    auxDef_1709 C₁ C₈ x y z u ≤ H^[n + 3400] b := by
  unfold auxDef_1709
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply hC₁ | apply h_step_8787
    | apply aux_le_lem_6934 h | apply aux_le_lem_4197 h | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_5676 {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hC₁ : auxDef_9335 H b 215 C₁) {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (h_step_8787 : auxDef_9335 H b 3157 C₈) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    auxDef_13170 C₁ C₈ x y z u ≤ H^[n + 6803] b := by
  unfold auxDef_13170
  split_ifs
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply hC₁
    | apply h_step_8787 | apply aux_le_lem_9767 h

theorem aux_le_lem_3508 {M₁ : ℕ → ℕ → ℕ} (hM₁ : auxDef_7806 H b 71 M₁) {M₂ : ℕ → ℕ} (hM₂ : auxDef_8520 H b 6 M₂)
    {h_step_26023 : ℕ → ℕ} (h_step_11977 : auxDef_8520 H b 208 h_step_26023) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_3523 M₁ M₂ h_step_26023 x y ≤ H^[n + 299] b := by
  unfold auxDef_3523
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply hM₁ | apply hM₂ | apply h_step_11977 | apply aux_le_lem_4197 h | apply h.aux_sym_351

theorem aux_le_lem_4277 {M₁ : ℕ → ℕ → ℕ} (hM₁ : auxDef_7806 H b 68 M₁) {M₂ : ℕ → ℕ} (hM₂ : auxDef_8520 H b 3 M₂) {h_step_26023 : ℕ → ℕ}
    (h_step_11977 : auxDef_8520 H b 205 h_step_26023) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_13071 M₁ M₂ h_step_26023 x y ≤ H^[n + 601] b := by
  unfold auxDef_13071
  split_ifs
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply hM₁
    | apply hM₂ | apply h_step_11977 | apply aux_le_lem_3508 h

end aux_sym_5167.AuxNs2305.AuxNs6858

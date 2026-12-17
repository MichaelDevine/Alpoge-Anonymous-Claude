import Proofs.Finset.FinsetSum2
import Proofs.Computability.Computable33

namespace aux_sym_5167.AuxNs2305.AuxNs6858

open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.aux_sym_6953

variable {H : ℕ → ℕ} {b n x y z u v w p q r s t : ℕ} (h : aux_sym_8606 H)
include h

theorem aux_le_lem_10251 (hx : x ≤ H^[n] b) :
    auxDef_872 x ≤ H^[n + 5] b := by
  unfold auxDef_872
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_32

theorem aux_le_lem_5185 {G : ℕ → ℕ} (hG : auxDef_8520 H b 13 G) (hx : x ≤ H^[n] b) :
    auxDef_406 G x ≤ H^[n + 18] b := by
  unfold auxDef_406
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply hG | apply h.aux_sym_266
    | apply h.aux_sym_351

theorem aux_le_lem_4884 (hx : x ≤ H^[n] b) :
    auxDef_14122 x ≤ H^[n + 6] b := by
  unfold auxDef_14122
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351
    | apply h.aux_sym_32

theorem aux_le_lem_1372 (hx : x ≤ H^[n] b) :
    auxDef_4671 x ≤ H^[n + 7] b := by
  unfold auxDef_4671
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_775 {G₁ : ℕ → ℕ} (hG₁ : auxDef_8520 H b 10 G₁) {G₂ : ℕ → ℕ} (hG₂ : auxDef_8520 H b 10 G₂) {T : ℕ → ℕ}
    (hT : auxDef_8520 H b 21 T) (hx : x ≤ H^[n] b) :
    auxDef_13842 G₁ G₂ T x ≤ H^[n + 145] b := by
  unfold auxDef_13842
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply hG₁ | apply hG₂ | apply hT
    | apply aux_le_lem_4884 h | apply aux_le_lem_1372 h | apply h.aux_sym_266 | apply h.aux_sym_351 | apply h.aux_sym_32

theorem aux_le_lem_2139 (hx : x ≤ H^[n] b) :
    auxDef_13583 x ≤ H^[n + 6] b := by
  unfold auxDef_13583
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351
    | apply h.aux_sym_32

theorem aux_le_lem_1354 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_5193 x y ≤ H^[n + 12] b := by
  unfold auxDef_5193
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_2139 h
    | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_1812 {T : ℕ → ℕ} (hT : auxDef_8520 H b 21 T) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_8019 T x y ≤ H^[n + 39] b := by
  unfold auxDef_8019
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply hT
    | apply aux_le_lem_1354 h | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_6066 {G : ℕ → ℕ} (hG : auxDef_8520 H b 13 G) (hx : x ≤ H^[n] b) :
    auxDef_8747 G x ≤ H^[n + 34] b := by
  unfold auxDef_8747
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply hG | apply h.aux_sym_266
    | apply h.aux_sym_351

theorem aux_le_lem_10479 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_461 x y ≤ H^[n + 29] b := by
  unfold auxDef_461
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_2139 h
    | apply aux_le_lem_1354 h | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_1441 {T : ℕ → ℕ} (hT : auxDef_8520 H b 21 T) {C : ℕ → ℕ} (hC : auxDef_8520 H b 37 C)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_5424 T C x y ≤ H^[n + 109] b := by
  unfold auxDef_5424
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply hT | apply hC
    | apply aux_le_lem_10479 h | apply aux_le_lem_1354 h | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_9445 (hx : x ≤ H^[n] b) :
    auxDef_11897 x ≤ H^[n + 6] b := by
  unfold auxDef_11897
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_2189 (hx : x ≤ H^[n] b) :
    auxDef_4458 x ≤ H^[n + 19] b := by
  unfold auxDef_4458
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_9445 h
    | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_7696 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_7533 x y ≤ H^[n + 27] b := by
  unfold auxDef_7533
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_2189 h
    | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_7273 {T : ℕ → ℕ → ℕ} (hT : auxDef_7806 H b 51 T) {k₁ : ℕ → ℕ → ℕ} (hk₁ : auxDef_7806 H b 121 k₁)
    (hx : x ≤ H^[n] b) :
    auxDef_10953 T k₁ x ≤ H^[n + 180] b := by
  unfold auxDef_10953
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply hT | apply hk₁ | apply h.aux_sym_266

theorem aux_le_lem_3883 {C₀ : ℕ → ℕ} (hC₀ : auxDef_8520 H b 28 C₀) {T : ℕ → ℕ → ℕ} (hT : auxDef_7806 H b 48 T)
    {k₁ : ℕ → ℕ → ℕ} (hk₁ : auxDef_7806 H b 118 k₁) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_3937 C₀ T k₁ x y ≤ H^[n + 215] b := by
  unfold auxDef_3937
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply hC₀
    | apply hT | apply hk₁ | apply aux_le_lem_7273 h | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_7266 {T : ℕ → ℕ → ℕ} (hT : auxDef_7806 H b 45 T) {k₁ : ℕ → ℕ → ℕ} (hk₁ : auxDef_7806 H b 115 k₁)
    {p₀ : ℕ → ℕ → ℕ} (hp₀ : auxDef_7806 H b 6 p₀) {C₀ : ℕ → ℕ} (hC₀ : auxDef_8520 H b 25 C₀) {p₁ : ℕ → ℕ}
    (hp₁ : auxDef_8520 H b 6 p₁) {k' : ℕ → ℕ → ℕ} (hk' : auxDef_7806 H b 33 k') (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_6350 T k₁ p₀ C₀ p₁ k' x y ≤ H^[n + 846] b := by
  unfold auxDef_6350
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply hT
    | apply hk₁ | apply hp₀ | apply hC₀ | apply hp₁ | apply hk' | apply aux_le_lem_7273 h
    | apply aux_le_lem_3883 h | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_3021 {B : ℕ → ℕ} (hB : auxDef_8520 H b 13 B) {T : ℕ → ℕ → ℕ} (hT : auxDef_7806 H b 42 T)
    {k₁ : ℕ → ℕ → ℕ} (hk₁ : auxDef_7806 H b 112 k₁) {p₀ : ℕ → ℕ → ℕ} (hp₀ : auxDef_7806 H b 3 p₀) {C₀ : ℕ → ℕ}
    (hC₀ : auxDef_8520 H b 22 C₀) {p₁ : ℕ → ℕ} (hp₁ : auxDef_8520 H b 3 p₁) {k' : ℕ → ℕ → ℕ} (hk' : auxDef_7806 H b 30 k')
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_11455 B T k₁ p₀ C₀ p₁ k' x y ≤ H^[n + 865] b := by
  unfold auxDef_11455
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply hB
    | apply hT | apply hk₁ | apply hp₀ | apply hC₀ | apply hp₁ | apply hk' | apply aux_le_lem_7266 h
    | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_9929 {B : ℕ → ℕ} (hB : auxDef_8520 H b 10 B) {G : ℕ → ℕ} (hG : auxDef_8520 H b 10 G)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_10707 B G x y ≤ H^[n + 868] b := by
  unfold auxDef_10707
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply hB
    | apply hG | apply aux_le_lem_3021 h | apply aux_le_lem_1812 h
    | apply aux_le_lem_5185 h | apply aux_le_lem_1441 h | apply aux_le_lem_6066 h
    | apply aux_le_lem_2189 h | apply aux_le_lem_7696 h

theorem aux_le_lem_7488 {aux_sym_5986 : ℕ → ℕ} (h_step_6257 : auxDef_8520 H b 148 aux_sym_5986) {J₀ : ℕ → ℕ → ℕ} (hJ₀ : auxDef_7806 H b 871 J₀)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_1774 aux_sym_5986 J₀ x y ≤ H^[n + 1176] b := by
  unfold auxDef_1774
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h_step_6257 | apply hJ₀ | apply h.aux_sym_266
    | apply h.aux_sym_351 | apply h.aux_sym_32

theorem aux_le_lem_501 {B : ℕ → ℕ} (hB : auxDef_8520 H b 7 B) {G : ℕ → ℕ} (hG : auxDef_8520 H b 7 G)
    {G₁ : ℕ → ℕ} (hG₁ : auxDef_8520 H b 7 G₁) {G₂ : ℕ → ℕ} (hG₂ : auxDef_8520 H b 7 G₂) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_12852 B G G₁ G₂ x y ≤ H^[n + 1179] b := by
  unfold auxDef_12852
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | apply hB | apply hG | apply hG₁ | apply hG₂
    | apply aux_le_lem_7488 h | apply aux_le_lem_775 h | apply aux_le_lem_5185 h
    | apply aux_le_lem_9929 h

theorem aux_le_lem_1560 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    auxDef_10541 x y z ≤ H^[n + 140] b := by
  have step : ∀ c, auxDef_8440 c ≤ H^[6] c := fun c => by
    have hc : c ≤ H^[0] c := le_rfl
    unfold auxDef_8440
    repeat' with_reducible first
      | exact h.up hc (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351
      | apply h.aux_sym_32
  refine h.up (h.aux_le_lem_6515 6 (i := n + 5) (n := 20) (x := fun j => auxDef_8440^[j] (x + y + z + 2)) ?_ fun j _ => ?_)
    (by omega)
  · exact h.aux_sym_266 (h.up (h.aux_sym_266 (h.aux_sym_266 hx hy) (h.up hz (by omega))) (by omega))
      (aux_le_lem_6237 h (by decide) (by omega))
  · rw [Function.iterate_succ_apply']
    exact step _

theorem aux_le_lem_2614 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (aux_sym_6589 : v ≤ H^[n] b) :
    auxDef_13207 x y z u v ≤ H^[n + 31] b := by
  unfold auxDef_13207
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351

theorem aux_le_lem_9539 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxDef_2458 x y ≤ H^[n + 36] b := by
  unfold auxDef_2458
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_2614 h
    | apply h.aux_sym_351

end aux_sym_5167.AuxNs2305.AuxNs6858

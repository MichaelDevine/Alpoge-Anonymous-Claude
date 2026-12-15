import Proofs.CombinatoricsGraph.ConvexMeasureNs2232CombinatoricsGraphLe
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic132

namespace Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232

open Arithmetic2.V.EffectiveForm Arithmetic2.AbelianHeights

variable {H : ℕ → ℕ} {b n x y z u v w p q r s t : ℕ} (h : CoreArithmeticNs3170 H)
include h

theorem core_arithmetic_le_lem_6532 (hx : x ≤ H^[n] b) :
    coreArithmeticDef_232 x ≤ H^[n + 5] b := by
  unfold coreArithmeticDef_232
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_3376 {G : ℕ → ℕ} (hG : IsCombinatoricsGraphLePred48 H b 13 G) (hx : x ≤ H^[n] b) :
    coreArithmeticDef_132 G x ≤ H^[n + 18] b := by
  unfold coreArithmeticDef_132
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply hG | apply h.log_le_lem_14
    | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_3176 (hx : x ≤ H^[n] b) :
    polynomialRingsDef_1238 x ≤ H^[n + 6] b := by
  unfold polynomialRingsDef_1238
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8
    | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_974 (hx : x ≤ H^[n] b) :
    polynomialRingsDef_432 x ≤ H^[n + 7] b := by
  unfold polynomialRingsDef_432
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_580 {G₁ : ℕ → ℕ} (hG₁ : IsCombinatoricsGraphLePred48 H b 10 G₁) {G₂ : ℕ → ℕ} (hG₂ : IsCombinatoricsGraphLePred48 H b 10 G₂) {T : ℕ → ℕ}
    (hT : IsCombinatoricsGraphLePred48 H b 21 T) (hx : x ≤ H^[n] b) :
    polynomialRingsDef_1206 G₁ G₂ T x ≤ H^[n + 145] b := by
  unfold polynomialRingsDef_1206
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply hG₁ | apply hG₂ | apply hT
    | apply core_arithmetic_le_lem_3176 h | apply core_arithmetic_le_lem_974 h | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_1476 (hx : x ≤ H^[n] b) :
    polynomialRingsDef_1198 x ≤ H^[n + 6] b := by
  unfold polynomialRingsDef_1198
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8
    | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_964 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    polynomialRingsDef_476 x y ≤ H^[n + 12] b := by
  unfold polynomialRingsDef_476
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_1476 h
    | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_1244 {T : ℕ → ℕ} (hT : IsCombinatoricsGraphLePred48 H b 21 T) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    polynomialRingsDef_720 T x y ≤ H^[n + 39] b := by
  unfold polynomialRingsDef_720
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply hT
    | apply core_arithmetic_le_lem_964 h | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_3958 {G : ℕ → ℕ} (hG : IsCombinatoricsGraphLePred48 H b 13 G) (hx : x ≤ H^[n] b) :
    coreArithmeticDef_1836 G x ≤ H^[n + 34] b := by
  unfold coreArithmeticDef_1836
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply hG | apply h.log_le_lem_14
    | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_6690 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    polynomialRingsDef_62 x y ≤ H^[n + 29] b := by
  unfold polynomialRingsDef_62
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_1476 h
    | apply core_arithmetic_le_lem_964 h | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_1014 {T : ℕ → ℕ} (hT : IsCombinatoricsGraphLePred48 H b 21 T) {C : ℕ → ℕ} (hC : IsCombinatoricsGraphLePred48 H b 37 C)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    polynomialRingsDef_484 T C x y ≤ H^[n + 109] b := by
  unfold polynomialRingsDef_484
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply hT | apply hC
    | apply core_arithmetic_le_lem_6690 h | apply core_arithmetic_le_lem_964 h | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_5980 (hx : x ≤ H^[n] b) :
    coreArithmeticDef_2446 x ≤ H^[n + 6] b := by
  unfold coreArithmeticDef_2446
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_1498 (hx : x ≤ H^[n] b) :
    coreArithmeticDef_934 x ≤ H^[n + 19] b := by
  unfold coreArithmeticDef_934
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_5980 h
    | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_4972 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    coreArithmeticDef_1594 x y ≤ H^[n + 27] b := by
  unfold coreArithmeticDef_1594
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_1498 h
    | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_4702 {T : ℕ → ℕ → ℕ} (hT : IsCombinatoricsGraphLePred38 H b 51 T) {k₁ : ℕ → ℕ → ℕ} (hk₁ : IsCombinatoricsGraphLePred38 H b 121 k₁)
    (hx : x ≤ H^[n] b) :
    polynomialRingsDef_972 T k₁ x ≤ H^[n + 180] b := by
  unfold polynomialRingsDef_972
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply hT | apply hk₁ | apply h.log_le_lem_14

theorem core_arithmetic_le_lem_2584 {C₀ : ℕ → ℕ} (hC₀ : IsCombinatoricsGraphLePred48 H b 28 C₀) {T : ℕ → ℕ → ℕ} (hT : IsCombinatoricsGraphLePred38 H b 48 T)
    {k₁ : ℕ → ℕ → ℕ} (hk₁ : IsCombinatoricsGraphLePred38 H b 118 k₁) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    polynomialRingsDef_360 C₀ T k₁ x y ≤ H^[n + 215] b := by
  unfold polynomialRingsDef_360
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply hC₀
    | apply hT | apply hk₁ | apply core_arithmetic_le_lem_4702 h | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_4692 {T : ℕ → ℕ → ℕ} (hT : IsCombinatoricsGraphLePred38 H b 45 T) {k₁ : ℕ → ℕ → ℕ} (hk₁ : IsCombinatoricsGraphLePred38 H b 115 k₁)
    {p₀ : ℕ → ℕ → ℕ} (hp₀ : IsCombinatoricsGraphLePred38 H b 6 p₀) {C₀ : ℕ → ℕ} (hC₀ : IsCombinatoricsGraphLePred48 H b 25 C₀) {p₁ : ℕ → ℕ}
    (hp₁ : IsCombinatoricsGraphLePred48 H b 6 p₁) {k' : ℕ → ℕ → ℕ} (hk' : IsCombinatoricsGraphLePred38 H b 33 k') (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    polynomialRingsDef_568 T k₁ p₀ C₀ p₁ k' x y ≤ H^[n + 846] b := by
  unfold polynomialRingsDef_568
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply hT
    | apply hk₁ | apply hp₀ | apply hC₀ | apply hp₁ | apply hk' | apply core_arithmetic_le_lem_4702 h
    | apply core_arithmetic_le_lem_2584 h | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_2014 {B : ℕ → ℕ} (hB : IsCombinatoricsGraphLePred48 H b 13 B) {T : ℕ → ℕ → ℕ} (hT : IsCombinatoricsGraphLePred38 H b 42 T)
    {k₁ : ℕ → ℕ → ℕ} (hk₁ : IsCombinatoricsGraphLePred38 H b 112 k₁) {p₀ : ℕ → ℕ → ℕ} (hp₀ : IsCombinatoricsGraphLePred38 H b 3 p₀) {C₀ : ℕ → ℕ}
    (hC₀ : IsCombinatoricsGraphLePred48 H b 22 C₀) {p₁ : ℕ → ℕ} (hp₁ : IsCombinatoricsGraphLePred48 H b 3 p₁) {k' : ℕ → ℕ → ℕ} (hk' : IsCombinatoricsGraphLePred38 H b 30 k')
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    polynomialRingsDef_1022 B T k₁ p₀ C₀ p₁ k' x y ≤ H^[n + 865] b := by
  unfold polynomialRingsDef_1022
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply hB
    | apply hT | apply hk₁ | apply hp₀ | apply hC₀ | apply hp₁ | apply hk' | apply core_arithmetic_le_lem_4692 h
    | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_6332 {B : ℕ → ℕ} (hB : IsCombinatoricsGraphLePred48 H b 10 B) {G : ℕ → ℕ} (hG : IsCombinatoricsGraphLePred48 H b 10 G)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    coreArithmeticDef_2232 B G x y ≤ H^[n + 868] b := by
  unfold coreArithmeticDef_2232
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply hB
    | apply hG | apply core_arithmetic_le_lem_2014 h | apply core_arithmetic_le_lem_1244 h
    | apply core_arithmetic_le_lem_3376 h | apply core_arithmetic_le_lem_1014 h | apply core_arithmetic_le_lem_3958 h
    | apply core_arithmetic_le_lem_1498 h | apply core_arithmetic_le_lem_4972 h

theorem core_arithmetic_le_lem_4838 {IsPrimeAbsMemPred : ℕ → ℕ} (h_le_hyp_1668 : IsCombinatoricsGraphLePred48 H b 148 IsPrimeAbsMemPred) {J₀ : ℕ → ℕ → ℕ} (hJ₀ : IsCombinatoricsGraphLePred38 H b 871 J₀)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    polynomialRingsDef_164 IsPrimeAbsMemPred J₀ x y ≤ H^[n + 1176] b := by
  unfold polynomialRingsDef_164
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h_le_hyp_1668 | apply hJ₀ | apply h.log_le_lem_14
    | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_390 {B : ℕ → ℕ} (hB : IsCombinatoricsGraphLePred48 H b 7 B) {G : ℕ → ℕ} (hG : IsCombinatoricsGraphLePred48 H b 7 G)
    {G₁ : ℕ → ℕ} (hG₁ : IsCombinatoricsGraphLePred48 H b 7 G₁) {G₂ : ℕ → ℕ} (hG₂ : IsCombinatoricsGraphLePred48 H b 7 G₂) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    coreArithmeticDef_2642 B G G₁ G₂ x y ≤ H^[n + 1179] b := by
  unfold coreArithmeticDef_2642
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | apply hB | apply hG | apply hG₁ | apply hG₂
    | apply core_arithmetic_le_lem_4838 h | apply core_arithmetic_le_lem_580 h | apply core_arithmetic_le_lem_3376 h
    | apply core_arithmetic_le_lem_6332 h

theorem core_arithmetic_le_lem_1074 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    computableDef_36 x y z ≤ H^[n + 140] b := by
  have step : ∀ c, polynomialRingsDef_764 c ≤ H^[6] c := fun c => by
    have hc : c ≤ H^[0] c := le_rfl
    unfold polynomialRingsDef_764
    repeat' with_reducible first
      | exact h.up hc (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8
      | apply h.artin_galois_le_of_nat_deg_lem
  refine h.up (h.core_arithmetic_le_lem_4228 6 (i := n + 5) (n := 20) (x := fun j => polynomialRingsDef_764^[j] (x + y + z + 2)) ?_ fun j _ => ?_)
    (by omega)
  · exact h.log_le_lem_14 (h.up (h.log_le_lem_14 (h.log_le_lem_14 hx hy) (h.up hz (by omega))) (by omega))
      (sum_le_lem_896 h (by decide) (by omega))
  · rw [Function.iterate_succ_apply']
    exact step _

theorem core_arithmetic_le_lem_1758 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (core_arithmetic_eq_lem_15176 : v ≤ H^[n] b) :
    IsPolynomialRingsLePred196 x y z u v ≤ H^[n + 31] b := by
  unfold IsPolynomialRingsLePred196
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_6050 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    coreArithmeticDef_544 x y ≤ H^[n + 36] b := by
  unfold coreArithmeticDef_544
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_1758 h
    | apply h.tensor_liouville_le_lem_8

end Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232

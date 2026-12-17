module
public import Proofs.Measure.MeasureExpLogDefs2
public import Proofs.Measure.MeasureLogNnrealLe5
public import Proofs.Measure.MeasureZmodExp9
public import Proofs.Measure.MeasureLogSqrt22

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs5455.AuxNs2853
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs4777

structure LogCardStruct3 (c₂ : ℝ) (c : ℕ) (Θ : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    (f : Λ → ℤ → ℕ) (e e' : ℕ → ℕ) (G : ℕ) (E ρ o ε lo U δ zc : ℝ) : Prop where
  aux_sym_1209 : 10 ^ 9 ≤ Θ
  aux_sym_2600 : m ≤ sc.n
  aux_sym_3054 : AuxNs6111 η f
  aux_sym_1246 : ∀ ℓ k, f ℓ k ≤ m
  aux_sym_2272 : ∀ s ≤ m, e s ≤ e' s
  aux_sym_3256 : e' 0 = e 0
  fld_2759 : Θ ^ c₂ ≤ 2 ^ G
  aux_sym_10411 : ∀ s < m, e s + G + 1 ≤ e (s + 1)
  floor : (m + 1) * Real.log 5 + c * Real.log sc.T ≤ ((e 0 : ℝ) - 1) * Real.log 2
  fld_2820 : ∀ s ≤ m, (m : ℝ) ^ 2 * e' s ≤ Θ
  fld_1432 : ρ ≤ Θ
  fld_807 : 0 ≤ E
  aux_sym_5133 : E ≤ Θ
  aux_sym_4997 : ε ≤ Θ ^ (-c₂)
  fld_2075 : 0 ≤ o
  aux_sym_3641 : o ≤ sc.T ^ (-(1 / 2 : ℝ)) / 2
  aux_sym_8345 : ∀ s ≤ m, Real.log (2 ^ e' s) ≤ sc.T ^ (1 / 2000 : ℝ)
  log_fld_40 : ∀ s ≤ m, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (2 ^ e s)
  aux_sym_4805 : 2 * sc.n * Real.log sc.Y + c * Real.log sc.T ≤ lo
  lo_le : lo ≤ 3 * Θ
  aux_sym_2393 : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)
  fld_2500 : 0 ≤ δ
  aux_sym_9825 : 2 * sc.T ^ (1 / 2000 : ℝ) + Θ ^ 3 ≤ U
  fld_1283 : 0 ≤ zc
  aux_sym_4154 : zc ≤ lo
  aux_sym_8401 : AuxNs2680 w sc h η m 0 (logDef_54 η) lo (U + 30 * Real.log sc.T) zc
  env : aux_sym_6649 c Θ sc h η (Fintype.card Λ * (m + 1))
  aux_sym_2731 : (Fintype.card Λ * (m + 1) : ℝ) * (4 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ)

def aux_sym_2703 (Θ : ℝ) : ℝ≥0 := (Θ ^ (-(10 : ℝ))).toNNReal
def aux_sym_3824 (aux_sym_9065 : ℕ) (Θ : ℝ) : ℕ := ⌈(Θ ^ 4) ^ aux_sym_9065 * Θ ^ 20⌉₊
def auxDef_2730 (h Θ : ℝ) : ℝ := 2 * h * Θ ^ 10
def aux_decl_425 (aux_sym_9065 : ℕ) (h Θ : ℝ) : ℝ≥0 := (auxDef_2730 h Θ / aux_sym_3824 aux_sym_9065 Θ).toNNReal
def aux_sym_9580 (k : ℕ) : Fin k → ℤ := fun v => (v : ℤ) + 1
def aux_sym_5761 (sc : AuxStruct286) (G k : ℕ) : ℝ := min (2 ^ G / (2 * k)) sc.T
def logSqrtDef_4 (J : ℝ) : ℝ := Real.sqrt (10 * Real.log J / J)

structure LogSqrtNnrealStruct2 (aux_sym_9065 aux_sym_2847 cS : ℕ) (c₁ Θ : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] (f : Λ → ℤ → ℕ) (e e' : ℕ → ℕ) (G : ℕ) (E ρ o ε lo U zc : ℝ) (L : List ℕ) : Prop where
  fld_278 : ExpLogSqrtStruct2 aux_sym_9065 (Θ ^ 4) w sc h η m f (aux_sym_2703 Θ) (aux_sym_9580 (aux_sym_3824 aux_sym_9065 Θ)) (aux_sym_3824 aux_sym_9065 Θ) (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))
    (logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))) (auxDef_2730 h Θ) (aux_decl_425 aux_sym_9065 h Θ) lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3)
    (sc.T ^ 2) (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) (o + sc.T⁻¹ / 4)
    (Θ ^ (-c₁) / 4)
  log_fld_8 : LogCardStruct aux_sym_2847 w sc h η m f lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3) (sc.T ^ 2)
    (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4)
  hG : 2 * (aux_sym_3824 aux_sym_9065 Θ : ℝ) * aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ) ≤ 2 ^ G
  aux_sym_3746 : 0 ≤ h
  fld_2681 : 0 < η
  aux_sym_3256 : 1 ≤ e 0
  aux_sym_7415 : ∀ α ≤ m, ((e 0 : ℝ) - 1) + 1 ≤ e α ∧ (e' α : ℝ) + 2 ≤ Θ + 2
  aux_sym_2818 : 1 / 2 + 2 * L.sum * (aux_sym_2703 Θ : ℝ) ≤ 1
  nnreal_sum_fld_3 : ((1 - 2 * L.sum * aux_sym_2703 Θ : ℝ≥0) : ℝ) = 1 - 2 * L.sum * (aux_sym_2703 Θ : ℝ)
  log_finset_fld : logCardSumDef_2 h η m f e E + h * Real.log 2 * (∑ s ∈ Finset.range (m + 1), auxDef_11608 η m f s * ((e' s : ℝ) - e s) +
      auxDef_11608 η m f m) + L.sum * logSqrtNnrealDef_3 aux_sym_9065 sc h η (Fintype.card (Λ × Fin (m + 1))) (aux_sym_3824 aux_sym_9065 Θ) (Θ ^ 4) (auxDef_2730 h Θ)
      (Θ ^ (-c₁) / 4) (logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))) (aux_decl_425 aux_sym_9065 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10
  log_sqrt_fld_2 : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4
  sum_fld_9 : o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (aux_decl_425 aux_sym_9065 h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹) ≤
    o + sc.T⁻¹ / 4
  sqrt_sum_fld : ε + L.sum * ((Θ ^ 4) ^ aux_sym_9065 * (Real.sqrt (logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
    L.length * o₁ sc ≤ Θ ^ (-c₁) / 4
  log_fld_20 : (Θ + 2) * Real.log 2 + (Real.log (aux_sym_3824 aux_sym_9065 Θ) + (70 + aux_sym_9065) * Real.log sc.T + 20 * Θ ^ 4) +
    (lo + (aux_sym_2847 + 30) * Real.log sc.T) + (L.sum * (Real.log (aux_sym_3824 aux_sym_9065 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) ≤ U
  aux_sym_3481 : 0 ≤ logCardSumDef_2 h η m f e E
  aux_sym_5069 : 0 ≤ logSqrtNnrealDef_3 aux_sym_9065 sc h η (Fintype.card (Λ × Fin (m + 1))) (aux_sym_3824 aux_sym_9065 Θ) (Θ ^ 4) (auxDef_2730 h Θ) (Θ ^ (-c₁) / 4)
      (logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))) (aux_decl_425 aux_sym_9065 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) ∧
    0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ∧
    0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) ∧ 0 ≤ (sc.T ^ 2)⁻¹ ∧
    0 ≤ 100 * (sc.T ^ 2)⁻¹ + 30 / (aux_decl_425 aux_sym_9065 h Θ : ℝ) ∧ 0 ≤ 2 * (sc.T ^ 2)⁻¹ ∧
    0 ≤ (Θ ^ 4) ^ aux_sym_9065 * (Real.sqrt (logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc ∧ 0 ≤ o₁ sc ∧
    0 ≤ Real.log (aux_sym_3824 aux_sym_9065 Θ) + 50 * Real.log sc.T ∧ 0 ≤ 10 * Real.log sc.T ∧
    0 ≤ Real.log (aux_sym_3824 aux_sym_9065 Θ) + (70 + aux_sym_9065) * Real.log sc.T + 20 * Θ ^ 4 ∧ 0 ≤ lo + (aux_sym_2847 + 30) * Real.log sc.T
  fld_905 : ∀ α, (auxDef_4878 m f α).AuxNs149 m 0 (logDef_54 η)
  nnreal_sum_fld : ∀ α, (nnrealDef_179 (1 - 2 * L.sum * aux_sym_2703 Θ : ℝ≥0) (auxDef_4878 m f) α).AuxNs149 m 0 (logDef_54 η)
  log_fld_31 : ∀ s ≤ m, zc ≤ Real.log (2 ^ e' s)
  aux_sym_6386 : ∀ s ≤ m, Real.log (2 ^ e' s) ≤ (Θ + 2) * Real.log 2 + 1
  aux_sym_2186 : ∀ s ≤ m, Real.log (2 ^ e' s) + 30 * Real.log sc.T ≤
    U - (L.sum * (Real.log (aux_sym_3824 aux_sym_9065 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))
  log_fld_66 : lo + (cS + 30) * Real.log sc.T ≤
    U - (L.sum * (Real.log (aux_sym_3824 aux_sym_9065 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))
  aux_sym_7876 : logCardSumDef_2 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), auxDef_11608 η m f s * ((e' s : ℝ) - e s) +
      L.sum * logSqrtNnrealDef_3 aux_sym_9065 sc h η (Fintype.card (Λ × Fin (m + 1))) (aux_sym_3824 aux_sym_9065 Θ) (Θ ^ 4) (auxDef_2730 h Θ) (Θ ^ (-c₁) / 4)
        (logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))) (aux_decl_425 aux_sym_9065 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10
  nnreal_sum_fld_2 : ∀ κ : ℝ≥0, (κ : ℝ) * (1 - 2 * L.sum * aux_sym_2703 Θ) = 1 →
    (κ : ℝ) ≤ sc.T ^ 2 ∧ 1 ≤ (κ : ℝ) ∧ sc.e ≤ (sc.T ^ cS)⁻¹ ∧
    (κ * (logCardSumDef_2 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), auxDef_11608 η m f s * ((e' s : ℝ) - e s) +
      L.sum * logSqrtNnrealDef_3 aux_sym_9065 sc h η (Fintype.card (Λ × Fin (m + 1))) (aux_sym_3824 aux_sym_9065 Θ) (Θ ^ 4) (auxDef_2730 h Θ) (Θ ^ (-c₁) / 4)
        (logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))) (aux_decl_425 aux_sym_9065 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3))) + (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ≤
      logCardSumDef_2 h η m f e' (E + 1 / Θ)) ∧
    (κ * (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹) + (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)) ∧
    (κ * (o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (aux_decl_425 aux_sym_9065 h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹)) +
      (sc.T ^ 2)⁻¹ ≤ 2 * o + sc.T⁻¹) ∧
    (κ * (ε + L.sum * ((Θ ^ 4) ^ aux_sym_9065 * (Real.sqrt (logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
      L.length * o₁ sc) + o₁ sc ≤ Θ ^ (-c₁)) ∧
    (U - Θ ^ 3 ≤ U - (L.sum * (Real.log (aux_sym_3824 aux_sym_9065 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) -
      10 * Real.log sc.T) ∧
    ∀ δ : ℝ, 0 ≤ δ → κ * (δ + L.sum * (100 * (o + sc.T⁻¹ / 4) + 5 * o₁ sc + 100 / (aux_decl_425 aux_sym_9065 h Θ : ℝ) +
      Θ ^ 4 * Real.sqrt η) + L.length * o₁ sc) + o₁ sc ≤ 2 * δ + Θ ^ 6 * (o + o₁ sc + Real.sqrt η)

end aux_sym_10207.AuxNs5455.AuxNs2853

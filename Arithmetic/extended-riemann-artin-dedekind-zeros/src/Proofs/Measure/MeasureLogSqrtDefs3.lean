module
public import Proofs.Measure.MeasureExpLogDefs2
public import Proofs.Measure.MeasureLogNnrealLe5
public import Proofs.Measure.MeasureZmodExp9
public import Proofs.Measure.MeasureLogSqrt22
public import Proofs.Measure.MeasureExpLogLe19
public import Proofs.Measure.MeasureLogSqrtLe
public import Proofs.Measure.MeasureLogSqrtLe10
public import Proofs.Measure.MeasureLogNnrealEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs5455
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

theorem finset_list_le_lem_3 (aux_sym_9065 aux_sym_2847 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * aux_sym_9065 + 20 : ℝ) ≤ c₁) : ∃ (c₂ : ℝ) (c : ℕ), ∀ {Θ : ℝ} {w : AuxNs1686} {sc : AuxStruct286} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ},
    1 ≤ m → LogCardStruct3 c₂ c Θ w sc h η m f e e' G E ρ o ε lo U δ zc → (∀ S ∈ L, 1 ≤ S ∧ S ≤ m) →
    L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s) →
    LogSqrtNnrealStruct2 aux_sym_9065 aux_sym_2847 cS c₁ Θ w sc h η m f e e' G E ρ o ε lo U zc L := by
  refine ⟨(AuxNs2853.aux_decl_994 aux_sym_9065 aux_sym_2847 cS c₁ : ℝ), AuxNs2853.aux_decl_994 aux_sym_9065 aux_sym_2847 cS c₁, ?_⟩
  intro Θ w sc h η m Λ _ _ _ f e e' G E ρ o ε lo U δ zc L hm H hL hN
  have H' : AuxNs2853.LogCardStruct3 (AuxNs2853.aux_decl_994 aux_sym_9065 aux_sym_2847 cS c₁ : ℝ) (AuxNs2853.aux_decl_994 aux_sym_9065 aux_sym_2847 cS c₁) Θ w sc h η m f e e' G
      E ρ o ε lo U δ zc :=
    ⟨LogCardStruct3.aux_sym_1209 H, LogCardStruct3.aux_sym_2600 H, LogCardStruct3.aux_sym_3054 H, LogCardStruct3.aux_sym_1246 H, LogCardStruct3.aux_sym_2272 H,
      LogCardStruct3.aux_sym_3256 H, LogCardStruct3.fld_2759 H, LogCardStruct3.aux_sym_10411 H, LogCardStruct3.floor H, LogCardStruct3.fld_2820 H,
      LogCardStruct3.fld_1432 H, LogCardStruct3.fld_807 H, LogCardStruct3.aux_sym_5133 H, LogCardStruct3.aux_sym_4997 H, LogCardStruct3.fld_2075 H,
      LogCardStruct3.aux_sym_3641 H, LogCardStruct3.aux_sym_8345 H, LogCardStruct3.log_fld_40 H, LogCardStruct3.aux_sym_4805 H, LogCardStruct3.lo_le H,
      LogCardStruct3.aux_sym_2393 H, LogCardStruct3.fld_2500 H, LogCardStruct3.aux_sym_9825 H, LogCardStruct3.fld_1283 H, LogCardStruct3.aux_sym_4154 H,
      LogCardStruct3.aux_sym_8401 H, LogCardStruct3.env H, LogCardStruct3.aux_sym_2731 H⟩
  have hc : 10 ^ 6 * (aux_sym_9065 + aux_sym_2847 + cS + ⌈c₁⌉₊ + 1) ≤ AuxNs2853.aux_decl_994 aux_sym_9065 aux_sym_2847 cS c₁ := le_rfl
  have hc' : 10 ^ 6 * (aux_sym_9065 + 1) ≤ AuxNs2853.aux_decl_994 aux_sym_9065 aux_sym_2847 cS c₁ :=
    le_trans (Nat.mul_le_mul_left (10 ^ 6) (by omega)) hc
  have F := AuxNs2853.card_sum_of_finset_lem aux_sym_9065 _ hc' hm H' hL hN
  obtain ⟨hG, hD, hR, hO, hE, hU, hD0, hK, hD1, h_step_51167, h_step_15378⟩ :=
    AuxNs2853.log_sqrt_le_of_list_lem aux_sym_9065 aux_sym_2847 cS c₁ hc₁ _ hc hm H' hL hN F
  obtain ⟨h_step_54397, h_step_2957⟩ := AuxNs2853.log_sqrt_of_finset_lem aux_sym_9065 aux_sym_2847 cS c₁ hc₁ _ hc hm H' hL hN F
  have aux_sym_3318 := AuxNs2853.log_sqrt_le_of_list_lem_3 aux_sym_9065 aux_sym_2847 cS c₁ hc₁ _ hc hm H' hL hN F
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)).trans F.aux_sym_5686
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_24167 : (8 : ℝ) ≤ Θ := le_trans (by norm_num) F.aux_sym_1209
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have h_step_11388 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hθ : (aux_sym_2703 Θ : ℝ) = (Θ ^ 10)⁻¹ := by
    unfold aux_sym_2703
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg h_step_23845.le _), Real.rpow_neg h_step_23845.le,
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h_step_11765 : 8 * Θ ≤ Θ ^ 10 := by
    have h_step_256 : 8 ≤ Θ ^ 9 := h_step_24167.trans (le_self_pow₀ (by linarith) (by norm_num))
    calc 8 * Θ ≤ Θ ^ 9 * Θ := mul_le_mul_of_nonneg_right h_step_256 h_step_23845.le
      _ = Θ ^ 10 := by ring
  have h_step_47427 : 2 * (L.sum : ℝ) * (aux_sym_2703 Θ : ℝ) ≤ 1 / 2 := by
    rw [hθ, ← div_eq_mul_inv, div_le_iff₀ (pow_pos h_step_23845 10)]
    linarith [F.aux_sym_9794]
  have hcoe : ((2 * (L.sum : ℝ≥0) * aux_sym_2703 Θ : ℝ≥0) : ℝ) = 2 * (L.sum : ℝ) * (aux_sym_2703 Θ : ℝ) := by
    simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
  have hle : 2 * (L.sum : ℝ≥0) * aux_sym_2703 Θ ≤ 1 := by
    rw [← NNReal.coe_le_coe, hcoe, NNReal.coe_one]
    linarith
  have aux_sym_3753 : nnrealDef_179 (1 : ℝ≥0) (auxDef_4878 m f) = auxDef_4878 m f := by
    funext β j k
    simp [nnrealDef_179]
  refine
    { fld_278 := h_step_54397
      log_fld_8 := h_step_2957
      hG := hG
      aux_sym_3746 := ?_
      fld_2681 := F.fld_2681
      aux_sym_3256 := F.fld_2464
      aux_sym_7415 := ?_
      aux_sym_2818 := by linarith
      nnreal_sum_fld_3 := by rw [NNReal.coe_sub hle, hcoe, NNReal.coe_one]
      log_finset_fld := hD
      log_sqrt_fld_2 := hR
      sum_fld_9 := hO
      sqrt_sum_fld := hE
      log_fld_20 := hU
      aux_sym_3481 := hD0
      aux_sym_5069 := hK
      fld_905 := fun α => by
        simpa [aux_sym_3753] using MeasureLogNs12.of_nnreal_lem_13 F.fld_2681 (A := 1) le_rfl H.aux_sym_3054 H.aux_sym_1246 α
      nnreal_sum_fld := fun α => MeasureLogNs12.of_nnreal_lem_13 F.fld_2681 tsub_le_self H.aux_sym_3054 H.aux_sym_1246 α
      log_fld_31 := ?_
      aux_sym_6386 := ?_
      aux_sym_2186 := h_step_51167
      log_fld_66 := h_step_15378
      aux_sym_7876 := hD1
      nnreal_sum_fld_2 := aux_sym_3318 }
  · have h0 := F.T_pow 0 (Nat.zero_le _)
    rw [pow_zero] at h0
    linarith
  · intro α hα
    have h1 : (e 0 : ℝ) ≤ e α := by exact_mod_cast (F.aux_sym_3812 α hα).1
    have h2 := F.fld_2820 α hα
    constructor
    · linarith
    · linarith
  · intro s hs
    have h1 := H.log_fld_40 s hs
    have h2 : Real.log (2 ^ e s) ≤ Real.log (2 ^ e' s) :=
      Real.log_le_log (by positivity) (pow_le_pow_right₀ (by norm_num) (F.aux_sym_3812 s hs).2)
    have h3 : 0 ≤ (AuxNs2853.aux_decl_994 aux_sym_9065 aux_sym_2847 cS c₁ : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_step_8625
    linarith
  · intro s hs
    rw [Real.log_pow]
    have h1 := mul_le_mul_of_nonneg_right (F.fld_2820 s hs) h_step_11388.le
    linarith

end aux_sym_10207.AuxNs5455

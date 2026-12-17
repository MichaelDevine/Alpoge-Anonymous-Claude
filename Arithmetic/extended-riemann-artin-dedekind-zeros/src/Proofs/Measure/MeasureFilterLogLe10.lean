module

public import Proofs.Measure.MeasureFilterExp5
public import Proofs.Measure.MeasurableMeasureIntegrableLe37
public import Proofs.Measure.MeasureFilterLogLe4
public import Proofs.Measure.MeasureFilterNnrealLe11
public import Proofs.Measure.MeasureZmodFilter27
public import Proofs.Measure.MeasureFilterDistLe20
public import Proofs.Measure.MeasureFilterDistEq11
public import Proofs.Measure.MeasureDistNnreal2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs4867

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem aux_le_lem_4769 {Θ T : ℝ} (hΘ : 1 ≤ Θ) (h : Θ ^ 10000 ≤ T) : Θ ^ 5 ≤ T ^ (1 / 2000 : ℝ) := by
  have h0 : 0 ≤ Θ ^ 10000 := by positivity
  have e : (Θ ^ 10000) ^ (1 / 2000 : ℝ) = Θ ^ 5 := by
    rw [← Real.rpow_natCast Θ 10000, ← Real.rpow_mul (by linarith),
      show ((10000 : ℕ) : ℝ) * (1 / 2000) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [← e]
  exact Real.rpow_le_rpow h0 h (by norm_num)

theorem aux_le_lem_3603 {Θ : ℝ} (hΘ : 4 ≤ Θ) : Θ * (Θ + 1) * (1 + Θ ^ 2) ≤ Θ ^ 5 := by
  have aux_sym_8407 : Θ + 1 ≤ 2 * Θ := by linarith
  have aux_sym_6691 : 1 + Θ ^ 2 ≤ 2 * Θ ^ 2 := by nlinarith
  have h_step_23845 : 0 ≤ Θ := by linarith
  calc Θ * (Θ + 1) * (1 + Θ ^ 2) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := by gcongr
    _ = 4 * Θ ^ 4 := by ring
    _ ≤ Θ * Θ ^ 4 := by gcongr
    _ = Θ ^ 5 := by ring

theorem aux_le_lem_10279 (v : AuxNs269) : (aux_sym_4323 v : ℝ) ≤ 4 := by
  cases v with
  | none => simp [aux_sym_4323]
  | some a => simp [aux_sym_4323]; norm_num

theorem aux_eq_lem_11810 (i : Fin 3) :
    aux_sym_1160 i = some (-1) ∨ aux_sym_1160 i = some (-2) ∨ aux_sym_1160 i = none := by
  fin_cases i <;> simp [aux_sym_1160]

theorem log_card_le_of_finset_lem_6 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (hinj : Function.Injective (finsetDef_400 𝓔 N))
    {aux_sym_2776 Θ : ℝ} (h_step_15686 : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) (aux_sym_5417 : Real.log aux_sym_2776 ≤ Θ ^ 2) (hΘ : 4 ≤ Θ)
    (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) :
    Real.log (Fintype.card (aux_sym_8954 𝓔 N)) ≤ (2 * Θ ^ 2) ^ 2 := by
  set aux_sym_7723 : ℝ := max aux_sym_2776 1 with h_step_4125
  have h1 : (1 : ℝ) ≤ aux_sym_7723 := le_max_right _ _
  have hc := aux_sym_10207.AuxNs5264.card_le_of_finset_lem_6 𝓔 hinj (aux_sym_2776 := aux_sym_7723) (fun x α => (h_step_15686 x α).trans (le_max_left _ _))
    (by linarith)
  have h_step_1741 : Real.log aux_sym_7723 ≤ Θ ^ 2 := by
    rcases le_total aux_sym_2776 1 with h | h
    · rw [h_step_4125, max_eq_right h, Real.log_one]; positivity
    · rw [h_step_4125, max_eq_left h]; exact aux_sym_5417
  have h_step_27671 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have h_step_17757 : Real.log (2 * aux_sym_7723 + 1) ≤ 2 + Θ ^ 2 := by
    have a : Real.log (2 * aux_sym_7723 + 1) ≤ Real.log (3 * aux_sym_7723) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at a
    linarith
  have hpos : 0 ≤ Real.log (2 * aux_sym_7723 + 1) := Real.log_nonneg (by linarith)
  have h_step_24126 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have h_step_34892 : Θ * (Θ + 1) * (2 + Θ ^ 2) ≤ (2 * Θ ^ 2) ^ 2 := by
    have aux_sym_8407 : Θ + 1 ≤ 2 * Θ := by linarith
    have aux_sym_6691 : 2 + Θ ^ 2 ≤ 2 * Θ ^ 2 := by nlinarith
    have h_step_23845 : 0 ≤ Θ := by linarith
    calc Θ * (Θ + 1) * (2 + Θ ^ 2) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := by gcongr
      _ = (2 * Θ ^ 2) ^ 2 := by ring
  have hlc : Real.log (Fintype.card (aux_sym_8954 𝓔 N)) ≤ (κ * (m + 1) : ℝ) * Real.log (2 * aux_sym_7723 + 1) := by
    rcases Nat.eq_zero_or_pos (Fintype.card (aux_sym_8954 𝓔 N)) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · have := Real.log_le_log (by exact_mod_cast h0) hc
      rw [Real.log_pow] at this
      push_cast at this
      exact this
  calc Real.log (Fintype.card (aux_sym_8954 𝓔 N)) ≤ (κ * (m + 1) : ℝ) * Real.log (2 * aux_sym_7723 + 1) := hlc
    _ ≤ Θ * (Θ + 1) * (2 + Θ ^ 2) := mul_le_mul h_step_24126 h_step_17757 hpos (by positivity)
    _ ≤ (2 * Θ ^ 2) ^ 2 := h_step_34892

theorem le_of_log_finset_lem_2 {w : aux_sym_9833.AuxNs1686} {κ m N : ℕ} [NeZero N] (𝓔 : Finset (AuxStruct196 κ m → ℤ))
    (hinj : Function.Injective (finsetDef_400 𝓔 N)) {aux_sym_2776 Θ : ℝ} (h_step_15686 : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776)
    (aux_sym_5417 : Real.log aux_sym_2776 ≤ Θ ^ 2) (hΘ : 4 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (v : AuxNs269)
    (X : aux_sym_1797 → aux_sym_8954 𝓔 N) (hX : AuxNs2909 X) :
    aux_sym_2804 ((auxDef_66 (w := w) m v (finsetDef_400 𝓔 N)).Y X) ≤ 2 * Θ ^ 3 := by
  refine (aux_sym_10207.AuxNs5264.log_card_le_lem_88 v (finsetDef_400 𝓔 N) X hX).trans ?_
  have hs : √(Real.log (Fintype.card (aux_sym_8954 𝓔 N))) ≤ 2 * Θ ^ 2 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 * Θ ^ 2 by positivity)]
    exact Real.sqrt_le_sqrt (log_card_le_of_finset_lem_6 𝓔 hinj h_step_15686 aux_sym_5417 hΘ hκ hm)
  calc (m : ℝ) * √(Real.log (Fintype.card (aux_sym_8954 𝓔 N))) ≤ Θ * (2 * Θ ^ 2) :=
        mul_le_mul hm hs (Real.sqrt_nonneg _) (by linarith)
    _ = 2 * Θ ^ 3 := by ring

theorem le_of_nnreal_lem_200 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {ϖ : ℝ≥0} (hϖ : 1 ≤ (ϖ : ℝ)) (R : ℕ) (θ : ℝ≥0)
    (z : AuxNs269 → AuxStruct302 w Γ) {F : ℝ} (hF : 0 ≤ F) (hz : ∀ v (X : aux_sym_1797 → Γ), AuxNs2909 X → aux_sym_2804 ((z v).Y X) ≤ F) :
    AuxNs207.aux_sym_1607 (AuxNs207.aux_sym_1960 θ (nnrealDef_221 ϖ R z)) ≤ 12 * F + 72 := by
  by_cases hX : ∃ X : aux_sym_1797 → Γ, AuxNs2909 X
  · obtain ⟨X, h_step_45997⟩ := hX
    rw [AuxNs207.aux_eq_lem_14495 _ X h_step_45997]
    have h_step_47700 : 0 < ϖ := by rw [← NNReal.coe_pos]; linarith
    have h1 := aux_sym_10207.AuxNs5264.le_of_nnreal_lem_192 (w := w) θ h_step_45997.1 ((nnrealDef_221 ϖ R z).fix X h_step_45997)
    have h2 := aux_sym_10207.AuxNs5264.le_of_nnreal_lem_141 h_step_47700 R z hz X h_step_45997
    have h3 : 2 / (ϖ : ℝ) ≤ 2 := div_le_self (by norm_num) hϖ
    have h4 : 22 / (ϖ : ℝ) ≤ 22 := div_le_self (by norm_num) hϖ
    exact h1.trans (by linarith)
  · unfold AuxNs207.aux_sym_1607
    rw [dif_neg hX]
    linarith

end aux_sym_10207.Filter.AuxNs4867

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

theorem log_nnreal_le_lem_11 (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : AuxStruct286, aux_sym_6649 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], AuxNs3837 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ i, aux_sym_2776 * (g.β * sc.T) ^ c ≤ Q' i) →
    ∀ K : ∀ i, w.AuxNs3805 sc' (Q' i) (Cone.auxDef_5939 sc'.n ((auxDef_568 g i₀ kl aux_sym_2565).indicator fun _ => (1 : ℝ≥0))),
      Le (zmodFinsetDef_12 (𝓔 := 𝓔) (N := N) (Q := Q') 1) (nnrealDef_97 (κ := κ) ϖ R' K) (aux_sym_2578 (w := w) 𝓔 N ϖ R) (Θ ^ C * aux_sym_7357.aux_decl_302 sc 5) ∧
        AuxNs207.aux_sym_1607 (nnrealDef_97 (κ := κ) ϖ R' K) ≤ Θ ^ C ∧ AuxNs207.aux_sym_1607 (aux_sym_2578 (w := w) 𝓔 N ϖ R) ≤ Θ ^ C := by
  obtain ⟨c0, h0⟩ := log_finset_le_lem_21
  obtain ⟨ch, hh⟩ := aux_sym_10207.Filter.MeasureZmodNs.nnreal_le_lem_88
  refine ⟨8, c0 + ch + 10000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 h_step_15686 h_step_33487 R hR1 h_step_2433 R' h_step_17547 h_step_3500 sc' h_step_42058 hω hT hG hn
    Q' _ h_step_43154 h_step_42729 h_step_36342 K
  have hΘ : (100 : ℝ) ≤ Θ := hS.aux_sym_1209
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.fld_1062) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.fld_2473
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_7601 : Θ ^ 10000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_step_36657 (by omega)) hS.fld_748
  have h_step_40450 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ h_step_36657 (by omega)) hS.fld_748
  have h_step_36546 : (250 : ℝ) ≤ sc.T := by nlinarith
  have hβ : sc.T ^ (c0 + ch + 10000) ≤ g.β := hE.aux_sym_7415.2.2.2.1
  have aux_sym_10464 : sc.T ^ 2 ≤ sc.T ^ (c0 + ch + 10000) := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_14753 : (2 / 5 : ℝ) * g.β ≤ ϖ := by
    rw [hS.exp_fld_16]
    have := le_mul_of_one_le_right g.fld_2271.le
      (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg i₀) g.fld_2681.le))
    linarith
  have h_step_3930 : 100 * sc.T ≤ (ϖ : ℝ) := by
    have : 250 * sc.T ≤ sc.T ^ 2 := by rw [sq]; nlinarith
    linarith
  have h_step_47700 : (0 : ℝ) < ϖ := by linarith
  have h_step_2318 : 0 < ϖ := by rw [← NNReal.coe_pos]; exact h_step_47700
  have h_step_44170 : (1 : ℝ) ≤ ϖ := by linarith
  have h_step_1806 : ∀ k, aux_sym_7357.aux_decl_302 sc' k = aux_sym_7357.aux_decl_302 sc k := fun k => by unfold aux_sym_7357.aux_decl_302; rw [hT]
  have h_step_45884 : 1 ≤ g.β * sc.T := hE.aux_le_lem_4673
  have h_step_24126 : (κ : ℝ) * (m + 1) * (1 + Real.log aux_sym_2776) ≤ sc'.T ^ (1 / 2000 : ℝ) := by
    rw [hT]
    have a0 : (0 : ℝ) ≤ κ * (m + 1) := by positivity
    have a2 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
    calc (κ : ℝ) * (m + 1) * (1 + Real.log aux_sym_2776) ≤ κ * (m + 1) * (1 + Θ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) a0
      _ ≤ Θ * (Θ + 1) * (1 + Θ ^ 2) := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ ≤ Θ ^ 5 := AuxNs4867.aux_le_lem_3603 (by linarith)
      _ ≤ sc.T ^ (1 / 2000 : ℝ) := AuxNs4867.aux_le_lem_4769 h_step_36657 aux_sym_7601
  have h_step_28582 : AuxNs3837 ((g.β * sc'.T) ^ c0) Q' := by
    rw [hT]; exact h_step_43154.mono (pow_le_pow_right₀ h_step_45884 (by omega))
  have h_step_46413 : ∀ i, Real.log (Q' i) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun i => by rw [hT]; exact h_step_42729 i
  have hb : |((1 : ℤ) : ℝ)| * aux_sym_2776 * (g.β * sc'.T) ^ c0 ≤ Q' (Fin.last m) := by
    rw [hT, Int.cast_one, abs_one, one_mul]
    have hq := h_step_36342 (Fin.last m)
    rcases le_total 0 aux_sym_2776 with h | h
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_45884 (by omega)) h) hq
    · nlinarith [pow_nonneg (show (0 : ℝ) ≤ g.β * sc.T by linarith) c0,
        (Nat.cast_nonneg (Q' (Fin.last m)) : (0 : ℝ) ≤ (Q' (Fin.last m) : ℝ))]
  have h_step_36575 : ∀ i : Fin 3, Le (zmodFinsetDef_12 (𝓔 := 𝓔) (N := N) (Q := Q') 1)
      (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (nnrealDef_22 (κ := κ) K (aux_sym_1160 i)))
      (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (auxDef_66 (w := w) m (aux_sym_1160 i) (finsetDef_400 𝓔 N))) (4 * aux_sym_7357.aux_decl_302 sc 5) := by
    intro i
    have h := h0 w sc' g (h_step_42058.mono (by omega)) 𝓔 aux_sym_2776 h_step_15686 h_step_24126 Q' h_step_28582 h_step_46413 1 hb sc'.n
      (auxDef_568 g i₀ kl aux_sym_2565) K (aux_sym_1160 i) (AuxNs4867.aux_eq_lem_11810 i)
    rw [h_step_1806] at h
    exact Le.aux_sym_224 (AuxNs207.aux_lem_6993 h _)
      (mul_le_mul_of_nonneg_right (AuxNs4867.aux_le_lem_10279 _) (aux_sym_4207 sc 5))
  have hξ : ∀ i : Fin 3, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (nnrealDef_22 (κ := κ) K (aux_sym_1160 i))) (R' / ϖ)
      (aux_sym_7357.aux_decl_302 sc 2) := by
    intro i
    have h := hh w sc' g (h_step_42058.mono (by omega)) Θ hΘ
      (by rw [hT]; exact le_trans (pow_le_pow_right₀ h_step_36657 (by omega)) hS.fld_748)
      κ m hS.fld_1701 hm hκ ϖ R' (by rw [hT]; linarith) (by rw [hG]; exact h_step_17547) Q' _ K (aux_sym_1160 i)
    rwa [h_step_1806] at h
  have hy : ∀ i : Fin 3, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (auxDef_66 (w := w) m (aux_sym_1160 i) (finsetDef_400 𝓔 N)))
      (R / ϖ) (aux_sym_7357.aux_decl_302 sc 2) := by
    intro i
    have h := aux_sym_10207.AuxNs1162.of_log_nnreal_lem (w := w) (by omega) hS hinj h_step_15686 h_step_33487 hR1 h_step_47700 hT (aux_sym_1160 i)
    rwa [h_step_1806] at h
  have h_step_25907 := AuxNs207.of_nnreal_lem_162 aux_sym_11033 aux_sym_10207.AuxNs5264.aux_lem_11541 (by norm_num) h_step_2318
    (ξ := fun i => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (nnrealDef_22 (κ := κ) K (aux_sym_1160 i)))
    (y := fun i => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (auxDef_66 (w := w) m (aux_sym_1160 i) (finsetDef_400 𝓔 N))) h_step_36575 hξ hy
  have hfin := AuxNs207.of_nnreal_lem_453 (AuxNs207.aux_lem_6993 h_step_25907 3) (5 * m)
  have hδ : ((3 : ℝ≥0) : ℝ) * (4 * aux_sym_7357.aux_decl_302 sc 5 + 20 * aux_sym_7357.aux_decl_302 sc 2 + 100 / (ϖ : ℝ)) ≤
      Θ ^ 8 * aux_sym_7357.aux_decl_302 sc 5 := by
    have e2 : aux_sym_7357.aux_decl_302 sc 2 ≤ aux_sym_7357.aux_decl_302 sc 5 :=
      ((aux_le_lem_3757 sc 2).trans (aux_le_lem_3757 sc 3)).trans (aux_le_lem_3757 sc 4)
    have e0 := aux_sym_4207 sc 5
    have einv : 1 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 5 := by
      unfold aux_sym_7357.aux_decl_302
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    have h_step_3268 : 100 / (ϖ : ℝ) ≤ 1 / sc.T := by
      rw [div_le_div_iff₀ h_step_47700 aux_sym_4786]; linarith
    have h_step_54583 : (75 : ℝ) ≤ Θ ^ 8 := le_trans (by linarith) (le_self_pow₀ h_step_36657 (by norm_num))
    push_cast
    nlinarith
  have h_step_35936 : Le (zmodFinsetDef_12 (𝓔 := 𝓔) (N := N) (Q := Q') 1) (nnrealDef_97 (κ := κ) ϖ R' K) (aux_sym_2578 (w := w) 𝓔 N ϖ R)
      (Θ ^ 8 * aux_sym_7357.aux_decl_302 sc 5) := Le.aux_sym_224 hfin hδ
  have h_step_11874 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ h_step_36657
  have h_step_7507 : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
  have h_step_24167 : Θ ^ 8 = Θ ^ 3 * Θ ^ 5 := by ring
  have h_step_28098 : Θ ^ 3 ≤ Θ ^ 5 := pow_le_pow_right₀ h_step_36657 (by norm_num)
  have hk := mul_le_mul_of_nonneg_right h_step_7507 (by positivity : (0 : ℝ) ≤ Θ ^ 5)
  have h_step_16964 : AuxNs207.aux_sym_1607 (nnrealDef_97 (κ := κ) ϖ R' K) ≤ Θ ^ 8 := by
    refine (AuxNs4867.le_of_nnreal_lem_200 h_step_44170 R' (5 * m) (fun v => nnrealDef_22 (κ := κ) K v) (F := Θ ^ 5)
      (by positivity) (fun v X hX => AuxNs4867.le_of_nnreal_indicator_lem hS h_step_42058.aux_sym_4140 hn K v X hX)).trans ?_
    rw [h_step_24167]; norm_num at hk; linarith
  have h_step_13830 : AuxNs207.aux_sym_1607 (aux_sym_2578 (w := w) 𝓔 N ϖ R) ≤ Θ ^ 8 := by
    refine (AuxNs4867.le_of_nnreal_lem_200 h_step_44170 R (5 * m) (fun v => auxDef_66 (w := w) m v (finsetDef_400 𝓔 N))
      (F := 2 * Θ ^ 3) (by positivity)
      (fun v X hX => AuxNs4867.le_of_log_finset_lem_2 𝓔 hinj h_step_15686 h_step_33487 (by linarith) hκ hm v X hX)).trans ?_
    rw [h_step_24167]; norm_num at hk; linarith
  exact ⟨h_step_35936, h_step_16964, h_step_13830⟩

end aux_sym_10207.Filter

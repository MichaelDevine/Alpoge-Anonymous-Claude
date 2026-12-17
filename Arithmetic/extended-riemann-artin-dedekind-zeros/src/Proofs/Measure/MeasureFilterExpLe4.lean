module

public import Proofs.Measure.MeasureFilterExp5
public import Proofs.Polynomial.PolyMatrixDet56
public import Proofs.Measure.MeasureZmodFilter20
public import Proofs.Measure.MeasureZmodFilterEq6
public import Proofs.Measure.MeasureFilterLog9
public import Proofs.Measure.MeasurableMeasureFilterEq11
public import Proofs.Measure.MeasureFilterNnrealLe11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs6427

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

set_option maxHeartbeats 800000 in
theorem log_le_lem_875 {Θ T G N : ℝ} (hΘ : 100 ≤ Θ) (hT : Θ ^ 40 ≤ T) (h_step_41943 : T ≤ G) (hN1 : 1 ≤ N)
    (hN : N ≤ 3 * Θ ^ 2) :
    2 * (N * (1 * G + 2)) ≤ G ^ 2 ∧
      N * (1 * G) + 2000 * N * (N * (1 * G + 2)) * Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹)) ≤ G ^ 2 ∧
      20 * N * (1 * T⁻¹) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) := by
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have h_step_8675 : (0 : ℝ) < Θ ^ 2 := by positivity
  have h_step_41701 : Θ ^ 20 * Θ ^ 20 = Θ ^ 40 := by ring
  have h_step_7507 : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 3
    norm_num at this ⊢; linarith
  have h7 : Θ ^ 7 ≤ Θ ^ 20 := pow_le_pow_right₀ h_step_36657 (by norm_num)
  have h_step_54742 : Θ ^ 2 * Θ ^ 3 ≤ Θ ^ 7 := by
    have : Θ ^ 2 * Θ ^ 3 = Θ ^ 5 := by ring
    rw [this]; exact pow_le_pow_right₀ h_step_36657 (by norm_num)
  have h_step_17217 : Θ ^ 4 * Θ ^ 3 = Θ ^ 7 := by ring
  have h_step_9644 : Θ ^ 20 ≤ Θ ^ 40 := pow_le_pow_right₀ h_step_36657 (by norm_num)
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h_step_41509 : 0 < G := lt_of_lt_of_le aux_sym_4786 h_step_41943
  have hsq : ∀ X : ℝ, Θ ^ 40 ≤ X → Θ ^ 20 ≤ Real.sqrt X := by
    intro X hX
    have h1 : Real.sqrt ((Θ ^ 20) ^ 2) = Θ ^ 20 := Real.sqrt_sq (by positivity)
    rw [← h1]
    exact Real.sqrt_le_sqrt (by nlinarith)
  set s := Real.sqrt G with h_step_2211
  have hss : s * s = G := Real.mul_self_sqrt h_step_41509.le
  have hs : Θ ^ 20 ≤ s := hsq G (hT.trans h_step_41943)
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have aux_sym_4271 : N ≤ Θ ^ 20 / 1000 := by nlinarith
  have h12 : 2 * (N * (1 * G + 2)) ≤ G ^ 2 := by
    have h_step_22058 : Θ ^ 20 ≤ G := by nlinarith
    have : 4 * N ≤ G := by nlinarith
    nlinarith
  refine ⟨h12, ?_, ?_⟩
  ·
    have h_step_54353 : 0 < 2 * (N * (1 * G + 2)) / (1 * T⁻¹) := by positivity
    have hX : 2 * (N * (1 * G + 2)) / (1 * T⁻¹) ≤ G ^ 3 := by
      rw [one_mul (T⁻¹), div_inv_eq_mul]
      calc 2 * (N * (1 * G + 2)) * T ≤ G ^ 2 * G :=
            mul_le_mul h12 h_step_41943 aux_sym_4786.le (by positivity)
        _ = G ^ 3 := by ring
    have h_step_52458 : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
    have h_step_46111 : Real.log G = 2 * Real.log s := by
      rw [← hss, Real.log_mul hs0.ne' hs0.ne']; ring
    have hL : Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹)) ≤ 6 * s := by
      calc _ ≤ Real.log (G ^ 3) := Real.log_le_log h_step_54353 hX
        _ = 3 * Real.log G := by rw [Real.log_pow]; norm_num
        _ ≤ 6 * s := by rw [h_step_46111]; linarith
    have h_step_14704 : 0 ≤ Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹)) := by
      apply Real.log_nonneg
      rw [one_mul (T⁻¹), div_inv_eq_mul]
      have : (1 : ℝ) ≤ 2 * (N * (1 * G + 2)) := by nlinarith
      nlinarith
    have hN2 : N ^ 2 ≤ 9 * Θ ^ 4 := by nlinarith
    have h_step_26633 : (10 : ℝ) ^ 8 ≤ Θ ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4
      norm_num at this ⊢; linarith
    have h_step_21241 : Θ ^ 4 * Θ ^ 4 ≤ Θ ^ 20 := by
      rw [← pow_add]; exact pow_le_pow_right₀ h_step_36657 (by norm_num)
    have h_step_38299 : 432000 * N ^ 2 ≤ s := by
      have h1 : 432000 * N ^ 2 ≤ 3888000 * Θ ^ 4 := by linarith
      have h2 : 3888000 * Θ ^ 4 ≤ Θ ^ 4 * Θ ^ 4 := by
        have : (0 : ℝ) ≤ Θ ^ 4 := by positivity
        nlinarith
      linarith
    have aux_sym_7803 : 1 * G + 2 ≤ 2 * G := by nlinarith
    calc N * (1 * G) + 2000 * N * (N * (1 * G + 2)) * Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹))
        ≤ N * G + 2000 * N * (N * (2 * G)) * (6 * s) := by
          have hB : 2000 * N * (N * (1 * G + 2)) ≤ 2000 * N * (N * (2 * G)) := by
            have h0 : 0 ≤ 2000 * N := by positivity
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aux_sym_7803 (by positivity)) h0
          have e1 : N * (1 * G) = N * G := by ring
          exact add_le_add (le_of_eq e1) (mul_le_mul hB hL h_step_14704 (by positivity))
      _ = N * G + 24000 * (N ^ 2) * G * s := by ring
      _ ≤ G ^ 2 := by
          have h_step_48047 : Θ ^ 20 ≤ G := h_step_9644.trans (hT.trans h_step_41943)
          have aux_sym_9796 : N ≤ G / 2 := by linarith
          have h_step_41074 : N * G ≤ G ^ 2 / 2 := by
            calc N * G ≤ (G / 2) * G := mul_le_mul_of_nonneg_right aux_sym_9796 h_step_41509.le
              _ = G ^ 2 / 2 := by ring
          have hm : 24000 * N ^ 2 * G * s ≤ G ^ 2 / 2 := by
            have h_step_17377 : 24000 * N ^ 2 ≤ s / 2 := by linarith
            have : 24000 * N ^ 2 * s ≤ s * s / 2 := by
              calc 24000 * N ^ 2 * s ≤ (s / 2) * s := mul_le_mul_of_nonneg_right h_step_17377 hs0.le
                _ = s * s / 2 := by ring
            calc 24000 * N ^ 2 * G * s = (24000 * N ^ 2 * s) * G := by ring
              _ ≤ (s * s / 2) * G := mul_le_mul_of_nonneg_right this h_step_41509.le
              _ = G ^ 2 / 2 := by rw [hss]; ring
          linarith
  ·
    have h1 : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : T ^ (-(1 / 2 : ℝ)) = (Real.sqrt T)⁻¹ := by
      rw [Real.rpow_neg aux_sym_4786.le, ← Real.sqrt_eq_rpow]
    set t := Real.sqrt T with h_step_40009
    have h_step_36891 : t * t = T := Real.mul_self_sqrt aux_sym_4786.le
    have ht : Θ ^ 20 ≤ t := hsq T hT
    have aux_sym_9449 : 0 < t := lt_of_lt_of_le (by positivity) ht
    have h_step_42797 : (0 : ℝ) ≤ Θ ^ 20 := by positivity
    have h_step_35458 : 20 * N ≤ t := by linarith
    refine le_trans ?_ h1
    rw [h2]
    calc 20 * N * (1 * T⁻¹) = 20 * N / T := by ring
      _ ≤ t / T := div_le_div_of_nonneg_right h_step_35458 aux_sym_4786.le
      _ = t⁻¹ := by rw [← h_step_36891, div_mul_eq_div_div, div_self aux_sym_9449.ne', one_div]


theorem of_nnreal_lem_473 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : AuxStruct196 κ m → ℕ → ℝ → ℝ≥0} (J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q α.2) (a α)) {Θ : ℝ} (hΘ : 100 ≤ Θ)
    (hT : Θ ^ 40 ≤ sc.T) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q) (hB : AuxNs2909 B) :
    w.aux_sym_49 ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y B) (sc.G ^ 2) (sc.G ^ 2) (aux_sym_7357.aux_decl_302 sc 4) := by
  classical
  have hBc := (aux_iff_lem_1763 (E := fun α ω => B ω α)).1 hB
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := by linarith
  have h_step_41509 : 0 < sc.G := by linarith
  have hcard : Fintype.card (AuxStruct196 κ m) = κ * (m + 1) := by simp [AuxStruct196]
  set N : ℝ := ((Fintype.card (AuxStruct196 κ m) + 1 : ℕ) : ℝ) with h_step_50861
  have hN1 : 1 ≤ N := by rw [h_step_50861]; exact_mod_cast Nat.le_add_left 1 _
  have hN : N ≤ 3 * Θ ^ 2 := by
    rw [h_step_50861, hcard]; push_cast
    have h_step_18868 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
    nlinarith
  obtain ⟨h1, h2, h3⟩ := log_le_lem_875 hΘ hT h_step_41943 hN1 hN
  have hA1 : (1 : ℝ) ≤ 2 * (N * (1 * sc.G + 2)) := by nlinarith
  have h_step_21392 : 1 ≤ 2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹) := by
    rw [one_mul (sc.T⁻¹), div_inv_eq_mul]
    exact one_le_mul_of_one_le_of_one_le hA1 (by linarith)
  have h_step_14704 := Real.log_nonneg h_step_21392
  have h_step_8519 : 0 ≤ N * (1 * sc.G) + 2000 * N * (N * (1 * sc.G + 2)) *
      Real.log (2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹)) := by positivity
  have h_step_41074 : N * (1 * sc.G + 2) ≤ sc.G ^ 2 := by linarith
  have h_step_5411 : N ≤ sc.G := by
    have : N * sc.G ≤ sc.G * sc.G := by nlinarith
    exact le_of_mul_le_mul_right this h_step_41509
  have aux_sym_4271 : N ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by linarith) h_step_5411 3
  have he1 : sc.e ≤ 1 := sc.aux_sym_2272.trans (by rw [div_le_one aux_sym_4786]; linarith)
  have hΛ : 8 * (N * (1 * sc.G + 2)) * N ^ 3 * (N * (1 * sc.G) + 2000 * N * (N * (1 * sc.G + 2)) *
      Real.log (2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹))) / 1 ^ 3 ≤ sc.ω.Λ := by
    rw [one_pow, div_one]
    calc 8 * (N * (1 * sc.G + 2)) * N ^ 3 * (N * (1 * sc.G) + 2000 * N * (N * (1 * sc.G + 2)) *
          Real.log (2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹)))
        ≤ 8 * sc.G ^ 2 * sc.G ^ 3 * sc.G ^ 2 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h_step_41074 (by norm_num)) aux_sym_4271 (by positivity)
            (by positivity)) h2 h_step_8519 (by positivity)
      _ = 8 * sc.G ^ 7 := by ring
      _ ≤ sc.G ^ 13 * sc.G ^ 7 := by
          have : (8 : ℝ) ≤ sc.G ^ 13 := le_trans (by linarith) (le_self_pow₀ aux_sym_4939 (by norm_num))
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = sc.G ^ 20 := by ring
      _ ≤ (sc.G / sc.e) ^ 20 := pow_le_pow_left₀ h_step_41509.le (le_div_self h_step_41509.le sc.aux_sym_1729 he1) 20
      _ ≤ sc.ω.Λ := sc.fld_1990
  have hx := aux_sym_10207.MeasureFilterNs4.log_finset_of_nnreal_lem (fun α => (J α).Y fun o => B o α) (fun _ => (1 : ℝ≥0)) 1 le_rfl
    (fun _ => le_rfl) sc.ω aux_sym_4939 (inv_pos.2 aux_sym_4786)
    (by rw [NNReal.coe_one, one_mul]; exact inv_le_one_of_one_le₀ (by linarith))
    (fun α => (J α).mean _ (hBc.1 α))
    (fun α => by
      obtain ⟨y, hy, hd⟩ := (J α).approx _ (hBc.1 α)
      exact ⟨y, hy, hd.trans (sc.aux_sym_2272.trans_eq (one_div _))⟩)
    (by simp only [NNReal.coe_one]; exact hΛ)
  simp only [NNReal.coe_one] at hx
  have hpi : (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y B =
      aux_sym_4518 Finset.univ fun α => (1 : ℝ≥0) • (J α).Y fun o => B o α := by
    simp only [one_smul]; rfl
  rw [hpi]
  obtain ⟨y, hy, hd⟩ := hx
  exact ⟨y, hy.mono h1 h2, hd.trans h3⟩

theorem log_nnreal_le_lem_49 (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : AuxStruct286, aux_sym_6649 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], AuxNs3837 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.AuxNs3805 sc' (Q' i) (Cone.auxDef_5939 sc'.n ((auxDef_568 g i₀ kl aux_sym_2565).indicator fun _ => (1 : ℝ≥0))),
    ∀ J' : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q' α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
    ∀ B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q', AuxNs2909 B →
      (∃ R aux_sym_5701 e : ℝ, w.aux_sym_49 ((nnrealDef_97 (κ := κ) ϖ R' K).Y B) R aux_sym_5701 e ∧ R ≤ sc.G ^ 64 ∧ aux_sym_5701 ≤ sc.G ^ 64 ∧ e ≤ aux_sym_7357.aux_decl_302 sc 4) ∧
      (∃ R aux_sym_5701 e : ℝ, w.aux_sym_49 ((AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302).Y B) R aux_sym_5701 e ∧ R ≤ sc.G ^ 2 ∧ aux_sym_5701 ≤ sc.G ^ 2 ∧ e ≤ aux_sym_7357.aux_decl_302 sc 4) ∧
      aux_sym_2804 ((nnrealDef_97 (κ := κ) ϖ R' K).Y B) ≤ Θ ^ C ∧ aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302).Y B) ≤ Θ ^ C := by
  obtain ⟨aux_sym_822, hcx⟩ := MeasureZmodNs114.log_nnreal_le_lem_36
  refine ⟨6, aux_sym_822 + 42, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS R' hR1 h_step_2433 sc' h_step_42058 hω hT hG hn Q' _ hQ h_step_6634 K J' B hB
  have h_step_15874 := hE.aux_sym_4140
  have hΘ := hS.aux_sym_1209
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_22233 : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.fld_1062).trans hS.r_le
  have h_step_41210 : ∀ k, k ≤ aux_sym_822 + 42 → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ h_step_36657 hk).trans hS.fld_748
  obtain ⟨⟨⟨-, -⟩, hK, h_step_27655, h_step_49283, -⟩, -, -, -⟩ := hE
  have aux_sym_9572 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_13241 : sc.T ^ 2 ≤ sc.T ^ (aux_sym_822 + 42) := pow_le_pow_right₀ (by linarith) (by omega)
  have hβ : sc.T ^ 2 ≤ g.β := h_step_13241.trans h_step_49283
  have he1 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.fld_2681.le; positivity)
  have h_step_10424 : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.mpr ?_) h_step_27655
    have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right i₀ aux_sym_2565).trans hS.fld_750
    exact mul_le_mul_of_nonneg_right this g.fld_2681.le
  have h_step_3930 : sc'.T ≤ ϖ := by
    rw [hT, hS.exp_fld_16]
    have : sc.T ≤ 2 / 5 * g.β := by nlinarith
    nlinarith
  have h_step_14753 : (ϖ : ℝ) ≤ g.β * sc'.T := by
    rw [hT, hS.exp_fld_16]
    have h_step_45916 : 0 ≤ g.β := g.fld_2271.le
    nlinarith
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hx := hcx w sc' g (h_step_42058.mono (by omega)) Θ hΘ (by rw [hT]; exact h_step_41210 aux_sym_822 (by omega)) κ m hS.fld_1701 h_step_22233
    hS.fld_2473 ϖ R' h_step_3930 h_step_14753 (by rw [hG]; exact hR1) (by rw [hG]; exact h_step_2433) Q'
    (by rw [hT]; exact hQ.mono (pow_le_pow_right₀ h_step_17974 (by omega))) (by rw [hT]; exact h_step_6634) _ K B hB
  have h_step_1806 : aux_sym_7357.aux_decl_302 sc' 4 = aux_sym_7357.aux_decl_302 sc 4 := by unfold aux_sym_7357.aux_decl_302; rw [hT]
  rw [hG, h_step_1806] at hx
  have hp := of_nnreal_lem_473 J' hΘ (h_step_41210 40 (by omega)) hS.fld_2473 h_step_22233 B hB
  have hxn := MeasureZmodNs80.le_of_nnreal_indicator_lem_2 hS h_step_42058.aux_sym_4140 hn (by rw [hT] at h_step_3930; linarith) R' K B hB
  have hpn := AuxNs3637.le_of_nnreal_lem_16 h_step_15874 hS J' B hB
  exact ⟨⟨_, _, _, hx, le_rfl, le_rfl, le_rfl⟩, ⟨_, _, _, hp, le_rfl, le_rfl, le_rfl⟩, hxn,
    hpn.trans (pow_le_pow_right₀ h_step_36657 (by norm_num))⟩

end aux_sym_10207.Filter.AuxNs6427

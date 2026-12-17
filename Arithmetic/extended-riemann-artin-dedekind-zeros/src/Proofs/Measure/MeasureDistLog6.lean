module

public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasureFilterDistLe24
public import Proofs.Measure.MeasureDistLogLe9
public import Proofs.Measure.MeasureZmodDistLe2
public import Proofs.Metric.DistNnrealFinset18
public import Proofs.Prime.PrimeLogNnrealEq
public import Proofs.Metric.DistNnrealEq8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureDistNs7

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

set_option maxHeartbeats 800000 in
theorem nnreal_finset_of_card_lem (w : aux_sym_9833.AuxNs1686) {ι : Type} [Fintype ι] (x : ι → w.A.M.F) {Γ Γ' : Type}
    (B' : aux_sym_1797 → Γ) (Z : aux_sym_1797 → Γ') (hB : Loc B') (aux_sym_5944 : Loc Z) {T G P e : ℝ} (hT : 100 ≤ T) (hP : 1 ≤ P)
    (hG : P ^ 3 * T ^ 30 ≤ G) (hK : (Fintype.card ι : ℝ) ≤ T) (hH : H B' ≤ T ^ 2) (he : e ≤ (P * T ^ 2)⁻¹)
    (hx0 : ∀ i, (x i).aux_sym_181 = 0) (hx : ∀ i, w.aux_sym_49 (x i) G G e) :
    w.aux_sym_49 (aux_decl_921 Z (aux_sym_4518 Finset.univ x ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 B')) (G ^ 5) (G ^ 5) P⁻¹ := by
  classical
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  have hP0 : 0 < P := by linarith
  have aux_sym_8951 : (10 : ℝ) ^ 10 ≤ T ^ 5 := by
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
  have hV1 : 1 ≤ P * T ^ 10 := one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ aux_sym_9572)
  have hV3 : (P * T ^ 10) ^ 3 ≤ G := by
    calc (P * T ^ 10) ^ 3 = P ^ 3 * T ^ 30 := by ring
      _ ≤ G := hG
  have hV2 : (P * T ^ 10) ^ 2 ≤ G := by
    refine le_trans ?_ hV3
    exact pow_le_pow_right₀ hV1 (by norm_num)
  have h_step_2677 : P * T ^ 10 ≤ G := by
    refine le_trans ?_ hV3
    calc P * T ^ 10 = (P * T ^ 10) ^ 1 := (pow_one _).symm
      _ ≤ (P * T ^ 10) ^ 3 := pow_le_pow_right₀ hV1 (by norm_num)
  have h_step_53901 : T ^ 5 * 10 ^ 10 ≤ T ^ 10 := by
    calc T ^ 5 * 10 ^ 10 ≤ T ^ 5 * T ^ 5 := by gcongr
      _ = T ^ 10 := by ring
  have h_step_48981 : ∀ C : ℝ, 0 ≤ C → C ≤ 10 ^ 10 → C * P * T ^ 5 ≤ G := by
    intro C aux_sym_9176 hC
    calc C * P * T ^ 5 ≤ 10 ^ 10 * P * T ^ 5 := by gcongr
      _ = P * (T ^ 5 * 10 ^ 10) := by ring
      _ ≤ P * T ^ 10 := by gcongr
      _ ≤ G := h_step_2677
  have h_step_43913 : T ≤ P * T ^ 5 := by
    calc T = 1 * T ^ 1 := by ring
      _ ≤ P * T ^ 5 := mul_le_mul hP (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) (by positivity) hP0.le
  have h_step_37426 : P * T ≤ P * T ^ 5 :=
    mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ aux_sym_9572 (show 1 ≤ 5 by norm_num)) hP0.le
  have h_step_41943 : 4000 * T ≤ G := by
    have := h_step_48981 4000 (by norm_num) (by norm_num)
    linarith
  have h_step_20230 : 4 * P * T ≤ G := by
    have := h_step_48981 4 (by norm_num) (by norm_num)
    linarith
  have h_step_41509 : 0 < G := by linarith
  have aux_sym_4939 : 1 ≤ G := by linarith
  have h_step_298 : 100 ≤ G := by linarith
  have h_step_36882 : ∀ k : ℕ, 100 * G ^ k ≤ G ^ (k + 1) := fun k => by
    rw [pow_succ]; nlinarith [pow_pos h_step_41509 k]
  have h_step_35702 : ∀ k : ℕ, G ^ k ≤ G ^ (k + 1) := fun k => by
    have := h_step_36882 k; nlinarith [pow_pos h_step_41509 k]
  have h_step_50238 : T * G ≤ G ^ 2 := by
    rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith) h_step_41509.le
  have h_step_22969 : G ≤ T * G := le_mul_of_one_le_left h_step_41509.le aux_sym_9572
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = (P * T ^ 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (4 * P * T)⁻¹ := ⟨_, rfl⟩
  have h_step_47883 : 0 < e₀ := by rw [he₀]; positivity
  have aux_sym_6035 : 0 < δ := by rw [hδ]; positivity
  have h_step_14258 : e₀ ≤ 1 := by
    rw [he₀]; refine inv_le_one_of_one_le₀ ?_
    exact one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ aux_sym_9572)
  have hδ1 : δ ≤ 1 := by
    rw [hδ]; refine inv_le_one_of_one_le₀ ?_
    nlinarith
  have h_step_47323 : e₀⁻¹ = P * T ^ 2 := by rw [he₀, inv_inv]
  obtain ⟨K, h_step_23840⟩ : ∃ K : ℕ, K = Fintype.card ι + 1 := ⟨_, rfl⟩
  have hK1 : (1 : ℝ) ≤ K := by
    rw [h_step_23840]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
  have hK2 : (K : ℝ) ≤ 2 * T := by rw [h_step_23840]; push_cast; linarith
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : ℝ, S₁ = K * (G + 2) := ⟨_, rfl⟩
  have h_step_45509 : 0 < S₁ := by rw [hS₁]; positivity
  have h_step_47389 : S₁ ≤ 4 * T * G := by
    rw [hS₁]
    calc (K : ℝ) * (G + 2) ≤ (2 * T) * (2 * G) := by gcongr <;> linarith
      _ = 4 * T * G := by ring
  have h_step_28603 : 1 ≤ S₁ := by
    rw [hS₁]; nlinarith
  have h_step_46413 : 0 ≤ Real.log (2 * S₁ / e₀) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_step_47883]
    linarith
  obtain ⟨h_step_3768, h_step_19676⟩ : ∃ h_step_3768 : ℝ, h_step_3768 = K * G + 2000 * K * S₁ * Real.log (2 * S₁ / e₀) := ⟨_, rfl⟩
  have h_step_28299 : Real.log (2 * S₁ / e₀) ≤ 2 * S₁ * (P * T ^ 2) := by
    have hq : 2 * S₁ / e₀ = 2 * S₁ * (P * T ^ 2) := by rw [div_eq_mul_inv, h_step_47323]
    rw [hq]
    have := Real.log_le_sub_one_of_pos (show 0 < 2 * S₁ * (P * T ^ 2) by positivity)
    linarith
  have h_step_19335 : 0 ≤ h_step_3768 := by
    rw [h_step_19676]
    positivity
  have h_step_47779 : h_step_3768 ≤ 2 * G ^ 3 := by
    have h1 : (K : ℝ) * G ≤ G ^ 3 := by
      have hKG : (K : ℝ) ≤ G := by linarith
      calc (K : ℝ) * G ≤ G * G := by gcongr
        _ = G ^ 2 := by ring
        _ ≤ G ^ 3 := h_step_35702 2
    have h2 : 2000 * K * S₁ * Real.log (2 * S₁ / e₀) ≤ G ^ 3 := by
      calc 2000 * K * S₁ * Real.log (2 * S₁ / e₀)
          ≤ 2000 * (2 * T) * (4 * T * G) * (2 * (4 * T * G) * (P * T ^ 2)) := by
            gcongr
            · exact h_step_28299.trans (by gcongr)
        _ = (128000 * P * T ^ 5) * G ^ 2 := by ring
        _ ≤ G * G ^ 2 := by gcongr; exact h_step_48981 128000 (by norm_num) (by norm_num)
        _ = G ^ 3 := by ring
    rw [h_step_19676]; linarith
  obtain ⟨ω, -, -, hΛ, -⟩ := log_sum_iff_lem (x := max (10 ^ 6) (max
      (8 * S₁ * (K : ℝ) ^ 3 * ((K : ℝ) * G + 2000 * K * S₁ * Real.log (2 * S₁ / e₀)) / (1 / 2 : ℝ) ^ 3)
      (max ((G ^ 4) ^ 10) ((G ^ 5) ^ 140)))) (le_max_left _ _)
  have h_step_23900 := (le_max_left _ _).trans ((le_max_right _ _).trans hΛ)
  have h_step_42910 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hΛ))
  have h_step_1542 := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hΛ))
  have hsum := (w.dist_log_le_of_nnreal_lem_2 Finset.univ (N := K) (by rw [h_step_23840]; simp) (by rw [h_step_23840]; omega) x
    (fun _ => 1) ω (R₀ := G) (B₀ := G) (e₀ := e₀) (e₁ := 1 / 2) (S := S₁) (fun i _ => hx0 i)
    (fun i _ => AuxNs1686.aux_sym_49.mono w (hx i) le_rfl le_rfl (he.trans he₀.symm.le)) (fun _ _ => le_rfl) aux_sym_4939 h_step_41509.le h_step_47883 h_step_14258
    (by norm_num) hS₁ h_step_23900).1
  simp only [one_smul] at hsum
  rw [← h_step_19676] at hsum
  obtain ⟨y, hy, h_step_33282⟩ := hsum
  have hF := aux_lem_15272 w hB (N := T) (e := e₀) aux_sym_9572 h_step_47883 h_step_14258 hH
  obtain ⟨z, hz, h_step_43703⟩ := hF
  have h_step_10338 : 10 * T ^ 2 / e₀ = 10 * P * T ^ 4 := by rw [div_eq_mul_inv, h_step_47323]; ring
  have h_step_25565 : 10 * T ^ 2 / e₀ ≤ G := by
    rw [h_step_10338]
    calc 10 * P * T ^ 4 ≤ 10 * P * T ^ 5 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) (by positivity)
      _ ≤ G := h_step_48981 10 (by norm_num) (by norm_num)
  have h_step_37778 : 2000 * (T + 1) ≤ G := by linarith
  have aux_sym_4670 : G ≤ G ^ 4 := le_self_pow₀ aux_sym_4939 (by norm_num)
  have h_step_18710 : G ^ 3 ≤ G ^ 4 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
  have aux_sym_7114 : G ^ 3 ≤ G ^ 4 := h_step_35702 3
  have aux_sym_7803 : G ^ 2 ≤ G ^ 3 := h_step_35702 2
  have h_step_50209 : G ≤ G ^ 2 := by simpa using h_step_35702 1
  have h_step_4400 : 100 * G ^ 3 ≤ G ^ 4 := h_step_36882 3
  have h_step_27519 : 2 * S₁ ≤ G ^ 4 := by nlinarith
  obtain ⟨v, aux_sym_6589, h_step_35170, -⟩ := dist_log_le_lem_26 w.aux_sym_8186 ω (S := G ^ 4) (δ := δ) (by linarith)
    (by
      rw [hδ, one_div]
      refine inv_anti₀ (by positivity) ?_
      linarith)
    hδ1 (R := 2 * S₁) (R' := 10 * T ^ 2 / e₀) (B := h_step_3768) (B' := 2000 * (T + 1)) h_step_27519
    (by linarith)
    (by linarith) (by linarith) h_step_42910 hy hz
  obtain ⟨aux_sym_9292, h_step_37551⟩ : ∃ aux_sym_9292 : ℝ, aux_sym_9292 = 2 * S₁ + 10 * T ^ 2 / e₀ + δ := ⟨_, rfl⟩
  obtain ⟨aux_sym_1942, h_step_28211⟩ : ∃ aux_sym_1942 : ℝ, aux_sym_1942 = h_step_3768 + 2000 * (T + 1) + 10 ^ 4 * (2 * S₁ + 10 * T ^ 2 / e₀ + 1) * Real.log (G ^ 4) :=
    ⟨_, rfl⟩
  rw [← h_step_37551, ← h_step_28211] at aux_sym_6589
  have h_step_21611 : 0 ≤ 10 * T ^ 2 / e₀ := by positivity
  have h_step_39234 : 0 < aux_sym_9292 := by rw [h_step_37551]; linarith
  have h_step_2142 : 1 ≤ T * G := by nlinarith
  have h_step_3228 : aux_sym_9292 ≤ 10 * T * G := by rw [h_step_37551]; linarith
  have h_step_7081 : aux_sym_9292 + 1 ≤ 11 * T * G := by linarith
  have h_step_46111 : Real.log G ≤ G := (Real.log_le_sub_one_of_pos h_step_41509).trans (by linarith)
  have h_step_49057 : 0 ≤ Real.log G := Real.log_nonneg aux_sym_4939
  have h_step_38096 : aux_sym_1942 ≤ 4 * G ^ 3 := by
    rw [h_step_28211, Real.log_pow]
    have h1 : 10 ^ 4 * (2 * S₁ + 10 * T ^ 2 / e₀ + 1) * ((4 : ℕ) * Real.log G) ≤ G ^ 3 := by
      calc 10 ^ 4 * (2 * S₁ + 10 * T ^ 2 / e₀ + 1) * ((4 : ℕ) * Real.log G)
          ≤ 10 ^ 4 * (10 * T * G) * (4 * G) := by
            push_cast
            gcongr <;> linarith
        _ = (4 * 10 ^ 5 * T) * G ^ 2 := by ring
        _ ≤ G * G ^ 2 := by
            gcongr
            have := h_step_48981 (4 * 10 ^ 5) (by norm_num) (by norm_num)
            linarith
        _ = G ^ 3 := by ring
    linarith
  obtain ⟨NE, h_step_55487⟩ : ∃ NE : ℕ, NE = ⌈(4 * aux_sym_9292 / δ) ^ 2⌉₊ := ⟨_, rfl⟩
  have h_step_926 : (4 * aux_sym_9292 / δ) ^ 2 ≤ NE := by rw [h_step_55487]; exact Nat.le_ceil _
  have h_step_46822 : 0 < NE := by
    have : (0 : ℝ) < NE := lt_of_lt_of_le (by positivity) h_step_926
    exact_mod_cast this
  have hq : 4 * aux_sym_9292 / δ = 16 * P * T * aux_sym_9292 := by rw [div_eq_mul_inv, hδ, inv_inv]; ring
  have h_step_8196 : (NE : ℝ) ≤ 25601 * P ^ 2 * T ^ 4 * G ^ 2 := by
    have h1 : (NE : ℝ) < (4 * aux_sym_9292 / δ) ^ 2 + 1 := by rw [h_step_55487]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : (4 * aux_sym_9292 / δ) ^ 2 ≤ 25600 * P ^ 2 * T ^ 4 * G ^ 2 := by
      rw [hq]
      calc (16 * P * T * aux_sym_9292) ^ 2 ≤ (16 * P * T * (10 * T * G)) ^ 2 := by gcongr
        _ = 25600 * P ^ 2 * T ^ 4 * G ^ 2 := by ring
    have h3 : (1 : ℝ) ≤ P ^ 2 * T ^ 4 * G ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP) (one_le_pow₀ aux_sym_9572))
        (one_le_pow₀ aux_sym_4939)
    linarith
  have h_step_44540 : 25601 * P ^ 2 * T ^ 4 ≤ G := by
    refine le_trans ?_ hV2
    calc 25601 * P ^ 2 * T ^ 4 ≤ T ^ 16 * P ^ 2 * T ^ 4 := by
          gcongr
          calc (25601 : ℝ) ≤ 10 ^ 10 * 10 ^ 10 := by norm_num
            _ ≤ T ^ 5 * T ^ 5 := by gcongr
            _ ≤ T ^ 16 := by rw [← pow_add]; exact pow_le_pow_right₀ aux_sym_9572 (by norm_num)
      _ = (P * T ^ 10) ^ 2 := by ring
  have h_step_54170 : (NE : ℝ) ≤ G ^ 5 := by
    calc (NE : ℝ) ≤ 25601 * P ^ 2 * T ^ 4 * G ^ 2 := h_step_8196
      _ ≤ G * G ^ 2 := by gcongr
      _ = G ^ 3 := by ring
      _ ≤ G ^ 5 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
  have h_step_8898 : G ^ 4 ≤ G ^ 5 := h_step_35702 4
  have h_step_37929 : 100 * G ^ 4 ≤ G ^ 5 := h_step_36882 4
  obtain ⟨w', hw', h_step_10411, -⟩ := dist_log_le_lem_48 w.aux_sym_8186 ω (S := G ^ 5) (δ := δ) (by linarith)
    (by
      rw [hδ, one_div]
      refine inv_anti₀ (by positivity) ?_
      linarith)
    hδ1 (R := aux_sym_9292) (B := aux_sym_1942) (by linarith) (by linarith) aux_sym_5944 aux_sym_6589 h_step_46822 h_step_54170 one_pos le_rfl h_step_1542
  have hsq : 4 * aux_sym_9292 / δ ≤ Real.sqrt NE := Real.le_sqrt_of_sq_le h_step_926
  have h_step_27875 : 0 < Real.sqrt NE := lt_of_lt_of_le (by positivity) hsq
  have h_step_43002 : 2 * aux_sym_9292 / Real.sqrt NE ≤ δ / 2 := by
    rw [div_le_iff₀ h_step_27875]
    have : 2 * aux_sym_9292 = δ / 2 * (4 * aux_sym_9292 / δ) := by field_simp; ring
    rw [this]
    gcongr
  refine ⟨w', hw'.mono ?_ ?_, ?_⟩
  · linarith
  · rw [Real.log_pow]
    have h1 : 4 * 10 ^ 5 * (NE : ℝ) * (aux_sym_9292 + 1) * ((5 : ℕ) * Real.log G) ≤ G ^ 5 / 2 := by
      calc 4 * 10 ^ 5 * (NE : ℝ) * (aux_sym_9292 + 1) * ((5 : ℕ) * Real.log G)
          ≤ 4 * 10 ^ 5 * (25601 * P ^ 2 * T ^ 4 * G ^ 2) * (11 * T * G) * (5 * G) := by
            push_cast
            apply mul_le_mul (mul_le_mul (by gcongr) h_step_7081 (by linarith) (by positivity))
              (by linarith) (by positivity) (by positivity)
        _ = (563222 * 10 ^ 6 * T) * (P ^ 2 * T ^ 4) * G ^ 4 := by ring
        _ ≤ (T ^ 16 / 2) * (P ^ 2 * T ^ 4) * G ^ 4 := by
            gcongr
            have h5 : (563222 : ℝ) * 10 ^ 6 * 2 ≤ T ^ 15 := by
              calc (563222 : ℝ) * 10 ^ 6 * 2 ≤ 10 ^ 10 * 10 ^ 10 * 10 ^ 10 := by norm_num
                _ ≤ T ^ 5 * T ^ 5 * T ^ 5 := by gcongr
                _ = T ^ 15 := by ring
            rw [show T ^ 16 = T * T ^ 15 by ring]
            have := mul_le_mul_of_nonneg_left h5 aux_sym_4786.le
            linarith
        _ = (P * T ^ 10) ^ 2 * G ^ 4 / 2 := by ring
        _ ≤ G * G ^ 4 / 2 := by gcongr
        _ = G ^ 5 / 2 := by ring
    have h2 : aux_sym_1942 ≤ G ^ 5 / 2 := by
      have : 4 * G ^ 3 ≤ G ^ 5 / 2 := by linarith
      linarith
    exact (add_le_add h2 h1).trans (le_of_eq (by ring))
  · rw [one_smul]
    have h_step_41133 : dist y (aux_sym_4518 Finset.univ x) ≤ 20 * (K : ℝ) * e₀ := h_step_33282
    have h_step_51359 : dist z (aux_sym_9505 w.A.toAuxStruct53 B') ≤ e₀ := h_step_43703
    have h_step_21289 : dist v (y ⊞₂ z) ≤ δ := h_step_35170
    have h_step_2768 : dist w' (aux_decl_921 Z v) ≤ δ + 2 * aux_sym_9292 / Real.sqrt NE := h_step_10411
    have aux_sym_1538 : dist (aux_decl_921 Z v) (aux_decl_921 Z (aux_sym_4518 Finset.univ x ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')) ≤
        dist v (aux_sym_4518 Finset.univ x ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B') := aux_sym_4249.aux_sym_1256.AuxNs57.dist_le_lem_256 Z _ _
    have aux_sym_5488 : dist (y ⊞₂ z) (aux_sym_4518 Finset.univ x ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B') ≤
        dist y (aux_sym_4518 Finset.univ x) + dist z (aux_sym_9505 w.A.toAuxStruct53 B') := aux_sym_10020.dist_lem_19 _ _ _ _
    have h_step_56180 := dist_triangle v (y ⊞₂ z) (aux_sym_4518 Finset.univ x ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')
    have h_step_44035 := dist_triangle w' (aux_decl_921 Z v) (aux_decl_921 Z (aux_sym_4518 Finset.univ x ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B'))
    have aux_sym_5082 : 20 * (K : ℝ) * e₀ + e₀ ≤ 41 * (P * T)⁻¹ := by
      have h_step_39840 : T * e₀ = (P * T)⁻¹ := by
        rw [he₀, mul_inv, mul_inv, pow_two, mul_inv]
        field_simp
      have h3 : 20 * (K : ℝ) + 1 ≤ 41 * T := by linarith
      have h2 := mul_le_mul_of_nonneg_right h3 h_step_47883.le
      have h4 : 41 * T * e₀ = 41 * (T * e₀) := by ring
      linarith only [h2, h_step_39840, h4]
    have h_step_27092 : δ = (P * T)⁻¹ / 4 := by rw [hδ]; field_simp
    have hfin : 41 * (P * T)⁻¹ + 5 / 2 * ((P * T)⁻¹ / 4) ≤ P⁻¹ := by
      have : (P * T)⁻¹ = P⁻¹ * T⁻¹ := mul_inv P T
      rw [this]
      have h1 : T⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
      have h0 : 0 < P⁻¹ := by positivity
      linarith only [mul_le_mul_of_nonneg_left h1 h0.le, h0]
    linarith only [aux_sym_1538, aux_sym_5488, h_step_56180, h_step_44035, h_step_41133, h_step_51359, h_step_21289, h_step_2768, h_step_43002, aux_sym_5082, h_step_27092, hfin]

end aux_sym_10207.AuxNs124.MeasureDistNs7

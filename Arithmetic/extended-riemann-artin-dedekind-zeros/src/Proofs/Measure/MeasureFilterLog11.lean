module
public import Proofs.Measure.MeasureZmodFilter43
public import Proofs.Measure.MeasureFilterLog9

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs4733

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter
open aux_sym_10207.MeasureFilterNs4

private theorem nnreal_of_card_lem {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {Θ : ℝ} {κ m : ℕ} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.AuxNs3805 sc (Q i) a) (B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q)
    (hB : AuxNs2909 B) (hΘ : 100 ≤ Θ) (h_step_4202 : Θ ^ 40 ≤ sc.T) (h_step_22233 : (m : ℝ) ≤ Θ)
    (hN1 : (1 : ℝ) ≤ ((Fintype.card (AuxStruct196 κ m) + 1 : ℕ) : ℝ))
    (aux_sym_4271 : ((Fintype.card (AuxStruct196 κ m) + 1 : ℕ) : ℝ) ≤ 3 * Θ ^ 2) (he : sc.e ≤ (sc.T ^ 2)⁻¹)
    (hΛ : sc.G ^ 14 ≤ sc.ω.Λ) :
    w.aux_sym_49 ((AuxStruct302.smul ((5 * m : ℕ) : ℝ≥0)
        (AuxStruct302.aux_decl_151 fun α : AuxStruct196 κ m => (J α.2).toAuxStruct96.toAuxStruct302)).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) := by
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := by linarith
  have h_step_48047 : Θ ≤ sc.G := by
    have : Θ ≤ Θ ^ 40 := le_self_pow₀ h_step_36657 (by norm_num)
    linarith
  have he₀ : 0 < (sc.T ^ 2)⁻¹ := by positivity
  have h_step_37978 : ∀ α, AuxNs2909 (fun o => B o α) := aux_sym_9833.of_zmod_lem_169 (X := fun α o => B o α) hB
  obtain ⟨h_step_13844, hS1, h_step_6656, h_step_25591, he1, aux_sym_2961⟩ := aux_sym_2227 (K := ((1 : ℝ≥0) : ℝ)) hΘ h_step_4202 h_step_41943 hN1 aux_sym_4271
    (by simp) (by simpa using h_step_36657)
  have hP := log_finset_of_nnreal_lem (fun α : AuxStruct196 κ m => (J α.2).Y fun o => B o α) (fun _ => 1) 1 le_rfl
    (fun _ => le_rfl) sc.ω aux_sym_4939 he₀ h_step_13844 (fun α => (J α.2).mean _ (h_step_37978 α))
    (fun α => AuxNs1686.aux_sym_49.mono w ((J α.2).approx _ (h_step_37978 α)) le_rfl le_rfl he) (h_step_25591.trans hΛ)
  simp only [one_smul] at hP
  have h_step_25930 := of_nnreal_lem_56 hP ((5 * m : ℕ) : ℝ≥0)
  have h5 : (((5 * m : ℕ) : ℝ≥0) : ℝ) ≤ 5 * Θ := by push_cast; linarith
  have h_step_28278 : (0 : ℝ) ≤ (((5 * m : ℕ) : ℝ≥0) : ℝ) := by positivity
  have h_step_15045 : ∀ j k : ℕ, j ≤ k → sc.G ^ j ≤ sc.G ^ k := fun j k h => pow_le_pow_right₀ aux_sym_4939 h
  have hS0 : 0 ≤ 2 * (((Fintype.card (AuxStruct196 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)) := by positivity
  refine AuxNs1686.aux_sym_49.mono w h_step_25930 ?_ ?_ ?_
  · calc (((5 * m : ℕ) : ℝ≥0) : ℝ) * (2 * (((Fintype.card (AuxStruct196 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)))
        ≤ (5 * Θ) * (2 * (sc.G ^ 2 / 100)) := by gcongr
      _ ≤ sc.G * sc.G ^ 2 := by nlinarith
      _ = sc.G ^ 3 := by ring
      _ ≤ sc.G ^ 10 := h_step_15045 3 10 (by norm_num)
  · have h_step_8519 : 0 ≤ ((Fintype.card (AuxStruct196 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G) +
        2000 * ((Fintype.card (AuxStruct196 κ m) + 1 : ℕ) : ℝ) *
        (((Fintype.card (AuxStruct196 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)) *
        Real.log (2 * (((Fintype.card (AuxStruct196 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)) /
          (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹)) := by
      positivity
    calc _ ≤ (5 * Θ) * sc.G ^ 8 := mul_le_mul h5 h_step_6656 h_step_8519 (by positivity)
      _ ≤ sc.G ^ 2 * sc.G ^ 8 := by
          gcongr
          nlinarith
      _ = sc.G ^ 10 := by ring
  · calc (((5 * m : ℕ) : ℝ≥0) : ℝ) * (20 * ((Fintype.card (AuxStruct196 κ m) + 1 : ℕ) : ℝ) *
          (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹))
        ≤ (5 * Θ) * (20 * ((Fintype.card (AuxStruct196 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹)) := by
          gcongr
      _ = 100 * Θ * ((Fintype.card (AuxStruct196 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹) := by ring
      _ ≤ 1 / sc.T := he1
      _ ≤ 100 / sc.T := by gcongr; norm_num

private theorem aux_lem_11305 {aux_sym_2554 : ℝ} {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {Θ : ℝ} {κ m : ℕ} {ϖ : ℝ≥0} {R : ℕ}
    {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.AuxNs3805 sc (Q i) a)
    (B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q) (hB : AuxNs2909 B)
    (hCf : ∀ (aux_sym_9820 : Fin 3 → w.A.M.F) (R₀ : ℕ) (hz : ∀ v, aux_sym_10033.AuxNs2652 (aux_sym_9820 v) R₀), (∀ v, w.A.AuxNs1526 (aux_sym_9820 v)) →
      1 ≤ R₀ →
      w.d.D ((AuxNs207.auxDef_7061 aux_sym_11033 aux_sym_9820 R₀ hz).aux_sym_228.aux_sym_347 ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) ≤
        ∑ v, w.d.D (aux_sym_9820 v) + aux_sym_2554 * (R₀ : ℝ) ^ 2)
    (h_step_48950 : 0 ≤ aux_sym_2554) (h_step_48514 : aux_sym_2554 ≤ sc.G) (hΘ : 100 ≤ Θ) (h_step_4202 : Θ ^ 40 ≤ sc.T) (hm : 1 ≤ m)
    (h_step_22233 : (m : ℝ) ≤ Θ) (hN1 : (1 : ℝ) ≤ ((Fintype.card (AuxStruct196 κ m) + 1 : ℕ) : ℝ))
    (aux_sym_4271 : ((Fintype.card (AuxStruct196 κ m) + 1 : ℕ) : ℝ) ≤ 3 * Θ ^ 2) (he : sc.e ≤ (sc.T ^ 2)⁻¹)
    (hΛ : sc.G ^ 14 ≤ sc.ω.Λ) (h_step_3930 : sc.T ≤ ϖ) (h_step_13195 : (ϖ : ℝ) * sc.G ^ 2 ≤ R) (h_step_42408 : (R : ℝ) ≤ sc.G ^ 4) :
    w.aux_sym_49 ((nnrealDef_221 ϖ R fun v => nnrealDef_22 (κ := κ) J v).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) := by
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := by linarith
  have h_step_41509 : 0 < sc.G := by linarith
  have aux_sym_7803 : 100 ≤ sc.G ^ 2 := by nlinarith
  have he₀ : 0 < (sc.T ^ 2)⁻¹ := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨h_step_11936, hS2, h_step_43708, h_step_5508, aux_sym_5187, aux_sym_7560⟩ := aux_sym_2227 (K := ((m : ℝ≥0) : ℝ)) hΘ h_step_4202 h_step_41943 hN1 aux_sym_4271
    (by simpa using hm1) (by simpa using h_step_22233)
  have hK : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast hm
  have hfin := log_card_of_nnreal_lem (σ := AuxStruct196 κ m) (q := fun α => Q α.2) (fun α => J α.2)
    (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) (m : ℝ≥0) hK (fun α => tsub_le_self) he₀ he h_step_11936 (h_step_5508.trans hΛ)
  have hinf := log_card_of_nnreal_lem (σ := AuxStruct196 κ m) (q := fun α => Q (Fin.rev α.2)) (fun α => J (Fin.rev α.2))
    (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) (m : ℝ≥0) hK (fun α => tsub_le_self) he₀ he h_step_11936 (h_step_5508.trans hΛ)
  set N₁ : ℝ := ((Fintype.card (AuxStruct196 κ m) + 1 : ℕ) : ℝ) with hN₁
  set K₁ : ℝ := ((m : ℝ≥0) : ℝ) with hK₁
  set aux_sym_8586 : ℝ := 2 * (N₁ * (K₁ * sc.G + 2)) with h_step_26370
  set aux_sym_7644 : ℝ := N₁ * (K₁ * sc.G) + 2000 * N₁ * (N₁ * (K₁ * sc.G + 2)) *
    Real.log (2 * (N₁ * (K₁ * sc.G + 2)) / (K₁ * (sc.T ^ 2)⁻¹)) with h_step_13365
  set op : ℝ := 20 * N₁ * (K₁ * (sc.T ^ 2)⁻¹) with aux_sym_9255
  have h_step_24901 : ∀ v : AuxNs269, AuxNs207.AuxNs243 (nnrealDef_22 (κ := κ) J v) aux_sym_8586 aux_sym_7644 op := by
    intro v
    cases v with
    | none => exact AuxNs207.aux_lem_9576 (aux_lem_11283 aux_bijective_lem_32) hinf
    | some b => exact AuxNs207.aux_lem_9576 (aux_lem_11283 (aux_bijective_lem_53 b)) hfin
  have hK0 : 0 ≤ K₁ := by positivity
  have h_step_39931 : 0 ≤ aux_sym_8586 := by positivity
  have h_step_43624 : 0 ≤ aux_sym_7644 := by positivity
  have h_step_23869 : 0 ≤ op := by positivity
  have hz : ∀ i : Fin 3, AuxNs207.AuxNs243 (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (nnrealDef_22 (κ := κ) J (aux_sym_1160 i)))
      (4 * aux_sym_8586) (4 * aux_sym_7644) (4 * op) := by
    intro i X hX
    have h := of_nnreal_lem_56 (h_step_24901 (aux_sym_1160 i) X hX) (aux_sym_4323 (aux_sym_1160 i))
    have h_step_19795 : ((aux_sym_4323 (aux_sym_1160 i) : ℝ≥0) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [aux_sym_4323, aux_sym_1160] <;> norm_num
    exact AuxNs1686.aux_sym_49.mono w h (by gcongr) (by gcongr) (by gcongr)
  have h_step_29399 : (1 : ℝ) ≤ ϖ := by linarith
  have h_step_44170 : (1 : ℝ≥0) ≤ ϖ := by exact_mod_cast h_step_29399
  have h_step_47700 : (0 : ℝ) < ϖ := by linarith
  have h_step_49482 : 4 * op ≤ 1 / sc.T := by
    have hx : 0 ≤ N₁ * (K₁ * (sc.T ^ 2)⁻¹) := by positivity
    have e1 : 4 * op = 80 * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) := by rw [aux_sym_9255]; ring
    have e2 : 100 * Θ * N₁ * (K₁ * (sc.T ^ 2)⁻¹) = (100 * Θ) * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) := by ring
    have h3 : 80 * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) ≤ (100 * Θ) * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) :=
      mul_le_mul_of_nonneg_right (by linarith) hx
    linarith
  have aux_sym_9572 : 1 / sc.T ≤ 1 := by rw [div_le_one aux_sym_4786]; linarith
  have h_step_51434 : (ϖ : ℝ) * (4 * aux_sym_8586 + 4 * op) + 4 ≤ R := by
    have h1 : 4 * aux_sym_8586 + 4 * op + 4 ≤ sc.G ^ 2 := by
      have : 4 * aux_sym_8586 = 8 * (N₁ * (K₁ * sc.G + 2)) := by rw [h_step_26370]; ring
      linarith
    have h2 : (ϖ : ℝ) * (4 * aux_sym_8586 + 4 * op + 4) ≤ ϖ * sc.G ^ 2 := mul_le_mul_of_nonneg_left h1 h_step_47700.le
    have e : (ϖ : ℝ) * (4 * aux_sym_8586 + 4 * op + 4) = ϖ * (4 * aux_sym_8586 + 4 * op) + 4 * ϖ := by ring
    linarith
  obtain ⟨aux_sym_9820, hzI, h_step_45221, h_step_21322, -, h_step_25907⟩ := AuxNs207.dist_le_of_nnreal_lem_11 (k := 3) (by norm_num) aux_sym_11033 h_step_44170
    (R₀ := R) (z := fun i => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (nnrealDef_22 (κ := κ) J (aux_sym_1160 i))) hz h_step_51434 B hB
  have aux_sym_2202 : AuxNs207.auxDef_4804 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have hA := h_step_25907 (1, 0) aux_sym_2202 B hB
  have aux_sym_5044 := of_nnreal_lem_56 hA 3
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ R := le_trans (one_le_mul_of_one_le_of_one_le h_step_29399 (by linarith)) h_step_13195
    exact_mod_cast this
  have h_step_23817 := hCf aux_sym_9820 R hzI h_step_45221 hR1
  have h_step_16821 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  refine AuxNs1686.aux_sym_49.mono w aux_sym_5044 ?_ ?_ ?_
  · have h1 : (R : ℝ) / ϖ ≤ R := div_le_self (by positivity) h_step_29399
    have h2 : (5 : ℝ) / ϖ ≤ 5 := div_le_self (by norm_num) h_step_29399
    have h4 : 100 * sc.G ^ 4 ≤ sc.G * sc.G ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h5 : sc.G ^ 5 ≤ sc.G ^ 10 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
    have aux_sym_6595 : sc.G ^ 5 = sc.G * sc.G ^ 4 := by ring
    have aux_sym_10106 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ aux_sym_4939
    rw [h_step_16821]
    linarith
  · have hsum : ∑ v, w.d.D (aux_sym_9820 v) ≤ 3 * (ϖ * (4 * aux_sym_7644)) := by
      rw [Fin.sum_univ_three]
      linarith [h_step_21322 0, h_step_21322 1, h_step_21322 2]
    have h_step_12408 : (0 : ℝ) ≤ R := by positivity
    have h_step_2433 : aux_sym_2554 * (R : ℝ) ^ 2 ≤ sc.G ^ 9 := by
      have h_step_10213 : (R : ℝ) ^ 2 ≤ sc.G ^ 8 := by
        calc (R : ℝ) ^ 2 ≤ (sc.G ^ 4) ^ 2 := pow_le_pow_left₀ h_step_12408 h_step_42408 2
          _ = sc.G ^ 8 := by ring
      calc aux_sym_2554 * (R : ℝ) ^ 2 ≤ sc.G * sc.G ^ 8 := mul_le_mul h_step_48514 h_step_10213 (by positivity) h_step_41509.le
        _ = sc.G ^ 9 := by ring
    have e : ((3 : ℝ≥0) : ℝ) * (w.d.D ((AuxNs207.auxDef_7061 aux_sym_11033 aux_sym_9820 R hzI).aux_sym_228.aux_sym_347
        ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) / (((3 : ℕ) : ℝ) * ϖ)) =
        w.d.D ((AuxNs207.auxDef_7061 aux_sym_11033 aux_sym_9820 R hzI).aux_sym_228.aux_sym_347
        ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) / ϖ := by
      rw [h_step_16821]
      push_cast
      field_simp
    rw [e, div_le_iff₀ h_step_47700]
    have a1 : (ϖ : ℝ) * (4 * aux_sym_7644) ≤ ϖ * (4 * sc.G ^ 8) := mul_le_mul_of_nonneg_left (by linarith) h_step_47700.le
    have a2 : sc.G ^ 9 ≤ ϖ * sc.G ^ 9 := le_mul_of_one_le_left (by positivity) h_step_29399
    have a3 : 12 * sc.G ^ 8 + sc.G ^ 9 ≤ sc.G ^ 10 := by
      have aux_sym_8407 : 100 * sc.G ^ 8 ≤ sc.G * sc.G ^ 8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have aux_sym_6691 : 100 * sc.G ^ 9 ≤ sc.G * sc.G ^ 9 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have aux_sym_1340 : sc.G ^ 9 = sc.G * sc.G ^ 8 := by ring
      have aux_sym_10327 : sc.G ^ 10 = sc.G * sc.G ^ 9 := by ring
      have aux_sym_5404 : 0 ≤ sc.G ^ 8 := by positivity
      linarith
    have aux_sym_6438 : (ϖ : ℝ) * (12 * sc.G ^ 8 + sc.G ^ 9) ≤ ϖ * sc.G ^ 10 := mul_le_mul_of_nonneg_left a3 h_step_47700.le
    have e2 : 3 * ((ϖ : ℝ) * (4 * sc.G ^ 8)) + ϖ * sc.G ^ 9 = ϖ * (12 * sc.G ^ 8 + sc.G ^ 9) := by ring
    have aux_sym_7858 : sc.G ^ 10 * (ϖ : ℝ) = ϖ * sc.G ^ 10 := by ring
    linarith
  · have h1 : (10 : ℝ) / ϖ ≤ 10 / sc.T := div_le_div_of_nonneg_left (by norm_num) aux_sym_4786 h_step_3930
    have h2 : 3 * (1 / sc.T + 10 / sc.T) = 33 / sc.T := by ring
    have h3 : 33 / sc.T ≤ 100 / sc.T := div_le_div_of_nonneg_right (by norm_num) aux_sym_4786.le
    rw [h_step_16821]
    linarith

theorem log_nnreal_le_lem_28 : ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], AuxNs3837 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.AuxNs3805 sc (Q i) a) (B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q), AuxNs2909 B →
      w.aux_sym_49 ((nnrealDef_221 ϖ R fun v => nnrealDef_22 (κ := κ) J v).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) ∧
      w.aux_sym_49 ((AuxStruct302.smul ((5 * m : ℕ) : ℝ≥0)
        (AuxStruct302.aux_decl_151 fun α : AuxStruct196 κ m => (J α.2).toAuxStruct96.toAuxStruct302)).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) := by
  obtain ⟨aux_sym_2554, h_step_48950, hCf⟩ := sum_le_lem_123
  refine ⟨40 + ⌈aux_sym_2554⌉₊, ?_⟩
  intro w sc g h_step_31412 Θ hΘ aux_sym_7601 κ m hm h_step_22233 h_step_14765 ϖ R h_step_3930 h_step_14753 h_step_13195 h_step_42408 Q _ hQ h_step_42729 a J B hB
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_4202 : Θ ^ 40 ≤ sc.T := (pow_le_pow_right₀ h_step_36657 (by omega)).trans aux_sym_7601
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := by linarith
  have h_step_41509 : 0 < sc.G := by linarith
  have h_step_48047 : Θ ≤ sc.G := by
    have : Θ ≤ Θ ^ 40 := le_self_pow₀ h_step_36657 (by norm_num)
    linarith
  have h_step_48514 : aux_sym_2554 ≤ sc.G := by
    have h1 : aux_sym_2554 ≤ ((40 + ⌈aux_sym_2554⌉₊ : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil aux_sym_2554]
    have h2 : ((40 + ⌈aux_sym_2554⌉₊ : ℕ) : ℝ) ≤ (100 : ℝ) ^ (40 + ⌈aux_sym_2554⌉₊) := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 100) : 40 + ⌈aux_sym_2554⌉₊ < 100 ^ (40 + ⌈aux_sym_2554⌉₊)).le
    have h3 : (100 : ℝ) ^ (40 + ⌈aux_sym_2554⌉₊) ≤ Θ ^ (40 + ⌈aux_sym_2554⌉₊) := pow_le_pow_left₀ (by norm_num) hΘ _
    linarith
  have he : sc.e ≤ (sc.T ^ 2)⁻¹ := by
    have h1 := h_step_31412.aux_sym_7415.1.1
    have h2 : sc.T ^ 2 ≤ sc.T ^ (40 + ⌈aux_sym_2554⌉₊) := pow_le_pow_right₀ (by linarith) (by omega)
    exact h1.trans (inv_anti₀ (by positivity) h2)
  have he₀ : 0 < (sc.T ^ 2)⁻¹ := by positivity
  have hΛ : sc.G ^ 14 ≤ sc.ω.Λ := (pow_le_pow_right₀ aux_sym_4939 (by omega)).trans h_step_31412.fld_1990
  have hcard : ((Fintype.card (AuxStruct196 κ m) + 1 : ℕ) : ℝ) = κ * (m + 1) + 1 := by
    simp [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
  have hN1 : (1 : ℝ) ≤ ((Fintype.card (AuxStruct196 κ m) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left 1 _
  have aux_sym_4271 : ((Fintype.card (AuxStruct196 κ m) + 1 : ℕ) : ℝ) ≤ 3 * Θ ^ 2 := by
    rw [hcard]
    have h_step_18868 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    nlinarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_step_37978 : ∀ α, AuxNs2909 (fun o => B o α) := aux_sym_9833.of_zmod_lem_169 (X := fun α o => B o α) hB
  exact ⟨aux_lem_11305 J B hB (hCf w) h_step_48950 h_step_48514 hΘ h_step_4202 hm h_step_22233 hN1 aux_sym_4271 he hΛ h_step_3930 h_step_13195 h_step_42408,
    nnreal_of_card_lem J B hB hΘ h_step_4202 h_step_22233 hN1 aux_sym_4271 he hΛ⟩

end aux_sym_10207.Filter.AuxNs4733

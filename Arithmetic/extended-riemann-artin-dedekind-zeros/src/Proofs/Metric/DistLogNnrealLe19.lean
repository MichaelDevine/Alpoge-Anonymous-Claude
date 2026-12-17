module

public import Proofs.Measure.MeasureZmodExp8
public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasurePrimeExpDefs
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureZmodDistLe52
public import Proofs.Measure.MeasureLogNnrealNeZero
public import Proofs.Measure.MeasureDistNnrealLe12
public import Proofs.Measure.MeasureLogNnreal10
public import Proofs.Measure.MeasurableMeasureIntegrableLe73

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.DistLogNs4

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

private theorem aux_le_lem_3964 {T M F t ε : ℝ} (hT : 2 ≤ T) (hε : ε = ((T ^ 20)⁻¹) ^ 2)
    (h_step_26114 : M ≤ T) (hF0 : 0 ≤ F) (h_step_33908 : F ≤ T) (ht : T ^ 40 ≤ t) :
    100 * (ε + √(ε + 100 * M * F / t) + √((ε + ε + 1 / t) * (F + 1)) + ε + 1 / t) ≤ 1 / T := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  have h_step_36220 : (2 : ℝ) ^ 18 ≤ T ^ 18 := pow_le_pow_left₀ (by norm_num) hT 18
  have hu : T ^ 2 * 2 ^ 18 ≤ T ^ 20 := by
    have : T ^ 20 = T ^ 2 * T ^ 18 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left h_step_36220 (by positivity)
  have hu0 : 0 < T ^ 20 := by positivity
  set s : ℝ := (T ^ 20)⁻¹ with h_step_2211
  have hs0 : 0 < s := inv_pos.2 hu0
  have aux_sym_10045 : s * T ^ 20 = 1 := inv_mul_cancel₀ hu0.ne'
  have hu1 : 1 ≤ T ^ 20 := one_le_pow₀ aux_sym_9572
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ hu1
  have h_step_29009 : s ^ 2 ≤ T * s := by nlinarith
  have aux_sym_9449 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h1t : 1 / t ≤ s ^ 2 := by
    have h_step_31637 : T ^ 40 = (T ^ 20) ^ 2 := by ring
    rw [h_step_2211, inv_pow, ← h_step_31637, one_div]
    exact inv_anti₀ (by positivity) ht
  have h_step_3573 : 0 ≤ 1 / t := by positivity
  have aux_sym_3307 : M * F ≤ T ^ 2 := by
    have := mul_le_mul h_step_26114 h_step_33908 hF0 (by linarith)
    nlinarith
  have hA : ε + 100 * M * F / t ≤ (11 * T * s) ^ 2 := by
    have e1 : 100 * M * F / t = 100 * (M * F) * (1 / t) := by ring
    have e2 : 100 * (M * F) * (1 / t) ≤ 100 * T ^ 2 * s ^ 2 := by
      have := mul_le_mul aux_sym_3307 h1t h_step_3573 (by positivity)
      nlinarith
    have aux_sym_7858 : s ^ 2 ≤ T ^ 2 * s ^ 2 := le_mul_of_one_le_left (sq_nonneg s) (by nlinarith)
    rw [e1, hε]
    nlinarith [e2, aux_sym_7858]
  have hB : (ε + ε + 1 / t) * (F + 1) ≤ (3 * T * s) ^ 2 := by
    have e1 : ε + ε + 1 / t ≤ 3 * s ^ 2 := by rw [hε]; linarith
    have e2 : F + 1 ≤ 2 * T := by linarith
    have := mul_le_mul e1 e2 (by linarith) (by positivity)
    nlinarith
  have hA' : √(ε + 100 * M * F / t) ≤ 11 * T * s :=
    (Real.sqrt_le_sqrt hA).trans_eq (Real.sqrt_sq (by positivity))
  have hB' : √((ε + ε + 1 / t) * (F + 1)) ≤ 3 * T * s :=
    (Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_sq (by positivity))
  have hfin : 1700 * T * s ≤ 1 / T := by
    rw [le_div_iff₀ aux_sym_4786]
    have : 1700 * T ^ 2 * s ≤ T ^ 20 * s := mul_le_mul_of_nonneg_right (by nlinarith) hs0.le
    nlinarith
  linarith [hε, hA', hB', hfin, h1t, h_step_29009]

theorem nnreal_ne_zero_lem_3 (hS : expNnrealDef_4) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_43816] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs124.AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo' hi' : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') → hi' ≤ 19 / 10 * lo' → lo' ≤ hi' →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ v, (|ν v| : ℝ) ≤ H) →
    ∀ (t : ℝ≥0), sc.T ^ c ≤ (t : ℝ) → (t : ℝ) ≤ lo' → 4 * hi' ≤ k * t → ((t : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (t : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, auxDef_4804 ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) →
      aux_sym_2804 ((aux_sym_5632 hν (s, 1) t R fun v => AuxNs124.auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v) N).Y Z) ≤
        aux_sym_2804 ((aux_sym_5632 hν (s, 1) t R fun v => AuxNs124.zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)).Y
          fun o => zmodDef_292 (B' o) (Z o)) + aux_sym_7357.aux_decl_302 sc 4 := by
  obtain ⟨aux_sym_519, hB⟩ := AuxNs124.AuxNs5405.dist_nnreal_lem_3 hS 40
  obtain ⟨cS, h_step_50624⟩ := AuxNs124.log_nnreal_ne_zero_lem_10 hS 40
  obtain ⟨aux_sym_2847, hR⟩ := AuxNs124.AuxNs5731.nnreal_le_lem_6 hS 40
  refine ⟨aux_sym_519 + cS + aux_sym_2847 + 40, ?_⟩
  intro c hc w sc g h_step_5876 hG σ Pl h_step_43816 _ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo' hi' hsupp hhi h_step_26770 J k ν hν hk
    h_step_33949 h_step_11153 t h_step_23726 h_step_30750 aux_sym_7550 hΛ R hR1 h_step_2433 s hs h_step_53213 B' Z h_step_55531
  have aux_sym_10464 : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hC.prime.two_le) hC.aux_sym_8688
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_13241 : sc.T ^ 40 ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_15825 : sc.T ^ 40 ≤ (t : ℝ) := h_step_13241.trans h_step_23726
  have aux_sym_799 : (1 : ℝ) ≤ (t : ℝ) := (one_le_pow₀ aux_sym_9572).trans h_step_15825
  have h_step_46994 : (1 : ℝ≥0) ≤ t := by exact_mod_cast aux_sym_799
  have aux_sym_9449 : (0 : ℝ≥0) < t := lt_of_lt_of_le one_pos h_step_46994
  set ε : ℝ := (sc.T ^ 40)⁻¹ with h_step_14735
  have hε0 : 0 ≤ ε := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have hρ : sc.G ^ 5 ≤ (R : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith [mul_comm (t : ℝ) (sc.G ^ 5)]
  have hrange := fun v => hR c (by omega) w sc g h_step_5876 hG e st m l L q₀ N Q H hC J (ν v) (h_step_11153 v) _ hρ
  have aux_sym_4595 := h_step_50624 c (by omega) w sc g h_step_5876 hG e st m l L q₀ N Q H hC lo' hi' hsupp hhi h_step_26770 J ν hν hk h_step_33949 h_step_11153 t
    h_step_46994 h_step_30750 aux_sym_7550 hΛ R hR1 h_step_2433 s hs h_step_53213 B' Z h_step_55531
  have h₀ : ∀ v, dist ((AuxNs124.zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)).Y (fun o => zmodDef_292 (B' o) (Z o)) ⊞₂
      aux_sym_9505 w.A.toAuxStruct53 B') ((AuxNs124.auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v) N).Y Z ⊞₂
      aux_sym_9505 w.A.toAuxStruct53 B') ≤ ε := fun v =>
    hB c (by omega) w sc g h_step_5876 hG e st m l L q₀ N Q H hC J (ν v) (h_step_11153 v) B' Z h_step_55531
  have hK := aux_sym_7357.dist_le_of_nnreal_lem_75 (by omega : 0 < k) hν hs aux_sym_9449 (R := R)
    (fun v => AuxNs124.zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v))
    (fun v => AuxNs124.auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v) N)
    (fun V : Box Q × Box N => zmodDef_292 V.1 V.2) AuxNs124.aux_lem_29417 (e₀ := ε)
    (e₁ := ε + 100 * Fintype.card σ * √(∑ α, Real.log (Q α)) / t)
    (o := ε) hε0 hε0 (fun v => (hrange v).1) (fun v => (hrange v).2) (B := B') (X := Z) h_step_55531 h₀ aux_sym_4595
  have h_step_607 := AuxNs124.AuxNs5731.log_sum_eq_lem_41 w B' Z h_step_55531
  have hF0 : 0 ≤ aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B') := aux_sym_6881 _
  have hsq : √(∑ α, Real.log (Q α)) = aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B') := by
    rw [← h_step_607, Real.sqrt_sq hF0]
  rw [hsq] at hK
  have h_step_26114 : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have h_step_33816 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_fld_21 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have h_step_33908 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B') ≤ sc.T := by
    have h2 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B') ^ 2 ≤ sc.T ^ 2 := by
      rw [h_step_607]
      have := mul_le_mul_of_nonneg_right h_step_26114 (by linarith : (0 : ℝ) ≤ sc.T / 100)
      nlinarith
    exact (pow_le_pow_iff_left₀ hF0 (by linarith) two_ne_zero).1 h2
  have h_step_21562 := aux_le_lem_3964 (ε := ε) aux_sym_10464 (by rw [h_step_14735]; ring) h_step_26114 hF0 h_step_33908 h_step_15825
  generalize (AuxNs207.aux_sym_5632 hν (s, 1) t R fun v => AuxNs124.auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v) N).Y Z = aux_sym_10735
    at hK ⊢
  generalize (AuxNs207.aux_sym_5632 hν (s, 1) t R fun v => AuxNs124.zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)).Y
    (fun o => zmodDef_292 (B' o) (Z o)) = aux_sym_3429 at hK ⊢
  generalize aux_sym_9505 w.A.toAuxStruct53 B' = aux_sym_6220 at hK h_step_21562
  have h_step_35581 : aux_sym_2804 aux_sym_10735 ≤ aux_sym_2804 aux_sym_3429 + dist (aux_sym_3429 ⊞₂ aux_sym_6220) (aux_sym_10735 ⊞₂ aux_sym_6220) := by
    have h1 : aux_sym_2804 aux_sym_10735 = dist aux_sym_6220 (aux_sym_10735 ⊞₂ aux_sym_6220) := by rw [aux_sym_4249.aux_sym_10020.aux_sym_7494, aux_sym_4249.aux_sym_10020.dist_eq_lem_127]
    have h2 : aux_sym_2804 aux_sym_3429 = dist aux_sym_6220 (aux_sym_3429 ⊞₂ aux_sym_6220) := by rw [aux_sym_4249.aux_sym_10020.aux_sym_7494, aux_sym_4249.aux_sym_10020.dist_eq_lem_127]
    rw [h1, h2]
    exact dist_triangle _ _ _
  have h_step_1806 : 1 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 4 := by
    unfold aux_sym_7357.aux_decl_302
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  linarith

end aux_sym_10207.aux_sym_5838.DistLogNs4

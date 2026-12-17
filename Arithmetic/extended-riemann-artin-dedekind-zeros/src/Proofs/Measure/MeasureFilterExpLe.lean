module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureZmodDist27
public import Proofs.Measure.MeasureZmodFilter45
public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasureLogNnreal11
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureDistNnreal2
public import Proofs.Measure.MeasureNnreal4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_10207.aux_sym_142.MeasureFilterNs23

theorem aux_le_lem_3694 {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) {N : ℕ} (hN : N ≠ 0) (h : a ^ N ≤ T) :
    a ≤ T ^ (1 / (N : ℝ)) := by
  rw [← pow_le_pow_iff_left₀ ha (Real.rpow_nonneg hT _) hN, ← Real.rpow_natCast (T ^ (1 / (N : ℝ))),
    ← Real.rpow_mul hT, one_div_mul_cancel (Nat.cast_ne_zero.2 hN), Real.rpow_one]
  exact h

theorem sqrt_le_lem_10 {n D : ℝ} (hn : 1 ≤ n) (hD : 0 ≤ D) : Real.sqrt (n * D ^ 2) ≤ n * D := by
  have h0 : 0 ≤ n * D ^ 2 * (n - 1) := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg D)) (by linarith)
  calc Real.sqrt (n * D ^ 2) ≤ Real.sqrt ((n * D) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = n * D := Real.sqrt_sq (mul_nonneg (by linarith) hD)

theorem aux_le_lem_3589 {T r : ℝ} (hT : 1 ≤ T) (hr : 0 ≤ r) (hx : r + 100 ≤ T ^ (1 / 1000 : ℝ)) :
    18 * (r + 1) ^ 2 * T ^ (-(1 / 3 : ℝ)) ≤ T ^ (-(1 / 243 : ℝ)) := by
  have aux_sym_4786 : 0 < T := by linarith
  have hx3 : (T ^ (1 / 1000 : ℝ)) ^ 3 = T ^ (3 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast (T ^ (1 / 1000 : ℝ)) 3, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have hle : 18 * (r + 1) ^ 2 ≤ (T ^ (1 / 1000 : ℝ)) ^ 3 := by
    have h1 : (r + 1) ^ 2 ≤ (T ^ (1 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc 18 * (r + 1) ^ 2 ≤ T ^ (1 / 1000 : ℝ) * (T ^ (1 / 1000 : ℝ)) ^ 2 :=
          mul_le_mul (by linarith) h1 (by positivity) (by linarith)
      _ = (T ^ (1 / 1000 : ℝ)) ^ 3 := by ring
  calc 18 * (r + 1) ^ 2 * T ^ (-(1 / 3 : ℝ)) ≤ (T ^ (1 / 1000 : ℝ)) ^ 3 * T ^ (-(1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg aux_sym_4786.le _)
    _ = T ^ ((3 / 1000 : ℝ) + -(1 / 3 : ℝ)) := by rw [hx3, ← Real.rpow_add aux_sym_4786]
    _ ≤ T ^ (-(1 / 243 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem aux_le_lem_1968 {T β ϖ : ℝ} (hT : 1 ≤ T) (hx : 100 ≤ T ^ (1 / 1000 : ℝ)) (hβ : T ≤ β) (hϖ : 2 / 5 * β ≤ ϖ) :
    3 * (4 * (2 * T ^ (-(1 / 243 : ℝ))) + 20 * T ^ (-(1 / 243 : ℝ)) + 100 / ϖ) ≤ 20 * T ^ (-(1 / 729 : ℝ)) := by
  have aux_sym_4786 : 0 < T := by linarith
  have h5 : 0 ≤ T ^ (-(1 / 243 : ℝ)) := Real.rpow_nonneg aux_sym_4786.le _
  have aux_sym_10106 : 0 ≤ T ^ (-(1 / 729 : ℝ)) := Real.rpow_nonneg aux_sym_4786.le _
  have h1 : 84 * T ^ (-(1 / 243 : ℝ)) ≤ T ^ (-(1 / 729 : ℝ)) := by
    calc 84 * T ^ (-(1 / 243 : ℝ)) ≤ T ^ (1 / 1000 : ℝ) * T ^ (-(1 / 243 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) h5
      _ = T ^ ((1 / 1000 : ℝ) + -(1 / 243 : ℝ)) := (Real.rpow_add aux_sym_4786 _ _).symm
      _ ≤ T ^ (-(1 / 729 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have h_step_47700 : 0 < ϖ := by linarith
  have h2 : 3 * (100 / ϖ) ≤ 750 / T := by
    rw [← mul_div_assoc, div_le_div_iff₀ h_step_47700 aux_sym_4786]
    linarith
  have h3 : 750 / T ≤ T ^ (-(1 / 729 : ℝ)) := by
    have hxx : T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ) = T ^ (2 / 1000 : ℝ) := by
      rw [← Real.rpow_add aux_sym_4786]
      norm_num
    calc 750 / T ≤ T ^ (2 / 1000 : ℝ) / T := by
          rw [div_le_div_iff_of_pos_right aux_sym_4786, ← hxx]
          nlinarith
      _ = T ^ ((2 / 1000 : ℝ) - 1) := (Real.rpow_sub_one aux_sym_4786.ne' _).symm
      _ ≤ T ^ (-(1 / 729 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  generalize 100 / ϖ = A at h2 ⊢
  generalize 750 / T = B at h2 h3
  linarith

end aux_sym_10207.aux_sym_142.MeasureFilterNs23

namespace aux_sym_10207.aux_sym_142.AuxNs2784
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207

set_option maxHeartbeats 800000 in
theorem of_log_nnreal_lem_20 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {r : ℕ}
    (hx : (r : ℝ) + 100 ≤ sc.T ^ (1 / 1000 : ℝ))
    {Q Q' q q' : ℕ} [NeZero Q] [NeZero Q'] [NeZero q] [NeZero q']
    (h_step_52193 : (q' : ℝ) * sc.T ^ 10 ≤ Q') (h_step_3981 : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_step_22689 : (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q)
    (h_step_6634 : Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} {g' : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (hab : ∀ α m μ, g' α m μ ≤ a m μ)
    (aux_sym_6957 : ∀ α, w.AuxNs3805 sc Q (g' α)) (J : w.AuxNs3805 sc q a) (v : AuxNs269) (aux_sym_6589 : ∀ u : ℤ, v = some u → |u| ≤ 2) :
    Le zmodDef_292 (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (r + 1) => Q') v 0 (aux_sym_86.zmodNnrealDef_29 (Q := fun _ => Q) 0 aux_sym_6957))
      (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (r + 1) => q') v 0 (aux_sym_86.zmodNnrealDef_29 (Q := fun _ => q) 0 fun _ => J))
      (2 * aux_sym_7357.aux_decl_302 sc 5) := by
  classical
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : 0 < sc.T := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) = r + 1 := by simp
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hcard]; linarith
  have h_step_4010 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  have h_step_37645 : 0 ≤ Real.log (Q' : ℝ) := Real.log_natCast_nonneg Q'
  have aux_sym_2708 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have hQq : (q : ℝ) * sc.T ^ 4 ≤ Q := le_trans (mul_le_mul_of_nonneg_left aux_sym_2708 (Nat.cast_nonneg _)) h_step_3981
  have h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_14262 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hxx : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ ((1 / 1000 : ℝ) + 1 / 1000) :=
          (Real.rpow_add aux_sym_4786 _ _).symm
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_2075 : 0 ≤ aux_sym_7357.aux_decl_302 sc 1 := Real.rpow_nonneg aux_sym_4786.le _
  have he1 : aux_sym_7357.aux_decl_302 sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by rw [aux_sym_7357.aux_decl_302]; norm_num
  have h_step_18935 : aux_sym_7357.aux_decl_302 sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by rw [aux_sym_7357.aux_decl_302]; norm_num
  have hc : ∀ α : Unit × Fin (r + 1), ((((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0 : ℝ≥0) : ℝ) ≤ r := fun α => by
    simp only [add_zero, NNReal.coe_natCast]
    exact_mod_cast Nat.sub_le _ _
  have h1 : ∀ α : Unit × Fin (r + 1), Le (aux_sym_7357.zmodDef_178 Q q)
      (AuxStruct302.smul ((((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0)) (aux_sym_6957 α).toAuxStruct96.toAuxStruct302)
      (AuxStruct302.smul ((((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0)) J.toAuxStruct96.toAuxStruct302) (r * aux_sym_7357.aux_decl_302 sc 1) := fun α =>
    AuxNs207.aux_lem_29511 (AuxNs207.aux_lem_6993 (aux_sym_7357.of_log_lem_23 (hab α) (aux_sym_6957 α) J hQq hT h_step_49029) _)
      (mul_le_mul_of_nonneg_right (hc α) h_step_2075)
  have hpi : Le zmodDef_292 (aux_sym_86.zmodNnrealDef_29 (Q := fun _ => Q) 0 aux_sym_6957) (aux_sym_86.zmodNnrealDef_29 (Q := fun _ => q) 0 fun _ => J)
      (Real.sqrt (∑ _α : Unit × Fin (r + 1), ((r : ℝ) * aux_sym_7357.aux_decl_302 sc 1) ^ 2)) := AuxNs207.sqrt_sum_lem_2 h1
  have hsq : Real.sqrt (∑ _α : Unit × Fin (r + 1), ((r : ℝ) * aux_sym_7357.aux_decl_302 sc 1) ^ 2) ≤ (r + 1) * (r * aux_sym_7357.aux_decl_302 sc 1) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    exact MeasureFilterNs23.sqrt_le_lem_10 (by linarith) (mul_nonneg hr0 h_step_2075)
  have aux_sym_3024 := card_of_log_nnreal_lem_4 hT (Φ := Unit) (r := r) 0 hnm (Q := fun _ => Q) (fun _ => h_step_49029) aux_sym_6957
    (S := (r + 1) * Real.log Q) (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard])
  have hS : Real.log (∏ _α : Unit × Fin (r + 1), (Q : ℝ)) ≤ (r + 1) * Real.log Q := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hcard]
  have aux_sym_5417 : Real.log (∏ _α : Unit × Fin (r + 1), (Q' : ℝ)) + Real.log (∏ _α : Unit × Fin (r + 1), (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Real.log_pow, Real.log_pow, hcard]
    have h2 : ((r : ℝ) + 1) * (Real.log Q + Real.log Q') ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul (by linarith) h_step_6634 (by linarith) (Real.rpow_nonneg aux_sym_4786.le _)
    have h3 : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_add aux_sym_4786]
      exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    linarith
  have hq : ∀ _α _β : Unit × Fin (r + 1), (3 : ℝ) ^ r * (r + 1) * (q' : ℝ) * sc.T ^ 4 ≤ q := fun _ _ => by
    have h0 : (0 : ℝ) ≤ (q' : ℝ) * 3 ^ r * (r + 1) := by positivity
    calc (3 : ℝ) ^ r * (r + 1) * q' * sc.T ^ 4 = ((q' : ℝ) * 3 ^ r * (r + 1)) * sc.T ^ 4 := by ring
      _ ≤ ((q' : ℝ) * 3 ^ r * (r + 1)) * sc.T ^ 10 := mul_le_mul_of_nonneg_left aux_sym_2708 h0
      _ ≤ q := h_step_22689
  have h_step_1308 := aux_sym_86.of_zmod_log_lem_5 (Q := fun _ => Q) (q := fun _ => q) (Q' := fun _ => Q') (q' := fun _ => q')
    hT v aux_sym_6589 0 (by simp only [NNReal.coe_zero, add_zero]; linarith) _ _ (AuxNs207.aux_lem_29511 hpi hsq) aux_sym_3024 hS
    (fun _ => le_trans (mul_le_mul_of_nonneg_left aux_sym_2708 (Nat.cast_nonneg _)) h_step_52193) hq aux_sym_5417 hnm
  refine AuxNs207.aux_lem_29511 h_step_1308 ?_
  have h_step_49971 : ((r : ℝ) + 1) * Real.log Q ≤ sc.T := by
    have : ((r : ℝ) + 1) * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul (by linarith) h_step_49029 h_step_4010 (Real.rpow_nonneg aux_sym_4786.le _)
    linarith
  have hk : aux_sym_406 (sc.T ^ (-3 : ℝ)) (((r : ℝ) + 1) * Real.log Q) ≤ 2 * aux_sym_7357.aux_decl_302 sc 1 := by
    rw [he1]
    unfold aux_sym_406
    have ha : (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_mul aux_sym_4786.le]
      exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    have hb : sc.T ^ (-3 : ℝ) * (((r : ℝ) + 1) * Real.log Q) ≤ sc.T ^ (-(2 / 3 : ℝ)) := by
      calc sc.T ^ (-3 : ℝ) * (((r : ℝ) + 1) * Real.log Q) ≤ sc.T ^ (-3 : ℝ) * sc.T :=
            mul_le_mul_of_nonneg_left h_step_49971 (Real.rpow_nonneg aux_sym_4786.le _)
        _ = sc.T ^ ((-3 : ℝ) + 1) := by rw [Real.rpow_add aux_sym_4786, Real.rpow_one]
        _ ≤ sc.T ^ (-(2 / 3 : ℝ)) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    have h_step_49918 : (2 * sc.T ^ (-(1 / 3 : ℝ))) ^ 2 = 4 * sc.T ^ (-(2 / 3 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (sc.T ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul aux_sym_4786.le]
      norm_num
    have h2n : 0 ≤ 2 * sc.T ^ (-(1 / 3 : ℝ)) := mul_nonneg (by norm_num) (Real.rpow_nonneg aux_sym_4786.le _)
    calc Real.sqrt (3 * (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + sc.T ^ (-3 : ℝ) * (((r : ℝ) + 1) * Real.log Q))
        ≤ Real.sqrt ((2 * sc.T ^ (-(1 / 3 : ℝ))) ^ 2) := Real.sqrt_le_sqrt (by rw [h_step_49918]; linarith)
      _ = 2 * sc.T ^ (-(1 / 3 : ℝ)) := Real.sqrt_sq h2n
  have aux_sym_9897 : Real.sqrt (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ r + 1 := by
    rw [hcard]
    calc Real.sqrt ((r : ℝ) + 1) ≤ Real.sqrt (((r : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = r + 1 := Real.sqrt_sq (by linarith)
  have a3 := MeasureFilterNs23.aux_le_lem_3589 aux_sym_9572 hr0 hx
  rw [← he1, ← h_step_18935] at a3
  simp only [NNReal.coe_zero, add_zero]
  have a1 : (r : ℝ) * aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤
      r * aux_sym_7357.aux_decl_302 sc 1 * (r + 1) := mul_le_mul_of_nonneg_left aux_sym_9897 (mul_nonneg hr0 h_step_2075)
  have a2 : 8 * (r : ℝ) * aux_sym_406 (sc.T ^ (-3 : ℝ)) (((r : ℝ) + 1) * Real.log Q) ≤ 8 * r * (2 * aux_sym_7357.aux_decl_302 sc 1) :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  nlinarith [mul_nonneg (mul_nonneg hr0 hr0) h_step_2075, mul_nonneg hr0 h_step_2075]

end aux_sym_10207.aux_sym_142.AuxNs2784

namespace aux_sym_10207.aux_sym_142
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

set_option maxHeartbeats 800000 in
theorem exp_log_ne_zero_lem : ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → aux_sym_7357.auxDef_12108 sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ r → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.aux_sym_2084 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q Q' q q' : ℕ) [NeZero Q] [NeZero Q'] [NeZero q] [NeZero q'], (q' : ℝ) * sc.T ^ 10 ≤ Q' → (q : ℝ) * sc.T ^ 10 ≤ Q →
      (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) →
      10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' →
    ∀ (J₁ : ∀ α, w.AuxNs3805 sc Q (nnrealDef_126 g f r k α)) (aux_sym_1634 : ∀ α, w.AuxNs3805 sc Q (nnrealDef_209 g f r m α))
      (J : w.AuxNs3805 sc q (nnrealFinsetIndicatorDef_6 g f)),
      Le zmodDef_292 (zmodNnrealDef_25 r k m J₁ aux_sym_1634 Q' ϖ R) (zmodNnrealDef r 0 J q' ϖ R) (20 * aux_sym_7357.aux_decl_302 sc 6) := by
  refine ⟨2000, ?_⟩
  intro w sc g h_step_5876 h_step_1124 hT h_step_26141 Θ r m k h_step_7271 h_step_15528 h_step_44660 h_step_8765 hΘ h_step_41210 h_step_21254 h_step_25220 h_step_25340 ϖ i₀ h_step_1498 hϖ f _hf h_step_26939 R hR
    h_step_12108 Q Q' q q' _ _ _ _ h_step_52193 h_step_3981 h_step_3266 h_step_22689 h_step_6634 h_step_7959 hτ J₁ aux_sym_1634 J
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : 0 < sc.T := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_step_8675 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := MeasureFilterNs23.aux_le_lem_3694 (pow_nonneg (by linarith : (0 : ℝ) ≤ Θ) 2) aux_sym_4786.le (N := 1000) (by norm_num)
      (by rw [← pow_mul]; exact h_step_41210)
    simpa using h
  have hx : (r : ℝ) + 100 ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  obtain ⟨-, hW⟩ := h_step_5876
  unfold aux_sym_4585 at hW
  obtain ⟨-, -, h_step_49283, -⟩ := hW
  have hβ : sc.T ≤ g.β := le_trans (le_self_pow₀ aux_sym_9572 (by norm_num)) h_step_49283
  have h_step_47700 : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [hϖ]
    have := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg i₀) g.fld_2681.le)
    nlinarith [g.fld_2271]
  have h_step_11696 : (0 : ℝ) < ϖ := by linarith [g.fld_2271]
  have h_step_2318 : (0 : ℝ≥0) < ϖ := NNReal.coe_pos.1 h_step_11696
  have h_step_50127 : sc.G ^ 2 ≤ (R : ℝ) / (ϖ : ℝ) := (le_div_iff₀ h_step_11696).2 (by linarith)
  have h_step_32714 : (q' : ℝ) ≤ Q' := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ aux_sym_9572)) h_step_52193
  have h_step_1338 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' := le_trans hτ (mul_le_mul_of_nonneg_left h_step_32714 sc.aux_sym_3445.le)
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by simp; linarith
  have h_step_19795 : ∀ v : AuxNs269, ((aux_sym_4323 v : ℝ≥0) : ℝ) ≤ 4 := fun v => by cases v <;> norm_num [aux_sym_4323]
  have h0 : ∀ v : AuxNs269, aux_sym_8906 0 v = 0 := fun v => by cases v <;> simp [aux_sym_8906]
  have h_step_18935 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := Real.rpow_nonneg aux_sym_4786.le _
  have hE : ∀ v : AuxNs269, (∀ u : ℤ, v = some u → |u| ≤ 2) → ∀ {g' : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0},
      (∀ α m μ, g' α m μ ≤ nnrealFinsetIndicatorDef_6 g f m μ) → ∀ aux_sym_6957 : ∀ α, w.AuxNs3805 sc Q (g' α),
      Le zmodDef_292 (AuxStruct302.smul (aux_sym_4323 v) (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (r + 1) => Q') v 0 (aux_sym_86.zmodNnrealDef_29 (Q := fun _ => Q) 0 aux_sym_6957)))
        (AuxStruct302.smul (aux_sym_4323 v) (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (r + 1) => q') v (aux_sym_8906 0 v)
          (aux_sym_86.zmodNnrealDef_29 (Q := fun _ => q) (aux_sym_8906 0 v) fun _ => J))) (4 * (2 * aux_sym_7357.aux_decl_302 sc 5)) := by
    intro v aux_sym_6589 g' hab aux_sym_6957
    rw [h0 v]
    refine AuxNs207.aux_lem_29511 (AuxNs207.aux_lem_6993 (AuxNs2784.of_log_nnreal_lem_20 hT hx h_step_52193 h_step_3981 h_step_22689 h_step_6634 hab aux_sym_6957 J v aux_sym_6589) _) ?_
    exact mul_le_mul_of_nonneg_right (h_step_19795 v) (by linarith)
  have hIs : ∀ v : AuxNs269, (∀ u : ℤ, v = some u → |u| ≤ 2) → ∀ {g' : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
      (aux_sym_6957 : ∀ α, w.AuxNs3805 sc Q (g' α)),
      AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (r + 1) => Q') v 0 (aux_sym_86.zmodNnrealDef_29 (Q := fun _ => Q) 0 aux_sym_6957)))
        ((R : ℝ) / (ϖ : ℝ)) (aux_sym_7357.aux_decl_302 sc 5) := by
    intro v aux_sym_6589 g' aux_sym_6957
    refine AuxNs200.MeasureNnrealNs5.aux_lem_6665 (aux_sym_86.of_log_nnreal_lem_12 (Q' := fun _ => Q') hT v aux_sym_6589 0 (aux_sym_4323 v) ?_ aux_sym_6957 (fun _ => h_step_1338)
      (fun _ => h_step_6634) hnm) h_step_50127
    have := h_step_19795 v
    simp only [NNReal.coe_zero, add_zero]
    linarith
  have h_step_3346 : ∀ v : AuxNs269, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (r + 1) => q') v (aux_sym_8906 0 v)
          (aux_sym_86.zmodNnrealDef_29 (Q := fun _ => q) (aux_sym_8906 0 v) fun _ => J))) ((R : ℝ) / (ϖ : ℝ)) (aux_sym_7357.aux_decl_302 sc 5) := by
    intro v aux_sym_6589
    rw [h0 v]
    refine AuxNs200.MeasureNnrealNs5.aux_lem_6665 (aux_sym_86.of_log_nnreal_lem_12 (Q' := fun _ => q') hT v aux_sym_6589 0 (aux_sym_4323 v) ?_ (fun _ => J)
      (fun _ => hτ) (fun _ => h_step_7959) hnm) h_step_50127
    have := h_step_19795 v
    simp only [NNReal.coe_zero, add_zero]
    linarith
  have aux_sym_8976 : ∀ α m' μ, nnrealDef_126 g f r k α m' μ ≤ nnrealFinsetIndicatorDef_6 g f m' μ := fun α m' μ => by
    unfold nnrealDef_126; split_ifs <;> simp
  have h_step_30432 : ∀ α m' μ, nnrealDef_209 g f r m α m' μ ≤ nnrealFinsetIndicatorDef_6 g f m' μ := fun α m' μ => by
    unfold nnrealDef_209; split_ifs <;> simp
  have aux_sym_3668 : ∀ u : ℤ, (some (-2) : AuxNs269) = some u → |u| ≤ 2 := fun u hu => by
    obtain rfl := Option.some.inj hu; norm_num
  have hm1 : ∀ u : ℤ, (some (-1) : AuxNs269) = some u → |u| ≤ 2 := fun u hu => by
    obtain rfl := Option.some.inj hu; norm_num
  have hinf : ∀ u : ℤ, (none : AuxNs269) = some u → |u| ≤ 2 := fun u hu => by simp at hu
  have aux_sym_2202 : AuxNs207.auxDef_4804 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩
  unfold zmodNnrealDef_25 zmodNnrealDef nnrealDef_221
  refine AuxNs207.aux_lem_29511 (AuxNs207.aux_lem_6993 (AuxNs207.of_nnreal_lem_162 aux_sym_11033 aux_sym_2202 (by norm_num) h_step_2318 (δ := 4 * (2 * aux_sym_7357.aux_decl_302 sc 5))
    (o := aux_sym_7357.aux_decl_302 sc 5) ?_ ?_ ?_) 3) ?_
  · intro i
    fin_cases i
    · exact hE none hinf h_step_30432 aux_sym_1634
    · exact hE (some (-2)) aux_sym_3668 aux_sym_8976 J₁
    · exact hE (some (-1)) hm1 aux_sym_8976 J₁
  · intro i
    fin_cases i
    · exact hIs none hinf aux_sym_1634
    · exact hIs (some (-2)) aux_sym_3668 J₁
    · exact hIs (some (-1)) hm1 J₁
  · intro i
    fin_cases i
    · exact h_step_3346 none hinf
    · exact h_step_3346 (some (-2)) aux_sym_3668
    · exact h_step_3346 (some (-1)) hm1
  · have hF := MeasureFilterNs23.aux_le_lem_1968 aux_sym_9572 (by linarith) hβ h_step_47700
    have h_step_28215 : aux_sym_7357.aux_decl_302 sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by rw [aux_sym_7357.aux_decl_302]; norm_num
    have h_step_15564 : aux_sym_7357.aux_decl_302 sc 6 = sc.T ^ (-(1 / 729 : ℝ)) := by rw [aux_sym_7357.aux_decl_302]; norm_num
    rw [← h_step_28215, ← h_step_15564] at hF
    push_cast
    linarith

end aux_sym_10207.aux_sym_142


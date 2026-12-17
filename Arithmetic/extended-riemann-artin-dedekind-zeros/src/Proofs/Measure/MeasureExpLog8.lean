module

public import Proofs.Measure.MeasureZmodPrime83
public import Proofs.Measure.MeasurableMeasureExp12
public import Proofs.Finset.LogFinsetCardNonempty

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4430

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem aux_lem_12702 {c j : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {T'' : ℝ} (hW : aux_sym_4585 c sc g sc.T) (h_step_23329 : sc.T ≤ T'')
    (aux_sym_5406 : T'' ^ j ≤ sc.T ^ c) (hb : (g.β * T'') ^ j ≤ (g.β * sc.T) ^ c) : aux_sym_4585 j sc g T'' := by
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩ := hW
  have aux_sym_4786 : 0 < T'' := by linarith [sc.aux_sym_5686]
  refine ⟨h1.trans h_step_23329, h2.trans h_step_23329, aux_sym_5406.trans h3, hb.trans h4, hb.trans h5, aux_sym_10106, fun P hP => ?_, h_step_21241⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (sc.T ^ c)⁻¹ ≤ (T'' ^ j)⁻¹ := inv_anti₀ (by positivity) aux_sym_5406
  gcongr

theorem aux_lem_4358 (sc : AuxStruct286) {β : ℝ} (hβ : 1 ≤ β) {C k cH : ℕ}
    (hC : 10 * (cH + 1) * (2 * k + 3) + 30 * k + 40 ≤ C) (hY : (β * sc.T) ^ C ≤ sc.Y) (q : ℕ) [NeZero q]
    (h_step_7959 : Real.log q ≤ sc.T / 4) :
    ∃ (Q₀ : ℕ) (_ : NeZero Q₀), (q : ℝ) * (4 * sc.T) ^ (k + 10) ≤ Q₀ ∧
      sc.Y ^ sc.n * (β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ Q₀ ∧ Real.log Q₀ ≤ 2 * sc.T := by
  have hT := sc.aux_sym_5686
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have h_step_10118 := AuxStruct286.aux_le_lem_7825 sc
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.aux_sym_1418
  have h_step_8188 : Real.log sc.Y ≤ sc.T := by nlinarith [sc.log_fld_46, h_step_10118.2.1]
  have h_step_18580 : 0 ≤ Real.log β := Real.log_nonneg hβ
  have h_step_8674 : Real.log 4 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  have h_step_31917 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_56032 : Real.log (β * sc.T) = Real.log β + Real.log sc.T :=
    Real.log_mul (by positivity) (by positivity)
  have aux_sym_6910 : (C : ℝ) * Real.log (β * sc.T) ≤ sc.T := by
    have hpos : 0 < (β * sc.T) ^ C := pow_pos (by nlinarith) C
    have h1 : Real.log ((β * sc.T) ^ C) ≤ Real.log sc.Y := Real.log_le_log hpos hY
    rw [Real.log_pow] at h1
    linarith
  have h_step_41741 : 0 ≤ Real.log (β * sc.T) := by rw [h_step_56032]; linarith
  have h_step_46586 : Real.log (4 * sc.T) ≤ 2 * Real.log (β * sc.T) := by
    rw [Real.log_mul (by norm_num) (by positivity), h_step_56032]; linarith
  have h_step_42976 : Real.log (β * (4 * sc.T) ^ (k + 1)) ≤ (2 * k + 3) * Real.log (β * sc.T) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    have : Real.log β ≤ Real.log (β * sc.T) := by rw [h_step_56032]; linarith
    nlinarith
  have aux_sym_9197 : 4 * ((k : ℝ) + 10) * Real.log (β * sc.T) ≤ C * Real.log (β * sc.T) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 4 * (k + 10) ≤ C by omega)) h_step_41741
  have aux_sym_2752 : 2 * (cH : ℝ) * (2 * k + 3) * Real.log (β * sc.T) ≤ C * Real.log (β * sc.T) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 * cH * (2 * k + 3) ≤ C by nlinarith)) h_step_41741
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have h_step_33655 : 0 < sc.Y := by linarith [h_step_10118.1]
  have h_step_2996 : 1 ≤ (q : ℝ) * (4 * sc.T) ^ (k + 10) :=
    one_le_mul_of_one_le_of_one_le aux_sym_1386 (one_le_pow₀ (by linarith))
  have h_step_48248 : Real.log ((q : ℝ) * (4 * sc.T) ^ (k + 10)) ≤ 3 * sc.T / 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have e1 : ((k + 10 : ℕ) : ℝ) = (k : ℝ) + 10 := by push_cast; ring
    rw [e1]
    have h1 : ((k : ℝ) + 10) * Real.log (4 * sc.T) ≤ ((k : ℝ) + 10) * (2 * Real.log (β * sc.T)) :=
      mul_le_mul_of_nonneg_left h_step_46586 (by positivity)
    linarith
  have h_step_12781 : Real.log (sc.Y ^ sc.n * (β * (4 * sc.T) ^ (k + 1)) ^ cH) ≤ 3 * sc.T / 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (cH : ℝ) * Real.log (β * (4 * sc.T) ^ (k + 1)) ≤
        (cH : ℝ) * ((2 * k + 3) * Real.log (β * sc.T)) :=
      mul_le_mul_of_nonneg_left h_step_42976 (Nat.cast_nonneg _)
    have h3 := sc.log_fld_46
    linarith
  obtain ⟨M, hM1, hM2, h_step_50255, h_step_14570⟩ : ∃ M : ℝ, (q : ℝ) * (4 * sc.T) ^ (k + 10) ≤ M ∧
      sc.Y ^ sc.n * (β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ M ∧ 1 ≤ M ∧ Real.log M ≤ 3 * sc.T / 2 := by
    rcases le_total ((q : ℝ) * (4 * sc.T) ^ (k + 10)) (sc.Y ^ sc.n * (β * (4 * sc.T) ^ (k + 1)) ^ cH) with h | h
    · exact ⟨_, h, le_rfl, h_step_2996.trans h, h_step_12781⟩
    · exact ⟨_, le_rfl, h, h_step_2996, h_step_48248⟩
  have h_step_20239 : 0 < ⌈M⌉₊ := Nat.ceil_pos.2 (by linarith)
  have h_step_4391 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have h_step_51137 : (⌈M⌉₊ : ℝ) ≤ 2 * M := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  refine ⟨⌈M⌉₊, ⟨h_step_20239.ne'⟩, hM1.trans h_step_4391, hM2.trans h_step_4391, ?_⟩
  have h1 := Real.log_le_log (by positivity) h_step_51137
  rw [Real.log_mul (by norm_num) (by linarith)] at h1
  have := Real.log_two_lt_d9
  linarith

set_option maxHeartbeats 800000 in
theorem nnreal_le_lem_55 (hS : expNnrealDef_4) (k : ℕ) :
    ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      AuxNs1802 c sc g q₀ l L m a q →
      ∃ (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹),
        AuxNs1802 k (auxDef_3140 sc k hG he) g q₀ l L m a q ∧ (4 * sc.T) ^ 10 ≤ sc.G ∧
        ∃ (Q₀ : ℕ) (_ : NeZero Q₀), (q : ℝ) * (auxDef_3140 sc k hG he).T ^ 10 ≤ Q₀ ∧
          (q : ℝ) * (auxDef_3140 sc k hG he).T ^ k ≤ Q₀ ∧
          Real.log Q₀ ≤ (auxDef_3140 sc k hG he).T / 2 ∧ Nonempty (w.AuxNs3805 (auxDef_3140 sc k hG he) Q₀ a) := by
  obtain ⟨cH, hH⟩ := nnreal_le_lem_34 hS
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 10 * (cH + 1) * (2 * k + 3) + 30 * k + 40 := ⟨_, rfl⟩
  refine ⟨C, ?_⟩
  intro w sc g q₀ l L m a q _ h_step_10179
  obtain ⟨⟨⟨he, h_step_37521⟩, hW⟩, hG, hq₀, h_step_26731, h_step_40477, hL, hm, hst, hle, hon, h_step_3053, hq, h_step_7959⟩ := h_step_10179
  have hT := sc.aux_sym_5686
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans hW.2.2.1
  have h_step_45884 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ aux_sym_9572
  have h_step_12965 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hβ
  have hA : 4 * sc.T ≤ sc.T ^ 2 := by nlinarith
  have h_step_47505 : ∀ j : ℕ, (4 * sc.T) ^ j ≤ sc.T ^ (2 * j) := fun j => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hA j
  have h_step_13241 : ∀ j : ℕ, j ≤ C → sc.T ^ j ≤ sc.T ^ C := fun j hj => pow_le_pow_right₀ aux_sym_9572 hj
  have h_step_46761 : ∀ j : ℕ, j ≤ C → (g.β * sc.T) ^ j ≤ (g.β * sc.T) ^ C := fun j hj => pow_le_pow_right₀ h_step_45884 hj
  have h_step_11398 : ∀ i j : ℕ, (g.β * (4 * sc.T) ^ j) ^ i ≤ (g.β * sc.T) ^ ((2 * j + 1) * i) := by
    intro i j
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    calc g.β * (4 * sc.T) ^ j ≤ g.β * sc.T ^ (2 * j) := mul_le_mul_of_nonneg_left (h_step_47505 j) (by linarith)
      _ ≤ g.β ^ (2 * j + 1) * sc.T ^ (2 * j + 1) :=
          mul_le_mul (le_self_pow₀ hβ (by omega)) (pow_le_pow_right₀ aux_sym_9572 (by omega)) (by positivity)
            (by positivity)
      _ = (g.β * sc.T) ^ (2 * j + 1) := (mul_pow _ _ _).symm
  have aux_sym_1374 : 8 * sc.T ≤ sc.G := by
    have h1 := h_step_46761 2 (by omega)
    have h2 : sc.T ^ 2 ≤ (g.β * sc.T) ^ 2 := pow_le_pow_left₀ (by linarith) h_step_12965 2
    nlinarith
  have h_step_46964 : (4 * sc.T) ^ 10 ≤ sc.G :=
    ((h_step_47505 10).trans (h_step_13241 _ (by omega))).trans ((pow_le_pow_left₀ (by linarith) h_step_12965 C).trans hG)
  have h_step_15257 : 4 * (4 * sc.T) ^ (k + 1) ≤ sc.T ^ C := by
    calc 4 * (4 * sc.T) ^ (k + 1) ≤ sc.T * sc.T ^ (2 * (k + 1)) :=
          mul_le_mul (by linarith) (h_step_47505 _) (by positivity) (by linarith)
      _ = sc.T ^ (2 * (k + 1) + 1) := by ring
      _ ≤ _ := h_step_13241 _ (by omega)
  have h_step_51153 : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹ := by
    have hpos : 0 < (4 * sc.T) ^ (k + 1) := by positivity
    have h_step_47541 : 0 < sc.T ^ C := by positivity
    calc 4 * sc.e ≤ 4 * (sc.T ^ C)⁻¹ := by linarith
      _ ≤ ((4 * sc.T) ^ (k + 1))⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ h_step_47541, inv_mul_eq_div, le_div_iff₀ hpos]
        exact h_step_15257
  have hb1 : (g.β * (4 * sc.T)) ^ k ≤ (g.β * sc.T) ^ (3 * k) := by
    have := h_step_11398 k 1
    rw [pow_one] at this
    simpa [show (2 * 1 + 1) * k = 3 * k by ring] using this
  refine ⟨aux_sym_1374, h_step_51153, ⟨⟨⟨?_, h_step_37521⟩, ?_⟩, ?_, hq₀, ?_, h_step_40477, ?_, hm, hst, hle, hon, h_step_3053, ?_, ?_⟩, h_step_46964, ?_⟩
  · show ((4 * sc.T) ^ (k + 1))⁻¹ ≤ ((4 * sc.T) ^ k)⁻¹
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  · show aux_sym_4585 k sc g (4 * sc.T)
    exact aux_lem_12702 hW (by linarith) ((h_step_47505 k).trans (h_step_13241 _ (by omega))) (hb1.trans (h_step_46761 _ (by omega)))
  · show (g.β * (4 * sc.T)) ^ k ≤ max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10))
    refine le_max_of_le_right (aux_le_lem_7578 (by positivity) ?_)
    calc ((g.β * (4 * sc.T)) ^ k) ^ 10 ≤ ((g.β * sc.T) ^ (3 * k)) ^ 10 := pow_le_pow_left₀ (by positivity) hb1 10
      _ = (g.β * sc.T) ^ (30 * k) := by rw [← pow_mul]; ring_nf
      _ ≤ (g.β * sc.T) ^ C := h_step_46761 _ (by omega)
      _ ≤ sc.G := hG
  · show (q₀ : ℝ) ≤ 4 * sc.T
    linarith
  · show Real.exp (L * g.η) ≤ q₀ * (1 - 1 / (4 * sc.T))
    refine hL.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have : 1 / (4 * sc.T) ≤ 1 / sc.T := one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  · show (q₀ : ℝ) ^ m * (4 * sc.T) ^ k ≤ q
    exact (mul_le_mul_of_nonneg_left ((h_step_47505 k).trans (h_step_13241 _ (by omega))) (by positivity)).trans hq
  · show Real.log q ≤ 4 * sc.T / 4
    linarith
  · obtain ⟨Q₀, _, hQa, hQb, h_step_52877⟩ := aux_lem_4358 sc hβ (C := C) (k := k) (cH := cH) (by omega)
      (hW.2.2.2.1.trans sc.aux_le_lem_5434) q h_step_7959
    have hA1 : 1 ≤ 4 * sc.T := by linarith
    refine ⟨Q₀, inferInstance, ?_, ?_, ?_, ?_⟩
    · show (q : ℝ) * (4 * sc.T) ^ 10 ≤ Q₀
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1 (by omega)) (by positivity)).trans hQa
    · show (q : ℝ) * (4 * sc.T) ^ k ≤ Q₀
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1 (by omega)) (by positivity)).trans hQa
    · show Real.log Q₀ ≤ 4 * sc.T / 2
      linarith
    · have h_step_44204 : 4 * sc.T ≤ (4 * sc.T) ^ (k + 1) := le_self_pow₀ hA1 (by omega)
      have aux_sym_5406 : ((4 * sc.T) ^ (k + 1)) ^ cH ≤ sc.T ^ C := by
        rw [← pow_mul]; exact (h_step_47505 _).trans (h_step_13241 _ (by nlinarith))
      have hb : (g.β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ (g.β * sc.T) ^ ((2 * (k + 1) + 1) * cH) := h_step_11398 cH (k + 1)
      have h_step_30018 : (g.β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ (g.β * sc.T) ^ C := hb.trans (h_step_46761 _ (by nlinarith))
      have hbG : (g.β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) := by
        refine le_max_of_le_right (aux_le_lem_7578 (by positivity) ?_)
        calc ((g.β * (4 * sc.T) ^ (k + 1)) ^ cH) ^ 10 ≤ ((g.β * sc.T) ^ ((2 * (k + 1) + 1) * cH)) ^ 10 :=
              pow_le_pow_left₀ (by positivity) hb 10
          _ = (g.β * sc.T) ^ ((2 * (k + 1) + 1) * cH * 10) := by rw [← pow_mul]
          _ ≤ (g.β * sc.T) ^ C := h_step_46761 _ (by nlinarith)
          _ ≤ sc.G := hG
      have he1 : sc.e ≤ 1 := sc.aux_sym_2272.trans (by rw [div_le_one (by linarith)]; linarith)
      have hτ : sc.τ ≤ (((4 * sc.T) ^ (k + 1)) ^ cH)⁻¹ := by
        have aux_sym_4786 : 0 < sc.T := by linarith
        have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.aux_sym_1729.le aux_sym_9572
        have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
          pow_le_of_le_one (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le) (h1.trans he1) (by norm_num)
        have h3 : (sc.T ^ C)⁻¹ ≤ (((4 * sc.T) ^ (k + 1)) ^ cH)⁻¹ := inv_anti₀ (by positivity) aux_sym_5406
        exact sc.fld_2523.trans (h2.trans (h1.trans (he.trans h3)))
      have h_step_30031 : AuxNs5949 sc.n a := ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
      have aux_sym_4200 : (Q₀ : ℝ) ≤ Real.exp (4 * sc.T) := by
        rw [← Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₀) : (0 : ℝ) < Q₀)]
        exact Real.exp_le_exp.2 (by linarith)
      have h_step_36235 : aux_sym_4585 cH sc g ((4 * sc.T) ^ (k + 1)) :=
        aux_lem_12702 hW ((by linarith : sc.T ≤ 4 * sc.T).trans h_step_44204) aux_sym_5406 h_step_30018
      exact hH w (auxDef_3140 sc k aux_sym_1374 h_step_51153) g ((4 * sc.T) ^ (k + 1)) h_step_44204 le_rfl h_step_36235 hbG hτ h_step_37521 a Q₀ h_step_30031 hon hle hQb aux_sym_4200

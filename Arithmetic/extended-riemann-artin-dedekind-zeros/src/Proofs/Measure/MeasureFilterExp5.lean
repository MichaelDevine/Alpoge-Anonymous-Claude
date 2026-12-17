module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasurableMeasureFilterEq10
public import Proofs.Measure.MeasureExpNnreal
public import Proofs.Measure.MeasureZmodFinsetIff2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

def auxDef_568 (g : aux_sym_6503) (i₀ kl aux_sym_2565 : ℕ) : Set ℝ :=
  Set.Ioc (g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)) (g.β * Real.exp (((i₀ + aux_sym_2565 : ℕ) : ℝ) * g.η))

variable {w : aux_sym_9833.AuxNs1686} in
def nnrealDef_97 {sc' : AuxStruct286} {κ m : ℕ} {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)] {a : ℕ → ℝ → ℝ≥0}
    (ϖ : ℝ≥0) (R' : ℕ) (K : ∀ i, w.AuxNs3805 sc' (Q' i) a) : AuxStruct302 w (aux_sym_2880 (κ := κ) Q') :=
  AuxNs207.aux_sym_1960 (5 * m) (nnrealDef_221 ϖ R' fun v => nnrealDef_22 (κ := κ) K v)

private theorem aux_lem_12497 {ω : AuxNs26} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.AuxNs397 Y ζ) (hζ : ζ ≤ ζ') : ω.AuxNs397 Y ζ' :=
  fun P hP => ⟨(h P hP).1, (h P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

private theorem aux_lem_21233 {c k j : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {T : ℝ} (hW : aux_sym_4585 c sc g T) (aux_sym_9572 : 1 ≤ T) (hk : 1 ≤ k)
    (hkj : k * j ≤ c) : aux_sym_4585 j sc g (T ^ k) := by
  obtain ⟨hK, h_step_27655, h_step_49283, hlo, hΛ, h_step_10009, h_step_12496, h_step_33477⟩ := hW
  have h_step_10953 : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_49283
  have h_step_17974 : 1 ≤ g.β * T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_23329 : T ≤ T ^ k := le_self_pow₀ aux_sym_9572 (by omega)
  have aux_sym_5406 : (T ^ k) ^ j ≤ T ^ c := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ aux_sym_9572 hkj
  have hb : (g.β * T ^ k) ^ j ≤ (g.β * T) ^ c := by
    have h1 : g.β * T ^ k ≤ (g.β * T) ^ k := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_10953 (by omega)) (by positivity)
    calc (g.β * T ^ k) ^ j ≤ ((g.β * T) ^ k) ^ j := pow_le_pow_left₀ (by positivity) h1 j
      _ = (g.β * T) ^ (k * j) := by rw [← pow_mul]
      _ ≤ (g.β * T) ^ c := pow_le_pow_right₀ h_step_17974 hkj
  refine ⟨hK.trans h_step_23329, h_step_27655.trans h_step_23329, aux_sym_5406.trans h_step_49283, hb.trans hlo, hb.trans hΛ, h_step_10009,
    aux_lem_12497 h_step_12496 (inv_anti₀ (by positivity) aux_sym_5406), h_step_33477⟩

private theorem log_le_lem_23 {n m : ℕ} {Y X : ℝ} (hm : m ≤ n) (hX : 0 ≤ X) (h : n * Real.log Y ≤ X) :
    m * Real.log Y ≤ X := by
  rcases le_or_gt 0 (Real.log Y) with hY | hY
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hY).trans h
  · have h0 : (m : ℝ) * Real.log Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hY.le
    linarith

private def aux_decl_670 (sc : AuxStruct286) (m k : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) (hk : 1 ≤ k)
    (hτ : sc.τ ≤ ((sc.T ^ k)⁻¹ / sc.T) ^ 4) (hΛ : (sc.G / (sc.T ^ k)⁻¹) ^ 20 ≤ sc.ω.Λ) : AuxStruct286 :=
  { sc with
    n := m
    aux_sym_1418 := h1
    log_fld_46 := log_le_lem_23 hm (by linarith [sc.aux_sym_5686]) sc.log_fld_46
    e := (sc.T ^ k)⁻¹
    aux_sym_1729 := inv_pos.2 (pow_pos (by linarith [sc.aux_sym_5686]) k)
    aux_sym_2272 := by
      rw [one_div]
      exact inv_anti₀ (by linarith [sc.aux_sym_5686]) (le_self_pow₀ (by linarith [sc.aux_sym_5686]) (by omega))
    fld_2523 := hτ
    fld_1990 := hΛ }

private theorem aux_lem_25694 {c j k m : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} (h : aux_sym_6649 c sc g) (hj : j ≤ c) (hjk : j ≤ k)
    (h_step_16314 : 20 ≤ k) (h1 : 1 ≤ m) (hm : m ≤ sc.n) (hk : 1 ≤ k) (hτ : sc.τ ≤ ((sc.T ^ k)⁻¹ / sc.T) ^ 4)
    (hΛ : (sc.G / (sc.T ^ k)⁻¹) ^ 20 ≤ sc.ω.Λ) : aux_sym_6649 j (aux_decl_670 sc m k h1 hm hk hτ hΛ) g := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨h_step_53901, h_step_55190, -⟩ := h.aux_sym_4140
  obtain ⟨⟨⟨-, h_step_37521⟩, hW⟩, h_step_34892, h_step_52205, -⟩ := h
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans hW.2.2.1
  have h_step_45884 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := aux_sym_9572.trans sc.aux_sym_10381
  have he : (sc.T ^ k)⁻¹ ≤ (sc.T ^ j)⁻¹ := inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 hjk)
  have h_step_25579 : (m : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) := log_le_lem_23 hm (Real.rpow_nonneg aux_sym_4786.le _) h_step_55190
  have h_step_50953 : (sc.T ^ k)⁻¹ ≤ sc.T ^ (-20 : ℝ) := by
    rw [Real.rpow_neg aux_sym_4786.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 h_step_16314)
  exact ⟨⟨⟨he, h_step_37521⟩, aux_sym_4585.aux_lem_21635 hW aux_sym_9572 hj⟩, (pow_le_pow_right₀ h_step_45884 hj).trans h_step_34892,
    (pow_le_pow_right₀ aux_sym_4939 hj).trans h_step_52205, ⟨h_step_53901, h_step_25579, h_step_50953⟩⟩

private theorem aux_eq_lem_2976 (g : aux_sym_6503) (i₀ kl aux_sym_2565 : ℕ) : AuxNs5754.auxDef_568 g i₀ kl aux_sym_2565 = auxDef_568 g i₀ kl aux_sym_2565 := by
  have hf : Monotone fun i : ℕ => g.β * Real.exp ((i : ℝ) * g.η) := fun a b hab =>
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) g.fld_2681.le)) g.fld_2271.le
  have h := hf.biUnion_Ico_Ioc_map_succ (i₀ - kl) (i₀ + aux_sym_2565)
  unfold AuxNs5754.auxDef_568 auxDef_568
  rw [← h]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_Ico, aux_sym_6503.aux_sym_2084, Order.succ_eq_add_one, Nat.cast_add,
    Nat.cast_one, exists_prop]

theorem log_nnreal_le_lem_30 (hH : expNnrealDef_4) (c' : ℕ) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503),
    aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    (∀ (α : AuxStruct196 κ m) (Q₀ : ℕ) [NeZero Q₀], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₀ →
      Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.AuxNs3805 sc Q₀ (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α))) →
    ∀ aux_sym_2776 : ℝ, Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∃ (R' : ℕ) (sc' : AuxStruct286) (Q' : Fin (m + 1) → ℕ) (_ : ∀ i, NeZero (Q' i)),
      (ϖ : ℝ) * sc.G ^ 2 ≤ R' ∧ (R' : ℝ) ≤ sc.G ^ 4 ∧
      aux_sym_6649 c' sc' g ∧ sc'.ω = sc.ω ∧ sc'.T = sc.T ∧ sc'.G = sc.G ∧ sc'.n = m ∧
      AuxNs3837 ((g.β * sc.T) ^ c') Q' ∧ (∀ i, aux_sym_2776 * (g.β * sc.T) ^ c' ≤ Q' i) ∧
      (∀ i, sc.T ^ (1 / 2000 : ℝ) ≤ Real.log (Q' i)) ∧ (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) ∧
      Nonempty (∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q' α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α)) ∧
      Nonempty (∀ i, w.AuxNs3805 sc' (Q' i)
        (Cone.auxDef_5939 sc'.n ((auxDef_568 g i₀ kl aux_sym_2565).indicator fun _ => (1 : ℝ≥0)))) ∧
      ∃ B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q', AuxNs2909 B := by
  obtain ⟨aux_sym_6467, aux_sym_2291, aux_sym_5952⟩ := AuxNs5754.log_le_lem_170 hH c'
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 3000 * (aux_sym_2291 + c' + 21) * (aux_sym_2291 + 1) := ⟨_, rfl⟩
  have hD : 3000 * (aux_sym_2291 + c' + 21) ≤ c := by
    rw [hc]
    exact le_mul_of_one_le_right (Nat.zero_le _) (by omega)
  have h_step_48542 : (aux_sym_2291 + c' + 20) * aux_sym_2291 ≤ c := by
    have hA : (aux_sym_2291 + c' + 21) * (aux_sym_2291 + 1) ≤ c := by
      rw [hc, mul_assoc]
      exact le_mul_of_one_le_left (Nat.zero_le _) (by norm_num)
    exact (Nat.mul_le_mul (by omega) (by omega)).trans hA
  clear hc
  have h_step_28432 : (aux_sym_2291 + c' + 20 + 1) * 20 ≤ c := by linarith
  refine ⟨aux_sym_6467 + 1, c, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS h_step_7331 aux_sym_2776 h_step_15686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have hW := hE.aux_sym_7415.2
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans hW.2.2.1
  have h_step_17974 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := aux_sym_9572.trans sc.aux_sym_10381
  have h_step_41509 : (0 : ℝ) < sc.G := by linarith
  have hm1 : 1 ≤ m := hS.fld_1701
  have hmn : m ≤ sc.n := hS.fld_1062.trans hS.r_le_n
  have aux_sym_6640 : 1 ≤ aux_sym_2291 + c' + 20 := by omega
  have h_step_35489 : sc.T ^ (aux_sym_2291 + c' + 20) ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have aux_sym_7728 : sc.e ≤ (sc.T ^ (aux_sym_2291 + c' + 20))⁻¹ := hE.aux_sym_7415.1.1.trans (inv_anti₀ (pow_pos aux_sym_4786 _) h_step_35489)
  have hτ' : sc.τ ≤ ((sc.T ^ (aux_sym_2291 + c' + 20))⁻¹ / sc.T) ^ 4 :=
    sc.fld_2523.trans (pow_le_pow_left₀ (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le)
      (div_le_div_of_nonneg_right aux_sym_7728 aux_sym_4786.le) 4)
  have h_step_46660 : (sc.G / (sc.T ^ (aux_sym_2291 + c' + 20))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    have h1 : sc.G * sc.T ^ (aux_sym_2291 + c' + 20) ≤ sc.G ^ (aux_sym_2291 + c' + 20 + 1) := by
      rw [show sc.G ^ (aux_sym_2291 + c' + 20 + 1) = sc.G * sc.G ^ (aux_sym_2291 + c' + 20) from pow_succ' _ _]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aux_sym_4786.le sc.aux_sym_10381 _) h_step_41509.le
    calc (sc.G / (sc.T ^ (aux_sym_2291 + c' + 20))⁻¹) ^ 20 = (sc.G * sc.T ^ (aux_sym_2291 + c' + 20)) ^ 20 := by rw [div_inv_eq_mul]
      _ ≤ (sc.G ^ (aux_sym_2291 + c' + 20 + 1)) ^ 20 := pow_le_pow_left₀ (by positivity) h1 20
      _ = sc.G ^ ((aux_sym_2291 + c' + 20 + 1) * 20) := (pow_mul _ _ _).symm
      _ ≤ sc.G ^ c := pow_le_pow_right₀ aux_sym_4939 h_step_28432
      _ ≤ sc.ω.Λ := hE.fld_1990
  have h_step_43513 : aux_sym_6649 aux_sym_2291 (aux_decl_670 sc m (aux_sym_2291 + c' + 20) hm1 hmn aux_sym_6640 hτ' h_step_46660) g :=
    aux_lem_25694 hE (by omega) (by omega) (by omega) hm1 hmn aux_sym_6640 hτ' h_step_46660
  have h_step_7328 : aux_sym_6649 c' (aux_decl_670 sc m (aux_sym_2291 + c' + 20) hm1 hmn aux_sym_6640 hτ' h_step_46660) g :=
    aux_lem_25694 hE (by omega) (by omega) (by omega) hm1 hmn aux_sym_6640 hτ' h_step_46660
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith [hS.aux_sym_1209]
  have hε0 := hS.ε_pos
  have h_step_10439 : (1 : ℝ) ≤ ((aux_sym_6467 + 1 : ℕ) : ℝ) / ε := by
    rw [le_div_iff₀ hε0]
    push_cast
    linarith [(Nat.cast_nonneg aux_sym_6467 : (0 : ℝ) ≤ aux_sym_6467), hS.aux_sym_4997]
  have hS' : AuxNs6858 aux_sym_6467 aux_sym_2291 (aux_decl_670 sc m (aux_sym_2291 + c' + 20) hm1 hmn aux_sym_6640 hτ' h_step_46660) g ε Θ m κ m N ϖ i₀ kl aux_sym_2565 := by
    refine ⟨hS.ε_pos, hS.aux_sym_4997, hS.fld_1681, hS.fld_690, le_rfl, hm1, le_rfl, ?_, hS.fld_2473, hS.fld_1960, hS.log_fld_49,
      hS.aux_sym_1209, ?_, ?_, hS.aux_sym_6709, hS.fld_750, hS.exp_fld_16, hS.log_fld_28, hS.aux_sym_9750, ?_, hS.log_fld_41⟩
    · exact (Nat.cast_le.mpr hS.fld_1062).trans hS.r_le
    · have h := hS.aux_sym_7420
      push_cast at h
      linarith
    · exact (pow_le_pow_right₀ h_step_36657 (by omega)).trans hS.fld_748
    · refine le_trans ?_ hS.aux_sym_3267
      have aux_sym_9176 : 0 ≤ (aux_sym_6467 : ℝ) / ε := div_nonneg (Nat.cast_nonneg _) hε0.le
      have h_step_27643 : (aux_sym_6467 : ℝ) / ε ≤ ((aux_sym_6467 + 1 : ℕ) : ℝ) / ε :=
        div_le_div_of_nonneg_right (by push_cast; linarith) hε0.le
      have h1 : ((aux_sym_6467 : ℝ) / ε) ^ m ≤ (((aux_sym_6467 + 1 : ℕ) : ℝ) / ε) ^ r :=
        (pow_le_pow_left₀ aux_sym_9176 h_step_27643 m).trans (pow_le_pow_right₀ h_step_10439 hS.fld_1062)
      exact mul_le_mul h1 (pow_le_pow_right₀ aux_sym_9572 (by omega)) (by positivity) (by positivity)
  have h_step_7507 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_step_23845 : (0 : ℝ) < Θ := by linarith
    have hl : (c : ℝ) * Real.log Θ ≤ Real.log sc.T := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos h_step_23845 _) hS.fld_748
    have h_step_38994 : 0 ≤ Real.log Θ := Real.log_nonneg h_step_36657
    have hc3 : (3000 : ℝ) ≤ c := by exact_mod_cast (show 3000 ≤ c by linarith)
    have aux_sym_1236 := mul_le_mul_of_nonneg_right hc3 h_step_38994
    rw [Real.rpow_def_of_pos aux_sym_4786, ← Real.exp_log (pow_pos h_step_23845 3), Real.log_pow]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have h_step_5073 : (m : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) / 4 := by
    have h4 : 4 * Θ ^ 2 ≤ Θ ^ 3 := by nlinarith [sq_nonneg Θ, hS.aux_sym_1209]
    rcases le_or_gt 0 (Real.log sc.Y) with hY | hY
    · have h_step_22233 : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.fld_1062).trans hS.r_le
      have h2 : (m : ℝ) * Real.log sc.Y ≤ Θ ^ 2 := by
        rw [sq]
        exact mul_le_mul h_step_22233 hS.log_fld_49 hY (by linarith)
      linarith
    · have h0 : (m : ℝ) * Real.log sc.Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hY.le
      have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
      linarith
  have h_step_15942 : aux_sym_4585 aux_sym_2291 sc g (sc.T ^ (aux_sym_2291 + c' + 20)) := aux_lem_21233 hW aux_sym_9572 aux_sym_6640 h_step_48542
  have hb : (g.β * sc.T ^ (aux_sym_2291 + c' + 20)) ^ aux_sym_2291 ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ (aux_sym_2291 + c' + 20) ≤ (g.β * sc.T) ^ (aux_sym_2291 + c' + 20) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_10953 (by omega)) (by positivity)
    calc (g.β * sc.T ^ (aux_sym_2291 + c' + 20)) ^ aux_sym_2291 ≤ ((g.β * sc.T) ^ (aux_sym_2291 + c' + 20)) ^ aux_sym_2291 :=
          pow_le_pow_left₀ (by positivity) h1 aux_sym_2291
      _ = (g.β * sc.T) ^ ((aux_sym_2291 + c' + 20) * aux_sym_2291) := by rw [← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_step_17974 h_step_48542
  have h_step_13612 : sc.τ ≤ ((sc.T ^ (aux_sym_2291 + c' + 20)) ^ aux_sym_2291)⁻¹ := by
    have he1 : sc.e ≤ 1 := sc.aux_sym_2272.trans (by rw [one_div]; exact inv_le_one_of_one_le₀ aux_sym_9572)
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.aux_sym_1729.le aux_sym_9572
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le) (h1.trans he1) (by norm_num)
    have h3 : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ (aux_sym_2291 + c' + 20)) ^ aux_sym_2291)⁻¹ := by
      rw [← pow_mul]
      exact inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 h_step_48542)
    exact sc.fld_2523.trans (h2.trans (h1.trans (hE.aux_sym_7415.1.1.trans h3)))
  obtain ⟨Q', h_step_17208, hQR, h_step_18382, h_step_6071, h_step_24271, ⟨aux_sym_10635⟩, R', hR1, h_step_2433⟩ :=
    aux_sym_5952 w (aux_decl_670 sc m (aux_sym_2291 + c' + 20) hm1 hmn aux_sym_6640 hτ' h_step_46660) g h_step_43513 ε Θ m κ m N ϖ i₀ kl aux_sym_2565 hS' h_step_5073
      (by show aux_sym_4585 aux_sym_2291 sc g ((sc.T ^ (aux_sym_2291 + c' + 20))⁻¹)⁻¹; rw [inv_inv]; exact h_step_15942)
      (by show (g.β * ((sc.T ^ (aux_sym_2291 + c' + 20))⁻¹)⁻¹) ^ aux_sym_2291 ≤ sc.G; rw [inv_inv]; exact hb.trans hE.aux_sym_7269)
      (by show sc.τ ≤ ((((sc.T ^ (aux_sym_2291 + c' + 20))⁻¹)⁻¹) ^ aux_sym_2291)⁻¹; rw [inv_inv]; exact h_step_13612)
      aux_sym_2776 h_step_15686
  have h_step_22781 : ∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) := fun i =>
    (h_step_6071 i).trans (half_le_self (Real.rpow_nonneg aux_sym_4786.le _))
  obtain ⟨B, -, -, hB, -⟩ := aux_lem_31689 (aux_sym_2880 (κ := κ) Q') ∅
  refine ⟨R', aux_decl_670 sc m (aux_sym_2291 + c' + 20) hm1 hmn aux_sym_6640 hτ' h_step_46660, Q', h_step_17208, hR1, h_step_2433, h_step_7328, rfl, rfl, rfl, rfl, h_step_24271, ?_,
    h_step_18382, h_step_6071, ?_, ?_, B, hB⟩
  · intro i
    have h_step_16801 : (0 : ℝ) ≤ (g.β * sc.T) ^ c' := pow_nonneg (by positivity) c'
    calc aux_sym_2776 * (g.β * sc.T) ^ c' ≤ max 1 aux_sym_2776 * (g.β * sc.T) ^ c' :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) h_step_16801
      _ ≤ Q' i := hQR i
  · exact ⟨fun α => (h_step_7331 α (Q' α.2) (h_step_18382 _) (h_step_22781 _)).some⟩
  · rw [← aux_eq_lem_2976 g i₀ kl aux_sym_2565]
    exact ⟨aux_sym_10635⟩

end aux_sym_10207.Filter

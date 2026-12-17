module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.NumberField.NumberFieldIdealRingHomLe2
public import Proofs.Galois.GaloisNumberFieldNnrealEq3
public import Proofs.Ideal.IdealRingHomNnrealEq
public import Proofs.Metric.DistNnreal4
public import Proofs.Measure.MeasurableMeasureIntegrableDefs4
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Topology.FilterContinuousDistEqZero2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs3964.GaloisNumberFieldNs108

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_1677 {E : AuxNs3964 L} {c : ℕ} (hE : E.AuxNs149 c) : E.Z ^ c ≤ E.g.β := by
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have hT : E.Z ^ c ≤ E.sc.T := hE.2.1
  have aux_sym_9572 : 1 ≤ E.sc.T := (one_le_pow₀ aux_sym_1266).trans hT
  have h_step_49283 : E.sc.T ^ E.aux_sym_2847 ≤ E.g.β := E.aux_sym_7415.1.2.2.2.1
  rcases Nat.eq_zero_or_pos E.aux_sym_2847 with h0 | h0
  · have hc : c = 0 := by have := hE.1; omega
    subst hc
    rw [h0, pow_zero] at h_step_49283
    rw [pow_zero]
    exact h_step_49283
  · exact hT.trans ((le_self_pow₀ aux_sym_9572 (by omega)).trans h_step_49283)

theorem aux_eq_lem_16332 (E : AuxNs3964 L) {y : E.w.W.M.F} (hy : y.aux_sym_181 = 0) : (E.S.aux_sym_27 y).aux_sym_2728 = E.S.aux_sym_27 y := by
  show (E.S.res.auxDef_6224 y).aux_sym_2728 = E.S.res.auxDef_6224 y
  rw [← aux_sym_9833.Field.aux_sym_5890.aux_eq_lem_12875, aux_sym_9833.aux_eq_lem_12444 hy]

theorem le_of_nnreal_lem_202 (E : AuxNs3964 L) {y z : E.w.W.M.F} (hy : y.aux_sym_181 = 0) (hz : z.aux_sym_181 = 0) (t : ℝ≥0) :
    aux_sym_9833.aux_sym_3781 E.S.aux_sym_195 ((2 * t) • y) ((2 * t) • z) ≤
      (2 * (t : ℝ)) ^ 2 * (aux_sym_6129 (E.S.aux_sym_27 y) (E.S.aux_sym_27 z) - aux_sym_6129 y z) + 2 * (2 * (t : ℝ)) * aux_sym_2804 y := by
  have hb := aux_sym_10207.AuxNs2966.le_of_nnreal_lem_171 E.S ((2 * t) • y) z (2 * t)
  have h_step_23599 : (E.S.aux_sym_27 ((2 * t) • y)).aux_sym_2728 = (2 * t) • E.S.aux_sym_27 y := by
    show (E.S.res.auxDef_6224 ((2 * t) • y)).aux_sym_2728 = (2 * t) • E.S.res.auxDef_6224 y
    rw [aux_sym_9833.Field.aux_sym_5890.eq_of_nnreal_lem_449, aux_sym_6440.eq_of_nnreal_lem_268, ← aux_sym_9833.Field.aux_sym_5890.aux_eq_lem_12875, aux_sym_9833.aux_eq_lem_12444 hy]
  have hyc : aux_sym_2804 ((2 * t) • y).aux_sym_2728 = ((2 * t : ℝ≥0) : ℝ) * aux_sym_2804 y := by
    rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_9833.aux_eq_lem_12444 hy, aux_eq_lem_14871]
  rw [h_step_23599, aux_eq_lem_16332 E hz, aux_sym_1725, hyc] at hb
  have e : aux_sym_9833.aux_sym_3781 E.S.aux_sym_195 ((2 * t) • y) ((2 * t) • z) =
      E.S.b ((2 * t) • y) (E.S.aux_sym_344 ((2 * t) • z)) - ((2 * t : ℝ≥0) : ℝ) * ((2 * t : ℝ≥0) : ℝ) * aux_sym_6129 y z := by
    unfold aux_sym_9833.aux_sym_3781
    rw [aux_sym_3973]
    try rfl
  rw [e]
  push_cast at hb ⊢
  nlinarith [hb]

set_option maxHeartbeats 800000 in
theorem aux_le_lem_6098 {Z P Q ε d ny nz aux_sym_1793 Δ : ℝ} (aux_sym_5944 : 100 ≤ Z) (hP1 : 1 ≤ P) (hQ : P ^ 3 * Z ^ 30 ≤ Q)
    (hε : ε ≤ 2 / (P ^ 4 * Z ^ 24)) (aux_sym_6653 : 0 ≤ d) (hd : d ≤ Q * P * Z * Z ^ 2) (hny : ny ≤ Z) (hnz : nz ≤ Z)
    (h_step_2096 : 0 ≤ aux_sym_1793) (hns : aux_sym_1793 ≤ 2 * Z) (h_step_36501 : 0 ≤ Δ)
    (hΔ : Δ ≤ (2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * ny +
      ((2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * nz)) :
    d ^ 2 / (2 * (Q * P * (P * Z ^ 7))) + Δ / (4 * (Q * P * (P * Z ^ 7))) + aux_sym_1793 * √(Δ / 2) ≤ Q := by
  have h_step_1054 : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hZ' : Z ≠ 0 := h_step_1054.ne'
  have hP' : P ≠ 0 := hP0.ne'
  have h_step_17208 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_step_1054 30)) hQ
  have h_step_14199 : ∀ n : ℕ, (100 : ℝ) ^ n ≤ Z ^ n := fun n => pow_le_pow_left₀ (by norm_num) aux_sym_5944 n
  have h_step_33594 : 40000 ≤ Z ^ 8 := by have := h_step_14199 8; norm_num at this; linarith
  have h_step_26009 : 1600 ≤ Z ^ 10 := by have := h_step_14199 10; norm_num at this; linarith
  have h_step_50729 : 20000 ≤ Z ^ 20 := by have := h_step_14199 20; norm_num at this; linarith
  have h_step_55652 : 200 ≤ Z ^ 29 := by have := h_step_14199 29; norm_num at this; linarith
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have h_step_9506 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
  have h_step_20387 : 1 ≤ Z ^ 7 := one_le_pow₀ (by linarith)
  set t := Q * P * (P * Z ^ 7) with ht
  have aux_sym_9449 : 0 < t := mul_pos (mul_pos h_step_17208 hP0) (mul_pos hP0 (pow_pos h_step_1054 7))
  have e1 : 8 * t ^ 2 * (2 / (P ^ 4 * Z ^ 24)) = 16 * Q ^ 2 / Z ^ 10 := by
    rw [ht]; field_simp; try ring
  have e2 : t * Z = Q * P ^ 2 * Z ^ 8 := by rw [ht]; ring
  have aux_sym_7858 : Q * t = Q ^ 2 * P ^ 2 * Z ^ 7 := by rw [ht]; ring
  have h_step_49070 : Δ ≤ 8 * t ^ 2 * (2 / (P ^ 4 * Z ^ 24)) + 8 * (t * Z) := by
    have h1 : (2 * t) ^ 2 * ε ≤ (2 * t) ^ 2 * (2 / (P ^ 4 * Z ^ 24)) :=
      mul_le_mul_of_nonneg_left hε (by positivity)
    have h2 : 2 * (2 * t) * ny ≤ 2 * (2 * t) * Z := mul_le_mul_of_nonneg_left hny (by linarith)
    have h3 : 2 * (2 * t) * nz ≤ 2 * (2 * t) * Z := mul_le_mul_of_nonneg_left hnz (by linarith)
    nlinarith [h1, h2, h3, hΔ]
  rw [e1] at h_step_49070
  have h_step_39029 : 200 * Z ≤ Q := by
    have : P ^ 3 * Z ^ 30 = P ^ 3 * (Z * Z ^ 29) := by ring
    nlinarith [mul_le_mul_of_nonneg_left h_step_55652 h_step_1054.le, mul_le_mul_of_nonneg_right (hP2.trans h_step_9506) (pow_nonneg h_step_1054.le 30)]
  have h_step_21208 : 20000 * P ^ 2 * Z ^ 10 ≤ Q := by
    have : P ^ 3 * Z ^ 30 = P ^ 3 * (Z ^ 10 * Z ^ 20) := by ring
    have hA : 0 ≤ P ^ 2 * Z ^ 10 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h_step_50729 hA, mul_le_mul_of_nonneg_right h_step_9506 (pow_nonneg h_step_1054.le 30)]
  have T1 : d ^ 2 / (2 * t) ≤ Q / 100 := by
    rw [div_le_iff₀ (by linarith)]
    have aux_sym_5488 : d ^ 2 ≤ (Q * P * Z * Z ^ 2) ^ 2 := pow_le_pow_left₀ aux_sym_6653 hd 2
    have hh : 0 ≤ Q ^ 2 * P ^ 2 * Z ^ 6 * (Z / 50 - 1) := mul_nonneg (by positivity) (by linarith)
    rw [ht]
    nlinarith [aux_sym_5488, hh]
  have aux_sym_1183 : Δ / (4 * t) ≤ Q / 50 := by
    rw [div_le_iff₀ (by linarith)]
    have h_step_17156 : 16 * Q ^ 2 / Z ^ 10 ≤ Q ^ 2 / 100 := by
      rw [div_le_div_iff₀ (pow_pos h_step_1054 10) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left h_step_26009 (sq_nonneg Q)]
    have hA : Q ^ 2 / 100 ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
      have : 1 ≤ P ^ 2 * Z ^ 7 := one_le_mul_of_one_le_of_one_le hP2 h_step_20387
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg Q)]
    have hB : 8 * (Q * P ^ 2 * Z ^ 8) ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
      have h0 : 0 ≤ Q * P ^ 2 * Z ^ 7 := by positivity
      linarith [mul_nonneg h0 (sub_nonneg.2 h_step_39029)]
    linarith [h_step_49070, e2, aux_sym_7858, h_step_17156, hA, hB]
  have hsq : √(Δ / 2) ≤ Q / (50 * Z) := by
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg h_step_17208.le (by linarith), ?_⟩
    have h_step_21241 : 8 * Q ^ 2 / Z ^ 10 ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      rw [div_le_div_iff₀ (pow_pos h_step_1054 10) (by positivity)]
      have hh : 0 ≤ Q ^ 2 * Z ^ 2 * (Z ^ 8 - 40000) := mul_nonneg (by positivity) (by linarith)
      nlinarith [hh]
    have h4 : 4 * (Q * P ^ 2 * Z ^ 8) ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hh : 0 ≤ Q * (Q - 20000 * P ^ 2 * Z ^ 10) := mul_nonneg h_step_17208.le (by linarith)
      nlinarith [hh]
    have aux_sym_755 : (Q / (50 * Z)) ^ 2 = 2 * (Q ^ 2 / (5000 * Z ^ 2)) := by field_simp; try ring
    rw [aux_sym_755]
    have aux_sym_6595 : 16 * Q ^ 2 / Z ^ 10 = 2 * (8 * Q ^ 2 / Z ^ 10) := by ring
    rw [aux_sym_6595] at h_step_49070
    nlinarith [h_step_49070, e2, h_step_21241, h4]
  have aux_sym_6445 : aux_sym_1793 * √(Δ / 2) ≤ Q / 25 := by
    calc aux_sym_1793 * √(Δ / 2) ≤ 2 * Z * (Q / (50 * Z)) :=
          mul_le_mul hns hsq (Real.sqrt_nonneg _) (by linarith)
      _ = Q / 25 := by field_simp; try ring
  linarith [T1, aux_sym_1183, aux_sym_6445]

end aux_sym_10207.AuxNs3964.GaloisNumberFieldNs108

namespace aux_sym_10207.AuxNs3964

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field GaloisNumberFieldNs108

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_eq_zero_lem_9 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (y z : E.w.W.M.F) (n : E.S.X), y.aux_sym_181 = 0 → z.aux_sym_181 = 0 → aux_sym_2804 y ≤ E.Z ^ κ → aux_sym_2804 z ≤ E.Z ^ κ →
      aux_sym_6129 (E.S.aux_sym_27 y) (E.S.aux_sym_27 z) - aux_sym_6129 y z ≤ (E.Z ^ k')⁻¹ → E.S.aux_sym_10069 n = 0 → dist n AuxNs423.o ≤ E.A * E.Z ^ κ →
      E.S.b y n + E.S.b z n - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (y ⊞₂ z) n := by
  intro κ k
  refine ⟨(κ + 1) * (4 * k + 24), (κ + 1) * (4 * k + 30), fun E hE y z n hy hz hny hnz h_step_23599 hvol hdist => ?_⟩
  have aux_sym_5944 := E.aux_sym_5516
  have h_step_1054 : 0 < E.Z := by linarith
  have aux_sym_1266 : 1 ≤ E.Z := by linarith
  obtain ⟨h_step_27784, h_step_19802⟩ : ∃ h_step_27784, h_step_27784 = E.Z ^ (κ + 1) := ⟨_, rfl⟩
  have h_step_41176 : E.Z ≤ h_step_27784 := by rw [h_step_19802]; exact le_self_pow₀ aux_sym_1266 (by omega)
  have h_step_45489 : 100 ≤ h_step_27784 := aux_sym_5944.trans h_step_41176
  have h_step_20411 : 0 < h_step_27784 := by linarith
  have hκ : E.Z ^ κ ≤ h_step_27784 := by rw [h_step_19802]; exact pow_le_pow_right₀ aux_sym_1266 (by omega)
  have hβ : h_step_27784 ^ (4 * k + 30) ≤ E.g.β := by
    rw [h_step_19802, ← pow_mul]; exact aux_le_lem_1677 hE
  have h_step_45916 : 0 < E.g.β := lt_of_lt_of_le (pow_pos h_step_20411 _) hβ
  have sq_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y := fun hx hy h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at this
  have h_step_9298 : aux_sym_2804 y ≤ h_step_27784 := hny.trans hκ
  have h_step_22983 : aux_sym_2804 z ≤ h_step_27784 := hnz.trans hκ
  have hns : aux_sym_2804 (y ⊞₂ z) ≤ 2 * h_step_27784 := by
    have h1 := aux_eq_lem_15214 y z
    have h3 : aux_sym_6129 y z ≤ aux_sym_2804 y * aux_sym_2804 z := (le_abs_self _).trans (aux_le_lem_2748 y z)
    have h4 : aux_sym_2804 y * aux_sym_2804 z ≤ h_step_27784 * h_step_27784 := mul_le_mul h_step_9298 h_step_22983 (aux_sym_6881 _) h_step_20411.le
    have h5 : aux_sym_2804 y ^ 2 ≤ h_step_27784 ^ 2 := pow_le_pow_left₀ (aux_sym_6881 _) h_step_9298 2
    have aux_sym_10106 : aux_sym_2804 z ^ 2 ≤ h_step_27784 ^ 2 := pow_le_pow_left₀ (aux_sym_6881 _) h_step_22983 2
    exact sq_le (aux_sym_6881 _) (by linarith) (by nlinarith [h1, h3, h4, h5, aux_sym_10106])
  obtain ⟨P, hP⟩ : ∃ P, P = h_step_27784 ^ k := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ (by linarith)
  have hP0 : 0 < P := by linarith
  have h_step_8033 : E.Z ^ k ≤ P := by rw [hP]; exact pow_le_pow_left₀ h_step_1054.le h_step_41176 k
  obtain ⟨Q, h_step_49587⟩ : ∃ Q, Q = E.g.β * P⁻¹ := ⟨_, rfl⟩
  have h_step_19187 : E.g.β = Q * P := by rw [h_step_49587, mul_assoc, inv_mul_cancel₀ hP0.ne', mul_one]
  have h_step_48140 : P ^ 3 * h_step_27784 ^ 30 ≤ Q := by
    have h_step_13922 : h_step_27784 ^ (4 * k + 30) = P ^ 3 * h_step_27784 ^ 30 * P := by
      rw [pow_add, mul_comm 4 k, pow_mul, ← hP]; ring
    rw [h_step_13922, h_step_19187] at hβ
    exact le_of_mul_le_mul_right hβ hP0
  have h_step_33036 : E.g.β * h_step_27784 ^ (k + 7) = Q * P * (P * h_step_27784 ^ 7) := by rw [h_step_19187, pow_add, ← hP]
  have h_step_26119 : E.Z ^ ((κ + 1) * (4 * k + 24)) = P ^ 4 * h_step_27784 ^ 24 := by
    rw [pow_mul, ← h_step_19802, pow_add, mul_comm 4 k, pow_mul, ← hP]
  set t : ℝ≥0 := (E.g.β * h_step_27784 ^ (k + 7)).toNNReal with ht
  have h_step_41314 : (t : ℝ) = Q * P * (P * h_step_27784 ^ 7) := by
    rw [ht, Real.coe_toNNReal _ (mul_nonneg h_step_45916.le (pow_nonneg h_step_20411.le _)), h_step_33036]
  have aux_sym_9449 : 0 < t := by
    rw [← NNReal.coe_pos, h_step_41314]
    exact mul_pos (mul_pos (lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_step_20411 30)) h_step_48140) hP0)
      (mul_pos hP0 (pow_pos h_step_20411 7))
  have h_step_6366 := aux_sym_10207.AuxNs2966.aux_decl_645 E.S.aux_sym_195 hy hz n hvol aux_sym_9449
  have hD1 := le_of_nnreal_lem_202 E hy hz t
  have aux_sym_8433 := le_of_nnreal_lem_202 E hz hy t
  rw [aux_sym_876 (E.S.aux_sym_27 z), aux_sym_876 z] at aux_sym_8433
  rw [h_step_41314] at h_step_6366 hD1 aux_sym_8433
  have hε : aux_sym_6129 (E.S.aux_sym_27 y) (E.S.aux_sym_27 z) - aux_sym_6129 y z ≤ 2 / (P ^ 4 * h_step_27784 ^ 24) := by
    rw [← h_step_26119, div_eq_mul_inv]
    linarith [inv_nonneg.2 (pow_nonneg h_step_1054.le ((κ + 1) * (4 * k + 24)))]
  have hd : dist n AuxNs423.o ≤ Q * P * h_step_27784 * h_step_27784 ^ 2 := by
    have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg h_step_45916.le h_step_1054.le)
    have e1 : E.g.β * E.Z * E.Z ^ κ = Q * P * h_step_27784 := by rw [h_step_19187, h_step_19802, pow_succ]; ring
    rw [hA, e1] at hdist
    have h_step_52322 : 0 ≤ Q * P * h_step_27784 := mul_nonneg (by rw [← h_step_19187]; exact h_step_45916.le) h_step_20411.le
    have : Q * P * h_step_27784 * 1 ≤ Q * P * h_step_27784 * h_step_27784 ^ 2 :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) h_step_52322
    linarith
  have h_step_31309 : ((2 * t) • y).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, hy, mul_zero]
  have h_step_15902 : ((2 * t) • z).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, hz, mul_zero]
  have h_step_36501 := add_nonneg (aux_sym_9833.aux_le_lem_10636 E.S.aux_sym_195 h_step_31309 h_step_15902) (aux_sym_9833.aux_le_lem_10636 E.S.aux_sym_195 h_step_15902 h_step_31309)
  have key := aux_le_lem_6098 h_step_45489 hP1 h_step_48140 hε dist_nonneg hd h_step_9298 h_step_22983 (aux_sym_6881 _) hns h_step_36501
    (add_le_add hD1 aux_sym_8433)
  have h_step_17065 : Q ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [h_step_49587]; exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos h_step_1054 k) h_step_8033) h_step_45916.le
  have hlast : E.S.b y n + E.S.b z n - Q ≤ E.S.b (y ⊞₂ z) n := by
    refine le_trans ?_ h_step_6366
    rw [sub_sub, sub_sub]
    rw [add_assoc] at key
    exact sub_le_sub_left key _
  linarith [hlast, h_step_17065]

theorem aux_eq_zero_lem_283 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ y u w : E.w.W.M.F, y.aux_sym_181 = 0 → u.aux_sym_181 = 0 → w.aux_sym_181 = 0 → aux_sym_2804 y ≤ E.Z ^ κ → aux_sym_2804 u ≤ E.Z ^ κ →
      aux_sym_2804 w ≤ E.Z ^ κ → aux_sym_6129 (E.S.aux_sym_27 u) (E.S.aux_sym_27 w) - aux_sym_6129 u w ≤ (E.Z ^ k')⁻¹ →
      E.S.b y (E.S.aux_sym_344 (E.A • u)) + E.A * aux_sym_6129 y w - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b y (E.S.aux_sym_344 (E.A • (u ⊞₂ w))) := by
  intro κ k
  refine ⟨2 * k + 2 * κ + 4, 3 * κ + 2 * k + 2, fun E hE y u w hy hu hw hny h_step_13830 h_step_36821 h_step_23599 => ?_⟩
  have aux_sym_5944 := E.aux_sym_5516
  have h_step_1054 : 0 < E.Z := by linarith
  have aux_sym_1266 : 1 ≤ E.Z := by linarith
  have hβ : E.Z ^ (3 * κ + 2 * k + 2) ≤ E.g.β := aux_le_lem_1677 hE
  have h_step_45916 : 0 < E.g.β := lt_of_lt_of_le (pow_pos h_step_1054 _) hβ
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg h_step_45916.le h_step_1054.le)
  have h_step_1139 : (E.A • u).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, hu, mul_zero]
  have h_step_4910 : (E.A • w).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, hw, mul_zero]
  have h_step_45986 := aux_sym_10207.AuxNs2966.aux_le_lem_6418 E.S.res hy h_step_1139 h_step_4910
  have hr1 : (E.S.res.auxDef_6224 (E.A • u)).aux_sym_2728 = E.A • E.S.aux_sym_27 u := by
    rw [aux_sym_9833.Field.aux_sym_5890.eq_of_nnreal_lem_449, aux_sym_6440.eq_of_nnreal_lem_268]; exact congrArg _ (aux_eq_lem_16332 E hu)
  have aux_sym_4352 : (E.S.res.auxDef_6224 (E.A • w)).aux_sym_2728 = E.A • E.S.aux_sym_27 w := by
    rw [aux_sym_9833.Field.aux_sym_5890.eq_of_nnreal_lem_449, aux_sym_6440.eq_of_nnreal_lem_268]; exact congrArg _ (aux_eq_lem_16332 E hw)
  rw [hr1, aux_sym_4352, aux_sym_3973, aux_sym_3973, aux_eq_lem_14871, aux_sym_876 y (E.A • w), aux_sym_1725, aux_sym_876 w y, ← aux_sym_7451] at h_step_45986
  have h_step_44631 : E.S.b y (E.S.aux_sym_344 (E.A • u)) + (E.A : ℝ) * aux_sym_6129 y w -
      aux_sym_2804 y * √(2 * ((E.A : ℝ) * (E.A : ℝ) * aux_sym_6129 (E.S.aux_sym_27 u) (E.S.aux_sym_27 w) - (E.A : ℝ) * (E.A : ℝ) * aux_sym_6129 u w +
        2 * ((E.A : ℝ) * aux_sym_2804 w))) ≤ E.S.b y (E.S.aux_sym_344 (E.A • (u ⊞₂ w))) := h_step_45986
  obtain ⟨p, hp⟩ : ∃ p, p = E.Z ^ k := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = E.Z ^ κ := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have aux_sym_2439 : 0 < q := by rw [hq]; positivity
  have aux_sym_6527 : E.Z ^ (2 * k + 2 * κ + 4) = p ^ 2 * q ^ 2 * E.Z ^ 4 := by rw [hp, hq]; ring
  have aux_sym_8738 : E.Z ^ (3 * κ + 2 * k + 2) = q ^ 3 * p ^ 2 * E.Z ^ 2 := by rw [hp, hq]; ring
  rw [aux_sym_8738] at hβ
  rw [aux_sym_6527] at h_step_23599
  rw [← hq] at hny h_step_36821
  obtain ⟨M, hM⟩ : ∃ M, M = E.g.β * p⁻¹ * q⁻¹ := ⟨_, rfl⟩
  have aux_sym_7333 : 0 ≤ M := by
    rw [hM]; exact mul_nonneg (mul_nonneg h_step_45916.le (inv_nonneg.2 hp0.le)) (inv_nonneg.2 aux_sym_2439.le)
  have h1 : (E.A : ℝ) * (E.A : ℝ) * aux_sym_6129 (E.S.aux_sym_27 u) (E.S.aux_sym_27 w) - (E.A : ℝ) * (E.A : ℝ) * aux_sym_6129 u w ≤ M ^ 2 / 4 := by
    have h_step_41257 : 0 ≤ (E.A : ℝ) * (E.A : ℝ) := by positivity
    have h := mul_le_mul_of_nonneg_left h_step_23599 h_step_41257
    rw [mul_sub] at h
    have e : (E.A : ℝ) * (E.A : ℝ) * (p ^ 2 * q ^ 2 * E.Z ^ 4)⁻¹ = M ^ 2 / E.Z ^ 2 := by
      rw [hA, hM]; field_simp; try ring
    have h_step_10556 : M ^ 2 / E.Z ^ 2 ≤ M ^ 2 / 4 :=
      div_le_div_of_nonneg_left (sq_nonneg M) (by norm_num) (by nlinarith)
    linarith
  have h2 : (E.A : ℝ) * aux_sym_2804 w ≤ M ^ 2 / 8 := by
    have h21 : (E.A : ℝ) * aux_sym_2804 w ≤ E.g.β * E.Z * q := by
      rw [hA]; exact mul_le_mul_of_nonneg_left h_step_36821 (mul_nonneg h_step_45916.le h_step_1054.le)
    have h_step_21241 : 8 * E.Z * (p ^ 2 * q ^ 3) ≤ E.Z ^ 2 * (p ^ 2 * q ^ 3) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have h_step_256 : 8 * E.Z * p ^ 2 * q ^ 3 ≤ E.g.β := by nlinarith [h_step_21241, hβ]
    have e2 : M ^ 2 / 8 = E.g.β * E.g.β / (8 * p ^ 2 * q ^ 2) := by rw [hM]; field_simp; try ring
    rw [e2, le_div_iff₀ (by positivity)]
    calc (E.A : ℝ) * aux_sym_2804 w * (8 * p ^ 2 * q ^ 2) ≤ E.g.β * E.Z * q * (8 * p ^ 2 * q ^ 2) :=
          mul_le_mul_of_nonneg_right h21 (by positivity)
      _ = E.g.β * (8 * E.Z * p ^ 2 * q ^ 3) := by ring
      _ ≤ E.g.β * E.g.β := mul_le_mul_of_nonneg_left h_step_256 h_step_45916.le
  have hX : 2 * ((E.A : ℝ) * (E.A : ℝ) * aux_sym_6129 (E.S.aux_sym_27 u) (E.S.aux_sym_27 w) - (E.A : ℝ) * (E.A : ℝ) * aux_sym_6129 u w +
      2 * ((E.A : ℝ) * aux_sym_2804 w)) ≤ M ^ 2 := by linarith
  have hsq := Real.sqrt_le_iff.mpr ⟨aux_sym_7333, hX⟩
  have hfin : aux_sym_2804 y * √(2 * ((E.A : ℝ) * (E.A : ℝ) * aux_sym_6129 (E.S.aux_sym_27 u) (E.S.aux_sym_27 w) -
      (E.A : ℝ) * (E.A : ℝ) * aux_sym_6129 u w + 2 * ((E.A : ℝ) * aux_sym_2804 w))) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc _ ≤ q * M := mul_le_mul hny hsq (Real.sqrt_nonneg _) aux_sym_2439.le
      _ = E.g.β * (E.Z ^ k)⁻¹ := by rw [hM, ← hp]; field_simp
  linarith [h_step_44631, hfin]

theorem aux_eq_zero_lem_1296 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ y u : E.w.W.M.F, y.aux_sym_181 = 0 → u.aux_sym_181 = 0 → aux_sym_2804 y ≤ E.Z ^ κ →
      E.S.b y (E.S.aux_sym_344 (E.A • u)) ≤ E.A * aux_sym_6129 (E.S.aux_sym_27 y) (E.S.aux_sym_27 u) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨κ + k + 2, fun E hE y u hy hu hny => ?_⟩
  have aux_sym_5944 := E.aux_sym_5516
  have h_step_1054 : 0 < E.Z := by linarith
  have hb := aux_sym_10207.AuxNs2966.le_of_nnreal_lem_171 E.S y u E.A
  rw [aux_eq_lem_16332 E hy, aux_eq_lem_16332 E hu, aux_sym_9833.aux_eq_lem_12444 hy] at hb
  have hβ : E.Z ^ (κ + k + 2) ≤ E.g.β := aux_le_lem_1677 hE
  have hk : (0 : ℝ) < E.Z ^ k := pow_pos h_step_1054 k
  have e : E.Z ^ (κ + k + 2) * (E.Z ^ k)⁻¹ = E.Z ^ κ * E.Z ^ 2 := by
    rw [pow_add, pow_add]; field_simp; try ring
  have h1 : E.Z ^ (κ + k + 2) * (E.Z ^ k)⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    mul_le_mul_of_nonneg_right hβ (inv_nonneg.2 hk.le)
  have h2 : 2 * aux_sym_2804 y ≤ E.Z ^ κ * E.Z ^ 2 := by
    have h_step_11716 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have hq : 0 ≤ E.Z ^ κ := by positivity
    nlinarith [mul_le_mul hny h_step_11716 (by norm_num) hq, aux_sym_6881 y]
  linarith [hb, e, h1, h2]

theorem sqrt_le_lem_20 : ∀ j : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → E.Z ^ j ≤ Real.sqrt E.g.β := by
  intro j
  refine ⟨2 * j, fun E hE => ?_⟩
  have h_step_1054 : 0 ≤ E.Z := by linarith [E.aux_sym_5516]
  have h := aux_le_lem_1677 hE
  have h2 : (E.Z ^ j) ^ 2 ≤ E.g.β := by
    calc (E.Z ^ j) ^ 2 = E.Z ^ (2 * j) := by ring
      _ ≤ E.g.β := h
  exact (le_abs_self _).trans (Real.abs_le_sqrt h2)

end aux_sym_10207.AuxNs3964

end

module

public import Proofs.Galois.GaloisNumberFieldLog6
public import Proofs.Galois.GaloisNumberFieldZmod2
public import Proofs.Galois.GaloisNumberFieldDistLe21
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasureGaloisNumberField146
public import Proofs.Measure.MeasureGaloisNumberFieldLt8
public import Proofs.Measure.MeasureGaloisNumberFieldLe151
public import Proofs.Galois.GaloisNumberFieldDistEqZero2
public import Proofs.Metric.DistNnreal4
public import Proofs.Ideal.IdealRingHomNnrealEq
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureLogFinsetEq2
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureIntegralFilterExists2
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs3964

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem aux_le_lem_7714 (hH : AuxNs305.expNnrealDef_4 L) : ∀ aux_sym_6518 k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (aux_sym_7739 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q) (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q'),
      E.cardDef_121 aux_sym_6518 aux_sym_7739 m q q' X aux_sym_7894 →
    ∀ (r : ℕ) (t : ℝ), 0 ≤ t → t ≤ E.A → E.P ^ r ∣ q' → (r : ℝ) ≤ E.Z ^ 3 →
    ∀ (a : aux_sym_4209 L) (k₁ : κ), E.AuxNs2627 m a q →
      E.S.b (E.ℛ.aux_sym_3555 a q (X k₁)) (E.S.aux_sym_344 (t.toNNReal • aux_sym_9505 E.w.W (E.aux_sym_81 r (X k₁)))) - E.g.β * (E.Z ^ k)⁻¹ ≤
          E.S.b (E.ℛ.aux_sym_3555 a q (X k₁)) (E.S.aux_sym_344 (t.toNNReal • E.auxDef_5154 aux_sym_7739 (E.P ^ r) X aux_sym_7894)) ∧
        -(E.g.β * (E.Z ^ k)⁻¹) ≤ E.S.b (E.ℛ.aux_sym_3555 a q (X k₁)) (E.S.aux_sym_344 (t.toNNReal • E.auxDef_5154 aux_sym_7739 (E.P ^ r) X aux_sym_7894)) := by
  intro aux_sym_6518 k
  obtain ⟨k', c₁, h_step_45986⟩ := aux_eq_zero_lem_283 (L := L) (aux_sym_6518 + 5) (k + 1)
  obtain ⟨c₂, h_step_14260⟩ := aux_le_lem_8427 (L := L)
  refine ⟨max (max c₁ c₂) (aux_sym_6518 + k + 10), ?_⟩
  intro E hE ι κ _ _ _ _ aux_sym_7739 m q q' _ _ X aux_sym_7894 hF r t aux_sym_9449 htA hr h_step_25315 a k₁ h_step_34073
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_step_29921 : E.AuxNs149 (aux_sym_6518 + k + 10) := hE.mono (le_max_right _ _)
  have hcR : aux_sym_6518 + k + 10 ≤ E.aux_sym_2847 := h_step_29921.1
  have hZT : E.Z ^ (aux_sym_6518 + k + 10) ≤ E.sc.T := h_step_29921.2.1
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : 0 < E.Z := by linarith
  have aux_sym_1266 : 1 ≤ E.Z := by linarith
  have aux_sym_9572 : 1 ≤ E.sc.T := by linarith [E.sc.aux_sym_5686]
  have aux_sym_4786 : 0 < E.sc.T := by linarith
  have h_step_45916 : 0 < E.g.β := E.g.fld_2271
  have he0 : 0 < E.sc.e := E.sc.aux_sym_1729
  have h_step_31128 : 0 < E.sc.τ := E.sc.aux_sym_3445
  have hc1 : 1 ≤ E.aux_sym_2847 := by omega
  have h_step_35188 : ∀ j, j ≤ aux_sym_6518 + k + 10 → E.Z ^ j ≤ E.sc.T := fun j hj =>
    (pow_le_pow_right₀ aux_sym_1266 hj).trans hZT
  have h_step_43784 : E.Z ≤ E.sc.T := by simpa using h_step_35188 1 (by omega)
  have hε : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 3))⁻¹ := by
    have h1 : E.sc.e ≤ (E.sc.T ^ (k + 5))⁻¹ :=
      E.aux_sym_7415.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
    have h2 : (E.sc.T ^ (k + 5))⁻¹ * E.sc.T ^ 2 = (E.sc.T ^ (k + 3))⁻¹ := by
      rw [show k + 5 = (k + 3) + 2 by omega, pow_add E.sc.T (k + 3) 2, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity),
        mul_one]
    have h3 : (E.sc.T ^ (k + 3))⁻¹ ≤ (E.Z ^ (k + 3))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ h_step_1054.le h_step_43784 _)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (k + 5))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (E.sc.T ^ (k + 3))⁻¹ := h2
      _ ≤ _ := h3
  have h_step_41769 : E.sc.e ≤ (E.Z ^ (k + 3))⁻¹ :=
    (le_mul_of_one_le_right he0.le (one_le_pow₀ aux_sym_9572)).trans hε
  set ρ : ℝ := (E.Z ^ (k + 1))⁻¹ with hρ
  set σ : ℝ := (E.Z ^ k)⁻¹ with hσ
  have h_step_22640 : 0 ≤ ρ := by positivity
  have h_step_40570 : E.Z ^ 2 * (E.Z ^ (k + 3))⁻¹ = ρ := by
    rw [hρ, show k + 3 = (k + 1) + 2 by omega, pow_add E.Z (k + 1) 2, mul_inv]
    field_simp
  have h_step_5796 : E.Z * (E.Z ^ (k + 3))⁻¹ ≤ ρ := by
    rw [← h_step_40570]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  have h_step_27917 : 6 * ρ ≤ σ := by
    rw [hρ, hσ, pow_succ, mul_inv]
    have hi : 6 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_step_1054]; linarith
    have := inv_nonneg.2 (pow_nonneg h_step_1054.le k)
    nlinarith
  have h_step_13230 : AuxNs2909 (fun o k => X k o) := aux_sym_9113 hF.2.2.1
  have h_step_6856 : AuxNs2909 (X k₁) := (aux_iff_lem_1763.1 h_step_13230).1 k₁
  set y := E.ℛ.aux_sym_3555 a q (X k₁) with h_step_11123
  have hy0 : y.aux_sym_181 = 0 :=
    (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X k₁, h_step_34073.1, h_step_34073.2.1, h_step_34073.2.2.2.1, h_step_34073.2.2.2.1,
      h_step_34073.2.2.2.2, h_step_6856, rfl⟩).1.1
  have h_step_16070 : aux_sym_2804 y ≤ E.Z := by
    have h := h_step_14260 E h_step_26162 m q a (X k₁) h_step_34073 h_step_6856
    have := aux_sym_10020.aux_sym_6881 y
    nlinarith
  have h_step_32598 := aux_sym_10207.AuxNs3964.AuxNs2492.aux_lem_33213 E h_step_34073
  obtain ⟨hU, hpr, hG, h_step_45759, h_step_7720, h_step_27681⟩ :=
    aux_sym_10207.GaloisNumberFieldNs56.aux_sym_2394 E aux_sym_7739 m q q' X aux_sym_7894 aux_sym_6518 hF r hr h_step_25315 k₁
  set h_step_41180 := aux_sym_10207.GaloisNumberFieldNs56.auxDef_1784 E aux_sym_7739 r X aux_sym_7894 k₁ with h_step_46180
  set V := aux_sym_10207.GaloisNumberFieldNs56.auxDef_7646 E aux_sym_7739 r X aux_sym_7894 k₁ with h_step_49860
  obtain ⟨h_step_37940, hUV, h_step_23585⟩ := aux_sym_3104.1 hU
  obtain ⟨h_step_19893, h_step_8755⟩ := aux_sym_9780 (W := E.w.W) h_step_23585
  have h_step_24326 := (aux_sym_10207.AuxNs2966.aux_eq_zero_lem_1051 E.S hU).2
  set G := E.auxDef_5154 aux_sym_7739 (E.P ^ r) X aux_sym_7894 with h_step_15761
  have h_step_53488 : G = aux_sym_9505 E.w.W h_step_41180 ⊞₂ aux_sym_9505 E.w.W V := hG.symm.trans h_step_19893
  have h_step_4925 : (aux_sym_9505 E.w.W h_step_41180).aux_sym_181 = 0 := (E.w.W.aux_eq_zero_lem_665 (aux_lem_15041 h_step_37940.1)).1
  have h_step_129 : (aux_sym_9505 E.w.W V).aux_sym_181 = 0 := (E.w.W.aux_eq_zero_lem_665 (aux_lem_15041 hUV.1)).1
  have h_step_40784 : G.aux_sym_181 = 0 := by rw [← hG]; exact (E.w.W.aux_eq_zero_lem_665 (aux_lem_15041 hU.1)).1
  have h_step_22821 : (aux_sym_9505 E.w.W (E.aux_sym_81 r (X k₁))).aux_sym_181 = 0 := (E.w.W.aux_eq_zero_lem_665 (aux_lem_15041 h_step_45759)).1
  have h_step_9618 : 0 ≤ Real.log (Fintype.card (aux_sym_8728 E.w.D (E.P ^ r))) := Real.log_natCast_nonneg _
  have h_step_51024 : 0 ≤ Real.log (Fintype.card ((κ → aux_sym_8728 E.w.D q) × ({b : ι // b ≠ aux_sym_7739 k₁} → aux_sym_8728 E.w.D (E.P ^ r)))) :=
    Real.log_natCast_nonneg _
  have hsum : Real.log (Fintype.card (aux_sym_8728 E.w.D (E.P ^ r))) +
      Real.log (Fintype.card ((κ → aux_sym_8728 E.w.D q) × ({b : ι // b ≠ aux_sym_7739 k₁} → aux_sym_8728 E.w.D (E.P ^ r)))) ≤
        E.sc.T := by
    have a1 : E.Z ^ 4 ≤ E.Z ^ (aux_sym_6518 + 4) := pow_le_pow_right₀ aux_sym_1266 (by omega)
    have a3 : (3 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have a2 : 3 * E.Z ^ (aux_sym_6518 + 4) ≤ E.Z ^ (aux_sym_6518 + 6) := by
      rw [show aux_sym_6518 + 6 = (aux_sym_6518 + 4) + 2 by omega, pow_add E.Z (aux_sym_6518 + 4) 2]
      have := mul_le_mul_of_nonneg_left a3 (pow_pos h_step_1054 (aux_sym_6518 + 4)).le
      linarith
    linarith [h_step_35188 (aux_sym_6518 + 6) (by omega)]
  have h_step_23329 : E.sc.T ≤ E.sc.T ^ 2 := by nlinarith
  have aux_sym_8532 : H V ≤ E.sc.T ^ 2 := by rw [AuxNs2909.H hUV]; linarith
  have hHp : H (aux_sym_352 h_step_41180 V) ≤ E.sc.T ^ 2 := by
    rw [AuxNs2909.H hU, Fintype.card_prod, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    linarith
  have h_step_2187 : Real.log (Fintype.card (aux_sym_8728 E.w.D (E.P ^ r))) ≤ E.sc.T ^ 2 := by linarith
  have h_step_9001 : -(E.sc.e * E.sc.T ^ 2) ≤ aux_sym_6129 y (aux_sym_9505 E.w.W V) :=
    aux_sym_10207.AuxNs205.AuxNs6105.aux_le_lem_8864 E.ℛ hc1 h_step_32598 h_step_34073.2.2.2.2 h_step_6856 hUV.1 aux_sym_8532
  have hPG : -(E.sc.e * E.sc.T ^ 2) ≤ aux_sym_6129 y G := by
    rw [← hG]; exact aux_sym_10207.AuxNs205.AuxNs6105.aux_le_lem_8864 E.ℛ hc1 h_step_32598 h_step_34073.2.2.2.2 h_step_6856 hU.1 hHp
  set aux_sym_10779 : ℝ≥0 := t.toNNReal with h_step_10498
  have h_step_1367 : (aux_sym_10779 : ℝ) = t := Real.coe_toNNReal t aux_sym_9449
  have h_step_25880 : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := by
    unfold AuxNs3964.A
    rw [Real.coe_toNNReal _ (by positivity)]
  have h_step_19624 : t ≤ E.g.β * E.Z := by rw [← h_step_25880]; exact htA
  have h_step_54635 : (aux_sym_10779 • G).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, h_step_40784, mul_zero]
  have aux_sym_9715 : aux_sym_6129 y.aux_sym_2728 (aux_sym_10779 • G).aux_sym_2728 ≤ E.S.b y (E.S.aux_sym_344 (aux_sym_10779 • G)) :=
    (aux_sym_4249.aux_sym_9762.dist_eq_zero_lem_4 E.S.aux_sym_195 y (aux_sym_10779 • G)).1
  rw [aux_sym_9833.aux_eq_lem_12444 hy0, aux_sym_9833.aux_eq_lem_12444 h_step_54635, aux_sym_10020.eq_of_nnreal_lem_359, h_step_1367] at aux_sym_9715
  have aux_sym_8976 : -(E.g.β * ρ) ≤ t * aux_sym_6129 y G := by
    have e1 : -(t * (E.sc.e * E.sc.T ^ 2)) ≤ t * aux_sym_6129 y G := by
      have := mul_le_mul_of_nonneg_left hPG aux_sym_9449
      linarith
    have e2 : t * (E.sc.e * E.sc.T ^ 2) ≤ E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ :=
      mul_le_mul h_step_19624 hε (by positivity) (by positivity)
    have aux_sym_7858 : E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ ≤ E.g.β * ρ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h_step_5796 h_step_45916.le
    linarith
  have h_step_16590 : E.g.β * ρ ≤ E.g.β * σ := mul_le_mul_of_nonneg_left (by linarith) h_step_45916.le
  refine ⟨?_, by linarith⟩
  have hdist : dist (aux_sym_9505 E.w.W (E.aux_sym_81 r (X k₁))) (aux_sym_9505 E.w.W h_step_41180) ≤ 4 * E.sc.e :=
    (aux_sym_10207.AuxNs205.MeasureGaloisNs61.dist_sqrt_le_of_log_lem E.w E.sc h_step_45759 h_step_37940.1 hpr (by nlinarith) h_step_2187).trans
      (div_le_self (by positivity) (Real.one_le_sqrt.2 aux_sym_9572))
  have hm1 : (aux_sym_10779 • aux_sym_9505 E.w.W (E.aux_sym_81 r (X k₁))).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, h_step_22821, mul_zero]
  have aux_sym_3668 : (aux_sym_10779 • aux_sym_9505 E.w.W h_step_41180).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, h_step_4925, mul_zero]
  have hbF := aux_sym_9833.dist_le_lem_189 E.S.aux_sym_195 hy0 hy0 hm1 aux_sym_3668
  rw [dist_self, zero_mul, add_zero, aux_sym_10020.dist_eq_of_nnreal_lem, h_step_1367] at hbF
  have aux_sym_2568 : aux_sym_2804 y * (t * dist (aux_sym_9505 E.w.W (E.aux_sym_81 r (X k₁))) (aux_sym_9505 E.w.W h_step_41180)) ≤
      E.Z * (E.g.β * E.Z * (4 * E.sc.e)) :=
    mul_le_mul h_step_16070 (mul_le_mul h_step_19624 hdist dist_nonneg (by positivity)) (by positivity) h_step_1054.le
  have aux_sym_4641 : E.Z * (E.g.β * E.Z * (4 * E.sc.e)) ≤ 4 * (E.g.β * ρ) := by
    have : E.Z * (E.g.β * E.Z * (4 * E.sc.e)) = 4 * E.g.β * (E.Z ^ 2 * E.sc.e) := by ring
    rw [this, ← h_step_40570, mul_assoc 4]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ h_step_45916.le
    exact mul_le_mul_of_nonneg_left h_step_41769 (by positivity)
  have h_step_51935 : (0 : ℝ≥0) < E.A := by
    rw [← NNReal.coe_pos, h_step_25880]; positivity
  set t' : ℝ≥0 := aux_sym_10779 / E.A with h_step_30283
  have h_step_44445 : E.A * t' = aux_sym_10779 := mul_div_cancel₀ aux_sym_10779 h_step_51935.ne'
  have h_step_46824 : t' ≤ 1 := by
    rw [h_step_30283, div_le_one h_step_51935, h_step_10498]
    exact Real.toNNReal_le_iff_le_coe.2 htA
  have aux_sym_4595 : ∀ x : E.w.W.M.F, E.A • (t' • x) = aux_sym_10779 • x := fun x => by rw [smul_smul, h_step_44445]
  have h_step_18863 : ((E.A : ℝ≥0) : ℝ) * (t' : ℝ) = t := by rw [← NNReal.coe_mul, h_step_44445, h_step_1367]
  have hu0 : (t' • aux_sym_9505 E.w.W h_step_41180).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, h_step_4925, mul_zero]
  have hw0 : (t' • aux_sym_9505 E.w.W V).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, h_step_129, mul_zero]
  have h_step_10123 : E.Z ≤ E.Z ^ (aux_sym_6518 + 5) := le_self_pow₀ aux_sym_1266 (by omega)
  have h_step_23960 : aux_sym_2804 (aux_sym_9505 E.w.W h_step_41180) ≤ E.Z ^ (aux_sym_6518 + 5) := by
    have h := log_card_eq_lem_20 E h_step_41180 h_step_37940
    have h2 : aux_sym_2804 (aux_sym_9505 E.w.W h_step_41180) ^ 2 ≤ (E.Z ^ 2) ^ 2 := by rw [h]; nlinarith [h_step_7720]
    have h3 := (pow_le_pow_iff_left₀ (aux_sym_10020.aux_sym_6881 _) (by positivity) two_ne_zero).1 h2
    exact h3.trans (pow_le_pow_right₀ aux_sym_1266 (by omega))
  have h_step_49045 : aux_sym_2804 (aux_sym_9505 E.w.W V) ≤ E.Z ^ (aux_sym_6518 + 5) := by
    have h := log_card_eq_lem_20 E V hUV
    have a1 : 2 * E.Z ^ (aux_sym_6518 + 4) ≤ (E.Z ^ (aux_sym_6518 + 5)) ^ 2 := by
      rw [← pow_mul]
      calc 2 * E.Z ^ (aux_sym_6518 + 4) ≤ E.Z * E.Z ^ (aux_sym_6518 + 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = E.Z ^ (aux_sym_6518 + 5) := by ring
        _ ≤ E.Z ^ ((aux_sym_6518 + 5) * 2) := pow_le_pow_right₀ aux_sym_1266 (by omega)
    have h2 : aux_sym_2804 (aux_sym_9505 E.w.W V) ^ 2 ≤ (E.Z ^ (aux_sym_6518 + 5)) ^ 2 := by rw [h]; linarith
    exact (pow_le_pow_iff_left₀ (aux_sym_10020.aux_sym_6881 _) (by positivity) two_ne_zero).1 h2
  have h_step_51652 : aux_sym_2804 (t' • aux_sym_9505 E.w.W h_step_41180) ≤ E.Z ^ (aux_sym_6518 + 5) := by
    rw [aux_sym_10020.aux_eq_lem_14871]
    exact (mul_le_of_le_one_left (aux_sym_10020.aux_sym_6881 _) h_step_46824).trans h_step_23960
  have hwn : aux_sym_2804 (t' • aux_sym_9505 E.w.W V) ≤ E.Z ^ (aux_sym_6518 + 5) := by
    rw [aux_sym_10020.aux_eq_lem_14871]
    exact (mul_le_of_le_one_left (aux_sym_10020.aux_sym_6881 _) h_step_46824).trans h_step_49045
  have h_step_23599 : aux_sym_6129 (E.S.aux_sym_27 (t' • aux_sym_9505 E.w.W h_step_41180)) (E.S.aux_sym_27 (t' • aux_sym_9505 E.w.W V)) -
      aux_sym_6129 (t' • aux_sym_9505 E.w.W h_step_41180) (t' • aux_sym_9505 E.w.W V) ≤ (E.Z ^ k')⁻¹ := by
    have e1 : E.S.aux_sym_27 (t' • aux_sym_9505 E.w.W h_step_41180) = t' • E.S.aux_sym_7528 h_step_41180 := aux_sym_9833.Field.aux_sym_5890.eq_of_nnreal_lem_449 _ _ _
    have e2 : E.S.aux_sym_27 (t' • aux_sym_9505 E.w.W V) = t' • E.S.aux_sym_7528 V := aux_sym_9833.Field.aux_sym_5890.eq_of_nnreal_lem_449 _ _ _
    rw [e1, e2, aux_sym_10020.aux_sym_3973, aux_sym_10020.aux_sym_3973, h_step_24326, h_step_8755]
    simp only [mul_zero, sub_self]
    positivity
  have hR := h_step_45986 E h_step_20940 y (t' • aux_sym_9505 E.w.W h_step_41180) (t' • aux_sym_9505 E.w.W V) hy0 hu0 hw0 (h_step_16070.trans h_step_10123) h_step_51652 hwn h_step_23599
  rw [← aux_sym_10020.aux_sym_7451, aux_sym_4595, aux_sym_4595, ← h_step_53488, aux_sym_10020.eq_of_nnreal_lem_359, ← mul_assoc, h_step_18863] at hR
  have h_step_21485 : -(E.g.β * ρ) ≤ t * aux_sym_6129 y (aux_sym_9505 E.w.W V) := by
    have e1 : -(t * (E.sc.e * E.sc.T ^ 2)) ≤ t * aux_sym_6129 y (aux_sym_9505 E.w.W V) := by
      have := mul_le_mul_of_nonneg_left h_step_9001 aux_sym_9449
      linarith
    have e2 : t * (E.sc.e * E.sc.T ^ 2) ≤ E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ :=
      mul_le_mul h_step_19624 hε (by positivity) (by positivity)
    have aux_sym_7858 : E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ ≤ E.g.β * ρ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h_step_5796 h_step_45916.le
    linarith
  have aux_sym_10106 : 6 * (E.g.β * ρ) ≤ E.g.β * σ := by
    have := mul_le_mul_of_nonneg_left h_step_27917 h_step_45916.le
    linarith
  have h_step_32212 := (abs_sub_le_iff.1 hbF).1
  linarith

end aux_sym_10207.AuxNs3964

end

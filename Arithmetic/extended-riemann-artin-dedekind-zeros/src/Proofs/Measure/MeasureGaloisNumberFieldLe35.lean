module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.NumberField.NumberFieldIdealRingHomLe2
public import Proofs.Galois.GaloisNumberFieldNnrealEq3
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Ideal.IdealRingHomNnrealEq
public import Proofs.Metric.DistNnreal4
public import Proofs.Measure.MeasurableMeasureIntegrableDefs4
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Topology.FilterContinuousDistEqZero2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs3630
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_of_nnreal_lem_202 (E : AuxNs3964 L) {y z : E.w.W.M.F} (hy : y.aux_sym_181 = 0) (hz : z.aux_sym_181 = 0) (t : ℝ≥0) :
    aux_sym_9833.aux_sym_3781 E.S.aux_sym_195 ((2 * t) • y) ((2 * t) • z) ≤
      (2 * (t : ℝ)) ^ 2 * (aux_sym_6129 (E.S.aux_sym_27 y) (E.S.aux_sym_27 z) - aux_sym_6129 y z) + 2 * (2 * (t : ℝ)) * aux_sym_2804 y := by
  have hb := aux_sym_10207.AuxNs2966.le_of_nnreal_lem_171 E.S ((2 * t) • y) z (2 * t)
  have h_step_23599 : (E.S.aux_sym_27 ((2 * t) • y)).aux_sym_2728 = (2 * t) • E.S.aux_sym_27 y := by
    show (E.S.res.auxDef_6224 ((2 * t) • y)).aux_sym_2728 = (2 * t) • E.S.res.auxDef_6224 y
    rw [aux_sym_9833.Field.aux_sym_5890.eq_of_nnreal_lem_449, aux_sym_6440.eq_of_nnreal_lem_268, ← aux_sym_9833.Field.aux_sym_5890.aux_eq_lem_12875, aux_sym_9833.aux_eq_lem_12444 hy]
  have aux_sym_1439 : (E.S.aux_sym_27 z).aux_sym_2728 = E.S.aux_sym_27 z := by
    show (E.S.res.auxDef_6224 z).aux_sym_2728 = E.S.res.auxDef_6224 z
    rw [← aux_sym_9833.Field.aux_sym_5890.aux_eq_lem_12875, aux_sym_9833.aux_eq_lem_12444 hz]
  have hyc : aux_sym_2804 ((2 * t) • y).aux_sym_2728 = ((2 * t : ℝ≥0) : ℝ) * aux_sym_2804 y := by
    rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_9833.aux_eq_lem_12444 hy, aux_eq_lem_14871]
  rw [h_step_23599, aux_sym_1439, aux_sym_1725, hyc] at hb
  have e : aux_sym_9833.aux_sym_3781 E.S.aux_sym_195 ((2 * t) • y) ((2 * t) • z) =
      E.S.b ((2 * t) • y) (E.S.aux_sym_344 ((2 * t) • z)) - ((2 * t : ℝ≥0) : ℝ) * ((2 * t : ℝ≥0) : ℝ) * aux_sym_6129 y z := by
    unfold aux_sym_9833.aux_sym_3781
    rw [aux_sym_3973]
    try rfl
  rw [e]
  push_cast at hb ⊢
  nlinarith [hb]

theorem aux_le_lem_983 {Z P Q d : ℝ} (aux_sym_5944 : 100 ≤ Z) (hP1 : 1 ≤ P) (h_step_17208 : 0 < Q) (aux_sym_6653 : 0 ≤ d)
    (hd : d ≤ Q * P * Z * Z ^ 2) : d ^ 2 / (2 * (Q * P * (P * Z ^ 7))) ≤ Q / 100 := by
  have h_step_1054 : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have aux_sym_9449 : 0 < Q * P * (P * Z ^ 7) := mul_pos (mul_pos h_step_17208 hP0) (mul_pos hP0 (pow_pos h_step_1054 7))
  rw [div_le_iff₀ (by linarith)]
  have aux_sym_5488 : d ^ 2 ≤ (Q * P * Z * Z ^ 2) ^ 2 := pow_le_pow_left₀ aux_sym_6653 hd 2
  have hh : 0 ≤ Q ^ 2 * P ^ 2 * Z ^ 6 * (Z / 50 - 1) := mul_nonneg (by positivity) (by linarith)
  linarith [aux_sym_5488, hh]

theorem aux_le_lem_5001 {Z P Q ε ny nz Δ : ℝ} (aux_sym_5944 : 100 ≤ Z) (hP1 : 1 ≤ P) (h_step_17208 : 0 < Q)
    (hε : ε ≤ 2 / (P ^ 4 * Z ^ 24)) (hny : ny ≤ Z) (hnz : nz ≤ Z)
    (hΔ : Δ ≤ (2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * ny +
      ((2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * nz)) :
    Δ ≤ 16 * (Q ^ 2 / Z ^ 10) + 8 * (Q * P ^ 2 * Z ^ 8) := by
  have h_step_1054 : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hZ' : Z ≠ 0 := h_step_1054.ne'
  have hP' : P ≠ 0 := hP0.ne'
  have aux_sym_9449 : 0 < Q * P * (P * Z ^ 7) := mul_pos (mul_pos h_step_17208 hP0) (mul_pos hP0 (pow_pos h_step_1054 7))
  have h1 : (2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε ≤ (2 * (Q * P * (P * Z ^ 7))) ^ 2 * (2 / (P ^ 4 * Z ^ 24)) :=
    mul_le_mul_of_nonneg_left hε (by positivity)
  have h2 : 2 * (2 * (Q * P * (P * Z ^ 7))) * ny ≤ 2 * (2 * (Q * P * (P * Z ^ 7))) * Z :=
    mul_le_mul_of_nonneg_left hny (by linarith)
  have h3 : 2 * (2 * (Q * P * (P * Z ^ 7))) * nz ≤ 2 * (2 * (Q * P * (P * Z ^ 7))) * Z :=
    mul_le_mul_of_nonneg_left hnz (by linarith)
  have e1 : (2 * (Q * P * (P * Z ^ 7))) ^ 2 * (2 / (P ^ 4 * Z ^ 24)) = 8 * (Q ^ 2 / Z ^ 10) := by
    field_simp; ring
  have e2 : 2 * (2 * (Q * P * (P * Z ^ 7))) * Z = 4 * (Q * P ^ 2 * Z ^ 8) := by ring
  rw [e1] at h1
  rw [e2] at h2 h3
  linarith [h1, h2, h3, hΔ]

theorem aux_le_lem_5325 {Z P Q Δ : ℝ} (aux_sym_5944 : 100 ≤ Z) (hP1 : 1 ≤ P) (hQ : P ^ 3 * Z ^ 30 ≤ Q)
    (hΔ : Δ ≤ 16 * (Q ^ 2 / Z ^ 10) + 8 * (Q * P ^ 2 * Z ^ 8)) : Δ / (4 * (Q * P * (P * Z ^ 7))) ≤ Q / 50 := by
  have h_step_1054 : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have h_step_17208 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_step_1054 30)) hQ
  have aux_sym_9449 : 0 < Q * P * (P * Z ^ 7) := mul_pos (mul_pos h_step_17208 hP0) (mul_pos hP0 (pow_pos h_step_1054 7))
  have h_step_26009 : 1600 ≤ Z ^ 10 := by
    have := pow_le_pow_left₀ (by norm_num) aux_sym_5944 10; norm_num at this; linarith
  have h_step_55652 : 200 ≤ Z ^ 29 := by
    have := pow_le_pow_left₀ (by norm_num) aux_sym_5944 29; norm_num at this; linarith
  have h_step_9506 : 1 ≤ P ^ 3 := one_le_pow₀ hP1
  have h_step_8033 : 1 ≤ P ^ 2 * Z ^ 7 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) (one_le_pow₀ (by linarith))
  have h_step_39029 : 200 * Z ≤ Q := by
    have ha : 1 * Z ^ 30 ≤ P ^ 3 * Z ^ 30 := mul_le_mul_of_nonneg_right h_step_9506 (pow_nonneg h_step_1054.le 30)
    have hb : Z * 200 ≤ Z * Z ^ 29 := mul_le_mul_of_nonneg_left h_step_55652 h_step_1054.le
    have e : Z * Z ^ 29 = Z ^ 30 := by ring
    linarith
  rw [div_le_iff₀ (by linarith)]
  have h_step_17156 : 16 * (Q ^ 2 / Z ^ 10) ≤ Q ^ 2 / 100 := by
    have := div_le_div_of_nonneg_left (sq_nonneg Q) (by norm_num : (0 : ℝ) < 1600) h_step_26009
    linarith
  have hA : Q ^ 2 / 100 ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
    have h := mul_le_mul_of_nonneg_left h_step_8033 (sq_nonneg Q)
    have := sq_nonneg Q
    have e : Q ^ 2 * (P ^ 2 * Z ^ 7) = Q ^ 2 * P ^ 2 * Z ^ 7 := by ring
    linarith
  have hB : 8 * (Q * P ^ 2 * Z ^ 8) ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
    have h0 : 0 ≤ Q * P ^ 2 * Z ^ 7 := by positivity
    have h := mul_nonneg h0 (sub_nonneg.2 h_step_39029)
    have e : Q * P ^ 2 * Z ^ 7 * (Q - 200 * Z) = Q ^ 2 * P ^ 2 * Z ^ 7 - 200 * (Q * P ^ 2 * Z ^ 8) := by ring
    linarith
  have aux_sym_7858 : Q / 50 * (4 * (Q * P * (P * Z ^ 7))) = 4 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by ring
  rw [aux_sym_7858]
  linarith

theorem aux_le_lem_9357 {Z P Q Δ aux_sym_1793 : ℝ} (aux_sym_5944 : 100 ≤ Z) (hP1 : 1 ≤ P) (hQ : P ^ 3 * Z ^ 30 ≤ Q)
    (hΔ : Δ ≤ 16 * (Q ^ 2 / Z ^ 10) + 8 * (Q * P ^ 2 * Z ^ 8)) (hns : aux_sym_1793 ≤ 2 * Z) :
    aux_sym_1793 * √(Δ / 2) ≤ Q / 25 := by
  have h_step_1054 : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hZ' : Z ≠ 0 := h_step_1054.ne'
  have h_step_17208 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_step_1054 30)) hQ
  have h_step_33594 : 40000 ≤ Z ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) aux_sym_5944 8; norm_num at this; linarith
  have h_step_50729 : 20000 ≤ Z ^ 20 := by
    have := pow_le_pow_left₀ (by norm_num) aux_sym_5944 20; norm_num at this; linarith
  have h_step_9506 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
  have h_step_21208 : 20000 * P ^ 2 * Z ^ 10 ≤ Q := by
    have ha : P ^ 2 * Z ^ 30 ≤ P ^ 3 * Z ^ 30 := mul_le_mul_of_nonneg_right h_step_9506 (pow_nonneg h_step_1054.le 30)
    have hb : P ^ 2 * Z ^ 10 * 20000 ≤ P ^ 2 * Z ^ 10 * Z ^ 20 :=
      mul_le_mul_of_nonneg_left h_step_50729 (by positivity)
    have e : P ^ 2 * Z ^ 10 * Z ^ 20 = P ^ 2 * Z ^ 30 := by ring
    linarith
  have hsq : √(Δ / 2) ≤ Q / (50 * Z) := by
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg h_step_17208.le (by linarith), ?_⟩
    have h_step_21241 : 8 * (Q ^ 2 / Z ^ 10) ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      have hz : 40000 * Z ^ 2 ≤ Z ^ 10 := by
        have := mul_le_mul_of_nonneg_left h_step_33594 (sq_nonneg Z)
        have e : Z ^ 2 * Z ^ 8 = Z ^ 10 := by ring
        linarith
      have := div_le_div_of_nonneg_left (sq_nonneg Q) (by positivity : (0 : ℝ) < 40000 * Z ^ 2) hz
      have e : 8 * (Q ^ 2 / (40000 * Z ^ 2)) = Q ^ 2 / (5000 * Z ^ 2) := by ring
      linarith
    have h4 : 4 * (Q * P ^ 2 * Z ^ 8) ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hh : 0 ≤ Q * (Q - 20000 * P ^ 2 * Z ^ 10) := mul_nonneg h_step_17208.le (by linarith)
      have e : Q * (Q - 20000 * P ^ 2 * Z ^ 10) = Q ^ 2 - 20000 * (Q * P ^ 2 * Z ^ 10) := by ring
      have e' : 4 * (Q * P ^ 2 * Z ^ 8) * (5000 * Z ^ 2) = 20000 * (Q * P ^ 2 * Z ^ 10) := by ring
      linarith
    have aux_sym_755 : (Q / (50 * Z)) ^ 2 = 2 * (Q ^ 2 / (5000 * Z ^ 2)) := by field_simp; ring
    rw [aux_sym_755]
    linarith
  calc aux_sym_1793 * √(Δ / 2) ≤ 2 * Z * (Q / (50 * Z)) :=
        mul_le_mul hns hsq (Real.sqrt_nonneg _) (by linarith)
    _ = Q / 25 := by field_simp; ring

theorem dist_eq_zero_lem_5 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m q : ℕ) [NeZero q] (a b : aux_sym_4209 L) (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (n : E.S.X), E.AuxNs2627 m a q → E.AuxNs2627 m b q →
      AuxNs2909 X → aux_sym_10827 m a b = 0 → aux_sym_6129 (E.aux_sym_74 a q X) (E.aux_sym_74 b q X) ≤ (E.Z ^ k')⁻¹ → E.S.aux_sym_10069 n = 0 →
      dist n AuxNs423.o ≤ E.A * E.Z ^ 2 →
      E.S.b (E.ℛ.aux_sym_3555 a q X) n + E.S.b (E.ℛ.aux_sym_3555 b q X) n - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.aux_sym_3555 a q X ⊞₂ E.ℛ.aux_sym_3555 b q X) n := by
  intro k
  obtain ⟨c₀, hc₀⟩ := aux_le_lem_8427 (L := L)
  refine ⟨4 * k + 24, max c₀ (4 * k + 30), fun E hE m q _ a b X n ha hb hX h_step_8739 h_step_23599 hvol hdist => ?_⟩
  have h_step_35869 : E.AuxNs149 c₀ := hE.mono (le_max_left _ _)
  have hcR : 4 * k + 30 ≤ E.aux_sym_2847 := (le_max_right _ _).trans hE.1
  have aux_sym_5944 := E.aux_sym_5516
  have h_step_1054 : 0 < E.Z := by linarith
  have aux_sym_1266 : 1 ≤ E.Z := by linarith
  have hZT : E.Z ^ (4 * k + 30) ≤ E.sc.T :=
    (pow_le_pow_right₀ aux_sym_1266 (le_max_right c₀ (4 * k + 30))).trans hE.2.1
  have aux_sym_9572 : 1 ≤ E.sc.T := (one_le_pow₀ aux_sym_1266).trans hZT
  have aux_sym_4786 : 0 < E.sc.T := by linarith
  have h_step_49283 : E.sc.T ^ E.aux_sym_2847 ≤ E.g.β := E.aux_sym_7415.1.2.2.2.1
  have he : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
  have hβ : E.Z ^ (4 * k + 30) ≤ E.g.β := hZT.trans ((le_self_pow₀ aux_sym_9572 (by omega)).trans h_step_49283)
  have h_step_45916 : 0 < E.g.β := lt_of_lt_of_le (pow_pos h_step_1054 _) hβ
  have hmem : ∀ {a' : aux_sym_4209 L}, E.AuxNs2627 m a' q → (E.ℛ.aux_sym_3555 a' q X, E.ℛ.aux_sym_3555 a' q X) ∈ auxDef_2511 E.ℛ E.g :=
    fun hF => ⟨m, q, inferInstance, _, _, X, hF.1, hF.2.1, hF.2.2.2.1, hF.2.2.2.1, hF.2.2.2.2, hX, rfl⟩
  have h_step_50446 : (E.ℛ.aux_sym_3555 a q X).aux_sym_181 = 0 := (E.indep.size _ _ (hmem ha)).1.1
  have h_step_9658 : (E.ℛ.aux_sym_3555 b q X).aux_sym_181 = 0 := (E.indep.size _ _ (hmem hb)).1.1
  have sq_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y := fun hx hy h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at this
  have h_step_14260 : ∀ {a' : aux_sym_4209 L}, E.AuxNs2627 m a' q → aux_sym_2804 (E.ℛ.aux_sym_3555 a' q X) ≤ E.Z := fun hF =>
    sq_le (aux_sym_6881 _) h_step_1054.le (hc₀ E h_step_35869 m q _ X hF hX)
  have aux_sym_7163 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a := ⟨ha.1, ha.2.1, E.g, E.aux_sym_7415, E.fld_2971, ha.2.2.2.1⟩
  have aux_sym_8993 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m b := ⟨hb.1, hb.2.1, E.g, E.aux_sym_7415, E.fld_2971, hb.2.2.2.1⟩
  have hip := AuxNs205.aux_le_lem_1925 E.ℛ (by omega) (by omega) aux_sym_7163 aux_sym_8993 ha.2.2.2.2 hX
  rw [h_step_8739, sub_zero] at hip
  have h_step_14050 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (4 * k + 24))⁻¹ := by
    have hT' : E.sc.T ≠ 0 := aux_sym_4786.ne'
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (pow_nonneg aux_sym_4786.le 2)
      _ ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos aux_sym_4786 3) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
            (pow_nonneg aux_sym_4786.le 2)
      _ = E.sc.T⁻¹ := by field_simp; try ring
      _ ≤ (E.Z ^ (4 * k + 30))⁻¹ := inv_anti₀ (pow_pos h_step_1054 _) hZT
      _ ≤ (E.Z ^ (4 * k + 24))⁻¹ := inv_anti₀ (pow_pos h_step_1054 _) (pow_le_pow_right₀ aux_sym_1266 (by omega))
  have h_step_1022 : (E.Z ^ (4 * k + 24))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_1266)
  have h_step_15806 : |aux_sym_6129 (E.ℛ.aux_sym_3555 a q X) (E.ℛ.aux_sym_3555 b q X)| ≤ (E.Z ^ (4 * k + 24))⁻¹ := hip.trans h_step_14050
  have hny := h_step_14260 ha
  have hnz := h_step_14260 hb
  have hns : aux_sym_2804 (E.ℛ.aux_sym_3555 a q X ⊞₂ E.ℛ.aux_sym_3555 b q X) ≤ 2 * E.Z := by
    have h1 := aux_eq_lem_15214 (E.ℛ.aux_sym_3555 a q X) (E.ℛ.aux_sym_3555 b q X)
    have h0 := aux_sym_6881 (E.ℛ.aux_sym_3555 a q X ⊞₂ E.ℛ.aux_sym_3555 b q X)
    have h2 := pow_le_pow_left₀ (aux_sym_6881 _) hny 2
    have h3 := pow_le_pow_left₀ (aux_sym_6881 _) hnz 2
    have h4 := (le_abs_self _).trans (h_step_15806.trans h_step_1022)
    exact sq_le h0 (by linarith) (by nlinarith)
  obtain ⟨P, hP⟩ : ∃ P, P = E.Z ^ k := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ aux_sym_1266
  have hP0 : 0 < P := by linarith
  obtain ⟨Q, h_step_49587⟩ : ∃ Q, Q = E.g.β * P⁻¹ := ⟨_, rfl⟩
  have h_step_19187 : E.g.β = Q * P := by rw [h_step_49587, mul_assoc, inv_mul_cancel₀ hP0.ne', mul_one]
  have h_step_48140 : P ^ 3 * E.Z ^ 30 ≤ Q := by
    have h_step_13922 : E.Z ^ (4 * k + 30) = P ^ 3 * E.Z ^ 30 * P := by
      rw [pow_add, mul_comm 4 k, pow_mul, ← hP]; ring
    rw [h_step_13922, h_step_19187] at hβ
    exact le_of_mul_le_mul_right hβ hP0
  have h_step_33036 : E.g.β * E.Z ^ (k + 7) = Q * P * (P * E.Z ^ 7) := by rw [h_step_19187, pow_add, ← hP]
  have h_step_26119 : E.Z ^ (4 * k + 24) = P ^ 4 * E.Z ^ 24 := by rw [pow_add, mul_comm 4 k, pow_mul, ← hP]
  set t : ℝ≥0 := (E.g.β * E.Z ^ (k + 7)).toNNReal with ht
  have h_step_41314 : (t : ℝ) = Q * P * (P * E.Z ^ 7) := by
    rw [ht, Real.coe_toNNReal _ (mul_nonneg h_step_45916.le (pow_nonneg h_step_1054.le _)), h_step_33036]
  have aux_sym_9449 : 0 < t := by
    rw [← NNReal.coe_pos, h_step_41314]
    exact mul_pos (mul_pos (lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_step_1054 30)) h_step_48140) hP0)
      (mul_pos hP0 (pow_pos h_step_1054 7))
  have h_step_6366 := aux_sym_10207.AuxNs2966.aux_decl_645 E.S.aux_sym_195 h_step_50446 h_step_9658 n hvol aux_sym_9449
  have hD1 := le_of_nnreal_lem_202 E h_step_50446 h_step_9658 t
  have aux_sym_8433 := le_of_nnreal_lem_202 E h_step_9658 h_step_50446 t
  rw [aux_sym_876 (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 b q X)), aux_sym_876 (E.ℛ.aux_sym_3555 b q X)] at aux_sym_8433
  try push_cast at h_step_6366
  rw [h_step_41314] at h_step_6366 hD1 aux_sym_8433
  have h_step_32711 : aux_sym_6129 (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 a q X)) (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 b q X)) ≤ (E.Z ^ (4 * k + 24))⁻¹ := h_step_23599
  have hε : aux_sym_6129 (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 a q X)) (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 b q X)) - aux_sym_6129 (E.ℛ.aux_sym_3555 a q X) (E.ℛ.aux_sym_3555 b q X) ≤
      2 / (P ^ 4 * E.Z ^ 24) := by
    rw [← h_step_26119, div_eq_mul_inv]
    linarith [neg_abs_le (aux_sym_6129 (E.ℛ.aux_sym_3555 a q X) (E.ℛ.aux_sym_3555 b q X))]
  have hd : dist n AuxNs423.o ≤ Q * P * E.Z * E.Z ^ 2 := by
    have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg h_step_45916.le h_step_1054.le)
    rw [hA, h_step_19187] at hdist
    exact hdist
  have h_step_31309 : ((2 * t) • E.ℛ.aux_sym_3555 a q X).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, h_step_50446, mul_zero]
  have h_step_15902 : ((2 * t) • E.ℛ.aux_sym_3555 b q X).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_sym_1080, h_step_9658, mul_zero]
  have h_step_36501 := add_nonneg (aux_sym_9833.aux_le_lem_10636 E.S.aux_sym_195 h_step_31309 h_step_15902) (aux_sym_9833.aux_le_lem_10636 E.S.aux_sym_195 h_step_15902 h_step_31309)
  have h_step_17208 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_step_1054 30)) h_step_48140
  have h_step_43856 := aux_le_lem_5001 aux_sym_5944 hP1 h_step_17208 hε hny hnz (add_le_add hD1 aux_sym_8433)
  have aux_sym_5336 := aux_le_lem_983 aux_sym_5944 hP1 h_step_17208 dist_nonneg hd
  have aux_sym_5555 := aux_le_lem_5325 aux_sym_5944 hP1 h_step_48140 h_step_43856
  have aux_sym_3657 := aux_le_lem_9357 aux_sym_5944 hP1 h_step_48140 h_step_43856 hns
  rw [← hP, ← h_step_49587]
  have h_step_53389 : E.S.b (E.ℛ.aux_sym_3555 a q X) n + E.S.b (E.ℛ.aux_sym_3555 b q X) n -
      dist n AuxNs423.o ^ 2 / (2 * (Q * P * (P * E.Z ^ 7))) -
      (aux_sym_9833.aux_sym_3781 E.S.aux_sym_195 ((2 * t) • E.ℛ.aux_sym_3555 a q X) ((2 * t) • E.ℛ.aux_sym_3555 b q X) +
        aux_sym_9833.aux_sym_3781 E.S.aux_sym_195 ((2 * t) • E.ℛ.aux_sym_3555 b q X) ((2 * t) • E.ℛ.aux_sym_3555 a q X)) / (4 * (Q * P * (P * E.Z ^ 7))) -
      aux_sym_2804 (E.ℛ.aux_sym_3555 a q X ⊞₂ E.ℛ.aux_sym_3555 b q X) *
        √((aux_sym_9833.aux_sym_3781 E.S.aux_sym_195 ((2 * t) • E.ℛ.aux_sym_3555 a q X) ((2 * t) • E.ℛ.aux_sym_3555 b q X) +
          aux_sym_9833.aux_sym_3781 E.S.aux_sym_195 ((2 * t) • E.ℛ.aux_sym_3555 b q X) ((2 * t) • E.ℛ.aux_sym_3555 a q X)) / 2) ≤
      E.S.b (E.ℛ.aux_sym_3555 a q X ⊞₂ E.ℛ.aux_sym_3555 b q X) n := h_step_6366
  linarith [aux_sym_5336, aux_sym_5555, aux_sym_3657, h_step_53389]

end aux_sym_10207.AuxNs3964.AuxNs3630

end

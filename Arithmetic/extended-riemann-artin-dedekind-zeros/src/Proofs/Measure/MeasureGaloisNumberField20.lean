module
public import Proofs.Measure.MeasureGaloisNumberField120
public import Proofs.Measure.MeasureGaloisNumberFieldLe236
public import Proofs.Measure.MeasureGaloisNumberFieldLe83
public import Proofs.Measure.MeasureGaloisNumberFieldLe260
public import Proofs.Measure.MeasureGaloisNumberFieldLe176
public import Proofs.Measure.MeasureIntegralGalois13
public import Proofs.Galois.GaloisNumberFieldDistEqZero2
public import Proofs.Metric.PrimeDistNnreal
public import Proofs.Metric.PrimeDistNnrealLe3


@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_10207.AuxNs316
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs5379

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : FinsetStruct w.toExt} {p : aux_sym_360 L}
  {S : AuxNs2966 w.toAuxStruct6 cp p}

def aux_sym_8367 (Q : AuxNs4385 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S) : ℝ :=
  Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo)

def expDef_53 (Q : AuxNs4385 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S) : ℝ :=
  (1 - Real.exp (-g.η)) * (((p.1.P : ℕ) : ℝ) ^ Q.b * g.β)

def auxDef_11823 (Q : AuxNs4385 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S) : ℝ :=
  (aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)

def auxDef_1499 (Q : AuxNs4385 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S) : ℝ :=
  ((p.1.P : ℕ) : ℝ) ^ Q.b * (Q.D.o + Q.D.lo * Q.aux_sym_10320 + g.β * (aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ))

def auxDef_14157 (Q : AuxNs4385 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S) : ℝ :=
  auxDef_1499 Q + aux_sym_8367 Q * aux_sym_2804 (S.aux_sym_7528 Q.D.aux_sym_7877.X) * Q.D.aux_sym_2174

def auxDef_10542 (Q : AuxNs4385 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S) : ℝ :=
  Q.E.aux_sym_2174 + √(2 * Q.E.aux_sym_7097 Q.aux_sym_10320 / Q.E.cur.k) / Q.E.aux_sym_7877.aux_sym_998

theorem aux_lem_32589 (P : Nat.Primes) (j : ℕ) :
    (primeDef_6 P).up j ((0 : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) = ((0 : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h := aux_sym_9833.Field.AuxNs6869.aux_eq_lem_2871 (K := aux_sym_7243 P) (p := (P : ℕ)) j (0 : aux_sym_7243 P)
  rw [zero_pow (pow_ne_zero _ P.2.ne_zero)] at h
  exact h

theorem aux_eq_lem_219 (P : Nat.Primes) (j : ℕ) : (primeDef_6 P).up j OnePoint.infty = OnePoint.infty := rfl

theorem aux_eq_lem_10041 (Q : AuxNs4385 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S) (s : OnePoint (aux_sym_7243 p.1.P)) :
    Q.auxDef_1458.aux_sym_347 s = Q.D.auxDef_261.aux_sym_347 ((primeDef_6 p.1.P).up Q.b s) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  exact aux_sym_9833.Field.AuxNs6869.aux_eq_lem_13029 (K := aux_sym_7243 p.1.P) (p := (p.1.P : ℕ)) Q.b Q.D.auxDef_261 s

theorem aux_eq_lem_3055 (Q : AuxNs4385 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S) (s : OnePoint (aux_sym_7243 p.1.P)) :
    Q.auxDef_2964.aux_sym_347 s = Q.E.auxDef_261.aux_sym_347 ((primeDef_6 p.1.P).up Q.b' s) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  exact aux_sym_9833.Field.AuxNs6869.aux_eq_lem_13029 (K := aux_sym_7243 p.1.P) (p := (p.1.P : ℕ)) Q.b' Q.E.auxDef_261 s

theorem aux_le_lem_4933 (D : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S) : 1 ≤ g.β :=
  (one_le_pow₀ (by linarith [sc.aux_sym_5686] : (1 : ℝ) ≤ sc.T)).trans D.aux_sym_7415.1.2.2.2.1

theorem aux_le_lem_4647 {T : ℝ} (hT : 1 ≤ T) {k : ℤ} (hk : 1 ≤ k) : T ^ (-k) ≤ T⁻¹ := by
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ hT (by omega)

theorem aux_le_lem_9533 {T : ℝ} (hT : 1 ≤ T) : T ^ 2 * T ^ (-8 : ℤ) ≤ T⁻¹ := by
  have aux_sym_4786 : T ≠ 0 := (by linarith : (0 : ℝ) < T).ne'
  have h : T ^ 2 * T ^ (-8 : ℤ) = T ^ (-6 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ aux_sym_4786]
    norm_num
  rw [h]
  exact aux_le_lem_4647 hT (by norm_num)

theorem aux_le_lem_6174 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem aux_le_lem_3948 (Q : AuxNs4385 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S)
    (hb : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo)) :
    expDef_53 Q * aux_sym_6129 Q.auxDef_1458 Q.auxDef_2964 ≤ expDef_53 Q * aux_sym_6129 (S.aux_sym_27 (Q.xs Q.D.c₀)) (S.aux_sym_27 Q.u') +
      (aux_sym_8367 Q * Q.aux_sym_10320 + ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.o) +
      auxDef_10542 Q * (aux_sym_8367 Q * aux_sym_2804 (S.aux_sym_7528 Q.D.aux_sym_7877.X) + expDef_53 Q * aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀))) +
      aux_sym_2804 Q.auxDef_2964 * √(expDef_53 Q ^ 2 * auxDef_11823 Q + 2 * expDef_53 Q * auxDef_14157 Q) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_10953 : 1 ≤ g.β := aux_le_lem_4933 Q.D
  have h_step_25833 : 0 < g.η := g.fld_2681
  have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hPb : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b := one_le_pow₀ hP1
  have h_step_25160 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := one_le_pow₀ hP1
  have hlo : g.β ≤ Q.D.lo := Q.D.aux_sym_4805
  have h_step_54627 : 0 < Q.D.lo := by linarith
  have h_step_44833 : (0 : ℝ) ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
  have h_step_43265 : 0 ≤ Q.D.o := by
    unfold aux_sym_2505.o
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (zpow_nonneg (by linarith) _)
  obtain ⟨θ, h_step_5732⟩ : ∃ t : ℝ≥0, (t : ℝ) = Real.exp (-g.η) := ⟨⟨_, (Real.exp_pos _).le⟩, rfl⟩
  obtain ⟨h_step_13624, h_step_32564⟩ : ∃ t : ℝ≥0, (t : ℝ) = Q.D.lo := ⟨⟨_, h_step_54627.le⟩, rfl⟩
  obtain ⟨aux_sym_8874, aux_sym_9715⟩ : ∃ t : ℝ≥0, (t : ℝ) = g.β := ⟨⟨_, by linarith⟩, rfl⟩
  obtain ⟨aux_sym_4373, h_step_43576⟩ : ∃ t : ℝ≥0, t = (((p.1.P : ℕ) ^ Q.b : ℕ) : ℝ≥0) := ⟨_, rfl⟩
  obtain ⟨h_step_1709, h_step_29634⟩ : ∃ t : ℝ≥0, t = (((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) := ⟨_, rfl⟩
  have h_step_18902 : (aux_sym_4373 : ℝ) = ((p.1.P : ℕ) : ℝ) ^ Q.b := by rw [h_step_43576]; norm_cast
  have h_step_38729 : (h_step_1709 : ℝ) = ((p.1.P : ℕ) : ℝ) ^ Q.b' := by rw [h_step_29634]; norm_cast
  have h_step_54337 : 0 < θ := by rw [← NNReal.coe_pos, h_step_5732]; exact Real.exp_pos _
  have h_step_37396 : θ < 1 := by
    rw [← NNReal.coe_lt_coe, h_step_5732, NNReal.coe_one]; have h := Real.exp_lt_exp.mpr (show -g.η < 0 by linarith); rwa [Real.exp_zero] at h
  have h_step_33380 : (θ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr h_step_54337).ne'
  have h_step_51406 : 0 < aux_sym_4373 := by rw [← NNReal.coe_pos, h_step_18902]; linarith
  have h_step_7833 : 0 < h_step_1709 := by rw [← NNReal.coe_pos, h_step_38729]; linarith
  have h_step_36429 : 0 < aux_sym_8874 := by rw [← NNReal.coe_pos, aux_sym_9715]; linarith
  obtain ⟨s, hs⟩ : ∃ t : ℝ≥0, t = θ * (aux_sym_4373 * h_step_13624) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ t : ℝ≥0, t = (1 - θ) * (aux_sym_4373 * aux_sym_8874) := ⟨_, rfl⟩
  have aux_sym_9897 : (s : ℝ) = aux_sym_8367 Q := by
    unfold aux_sym_8367; rw [hs, NNReal.coe_mul, NNReal.coe_mul, h_step_5732, h_step_18902, h_step_32564]
  have h_step_9407 : (ε : ℝ) = expDef_53 Q := by
    unfold expDef_53
    rw [hε, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_sub h_step_37396.le, NNReal.coe_one, h_step_5732, h_step_18902, aux_sym_9715]
  have hε0 : 0 < ε := by rw [hε]; exact mul_pos (tsub_pos_of_lt h_step_37396) (mul_pos h_step_51406 h_step_36429)
  have h_step_37209 : Q.D.aux_sym_283 Q.D.c₀ = ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) := by
    unfold aux_sym_2505.aux_sym_283; rw [Q.D.fld_1501, _root_.smul_zero, map_zero]
  have hh : Real.log (1 + NumberField.house ((Q.D.ul Q.D.c₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [Q.D.fld_1501, h0, add_zero, Real.log_one]; positivity
  obtain ⟨V₀, h_step_47763, hpr, hx⟩ := Q.fld_833 Q.D.c₀
  have h_step_11840 : aux_sym_6440.aux_sym_9799 (S.aux_sym_7528 Q.D.aux_sym_7877.X) (S.aux_sym_27 Q.aux_sym_10766) := aux_sym_10207.AuxNs2966.aux_lem_13213 S Q.fld_1687 Q.fld_1181 Q.fld_522
  have hkx := aux_sym_10207.AuxNs2966.aux_eq_lem_16120 S Q.fld_1687 Q.fld_1181 Q.fld_522 Q.fld_938
  have hku := aux_sym_10207.AuxNs2966.aux_eq_lem_16120 S Q.fld_1687 Q.fld_1181 Q.fld_522 Q.fld_1708
  have h1 : (s : ℝ) * (Q.D.sumDef_92 + Q.aux_sym_10320) / θ - auxDef_1499 Q ≤
      AuxNs4528.aux_sym_281 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) (θ⁻¹ • (s • S.aux_sym_7528 Q.D.aux_sym_7877.X)) Q.auxDef_1458 := by
    have he : θ⁻¹ • (s • S.aux_sym_7528 Q.D.aux_sym_7877.X) = aux_sym_4373 • (h_step_13624 • S.aux_sym_7528 Q.D.aux_sym_7877.X) := by
      rw [smul_smul, smul_smul, hs, ← mul_assoc, inv_mul_cancel₀ h_step_54337.ne', one_mul]
    rw [he, h_step_43576, (Q.aux_lem_31313 _ _).1, aux_lem_32589]
    have hc : (h_step_13624 : ℝ) * Q.D.sumDef_92 - Q.D.o ≤
        AuxNs4528.aux_sym_281 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) (h_step_13624 • S.aux_sym_7528 Q.D.aux_sym_7877.X) Q.D.auxDef_261 :=
      Q.D.aux_lem_6402 h_step_13624 (by rw [h_step_32564])
    have h_step_41910 : (s : ℝ) * (Q.D.sumDef_92 + Q.aux_sym_10320) / θ = ((p.1.P : ℕ) : ℝ) ^ Q.b * (Q.D.lo * (Q.D.sumDef_92 + Q.aux_sym_10320)) := by
      rw [div_eq_iff h_step_33380, hs, NNReal.coe_mul, NNReal.coe_mul, h_step_18902, h_step_32564]; ring
    rw [h_step_41910]
    rw [h_step_32564] at hc
    have h5 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b)
    have aux_sym_10106 : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * (g.β * (aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) :=
      mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by linarith) (by linarith [aux_sym_6881 (S.aux_sym_27 (Q.xs Q.D.c₀))])) h_step_44833)
    unfold auxDef_1499
    linarith
  have aux_sym_5187 : ε / (1 - θ) = aux_sym_4373 * aux_sym_8874 := by
    rw [hε]; exact mul_div_cancel_left₀ _ (tsub_pos_of_lt h_step_37396).ne'
  have h2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) ^ 2 - auxDef_1499 Q ≤
      AuxNs4528.aux_sym_281 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) ((ε / (1 - θ)) • S.aux_sym_27 (Q.xs Q.D.c₀)) Q.auxDef_1458 := by
    rw [aux_sym_5187, NNReal.coe_mul, h_step_18902, aux_sym_9715, mul_smul, h_step_43576, (Q.aux_lem_31313 _ _).1, aux_lem_32589]
    have hc := Q.D.le_of_number_field_log_lem_3 (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh Q.D.c₀ rfl V₀ h_step_47763 hpr (Q.xs Q.D.c₀) hx aux_sym_8874
      (by rw [aux_sym_9715]; exact Q.D.aux_sym_7877.fld_529)
    rw [h_step_37209, aux_sym_9715] at hc
    have h5 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b)
    have aux_sym_10106 : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * (Q.D.o + Q.D.lo * Q.aux_sym_10320) :=
      mul_nonneg (by linarith) (add_nonneg h_step_43265 (mul_nonneg h_step_54627.le Q.fld_2892))
    unfold auxDef_1499
    linarith
  have h3 : aux_sym_6129 (s • S.aux_sym_7528 Q.D.aux_sym_7877.X) (S.aux_sym_27 (Q.xs Q.D.c₀)) ≤ (s : ℝ) * (Q.D.sumDef_92 + Q.aux_sym_10320) := by
    rw [aux_sym_1725, aux_sym_876, hkx.2.1]
    exact mul_le_mul_of_nonneg_left Q.fld_1303 s.2
  have h4 : dist (Q.auxDef_1458.aux_sym_347 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P))) (S.aux_sym_27 (Q.xs Q.D.c₀)) ≤ Q.D.aux_sym_2174 := by
    rw [aux_eq_lem_10041, aux_lem_32589, ← h_step_37209]
    exact Q.D.dist_le_of_number_field_log_lem (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh Q.D.c₀ rfl V₀ h_step_47763 hpr _ hx
  have h_step_9445 := aux_sym_9833.Field.AuxNs6869.aux_sym_5421 (p.1.P : ℕ) ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) θ ε h_step_54337 h_step_37396 hε0
    h1 h2 h3 h4
  have h_step_9308 : (ε : ℝ) * aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) ^ 2 - auxDef_14157 Q ≤
      AuxNs4528.aux_sym_281 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) (s • S.aux_sym_7528 Q.D.aux_sym_7877.X ⊞₂ ε • S.aux_sym_27 (Q.xs Q.D.c₀)) Q.auxDef_1458 -
        AuxNs4528.aux_sym_281 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) (s • S.aux_sym_7528 Q.D.aux_sym_7877.X) Q.auxDef_1458 := by
    have hle : (ε : ℝ) * aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) ^ 2 - auxDef_14157 Q ≤
        (ε : ℝ) * aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) ^ 2 - auxDef_1499 Q - aux_sym_2804 (s • S.aux_sym_7528 Q.D.aux_sym_7877.X) * Q.D.aux_sym_2174 := by
      rw [aux_eq_lem_14871]
      unfold auxDef_14157
      rw [← aux_sym_9897]
      linarith
    exact hle.trans h_step_9445
  have hζ : aux_sym_2804 Q.auxDef_1458 ^ 2 ≤ aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) ^ 2 + auxDef_11823 Q := by
    rw [(Q.aux_eq_lem_13319 (S.aux_sym_27 Q.u')).1]
    unfold auxDef_11823
    exact Q.D.le_of_number_field_log_lem_2 (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh V₀ h_step_47763 hpr _ hx
  obtain ⟨t, ht⟩ : ∃ u : ℝ≥0, u = s / h_step_1709 := ⟨_, rfl⟩
  have hst : s = h_step_1709 * t := by rw [ht, mul_div_assoc', eq_div_iff h_step_7833.ne', mul_comm]
  have htc : ((p.1.P : ℕ) : ℝ) ^ Q.b' * (t : ℝ) = (s : ℝ) := by rw [hst, NNReal.coe_mul, h_step_38729]
  have aux_sym_4750 : (s : ℝ) = Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo) := aux_sym_9897
  have h_step_37900 : Q.E.hi ≤ t := by
    have h := hb
    rw [← aux_sym_4750, ← htc] at h
    exact le_of_mul_le_mul_left h (by linarith)
  have aux_sym_799 : (1 : ℝ) ≤ t := le_trans (h_step_10953.trans (Q.E.aux_sym_4805.trans Q.E.lo_le)) h_step_37900
  have aux_sym_1270 : (t : ℝ) ≤ s := by
    rw [← htc]; exact le_mul_of_one_le_left t.2 h_step_25160
  have h_step_48637 : (s : ℝ) ≤ g.β * Q.aux_sym_924 := by
    rw [aux_sym_4750]
    have h_step_30164 : Real.exp (-g.η) ≤ 1 := by
      have h := Real.exp_le_exp.mpr (show -g.η ≤ 0 by linarith); rwa [Real.exp_zero] at h
    have ha : ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.hi :=
      mul_le_mul_of_nonneg_left Q.D.lo_le (by linarith)
    have hc : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo := mul_nonneg (by linarith) h_step_54627.le
    have hd := mul_le_of_le_one_left hc h_step_30164
    linarith [Q.fld_2477.1]
  have hZT : Q.aux_sym_924 ≤ sc.T ^ 2 := by
    have h := Q.fld_2578
    have h' : sc.T ^ ((1 : ℝ) / 10) ≤ sc.T ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_two] at h'
    linarith
  have htT : (t : ℝ) ≤ g.β * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left hZT (by linarith : (0 : ℝ) ≤ g.β)
    linarith
  have hcz : (t : ℝ) * Q.E.aux_sym_1612 - Q.E.o ≤
      AuxNs4528.aux_sym_281 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) (t • S.aux_sym_7528 Q.D.aux_sym_7877.X) Q.E.auxDef_261 - Q.E.auxDef_261.aux_sym_92 := by
    have h := Q.E.le_of_nnreal_lem_99 t (by exact_mod_cast aux_sym_799) h_step_37900 htT
    rw [Q.X_eq] at h
    exact h
  have h_step_42946 : ((p.1.P : ℕ) : ℝ) ^ Q.b' * ((t : ℝ) * Q.E.aux_sym_1612 - Q.E.o) ≤
      AuxNs4528.aux_sym_281 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) (s • S.aux_sym_7528 Q.D.aux_sym_7877.X) Q.auxDef_2964 - Q.auxDef_2964.aux_sym_92 := by
    rw [hst, mul_smul, h_step_29634, (Q.aux_lem_31313 _ _).2, aux_lem_32589, Q.aux_eq_lem_834.2]
    have := mul_le_mul_of_nonneg_left hcz (by linarith : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b')
    linarith
  obtain ⟨V₁, hV₁, h_step_37665, hx₁⟩ := Q.fld_2148 Q.v₁
  have h_step_18473 := h_step_37665
  rw [← Q.aux_sym_7830] at h_step_18473
  have h_step_23817 : dist (Q.auxDef_2964.aux_sym_347 OnePoint.infty) (S.aux_sym_27 Q.u') ≤ auxDef_10542 Q := by
    rw [aux_eq_lem_3055, aux_eq_lem_219]
    exact Q.E.dist_le_lem_318 (fun q hq => Q.E.aux_le_lem_4526 Q.v₁ V₁ hV₁ h_step_18473 (Q.us Q.v₁) hx₁ Q.aux_sym_10320
      Q.fld_2892 Q.fld_71 q hq) Q.u' Q.fld_2762
  have hβ' : -((s : ℝ) * (Q.E.aux_sym_1612 + Q.aux_sym_10320)) ≤ aux_sym_6129 (S.aux_sym_27 Q.u') (s • S.aux_sym_27 Q.aux_sym_10766) := by
    have hsum := (h_step_11840.aux_sym_6701 (S.aux_sym_27 Q.u')).1 hku.1
    have hip : aux_sym_6129 (S.aux_sym_27 Q.u') (S.aux_sym_7528 Q.D.aux_sym_7877.X) ≤ Q.E.aux_sym_1612 + Q.aux_sym_10320 := by rw [hku.2.1]; exact Q.fld_2142
    have h7 : aux_sym_6129 (S.aux_sym_27 Q.u') (S.aux_sym_27 Q.aux_sym_10766) = -aux_sym_6129 (S.aux_sym_27 Q.u') (S.aux_sym_7528 Q.D.aux_sym_7877.X) :=
      eq_neg_of_add_eq_zero_right hsum
    rw [eq_of_nnreal_lem_359, h7, mul_neg, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hip s.2
  have h_step_12413 := aux_sym_9833.Field.AuxNs6869.swap (p.1.P : ℕ) ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) OnePoint.infty ε
    (h_step_11840.smul s) (aux_sym_6440.aux_sym_9799.of_nnreal_lem_149 h_step_11840 hkx.1 s) h_step_9308 hζ Q.aux_lem_3166.2 h_step_42946 h_step_23817 hβ'
  have key : (ε : ℝ) * aux_sym_6129 Q.auxDef_1458 Q.auxDef_2964 ≤ (ε : ℝ) * aux_sym_6129 (S.aux_sym_27 Q.u') (S.aux_sym_27 (Q.xs Q.D.c₀)) +
      (s : ℝ) * (Q.E.aux_sym_1612 + Q.aux_sym_10320) - ((p.1.P : ℕ) : ℝ) ^ Q.b' * ((t : ℝ) * Q.E.aux_sym_1612 - Q.E.o) +
      auxDef_10542 Q * (aux_sym_2804 (s • S.aux_sym_7528 Q.D.aux_sym_7877.X) + (ε : ℝ) * aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀))) +
      aux_sym_2804 Q.auxDef_2964 * √((ε : ℝ) ^ 2 * auxDef_11823 Q + 2 * (ε : ℝ) * auxDef_14157 Q) := h_step_12413
  rw [aux_eq_lem_14871, aux_sym_876 (S.aux_sym_27 Q.u')] at key
  rw [← h_step_9407, ← aux_sym_9897]
  have h_step_50965 : (s : ℝ) * Q.E.aux_sym_1612 = ((p.1.P : ℕ) : ℝ) ^ Q.b' * ((t : ℝ) * Q.E.aux_sym_1612) := by rw [← htc]; ring
  linarith

end AuxNs5379

end aux_sym_10207.AuxNs316

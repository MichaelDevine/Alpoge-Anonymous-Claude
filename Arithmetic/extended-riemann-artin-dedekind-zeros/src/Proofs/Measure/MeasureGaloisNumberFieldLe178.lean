module

public import Proofs.Measure.MeasureGaloisNumberField120
public import Proofs.Measure.MeasureGaloisNumberFieldLe236
public import Proofs.Measure.MeasureGaloisNumberFieldLe83
public import Proofs.Measure.MeasureGaloisNumberFieldLe176
public import Proofs.Measure.MeasureIntegralGalois13
public import Proofs.Galois.GaloisNumberFieldDistEqZero2
public import Proofs.Metric.PrimeDistNnreal
public import Proofs.Metric.PrimeDistNnrealLe3
public import Proofs.Prime.PrimeNnreal2
public import Proofs.General.LogLe72
public import Proofs.General.ExpLe7
public import Proofs.Measure.MeasureIntegrableIntegralIff5

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_10207.AuxNs316
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs128

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : FinsetStruct w.toExt} {p : aux_sym_360 L}
  {S : AuxNs2966 w.toAuxStruct6 cp p}

theorem aux_le_lem_10585 {x a : ℝ} (hx : 0 ≤ x) (ha : 1 ≤ a) (h : x ^ 2 ≤ a) : x ≤ a := by
  nlinarith

theorem aux_le_lem_9990 {n x aux_sym_924 T : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) (h_step_2853 : 1 ≤ aux_sym_924) (hT : 100 ≤ T) (h_step_48475 : x ^ 2 ≤ aux_sym_924)
    (h : n ^ 2 ≤ x ^ 2 + (x + 1) * T ^ (-8 : ℤ)) : n ≤ 2 * aux_sym_924 := by
  have h_step_44833 : T ^ (-8 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
  have h_step_11315 : 0 ≤ T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
  have hx' := aux_le_lem_10585 hx h_step_2853 h_step_48475
  have h2 : n ^ 2 ≤ (2 * aux_sym_924) ^ 2 := by nlinarith
  nlinarith

end MeasureGaloisNs128

open MeasureGaloisNs128 in
theorem exp_le_lem_136 : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (h_step_41925 h_step_39495 : Type) [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] (N : ℕ) [NeZero N]
    (aux_sym_4014 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : FinsetStruct w.toExt)
    (p : aux_sym_360 L) (S : AuxNs2966 w.toAuxStruct6 cp p) (Q : AuxNs4385 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S),
    ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo) →
    aux_sym_6129 Q.auxDef_1458 Q.auxDef_2964 ≤ aux_sym_6129 (S.aux_sym_27 (Q.xs Q.D.c₀)) (S.aux_sym_27 Q.u') + K * Q.aux_sym_924 ^ K * (Q.aux_sym_10320 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  refine ⟨100, by norm_num, ?_⟩
  intro w sc g c σ₀ aux_sym_7635 aux_sym_4725 h_step_41925 h_step_39495 aux_sym_5959 aux_sym_6145 aux_sym_8537 aux_sym_9517 N aux_sym_8646 aux_sym_4014 aux_sym_8364 C aux_sym_3762 aux_sym_9909 cp p S Q ha
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have hθ₀ := Q.fld_2892
  have h_step_2853 := Q.fld_1782
  have h_step_54353 : 0 ≤ Q.aux_sym_10320 + sc.T⁻¹ := by have := inv_nonneg.2 (show (0 : ℝ) ≤ sc.T by linarith); linarith
  suffices h_step_7688 : aux_sym_6129 Q.auxDef_1458 Q.auxDef_2964 ≤
      aux_sym_6129 (S.aux_sym_27 (Q.xs Q.D.c₀)) (S.aux_sym_27 Q.u') + 100 * Q.aux_sym_924 ^ 6 * (Q.aux_sym_10320 + sc.T⁻¹) ^ ((1 : ℝ) / 8) by
    have aux_sym_10106 : Q.aux_sym_924 ^ 6 ≤ Q.aux_sym_924 ^ (100 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h_step_2853 (by norm_num)
    have hXe : 0 ≤ (Q.aux_sym_10320 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := Real.rpow_nonneg h_step_54353 _
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left aux_sym_10106 (by norm_num : (0 : ℝ) ≤ 100)) hXe
    linarith
  obtain ⟨V₀, h_step_47763, hpr, aux_sym_6778⟩ := Q.fld_833 Q.D.c₀
  have hlh : Real.log (1 + NumberField.house ((Q.D.ul Q.D.c₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
    aux_sym_9833.Field.AuxNs305.AuxNs6869.LogNs15.log_le_lem_601 hT (NumberField.house_nonneg _) (Q.D.aux_sym_7599 _)
  have h_step_25156 := aux_sym_2505.le_of_number_field_log_lem_2 (D := Q.D) (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hlh V₀ h_step_47763 hpr _ aux_sym_6778
  have h_step_23960 := aux_sym_2505.aux_le_lem_236 (D := Q.E) Q.u' Q.fld_2762
  have hnx := Q.aux_sym_9458.1
  have hny := Q.aux_sym_9458.2.2
  have h_step_4151 : aux_sym_2804 Q.D.auxDef_261 ≤ 2 * Q.aux_sym_924 := aux_le_lem_9990 (aux_sym_6881 _) (aux_sym_6881 _) h_step_2853 hT hnx h_step_25156
  have h_step_45079 : aux_sym_2804 Q.E.auxDef_261 ≤ 2 * Q.aux_sym_924 := aux_le_lem_9990 (aux_sym_6881 _) (aux_sym_6881 _) h_step_2853 hT hny h_step_23960
  have h_step_40304 : aux_sym_2804 Q.auxDef_1458 = aux_sym_2804 Q.D.auxDef_261 := (Q.aux_eq_lem_13319 (S.aux_sym_27 Q.u')).1
  have h_step_38928 : aux_sym_2804 Q.auxDef_2964 = aux_sym_2804 Q.E.auxDef_261 := (Q.aux_eq_lem_13319 (S.aux_sym_27 Q.u')).2.1
  have h_step_40561 := aux_le_lem_10585 (aux_sym_6881 _) h_step_2853 hnx
  have h_step_9298 := aux_le_lem_10585 (aux_sym_6881 _) h_step_2853 hny
  rcases le_or_gt 1 (Q.aux_sym_10320 + sc.T⁻¹) with hX1 | hX1
  ·
    have h1 := (abs_le.mp (aux_le_lem_2748 Q.auxDef_1458 Q.auxDef_2964)).2
    have h2 := (abs_le.mp (aux_le_lem_2748 (S.aux_sym_27 (Q.xs Q.D.c₀)) (S.aux_sym_27 Q.u'))).1
    rw [h_step_40304, h_step_38928] at h1
    have hXe : 1 ≤ (Q.aux_sym_10320 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := Real.one_le_rpow hX1 (by norm_num)
    have hZ2 : Q.aux_sym_924 * Q.aux_sym_924 ≤ Q.aux_sym_924 ^ 6 := by
      rw [← _root_.sq]
      exact pow_le_pow_right₀ h_step_2853 (by norm_num)
    have hp1 : aux_sym_2804 Q.D.auxDef_261 * aux_sym_2804 Q.E.auxDef_261 ≤ 2 * Q.aux_sym_924 * (2 * Q.aux_sym_924) :=
      mul_le_mul h_step_4151 h_step_45079 (aux_sym_6881 _) (by linarith)
    have hp2 : aux_sym_2804 (S.aux_sym_27 (Q.xs Q.D.c₀)) * aux_sym_2804 (S.aux_sym_27 Q.u') ≤ Q.aux_sym_924 * Q.aux_sym_924 :=
      mul_le_mul h_step_40561 h_step_9298 (aux_sym_6881 _) (by linarith)
    have h_step_1054 : 0 ≤ Q.aux_sym_924 ^ 6 := by positivity
    have h3 := mul_le_mul_of_nonneg_left hXe h_step_1054
    nlinarith
  ·
    have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans Q.D.aux_sym_7415.1.2.2.2.1
    have h_step_45916 : 0 < g.β := g.fld_2271
    have h_step_25833 := g.fld_2681
    have h_step_42084 : g.β ≤ Q.E.aux_sym_7877.aux_sym_998 := Q.E.aux_sym_7877.fld_529
    have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
    have h_step_34644 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b := one_le_pow₀ hP1
    have h_step_5587 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := one_le_pow₀ hP1
    have h_step_43540 : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b := by linarith
    have h_step_16441 : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := by linarith
    have h_step_41881 : 0 < Real.exp (-g.η) := Real.exp_pos _
    have h_step_13406 : Real.exp (-g.η) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    have h_step_54627 : 0 ≤ Q.E.lo := by linarith [Q.E.aux_sym_4805]
    have h_step_5248 : 0 ≤ Q.E.hi := h_step_54627.trans Q.E.lo_le
    have h_step_10751 : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo ≤ g.β * Q.aux_sym_924 :=
      (mul_le_mul_of_nonneg_left Q.E.lo_le h_step_16441).trans Q.fld_2477.2
    have hZT : Q.aux_sym_924 ≤ sc.T ^ 2 := by
      refine Q.fld_2578.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    obtain ⟨θ, h_step_5732⟩ : ∃ θ : ℝ≥0, (θ : ℝ) = Real.exp (-g.η) := ⟨⟨_, h_step_41881.le⟩, rfl⟩
    obtain ⟨h_step_20933, h_step_54648⟩ : ∃ b : ℝ≥0, (b : ℝ) = g.β := ⟨⟨_, h_step_45916.le⟩, rfl⟩
    obtain ⟨aux_sym_2232, hloc⟩ : ∃ l : ℝ≥0, (l : ℝ) = Q.E.lo := ⟨⟨_, h_step_54627⟩, rfl⟩
    have h_step_37396 : θ < 1 := by rw [← NNReal.coe_lt_coe, h_step_5732, NNReal.coe_one]; exact h_step_13406
    have h_step_54337 : 0 < θ := by rw [← NNReal.coe_pos, h_step_5732]; exact h_step_41881
    have h_step_21054 : (0 : ℝ≥0) < 1 - θ := tsub_pos_of_lt h_step_37396
    obtain ⟨t, htd⟩ : ∃ t : ℝ≥0, t = θ * ((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) * aux_sym_2232) := ⟨_, rfl⟩
    have htc : (t : ℝ) = Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo) := by
      rw [htd, NNReal.coe_mul, NNReal.coe_mul, h_step_5732, hloc]
      norm_cast
    obtain ⟨ε, h_step_56105⟩ : ∃ e : ℝ≥0, e = (1 - θ) * h_step_20933 := ⟨_, rfl⟩
    have h_step_9407 : (ε : ℝ) = (1 - Real.exp (-g.η)) * g.β := by
      rw [h_step_56105, NNReal.coe_mul, NNReal.coe_sub h_step_37396.le, NNReal.coe_one, h_step_5732, h_step_54648]
    have hε0 : 0 < ε := by
      rw [h_step_56105]; exact mul_pos h_step_21054 (by rw [← NNReal.coe_pos, h_step_54648]; exact h_step_45916)
    have h_step_19282 : ε / (1 - θ) = h_step_20933 := by rw [h_step_56105, mul_div_cancel_left₀ _ h_step_21054.ne']
    have h_step_53964 : (t : ℝ) ≤ g.β * Q.aux_sym_924 := by
      rw [htc]
      exact (mul_le_of_le_one_left (mul_nonneg h_step_16441 h_step_54627) h_step_13406.le).trans h_step_10751
    obtain ⟨V₁, hV₁, h_step_37665, h_step_49698⟩ := Q.fld_2148 Q.v₁
    rw [← Q.aux_sym_7830] at h_step_37665
    have hOr : ∀ q, 2 * auxDef_5197 sc g ≤ q → S.res.aux_sym_83 Q.E.cur.D.aux_sym_228 OnePoint.infty q ≤ Q.E.aux_sym_7097 Q.aux_sym_10320 :=
      fun q hq => aux_sym_2505.aux_le_lem_4526 (D := Q.E) Q.v₁ V₁ hV₁ h_step_37665 (Q.us Q.v₁) h_step_49698 Q.aux_sym_10320 hθ₀ Q.fld_71 q hq
    have aux_sym_6142 : (0 : ℝ) ≤ Q.E.cur.k := Nat.cast_nonneg _
    have h_step_47831 : 0 < Q.E.aux_sym_7877.aux_sym_998 := by linarith
    have h_step_43569 : 0 ≤ Q.E.aux_sym_7097 Q.aux_sym_10320 := by
      unfold aux_sym_2505.aux_sym_7097
      have : 0 ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
      positivity
    have h_step_44833 : 0 ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
    have h_step_44386 : 0 ≤ sc.T ^ (-20 : ℤ) := zpow_nonneg (by linarith) _
    obtain ⟨aux_sym_9350, h_step_41157⟩ : ∃ o : ℝ, o = ((p.1.P : ℕ) : ℝ) ^ Q.b' * (Q.E.lo * Q.aux_sym_10320 + 20 * g.β * sc.T ^ (-20 : ℤ) +
        Q.E.aux_sym_7097 Q.aux_sym_10320 / (Q.E.cur.k * Q.E.aux_sym_7877.aux_sym_998)) + g.β * (aux_sym_2804 (S.aux_sym_27 Q.u') + 1) * sc.T ^ (-8 : ℤ) +
        g.β * Q.E.aux_sym_7097 Q.aux_sym_10320 / (Q.E.cur.k * Q.E.aux_sym_7877.aux_sym_998 ^ 2) := ⟨_, rfl⟩
    have h_step_35364 : 0 ≤ Q.E.aux_sym_7097 Q.aux_sym_10320 / (Q.E.cur.k * Q.E.aux_sym_7877.aux_sym_998) := by positivity
    have h_step_22034 : 0 ≤ g.β * Q.E.aux_sym_7097 Q.aux_sym_10320 / (Q.E.cur.k * Q.E.aux_sym_7877.aux_sym_998 ^ 2) := by positivity
    have h_step_42450 : 0 ≤ g.β * (aux_sym_2804 (S.aux_sym_27 Q.u') + 1) * sc.T ^ (-8 : ℤ) := by
      have := aux_sym_6881 (S.aux_sym_27 Q.u'); positivity
    have h_step_29755 : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' * (Q.E.lo * Q.aux_sym_10320 + 20 * g.β * sc.T ^ (-20 : ℤ) +
        Q.E.aux_sym_7097 Q.aux_sym_10320 / (Q.E.cur.k * Q.E.aux_sym_7877.aux_sym_998)) := by positivity
    have hY : Q.E.aux_sym_7528 Q.E.Y = Q.D.aux_sym_7528 Q.D.Y := by simp only [aux_sym_2505.aux_sym_7528, Q.aux_sym_8968]
    have h_step_50586 : Q.E.o = 20 * g.β * sc.T ^ (-20 : ℤ) := rfl
    have h_step_43265 : Q.D.o = 20 * g.β * sc.T ^ (-20 : ℤ) := rfl
    have h_step_22445 : Q.E.aux_sym_2174 = 4 * sc.T ^ (-9 : ℤ) := rfl
    have h_step_18320 : Q.D.aux_sym_2174 = 4 * sc.T ^ (-9 : ℤ) := rfl
    have h_step_30811 : Q.auxDef_2964 = (AuxNs4528.aux_decl_111 (Λ := primeDef_6 p.1.P) (M := S.R))^[Q.b'] Q.E.auxDef_261 := rfl
    have h_step_39708 : Q.auxDef_1458 = (AuxNs4528.aux_decl_111 (Λ := primeDef_6 p.1.P) (M := S.R))^[Q.b] Q.D.auxDef_261 := rfl
    have hg1 : (t : ℝ) * (Q.E.sumDef_92 + Q.aux_sym_10320) / θ - aux_sym_9350 ≤
        AuxNs4528.aux_sym_281 OnePoint.infty (θ⁻¹ • (t • Q.D.aux_sym_7528 Q.D.Y)) Q.auxDef_2964 := by
      have hs : θ⁻¹ • (t • Q.D.aux_sym_7528 Q.D.Y) = ((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) * aux_sym_2232) • Q.D.aux_sym_7528 Q.D.Y := by
        rw [smul_smul, htd, inv_mul_cancel_left₀ h_step_54337.ne']
      have aux_sym_8036 : ((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0)) ≠ 0 := by
        have := p.1.P.2.pos
        positivity
      rw [hs, h_step_30811, aux_sym_9833.Field.AuxNs305.AuxNs6869.PrimeNnrealNs.aux_sym_9200, aux_sym_9833.Field.AuxNs305.AuxNs6869.PrimeNnrealNs.aux_eq_lem_219,
        mul_div_cancel_left₀ _ aux_sym_8036]
      have aux_sym_8976 := aux_sym_2505.le_of_nnreal_lem_135 (D := Q.E) hOr aux_sym_2232 hloc.le
      rw [hY, hloc, h_step_50586] at aux_sym_8976
      have e1 : (t : ℝ) * (Q.E.sumDef_92 + Q.aux_sym_10320) / θ =
          ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo * (Q.E.sumDef_92 + Q.aux_sym_10320) := by
        rw [div_eq_iff (by rw [h_step_5732]; exact h_step_41881.ne'), htc, h_step_5732]
        ring
      rw [e1]
      have := mul_le_mul_of_nonneg_left aux_sym_8976 h_step_16441
      linarith [h_step_41157, h_step_22034, h_step_42450]
    have hg2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * aux_sym_2804 (S.aux_sym_27 Q.u') ^ 2 - aux_sym_9350 ≤
        AuxNs4528.aux_sym_281 OnePoint.infty ((ε / (1 - θ)) • S.aux_sym_27 Q.u') Q.auxDef_2964 := by
      rw [h_step_19282, h_step_54648, h_step_30811, aux_sym_9833.Field.AuxNs305.AuxNs6869.PrimeNnrealNs.aux_sym_9200, aux_sym_9833.Field.AuxNs305.AuxNs6869.PrimeNnrealNs.aux_eq_lem_219]
      have h_step_13612 : ((h_step_20933 / (((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) = g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' := by
        rw [NNReal.coe_div, h_step_54648]
        norm_cast
      have h_step_18860 : ((h_step_20933 / (((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.E.aux_sym_7877.aux_sym_998 := by
        rw [h_step_13612]
        exact (div_le_self h_step_45916.le h_step_5587).trans h_step_42084
      have h_step_42453 := aux_sym_2505.le_of_nnreal_lem_32 (D := Q.E) hOr Q.u' Q.fld_2762 _ h_step_18860
      rw [h_step_13612] at h_step_42453
      have hinv : ((p.1.P : ℕ) : ℝ) ^ Q.b' * (((p.1.P : ℕ) : ℝ) ^ Q.b')⁻¹ = 1 :=
        mul_inv_cancel₀ (by linarith)
      have e2 : ((p.1.P : ℕ) : ℝ) ^ Q.b' * (g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' * aux_sym_2804 (S.aux_sym_27 Q.u') ^ 2 -
          g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' * (aux_sym_2804 (S.aux_sym_27 Q.u') + 1) * sc.T ^ (-8 : ℤ) -
          g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.aux_sym_7097 Q.aux_sym_10320 / (Q.E.cur.k * Q.E.aux_sym_7877.aux_sym_998 ^ 2)) =
          g.β * aux_sym_2804 (S.aux_sym_27 Q.u') ^ 2 - g.β * (aux_sym_2804 (S.aux_sym_27 Q.u') + 1) * sc.T ^ (-8 : ℤ) -
            g.β * Q.E.aux_sym_7097 Q.aux_sym_10320 / (Q.E.cur.k * Q.E.aux_sym_7877.aux_sym_998 ^ 2) := by
        calc _ = (((p.1.P : ℕ) : ℝ) ^ Q.b' * (((p.1.P : ℕ) : ℝ) ^ Q.b')⁻¹) * (g.β * aux_sym_2804 (S.aux_sym_27 Q.u') ^ 2 -
              g.β * (aux_sym_2804 (S.aux_sym_27 Q.u') + 1) * sc.T ^ (-8 : ℤ) -
              g.β * Q.E.aux_sym_7097 Q.aux_sym_10320 / (Q.E.cur.k * Q.E.aux_sym_7877.aux_sym_998 ^ 2)) := by ring
          _ = _ := by rw [hinv, one_mul]
      have := mul_le_mul_of_nonneg_left h_step_42453 h_step_16441
      rw [e2] at this
      linarith
    have hg3 : aux_sym_6129 (t • Q.D.aux_sym_7528 Q.D.Y) (S.aux_sym_27 Q.u') ≤ (t : ℝ) * (Q.E.sumDef_92 + Q.aux_sym_10320) := by
      have h_step_16711 : aux_sym_6129 (Q.D.aux_sym_7528 Q.D.Y) (S.aux_sym_27 Q.u') ≤ Q.E.sumDef_92 + Q.aux_sym_10320 := by
        rw [aux_sym_876]
        exact ((S.aux_eq_lem_16120 Q.fld_2449 Q.fld_30 Q.fld_2713 Q.fld_823).2.1).trans_le Q.fld_1380
      rw [aux_sym_1725]
      exact mul_le_mul_of_nonneg_left h_step_16711 (NNReal.coe_nonneg t)
    have h_step_28395 : dist (Q.auxDef_2964.aux_sym_347 OnePoint.infty) (S.aux_sym_27 Q.u') ≤
        Q.E.aux_sym_2174 + √(2 * Q.E.aux_sym_7097 Q.aux_sym_10320 / Q.E.cur.k) / Q.E.aux_sym_7877.aux_sym_998 := by
      rw [h_step_30811, aux_sym_9833.Field.AuxNs305.AuxNs6869.PrimeNnrealNs.aux_sym_347, aux_sym_9833.Field.AuxNs305.AuxNs6869.PrimeNnrealNs.aux_eq_lem_219]
      exact aux_sym_2505.dist_le_lem_318 (D := Q.E) hOr Q.u' Q.fld_2762
    have h_step_9445 := aux_sym_9833.Field.AuxNs6869.aux_sym_5421 _ OnePoint.infty θ ε h_step_54337 h_step_37396 hε0 hg1 hg2 hg3 h_step_28395
    have h_step_33404 := S.aux_lem_13213 Q.fld_2449 Q.fld_30 Q.fld_2713
    have h_step_19063 : aux_sym_6440.aux_sym_9799 (t • Q.D.aux_sym_7528 Q.D.Y) (t • S.aux_sym_27 Q.aux_sym_4386) := h_step_33404.smul t
    have hk : aux_sym_6440.AuxNs5301 (t • Q.D.aux_sym_7528 Q.D.Y) (t • S.aux_sym_27 Q.aux_sym_4386) (S.aux_sym_27 Q.u') :=
      aux_sym_6440.aux_sym_9799.of_nnreal_lem_149 h_step_33404 (S.aux_eq_lem_16120 Q.fld_2449 Q.fld_30 Q.fld_2713 Q.fld_823).1 t
    have hζ : aux_sym_2804 Q.auxDef_2964 ^ 2 ≤ aux_sym_2804 (S.aux_sym_27 Q.u') ^ 2 + (aux_sym_2804 (S.aux_sym_27 Q.u') + 1) * sc.T ^ (-8 : ℤ) := by
      rw [h_step_38928]; exact h_step_23960
    obtain ⟨t₂, ht₂⟩ : ∃ x : ℝ≥0, x = t / (((p.1.P : ℕ) ^ Q.b : ℕ) : ℝ≥0) := ⟨_, rfl⟩
    have h_step_28349 : (t₂ : ℝ) = t / ((p.1.P : ℕ) : ℝ) ^ Q.b := by
      rw [ht₂, NNReal.coe_div]
      norm_cast
    have h_step_7687 : Q.D.hi ≤ t₂ := by
      rw [h_step_28349, le_div_iff₀ (by linarith), mul_comm, htc]
      exact ha
    have h_step_36617 : (1 : ℝ) ≤ t₂ := h_step_10953.trans (Q.D.aux_sym_4805.trans (Q.D.lo_le.trans h_step_7687))
    have hT₂ : (t₂ : ℝ) ≤ g.β * sc.T ^ 2 := by
      rw [h_step_28349]
      exact (div_le_self (NNReal.coe_nonneg t) h_step_34644).trans
        (h_step_53964.trans (mul_le_mul_of_nonneg_left hZT h_step_45916.le))
    have h_step_42946 : ((p.1.P : ℕ) : ℝ) ^ Q.b * ((t₂ : ℝ) * Q.D.aux_sym_1612 - Q.D.o) ≤
        AuxNs4528.aux_sym_281 OnePoint.infty (t • Q.D.aux_sym_7528 Q.D.Y) Q.auxDef_1458 - Q.auxDef_1458.aux_sym_92 := by
      rw [Q.aux_eq_lem_834.1, h_step_39708, aux_sym_9833.Field.AuxNs305.AuxNs6869.PrimeNnrealNs.aux_sym_9200, aux_sym_9833.Field.AuxNs305.AuxNs6869.PrimeNnrealNs.aux_eq_lem_219, ← ht₂]
      have hinf := aux_sym_2505.le_of_nnreal_lem_193 (D := Q.D) t₂ (by rw [← NNReal.coe_le_coe, NNReal.coe_one]; exact h_step_36617)
        h_step_7687 hT₂
      have := mul_le_mul_of_nonneg_left hinf h_step_43540
      linarith
    obtain ⟨s₀, hs₀, -⟩ := Q.aux_eq_lem_15677 Q.D.c₀
    have h_step_23817 : dist (Q.auxDef_1458.aux_sym_347 (s₀ : OnePoint (aux_sym_7243 p.1.P))) (S.aux_sym_27 (Q.xs Q.D.c₀)) ≤ Q.D.aux_sym_2174 := by
      rw [h_step_39708, aux_sym_9833.Field.AuxNs305.AuxNs6869.PrimeNnrealNs.aux_sym_347, hs₀]
      exact aux_sym_2505.dist_le_of_number_field_log_lem (D := Q.D) (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hlh Q.D.c₀ rfl V₀ h_step_47763 hpr _ aux_sym_6778
    have hβ' : -((t : ℝ) * (Q.D.aux_sym_1612 + Q.aux_sym_10320)) ≤ aux_sym_6129 (S.aux_sym_27 (Q.xs Q.D.c₀)) (t • S.aux_sym_27 Q.aux_sym_4386) := by
      have hkx := S.aux_eq_lem_16120 Q.fld_2449 Q.fld_30 Q.fld_2713 Q.fld_515
      have hsum := (aux_sym_6440.AuxNs820.aux_sym_6701 h_step_33404 (S.aux_sym_27 (Q.xs Q.D.c₀))).mp hkx.1
      have h2 : -(Q.D.aux_sym_1612 + Q.aux_sym_10320) ≤ aux_sym_6129 (S.aux_sym_27 (Q.xs Q.D.c₀)) (S.aux_sym_27 Q.aux_sym_4386) := by
        have := hkx.2.1
        have := Q.fld_1541
        linarith
      rw [eq_of_nnreal_lem_359]
      have h3 := mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg t)
      linarith [show (t : ℝ) * -(Q.D.aux_sym_1612 + Q.aux_sym_10320) = -((t : ℝ) * (Q.D.aux_sym_1612 + Q.aux_sym_10320)) by ring]
    rw [sub_sub] at h_step_9445
    have h_step_12413 : (ε : ℝ) * aux_sym_6129 Q.auxDef_2964 Q.auxDef_1458 ≤ ε * aux_sym_6129 (S.aux_sym_27 (Q.xs Q.D.c₀)) (S.aux_sym_27 Q.u') +
        (t : ℝ) * (Q.D.aux_sym_1612 + Q.aux_sym_10320) - ((p.1.P : ℕ) : ℝ) ^ Q.b * ((t₂ : ℝ) * Q.D.aux_sym_1612 - Q.D.o) +
        4 * sc.T ^ (-9 : ℤ) * (aux_sym_2804 (t • Q.D.aux_sym_7528 Q.D.Y) + ε * aux_sym_2804 (S.aux_sym_27 Q.u')) +
        aux_sym_2804 Q.auxDef_1458 * √((ε : ℝ) ^ 2 * ((aux_sym_2804 (S.aux_sym_27 Q.u') + 1) * sc.T ^ (-8 : ℤ)) +
          2 * ε * (aux_sym_9350 + aux_sym_2804 (t • Q.D.aux_sym_7528 Q.D.Y) *
            (4 * sc.T ^ (-9 : ℤ) + √(2 * Q.E.aux_sym_7097 Q.aux_sym_10320 / Q.E.cur.k) / Q.E.aux_sym_7877.aux_sym_998))) :=
      aux_sym_9833.Field.AuxNs6869.swap _ OnePoint.infty (s₀ : OnePoint (aux_sym_7243 p.1.P)) ε h_step_19063 hk h_step_9445 hζ
        Q.aux_lem_3166.1 h_step_42946 h_step_23817 hβ'
    rw [aux_eq_lem_14871] at h_step_12413
    have h_step_472 : aux_sym_2804 Q.auxDef_1458 = aux_sym_2804 Q.D.auxDef_261 := h_step_40304
    have h_step_16655 : aux_sym_2804 Q.auxDef_1458 ≤ 2 * Q.aux_sym_924 := by rw [h_step_472]; exact h_step_4151
    have h_step_27243 : aux_sym_2804 (Q.D.aux_sym_7528 Q.D.Y) ^ 2 ≤ Q.aux_sym_924 := Q.aux_sym_2657.2
    have hnum := AuxNs4444.le_of_exp_lem_16 (Or := Q.E.aux_sym_7097 Q.aux_sym_10320) (k := (Q.E.cur.k : ℝ)) (t := (t : ℝ))
      h_step_45916 h_step_42084 h_step_2853 hT hθ₀ hX1 h_step_25833 g.fld_1681 Q.fld_1677 (NNReal.coe_nonneg t) h_step_53964 h_step_43540 Q.pow_le.1 h_step_16441
      Q.pow_le.2 h_step_54627 (by linarith [h_step_10751]) h_step_5248 Q.aux_sym_6003.2 aux_sym_6142 rfl (aux_sym_6881 _) hny (aux_sym_6881 _) h_step_27243
      (aux_sym_6881 _) h_step_16655 h_step_9407 h_step_41157
    have h_step_26073 : ((p.1.P : ℕ) : ℝ) ^ Q.b * ((t₂ : ℝ) * Q.D.aux_sym_1612 - Q.D.o) =
        (t : ℝ) * Q.D.aux_sym_1612 - ((p.1.P : ℕ) : ℝ) ^ Q.b * (20 * g.β * sc.T ^ (-20 : ℤ)) := by
      rw [h_step_28349, h_step_43265, mul_sub, ← mul_assoc, mul_div_cancel₀ _ (by linarith)]
    have hfin : (ε : ℝ) * aux_sym_6129 Q.auxDef_2964 Q.auxDef_1458 ≤
        ε * (aux_sym_6129 (S.aux_sym_27 (Q.xs Q.D.c₀)) (S.aux_sym_27 Q.u') + 100 * Q.aux_sym_924 ^ 6 * (Q.aux_sym_10320 + sc.T⁻¹) ^ ((1 : ℝ) / 8)) := by
      rw [h_step_26073] at h_step_12413
      linarith
    have h2 := le_of_mul_le_mul_left hfin (by exact_mod_cast hε0)
    rw [aux_sym_876]
    exact h2

end aux_sym_10207.AuxNs316

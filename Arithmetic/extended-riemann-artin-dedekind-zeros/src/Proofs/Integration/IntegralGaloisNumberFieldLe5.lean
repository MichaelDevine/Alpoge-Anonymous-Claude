module

public import Proofs.Galois.GaloisNumberFieldDistLe4
public import Proofs.Galois.GaloisNumberFieldDistLe12
public import Proofs.Galois.GaloisNumberFieldNnreal11
public import Proofs.Galois.GaloisNumberFieldAlgHomEqZero7
public import Proofs.Measure.MeasurableMeasureIntegral90
public import Proofs.Galois.GaloisNumberFieldAlgHomLe45
public import Proofs.General.SqrtLe13
public import Proofs.Galois.GaloisNumberFieldDistLe19
public import Proofs.Measure.MeasureGaloisNumberFieldLe186
public import Proofs.Integration.IntegralGaloisNumberFieldLe2
public import Proofs.Galois.GaloisNumberFieldNnrealLe9
public import Proofs.Galois.GaloisNumberFieldAlgHomLe46

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IntegralGaloisNs2

set_option maxHeartbeats 800000 in
theorem integral_exp_le_of_dist_lem {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ}
    (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105) (h_step_21470 : 1 ≤ h_step_22687)
    (hx : (99 + 18 * Real.log Q) ^ 2 ≤ AuxStruct101.x)
    (hμ : (AuxNs2966.dist_log_eq_zero_lem (L := L)).choose * AuxStruct101.w.aux_sym_9065 * R.Z ^ 20 * Real.log (R.Z ^ 20 *
        (1 + aux_sym_153 R.fld_382 R.supp + AuxStruct101.a₀ * AuxStruct101.x ^ 5 * Real.sqrt AuxStruct101.I) /
          (AuxStruct101.x * (1 + aux_sym_153 R.fld_382 R.supp))⁻¹) ^ 2 + 10 ≤ AuxStruct101.h)
    (h_step_27993 : ∑ p ∈ R.aux_sym_910, AuxStruct101.w.logCardDef_9 p * AuxStruct101.aux_sym_2818 p ≤ AuxStruct101.a₀ * AuxStruct101.x ^ 2)
    (h_step_46369 : ∑ p ∈ R.finsetDef_428, AuxStruct101.w.logCardDef_9 p = Real.log Q)
    (hem : ∑ ν : Fin AuxStruct101.N, integralSumDef_3 (Real.log AuxStruct101.x) (R.S (.inl ν)) = ∑ b, integralSumDef_3 (Real.log AuxStruct101.x) (AuxStruct101.aux_sym_7528 b))
    (v : R.supp → Fin AuxStruct101.I → AuxNs3964.AuxNs4072 L)
    (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q')
    (aux_sym_8786 : ∀ p ∈ R.aux_sym_4293,
      ∑ b, (((R.L' p).A : ℝ) * sumDef_210 AuxStruct101.aux_sym_3042 ((R.L' p).aux_sym_8338 (v p b)) + (R.L' p).AuxStruct7 (R.finsetSumDef_23 p.1 p.2 b)) -
          (AuxStruct101.I + 1) * AuxStruct101.aux_sym_2818 p.1 * AuxStruct101.x ^ (-8 : ℝ) ≤
        (R.fld_382 p.1).b (R.auxDef_9476 X) ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)))
    (hgq : ∀ p ∈ R.finsetDef_14,
      ∑ ν : Fin AuxStruct101.N, (R.r' * AuxStruct101.a₀ * integralSumDef_3 (Real.log AuxStruct101.x) (R.S (.inl ν)) -
          AuxStruct101.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log AuxStruct101.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) -
          AuxStruct101.I * AuxStruct101.a₀ * AuxStruct101.x ^ (-8 : ℝ) ≤
        (R.fld_382 p.1).b (R.auxDef_9476 X) ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)))
    (hcc : ∀ p ∈ R.aux_sym_4293,
      (R.fld_382 p.1).b (R.auxDef_9476 X ⊞₂ R.aux_sym_4146 X aux_sym_7894) ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)) ≤
          ∑ b, ((R.L' p).A : ℝ) * sumDef_210 AuxStruct101.aux_sym_3042 ((R.L' p).aux_sym_8338 (v p b)) + AuxStruct101.aux_sym_2818 p.1 * R.logCardDef_2 +
            (AuxStruct101.I + 1) * AuxStruct101.aux_sym_2818 p.1 * AuxStruct101.x ^ (-8 : ℝ) ∧
        AuxStruct101.aux_sym_2818 p.1 * R.logCardDef_2 - (AuxStruct101.I + 1) * AuxStruct101.aux_sym_2818 p.1 * AuxStruct101.x ^ (-8 : ℝ) ≤
          (R.fld_382 p.1).b (R.aux_sym_4146 X aux_sym_7894) ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)))
    (h_step_9736 : ∀ p ∈ R.finsetDef_14, AuxStruct101.aux_sym_2363 * R.logCardDef_2 - AuxStruct101.aux_sym_2363 * AuxStruct101.x ^ (-8 : ℝ) ≤
      (R.fld_382 p.1).b (R.aux_sym_4146 X aux_sym_7894) ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)))
    (h_step_19489 : aux_sym_6129 (R.auxDef_9476 X ⊞₂ R.aux_sym_4146 X aux_sym_7894) (R.aux_sym_4354 X aux_sym_7894) ≤ R.logCardDef_2 + AuxStruct101.I * AuxStruct101.x ^ (-9 : ℝ))
    (hm1 : (R.auxDef_9476 X).aux_sym_181 = 0) (aux_sym_3668 : (R.aux_sym_4146 X aux_sym_7894).aux_sym_181 = 0) (aux_sym_1236 : (R.aux_sym_4354 X aux_sym_7894).aux_sym_181 = 0)
    (h_step_12318 : ∀ p : R.supp, (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894).aux_sym_181 = 0)
    (hn1 : aux_sym_2804 (R.auxDef_9476 X ⊞₂ R.aux_sym_4146 X aux_sym_7894) ^ 2 ≤ AuxStruct101.I * AuxStruct101.x ^ 4)
    (h_step_31441 : ∑ p ∈ R.aux_sym_4293, AuxStruct101.w.logCardDef_9 p.1 * aux_sym_2804 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894) +
        ∑ p ∈ R.finsetDef_14, AuxStruct101.w.logCardDef_9 p.1 * aux_sym_2804 (R.aux_sym_4493 X aux_sym_7894) ≤ AuxStruct101.a₀ * AuxStruct101.x ^ 5 * Real.sqrt AuxStruct101.I)
    (yp aux_sym_10926 y2 : AuxStruct101.w.W.M.F)
    (hyp : AuxStruct101.w.IsRat yp (R.Z ^ 20) (AuxStruct101.D + AuxStruct101.I * AuxStruct101.h))
    (h_step_1830 : aux_sym_2804 (aux_sym_10645 yp) ≤ (AuxStruct101.x * (1 + aux_sym_153 R.fld_382 R.supp))⁻¹)
    (h_step_18252 : dist yp (R.auxDef_9476 X) ≤ AuxStruct101.x ^ (-11 : ℝ) * Real.sqrt (AuxStruct101.x * AuxStruct101.I) * Real.log AuxStruct101.x)
    (hyA : AuxStruct101.w.IsRat aux_sym_10926 (R.Z ^ 20) (AuxStruct101.h / AuxStruct101.x))
    (h_step_12226 : aux_sym_2804 (aux_sym_10645 aux_sym_10926) ≤ (AuxStruct101.x * (1 + aux_sym_153 R.fld_382 R.supp))⁻¹)
    (h_step_25387 : dist aux_sym_10926 (R.aux_sym_4146 X aux_sym_7894) ≤ (R.sc'.T)⁻¹)
    (hy2 : AuxStruct101.w.IsRat y2 (R.Z ^ 20) (AuxStruct101.h / AuxStruct101.x))
    (h_step_18993 : aux_sym_2804 (aux_sym_10645 y2) ≤ (AuxStruct101.x * (1 + aux_sym_153 R.fld_382 R.supp))⁻¹)
    (h_step_7578 : dist y2 ((AuxStruct101.x ^ 10).toNNReal • R.aux_sym_4354 X aux_sym_7894) ≤ (R.sc'.T)⁻¹) :
    ∑ p ∈ R.aux_sym_4293, AuxStruct101.w.logCardDef_9 p.1 * ∑ b, (R.L' p).AuxStruct7 (R.finsetSumDef_23 p.1 p.2 b) ≤
      AuxStruct101.D - R.r' * Real.log Q * AuxStruct101.a₀ * ∑ b, integralSumDef_3 (Real.log AuxStruct101.x) (AuxStruct101.aux_sym_7528 b) +
        Real.log Q / 2 * AuxStruct101.a₀ * (∑ ν : Fin AuxStruct101.N, ∑ τ,
          ∫ u in (0 : ℝ)..Real.log AuxStruct101.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) +
        AuxStruct101.I * AuxStruct101.a₀ / (3 * Real.sqrt AuxStruct101.x) := by
  classical
  obtain ⟨-, aux_sym_903⟩ := (AuxNs2966.dist_log_eq_zero_lem (L := L)).choose_spec
  have h_step_30660 : (5 : ℝ) ≤ Q := by exact_mod_cast R.fld_645
  have h_step_28002 : 0 < Real.log Q := Real.log_pos (by linarith)
  have hx1 : 1 ≤ AuxStruct101.x := le_trans (by nlinarith) hx
  have hx0 : 0 < AuxStruct101.x := by linarith
  have hI : (1 : ℝ) ≤ AuxStruct101.I := by exact_mod_cast R.I_pos
  have aux_sym_1266 : 1 ≤ R.Z := le_trans (by norm_num) R.aux_sym_5516
  have hh : 1 ≤ AuxStruct101.h := le_trans (one_le_pow₀ aux_sym_1266) R.fld_2191
  have ha₀ : AuxStruct101.a₀ = AuxStruct101.h * AuxStruct101.x := rfl
  have hwt : ∀ p : aux_sym_360 L, 0 ≤ AuxStruct101.w.logCardDef_9 p := fun p =>
    div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hΘ : 0 ≤ aux_sym_153 R.fld_382 R.supp :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hwt p) (R.fld_382 p).aux_sym_596
  have hT : AuxStruct101.x ^ 6 ≤ R.sc'.T := by
    have aux_sym_8036 : R.finsetDef_428.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      rw [he, Finset.sum_empty] at h_step_46369
      linarith
    obtain ⟨p, hp⟩ := aux_sym_8036
    have h_step_6258 := (R.fld_1504 p (Finset.mem_filter.1 hp).1).2.1
    have h_step_52480 : AuxStruct101.x ^ 6 ≤ R.Z := by
      have h1 : AuxStruct101.x ^ (6 : ℝ) ≤ AuxStruct101.x ^ (4 * (a + 30)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.fld_404])
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
      have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
        one_le_pow₀ (by exact_mod_cast R.prime_fld_3.one_lt.le)
      have h4 : 0 ≤ AuxStruct101.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
      nlinarith [R.alg_hom_card_fld]
    calc AuxStruct101.x ^ 6 ≤ R.Z := h_step_52480
      _ = R.Z ^ 1 := (pow_one _).symm
      _ ≤ R.Z ^ h_step_22687 := pow_le_pow_right₀ aux_sym_1266 h_step_21470
      _ ≤ R.sc'.T := h_step_6258
  have h_step_52179 : 0 ≤ AuxStruct101.a₀ := by rw [ha₀]; exact mul_nonneg (by linarith) hx0.le
  have h0 : (0 : ℝ) ≤ AuxStruct101.h := by linarith
  have h_step_31391 : 0 ≤ (AuxStruct101.I : ℝ) * AuxStruct101.h := mul_nonneg (by linarith) h0
  set Θ := aux_sym_153 R.fld_382 R.supp with h_step_3570
  set W := AuxStruct101.a₀ * AuxStruct101.x ^ 5 * Real.sqrt AuxStruct101.I with h_step_33335
  set δ₀ := (AuxStruct101.x * (1 + Θ))⁻¹ with h_step_52427
  have h_step_36657 : 0 < 1 + Θ := by linarith
  have aux_sym_6035 : 0 < δ₀ := inv_pos.2 (mul_pos hx0 h_step_36657)
  have h_step_30850 : 0 ≤ W := mul_nonneg (mul_nonneg h_step_52179 (pow_nonneg hx0.le 5)) (Real.sqrt_nonneg _)
  have hU := R.aux_eq_lem_1994
  have hD := R.aux_lem_10206
  have h_step_40692 : aux_sym_153 R.fld_382 (R.aux_sym_910 ∪ R.finsetDef_428) = Θ := by rw [hU]
  have h_step_41701 : 20 * δ₀ * (1 + aux_sym_153 R.fld_382 (R.aux_sym_910 ∪ R.finsetDef_428)) ≤ 1 := by
    have e : δ₀ * (1 + Θ) = AuxStruct101.x⁻¹ := by
      rw [h_step_52427, mul_inv, mul_assoc, inv_mul_cancel₀ h_step_36657.ne', mul_one]
    rw [h_step_40692, mul_assoc, e, ← div_eq_mul_inv, div_le_one hx0]
    nlinarith
  have h_step_31892 : R.aux_sym_4493 X aux_sym_7894 = AuxStruct101.aux_sym_2363.toNNReal • R.aux_sym_4354 X aux_sym_7894 := rfl
  have h_step_35039 : (R.aux_sym_4493 X aux_sym_7894).aux_sym_181 = 0 := by rw [h_step_31892, aux_sym_4249.aux_sym_6440.aux_sym_1080, aux_sym_1236, mul_zero]
  have h_step_20033 : ∀ p ∈ R.aux_sym_4293, dist ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)) AuxNs423.o =
      aux_sym_2804 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894) := by
    intro p _
    have h0 := (R.fld_382 p.1).aux_sym_195.dist_eq_lem_21 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)
    rw [aux_sym_9833.aux_eq_lem_12444 (h_step_12318 p)] at h0
    exact h0
  have h_step_2756 : ∀ p : aux_sym_360 L, dist ((R.fld_382 p).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) AuxNs423.o = aux_sym_2804 (R.aux_sym_4493 X aux_sym_7894) := by
    intro p
    have h0 := (R.fld_382 p).aux_sym_195.dist_eq_lem_21 (R.aux_sym_4493 X aux_sym_7894)
    rw [aux_sym_9833.aux_eq_lem_12444 h_step_35039] at h0
    exact h0
  have h_step_29356 : ∑ p ∈ R.aux_sym_910 ∪ R.finsetDef_428, AuxStruct101.w.logCardDef_9 p * dist ((R.auxDef_9270 v X aux_sym_7894).n p) AuxNs423.o ≤ W := by
    have e1 : ∑ p ∈ R.aux_sym_4293, AuxStruct101.w.logCardDef_9 p.1 * dist ((R.auxDef_9270 v X aux_sym_7894).n p.1) AuxNs423.o =
        ∑ p ∈ R.aux_sym_910, AuxStruct101.w.logCardDef_9 p * dist ((R.auxDef_9270 v X aux_sym_7894).n p) AuxNs423.o :=
      R.sum_eq_lem_363 (fun p => AuxStruct101.w.logCardDef_9 p * dist ((R.auxDef_9270 v X aux_sym_7894).n p) AuxNs423.o)
    have e2 : ∑ p ∈ R.finsetDef_14, AuxStruct101.w.logCardDef_9 p.1 * dist ((R.auxDef_9270 v X aux_sym_7894).n p.1) AuxNs423.o =
        ∑ p ∈ R.finsetDef_428, AuxStruct101.w.logCardDef_9 p * dist ((R.auxDef_9270 v X aux_sym_7894).n p) AuxNs423.o :=
      R.sum_eq_lem_705 (fun p => AuxStruct101.w.logCardDef_9 p * dist ((R.auxDef_9270 v X aux_sym_7894).n p) AuxNs423.o)
    have aux_sym_7858 : ∑ p ∈ R.aux_sym_4293, AuxStruct101.w.logCardDef_9 p.1 * dist ((R.auxDef_9270 v X aux_sym_7894).n p.1) AuxNs423.o =
        ∑ p ∈ R.aux_sym_4293, AuxStruct101.w.logCardDef_9 p.1 * aux_sym_2804 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894) :=
      Finset.sum_congr rfl fun p hp => by
        rw [show (R.auxDef_9270 v X aux_sym_7894).n p.1 = (R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894) from
          R.aux_eq_lem_9378 v X aux_sym_7894 p (R.aux_lt_lem_962 hp), h_step_20033 p hp]
    have aux_sym_755 : ∑ p ∈ R.finsetDef_14, AuxStruct101.w.logCardDef_9 p.1 * dist ((R.auxDef_9270 v X aux_sym_7894).n p.1) AuxNs423.o =
        ∑ p ∈ R.finsetDef_14, AuxStruct101.w.logCardDef_9 p.1 * aux_sym_2804 (R.aux_sym_4493 X aux_sym_7894) :=
      Finset.sum_congr rfl fun p hp => by
        rw [show (R.auxDef_9270 v X aux_sym_7894).n p.1 = (R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894) from
          R.aux_eq_lem_5366 v X aux_sym_7894 p (R.aux_eq_lem_7067 hp), h_step_2756 p.1]
    calc ∑ p ∈ R.aux_sym_910 ∪ R.finsetDef_428, AuxStruct101.w.logCardDef_9 p * dist ((R.auxDef_9270 v X aux_sym_7894).n p) AuxNs423.o
        = ∑ p ∈ R.aux_sym_910, AuxStruct101.w.logCardDef_9 p * dist ((R.auxDef_9270 v X aux_sym_7894).n p) AuxNs423.o +
          ∑ p ∈ R.finsetDef_428, AuxStruct101.w.logCardDef_9 p * dist ((R.auxDef_9270 v X aux_sym_7894).n p) AuxNs423.o := Finset.sum_union hD
      _ = _ := congrArg₂ (· + ·) (e1.symm.trans aux_sym_7858) (e2.symm.trans aux_sym_755)
      _ ≤ W := h_step_31441
  obtain ⟨p₁, p₂, -, hp₂, h_step_56180, h_step_44035, ha, hb, hc⟩ := aux_sym_903 AuxStruct101.w.toAuxStruct6 AuxStruct101.w.aux_sym_9065 AuxStruct101.w.m0 AuxStruct101.w.fld_2853 R.cp R.fld_382
    (R.auxDef_9270 v X aux_sym_7894) (R.auxDef_3108 v X aux_sym_7894) R.aux_sym_910 R.finsetDef_428 hD (by rw [hU]; rfl) (by rw [hU]; rfl)
    (fun p hp => R.aux_eq_lem_14887 v X aux_sym_7894 hp) (fun p hp => R.aux_eq_lem_6995 v X aux_sym_7894 hp)
    yp aux_sym_10926 y2 (R.Z ^ 20) (AuxStruct101.D + AuxStruct101.I * AuxStruct101.h) (AuxStruct101.h / AuxStruct101.x) (AuxStruct101.h / AuxStruct101.x) δ₀ W
    (one_le_pow₀ aux_sym_1266) hyp hyA hy2 h_step_1830 h_step_12226 h_step_18993 aux_sym_6035 h_step_41701 h_step_30850 h_step_29356
  rw [h_step_40692] at h_step_56180 h_step_44035 ha hc
  set μ := (AuxNs2966.dist_log_eq_zero_lem (L := L)).choose * AuxStruct101.w.aux_sym_9065 * R.Z ^ 20 *
    Real.log (R.Z ^ 20 * (1 + Θ + W) / δ₀) ^ 2 + 10 with h_step_44800
  set n := (R.auxDef_9270 v X aux_sym_7894).n with hn
  have h_step_50466 : ∑ p ∈ R.aux_sym_910, AuxStruct101.w.logCardDef_9 p * ((R.fld_382 p).b yp (n p) + (R.fld_382 p).b aux_sym_10926 (n p) -
        (R.fld_382 p).b p₁ (n p)) +
      ∑ p ∈ R.finsetDef_428, AuxStruct101.w.logCardDef_9 p * ((R.fld_382 p).b yp (n p) + (R.fld_382 p).b aux_sym_10926 (n p) -
        ((R.fld_382 p).b p₂ (n p) - (R.fld_382 p).b y2 (n p))) ≤
      AuxStruct101.D + AuxStruct101.I * AuxStruct101.h + AuxStruct101.h / AuxStruct101.x + AuxStruct101.h / AuxStruct101.x + 2 * μ := by
    rw [Finset.sum_union hD] at ha
    have e1 : ∑ p ∈ R.aux_sym_910, AuxStruct101.w.logCardDef_9 p * ((R.fld_382 p).b yp (n p) + (R.fld_382 p).b aux_sym_10926 (n p) -
          (R.fld_382 p).b p₁ (n p)) =
        ∑ p ∈ R.aux_sym_910, AuxStruct101.w.logCardDef_9 p * ((R.fld_382 p).b yp (n p) + (R.fld_382 p).b aux_sym_10926 (n p)) -
          ∑ p ∈ R.aux_sym_910, AuxStruct101.w.logCardDef_9 p * (R.fld_382 p).b p₁ (n p) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p _ => by ring
    have e2 : ∑ p ∈ R.finsetDef_428, AuxStruct101.w.logCardDef_9 p * ((R.fld_382 p).b yp (n p) + (R.fld_382 p).b aux_sym_10926 (n p) -
          ((R.fld_382 p).b p₂ (n p) - (R.fld_382 p).b y2 (n p))) =
        ∑ p ∈ R.finsetDef_428, AuxStruct101.w.logCardDef_9 p * ((R.fld_382 p).b yp (n p) + (R.fld_382 p).b aux_sym_10926 (n p)) -
          ∑ p ∈ R.finsetDef_428, AuxStruct101.w.logCardDef_9 p * (R.fld_382 p).b p₂ (n p) +
          ∑ p ∈ R.finsetDef_428, AuxStruct101.w.logCardDef_9 p * (R.fld_382 p).b y2 (n p) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    linarith only [ha, hb, hc, e1, e2]
  have h_step_4308 : 0 ≤ 2 * dist yp (R.auxDef_9476 X) + 2 * dist aux_sym_10926 (R.aux_sym_4146 X aux_sym_7894) + dist p₁ (yp ⊞₂ aux_sym_10926) + dist p₂ (p₁ ⊞₂ y2) +
      2 * dist y2 ((AuxStruct101.x ^ 10).toNNReal • R.aux_sym_4354 X aux_sym_7894) := by positivity
  set E := 2 * dist yp (R.auxDef_9476 X) + 2 * dist aux_sym_10926 (R.aux_sym_4146 X aux_sym_7894) + dist p₁ (yp ⊞₂ aux_sym_10926) + dist p₂ (p₁ ⊞₂ y2) +
      2 * dist y2 ((AuxStruct101.x ^ 10).toNNReal • R.aux_sym_4354 X aux_sym_7894) with h_step_41183
  have h_step_11283 : ∑ p ∈ R.aux_sym_4293, AuxStruct101.w.logCardDef_9 p.1 * ∑ b, (R.L' p).AuxStruct7 (R.finsetSumDef_23 p.1 p.2 b) -
        3 * (AuxStruct101.I + 1) * AuxStruct101.x ^ (-8 : ℝ) * ∑ p ∈ R.aux_sym_910, AuxStruct101.w.logCardDef_9 p * AuxStruct101.aux_sym_2818 p -
        E * ∑ p ∈ R.aux_sym_4293, AuxStruct101.w.logCardDef_9 p.1 * aux_sym_2804 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894) ≤
      ∑ p ∈ R.aux_sym_910, AuxStruct101.w.logCardDef_9 p * ((R.fld_382 p).b yp (n p) + (R.fld_382 p).b aux_sym_10926 (n p) -
        (R.fld_382 p).b p₁ (n p)) := by
    have eA : ∑ p ∈ R.aux_sym_4293, AuxStruct101.w.logCardDef_9 p.1 * AuxStruct101.aux_sym_2818 p.1 = ∑ p ∈ R.aux_sym_910, AuxStruct101.w.logCardDef_9 p * AuxStruct101.aux_sym_2818 p :=
      R.sum_eq_lem_363 (fun p => AuxStruct101.w.logCardDef_9 p * AuxStruct101.aux_sym_2818 p)
    have eT : ∑ p ∈ R.aux_sym_4293, AuxStruct101.w.logCardDef_9 p.1 * ((R.fld_382 p.1).b yp (n p.1) + (R.fld_382 p.1).b aux_sym_10926 (n p.1) -
          (R.fld_382 p.1).b p₁ (n p.1)) =
        ∑ p ∈ R.aux_sym_910, AuxStruct101.w.logCardDef_9 p * ((R.fld_382 p).b yp (n p) + (R.fld_382 p).b aux_sym_10926 (n p) -
          (R.fld_382 p).b p₁ (n p)) :=
      R.sum_eq_lem_363 (fun p => AuxStruct101.w.logCardDef_9 p * ((R.fld_382 p).b yp (n p) + (R.fld_382 p).b aux_sym_10926 (n p) - (R.fld_382 p).b p₁ (n p)))
    have s1 : ∑ p ∈ R.aux_sym_4293, (AuxStruct101.w.logCardDef_9 p.1 * ∑ b, (R.L' p).AuxStruct7 (R.finsetSumDef_23 p.1 p.2 b) -
          3 * (AuxStruct101.I + 1) * AuxStruct101.x ^ (-8 : ℝ) * (AuxStruct101.w.logCardDef_9 p.1 * AuxStruct101.aux_sym_2818 p.1) -
          E * (AuxStruct101.w.logCardDef_9 p.1 * aux_sym_2804 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894))) =
        ∑ p ∈ R.aux_sym_4293, AuxStruct101.w.logCardDef_9 p.1 * ∑ b, (R.L' p).AuxStruct7 (R.finsetSumDef_23 p.1 p.2 b) -
          3 * (AuxStruct101.I + 1) * AuxStruct101.x ^ (-8 : ℝ) * ∑ p ∈ R.aux_sym_910, AuxStruct101.w.logCardDef_9 p * AuxStruct101.aux_sym_2818 p -
          E * ∑ p ∈ R.aux_sym_4293, AuxStruct101.w.logCardDef_9 p.1 * aux_sym_2804 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894) := by
      rw [← eA]
      simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    suffices hs : ∑ p ∈ R.aux_sym_4293, (AuxStruct101.w.logCardDef_9 p.1 * ∑ b, (R.L' p).AuxStruct7 (R.finsetSumDef_23 p.1 p.2 b) -
          3 * (AuxStruct101.I + 1) * AuxStruct101.x ^ (-8 : ℝ) * (AuxStruct101.w.logCardDef_9 p.1 * AuxStruct101.aux_sym_2818 p.1) -
          E * (AuxStruct101.w.logCardDef_9 p.1 * aux_sym_2804 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894))) ≤
        ∑ p ∈ R.aux_sym_4293, AuxStruct101.w.logCardDef_9 p.1 * ((R.fld_382 p.1).b yp (n p.1) + (R.fld_382 p.1).b aux_sym_10926 (n p.1) -
          (R.fld_382 p.1).b p₁ (n p.1)) by linarith only [hs, s1, eT]
    refine Finset.sum_le_sum fun p hp => ?_
    have hnp : n p.1 = (R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894) := R.aux_eq_lem_9378 v X aux_sym_7894 p (R.aux_lt_lem_962 hp)
    rw [hnp]
    have hvol : (R.fld_382 p.1).aux_sym_10069 ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)) = 0 :=
      ((R.fld_382 p.1).aux_sym_195.dist_nnreal_eq_zero_lem _ (R.aux_sym_4493 X aux_sym_7894)).2.1
    have hpc := GaloisNumberFieldNs115.dist_le_lem_93 (R.fld_382 p.1) (yp := yp) (yh := R.auxDef_9476 X) (aux_sym_10926 := aux_sym_10926) (fa := R.aux_sym_4146 X aux_sym_7894)
      (p₁ := p₁) hvol
    rw [h_step_20033 p hp] at hpc
    obtain ⟨hc1, aux_sym_514⟩ := hcc p hp
    have hg := aux_sym_8786 p hp
    rw [Finset.sum_add_distrib] at hg
    have aux_sym_1930 := aux_sym_6881 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)
    have h_step_24047 : (2 * dist yp (R.auxDef_9476 X) + 2 * dist aux_sym_10926 (R.aux_sym_4146 X aux_sym_7894) + dist p₁ (yp ⊞₂ aux_sym_10926)) *
        aux_sym_2804 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894) ≤ E * aux_sym_2804 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894) := by
      refine mul_le_mul_of_nonneg_right ?_ aux_sym_1930
      rw [h_step_41183]
      linarith only [dist_nonneg (x := p₂) (y := p₁ ⊞₂ y2), dist_nonneg (x := y2) (y := (AuxStruct101.x ^ 10).toNNReal • R.aux_sym_4354 X aux_sym_7894)]
    have inner : ∑ b, (R.L' p).AuxStruct7 (R.finsetSumDef_23 p.1 p.2 b) - 3 * (AuxStruct101.I + 1) * AuxStruct101.x ^ (-8 : ℝ) * AuxStruct101.aux_sym_2818 p.1 -
        E * aux_sym_2804 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894) ≤
        (R.fld_382 p.1).b yp ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)) +
          (R.fld_382 p.1).b aux_sym_10926 ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)) -
          (R.fld_382 p.1).b p₁ ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)) := by
      linarith only [hg, hc1, aux_sym_514, hpc, h_step_24047]
    linarith [mul_le_mul_of_nonneg_left inner (hwt p.1)]
  set G := ∑ ν : Fin AuxStruct101.N, (R.r' * AuxStruct101.a₀ * integralSumDef_3 (Real.log AuxStruct101.x) (R.S (.inl ν)) -
      AuxStruct101.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log AuxStruct101.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) with h_step_15761
  set h_step_37924 := AuxStruct101.I * AuxStruct101.a₀ * AuxStruct101.x ^ (-8 : ℝ) + AuxStruct101.aux_sym_2363 * AuxStruct101.x ^ (-8 : ℝ) + AuxStruct101.aux_sym_2363 * (AuxStruct101.I * AuxStruct101.x ^ (-9 : ℝ)) +
      AuxStruct101.aux_sym_2363 * (AuxStruct101.I * AuxStruct101.x ^ 4 * (AuxStruct101.x ^ 10)⁻¹ / 2) with h_step_14735
  have h_step_28461 : 0 ≤ AuxStruct101.aux_sym_2363 := mul_nonneg (by positivity) h_step_52179
  have ht : ((AuxStruct101.aux_sym_2363.toNNReal : ℝ≥0) : ℝ) = AuxStruct101.aux_sym_2363 := Real.coe_toNNReal _ h_step_28461
  have h_step_40006 : 0 < AuxStruct101.x ^ 10 := pow_pos hx0 10
  have h_step_43467 : (((AuxStruct101.x ^ 10).toNNReal : ℝ≥0) : ℝ) = AuxStruct101.x ^ 10 := Real.coe_toNNReal _ h_step_40006.le
  have hρ : 0 < (AuxStruct101.x ^ 10).toNNReal := Real.toNNReal_pos.2 h_step_40006
  have hnq : aux_sym_2804 (R.auxDef_9476 X ⊞₂ R.aux_sym_4146 X aux_sym_7894) ^ 2 / (2 * AuxStruct101.x ^ 10) ≤ AuxStruct101.I * AuxStruct101.x ^ 4 * (AuxStruct101.x ^ 10)⁻¹ / 2 := by
    calc _ ≤ AuxStruct101.I * AuxStruct101.x ^ 4 / (2 * AuxStruct101.x ^ 10) := div_le_div_of_nonneg_right hn1 (by positivity)
      _ = _ := by ring
  have hip : AuxStruct101.aux_sym_2363 * (aux_sym_6129 (R.auxDef_9476 X ⊞₂ R.aux_sym_4146 X aux_sym_7894) (R.aux_sym_4354 X aux_sym_7894) + aux_sym_2804 (R.auxDef_9476 X ⊞₂ R.aux_sym_4146 X aux_sym_7894) ^ 2 / (2 * AuxStruct101.x ^ 10)) ≤
      AuxStruct101.aux_sym_2363 * (R.logCardDef_2 + AuxStruct101.I * AuxStruct101.x ^ (-9 : ℝ) + AuxStruct101.I * AuxStruct101.x ^ 4 * (AuxStruct101.x ^ 10)⁻¹ / 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [h_step_19489, hnq]) h_step_28461
  have h_step_16473 : aux_sym_2804 (R.aux_sym_4493 X aux_sym_7894) = AuxStruct101.aux_sym_2363 * aux_sym_2804 (R.aux_sym_4354 X aux_sym_7894) := by rw [h_step_31892, aux_eq_lem_14871, ht]
  have h_step_10651 : Real.log Q * (G - h_step_37924) - E * ∑ p ∈ R.finsetDef_14, AuxStruct101.w.logCardDef_9 p.1 * aux_sym_2804 (R.aux_sym_4493 X aux_sym_7894) ≤
      ∑ p ∈ R.finsetDef_428, AuxStruct101.w.logCardDef_9 p * ((R.fld_382 p).b yp (n p) + (R.fld_382 p).b aux_sym_10926 (n p) -
        ((R.fld_382 p).b p₂ (n p) - (R.fld_382 p).b y2 (n p))) := by
    have h_step_35953 : ∑ p ∈ R.finsetDef_14, AuxStruct101.w.logCardDef_9 p.1 = Real.log Q := (R.sum_eq_lem_705 fun p => AuxStruct101.w.logCardDef_9 p).trans h_step_46369
    have eT : ∑ p ∈ R.finsetDef_14, AuxStruct101.w.logCardDef_9 p.1 * ((R.fld_382 p.1).b yp (n p.1) + (R.fld_382 p.1).b aux_sym_10926 (n p.1) -
          ((R.fld_382 p.1).b p₂ (n p.1) - (R.fld_382 p.1).b y2 (n p.1))) =
        ∑ p ∈ R.finsetDef_428, AuxStruct101.w.logCardDef_9 p * ((R.fld_382 p).b yp (n p) + (R.fld_382 p).b aux_sym_10926 (n p) -
          ((R.fld_382 p).b p₂ (n p) - (R.fld_382 p).b y2 (n p))) :=
      R.sum_eq_lem_705 (fun p => AuxStruct101.w.logCardDef_9 p * ((R.fld_382 p).b yp (n p) + (R.fld_382 p).b aux_sym_10926 (n p) -
        ((R.fld_382 p).b p₂ (n p) - (R.fld_382 p).b y2 (n p))))
    have s1 : ∑ p ∈ R.finsetDef_14, (AuxStruct101.w.logCardDef_9 p.1 * (G - h_step_37924) - E * (AuxStruct101.w.logCardDef_9 p.1 * aux_sym_2804 (R.aux_sym_4493 X aux_sym_7894))) =
        Real.log Q * (G - h_step_37924) - E * ∑ p ∈ R.finsetDef_14, AuxStruct101.w.logCardDef_9 p.1 * aux_sym_2804 (R.aux_sym_4493 X aux_sym_7894) := by
      rw [← h_step_35953]
      simp only [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    suffices hs : ∑ p ∈ R.finsetDef_14, (AuxStruct101.w.logCardDef_9 p.1 * (G - h_step_37924) - E * (AuxStruct101.w.logCardDef_9 p.1 * aux_sym_2804 (R.aux_sym_4493 X aux_sym_7894))) ≤
        ∑ p ∈ R.finsetDef_14, AuxStruct101.w.logCardDef_9 p.1 * ((R.fld_382 p.1).b yp (n p.1) + (R.fld_382 p.1).b aux_sym_10926 (n p.1) -
          ((R.fld_382 p.1).b p₂ (n p.1) - (R.fld_382 p.1).b y2 (n p.1))) by linarith only [hs, s1, eT]
    refine Finset.sum_le_sum fun p hp => ?_
    have hnp : n p.1 = (R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894) := R.aux_eq_lem_5366 v X aux_sym_7894 p (R.aux_eq_lem_7067 hp)
    rw [hnp, h_step_16473]
    have hg := hgq p hp
    have hc := h_step_9736 p hp
    have hpq := GaloisNumberFieldNs115.dist_le_of_nnreal_lem (R.fld_382 p.1) (yp := yp) (yh := R.auxDef_9476 X) (aux_sym_10926 := aux_sym_10926) (fa := R.aux_sym_4146 X aux_sym_7894)
      (F := R.aux_sym_4354 X aux_sym_7894) (p₁ := p₁) (p₂ := p₂) (y₂ := y2) AuxStruct101.aux_sym_2363.toNNReal (AuxStruct101.x ^ 10).toNNReal hρ hm1 aux_sym_3668 aux_sym_1236 hp₂
    rw [← h_step_41183, ht, h_step_43467, ← h_step_31892] at hpq
    have inner : G - h_step_37924 - E * (AuxStruct101.aux_sym_2363 * aux_sym_2804 (R.aux_sym_4354 X aux_sym_7894)) ≤
        (R.fld_382 p.1).b yp ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) + (R.fld_382 p.1).b aux_sym_10926 ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) -
          ((R.fld_382 p.1).b p₂ ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) - (R.fld_382 p.1).b y2 ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894))) := by
      linarith only [hg, hc, hpq, hip, h_step_14735]
    linarith [mul_le_mul_of_nonneg_left inner (hwt p.1)]
  have h_step_23563 : AuxStruct101.x ^ (-8 : ℝ) = (AuxStruct101.x ^ 8)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have aux_sym_3111 : AuxStruct101.x ^ (-9 : ℝ) = (AuxStruct101.x ^ 9)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h_step_23697 : AuxStruct101.x ^ (-11 : ℝ) = (AuxStruct101.x ^ 11)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h_step_45208 := SqrtNs2.aux_le_lem_5858 hx1 (show 1 ≤ 8 by norm_num)
  have h_step_47759 := SqrtNs2.aux_le_lem_5858 hx1 (show 3 ≤ 8 by norm_num)
  have h_step_52995 := SqrtNs2.aux_le_lem_5858 hx1 (show 3 ≤ 9 by norm_num)
  have h_step_48564 := SqrtNs2.aux_le_lem_5858 hx1 (show 7 ≤ 10 by norm_num)
  have h_step_10966 := SqrtNs2.aux_le_lem_5858 hx1 (show 8 ≤ 11 by norm_num)
  have h_step_2935 : AuxStruct101.h ≤ AuxStruct101.I * AuxStruct101.h := by linarith only [mul_le_mul_of_nonneg_right hI h0]
  have h_step_15223 : 3 * (AuxStruct101.I + 1) * AuxStruct101.x ^ (-8 : ℝ) * ∑ p ∈ R.aux_sym_910, AuxStruct101.w.logCardDef_9 p * AuxStruct101.aux_sym_2818 p ≤
      6 * AuxStruct101.I * AuxStruct101.h := by
    rw [h_step_23563]
    have hA : ∑ p ∈ R.aux_sym_910, AuxStruct101.w.logCardDef_9 p * AuxStruct101.aux_sym_2818 p ≤ AuxStruct101.h * AuxStruct101.x ^ 3 := by
      rw [ha₀] at h_step_27993; linarith only [h_step_27993]
    have h_step_21241 : 0 ≤ (AuxStruct101.x ^ 8)⁻¹ := inv_nonneg.2 (pow_nonneg hx0.le 8)
    have hy : (AuxStruct101.x ^ 8)⁻¹ * ∑ p ∈ R.aux_sym_910, AuxStruct101.w.logCardDef_9 p * AuxStruct101.aux_sym_2818 p ≤ AuxStruct101.h := by
      linarith only [mul_le_mul_of_nonneg_left hA h_step_21241, mul_le_mul_of_nonneg_left h_step_47759 h0]
    linarith only [mul_le_mul_of_nonneg_left hy (by linarith only [hI] : (0 : ℝ) ≤ 3 * (AuxStruct101.I + 1)),
      mul_le_mul_of_nonneg_right hI h0]
  have h_step_3756 : h_step_37924 ≤ 6 * AuxStruct101.I * AuxStruct101.h := by
    rw [h_step_14735, h_step_23563, aux_sym_3111]
    unfold aux_sym_2318.aux_sym_2363
    rw [ha₀]
    linarith only [h_step_2935, mul_le_mul_of_nonneg_left h_step_45208 h_step_31391, mul_le_mul_of_nonneg_left h_step_47759 h0,
      mul_le_mul_of_nonneg_left h_step_52995 h_step_31391, mul_le_mul_of_nonneg_left h_step_48564 h_step_31391]
  have h_step_52889 : Real.sqrt AuxStruct101.I * Real.sqrt AuxStruct101.I = AuxStruct101.I := Real.mul_self_sqrt (by linarith)
  have h_step_19036 : Real.sqrt AuxStruct101.I ≤ AuxStruct101.I := by
    have : 1 ≤ Real.sqrt AuxStruct101.I := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hI
    nlinarith only [this, h_step_52889]
  have h_step_20087 : Real.sqrt AuxStruct101.x ≤ AuxStruct101.x := by
    have : 1 ≤ Real.sqrt AuxStruct101.x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
    nlinarith only [this, Real.mul_self_sqrt hx0.le]
  have h_step_13788 : Real.log AuxStruct101.x ≤ AuxStruct101.x := by linarith only [Real.log_le_sub_one_of_pos hx0]
  have h_step_13038 : 0 ≤ Real.log AuxStruct101.x := Real.log_nonneg hx1
  have h_step_41696 : 0 ≤ (AuxStruct101.x ^ 11)⁻¹ := inv_nonneg.2 (pow_nonneg hx0.le 11)
  have aux_sym_1538 : dist yp (R.auxDef_9476 X) * W ≤ AuxStruct101.I * AuxStruct101.h := by
    have e : dist yp (R.auxDef_9476 X) ≤ (AuxStruct101.x ^ 11)⁻¹ * (AuxStruct101.x * Real.sqrt AuxStruct101.I) * AuxStruct101.x := by
      refine h_step_18252.trans ?_
      rw [h_step_23697, Real.sqrt_mul hx0.le]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_20087 (Real.sqrt_nonneg _)) h_step_41696)
        h_step_13788 h_step_13038 (mul_nonneg h_step_41696 (mul_nonneg hx0.le (Real.sqrt_nonneg _)))
    calc dist yp (R.auxDef_9476 X) * W ≤ (AuxStruct101.x ^ 11)⁻¹ * (AuxStruct101.x * Real.sqrt AuxStruct101.I) * AuxStruct101.x * W :=
          mul_le_mul_of_nonneg_right e h_step_30850
      _ = AuxStruct101.h * (Real.sqrt AuxStruct101.I * Real.sqrt AuxStruct101.I) * (AuxStruct101.x ^ 8 * (AuxStruct101.x ^ 11)⁻¹) := by rw [h_step_33335, ha₀]; ring
      _ ≤ AuxStruct101.h * AuxStruct101.I * 1 := by rw [h_step_52889]; exact mul_le_mul_of_nonneg_left h_step_10966 (mul_nonneg h0 (by linarith only [hI]))
      _ = AuxStruct101.I * AuxStruct101.h := by ring
  have hTi : (R.sc'.T)⁻¹ ≤ (AuxStruct101.x ^ 6)⁻¹ := inv_anti₀ (pow_pos hx0 6) hT
  have h_step_14114 : (dist aux_sym_10926 (R.aux_sym_4146 X aux_sym_7894) + dist y2 ((AuxStruct101.x ^ 10).toNNReal • R.aux_sym_4354 X aux_sym_7894)) * W ≤ 2 * (AuxStruct101.I * AuxStruct101.h) := by
    calc _ ≤ (2 * (AuxStruct101.x ^ 6)⁻¹) * W := mul_le_mul_of_nonneg_right (by linarith only [h_step_25387, h_step_7578, hTi]) h_step_30850
      _ = 2 * AuxStruct101.h * Real.sqrt AuxStruct101.I * (AuxStruct101.x ^ 6 * (AuxStruct101.x ^ 6)⁻¹) := by rw [h_step_33335, ha₀]; ring
      _ = 2 * AuxStruct101.h * Real.sqrt AuxStruct101.I := by rw [mul_inv_cancel₀ (pow_ne_zero 6 hx0.ne'), mul_one]
      _ ≤ 2 * (AuxStruct101.I * AuxStruct101.h) := by linarith only [mul_le_mul_of_nonneg_left h_step_19036 h0]
  have h_step_26897 : (dist p₁ (yp ⊞₂ aux_sym_10926) + dist p₂ (p₁ ⊞₂ y2)) * W ≤ 16 * (AuxStruct101.I * AuxStruct101.h) := by
    have hr : δ₀ / (1 + Θ + W) * W ≤ δ₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [h_step_36657, h_step_30850])]
      linarith only [mul_nonneg aux_sym_6035.le h_step_36657.le]
    have hδ1 : δ₀ ≤ 1 := by
      rw [h_step_52427]
      exact inv_le_one_of_one_le₀ (by linarith only [hx1, mul_nonneg hx0.le hΘ])
    calc _ ≤ (16 * (δ₀ / (1 + Θ + W))) * W := mul_le_mul_of_nonneg_right (by linarith only [h_step_56180, h_step_44035]) h_step_30850
      _ ≤ 16 * 1 := by linarith only [hr, hδ1]
      _ ≤ 16 * (AuxStruct101.I * AuxStruct101.h) := by linarith only [mul_le_mul hI hh zero_le_one (by linarith only [hI] : (0 : ℝ) ≤ AuxStruct101.I)]
  have h_step_40963 : E * ∑ p ∈ R.aux_sym_4293, AuxStruct101.w.logCardDef_9 p.1 * aux_sym_2804 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894) +
      E * ∑ p ∈ R.finsetDef_14, AuxStruct101.w.logCardDef_9 p.1 * aux_sym_2804 (R.aux_sym_4493 X aux_sym_7894) ≤ 22 * AuxStruct101.I * AuxStruct101.h := by
    have h_step_31911 := mul_le_mul_of_nonneg_left h_step_31441 h_step_4308
    have h_step_43964 : E * W = 2 * (dist yp (R.auxDef_9476 X) * W) +
        2 * ((dist aux_sym_10926 (R.aux_sym_4146 X aux_sym_7894) + dist y2 ((AuxStruct101.x ^ 10).toNNReal • R.aux_sym_4354 X aux_sym_7894)) * W) +
        (dist p₁ (yp ⊞₂ aux_sym_10926) + dist p₂ (p₁ ⊞₂ y2)) * W := by rw [h_step_41183]; ring
    linarith only [h_step_31911, h_step_43964, aux_sym_1538, h_step_14114, h_step_26897]
  have hG : G = R.r' * AuxStruct101.a₀ * ∑ b, integralSumDef_3 (Real.log AuxStruct101.x) (AuxStruct101.aux_sym_7528 b) -
      AuxStruct101.a₀ / 2 * ∑ ν : Fin AuxStruct101.N, ∑ τ, ∫ u in (0 : ℝ)..Real.log AuxStruct101.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u) := by
    simp only [h_step_15761, Finset.sum_sub_distrib, ← Finset.mul_sum, hem]
  have hfin := SqrtNs2.aux_lem_324 hh hI h_step_28002.le hx ha₀ hμ h_step_50466 h_step_11283 h_step_10651 h_step_15223 h_step_3756 h_step_40963
  rw [hG] at hfin
  linarith only [hfin]

end IntegralGaloisNs2

end aux_sym_10207

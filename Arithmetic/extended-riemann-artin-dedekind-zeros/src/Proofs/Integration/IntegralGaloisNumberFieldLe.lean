module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Galois.GaloisNumberFieldRingHomLt
public import Proofs.Integration.IntegralGaloisNumberFieldLe7
public import Proofs.Galois.GaloisNumberFieldAlgHomLe21
public import Proofs.Galois.GaloisNumberFieldLogLe9
public import Proofs.Galois.GaloisNumberFieldAlgHomEq4
public import Proofs.Measure.MeasureIntegralGaloisLe5
public import Proofs.Galois.GaloisNumberFieldExpLe7
public import Proofs.Galois.GaloisNumberFieldAlgHomLe24
public import Proofs.Galois.GaloisNumberFieldIdealLe
public import Proofs.Galois.GaloisNumberFieldNnrealLe11

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs3196

theorem aux_decl_119 {ι κ : Type} [Fintype ι] (s : Finset κ) (aux_sym_7729 aux_sym_5237 aux_sym_4898 h_step_27940 aux_sym_4033 : ι → ℝ) (wt aux_sym_8653 : κ → ℝ)
    (idx aux_sym_6119 : κ → ι → ℝ) (I a₀ G n aux_sym_10140 f aux_sym_5151 aux_sym_2158 D aux_sym_3178 lq h_step_42968 h_step_4615 aux_sym_1247 aux_sym_6415 NE t : ℝ)
    (hI : (Fintype.card ι : ℝ) = I) (hI0 : 0 ≤ I) (ha₀ : 0 < a₀) (hG : 0 < G) (ht : 0 < t)
    (h_step_28002 : 0 ≤ h_step_4615) (h_step_55487 : 0 ≤ NE) (h_step_45233 : ∀ b, 0 ≤ aux_sym_5237 b) (hwt : ∀ p ∈ s, 0 ≤ wt p)
    (h_step_40890 : ∀ b, aux_sym_7729 b + aux_sym_5237 b * h_step_27940 b / G - aux_sym_2158 ≤ aux_sym_4033 b)
    (h_step_42243 : ∀ b, G * n * aux_sym_10140 - aux_sym_4898 b - G * n * f * aux_sym_5151 ≤ h_step_27940 b)
    (h_step_29987 : ∀ b, aux_sym_4033 b = ∑ p ∈ s, wt p * idx p b)
    (aux_sym_10493 : ∀ p ∈ s, ∀ b, a₀ * idx p b - aux_sym_8653 p ≤ aux_sym_6119 p b)
    (h_step_18966 : ∑ p ∈ s, wt p * ∑ b, aux_sym_6119 p b ≤
      D - aux_sym_3178 * a₀ * ∑ b, aux_sym_5237 b + h_step_4615 / 2 * a₀ * aux_sym_6415 + I * a₀ / (3 * t))
    (hr : lq - n * aux_sym_10140 - h_step_42968 - h_step_4615 ≤ aux_sym_3178) (aux_sym_5417 : h_step_42968 + h_step_4615 + n * f * aux_sym_5151 ≤ aux_sym_1247)
    (hce : aux_sym_2158 ≤ 1 / (3 * t)) (hfe : ∑ p ∈ s, wt p * aux_sym_8653 p ≤ a₀ / (3 * t)) (hsq : aux_sym_6415 ≤ G * NE) :
    ∑ b, aux_sym_7729 b ≤ D / a₀ - lq * ∑ b, aux_sym_5237 b + ∑ b, (aux_sym_5237 b * aux_sym_4898 b / G + aux_sym_1247 * aux_sym_5237 b) + G * h_step_4615 * NE + I / t := by
  have h_step_33548 : 0 ≤ ∑ b, aux_sym_5237 b := Finset.sum_nonneg fun b _ => h_step_45233 b
  have aux_sym_7858 : ∑ b, ∑ p ∈ s, wt p * aux_sym_6119 p b = ∑ p ∈ s, wt p * ∑ b, aux_sym_6119 p b := by
    rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  have hS1 : a₀ * ∑ b, aux_sym_4033 b ≤ ∑ p ∈ s, wt p * ∑ b, aux_sym_6119 p b + I * ∑ p ∈ s, wt p * aux_sym_8653 p := by
    have e1 : a₀ * ∑ b, aux_sym_4033 b = ∑ b, ∑ p ∈ s, wt p * (a₀ * idx p b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [h_step_29987 b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    have e2 : ∑ b, ∑ p ∈ s, wt p * (aux_sym_6119 p b + aux_sym_8653 p) =
        ∑ p ∈ s, wt p * ∑ b, aux_sym_6119 p b + I * ∑ p ∈ s, wt p * aux_sym_8653 p := by
      simp only [mul_add, Finset.sum_add_distrib, aux_sym_7858, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hI]
    rw [e1, ← e2]
    exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_left (by linarith [aux_sym_10493 p hp b]) (hwt p hp)
  have hS2 : a₀ * ∑ b, aux_sym_4033 b ≤ D - aux_sym_3178 * a₀ * ∑ b, aux_sym_5237 b + h_step_4615 / 2 * a₀ * aux_sym_6415 + 2 * (I * a₀ / (3 * t)) := by
    have h1 := mul_le_mul_of_nonneg_left hfe hI0
    have e : I * (a₀ / (3 * t)) = I * a₀ / (3 * t) := by ring
    linarith
  have aux_sym_6639 : ∑ b, aux_sym_4033 b ≤ D / a₀ - aux_sym_3178 * ∑ b, aux_sym_5237 b + h_step_4615 / 2 * aux_sym_6415 + 2 * (I / (3 * t)) := by
    refine le_of_mul_le_mul_left ?_ ha₀
    have e : a₀ * (D / a₀ - aux_sym_3178 * ∑ b, aux_sym_5237 b + h_step_4615 / 2 * aux_sym_6415 + 2 * (I / (3 * t))) =
        D - aux_sym_3178 * a₀ * ∑ b, aux_sym_5237 b + h_step_4615 / 2 * a₀ * aux_sym_6415 + 2 * (I * a₀ / (3 * t)) := by
      field_simp
    rw [e]
    exact hS2
  have h_step_26231 : ∀ b, aux_sym_7729 b ≤ aux_sym_4033 b - n * aux_sym_10140 * aux_sym_5237 b + aux_sym_5237 b * aux_sym_4898 b / G + n * f * aux_sym_5151 * aux_sym_5237 b + aux_sym_2158 := by
    intro b
    have h2 : aux_sym_5237 b * (G * n * aux_sym_10140 - aux_sym_4898 b - G * n * f * aux_sym_5151) ≤ aux_sym_5237 b * h_step_27940 b :=
      mul_le_mul_of_nonneg_left (h_step_42243 b) (h_step_45233 b)
    have h3 : aux_sym_5237 b * (G * n * aux_sym_10140 - aux_sym_4898 b - G * n * f * aux_sym_5151) / G ≤ aux_sym_5237 b * h_step_27940 b / G :=
      div_le_div_of_nonneg_right h2 hG.le
    have e : aux_sym_5237 b * (G * n * aux_sym_10140 - aux_sym_4898 b - G * n * f * aux_sym_5151) / G =
        n * aux_sym_10140 * aux_sym_5237 b - aux_sym_5237 b * aux_sym_4898 b / G - n * f * aux_sym_5151 * aux_sym_5237 b := by
      field_simp
    linarith [h_step_40890 b]
  have hsum : ∑ b, aux_sym_7729 b ≤ ∑ b, aux_sym_4033 b - n * aux_sym_10140 * ∑ b, aux_sym_5237 b + ∑ b, aux_sym_5237 b * aux_sym_4898 b / G +
      n * f * aux_sym_5151 * ∑ b, aux_sym_5237 b + I * aux_sym_2158 := by
    have h := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => h_step_26231 b
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hI] at h
    linarith
  have hr' : (lq - h_step_42968 - h_step_4615) * ∑ b, aux_sym_5237 b ≤ (aux_sym_3178 + n * aux_sym_10140) * ∑ b, aux_sym_5237 b :=
    mul_le_mul_of_nonneg_right (by linarith) h_step_33548
  have hl' : (h_step_42968 + h_step_4615 + n * f * aux_sym_5151) * ∑ b, aux_sym_5237 b ≤ aux_sym_1247 * ∑ b, aux_sym_5237 b := mul_le_mul_of_nonneg_right aux_sym_5417 h_step_33548
  have h_step_27828 : I * aux_sym_2158 ≤ I * (1 / (3 * t)) := mul_le_mul_of_nonneg_left hce hI0
  have h_step_12763 : h_step_4615 / 2 * aux_sym_6415 ≤ G * h_step_4615 * NE := by
    have h1 : h_step_4615 / 2 * aux_sym_6415 ≤ h_step_4615 / 2 * (G * NE) := mul_le_mul_of_nonneg_left hsq (by linarith)
    have h2 : 0 ≤ G * h_step_4615 * NE := by positivity
    nlinarith
  have e1 : ∑ b, (aux_sym_5237 b * aux_sym_4898 b / G + aux_sym_1247 * aux_sym_5237 b) = ∑ b, aux_sym_5237 b * aux_sym_4898 b / G + aux_sym_1247 * ∑ b, aux_sym_5237 b := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have e2 : I / t = 3 * (I * (1 / (3 * t))) := by
    field_simp
  have aux_sym_755 : 2 * (I / (3 * t)) = 2 * (I * (1 / (3 * t))) := by ring
  rw [e1]
  linarith

open Classical in
theorem aux_lem_25677 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B} {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ}
    (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105) (U : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) :
    integralPrimeExpDef_2 (idealAlgHomPrimeDef L) K₀ ((R.q₀ : ℝ) ^ 2) U f f =
      ∑ p ∈ R.aux_sym_4293, AuxStruct101.w.logCardDef_9 p.1 * integralExpLogDef (p.1.1.P : ℕ) (R.L' p).aux_sym_2504 ((R.q₀ : ℝ) ^ 2) U f := by
  rw [prime_log_lt_lem_2, R.prime_log_lt_of_alg_hom_lem (fun P c => integralExpLogDef P c ((R.q₀ : ℝ) ^ 2) U f)]
  have hfl : ⌊(R.q₀ : ℝ) ^ 2⌋₊ = R.q₀ ^ 2 := by
    rw [← Nat.cast_pow, Nat.floor_natCast]
  rw [hfl]

end AuxNs3196

open Classical in
theorem AuxNs3715.aux_decl_21 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) (hR : galoisNumberFieldExpDef L) (hC : AuxNs4586 (idealAlgHomPrimeDef L)) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
      ∑ b, integralPrimeLogDef_2 (idealAlgHomPrimeDef L) K₀ (Real.log AuxStruct101.x) (aux_sym_8317 L AuxStruct101.η AuxStruct101.aux_sym_7739 AuxStruct101.start AuxStruct101.ψ b) ≤
        AuxStruct101.D / (AuxStruct101.h * AuxStruct101.x) - Real.log AuxStruct101.q * ∑ b, integralSumDef_3 (Real.log AuxStruct101.x) (aux_sym_8317 L AuxStruct101.η AuxStruct101.aux_sym_7739 AuxStruct101.start AuxStruct101.ψ b) +
          ∑ b, (integralSumDef_3 (Real.log AuxStruct101.x) (aux_sym_8317 L AuxStruct101.η AuxStruct101.aux_sym_7739 AuxStruct101.start AuxStruct101.ψ b) *
              aux_sym_127 (Real.log AuxStruct101.x) (aux_sym_8317 L AuxStruct101.η AuxStruct101.aux_sym_7739 AuxStruct101.start AuxStruct101.ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log AuxStruct101.x ^ 2 * integralSumDef_3 (Real.log AuxStruct101.x) (aux_sym_8317 L AuxStruct101.η AuxStruct101.aux_sym_7739 AuxStruct101.start AuxStruct101.ψ b)) +
          Fintype.card (L ≃ₐ[ℚ] L) * Real.log Q *
            ∑ ν, (AuxStruct101.num ν : ℝ) ^ 2 * Real.exp (-((AuxStruct101.start ν : ℝ) * AuxStruct101.η)) + AuxStruct101.I / Real.sqrt AuxStruct101.x := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hc₁⟩ := AuxNs3715.aux_decl_17 hH hR β₀ A a K₀ Q cH
  obtain ⟨c₂, hc₂⟩ := AuxNs3715.aux_lem_53 (L := L) β₀ A a K₀ Q cH
  obtain ⟨C, hCK⟩ := hC K₀
  refine ⟨max c₁ c₂, fun h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₁ h_step_22687 (le_of_max_le_left h_step_21470) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₂, hx₂⟩ := hc₂ h_step_22687 (le_of_max_le_right h_step_21470) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₃, hx₃⟩ := AuxNs3196.log_lem_12 (L := L) β₀ A a K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 c B
  obtain ⟨x₄, h_step_11152⟩ := AuxNs3196.alg_hom_exp_le_lem_5 (L := L) β₀ A a K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 c B C
  obtain ⟨x₅, h_step_39124⟩ := AuxNs3196.alg_hom_sqrt_le_lem (L := L) β₀ A a K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 c B
  refine ⟨max (max x₁ x₂) (max (max x₃ x₄) (max x₅ 2)), fun AuxStruct101 R hx => ?_⟩
  have hxa : max x₁ x₂ ≤ AuxStruct101.x := le_trans (le_max_left _ _) hx
  have hxb : max (max x₃ x₄) (max x₅ 2) ≤ AuxStruct101.x := le_trans (le_max_right _ _) hx
  have hx1 : x₁ ≤ AuxStruct101.x := le_trans (le_max_left _ _) hxa
  have hx2 : x₂ ≤ AuxStruct101.x := le_trans (le_max_right _ _) hxa
  have hx3 : x₃ ≤ AuxStruct101.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxb
  have h_step_28230 : x₄ ≤ AuxStruct101.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxb
  have h_step_13333 : x₅ ≤ AuxStruct101.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxb
  have h_step_11657 : (2 : ℝ) ≤ AuxStruct101.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxb
  have aux_sym_446 := hx₁ AuxStruct101 R hx1
  obtain ⟨aux_sym_10493, -⟩ := hx₂ AuxStruct101 R hx2
  have aux_sym_5417 := hx₃ AuxStruct101 R hx3
  have hce := h_step_11152 AuxStruct101 R h_step_28230
  have hfe := h_step_39124 AuxStruct101 R h_step_13333
  have h_step_52486 : (1 : ℝ) ≤ AuxStruct101.x := by linarith
  have hxpos : 0 < AuxStruct101.x := by linarith
  have hT : (1 : ℝ) ≤ AuxStruct101.sc.T := by linarith [AuxStruct101.sc.aux_sym_5686]
  have h_step_13241 : (1 : ℝ) ≤ AuxStruct101.sc.T ^ c := one_le_pow₀ hT
  have hh : (1 : ℝ) ≤ AuxStruct101.h := le_trans h_step_13241 AuxStruct101.aux_sym_4392.fld_2143
  have ha₀ : 0 < AuxStruct101.a₀ := by
    show 0 < AuxStruct101.h * AuxStruct101.x
    exact mul_pos (by linarith) hxpos
  have hlo : 1 ≤ AuxStruct101.sc.lo :=
    le_trans (one_le_pow₀ (by nlinarith)) AuxStruct101.aux_sym_4392.aux_sym_4805
  have hη : 0 < AuxStruct101.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) AuxStruct101.fld_2507
  have h_step_20624 : 0 < R.aux_sym_3124 := div_pos hη (by exact_mod_cast R.fld_972)
  have hE : (1 : ℝ) < (a + 12) * cH + 10 * (a + 8) := by
    have : (1 : ℝ) ≤ cH := by exact_mod_cast R.fld_471
    nlinarith [R.fld_404]
  have hxq : AuxStruct101.x < R.q₀ := by
    calc AuxStruct101.x = AuxStruct101.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < AuxStruct101.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) hE
      _ ≤ R.q₀ := R.fld_986
  have h_step_40477 : Real.log AuxStruct101.x < Real.log R.q₀ := Real.log_lt_log hxpos hxq
  have hq₀ : (0 : ℝ) < R.q₀ := by exact_mod_cast R.prime_fld_3.pos
  have aux_sym_5944 : Real.exp (2 * Real.log R.q₀) ≤ (R.q₀ : ℝ) ^ 2 := by
    rw [show 2 * Real.log R.q₀ = Real.log ((R.q₀ : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (by positivity)]
  have h_step_45126 : ∀ c p, 0 ≤ idealAlgHomPrimeDef L c p := by
    intro c p
    unfold idealAlgHomPrimeDef
    split_ifs <;> positivity
  have hF := fun b => AuxNs3196.log_eq_zero_lem_9 R h_step_52486 b
  have h_step_45233 : ∀ b, 0 ≤ integralSumDef_3 (Real.log AuxStruct101.x) (AuxStruct101.aux_sym_7528 b) := fun b =>
    Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg (Real.log_nonneg h_step_52486)
      fun u _ => mul_nonneg ((hF b).1 τ u) (Real.exp_pos _).le
  have hwt : ∀ p ∈ R.aux_sym_4293, 0 ≤ AuxStruct101.w.logCardDef_9 p.1 := fun p _ => by
    show 0 ≤ Real.log (p.1.1.P : ℕ) / Fintype.card AuxStruct101.w.D
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hsq : (∑ ν : Fin AuxStruct101.N, ∑ τ, ∫ u in (0 : ℝ)..Real.log AuxStruct101.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) ≤
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ∑ ν, (AuxStruct101.num ν : ℝ) ^ 2 * Real.exp (-((AuxStruct101.start ν : ℝ) * AuxStruct101.η)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ν _ => ?_
    calc (∑ τ, ∫ u in (0 : ℝ)..Real.log AuxStruct101.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) ≤
          ∑ h_step_19962 : L ≃ₐ[ℚ] L, (AuxStruct101.num ν : ℝ) ^ 2 * Real.exp (-((AuxStruct101.start ν : ℝ) * AuxStruct101.η)) :=
          Finset.sum_le_sum fun τ _ => AuxNs3196.integral_exp_le_of_alg_hom_lem h_step_52486 ν τ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have key := AuxNs3196.aux_decl_119 (ι := Fin AuxStruct101.I) (κ := R.supp) R.aux_sym_4293
    (fun b => integralPrimeLogDef_2 (idealAlgHomPrimeDef L) K₀ (Real.log AuxStruct101.x) (AuxStruct101.aux_sym_7528 b))
    (fun b => integralSumDef_3 (Real.log AuxStruct101.x) (AuxStruct101.aux_sym_7528 b)) (fun b => aux_sym_127 (Real.log AuxStruct101.x) (AuxStruct101.aux_sym_7528 b))
    (fun b => ∑ τ, ∫ u in Real.log R.q₀..2 * Real.log R.q₀, aux_sym_287 R.aux_sym_3124 (Real.log R.q₀) AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 b) τ u)
    (fun b => integralPrimeExpDef_2 (idealAlgHomPrimeDef L) K₀ ((R.q₀ : ℝ) ^ 2) (2 * Real.log R.q₀) (R.algHomDef_146 b) (R.algHomDef_146 b))
    (fun p => AuxStruct101.w.logCardDef_9 p.1)
    (fun p => 8 * Fintype.card (L ≃ₐ[ℚ] L) * (AuxStruct101.sc.n : ℝ) ^ 2 * (R.L' p).expDef_32 ((R.L' p).aux_sym_7328 - (R.L' p).m₁) /
        (R.L' p).P * ((((⌈AuxStruct101.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).auxDef_5233 + 1 / (((R.L' p).N₁ : ℝ) - 1)))
    (fun p b => integralExpLogDef (p.1.1.P : ℕ) (R.L' p).aux_sym_2504 ((R.q₀ : ℝ) ^ 2) (2 * Real.log R.q₀) (R.algHomDef_146 b))
    (fun p b => (R.L' p).AuxStruct7 (R.finsetSumDef_23 p.1 p.2 b))
    (AuxStruct101.I : ℝ) AuxStruct101.a₀ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) (AuxStruct101.sc.n : ℝ) (Real.log R.q₀) R.aux_sym_3124
    (((AuxStruct101.K + 2 : ℕ) : ℝ) + 4)
    (2 * |C| * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (AuxStruct101.sc.n : ℝ) ^ 2 * (((AuxStruct101.K + 2 : ℕ) : ℝ) + 1) *
      Real.log R.q₀ * Real.exp (-(Real.log R.q₀ - Real.log AuxStruct101.x) / 10))
    AuxStruct101.D (R.r' * Real.log Q) (Real.log AuxStruct101.q) (3 * Real.log AuxStruct101.sc.lo) (Real.log Q) (Real.log AuxStruct101.x ^ 2)
    (∑ ν : Fin AuxStruct101.N, ∑ τ, ∫ u in (0 : ℝ)..Real.log AuxStruct101.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u))
    (∑ ν, (AuxStruct101.num ν : ℝ) ^ 2 * Real.exp (-((AuxStruct101.start ν : ℝ) * AuxStruct101.η))) (Real.sqrt AuxStruct101.x)
    (by simp) (Nat.cast_nonneg _) ha₀ (by exact_mod_cast Fintype.card_pos)
    (Real.sqrt_pos.mpr hxpos) (Real.log_natCast_nonneg Q)
    (Finset.sum_nonneg fun ν _ => by positivity) h_step_45233 hwt
    (fun b => by
      obtain ⟨h0, hn, hs, hst, hj⟩ := hF b
      exact integral_exp_le_lem_3 (idealAlgHomPrimeDef L) h_step_45126 K₀ C hCK h_step_20624 (Real.log_nonneg h_step_52486) h_step_40477 aux_sym_5944 (AuxStruct101.aux_sym_7528 b)
        (aux_sym_287 R.aux_sym_3124 (Real.log R.q₀) AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 b)) h0 hn hs hst hj (aux_le_lem_9118 hn) (aux_le_lem_3155 h0)
        (fun τ u hu => aux_eq_zero_lem_1550 h_step_20624 τ hu) (fun τ => aux_lem_8756 h_step_20624 τ))
    (fun b => by
      obtain ⟨h0, hn, hs, hst, hj⟩ := hF b
      exact integral_card_le_lem_4 h_step_20624 (Real.log_nonneg h_step_52486) h_step_40477.le h0 hn hs hst hj)
    (fun b => AuxNs3196.aux_lem_25677 R _ _)
    (fun p _ b => by
      have h := AuxNs3964.alg_hom_card_le_lem_12 (aux_sym_10493 p b) ((R.q₀ : ℝ) ^ 2) (2 * Real.log R.q₀)
      have hsum : (∑ k : {k : R.AuxStruct203 // R.auxDef_8728 k = b}, R.S k.1) = R.algHomDef_146 b := by
        funext τ u
        simp only [Finset.sum_apply]
        exact AuxNs3196.sum_eq_of_alg_hom_lem_7 R h_step_52486 b τ u
      have hfb : (fun τ j => ∑ k : {k : R.AuxStruct203 // R.auxDef_8728 k = b}, (R.L' p).flat AuxStruct101.a₀ (R.S k.1) τ j) =
          R.finsetSumDef_23 p.1 p.2 b := by
        funext τ j
        exact (Finset.sum_subtype (Finset.univ.filter fun k => R.auxDef_8728 k = b) (fun k => by simp)
          (fun k => (R.L' p).flat AuxStruct101.a₀ (R.S k) τ j)).symm
      rw [hsum, hfb] at h
      exact h)
    aux_sym_446 (R.log_le_lem_15 hlo) aux_sym_5417 hce hfe hsq
  exact key

open Classical in
theorem aux_sym_2318.alg_hom_exp_le_lem_6 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (hI : AuxStruct101.I = 0) (K₀ : ℕ)
    (C : ℝ) :
    ∑ b, integralPrimeLogDef_2 (idealAlgHomPrimeDef L) K₀ (Real.log AuxStruct101.x) (aux_sym_8317 L AuxStruct101.η AuxStruct101.aux_sym_7739 AuxStruct101.start AuxStruct101.ψ b) ≤
      AuxStruct101.D / (AuxStruct101.h * AuxStruct101.x) - Real.log AuxStruct101.q * ∑ b, integralSumDef_3 (Real.log AuxStruct101.x) (aux_sym_8317 L AuxStruct101.η AuxStruct101.aux_sym_7739 AuxStruct101.start AuxStruct101.ψ b) +
        ∑ b, (integralSumDef_3 (Real.log AuxStruct101.x) (aux_sym_8317 L AuxStruct101.η AuxStruct101.aux_sym_7739 AuxStruct101.start AuxStruct101.ψ b) *
            aux_sym_127 (Real.log AuxStruct101.x) (aux_sym_8317 L AuxStruct101.η AuxStruct101.aux_sym_7739 AuxStruct101.start AuxStruct101.ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
          Real.log AuxStruct101.x ^ 2 * integralSumDef_3 (Real.log AuxStruct101.x) (aux_sym_8317 L AuxStruct101.η AuxStruct101.aux_sym_7739 AuxStruct101.start AuxStruct101.ψ b)) +
        C * ∑ ν, (AuxStruct101.num ν : ℝ) ^ 2 * Real.exp (-((AuxStruct101.start ν : ℝ) * AuxStruct101.η)) + AuxStruct101.I / Real.sqrt AuxStruct101.x := by
  have hN : AuxStruct101.N = 0 := by
    by_contra h
    have := (AuxStruct101.aux_sym_7739 ⟨0, Nat.pos_of_ne_zero h⟩).isLt
    omega
  haveI : IsEmpty (Fin AuxStruct101.I) := by rw [hI]; infer_instance
  haveI : IsEmpty (Fin AuxStruct101.N) := by rw [hN]; infer_instance
  have hD := AuxNs3196.aux_sym_3481 hN
  have hT : (1 : ℝ) ≤ AuxStruct101.sc.T := by linarith [AuxStruct101.sc.aux_sym_5686]
  have hh : (1 : ℝ) ≤ AuxStruct101.h := le_trans (one_le_pow₀ hT) AuxStruct101.aux_sym_4392.fld_2143
  have hx : 0 < AuxStruct101.x := by
    have h1 := AuxStruct101.sc.aux_sym_1418
    rw [AuxStruct101.aux_sym_4392.n_eq] at h1
    exact Nat.ceil_pos.mp h1
  simp only [Finset.univ_eq_empty, Finset.sum_empty, hI, Nat.cast_zero, zero_div, mul_zero, sub_zero,
    add_zero]
  exact div_nonneg hD (by positivity)

end aux_sym_10207

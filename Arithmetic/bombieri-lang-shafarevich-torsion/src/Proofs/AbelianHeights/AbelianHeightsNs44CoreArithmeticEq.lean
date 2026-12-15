import Proofs.CoreArithmetic.CoreArithmeticNs1056CoreArithmeticEq
import Proofs.ArtinGalois.RelativeFormArtinGaloisExists
import Proofs.AbelianHeights.RelativeFormConvexMeasureNs1172
import Proofs.AbelianHeights.CoreArithmeticNs2522SumEqMatrix
import Proofs.CoreArithmetic.AbelianSettingCoreArithmeticEq

namespace Arithmetic2.CoreArithmeticNs1306.AbelianHeightsNs44
open Arithmetic2.AbelianHeights Arithmetic2.AbelianHeights.Neron Arithmetic2.AbelianHeights.RelativeForm Arithmetic2.V.EffectiveForm Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232 Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256 Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1452
open CoreArithmeticNs2522 CoreArithmeticNs2522.RelativeForm NumberField Module
open scoped Nat

open CoreArithmeticNs1056 in
theorem core_arithmetic_eq_lem_13762 : RelativeForm.CoreArithmeticStruct526 := ⟨core_arithmetic_eq_lem_24, core_arithmetic_eq_lem_14234, core_arithmetic_eq_lem_20940, core_arithmetic_eq_lem_17700, core_arithmetic_eq_lem_4442, core_arithmetic_eq_lem_272,
  core_arithmetic_eq_lem_14186, core_arithmetic_eq_lem_2864, core_arithmetic_eq_lem_23992, core_arithmetic_eq_lem_9824, core_arithmetic_eq_lem_972, core_arithmetic_eq_lem_14846, _, _, CoreArithmeticNs1780.core_arithmetic_eq_lem_25788⟩

private theorem discr_log_abs_le_lem_36 (K : Type) [Field K] [NumberField K] : 0 ≤ Real.log |(discr K : ℝ)| := by
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg _

theorem abelian_heights_eq_lem_3042 (G M : ℕ) (M₀ : M ≠ 0) (hM : (ack 9 (G + 5))! ∣ M) : CoreArithmeticNs1016 G M fun d => ack 23 (G + M + d + 5) := by
  intro L _ _ z
  obtain ⟨y, hy, e⟩ := z.log_height_exists_lem_2 M₀
  have h := (core_arithmetic_eq_lem_6986 G 0).2 M (Nat.pos_of_ne_zero M₀) hM z.Ω z.absDef_314 L z.i y hy
  have le : ((G + 2 : ℕ) : ℝ) ≤ ack 23 (G + M + finrank ℚ L + 5) :=
    Nat.cast_le.2 (le_trans (by omega) (lt_ack_right _ _).le)
  have D₀ := discr_log_abs_le_lem_36 L
  simp only [add_zero, Nat.cast_zero, zero_add, div_one, e] at h
  push_cast at le
  nlinarith [mul_le_mul_of_nonneg_right le D₀, Height.logHeight_nonneg z.y, mul_nonneg G.cast_nonneg D₀]

private theorem abelian_heights_le_lem_322 {H M₀ C : ℕ → ℕ} (h : CoreArithmeticNs3170 H) (hM : ∀ t, M₀ t ≤ H t) (hC : ∀ t, C t ≤ H t) (g d : ℕ) :
    g * ((abelianHeightsDef_712 (fun G => (M₀ G)!) C g d + 7) * abelianHeightsDef_712 (fun G => (M₀ G)!) C g d) ≤ H^[200] (g + d) := by
  have hg : g ≤ H^[0] (g + d) := show g ≤ g + d by omega
  have hd : d ≤ H^[0] (g + d) := show d ≤ g + d by omega
  have hδ : wittSubspaceDef_174 (8 * g) 4 ≤ H^[20] (g + d) := by
    unfold wittSubspaceDef_174
    repeat' with_reducible first
      | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8
      | apply h.artin_galois_le_of_nat_deg_lem
  have hc : abelianHeightsDef_712 (fun G => (M₀ G)!) C g d ≤ H^[190] (g + d) := by
    have hL : abelianHeightsDef_208 (fun G => (M₀ G)!) (8 * g) ≤ H^[40] (g + d) := by
      unfold abelianHeightsDef_208
      repeat' with_reducible first
        | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply combinatorics_graph_eq_lem_408 h hM
        | apply h.tensor_liouville_le_lem_8 | apply h.core_arithmetic_le_lem_62
    unfold abelianHeightsDef_712
    generalize abelianHeightsDef_208 _ _ = M at hL
    have hD : d * coreArithmeticDef_2762 (8 * g) 1 M ≤ H^[80] (g + d) := by
      unfold coreArithmeticDef_2762
      repeat' with_reducible first
        | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem
        | apply h.core_arithmetic_le_lem_62
    unfold abelianHeightsDef_440 ArtinGaloisNs2628.IsPrimeSpectrumIdealFinrankLePred2
    generalize d * coreArithmeticDef_2762 (8 * g) 1 M = D at hD
    generalize wittSubspaceDef_174 (8 * g) 4 = δ at hδ
    dsimp only
    repeat' with_reducible first
      | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply combinatorics_graph_eq_lem_408 h hC
      | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem | apply h.core_arithmetic_le_lem_62
  generalize abelianHeightsDef_712 _ C g d = c at hc
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem abelian_heights_prop_lem_12 {K : Type} [Field K] [NumberField K] {A : AbelianHeights.AbelianVariety K} {m H H'}
    (h : WittSubspaceNs884 K A m H) (le : H ≤ H') : WittSubspaceNs884 K A m H' :=
  ⟨h.1.imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans le⟩, fun 𝒩 n => (h.2 𝒩 n).imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans le⟩⟩

theorem abelian_heights_eq_lem_1326 (sum_ne_zero_of_abs_lem : IsArtinGaloisEqPred266) (cover : IsMonoNeZeroPred) : IsArtinGaloisEqPred140 fun g d => ack 26 (g + d + 5) := by
  intro K _ A S good m hm H schemes_curves_eq_lem_248
  refine abelian_heights_prop_lem_12 (sum_ne_zero_of_abs_lem _ (cover core_arithmetic_eq_lem_13762.core_arithmetic_eq_lem_4442 _ (fun t => ack 23 (t + 5))
    (fun _ _ k => ack_mono_right 23 (Nat.add_le_add_right k 5)) (fun _ => Nat.factorial_ne_zero _) abelian_heights_eq_lem_3042)
      K A S good m hm H schemes_curves_eq_lem_248) (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) ?_))
  · exact ((core_arithmetic_le_lem_6598 (m := 24) (by omega) (abelian_heights_le_lem_322 (M₀ := fun G => ack 9 (G + 5)) (core_arithmetic_le_lem_4616 (by omega))
      (fun t => (ack_mono_left _ (by omega)).trans (norm_le_of_sum_lem_22 (m := 23) (by omega) t))
      (norm_le_of_sum_lem_22 (m := 23) (by omega)) _ _) (by omega)).trans (abs_le_lem_322 25 5 _)).trans_eq
        (congrArg _ (add_comm _ _))
  · exact add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _))
      (discr_log_abs_le_lem_36 K)

theorem abelian_heights_eq_lem_1164 (sum_ne_zero_of_abs_lem : IsArtinGaloisEqPred140 fun g d => ack 26 (g + d + 5)) :
    IsArtinGaloisEqPred1912 fun g d => 3 * ack 28 (g + d + 5) := by
  intro K _ A S good m hm
  refine abelian_heights_prop_lem_12 (sum_ne_zero_of_abs_lem K A S good m hm _ (CoreArithmeticNs1780.core_arithmetic_eq_lem_16748 0 K A S good m hm)) ?_
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| :=
    add_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (discr_log_abs_le_lem_36 K)
  have d₁ : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have le := div_le_self s₀ d₁
  have low := div_nonneg s₀ (zero_le_one.trans d₁)
  have c₁ : ((A.dim + 2 : ℕ) : ℝ) ≤ ack 28 (A.dim + finrank ℚ K + 5) :=
    Nat.cast_le.2 (le_trans (by omega) (lt_ack_right _ _).le)
  have c₂ : (ack 26 (A.dim + finrank ℚ K + 5) : ℝ) ≤ ack 28 (A.dim + finrank ℚ K + 5) :=
    Nat.cast_le.2 (ack_mono_left _ (by omega))
  simp only [add_zero, Nat.cast_zero, zero_add, div_one, add_assoc (1 : ℝ)]
  push_cast at c₁ ⊢
  generalize (_ + Real.log _) / (finrank ℚ K : ℝ) = t at le low
  generalize _ + Real.log _ = s at s₀ le
  nlinarith [mul_le_mul c₁ le low (by positivity), mul_le_mul_of_nonneg_right c₂ s₀, Nat.cast_nonneg (α := ℝ) A.dim,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) A.dim) low]

end Arithmetic2.CoreArithmeticNs1306.AbelianHeightsNs44

namespace AbelianSetting
open NumberField Module AbelianVariety Arithmetic2.AbelianHeights.RelativeForm Arithmetic2.CoreArithmeticNs1306.AbelianHeightsNs44

def IsDiscrLogAbsNeZeroPred (c : ℕ → ℕ → ℕ) : Prop := ArtinGaloisStruct670 c fun {K _ A} P q C => A.primeSpectrumDef_2 ≠ 0 → IsDense (submoduleDef_120 P) →
  1 ≤ C * q ∧ ∀ m, m.Regular2 → WittSubspaceNs884 K A.IsSchemesCurvesEqPred364 m (C * (1 + Real.log |(discr K : ℝ)|) * q)

theorem abelian_heights_eq_lem_1696 {c C : ℕ → ℕ → ℕ} (schemes_curves_prop_lem_1272 : IsIdealNormIdealLogExistsPred c) (h : IsArtinGaloisEqPred1912 C) :
    IsDiscrLogAbsNeZeroPred fun g d => (C g d + 1) * c g d := by
  intro K _ A m X P q hq g₀ dense
  obtain ⟨S, good, sum⟩ := schemes_curves_prop_lem_1272 K A m X P q hq g₀ dense
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have D₀ : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have C₀ := Nat.cast_nonneg (α := ℝ) (C A.primeSpectrumDef_2 (finrank ℚ K))
  refine ⟨?_, fun f hf => abelian_heights_prop_lem_12 (h K A.IsSchemesCurvesEqPred364 S (fun w hw => (good w hw).IsSchemesCurvesEqPred364) f hf) ?_⟩
  · push_cast
    nlinarith
  · change (C A.primeSpectrumDef_2 _ : ℝ) * _ ≤ _
    push_cast
    generalize ∑ w ∈ S, Real.log _ = s at s₀ sum
    generalize Real.log _ = D at D₀
    have key : 1 + s + D ≤ (1 + D) * (c A.primeSpectrumDef_2 (finrank ℚ K) * q) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left key C₀]

end AbelianSetting

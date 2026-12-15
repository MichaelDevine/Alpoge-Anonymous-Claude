module
public import Proofs.WittSubspace.IntegralPrimeNcardAbs
public import Proofs.CoreArithmetic.IntegralCoreArithmetic2220

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128 Corollaries.Curves

theorem artin_galois_prop_of_finrank_lem_4 (matrixDef_584 : WittSubspaceStruct194) (sum : IsFinPlaceFinrankNcardExistsPred) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G)
    (facts : DiscrFinrankLogStruct6 G) (fibre : IsWittSubspaceLePred134 G) (d H : ℕ) {K : Type} [Field K] [NumberField K]
    (a b c : K) (S : Set K) (T : Set (K × K)) (W : ℝ) (hd : finrank ℚ K ≤ d) (hc : c ≠ 0) (h_le_hyp_11060 : ht c ≤ H)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hS : IntermediateField.adjoin ℚ S = ⊤) (hW : 0 ≤ W)
    (h_mem_hyp_1024 : ∀ z ∈ S, ht z ≤ 10100 * (1 + W) + H) (hab : ht a + ht b ≤ 10100 * (1 + W))
    (hT : ∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ W ≤ logHeightFinrankDef_6 a b p.1 ∧ ∀ w : FinitePlace K, w 6 = 1 →
      w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) :
    T.encard ≤ coreArithmeticDef_2220 G d H := by
  obtain ⟨hmono, h_eq_hyp_696⟩ := hG
  obtain ⟨hdisc, h_step_hyp_18574⟩ := facts K
  set k : ℕ := 40400 * (G d + 1) with hk
  set g : ℕ := 10 ^ 4 * (k + 1) with hg
  set B : ℕ := 25 + 6 * H + 4 * G g with hB
  set AbelianHeightsNs490 : ℕ := G d * (1 + 10100 * (1 + B) + H) with h_eq_hyp_8532
  set box : ℕ := 100 * (1 + 10100 * (1 + B) + (10100 * (1 + B) + H + 2 * AbelianHeightsNs490 + 2 * G g + 10)) with prod_prop_lem
  have hbound : coreArithmeticDef_2220 G d H = 2 * G g + 20 + G (d + box) ^ 2 := rfl
  rw [hbound]
  set d' := finrank ℚ K
  set D : ℝ := Real.log |(discr K : ℝ)|
  have core_arithmetic_eq_lem_4152 : ∀ x : K, 0 ≤ ht x := fun x => div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have hD0 : 0 ≤ D := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have h_le_hyp_6002 : d < G d := by
    have h1 : d + 2 ≤ (d + 2) ^ (d + 2) := Nat.le_self_pow (by omega) _
    have h2 := h_eq_hyp_696 d
    omega
  have h_lt_hyp_224 : k ≤ g := by
    have h4 : (10 : ℕ) ^ 4 = 10000 := by norm_num
    rw [hg, h4]
    omega
  have hQ : d' ≤ g := by omega
  have h_diff_hyp_4 : (0 : ℝ) ≤ G d := Nat.cast_nonneg _
  have h_le_hyp_5318 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have h_ne_zero_hyp_280 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have h_le_hyp_14672 : (k : ℝ) + 1 = 40400 * ((G d : ℝ) + 1) + 1 := by rw [hk]; push_cast; ring
  have h_eq_hyp_9244 : (g : ℝ) + 1 = 10 ^ 4 * ((k : ℝ) + 1) + 1 := by rw [hg]; push_cast; ring
  have h_le_hyp_9122 : ((G d' : ℕ) : ℝ) ≤ G d := Nat.cast_le.mpr (hmono hd)
  have h_step_hyp_61424 : (0 : ℝ) ≤ 10100 * (1 + W) + H := by positivity
  have hDX : D ≤ G d * (1 + (10100 * (1 + W) + H)) :=
    (hdisc S _ hS h_step_hyp_61424 h_mem_hyp_1024).trans (mul_le_mul_of_nonneg_right h_le_hyp_9122 (by linarith))
  have h_step_hyp_45116 : ∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace K, w 6 = 1 → w c = 1 → w a ≤ 1 →
      w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1 := fun p hp => ⟨(hT p hp).1, (hT p hp).2.2⟩
  have h_lt_hyp_1852 : ∀ T' ⊆ T, ((2 * G g + 20 : ℕ) : ℕ∞) < T'.encard → ∃ p ∈ T', logHeightFinrankDef_6 a b p.1 ≤
      (ht a + ht b + ht c) / ((k : ℝ) + 1) + 2 * max 0 (D / ((g : ℝ) + 1) + G g) + 10 :=
    fun T' hsub hlt => sum G (fun e f => f ≤ e) (fun e _ L => L / (e + 1) + G e) fibre k K a b c T' hQ hc hΔ
      (fun p hp => h_step_hyp_45116 p (hsub hp)) hlt
  clear_value box AbelianHeightsNs490 B g k D
  rcases le_or_gt T.encard ((2 * G g + 20 : ℕ) : ℕ∞) with h1 | h1
  · exact h1.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  obtain ⟨p, hp, hwp⟩ := h_lt_hyp_1852 T subset_rfl h1
  have val_fld_3716 : W ≤ logHeightFinrankDef_6 a b p.1 := (hT p hp).2.1
  have h_le_hyp_13732 : (40400 : ℝ) ≤ (k : ℝ) + 1 := by rw [h_le_hyp_14672]; nlinarith
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hA1 : (ht a + ht b + ht c) / ((k : ℝ) + 1) ≤ (1 + W) / 4 + H := by
    rw [div_le_iff₀ (by linarith)]
    have e1 : (1 + W) / 4 * 40400 ≤ (1 + W) / 4 * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left h_le_hyp_13732 (by linarith)
    have e2 : (H : ℝ) * 1 ≤ H * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left schemes_curves_mem_lem_272 h_ne_zero_hyp_280
    nlinarith
  have h_step_hyp_13594 : 404000000 * ((G d : ℝ) + 1) ≤ (g : ℝ) + 1 := by rw [h_eq_hyp_9244, h_le_hyp_14672]; nlinarith
  have hA2 : D / ((g : ℝ) + 1) ≤ (1 + W) / 8 + 1 + H := by
    rw [div_le_iff₀ (by linarith)]
    have e1 : ((1 + W) / 8 + 1 + H) * (404000000 * ((G d : ℝ) + 1)) ≤ ((1 + W) / 8 + 1 + H) * ((g : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left h_step_hyp_13594 (by linarith)
    nlinarith [mul_nonneg h_diff_hyp_4 hW, mul_nonneg h_diff_hyp_4 h_ne_zero_hyp_280]
  have hmax : max 0 (D / ((g : ℝ) + 1) + G g) ≤ (1 + W) / 8 + 1 + H + G g :=
    max_le (by linarith) (by linarith)
  have h_discr_finrank_eq_hyp_2 : ((B : ℕ) : ℝ) = 25 + 6 * H + 4 * G g := by rw [hB]; push_cast; ring
  have h_step_hyp_11080 : W ≤ B := by rw [h_discr_finrank_eq_hyp_2]; linarith
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have h_eq_hyp_8546 : ((AbelianHeightsNs490 : ℕ) : ℝ) = G d * (1 + 10100 * (1 + (B : ℝ)) + H) := by rw [h_eq_hyp_8532]; push_cast; ring
  have h_le_hyp_3462 : D ≤ AbelianHeightsNs490 := by
    rw [h_eq_hyp_8546]
    refine hDX.trans (mul_le_mul_of_nonneg_left ?_ h_diff_hyp_4)
    linarith
  have h_le_hyp_10576 : ht a + ht b ≤ 10100 * (1 + (B : ℝ)) := hab.trans (by linarith)
  set B₂ : ℝ := 10100 * (1 + (B : ℝ)) + H + 2 * AbelianHeightsNs490 + 2 * G g + 10 with hB₂
  set T₂ : Set (K × K) := {q ∈ T | B₂ < logHeightFinrankDef_6 a b q.1}
  have h_ncard_le_hyp : T₂.encard ≤ ((2 * G g + 20 : ℕ) : ℕ∞) := by
    by_contra hlt
    obtain ⟨q, hq, hwq⟩ := h_lt_hyp_1852 T₂ (fun q hq => hq.1) (not_le.mp hlt)
    have e1 : (ht a + ht b + ht c) / ((k : ℝ) + 1) ≤ ht a + ht b + ht c :=
      div_le_self (by linarith [core_arithmetic_eq_lem_4152 a, core_arithmetic_eq_lem_4152 b, core_arithmetic_eq_lem_4152 c]) schemes_curves_mem_lem_272
    have e2 : D / ((g : ℝ) + 1) ≤ D := div_le_self hD0 (by linarith)
    have matrix_linear_eq_lem_9940 : max 0 (D / ((g : ℝ) + 1) + G g) ≤ AbelianHeightsNs490 + G g := max_le (by positivity) (by linarith)
    have matrix_linear_eq_lem_662 := hq.2
    linarith
  have h_eq_hyp_4838 : ((box : ℕ) : ℝ) = 100 * (1 + 10100 * (1 + (B : ℝ)) + B₂) := by
    rw [prod_prop_lem, hB₂]; push_cast; ring
  set MatrixLinearNs1520 : Set K := {x | ht x ≤ ((box : ℕ) : ℝ)}
  have hsub : T ⊆ T₂ ∪ MatrixLinearNs1520 ×ˢ MatrixLinearNs1520 := by
    intro q hq
    by_cases h_eq_hyp_6070 : B₂ < logHeightFinrankDef_6 a b q.1
    · exact Or.inl ⟨hq, h_eq_hyp_6070⟩
    · have hle := not_lt.mp h_eq_hyp_6070
      have h2 := (matrixDef_584 K a b q.1 q.2 (hT q hq).1 hΔ).1
      have h3 : ht q.1 + ht q.2 ≤ ((box : ℕ) : ℝ) := by rw [h_eq_hyp_4838]; linarith
      have matrix_linear_le_lem_662 := core_arithmetic_eq_lem_4152 q.1
      have h_ne_hyp_266 := core_arithmetic_eq_lem_4152 q.2
      exact Or.inr ⟨show ht q.1 ≤ ((box : ℕ) : ℝ) by linarith, show ht q.2 ≤ ((box : ℕ) : ℝ) by linarith⟩
  have h_ncard_le_hyp_14 : MatrixLinearNs1520.encard ≤ G (d + box) :=
    (h_step_hyp_18574 box).trans (Nat.cast_le.mpr (hmono (by omega)))
  calc T.encard ≤ T₂.encard + (MatrixLinearNs1520 ×ˢ MatrixLinearNs1520).encard := (Set.encard_mono hsub).trans (Set.encard_union_le _ _)
    _ ≤ ((2 * G g + 20 : ℕ) : ℕ∞) + (G (d + box) : ℕ∞) * G (d + box) := by
      rw [Set.encard_prod]
      gcongr
    _ = _ := by push_cast; ring

end Corollaries.Integral

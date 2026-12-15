import Proofs.WittSubspace.FixedDegreeWittSubspaceNs8
import Proofs.CoreArithmetic.FixedDegreeCoreArithmeticEqPart13
import Proofs.CoreArithmetic.FixedDegreeCoreArithmeticEqPart11
import Proofs.CoreArithmetic.FixedDegreeCoreArithmeticLePart5
import Proofs.AbelianHeights.FixedDegreeLogHeightLePart2
import Proofs.CoreArithmetic.FixedDegreeDiscrAbsLe
import Proofs.CoreArithmetic.FixedDegreeCoreArithmeticLePart4
import Proofs.CoreArithmetic.FixedDegreeCoreArithmeticLePart2
import Proofs.CoreArithmetic.FixedDegreeAbsLe980
import Proofs.PolynomialRings.FixedDegreeWittSubspaceMvpolyPart3
import Proofs.CoreArithmetic.FixedDegreeCoreArithmetic2

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612 Arithmetic2.RelativeForm
open AbcStatement (ht logarithmicRadical)

namespace AbelianHeightsNs386

theorem sum_le_lem_770 {k γ : Type} [Field k] [NumberField k] [Fintype γ] (c : γ → k) : 0 ≤ height_2 c := by
  have h : ∀ i, 0 ≤ ht (c i) := fun i => div_nonneg (Height.zero_le_logHeight₁ (c i)) (Nat.cast_nonneg _)
  unfold height_2
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h i
  linarith

theorem abelian_heights_le_of_abs_lem_14 (hG : IsCoreArithmeticLePred194) (d n : ℕ) : ∀ s L, 1 ≤ IsAbsPropPred10 d n s L
  | 0, L => Nat.one_le_two_pow.trans (hG d _)
  | s + 1, L => by
    rw [IsAbsPropPred10]
    have h₁ : 1 ≤ 2 ^ 2 ^ absDef_480 d n L := Nat.one_le_two_pow
    have h₂ : 1 ≤ (coreArithmeticDef_2668 d L + 1) ^ (d + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc 1 = 1 * 1 * 1 := rfl
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) (abelian_heights_le_of_abs_lem_14 hG d n s (L + coreArithmeticDef_2110 d))

theorem abelian_heights_prop_lem_688 (hS : WittSubspaceStruct50) (hG : IsCoreArithmeticLePred194) (hO : WittSubspaceNs278) (IsConvexMeasureExistsPred82 : ∀ d, SumStruct66 d (artinGaloisDef_40 d 3))
    (hC : MvpolyPolyFinrankStruct4) : FinrankStruct132 := by
  intro k F _ _ _ _ _ d n s
  induction s with
  | zero =>
    intro L x₀ 𝓛 c hd _ _ hs log_height_finrank_log_le_lem_8 hst _ _ matrix_eq_zero_lem_168
    have z := IsConvexMeasureExistsPred82 d k d (2 ^ 2 ^ L) 𝓛 c (coeffDef_90 k d x₀) le_rfl log_height_finrank_log_le_lem_8 hst hs
    have ch := (hC k F d x₀ hd).1
    have sl := ((hS k).2 (IsAbsPropPred50 d n 0 L)).1
    have hc0 := sum_le_lem_770 c
    have : (artinGaloisDef_40 d 3 (2 ^ 2 ^ L) : ℝ) * height_2 c ≤
        (IsAbsPropPred10 d n 0 L : ℝ) * (height_2 c + mvpolyPolyIdealDef_30 (IsAbsPropPred50 d n 0 L) k) := by
      rw [IsAbsPropPred10]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  | succ s ih =>
    intro L x₀ 𝓛 c hd h0 h1 hs log_height_finrank_log_le_lem_8 hst hL hX matrix_eq_zero_lem_168
    have h_eq_hyp_5452 := ((hS k).2 (IsAbsPropPred50 d n (s + 1) L)).1
    have m₁ : mvpolyPolyIdealDef_30 (2 ^ absDef_480 d n L) k ≤ mvpolyPolyIdealDef_30 (IsAbsPropPred50 d n (s + 1) L) k :=
      ((hS k).2 _).2.2 _ (by rw [IsAbsPropPred50]; exact le_max_left _ _)
    have m₂ : mvpolyPolyIdealDef_30 (IsAbsPropPred50 d n s (L + coreArithmeticDef_2110 d)) k ≤ mvpolyPolyIdealDef_30 (IsAbsPropPred50 d n (s + 1) L) k :=
      ((hS k).2 _).2.2 _ (by rw [IsAbsPropPred50]; exact le_max_right _ _)
    have hc0 := sum_le_lem_770 c
    have A1 : (1 : ℝ) ≤ ((2 ^ 2 ^ absDef_480 d n L : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have WittSubspaceNs1172 : (1 : ℝ) ≤ (((coreArithmeticDef_2668 d L + 1) ^ (d + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
    have PolynomialRingsNs1186 : (1 : ℝ) ≤ (IsAbsPropPred10 d n s (L + coreArithmeticDef_2110 d) : ℝ) := by
      exact_mod_cast abelian_heights_le_of_abs_lem_14 hG d n s (L + coreArithmeticDef_2110 d)
    rw [IsAbsPropPred10, Nat.cast_mul, Nat.cast_mul] at matrix_eq_zero_lem_168
    set A : ℝ := ((2 ^ 2 ^ absDef_480 d n L : ℕ) : ℝ)
    set B : ℝ := (((coreArithmeticDef_2668 d L + 1) ^ (d + 1) : ℕ) : ℝ)
    set Fs : ℝ := (IsAbsPropPred10 d n s (L + coreArithmeticDef_2110 d) : ℝ)
    set X : ℝ := height_2 c + mvpolyPolyIdealDef_30 (IsAbsPropPred50 d n (s + 1) L) k
    have MatrixLinearNs766 : 0 ≤ X := by linarith
    have MatrixLinearNs502 : 1 ≤ B * Fs := by nlinarith
    have step : A * (height_2 c + mvpolyPolyIdealDef_30 (2 ^ absDef_480 d n L) k) ≤ ht x₀ :=
      calc A * (height_2 c + mvpolyPolyIdealDef_30 (2 ^ absDef_480 d n L) k) ≤ A * X :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ A * X * (B * Fs) := le_mul_of_one_le_right (mul_nonneg (by linarith) MatrixLinearNs766) MatrixLinearNs502
        _ = A * B * Fs * X := by ring
        _ ≤ ht x₀ := matrix_eq_zero_lem_168
    obtain ⟨h_step_hyp_10992, c', hs', hsz', hst', hh'⟩ := hO k F d n L s x₀ 𝓛 c hd h0 h1 hs log_height_finrank_log_le_lem_8 hst hL hX step
    refine ih (L + coreArithmeticDef_2110 d) x₀ h_step_hyp_10992 c' hd h0 h1 hs' hsz' hst' (by omega) hX ?_
    have hb : height_2 c' + mvpolyPolyIdealDef_30 (IsAbsPropPred50 d n s (L + coreArithmeticDef_2110 d)) k ≤ B * X := by
      have e : B * X = B * height_2 c + B * mvpolyPolyIdealDef_30 (IsAbsPropPred50 d n (s + 1) L) k := by ring
      have : mvpolyPolyIdealDef_30 (IsAbsPropPred50 d n (s + 1) L) k ≤ B * mvpolyPolyIdealDef_30 (IsAbsPropPred50 d n (s + 1) L) k :=
        le_mul_of_one_le_left (by linarith) WittSubspaceNs1172
      linarith
    calc Fs * (height_2 c' + mvpolyPolyIdealDef_30 (IsAbsPropPred50 d n s (L + coreArithmeticDef_2110 d)) k) ≤ Fs * (B * X) :=
          mul_le_mul_of_nonneg_left hb (by linarith)
      _ = 1 * (B * Fs * X) := by ring
      _ ≤ A * (B * Fs * X) := mul_le_mul_of_nonneg_right A1 (mul_nonneg (mul_nonneg (by linarith) (by linarith)) MatrixLinearNs766)
      _ = A * B * Fs * X := by ring
      _ ≤ ht x₀ := matrix_eq_zero_lem_168

theorem abelian_heights_eq_lem_3156 (hS : WittSubspaceStruct50) (card_le_lem_1152 : FinrankStruct132) : IsCoreArithmeticEqPred2804 := by
  intro r n k F _ _ _ _ _ hd x h0 h1
  by_contra hlt
  rw [not_le] at hlt
  set D := IsAbsPropPred10 r n r (r + n + 2)
  set E := IsAbsPropPred50 r n r (r + n + 2)
  have polynomial_rings_eq_lem_5442 : 1 ≤ mvpolyPolyIdealDef_30 E k := ((hS k).2 E).1
  have hY : (0 : ℝ) ≤ ((2 * D : ℕ) : ℝ) * mvpolyPolyIdealDef_30 E k := by positivity
  obtain ⟨h_step_hyp_41356, h_det_lt_hyp_4⟩ := discr_finrank_log_le_lem_16 F n x _ hY hlt
  obtain ⟨𝓛, c, hs, h_le_hyp_10332, hc, h_step_hyp_42128⟩ := core_arithmetic_eq_lem_25198 k r
  have hsize : 𝓛.PolynomialRingsNs10 (2 ^ 2 ^ (r + n + 2)) := polynomial_rings_eq_lem_474 _ 0 𝓛 0 _ (Nat.zero_le _) h_le_hyp_10332
  refine card_le_lem_1152 k F r n r (r + n + 2) x 𝓛 c hd h0 h1 hs hsize (h_step_hyp_42128 _) le_rfl h_step_hyp_41356 ?_
  rw [hc]
  push_cast at h_det_lt_hyp_4 ⊢
  have CoreArithmeticNs646 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  nlinarith

theorem core_arithmetic_le_lem_5598 {d n L L' : ℕ} (h : L ≤ L') : absDef_480 d n L ≤ absDef_480 d n L' := by
  unfold absDef_480 wittSubspaceDef_362
  gcongr

theorem artin_galois_le_lem_2796 (hF : IsCoreArithmeticLePred262) {r n : ℕ} (hr : 0 < r) :
    2 * IsAbsPropPred10 r n r (r + n + 2) ≤ 2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) ∧
      IsAbsPropPred50 r n r (r + n + 2) ≤ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) := by
  have hA := core_arithmetic_le_lem_6810 r n hr
  set A := absDef_480 r n (r + n + 2 + (r + 1) * coreArithmeticDef_2110 r)
  constructor
  · calc 2 * IsAbsPropPred10 r n r (r + n + 2) ≤ 2 * 2 ^ 2 ^ (A + r + 2) := by gcongr; exact hF r n r (r + n + 2)
      _ = 2 ^ (2 ^ (A + r + 2) + 1) := by ring
      _ ≤ 2 ^ 2 ^ (A + r + 3) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) (by omega))
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hA)
  · calc IsAbsPropPred50 r n r (r + n + 2) ≤ 2 ^ absDef_480 r n (r + n + 2 + r * coreArithmeticDef_2110 r) := abs_eq_lem_1468 _ _ _ _
      _ ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (core_arithmetic_le_lem_5598 (by nlinarith))
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

end AbelianHeightsNs386

open AbelianHeightsNs386 in
theorem core_arithmetic_eq_lem_3342 : AbelianHeightsNs386 := by
  intro hS hF hN IsConvexMeasureExistsPred82 hC hD r n k F _ _ _ _ _ hd x h0 h1
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
    exact absurd hd (Module.finrank_pos).ne'
  have h_eq_hyp_6292 := core_arithmetic_eq_lem_10758 hF
  have sizes := core_arithmetic_le_lem_4174 hF
  have card_le_lem_1152 := abelian_heights_prop_lem_688 hS h_eq_hyp_6292 (abelian_heights_eq_lem_1792 hS hN hD h_eq_hyp_6292 sizes polynomial_rings_eq_lem_474) IsConvexMeasureExistsPred82 hC
  obtain ⟨hC', hB'⟩ := artin_galois_le_lem_2796 (abs_eq_lem_122 (core_arithmetic_eq_lem_13922 hF) sizes) (n := n) hr
  have h := abelian_heights_eq_lem_3156 hS card_le_lem_1152 r n k F hd x h0 h1
  have l1 := ((hS k).2 (IsAbsPropPred50 r n r (r + n + 2))).1
  have sqrtNormIntegralDef := ((hS k).2 (IsAbsPropPred50 r n r (r + n + 2))).2.2 _ hB'
  have c2 : ((2 * IsAbsPropPred10 r n r (r + n + 2) : ℕ) : ℝ) ≤
      ((2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ) : ℝ) := by exact_mod_cast hC'
  have c0 : (0 : ℝ) ≤ ((2 * IsAbsPropPred10 r n r (r + n + 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  have e : mvpolyPolyIdealDef_30 (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) k =
      Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) := by
    simp only [mvpolyPolyIdealDef_30, discrFinrankLogDef_4]; ring
  refine h.trans ?_
  rw [← e]
  gcongr

end Arithmetic2.FixedDegree

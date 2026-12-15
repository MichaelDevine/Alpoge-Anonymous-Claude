import Proofs.WittSubspace.PolynomialRingsNs32ValuesSubmoduleAbsSubmodulePart2
import Proofs.PolynomialRings.EConstantM
import Proofs.MatrixLinear.ConstantTupleSubmodulePrime4
import Proofs.WittSubspace.WittSubspaceNs722WittMvpoly16Part2
import Proofs.WittSubspace.PolynomialRingsNs32PolynomialRingsLe
import Proofs.WittSubspace.ConstantTuplePrimeCoeffLt
import Proofs.WittSubspace.PolynomialRingsNs32GenWittSubspaceEqPart2
import Proofs.MatrixLinear.ConstantTupleMatrixLinearLePart3
import Proofs.MatrixLinear.ConstantTupleChainMatrixLinearEqPart2
import Proofs.MatrixLinear.ConstantTupleAbs420Part2
import Proofs.CoreArithmetic.ConstantTupleCoreArithmeticEqPart3
import Proofs.PolynomialRings.ConstantTuplePolynomialRings454
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Proofs.MatrixLinear.PolynomialRingsNs940PointMatrixLinearMem
import Proofs.MatrixLinear.OverMatrixLinearMvpolyPart2
import Proofs.PolynomialRings.CoreArithmeticNs6PolynomialRings530Part2
import Proofs.PolynomialRings.PolynomialRingsNs1018PolynomialRingsLePart3
import Proofs.WittSubspace.WittSubspaceNs738WittEq70
import Proofs.WittSubspace.ConstantTupleGenWittSubspaceWittPart2
import Proofs.MatrixLinear.PolynomialRingsNs1018ArithLogEqZero
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Proofs.MatrixLinear.WittSubspaceNs1048CountCardNcardAbs
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22
import Proofs.PolynomialRings.PolynomialRingsNs1018PolynomialRingsEqPart2
import Proofs.CoreArithmetic.PolynomialRingsNs1018CoreArithmeticLePart2
import Proofs.MatrixLinear.ConstantTupleFinrankLeSubmodule
import Proofs.MatrixLinear.ConstantTupleMatrixLinear1070Part2
import Proofs.CoreArithmetic.MatrixLinearNs1664CardLe608Part2
import Proofs.CoreArithmetic.WittSubspaceNs908PolynomialRingsEqPart2
import Proofs.PolynomialRings.TowerConstantsCardLe770Part2
import Proofs.WittSubspace.WittSubspaceNs10WittSubspaceStruct70Part2
import Proofs.WittSubspace.WittSubspaceNs10DegreesFinrankLe226
import Proofs.WittSubspace.WittSubspaceNs10WittSubspaceMemPart2
import Proofs.MatrixLinear.AllDegreesFormFieldSubmoduleExistsPred112Part2

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple.PolynomialRingsNs1018.Over
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.PolynomialRingsNs32
  Arithmetic2.AllDegreesForm.CoreArithmeticNs6 WittSubspaceNs70

private theorem log_ne_zero_lem_22 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ logNorm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem tot_deg_le_of_mvpoly_poly_lem_354 {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem polynomial_rings_eq_lem_3838 {e₀ n a : ℕ} {B : ℕ → ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hM : IsCardLePred94 e₀ n (5 * a ^ 2) (B (5 * a ^ 2))) :
    IsPolynomialRingsPropPred16 (fun F _ _ ι κ _ _ => IsMvpolyPolyLogExistsPred4 F ι κ) e₀ n a (polynomialRingsDef_60 n B a) := by
  intro F _ _ ι κ _ _ s k J h_le_hyp_6602 h_step_hyp_23748 hsa hak matrix_eq_zero_lem_168 pl w g τ γ M hτ matrix_linear_eq_lem_8968 prop_fld_1538 h_matrix_hyp_10
  letI := MatrixLinearNs1664.coreArithmeticDef_1328 a a n
  have a1 : 1 ≤ a := hn.trans_le hna
  have hL : ConvexMeasureConeNs24 ι κ Unit n s k := MatrixLinearNs1664.core_arithmetic_prop_of_card_lem_20 h_le_hyp_6602 h_step_hyp_23748 (by simpa using a1) a1 hak hn
      (hna.trans hak)
    (hsa.trans hak) (E := (4 * a + 14) * ((2 * a + 3) * a * n) + 10 * (a + 2)) rfl (by gcongr)
    (min_le_left (PolynomialRingsNs1992.abelianHeightsDef_770 (Fintype.card ι) n (polynomialRingsDef_390 k s))
        (mvpolyPolyDef_666 (Fintype.card ι) n (polynomialRingsDef_390 k s)))
  have card : Fintype.card (CombinatoricsGraphNs618 ι κ Unit s) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hsa h_le_hyp_6602]
  have hι := h_le_hyp_6602.trans hak
  have hκ := h_step_hyp_23748.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  have schemes_curves_mem_lem_272 : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using schemes_curves_mem_lem_272
  obtain ⟨hk, hwf⟩ := polynomial_rings_eq_lem_6884 ι κ Unit n s k hι hκ hU hn hnk hL
  have h_le_hyp_12350 : 1 ≤ PolynomialRingsNs10.sz k := le_trans schemes_curves_mem_lem_272 hk.le
  have h_le_hyp_2628 : ((polynomialRingsDef_60 n B a k : ℕ) : ℝ) ≤ J := le_trans ((polynomial_rings_le_of_finrank_log_lem e₀ F).2.2.1 _) matrix_eq_zero_lem_168
  have h_lt_hyp_600 : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < polynomialRingsDef_60 n B a k from Nat.mul_pos (Nat.succ_pos _) h_le_hyp_12350)) h_le_hyp_2628
  obtain ⟨x, hA, hG, -⟩ := combinatorics_graph_le_lem_950 ι Unit s k hι hU schemes_curves_mem_lem_272 hs (fun j _ => g j) τ γ
      (fun j _ => logNorm (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(matrix_linear_eq_lem_8968 j hj).1, div_nonneg
        (log_ne_zero_lem_22 _) h_lt_hyp_600.le, by rw [div_le_iff₀ h_lt_hyp_600]; linarith [(matrix_linear_eq_lem_8968 j hj).2.2.1]⟩,
      (matrix_linear_eq_lem_8968 j hj).2.2.2.1, by simpa using (matrix_linear_eq_lem_8968 j hj).2.2.2.2⟩)
  have h_eq_hyp_8844 : B (5 * a ^ 2) (PolynomialRingsNs10.sz k) ≤ polynomialRingsDef_60 n B a k :=
      le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_le_hyp_12350)
  have h_lt_hyp_1466 : artinGaloisDef_40 e₀ (B (5 * a ^ 2) (polynomialRingsDef_1060 ι κ Unit n s k x).k) F ≤ J :=
      le_trans ((polynomial_rings_le_of_finrank_log_lem e₀ F).2.1 _ _ h_eq_hyp_8844) matrix_eq_zero_lem_168
  have hM' : logNorm M ≤ ((polynomialRingsDef_1060 ι κ Unit n s k x).k : ℝ) * J :=
    h_matrix_hyp_10.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_lt_hyp_600.le)
  obtain ⟨q, hq, h_le_hyp_12064, core_arithmetic_eq_lem_7230⟩ := hM F _ J (hwf x) (core_arithmetic_eq_lem_8072 ι κ n s k x)
      (core_arithmetic_le_lem_530 ι κ Unit n s k x schemes_curves_mem_lem_272) rfl card h_lt_hyp_1466 M prop_fld_1538 hM'
  refine ⟨q, hq, h_le_hyp_12064, ?_⟩
  intro y e ρ h_step_hyp_28484 hρ h_step_hyp_18680
  obtain ⟨p, hp, σ, N, hpq, h_mem_hyp_2508, hkp, h_le_hyp_13218, prop_fld_854, h_step_hyp_58996⟩ := core_arithmetic_eq_lem_7230 _ _
    (polynomial_rings_le_lem_96 polynomial_rings_eq_lem_2854 F ι κ n s k hι hκ hn hnk hL
        (B (5 * a ^ 2) (PolynomialRingsNs10.sz k)) J pl w g τ γ M q y e ρ x h_le_hyp_2628 hτ
      (fun j hj => ⟨(matrix_linear_eq_lem_8968 j hj).1, (matrix_linear_eq_lem_8968 j hj).2.1, (matrix_linear_eq_lem_8968 j hj).2.2.1⟩) h_step_hyp_28484
          (fun i => (hρ i).1) h_step_hyp_18680 hA)
  refine ⟨p, hp, σ, hpq, h_mem_hyp_2508, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := witt_subspace_ne_zero_lem_260 F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  exact matrix_linear_eq_lem_11556 finrank_le_lem_128 matrix_linear_mem_lem_778 polynomial_rings_eq_lem_5576 abs_eq_lem_1520
    (matrix_linear_le_lem_1586 polynomial_rings_eq_lem_5576 matrix_linear_lt_lem_460 mvpoly_poly_tot_deg_le_lem_58 matrix_linear_le_lem_1830 witt_subspace_exists_lem_94 matrix_linear_exists_lem_408) matrix_linear_eq_lem_8052 ι κ n s k hι hκ hn
        hnk hL p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => logNorm (IsAbsMvpolyPolyLePred6 (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => logNorm (w i) / J)
    (fun c => ⟨(tot_deg_le_of_mvpoly_poly_lem_354 σ (ρ c)).trans (hρ c).1.1, witt_subspace_prop_of_mvpoly_poly_lem_138 c⟩) hkp h_le_hyp_13218 prop_fld_854
    (fun i => by show logNorm (y (pl i)) / J = logNorm (w i) / J; rw [h_step_hyp_18680 i i.2]) hG
        (h_step_hyp_58996 _ hrep) hA

end Arithmetic2.ConstantTuple.PolynomialRingsNs1018.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs6
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 PolynomialRingsStruct392 coreArithmeticDef_1746 polynomialRingsDef_220 polynomialRingsDef_772 ackermannBound polynomialRingsDef_150 polynomialRingsDef_1130 absDef_50 mvpolyPolyDef_390 polynomialRingsDef_592 IsMvpolyPolyLtPred4 mvpolyPolyLogDef_4)
open Arithmetic2.E.WittSubspaceNs908 (polynomialRingsDef_600)
open Module WittSubspaceNs908
variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open CoreArithmeticNs3384 in
theorem LogPrimeStruct4 : ∀ (F : Type) [Field F] [NumberField F] (k Q' q : ℕ) (J : ℝ), 1 ≤ k →
  artinGaloisDef_40 e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → q.Prime → (q : ℝ) ≤ 2 * (polynomialRingsDef_1130 k * J) ^ 10 →
  0 < J ∧ 0 < Real.log q ∧ (polynomialRingsDef_150 k : ℝ) * (Q' + 1) * Real.log q ≤ polynomialRingsDef_1130 k * J ∧ Real.log q ≤
      polynomialRingsDef_600 k * J ∧
    Q' * Real.log q ≤ polynomialRingsDef_1130 k * J ∧ Q' * Real.log (3 + finrankExpDef F) ≤ polynomialRingsDef_1130 k * J := by
  intro F _ _ k Q' q J hk matrix_eq_zero_lem_168 hq h_le_hyp_12064
  obtain ⟨h_le_hyp_4022, -, hB, hBc, -⟩ := polynomial_rings_le_of_finrank_log_lem e₀ F
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_hyp_2760 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ schemes_curves_mem_lem_272
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  set a : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with ha
  have h_step_hyp_42998 : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) = a ^ 2 := by rw [ha]; push_cast; ring
  have polynomial_rings_lt_lem_106 : 10 ^ 4 * (Q' + 1) ≤ a := by rw [ha]; nlinarith
  have h_eq_hyp_1068 : a ^ 2 ≤ J := h_step_hyp_42998 ▸ (hB _).trans matrix_eq_zero_lem_168
  have h_lt_hyp_1466 : 0 < J := by nlinarith
  have mvpoly_poly_supp_mem_lem_114 : ((polynomialRingsDef_1130 k : ℕ) : ℝ) = 4 * k := by simp [polynomialRingsDef_1130]
  have h_le_hyp_1824 : ((polynomialRingsDef_150 k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [polynomialRingsDef_150]
  have h_step_hyp_7792 : (polynomialRingsDef_1130 k : ℝ) * J = 4 * k * J := by rw [mvpoly_poly_supp_mem_lem_114]
  have h_le_hyp_6646 : J ≤ (polynomialRingsDef_1130 k : ℝ) * J := by rw [h_step_hyp_7792]; nlinarith
  have h_eq_hyp_2772 : 4 * a ^ 2 ≤ (polynomialRingsDef_1130 k : ℝ) * J := by rw [h_step_hyp_7792]; nlinarith
  have polynomial_rings_eq_lem_774 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have h_eq_hyp_1326 := log_le_of_prime_lem_2 a ((polynomialRingsDef_1130 k : ℝ) * J) q (by nlinarith) h_eq_hyp_2772 hq h_le_hyp_12064
  have h_eq_hyp_4450 : (polynomialRingsDef_150 k : ℝ) * (Q' + 1) = a / 10 := by rw [h_le_hyp_1824, ha]; ring
  refine ⟨h_lt_hyp_1466, polynomial_rings_eq_lem_774, by rw [h_eq_hyp_4450]; exact h_eq_hyp_1326, ?_, ?_, ?_⟩
  · have h1 : 1000 * (k : ℝ) ^ 8 * Real.log q ≤ 4 * k * J := by
      have hle : 1000 * (k : ℝ) ^ 8 ≤ a / 10 := by rw [ha]; nlinarith
      calc 1000 * (k : ℝ) ^ 8 * Real.log q ≤ a / 10 * Real.log q :=
            mul_le_mul_of_nonneg_right hle polynomial_rings_eq_lem_774.le
        _ ≤ (polynomialRingsDef_1130 k : ℝ) * J := h_eq_hyp_1326
        _ = 4 * k * J := h_step_hyp_7792
    have h2 : 4 * (k : ℝ) * J ≤ 25 * (k : ℝ) ^ 2 * J := by nlinarith
    have h3 : 40 * (k : ℝ) ^ 6 * Real.log q ≤ J := by
      have hpos : 0 < 25 * (k : ℝ) ^ 2 := by positivity
      by_contra hc
      rw [not_le] at hc
      have := mul_lt_mul_of_pos_left hc hpos
      nlinarith
    rw [polynomialRingsDef_600, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  · have hle : (Q' : ℝ) ≤ a / 10 := by rw [ha]; nlinarith
    calc (Q' : ℝ) * Real.log q ≤ a / 10 * Real.log q := mul_le_mul_of_nonneg_right hle polynomial_rings_eq_lem_774.le
      _ ≤ (polynomialRingsDef_1130 k : ℝ) * J := h_eq_hyp_1326
  · have hr := finrank_log_le_lem_18 F h_le_hyp_4022
    have hc := hBc ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) 1 he
    rw [h_step_hyp_42998, pow_one] at hc
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have mvpoly_poly_tot_deg_le_lem_206 : 1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F ≤
        (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) := by nlinarith
    have h_step_hyp_51052 : 4 * (Q' : ℝ) ≤ a ^ 2 := by nlinarith
    have hS : 0 ≤ 1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F := by linarith
    calc (Q' : ℝ) * Real.log (3 + finrankExpDef F)
          ≤ Q' * (4 * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F)) :=
          mul_le_mul_of_nonneg_left hr h_ne_zero_hyp_604
      _ = 4 * Q' * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) := by ring
      _ ≤ a ^ 2 * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) :=
          mul_le_mul h_step_hyp_51052 mvpoly_poly_tot_deg_le_lem_206 hS (by positivity)
      _ ≤ artinGaloisDef_40 e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F := hc
      _ ≤ J := matrix_eq_zero_lem_168
      _ ≤ (polynomialRingsDef_1130 k : ℝ) * J := h_le_hyp_6646

omit he in
private theorem witt_subspace_le_lem {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (matrix_eq_zero_lem_168 : 0 < J)
    (h : logHeightFinrankDef_2 x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ logHeightFinrankDef_2 x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 matrix_eq_zero_lem_168
  linarith

theorem InfPlacePrimeCardStruct : ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F),
    artinGaloisDef_40 e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → (∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    q.Prime → (q : ℝ) ≤ 2 * (polynomialRingsDef_1130 k * J) ^ 10 →
    (∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (mvpolyPolyLogDef_4 n k q J + polynomialRingsDef_1234 q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          finrankExpDef F * w (z (u j) : F)) →
  (∀ l : PolynomialRingsStruct44 ι Unit s, mvpolyPolyDef_1270 n k q J τ z u l * Real.log q ≤ polynomialRingsDef_928 n k τ u l * (polynomialRingsDef_1130 k * J) ∧
    Q' * (logHeightFinrankDef_2 (absAbsDef_16 n k q J z u c l) - mvpolyPolyDef_1270 n k q J τ z u l * Real.log q) ≤ polynomialRingsDef_1130 k * J) ∧
  (polynomialRingsDef_150 k : ℝ) * (Q' + 1) * Real.log q ≤ polynomialRingsDef_1130 k * J := by
  intro F _ _ ι _ n s k _ hn hnk _ Q' J z u τ q c matrix_eq_zero_lem_168 hz h_step_hyp_48842 hq norm_le_lem_540 hc
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨h_lt_hyp_1466, -, h_eq_hyp_322, h_le_hyp_15252, hQq, h_eq_hyp_6570⟩ := LogPrimeStruct4 he F k Q' q J hk matrix_eq_zero_lem_168 hq norm_le_lem_540
  have hz' : ∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 :=
    fun l => ⟨(hz l).1, witt_subspace_le_lem h_lt_hyp_1466 (hz l).1, (hz l).2⟩
  have h_eq_hyp_4800 := core_arithmetic_le_lem_4952 F ι n s k hn hnk Q' J z u τ q c h_lt_hyp_1466 hq h_le_hyp_15252 hz'
  have h_eq_hyp_1992 := witt_subspace_le_lem_976 finrank_lt_lem_84 F ι n s k hn hnk Q' J z u τ q c h_lt_hyp_1466 hq h_le_hyp_15252 hQq hz'
      (fun j => (h_step_hyp_48842 j j.2).1)
  have h_eq_hyp_5260 := polynomial_rings_eq_lem_912 finrank_lt_lem_84 F ι n s k hn hnk Q' J z u τ q c h_lt_hyp_1466 hq h_le_hyp_15252 hQq h_eq_hyp_6570 hz'
      (fun j => h_step_hyp_48842 j j.2)
    (fun j => hc j j.2)
  refine ⟨?_, h_eq_hyp_322⟩
  rintro (l | ⟨⟩ | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact h_eq_hyp_4800.1 l
  · exact h_eq_hyp_4800.2
  · fin_cases a
    · exact h_eq_hyp_1992 j 0 (Or.inl rfl)
    · exact h_eq_hyp_1992 j 1 (Or.inr rfl)
    · exact h_eq_hyp_5260 j 2 (Or.inl rfl)
    · exact h_eq_hyp_5260 j 3 (Or.inr rfl)

theorem witt_subspace_eq_lem_1464 (hR : InfPlaceStruct2) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hA : IsPolynomialRingsPropPred16 (fun F _ _ ι κ _ _ => IsMvpolyPolyLogExistsPred4 F ι κ) e₀ n (6 * a ^ 2) B) :
    IsPolynomialRingsPropPred16 (fun F _ _ ι κ _ _ => IsNormLePred18 F ι κ) e₀ n a (E.constantH B) := by
  intro F _ _ ι κ _ _ s k J h_le_hyp_6602 h_step_hyp_23748 hsa hak matrix_eq_zero_lem_168 z ρ u g τ γ M hz hρ hu prop_fld_1538 h_matrix_hyp_10
  have hι := h_le_hyp_6602.trans hak
  have hκ := h_step_hyp_23748.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  obtain ⟨hι', hκ', -, -, hs', h_le_hyp_10006⟩ := TowerConstants.card_le_lem_770 (φ := Unit) h_le_hyp_6602 h_step_hyp_23748
      (by simp only [Fintype.card_unit]; omega) hn hna hsa hak
  classical
  obtain ⟨-, hmono, IsSumExistsPred28, -, -⟩ := polynomial_rings_le_of_finrank_log_lem e₀ F
  obtain ⟨-, -, -, -, -, h_le_hyp_916, schemes_curves_mem_lem_272⟩ :=
    Arithmetic2.E.WittSubspaceNs908.core_arithmetic_le_lem_4802 ι κ Unit n s k hι hκ (by simp only [Fintype.card_unit]; omega) hn hnk hs
  have h_eq_hyp_8844 : B (polynomialRingsDef_150 k) + 1 ≤ E.constantH B k := by
    unfold E.constantH polynomialRingsDef_150
    have hA1 : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1) :=
          Nat.le_mul_of_pos_left _ hA1
      _ ≤ (10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h_lt_hyp_600 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le h_eq_hyp_8844) ((IsSumExistsPred28 _).trans matrix_eq_zero_lem_168)
  have mvpoly_poly_supp_mem_lem_114 : (1 : ℝ) ≤ polynomialRingsDef_1130 k := by exact_mod_cast (show 1 ≤ polynomialRingsDef_1130 k by unfold polynomialRingsDef_1130; omega)
  have hJ' : artinGaloisDef_40 e₀ (B (polynomialRingsDef_150 k)) F ≤ polynomialRingsDef_1130 k * J :=
    ((hmono _ _ (Nat.le_of_succ_le h_eq_hyp_8844)).trans matrix_eq_zero_lem_168).trans (le_mul_of_one_le_left h_lt_hyp_600.le mvpoly_poly_supp_mem_lem_114)
  obtain ⟨h_le_hyp_8702, hτ', matrix_linear_eq_lem_8968, h_ne_zero_hyp_1564, h_step_hyp_41052⟩ := core_arithmetic_eq_lem_17460 F ι n s k hι hn hnk hs J z u g τ γ M h_lt_hyp_600 hz
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) prop_fld_1538 h_matrix_hyp_10
  obtain ⟨q, hq, norm_le_lem_540, core_arithmetic_eq_lem_7230⟩ := hA F (PolynomialRingsStruct44 ι Unit s) (PolynomialRingsStruct392 κ Unit s) s (polynomialRingsDef_150 k)
      (polynomialRingsDef_1130 k * J) hι' hκ' hs' h_le_hyp_10006 hJ'
    (mvpolyPolyDef_1218 s) (fun j => z (u j)) g (polynomialRingsDef_928 n k τ u) (polynomialRingsDef_592 k γ) (absProdDef_2 s z u M) hτ'
    (fun j hj => ⟨(matrix_linear_eq_lem_8968 j hj).1, (matrix_linear_eq_lem_8968 j hj).2.2.1, (matrix_linear_eq_lem_8968 j hj).2.2.2.1, (matrix_linear_eq_lem_8968 j hj).2.2.2.2.1,
        (matrix_linear_eq_lem_8968 j hj).2.2.2.2.2.1⟩)
    h_ne_zero_hyp_1564 h_step_hyp_41052
  have hDiv := witt_subspace_eq_lem_564 hR
  let c : ℕ → 𝓞 F := fun j => if h : z (u j) ≠ 0 then
    Classical.choose (hDiv F ((q : 𝓞 F) ^ (mvpolyPolyLogDef_4 n k q J + polynomialRingsDef_1234 q (z (u j)) + 1)) (z (u j)) h) else 0
  have hc : ∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (mvpolyPolyLogDef_4 n k q J + polynomialRingsDef_1234 q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          finrankExpDef F * w (z (u j) : F) := by
    intro j hj w
    have h := (matrix_linear_eq_lem_8968 j hj).2.1
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (hDiv F _ _ h) w
  have h_finrank_le_hyp_52 : artinGaloisDef_40 e₀ ((10 ^ 4 * k ^ 8 * (B (polynomialRingsDef_150 k) + 1)) ^ 2) F ≤ J := matrix_eq_zero_lem_168
  obtain ⟨hadm, -⟩ := InfPlacePrimeCardStruct he F ι n s k hι hn hnk hs (B (polynomialRingsDef_150 k)) J z u τ q c h_finrank_le_hyp_52 hz
    (fun j hj => ⟨(matrix_linear_eq_lem_8968 j hj).2.1, (hu j hj).2.1⟩) hq norm_le_lem_540 hc
  have h_eq_hyp_8288 : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨h_le_hyp_8702 l, (hz l).2⟩
  obtain ⟨hrel, h_step_hyp_11994⟩ := core_arithmetic_eq_lem_21646 F ι κ n s k hι hκ hn hnk hs (E.constantH B k)
      (B (polynomialRingsDef_150 k)) J z ρ u τ q c h_lt_hyp_600 h_eq_hyp_8844 h_eq_hyp_8288 hρ hq
  obtain ⟨p, hp, σ, hpq, hunit, hkp, h_step_hyp_14332⟩ := core_arithmetic_eq_lem_7230 (absAbsDef_16 n k q J z u c) (mvpolyPolyDef_1270 n k q J τ z u)
    (relativeLogHeight n k τ (suppMvpolyPolyDef n k τ ρ) ρ u) hadm hrel h_step_hyp_11994
  obtain ⟨artin_galois_le_lem_2710, h_eq_hyp_3954⟩ := witt_prime_coeff_eq_lem_2 p q ((Nat.coprime_primes hq hp.out).2 (Ne.symm hpq))
  let z' : PolynomialRingsStruct44 ι Unit s → WittSubspaceNs46 p := fun l =>
      (↑artin_galois_le_lem_2710⁻¹ : WittSubspaceNs46 p) ^ mvpolyPolyDef_1270 n k q J τ z u l * σ (absAbsDef_16 n k q J z u c l)
  have hz' : ∀ l, ((q : ℕ) : WittSubspaceNs46 p) ^ mvpolyPolyDef_1270 n k q J τ z u l * z' l = σ (absAbsDef_16 n k q J z u c l) := by
    intro l
    simp only [z']
    rw [← h_eq_hyp_3954, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have mvpoly_poly_coeff_eq_lem_106 := core_arithmetic_eq_lem_2988 F ι κ n s k τ ρ u (WittSubspaceNs46 p) σ h_eq_hyp_8288 (fun i => (hρ i).1.1)
  have hK2 : IsMvpolyPolyPropPred136 p n s (polynomialRingsDef_150 k) z' (relativeLogHeight n k τ (suppMvpolyPolyDef n k τ ρ)
      (fun i => MvPolynomial.map σ (ρ i)) u)
      (mvpolyPolyDef_1218 s) g (polynomialRingsDef_928 n k τ u) (polynomialRingsDef_592 k γ) := by
    have e : (fun i => MvPolynomial.map σ (relativeLogHeight (s := s) n k τ (suppMvpolyPolyDef n k τ ρ) ρ u i)) =
        relativeLogHeight n k τ (suppMvpolyPolyDef n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u := funext mvpoly_poly_coeff_eq_lem_106.1
    rw [← e]
    exact h_step_hyp_14332 z' hz'
  have hmt : ((q : ℕ) : WittSubspaceNs46 p) ^ mvpolyPolyLogDef_4 n k q J * z' coreArithmeticDef_1746 = 1 := (hz' coreArithmeticDef_1746).trans (map_one σ)
  have h_mvpoly_poly_eq_hyp_2 := polynomial_rings_eq_lem_6306 ι κ n s k hι hκ hn hnk hs τ γ u g p (fun i => MvPolynomial.map σ (ρ i))
      (suppMvpolyPolyDef n k τ ρ) h_eq_hyp_8288
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (matrix_linear_eq_lem_8968 j hj).2.2.2.2.2.2⟩) mvpoly_poly_coeff_eq_lem_106.2 _ z' hmt hK2
  have matrix_linear_exists_lem_288 : (fun l => (((q : ℕ) : WittSubspaceNs46 p) ^ mvpolyPolyLogDef_4 n k q J) ^ ackermannBound n k τ l * z' (Sum.inl l)) = fun l =>
      σ (z l) := by
    funext l
    rw [← pow_mul]
    exact hz' (Sum.inl l)
  rw [matrix_linear_exists_lem_288] at h_mvpoly_poly_eq_hyp_2
  refine ⟨p, hp, σ, ?_, h_le_hyp_916.trans hkp, h_mvpoly_poly_eq_hyp_2⟩
  have e : σ (absProdDef_2 s z u M) = σ M * σ (∏ j : Fin s, z (u j)) := by rw [absProdDef_2, map_mul]
  rw [e] at hunit
  exact isUnit_of_mul_isUnit_left hunit

end Arithmetic2.AllDegreesForm.CoreArithmeticNs6

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs6
open PlacedTensorLiouville MvPolynomial NumberField WittSubspaceNs70 Module WittSubspaceNs908.WittSubspaceNs10

private theorem polynomial_rings_eq_lem_2544 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι : Type} {s : ℕ}
    (z : ι → R)
    (U V : Fin s → R) : (fun l => σ (mvpolyPolyDef_1106 z U V l)) =
        mvpolyPolyDef_1106 (fun l => σ (z l)) (fun j => σ (U j)) fun j => σ (V j) := by
  funext l
  rcases l with l | j | j <;> rfl

private theorem mvpoly_poly_eq_lem_2556 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι κ : Type} {s : ℕ}
    (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) :
    (fun i => MvPolynomial.map σ (mvpolyPolyMvpolyDef_82 ρ u m i)) =
        mvpolyPolyMvpolyDef_82 (fun i => MvPolynomial.map σ (ρ i)) u fun j => σ (m j) := by
  funext i
  rcases i with i | j
  · simp [mvpolyPolyMvpolyDef_82, map_rename]
  · simp [mvpolyPolyMvpolyDef_82]

private theorem polynomial_rings_prop_of_prod_lem_4 {S : Type} [CommRing S] {s : ℕ} (f : Fin s → S)
    (h : IsUnit (∏ j, f j))
    (j : Fin s) : IsUnit (f j) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)] at h
  exact isUnit_of_mul_isUnit_left h

variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open WittSubspaceNs908.WittSubspaceNs10.CoreArithmeticNs2554 in
theorem LogStruct50 :
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    artinGaloisDef_40 e₀ (wittSubspaceDef_166 B k) F ≤ J →
    2 ≤ finrankExpDef_2 F ∧ 0 < J ∧ artinGaloisDef_40 e₀ (B (wittSubspaceDef_442 k)) F ≤ 2 * J ∧
    (B (wittSubspaceDef_442 k) : ℝ) * Real.log (9 * finrankExpDef_2 F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * finrankExpDef_2 F ^ 2) ≤ J ∧ Real.log (9 * finrankExpDef_2 F) ≤ J / 4 := by
  intro F _ _ B k J hk matrix_eq_zero_lem_168
  obtain ⟨hb, hmono, -, polynomial_rings_le_of_mvpoly_poly_lem_152, -⟩ := polynomial_rings_le_of_finrank_log_lem e₀ F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (wittSubspaceDef_442 k) := Nat.cast_nonneg _
  have hq : (wittSubspaceDef_166 B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (wittSubspaceDef_442 k) + 1) := by
    simp only [wittSubspaceDef_166, wittSubspaceDef_442]
    push_cast
    ring
  have polynomial_rings_eq_lem_774 : 100 * ((B (wittSubspaceDef_442 k) : ℝ) + 1) ≤ wittSubspaceDef_166 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (wittSubspaceDef_442 k) : ℝ) + 1)
        (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have norm_le_lem_540 : 100 * (k : ℝ) ≤ wittSubspaceDef_166 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have h_eq_hyp_3920 := polynomial_rings_le_of_mvpoly_poly_lem_152 (wittSubspaceDef_166 B k) 1 he
  rw [pow_one] at h_eq_hyp_3920
  have hab : 0 ≤ Real.log (finrank ℚ F) * discrFinrankLogDef_4 F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F ≤
      (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) := by
    nlinarith
  have h_ideal_hyp_104 : (wittSubspaceDef_166 B k : ℝ) * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) ≤ J := by
    linarith
  have h_eq_hyp_1520 : 100 * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) ≤
      (wittSubspaceDef_166 B k : ℝ) * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h_lt_hyp_1466 : 0 < J := by linarith
  have hμ := finrank_lt_lem_4 F
  have h_eq_hyp_1946 := finrank_log_eq_lem_8 F
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h_log_le_hyp_360 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * finrankExpDef_2 F ^ 2) ≤
      10 * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have val_fld_5668 : Real.log (9 * finrankExpDef_2 F) ≤ 9 * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, h_lt_hyp_1466, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp hb
    unfold finrankExpDef_2
    nlinarith
  · have hle : B (wittSubspaceDef_442 k) ≤ wittSubspaceDef_166 B k := by
      have : (B (wittSubspaceDef_442 k) : ℝ) ≤ wittSubspaceDef_166 B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (wittSubspaceDef_442 k) : ℝ) * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) ≤
        (wittSubspaceDef_166 B k : ℝ) * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) ≤
        (wittSubspaceDef_166 B k : ℝ) * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

theorem polynomial_rings_eq_lem_3726 (hE : InfPlaceIdealNormIdealStruct18) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hB : IsPolynomialRingsPropPred16 (fun F _ _ ι κ _ _ => IsNormLePred18 F ι κ) e₀ n (3 * a) B) :
    IsPolynomialRingsPropPred16 (fun F _ _ ι κ _ _ => IsWittSubspaceNeZeroPred20 F ι κ) e₀ n a (wittSubspaceDef_166 B) := by
  intro F _ _ ι κ _ _ s k J hι hκ hsa hak matrix_eq_zero_lem_168
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  intro z ρ u g τ γ M hz hρ hu hM h_matrix_hyp_10
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, h_lt_hyp_1466, h_finrank_le_hyp_52, hB', h_lt_hyp_880, val_fld_5750⟩ := LogStruct50 he F B k J hk matrix_eq_zero_lem_168
  have h_mem_hyp_3572 : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ logNorm (z (u j)) ≤ logNorm U ∧
      logHeightFinrankDef_2 U ≤ logHeightFinrankDef_2 (z (u j)) + Real.log (9 * finrankExpDef_2 F) ∧ logHeightFinrankDef_2 V ≤
          logHeightFinrankDef_2 (z (u j)) + Real.log (9 * finrankExpDef_2 F) ∧
      logHeightFinrankDef_2 m ≤ Real.log (9 * finrankExpDef_2 F ^ 2) ∧ logNorm m ≤ Real.log (9 * finrankExpDef_2 F ^ 2) :=
    fun j => witt_subspace_eq_lem_2600 (witt_subspace_ne_zero_lem_82 hE) witt_subspace_le_lem_204 F (z (u j)) (hu j j.2).2.1
  choose U V m h_step_hyp_23868 using h_mem_hyp_3572
  have h_le_hyp_14978 : k ≤ wittSubspaceDef_442 k := by unfold wittSubspaceDef_442; nlinarith
  have h_le_hyp_874 : 3 * k ≤ wittSubspaceDef_442 k := by unfold wittSubspaceDef_442; nlinarith
  have h_card_le_hyp_66 : Fintype.card (WittSubspaceStruct70 ι s) ≤ 3 * a := by
    simp only [WittSubspaceStruct70, Fintype.card_sum, Fintype.card_fin]
    omega
  have h_card_hyp_152 : Fintype.card (WittSubspaceStruct158 κ s) ≤ 3 * a := by
    simp only [WittSubspaceStruct158, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (wittSubspaceDef_442 k) ≤ wittSubspaceDef_166 B k := by
    unfold wittSubspaceDef_166 wittSubspaceDef_442
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _
        (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have log_height_finrank_log_le_lem_8 := abs_eq_lem_46 F ι s J z u τ U V h_lt_hyp_1466 val_fld_5750 hz fun j =>
      ⟨(h_step_hyp_23868 j).2.2.2.2.1, (h_step_hyp_23868 j).2.2.2.2.2.1⟩
  have polynomial_rings_eq_lem_5442 := tot_deg_abs_eq_lem F ι κ s k (wittSubspaceDef_166 B k)
      (B (wittSubspaceDef_442 k)) J z ρ u U V m hk hQ h_lt_hyp_1466 hρ fun j =>
    ⟨(h_step_hyp_23868 j).1, (mul_le_mul_of_nonneg_left (h_step_hyp_23868 j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', h_step_hyp_41052⟩ := core_arithmetic_le_lem_6450 F ι s k J z u g γ M U V m hk hs h_lt_hyp_1466 h_lt_hyp_880
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM h_matrix_hyp_10
    fun j => ⟨(h_step_hyp_23868 j).2.1, (h_step_hyp_23868 j).2.2.1, (h_step_hyp_23868 j).2.2.2.1, (h_step_hyp_23868 j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, h_step_hyp_14332⟩ :=
      hB F (WittSubspaceStruct70 ι s) (WittSubspaceStruct158 κ s) s (wittSubspaceDef_442 k) (2 * J) h_card_le_hyp_66 h_card_hyp_152
    (by omega) (by omega) h_finrank_le_hyp_52 (mvpolyPolyDef_1106 z U V) (mvpolyPolyMvpolyDef_82 ρ u m) (IsWittSubspaceLtPred54 u s) g (wittSubspaceDef_492 τ)
    (fun j => γ j / 2) (M * ∏ j, m j) log_height_finrank_log_le_lem_8 polynomial_rings_eq_lem_5442 hst hM' h_step_hyp_41052
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt h_le_hyp_14978 hkp, ?_⟩
  rw [polynomial_rings_eq_lem_2544, mvpoly_poly_eq_lem_2556] at h_step_hyp_14332
  refine witt_subspace_prop_lem_514 matrix_linear_le_lem_1908 polynomial_rings_eq_lem_1960
      (witt_subspace_eq_lem_2678 polynomial_rings_eq_lem_1960 polynomial_rings_eq_lem_6334) coeff_eq_lem_588 polynomial_rings_eq_lem_6334 witt_subspace_eq_lem_480
    mvpoly_poly_abs_eq_lem_26 p ι κ n s k (wittSubspaceDef_442 k) (fun l => σ (z l))
        (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn h_le_hyp_874 ?_ (fun j hj => (hu j hj).1) h_step_hyp_14332
  have mvpoly_poly_tot_deg_le_lem_206 : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact polynomial_rings_prop_of_prod_lem_4 _ mvpoly_poly_tot_deg_le_lem_206

end Arithmetic2.AllDegreesForm.CoreArithmeticNs6

end

end

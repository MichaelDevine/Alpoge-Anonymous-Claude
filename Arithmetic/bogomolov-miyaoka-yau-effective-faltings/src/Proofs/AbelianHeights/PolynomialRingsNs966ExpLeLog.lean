import Proofs.CombinatoricsGraph.MatrixLinearNs110ProdMem338
import Proofs.CoreArithmetic.MatrixLinearNs110MvpolyPolyEq
import Proofs.CombinatoricsGraph.MatrixLinearNs110MvpolyPolyCoeff
import Proofs.ArtinGalois.MatrixLinearNs110PolynomialRingsIff
import Proofs.WittSubspace.MatrixLinearNs110CoreArithmeticLePart2
import Proofs.WittSubspace.MatrixLinearNs110CoreArithmeticLe
import Proofs.CombinatoricsGraph.MatrixLinearNs110CombinatoricsGraphLe
import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEq
import Proofs.PolynomialRings.MatrixLinearNs110InjProdExists
import Proofs.CombinatoricsGraph.MatrixLinearNs110InjProdExists
import Proofs.PolynomialRings.MatrixLinearNs110PolynomialRingsEqPart2
import Proofs.PolynomialRings.MatrixLinearNs110CoeffNatDeg
import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticLe
import Proofs.CoreArithmetic.MatrixLinearNs110DerivProdMem
import Proofs.ArtinGalois.MatrixLinearNs110IdealNormIdeal
import Proofs.WittSubspace.MatrixLinearNs110WittSubspaceIff
import Proofs.PolynomialRings.MatrixLinearNs110PolynomialRingsIff
import Proofs.WittSubspace.MatrixLinearNs110SumLeFin
import Proofs.ArtinGalois.MatrixLinearNs110LePrimeSpectrum
import Proofs.CoreArithmetic.CurvesWittSubspaceLe
import Proofs.PolynomialRings.CurvesMvpolyPolyCard
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart58
import Proofs.WittSubspace.PolynomialRingsNs966WittSubspaceNs38

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966

open NumberField Height Module Polynomial Arithmetic2.V.EffectiveForm
open MatrixLinearNs110

namespace AbelianHeightsNs298

theorem exp_le_of_log_lem_10 {G : ℕ → ℕ} (hG : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) (g : ℕ) :
    Real.exp (G g) ≤ (G^[99] g : ℕ) := by
  have coreArithmeticDef_2274 : id ≤ G := fun b => by
    have h : b + 2 < (b + 2) ^ (b + 2) := Nat.lt_pow_self (by omega)
    exact (show b ≤ b + 2 by omega).trans (h.le.trans (hG.2 b))
  have h1 : 1 ≤ G g := le_trans (Nat.succ_le_of_lt (by positivity)) (hG.2 g)
  have h3 : 3 ^ G g ≤ G (G g) := by
    calc 3 ^ G g ≤ (G g + 2) ^ G g := Nat.pow_le_pow_left (by omega) _
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (G g) := hG.2 _
  have h_step_hyp_53004 : G (G g) ≤ G^[99] g := by
    have := Function.iterate_add_apply G 97 2 g
    rw [show 97 + 2 = 99 from rfl] at this
    rw [this]
    exact Function.id_le_iterate_of_id_le coreArithmeticDef_2274 97 (G^[2] g)
  have he : Real.exp (G g) ≤ (3 : ℝ) ^ G g := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le
      (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  calc Real.exp (G g) ≤ (3 : ℝ) ^ G g := he
    _ ≤ (G^[99] g : ℕ) := by exact_mod_cast h3.trans h_step_hyp_53004

end AbelianHeightsNs298

theorem AbelianHeightsNs298 : IsWittSubspaceEqPred910 := by
  intro G G' hL hP g d matrix_linear_eq_lem_5466 y hy hg a b
  have sums := artin_galois_eq_lem_5076
  have core_arithmetic_exists_lem_828 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp at hg
    · exact h
  have : Nonempty (Fin d × Fin d) := ⟨(⟨0, core_arithmetic_exists_lem_828⟩, ⟨0, core_arithmetic_exists_lem_828⟩)⟩
  have hg1 : finrank ℚ ℚ ≤ g := by rw [Module.finrank_self]; omega
  set ε : ℝ := 1 / (g + 1) with h_step_hyp_16728
  have hε : 0 < ε := by positivity
  set B : ℝ := (G g : ℝ)
  have hB := hP g d matrix_linear_eq_lem_5466
  set P : ℤ := ∏ i, ∏ j ∈ Finset.Ioi i, (y i - y j) with h_step_hyp_50862
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj =>
    sub_ne_zero.2 (hy.ne (Finset.mem_Ioi.1 hj).ne)
  have h_integral_hyp_2 : 0 < sum_mem_of_ideal_lem_10 P :=
    Finset.prod_pos fun p hp => by exact_mod_cast Nat.pos_of_mem_primeFactors hp
  have key := hB ℚ hg1 (fun i => (y i : ℚ)) (Int.cast_injective.comp hy)
  have hH : diffHeight (fun i => (y i : ℚ)) =
      Real.log ((⨆ p : Fin d × Fin d, |y p.1 - y p.2| : ℤ) : ℝ) := by
    have := Rat.logHeight_eq_max_abs_of_gcd_eq_one hg
    refine Eq.trans ?_ this
    unfold diffHeight
    congr 1
    ext p
    simp
  have hS : primeSum (IsFinPlaceAbsExistsPred fun i => (y i : ℚ)) ≤ Real.log (sum_mem_of_ideal_lem_10 P) := by
    obtain ⟨hfin, hsum⟩ := sums.2.2.2 P hP0
    rw [← hsum]
    refine (sums.1 ℚ _ _).2 hfin ?_
    intro w hw
    obtain ⟨i, j, a', b', hij, hlt⟩ := hw
    obtain ⟨c, hc⟩ := MatrixLinearNs110.WittSubspaceNs568.prod_mem_lem_28 y hij
    show w (P : ℚ) < 1
    have h1 : w ((y a' : ℚ) - y b') ≤ 1 := by
      have := MatrixLinearNs110.WittSubspaceNs568.core_arithmetic_le_lem_4066 w (y a' - y b')
      push_cast at this
      exact this
    rw [h_step_hyp_50862, hc]
    push_cast
    rw [map_mul]
    calc w ((y i : ℚ) - y j) * w (c : ℚ) ≤ w ((y i : ℚ) - y j) * 1 :=
          mul_le_mul_of_nonneg_left (MatrixLinearNs110.WittSubspaceNs568.core_arithmetic_le_lem_4066 w c) (apply_nonneg w _)
      _ < 1 := by rw [mul_one]; exact hlt.trans_le h1
  rw [hH, NumberField.discr_rat] at key
  simp only [Int.cast_one, abs_one, Real.log_one, add_zero] at key
  set M : ℤ := ⨆ p : Fin d × Fin d, |y p.1 - y p.2| with hM
  have hab : |y a - y b| ≤ M :=
    le_ciSup (f := fun p : Fin d × Fin d => |y p.1 - y p.2|) (Set.finite_range _).bddAbove (a, b)
  have hab' : |((y a : ℝ) - y b)| ≤ (M : ℝ) := by exact_mod_cast hab
  have hR : 0 ≤ Real.exp B * sum_mem_of_ideal_lem_10 P ^ (1 + ε) := by positivity
  have matrix_linear_eq_lem_5150 : Real.exp B ≤ (G' g : ℝ) :=
    (AbelianHeightsNs298.exp_le_of_log_lem_10 hL.1 g).trans (by exact_mod_cast hL.2 g)
  calc |((y a : ℝ) - y b)| ≤ (M : ℝ) := hab'
    _ ≤ Real.exp B * sum_mem_of_ideal_lem_10 P ^ (1 + ε) := by
      rcases le_or_gt (M : ℝ) 0 with h | h
      · exact h.trans hR
      · rw [← Real.exp_log h, Real.rpow_def_of_pos h_integral_hyp_2, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left hS (by linarith : (0 : ℝ) ≤ 1 + ε)
        nlinarith
    _ ≤ (G' g : ℝ) * sum_mem_of_ideal_lem_10 P ^ (1 + ε) := by gcongr

end Arithmetic2.MilnorWood.PolynomialRingsNs966

import Proofs.CoreArithmetic.CoreArithmeticNs2522Right
import Proofs.SchemesCurves.CoreArithmeticNs2522NcardLe108
import Proofs.AbelianHeights.CoreArithmeticNs2522AbelianHeightsNe
import Proofs.CoreArithmetic.CoreArithmeticNs2522NcardAbsExists
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticExistsPart5
import Proofs.CoreArithmetic.CoreArithmeticNs2522Disjoint

namespace CoreArithmeticNs2522

open Finset

open private ncard_le_lem_38 ncard_abs_le_lem_16 from Proofs.SchemesCurves.CoreArithmeticNs2522NcardLe108

private theorem sum_le_lem_468 (f : ℕ → ℕ → ℕ) {g k t : ℕ} (h : g + k ≤ t) :
    f g k ≤ ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k :=
  (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))).trans
    (single_le_sum (f := fun g => ∑ k ∈ range (t + 1), f g k) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega)))

theorem PolynomialRingsNs1366.ArtinGaloisNs3030.ncard_le_lem_32 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (matrix_linear_dvd_of_ideal_prime_lem : WittSubspaceNs424.PolynomialRingsNs780 e C)
    {g k t : ℕ} {X : PolynomialRingsNs1366 g k ⊤} (ht : g + k ≤ t) (h : X.ArtinGaloisNs3030 (sumDef_604 e t)) :
    X.finrank_abs_zmod_ne_zero_lem.encard ≤ sumDef_68 e C t := by
  have h_dvd_hyp_98 : 8 ∣ 2 * coreArithmeticDef_1530 g := ((pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)).mul_right _).mul_left 2
  refine (h.ncard_abs_le_of_finrank_lem matrix_linear_dvd_of_ideal_prime_lem (abelian_heights_ne_zero_lem_286 le_rfl ((by norm_num : 4 ∣ 8).trans h_dvd_hyp_98))
    (by rw [coreArithmeticDef_1530]; positivity) h_dvd_hyp_98 (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) rfl rfl
    ((Nat.factorial_dvd_factorial ?_).mul_left 2)).trans (Nat.cast_le.2 ?_)
  · refine le_trans ?_ (sum_le_lem_468 _ ht)
    exact le_rfl
  · unfold sumDef_68
    refine le_trans ?_ (sum_le_lem_468 _ ht)
    exact le_rfl

theorem core_arithmetic_eq_lem_21144 : IsCoreArithmeticEqPred1888 := by
  intro e C matrix_linear_dvd_of_ideal_prime_lem g d K _ A hK hA
  obtain ⟨Γ, X, i₀, i₁, hX⟩ := ncard_abs_exists_of_finrank_lem A (add_le_add hA hK)
  obtain ⟨Y, hY⟩ := core_arithmetic_eq_lem_11228 _ Γ X i₀
  have hG : 8 * SchemesCurvesGaloisNs4.dim A * Γ.index ≤ 8 * g * coreArithmeticDef_2448 (g + d) := by gcongr
  have bound := ncard_le_lem_38 core_arithmetic_eq_lem_17762 (c := fun t => (coreArithmeticDef_1506 (t + sumDef_604 e t)).factorial)
    (B := sumDef_68 e C) (fun _ => Nat.factorial_ne_zero _) (fun t g k X ht => (em _).imp
      (PolynomialRingsNs1366.ArtinGaloisNs3030.ncard_le_lem_32 matrix_linear_dvd_of_ideal_prime_lem ht) (X.core_arithmetic_exists_lem_442 (Nat.add_le_add_right ht _)
        (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) (even_two_mul _))) _ _ 1 Y hG (Nat.lt_succ_of_le hG)
  rw [Nat.cast_one, one_mul] at bound
  have k := hX.trans (hY.trans bound)
  exact ⟨(ncard_abs_le_lem_16 A).trans k, k⟩

end CoreArithmeticNs2522

module
public import Proofs.ZetaLSeries.LinearRecurrenceNs154PrimeExistsPred162

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154

namespace ZetaLSeriesNs10

def IsPrimeLePred40 (n : ℕ) : ℝ := if n.Prime then 0 else ArithmeticFunction.vonMangoldt n

theorem zeta_lseries_le_lem_32 (n : ℕ) : 0 ≤ IsPrimeLePred40 n := by
  unfold IsPrimeLePred40
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem zeta_lseries_eq_lem_94 : Summable fun n : ℕ => IsPrimeLePred40 n / (n : ℝ) := by
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (q := 1) (0 : ZMod 1)
  convert h using 2 with n
  unfold IsPrimeLePred40
  congr 1
  split_ifs
  · rfl
  · simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 0]

theorem matrix_linear_le_lem_30 (x : ℝ) (n : ℕ) : 0 ≤ IsPrimeLePred40 n / (n : ℝ) ^ x :=
  div_nonneg (zeta_lseries_le_lem_32 n) (Real.rpow_nonneg (Nat.cast_nonneg n) x)

theorem supp_tot_deg_le_of_mvpoly_poly_lem_4 (x : ℝ) (hx : 1 ≤ x) (n : ℕ) :
    IsPrimeLePred40 n / (n : ℝ) ^ x ≤ IsPrimeLePred40 n / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [IsPrimeLePred40]
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    apply div_le_div_of_nonneg_left (zeta_lseries_le_lem_32 n) hpos
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le h1 hx

end ZetaLSeriesNs10

open ZetaLSeriesNs10 in
theorem sum_eq_lem_910 : ZetaLSeriesNs10 := by
  refine ⟨∑' n : ℕ, IsPrimeLePred40 n / (n : ℝ), fun x hx => ?_⟩
  have hs : Summable fun n : ℕ => IsPrimeLePred40 n / (n : ℝ) ^ x :=
    Summable.of_nonneg_of_le (matrix_linear_le_lem_30 x) (supp_tot_deg_le_of_mvpoly_poly_lem_4 x hx.le) zeta_lseries_eq_lem_94
  exact ⟨hs, hs.tsum_le_tsum (supp_tot_deg_le_of_mvpoly_poly_lem_4 x hx.le) zeta_lseries_eq_lem_94⟩

end Arithmetic2.LinearRecurrenceNs154

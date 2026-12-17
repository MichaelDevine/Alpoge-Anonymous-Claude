module
public import Proofs.Polynomial.PolyPrimeCoprime4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011

namespace AuxNs956

def primeDef_46 (n : ℕ) : ℝ := if n.Prime then 0 else ArithmeticFunction.vonMangoldt n

theorem aux_le_lem_8363 (n : ℕ) : 0 ≤ primeDef_46 n := by
  unfold primeDef_46
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem aux_lem_33005 : Summable fun n : ℕ => primeDef_46 n / (n : ℝ) := by
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (q := 1) (0 : ZMod 1)
  convert h using 2 with n
  unfold primeDef_46
  congr 1
  split_ifs
  · rfl
  · simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 0]

theorem aux_le_lem_69 (x : ℝ) (n : ℕ) : 0 ≤ primeDef_46 n / (n : ℝ) ^ x :=
  div_nonneg (aux_le_lem_8363 n) (Real.rpow_nonneg (Nat.cast_nonneg n) x)

theorem aux_sym_5917 (x : ℝ) (hx : 1 ≤ x) (n : ℕ) :
    primeDef_46 n / (n : ℝ) ^ x ≤ primeDef_46 n / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [primeDef_46]
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    apply div_le_div_of_nonneg_left (aux_le_lem_8363 n) hpos
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le h1 hx

end AuxNs956

open AuxNs956 in
theorem aux_lem_12164 : AuxNs956 := by
  refine ⟨∑' n : ℕ, primeDef_46 n / (n : ℝ), fun x hx => ?_⟩
  have hs : Summable fun n : ℕ => primeDef_46 n / (n : ℝ) ^ x :=
    Summable.of_nonneg_of_le (aux_le_lem_69 x) (aux_sym_5917 x hx.le) aux_lem_33005
  exact ⟨hs, hs.tsum_le_tsum (aux_sym_5917 x hx.le) aux_lem_33005⟩

end aux_sym_5167.AuxNs6011

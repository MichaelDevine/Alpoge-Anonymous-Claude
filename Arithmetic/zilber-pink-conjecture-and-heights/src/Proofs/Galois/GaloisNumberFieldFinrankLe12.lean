import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Galois.GaloisNumberFieldFinrank11
import Proofs.Galois.GaloisNumberFieldIdeal10
import Proofs.Galois.GaloisNumberFieldFinrankEq8
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.NumberField.NumberFieldPlaceFinrank72
import Proofs.NumberField.NumberFieldPlaceFinrankEq45

namespace AuxNs288
namespace AuxNs1312

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem finrank_le_lem_52 (σ : Gal(L/K)) (n : ℕ) :
    (AuxNs4586.idealDef_27 σ n : ℝ) ≤
      cardDef_108 σ * Module.finrank ℚ L * (if IsPrimePow n then (1 : ℝ) else 0) := by
  have hG : (0 : ℝ) < Nat.card Gal(L/K) := by exact_mod_cast Nat.card_pos
  have hC : (1 : ℝ) ≤ ({τ | IsConj σ τ} : Set Gal(L/K)).ncard := by
    have : 0 < ({τ | IsConj σ τ} : Set Gal(L/K)).ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨σ, IsConj.refl σ⟩
    exact_mod_cast this
  have hL : (0 : ℝ) ≤ Module.finrank ℚ L := by positivity
  have hD : (0 : ℝ) ≤ cardDef_108 σ * Module.finrank ℚ L := by
    unfold cardDef_108; positivity
  rcases lt_or_ge n 2 with hn | hn
  · have h0 : AuxNs4586.idealDef_27 σ n = 0 := by
      unfold AuxNs4586.idealDef_27
      convert Set.ncard_empty (HeightOneSpectrum (𝓞 K)) using 2
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ aux_sym_6589
      interval_cases n
      · exact v.ne_bot (Ideal.absNorm_eq_zero_iff.1 aux_sym_6589)
      · exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 aux_sym_6589)
    rw [h0]; simp only [Nat.cast_zero]
    split_ifs <;> nlinarith
  · have aux_sym_5417 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have h1 := AuxNs4586.log_le_lem_399 σ n
    have h2 := AuxNs4586.finrank_card_le_lem_6 σ n
    have hc0 : (0 : ℝ) ≤ AuxNs4586.idealDef_27 σ n := Nat.cast_nonneg _
    have h3 : (Nat.card Gal(L/K) : ℝ) * ((AuxNs4586.idealDef_27 σ n : ℝ) * Real.log n) ≤
        Module.finrank ℚ L * ArithmeticFunction.vonMangoldt n :=
      le_trans (mul_le_mul_of_nonneg_left h1 hG.le) h2
    split_ifs with hpp
    · have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log n :=
        ArithmeticFunction.vonMangoldt_le_log
      have h4 : (Nat.card Gal(L/K) : ℝ) * (AuxNs4586.idealDef_27 σ n : ℝ) ≤ Module.finrank ℚ L := by
        have : (Nat.card Gal(L/K) : ℝ) * (AuxNs4586.idealDef_27 σ n : ℝ) * Real.log n ≤
            Module.finrank ℚ L * Real.log n := by
          nlinarith [mul_le_mul_of_nonneg_left hΛ hL]
        exact le_of_mul_le_mul_right this aux_sym_5417
      have h5 : (AuxNs4586.idealDef_27 σ n : ℝ) ≤ Module.finrank ℚ L / Nat.card Gal(L/K) := by
        rw [le_div_iff₀ hG]; linarith
      have aux_sym_10106 : Module.finrank ℚ L / (Nat.card Gal(L/K) : ℝ) ≤
          cardDef_108 σ * Module.finrank ℚ L := by
        unfold cardDef_108
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hG]
        nlinarith
      linarith
    · have hΛ : ArithmeticFunction.vonMangoldt n = 0 :=
        ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hpp
      rw [hΛ, mul_zero] at h3
      have : (AuxNs4586.idealDef_27 σ n : ℝ) * Real.log n ≤ 0 := by
        by_contra hcon
        push Not at hcon
        nlinarith [mul_pos hG hcon]
      have : (AuxNs4586.idealDef_27 σ n : ℝ) ≤ 0 := by
        by_contra hcon
        push Not at hcon
        nlinarith [mul_pos hcon aux_sym_5417]
      simp only [mul_zero]
      exact this

theorem finrank_finset_le_lem_2 (σ : Gal(L/K)) (x : ℝ) (hx : 0 ≤ x) :
    (numberFieldIdealDef (galoisNumberFieldIdealDef σ) x : ℝ) ≤
      cardDef_108 σ * Module.finrank ℚ L * (((Finset.Iic ⌊x⌋₊).filter IsPrimePow).card : ℝ) := by
  rw [AuxNs4586.finset_sum_eq_lem_94, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have := finrank_le_lem_52 σ n
  split_ifs at this ⊢ <;> simpa using this

end AuxNs1312
end AuxNs288

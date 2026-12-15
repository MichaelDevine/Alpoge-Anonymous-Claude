module
public import Proofs.ArtinGalois.QuantitativeCombinatoricsGraphNs232
public import Proofs.ArtinGalois.QuantitativeLogSumLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1474

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_ne_of_prime_lem (ϖ : 𝓞 L) (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w : CombinatoricsGraphNs232 L, ∀ P : Nat.Primes, P ∈ w.IsMultiplicativeSpectrumPoint → C ≤ ((P : ℕ) : ℝ) → ∀ n : ℕ,
      ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → IsUnit (w.matrix_linear_exists_lem_470 P n (τ • ϖ) - w.matrix_linear_exists_lem_470 P n (τ' • ϖ)) := by
  classical
  refine ⟨1 + ∑ τ : L ≃ₐ[ℚ] L, ∑ τ' : L ≃ₐ[ℚ] L, ((Algebra.norm ℤ (τ • ϖ - τ' • ϖ)).natAbs : ℝ), ?_, ?_⟩
  · have h : 0 ≤ ∑ τ : L ≃ₐ[ℚ] L, ∑ τ' : L ≃ₐ[ℚ] L, ((Algebra.norm ℤ (τ • ϖ - τ' • ϖ)).natAbs : ℝ) := by
      positivity
    linarith
  intro w P hP hC n τ τ' coeff_ne_zero_of_val_lem
  rw [← map_sub]
  set x : 𝓞 L := τ • ϖ - τ' • ϖ with hx
  have hx0 : x ≠ 0 := sub_ne_zero.2 (hconj τ τ' coeff_ne_zero_of_val_lem)
  have val_fld_4070 : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.2 hx0
  have h_exp_lt_hyp_6 : ((Algebra.norm ℤ x).natAbs : ℝ) < ((P : ℕ) : ℝ) := by
    have core_arithmetic_prop_lem_2620 := Finset.single_le_sum (f := fun τ'' : L ≃ₐ[ℚ] L => ((Algebra.norm ℤ (τ • ϖ - τ'' • ϖ)).natAbs : ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ τ')
    have hout := Finset.single_le_sum
      (f := fun τ'' : L ≃ₐ[ℚ] L => ∑ h_step_hyp_42800 : L ≃ₐ[ℚ] L, ((Algebra.norm ℤ (τ'' • ϖ - h_step_hyp_42800 • ϖ)).natAbs : ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ τ)
    have h1 : ((Algebra.norm ℤ x).natAbs : ℝ) ≤
        ∑ τ : L ≃ₐ[ℚ] L, ∑ τ' : L ≃ₐ[ℚ] L, ((Algebra.norm ℤ (τ • ϖ - τ' • ϖ)).natAbs : ℝ) := core_arithmetic_prop_lem_2620.trans hout
    linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod ((P : ℕ) ^ 0)) := by rw [pow_zero]; infer_instance
    exact isUnit_of_subsingleton _
  · by_contra h_eq_hyp_2426
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hdvd := ArtinGaloisNs2526.artin_galois_dvd_of_prime_zmod_lem P n _ h_eq_hyp_2426
    have h1 : w.matrix_linear_exists_lem_470 P 1 x = 0 := by
      rw [← w.zmod_eq_lem_788 hP hn x, ← ZMod.natCast_zmod_val (w.matrix_linear_exists_lem_470 P n x), map_natCast]
      exact (CharP.cast_eq_zero_iff (ZMod ((P : ℕ) ^ 1)) ((P : ℕ) ^ 1) _).2 (by rw [pow_one]; exact hdvd)
    have hd := w.artin_galois_mem_lem_360 hP h1
    have hle : (P : ℕ) ≤ (Algebra.norm ℤ x).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.2 val_fld_4070) (Int.natCast_dvd.1 hd)
    have hle' : ((P : ℕ) : ℝ) ≤ (Algebra.norm ℤ x).natAbs := by exact_mod_cast hle
    linarith

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1474

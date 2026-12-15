module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
import Proofs.ConvexMeasure.ConeConvexMeasureEq
import Proofs.CoreArithmetic.AnalyticZeroFreePrimeCardExists
import Proofs.ConvexMeasure.AnalyticZeroFreeMvpolyPoly60
import Proofs.CoreArithmetic.ConvexMeasureNs1320MvpolyPoly60

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs200
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L)

def zmodPrimeZmodDef {P : Nat.Primes} {n : ℕ} (σ : ZMod ((P : ℕ) ^ n))
    (E : Fin 2 × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)) : Fin 2 × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n) :=
  fun i o => if i.1 = 0 then E i o + σ * E (1, i.2) o else E i o

theorem artin_galois_eq_of_prime_zmod_lem_38 {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) {n : ℕ} {A : Fin 2 × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, ConvexMeasureNs1910 n (A i)) (hle : ∀ τ k μ, A (0, τ) k μ ≤ A (1, τ) k μ)
    {ε : ℝ} {E : Fin 2 × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)} {V : Fin 2 → towerBound → 𝓞 L}
    (hE : w.IsPrimeZmodPropPred2 P n ε E V)
    (σ : ZMod ((P : ℕ) ^ n)) :
    (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P n (A i) (zmodPrimeZmodDef σ E i)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P n (A i) (E i) := by
  classical
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hU : MatrixLinearNs1134 fun o i => E i o := by convert hE.1
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · simp only [CombinatoricsGraphNs232.cone_2, dif_neg h7]
  change w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n A (zmodPrimeZmodDef σ E) = w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n A E
  rw [CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_6 _ P h7, CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_6 _ P h7]
  congr 1
  have coeff_ne_zero_of_val_lem : ∀ τ : L ≃ₐ[ℚ] L, ((0, τ) : Fin 2 × (L ≃ₐ[ℚ] L)) ≠ (1, τ) := fun τ h => by simp at h
  let H : Finset (L ≃ₐ[ℚ] L) → Fin 2 × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n) :=
    fun T i o => if i.1 = 0 ∧ i.2 ∈ T then E i o + σ * E (1, i.2) o else E i o
  have step : ∀ (T : Finset (L ≃ₐ[ℚ] L)) (a : L ≃ₐ[ℚ] L), a ∉ T →
      H (insert a T) = zmodZmodDef_24 (H T) (0, a) (1, a) σ := by
    intro T a h_step_hyp_25766
    funext i o
    rcases i with ⟨k, τ⟩
    fin_cases k
    · by_cases h : τ = a
      · subst h; simp [H, zmodZmodDef_24, h_step_hyp_25766]
      · simp [H, zmodZmodDef_24, Function.update_apply, h]
    · simp [H, zmodZmodDef_24, Function.update_apply]
  have key : ∀ T : Finset (L ≃ₐ[ℚ] L), (MatrixLinearNs1134 fun o i => H T i o) ∧
      Cone.ideal_mem_of_mvpoly_poly_lem (w.combinatoricsGraphDef_32.sys P h7) n A (fun o i => H T i o) = Cone.ideal_mem_of_mvpoly_poly_lem (w.combinatoricsGraphDef_32.sys P h7) n A fun o i => E i o := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : H ∅ = E := by funext i o; simp [H]
      rw [h0]
      exact ⟨hU, rfl⟩
    | @insert a T h_step_hyp_25766 ih =>
      rw [step T a h_step_hyp_25766]
      refine ⟨AnalyticZeroFree.ConvexMeasureNs1320.core_arithmetic_eq_lem_11714 ih.1 (coeff_ne_zero_of_val_lem a) σ, ?_⟩
      rw [← ih.2]
      have h_diff_on_diff_eventually_hyp : ∀ m, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ), A (0, a) (m + ((0 : Fin 2) : ℕ)) μ ≤ A (1, a) m μ :=
        fun m μ _ => by simpa using hle a m μ
      have h_coeff_eq_hyp_48 := Cone.zmod_eq_lem_790 (w.combinatoricsGraphDef_32.sys P h7) hA (coeff_ne_zero_of_val_lem a) (0 : Fin 2) h_diff_on_diff_eventually_hyp 1 σ ih.1
      rw [← h_coeff_eq_hyp_48]
      congr 1
      funext o i
      by_cases hi : i = (0, a)
      · subst hi; simp [zmodZmodDef_24]
      · simp [zmodZmodDef_24, Function.update_apply, hi]
  have core_arithmetic_eq_lem_7230 : zmodPrimeZmodDef σ E = H Finset.univ := by funext i o; simp [H, zmodPrimeZmodDef]
  rw [core_arithmetic_eq_lem_7230]
  exact (key Finset.univ).2

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs200

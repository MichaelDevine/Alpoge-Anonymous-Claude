module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.ArtinGaloisNs1008FinrankCardEq

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs2342
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem finrank_log_eq_lem (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) :
    w.galoisLogCardDef p = Real.log ((p.1.P : ℕ) : ℝ) / Module.finrank ℚ L := by
  simp only [Ext.galoisLogCardDef]
  rw [← Module.finrank_eq_card_basis w.b]

theorem log_le_lem_656 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) : 0 ≤ w.galoisLogCardDef p := by
  rw [finrank_log_eq_lem]
  exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem log_sum_le_lem_112 (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), (1 / (n : ℝ)) ≤ 1 + Real.log M := by
  calc ∑ n ∈ Finset.range (M + 1), (1 / (n : ℝ))
      = (harmonic M : ℝ) := by
        rw [Finset.sum_range_succ']
        simp [harmonic]
    _ ≤ 1 + Real.log M := harmonic_le_one_add_log M

theorem log_sum_le_lem_28 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) (M : ℕ) (s : Finset (CoreArithmeticNs226 L))
    (hs : ∀ p ∈ s, (p.1.P : ℕ) ≤ M) :
    ∑ p ∈ s, w.galoisLogCardDef p / ((p.1.P : ℕ) : ℝ) ≤ Real.log M * (1 + Real.log M) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset Nat.Primes, ∀ P : Nat.Primes, P ∈ S ↔ (P : ℕ) ≤ M :=
    ⟨(Finset.range (M + 1)).preimage (fun P : Nat.Primes => (P : ℕ))
      (fun a _ b _ hab => Subtype.ext hab), fun _ =>
      (Finset.mem_preimage.trans Finset.mem_range).trans Nat.lt_succ_iff⟩
  let e : Nat.Primes ↪ ℕ := ⟨fun P => (P : ℕ), fun a b hab => Subtype.ext hab⟩
  have hsub : s ⊆ AnalyticZeroFree.Field.Quantitative.IsPrimeAbsPrimeIffPred (L := L) S :=
    fun p hp => (AnalyticZeroFree.Field.Quantitative.finrank_log_prime_iff_lem S p).2 ((hS _).2 (hs p hp))
  have h := AnalyticZeroFree.Field.Quantitative.sum_mem_of_prime_lem (L := L) S (fun P => 1 / ((P : ℕ) : ℝ))
  have h_le_hyp_3986 : 0 ≤ Real.log M := Real.log_natCast_nonneg M
  calc ∑ p ∈ s, w.galoisLogCardDef p / ((p.1.P : ℕ) : ℝ)
      ≤ ∑ p ∈ AnalyticZeroFree.Field.Quantitative.IsPrimeAbsPrimeIffPred (L := L) S,
          w.galoisLogCardDef p / ((p.1.P : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ => div_nonneg (log_le_lem_656 w p) (Nat.cast_nonneg _))
    _ = ∑ P ∈ S.filter (fun P => CoreArithmeticNs3170 L P),
          Real.log ((P : ℕ) : ℝ) * (1 / ((P : ℕ) : ℝ)) := by
        rw [← h]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [finrank_log_eq_lem]
        ring
    _ ≤ ∑ P ∈ S, Real.log M * (1 / ((P : ℕ) : ℝ)) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_).trans
          (Finset.sum_le_sum fun P hP => ?_)
        · intro P _ _
          exact mul_nonneg (Real.log_natCast_nonneg _) (by positivity)
        · have h_eq_hyp_5400 : (P : ℕ) ≤ M := (hS P).1 hP
          exact mul_le_mul_of_nonneg_right
            (Real.log_le_log (by exact_mod_cast P.2.pos) (by exact_mod_cast h_eq_hyp_5400)) (by positivity)
    _ = Real.log M * ∑ n ∈ S.map e, (1 / (n : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_map]
        rfl
    _ ≤ Real.log M * (1 + Real.log M) := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun n _ _ => by positivity)).trans (log_sum_le_lem_112 M)) h_le_hyp_3986
        intro n hn
        obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hn
        exact Finset.mem_range.2 (Nat.lt_succ_of_le ((hS P).1 hP))

theorem log_sum_le_lem_58 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) (Q : ℕ) (s : Finset (CoreArithmeticNs226 L))
    (hs : ∀ p ∈ s, (p.1.P : ℕ) = Q) : ∑ p ∈ s, w.galoisLogCardDef p ≤ Real.log Q := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simpa using Real.log_natCast_nonneg Q
  · have hsub : s ⊆ AnalyticZeroFree.Field.Quantitative.IsPrimeAbsPrimeIffPred (L := L) {p₀.1.P} := fun p hp => by
      rw [AnalyticZeroFree.Field.Quantitative.finrank_log_prime_iff_lem, Finset.mem_singleton]
      exact Subtype.ext ((hs p hp).trans (hs p₀ hp₀).symm)
    have h := AnalyticZeroFree.Field.Quantitative.sum_mem_of_prime_lem (L := L) {p₀.1.P} (fun _ => (1 : ℝ))
    calc ∑ p ∈ s, w.galoisLogCardDef p
        ≤ ∑ p ∈ AnalyticZeroFree.Field.Quantitative.IsPrimeAbsPrimeIffPred (L := L) {p₀.1.P}, w.galoisLogCardDef p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => log_le_lem_656 w p)
      _ = ∑ P ∈ ({p₀.1.P} : Finset Nat.Primes).filter (fun P => CoreArithmeticNs3170 L P),
            Real.log ((P : ℕ) : ℝ) * 1 := by
          rw [← h]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [finrank_log_eq_lem, mul_one]
      _ ≤ ∑ P ∈ ({p₀.1.P} : Finset Nat.Primes), Real.log ((P : ℕ) : ℝ) * 1 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun P _ _ => by rw [mul_one]; exact Real.log_natCast_nonneg _)
      _ = Real.log Q := by
          rw [Finset.sum_singleton, mul_one, hs p₀ hp₀]

end ArtinDedekindLSeries.ArtinGaloisNs2342

end

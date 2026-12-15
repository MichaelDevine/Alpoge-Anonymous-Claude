module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart8
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure428Part2
public import Proofs.WittSubspace.PlacedTensorLiouvilleLogSumLePart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprimePart2
public import Proofs.CombinatoricsGraph.WittSubspaceNs726CombinatoricsGraph498
public import Proofs.WittSubspace.WittSubspaceNs726CoreArithmeticEq

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs726

theorem padic_val_log_le_of_coprime_lem {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {k : ℕ} (E : WittSubspaceNs624 A k) {p : ℤ × ℤ}
    (hp : IsCoprime p.1 p.2) (hoff : E.MatrixLinearNs2764 (primeDef p)) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.PolynomialRingsNs1248) :
    ∃ c : Fin k → ℝ,
      (∀ v, (E.R v : ℝ) * (E.matrixLinearDef_1052 e).artinGaloisDef_56 - (E.matrixLinearDef_1052 e).matrixDef_630 (E.g v) (E.z v) (E.R v) ≤ c v) ∧
      (∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        A.matrixMatrixPrimeDef ℓ (matrixDef_770 p e) (E.polynomialRingsDef_1168 e)) ∧
      ∑ v, Real.log |(E.u v p : ℝ)| * c v ≤ A.tau_2 (matrixDef_770 p e) (E.polynomialRingsDef_1168 e) := by
  classical
  obtain ⟨d', rfl⟩ : ∃ d', e = d' + 1 := ⟨e - 1, by omega⟩
  set D := E.toData2 with hD
  set F : Multiset (Fin k) → A.M.Sub (Fin (d' + 1)) := fun m => AnalyticZeroFree.IsCardNatDegLePred D (d' + 1) m (d' + 1) with hF
  set rep : Fin k → Multiset (Fin k) := fun w => Multiset.replicate (2 * D.R w) w with hrep
  set pre : ℕ → Multiset (Fin k) := fun n =>
    ∑ w ∈ Finset.univ.filter (fun w : Fin k => (w : ℕ) < n), rep w with hpre
  set c : Fin k → ℝ := fun v => ConvexMeasureNs826.matrixLinearDef_900 (F (pre v + rep v)) - ConvexMeasureNs826.matrixLinearDef_900 (F (pre v)) with hc
  have h_sum_mem_hyp_82 : ∀ v : Fin k, Finset.univ.filter (fun w : Fin k => (w : ℕ) < (v : ℕ) + 1) =
      insert v (Finset.univ.filter (fun w : Fin k => (w : ℕ) < v)) := by
    intro v
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
      · exact Or.inr h'
      · exact Or.inl (Fin.ext h')
    · rintro (rfl | h)
      · omega
      · omega
  have hnot : ∀ v : Fin k, v ∉ Finset.univ.filter (fun w : Fin k => (w : ℕ) < v) := by
    intro v
    simp
  have h_step_hyp_60372 : ∀ v : Fin k, pre ((v : ℕ) + 1) = pre v + rep v := by
    intro v
    simp only [hpre]
    rw [h_sum_mem_hyp_82 v, Finset.sum_insert (hnot v), add_comm]
  have core_arithmetic_eq_lem_7230 : pre k = AnalyticZeroFree.combinatoricsGraphDef_600 D := by
    simp only [hpre]
    rw [Finset.filter_true_of_mem (fun w _ => w.isLt)]
    rw [Finset.sum_eq_multiset_sum]
    rfl
  have hsub : ∀ v : Fin k, pre v + rep v ≤ AnalyticZeroFree.combinatoricsGraphDef_600 D := by
    intro v
    rw [← h_step_hyp_60372 v, ← core_arithmetic_eq_lem_7230]
    simp only [hpre]
    exact Finset.sum_le_sum_of_subset (fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      omega)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ v, (E.R v : ℝ) * (E.matrixLinearDef_1052 (d' + 1)).artinGaloisDef_56 - (E.matrixLinearDef_1052 (d' + 1)).matrixDef_630 (E.g v) (E.z v) (E.R v) ≤ c v :=
    fun v => combinatorics_graph_le_lem_1698 E he₁ he v (pre v) (hsub v)
  have hchain : ∀ ℓ : Nat.Primes, ∀ n : ℕ, E.polynomialRingsDef_1168 (d' + 1) ≤ F (pre n) ∧
      ENNReal.ofReal (∑ v ∈ Finset.univ.filter (fun w : Fin k => (w : ℕ) < n),
          (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        (A.pl ℓ).T.rel ((A.IsPolynomialRingsExistsPred102 ℓ (F (pre n))).map (matrixDef_770 p (d' + 1)))
          ((A.IsPolynomialRingsExistsPred102 ℓ (E.polynomialRingsDef_1168 (d' + 1))).map (matrixDef_770 p (d' + 1))) := by
    intro ℓ n
    induction n with
    | zero =>
      have h0 : pre 0 = 0 := by simp [hpre]
      have hF0 : F (pre 0) = E.polynomialRingsDef_1168 (d' + 1) := by
        rw [h0]
        exact AnalyticZeroFree.card_le_lem_1102 D (d' + 1)
      refine ⟨hF0.ge, ?_⟩
      have hemp : Finset.univ.filter (fun w : Fin k => (w : ℕ) < 0) = ∅ := by
        ext w
        simp
      rw [hemp, Finset.sum_empty, ENNReal.ofReal_zero]
      exact zero_le
    | succ n ih =>
      obtain ⟨hle, hrel⟩ := ih
      by_cases hn : n < k
      · set v : Fin k := ⟨n, hn⟩ with core_arithmetic_eq_lem_15176
        have h_eq_hyp_8526 : (v : ℕ) = n := rfl
        have hps := h_step_hyp_60372 v
        rw [h_eq_hyp_8526] at hps
        have matrix_eq_lem_1888 := h_sum_mem_hyp_82 v
        rw [h_eq_hyp_8526] at matrix_eq_lem_1888
        obtain ⟨h_eq_hyp_4536, h_step_hyp_15064⟩ := padic_val_le_of_prime_coprime_lem_4 E hp hoff ℓ d' v (pre n) (2 * D.R v)
        refine ⟨?_, ?_⟩
        · rw [hps]; exact hle.trans h_eq_hyp_4536
        · rw [matrix_eq_lem_1888, Finset.sum_insert (by rw [← h_eq_hyp_8526]; exact hnot v), hps]
          rw [core_arithmetic_eq_of_matrix_lem_112 ℓ (matrixDef_770 p (d' + 1)) hle h_eq_hyp_4536]
          have h_exp_le_hyp_16 : c v = ConvexMeasureNs826.matrixLinearDef_900 (F (pre n + rep v)) - ConvexMeasureNs826.matrixLinearDef_900 (F (pre n)) := by
            simp only [hc, h_eq_hyp_8526]
          rw [h_exp_le_hyp_16]
          refine ENNReal.ofReal_add_le.trans (add_le_add h_step_hyp_15064 hrel)
      · have matrix_eq_lem_1888 : Finset.univ.filter (fun w : Fin k => (w : ℕ) < n + 1) =
            Finset.univ.filter (fun w : Fin k => (w : ℕ) < n) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> intro _ <;> omega
        have hps : pre (n + 1) = pre n := by simp only [hpre]; rw [matrix_eq_lem_1888]
        rw [matrix_eq_lem_1888, hps]
        exact ⟨hle, hrel⟩
  have hc0 : ∀ v, 0 ≤ c v := by
    intro v
    obtain ⟨h_eq_hyp_4536, -⟩ := padic_val_le_of_prime_coprime_lem_4 E hp hoff ⟨2, Nat.prime_two⟩ d' v (pre v) (2 * D.R v)
    have := ConvexMeasureNs826.core_arithmetic_le_lem_1328 h_eq_hyp_4536
    simp only [hc]
    linarith
  have hτ : ∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
      A.matrixMatrixPrimeDef ℓ (matrixDef_770 p (d' + 1)) (E.polynomialRingsDef_1168 (d' + 1)) := by
    intro ℓ
    obtain ⟨-, hrel⟩ := hchain ℓ k
    rw [Finset.filter_true_of_mem (fun w _ => w.isLt), core_arithmetic_eq_lem_7230] at hrel
    have hF' : F (AnalyticZeroFree.combinatoricsGraphDef_600 D) = E.matrix_linear_le_lem_2438 (d' + 1) (d' + 1) :=
      AnalyticZeroFree.card_eq_lem_82 D (by omega)
    rw [hF'] at hrel
    refine hrel.trans ?_
    unfold MatrixLinearNs110.matrixMatrixPrimeDef
    apply CoreArithmeticNs3730.convex_measure_le_lem_2076 (A.pl ℓ).T.toCoreArithmeticNs3730
    calc (A.IsPolynomialRingsExistsPred102 ℓ (E.matrix_linear_le_lem_2438 (d' + 1) (d' + 1))).map (matrixDef_770 p (d' + 1))
        ≤ A.IsPolynomialRingsExistsPred102 ℓ ((E.matrix_linear_le_lem_2438 (d' + 1) (d' + 1)).map (matrixMatrixDef_262 ℚ (matrixDef_770 p (d' + 1)))) := A.convex_measure_eq_of_matrix_lem_88 ℓ _ _
      _ = A.IsPolynomialRingsExistsPred102 ℓ ((E.polynomialRingsDef_1168 (d' + 1)).map (matrixMatrixDef_262 ℚ (matrixDef_770 p (d' + 1)))) := by
        rw [WittSubspaceNs838.matrix_linear_eq_lem_1740, ← E.matrix_linear_eq_lem_7538 (d' + 1) hoff.1, E.matrix_le_lem_62 (d' + 1) hoff]
  refine ⟨c, polynomial_rings_le_of_mvpoly_poly_lem_152, hτ, ?_⟩
  set s : Finset Nat.Primes := Finset.univ.biUnion fun v =>
    (WittSubspaceNs838.padic_val_prime_abs_ne_zero_lem_2 (WittSubspaceNs838.matrix_linear_ne_zero_lem_648 E hoff v)).toFinset with hs
  have hw : A.ConvexMeasureNs104 (E.polynomialRingsDef_1168 (d' + 1)) := MatrixLinearNs110.witt_subspace_le_lem_1076 E.toData2 E.fin (d' + 1)
  have hfin : ∀ ℓ : Nat.Primes, A.matrixMatrixPrimeDef ℓ (matrixDef_770 p (d' + 1)) (E.polynomialRingsDef_1168 (d' + 1)) ≠ ⊤ :=
    fun ℓ => MatrixLinearNs110.log_ne_zero_of_matrix_lem ℓ (d.summable _ _ hw)
  have h1 : ∀ ℓ : Nat.Primes, ∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v ≤
      A.matrixMatrixPrimeDef_2 ℓ (matrixDef_770 p (d' + 1)) (E.polynomialRingsDef_1168 (d' + 1)) := fun ℓ => by
    rw [MatrixLinearNs110.matrix_ne_lem_22]
    exact (ENNReal.ofReal_le_iff_le_toReal (hfin ℓ)).1 (hτ ℓ)
  have diff_on_diff_exists_lem_8 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h2 : ∀ v, Real.log |(E.u v p : ℝ)| =
      ∑ ℓ ∈ s, (padicValInt ℓ (E.u v p) : ℝ) * Real.log ℓ := by
    intro v
    rw [WittSubspaceNs838.log_sum_mem_of_prime_lem_4 (s := s) (u := E.u v p) (fun ℓ hℓ => by
      rw [hs, Finset.mem_biUnion]
      exact ⟨v, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 hℓ⟩)]
  have hsum := log_prime_eq_of_matrix_lem (A := A) (t := matrixDef_770 p (d' + 1)) (S := E.polynomialRingsDef_1168 (d' + 1)) (d.summable _ _ hw)
  have hnn : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ (matrixDef_770 p (d' + 1)) (E.polynomialRingsDef_1168 (d' + 1)) := fun ℓ =>
    mul_nonneg (diff_on_diff_exists_lem_8 ℓ) (by rw [MatrixLinearNs110.matrix_ne_lem_22]; exact ENNReal.toReal_nonneg)
  calc ∑ v, Real.log |(E.u v p : ℝ)| * c v
      = ∑ v, c v * ∑ ℓ ∈ s, (padicValInt ℓ (E.u v p) : ℝ) * Real.log ℓ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [h2 v, mul_comm]
    _ = ∑ ℓ ∈ s, Real.log ℓ * ∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ ℓ ∈ s, Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ (matrixDef_770 p (d' + 1)) (E.polynomialRingsDef_1168 (d' + 1)) :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h1 ℓ) (diff_on_diff_exists_lem_8 ℓ)
    _ ≤ A.tau_2 (matrixDef_770 p (d' + 1)) (E.polynomialRingsDef_1168 (d' + 1)) := by
        unfold MatrixLinearNs110.tau_2
        exact hsum.sum_le_tsum s (fun ℓ _ => hnn ℓ)

end ArtinDedekindLSeries.CoreArithmeticNs1810

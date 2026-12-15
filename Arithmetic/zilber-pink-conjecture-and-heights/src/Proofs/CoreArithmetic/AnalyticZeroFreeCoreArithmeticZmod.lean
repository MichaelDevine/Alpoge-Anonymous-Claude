module
public import Proofs.CoreArithmetic.AnalyticZeroFreeZmod296
public import Proofs.CoreArithmetic.AnalyticZeroFreeZmodAbsZmod

@[expose] public section

open scoped BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem core_arithmetic_prop_of_zmod_lem_28 (n k m : ℕ) [NeZero m] (hk : k ≤ n) (a c : ℤ) (ℓ H : ℕ → towerBound → ℤ) (ε : ℕ → ℝ)
    {w : ℝ} (hw : 0 ≤ w)
    (hY : ∀ j < n + 1, ∃ (Q : ℕ) (_ : NeZero Q) (Y : towerBound → ZMod Q), MatrixLinearNs1134 Y ∧ ℓ j = core_arithmetic_iff_lem_206 Y ∧ (m : ℝ) / Q ≤ ε j)
    (hI : ∀ j < n + 1, Indep (ℓ j) (zmodDef_296 (n + 1) ℓ (j + 1)))
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ j < k, H j = ℓ j) (htop : k < n → H n = ℓ n)
    (hchain : ∀ j, k < j → j < n →
      card_abs_prod_le_lem (fun ω => H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω)) ≤ w) :
    ∃ E : towerBound → (Fin (n + 1) → ZMod m), MatrixLinearNs1134 E ∧
      card_abs_prod_le_lem (fun ω => ∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ matrixLinearDef_666 m (H j) ω) ≤
        ∑ j : Fin (n + 1), ε j + n * w := by
  obtain ⟨G, h_det_hyp_70, h_step_hyp_26470⟩ := core_arithmetic_ne_of_zmod_lem_4 (n + 1) m ℓ ε hY hI
  refine ⟨fun ω => det_eq_lem_342 n k m a c (G ω), core_arithmetic_eq_of_zmod_lem_184 h_det_hyp_70, ?_⟩
  have hsub : ∀ ω, (∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ det_eq_lem_342 n k m a c (G ω) j ≠ matrixLinearDef_666 m (H j) ω) →
      (∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), G ω j ≠ matrixLinearDef_666 m (ℓ j) ω) ∨
        (∃ j ∈ Finset.Ioo k n, H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω)) := by
    intro ω ⟨j, hjk, coeff_ne_zero_of_val_lem⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2⟩ := hcon
    apply coeff_ne_zero_of_val_lem
    have hjl := j.isLt
    by_cases hjn : (j : ℕ) = n
    · have matrix_linear_eq_lem_14132 : k < n := by omega
      have hH : H j = ℓ j := by   rw [hjn]; exact htop matrix_linear_eq_lem_14132
      simp only [det_eq_lem_342]
      rw [if_pos (Or.inr hjn),    h1 j (Finset.mem_univ _), hH]
    · by_cases h_lt_hyp_428 : (j : ℕ) < k
      · simp only [det_eq_lem_342]
        rw [if_pos (Or.inl (by omega)), h1 j (Finset.mem_univ _), polynomial_rings_le_of_mvpoly_poly_lem_152 j h_lt_hyp_428]
      · have hkj : k < j := by omega
        have h_step_hyp_61772 : (j : ℕ) < n := by omega
        simp only [det_eq_lem_342]
        rw [if_neg (by omega)]
        refine zmod_eq_lem_992          (G ω) (fun i => ℓ i ω) (fun i => H i ω) ?_ ?_ ?_ hkj h_step_hyp_61772
        · rw [h1 (Fin.last n) (Finset.mem_univ _)]
          simp only [matrixLinearDef_666, Fin.val_last]
          rw [htop (by omega)]
        · intro i hi hki
          rw [h1 ⟨i, by omega⟩ (Finset.mem_univ _)]
          rfl
        · intro i hki core_arithmetic_prop_lem_2620
          exact h2 i (Finset.mem_Ioo.mpr ⟨hki, core_arithmetic_prop_lem_2620⟩)
  calc card_abs_prod_le_lem (fun ω => ∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ det_eq_lem_342 n k m a c (G ω) j ≠ matrixLinearDef_666 m (H j) ω)
      ≤ card_abs_prod_le_lem (fun ω => (∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), G ω j ≠ matrixLinearDef_666 m (ℓ j) ω) ∨
          (∃ j ∈ Finset.Ioo k n, H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω))) :=
        ConvexMeasureNs72.convex_measure_iff_lem_124 hsub
    _ ≤ card_abs_prod_le_lem (fun ω => ∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), G ω j ≠ matrixLinearDef_666 m (ℓ j) ω) +
          card_abs_prod_le_lem (fun ω => ∃ j ∈ Finset.Ioo k n,
            H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω)) :=
        ConvexMeasureNs72.convex_measure_le_lem_1206 fun ω h1 h2 h => h.elim h1 h2
    _ ≤ ∑ j : Fin (n + 1), ε j + ∑ j ∈ Finset.Ioo k n, w :=
        add_le_add (le_trans (sum_exists_lem_126 _ _) (Finset.sum_le_sum fun j _ => h_step_hyp_26470 j))
          (le_trans (sum_exists_lem_126 _ _) (Finset.sum_le_sum fun j hj =>
            hchain j (Finset.mem_Ioo.mp hj).1 (Finset.mem_Ioo.mp hj).2))
    _ ≤ ∑ j : Fin (n + 1), ε j + n * w := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioo]
        gcongr
        exact_mod_cast (by omega : n - k - 1 ≤ n)

end AnalyticZeroFree

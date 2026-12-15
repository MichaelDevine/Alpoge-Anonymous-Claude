import Proofs.AbelianHeights.EffectiveFormAbelianHeightsNe
import Proofs.WittSubspace.WittSubspaceNs250PolynomialRingsLe
set_option autoImplicit false

namespace SmoothHypersurfaces.EffectiveForm
open NumberField Height Real Module WittSubspaceNs250

theorem witt_subspace_lt_lem_52 : CardStruct32 → IsAbelianHeightsNeZeroPred94 := by
  intro cs b c m p N ι K _ _ _ y τ u J ξ f IsCoreArithmeticLtPred24 coreArithmeticDef_2492 MatrixLinearNs996 linear_recurrence_eq_lem_96 t0 n0 h h' hy
  classical
  choose a ha using convex_measure_prop_lem_8 cs linear_recurrence_eq_lem_96 t0 (fun j => (n0 j).2.1) h
  choose a' t ht ha' using fin cs MatrixLinearNs996 linear_recurrence_eq_lem_96 t0 n0 h h' hy
  have M0 : 0 < N * b.factorial := Nat.mul_pos MatrixLinearNs996 b.factorial_pos
  obtain ⟨s₁, h₁⟩ := matrix_linear_le_lem_16 (fun i => f * mvpoly_poly_eq_lem τ i) fun i => mul_ne_zero linear_recurrence_eq_lem_96 (inf_place_exists_lem t0 i)
  obtain ⟨s₂, h₂⟩ := matrix_linear_le_lem_16 J fun j => (n0 j).2.1
  obtain ⟨s₃, h₃⟩ := matrix_linear_le_lem_16 (fun q : Fin c × Fin p => u q.1 q.2) fun q => (n0 q.1).2.2 q.2
  obtain ⟨s₄, h₄⟩ := matrix_linear_le_lem_16 (fun _ : Unit => ((N * b.factorial : ℕ) : K)) fun _ => Nat.cast_ne_zero.2 M0.ne'
  have k := polynomial_rings_le_lem (fun i => f * mvpoly_poly_eq_lem τ i) (fun i => mul_ne_zero linear_recurrence_eq_lem_96 (inf_place_exists_lem t0 i)) _ _ (s₁ ∪ s₂ ∪ s₃ ∪ s₄)
    (fun w q => h₁ w fun e => q (by simp [e])) ha ha'
  have e : logHeight (fun i => f * mvpoly_poly_eq_lem τ i) = logHeight (mvpoly_poly_eq_lem τ) := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, ← mulHeight_smul_eq_mulHeight (mvpoly_poly_eq_lem τ) linear_recurrence_eq_lem_96]
    rfl
  have sl := log_sum_le_lem_188 M0 (s₁ ∪ s₂ ∪ s₃ ∪ s₄) fun w q => h₄ w (fun e => q (by simp [e])) ()
  have nu := mul_le_mul_of_nonneg_left (abelian_heights_le_lem_14 IsCoreArithmeticLtPred24 coreArithmeticDef_2492 MatrixLinearNs996) (Nat.cast_nonneg (α := ℝ) (finrank ℚ K))
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine ⟨a, a', ?_⟩
  have fs : ∑ w : InfinitePlace K, w.mult * log (w (J (a w))) + ∑ w ∈ s₁ ∪ s₂ ∪ s₃ ∪ s₄, (log (w (J (a' w))) - t w) ≤
      Arithmetic2.V.infPlaceFinPlaceDef_4 J u a a' := by
    rw [Arithmetic2.V.infPlaceFinPlaceDef_4, finsum_eq_sum_of_support_subset (s := s₁ ∪ s₂ ∪ s₃ ∪ s₄) _ fun w q => by
      by_contra r
      refine q ?_
      have r2 := h₂ w (fun e => r (by simp [e])) (a' w)
      have matrix_linear_le_lem_238 := fun i => h₃ w (fun e => r (by simp [e])) (a' w, i)
      simp only at matrix_linear_le_lem_238
      simp only [r2, matrix_linear_le_lem_238, log_one, ne_eq, not_true, exists_false, if_false, sub_zero]]
    refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => sub_le_sub_left ?_ _)
    split_ifs with q
    · obtain e | ⟨-, e⟩ := ht w
      · exact e.ge
      · exact q.elim fun i n => (n (e i)).elim
    · obtain e | ⟨e, -⟩ := ht w
      · exact e ▸ fin_place_ne_zero_lem_16 w
      · exact e.ge
  rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sl] at k
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ (m : ℝ), ← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq] at k
  nlinarith [mul_le_mul_of_nonneg_left fs m0]

end SmoothHypersurfaces.EffectiveForm

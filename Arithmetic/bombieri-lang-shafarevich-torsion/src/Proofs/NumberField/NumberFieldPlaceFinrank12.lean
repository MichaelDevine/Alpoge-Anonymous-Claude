import Proofs.NumberField.NumberFieldFinrankLog
import Proofs.NumberField.NumberFieldPlaceFinrankLe29
set_option autoImplicit false

namespace aux_sym_4033.aux_sym_7037
open NumberField Height Real Module AuxNs1639

theorem aux_lem_8506 : cardDef_39 → numberFieldFinrankLogDef_117 := by
  intro cs b c m p N ι K _ _ _ y τ u J ξ f aux_sym_3044 aux_sym_9404 aux_sym_3759 aux_sym_1305 t0 n0 h h' hy
  classical
  choose a ha using aux_decl_208 cs aux_sym_1305 t0 (fun j => (n0 j).2.1) h
  choose a' t ht ha' using fin cs aux_sym_3759 aux_sym_1305 t0 n0 h h' hy
  have M0 : 0 < N * b.factorial := Nat.mul_pos aux_sym_3759 b.factorial_pos
  obtain ⟨s₁, h₁⟩ := aux_sym_112 (fun i => f * aux_sym_62 τ i) fun i => mul_ne_zero aux_sym_1305 (aux_sym_5071 t0 i)
  obtain ⟨s₂, h₂⟩ := aux_sym_112 J fun j => (n0 j).2.1
  obtain ⟨s₃, h₃⟩ := aux_sym_112 (fun q : Fin c × Fin p => u q.1 q.2) fun q => (n0 q.1).2.2 q.2
  obtain ⟨s₄, h₄⟩ := aux_sym_112 (fun _ : Unit => ((N * b.factorial : ℕ) : K)) fun _ => Nat.cast_ne_zero.2 M0.ne'
  have k := aux_sym_33 (fun i => f * aux_sym_62 τ i) (fun i => mul_ne_zero aux_sym_1305 (aux_sym_5071 t0 i)) _ _ (s₁ ∪ s₂ ∪ s₃ ∪ s₄)
    (fun w q => h₁ w fun e => q (by simp [e])) ha ha'
  have e : logHeight (fun i => f * aux_sym_62 τ i) = logHeight (aux_sym_62 τ) := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, ← mulHeight_smul_eq_mulHeight (aux_sym_62 τ) aux_sym_1305]
    rfl
  have sl := log_sum_lem_10 M0 (s₁ ∪ s₂ ∪ s₃ ∪ s₄) fun w q => h₄ w (fun e => q (by simp [e])) ()
  have nu := mul_le_mul_of_nonneg_left (aux_sym_373 aux_sym_3044 aux_sym_9404 aux_sym_3759) (Nat.cast_nonneg (α := ℝ) (finrank ℚ K))
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine ⟨a, a', ?_⟩
  have fs : ∑ w : InfinitePlace K, w.mult * log (w (J (a w))) + ∑ w ∈ s₁ ∪ s₂ ∪ s₃ ∪ s₄, (log (w (J (a' w))) - t w) ≤
      aux_sym_5167.V.aux_sym_5267 J u a a' := by
    rw [aux_sym_5167.V.aux_sym_5267, finsum_eq_sum_of_support_subset (s := s₁ ∪ s₂ ∪ s₃ ∪ s₄) _ fun w q => by
      by_contra r
      refine q ?_
      have r2 := h₂ w (fun e => r (by simp [e])) (a' w)
      have aux_sym_1252 := fun i => h₃ w (fun e => r (by simp [e])) (a' w, i)
      simp only at aux_sym_1252
      simp only [r2, aux_sym_1252, log_one, ne_eq, not_true, exists_false, if_false, sub_zero]]
    refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => sub_le_sub_left ?_ _)
    split_ifs with q
    · obtain e | ⟨-, e⟩ := ht w
      · exact e.ge
      · exact q.elim fun i n => (n (e i)).elim
    · obtain e | ⟨e, -⟩ := ht w
      · exact e ▸ aux_le_lem_10587 w
      · exact e.ge
  rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sl] at k
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ (m : ℝ), ← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq] at k
  nlinarith [mul_le_mul_of_nonneg_left fs m0]

end aux_sym_4033.aux_sym_7037

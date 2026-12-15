import Proofs.WittSubspace.WittSubspaceNs2Iff

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_1880 : IsMatrixLinearEqPred1006 := by
  intro pl V cg lm d
  obtain ⟨A, hA, hp⟩ := pl.patch d
  refine ⟨2 * A, by positivity, ?_⟩
  intro F K _ _ _ _ _ _ n C hd P X s r N g n₀ n₁ b u η B e S ν h_step_hyp_59480 hmo hgen hg h₀ h₁ hodd log_height_finrank_le_lem_62 ⟨κ, hκ, h_step_hyp_27266, h_step_hyp_39124⟩ hS
  have hL := (pl.plain F).2.2.2.1
  have hB : 0 ≤ B := by simpa using h_step_hyp_27266 ∅
  have hn : 0 ≤ ∑ l ∈ S, val_iff_lem_8 l := Finset.sum_nonneg fun l _ => (P.fin_place_log_lt_lem l).le
  have h1 : ∀ l, ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F, l ∈ S → (∀ w i j, l (c₀ w i j) ≤ Real.exp (κ l)) ∧
      ∀ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
        (∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, ∀ i j, l (c w i j - c₀ w i j) < Real.exp (-κ l)) → (∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, (c w).det ≠ 0) ∧
          ∀ v β, WittSubspaceWeightNs2 v l → ⇑v = matrix_linear_le_lem_4 β → CoreArithmeticNs3170 β X b (convex_measure_le_of_zmod_lem n₀ n₁) (matrix_linear_eq_lem_120 e c) (ν l) := fun l => by
    by_cases hl : l ∈ S
    · obtain ⟨v, t, core_arithmetic_eq_lem_15176, ht, ev, h_step_hyp_47996⟩ := h_step_hyp_39124 l (hS l hl).1
      obtain ⟨c₀, h⟩ := lm F K n C X s N g (ν l) b l _ e v t (κ l) h_step_hyp_59480 hgen hg (fun w => witt_subspace_le_lem_868 h₀ h₁)
        (by simp [convex_measure_le_of_zmod_lem]) (hS l hl).1 (hS l hl).2 log_height_finrank_le_lem_62 core_arithmetic_eq_lem_15176 ht (hκ l) ev h_step_hyp_47996
      exact ⟨c₀, fun _ => h⟩
    · exact ⟨0, fun h => (hl h).elim⟩
  choose c₀ hc₀ using h1
  have h2 : ∀ k : Fin g, ∃ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
      (∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, (c w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c w i j)) ≤ 2 * A * (B + ∑ l ∈ S, val_iff_lem_8 l + IsSumLtPred F + 1)) ∧
      ∀ l ∈ S, ν l = k → ∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, ∀ i j, l (c w i j - c₀ l w i j) < Real.exp (-κ l) := fun k => by
    choose z hz hz' using fun w => hp F hd (Fin (dim g w) × Fin (dim g w)) (S.filter fun l => ν l = k)
      (fun l x => c₀ l w x.1 x.2) κ fun l hl => ⟨hκ l, fun x => (hc₀ l (Finset.mem_filter.1 hl).1).1 w _ _⟩
    have h_step_hyp_31188 : ∀ w, ht (fun x => up (z w x)) ≤ 2 * A * (B + ∑ l ∈ S, val_iff_lem_8 l + IsSumLtPred F + 1) := fun w => by
      have core_arithmetic_le_lem_1694 := h_step_hyp_27266 (S.filter fun l => ν l = k)
      have y2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun l => ν l = k) S)
        fun l _ _ => (P.fin_place_log_lt_lem l).le
      refine (hz' w).trans ?_
      rw [Finset.sum_add_distrib, mul_comm 2 A, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hA
    by_cases hk : ∃ l ∈ S, ν l = k
    · obtain ⟨l₀, hl₀, hk⟩ := hk
      have h3 : ∀ l ∈ S, ν l = k → ∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, ∀ i j,
          l (Matrix.of (fun i j => z w (i, j)) i j - c₀ l w i j) < Real.exp (-κ l) :=
        fun l hl hk w _ i j => hz w l (Finset.mem_filter.2 ⟨hl, hk⟩) (i, j)
      exact ⟨fun w => .of fun i j => z w (i, j), fun w hw => ⟨((hc₀ l₀ hl₀).2 _ (h3 l₀ hl₀ hk)).1 w hw, fun i =>
        (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨(i, j), rfl⟩)).2.trans (h_step_hyp_31188 w)⟩, h3⟩
    · exact ⟨fun _ => 1, fun w _ => ⟨by simp, fun i => (pl.part.1 _ _ _ _ fun j => by
        by_cases h : i = j <;> simp [Matrix.one_apply, h]).2.trans (h_step_hyp_31188 w)⟩, fun l hl h => (hk ⟨l, hl, h⟩).elim⟩
  choose c hc hc' using h2
  have h4 : ∃ q : F, q ≠ 0 ∧ ht (fun _ : Fin g => up q) ≤ 2 * A * (B + ∑ l ∈ S, val_iff_lem_8 l + IsSumLtPred F + 1) ∧
      ∀ l ∈ S, l q = l (P.π l) := by
    obtain ⟨z, hz, hz'⟩ := hp F hd Unit S (fun l _ => P.π l) val_iff_lem_8 fun l _ =>
      ⟨(P.fin_place_log_lt_lem l).le, fun _ => (P.core_arithmetic_eq_zero_lem_1046 l).le.trans (Real.one_le_exp (P.fin_place_log_lt_lem l).le)⟩
    have h_step_hyp_31188 : ht (fun x => up (z x)) ≤ 2 * A * (B + ∑ l ∈ S, val_iff_lem_8 l + IsSumLtPred F + 1) := by
      refine hz'.trans ?_
      rw [Finset.sum_add_distrib, mul_comm 2 A, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hA
    have h5 : ∀ l ∈ S, l (z ()) = l (P.π l) := fun l hl => by
      have core_arithmetic_le_lem_1694 := hz l hl ()
      rw [← P.size] at core_arithmetic_le_lem_1694
      have y2 := l.add_le (z () - P.π l) (P.π l)
      have h_val_hyp_172 := l.add_le (z ()) (P.π l - z ())
      have IsWittSubspaceLtPred50 : l (P.π l - z ()) = l (z () - P.π l) := l.1.map_sub _ _
      rw [sub_add_cancel, max_eq_right core_arithmetic_le_lem_1694.le] at y2
      rw [add_sub_cancel, IsWittSubspaceLtPred50] at h_val_hyp_172
      exact le_antisymm y2 ((le_max_iff.1 h_val_hyp_172).resolve_right core_arithmetic_le_lem_1694.not_ge)
    by_cases h0 : z () = 0
    · refine ⟨1, one_ne_zero, (pl.part.1 _ _ _ _ fun j => by simp).2.trans h_step_hyp_31188, fun l hl => ?_⟩
      have := h5 l hl
      rw [h0, map_zero] at this
      exact (this.not_lt (P.nat_deg_exists_lem_2 l)).elim
    · exact ⟨z (), h0, (pl.part.1 Unit (Fin g) (fun x => up (z x)) (fun _ => up (z ()))
        fun j => .inr (.inr ⟨(), rfl⟩)).2.trans h_step_hyp_31188, h5⟩
  obtain ⟨q, hq, hq', hq''⟩ := h4
  refine ⟨c, q, hq, hq', hc, fun l hl => ⟨hq'' l hl, fun v core_arithmetic_eq_lem_15176 => ?_⟩⟩
  obtain ⟨β, hβ⟩ := V.val_fld_5240 ArtinGaloisStruct462 v (abs_sum_le_lem_98 core_arithmetic_eq_lem_15176.1)
  refine cg F K n C P X s r N g (ν l) n₀ n₁ b u η _ q v β l h_step_hyp_59480 hmo (by omega) hodd core_arithmetic_eq_lem_15176 hβ hq
    (hq'' l hl ▸ P.core_arithmetic_eq_zero_lem_1046 l) (fun w hw j γ hγ => ?_) (((hc₀ l hl).2 _ (hc' _ l hl rfl)).2 v β core_arithmetic_eq_lem_15176 hβ)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, C.mvpoly_poly_eq_lem_416, hγ, log_height_finrank_le_lem_62 w hw i γ hγ]

end Arithmetic2.Parshin.WittSubspaceNs2

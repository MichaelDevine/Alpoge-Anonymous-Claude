import Proofs.WittSubspace.ParshinMvpolyPolyFinrank

noncomputable section

namespace Arithmetic2.EffectiveForm

open Parshin Parshin.WittSubspaceNs2
open Module CoreArithmeticNs3662 NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_10818 : IsWittSubspaceEqPred1410 := by
  intro pl V hF cg abs_lt_lem_418 lm ⟨c₁, prod_eq_of_matrix_sum_lem, hc₁⟩
  refine ⟨fun p => c₁ p.1 * (p.2 + 2), by fun_prop, fun d J => ?_⟩
  obtain ⟨A, eA, hA, hp⟩ := hc₁ d
  refine ⟨A * (J + 2), by rw [eA], by positivity, ?_⟩
  clear eA hc₁
  intro F K _ _ _ _ _ _ n C hd P X s r N g n₀ n₁ b u η B e S ν h_step_hyp_59480 hmo hgen hg h₀ h₁ hodd log_height_finrank_le_lem_62 ⟨κ, hκ, h_step_hyp_27266, h_step_hyp_39124⟩ hS
  have hL := (pl.plain F).2.2.2.1
  have hB : 0 ≤ B := by simpa using h_step_hyp_27266 ∅
  have hn : 0 ≤ ∑ l ∈ S, val_iff_lem_8 l := Finset.sum_nonneg fun l _ => (P.fin_place_log_lt_lem l).le
  have matrix_eq_zero_lem_168 : 0 ≤ (J : ℝ) * (B + IsSumLtPred F + 1) := by positivity
  have hJ' : 0 ≤ (J : ℝ) * ∑ l ∈ S, val_iff_lem_8 l := by positivity
  have h4 : ∃ q : F, q ≠ 0 ∧ ht (fun _ : Fin g => up q) ≤ A * (J + 2) * (B + ∑ l ∈ S, val_iff_lem_8 l + IsSumLtPred F + 1) ∧
      ∀ l ∈ S, l q = l (P.π l) := by
    obtain ⟨z, hz, hz'⟩ := hp F hd Unit S (fun l _ => P.π l) val_iff_lem_8 fun l _ =>
      ⟨(P.fin_place_log_lt_lem l).le, fun _ => (P.core_arithmetic_eq_zero_lem_1046 l).le.trans (Real.one_le_exp (P.fin_place_log_lt_lem l).le)⟩
    have h_step_hyp_31188 : ht (fun x => up (z x)) ≤ A * (J + 2) * (B + ∑ l ∈ S, val_iff_lem_8 l + IsSumLtPred F + 1) := by
      refine hz'.trans ?_
      rw [Finset.sum_add_distrib, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hA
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
  have h1 : ∀ l, ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F, l ∈ S → (∀ w i j, l (c₀ w i j) ≤ Real.exp (κ l)) ∧
      ∀ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
        (∀ w i j, l (c w i j - c₀ w i j) < Real.exp (-(κ l + (J + 1 : ℕ) * val_iff_lem_8 l))) →
          (∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, (c w).det ≠ 0) ∧ ∀ v β, WittSubspaceWeightNs2 v l → ⇑v = Val.matrix_linear_le_lem_4 β →
            CoreArithmeticNs3170 β X b (convex_measure_le_of_zmod_lem n₀ n₁) (matrix_linear_eq_lem_120 e c) (ν l).ν ∧ MatrixLinearReductionNs v X n₀ n₁ (matrix_linear_eq_lem_120 e c) (up q) (ν l).ν (ν l).m 0 := fun l => by
    by_cases hl : l ∈ S
    swap
    · exact ⟨0, fun h => (hl h).elim⟩
    obtain ⟨v, t, core_arithmetic_eq_lem_15176, ht, ev, h_step_hyp_47996⟩ := h_step_hyp_39124 l (hS l hl).1
    obtain ⟨G, g1, g2⟩ := (hS l hl).2
    have coreArithmeticDef_2204 := abs_lt_lem_418 F K n C X s N g _ b l _ G h_step_hyp_59480 hgen hg (fun w => witt_subspace_le_lem_868 h₀ h₁) (hS l hl).1 g1
    obtain ⟨T, g1, -⟩ := g1
    obtain ⟨c₀, h, h'⟩ := lm F K n C X s g _ b l _ e G v t (κ l) h_step_hyp_59480.branch hgen hg (fun w => witt_subspace_le_lem_868 h₀ h₁)
      (by simp [convex_measure_le_of_zmod_lem]) log_height_finrank_le_lem_62 (fun w hw => (g1 w (witt_subspace_le_lem_868 h₀ h₁ hw)).2) coreArithmeticDef_2204 core_arithmetic_eq_lem_15176 ht ev h_step_hyp_47996
    have lq : l q < 1 := hq'' l hl ▸ P.core_arithmetic_eq_zero_lem_1046 l
    refine ⟨c₀, fun _ => ⟨h, fun c hc => ?_⟩⟩
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := h' c (q ^ (J + 1)) (by rw [map_pow]; exact pow_lt_one₀ (apply_nonneg _ _) lq J.succ_ne_zero)
      fun w _ i j => (mul_le_mul_of_nonneg_right (hc w i j).le (Real.exp_pos _).le).trans_eq (by
        rw [map_pow, hq'' l hl, P.size, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring)
    refine ⟨linear_recurrence_eq_lem_486, fun v β core_arithmetic_eq_lem_15176 hβ => ⟨linear_recurrence_eq_lem_500 v β core_arithmetic_eq_lem_15176 hβ, matrix_linear_prop_of_lin_indep_matrix_lem_2 core_arithmetic_eq_lem_15176.1 (b := b) ((core_arithmetic_eq_lem_15176.val_lt_of_irred_lem q).2 lq).le (ν l).combinatorics_graph_le_lem_680
      (((hF K X).1 g _ hgen hg (by omega)).2 _ (g1 _ (by omega)).1) (hβ ▸ (coreArithmeticDef_2204 v β core_arithmetic_eq_lem_15176 hβ).sum_ne_zero_of_abs_lem _ (by simp [convex_measure_le_of_zmod_lem]))
      (hβ ▸ (linear_recurrence_eq_lem_500 v β core_arithmetic_eq_lem_15176 hβ).sum_ne_zero_of_abs_lem _ (by simp [convex_measure_le_of_zmod_lem])) (by simpa only [map_pow] using linear_recurrence_eq_lem_320 v core_arithmetic_eq_lem_15176)
      (g2 n₀ n₁ h₀ h₁ hodd q v core_arithmetic_eq_lem_15176 lq (hq'' l hl ▸ P.top l))⟩⟩
  choose c₀ hc₀ using h1
  choose z hz hz' using fun w => hp F hd (Fin (dim g w) × Fin (dim g w)) S (fun l x => c₀ l w x.1 x.2)
    (fun l => κ l + (J + 1 : ℕ) * val_iff_lem_8 l) fun l hl => by
      have := mul_nonneg (J + 1).cast_nonneg (P.fin_place_log_lt_lem l).le
      exact ⟨add_nonneg (hκ l) this, fun x => ((hc₀ l hl).1 w _ _).trans (Real.exp_le_exp.2 (by linarith))⟩
  have h_step_hyp_31188 : ∀ w, ht (fun x => up (z w x)) ≤ A * (J + 2) * (B + ∑ l ∈ S, val_iff_lem_8 l + IsSumLtPred F + 1) := fun w => by
    have core_arithmetic_le_lem_1694 := h_step_hyp_27266 S
    refine (hz' w).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) hA
  rcases S.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · exact ⟨fun _ _ => 1, q, ⟨hq, hq', fun _ w _ => ⟨by simp, fun i => (pl.part.1 _ _ _ _ fun j => by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]).2.trans (h_step_hyp_31188 w)⟩⟩, by simp⟩
  have h3 := fun l hl => (hc₀ l hl).2 (fun w => .of fun i j => z w (i, j)) fun w i j => hz w l hl (i, j)
  refine ⟨fun _ w => .of fun i j => z w (i, j), q, ⟨hq, hq', fun _ w hw => ⟨(h3 l₀ hl₀).1 w hw, fun i =>
    (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨(i, j), rfl⟩)).2.trans (h_step_hyp_31188 w)⟩⟩,
    fun l hl => ⟨hq'' l hl, fun v core_arithmetic_eq_lem_15176 k => ?_⟩⟩
  obtain ⟨β, hβ⟩ := V.val_fld_5240 ArtinGaloisStruct462 v (abs_sum_le_lem_98 core_arithmetic_eq_lem_15176.1)
  refine ⟨cg F K n C P X s r N g _ n₀ n₁ b u η _ q v β l h_step_hyp_59480 hmo (by omega) hodd core_arithmetic_eq_lem_15176 hβ hq
    (hq'' l hl ▸ P.core_arithmetic_eq_zero_lem_1046 l) (fun w hw j γ hγ => ?_) ((h3 l hl).2 v β core_arithmetic_eq_lem_15176 hβ).1, ((h3 l hl).2 v β core_arithmetic_eq_lem_15176 hβ).2⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, C.mvpoly_poly_eq_lem_416, hγ, log_height_finrank_le_lem_62 w hw i γ hγ]

end Arithmetic2.EffectiveForm

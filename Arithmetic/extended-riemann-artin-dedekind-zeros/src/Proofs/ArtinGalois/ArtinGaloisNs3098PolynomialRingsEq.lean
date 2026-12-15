module
public import Proofs.ArtinGalois.ArtinGaloisNs3140MatrixLinearNs708
public import Proofs.ConvexMeasure.ConvexMeasureNs1638ZmodEqPred4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3098
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem polynomial_rings_eq_lem_5426 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r q q' : ℕ) [NeZero q] [NeZero q'], E.SchemesCurvesNs40 m r q → E.SchemesCurvesNs40 m r q' →
      ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : convexMeasureDef_696 E.w.D q → Θ → convexMeasureDef_696 E.w.D q'),
        (∀ (X : towerBound → convexMeasureDef_696 E.w.D q) (W : towerBound → Θ) {Γ : Type} [Fintype Γ] (V : towerBound → Γ),
          MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X W) V) → MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => f (X o) (W o)) V)) ∧
        ∀ (X : towerBound → convexMeasureDef_696 E.w.D q) (W : towerBound → Θ), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X W) →
          card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r X o ≠ E.tensor_liouville_le_lem_2 r (fun o => f (X o) (W o)) o) ≤ E.sc.τ / 8 := by
  classical
  refine ⟨1, fun E hE m r q q' _ _ hq hq' => ?_⟩
  set a : ℕ := E.P ^ r with h_step_hyp_7092
  have : NeZero a := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h_lt_hyp_836 : 0 < E.Υ ^ 2 := pow_pos (NeZero.pos _) _
  have haq : a ≤ q := le_trans (Nat.le_mul_of_pos_right _ h_lt_hyp_836) hq.2.1
  have h_le_hyp_11666 : a ≤ q' := le_trans (Nat.le_mul_of_pos_right _ h_lt_hyp_836) hq'.2.1
  have hn : 0 < q / a := Nat.div_pos haq (NeZero.pos a)
  have hn' : 0 < q' / a := Nat.div_pos h_le_hyp_11666 (NeZero.pos a)
  refine ⟨(E.w.D → ZMod a × Fin (q / a)) × (E.w.D → Fin (q' / a)) × (E.w.D → ZMod q'), inferInstance,
    ⟨(fun _ => (0, ⟨0, hn⟩), fun _ => ⟨0, hn'⟩, fun _ => 0)⟩,
    fun x w => ConvexMeasureNs1638.zmodZmodDef_254 (q := q') (m := a)
      ((fun j => ((Quantitative.ArtinGaloisSplitNs.IsZmodZmodLtPred6 (q := q) (m := a) (x j, w.1 j)).1, w.2.1 j)), w.2.2), ?_, ?_⟩
  · intro X W Γ _ V h
    have h1 : MatrixLinearNs1134 (fun o => ((X o, (W o).1), (((W o).2.1, (W o).2.2), V o))) :=
      h.comp (convex_measure_eq_lem_4216 (Γ := (convexMeasureDef_696 E.w.D q × ((E.w.D → ZMod a × Fin (q / a)) × (E.w.D → Fin (q' / a)) ×
          (E.w.D → ZMod q'))) × Γ)
        (Δ := (convexMeasureDef_696 E.w.D q × (E.w.D → ZMod a × Fin (q / a))) × (((E.w.D → Fin (q' / a)) × (E.w.D → ZMod q')) × Γ))
        { toFun := fun p => ((p.1.1, p.1.2.1), ((p.1.2.2.1, p.1.2.2.2), p.2))
          invFun := fun p => ((p.1.1, (p.1.2, p.2.1.1, p.2.1.2)), p.2.2)
          left_inv := fun p => rfl
          right_inv := fun p => rfl })
    have h2 : MatrixLinearNs1134 (fun o => (Quantitative.ArtinGaloisSplitNs.zmodZmodDef_150 (q := fun _ : E.w.D => q) (m := a) (X o, (W o).1),
        (((W o).2.1, (W o).2.2), V o))) :=
      h1.comp (Quantitative.ArtinGaloisSplitNs.convex_measure_prop_lem_754 (Y := ((E.w.D → Fin (q' / a)) × (E.w.D → ZMod q')) × Γ)
        (Quantitative.ArtinGaloisSplitNs.artin_galois_prop_lem_1642 (σ := E.w.D) (q := fun _ => q) (m := a)))
    have h3 : MatrixLinearNs1134 (fun o => ((fun j => (Quantitative.ArtinGaloisSplitNs.zmodZmodDef_150 (q := fun _ : E.w.D => q) (m := a) (X o, (W o).1) j).2),
        ((fun j => ((Quantitative.ArtinGaloisSplitNs.zmodZmodDef_150 (q := fun _ : E.w.D => q) (m := a) (X o, (W o).1) j).1, (W o).2.1 j),
          (W o).2.2), V o))) :=
      h2.comp (convex_measure_eq_lem_4216 (Γ := (E.w.D → ZMod a × Fin (q / a)) × (((E.w.D → Fin (q' / a)) × (E.w.D → ZMod q')) × Γ))
        (Δ := (E.w.D → Fin (q / a)) × (((E.w.D → ZMod a × Fin (q' / a)) × (E.w.D → ZMod q')) × Γ))
        { toFun := fun p => (fun j => (p.1 j).2, ((fun j => ((p.1 j).1, p.2.1.1 j), p.2.1.2), p.2.2))
          invFun := fun p => (fun j => ((p.2.1.1 j).1, p.1 j), ((fun j => (p.2.1.1 j).2, p.2.1.2), p.2.2))
          left_inv := fun p => rfl
          right_inv := fun p => rfl })
    have h4 := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h3
    exact h4.comp (Quantitative.ArtinGaloisSplitNs.convex_measure_prop_lem_754 (Y := Γ)
      (ConvexMeasureNs1638.convex_measure_eq_lem_7408 (q := q') (m := a) (D := E.w.D)))
  · intro X W h_le_hyp_4652
    have hX : MatrixLinearNs1134 X := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_le_hyp_4652
    have hW : MatrixLinearNs1134 W := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_le_hyp_4652
    have hY : MatrixLinearNs1134 (fun o => (W o).2.2) :=
      CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := fun o => (W o).2.1)
        (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := fun o => (W o).1) (E' := fun o => (W o).2) hW)
    have hres : ∀ {q₀ : ℕ} (Y : towerBound → convexMeasureDef_696 E.w.D q₀) (o : towerBound),
        E.tensor_liouville_le_lem_2 r Y o = fun j => (((Y o j).val : ℕ) : ZMod a) :=
      fun Y o => ConvexMeasureNs1638.zmod_eq_lem_922 _ _ _
    have hsub : ∀ o, E.tensor_liouville_le_lem_2 r X o ≠ E.tensor_liouville_le_lem_2 r (fun o => ConvexMeasureNs1638.zmodZmodDef_254 (q := q') (m := a)
        ((fun j => ((Quantitative.ArtinGaloisSplitNs.IsZmodZmodLtPred6 (q := q) (m := a) (X o j, (W o).1 j)).1, (W o).2.1 j)), (W o).2.2)) o →
        ∃ j ∈ (Finset.univ : Finset E.w.D),
          (¬ (X o j).val < q / a * a ∨ ¬ ((W o).2.2 j).val < q' / a * a) := by
      intro o coeff_ne_zero_of_val_lem
      by_contra core_arithmetic_eq_lem_7230
      push Not at core_arithmetic_eq_lem_7230
      apply coeff_ne_zero_of_val_lem
      rw [hres, hres]
      funext j
      obtain ⟨val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := core_arithmetic_eq_lem_7230 j (Finset.mem_univ _)
      simp only [ConvexMeasureNs1638.zmodZmodDef_254, ConvexMeasureNs1638.IsZmodEqPred4, polynomial_rings_mem_of_mvpoly_poly_lem_170, ite_true, Quantitative.ArtinGaloisSplitNs.IsZmodZmodLtPred6, val_fld_1682,
        dite_true]
      rw [Quantitative.ArtinGaloisSplitNs.zmod_iff_lem_22, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val]
    have hmono : ∀ {A A' : towerBound → Prop}, (∀ o, A o → A' o) → card_abs_prod_le_lem A ≤ card_abs_prod_le_lem A' := by
      intro A A' h; unfold card_abs_prod_le_lem; exact measureReal_mono fun o ho => h o ho
    have matrix_eq_of_mvpoly_poly_lem_14 : ∀ (A A' : towerBound → Prop), card_abs_prod_le_lem (fun o => A o ∨ A' o) ≤ card_abs_prod_le_lem A + card_abs_prod_le_lem A' := by
      intro A A'; unfold card_abs_prod_le_lem; exact (measureReal_mono fun o ho => ho).trans (measureReal_union_le _ _)
    have h_step_hyp_34514 : ∀ {q₀ : ℕ} [NeZero q₀] (Z : towerBound → ZMod q₀), MatrixLinearNs1134 Z →
        card_abs_prod_le_lem (fun o => ¬ (Z o).val < q₀ / a * a) ≤ (a : ℝ) / q₀ := by
      intro q₀ _ Z IsConvexMeasureExistsPred82
      rw [CombinatoricsGraphNs104.convex_measure_eq_lem_1192 IsConvexMeasureExistsPred82 (fun x => ¬ x.val < q₀ / a * a), ComplexAnalyticNs196.card_abs_prod_le_lem, ZMod.card]
      have hlt := Nat.lt_div_mul_add (a := q₀) (NeZero.pos a)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hc := Quantitative.ArtinGaloisSplitNs.card_zmod_lt_lem (q := q₀) (m := a)
      refine Nat.cast_le.2 ?_
      calc _ = q₀ - q₀ / a * a := by convert hc
        _ ≤ a := by omega
    refine (hmono hsub).trans ((CombinatoricsGraphNs674.sum_exists_lem_184 _ _).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ => (a : ℝ) / q + a / q') fun j _ => ?_).trans ?_
    · exact (matrix_eq_of_mvpoly_poly_lem_14 _ _).trans (add_le_add (h_step_hyp_34514 _ (CombinatoricsGraphNs674.convex_measure_eq_lem_5760 hX j)) (h_step_hyp_34514 _ (CombinatoricsGraphNs674.convex_measure_eq_lem_5760 hY j)))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h_lt_hyp_2298 : (0 : ℝ) < (E.Υ : ℝ) ^ 2 := by exact_mod_cast h_lt_hyp_836
    have polynomial_rings_eq_lem_774 : (a : ℝ) / q ≤ 1 / (E.Υ : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by exact_mod_cast NeZero.pos q) h_lt_hyp_2298, one_mul]
      exact_mod_cast hq.2.1
    have h_step_hyp_41626 : (a : ℝ) / q' ≤ 1 / (E.Υ : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by exact_mod_cast NeZero.pos q') h_lt_hyp_2298, one_mul]
      exact_mod_cast hq'.2.1
    have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
      have h1 : Fintype.card E.w.D < E.P ^ Fintype.card E.w.D :=
        Nat.lt_pow_self (lt_of_lt_of_le (by norm_num) E.core_arithmetic_le_lem_6742)
      have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ ((E.P ^ Fintype.card E.w.D : ℕ) : ℝ) := by exact_mod_cast h1.le
      push_cast at h2
      exact h2.trans E.pow_le
    have h_le_hyp_4476 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
      have := E.prop_fld_1228
      simp only [SchemesCurvesNs564.Υ]
      push_cast
      exact this
    have h_mem_hyp_2884 : E.g.β⁻¹ ≤ E.sc.τ := E.exp_eventually_lem_18.1.1.2
    have hW' := E.exp_eventually_lem_18.1.2
    have h_step_hyp_55652 : E.sc.T ^ E.matrixDef_284 ≤ E.g.β := hW'.2.2.1
    have h_le_hyp_10306 : (E.g.β * E.sc.T) ^ E.matrixDef_284 ≤ E.sc.lo := hW'.2.2.2.1
    have hT : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
    have hcR : 1 ≤ E.matrixDef_284 := hE.1
    have hZT : E.Z ≤ E.sc.T := by simpa using hE.2.1
    have h_le_hyp_2972 : 1 ≤ E.g.β := (one_le_pow₀ (by linarith)).trans h_step_hyp_55652
    have h_le_hyp_5008 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 (by linarith)
    have hlo : E.g.β * E.sc.T ≤ E.sc.lo := (le_self_pow₀ h_le_hyp_5008 (by omega)).trans h_le_hyp_10306
    have h_le_hyp_4426 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
      calc (E.g.β * E.sc.T) ^ 4 ≤ E.sc.lo ^ 4 := pow_le_pow_left₀ (by linarith) hlo 4
        _ = (E.sc.lo ^ 2) ^ 2 := by ring
        _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h_le_hyp_4476 2
    have val_fld_5644 : 16 ≤ E.sc.T ^ 3 := by
      have : (100 : ℝ) ^ 3 ≤ E.sc.T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
      linarith
    have val_fld_1524 : 16 * E.Z ≤ E.sc.T ^ 4 := by
      have e : E.sc.T ^ 4 = E.sc.T * E.sc.T ^ 3 := by ring
      have : E.sc.T * 16 ≤ E.sc.T * E.sc.T ^ 3 := mul_le_mul_of_nonneg_left val_fld_5644 (by linarith)
      linarith
    have h_lt_hyp_2202 : E.g.β ≤ E.g.β ^ 4 := le_self_pow₀ h_le_hyp_2972 (by norm_num)
    have key : E.g.β * (16 * E.Z) ≤ (E.Υ : ℝ) ^ 2 := by
      calc E.g.β * (16 * E.Z) ≤ E.g.β ^ 4 * E.sc.T ^ 4 :=
            mul_le_mul h_lt_hyp_2202 val_fld_1524 (by linarith) (by positivity)
        _ = (E.g.β * E.sc.T) ^ 4 := by ring
        _ ≤ _ := h_le_hyp_4426
    have h_ne_zero_hyp_1696 : E.g.β ≠ 0 := by linarith
    have h_diff_hyp : (0 : ℝ) ≤ E.Z := by linarith [E.prop_fld_1142]
    calc (Fintype.card E.w.D : ℝ) * ((a : ℝ) / q + a / q')
        ≤ E.Z * (1 / (E.Υ : ℝ) ^ 2 + 1 / (E.Υ : ℝ) ^ 2) :=
          mul_le_mul hd (add_le_add polynomial_rings_eq_lem_774 h_step_hyp_41626) (by positivity) h_diff_hyp
      _ = 2 * E.Z * 8 / (E.Υ : ℝ) ^ 2 / 8 := by ring
      _ ≤ E.g.β⁻¹ / 8 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          rw [div_le_iff₀ h_lt_hyp_2298]
          calc 2 * E.Z * 8 = E.g.β⁻¹ * (E.g.β * (16 * E.Z)) := by rw [inv_mul_cancel_left₀ h_ne_zero_hyp_1696]; ring
            _ ≤ E.g.β⁻¹ * (E.Υ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left key (by positivity)
      _ ≤ E.sc.τ / 8 := by linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3098

end

import Proofs.WittSubspace.Data2Log42
import Proofs.CombinatoricsGraph.FNormLe1184
import Proofs.WittSubspace.FIdealNormIdeal

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
open NumberField Module MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

private theorem witt_subspace_eq_of_mvpoly_poly_lem_460 {R : Type} [CommRing R] {r : ℕ} (z : MvpolyPolyStruct418 r → R)
    (P : MvPolynomial (Fin 2) R) :
    eval z (rename ![(.inl 0 : MvpolyPolyStruct418 r), .inl 1] P) = eval ![z (.inl 0), z (.inl 1)] P := by
  have hz : z ∘ ![(.inl 0 : MvpolyPolyStruct418 r), .inl 1] = ![z (.inl 0), z (.inl 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [eval_rename, hz]

private theorem prod_le_of_inf_place_lem_2 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : 𝓞 F) (u : Fin n → 𝓞 F)
    (K : ℕ) (e : Fin n → ℕ) (w : InfinitePlace F) (hx : 1 ≤ w (x : F)) (hu : ∀ i, 1 ≤ w (u i : F)) :
    1 ≤ w ((x ^ K * ∏ i, u i ^ e i : 𝓞 F) : F) := by
  push_cast
  rw [map_mul, map_pow, map_prod]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx)
    (Finset.one_le_prod₀ fun i _ => by rw [map_pow]; exact one_le_pow₀ (hu i))

private theorem witt_subspace_le_of_inf_place_log_lem_2 (hL : CoreArithmeticNs1100) {F : Type} [Field F] [NumberField F] (x : 𝓞 F)
    (hx : x ≠ 0) (c : ℝ) (hc : ∀ w : InfinitePlace F, c ≤ Real.log (w (x : F))) : c ≤ logNorm x := by
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : ∀ w : InfinitePlace F, 0 < w (x : F) := fun w => w.pos_iff.mpr hxF
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have diff_on_diff_exists_lem_8 : Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) := by
    rw [hnorm, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
    simp [Real.log_pow]
  have hsum : finrank ℚ F * c ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hc w) (Nat.cast_nonneg _)
  have key := (hL F x x hx hx).2.2.2.2
  rw [diff_on_diff_exists_lem_8] at key
  nlinarith

theorem witt_subspace_prop_lem_306 : ∀ (_ : FinrankLogStruct8) (_ : CoreArithmeticNs1100) (_ : MvpolyPolyInfPlaceStruct2) (_ : WittSubspaceStruct282)
    (_ : WittSubspaceNs446) (_ : WittSubspaceNs146) (_ : WittSubspaceNs822), MvpolyPolyFinrankStruct48 := by
  intro _ hL hP hN hU hS hB F _ _ q r K G H a b hr hG hH h_step_hyp_40776 hb hab hh
  obtain ⟨j, x, y, hj, -, -, hlead, hY, hw, h_step_hyp_15620, h_step_hyp_21018, hnorm, h_eq_hyp_1020, h_integral_hyp_2, h_step_hyp_60810⟩ :=
    hP F q G H a b hG hH h_step_hyp_40776 hb hab hh
  set Y := eval ![x, y] (mvpolyPolyMvpolyDef_28 j G) with h_step_hyp_54166
  obtain ⟨β, ζ, s₀, h_step_hyp_5252, hs₀, h_step_hyp_49834, h_step_hyp_15570, h_step_hyp_56844⟩ := hN F r (by omega) Y hY
  obtain ⟨u, n₀, y', hn₀, hu0, hfac, h_step_hyp_59986, h_eq_hyp_7718, hlu, h_step_hyp_10774, h_eq_hyp_1620, hwu⟩ := hU F r hr Y hY
  set ψ := ∏ i, u i ^ (ex r i - 1)
  have hx0 : x ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hxF : (x : F) ≠ 0 := w.pos_iff.mp (lt_of_lt_of_le one_pos (hw w).1)
    exact fun h => hxF (by rw [h]; exact_mod_cast rfl)
  have h_ne_zero_hyp_1598 : ψ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu0 i)
  have h_ne_zero_hyp_34 : x ^ K * ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) h_ne_zero_hyp_1598
  have h_step_hyp_42620 : ∀ w : InfinitePlace F, 1 ≤ w ((x ^ K * ψ : 𝓞 F) : F) := fun w =>
    prod_le_of_inf_place_lem_2 x u K _ w (hw w).1 fun i => hwu w i
  obtain ⟨ζ', ρ', hsplit, h_step_hyp_27136, h_step_hyp_34322⟩ := hS F β ζ s₀ (x ^ K * ψ) h_step_hyp_5252 h_ne_zero_hyp_34 h_step_hyp_42620
  obtain ⟨s', t', M, h_step_hyp_22856, prop_fld_1538, h_log_le_hyp_124, hlt', h_le_hyp_1380⟩ := hB F x y hx0 (fun w => (hw w).1) hnorm
  have h_log_hyp_534 : AbcStatement.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ logNorm x :=
    witt_subspace_le_of_inf_place_log_lem_2 hL x hx0 _ fun w => (hw w).2
  have hlφ : logNorm (x ^ K * ψ) = K * logNorm x + logNorm ψ := by
    rw [(hL F (x ^ K) ψ (pow_ne_zero _ hx0) h_ne_zero_hyp_1598).2.2.1, (hL F x x hx0 hx0).2.2.2.1 K]
  have h_step_hyp_17524 : logHeightFinrankDef_2 (x ^ K * ψ) ≤ K * logHeightFinrankDef_2 x + logHeightFinrankDef_2 ψ := by
    linarith [(Arithmetic2.F.combinatorics_graph_eq_lem_1352 F (x ^ K) ψ).1, Arithmetic2.F.abs_sum_prod_le_lem_6 Arithmetic2.F.combinatorics_graph_eq_lem_1352 x K]
  refine ⟨j, Sum.elim ![x, y, β, Y * ζ ^ r, ζ', ρ', y', x ^ K * ψ, s', t'] u, s₀, n₀, M, ?_⟩
  refine
    { rel := ?_
      shift := hj
      lead := hlead
      schemes_curves_iff_lem_148 := hY
      ne := ⟨hs₀, hn₀, prop_fld_1538, hx0, h_ne_zero_hyp_34⟩
      coeff := h_step_hyp_60810
      const := ⟨h_step_hyp_49834, h_step_hyp_59986, h_log_le_hyp_124⟩
      value := h_eq_hyp_1020
      point := ⟨h_step_hyp_15620, h_step_hyp_21018, h_log_hyp_534⟩
      unit := ⟨h_step_hyp_15570, h_step_hyp_56844⟩
      wittSubspaceDef_534 := ?_
      val_fld_6106 := ?_
      sizes := ⟨h_step_hyp_27136, (by linarith : logHeightFinrankDef_2 ρ' ≤ logHeightFinrankDef_2 β + 3 * logDef_42 F), h_eq_hyp_7718, h_le_hyp_1380, hlt', hlu⟩ }
  · intro i
    fin_cases i <;>
      simp only [mvpolyPolyMvpolyDef_270, witt_subspace_eq_of_mvpoly_poly_lem_460, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, map_add,
        map_pow, map_prod, eval_C, eval_X, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue] <;>
      try simp only [← h_step_hyp_54166]
    · rw [← h_step_hyp_5252]; ring
    · exact sub_eq_zero.mpr hfac
    · exact sub_eq_zero.mpr hsplit
    · exact sub_self _
    · exact sub_eq_zero.mpr h_step_hyp_22856
  · show K * logNorm x + ((1 - 2 / (r : ℝ)) * logNorm Y - IsMvpolyPolyPrimeSpectrumLtPred q G a b - logDef_42 F) ≤
      logNorm (x ^ K * ψ)
    rw [hlφ]
    linarith
  · show logHeightFinrankDef_2 (x ^ K * ψ) ≤ K * logHeightFinrankDef_2 x + logNorm Y + r ^ 4 * logDef_42 F
    linarith

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2

import Proofs.ArtinGalois.InterArtinGaloisNs282

noncomputable section

namespace Arithmetic2.Parshin.Inter

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem artin_galois_eq_lem_10262 : IsArtinGaloisEqPred2142 := by
  intro k hF hA hN hG hR hI hV L Ω F _ _ _ _ _ _ t ht ι _ s hs0 Φ σ₀ hs h_step_hyp_41162 hd
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have h := k.artin_galois_eq_lem_4804 ht
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := hG L Ω F t ht ι s hs0 Φ ∅ hs
  obtain ⟨l, l1, -, sqrtNormIntegralDef⟩ := hR L Ω F t ht ι s hs0 Z matrix_linear_mem_lem_1776
  have hσ := (matrix_linear_ne_zero_lem_38 l l1).1
  have h1 := fun b => (hA L Ω F t ht ι s hs0 b).1 l
  generalize convex_measure_mem_of_norm_lem_2 Ω s l = σ at hσ sqrtNormIntegralDef h1
  rw [(hI L Ω F t ht ι s hs0 ι s Φ Φ σ₀ σ hs hs hs hs h_step_hyp_41162).2 hσ]
  have p := (((hF L Ω F t ht ι s hs0).2.2.2.1 σ hσ.1).2).1 hσ.2.1
  have hz : ∀ y ∈ (polynomial_rings_eq_lem_776 Ω s σ).support, polynomial_rings_eq_lem_776 Ω s σ y = 1 := fun y hy => by
    have h2 := Finsupp.mem_support_iff.1 hy
    have h3 := sqrtNormIntegralDef y
    have h4 : (0 : ℤ) ≤ _ := p y
    omega
  have e1 : ∑ y ∈ (polynomial_rings_eq_lem_776 Ω s σ).support, Finsupp.single y 1 = polynomial_rings_eq_lem_776 Ω s σ :=
    (Finset.sum_congr rfl fun y hy => by rw [hz y hy]).trans (Finsupp.sum_single _)
  have h0 : ∀ b : ArtinGaloisDefsNs6 L t, IsAbsExistsPred84 s 1 b.1 σ ≠ 0 := fun b => by
    obtain ⟨c, c1, c2, -⟩ := (((hA L Ω F t ht ι s hs0 b).2 1).2 σ (by simpa using hσ.2.1)).1 hσ.1
    exact c2 ▸ (map_ne_zero _).2 c1
  have hm := artin_galois_eq_lem_1258 k hN ht hs0 hσ.1 hσ.2.1
  have core_arithmetic_eq_lem_15176 := (ArtinGaloisNs282.mvpoly_poly_eq_lem_20 h).le h hm fun b => matrix_linear_eq_zero_lem_146 ▸ log_sum_prod_ne_zero_lem (pos_iff_ne_zero.2 (h0 b)) (h1 b)
  have step : ∀ n : ℕ, submoduleDef_78 (fun b : ArtinGaloisDefsNs6 L t => IsAbsExistsPred84 s (n + 1) b.1) (matrixDef_200 Ω ((n + 1) • matrix_eq_of_mvpoly_poly_lem_14 Ω s)) ≤
      submoduleDef_78 (fun b : ArtinGaloisDefsNs6 L t => IsAbsExistsPred84 s n b.1) (matrixDef_200 Ω (n • matrix_eq_of_mvpoly_poly_lem_14 Ω s)) + (n + 1) * abelian_heights_le_lem_14 L t s s σ := fun n => by
    have a1 := hV L Ω F t ht ι s hs0 (n + 1) (polynomial_rings_eq_lem_776 Ω s σ).support
    rw [e1] at a1
    have hi : ∀ φ, σ * φ ∈ matrixDef_200 Ω ((n + 1) • matrix_eq_of_mvpoly_poly_lem_14 Ω s - polynomial_rings_eq_lem_776 Ω s σ) ↔ φ ∈ matrixDef_200 Ω (n • matrix_eq_of_mvpoly_poly_lem_14 Ω s) := fun φ => by
      rcases eq_or_ne φ 0 with rfl | hφ
      · simp
      rw [hC.val_fld_2362, hC.val_fld_2362]
      refine forall_congr' fun x => ?_
      rw [x.matrix_linear_iff_lem_570 hφ, x.matrix_linear_iff_lem_570 (mul_ne_zero hσ.1 hφ), hC.val_eq_lem_308 Ω F x _ _ hσ.1 hφ, succ_nsmul, polynomial_rings_eq_lem_776,
        Finsupp.sub_apply, Finsupp.add_apply, Finsupp.add_apply, supp_eq_lem hC.val_fld_6160 hσ.1]
      omega
    have hW : (matrixDef_200 Ω ((n + 1) • matrix_eq_of_mvpoly_poly_lem_14 Ω s - polynomial_rings_eq_lem_776 Ω s σ)).map (LinearMap.mulLeft Ω σ⁻¹) = matrixDef_200 Ω (n • matrix_eq_of_mvpoly_poly_lem_14 Ω s) := by
      ext φ
      refine ⟨?_, fun hφ => ⟨_, (hi φ).2 hφ, by simp [hσ.1]⟩⟩
      rintro ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
      exact (hi _).1 (by simpa [hσ.1] using core_arithmetic_eq_lem_15176)
    have hD := k.val_fld_1726.degree L Ω t ht F F F
    have combinatoricsGraphDef_90 := hD.sub _ _ _ (hN L Ω F t ht ι s hs0 (n + 1)) (artin_galois_le_lem_3462 hC.val_fld_2362 (sub_le_self _ p))
    have a2 := hD.map_le _ (fun b : ArtinGaloisDefsNs6 L t => IsAbsExistsPred84 s n b.1) (LinearMap.mulLeft Ω σ⁻¹) _
      (fun b => (IsAbsExistsPred84 s 1 b.1 σ)⁻¹) combinatoricsGraphDef_90 (hW ▸ hN L Ω F t ht ι s hs0 n)
      (fun b => pos_iff_ne_zero.2 (inv_ne_zero (h0 b))) (by simpa only [log_le_lem_40] using (hm.mvpoly_poly_eq_lem_14 h).1) fun b v core_arithmetic_eq_lem_15176 => by
        have := (((hA L Ω F t ht ι s hs0 b).2 n).2 _ (hW ▸ Submodule.mem_map_of_mem core_arithmetic_eq_lem_15176)).2.2 Φ σ hs hσ
        rw [LinearMap.mulLeft_apply, mul_inv_cancel_left₀ hσ.1] at this
        rw [this, inv_mul_cancel_left₀ (h0 b), LinearMap.mulLeft_apply]
    rw [hW, LinearMap.ker_eq_bot.2 (mul_right_injective₀ (inv_ne_zero hσ.1)), inf_bot_eq,
      (k.val_fld_1892 L Ω t ht F _ _ 0 combinatoricsGraphDef_90).1] at a2
    simp only [log_le_lem_40, (hm.mvpoly_poly_eq_lem_14 h).2] at a2
    have a3 := hC.val_fld_3262 Ω F (n • matrix_eq_of_mvpoly_poly_lem_14 Ω s) (by rw [← natCast_zsmul, SchemesCurvesNs8.matrix_linear_le_lem_708]; positivity)
    rw [← natCast_zsmul (matrix_eq_of_mvpoly_poly_lem_14 Ω s) n, SchemesCurvesNs8.matrix_linear_le_lem_708, natCast_zsmul] at a3
    have polynomial_rings_le_lem_1128 : (finrank Ω (matrixDef_200 Ω (n • matrix_eq_of_mvpoly_poly_lem_14 Ω s)) : ℝ) ≤ (n + 1) * (matrix_eq_of_mvpoly_poly_lem_14 Ω s).deg_ne_lem := by
      have : (finrank Ω (matrixDef_200 Ω (n • matrix_eq_of_mvpoly_poly_lem_14 Ω s)) : ℤ) ≤ (n + 1) * (matrix_eq_of_mvpoly_poly_lem_14 Ω s).deg_ne_lem := by linarith
      exact_mod_cast this
    have polynomial_rings_le_lem_1056 := mul_le_mul_of_nonneg_right polynomial_rings_le_lem_1128 core_arithmetic_eq_lem_15176
    rw [abelian_heights_le_lem_14, Finsupp.sum, Finset.sum_congr rfl (g := fun y => affineHeight L s t y) fun y hy => by simp [hz y hy]]
    push_cast at a1
    linarith
  generalize abelian_heights_le_lem_14 L t s s σ = r at step
  have key : ∀ n : ℕ, submoduleDef_78 (fun b : ArtinGaloisDefsNs6 L t => IsAbsExistsPred84 s n b.1) (matrixDef_200 Ω (n • matrix_eq_of_mvpoly_poly_lem_14 Ω s)) ≤
      submoduleDef_78 (fun b : ArtinGaloisDefsNs6 L t => IsAbsExistsPred84 s 0 b.1) (matrixDef_200 Ω ((0 : ℕ) • matrix_eq_of_mvpoly_poly_lem_14 Ω s)) + n * (n + 1) / 2 * r := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := step n
      push_cast
      linarith
  generalize submoduleDef_78 (fun b : ArtinGaloisDefsNs6 L t => IsAbsExistsPred84 s 0 b.1) (matrixDef_200 Ω ((0 : ℕ) • matrix_eq_of_mvpoly_poly_lem_14 Ω s)) = a at key
  refine ⟨|a| + |r|, fun n => (key n).trans ?_⟩
  have := Nat.cast_nonneg (α := ℝ) n
  nlinarith [le_abs_self a, le_abs_self r, abs_nonneg a, abs_nonneg r]

end Arithmetic2.Parshin.Inter

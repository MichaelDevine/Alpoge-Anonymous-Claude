module
public import Proofs.WittSubspace.CoreArithmeticNs190MatrixLinearEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs1084.CoreArithmeticNs190
open AbcStatement NumberField MvPolynomial

variable (P : Pair) {m k N : ℕ} {f : Fin N → P.K} (C : CombinatoricsGraphNs30 P m k f) {F : Type} [Field F] [NumberField F]
  (z : CoreArithmeticNs62 P.K F)

theorem prod_exists_of_fin_place_lem (hx : ∀ b, P.x b ∈ z.A) (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hf : ∀ i, f i ∈ z.A)
    (matrix_eq_zero_lem_168 : ∀ t a l, P.matrixDetDef_90 (C.u t a l) ∈ z.A) (hu : ∀ t a l i, C.u t a l i ∈ z.A)
    (hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A) {i₀ : Fin N} (hy : z.val (f i₀) ≠ 0) {R : ℕ} (hR : C.den ∣ R)
    (w : FinitePlace F) :
    ∃ t a, (∀ l, P.matrixDetDef_90 (C.u t a l) ≠ 0) ∧
      (∀ i, w (R : F) * w (z.val (f i)) ≤
        (⨆ b, w (z.val (P.x b))) ^ k * ∏ l, w (z.val (P.matrixDetDef_90 (C.u t a l)))) ∧
      (w (R : F) = 1 → ¬ IsInfPlaceFinPlaceFinPlaceExistsPred P (fun b => z.val (P.x b)) w → ∀ l i, w (z.val (C.u t a l i)) = 1) := by
  obtain ⟨q, rfl⟩ := hR
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun b => w (z.val (P.x b))) Finset.univ_nonempty
  have hxb : z.val (P.x b) ≠ 0 := (abs_ne_zero_lem z (hx b) (hxi b) (P.x_ne b)).2
  have h_lt_hyp_940 : 0 < w (z.val (P.x b)) := FinitePlace.pos_iff.2 hxb
  have h_step_hyp_37648 : ∀ i, w (z.val (P.x i) / z.val (P.x b)) ≤ 1 := fun i => by
    rw [map_div₀]; exact div_le_one_of_le₀ (hb i (Finset.mem_univ _)) h_lt_hyp_940.le
  have core_arithmetic_le_lem_6836 := sum_eq_lem_2012 P z C hx hxi b
  have coeff_ne_zero_of_val_lem : (Finset.univ.filter fun t => C.artin_galois_eq_lem_7100 t = b).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at core_arithmetic_le_lem_6836
    exact (Nat.cast_ne_zero.2 C.den_pos.ne') core_arithmetic_le_lem_6836.symm
  obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image _
    (fun t => w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t))) coeff_ne_zero_of_val_lem
  have val_prod_le_lem_4 : C.artin_galois_eq_lem_7100 t = b := (Finset.mem_filter.1 ht).2
  have hden : w (C.den : F) ≤ w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t)) := by
    rw [← core_arithmetic_le_lem_6836]
    refine sum_le_of_fin_place_lem_8 w _ _ (apply_nonneg _ _) fun t' ht' => ?_
    rw [map_mul, map_mul]
    calc _ ≤ 1 * w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t)) :=
          mul_le_mul (witt_subspace_le_of_mvpoly_poly_lem_2 w _ h_step_hyp_37648 _) (htmax t' ht') (apply_nonneg _ _) zero_le_one
      _ = _ := one_mul _
  have h_lt_hyp_542 : 0 < w (C.den : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 C.den_pos.ne')
  subst val_prod_le_lem_4
  set ξ : Fin (P.M + 1) → F := fun i => z.val (P.x i) / z.val (P.x (C.artin_galois_eq_lem_7100 t))
  have hs0 : aeval ξ (C.s t) ≠ 0 := by
    intro h
    rw [h, map_zero] at hden
    linarith
  have matrix_linear_eq_lem_5150 := sum_prod_eq_lem_164 P z C hx hxi hf matrix_eq_zero_lem_168 t
  obtain ⟨a, hga, ha⟩ := prod_exists_lem_12 (⇑w) (map_zero w) (fun x hx => FinitePlace.pos_iff.2 hx)
    (fun a l => z.val (P.matrixDetDef_90 (C.u t a l))) (by
      have hl := mul_ne_zero hs0 (div_ne_zero hy (pow_ne_zero k hxb))
      rw [matrix_linear_eq_lem_5150 i₀] at hl
      obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
      exact ⟨a, right_ne_zero_of_mul ha⟩)
  have h_step_hyp_35234 : w ((C.den * q : ℕ) : F) ≤ w (C.den : F) := by
    rw [Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right (apply_nonneg _ _) (mvpoly_poly_fin_place_le_lem w q)
  refine ⟨t, a, fun l h => hga l (by rw [h, artin_galois_eq_zero_lem_6]), fun i => ?_, ?_⟩
  · have hsum : w (∑ a', aeval ξ (C.c t i a') * ∏ l, z.val (P.matrixDetDef_90 (C.u t a' l))) ≤
        ∏ l, w (z.val (P.matrixDetDef_90 (C.u t a l))) := by
      refine sum_le_of_fin_place_lem_8 w _ _ (Finset.prod_nonneg fun l _ => apply_nonneg _ _) fun a' _ => ?_
      rw [map_mul, map_prod]
      calc _ ≤ 1 * ∏ l, w (z.val (P.matrixDetDef_90 (C.u t a' l))) :=
            mul_le_mul_of_nonneg_right (witt_subspace_le_of_mvpoly_poly_lem_2 w _ h_step_hyp_37648 _)
              (Finset.prod_nonneg fun l _ => apply_nonneg _ _)
        _ ≤ _ := by rw [one_mul]; exact ha a'
    have h : aeval ξ (C.s t) * z.val (f i) =
        z.val (P.x (C.artin_galois_eq_lem_7100 t)) ^ k * (aeval ξ (C.s t) * (z.val (f i) / z.val (P.x (C.artin_galois_eq_lem_7100 t)) ^ k)) := by
      field_simp
    rw [matrix_linear_eq_lem_5150 i] at h
    have hle : w (z.val (P.x (C.artin_galois_eq_lem_7100 t))) ≤ ⨆ b, w (z.val (P.x b)) :=
      le_ciSup (f := fun b => w (z.val (P.x b))) (Finite.bddAbove_range _) (C.artin_galois_eq_lem_7100 t)
    have hsup : w (z.val (P.x (C.artin_galois_eq_lem_7100 t))) ^ k ≤ (⨆ b, w (z.val (P.x b))) ^ k :=
      pow_le_pow_left₀ (apply_nonneg w _) hle k
    calc w ((C.den * q : ℕ) : F) * w (z.val (f i)) ≤ w (aeval ξ (C.s t)) * w (z.val (f i)) :=
          mul_le_mul_of_nonneg_right (h_step_hyp_35234.trans hden) (apply_nonneg _ _)
      _ = w (z.val (P.x (C.artin_galois_eq_lem_7100 t))) ^ k *
            w (∑ a', aeval ξ (C.c t i a') * ∏ l, z.val (P.matrixDetDef_90 (C.u t a' l))) := by
          rw [← map_mul, h, map_mul, map_pow]
      _ ≤ _ := mul_le_mul hsup hsum (apply_nonneg _ _)
          (pow_nonneg ((apply_nonneg w _).trans hle) _)
  · intro hR1 hM l i
    have h_step_hyp_16860 : w (C.den : F) = 1 := le_antisymm (mvpoly_poly_fin_place_le_lem w _) (hR1 ▸ h_step_hyp_35234)
    have hs1 : w (aeval ξ (C.s t)) = 1 := le_antisymm (witt_subspace_le_of_mvpoly_poly_lem_2 w _ h_step_hyp_37648 _) (h_step_hyp_16860 ▸ hden)
    simp only [IsInfPlaceFinPlaceFinPlaceExistsPred, not_forall, not_exists, not_lt] at hM
    obtain ⟨j, hj⟩ := hM
    have hg : 1 ≤ w (aeval ξ (P.g j)) := by
      have e : ξ = fun i => (z.val (P.x (C.artin_galois_eq_lem_7100 t)))⁻¹ * z.val (P.x i) :=
        funext fun i => div_eq_inv_mul _ _
      rw [e, matrix_linear_eq_of_mvpoly_poly_lem_186 (P.homogeneous j), map_mul, map_pow, map_inv₀, inv_pow,
        ← div_eq_inv_mul, one_le_div (pow_pos h_lt_hyp_940 _)]
      exact hj (C.artin_galois_eq_lem_7100 t)
    obtain ⟨h_le_hyp_6554, n, p, p', e1, e2⟩ := mvpoly_poly_exists_lem_220 P z C hx hxi hu hui t a l i j
    have hp := witt_subspace_le_of_mvpoly_poly_lem_2 w _ h_step_hyp_37648 p
    have hp' := witt_subspace_le_of_mvpoly_poly_lem_2 w _ h_step_hyp_37648 p'
    rw [← e1, map_mul, map_mul, map_pow, hs1, one_mul] at hp
    rw [← e2, map_mul, map_mul, map_pow, hs1, one_mul, map_inv₀] at hp'
    have hU : 0 < w (z.val (C.u t a l i)) := FinitePlace.pos_iff.2 h_le_hyp_6554
    have hgn : 1 ≤ w (aeval ξ (P.g j)) ^ n := one_le_pow₀ hg
    have h1 : w (z.val (C.u t a l i)) ≤ 1 := le_trans (le_mul_of_one_le_left hU.le hgn) hp
    have h2 : (w (z.val (C.u t a l i)))⁻¹ ≤ 1 := le_trans (le_mul_of_one_le_left (inv_nonneg.2 hU.le) hgn) hp'
    exact le_antisymm h1 ((inv_le_one₀ hU).1 h2)

theorem witt_subspace_exists_of_inf_place_lem (hx : ∀ b, P.x b ∈ z.A) (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hf : ∀ i, f i ∈ z.A)
    (matrix_eq_zero_lem_168 : ∀ t a l, P.matrixDetDef_90 (C.u t a l) ∈ z.A) {i₀ : Fin N} (hy : z.val (f i₀) ≠ 0) {Lr PolynomialRingsNs2010 R : ℕ}
    (w : InfinitePlace F)
    (hLr : ∀ t (ξ : Fin (P.M + 1) → F), (∀ j, w (ξ j) ≤ 1) → w (aeval ξ (C.r t)) ≤ Lr)
    (hLc : ∀ t i a (ξ : Fin (P.M + 1) → F), (∀ j, w (ξ j) ≤ 1) → w (aeval ξ (C.c t i a)) ≤ PolynomialRingsNs2010)
    (hR : C.convexMeasureDef_460 * C.sum_eq_lem_2612 * Lr * PolynomialRingsNs2010 ≤ R) :
    ∃ t a, (∀ l, P.matrixDetDef_90 (C.u t a l) ≠ 0) ∧ ∀ i, w (z.val (f i)) ≤
      R * (⨆ b, w (z.val (P.x b))) ^ k * ∏ l, w (z.val (P.matrixDetDef_90 (C.u t a l))) := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun b => w (z.val (P.x b))) Finset.univ_nonempty
  have hxb : z.val (P.x b) ≠ 0 := (abs_ne_zero_lem z (hx b) (hxi b) (P.x_ne b)).2
  have h_lt_hyp_940 : 0 < w (z.val (P.x b)) := InfinitePlace.pos_iff.2 hxb
  have h_step_hyp_37648 : ∀ i, w (z.val (P.x i) / z.val (P.x b)) ≤ 1 := fun i => by
    rw [map_div₀]; exact div_le_one_of_le₀ (hb i (Finset.mem_univ _)) h_lt_hyp_940.le
  have core_arithmetic_le_lem_6836 := sum_eq_lem_2012 P z C hx hxi b
  have coeff_ne_zero_of_val_lem : (Finset.univ.filter fun t => C.artin_galois_eq_lem_7100 t = b).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at core_arithmetic_le_lem_6836
    exact (Nat.cast_ne_zero.2 C.den_pos.ne') core_arithmetic_le_lem_6836.symm
  obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image _
    (fun t => w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t))) coeff_ne_zero_of_val_lem
  have val_prod_le_lem_4 : C.artin_galois_eq_lem_7100 t = b := (Finset.mem_filter.1 ht).2
  have hden : (C.den : ℝ) ≤ C.convexMeasureDef_460 * (Lr * w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t))) := by
    calc (C.den : ℝ) = w (C.den : F) := (mvpoly_poly_inf_place_exists_lem w _).symm
      _ = w (∑ t' with C.artin_galois_eq_lem_7100 t' = b, aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.r t' * C.s t')) := by
          rw [core_arithmetic_le_lem_6836]
      _ ≤ ∑ t' with C.artin_galois_eq_lem_7100 t' = b, w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.r t' * C.s t')) :=
          w.1.sum_le _ _
      _ ≤ ∑ t' with C.artin_galois_eq_lem_7100 t' = b, Lr * w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t)) :=
          Finset.sum_le_sum fun t' ht' => by
            rw [map_mul, map_mul]
            exact mul_le_mul (hLr t' _ h_step_hyp_37648) (htmax t' ht') (apply_nonneg _ _) (Nat.cast_nonneg _)
      _ ≤ ∑ _t' : Fin C.convexMeasureDef_460, Lr * w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_step_hyp_16860 : (1 : ℝ) ≤ C.den := Nat.one_le_cast.2 C.den_pos
  subst val_prod_le_lem_4
  set ξ : Fin (P.M + 1) → F := fun i => z.val (P.x i) / z.val (P.x (C.artin_galois_eq_lem_7100 t))
  have hs0 : aeval ξ (C.s t) ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero, mul_zero] at hden
    linarith
  have matrix_linear_eq_lem_5150 := sum_prod_eq_lem_164 P z C hx hxi hf matrix_eq_zero_lem_168 t
  obtain ⟨a, hga, ha⟩ := prod_exists_lem_12 (⇑w) (map_zero w) (fun x hx => InfinitePlace.pos_iff.2 hx)
    (fun a l => z.val (P.matrixDetDef_90 (C.u t a l))) (by
      have hl := mul_ne_zero hs0 (div_ne_zero hy (pow_ne_zero k hxb))
      rw [matrix_linear_eq_lem_5150 i₀] at hl
      obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
      exact ⟨a, right_ne_zero_of_mul ha⟩)
  refine ⟨t, a, fun l h => hga l (by rw [h, artin_galois_eq_zero_lem_6]), fun i => ?_⟩
  have h_prod_le_hyp_18 : 0 ≤ ∏ l, w (z.val (P.matrixDetDef_90 (C.u t a l))) := Finset.prod_nonneg fun l _ => apply_nonneg _ _
  have hsum : w (∑ a', aeval ξ (C.c t i a') * ∏ l, z.val (P.matrixDetDef_90 (C.u t a' l))) ≤
      C.sum_eq_lem_2612 * (PolynomialRingsNs2010 * ∏ l, w (z.val (P.matrixDetDef_90 (C.u t a l)))) := by
    calc _ ≤ ∑ a', w (aeval ξ (C.c t i a') * ∏ l, z.val (P.matrixDetDef_90 (C.u t a' l))) := w.1.sum_le _ _
      _ ≤ ∑ _a' : Fin C.sum_eq_lem_2612, PolynomialRingsNs2010 * ∏ l, w (z.val (P.matrixDetDef_90 (C.u t a l))) :=
          Finset.sum_le_sum fun a' _ => by
            rw [map_mul, map_prod]
            exact mul_le_mul (hLc t i a' _ h_step_hyp_37648) (ha a') (Finset.prod_nonneg fun l _ => apply_nonneg _ _)
              (Nat.cast_nonneg _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h : aeval ξ (C.s t) * z.val (f i) =
      z.val (P.x (C.artin_galois_eq_lem_7100 t)) ^ k * (aeval ξ (C.s t) * (z.val (f i) / z.val (P.x (C.artin_galois_eq_lem_7100 t)) ^ k)) := by
    field_simp
  rw [matrix_linear_eq_lem_5150 i] at h
  have hE : w (aeval ξ (C.s t)) * w (z.val (f i)) = w (z.val (P.x (C.artin_galois_eq_lem_7100 t))) ^ k *
      w (∑ a', aeval ξ (C.c t i a') * ∏ l, z.val (P.matrixDetDef_90 (C.u t a' l))) := by
    rw [← map_mul, h, map_mul, map_pow]
  have hle : w (z.val (P.x (C.artin_galois_eq_lem_7100 t))) ≤ ⨆ b, w (z.val (P.x b)) :=
    le_ciSup (f := fun b => w (z.val (P.x b))) (Finite.bddAbove_range _) (C.artin_galois_eq_lem_7100 t)
  have hsup : w (z.val (P.x (C.artin_galois_eq_lem_7100 t))) ^ k ≤ (⨆ b, w (z.val (P.x b))) ^ k :=
    pow_le_pow_left₀ (apply_nonneg w _) hle k
  have hxk := pow_nonneg (apply_nonneg w (z.val (P.x (C.artin_galois_eq_lem_7100 t)))) k
  have hy0 := apply_nonneg w (z.val (f i))
  have h_step_hyp_38272 : ((C.convexMeasureDef_460 * C.sum_eq_lem_2612 * Lr * PolynomialRingsNs2010 : ℕ) : ℝ) ≤ R := Nat.cast_le.2 hR
  calc w (z.val (f i)) ≤ C.den * w (z.val (f i)) := le_mul_of_one_le_left hy0 h_step_hyp_16860
    _ ≤ C.convexMeasureDef_460 * (Lr * w (aeval ξ (C.s t))) * w (z.val (f i)) := mul_le_mul_of_nonneg_right hden hy0
    _ = C.convexMeasureDef_460 * Lr * (w (aeval ξ (C.s t)) * w (z.val (f i))) := by ring
    _ = C.convexMeasureDef_460 * Lr * (w (z.val (P.x (C.artin_galois_eq_lem_7100 t))) ^ k *
          w (∑ a', aeval ξ (C.c t i a') * ∏ l, z.val (P.matrixDetDef_90 (C.u t a' l)))) := by rw [hE]
    _ ≤ C.convexMeasureDef_460 * Lr * (w (z.val (P.x (C.artin_galois_eq_lem_7100 t))) ^ k *
          (C.sum_eq_lem_2612 * (PolynomialRingsNs2010 * ∏ l, w (z.val (P.matrixDetDef_90 (C.u t a l)))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hxk) (by positivity)
    _ = ((C.convexMeasureDef_460 * C.sum_eq_lem_2612 * Lr * PolynomialRingsNs2010 : ℕ) : ℝ) * w (z.val (P.x (C.artin_galois_eq_lem_7100 t))) ^ k *
          ∏ l, w (z.val (P.matrixDetDef_90 (C.u t a l))) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h_step_hyp_38272 hsup hxk (Nat.cast_nonneg _)) h_prod_le_hyp_18

end Arithmetic2.V.WittSubspaceNs1084.CoreArithmeticNs190

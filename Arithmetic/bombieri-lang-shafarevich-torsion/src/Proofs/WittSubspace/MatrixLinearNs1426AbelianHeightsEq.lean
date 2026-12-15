import Proofs.WittSubspace.MatrixLinearNs2554ComplexAnalyticNs58
set_option autoImplicit false

namespace MatrixLinearNs2554.MatrixLinearNs1426
open NumberField Height ArtinGaloisNs3042 PolynomialRingsNs Real
open Module (finrank)
theorem abelian_heights_eq_lem_3072 {E : Type} [Field E] [NumberField E] (w : FinitePlace E) {x y : E} (n : x ≠ 0) (h : w x < w y) :
    log (PolynomialRingsNs.norm_integral_eq_of_measurable_lem w) + log (w x) ≤ log (w y) := by
  have a : 0 < w x := FinitePlace.pos_iff.2 n
  have b := a.trans h
  have c := witt_subspace_le_of_fin_place_lem_28 w (show w (x / y) < 1 by rwa [map_div₀, div_lt_one b])
  rw [map_div₀] at c
  have := log_le_log (div_pos a b) c
  rw [log_div a.ne' b.ne', log_inv] at this
  linarith
theorem witt_subspace_eq_lem_1000 : IsInfPlaceFinPlaceExistsPred6 := by
  intro E ι ι' ι'' B κ _ _ _ _ _ _ _ γ s b j v e N C e0 hN hs h0 hi hf hb hc
  classical
  have := Fintype.ofFinite B
  have := Fintype.ofFinite κ
  have d0 := ArtinGaloisNs2890.finrank_le_lem_6 E
  have abelianHeightsDef_526 : (0 : ℝ) ≤ e := e.cast_nonneg
  by_cases ha : γ = 0
  · rw [ha, ArtinGaloisNs2890.log_height_eq_zero_lem_14, mul_zero]
    exact add_nonneg (ArtinGaloisNs2890.log_height_ne_zero_lem_4 _) (mul_nonneg abelianHeightsDef_526 (add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => ArtinGaloisNs2890.log_height_ne_zero_lem_4 _)
      (le_max_right _ _)) (by positivity)))
  have : Nonempty ι := let ⟨i, _⟩ := Function.ne_iff.1 ha; ⟨i⟩
  have MatrixLinearNs996 : (N : E) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have le : ∀ {σ : Type} [Fintype σ] (w : E → ℝ) (x : σ → E) i, w (x i) ≤ ⨆ i, w (x i) := fun w x i =>
    le_ciSup (f := fun i => w (x i)) (Finite.bddAbove_range _) i
  have t0 : ∀ w : E → ℝ, w 1 = 1 → ∀ l, 0 ≤ log (⨆ i, w (![1, b l] i)) := fun w o l => log_nonneg (o.ge.trans (le w ![1, b l] 0))
  have key : ∀ w : FinitePlace E, ∃ β, e * log (⨆ i, w (γ i)) ≤ log (⨆ i, w (s i)) + e * (log (w (j β)) -
      if ∃ i, w (v β i) ≠ 1 then log (PolynomialRingsNs.norm_integral_eq_of_measurable_lem w) else 0) - (e + 1) * log (w N) + e * ∑ l, log (⨆ i, w (![1, b l] i)) := fun w => by
    have p : ∀ x, x ≠ 0 → 0 < w x := fun x => FinitePlace.pos_iff.2
    have pa := witt_subspace_lt_lem_76 w p ha
    have pb := witt_subspace_lt_lem_76 w p hs
    obtain ⟨i, m⟩ : ∃ i, w (γ i) = ⨆ i, w (γ i) := exists_eq_ciSup_of_finite
    obtain ⟨β, k, h1, h2⟩ := hf w i
    rw [← m] at pa ⊢
    have ideal_zmod_eventually_lem := p _ (h0 β).1
    have u := mul_le_mul_of_nonneg_left (le w s k) (pow_pos ideal_zmod_eventually_lem e).le
    have g1 := log_le_log (mul_pos (p _ MatrixLinearNs996) (pow_pos pa e)) (h1.trans u)
    rw [log_mul (p _ MatrixLinearNs996).ne' (pow_pos pa e).ne', log_mul (pow_pos ideal_zmod_eventually_lem e).ne' pb.ne', log_pow, log_pow] at g1
    have idealNormIdealDiscrDef_2 := mul_le_mul_of_nonneg_left (log_nonpos (p _ MatrixLinearNs996).le (fin_place_abs_eventually_lem w N)) abelianHeightsDef_526
    have artin_galois_le_lem_2234 := mul_nonneg abelianHeightsDef_526 (Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => t0 w (map_one w) l)
    refine ⟨β, ?_⟩
    split_ifs with c
    swap
    · linarith
    by_cases c1 : w N = 1
    swap
    · have := mul_le_mul_of_nonneg_left (abelian_heights_eq_lem_3072 w MatrixLinearNs996 (y := 1) (((fin_place_abs_eventually_lem w N).lt_of_ne c1).trans_eq (map_one w).symm)) abelianHeightsDef_526
      rw [map_one, log_one] at this
      linarith
    by_cases c2 : ∀ l, w (b l) ≤ 1
    · obtain ⟨ξ, x⟩ := hb w c2
      have q := ((h2 c1).resolve_left fun a => c.elim fun l n => n (a l)).trans_le u
      rw [x] at pb q ⊢
      rw [← mul_pow, ← map_mul] at q
      have := mul_le_mul_of_nonneg_left (abelian_heights_eq_lem_3072 w (FinitePlace.pos_iff.1 pa) (lt_of_pow_lt_pow_left₀ e (apply_nonneg w _) q)) abelianHeightsDef_526
      rw [map_mul, log_mul ideal_zmod_eventually_lem.ne' ((pow_ne_zero_iff e0.ne').1 pb.ne')] at this
      rw [log_pow, c1, log_one]
      linarith
    · obtain ⟨l, n⟩ := not_forall.1 c2
      have a := abelian_heights_eq_lem_3072 w one_ne_zero (y := b l) ((map_one w).trans_lt (not_le.1 n))
      rw [map_one, log_one, add_zero] at a
      have := mul_le_mul_of_nonneg_left (a.trans ((log_le_log (one_pos.trans (not_le.1 n)) (le w ![1, b l] 1)).trans
        (Finset.single_le_sum (fun l _ => t0 w (map_one w) l) (Finset.mem_univ l)))) abelianHeightsDef_526
      linarith
  have inf : ∀ w : InfinitePlace E, ∃ β, e * (w.mult * log (⨆ i, w (γ i))) ≤ w.mult * log N + e * (w.mult * log (w (j β))) +
      w.mult * log (⨆ i, w (s i)) := fun w => by
    have p : ∀ x, x ≠ 0 → 0 < w x := fun x => InfinitePlace.pos_iff.2
    have pa := witt_subspace_lt_lem_76 w p ha
    have pb := witt_subspace_lt_lem_76 w p hs
    obtain ⟨i, m⟩ : ∃ i, w (γ i) = ⨆ i, w (γ i) := exists_eq_ciSup_of_finite
    obtain ⟨β, k, h⟩ := hi w i
    rw [← m] at pa ⊢
    have ideal_zmod_eventually_lem := p _ (h0 β).1
    have g := log_le_log (pow_pos pa e) (h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le w s k) (pow_pos ideal_zmod_eventually_lem e).le)
      N.cast_nonneg))
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) pb.ne', log_pow, log_pow] at g
    exact ⟨β, by linarith [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg w.mult)]⟩
  choose β hβ using key
  choose α hα using inf
  obtain ⟨fa, matrix_linear_eq_lem_13958⟩ := fin_place_log_finite_of_inf_place_lem ha
  obtain ⟨fb, artin_galois_le_lem_2990⟩ := fin_place_log_finite_of_inf_place_lem hs
  have linear_recurrence_eq_zero_of_submodule_matrix_lem_4 := fun l => fin_place_log_finite_of_inf_place_lem (x := ![1, b l]) fun z => one_ne_zero (congrFun z 0)
  have fj := Filter.eventually_cofinite.1 (fin_place_eq_lem_40 j v h0)
  obtain ⟨S, hS⟩ := (((fa.union fb).union (fj.union (fin_place_log_height_abs_exists_lem MatrixLinearNs996))).union (Set.finite_iUnion fun l => (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 l).1)).exists_finset
  have coreArithmeticDef_782 := fin_place_log_eq_zero_of_inf_place_lem MatrixLinearNs996
  have coreArithmeticDef_1900 := hc α β
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inl (.inl h)))] at matrix_linear_eq_lem_13958
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inl (.inr h)))] at artin_galois_le_lem_2990
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inr (.inr fun e => h (by
    simp only [e, log_one]))))] at coreArithmeticDef_782
  rw [artin_galois_lt_of_sum_lem, finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inr (.inl fun e => h (by
    simp [e]))))] at coreArithmeticDef_1900
  replace coreArithmeticDef_1900 : ∑ w : InfinitePlace E, w.mult * log (w (j (α w))) +
    ∑ w ∈ S, (log (w (j (β w))) - if ∃ i, w (v (β w) i) ≠ 1 then log (PolynomialRingsNs.norm_integral_eq_of_measurable_lem w) else 0) ≤ finrank ℚ E * C := by convert coreArithmeticDef_1900
  have mvpoly_poly_eq_lem_1066 : ∑ w ∈ S, ∑ l, log (⨆ i, w (![1, b l] i)) ≤ ∑ l, logHeight ![1, b l] := Finset.sum_comm.trans_le (Finset.sum_le_sum fun l _ => by
    rw [(linear_recurrence_eq_zero_of_submodule_matrix_lem_4 l).2, finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inr (Set.mem_iUnion.2 ⟨l, h⟩))]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (t0 w (map_one w) l)))
  have s1 := Finset.sum_le_sum (s := S) fun w _ => hβ w
  have s2 := Finset.sum_le_sum (s := Finset.univ) fun w _ => hα w
  have witt_subspace_eq_lem_2272 : ∑ w : InfinitePlace E, (w.mult : ℝ) = finrank ℚ E := by rw [← InfinitePlace.sum_mult_eq]; push_cast; rfl
  have finrank_log_ne_zero_of_inf_place_lem : ∀ w : InfinitePlace E, w N = N := fun w => by rw [← w.norm_embedding_eq]; simp
  simp only [finrank_log_ne_zero_of_inf_place_lem] at coreArithmeticDef_782
  rw [← Finset.sum_mul, witt_subspace_eq_lem_2272, add_eq_zero_iff_neg_eq] at coreArithmeticDef_782
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← coreArithmeticDef_782] at s1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, witt_subspace_eq_lem_2272] at s2
  simp only [ArtinGaloisNs2890.logHeightFinrankDef_2]
  rw [← Finset.sum_div, ← mul_div_assoc, div_le_iff₀ d0, add_mul, mul_assoc, add_mul, add_mul, div_mul_cancel₀ _ d0.ne',
    div_mul_cancel₀ _ d0.ne', matrix_linear_eq_lem_13958, artin_galois_le_lem_2990]
  linarith [mul_le_mul_of_nonneg_left coreArithmeticDef_1900 abelianHeightsDef_526, mul_le_mul_of_nonneg_left mvpoly_poly_eq_lem_1066 abelianHeightsDef_526,
    mul_le_mul_of_nonneg_left (le_max_left C 0) (mul_nonneg abelianHeightsDef_526 d0.le),
    mul_le_mul_of_nonneg_left (log_le_self N.cast_nonneg) (mul_nonneg (add_nonneg abelianHeightsDef_526 zero_le_two) d0.le),
    mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 e0 : (1 : ℝ) ≤ e) (mul_nonneg d0.le N.cast_nonneg)]
end MatrixLinearNs2554.MatrixLinearNs1426

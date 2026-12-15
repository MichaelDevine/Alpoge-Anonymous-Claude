import Proofs.PolynomialRings.AllDegreesFormIntegralPolynomialRings362

namespace Arithmetic2.AllDegreesForm
open NumberField Polynomial Module PlacedTensorLiouville Arithmetic2.D WittSubspaceNs70

private lemma mvpoly_poly_sum_ne_zero_lem_2 {K : Type} [Field K] [NumberField K] : AbcStatement.ht (0 : K) = 0 := by
  simp [AbcStatement.ht, Height.logHeight₁_zero]

private lemma log_height_eq_zero_lem_40 {K : Type} [Field K] [NumberField K] : AbcStatement.ht (-1 : K) = 0 := by
  simp [AbcStatement.ht, Height.logHeight₁_neg, Height.logHeight₁_one]

private lemma log_height_le_lem_88 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ AbcStatement.ht x := by
  unfold AbcStatement.ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma log_le_lem_392 {K : Type} [Field K] [NumberField K] (n : ℕ) : AbcStatement.ht (n : K) ≤ n := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hsum := Height.logHeight₁_sum_le (Finset.range n) (fun _ => (1 : K))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one,
    NumberField.totalWeight_eq_finrank, mul_zero, add_zero] at hsum
  unfold AbcStatement.ht
  rw [div_le_iff₀ hd]
  calc Height.logHeight₁ (n : K) ≤ finrank ℚ K * Real.log n := hsum
    _ ≤ finrank ℚ K * n := by gcongr; exact Real.log_le_self (Nat.cast_nonneg n)
    _ = n * finrank ℚ K := mul_comm _ _

private lemma mvpoly_poly_le_lem_246 {K : Type} [Field K] [NumberField K] (l k : ℕ) :
    hP_2 (MvPolynomial.C (l : K) * MvPolynomial.X (0 : Fin 2) ^ k) ≤ l := by
  classical
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, hP_2,
    MvPolynomial.support_monomial]
  split_ifs with h
  · simp
  · simpa [MvPolynomial.coeff_monomial] using log_le_lem_392 (K := K) l

private lemma finrank_le_lem_206 (K : Type) [Field K] [NumberField K] : 1 ≤ finrankLogDef_14 K := by
  have h1 : 0 ≤ Real.log (finrank ℚ K) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have h2 : 0 ≤ discrFinrankLogDef_4 K := by
    unfold discrFinrankLogDef_4
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  unfold finrankLogDef_14
  linarith

private lemma combinatorics_graph_exists_lem_110 (x : ℝ) (hx : 2 ≤ x) : 14 * x ^ 8 + x + 2 ≤ (x + 2) ^ 10 := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ x = u + 2 := ⟨x - 2, by linarith, by ring⟩
  have : 0 ≤ (u + 2 + 2) ^ 10 - (14 * (u + 2) ^ 8 + (u + 2) + 2) := by ring_nf; positivity
  linarith

private lemma convex_measure_le_lem (X : ℝ) (hX : 2 ≤ X) {a b n : ℕ} (hab : b ≤ a) (han : a + 1 ≤ n) :
    X ^ a + X ^ b ≤ X ^ n := by
  have hX1 : 1 ≤ X := by linarith
  have h1 : X ^ b ≤ X ^ a := pow_le_pow_right₀ hX1 hab
  have h2 : X ^ (a + 1) ≤ X ^ n := pow_le_pow_right₀ hX1 han
  have h3 : 2 * X ^ a ≤ X * X ^ a := by gcongr
  rw [pow_succ'] at h2
  linarith

private lemma combinatorics_graph_le_lem_3184 (X Y : ℝ) (k : ℕ) (hX : 2 ≤ X) (hY : 1 ≤ Y) :
    X ^ k * Y + 1 ≤ X ^ (k + 1) * Y := by
  have h1 : 1 ≤ X ^ k * Y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hY
  have h2 : 2 * (X ^ k * Y) ≤ X * (X ^ k * Y) := by gcongr
  have h3 : X * (X ^ k * Y) = X ^ (k + 1) * Y := by ring
  linarith

private lemma combinatorics_graph_le_lem_2638 (x Y hg hp : ℝ) (hx : 2 ≤ x) (hY : 1 ≤ Y)
    (hg' : hg ≤ (14 * x ^ 8 + x + 2) ^ 14 *
      ((x + 2) ^ 12 * ((x + 2) ^ 16 * Y + 1) + (x + 2) ^ 16 * Y + 1))
    (hp' : hp ≤ 2 * x ^ 4) : hg + 0 + 0 + hp ≤ (x + 2) ^ 210 * Y := by
  have hm : (14 * x ^ 8 + x + 2) ^ 14 ≤ (x + 2) ^ 140 := by
    calc (14 * x ^ 8 + x + 2) ^ 14 ≤ ((x + 2) ^ 10) ^ 14 :=
          pow_le_pow_left₀ (by positivity) (combinatorics_graph_exists_lem_110 x hx) 14
      _ = (x + 2) ^ 140 := by rw [← pow_mul]
  generalize h_mem_hyp_2866 : x + 2 = X at hm hg' ⊢
  have hX : 4 ≤ X := by linarith
  have h12 : X ^ 12 + 1 ≤ X ^ 13 := by
    have := combinatorics_graph_le_lem_3184 X 1 12 (by linarith) le_rfl
    simpa using this
  have hΛ := combinatorics_graph_le_lem_3184 X Y 16 (by linarith) hY
  have hL : X ^ 12 * (X ^ 16 * Y + 1) + X ^ 16 * Y + 1 ≤ X ^ 13 * (X ^ 17 * Y) := by
    have e : X ^ 12 * (X ^ 16 * Y + 1) + X ^ 16 * Y + 1 = (X ^ 12 + 1) * (X ^ 16 * Y + 1) := by ring
    rw [e]
    exact mul_le_mul h12 hΛ (by positivity) (by positivity)
  have hG : hg ≤ X ^ 170 * Y := by
    have h1 := mul_le_mul hm hL (by positivity) (by positivity)
    have e : X ^ 140 * (X ^ 13 * (X ^ 17 * Y)) = X ^ 170 * Y := by ring
    linarith
  have hP : hp ≤ X ^ 5 * Y := by
    have h1 : x ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h2 : 2 * X ^ 4 ≤ X * X ^ 4 := by gcongr; linarith
    have h3 : X ^ 5 ≤ X ^ 5 * Y := le_mul_of_one_le_right (by positivity) hY
    have h4 : X * X ^ 4 = X ^ 5 := by ring
    linarith
  have h1 := convex_measure_le_lem X (by linarith) (a := 170) (b := 5) (n := 210) (by norm_num) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ Y)
  linarith

private lemma combinatorics_graph_le_lem_2556 (x H F : ℝ) (hx : 2 ≤ x) (hH : 0 ≤ H) (hF : 1 ≤ F) :
    (x + 2) ^ 6 * (H + 1) ≤ (x + 2) ^ 210 * (H + F) := by
  have hX : 1 ≤ x + 2 := by linarith
  exact mul_le_mul (pow_le_pow_right₀ hX (by norm_num)) (by linarith) (by linarith) (by positivity)

private lemma combinatorics_graph_le_lem_546 (x H F t : ℝ) (hx : 2 ≤ x) (hH : 0 ≤ H) (hF : 1 ≤ F)
    (ht : t ≤ (x + 2) ^ 16 * (H + F) + 1) :
    (x + 2) ^ 6 * (H + 1 + t) ≤ (x + 2) ^ 210 * (H + F) := by
  generalize h_mem_hyp_2866 : x + 2 = X at ht ⊢
  have hX : 4 ≤ X := by linarith
  have hY : 1 ≤ H + F := by linarith
  have h_norm_lt_hyp_22 : 2 ≤ X ^ 16 := by
    calc (2 : ℝ) ≤ X := by linarith
      _ = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_hyp_1114 : 2 * (H + F) ≤ X ^ 16 * (H + F) := mul_le_mul_of_nonneg_right h_norm_lt_hyp_22 (by linarith)
  have h2 : 2 * (X ^ 16 * (H + F)) ≤ X * (X ^ 16 * (H + F)) := by gcongr; linarith
  have e : X * (X ^ 16 * (H + F)) = X ^ 17 * (H + F) := by ring
  have hs : H + 1 + t ≤ X ^ 17 * (H + F) := by linarith
  have h1 := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ X ^ 6)
  have e2 : X ^ 6 * (X ^ 17 * (H + F)) = X ^ 23 * (H + F) := by ring
  have h3 : X ^ 23 * (H + F) ≤ X ^ 210 * (H + F) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (by linarith)
  linarith

theorem combinatorics_graph_eq_lem_4942 : IsPolynomialRingsEqPred848 := by
  intro h_le_hyp_9524 hU h_le_hyp_14450 hCF h_eq_hyp_1110 prop_fld_2140 δ K _ _ i G H IsPolyCoeffNatDegLePred6 h_step_hyp_34190 hH
  classical
  obtain ⟨M, Ω, _, _, C, y, g, hgen, mvpoly_poly_submodule_exists_lem_6, hg2, h_step_hyp_43076, h_mem_hyp_2430⟩ := h_le_hyp_9524 δ K i G H IsPolyCoeffNatDegLePred6 h_step_hyp_34190 hH
  obtain ⟨A, hA, h_step_hyp_35612⟩ := h_le_hyp_14450 K δ _ M i Ω C y hgen
  have h_step_hyp_43812 : C.IsHasDerivEqZeroPred (PlaneModel.value_2 ((algebraMap PlaneModel.AlgebraicNumbers Ω).comp i) C.t y A /
      PlaneModel.value_2 ((algebraMap PlaneModel.AlgebraicNumbers Ω).comp i) C.t y (.C M.Δ) ^ (2 * δ ^ 5 + 1)) := h_step_hyp_35612
  set f : 𝓞 K →+* PlaneModel.AlgebraicNumbers := i.comp (algebraMap (𝓞 K) K) with hf
  have hfinj : Function.Injective f := i.injective.comp RingOfIntegers.coe_injective
  set h_step_hyp_52482 : PlaneModel.AlgebraicNumbers[X] := M.Δ.map f with h_ne_zero_hyp_1198
  have h_ne_zero_hyp_1084 : h_step_hyp_52482 ≠ 0 := (Polynomial.map_ne_zero_iff hfinj).mpr M.ne_zero
  set S : Finset PlaneModel.AlgebraicNumbers := h_step_hyp_52482.roots.toFinset with hS
  have h_mem_hyp_2668 : ∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S := by
    intro v b e h_mem_hyp_1504 he
    have h0 := (hU K δ _ M i Ω C y v b e hgen h_mem_hyp_1504 he).1
    simp only [PlaneModel.value_2, eval₂_C, coe_eval₂RingHom] at h0
    rw [hS, Multiset.mem_toFinset, mem_roots h_ne_zero_hyp_1084, IsRoot.def, h_ne_zero_hyp_1198, eval_map]
    exact h0
  have h_tot_deg_le_hyp_74 : M.Δ.natDegree ≤ 2 * δ ^ 3 := by
    simpa using (M.sized.2.2.1.2 0).1
  have h_card_le_hyp_104 : S.card ≤ 2 * δ ^ 3 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' h_step_hyp_52482).trans ((natDegree_map_le (f := f)).trans h_tot_deg_le_hyp_74))
  obtain ⟨h_le_hyp_6498, l, hl, hnorm⟩ := h_eq_hyp_1110 Ω C g _ S hg2 h_step_hyp_43076 mvpoly_poly_submodule_exists_lem_6 h_step_hyp_43812 h_mem_hyp_2668
  have h_le_hyp_2556 : C.degree_2 ≤ δ := hgen.2.2 ▸ M.degree
  have hδ2 : 2 ≤ δ := h_le_hyp_6498.trans h_le_hyp_2556
  have hl' : l ≤ 2 * δ ^ 4 := by
    calc l ≤ S.card * C.degree_2 := hl
      _ ≤ 2 * δ ^ 3 * δ := Nat.mul_le_mul h_card_le_hyp_104 h_le_hyp_2556
      _ = 2 * δ ^ 4 := by ring
  have hnm : 2 * δ ^ 5 + 1 ≤ 14 * δ ^ 8 := by
    have h1 : δ ^ 5 ≤ δ ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ (by omega)
    omega
  obtain ⟨G', sumDef_264, h_step_hyp_47188, witt_subspace_prop_of_mvpoly_poly_lem_138, matrix_linear_exists_lem_288⟩ :=
    hCF K δ (14 * δ ^ 8) (2 * δ ^ 5 + 1) _ _ M i Ω C y A hgen hA hnm h_step_hyp_43812.1
  have ha : 2 * δ * (14 * δ ^ 8) = 28 * δ ^ 9 := by ring
  rw [ha] at sumDef_264
  have polynomial_rings_lt_lem_106 : 1 ≤ 28 * δ ^ 9 := by have := Nat.one_le_pow 9 δ (by omega); omega
  have h_step_hyp_17138 := prop_fld_2140 K i Ω C _ (28 * δ ^ 9) l G' polynomial_rings_lt_lem_106 h_le_hyp_6498 sumDef_264 h_step_hyp_43812.2.1 witt_subspace_prop_of_mvpoly_poly_lem_138 hnorm
  have hx2 : (2 : ℝ) ≤ δ := by exact_mod_cast hδ2
  have hF := finrank_le_lem_206 K
  have h_ne_zero_hyp_280 : 0 ≤ H := (log_height_le_lem_88 _).trans (hH 0)
  refine ⟨C.degree_2, h_le_hyp_2556, G', 0, -1, _, h_step_hyp_17138, ?_, ?_⟩
  · unfold polynomialRingsDef_362
    rw [mvpoly_poly_sum_ne_zero_lem_2, log_height_eq_zero_lem_40]
    have hp := mvpoly_poly_le_lem_246 (K := K) l (28 * δ ^ 9 - 1)
    have h_step_hyp_2158 : (l : ℝ) ≤ 2 * (δ : ℝ) ^ 4 := by exact_mod_cast hl'
    push_cast at h_step_hyp_47188
    exact combinatorics_graph_le_lem_2638 δ (H + finrankLogDef_14 K) _ _ hx2 (by linarith) h_step_hyp_47188 (hp.trans h_step_hyp_2158)
  · intro P hP j
    rcases h_mem_hyp_2430 P hP j with h1 | ⟨t₀, y₀, hg₀, h2⟩
    · exact Or.inl (h1.trans (combinatorics_graph_le_lem_2556 _ _ _ hx2 h_ne_zero_hyp_280 hF))
    · rcases matrix_linear_exists_lem_288 t₀ y₀ hg₀ with h3 | ⟨s₀, hs₀⟩
      · exact Or.inl (h2.trans (combinatorics_graph_le_lem_546 _ _ _ _ hx2 h_ne_zero_hyp_280 hF h3))
      · exact Or.inr ⟨s₀, t₀, hs₀, h2⟩

end Arithmetic2.AllDegreesForm

import Proofs.ArtinGalois.ArtinGaloisNs1930ModelCoreArithmeticNs2430

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

private lemma mvpoly_poly_sum_ne_zero_lem_2 {K : Type} [Field K] [NumberField K] : AbcStatement.ht (0 : K) = 0 := by
  simp [AbcStatement.ht, Height.logHeight₁_zero]

private lemma log_height_eq_zero_lem_40 {K : Type} [Field K] [NumberField K] : AbcStatement.ht (-1 : K) = 0 := by
  simp [AbcStatement.ht, Height.logHeight₁_neg, Height.logHeight₁_one]

private lemma log_height_le_lem_88 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ AbcStatement.ht x := by
  unfold AbcStatement.ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma log_le_lem_392 {K : Type} [Field K] [NumberField K] (n : ℕ) :
    AbcStatement.ht (n : K) ≤ n := by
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

private lemma combinatorics_graph_exists_lem_110 (x : ℝ) (hx : 2 ≤ x) : 14 * x ^ 8 + x + 2 ≤ (x + 2) ^ 10 := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ x = u + 2 := ⟨x - 2, by linarith, by ring⟩
  have : 0 ≤ (u + 2 + 2) ^ 10 - (14 * (u + 2) ^ 8 + (u + 2) + 2) := by ring_nf; positivity
  linarith

private lemma combinatorics_graph_le_lem_2440 (x mvpoly_poly_det_exists_lem_2 : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ mvpoly_poly_det_exists_lem_2) :
    x + 2 ≤ x * mvpoly_poly_det_exists_lem_2 + 2 ∧ 4 ≤ x * mvpoly_poly_det_exists_lem_2 + 2 := by
  have : 0 ≤ x * (mvpoly_poly_det_exists_lem_2 - 1) := mul_nonneg (by linarith) (by linarith)
  constructor <;> nlinarith

private lemma convex_measure_le_lem (X : ℝ) (hX : 2 ≤ X) {a b : ℕ} (hab : b ≤ a) (hac : a + 1 ≤ 200) :
    X ^ a + X ^ b ≤ X ^ 200 := by
  have hX1 : 1 ≤ X := by linarith
  have h1 : X ^ b ≤ X ^ a := pow_le_pow_right₀ hX1 hab
  have h2 : X ^ (a + 1) ≤ X ^ 200 := pow_le_pow_right₀ hX1 hac
  have h3 : 2 * X ^ a ≤ X * X ^ a := by gcongr
  rw [pow_succ'] at h2
  linarith

private lemma combinatorics_graph_le_lem_430 (X h : ℝ) (hX : 2 ≤ X) (hh : 0 ≤ h) :
    X ^ 14 * (h + 1) + 1 ≤ X ^ 15 * (h + 1) := by
  have h1 : 1 ≤ X ^ 14 * (h + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
  have h2 : 2 * (X ^ 14 * (h + 1)) ≤ X * (X ^ 14 * (h + 1)) := by gcongr
  have h3 : X * (X ^ 14 * (h + 1)) = X ^ 15 * (h + 1) := by ring
  linarith

private lemma combinatorics_graph_le_lem_858 (x X : ℝ) (hx : 2 ≤ x) (h_step_hyp_58126 : x + 2 ≤ X) : (14 * x ^ 8 + x + 2) ^ 14 ≤
    X ^ 140 := by
  have h1 : 14 * x ^ 8 + x + 2 ≤ X ^ 10 :=
    (combinatorics_graph_exists_lem_110 x hx).trans (pow_le_pow_left₀ (by linarith) h_step_hyp_58126 10)
  calc (14 * x ^ 8 + x + 2) ^ 14 ≤ (X ^ 10) ^ 14 := pow_le_pow_left₀ (by positivity) h1 14
    _ = X ^ 140 := by rw [← pow_mul]

private lemma combinatorics_graph_le_lem_1612 (x X : ℝ) (hx : 2 ≤ x) (h_step_hyp_58126 : x + 2 ≤ X) : (x + 2) ^ 12 + 1 ≤
    X ^ 13 := by
  have h1 : (x + 2) ^ 12 ≤ X ^ 12 := pow_le_pow_left₀ (by linarith) h_step_hyp_58126 12
  have h2 : 2 * X ^ 12 ≤ X * X ^ 12 := by gcongr; linarith
  have h3 : 1 ≤ X ^ 12 := one_le_pow₀ (by linarith)
  have h4 : X * X ^ 12 = X ^ 13 := by ring
  linarith

private lemma combinatorics_graph_le_lem_2638 (x mvpoly_poly_det_exists_lem_2 h hg hp : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ mvpoly_poly_det_exists_lem_2) (hh : 0 ≤ h)
    (hg' : hg ≤ (14 * x ^ 8 + x + 2) ^ 14 *
      ((x + 2) ^ 12 * ((x * mvpoly_poly_det_exists_lem_2 + 2) ^ 14 * (h + 1) + 1) + (x * mvpoly_poly_det_exists_lem_2 + 2) ^ 14 * (h + 1) + 1))
    (hp' : hp ≤ 2 * x ^ 4) : hg + 0 + 0 + hp ≤ (x * mvpoly_poly_det_exists_lem_2 + 2) ^ 200 * (h + 1) := by
  obtain ⟨h_step_hyp_58126, h_eq_hyp_2772⟩ := combinatorics_graph_le_lem_2440 x mvpoly_poly_det_exists_lem_2 hx hd
  generalize x * mvpoly_poly_det_exists_lem_2 + 2 = X at h_step_hyp_58126 h_eq_hyp_2772 hg' ⊢
  have h_step_hyp_26740 : 1 ≤ h + 1 := by linarith
  have hL : (x + 2) ^ 12 * (X ^ 14 * (h + 1) + 1) + X ^ 14 * (h + 1) + 1 ≤
      X ^ 13 * (X ^ 15 * (h + 1)) := by
    have e : (x + 2) ^ 12 * (X ^ 14 * (h + 1) + 1) + X ^ 14 * (h + 1) + 1
        = ((x + 2) ^ 12 + 1) * (X ^ 14 * (h + 1) + 1) := by ring
    rw [e]
    exact mul_le_mul (combinatorics_graph_le_lem_1612 x X hx h_step_hyp_58126) (combinatorics_graph_le_lem_430 X h (by linarith) hh) (by positivity)
      (by positivity)
  have hG : hg ≤ X ^ 168 * (h + 1) := by
    have h1 := mul_le_mul (combinatorics_graph_le_lem_858 x X hx h_step_hyp_58126) hL (by positivity) (by positivity)
    have e : X ^ 140 * (X ^ 13 * (X ^ 15 * (h + 1))) = X ^ 168 * (h + 1) := by ring
    linarith
  have hP : hp ≤ X ^ 5 * (h + 1) := by
    have h1 : x ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h2 : 2 * X ^ 4 ≤ X * X ^ 4 := by gcongr; linarith
    have h3 : X ^ 5 ≤ X ^ 5 * (h + 1) := le_mul_of_one_le_right (by positivity) h_step_hyp_26740
    have h4 : X * X ^ 4 = X ^ 5 := by ring
    linarith
  have h1 := convex_measure_le_lem X (by linarith) (a := 168) (b := 5) (by norm_num) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ h + 1)
  linarith

private lemma combinatorics_graph_le_lem_2556 (x mvpoly_poly_det_exists_lem_2 h : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ mvpoly_poly_det_exists_lem_2) (hh : 0 ≤ h) :
    (x + 2) ^ 6 * (h + 1) ≤ (x * mvpoly_poly_det_exists_lem_2 + 2) ^ 200 * (h + 1) := by
  obtain ⟨h_step_hyp_58126, h_eq_hyp_2772⟩ := combinatorics_graph_le_lem_2440 x mvpoly_poly_det_exists_lem_2 hx hd
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  exact (pow_le_pow_left₀ (by linarith) h_step_hyp_58126 6).trans (pow_le_pow_right₀ (by linarith) (by norm_num))

private lemma combinatorics_graph_le_lem_546 (x mvpoly_poly_det_exists_lem_2 h t : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ mvpoly_poly_det_exists_lem_2) (hh : 0 ≤ h) (matrix_linear_exists_lem_1318 : 0 ≤ t)
    (ht : t ≤ (x * mvpoly_poly_det_exists_lem_2 + 2) ^ 14 * (h + 1) + 1) :
    (x + 2) ^ 6 * (h + 1 + t) ≤ (x * mvpoly_poly_det_exists_lem_2 + 2) ^ 200 * (h + 1) := by
  obtain ⟨h_step_hyp_58126, h_eq_hyp_2772⟩ := combinatorics_graph_le_lem_2440 x mvpoly_poly_det_exists_lem_2 hx hd
  generalize x * mvpoly_poly_det_exists_lem_2 + 2 = X at h_step_hyp_58126 h_eq_hyp_2772 ht ⊢
  have hΛ := combinatorics_graph_le_lem_430 X h (by linarith) hh
  have h_step_hyp_26740 : h + 1 ≤ X ^ 15 * (h + 1) := le_mul_of_one_le_left (by linarith)
      (one_le_pow₀ (by linarith))
  have h_norm_lt_hyp_22 : 2 * (X ^ 15 * (h + 1)) ≤ X * (X ^ 15 * (h + 1)) := by gcongr; linarith
  have e : X * (X ^ 15 * (h + 1)) = X ^ 16 * (h + 1) := by ring
  have hs : h + 1 + t ≤ X ^ 16 * (h + 1) := by linarith
  have h_le_hyp_4202 : (x + 2) ^ 6 ≤ X ^ 6 := pow_le_pow_left₀ (by linarith) h_step_hyp_58126 6
  have h1 := mul_le_mul h_le_hyp_4202 hs (by positivity) (by positivity)
  have e2 : X ^ 6 * (X ^ 16 * (h + 1)) = X ^ 22 * (h + 1) := by ring
  have h2 : X ^ 22 * (h + 1) ≤ X ^ 200 * (h + 1) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (by linarith)
  linarith

theorem combinatorics_graph_eq_lem_3434 : IsArtinGaloisEqPred1834 := by
  intro h_le_hyp_9524 hU h_le_hyp_14450 hCF h_eq_hyp_1110 prop_fld_2140 δ K _ _ i G H IsPolyCoeffNatDegLePred6 h_step_hyp_34190 hH
  classical
  obtain ⟨M, Ω, _, _, C, y, g, hgen, mvpoly_poly_submodule_exists_lem_6, hg2, h_step_hyp_43076, h_mem_hyp_2430⟩ := h_le_hyp_9524 δ K i G H IsPolyCoeffNatDegLePred6 h_step_hyp_34190 hH
  obtain ⟨A, hA, h_step_hyp_35612⟩ := h_le_hyp_14450 K δ _ M i Ω C y hgen
  have h_step_hyp_43812 : C.IsHasDerivEqZeroPred (value_2 ((algebraMap AlgebraicNumbers Ω).comp i) C.t y A /
      value_2 ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (.C M.Δ) ^ (2 * δ ^ 5 + 1)) := h_step_hyp_35612
  set f : 𝓞 K →+* AlgebraicNumbers := i.comp (algebraMap (𝓞 K) K) with hf
  have hfinj : Function.Injective f := i.injective.comp RingOfIntegers.coe_injective
  set h_step_hyp_52482 : AlgebraicNumbers[X] := M.Δ.map f with h_ne_zero_hyp_1198
  have h_ne_zero_hyp_1084 : h_step_hyp_52482 ≠ 0 := (Polynomial.map_ne_zero_iff hfinj).mpr M.ne_zero
  set S : Finset AlgebraicNumbers := h_step_hyp_52482.roots.toFinset with hS
  have h_mem_hyp_2668 : ∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S := by
    intro v b e h_mem_hyp_1504 he
    have h0 := (hU K δ _ M i Ω C y v b e hgen h_mem_hyp_1504 he).1
    simp only [value_2, eval₂_C, coe_eval₂RingHom] at h0
    rw [hS, Multiset.mem_toFinset, mem_roots h_ne_zero_hyp_1084, IsRoot.def, h_ne_zero_hyp_1198, eval_map]
    exact h0
  have h_tot_deg_le_hyp_74 : M.Δ.natDegree ≤ 2 * δ ^ 3 := by
    simpa using (M.sized.2.2.1.2 0).1
  have h_card_le_hyp_104 : S.card ≤ 2 * δ ^ 3 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' h_step_hyp_52482).trans
        ((natDegree_map_le (f := f)).trans h_tot_deg_le_hyp_74))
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
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have h_ne_zero_hyp_280 : 0 ≤ H := (log_height_le_lem_88 _).trans (hH 0)
  refine ⟨C.degree_2, h_le_hyp_2556, G', 0, -1, _, h_step_hyp_17138, ?_, ?_⟩
  · rw [mvpoly_poly_sum_ne_zero_lem_2, log_height_eq_zero_lem_40]
    have hp := mvpoly_poly_le_lem_246 (K := K) l (28 * δ ^ 9 - 1)
    have h_step_hyp_2158 : (l : ℝ) ≤ 2 * (δ : ℝ) ^ 4 := by exact_mod_cast hl'
    push_cast at h_step_hyp_47188
    exact combinatorics_graph_le_lem_2638 δ (finrank ℚ K) H _ _ hx2 core_arithmetic_eq_lem_3242 h_ne_zero_hyp_280 h_step_hyp_47188 (hp.trans h_step_hyp_2158)
  · intro P hP j
    rcases h_mem_hyp_2430 P hP j with h1 | ⟨t₀, y₀, hg₀, h2⟩
    · exact Or.inl (h1.trans (combinatorics_graph_le_lem_2556 _ _ _ hx2 core_arithmetic_eq_lem_3242 h_ne_zero_hyp_280))
    · rcases matrix_linear_exists_lem_288 t₀ y₀ hg₀ with h3 | ⟨s₀, hs₀⟩
      · exact Or.inl (h2.trans (combinatorics_graph_le_lem_546 _ _ _ _ hx2 core_arithmetic_eq_lem_3242 h_ne_zero_hyp_280 (log_height_le_lem_88 t₀) h3))
      · exact Or.inr ⟨s₀, t₀, hs₀, h2⟩

end ExplicitBounds.ArtinGaloisNs1930

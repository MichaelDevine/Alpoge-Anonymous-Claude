import Proofs.PolynomialRings.AllDegreesFormMvpolyPolyIdealPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module MvPolynomial

private theorem polynomial_rings_le_lem_1584 {F : Type} [Field F] [NumberField F] (x y : F) :
    house (x - y) ≤ house x + house y := by
  unfold house
  rw [map_sub]
  exact norm_sub_le _ _

private theorem polynomial_rings_le_lem_1932 {F : Type} [Field F] [NumberField F] {r : ℕ} {s : Fin r → 𝓞 F}
    {ℓ Λ : ℝ} (hs : IsPresentation s ℓ Λ) : 1 ≤ Λ ∧ (r : ℝ) ≤ Λ := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hdisc : 0 ≤ discrFinrankLogDef_4 F := by
    unfold discrFinrankLogDef_4
    refine div_nonneg (Real.log_nonneg ?_) (by positivity)
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    have h' : ((1 : ℤ) : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := by exact_mod_cast h
    simpa using h'
  have hdiff : 0 ≤ logDef_62 F := by
    unfold logDef_62 finrankExpDef_4
    have he := Real.one_le_exp hdisc
    have has_deriv_eq_lem_62 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h1 : (1 : ℝ) ≤ 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F)) := by
      nlinarith
    linarith [Real.log_nonneg h1]
  have h_step_hyp_22378 : 4 ≤ Real.log (finrankLogExpDef F) := by
    unfold finrankLogExpDef
    rw [Real.log_exp]
    nlinarith [Real.log_nonneg hd]
  have h := hs.size.2.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  constructor <;> linarith

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_824 {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)
    (P Q : MvPolynomial (Fin r) ℤ) : mvpolyPolyMvpolyDef_258 s (P - Q) = mvpolyPolyMvpolyDef_258 s P - mvpolyPolyMvpolyDef_258 s Q := by
  simp only [mvpolyPolyMvpolyDef_258, map_sub]

private theorem matrix_linear_eq_of_mvpoly_poly_lem_140 {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)
    (P Q : MvPolynomial (Fin r) ℤ) : mvpolyPolyMvpolyDef_258 s (P + Q) = mvpolyPolyMvpolyDef_258 s P + mvpolyPolyMvpolyDef_258 s Q := by
  simp only [mvpolyPolyMvpolyDef_258, map_add]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_242 {F : Type} [Field F] [NumberField F] {r : ℕ} {ℓ B B' : ℝ} {a m : ℕ}
    {η : MvPolynomial (Fin r) (𝓞 F)} (ha : a ≤ m) (hB : B ≤ B') (h : IsMvpolyPolyExpLePred6 ℓ m η B) :
    IsMvpolyPolyExpLePred6 ℓ a η B' :=
  fun μ hμ => (h μ (lt_of_lt_of_le hμ ha)).trans hB

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_570 {F : Type} [Field F] [NumberField F] {r : ℕ} {ℓ B B' : ℝ} {m : ℕ}
    {η η' : MvPolynomial (Fin r) (𝓞 F)} (h : IsMvpolyPolyExpLePred6 ℓ m η B) (h' : IsMvpolyPolyExpLePred6 ℓ m η' B') :
    IsMvpolyPolyExpLePred6 ℓ m (η - η') (B + B') := by
  intro μ hμ
  rw [coeff_sub]
  have hsub : (((η.coeff μ - η'.coeff μ : 𝓞 F)) : F) = (η.coeff μ : F) - (η'.coeff μ : F) := by
    push_cast; rfl
  rw [hsub]
  calc house ((η.coeff μ : F) - (η'.coeff μ : F)) * Real.exp (ℓ * μ.degree)
      ≤ (house (η.coeff μ : F) + house (η'.coeff μ : F)) * Real.exp (ℓ * μ.degree) := by
        gcongr
        exact polynomial_rings_le_lem_1584 _ _
    _ = house (η.coeff μ : F) * Real.exp (ℓ * μ.degree)
        + house (η'.coeff μ : F) * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (h μ hμ) (h' μ hμ)

private theorem mvpoly_poly_prop_lem_206 {r : ℕ} {ℓ B : ℝ} (k : ℕ) (hB : 0 ≤ B) :
    MatrixLinearTaylorNs2 ℓ k (0 : MvPolynomial (Fin r) ℤ) B :=
  ⟨fun i => by simp [degreeOf_zero], fun μ => by simpa using hB⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1096 {r : ℕ} {ℓ B B' B'' : ℝ} {k k' n : ℕ}
    {P P' : MvPolynomial (Fin r) ℤ} (h : MatrixLinearTaylorNs2 ℓ k P B) (h' : MatrixLinearTaylorNs2 ℓ k' P' B') (hk : k ≤ n)
    (hk' : k' ≤ n) (hB : B + B' ≤ B'') : MatrixLinearTaylorNs2 ℓ n (P + P') B'' := by
  refine ⟨fun i => (degreeOf_add_le i P P').trans
    (max_le ((h.1 i).trans hk) ((h'.1 i).trans hk')), fun μ => ?_⟩
  have hc : (P + P').coeff μ = P.coeff μ + P'.coeff μ := by simp
  rw [hc, Int.cast_add]
  calc |((P.coeff μ : ℤ) : ℝ) + ((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|((P.coeff μ : ℤ) : ℝ)| + |((P'.coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) := by
        gcongr
        exact abs_add_le _ _
    _ = |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
        + |((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (h.2 μ) (h'.2 μ)
    _ ≤ B'' := hB

private theorem polynomial_rings_le_lem_1310 {m a r : ℕ} {Λ C : ℝ} (ham : a + 1 ≤ m) (hr : (r : ℝ) ≤ Λ)
    (hΛ : 1 ≤ Λ) (hC : 1 ≤ C) :
    C + Real.exp (2 * ((4 * a + 1 : ℕ) : ℝ) * r) * (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C) ≤
      Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C := by
  have h_le_hyp_5828 : (a : ℝ) + 1 ≤ m := by exact_mod_cast ham
  have hm1 : (1 : ℝ) ≤ m := by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set X := 2 * ((4 * a + 1 : ℕ) : ℝ) * r + 70 * ((a : ℝ) + 1) ^ 2 * Λ with hX
  clear_value X
  have h_step_hyp_61424 : 0 ≤ X := by rw [hX]; push_cast; positivity
  have hmul : Real.exp (2 * ((4 * a + 1 : ℕ) : ℝ) * r) * (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C)
      = Real.exp X * C := by rw [hX, Real.exp_add]; ring
  rw [hmul]
  have h2 : (2 : ℝ) ≤ Real.exp Λ := by linarith [Real.add_one_le_exp 1, Real.exp_le_exp.mpr hΛ]
  have h_log_le_hyp_1170 : X + Λ ≤ 80 * (m : ℝ) ^ 2 * Λ := by
    rw [hX]; push_cast
    have h1 : 2 * (4 * (a : ℝ) + 1) * r ≤ 8 * m * Λ := by
      have : 2 * (4 * (a : ℝ) + 1) ≤ 8 * m := by linarith
      calc 2 * (4 * (a : ℝ) + 1) * r ≤ 8 * m * r := by gcongr
        _ ≤ 8 * m * Λ := by gcongr
    have h2' : 70 * ((a : ℝ) + 1) ^ 2 * Λ ≤ 70 * (m : ℝ) ^ 2 * Λ := by
      have : ((a : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
      have h_le_hyp_6862 : 0 ≤ Λ := by linarith
      nlinarith
    have h3 : 8 * (m : ℝ) * Λ + Λ ≤ 9 * (m : ℝ) ^ 2 * Λ := by
      have : 8 * (m : ℝ) + 1 ≤ 9 * (m : ℝ) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have val_fld_5594 : 0 ≤ C := by linarith
  have he1 : 1 ≤ Real.exp X := Real.one_le_exp h_step_hyp_61424
  calc C + Real.exp X * C ≤ 2 * Real.exp X * C := by nlinarith
    _ ≤ Real.exp Λ * Real.exp X * C := by gcongr
    _ = Real.exp (X + Λ) * C := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C := by gcongr

private theorem mvpoly_poly_exp_exists_lem_2 (hN : ExpStruct24) (hS : ExpStruct14) {F : Type} [Field F]
    [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ Λ : ℝ} (hs : IsPresentation s ℓ Λ) :
    ∀ n a : ℕ, a + n = m → ∀ (Q : MvPolynomial (Fin r) ℤ) (C : ℝ), 1 ≤ C →
      MatrixLinearTaylorNs6 a (mvpolyPolyMvpolyDef_258 s Q) 0 → IsMvpolyPolyExpLePred6 ℓ m (mvpolyPolyMvpolyDef_258 s Q) C →
      ∃ R, MatrixLinearTaylorNs6 m (mvpolyPolyMvpolyDef_258 s R) (mvpolyPolyMvpolyDef_258 s Q) ∧
        MatrixLinearTaylorNs2 ℓ (4 * m) R (n * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n * C) := by
  obtain ⟨hΛ, hr⟩ := polynomial_rings_le_lem_1932 hs
  have hD : 1 ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) := Real.one_le_exp (by positivity)
  intro n
  induction n with
  | zero =>
    intro a ha Q C hC hQ _
    simp only [add_zero] at ha
    subst ha
    refine ⟨0, fun μ hμ => ?_, mvpoly_poly_prop_lem_206 _ (by simp)⟩
    rw [hQ μ hμ]
    simp [mvpolyPolyMvpolyDef_258]
  | succ n ih =>
    intro a ha Q C hC hQ h_ne_zero_hyp_1238
    have ham : a + 1 ≤ m := by omega
    obtain ⟨P', h_step_hyp_62026, h_val_hyp_64⟩ := hS F r a s ℓ Λ C hs hC Q hQ (polynomial_rings_prop_of_mvpoly_poly_lem_242 ham le_rfl h_ne_zero_hyp_1238)
    have h_eq_hyp_5496 := (hN F r (4 * a + 1) 0 m s ℓ (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C) 0
      hs.inf_place_exp_le_lem_6).1 P' h_val_hyp_64
    have hQ' : IsMvpolyPolyExpLePred6 ℓ m (mvpolyPolyMvpolyDef_258 s (Q - P')) (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C) := by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_824]
      exact polynomial_rings_prop_of_mvpoly_poly_lem_242 le_rfl (polynomial_rings_le_lem_1310 ham hr hΛ hC) (polynomial_rings_prop_of_mvpoly_poly_lem_570 h_ne_zero_hyp_1238 h_eq_hyp_5496)
    have h_step_hyp_13576 : MatrixLinearTaylorNs6 (a + 1) (mvpolyPolyMvpolyDef_258 s (Q - P')) 0 := by
      intro μ hμ
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_824, coeff_sub, h_step_hyp_62026 μ hμ, sub_self]
      simp
    obtain ⟨R, h_step_hyp_51082, h_step_hyp_35234⟩ := ih (a + 1) (by omega) (Q - P') _
      (one_le_mul_of_one_le_of_one_le hD hC) h_step_hyp_13576 hQ'
    refine ⟨R + P', fun μ hμ => ?_, polynomial_rings_prop_of_mvpoly_poly_lem_1096 h_step_hyp_35234 h_val_hyp_64 le_rfl (by omega) ?_⟩
    · have hc : (mvpolyPolyMvpolyDef_258 s R + mvpolyPolyMvpolyDef_258 s P').coeff μ
          = (mvpolyPolyMvpolyDef_258 s R).coeff μ + (mvpolyPolyMvpolyDef_258 s P').coeff μ := by simp
      rw [matrix_linear_eq_of_mvpoly_poly_lem_140, hc, h_step_hyp_51082 μ hμ, polynomial_rings_eq_of_mvpoly_poly_lem_824, coeff_sub, sub_add_cancel]
    · have hE : Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) := by
        have h_le_hyp_5828 : (a : ℝ) + 1 ≤ m := by exact_mod_cast ham
        have : ((a : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
        gcongr
        norm_num
      have h_exists_hyp_264 : Real.exp (80 * (m : ℝ) ^ 2 * Λ) ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) :=
        le_self_pow₀ hD (by omega)
      have val_fld_5594 : 0 ≤ C := by linarith
      have h_step_hyp_22614 := mul_le_mul_of_nonneg_right (hE.trans h_exists_hyp_264) val_fld_5594
      calc (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n * (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C)
            + Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C
          ≤ (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C
            + Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by
            have hp : (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n
                * (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C)
                = (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by ring
            linarith
        _ = ((n + 1 : ℕ) : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by
            push_cast; ring

private theorem exp_le_lem_402 {m : ℕ} {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    Real.exp (3 * m * Λ) + m * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ) ≤
      Real.exp (200 * (m : ℝ) ^ 3 * Λ) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_le_hyp_6862 : 0 ≤ Λ := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m = Real.exp (80 * (m : ℝ) ^ 3 * Λ) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have h_step_hyp_43500 : (m : ℝ) ≤ Real.exp (m * Λ) := by
    have := Real.add_one_le_exp (m * Λ)
    nlinarith
  have h2 : (2 : ℝ) ≤ Real.exp (m * Λ) := by
    have := Real.add_one_le_exp (m * Λ)
    nlinarith
  set Y := 80 * (m : ℝ) ^ 3 * Λ + 11 * m * Λ with hY
  clear_value Y
  have hA : Real.exp (3 * m * Λ) ≤ Real.exp Y := by
    rw [hY]; gcongr; nlinarith [pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) 3]
  have hB : (m : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ) ≤ Real.exp Y := by
    rw [deriv_coeff_nat_deg_le_lem_6, hY, show 80 * (m : ℝ) ^ 3 * Λ + 11 * m * Λ
      = m * Λ + 80 * (m : ℝ) ^ 3 * Λ + 10 * m * Λ by ring, Real.exp_add, Real.exp_add]
    gcongr
  have hC : Y + m * Λ ≤ 200 * (m : ℝ) ^ 3 * Λ := by
    rw [hY]
    have : 12 * (m : ℝ) ≤ 120 * (m : ℝ) ^ 3 := by nlinarith
    nlinarith
  calc Real.exp (3 * m * Λ) + m * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ)
      ≤ 2 * Real.exp Y := by linarith
    _ ≤ Real.exp (m * Λ) * Real.exp Y := by gcongr
    _ = Real.exp (Y + m * Λ) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (200 * (m : ℝ) ^ 3 * Λ) := by gcongr

theorem polynomial_rings_eq_lem_6742 : IsWittSubspaceEqPred420 := by
  intro hN hS h_le_hyp_12420 F _ _ r m s ℓ Λ B hs hB P hP
  obtain ⟨hΛ, -⟩ := polynomial_rings_le_lem_1932 hs
  obtain ⟨P₀, h_step_hyp_29352, h_step_hyp_21304⟩ := h_le_hyp_12420 F r m s ℓ Λ B hs hB (mvpolyPolyMvpolyDef_258 s P) hP
  have hQ : IsMvpolyPolyExpLePred6 ℓ m (mvpolyPolyMvpolyDef_258 s (P - P₀)) (Real.exp (10 * m * Λ)) := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_824]; exact h_step_hyp_29352
  have h_step_hyp_48100 : 1 ≤ Real.exp (10 * m * Λ) := Real.one_le_exp (by positivity)
  obtain ⟨R, h_step_hyp_51082, h_step_hyp_35234⟩ := mvpoly_poly_exp_exists_lem_2 hN hS hs m 0 (zero_add m) (P - P₀) _ h_step_hyp_48100
    (fun μ hμ => absurd hμ (Nat.not_lt_zero _)) hQ
  refine ⟨P₀ + R, fun μ hμ => ?_, polynomial_rings_prop_of_mvpoly_poly_lem_1096 h_step_hyp_21304 h_step_hyp_35234 (by omega) le_rfl ?_⟩
  · have hc : (mvpolyPolyMvpolyDef_258 s P₀ + mvpolyPolyMvpolyDef_258 s R).coeff μ
        = (mvpolyPolyMvpolyDef_258 s P₀).coeff μ + (mvpolyPolyMvpolyDef_258 s R).coeff μ := by simp
    rw [matrix_linear_eq_of_mvpoly_poly_lem_140, hc, h_step_hyp_51082 μ hμ, polynomial_rings_eq_of_mvpoly_poly_lem_824, coeff_sub, add_sub_cancel]
  · linarith [exp_le_lem_402 (m := m) hΛ]

theorem polynomial_rings_eq_lem_5160 : IsWittSubspaceEqPred420 := polynomial_rings_eq_lem_6742

end Arithmetic2.AllDegreesForm

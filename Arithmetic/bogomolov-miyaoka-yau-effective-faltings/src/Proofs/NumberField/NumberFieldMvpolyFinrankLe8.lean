import Proofs.NumberField.NumberFieldMvpolyFinrank77

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module MvPolynomial

private theorem le_of_number_field_lem_111 {F : Type} [Field F] [NumberField F] (x y : F) :
    house (x - y) ≤ house x + house y := by
  unfold house
  rw [map_sub]
  exact norm_sub_le _ _

private theorem aux_le_lem_10575 {F : Type} [Field F] [NumberField F] {r : ℕ} {s : Fin r → 𝓞 F}
    {ℓ Λ : ℝ} (hs : aux_decl_163 s ℓ Λ) : 1 ≤ Λ ∧ (r : ℝ) ≤ Λ := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hdisc : 0 ≤ numberFieldFinrankLogDef_102 F := by
    unfold numberFieldFinrankLogDef_102
    refine div_nonneg (Real.log_nonneg ?_) (by positivity)
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    have h' : ((1 : ℤ) : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := by exact_mod_cast h
    simpa using h'
  have hdiff : 0 ≤ logDef_110 F := by
    unfold logDef_110 finrankExpDef
    have he := Real.one_le_exp hdisc
    have aux_sym_5488 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h1 : (1 : ℝ) ≤ 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F)) := by
      nlinarith
    linarith [Real.log_nonneg h1]
  have h_step_19785 : 4 ≤ Real.log (finrankExpLogDef F) := by
    unfold finrankExpLogDef
    rw [Real.log_exp]
    nlinarith [Real.log_nonneg hd]
  have h := hs.size.2.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  constructor <;> linarith

private theorem eq_of_mvpoly_lem_191 {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)
    (P Q : MvPolynomial (Fin r) ℤ) : aux_sym_6628 s (P - Q) = aux_sym_6628 s P - aux_sym_6628 s Q := by
  simp only [aux_sym_6628, map_sub]

private theorem eq_of_mvpoly_lem_80 {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)
    (P Q : MvPolynomial (Fin r) ℤ) : aux_sym_6628 s (P + Q) = aux_sym_6628 s P + aux_sym_6628 s Q := by
  simp only [aux_sym_6628, map_add]

private theorem of_number_field_mvpoly_lem_7 {F : Type} [Field F] [NumberField F] {r : ℕ} {ℓ B B' : ℝ} {a m : ℕ}
    {η : MvPolynomial (Fin r) (𝓞 F)} (ha : a ≤ m) (hB : B ≤ B') (h : mvpolyExpCoeffDef_3 ℓ m η B) :
    mvpolyExpCoeffDef_3 ℓ a η B' :=
  fun μ hμ => (h μ (lt_of_lt_of_le hμ ha)).trans hB

private theorem of_number_field_mvpoly_lem_12 {F : Type} [Field F] [NumberField F] {r : ℕ} {ℓ B B' : ℝ} {m : ℕ}
    {η η' : MvPolynomial (Fin r) (𝓞 F)} (h : mvpolyExpCoeffDef_3 ℓ m η B) (h' : mvpolyExpCoeffDef_3 ℓ m η' B') :
    mvpolyExpCoeffDef_3 ℓ m (η - η') (B + B') := by
  intro μ hμ
  rw [coeff_sub]
  have hsub : (((η.coeff μ - η'.coeff μ : 𝓞 F)) : F) = (η.coeff μ : F) - (η'.coeff μ : F) := by
    push_cast; rfl
  rw [hsub]
  calc house ((η.coeff μ : F) - (η'.coeff μ : F)) * Real.exp (ℓ * μ.degree)
      ≤ (house (η.coeff μ : F) + house (η'.coeff μ : F)) * Real.exp (ℓ * μ.degree) := by
        gcongr
        exact le_of_number_field_lem_111 _ _
    _ = house (η.coeff μ : F) * Real.exp (ℓ * μ.degree)
        + house (η'.coeff μ : F) * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (h μ hμ) (h' μ hμ)

private theorem mvpoly_lem_164 {r : ℕ} {ℓ B : ℝ} (k : ℕ) (hB : 0 ≤ B) :
    AuxNs3545 ℓ k (0 : MvPolynomial (Fin r) ℤ) B :=
  ⟨fun i => by simp [degreeOf_zero], fun μ => by simpa using hB⟩

private theorem of_mvpoly_lem_448 {r : ℕ} {ℓ B B' B'' : ℝ} {k k' n : ℕ}
    {P P' : MvPolynomial (Fin r) ℤ} (h : AuxNs3545 ℓ k P B) (h' : AuxNs3545 ℓ k' P' B') (hk : k ≤ n)
    (hk' : k' ≤ n) (hB : B + B' ≤ B'') : AuxNs3545 ℓ n (P + P') B'' := by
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

private theorem aux_le_lem_7134 {m a r : ℕ} {Λ C : ℝ} (ham : a + 1 ≤ m) (hr : (r : ℝ) ≤ Λ)
    (hΛ : 1 ≤ Λ) (hC : 1 ≤ C) :
    C + Real.exp (2 * ((4 * a + 1 : ℕ) : ℝ) * r) * (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C) ≤
      Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C := by
  have h_step_20952 : (a : ℝ) + 1 ≤ m := by exact_mod_cast ham
  have hm1 : (1 : ℝ) ≤ m := by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set X := 2 * ((4 * a + 1 : ℕ) : ℝ) * r + 70 * ((a : ℝ) + 1) ^ 2 * Λ with hX
  clear_value X
  have h_step_54353 : 0 ≤ X := by rw [hX]; push_cast; positivity
  have hmul : Real.exp (2 * ((4 * a + 1 : ℕ) : ℝ) * r) * (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C)
      = Real.exp X * C := by rw [hX, Real.exp_add]; ring
  rw [hmul]
  have h2 : (2 : ℝ) ≤ Real.exp Λ := by linarith [Real.add_one_le_exp 1, Real.exp_le_exp.mpr hΛ]
  have h_step_53387 : X + Λ ≤ 80 * (m : ℝ) ^ 2 * Λ := by
    rw [hX]; push_cast
    have h1 : 2 * (4 * (a : ℝ) + 1) * r ≤ 8 * m * Λ := by
      have : 2 * (4 * (a : ℝ) + 1) ≤ 8 * m := by linarith
      calc 2 * (4 * (a : ℝ) + 1) * r ≤ 8 * m * r := by gcongr
        _ ≤ 8 * m * Λ := by gcongr
    have h2' : 70 * ((a : ℝ) + 1) ^ 2 * Λ ≤ 70 * (m : ℝ) ^ 2 * Λ := by
      have : ((a : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
      have h_step_24673 : 0 ≤ Λ := by linarith
      nlinarith
    have h3 : 8 * (m : ℝ) * Λ + Λ ≤ 9 * (m : ℝ) ^ 2 * Λ := by
      have : 8 * (m : ℝ) + 1 ≤ 9 * (m : ℝ) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have aux_sym_9176 : 0 ≤ C := by linarith
  have he1 : 1 ≤ Real.exp X := Real.one_le_exp h_step_54353
  calc C + Real.exp X * C ≤ 2 * Real.exp X * C := by nlinarith
    _ ≤ Real.exp Λ * Real.exp X * C := by gcongr
    _ = Real.exp (X + Λ) * C := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C := by gcongr

private theorem mvpoly_exp_le_of_number_field_lem_3 (hN : numberFieldExpAevalDef) (hS : numberFieldExpDef_5) {F : Type} [Field F]
    [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ Λ : ℝ} (hs : aux_decl_163 s ℓ Λ) :
    ∀ n a : ℕ, a + n = m → ∀ (Q : MvPolynomial (Fin r) ℤ) (C : ℝ), 1 ≤ C →
      AuxNs6423 a (aux_sym_6628 s Q) 0 → mvpolyExpCoeffDef_3 ℓ m (aux_sym_6628 s Q) C →
      ∃ R, AuxNs6423 m (aux_sym_6628 s R) (aux_sym_6628 s Q) ∧
        AuxNs3545 ℓ (4 * m) R (n * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n * C) := by
  obtain ⟨hΛ, hr⟩ := aux_le_lem_10575 hs
  have hD : 1 ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) := Real.one_le_exp (by positivity)
  intro n
  induction n with
  | zero =>
    intro a ha Q C hC hQ _
    simp only [add_zero] at ha
    subst ha
    refine ⟨0, fun μ hμ => ?_, mvpoly_lem_164 _ (by simp)⟩
    rw [hQ μ hμ]
    simp [aux_sym_6628]
  | succ n ih =>
    intro a ha Q C hC hQ h_step_34479
    have ham : a + 1 ≤ m := by omega
    obtain ⟨P', h_step_54909, h_step_12138⟩ := hS F r a s ℓ Λ C hs hC Q hQ (of_number_field_mvpoly_lem_7 ham le_rfl h_step_34479)
    have h_step_31635 := (hN F r (4 * a + 1) 0 m s ℓ (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C) 0
      hs.aux_sym_7599).1 P' h_step_12138
    have hQ' : mvpolyExpCoeffDef_3 ℓ m (aux_sym_6628 s (Q - P')) (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C) := by
      rw [eq_of_mvpoly_lem_191]
      exact of_number_field_mvpoly_lem_7 le_rfl (aux_le_lem_7134 ham hr hΛ hC) (of_number_field_mvpoly_lem_12 h_step_34479 h_step_31635)
    have h_step_11981 : AuxNs6423 (a + 1) (aux_sym_6628 s (Q - P')) 0 := by
      intro μ hμ
      rw [eq_of_mvpoly_lem_191, coeff_sub, h_step_54909 μ hμ, sub_self]
      simp
    obtain ⟨R, h_step_45235, h_step_31068⟩ := ih (a + 1) (by omega) (Q - P') _
      (one_le_mul_of_one_le_of_one_le hD hC) h_step_11981 hQ'
    refine ⟨R + P', fun μ hμ => ?_, of_mvpoly_lem_448 h_step_31068 h_step_12138 le_rfl (by omega) ?_⟩
    · have hc : (aux_sym_6628 s R + aux_sym_6628 s P').coeff μ
          = (aux_sym_6628 s R).coeff μ + (aux_sym_6628 s P').coeff μ := by simp
      rw [eq_of_mvpoly_lem_80, hc, h_step_45235 μ hμ, eq_of_mvpoly_lem_191, coeff_sub, sub_add_cancel]
    · have hE : Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) := by
        have h_step_20952 : (a : ℝ) + 1 ≤ m := by exact_mod_cast ham
        have : ((a : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
        gcongr
        norm_num
      have h_step_30864 : Real.exp (80 * (m : ℝ) ^ 2 * Λ) ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) :=
        le_self_pow₀ hD (by omega)
      have aux_sym_9176 : 0 ≤ C := by linarith
      have h_step_20001 := mul_le_mul_of_nonneg_right (hE.trans h_step_30864) aux_sym_9176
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

private theorem aux_lem_19674 {m : ℕ} {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    Real.exp (3 * m * Λ) + m * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ) ≤
      Real.exp (200 * (m : ℝ) ^ 3 * Λ) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_step_24673 : 0 ≤ Λ := by linarith
  have aux_sym_5406 : Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m = Real.exp (80 * (m : ℝ) ^ 3 * Λ) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have h_step_38414 : (m : ℝ) ≤ Real.exp (m * Λ) := by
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
    rw [aux_sym_5406, hY, show 80 * (m : ℝ) ^ 3 * Λ + 11 * m * Λ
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

theorem aux_lem_30247 : auxDef_3606 := by
  intro hN hS h_step_44574 F _ _ r m s ℓ Λ B hs hB P hP
  obtain ⟨hΛ, -⟩ := aux_le_lem_10575 hs
  obtain ⟨P₀, h_step_25927, h_step_18830⟩ := h_step_44574 F r m s ℓ Λ B hs hB (aux_sym_6628 s P) hP
  have hQ : mvpolyExpCoeffDef_3 ℓ m (aux_sym_6628 s (P - P₀)) (Real.exp (10 * m * Λ)) := by
    rw [eq_of_mvpoly_lem_191]; exact h_step_25927
  have h_step_42554 : 1 ≤ Real.exp (10 * m * Λ) := Real.one_le_exp (by positivity)
  obtain ⟨R, h_step_45235, h_step_31068⟩ := mvpoly_exp_le_of_number_field_lem_3 hN hS hs m 0 (zero_add m) (P - P₀) _ h_step_42554
    (fun μ hμ => absurd hμ (Nat.not_lt_zero _)) hQ
  refine ⟨P₀ + R, fun μ hμ => ?_, of_mvpoly_lem_448 h_step_18830 h_step_31068 (by omega) le_rfl ?_⟩
  · have hc : (aux_sym_6628 s P₀ + aux_sym_6628 s R).coeff μ
        = (aux_sym_6628 s P₀).coeff μ + (aux_sym_6628 s R).coeff μ := by simp
    rw [eq_of_mvpoly_lem_80, hc, h_step_45235 μ hμ, eq_of_mvpoly_lem_191, coeff_sub, add_sub_cancel]
  · linarith [aux_lem_19674 (m := m) hΛ]

theorem aux_lem_23093 : auxDef_3606 := aux_lem_30247

end aux_sym_5167.aux_sym_10058

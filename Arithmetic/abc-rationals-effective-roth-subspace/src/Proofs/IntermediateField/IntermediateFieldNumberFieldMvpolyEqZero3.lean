import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs13

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module WithZero aux_sym_5167.D

private lemma aux_sym_2091 {K : Type} [Field K] [NumberField K] : aux_sym_4157.ht (0 : K) = 0 := by
  simp [aux_sym_4157.ht, Height.logHeight₁_zero]

private lemma eq_zero_of_number_field_lem_22 {K : Type} [Field K] [NumberField K] : aux_sym_4157.ht (-1 : K) = 0 := by
  simp [aux_sym_4157.ht, Height.logHeight₁_neg, Height.logHeight₁_one]

private lemma aux_sym_6339 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ aux_sym_4157.ht x := by
  unfold aux_sym_4157.ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma aux_sym_2843 {K : Type} [Field K] [NumberField K] (n : ℕ) :
    aux_sym_4157.ht (n : K) ≤ n := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hsum := Height.logHeight₁_sum_le (Finset.range n) (fun _ => (1 : K))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one,
    NumberField.totalWeight_eq_finrank, mul_zero, add_zero] at hsum
  unfold aux_sym_4157.ht
  rw [div_le_iff₀ hd]
  calc Height.logHeight₁ (n : K) ≤ finrank ℚ K * Real.log n := hsum
    _ ≤ finrank ℚ K * n := by gcongr; exact Real.log_le_self (Nat.cast_nonneg n)
    _ = n * finrank ℚ K := mul_comm _ _

private lemma mvpoly_le_of_number_field_lem {K : Type} [Field K] [NumberField K] (l k : ℕ) :
    mvpolyCoeffSumDef (MvPolynomial.C (l : K) * MvPolynomial.X (0 : Fin 2) ^ k) ≤ l := by
  classical
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, mvpolyCoeffSumDef,
    MvPolynomial.support_monomial]
  split_ifs with h
  · simp
  · simpa [MvPolynomial.coeff_monomial] using aux_sym_2843 (K := K) l

private lemma aux_le_lem_2623 (x : ℝ) (hx : 2 ≤ x) : 14 * x ^ 8 + x + 2 ≤ (x + 2) ^ 10 := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ x = u + 2 := ⟨x - 2, by linarith, by ring⟩
  have : 0 ≤ (u + 2 + 2) ^ 10 - (14 * (u + 2) ^ 8 + (u + 2) + 2) := by ring_nf; positivity
  linarith

private lemma aux_le_lem_8460 (x aux_sym_4684 : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ aux_sym_4684) :
    x + 2 ≤ x * aux_sym_4684 + 2 ∧ 4 ≤ x * aux_sym_4684 + 2 := by
  have : 0 ≤ x * (aux_sym_4684 - 1) := mul_nonneg (by linarith) (by linarith)
  constructor <;> nlinarith

private lemma aux_le_lem_10 (X : ℝ) (hX : 2 ≤ X) {a b : ℕ} (hab : b ≤ a) (hac : a + 1 ≤ 200) :
    X ^ a + X ^ b ≤ X ^ 200 := by
  have hX1 : 1 ≤ X := by linarith
  have h1 : X ^ b ≤ X ^ a := pow_le_pow_right₀ hX1 hab
  have h2 : X ^ (a + 1) ≤ X ^ 200 := pow_le_pow_right₀ hX1 hac
  have h3 : 2 * X ^ a ≤ X * X ^ a := by gcongr
  rw [pow_succ'] at h2
  linarith

private lemma aux_le_lem_1465 (X h : ℝ) (hX : 2 ≤ X) (hh : 0 ≤ h) :
    X ^ 14 * (h + 1) + 1 ≤ X ^ 15 * (h + 1) := by
  have h1 : 1 ≤ X ^ 14 * (h + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
  have h2 : 2 * (X ^ 14 * (h + 1)) ≤ X * (X ^ 14 * (h + 1)) := by gcongr
  have h3 : X * (X ^ 14 * (h + 1)) = X ^ 15 * (h + 1) := by ring
  linarith

private lemma aux_le_lem_2981 (x X : ℝ) (hx : 2 ≤ x) (h_step_51427 : x + 2 ≤ X) : (14 * x ^ 8 + x + 2) ^ 14 ≤
    X ^ 140 := by
  have h1 : 14 * x ^ 8 + x + 2 ≤ X ^ 10 :=
    (aux_le_lem_2623 x hx).trans (pow_le_pow_left₀ (by linarith) h_step_51427 10)
  calc (14 * x ^ 8 + x + 2) ^ 14 ≤ (X ^ 10) ^ 14 := pow_le_pow_left₀ (by positivity) h1 14
    _ = X ^ 140 := by rw [← pow_mul]

private lemma aux_le_lem_5485 (x X : ℝ) (hx : 2 ≤ x) (h_step_51427 : x + 2 ≤ X) : (x + 2) ^ 12 + 1 ≤
    X ^ 13 := by
  have h1 : (x + 2) ^ 12 ≤ X ^ 12 := pow_le_pow_left₀ (by linarith) h_step_51427 12
  have h2 : 2 * X ^ 12 ≤ X * X ^ 12 := by gcongr; linarith
  have h3 : 1 ≤ X ^ 12 := one_le_pow₀ (by linarith)
  have h4 : X * X ^ 12 = X ^ 13 := by ring
  linarith

private lemma aux_le_lem_9113 (x aux_sym_4684 h hg hp : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ aux_sym_4684) (hh : 0 ≤ h)
    (hg' : hg ≤ (14 * x ^ 8 + x + 2) ^ 14 *
      ((x + 2) ^ 12 * ((x * aux_sym_4684 + 2) ^ 14 * (h + 1) + 1) + (x * aux_sym_4684 + 2) ^ 14 * (h + 1) + 1))
    (hp' : hp ≤ 2 * x ^ 4) : hg + 0 + 0 + hp ≤ (x * aux_sym_4684 + 2) ^ 200 * (h + 1) := by
  obtain ⟨h_step_51427, h_step_15949⟩ := aux_le_lem_8460 x aux_sym_4684 hx hd
  generalize x * aux_sym_4684 + 2 = X at h_step_51427 h_step_15949 hg' ⊢
  have h_step_23650 : 1 ≤ h + 1 := by linarith
  have hL : (x + 2) ^ 12 * (X ^ 14 * (h + 1) + 1) + X ^ 14 * (h + 1) + 1 ≤
      X ^ 13 * (X ^ 15 * (h + 1)) := by
    have e : (x + 2) ^ 12 * (X ^ 14 * (h + 1) + 1) + X ^ 14 * (h + 1) + 1
        = ((x + 2) ^ 12 + 1) * (X ^ 14 * (h + 1) + 1) := by ring
    rw [e]
    exact mul_le_mul (aux_le_lem_5485 x X hx h_step_51427) (aux_le_lem_1465 X h (by linarith) hh) (by positivity)
      (by positivity)
  have hG : hg ≤ X ^ 168 * (h + 1) := by
    have h1 := mul_le_mul (aux_le_lem_2981 x X hx h_step_51427) hL (by positivity) (by positivity)
    have e : X ^ 140 * (X ^ 13 * (X ^ 15 * (h + 1))) = X ^ 168 * (h + 1) := by ring
    linarith
  have hP : hp ≤ X ^ 5 * (h + 1) := by
    have h1 : x ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h2 : 2 * X ^ 4 ≤ X * X ^ 4 := by gcongr; linarith
    have h3 : X ^ 5 ≤ X ^ 5 * (h + 1) := le_mul_of_one_le_right (by positivity) h_step_23650
    have h4 : X * X ^ 4 = X ^ 5 := by ring
    linarith
  have h1 := aux_le_lem_10 X (by linarith) (a := 168) (b := 5) (by norm_num) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ h + 1)
  linarith

private lemma aux_lem_27505 (x aux_sym_4684 h : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ aux_sym_4684) (hh : 0 ≤ h) :
    (x + 2) ^ 6 * (h + 1) ≤ (x * aux_sym_4684 + 2) ^ 200 * (h + 1) := by
  obtain ⟨h_step_51427, h_step_15949⟩ := aux_le_lem_8460 x aux_sym_4684 hx hd
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  exact (pow_le_pow_left₀ (by linarith) h_step_51427 6).trans (pow_le_pow_right₀ (by linarith) (by norm_num))

private lemma aux_le_lem_1872 (x aux_sym_4684 h t : ℝ) (hx : 2 ≤ x) (hd : 1 ≤ aux_sym_4684) (hh : 0 ≤ h) (aux_sym_9449 : 0 ≤ t)
    (ht : t ≤ (x * aux_sym_4684 + 2) ^ 14 * (h + 1) + 1) :
    (x + 2) ^ 6 * (h + 1 + t) ≤ (x * aux_sym_4684 + 2) ^ 200 * (h + 1) := by
  obtain ⟨h_step_51427, h_step_15949⟩ := aux_le_lem_8460 x aux_sym_4684 hx hd
  generalize x * aux_sym_4684 + 2 = X at h_step_51427 h_step_15949 ht ⊢
  have hΛ := aux_le_lem_1465 X h (by linarith) hh
  have h_step_23650 : h + 1 ≤ X ^ 15 * (h + 1) := le_mul_of_one_le_left (by linarith)
      (one_le_pow₀ (by linarith))
  have h_step_17156 : 2 * (X ^ 15 * (h + 1)) ≤ X * (X ^ 15 * (h + 1)) := by gcongr; linarith
  have e : X * (X ^ 15 * (h + 1)) = X ^ 16 * (h + 1) := by ring
  have hs : h + 1 + t ≤ X ^ 16 * (h + 1) := by linarith
  have h_step_15339 : (x + 2) ^ 6 ≤ X ^ 6 := pow_le_pow_left₀ (by linarith) h_step_51427 6
  have h1 := mul_le_mul h_step_15339 hs (by positivity) (by positivity)
  have e2 : X ^ 6 * (X ^ 16 * (h + 1)) = X ^ 22 * (h + 1) := by ring
  have h2 : X ^ 22 * (h + 1) ≤ X ^ 200 * (h + 1) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (by linarith)
  linarith

theorem aux_lem_18776 : auxDef_11646 := by
  intro h_step_33883 hU h_step_52251 hCF h_step_6393 aux_sym_9857 δ K _ _ i G H aux_sym_8921 h_step_30144 hH
  classical
  obtain ⟨M, Ω, _, _, C, y, g, hgen, aux_sym_2720, hg2, h_step_38034, h_step_31441⟩ := h_step_33883 δ K i G H aux_sym_8921 h_step_30144 hH
  obtain ⟨A, hA, h_step_31414⟩ := h_step_52251 K δ _ M i Ω C y hgen
  have h_step_38709 : C.auxDef_5007 (aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) C.t y A /
      aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) C.t y (.C M.Δ) ^ (2 * δ ^ 5 + 1)) := h_step_31414
  set f : 𝓞 K →+* aux_sym_4014 := i.comp (algebraMap (𝓞 K) K) with hf
  have hfinj : Function.Injective f := i.injective.comp RingOfIntegers.coe_injective
  set h_step_46460 : aux_sym_4014[X] := M.Δ.map f with h_step_33178
  have h_step_29702 : h_step_46460 ≠ 0 := (Polynomial.map_ne_zero_iff hfinj).mpr M.ne_zero
  set S : Finset aux_sym_4014 := h_step_46460.roots.toFinset with hS
  have h_step_34360 : ∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S := by
    intro v b e h_step_18509 he
    have h0 := (hU K δ _ M i Ω C y v b e hgen h_step_18509 he).1
    simp only [aux_sym_42, eval₂_C, coe_eval₂RingHom] at h0
    rw [hS, Multiset.mem_toFinset, mem_roots h_step_29702, IsRoot.def, h_step_33178, eval_map]
    exact h0
  have h_step_43949 : M.Δ.natDegree ≤ 2 * δ ^ 3 := by
    simpa using (M.sized.2.2.1.2 0).1
  have h_step_15706 : S.card ≤ 2 * δ ^ 3 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' h_step_46460).trans
        ((natDegree_map_le (f := f)).trans h_step_43949))
  obtain ⟨h_step_23302, l, hl, hnorm⟩ := h_step_6393 Ω C g _ S hg2 h_step_38034 aux_sym_2720 h_step_38709 h_step_34360
  have h_step_9379 : C.aux_sym_327 ≤ δ := hgen.2.2 ▸ M.degree
  have hδ2 : 2 ≤ δ := h_step_23302.trans h_step_9379
  have hl' : l ≤ 2 * δ ^ 4 := by
    calc l ≤ S.card * C.aux_sym_327 := hl
      _ ≤ 2 * δ ^ 3 * δ := Nat.mul_le_mul h_step_15706 h_step_9379
      _ = 2 * δ ^ 4 := by ring
  have hnm : 2 * δ ^ 5 + 1 ≤ 14 * δ ^ 8 := by
    have h1 : δ ^ 5 ≤ δ ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ (by omega)
    omega
  obtain ⟨G', aux_sym_4336, h_step_41708, aux_sym_5102, aux_sym_2202⟩ :=
    hCF K δ (14 * δ ^ 8) (2 * δ ^ 5 + 1) _ _ M i Ω C y A hgen hA hnm h_step_38709.1
  have ha : 2 * δ * (14 * δ ^ 8) = 28 * δ ^ 9 := by ring
  rw [ha] at aux_sym_4336
  have aux_sym_4153 : 1 ≤ 28 * δ ^ 9 := by have := Nat.one_le_pow 9 δ (by omega); omega
  have h_step_15124 := aux_sym_9857 K i Ω C _ (28 * δ ^ 9) l G' aux_sym_4153 h_step_23302 aux_sym_4336 h_step_38709.2.1 aux_sym_5102 hnorm
  have hx2 : (2 : ℝ) ≤ δ := by exact_mod_cast hδ2
  have aux_sym_1538 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have h_step_8519 : 0 ≤ H := (aux_sym_6339 _).trans (hH 0)
  refine ⟨C.aux_sym_327, h_step_9379, G', 0, -1, _, h_step_15124, ?_, ?_⟩
  · rw [aux_sym_2091, eq_zero_of_number_field_lem_22]
    have hp := mvpoly_le_of_number_field_lem (K := K) l (28 * δ ^ 9 - 1)
    have h_step_1859 : (l : ℝ) ≤ 2 * (δ : ℝ) ^ 4 := by exact_mod_cast hl'
    push_cast at h_step_41708
    exact aux_le_lem_9113 δ (finrank ℚ K) H _ _ hx2 aux_sym_1538 h_step_8519 h_step_41708 (hp.trans h_step_1859)
  · intro P hP j
    rcases h_step_31441 P hP j with h1 | ⟨t₀, y₀, hg₀, h2⟩
    · exact Or.inl (h1.trans (aux_lem_27505 _ _ _ hx2 aux_sym_1538 h_step_8519))
    · rcases aux_sym_2202 t₀ y₀ hg₀ with h3 | ⟨s₀, hs₀⟩
      · exact Or.inl (h2.trans (aux_le_lem_1872 _ _ _ _ hx2 aux_sym_1538 h_step_8519 (aux_sym_6339 t₀) h3))
      · exact Or.inr ⟨s₀, t₀, hs₀, h2⟩

end aux_sym_4781.AuxNs4211

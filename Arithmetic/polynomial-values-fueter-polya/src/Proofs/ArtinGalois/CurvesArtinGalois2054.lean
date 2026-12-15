module
public import Proofs.ArtinGalois.CurvesDefsSubmoduleCoeffWitt

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem artin_galois_prop_lem_2054 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : CoreArithmeticNs42 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : CoreArithmeticNs42 F t y g' H' f := by
  obtain ⟨A, B, hB, ⟨hA₁, hA₂⟩, h_step_hyp_16512, h_step_hyp_34548, hBc, he⟩ := h
  exact ⟨A, B, hB, ⟨hA₁.trans hg, fun i => (hA₂ i).trans hg⟩, h_step_hyp_16512.trans hg,
    fun i j => (h_step_hyp_34548 i j).trans hH, fun j => (hBc j).trans hH, he⟩

private theorem artin_galois_eq_zero_lem_174 : ht (0 : F) = 0 := by
  unfold ht
  simp

private theorem coeff_eq_zero_lem_8 : ht (1 : F) = 0 := by
  unfold ht
  simp

private theorem coeff_le_lem_168 {H : ℝ} (hH : 0 ≤ H) (j : ℕ) : ht ((1 : F[X]).coeff j) ≤ H := by
  rw [coeff_one]
  split_ifs <;> simp [artin_galois_eq_zero_lem_174, coeff_eq_zero_lem_8, hH]

private theorem combinatorics_graph_eventually_lem_28 (t y : K) (g : ℕ) {H : ℝ} (hH : 0 ≤ H) : CoreArithmeticNs42 F t y g H 0 :=
  ⟨0, 1, one_ne_zero, ⟨by simp, fun i => by simp⟩, by simp,
    fun i j => by simp [artin_galois_eq_zero_lem_174, hH], coeff_le_lem_168 hH, by simp⟩

private theorem artin_galois_eventually_of_mvpoly_poly_lem_8 (t y : K) (r : F[X]) {g : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hr : r.natDegree ≤ g) (hrc : ∀ j, ht (r.coeff j) ≤ H) : CoreArithmeticNs42 F t y g H (aeval t r) := by
  refine ⟨C r, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_,
    coeff_le_lem_168 hH, by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp [hr]
  · rw [coeff_C]
    split_ifs
    · exact hrc j
    · simp [artin_galois_eq_zero_lem_174, hH]

private theorem artin_galois_prop_of_coeff_nat_deg_lem (t y : K) (Δ : F[X]) (hΔ : Δ ≠ 0) (i j : ℕ) {g : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (hi : i ≤ g) (hj : j ≤ g) (h_nat_deg_le_hyp_90 : Δ.natDegree ≤ g)
    (h_eq_hyp_666 : ∀ k, ht (Δ.coeff k) ≤ H) : CoreArithmeticNs42 F t y g H (t ^ i * y ^ j / aeval t Δ) := by
  by_cases h0 : aeval t Δ = 0
  · rw [h0, div_zero]
    exact ⟨0, Δ, hΔ, ⟨by simp, fun k => by simp⟩, h_nat_deg_le_hyp_90, fun k l => by simp [artin_galois_eq_zero_lem_174, hH], h_eq_hyp_666,
      by simp⟩
  · refine ⟨monomial j (monomial i 1), Δ, hΔ, ⟨(natDegree_monomial_le _).trans hj, fun k => ?_⟩,
      h_nat_deg_le_hyp_90, fun k l => ?_, h_eq_hyp_666, ?_⟩
    · rw [coeff_monomial]
      split_ifs
      · exact (natDegree_monomial_le _).trans hi
      · simp
    · rw [coeff_monomial]
      split_ifs
      · rw [coeff_monomial]
        split_ifs <;> simp [artin_galois_eq_zero_lem_174, coeff_eq_zero_lem_8, hH]
      · simp [artin_galois_eq_zero_lem_174, hH]
    · rw [eval₂_monomial]
      field_simp
      simp [mul_comm]

private theorem artin_galois_le_lem_748 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b + 1 ≤ G b :=
  ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem artin_galois_le_lem_490 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (c : ℕ) : G c * (1 + c) ≤ G (G c) := by
  have h1 := artin_galois_le_lem_748 hG c
  have h2 := hG.2 (G c)
  have h3 : (G c + 2) ^ 2 ≤ (G c + 2) ^ (G c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g : ℕ) {s s' : ℕ} (h : s ≤ s') :
    G^[s] g ≤ G^[s'] g :=
  Function.monotone_iterate_of_id_le (fun b => (Nat.le_succ b).trans (artin_galois_le_lem_748 hG b)) h g

private theorem artin_galois_le_lem_616 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    1 ≤ G^[s] g := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  exact (Nat.le_add_left 1 _).trans (artin_galois_le_lem_748 hG _)

variable {G : ℕ → ℕ} {P : F[X][X]} {t y : K} {D : Derivation F K K} {g : ℕ} {H : ℝ}

private theorem artin_galois_prop_lem_150 (hG : CoreArithmeticNs3170 G) (hH : 0 ≤ H) {s s' : ℕ} (h : s ≤ s') {f : K}
    (hf : CoreArithmeticNs42 F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    CoreArithmeticNs42 F t y (G^[s'] g) (G^[s'] g * (1 + H)) f := by
  have hle := combinatorics_graph_le_lem_1586 hG g h
  exact artin_galois_prop_lem_2054 hf hle (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by linarith))

private theorem coeff_sum_ne_zero_lem_4 (hG : CoreArithmeticNs3170 G) (hL : IsConvexMeasureExistsPred98 G) (hP : IsModel P t y) (hD : D t = 1)
    (IsPolyCoeffNatDegLePred6 : DegreeLe P g) (hH : height_2 P ≤ H) (h_ne_zero_hyp_280 : 0 ≤ H) {s : ℕ} (hs : 1 ≤ s) {a b : K}
    (ha : CoreArithmeticNs42 F t y (G^[s] g) (G^[s] g * (1 + H)) a)
    (hb : CoreArithmeticNs42 F t y (G^[s] g) (G^[s] g * (1 + H)) b) (f : K)
    (hf : f = a + b ∨ f = a * b ∨ f = D a) :
    CoreArithmeticNs42 F t y (G^[s + 2] g) (G^[s + 2] g * (1 + H)) f := by
  have e2 : G^[s + 2] g = G (G (G^[s] g)) := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  rw [e2]
  have matrix_linear_mem_lem_2216 : g ≤ G^[s] g := combinatorics_graph_le_lem_1586 hG g (Nat.zero_le s)
  have hc1 : (1 : ℝ) ≤ G^[s] g := by exact_mod_cast artin_galois_le_lem_616 hG g hs
  have h_finrank_le_hyp_42 : DegreeLe P (G^[s] g) := ⟨IsPolyCoeffNatDegLePred6.1.trans matrix_linear_mem_lem_2216, fun i => (IsPolyCoeffNatDegLePred6.2 i).trans matrix_linear_mem_lem_2216⟩
  have h_lt_hyp_1960 : height_2 P ≤ G^[s] g * (1 + H) := by nlinarith
  have key := ((hL F K P t y D (G^[s] g) (G^[s] g * (1 + H)) hP hD h_finrank_le_hyp_42 h_lt_hyp_1960).2 a b ha hb).1 f
    (by rcases hf with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h)))
  refine artin_galois_prop_lem_2054 key ((Nat.le_succ _).trans (artin_galois_le_lem_748 hG _)) ?_
  have hm : ((G (G^[s] g) : ℕ) : ℝ) * (1 + (G^[s] g : ℝ)) ≤ (G (G (G^[s] g)) : ℝ) := by
    exact_mod_cast artin_galois_le_lem_490 hG (G^[s] g)
  have h_cont_hyp_150 : (0 : ℝ) ≤ G (G^[s] g) := Nat.cast_nonneg _
  calc (G (G^[s] g) : ℝ) * (1 + G^[s] g * (1 + H))
      ≤ (G (G^[s] g) : ℝ) * ((1 + G^[s] g) * (1 + H)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) h_cont_hyp_150
    _ = ((G (G^[s] g) : ℝ) * (1 + G^[s] g)) * (1 + H) := by ring
    _ ≤ (G (G (G^[s] g)) : ℝ) * (1 + H) := mul_le_mul_of_nonneg_right hm (by linarith)

private theorem artin_galois_prop_lem_892 (hG : CoreArithmeticNs3170 G) (hL : IsConvexMeasureExistsPred98 G) (hP : IsModel P t y)
    (hD : D t = 1) (IsPolyCoeffNatDegLePred6 : DegreeLe P g) (hH : height_2 P ≤ H) (h_ne_zero_hyp_280 : 0 ≤ H) {s : ℕ} (hs : 1 ≤ s)
    {x : K} (hx : CoreArithmeticNs42 F t y (G^[s] g) (G^[s] g * (1 + H)) x) (k : ℕ) :
    CoreArithmeticNs42 F t y (G^[s + 2 * k] g) (G^[s + 2 * k] g * (1 + H)) ((k : K) * x) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact combinatorics_graph_eventually_lem_28 t y _ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  | succ k ih =>
    have hx' := artin_galois_prop_lem_150 hG h_ne_zero_hyp_280 (show s ≤ s + 2 * k by omega) hx
    have h := coeff_sum_ne_zero_lem_4 (D := D) hG hL hP hD IsPolyCoeffNatDegLePred6 hH h_ne_zero_hyp_280 (s := s + 2 * k) (by omega) ih hx' _
      (Or.inl rfl)
    rw [show s + 2 * (k + 1) = s + 2 * k + 2 by ring]
    convert h using 1
    push_cast
    ring

private theorem artin_galois_prop_of_deriv_lem_10 (hG : CoreArithmeticNs3170 G) (hL : IsConvexMeasureExistsPred98 G) (hP : IsModel P t y)
    (hD : D t = 1) (IsPolyCoeffNatDegLePred6 : DegreeLe P g) (hH : height_2 P ≤ H) (h_ne_zero_hyp_280 : 0 ≤ H) {r : F[X]}
    (hr : CoreArithmeticNs42 F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t r))
    (hr' : CoreArithmeticNs42 F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t (derivative r))) {e i : ℕ}
    (he : e ≤ g) (hi : i ≤ g) {s : ℕ} (hs : 4 ≤ s) {f : K}
    (hf : CoreArithmeticNs42 F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    CoreArithmeticNs42 F t y (G^[s + (2 * g + 6)] g) (G^[s + (2 * g + 6)] g * (1 + H))
      (derivAbsDef_10 D t r e i f) := by
  have hrs := artin_galois_prop_lem_150 hG h_ne_zero_hyp_280 (show 4 ≤ s + 2 by omega) hr
  have h_step_hyp_5064 := artin_galois_prop_lem_150 hG h_ne_zero_hyp_280 (show 4 ≤ s by omega) hr'
  have h1 := coeff_sum_ne_zero_lem_4 hG hL hP hD IsPolyCoeffNatDegLePred6 hH h_ne_zero_hyp_280 (by omega) hf hf (D f) (Or.inr (Or.inr rfl))
  have h2 := coeff_sum_ne_zero_lem_4 hG hL hP hD IsPolyCoeffNatDegLePred6 hH h_ne_zero_hyp_280 (s := s + 2) (by omega) hrs h1 _
    (Or.inr (Or.inl rfl))
  have h3 := artin_galois_prop_lem_892 hG hL hP hD IsPolyCoeffNatDegLePred6 hH h_ne_zero_hyp_280 (s := s + 2 + 2) (by omega) h2 e
  have h4 := coeff_sum_ne_zero_lem_4 hG hL hP hD IsPolyCoeffNatDegLePred6 hH h_ne_zero_hyp_280 (by omega) h_step_hyp_5064 hf _ (Or.inr (Or.inl rfl))
  have h5 := artin_galois_prop_lem_892 hG hL hP hD IsPolyCoeffNatDegLePred6 hH h_ne_zero_hyp_280 (s := s + 2) (by omega) h4 i
  have h_eq_hyp_9622 := artin_galois_prop_lem_150 hG h_ne_zero_hyp_280 (show s + 2 + 2 + 2 * e ≤ s + 2 * g + 4 by omega) h3
  have h_step_hyp_6076 := artin_galois_prop_lem_150 hG h_ne_zero_hyp_280 (show s + 2 + 2 * i ≤ s + 2 * g + 4 by omega) h5
  have core_arithmetic_eq_lem_23628 := coeff_sum_ne_zero_lem_4 hG hL hP hD IsPolyCoeffNatDegLePred6 hH h_ne_zero_hyp_280 (by omega) h_eq_hyp_9622 h_step_hyp_6076 _ (Or.inl rfl)
  rw [show s + (2 * g + 6) = s + 2 * g + 4 + 2 by ring]
  exact core_arithmetic_eq_lem_23628

private theorem artin_galois_prop_of_deriv_lem_12 (hG : CoreArithmeticNs3170 G) (hL : IsConvexMeasureExistsPred98 G) (hP : IsModel P t y)
    (hD : D t = 1) (IsPolyCoeffNatDegLePred6 : DegreeLe P g) (hH : height_2 P ≤ H) (h_ne_zero_hyp_280 : 0 ≤ H) {r : F[X]}
    (hr : CoreArithmeticNs42 F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t r))
    (hr' : CoreArithmeticNs42 F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t (derivative r))) {i : ℕ}
    (hi : i ≤ g) (n : ℕ) (hn : n ≤ g) {s : ℕ} (hs : 4 ≤ s) {f : K}
    (hf : CoreArithmeticNs42 F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    CoreArithmeticNs42 F t y (G^[s + n * (2 * g + 6)] g) (G^[s + n * (2 * g + 6)] g * (1 + H))
      (IsAbsPropPred44 D t r i n f) := by
  induction n with
  | zero => simpa [IsAbsPropPred44] using hf
  | succ n ih =>
    have h := artin_galois_prop_of_deriv_lem_10 hG hL hP hD IsPolyCoeffNatDegLePred6 hH h_ne_zero_hyp_280 hr hr' (e := n + 1) hn hi
      (show 4 ≤ s + n * (2 * g + 6) by omega) (ih (by omega))
    rw [show s + (n + 1) * (2 * g + 6) = s + n * (2 * g + 6) + (2 * g + 6) by ring]
    exact h

private theorem artin_galois_prop_of_deriv_lem_2 (hG : CoreArithmeticNs3170 G) (hL : IsConvexMeasureExistsPred98 G) (hP : IsModel P t y)
    (hD : D t = 1) (IsPolyCoeffNatDegLePred6 : DegreeLe P g) (hH : height_2 P ≤ H) (h_ne_zero_hyp_280 : 0 ≤ H) {r : F[X]}
    (hr : CoreArithmeticNs42 F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t r))
    (hr' : CoreArithmeticNs42 F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t (derivative r))) {n : ℕ}
    (hn : n ≤ g) (M : ℕ) (hM : M ≤ g) {s : ℕ} (hs : 4 ≤ s) {f : K}
    (hf : CoreArithmeticNs42 F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    CoreArithmeticNs42 F t y (G^[s + M * (n * (2 * g + 6))] g) (G^[s + M * (n * (2 * g + 6))] g * (1 + H))
      (IsAbsPropPred64 D t r n M f) := by
  induction M generalizing s f with
  | zero => simpa [IsAbsPropPred64] using hf
  | succ M ih =>
    have h1 := artin_galois_prop_of_deriv_lem_12 hG hL hP hD IsPolyCoeffNatDegLePred6 hH h_ne_zero_hyp_280 hr hr' (i := M + 1) hM n hn hs hf
    have h2 := ih (by omega) (show 4 ≤ s + n * (2 * g + 6) by omega) h1
    rw [show s + (M + 1) * (n * (2 * g + 6)) = s + n * (2 * g + 6) + M * (n * (2 * g + 6)) by
      ring]
    exact h2

theorem artin_galois_le_lem_2342 : IsDiscrCoeffNatDegNeZeroPred := by
  intro G hG hL F K _ _ _ _ P t y r D g M H hP hD IsPolyCoeffNatDegLePred6 hH h_ne_zero_hyp_280 hΔ h_nat_deg_le_hyp_90 hrd hM h_eq_hyp_666 hrc i j hi hj
  have h_le_hyp_7930 : g ≤ G^[4] g := combinatorics_graph_le_lem_1586 hG g (Nat.zero_le 4)
  have h4 : 2 * g ≤ G^[4] g := by
    have h1 : G^[1] g ≤ G^[4] g := combinatorics_graph_le_lem_1586 hG g (by omega)
    have h2 := hG.2 g
    have h3 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [Function.iterate_one] at h1
    nlinarith
  have hc1 : (1 : ℝ) ≤ G^[4] g := by exact_mod_cast artin_galois_le_lem_616 hG g (by omega)
  have h_le_hyp_196 : H ≤ G^[4] g * (1 + H) := by nlinarith
  have h_eq_hyp_4918 : 0 ≤ G^[4] g * (1 + H) := by nlinarith
  have hbase := artin_galois_prop_of_coeff_nat_deg_lem (F := F) t y P.discr hΔ i j h_eq_hyp_4918 (by omega)
    (by have := IsPolyCoeffNatDegLePred6.1; omega) (h_nat_deg_le_hyp_90.trans h_le_hyp_7930) (fun k => (h_eq_hyp_666 k).trans h_le_hyp_196)
  have norm_le_lem_480 : CoreArithmeticNs42 F t y (G^[2] g) (G^[2] g * (1 + H)) (aeval t r) := by
    have hg2 : g ≤ G^[2] g := combinatorics_graph_le_lem_1586 hG g (Nat.zero_le 2)
    have norm_le_lem_26 : (1 : ℝ) ≤ G^[2] g := by exact_mod_cast artin_galois_le_lem_616 hG g (by omega)
    exact artin_galois_eventually_of_mvpoly_poly_lem_8 t y r (by nlinarith) (hrd.trans hg2) (fun k => (hrc k).trans (by nlinarith))
  have hr := artin_galois_prop_lem_150 hG h_ne_zero_hyp_280 (show 2 ≤ 4 by omega) norm_le_lem_480
  have diff_deriv_eq_lem_12 : D (aeval t r) = aeval t (derivative r) := by
    rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]
  have hr' := coeff_sum_ne_zero_lem_4 hG hL hP hD IsPolyCoeffNatDegLePred6 hH h_ne_zero_hyp_280 (s := 2) (by omega) norm_le_lem_480 norm_le_lem_480 _
    (Or.inr (Or.inr diff_deriv_eq_lem_12.symm))
  have h := artin_galois_prop_of_deriv_lem_2 hG hL hP hD IsPolyCoeffNatDegLePred6 hH h_ne_zero_hyp_280 hr hr' IsPolyCoeffNatDegLePred6.1 M hM (le_refl 4) hbase
  refine artin_galois_prop_lem_150 hG h_ne_zero_hyp_280 ?_ h
  have h_le_hyp_8008 : M * (P.natDegree * (2 * g + 6)) ≤ g * (g * (2 * g + 6)) :=
    Nat.mul_le_mul hM (Nat.mul_le_mul_right _ IsPolyCoeffNatDegLePred6.1)
  have h_le_hyp_4540 : (g + 2) ^ 4 ≤ (g + 2) ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : 4 + g * (g * (2 * g + 6)) ≤ (g + 2) ^ 4 := by
    ring_nf
    nlinarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  omega

end Corollaries.Curves

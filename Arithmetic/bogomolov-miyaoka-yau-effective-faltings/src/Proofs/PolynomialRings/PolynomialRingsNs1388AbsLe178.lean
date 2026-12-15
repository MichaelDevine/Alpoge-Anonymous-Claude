import Proofs.CoreArithmetic.CoreArithmeticNs46CoreArithmeticEq

noncomputable section

open MvPolynomial Arithmetic2.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.PolynomialRingsNs1388
open PolynomialRingsNs50
open HahnSeries (single)

variable {h_step_hyp_17918 : Type} [CommRing h_step_hyp_17918] {g : ℕ}

theorem abs_le_lem_178 (n : ℕ) : 8 * n + 2 ≤ ex n := by
  unfold ex
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have h3 : (n + 2) ^ 3 ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : (n + 2) ^ 3 = (n + 2) * (n + 2) * (n + 2) := by ring
    have h5 : 8 * n + 2 ≤ (n + 2) * (n + 2) * (n + 2) := by nlinarith
    omega

theorem polynomial_rings_le_lem_574 : id ≤ ex := fun n => by
  have := abs_le_lem_178 n
  simp only [id]
  omega

theorem abs_le_of_mono_lem_2 {a b : ℕ} (h : a ≤ b) (n : ℕ) : ex^[a] n ≤ ex^[b] n :=
  Function.monotone_iterate_of_id_le polynomial_rings_le_lem_574 h n

theorem mono_le_lem_24 : Monotone ex := fun a b h => by
  unfold ex
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem polynomial_rings_le_lem_704 (g : ℕ) : small g ≤ ex^[3] g := by
  have hX := abs_le_lem_178 g
  have hm : (4 * g + 2) ^ 4 ≤ ex (ex g) := by
    unfold ex at *
    calc (4 * g + 2) ^ 4 ≤ ((g + 2) ^ (g + 2) + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ ((g + 2) ^ (g + 2) + 2) ^ ((g + 2) ^ (g + 2) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : small g ≤ ex ((4 * g + 2) ^ 4) := by
    unfold small ex
    calc ((4 * g + 2) ^ 4).factorial ≤ ((4 * g + 2) ^ 4) ^ ((4 * g + 2) ^ 4) := Nat.factorial_le_pow _
      _ ≤ ((4 * g + 2) ^ 4 + 2) ^ ((4 * g + 2) ^ 4) := Nat.pow_le_pow_left (by omega) _
      _ ≤ ((4 * g + 2) ^ 4 + 2) ^ ((4 * g + 2) ^ 4 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc small g ≤ ex ((4 * g + 2) ^ 4) := h1
    _ ≤ ex (ex (ex g)) := mono_le_lem_24 hm
    _ = ex^[3] g := rfl

theorem abs_le_lem_2322 {T : Type} [CommRing T] (ν : RingSeminorm T) (h1 : ν 1 ≤ 1) (n : ℕ) :
    ν (n : T) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc ν ((n : T) + 1) ≤ ν n + ν 1 := map_add_le_add ν _ _
      _ ≤ n + 1 := add_le_add ih h1

theorem polynomial_rings_eq_lem_6058 {G : Finset ℕ} (hG : IsCardLePred18 g G) :
    Nat.count (· ∉ G) (2 * g) = g := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (2 * g)).filter (· ∈ G) = G := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hi => (hG.2 i hi).2
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g)) (· ∈ G)
  rw [hsub, Finset.card_range, hG.1] at h
  omega

theorem polynomial_rings_lt_lem_50 {G : Finset ℕ} (hG : IsCardLePred18 g G) (a : Fin g) :
    Nat.nth (· ∉ G) a < 2 * g :=
  Nat.nth_lt_of_lt_count (by rw [polynomial_rings_eq_lem_6058 hG]; exact a.2)

theorem polynomial_rings_prop_lem_1946 (supp_coeff_le_of_mvpoly_poly_lem_80 : IsLogExpLePred10) (witt_subspace_prop_of_mvpoly_poly_lem_138 : PolynomialRingsStruct398) (C : CoreArithmeticNs2430 h_step_hyp_17918 g) (hg : 0 < g)
    (hC : C.CoreArithmeticModelNs) (core_arithmetic_eq_lem_19620 : h_step_hyp_17918) (ht : (small g : h_step_hyp_17918) * core_arithmetic_eq_lem_19620 = 1) {N : ℕ} (co : Fin N → ℕ × ℤ)
    (hbound : ∀ (R' : Type) [CommRing R'] (ρ : h_step_hyp_17918 →+* R') (ν : RingSeminorm R'), ν 1 ≤ 1 → ν (ρ core_arithmetic_eq_lem_19620) ≤ 2 →
      (∀ p, ν (ρ (C.combinatorics_graph_eq_of_finrank_lem co p)) ≤ 2) → ∀ j, AbelianHeightsNs314 ν (ex^[20 * (g + j + 1)] g) ((C.map ρ).f j))
    {T : Type} [CommRing T] (κ : h_step_hyp_17918 →+* T) (b : Fin (2 * g) → T) (ν : RingSeminorm T)
    (Φ : T⸨X⸩ ≃ₐ[T] T⸨X⸩) (h1 : ν 1 ≤ 1) (val_prod_le_lem_4 : ν (κ core_arithmetic_eq_lem_19620) ≤ 2) (hcb : ∀ p, ν (κ (C.combinatorics_graph_eq_of_finrank_lem co p)) ≤ 2)
    (h_ne_zero_hyp_1932 : ∀ h, ν (b h) ≤ 2) (hΦ : IsCoeffEqZeroPred6 1 Φ)
    (h_step_hyp_26326 : Φ ((C.map κ).polynomial_rings_eq_lem_74 b) = single (-(2 * g : ℕ) : ℤ) 1) (S : Finset ℕ) :
    (∀ j ≤ 4 * g + 1, AbelianHeightsNs314 ν (ex^[20 * (5 * g + 2) + 8] g) (Φ ((C.map κ).f j))) ∧
      ν ((C.map κ).mvpolyPolyMatrixDef_90 Φ S) ≤ 2 ^ ex^[20 * (5 * g + 2) + 10] g := by
  classical
  have L := supp_coeff_le_of_mvpoly_poly_lem_80 T ν h1
  have mono : ∀ {s s' : ℕ} {y : T⸨X⸩}, AbelianHeightsNs314 ν s y → s ≤ s' → AbelianHeightsNs314 ν s' y := fun hy hss => (L.2.1 _ _ hy).1 _ hss
  set k₀ := 20 * (5 * g + 2) with hk₀
  set s₀ := ex^[k₀] g with hs₀
  have h_le_hyp_698 : g ≤ s₀ := by
    have := abs_le_of_mono_lem_2 (show 0 ≤ k₀ by omega) g
    simpa using this
  have h_le_hyp_12078 : small g ≤ s₀ := (polynomial_rings_le_lem_704 g).trans (abs_le_of_mono_lem_2 (by omega) g)
  have hf : ∀ j ≤ 4 * g + 1, AbelianHeightsNs314 ν s₀ ((C.map κ).f j) := fun j hj =>
    mono (hbound T κ ν h1 val_prod_le_lem_4 hcb j) (abs_le_of_mono_lem_2 (by omega) g)
  have two_le : ∀ {s : ℕ}, 1 ≤ s → (2 : ℝ) ≤ 2 ^ s := fun hs => by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ _ := pow_le_pow_right₀ (by norm_num) hs
  have h_le_hyp_5674 : 1 ≤ s₀ := by omega
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ h : Fin (2 * g), AbelianHeightsNs314 ν (2 * s₀) (b h • (C.map κ).f h) := fun h =>
    (L.2.1 _ _ (hf h (by omega))).2.2.2.1 _ ((h_ne_zero_hyp_1932 h).trans (two_le h_le_hyp_5674))
  have hsum : AbelianHeightsNs314 ν (2 * (2 * s₀)) (∑ h, b h • (C.map κ).f h) := by
    refine L.2.2.1 (Fin (2 * g)) Finset.univ _ (2 * s₀) ?_ fun h _ => polynomial_rings_eq_of_mvpoly_poly_lem_560 h
    rw [Finset.card_univ, Fintype.card_fin]
    calc 2 * g ≤ 2 * s₀ := by omega
      _ ≤ 2 ^ (2 * s₀) := (Nat.lt_two_pow_self).le
  have matrix_eq_lem_224 : AbelianHeightsNs314 ν (2 * (2 * (2 * s₀))) ((C.map κ).polynomial_rings_eq_lem_74 b) := by
    have e : (C.map κ).polynomial_rings_eq_lem_74 b = ∑ i : Fin 2, ![(C.map κ).f (2 * g), ∑ h, b h • (C.map κ).f h] i := by
      simp [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, Fin.sum_univ_two]
    rw [e]
    refine L.2.2.1 (Fin 2) Finset.univ _ (2 * (2 * s₀)) ?_ fun i _ => ?_
    · rw [Finset.card_univ, Fintype.card_fin]
      calc 2 ≤ 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * (2 * s₀)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · fin_cases i
      · exact mono (hf _ (by omega)) (by omega)
      · exact hsum
  set s₁ := ex s₀ with hs₁
  have h_eq_hyp_5710 := abs_le_lem_178 s₀
  have h_step_hyp_32192 : AbelianHeightsNs314 ν s₁ ((C.map κ).polynomial_rings_eq_lem_74 b) := mono matrix_eq_lem_224 (by omega)
  have hf₁ : ∀ j ≤ 4 * g + 1, AbelianHeightsNs314 ν s₁ ((C.map κ).f j) := fun j hj => mono (hf j hj) (by omega)
  have hdvd : 2 * g ∣ small g := Nat.dvd_factorial (by omega)
    ((show 2 * g ≤ 4 * g + 2 by omega).trans (Nat.le_self_pow (by norm_num) _))
  set t : T := ((small g / (2 * g) : ℕ) : T) * κ core_arithmetic_eq_lem_19620 with h_step_hyp_29808
  have hat : ((2 * g : ℕ) : T) * t = 1 := by
    rw [h_step_hyp_29808, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    have := congrArg κ ht
    simpa using this
  have h_le_hyp_1062 : ν t ≤ 2 ^ s₁ := by
    have e1 : ν t ≤ ((small g / (2 * g) : ℕ) : ℝ) * 2 :=
      (map_mul_le_mul ν _ _).trans (mul_le_mul (abs_le_lem_2322 ν h1 _) val_prod_le_lem_4 (by positivity) (by positivity))
    have e2 : ((small g / (2 * g) : ℕ) : ℝ) * 2 ≤ ((2 * s₀ : ℕ) : ℝ) := by
      have : small g / (2 * g) ≤ s₀ := (Nat.div_le_self _ _).trans h_le_hyp_12078
      have : ((small g / (2 * g) : ℕ) : ℝ) ≤ s₀ := by exact_mod_cast this
      push_cast
      linarith
    have matrix_linear_eq_lem_9940 : ((2 * s₀ : ℕ) : ℝ) ≤ 2 ^ s₁ := by
      have : 2 * s₀ < 2 ^ s₁ := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
      exact_mod_cast this.le
    exact e1.trans (e2.trans matrix_linear_eq_lem_9940)
  have h_coeff_eq_hyp_20 : ∀ j ≤ 4 * g + 1, AbelianHeightsNs314 ν (ex^[k₀ + 8] g) (Φ ((C.map κ).f j)) := fun j hj => by
    have h := witt_subspace_prop_of_mvpoly_poly_lem_138 T ν (2 * g) s₁ t ((C.map κ).polynomial_rings_eq_lem_74 b) ((C.map κ).f j) Φ (by omega) (by omega) hat h1 h_le_hyp_1062 hΦ
      h_step_hyp_26326 h_step_hyp_32192 (hf₁ j hj)
    refine mono h ?_
    have e : ex^[6] s₁ = ex^[k₀ + 7] g := by
      rw [show k₀ + 7 = 6 + (k₀ + 1) by omega, Function.iterate_add_apply, Function.iterate_succ_apply' ex k₀ g]
    rw [e]
    exact abs_le_of_mono_lem_2 (by omega) g
  refine ⟨h_coeff_eq_hyp_20, ?_⟩
  set s₂ := ex^[k₀ + 8] g with hs₂
  have hcell : IsCardLePred18 g C.card_le_of_prime_lem_16 := ⟨hC.card, hC.range⟩
  have h_step_hyp_1538 : ∀ a c : Fin g, ν ((Matrix.of fun a b : Fin g => (Φ ((C.map κ).f (Nat.nth (· ∉ (C.map κ).card_le_of_prime_lem_16) a))).coeff
      (-(Nat.nth (· ∉ S) b : ℤ))) a c) ≤ 2 ^ ex s₂ := fun a c => by
    have hlt : Nat.nth (· ∉ C.card_le_of_prime_lem_16) a < 2 * g := polynomial_rings_lt_lem_50 hcell a
    simp only [Matrix.of_apply]
    exact (L.2.1 _ _ (h_coeff_eq_hyp_20 _ (by change Nat.nth (· ∉ C.card_le_of_prime_lem_16) a ≤ 4 * g + 1; omega))).2.2.2.2.2 _ (by omega)
  have hg₂ : Fintype.card (Fin g) ≤ ex s₂ := by
    rw [Fintype.card_fin]
    have := abs_le_lem_178 s₂
    have := abs_le_of_mono_lem_2 (show 0 ≤ k₀ + 8 by omega) g
    simp only [Function.iterate_zero, id] at this
    omega
  have diff_det_eq_of_matrix_lem_6 := (L.2.2.2.2 (Fin g) _ (ex s₂) hg₂ h_step_hyp_1538).1
  have e : ex (ex s₂) = ex^[k₀ + 10] g := by
    rw [show k₀ + 10 = k₀ + 8 + 1 + 1 by omega, Function.iterate_succ_apply' ex (k₀ + 8 + 1) g,
      Function.iterate_succ_apply' ex (k₀ + 8) g]
  rw [← e]
  exact diff_det_eq_of_matrix_lem_6

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.PolynomialRingsNs1388

module
public import Proofs.PolynomialRings.PolynomialRingsNs70CutOutIn

public section

namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs70
open AbcStatement NumberField Height MvPolynomial Module

variable {G : ℕ → ℕ}

private theorem artin_galois_le_lem_2676 (hG : CoreArithmeticNs3170 G) (b : ℕ) : 2 * b + 2 ≤ G b := by
  have h : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem core_arithmetic_le_lem_262 (hG : CoreArithmeticNs3170 G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (show b ≤ G b by have := artin_galois_le_lem_2676 hG b; omega).trans (ih _)

private theorem combinatorics_graph_le_lem_1586 (hG : CoreArithmeticNs3170 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans (core_arithmetic_le_lem_262 hG m b'))

private theorem abelian_heights_le_lem_1150 {G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') {n b : ℕ} (hn : n ≤ 2 * b + 2) :
    G^[n] b ≤ G' b := by
  have h_step_hyp_53004 : G^[1] b ≤ G^[99] b := combinatorics_graph_le_lem_1586 matrix_eq_zero_lem_168.1 (by norm_num) le_rfl
  have h1 : 2 * b + 2 ≤ G^[1] b := artin_galois_le_lem_2676 matrix_eq_zero_lem_168.1 b
  exact (combinatorics_graph_le_lem_1586 matrix_eq_zero_lem_168.1 (hn.trans (h1.trans h_step_hyp_53004)) le_rfl).trans (matrix_eq_zero_lem_168.2 b)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem polynomial_rings_le_lem_1326 {σ : Type} {S : MatrixLinearStateNs σ} {g g' : ℕ} (h : g ≤ g') (hS : S.PolynomialRingsNs10 g) :
    S.PolynomialRingsNs10 g' :=
  ⟨hS.1.trans h, fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hS.2.1 j), fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hS.2.2 i)⟩

private theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {t : σ → F} {e e' : ℕ} (h : e ≤ e')
    (hE : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := hE
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

private theorem artin_galois_prop_lem_690 {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} {g g' : ℕ} (h : g ≤ g') (hV : IsMvpolyPolyLogHeightExistsPred58 g x v) :
    IsMvpolyPolyLogHeightExistsPred58 g' x v := by
  obtain ⟨a, b, ha, hb, hlt⟩ := hV
  refine ⟨a, b, ha, hb, lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ ?_) hlt⟩
  · exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  · exact Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _

private theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem convex_measure_le_lem_934 {R r h s : ℝ} (hR : 1 ≤ R * r) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (hs : R * h ≤ s) : h ≤ r * s :=
  calc h ≤ R * r * h := le_mul_of_one_le_left hh hR
    _ = r * (R * h) := by ring
    _ ≤ r * s := mul_le_mul_of_nonneg_left hs hr

theorem coreArithmeticDef_2498 : IsCoreArithmeticEqPred1928 := by
  intro G G' matrix_eq_zero_lem_168 next step g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c h_step_hyp_43010 h_le_hyp_8720 hV hdisc hc
  have hG := matrix_eq_zero_lem_168.1
  have h_card_le_hyp_88 : Fintype.card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
  have hgg' : g ≤ g' := by omega
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have hr0 : 0 < r := by
    by_contra h
    nlinarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')]
  have h_step_hyp_38272 : 1 ≤ (G' g' : ℝ) * r := hr.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (core_arithmetic_le_lem_262 hG 1 g').trans (abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (by omega))) hr0.le)
  have tensorLiouvilleDef_128 : ∀ y : F, (G' g' : ℝ) * ht y ≤ ∑ l, ht (x l) → ht y ≤ r * ∑ l, ht (x l) :=
    fun y hy => convex_measure_le_lem_934 h_step_hyp_38272 hr0.le (log_height_le_lem_88 y) hy
  have core_arithmetic_exists_lem_630 : G (G^[2 * g + 1] g') ≤ G' g' := by
    rw [← Function.iterate_succ_apply' G]
    exact abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (by omega)
  have h_eq_hyp_1420 : ((G (G^[2 * g + 1] g') : ℕ) : ℝ) ≤ G' g' := by exact_mod_cast core_arithmetic_exists_lem_630
  have hfin : ∀ k ≤ g, G^[2 * k] g + finrank ℚ F ≤ G^[2 * g + 1] g' := by
    intro k hk
    have h1 : G^[2 * k] g ≤ G^[2 * g] g' := combinatorics_graph_le_lem_1586 hG (by omega) hgg'
    have h2 : g' ≤ G^[2 * g] g' := core_arithmetic_le_lem_262 hG _ _
    have h3 := artin_galois_le_lem_2676 hG (G^[2 * g] g')
    rw [Function.iterate_succ_apply']
    omega
  have hr₁ : 1 ≤ ((G^[2 * g + 1] g' : ℕ) : ℝ) * r :=
    hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast core_arithmetic_le_lem_262 hG _ g') hr0.le)
  have round : ∀ k (S : MatrixLinearStateNs σ) (c : S.γ → F), k ≤ g → S.PolynomialRingsNs10 (G^[2 * k] g) →
      S.ArtinGaloisNs1958 c (x ∘ .inl) → (∀ j, (G' g' : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) →
      (Exceptional (G' g) (x ∘ .inl) ∨ ∃ (S' : MatrixLinearStateNs σ) (c' : S'.γ → F), S'.PolynomialRingsNs10 (G' g) ∧
          S'.ArtinGaloisNs1958 c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card) ∨
        ∃ (S' : MatrixLinearStateNs σ) (c' : S'.γ → F), S'.PolynomialRingsNs10 (G^[2 * (k + 1)] g) ∧ S'.ArtinGaloisNs1958 c' (x ∘ .inl) ∧
          (∀ j, (G' g' : ℝ) * ht (c' j) ≤ ∑ l, ht (x l)) ∧ S'.T = S.T ∧ S'.U.card < S.U.card := by
    intro k S c hk hS h_le_hyp_8720 hc
    have hgk : g ≤ G^[2 * k] g := core_arithmetic_le_lem_262 hG _ _
    have h_le_hyp_10348 : G^[2 * k] g ≤ G (G^[2 * k] g) := core_arithmetic_le_lem_262 hG 1 _
    have h_eq_zero_hyp_76 : G (G^[2 * k] g) ≤ G' g := by
      rw [← Function.iterate_succ_apply' G]
      exact abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (by omega)
    have h_step_hyp_37510 : G (G (G^[2 * k] g)) = G^[2 * (k + 1)] g := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
    have h_step_hyp_49462 : G^[2 * (k + 1)] g ≤ G' g := abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (by omega)
    have hnext := next (G (G^[2 * k] g)) σ F S c (x ∘ .inl) (h_card_le_hyp_88.trans (hgk.trans h_le_hyp_10348))
      (polynomial_rings_le_lem_1326 h_le_hyp_10348 hS) h_le_hyp_8720
    rcases step (G^[2 * k] g) σ ν ρ S (hcard.trans hgk) (fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 hgk (hρ i)) hS F
        (G^[2 * g + 1] g') r (hfin k hk) hr₁ x v c h_step_hyp_43010 h_le_hyp_8720 (artin_galois_prop_lem_690 hgk hV)
        ((mul_le_mul_of_nonneg_right h_eq_hyp_1420 core_arithmetic_exists_lem_828).trans hdisc)
        (fun j => (mul_le_mul_of_nonneg_right h_eq_hyp_1420 (log_height_le_lem_88 _)).trans (hc j)) with
      hx | hx | hx
    · exact Or.inl (Or.inl (abelian_heights_prop_lem_178 h_eq_zero_hyp_76 hx))
    · obtain ⟨S', c', hS', h_step_hyp_21344, hc', hT | ⟨hT, hU⟩⟩ := hnext.1 hx
      · refine Or.inl (Or.inr ⟨S', c', polynomial_rings_le_lem_1326 (h_step_hyp_37510 ▸ h_step_hyp_49462) hS', h_step_hyp_21344, fun j' => ?_, hT⟩)
        obtain ⟨j, hj⟩ := hc' j'
        rw [hj]
        exact tensorLiouvilleDef_128 _ (hc j)
      · refine Or.inr ⟨S', c', h_step_hyp_37510 ▸ hS', h_step_hyp_21344, fun j' => ?_, hT, hU⟩
        obtain ⟨j, hj⟩ := hc' j'
        rw [hj]
        exact hc j
    · obtain ⟨S', c', hS', h_step_hyp_21344, hc', hT⟩ := hnext.2 _ hx
      refine Or.inl (Or.inr ⟨S', c', polynomial_rings_le_lem_1326 (h_step_hyp_37510 ▸ h_step_hyp_49462) hS', h_step_hyp_21344, fun j' => ?_, hT⟩)
      rcases hc' j' with ⟨j, hj⟩ | hj
      · rw [hj]
        exact tensorLiouvilleDef_128 _ (hc j)
      · exact hj
  have key : ∀ m k (S : MatrixLinearStateNs σ) (c : S.γ → F), S.U.card ≤ m → k + m ≤ g →
      S.PolynomialRingsNs10 (G^[2 * k] g) → S.ArtinGaloisNs1958 c (x ∘ .inl) → (∀ j, (G' g' : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) →
      Exceptional (G' g) (x ∘ .inl) ∨ ∃ (S' : MatrixLinearStateNs σ) (c' : S'.γ → F), S'.PolynomialRingsNs10 (G' g) ∧
        S'.ArtinGaloisNs1958 c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card := by
    intro m
    induction m with
    | zero =>
      intro k S c hU hk hS h_le_hyp_8720 hc
      rcases round k S c (by omega) hS h_le_hyp_8720 hc with h | ⟨_, _, _, _, _, _, hU'⟩
      · exact h
      · omega
    | succ m ih =>
      intro k S c hU hk hS h_le_hyp_8720 hc
      rcases round k S c (by omega) hS h_le_hyp_8720 hc with h | ⟨S', c', hS', h_step_hyp_21344, hc', hT, hU'⟩
      · exact h
      · rw [← hT]
        exact ih (k + 1) S' c' (by omega) (by omega) hS' h_step_hyp_21344 hc'
  have hU : S.U.card ≤ g := (Finset.card_le_univ _).trans hS.1
  exact key _ 0 S c le_rfl (by omega) (by simpa using hS) h_le_hyp_8720 hc

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs70

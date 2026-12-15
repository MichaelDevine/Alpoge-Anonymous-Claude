module
public import Proofs.WittSubspace.WittSubspaceNs644HelpersProdLePred22
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs644
open NumberField Height Module Arithmetic2.V.EffectiveForm

variable {G : ℕ → ℕ}

theorem combinatorics_graph_le_lem_1586 (hG : CoreArithmeticNs3170 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (core_arithmetic_eq_lem_4820 G hG).2.2.2.1 i j b b' hij hb

theorem abelian_heights_le_lem_1150 {G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b := by
  have h1 := (core_arithmetic_eq_lem_4820 G matrix_eq_zero_lem_168.1).2.2.2.2.2.2.2.2.1 1 (by norm_num) b
  rw [pow_one] at h1
  have h2 : jump G b ≤ G' b := by simpa using matrix_eq_zero_lem_168.2 b
  exact ((combinatorics_graph_le_lem_1586 matrix_eq_zero_lem_168.1 hi le_rfl).trans h1).trans h2

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {m m' : ℕ} (h : AlgOfSize m y x)
    (hm : m ≤ m') : AlgOfSize m' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hm, hb.2.trans (Nat.pow_le_pow_right two_pos hm)⟩, he⟩

private theorem abelian_heights_le_of_abs_lem (hG : CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b ∧ 2 ^ x ≤ G^[i + 1] b := by
  obtain ⟨h1, h2, h3, h4, -⟩ := (core_arithmetic_eq_lem_4820 G hG).2.2.2.2.1 i b x y hx hy
  exact ⟨h1, h2, h3, h4⟩

private theorem lift (hG : CoreArithmeticNs3170 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (combinatorics_graph_le_lem_1586 hG hij le_rfl)

private theorem small (hG : CoreArithmeticNs3170 G) {b x : ℕ} (hx : x ≤ b ∨ x ≤ 10 ^ 9) : x ≤ G^[3] b := by
  rcases hx with hx | hx
  · exact hx.trans (combinatorics_graph_le_lem_1586 hG (i := 0) (by norm_num) le_rfl)
  · have := (core_arithmetic_eq_lem_4820 G hG).2.2.2.2.2.1 b
    omega

theorem witt_subspace_le_lem_982 (hG : CoreArithmeticNs3170 G) {g r n P : ℕ} (hr : r + 1 ≤ g) (hn : n ≤ g) (hP : P ≤ G^[3] g) :
    (r + 1) * 2 ^ (r + 1) * (r + 2) ^ n * (P + 1) ≤ G^[20] g := by
  have a1 : r + 1 ≤ G^[3] g := small hG (Or.inl hr)
  have one : 1 ≤ G^[3] g := small hG (Or.inr (by norm_num))
  have a2 : r + 2 ≤ G^[4] g := (abelian_heights_le_of_abs_lem hG a1 one).1
  have a3 : 2 ^ (r + 1) ≤ G^[4] g := (abelian_heights_le_of_abs_lem hG a1 one).2.2.2
  have polynomial_rings_le_lem_1128 : n ≤ G^[4] g := lift hG (small hG (Or.inl hn)) (by norm_num)
  have polynomial_rings_le_lem_1056 : P + 1 ≤ G^[4] g := (abelian_heights_le_of_abs_lem hG hP one).1
  have mvpoly_poly_eq_lem_1986 : (r + 2) ^ n ≤ G^[5] g := (abelian_heights_le_of_abs_lem hG a2 polynomial_rings_le_lem_1128).2.2.1
  have polynomial_rings_eq_lem_4406 : (r + 1) * 2 ^ (r + 1) ≤ G^[5] g := (abelian_heights_le_of_abs_lem hG (lift hG a1 (by norm_num)) a3).2.1
  have polynomial_rings_eq_lem_3516 : (r + 1) * 2 ^ (r + 1) * (r + 2) ^ n ≤ G^[6] g := (abelian_heights_le_of_abs_lem hG polynomial_rings_eq_lem_4406 mvpoly_poly_eq_lem_1986).2.1
  have polynomial_rings_exists_lem_690 : (r + 1) * 2 ^ (r + 1) * (r + 2) ^ n * (P + 1) ≤ G^[7] g :=
    (abelian_heights_le_of_abs_lem hG polynomial_rings_eq_lem_3516 (lift hG polynomial_rings_le_lem_1056 (by norm_num))).2.1
  exact lift hG polynomial_rings_exists_lem_690 (by norm_num)

theorem polynomial_rings_le_lem_278 (hG : CoreArithmeticNs3170 G) {g n : ℕ} (hn : n ≤ g) : 4 * (n * g) ≤ G^[5] g := by
  have a : n * g ≤ G^[4] g := (abelian_heights_le_of_abs_lem hG (small hG (Or.inl hn)) (small hG (Or.inl le_rfl))).2.1
  exact (abelian_heights_le_of_abs_lem hG (lift hG (small hG (Or.inr (by norm_num))) (by norm_num)) a).2.1

theorem witt_subspace_le_lem_688 (hG : CoreArithmeticNs3170 G) {g n d : ℕ} (hn : n ≤ g) :
    2 * (d * (n * (g + 1 + g))) ≤ G^[8] (g + d) := by
  have hg : g ≤ G^[3] (g + d) := small hG (Or.inl (by omega))
  have hd : d ≤ G^[3] (g + d) := small hG (Or.inl (by omega))
  have hn' : n ≤ G^[3] (g + d) := small hG (Or.inl (by omega))
  have one : 1 ≤ G^[3] (g + d) := small hG (Or.inr (by norm_num))
  have two : 2 ≤ G^[3] (g + d) := small hG (Or.inr (by norm_num))
  have c1 : g + 1 ≤ G^[4] (g + d) := (abelian_heights_le_of_abs_lem hG hg one).1
  have c2 : g + 1 + g ≤ G^[5] (g + d) := (abelian_heights_le_of_abs_lem hG c1 (lift hG hg (by norm_num))).1
  have matrix_linear_eq_lem_12938 : n * (g + 1 + g) ≤ G^[6] (g + d) := (abelian_heights_le_of_abs_lem hG (lift hG hn' (by norm_num)) c2).2.1
  have combinatoricsGraphDef_634 : d * (n * (g + 1 + g)) ≤ G^[7] (g + d) := (abelian_heights_le_of_abs_lem hG (lift hG hd (by norm_num)) matrix_linear_eq_lem_12938).2.1
  exact (abelian_heights_le_of_abs_lem hG (lift hG two (by norm_num)) combinatoricsGraphDef_634).2.1

theorem log_sum_eq_lem_12 {F γ : Type} [Field F] [Fintype γ] (w : AbsoluteValue F ℝ) (c : γ → F) :
    Real.log (IsProdLePred22 w c) = ∑ j, Real.posLog (w (c j)) := by
  unfold IsProdLePred22
  rw [Real.log_prod fun j _ => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne']
  exact Finset.sum_congr rfl fun j _ => (Real.posLog_eq_log_max_one (apply_nonneg w _)).symm

theorem fin_place_log_height_eq_of_inf_place_lem_2 {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (IsProdLePred22 v.1 c) +
      ∑ᶠ w : FinitePlace F, Real.log (IsProdLePred22 w.1 c) = ∑ j, logHeight₁ (c j) := by
  simp_rw [log_sum_eq_lem_12, Finset.mul_sum]
  have hfin : ∀ j ∈ (Finset.univ : Finset γ),
      (Function.support fun w : FinitePlace F => Real.posLog (w.1 (c j))).Finite := by
    intro j _
    by_cases hc : c j = 0
    · refine Set.finite_empty.subset fun w hw => hw ?_
      simp [hc]
    · refine (FinitePlace.hasFiniteMulSupport hc).subset fun w hw h1 => hw ?_
      have h_eq_hyp_8490 : w (c j) = 1 := h1
      simp [FinitePlace.coe_apply] at h_eq_hyp_8490 ⊢
      simp [h_eq_hyp_8490]
  rw [finsum_sum_comm _ _ hfin, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [NumberField.logHeight₁_eq]
  rfl

end Corollaries.LogCotangent.WittSubspaceNs644

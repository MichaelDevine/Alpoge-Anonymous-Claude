module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs388CombinatoricsGraph580
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs388AbsProdEq
public import Proofs.CoreArithmetic.CorollariesPrimeNormSum

@[expose] public section

namespace Corollaries.CombinatoricsGraphNs388

open Real UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem norm_le_of_zmod_lem_2 (φ : ZMod p → ℂ) (s t : ZMod p) : ‖sumPrimeZmodDef φ s t‖ ≤ IsNormSumLePred18 φ ^ 2 := by
  unfold sumPrimeZmodDef
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ x, ‖φ (x + s) * (starRingEnd ℂ) (φ x) * primeZmodZmodDef_2 (-(2 * x + s) * t)‖ =
      ‖φ (x + s)‖ * ‖φ x‖ := by
    intro x
    rw [norm_mul, norm_mul, Complex.norm_conj, matrix_norm_eq_of_zmod_lem, mul_one]
  simp only [h1]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
  have hs : ∑ x : ZMod p, ‖φ (x + s)‖ ^ 2 = ∑ x, ‖φ x‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight s) _ _ fun x => rfl
  rw [hs, IsNormSumLePred18, sq]

theorem norm_prop_of_matrix_zmod_lem_2 (hW : IsMatrixPrimeNormLePred) (hU : IsPrimeNormAbsExistsPred)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : IsMatrixZmodMatrixExistsPred2 ρ) (hp : abelianHeightsDef_344 ≤ p)
    {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) (hy : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)) (g : SL(2, ZMod p))
    (c c' : ZMod 48) :
    ‖derivDef_2 (ρ g *ᵥ primeSumZmodDef_4 (p := p) c τ) (primeSumZmodDef_4 (p := p) c' τ)‖ ^ 2 ≤
      ((IsCardZmodZmodLePred τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p *
        (IsNormSumLePred18 (primeSumZmodDef_4 (p := p) c τ) ^ 2 * IsNormSumLePred18 (primeSumZmodDef_4 (p := p) c' τ) ^ 2) := by
  classical
  set u := primeSumZmodDef_4 (p := p) c τ with hu
  set u' := primeSumZmodDef_4 (p := p) c' τ with hu'
  have prop_fld_1748 : 5 ≤ p := core_arithmetic_le_lem_6742 hp
  have hA : ∀ φ : ZMod p → ℂ, (∑ x, ‖φ x‖ ^ 2) = IsNormSumLePred18 φ ^ 2 := fun φ =>
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)).symm
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_nat_deg_le_hyp_114 := hW p ρ prop_fld_1748 hρ g u u'
  have heq : derivDef_2 (ρ g *ᵥ u) u' = star u' ⬝ᵥ (ρ g *ᵥ u) := by
    unfold derivDef_2 dotProduct
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm]
  have h_ne_zero_hyp_1368 : 0 ≤ IsNormSumLePred18 u ^ 2 := by positivity
  have h_coeff_hyp_76 : 0 ≤ IsNormSumLePred18 u' ^ 2 := by positivity
  have h_step_hyp_46682 : 0 ≤ IsNormSumLePred18 u ^ 2 * IsNormSumLePred18 u' ^ 2 := mul_nonneg h_ne_zero_hyp_1368 h_coeff_hyp_76
  have hq : (0 : ℝ) < (p : ℝ) ^ 9 := by positivity
  have h_step_hyp_47216 : IsNormSumLePred18 u ^ 2 * IsNormSumLePred18 u' ^ 2 * (1 / (p : ℝ) ^ 9) ≤
      IsNormSumLePred18 u ^ 2 * IsNormSumLePred18 u' ^ 2 * (2 / (p : ℝ) ^ 9) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) hq.le) h_step_hyp_46682
  have h_exp_le_hyp_150 : (0 : ℝ) ≤ 2 / (p : ℝ) ^ 9 := by positivity
  have h_abs_hyp_36 : ∀ v : Fin 2 → ZMod p,
      ‖sumPrimeZmodDef u (v 1) (v 0)‖ * ‖sumPrimeZmodDef u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤
        IsNormSumLePred18 u ^ 2 * IsNormSumLePred18 u' ^ 2 *
          ((if MatrixLinearHelpersNs2 p τ.im v ∧ MatrixLinearHelpersNs2 p τ.im (g.1 *ᵥ v) then 1 else 0) + 2 / (p : ℝ) ^ 9) := by
    intro v
    have hb1 := (hU p c τ hp hτ).2 hy (v 1) (v 0)
    have hb2 := (hU p c' τ hp hτ).2 hy ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)
    rw [hA u] at hb1
    rw [hA u'] at hb2
    have abelianHeightsDef_260 := norm_le_of_zmod_lem_2 u (v 1) (v 0)
    have complexAnalyticDef_38 := norm_le_of_zmod_lem_2 u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)
    have n1 := norm_nonneg (sumPrimeZmodDef u (v 1) (v 0))
    have polynomial_rings_not_lem_24 := norm_nonneg (sumPrimeZmodDef u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0))
    by_cases h : MatrixLinearHelpersNs2 p τ.im v ∧ MatrixLinearHelpersNs2 p τ.im (g.1 *ᵥ v)
    · rw [if_pos h]
      calc _ ≤ IsNormSumLePred18 u ^ 2 * IsNormSumLePred18 u' ^ 2 := mul_le_mul abelianHeightsDef_260 complexAnalyticDef_38 polynomial_rings_not_lem_24 h_ne_zero_hyp_1368
        _ ≤ _ := le_mul_of_one_le_right h_step_hyp_46682 (by linarith)
    · rw [if_neg h, zero_add]
      rcases not_and_or.1 h with h1 | h1
      · have h_le_hyp_7696 : ‖sumPrimeZmodDef u (v 1) (v 0)‖ ≤ IsNormSumLePred18 u ^ 2 / (p : ℝ) ^ 9 := hb1.resolve_right h1
        calc _ ≤ IsNormSumLePred18 u ^ 2 / (p : ℝ) ^ 9 * IsNormSumLePred18 u' ^ 2 := mul_le_mul h_le_hyp_7696 complexAnalyticDef_38 polynomial_rings_not_lem_24 (by positivity)
          _ = IsNormSumLePred18 u ^ 2 * IsNormSumLePred18 u' ^ 2 * (1 / (p : ℝ) ^ 9) := by ring
          _ ≤ _ := h_step_hyp_47216
      · have hb2' : ‖sumPrimeZmodDef u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤ IsNormSumLePred18 u' ^ 2 / (p : ℝ) ^ 9 :=
          hb2.resolve_right h1
        calc _ ≤ IsNormSumLePred18 u ^ 2 * (IsNormSumLePred18 u' ^ 2 / (p : ℝ) ^ 9) := mul_le_mul abelianHeightsDef_260 hb2' polynomial_rings_not_lem_24 h_ne_zero_hyp_1368
          _ = IsNormSumLePred18 u ^ 2 * IsNormSumLePred18 u' ^ 2 * (1 / (p : ℝ) ^ 9) := by ring
          _ ≤ _ := h_step_hyp_47216
  have hsum : ∑ v : Fin 2 → ZMod p,
      ‖sumPrimeZmodDef u (v 1) (v 0)‖ * ‖sumPrimeZmodDef u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤
        IsNormSumLePred18 u ^ 2 * IsNormSumLePred18 u' ^ 2 * ((IsCardZmodZmodLePred τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) := by
    refine (Finset.sum_le_sum fun v _ => h_abs_hyp_36 v).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    congr 2
    · rw [IsCardZmodZmodLePred, Finset.card_filter]
      push_cast
      rfl
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      field_simp
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, heq]
  calc ‖star u' ⬝ᵥ (ρ g *ᵥ u)‖ ^ 2 * p = p * ‖star u' ⬝ᵥ (ρ g *ᵥ u)‖ ^ 2 := by ring
    _ ≤ _ := h_nat_deg_le_hyp_114.trans hsum
    _ = _ := by ring

theorem norm_prop_of_matrix_zmod_lem (hU : IsPrimeNormAbsExistsPred) {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (hρ : IsMatrixZmodMatrixExistsPred2 ρ) (hp : abelianHeightsDef_344 ≤ p) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (g : SL(2, ZMod p)) (hg : g 1 0 ≠ 0) (c c' : ZMod 48) :
    ‖derivDef_2 (ρ g *ᵥ primeSumZmodDef_4 (p := p) c τ) (primeSumZmodDef_4 (p := p) c' τ)‖ ≤
      100 * (1 + √(p / τ.im)) / √p * (IsNormSumLePred18 (primeSumZmodDef_4 (p := p) c τ) * IsNormSumLePred18 (primeSumZmodDef_4 (p := p) c' τ)) := by
  set K : ℝ := 100 * (1 + √(p / τ.im)) with h_step_hyp_26958
  have hK : 0 ≤ K := by positivity
  have h1 := witt_subspace_le_of_coeff_nat_deg_lem (primeSumZmodDef_4 (p := p) c τ) K hK ((hU p c τ hp hτ).1)
  have h2 := witt_subspace_le_of_coeff_nat_deg_lem (primeSumZmodDef_4 (p := p) c' τ) K hK ((hU p c' τ hp hτ).1)
  have h3 := norm_sum_le_of_matrix_prime_lem hρ g hg (primeSumZmodDef_4 (p := p) c τ) (primeSumZmodDef_4 (p := p) c' τ)
  have hp0 : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 ≤ IsNormSumLePred18 (primeSumZmodDef_4 (p := p) c' τ) := Real.sqrt_nonneg _
  have hs1 : 0 ≤ ∑ x, ‖primeSumZmodDef_4 (p := p) c' τ x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h4 : (∑ x, ‖primeSumZmodDef_4 (p := p) c τ x‖) * ∑ x, ‖primeSumZmodDef_4 (p := p) c' τ x‖ ≤
      K * (IsNormSumLePred18 (primeSumZmodDef_4 (p := p) c τ) * IsNormSumLePred18 (primeSumZmodDef_4 (p := p) c' τ)) := by
    calc _ ≤ (√K * IsNormSumLePred18 (primeSumZmodDef_4 (p := p) c τ)) * (√K * IsNormSumLePred18 (primeSumZmodDef_4 (p := p) c' τ)) :=
          mul_le_mul h1 h2 hs1 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (√K * √K) * (IsNormSumLePred18 (primeSumZmodDef_4 (p := p) c τ) * IsNormSumLePred18 (primeSumZmodDef_4 (p := p) c' τ)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hK]
  rw [div_mul_eq_mul_div, le_div_iff₀ hp0]
  linarith


theorem combinatorics_graph_eq_zero_of_zmod_lem_6 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsCoprimeSumExistsPred2 n κ) (c : Fin 3 → ZMod 48) :
    coreArithmeticDef_214 κ c ^ 2 = 0 ∨ coreArithmeticDef_214 κ c ^ 2 = 1 := by
  unfold coreArithmeticDef_214
  rw [hκ.1]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem abs_eq_of_zmod_lem_10 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsCoprimeSumExistsPred2 n κ) (c : Fin 3 → ZMod 48) :
    |(coreArithmeticDef_214 κ c : ℝ)| = (coreArithmeticDef_214 κ c : ℝ) ^ 2 := by
  rcases combinatorics_graph_eq_zero_of_zmod_lem_6 hκ c with h | h
  · have h0 : coreArithmeticDef_214 κ c = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    simp [h0]
  · have h1 : (coreArithmeticDef_214 κ c : ℝ) ^ 2 = 1 := by exact_mod_cast h
    rw [h1]
    have : |(coreArithmeticDef_214 κ c : ℝ)| ^ 2 = 1 := by rw [sq_abs, h1]
    nlinarith [abs_nonneg (coreArithmeticDef_214 κ c : ℝ)]

theorem combinatorics_graph_eq_zero_lem_166 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : IsCoprimeSumExistsPred2 n κ) : coreArithmeticDef_214 κ 0 = 0 := by
  have h := hκ.1 (fun _ => 0)
  have coeff_ne_zero_of_val_lem : ¬ ((6 : ℤ) ∣ ∑ i, (fun _ : Fin 3 => (0 : ℤ)) i ∧
      (fun _ : Fin 3 => (0 : ℤ)) ⬝ᵥ (fun _ => 0) ≡ 2 * n [ZMOD 48]) := by
    rintro ⟨-, h2⟩
    simp only [dotProduct, mul_zero, Finset.sum_const_zero] at h2
    rcases hn with rfl | rfl | rfl | rfl <;> revert h2 <;> decide
  rw [if_neg coeff_ne_zero_of_val_lem] at h
  have h0 : κ (fun _ => 0) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
  unfold coreArithmeticDef_214
  simpa using h0

theorem combinatorics_graph_exists_lem_302 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : IsCoprimeSumExistsPred2 n κ) : ∃ c, coreArithmeticDef_214 κ c ≠ 0 := by
  have key : ∀ v : Fin 3 → ℤ, (6 : ℤ) ∣ ∑ i, v i → v ⬝ᵥ v ≡ 2 * n [ZMOD 48] →
      ∃ c, coreArithmeticDef_214 κ c ≠ 0 := by
    intro v h1 h2
    refine ⟨fun i => (v i : ZMod 48), ?_⟩
    rw [zmod_eq_lem_584 hκ]
    intro h0
    have h := hκ.1 v
    rw [if_pos ⟨h1, h2⟩, h0] at h
    norm_num at h
  rcases hn with rfl | rfl | rfl | rfl
  · exact key ![1, -1, 0] (by decide) (by decide)
  · exact key ![3, 2, 1] (by decide) (by decide)
  · exact key ![-4, 3, 1] (by decide) (by decide)
  · exact key ![-5, 3, 2] (by decide) (by decide)

theorem abs_prod_le_lem_2 {z : Fin 3 → ℂ} {m x x' : Fin 3 → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, 0 ≤ x' i) (h : ∀ i, ‖z i‖ ≤ m i * (x i * x' i)) :
    ‖∏ i, z i‖ ≤ (∏ i, m i) * ((∏ i, x i) * ∏ i, x' i) := by
  rw [norm_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h i

theorem sum_mem_of_matrix_zmod_lem_14 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (φ ψ : (Fin 3 → ZMod p) → ℂ) :
    derivDef_2 (zmodMatrixZmodDef_8 ρ J φ) ψ = ∑ g ∈ matrixZmodMatrixDef_20 J, derivDef_2 (matrixZmodDef_28 ρ g φ) ψ := by
  unfold derivDef_2 zmodMatrixZmodDef_8
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem combinatorics_graph_prop_of_matrix_norm_lem_4 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsCoprimeSumExistsPred2 n κ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p)) (τ : ℍ) (M : ℝ)
    (hM : ∀ c c' : Fin 3 → ZMod 48, coreArithmeticDef_214 κ c ≠ 0 → coreArithmeticDef_214 κ c' ≠ 0 →
      ‖∏ i, derivDef_2 (ρ g *ᵥ primeSumZmodDef_4 (c i) τ) (primeSumZmodDef_4 (c' i) τ)‖ ≤
        M * ((∏ i, IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c i) τ)) * ∏ i, IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c' i) τ))) :
    ‖derivDef_2 (matrixZmodDef_28 ρ g (matrixDef_484 κ τ)) (matrixDef_484 κ τ)‖ ≤
      M * (∑ c, |(coreArithmeticDef_214 κ c : ℝ)| * ∏ i, IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c i) τ)) ^ 2 := by
  rw [prod_zmod_prop_of_matrix_prime_lem hκ, sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c' _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  by_cases h0 : coreArithmeticDef_214 κ c = 0
  · simp [h0]
  by_cases h_deriv_hyp_28 : coreArithmeticDef_214 κ c' = 0
  · simp [h_deriv_hyp_28]
  calc |(coreArithmeticDef_214 κ c : ℝ)| * |(coreArithmeticDef_214 κ c' : ℝ)| *
        ‖∏ i, derivDef_2 (ρ g *ᵥ primeSumZmodDef_4 (c i) τ) (primeSumZmodDef_4 (c' i) τ)‖ ≤
      |(coreArithmeticDef_214 κ c : ℝ)| * |(coreArithmeticDef_214 κ c' : ℝ)| *
        (M * ((∏ i, IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c i) τ)) * ∏ i, IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c' i) τ))) :=
        mul_le_mul_of_nonneg_left (hM c c' h0 h_deriv_hyp_28) (by positivity)
    _ = _ := by ring

theorem sum_prod_prop_of_matrix_zmod_lem (hG : IsPrimeNormSumNePred) (hp : abelianHeightsDef_344 ≤ p) {n : ℕ}
    {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsCoprimeSumExistsPred2 n κ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) (hy : log p ^ 20 ≤ τ.im) :
    (∑ c, (coreArithmeticDef_214 κ c : ℝ) ^ 2 * (∏ i, IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c i) τ)) ^ 2) -
        (p : ℝ)⁻¹ * (∑ c, |(coreArithmeticDef_214 κ c : ℝ)| * ∏ i, IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c i) τ)) ^ 2 ≤
      IsNormSumLePred18 (matrixDef_484 (p := p) κ τ) ^ 2 := by
  set PolynomialRingsNs2010 : (Fin 3 → ZMod 48) → ℝ := fun c => ∏ i, IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c i) τ)
  set T : (Fin 3 → ZMod 48) → (Fin 3 → ZMod 48) → ℂ := fun c c' =>
    (coreArithmeticDef_214 κ c : ℂ) * (coreArithmeticDef_214 κ c' : ℂ) * ∏ i, derivDef_2 (primeSumZmodDef_4 (p := p) (c i) τ) (primeSumZmodDef_4 (c' i) τ)
  have matrix_linear_eq_lem_5150 : derivDef_2 (matrixDef_484 (p := p) κ τ) (matrixDef_484 (p := p) κ τ) = ∑ c, ∑ c', T c c' := by
    have h := prod_zmod_prop_of_matrix_prime_lem hκ ρ 1 τ
    rw [matrix_zmod_eq_lem_62] at h
    rw [h]
    simp only [map_one, one_mulVec, T]
  have hdiag : ∀ c, T c c = (((coreArithmeticDef_214 κ c : ℝ) ^ 2 * PolynomialRingsNs2010 c ^ 2 : ℝ) : ℂ) := by
    intro c
    simp only [T, PolynomialRingsNs2010, convex_measure_eq_zero_lem_266]
    push_cast
    rw [Finset.prod_pow]
    ring
  have hoff : ∀ c c', c' ≠ c → ‖T c c'‖ ≤ (p : ℝ)⁻¹ * (|(coreArithmeticDef_214 κ c : ℝ)| * PolynomialRingsNs2010 c * (|(coreArithmeticDef_214 κ c' : ℝ)| * PolynomialRingsNs2010 c')) := by
    intro c c' coeff_ne_zero_of_val_lem
    obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ : ∃ i0, c i0 ≠ c' i0 := by
      by_contra h
      push_neg at h
      exact coeff_ne_zero_of_val_lem (funext h).symm
    have hb : ∀ i, ‖derivDef_2 (primeSumZmodDef_4 (p := p) (c i) τ) (primeSumZmodDef_4 (c' i) τ)‖ ≤
        (if i = i0 then (p : ℝ)⁻¹ else 1) *
          (IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c i) τ) * IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c' i) τ)) := by
      intro i
      split_ifs with hi
      · subst hi
        have := (hG p τ hp hτ hy).2 (c i) (c' i) matrix_linear_eq_zero_lem_1390
        unfold derivDef_2 IsNormSumLePred18
        calc _ ≤ _ := this
          _ = _ := by ring
      · rw [one_mul]; exact norm_le_lem_170 _ _
    have mvpoly_poly_tot_deg_le_lem_206 := abs_prod_le_lem_2 (fun i => by split_ifs <;> positivity)
      (fun i => Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _) hb
    rw [Finset.prod_ite_eq' Finset.univ i0 (fun _ => (p : ℝ)⁻¹)] at mvpoly_poly_tot_deg_le_lem_206
    simp only [Finset.mem_univ, if_true] at mvpoly_poly_tot_deg_le_lem_206
    simp only [T, norm_mul, Complex.norm_intCast, PolynomialRingsNs2010]
    calc |(coreArithmeticDef_214 κ c : ℝ)| * |(coreArithmeticDef_214 κ c' : ℝ)| *
          ‖∏ i, derivDef_2 (primeSumZmodDef_4 (p := p) (c i) τ) (primeSumZmodDef_4 (c' i) τ)‖ ≤
        |(coreArithmeticDef_214 κ c : ℝ)| * |(coreArithmeticDef_214 κ c' : ℝ)| * ((p : ℝ)⁻¹ *
          ((∏ i, IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c i) τ)) * ∏ i, IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c' i) τ))) :=
          mul_le_mul_of_nonneg_left mvpoly_poly_tot_deg_le_lem_206 (by positivity)
      _ = _ := by ring
  set R : (Fin 3 → ZMod 48) → (Fin 3 → ZMod 48) → ℂ := fun c c' => if c' = c then 0 else T c c'
  have hsplit : ∑ c, ∑ c', T c c' = ∑ c, T c c + ∑ c, ∑ c', R c c' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : ∀ c', T c c' = (if c' = c then T c c else 0) + R c c' := by
      intro c'
      simp only [R]
      split_ifs with h
      · subst h; ring
      · ring
    rw [Finset.sum_congr rfl fun c' _ => this c', Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hR : ‖∑ c, ∑ c', R c c'‖ ≤ (p : ℝ)⁻¹ * (∑ c, |(coreArithmeticDef_214 κ c : ℝ)| * PolynomialRingsNs2010 c) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c' _ => ?_
    simp only [R]
    split_ifs with h
    · have : 0 ≤ PolynomialRingsNs2010 c := Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
      have : 0 ≤ PolynomialRingsNs2010 c' := Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
      rw [norm_zero]
      positivity
    · exact hoff c c' h
  have core_arithmetic_eq_of_has_deriv_lem_2 : IsNormSumLePred18 (matrixDef_484 (p := p) κ τ) ^ 2 = (derivDef_2 (matrixDef_484 (p := p) κ τ) (matrixDef_484 κ τ)).re := by
    rw [convex_measure_eq_zero_lem_266, Complex.ofReal_re]
  have hd : (∑ c, T c c).re = ∑ c, (coreArithmeticDef_214 κ c : ℝ) ^ 2 * PolynomialRingsNs2010 c ^ 2 := by
    simp only [hdiag]
    rw [← Complex.ofReal_sum, Complex.ofReal_re]
  rw [core_arithmetic_eq_of_has_deriv_lem_2, matrix_linear_eq_lem_5150, hsplit, Complex.add_re, hd]
  have h2 := Complex.abs_re_le_norm (∑ c, ∑ c', R c c')
  have h3 := neg_abs_le (∑ c, ∑ c', R c c').re
  simp only [PolynomialRingsNs2010] at hR ⊢
  linarith

end Corollaries.CombinatoricsGraphNs388

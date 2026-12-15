module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs388NormLeZmod
public import Proofs.CoreArithmetic.CorollariesNormEq190
public import Proofs.CoreArithmetic.CorollariesNormEq190Part2

@[expose] public section

namespace Corollaries

open Real UpperHalfPlane Matrix
open scoped MatrixGroups

open CombinatoricsGraphNs388

variable {p : ℕ} [Fact p.Prime]


private theorem sum_lt_lem_64 (hG : IsPrimeNormSumNePred) (hp : abelianHeightsDef_344 ≤ p) {n : ℕ}
    (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsCoprimeSumExistsPred2 n κ) {τ : ℍ}
    (hτ : τ ∈ ModularGroup.fd) (hy : log p ^ 20 ≤ τ.im) :
    0 < ∑ c, (coreArithmeticDef_214 κ c : ℝ) ^ 2 * (∏ i, IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c i) τ)) ^ 2 := by
  obtain ⟨c0, hc0⟩ := combinatorics_graph_exists_lem_302 hn hκ
  have hs : (coreArithmeticDef_214 κ c0 : ℝ) ^ 2 = 1 := by
    rcases combinatorics_graph_eq_zero_of_zmod_lem_6 hκ c0 with h | h
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hc0
    · exact_mod_cast h
  have hpos : 0 < ∏ i, IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c0 i) τ) :=
    Finset.prod_pos fun i _ => Real.sqrt_pos.2 ((hG p τ hp hτ hy).1 (c0 i))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun c => (coreArithmeticDef_214 κ c : ℝ) ^ 2 * (∏ i, IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c i) τ)) ^ 2)
    (fun c _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ c0))
  rw [hs, one_mul]
  exact pow_pos hpos 2

private theorem abs_sum_prod_prop_lem (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ) :
    (∑ c, |(coreArithmeticDef_214 κ c : ℝ)| * ∏ i, IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c i) τ)) ^ 2 ≤
      48 ^ 3 * ∑ c, (coreArithmeticDef_214 κ c : ℝ) ^ 2 * (∏ i, IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c i) τ)) ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun c : Fin 3 → ZMod 48 =>
      |(coreArithmeticDef_214 κ c : ℝ)| * ∏ i, IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c i) τ))
  have hcard : ((Finset.univ : Finset (Fin 3 → ZMod 48)).card : ℝ) = 48 ^ 3 := by
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, ZMod.card, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  rw [hcard] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_pow, sq_abs]

private theorem norm_abs_le_of_matrix_zmod_lem (h_eq_hyp_934 : IsPrimeNormSumExistsPred) (hp : abelianHeightsDef_344 ≤ p) {n : ℕ}
    (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsCoprimeSumExistsPred2 n κ)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : IsMatrixZmodMatrixExistsPred2 ρ) {τ : ℍ}
    (hτ : τ ∈ ModularGroup.fd) (hy : log p ^ 20 ≤ τ.im) {g : SL(2, ZMod p)} (h_step_hyp_48100 : g 1 0 = 0)
    (matrix_linear_eq_lem_2406 : g 0 0 ^ 2 = -1) :
    ‖derivDef_2 (matrixZmodDef_28 ρ g (matrixDef_484 κ τ)) (matrixDef_484 κ τ)‖ ≤
      (log p)⁻¹ *
        (∑ c, |(coreArithmeticDef_214 κ c : ℝ)| * ∏ i, IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c i) τ)) ^ 2 := by
  have prop_fld_1748 := core_arithmetic_le_lem_6742 hp
  have h2 := zmod_ne_zero_lem_32 prop_fld_1748
  have polynomial_rings_lt_lem_106 : g 0 0 ≠ 1 := fun h => h2 (by rw [h] at matrix_linear_eq_lem_2406; linear_combination matrix_linear_eq_lem_2406)
  have h_ne_hyp_350 : g 0 0 ≠ -1 := fun h => h2 (by rw [h] at matrix_linear_eq_lem_2406; linear_combination matrix_linear_eq_lem_2406)
  have ha0 : g 0 0 ≠ 0 := fun h => by
    rw [h] at matrix_linear_eq_lem_2406
    exact one_ne_zero (by linear_combination matrix_linear_eq_lem_2406 : (1 : ZMod p) = 0)
  have hL : 0 ≤ (log p)⁻¹ := inv_nonneg.2 (Real.log_natCast_nonneg p)
  refine combinatorics_graph_prop_of_matrix_norm_lem_4 hκ ρ g τ _ fun c c' hc _ => ?_
  have h_ne_zero_hyp_144 : c ≠ 0 := fun h => hc (h ▸ combinatorics_graph_eq_zero_lem_166 hn hκ)
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ : ∃ i0, c i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact h_ne_zero_hyp_144 (funext h)
  have hb : ∀ i, ‖derivDef_2 (ρ g *ᵥ primeSumZmodDef_4 (c i) τ) (primeSumZmodDef_4 (c' i) τ)‖ ≤
      (if i = i0 then (log p)⁻¹ else 1) *
        (IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c i) τ) * IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c' i) τ)) := by
    intro i
    refine (norm_sum_le_of_matrix_prime_lem_4 hρ g h_step_hyp_48100 _ _).trans ?_
    split_ifs with hi
    · subst hi
      have := h_eq_hyp_934 p τ (g 0 0) hp hτ hy polynomial_rings_lt_lem_106 h_ne_hyp_350 ⟨2, by simp, Or.inr matrix_linear_eq_lem_2406⟩ (c i) (c' i) matrix_linear_eq_zero_lem_1390
      unfold IsNormSumLePred18
      calc _ ≤ _ := this
        _ = _ := by ring
    · rw [one_mul]
      exact norm_sum_le_of_prime_zmod_lem _ ha0 _ _
  have mvpoly_poly_tot_deg_le_lem_206 := abs_prod_le_lem_2 (fun i => by split_ifs <;> [exact hL; exact zero_le_one])
    (fun i => Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _) hb
  rw [Finset.prod_ite_eq' Finset.univ i0 (fun _ => (log p)⁻¹)] at mvpoly_poly_tot_deg_le_lem_206
  simp only [Finset.mem_univ, if_true] at mvpoly_poly_tot_deg_le_lem_206
  exact mvpoly_poly_tot_deg_le_lem_206

private theorem combinatorics_graph_prop_of_matrix_norm_lem_2 (hU : IsPrimeNormAbsExistsPred) (hp : abelianHeightsDef_344 ≤ p) {n : ℕ}
    {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsCoprimeSumExistsPred2 n κ) {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (hρ : IsMatrixZmodMatrixExistsPred2 ρ) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) {g : SL(2, ZMod p)} (h_step_hyp_48100 : g 1 0 ≠ 0)
    {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ c c' : ZMod 48, ‖derivDef_2 (ρ g *ᵥ primeSumZmodDef_4 c τ) (primeSumZmodDef_4 c' τ)‖ ≤
      s * (IsNormSumLePred18 (primeSumZmodDef_4 (p := p) c τ) * IsNormSumLePred18 (primeSumZmodDef_4 (p := p) c' τ))) :
    ‖derivDef_2 (matrixZmodDef_28 ρ g (matrixDef_484 κ τ)) (matrixDef_484 κ τ)‖ ≤
      100 * (1 + √(p / τ.im)) / √p * s ^ 2 *
        (∑ c, |(coreArithmeticDef_214 κ c : ℝ)| * ∏ i, IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c i) τ)) ^ 2 := by
  set e := 100 * (1 + √(p / τ.im)) / √p
  have he : 0 ≤ e := by positivity
  refine combinatorics_graph_prop_of_matrix_norm_lem_4 hκ ρ g τ _ fun c c' _ _ => ?_
  have hb : ∀ i, ‖derivDef_2 (ρ g *ᵥ primeSumZmodDef_4 (c i) τ) (primeSumZmodDef_4 (c' i) τ)‖ ≤
      (if i = 0 then e else s) *
        (IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c i) τ) * IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c' i) τ)) := by
    intro i
    split_ifs
    · exact norm_prop_of_matrix_zmod_lem hU hρ hp hτ g h_step_hyp_48100 _ _
    · exact hs _ _
  have mvpoly_poly_tot_deg_le_lem_206 := abs_prod_le_lem_2 (fun i => by split_ifs <;> assumption)
    (fun i => Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _) hb
  have hm : ∏ i : Fin 3, (if i = 0 then e else s) = e * s ^ 2 := by
    simp only [Fin.prod_univ_three]
    simp
    ring
  rw [hm] at mvpoly_poly_tot_deg_le_lem_206
  exact mvpoly_poly_tot_deg_le_lem_206

private theorem combinatorics_graph_prop_lem_812 (hG : IsPrimeNormSumNePred) (h_eq_hyp_934 : IsPrimeNormSumExistsPred) :
    IsAbelianHeightsEqPred352 := by
  intro h_step_hyp_29370 hW hU p n _ κ ρ J a b c τ hp0 hn hκ hρ h_le_hyp_5268 hθ hc ha hb haJ h_step_hyp_53618 ha0 polynomial_rings_eq_lem_496 hτ hy hS
  have prop_fld_1748 : 5 ≤ p := core_arithmetic_le_lem_6742 hp0
  have hL : (2 : ℝ) ^ 150 ≤ log p := combinatorics_graph_le_lem_2672 hp0
  have h2p := combinatorics_graph_le_lem_2804 hp0
  have hpf : ∀ _ : Unit, abelianHeightsDef_344 ≤ p := fun _ => hp0
  clear hp0
  have h_lt_hyp_998 : 0 < log p := lt_of_lt_of_le (by positivity) hL
  have h_lt_hyp_780 := sum_lt_lem_64 hG (hpf ()) hn hκ hτ hy
  have h_eq_hyp_4302 := abs_sum_prod_prop_lem (p := p) κ τ
  have h_exp_hyp_94 := sum_prod_prop_of_matrix_zmod_lem hG (hpf ()) hκ ρ hτ hy
  have h_le_hyp_5486 : ∀ g ∈ matrixZmodMatrixDef_20 J, g 1 0 = 0 → g ≠ 1 → g ≠ -1 →
      ‖derivDef_2 (matrixZmodDef_28 ρ g (matrixDef_484 κ τ)) (matrixDef_484 κ τ)‖ ≤
        (log p)⁻¹ * (∑ c, |(coreArithmeticDef_214 κ c : ℝ)| * ∏ i, IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c i) τ)) ^ 2 :=
    fun g h_le_hyp_7400 h_step_hyp_48100 h1 h2 => norm_abs_le_of_matrix_zmod_lem h_eq_hyp_934 (hpf ()) hn hκ hρ hτ hy h_step_hyp_48100
      (combinatorics_graph_eq_of_matrix_zmod_lem_26 prop_fld_1748 hc haJ h_step_hyp_53618 ha0 polynomial_rings_eq_lem_496 h_le_hyp_7400 h_step_hyp_48100 h1 h2)
  have hKr : ∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → ∀ s : ℝ, 0 ≤ s →
      (∀ c c' : ZMod 48, ‖derivDef_2 (ρ g *ᵥ primeSumZmodDef_4 c τ) (primeSumZmodDef_4 c' τ)‖ ≤
        s * (IsNormSumLePred18 (primeSumZmodDef_4 (p := p) c τ) * IsNormSumLePred18 (primeSumZmodDef_4 (p := p) c' τ))) →
      ‖derivDef_2 (matrixZmodDef_28 ρ g (matrixDef_484 κ τ)) (matrixDef_484 κ τ)‖ ≤
        100 * (1 + √(p / τ.im)) / √p * s ^ 2 *
          (∑ c, |(coreArithmeticDef_214 κ c : ℝ)| * ∏ i, IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c i) τ)) ^ 2 :=
    fun g h_step_hyp_48100 s hs0 hs => combinatorics_graph_prop_of_matrix_norm_lem_2 hU (hpf ()) hκ hρ hτ h_step_hyp_48100 hs0 hs
  have h_step_hyp_46810 : ∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → ∀ c c' : ZMod 48,
      ‖derivDef_2 (ρ g *ᵥ primeSumZmodDef_4 c τ) (primeSumZmodDef_4 c' τ)‖ ≤
        100 * (1 + √(p / τ.im)) / √p *
          (IsNormSumLePred18 (primeSumZmodDef_4 (p := p) c τ) * IsNormSumLePred18 (primeSumZmodDef_4 (p := p) c' τ)) :=
    fun g h_step_hyp_48100 c c' => norm_prop_of_matrix_zmod_lem hU hρ (hpf ()) hτ g h_step_hyp_48100 c c'
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := fun hyp : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ) => combinatorics_graph_le_lem_916 (hpf ()) hy hyp
  have h_step_hyp_34514 := fun hyp : (p : ℝ) ^ (9 / 10 : ℝ) < τ.im => combinatorics_graph_le_lem_1204 (hpf ()) hyp
  have he0 : 0 ≤ 100 * (1 + √(p / τ.im)) / √p := by positivity
  generalize (∑ c, |(coreArithmeticDef_214 κ c : ℝ)| * ∏ i, IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c i) τ)) = S1
    at h_eq_hyp_4302 h_exp_hyp_94 h_le_hyp_5486 hKr
  generalize (∑ c, (coreArithmeticDef_214 κ c : ℝ) ^ 2 * (∏ i, IsNormSumLePred18 (primeSumZmodDef_4 (p := p) (c i) τ)) ^ 2) = D
    at h_lt_hyp_780 h_eq_hyp_4302 h_exp_hyp_94
  generalize 100 * (1 + √(p / τ.im)) / √p = e at hKr h_step_hyp_46810 polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_34514 he0
  set θ := matrixDef_484 (p := p) κ τ with h_step_hyp_38700
  set N := matrixZmodMatrixDef_20 J with hN
  set X : SL(2, ZMod p) → ℂ := fun g => derivDef_2 (matrixZmodDef_28 ρ g θ) θ with hX
  have key : ∑ g ∈ N, X g = 0 := by
    rw [hX, ← sum_mem_of_matrix_zmod_lem_14, hS]
    simp [derivDef_2]
  have h_le_hyp_6678 : (1 : SL(2, ZMod p)) ∈ N := by simp [N, matrixZmodMatrixDef_20]
  have h_zmod_mem_hyp : (-1 : SL(2, ZMod p)) ∈ N := by simp [N, matrixZmodMatrixDef_20]
  have coeff_ne_zero_of_val_lem : (1 : SL(2, ZMod p)) ≠ -1 := zmod_ne_lem_32 (by omega)
  have hX1 : X 1 = ((IsNormSumLePred18 θ ^ 2 : ℝ) : ℂ) := by simp only [X, matrix_zmod_eq_lem_62, convex_measure_eq_zero_lem_266]
  have h_step_hyp_876 : X (-1) = ((IsNormSumLePred18 θ ^ 2 : ℝ) : ℂ) := by simp only [X]; rw [hθ, convex_measure_eq_zero_lem_266]
  set R := (N.erase 1).erase (-1) with hR
  have hsum : ∑ g ∈ N, X g = X 1 + X (-1) + ∑ g ∈ R, X g := by
    rw [← Finset.add_sum_erase N X h_le_hyp_6678,
      ← Finset.add_sum_erase (N.erase 1) X (Finset.mem_erase.2 ⟨coeff_ne_zero_of_val_lem.symm, h_zmod_mem_hyp⟩)]
    ring
  have h_step_hyp_9060 : ∀ g ∈ R, g ∈ N ∧ g ≠ 1 ∧ g ≠ -1 := by
    intro g hg
    simp only [R, Finset.mem_erase] at hg
    exact ⟨hg.2.2, hg.2.1, hg.1⟩
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 ≤ IsNormSumLePred18 θ := Real.sqrt_nonneg _
  have h2 : 2 * IsNormSumLePred18 θ ^ 2 ≤ ∑ g ∈ R, ‖X g‖ := by
    have hc : (((2 * IsNormSumLePred18 θ ^ 2 : ℝ)) : ℂ) = -∑ g ∈ R, X g := by
      rw [hsum, hX1, h_step_hyp_876] at key
      push_cast at key ⊢
      linear_combination key
    have h := congrArg norm hc
    rw [norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg zero_le_two (sq_nonneg _))] at h
    rw [h]
    exact norm_sum_le _ _
  rw [← Finset.sum_filter_add_sum_filter_not R (fun g => g 1 0 = 0)] at h2
  have h_le_hyp_15402 : 0 ≤ S1 ^ 2 := sq_nonneg _
  have h_eq_hyp_4546 : 0 ≤ (log p)⁻¹ := inv_nonneg.2 h_lt_hyp_998.le
  have hT : ∑ g ∈ R.filter (fun g => g 1 0 = 0), ‖X g‖ ≤ 2 * ((log p)⁻¹ * S1 ^ 2) := by
    have hcard : (R.filter fun g => g 1 0 = 0).card ≤ 2 := by
      refine le_trans (Finset.card_le_card ?_) (card_eq_zero_of_matrix_zmod_lem_2 prop_fld_1748 hc haJ h_step_hyp_53618 ha0 polynomial_rings_eq_lem_496)
      intro g hg
      simp only [Finset.mem_filter] at hg ⊢
      obtain ⟨h_le_hyp_7400, h1, h2⟩ := h_step_hyp_9060 g hg.1
      exact ⟨h_le_hyp_7400, hg.2, h1, h2⟩
    have hbound : ∀ g ∈ R.filter (fun g => g 1 0 = 0), ‖X g‖ ≤ (log p)⁻¹ * S1 ^ 2 := by
      intro g hg
      simp only [Finset.mem_filter] at hg
      obtain ⟨h_le_hyp_7400, hg1, h_step_hyp_32516⟩ := h_step_hyp_9060 g hg.1
      exact h_le_hyp_5486 g h_le_hyp_7400 hg.2 hg1 h_step_hyp_32516
    calc _ ≤ (R.filter fun g => g 1 0 = 0).card • ((log p)⁻¹ * S1 ^ 2) :=
          Finset.sum_le_card_nsmul _ _ _ hbound
      _ ≤ 2 * ((log p)⁻¹ * S1 ^ 2) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg h_eq_hyp_4546 h_le_hyp_15402)
  have hK : ∑ g ∈ R.filter (fun g => ¬ g 1 0 = 0), ‖X g‖ ≤ 1 / log p * S1 ^ 2 := by
    by_cases hyp : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)
    · have hbound : ∀ g ∈ R.filter (fun g => ¬ g 1 0 = 0), ‖X g‖ ≤
          e * (((IsCardZmodZmodLePred τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p) * S1 ^ 2 := by
        intro g hg
        simp only [Finset.mem_filter] at hg
        have hA : 0 ≤ ((IsCardZmodZmodLePred τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p := by positivity
        have h := hKr g hg.2 _ (Real.sqrt_nonneg (((IsCardZmodZmodLePred τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p))
          fun c c' => by
          have hll :
              0 ≤ IsNormSumLePred18 (primeSumZmodDef_4 (p := p) c τ) * IsNormSumLePred18 (primeSumZmodDef_4 (p := p) c' τ) :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          calc _ ≤ √(((IsCardZmodZmodLePred τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p *
                (IsNormSumLePred18 (primeSumZmodDef_4 (p := p) c τ) *
                  IsNormSumLePred18 (primeSumZmodDef_4 (p := p) c' τ)) ^ 2) :=
                Real.le_sqrt_of_sq_le (by
                  rw [mul_pow (IsNormSumLePred18 _)]
                  exact norm_prop_of_matrix_zmod_lem_2 hW hU hρ (hpf ()) hτ hyp g c c')
            _ = _ := by rw [Real.sqrt_mul hA, Real.sqrt_sq hll]
        rw [Real.sq_sqrt hA] at h
        exact h
      calc _ ≤ ∑ g ∈ R.filter (fun g => ¬ g 1 0 = 0),
            e * (((IsCardZmodZmodLePred τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p) * S1 ^ 2 := Finset.sum_le_sum hbound
        _ ≤ ∑ g ∈ N, e * (((IsCardZmodZmodLePred τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p) * S1 ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun g _ _ => by positivity
          intro g hg
          exact (h_step_hyp_9060 g (Finset.mem_filter.1 hg).1).1
        _ = e * ((∑ g ∈ N, (IsCardZmodZmodLePred τ.im g : ℝ) + N.card * (2 / (p : ℝ) ^ 7)) / p) * S1 ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
            Finset.sum_const, nsmul_eq_mul]
        _ ≤ e * ((10 ^ 11 * p * log p ^ 6 + 2 * p * (2 / (p : ℝ) ^ 7)) / p) * S1 ^ 2 := by
          gcongr
          · exact sum_le_of_matrix_zmod_lem_2 h_step_hyp_29370 (hpf ()) hc haJ h_step_hyp_53618 ha0 polynomial_rings_eq_lem_496 hy hyp
          · exact_mod_cast card_le_of_matrix_zmod_lem_6 prop_fld_1748 hc haJ h_step_hyp_53618 ha0 polynomial_rings_eq_lem_496
        _ ≤ 1 / log p * S1 ^ 2 := mul_le_mul_of_nonneg_right (polynomial_rings_le_of_mvpoly_poly_lem_152 hyp) h_le_hyp_15402
    · push Not at hyp
      have hbound : ∀ g ∈ R.filter (fun g => ¬ g 1 0 = 0), ‖X g‖ ≤ e ^ 3 * S1 ^ 2 := by
        intro g hg
        simp only [Finset.mem_filter] at hg
        have h := hKr g hg.2 e he0 (h_step_hyp_46810 g hg.2)
        calc _ ≤ _ := h
          _ = _ := by ring
      have hcard : ((R.filter fun g => ¬ g 1 0 = 0).card : ℝ) ≤ 2 * p := by
        have := (Finset.card_le_card (s := R.filter fun g => ¬ g 1 0 = 0) (t := N)
          (fun g hg => (h_step_hyp_9060 g (Finset.mem_filter.1 hg).1).1)).trans
          (card_le_of_matrix_zmod_lem_6 prop_fld_1748 hc haJ h_step_hyp_53618 ha0 polynomial_rings_eq_lem_496)
        exact_mod_cast this
      calc _ ≤ (R.filter fun g => ¬ g 1 0 = 0).card • (e ^ 3 * S1 ^ 2) :=
            Finset.sum_le_card_nsmul _ _ _ hbound
        _ ≤ 2 * p * (e ^ 3 * S1 ^ 2) := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (pow_nonneg he0 3) h_le_hyp_15402)
        _ = 2 * p * e ^ 3 * S1 ^ 2 := by ring
        _ ≤ 1 / log p * S1 ^ 2 := mul_le_mul_of_nonneg_right (h_step_hyp_34514 hyp) h_le_hyp_15402
  have hfin : 2 * D ≤ 5 / log p * S1 ^ 2 := by
    have h3 : 2 * (p : ℝ)⁻¹ * S1 ^ 2 ≤ 1 / log p * S1 ^ 2 := by
      rw [← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right h2p h_le_hyp_15402
    have h4 : 2 * ((log p)⁻¹ * S1 ^ 2) = 2 * (1 / log p * S1 ^ 2) := by rw [one_div]
    have h5 : 5 / log p * S1 ^ 2 = 5 * (1 / log p * S1 ^ 2) := by ring
    nlinarith
  have core_arithmetic_eq_lem_23628 : 5 / log p * S1 ^ 2 ≤ 5 / log p * (48 ^ 3 * D) :=
    mul_le_mul_of_nonneg_left h_eq_hyp_4302 (div_nonneg (by norm_num) h_lt_hyp_998.le)
  have h7 : 5 / log p * (48 ^ 3 * D) < 2 * D := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ h_lt_hyp_998]
    have : (5 : ℝ) * 48 ^ 3 < 2 * 2 ^ 150 := by norm_num
    nlinarith
  linarith


theorem combinatorics_graph_eq_lem_4522 : IsAbelianHeightsEqPred352 :=
  combinatorics_graph_prop_lem_812 core_arithmetic_le_lem_4356 core_arithmetic_le_lem_284

end Corollaries

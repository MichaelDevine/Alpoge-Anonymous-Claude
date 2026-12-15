module
public import Proofs.CombinatoricsGraph.CorollariesMatrixSumProd
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart46

@[expose] public section

namespace Corollaries

open Matrix Real UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

open CombinatoricsGraphNs414.PolynomialRingsNs106 CombinatoricsGraphNs414.CombinatoricsGraphNs400 CombinatoricsGraphNs414.CoreArithmeticNs2126
  CombinatoricsGraphNs414.CoreArithmeticNs3810 in
theorem combinatorics_graph_eq_lem_2748 : CombinatoricsGraphNs414 := by
  intro hE hW hU p n _ κ ρ J τ hp hn hκ hρ _ hneg matrix_eq_zero_lem_168 hτ hy witt_subspace_eq_zero_lem_174
  have hL := log_le_lem_654 hp
  have h_le_hyp_6776 := core_arithmetic_le_lem_4910 hp
  have hy1 : 1 ≤ τ.im := by
    have : (1 : ℝ) ≤ Real.log p ^ 20 := one_le_pow₀ (by linarith)
    linarith
  set S := ∑ c : Fin 3 → ZMod 48, ‖matrixSumProdDef_2 κ c‖ * ∏ i, coreArithmeticDef_812 (fun x : ZMod p => primeSumZmodDef_4 (c i) τ x) with hS
  have hpos : ∀ d : ZMod 48, 0 < coreArithmeticDef_812 (fun x : ZMod p => primeSumZmodDef_4 d τ x) := fun d =>
    lt_of_lt_of_le (by positivity) (exp_zmod_le_lem d τ hy1 h_le_hyp_6776)
  have hS0 : 0 < S := by
    obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ZMod 48, matrixSumProdDef_2 κ c ≠ 0 := by
      have key : ∀ v : Fin 3 → ℤ, (6 : ℤ) ∣ ∑ i, v i ∧ v ⬝ᵥ v ≡ 2 * n [ZMOD 48] →
          (fun i => (((v i : ZMod 48)).val : ℤ)) = v → ∃ c : Fin 3 → ZMod 48, matrixSumProdDef_2 κ c ≠ 0 := by
        intro v core_arithmetic_eq_lem_15176 zmodDef_48
        refine ⟨fun i => (v i : ZMod 48), ?_⟩
        have h1 := hκ.1 v
        simp only [core_arithmetic_eq_lem_15176, and_self, ↓reduceIte] at h1
        simp only [matrixSumProdDef_2, zmodDef_48, ne_eq, Int.cast_eq_zero]
        intro h0
        rw [h0] at h1
        norm_num at h1
      rcases hn with rfl | rfl | rfl | rfl
      · exact key ![1, 47, 0] ⟨by simp [Fin.sum_univ_three], by simp [Int.ModEq, dotProduct, Fin.sum_univ_three]⟩ (by funext i; fin_cases i <;> rfl)
      · exact key ![3, 2, 1] ⟨by simp [Fin.sum_univ_three], by simp [Int.ModEq, dotProduct, Fin.sum_univ_three]⟩ (by funext i; fin_cases i <;> rfl)
      · exact key ![3, 4, 47] ⟨by simp [Fin.sum_univ_three], by simp [Int.ModEq, dotProduct, Fin.sum_univ_three]⟩ (by funext i; fin_cases i <;> rfl)
      · exact key ![5, 45, 46] ⟨by simp [Fin.sum_univ_three], by simp [Int.ModEq, dotProduct, Fin.sum_univ_three]⟩ (by funext i; fin_cases i <;> rfl)
    have hle : ‖matrixSumProdDef_2 κ c‖ * ∏ i, coreArithmeticDef_812 (fun x : ZMod p => primeSumZmodDef_4 (c i) τ x) ≤ S := by
      rw [hS]
      exact Finset.single_le_sum (f := fun c : Fin 3 → ZMod 48 =>
        ‖matrixSumProdDef_2 κ c‖ * ∏ i, coreArithmeticDef_812 (fun x : ZMod p => primeSumZmodDef_4 (c i) τ x))
        (fun c _ => mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => (hpos (c i)).le)) (a := c) (by simp only [Finset.mem_univ])
    exact lt_of_lt_of_le (mul_pos (norm_pos_iff.2 hc) (Finset.prod_pos fun i _ => hpos (c i))) hle
  set θ := matrixDef_484 (p := p) κ τ with hθ
  set N := matrixZmodMatrixDef_20 J with hN
  have : Fact (2 < p) := ⟨by omega⟩
  have h_le_hyp_6678 : (1 : SL(2, ZMod p)) ∈ N := by simp [hN, matrixZmodMatrixDef_20]
  have h_zmod_mem_hyp : (-1 : SL(2, ZMod p)) ∈ N := by simp [hN, matrixZmodMatrixDef_20]
  have coeff_ne_zero_of_val_lem : (-1 : SL(2, ZMod p)) ≠ 1 := by
    intro h
    have := congrArg (fun g : SL(2, ZMod p) => g 0 0) h
    simp at this
    exact ZMod.neg_one_ne_one this
  have h_le_hyp_4114 : ∀ φ : (Fin 3 → ZMod p) → ℂ, matrixZmodDef_28 ρ 1 φ = φ := by
    intro φ
    funext x
    simp only [matrixZmodDef_28, map_one, Matrix.one_apply]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hxy
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra h
        push Not at h
        exact hxy (funext h).symm
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
    · simp
  have h_eq_hyp_2950 : ∀ φ : (Fin 3 → ZMod p) → ℂ, star φ ⬝ᵥ φ = ((∑ x, ‖φ x‖ ^ 2 : ℝ) : ℂ) := by
    intro φ
    simp only [dotProduct, Pi.star_apply]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  have h0 : ∑ g ∈ N, star θ ⬝ᵥ matrixZmodDef_28 ρ g θ = 0 := by
    have : star θ ⬝ᵥ zmodMatrixZmodDef_8 ρ J θ = 0 := by rw [witt_subspace_eq_zero_lem_174]; simp
    rw [← this]
    simp only [zmodMatrixZmodDef_8, dotProduct, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  set N' := (N.erase 1).erase (-1) with hN'
  have hsplit : ∑ g ∈ N, star θ ⬝ᵥ matrixZmodDef_28 ρ g θ = star θ ⬝ᵥ matrixZmodDef_28 ρ 1 θ +
      star θ ⬝ᵥ matrixZmodDef_28 ρ (-1) θ + ∑ g ∈ N', star θ ⬝ᵥ matrixZmodDef_28 ρ g θ := by
    rw [← Finset.add_sum_erase N _ h_le_hyp_6678, ← Finset.add_sum_erase (N.erase 1) _ (Finset.mem_erase.2 ⟨coeff_ne_zero_of_val_lem, h_zmod_mem_hyp⟩)]
    ring
  set Θ := ∑ x, ‖θ x‖ ^ 2 with hΘ
  have h_norm_sum_le_hyp_6 : 2 * Θ ≤ ∑ g ∈ N', ‖star θ ⬝ᵥ matrixZmodDef_28 ρ g θ‖ := by
    rw [h_le_hyp_4114, hneg, h_eq_hyp_2950, h0] at hsplit
    have heq : (((2 * Θ : ℝ)) : ℂ) = -∑ g ∈ N', star θ ⬝ᵥ matrixZmodDef_28 ρ g θ := by
      rw [hΘ]
      push_cast at hsplit ⊢
      linear_combination (-1 : ℂ) * hsplit
    have := congrArg norm heq
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => sq_nonneg _))] at this
    rw [this]
    exact norm_sum_le _ _
  have hsub : ∀ (P : SL(2, ZMod p) → Prop) [DecidablePred P], N'.filter P ⊆ N := by
    intro P _ g hg
    simp only [Finset.mem_filter, hN', Finset.mem_erase] at hg
    exact hg.1.2.2
  have h_le_hyp_9248 : ∀ (P : SL(2, ZMod p) → Prop) [DecidablePred P], ((N'.filter P).card : ℝ) ≤ 4 * p := by
    intro P _
    exact_mod_cast (Finset.card_le_card (hsub P)).trans (card_le_of_matrix_zmod_lem_2 matrix_eq_zero_lem_168)
  have h_card_hyp_128 : ((N'.filter fun g : SL(2, ZMod p) => g 1 0 = 0).card : ℝ) ≤ 4 * p := h_le_hyp_9248 _
  have h_le_hyp_10154 : 0 ≤ 48 ^ 3 * (Real.exp (-(π * τ.im * p / (48 * p))) * (40 * p) ^ 2 /
      (Real.exp (-(200 * π * τ.im / p)) / 4)) * S := mul_nonneg (by positivity) hS0.le
  have hA : ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => g 1 0 = 0), ‖star θ ⬝ᵥ matrixZmodDef_28 ρ g θ‖ ≤
      4 * p * (48 ^ 3 * (Real.exp (-(π * τ.im * p / (48 * p))) * (40 * p) ^ 2 /
        (Real.exp (-(200 * π * τ.im / p)) / 4)) * S) := by
    calc _ ≤ ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => g 1 0 = 0), 48 ^ 3 * (Real.exp (-(π * τ.im * p / (48 * p))) *
          (40 * p) ^ 2 / (Real.exp (-(200 * π * τ.im / p)) / 4)) * S := by
          refine Finset.sum_le_sum fun g hg => ?_
          simp only [Finset.mem_filter, hN', Finset.mem_erase] at hg
          exact exp_norm_le_of_matrix_zmod_lem hκ hn hρ matrix_eq_zero_lem_168 τ hy1 h_le_hyp_6776 hg.1.2.2 hg.2 hg.1.2.1 hg.1.1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h_card_hyp_128 h_le_hyp_10154
  have hB : ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), ‖star θ ⬝ᵥ matrixZmodDef_28 ρ g θ‖ ≤
      48 ^ 3 * S * ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), IsNormSumZmodLePred ρ τ g ^ 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    have := norm_prod_eq_of_matrix_lem hκ ρ τ hy1 h_le_hyp_6776 g
    linarith
  set X := 48 ^ 2 * (10 ^ 4 * (1 + √(p / τ.im)) ^ 2 / p) with hX
  have hrX : ∀ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), IsNormSumZmodLePred ρ τ g ≤ √X := by
    intro g hg
    simp only [Finset.mem_filter] at hg
    exact (le_abs_self _).trans (Real.abs_le_sqrt (combinatorics_graph_le_of_matrix_zmod_lem hU hp hρ hτ hg.2))
  have hr0 : ∀ g, 0 ≤ IsNormSumZmodLePred ρ τ g := fun g => Real.sqrt_nonneg _
  have h_step_hyp_36490 : ∀ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0),
      IsNormSumZmodLePred ρ τ g ^ 3 ≤ IsNormSumZmodLePred ρ τ g ^ 2 * √X := by
    intro g hg
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (hrX g hg) (sq_nonneg _)
  have hε : 48 ^ 3 * ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), IsNormSumZmodLePred ρ τ g ^ 3 ≤ 1 / 10 := by
    by_cases h_mem_hyp_3830 : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)
    · obtain ⟨hA1, hAB, val_fld_3474, h_le_hyp_3098, h_step_hyp_47216⟩ := log_le_lem_812 hp hy h_mem_hyp_3830
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h_step_hyp_47216
      calc _ ≤ ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), IsNormSumZmodLePred ρ τ g ^ 2 * √X :=
            Finset.sum_le_sum h_step_hyp_36490
        _ ≤ ∑ g ∈ N, IsNormSumZmodLePred ρ τ g ^ 2 * √X := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun g _ _ => mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
            exact hsub _
        _ = (∑ g ∈ N, IsNormSumZmodLePred ρ τ g ^ 2) * √X := by rw [Finset.sum_mul]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            calc _ ≤ ∑ g ∈ N, 48 ^ 2 * ((2 * (p : ℝ) ^ 2 / (p : ℝ) ^ 9 +
                  ((IsConvexMeasureIffPred2 p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).filter
                    fun v => g.1 *ᵥ v ∈ IsConvexMeasureIffPred2 p ⌊Real.log p * √(p / τ.im)⌋₊
                      ⌊100 * Real.log p * √(p * τ.im)⌋₊).card) / p) :=
                  Finset.sum_le_sum fun g _ => log_le_of_matrix_zmod_lem hW hU hp hρ hτ h_mem_hyp_3830 g
              _ = 48 ^ 2 * ((N.card * (2 * (p : ℝ) ^ 2 / (p : ℝ) ^ 9) +
                  ((∑ g ∈ N, ((IsConvexMeasureIffPred2 p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).filter
                    fun v => g.1 *ᵥ v ∈ IsConvexMeasureIffPred2 p ⌊Real.log p * √(p / τ.im)⌋₊
                      ⌊100 * Real.log p * √(p * τ.im)⌋₊).card : ℕ) : ℝ)) / p) := by
                  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
                  push_cast
                  ring
              _ ≤ _ := by
                  have hc := card_le_of_matrix_zmod_lem_2 matrix_eq_zero_lem_168
                  have prod_prop_lem := log_card_le_of_matrix_zmod_lem hE matrix_eq_zero_lem_168 _ _ hA1 hAB val_fld_3474 h_le_hyp_3098
                  have h_le_hyp_2026 : (N.card : ℝ) ≤ 4 * p := by exact_mod_cast hc
                  gcongr
    · push Not at h_mem_hyp_3830
      have hh := core_arithmetic_le_lem_3016 hp h_mem_hyp_3830
      rw [← hX] at hh
      refine le_trans (mul_le_mul_of_nonneg_left (?_ : _ ≤ 4 * p * X * √X) (by norm_num)) (le_of_eq_of_le (by ring) hh)
      calc _ ≤ ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), X * √X := by
            refine Finset.sum_le_sum fun g hg => (h_step_hyp_36490 g hg).trans ?_
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            simp only [Finset.mem_filter] at hg
            exact combinatorics_graph_le_of_matrix_zmod_lem hU hp hρ hτ hg.2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * p * (X * √X) := mul_le_mul_of_nonneg_right (h_le_hyp_9248 _) (mul_nonneg (by rw [hX]; positivity) (Real.sqrt_nonneg _))
        _ = 4 * p * X * √X := by ring
  have h_step_hyp_10702 := exp_le_lem_114 hp hy1
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := exp_le_of_log_lem_30 hp hy
  have h_step_hyp_7972 := norm_sum_le_of_exp_lem hκ τ hy1 h_le_hyp_6776
  have hsum := Finset.sum_filter_add_sum_filter_not N' (fun g : SL(2, ZMod p) => g 1 0 = 0)
    (fun g => ‖star θ ⬝ᵥ matrixZmodDef_28 ρ g θ‖)
  have e1 : 4 * p * (48 ^ 3 * (Real.exp (-(π * τ.im * p / (48 * p))) * (40 * p) ^ 2 /
      (Real.exp (-(200 * π * τ.im / p)) / 4)) * S) ≤ S / 10 := by
    have := mul_le_mul_of_nonneg_right polynomial_rings_le_of_mvpoly_poly_lem_152 hS0.le
    linarith
  have e2 : 48 ^ 3 * S * ∑ g ∈ N'.filter (fun g : SL(2, ZMod p) => ¬ g 1 0 = 0), IsNormSumZmodLePred ρ τ g ^ 3 ≤ S / 10 := by
    have := mul_le_mul_of_nonneg_right hε hS0.le
    linarith
  have matrix_linear_eq_lem_9940 : (1 - 1 / 10) * S ≤ Θ := by
    refine le_trans ?_ h_step_hyp_7972
    exact mul_le_mul_of_nonneg_right (by linarith) hS0.le
  linarith

end Corollaries

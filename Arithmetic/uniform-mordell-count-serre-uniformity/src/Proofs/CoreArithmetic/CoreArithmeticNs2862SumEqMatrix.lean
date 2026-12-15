module
public import Proofs.AbelianHeights.CoreArithmeticNs2862Zmod362

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2862

open AbcStatement Real Matrix
open scoped Classical

namespace CoreArithmeticNs1072

lemma sum_eq_of_matrix_zmod_lem_4 {p N : ℕ} [NeZero p] (G G' : (Fin 2 → ZMod p) → ℂ → ℂ)
    (c : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (b : Fin N → ℂ) (t s : ℂ) :
    mvpolyPolySumDef_24 G G' (∑ k, b k • c k) t s = ∑ k, b k * mvpolyPolySumDef_24 G G' (c k) t s := by
  unfold mvpolyPolySumDef_24
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  ring

lemma norm_lt_lem_72 (Λ : PeriodPair) : 0 < ‖Λ.ω₁‖ := by
  have h := Λ.indep.ne_zero 0
  simp only [Matrix.cons_val_zero] at h
  exact norm_pos_iff.mpr h

lemma core_arithmetic_prop_of_zmod_lem_54 (h_eq_zero_hyp_4 : CoreArithmeticNs2524) (p : ℕ) [NeZero p] (Λ : PeriodPair) (hp : Odd p)
    (hΛ : ArtinGaloisNs2306 Λ) (i : Fin 2) (a : Fin 2 → ZMod p) :
    (![Λ.ω₁ / 2, Λ.ω₂ / 2] : Fin 2 → ℂ) i + polynomialRingsDef_88 Λ a ∉ Λ.lattice := by
  have h := h_eq_zero_hyp_4 p Λ i 0 a hp hΛ (by simp)
  fin_cases i <;> simpa using h

end CoreArithmeticNs1072

open CoreArithmeticNs1072 in
theorem core_arithmetic_eq_lem_5734 : CoreArithmeticNs1072 := by
  intro formHeight hAn h_eq_zero_hyp_4 h_step_hyp_29370 hCS h_step_hyp_52294 h_step_hyp_12804 h_step_hyp_47552 p _ Λ N T l c hp3 hl hΛ h_eq_hyp_4880 hω matrix_linear_eq_lem_8968 hT h_prime_mem_hyp_6 hN h_le_hyp_10528 hper hc val_fld_2332
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have val_fld_1682 : (1 : ℝ) ≤ l := by linarith [show (1 : ℝ) ≤ 10 ^ 8 by norm_num]
  have h_eq_hyp_1020 : l ≤ l ^ 7 := le_self_pow₀ val_fld_1682 (by norm_num)
  obtain ⟨S, G, hG⟩ := h_step_hyp_47552 p Λ l (l ^ 7) Λ.ω₁ hodd hΛ (by linarith) h_eq_hyp_1020 h_eq_hyp_4880 (Or.inl rfl)
  obtain ⟨S', G', hG'⟩ := h_step_hyp_47552 p Λ l (l ^ 7) Λ.ω₂ hodd hΛ (by linarith) h_eq_hyp_1020 h_eq_hyp_4880 (Or.inr rfl)
  have hC : IsZmodPropPred12 Λ p l (l ^ 7) Λ.ω₁ S G := hG
  have hC' : IsZmodPropPred12 Λ p l (l ^ 7) Λ.ω₂ S' G' := hG'
  have hY : (0 : ℝ) ≤ l ^ 7 := by positivity
  have hw := norm_lt_lem_72 Λ
  set M := polynomialRingsDef_716 p N T l ‖Λ.ω₁‖ with hM
  set ε := Real.exp (-(3 * l ^ 2 * T)) with hε
  set K := (p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * (l ^ 7) ^ 2) with hK
  let u : Fin (abelianHeightsDef_318 l T) × Fin (2 * T) → Fin N → ℂ := fun mvpolyPolyAbsDef_78 k =>
    mvpolyPolySumDef_24 G G' (c k) ((mvpolyPolyAbsDef_78.1 : ℕ) / abelianHeightsDef_318 l T)
      (Real.exp (-l ^ 2) * Complex.exp (2 * π * Complex.I * (mvpolyPolyAbsDef_78.2 : ℕ) / (2 * T : ℕ)))
  have hu : ∀ mvpolyPolyAbsDef_78 k, ‖u mvpolyPolyAbsDef_78 k‖ ≤ p ^ 4 * Real.exp l * K ^ 2 := by
    intro mvpolyPolyAbsDef_78 k
    have hs : ‖(Real.exp (-l ^ 2) : ℂ) *
        Complex.exp (2 * π * Complex.I * (mvpolyPolyAbsDef_78.2 : ℕ) / (2 * T : ℕ))‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_exp]
      have h1 : (2 * π * Complex.I * ((mvpolyPolyAbsDef_78.2 : ℕ) : ℂ) / ((2 * T : ℕ) : ℂ)).re = 0 := by
        rw [Complex.div_re]; simp
      rw [h1, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg l])
    have ht : |(((mvpolyPolyAbsDef_78.1 : ℕ) : ℂ) / ((abelianHeightsDef_318 l T : ℕ) : ℂ)).im| ≤ l ^ 7 := by
      rw [Complex.div_im]; simpa using hY
    exact ((hCS p Λ l (l ^ 7) (Real.exp l) S S' G G' (c k) hY hC hC' (hper k) (hc k)).2.2 _ _
      ht hs).2
  have hε0 : 0 < ε := Real.exp_pos _
  have prop_fld_734 : ε ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : (0 : ℝ) ≤ 3 * l ^ 2 * T := by positivity
    linarith)
  have hM1 : 1 ≤ M := by
    rw [hM, polynomialRingsDef_716]
    have : (0 : ℝ) ≤ p ^ 4 * (N * 2 ^ T * Real.exp l) *
        ((p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * (l ^ 7) ^ 2)) ^ 2 := by positivity
    linarith
  have hsum : ∀ mvpolyPolyAbsDef_78, ((2 ^ T : ℕ) : ℝ) * ∑ k, ‖u mvpolyPolyAbsDef_78 k‖ ≤ M := by
    intro mvpolyPolyAbsDef_78
    have h1 : ∑ k, ‖u mvpolyPolyAbsDef_78 k‖ ≤ N * (p ^ 4 * Real.exp l * K ^ 2) := by
      calc ∑ k, ‖u mvpolyPolyAbsDef_78 k‖ ≤ ∑ _k : Fin N, p ^ 4 * Real.exp l * K ^ 2 :=
            Finset.sum_le_sum fun k _ => hu mvpolyPolyAbsDef_78 k
        _ = N * (p ^ 4 * Real.exp l * K ^ 2) := by simp
    have h2 : ((2 ^ T : ℕ) : ℝ) * (N * (p ^ 4 * Real.exp l * K ^ 2)) =
        p ^ 4 * (N * 2 ^ T * Real.exp l) * K ^ 2 := by push_cast; ring
    have h3 : (0 : ℝ) ≤ ((2 ^ T : ℕ) : ℝ) := by positivity
    rw [hM, polynomialRingsDef_716, ← hK]
    nlinarith [mul_le_mul_of_nonneg_left h1 h3]
  have hcard : (5 * M / ε) ^ (2 * Fintype.card (Fin (abelianHeightsDef_318 l T) × Fin (2 * T))) <
      (((2 ^ T : ℕ) : ℝ) + 1) ^ N := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact h_step_hyp_52294 p N T l ‖Λ.ω₁‖ hp3 hl hw hω matrix_linear_eq_lem_8968 hT h_prime_mem_hyp_6 hN h_le_hyp_10528
  obtain ⟨b, polynomial_rings_eq_lem_496, h_mem_hyp_2858, hbu⟩ := h_step_hyp_29370 N (2 ^ T) _ u M ε hε0 (prop_fld_734.trans hM1) hsum hcard
  refine ⟨b, polynomial_rings_eq_lem_496, ?_⟩
  set c' := ∑ k, (b k : ℂ) • c k with hc'
  have h_step_hyp_6868 : ∀ k, ‖(b k : ℂ)‖ ≤ 2 ^ T := by
    intro k
    have := h_mem_hyp_2858 k
    rw [Complex.norm_intCast]
    exact_mod_cast this
  have h_step_hyp_14604 : ∀ m, c' (m + 1) = c' m := by
    intro m
    simp only [hc', Finset.sum_apply, Pi.smul_apply, hper]
  have h_exp_norm_le_hyp : ∀ m, ‖c' m‖ ≤ N * 2 ^ T * Real.exp l := by
    intro m
    simp only [hc', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ‖∑ k, (b k : ℂ) * c k m‖ ≤ ∑ k, ‖(b k : ℂ) * c k m‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin N, 2 ^ T * Real.exp l := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          exact mul_le_mul (h_step_hyp_6868 k) (hc k m) (norm_nonneg _) (by positivity)
      _ = N * 2 ^ T * Real.exp l := by simp; ring
  have h_eq_hyp_5920 : ∀ i < abelianHeightsDef_318 l T, ∀ j < 2 * T, ‖mvpolyPolySumDef_24 G G' c' ((i : ℕ) / abelianHeightsDef_318 l T)
      (Real.exp (-l ^ 2) * Complex.exp (2 * π * Complex.I * (j : ℕ) / (2 * T : ℕ)))‖ ≤ ε := by
    intro i hi j hj
    have := hbu (⟨i, hi⟩, ⟨j, hj⟩)
    rw [hc', sum_eq_of_matrix_zmod_lem_4]
    exact this
  have h_step_hyp_39224 := h_step_hyp_12804 p Λ N T l S S' G G' c' hp3 hodd hl hΛ hω matrix_linear_eq_lem_8968 hT h_prime_mem_hyp_6 hN hC hC' h_step_hyp_14604 h_exp_norm_le_hyp h_eq_hyp_5920
  have witt_subspace_eq_zero_lem_174 : ∀ a ≤ T, ∀ k < T, matrixZmodDef_36 Λ c' ![1, (a : ℕ)] k = 0 := by
    intro a ha k hk
    rcases val_fld_2332 b h_mem_hyp_2858 a ha k hk with h | h
    · exact h
    · exact absurd (h_step_hyp_39224 a ha k hk) (not_lt.mpr h)
  intro v k hk
  have hx : AnalyticAt ℂ (matrixSumMatrixDef_6 Λ c') ![Λ.ω₁ / 2, Λ.ω₂ / 2] :=
    hAn p Λ c' _ fun i a => core_arithmetic_prop_of_zmod_lem_54 h_eq_zero_hyp_4 p Λ hodd hΛ i a
  exact formHeight (matrixSumMatrixDef_6 Λ c') ![Λ.ω₁ / 2, Λ.ω₂ / 2] k hx
    (fun a ha => witt_subspace_eq_zero_lem_174 a (by omega) k hk) v

end Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2862

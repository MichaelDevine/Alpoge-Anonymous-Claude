module
public import Proofs.Weierstrass.WeierstrassMatrixZmod

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs4897

open aux_sym_4157 Real Matrix
open scoped Classical

namespace AuxNs1957

lemma sum_eq_of_matrix_zmod_lem_5 {p N : ℕ} [NeZero p] (G G' : (Fin 2 → ZMod p) → ℂ → ℂ)
    (c : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (b : Fin N → ℂ) (t s : ℂ) :
    sumDef_71 G G' (∑ k, b k • c k) t s = ∑ k, b k * sumDef_71 G G' (c k) t s := by
  unfold sumDef_71
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  ring

lemma norm_lt_lem_16 (Λ : PeriodPair) : 0 < ‖Λ.ω₁‖ := by
  have h := Λ.indep.ne_zero 0
  simp only [Matrix.cons_val_zero] at h
  exact norm_pos_iff.mpr h

lemma complex_of_zmod_lem_3 (h_step_208 : AuxNs4310) (p : ℕ) [NeZero p] (Λ : PeriodPair) (hp : Odd p)
    (hΛ : AuxStruct253 Λ) (i : Fin 2) (a : Fin 2 → ZMod p) :
    (![Λ.ω₁ / 2, Λ.ω₂ / 2] : Fin 2 → ℂ) i + aux_sym_728 Λ a ∉ Λ.lattice := by
  have h := h_step_208 p Λ i 0 a hp hΛ (by simp)
  fin_cases i <;> simpa using h

end AuxNs1957

open AuxNs1957 in
theorem aux_lem_7409 : AuxNs1957 := by
  intro aux_sym_9179 hAn h_step_208 h_step_25942 hCS h_step_46287 h_step_11312 h_step_42042 p _ Λ N T l c hp3 hl hΛ h_step_28292 hω aux_sym_7039 hT h_step_18917 hN h_step_37502 hper hc aux_sym_3898
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have aux_sym_2961 : (1 : ℝ) ≤ l := by linarith [show (1 : ℝ) ≤ 10 ^ 8 by norm_num]
  have h_step_5984 : l ≤ l ^ 7 := le_self_pow₀ aux_sym_2961 (by norm_num)
  obtain ⟨S, G, hG⟩ := h_step_42042 p Λ l (l ^ 7) Λ.ω₁ hodd hΛ (by linarith) h_step_5984 h_step_28292 (Or.inl rfl)
  obtain ⟨S', G', hG'⟩ := h_step_42042 p Λ l (l ^ 7) Λ.ω₂ hodd hΛ (by linarith) h_step_5984 h_step_28292 (Or.inr rfl)
  have hC : weierstrassZmodComplexDef_4 Λ p l (l ^ 7) Λ.ω₁ S G := hG
  have hC' : weierstrassZmodComplexDef_4 Λ p l (l ^ 7) Λ.ω₂ S' G' := hG'
  have hY : (0 : ℝ) ≤ l ^ 7 := by positivity
  have hw := norm_lt_lem_16 Λ
  set M := auxDef_8000 p N T l ‖Λ.ω₁‖ with hM
  set ε := Real.exp (-(3 * l ^ 2 * T)) with hε
  set K := (p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * (l ^ 7) ^ 2) with hK
  let u : Fin (auxDef_4828 l T) × Fin (2 * T) → Fin N → ℂ := fun aux_sym_9412 k =>
    sumDef_71 G G' (c k) ((aux_sym_9412.1 : ℕ) / auxDef_4828 l T)
      (Real.exp (-l ^ 2) * Complex.exp (2 * π * Complex.I * (aux_sym_9412.2 : ℕ) / (2 * T : ℕ)))
  have hu : ∀ aux_sym_9412 k, ‖u aux_sym_9412 k‖ ≤ p ^ 4 * Real.exp l * K ^ 2 := by
    intro aux_sym_9412 k
    have hs : ‖(Real.exp (-l ^ 2) : ℂ) *
        Complex.exp (2 * π * Complex.I * (aux_sym_9412.2 : ℕ) / (2 * T : ℕ))‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_exp]
      have h1 : (2 * π * Complex.I * ((aux_sym_9412.2 : ℕ) : ℂ) / ((2 * T : ℕ) : ℂ)).re = 0 := by
        rw [Complex.div_re]; simp
      rw [h1, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg l])
    have ht : |(((aux_sym_9412.1 : ℕ) : ℂ) / ((auxDef_4828 l T : ℕ) : ℂ)).im| ≤ l ^ 7 := by
      rw [Complex.div_im]; simpa using hY
    exact ((hCS p Λ l (l ^ 7) (Real.exp l) S S' G G' (c k) hY hC hC' (hper k) (hc k)).2.2 _ _
      ht hs).2
  have hε0 : 0 < ε := Real.exp_pos _
  have aux_sym_3785 : ε ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : (0 : ℝ) ≤ 3 * l ^ 2 * T := by positivity
    linarith)
  have hM1 : 1 ≤ M := by
    rw [hM, auxDef_8000]
    have : (0 : ℝ) ≤ p ^ 4 * (N * 2 ^ T * Real.exp l) *
        ((p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * (l ^ 7) ^ 2)) ^ 2 := by positivity
    linarith
  have hsum : ∀ aux_sym_9412, ((2 ^ T : ℕ) : ℝ) * ∑ k, ‖u aux_sym_9412 k‖ ≤ M := by
    intro aux_sym_9412
    have h1 : ∑ k, ‖u aux_sym_9412 k‖ ≤ N * (p ^ 4 * Real.exp l * K ^ 2) := by
      calc ∑ k, ‖u aux_sym_9412 k‖ ≤ ∑ _k : Fin N, p ^ 4 * Real.exp l * K ^ 2 :=
            Finset.sum_le_sum fun k _ => hu aux_sym_9412 k
        _ = N * (p ^ 4 * Real.exp l * K ^ 2) := by simp
    have h2 : ((2 ^ T : ℕ) : ℝ) * (N * (p ^ 4 * Real.exp l * K ^ 2)) =
        p ^ 4 * (N * 2 ^ T * Real.exp l) * K ^ 2 := by push_cast; ring
    have h3 : (0 : ℝ) ≤ ((2 ^ T : ℕ) : ℝ) := by positivity
    rw [hM, auxDef_8000, ← hK]
    nlinarith [mul_le_mul_of_nonneg_left h1 h3]
  have hcard : (5 * M / ε) ^ (2 * Fintype.card (Fin (auxDef_4828 l T) × Fin (2 * T))) <
      (((2 ^ T : ℕ) : ℝ) + 1) ^ N := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact h_step_46287 p N T l ‖Λ.ω₁‖ hp3 hl hw hω aux_sym_7039 hT h_step_18917 hN h_step_37502
  obtain ⟨b, aux_sym_989, h_step_37044, hbu⟩ := h_step_25942 N (2 ^ T) _ u M ε hε0 (aux_sym_3785.trans hM1) hsum hcard
  refine ⟨b, aux_sym_989, ?_⟩
  set c' := ∑ k, (b k : ℂ) • c k with hc'
  have h_step_6004 : ∀ k, ‖(b k : ℂ)‖ ≤ 2 ^ T := by
    intro k
    have := h_step_37044 k
    rw [Complex.norm_intCast]
    exact_mod_cast this
  have h_step_12871 : ∀ m, c' (m + 1) = c' m := by
    intro m
    simp only [hc', Finset.sum_apply, Pi.smul_apply, hper]
  have h_step_16147 : ∀ m, ‖c' m‖ ≤ N * 2 ^ T * Real.exp l := by
    intro m
    simp only [hc', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ‖∑ k, (b k : ℂ) * c k m‖ ≤ ∑ k, ‖(b k : ℂ) * c k m‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin N, 2 ^ T * Real.exp l := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          exact mul_le_mul (h_step_6004 k) (hc k m) (norm_nonneg _) (by positivity)
      _ = N * 2 ^ T * Real.exp l := by simp; ring
  have h_step_34090 : ∀ i < auxDef_4828 l T, ∀ j < 2 * T, ‖sumDef_71 G G' c' ((i : ℕ) / auxDef_4828 l T)
      (Real.exp (-l ^ 2) * Complex.exp (2 * π * Complex.I * (j : ℕ) / (2 * T : ℕ)))‖ ≤ ε := by
    intro i hi j hj
    have := hbu (⟨i, hi⟩, ⟨j, hj⟩)
    rw [hc', sum_eq_of_matrix_zmod_lem_5]
    exact this
  have h_step_34666 := h_step_11312 p Λ N T l S S' G G' c' hp3 hodd hl hΛ hω aux_sym_7039 hT h_step_18917 hN hC hC' h_step_12871 h_step_16147 h_step_34090
  have aux_sym_6647 : ∀ a ≤ T, ∀ k < T, matrixZmodComplexDef_19 Λ c' ![1, (a : ℕ)] k = 0 := by
    intro a ha k hk
    rcases aux_sym_3898 b h_step_37044 a ha k hk with h | h
    · exact h
    · exact absurd (h_step_34666 a ha k hk) (not_lt.mpr h)
  intro v k hk
  have hx : AnalyticAt ℂ (matrixComplexSumDef_6 Λ c') ![Λ.ω₁ / 2, Λ.ω₂ / 2] :=
    hAn p Λ c' _ fun i a => complex_of_zmod_lem_3 h_step_208 p Λ hodd hΛ i a
  exact aux_sym_9179 (matrixComplexSumDef_6 Λ c') ![Λ.ω₁ / 2, Λ.ω₂ / 2] k hx
    (fun a ha => aux_sym_6647 a (by omega) k hk) v

end AuxNs3019.AuxNs6114.AuxNs4897

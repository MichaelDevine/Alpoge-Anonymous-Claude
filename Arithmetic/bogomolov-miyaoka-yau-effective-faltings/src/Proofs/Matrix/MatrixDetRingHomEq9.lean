import Proofs.Scheme.MeasureIntegralSchemeDefs
import Proofs.Matrix.MatrixDetRingHomLe3

noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
open scoped ENNReal NNReal

namespace AuxNs4414
variable {n m : ℕ} {N : (Fin n → ℂ) → ℝ≥0∞}

lemma matrix_det_eq_lem_113 : matrixDetComplexDef_13 m N = ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, aux_sym_9569 m N (γ k) := rfl

lemma aux_lt_lem_366 (hm : 0 < m) (hN : aux_decl_937 m N) : 0 < matrixDetComplexDef_13 m N := by
  obtain ⟨κ, hκ, hle⟩ := aux_le_lem_2731 (aux_sym_9569 m N) (continuous_of_complex_ennreal_lem m hN.continuous)
    (fun c hc => ENNReal.rpow_pos (hN.pos c hc) (hN.finite c).ne) (aux_eq_lem_11501 m hm N hN.smul)
  have key : κ ^ n / n.factorial ≤ matrixDetComplexDef_13 m N := by
    rw [matrix_det_eq_lem_113]
    refine le_iInf₂ fun γ hγ => ?_
    apply ENNReal.div_le_of_le_mul
    have h1 : (1 : ℝ≥0∞) ≤ n.factorial * ∏ k, ‖γ k‖ₑ := by
      have := matrix_det_le_of_complex_lem_2 (n := n) γ
      have e : (Matrix.of γ).det = 1 := hγ
      rw [e] at this; simpa using this
    calc κ ^ n = κ ^ n * 1 := (mul_one _).symm
      _ ≤ κ ^ n * (n.factorial * ∏ k, ‖γ k‖ₑ) := by gcongr
      _ = (∏ k, κ * ‖γ k‖ₑ) * n.factorial := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ (∏ k, aux_sym_9569 m N (γ k)) * n.factorial := by
          gcongr with k
          exact hle _
  exact lt_of_lt_of_le (ENNReal.div_pos (pow_ne_zero _ hκ.ne') (ENNReal.natCast_ne_top _)) key

lemma aux_lt_lem_804 (hN : aux_decl_937 m N) : matrixDetComplexDef_13 m N < ⊤ := by
  refine lt_of_le_of_lt (iInf₂_le (1 : Matrix (Fin n) (Fin n) ℂ) Matrix.det_one) ?_
  exact ENNReal.prod_lt_top fun k _ =>
    ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ m / 2) (hN.finite _).ne

lemma det_norm_le_of_matrix_lem (hm : 0 < m) (aux_sym_2955 : ∀ (a : ℂ) c, N (a • c) = ‖a‖ₑ ^ (2 / m : ℝ) * N c)
    (γ : Matrix (Fin n) (Fin n) ℂ) (hγ : γ.det ≠ 0) :
    matrixDetComplexDef_13 m N * ‖γ.det‖ₑ ≤ ∏ k, aux_sym_9569 m N (γ k) := by
  obtain _ | n := n
  · have h1 : matrixDetComplexDef_13 m N = 1 := by
      rw [matrix_det_eq_lem_113]
      apply le_antisymm
      · exact (iInf₂_le (1 : Matrix (Fin 0) (Fin 0) ℂ) (by simp)).trans (by simp)
      · exact le_iInf₂ fun _ _ => by simp
    simp [h1]
  · let γ' := γ.updateRow 0 (γ.det⁻¹ • γ 0)
    have aux_sym_6395 : γ'.det = 1 := by
      simp only [γ', Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, inv_mul_cancel₀ hγ]
    have h1 : matrixDetComplexDef_13 m N ≤ ∏ j, aux_sym_9569 m N (γ' j) := iInf₂_le γ' aux_sym_6395
    have h2 : ∏ j, aux_sym_9569 m N (γ' j) = ‖γ.det⁻¹‖ₑ * ∏ j, aux_sym_9569 m N (γ j) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun j => aux_sym_9569 m N (γ j))]
      have e0 : γ' 0 = γ.det⁻¹ • γ 0 := Matrix.updateRow_self
      have aux_sym_4847 : ∀ j : Fin n, γ' j.succ = γ j.succ := fun j => Matrix.updateRow_ne (Fin.succ_ne_zero j)
      simp only [e0, aux_sym_4847, aux_eq_lem_11501 m hm N aux_sym_2955, mul_assoc]
    calc matrixDetComplexDef_13 m N * ‖γ.det‖ₑ ≤ (‖γ.det⁻¹‖ₑ * ∏ j, aux_sym_9569 m N (γ j)) * ‖γ.det‖ₑ := by
          gcongr; rw [← h2]; exact h1
      _ = ∏ j, aux_sym_9569 m N (γ j) := by
          rw [mul_comm, ← mul_assoc, ← enorm_mul, mul_inv_cancel₀ hγ, enorm_one, one_mul]

lemma ennreal_nnreal_eq_lem (a : ℝ≥0) (ha : 0 < a) :
    matrixDetComplexDef_13 m (fun c => (a : ℝ≥0∞) * N c) = (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) * matrixDetComplexDef_13 m N := by
  have aux_sym_8200 : ∀ γ : Matrix (Fin n) (Fin n) ℂ, ∏ k, ((a : ℝ≥0∞) * N (γ k)) ^ (m / 2 : ℝ) =
      (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) * ∏ k, N (γ k) ^ (m / 2 : ℝ) := by
    intro γ
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ m / 2)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 2; ring
  have h0 : (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos (by simpa using ha) ENNReal.coe_ne_top).ne'
  have ht : (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
  unfold matrixDetComplexDef_13
  simp_rw [aux_sym_8200, ENNReal.mul_iInf_of_ne h0 ht]

lemma le_of_complex_ennreal_lem (N' : (Fin n → ℂ) → ℝ≥0∞) : matrixDetComplexDef_13 m N' ≤ matrixDetComplexDef_13 m (fun c => N' (star c)) := by
  refine le_iInf₂ fun γ hγ => ?_
  refine (iInf₂_le (γ.map star) ?_).trans (le_of_eq ?_)
  · have h := RingHom.map_det (starRingEnd ℂ) γ
    rw [hγ, map_one] at h
    exact h.symm
  · rfl

lemma aux_eq_lem_4737 : matrixDetComplexDef_13 m (fun c => N (star c)) = matrixDetComplexDef_13 m N := by
  apply le_antisymm
  · have h := le_of_complex_ennreal_lem (m := m) (fun c => N (star c))
    simp only [star_star] at h
    exact h
  · exact le_of_complex_ennreal_lem N

lemma det_log_le_of_matrix_lem (hm : 0 < m) (hN : aux_decl_937 m N) (γ : Matrix (Fin n) (Fin n) ℂ) (hγ : γ.det ≠ 0)
    (h1 : ∀ k, N (γ k) ≤ 1) : Real.log ‖γ.det‖ ≤ -Real.log (matrixDetComplexDef_13 m N).toReal := by
  have hI0 := aux_lt_lem_366 hm hN
  have h_step_55217 := aux_lt_lem_804 hN
  have h := (det_norm_le_of_matrix_lem hm hN.smul γ hγ).trans
    (Finset.prod_le_one fun k _ => le_of_complex_ennreal_lem_2 (h1 k))
  have hr : (matrixDetComplexDef_13 m N).toReal * ‖γ.det‖ ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top h
    rwa [ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_one] at this
  have h_step_55579 : 0 < (matrixDetComplexDef_13 m N).toReal := ENNReal.toReal_pos hI0.ne' h_step_55217.ne
  have hd : 0 < ‖γ.det‖ := norm_pos_iff.2 hγ
  have := Real.log_nonpos (by positivity) hr
  rw [Real.log_mul h_step_55579.ne' hd.ne'] at this
  linarith

lemma aux_lem_8912 (hm : 0 < m) (hN : aux_decl_937 m N) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : Fin n → Fin n → ℂ, (∀ k, N (x k) < 1) ∧
      Real.exp (-Real.log (matrixDetComplexDef_13 m N).toReal - ε) < ‖(Matrix.of x).det‖ := by
  have hI0 := aux_lt_lem_366 hm hN
  have h_step_55217 := aux_lt_lem_804 hN
  have h_step_55579 : 0 < (matrixDetComplexDef_13 m N).toReal := ENNReal.toReal_pos hI0.ne' h_step_55217.ne
  have hc1 : (1 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (ε / 2)) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))
  have hc : matrixDetComplexDef_13 m N < matrixDetComplexDef_13 m N * ENNReal.ofReal (Real.exp (ε / 2)) := by
    calc matrixDetComplexDef_13 m N = 1 * matrixDetComplexDef_13 m N := (one_mul _).symm
      _ < ENNReal.ofReal (Real.exp (ε / 2)) * matrixDetComplexDef_13 m N := ENNReal.mul_lt_mul_left hI0.ne' h_step_55217.ne hc1
      _ = _ := mul_comm _ _
  obtain ⟨γ₀, h_step_41139⟩ := iInf_lt_iff.1
    (show (⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, aux_sym_9569 m N (γ k)) < _ from hc)
  obtain ⟨aux_sym_6395, hP⟩ := iInf_lt_iff.1 h_step_41139
  set P := ∏ k, aux_sym_9569 m N (γ₀ k) with h_step_45036
  have aux_sym_10077 : ∀ k, 0 < aux_sym_9569 m N (γ₀ k) := by
    intro k
    refine ENNReal.rpow_pos (hN.pos _ ?_) (hN.finite _).ne
    intro h
    have := Matrix.det_eq_zero_of_row_eq_zero (A := γ₀) k (fun j => by rw [show γ₀ k j = (γ₀ k) j from rfl, h]; rfl)
    rw [aux_sym_6395] at this; exact one_ne_zero this
  have h_step_27992 : ∀ k, aux_sym_9569 m N (γ₀ k) < ⊤ := fun k =>
    ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ m / 2) (hN.finite _).ne
  have h_step_18069 : ∀ k, 0 < (aux_sym_9569 m N (γ₀ k)).toReal := fun k => ENNReal.toReal_pos (aux_sym_10077 k).ne' (h_step_27992 k).ne
  have h_step_26073 : P < ⊤ := ENNReal.prod_lt_top fun k _ => h_step_27992 k
  have h_step_50477 : P.toReal = ∏ k, (aux_sym_9569 m N (γ₀ k)).toReal := ENNReal.toReal_prod _ _
  have h_step_5230 : 0 < P.toReal := by rw [h_step_50477]; exact Finset.prod_pos fun k _ => h_step_18069 k
  have h_step_19178 : P.toReal < (matrixDetComplexDef_13 m N).toReal * Real.exp (ε / 2) := by
    have := (ENNReal.toReal_lt_toReal h_step_26073.ne (ENNReal.mul_ne_top h_step_55217.ne ENNReal.ofReal_ne_top)).2 hP
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  set θ := Real.exp (-(ε / (2 * (n + 1)))) with hθ
  have h_step_54337 : 0 < θ := Real.exp_pos _
  have h_step_37396 : θ < 1 := by
    have : 0 < ε / (2 * (n + 1)) := by positivity
    calc θ < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  have h_step_33977 : Real.exp (-(ε / 2)) < θ ^ n := by
    rw [hθ, ← Real.exp_nat_mul]
    apply Real.exp_lt_exp.2
    have h2 : (n : ℝ) * (ε / (2 * (n + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  let r : Fin n → ℝ := fun k => θ / (aux_sym_9569 m N (γ₀ k)).toReal
  have hr0 : ∀ k, 0 < r k := fun k => div_pos h_step_54337 (h_step_18069 k)
  refine ⟨fun k => ((r k : ℝ) : ℂ) • γ₀ k, fun k => ?_, ?_⟩
  · have h_step_38512 : aux_sym_9569 m N (((r k : ℝ) : ℂ) • γ₀ k) = ENNReal.ofReal θ := by
      rw [aux_eq_lem_11501 m hm N hN.smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hr0 k).le,
        ← ENNReal.ofReal_toReal (h_step_27992 k).ne, ← ENNReal.ofReal_mul (hr0 k).le]
      congr 1
      exact div_mul_cancel₀ θ (h_step_18069 k).ne'
    rw [← aux_eq_lem_1721 m hm N, h_step_38512]
    exact ENNReal.rpow_lt_one ((ENNReal.ofReal_lt_one).2 h_step_37396) (by positivity)
  · have hdx : (Matrix.of fun k => ((r k : ℝ) : ℂ) • γ₀ k).det = (∏ k, ((r k : ℝ) : ℂ)) * γ₀.det := by
      rw [← Matrix.det_mul_column]
      rfl
    rw [hdx, aux_sym_6395, mul_one, norm_prod]
    simp only [Complex.norm_real, Real.norm_of_nonneg (hr0 _).le]
    have aux_sym_8200 : ∏ k, r k = θ ^ n / P.toReal := by
      simp only [r]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, h_step_50477]
    rw [aux_sym_8200, lt_div_iff₀ h_step_5230, Real.exp_sub, Real.exp_neg, Real.exp_log h_step_55579]
    have hA : (Real.exp ε)⁻¹ * Real.exp (ε / 2) = Real.exp (-(ε / 2)) := by
      rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
    calc (matrixDetComplexDef_13 m N).toReal⁻¹ / Real.exp ε * P.toReal
        < (matrixDetComplexDef_13 m N).toReal⁻¹ / Real.exp ε * ((matrixDetComplexDef_13 m N).toReal * Real.exp (ε / 2)) := by
          gcongr
      _ = Real.exp (-(ε / 2)) := by
          have := h_step_55579.ne'
          have := (Real.exp_pos ε).ne'
          rw [← hA]; field_simp
      _ < θ ^ n := h_step_33977

end AuxNs4414

open AuxNs4414 in
theorem AuxNs4414 : auxDef_5608 := by
  intro m n N hm hN
  refine ⟨aux_lt_lem_366 hm hN, aux_lt_lem_804 hN, fun a ha => ennreal_nnreal_eq_lem a ha, aux_eq_lem_4737,
    fun γ hγ h1 => det_log_le_of_matrix_lem hm hN γ hγ h1, ?_⟩
  intro L _ τ hi ε hε
  obtain ⟨x, h_step_14239, hxd⟩ := aux_lem_8912 hm hN ε hε
  have hU : IsOpen ((⋂ k, {x : Fin n → Fin n → ℂ | N (x k) < 1}) ∩
      {x | Real.exp (-Real.log (matrixDetComplexDef_13 m N).toReal - ε) < ‖(Matrix.of x).det‖}) := by
    apply IsOpen.inter
    · exact isOpen_iInter_of_finite fun k =>
        isOpen_lt (hN.continuous.comp (continuous_apply k)) continuous_const
    · exact isOpen_lt continuous_const (continuous_norm.comp
        (Continuous.matrix_det (A := fun x : Fin n → Fin n → ℂ => Matrix.of x) continuous_id))
  obtain ⟨y, hy, hyU⟩ := (complex_mem_of_ring_hom_lem_4 τ hi).exists_mem_open hU ⟨x, Set.mem_iInter.2 h_step_14239, hxd⟩
  choose g hg using hy
  have aux_sym_6395 : τ (Matrix.of g).det = (Matrix.of y).det := by
    rw [RingHom.map_det]; congr 1; ext k j; simp [hg]
  have hpos : 0 < ‖τ (Matrix.of g).det‖ := by rw [aux_sym_6395]; exact (Real.exp_pos _).trans hyU.2
  refine ⟨Matrix.of g, ?_, fun k => ?_, ?_⟩
  · intro h; rw [h, map_zero, norm_zero] at hpos; exact lt_irrefl _ hpos
  · have e : (fun j => τ (Matrix.of g k j)) = y k := by funext j; simp [hg]
    rw [e]; exact (Set.mem_iInter.1 hyU.1 k).le
  · have := (Real.lt_log_iff_exp_lt hpos).2 (by rw [aux_sym_6395]; exact hyU.2)
    linarith

end aux_sym_5167.AuxNs6225.aux_sym_956

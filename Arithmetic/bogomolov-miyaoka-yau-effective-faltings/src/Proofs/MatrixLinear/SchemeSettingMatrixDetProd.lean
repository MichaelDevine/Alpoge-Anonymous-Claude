import Proofs.SchemesCurves.SchemeSettingSchemesCurvesStruct166
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs696DetCardLe

noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting
open scoped ENNReal NNReal

namespace CombinatoricsGraphNs696
variable {n m : ℕ} {N : (Fin n → ℂ) → ℝ≥0∞}

lemma matrix_det_prod_lt_lem : submoduleMatrixDetDef m N = ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, tensorPower m N (γ k) := rfl

lemma matrix_linear_lt_lem_132 (hm : 0 < m) (hN : IsAbelianHeightsPropPred28 m N) : 0 < submoduleMatrixDetDef m N := by
  obtain ⟨κ, hκ, hle⟩ := tensor_liouville_eventually_of_tendsto_lem_2 (tensorPower m N) (cont_eq_lem_82 m hN.continuous)
    (fun c hc => ENNReal.rpow_pos (hN.pos c hc) (hN.finite c).ne) (witt_subspace_eq_lem_2484 m hm N hN.smul)
  have key : κ ^ n / n.factorial ≤ submoduleMatrixDetDef m N := by
    rw [matrix_det_prod_lt_lem]
    refine le_iInf₂ fun γ hγ => ?_
    apply ENNReal.div_le_of_le_mul
    have h1 : (1 : ℝ≥0∞) ≤ n.factorial * ∏ k, ‖γ k‖ₑ := by
      have := matrix_det_norm_le_lem_4 (n := n) γ
      have e : (Matrix.of γ).det = 1 := hγ
      rw [e] at this; simpa using this
    calc κ ^ n = κ ^ n * 1 := (mul_one _).symm
      _ ≤ κ ^ n * (n.factorial * ∏ k, ‖γ k‖ₑ) := by gcongr
      _ = (∏ k, κ * ‖γ k‖ₑ) * n.factorial := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ (∏ k, tensorPower m N (γ k)) * n.factorial := by
          gcongr with k
          exact hle _
  exact lt_of_lt_of_le (ENNReal.div_pos (pow_ne_zero _ hκ.ne') (ENNReal.natCast_ne_top _)) key

lemma matrix_det_norm_ne_zero_lem (hN : IsAbelianHeightsPropPred28 m N) : submoduleMatrixDetDef m N < ⊤ := by
  refine lt_of_le_of_lt (iInf₂_le (1 : Matrix (Fin n) (Fin n) ℂ) Matrix.det_one) ?_
  exact ENNReal.prod_lt_top fun k _ =>
    ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ m / 2) (hN.finite _).ne

lemma det_norm_le_of_matrix_lem (hm : 0 < m) (supp_deg_mem_lem : ∀ (a : ℂ) c, N (a • c) = ‖a‖ₑ ^ (2 / m : ℝ) * N c)
    (γ : Matrix (Fin n) (Fin n) ℂ) (hγ : γ.det ≠ 0) :
    submoduleMatrixDetDef m N * ‖γ.det‖ₑ ≤ ∏ k, tensorPower m N (γ k) := by
  obtain _ | n := n
  · have h1 : submoduleMatrixDetDef m N = 1 := by
      rw [matrix_det_prod_lt_lem]
      apply le_antisymm
      · exact (iInf₂_le (1 : Matrix (Fin 0) (Fin 0) ℂ) (by simp)).trans (by simp)
      · exact le_iInf₂ fun _ _ => by simp
    simp [h1]
  · let γ' := γ.updateRow 0 (γ.det⁻¹ • γ 0)
    have diff_det_eq_of_matrix_lem_6 : γ'.det = 1 := by
      simp only [γ', Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, inv_mul_cancel₀ hγ]
    have h1 : submoduleMatrixDetDef m N ≤ ∏ j, tensorPower m N (γ' j) := iInf₂_le γ' diff_det_eq_of_matrix_lem_6
    have h2 : ∏ j, tensorPower m N (γ' j) = ‖γ.det⁻¹‖ₑ * ∏ j, tensorPower m N (γ j) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun j => tensorPower m N (γ j))]
      have e0 : γ' 0 = γ.det⁻¹ • γ 0 := Matrix.updateRow_self
      have sum_eq_lem_1098 : ∀ j : Fin n, γ' j.succ = γ j.succ := fun j => Matrix.updateRow_ne (Fin.succ_ne_zero j)
      simp only [e0, sum_eq_lem_1098, witt_subspace_eq_lem_2484 m hm N supp_deg_mem_lem, mul_assoc]
    calc submoduleMatrixDetDef m N * ‖γ.det‖ₑ ≤ (‖γ.det⁻¹‖ₑ * ∏ j, tensorPower m N (γ j)) * ‖γ.det‖ₑ := by
          gcongr; rw [← h2]; exact h1
      _ = ∏ j, tensorPower m N (γ j) := by
          rw [mul_comm, ← mul_assoc, ← enorm_mul, mul_inv_cancel₀ hγ, enorm_one, one_mul]

lemma matrix_linear_eq_lem_3196 (a : ℝ≥0) (ha : 0 < a) :
    submoduleMatrixDetDef m (fun c => (a : ℝ≥0∞) * N c) = (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) * submoduleMatrixDetDef m N := by
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ γ : Matrix (Fin n) (Fin n) ℂ, ∏ k, ((a : ℝ≥0∞) * N (γ k)) ^ (m / 2 : ℝ) =
      (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) * ∏ k, N (γ k) ^ (m / 2 : ℝ) := by
    intro γ
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ m / 2)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 2; ring
  have h0 : (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos (by simpa using ha) ENNReal.coe_ne_top).ne'
  have ht : (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
  unfold submoduleMatrixDetDef
  simp_rw [mvpoly_poly_tot_deg_le_lem_206, ENNReal.mul_iInf_of_ne h0 ht]

lemma matrix_linear_le_lem_700 (N' : (Fin n → ℂ) → ℝ≥0∞) : submoduleMatrixDetDef m N' ≤ submoduleMatrixDetDef m (fun c => N' (star c)) := by
  refine le_iInf₂ fun γ hγ => ?_
  refine (iInf₂_le (γ.map star) ?_).trans (le_of_eq ?_)
  · have h := RingHom.map_det (starRingEnd ℂ) γ
    rw [hγ, map_one] at h
    exact h.symm
  · rfl

lemma matrix_linear_eq_lem_3940 : submoduleMatrixDetDef m (fun c => N (star c)) = submoduleMatrixDetDef m N := by
  apply le_antisymm
  · have h := matrix_linear_le_lem_700 (m := m) (fun c => N (star c))
    simp only [star_star] at h
    exact h
  · exact matrix_linear_le_lem_700 N

lemma det_log_le_of_matrix_lem_2 (hm : 0 < m) (hN : IsAbelianHeightsPropPred28 m N) (γ : Matrix (Fin n) (Fin n) ℂ) (hγ : γ.det ≠ 0)
    (h1 : ∀ k, N (γ k) ≤ 1) : Real.log ‖γ.det‖ ≤ -Real.log (submoduleMatrixDetDef m N).toReal := by
  have hI0 := matrix_linear_lt_lem_132 hm hN
  have h_le_hyp_15188 := matrix_det_norm_ne_zero_lem hN
  have h := (det_norm_le_of_matrix_lem hm hN.smul γ hγ).trans
    (Finset.prod_le_one fun k _ => cont_le_lem_8 (h1 k))
  have hr : (submoduleMatrixDetDef m N).toReal * ‖γ.det‖ ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top h
    rwa [ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_one] at this
  have h_step_hyp_62788 : 0 < (submoduleMatrixDetDef m N).toReal := ENNReal.toReal_pos hI0.ne' h_le_hyp_15188.ne
  have hd : 0 < ‖γ.det‖ := norm_pos_iff.2 hγ
  have := Real.log_nonpos (by positivity) hr
  rw [Real.log_mul h_step_hyp_62788.ne' hd.ne'] at this
  linarith

lemma abs_exists_of_matrix_lem_2 (hm : 0 < m) (hN : IsAbelianHeightsPropPred28 m N) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : Fin n → Fin n → ℂ, (∀ k, N (x k) < 1) ∧
      Real.exp (-Real.log (submoduleMatrixDetDef m N).toReal - ε) < ‖(Matrix.of x).det‖ := by
  have hI0 := matrix_linear_lt_lem_132 hm hN
  have h_le_hyp_15188 := matrix_det_norm_ne_zero_lem hN
  have h_step_hyp_62788 : 0 < (submoduleMatrixDetDef m N).toReal := ENNReal.toReal_pos hI0.ne' h_le_hyp_15188.ne
  have hc1 : (1 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (ε / 2)) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))
  have hc : submoduleMatrixDetDef m N < submoduleMatrixDetDef m N * ENNReal.ofReal (Real.exp (ε / 2)) := by
    calc submoduleMatrixDetDef m N = 1 * submoduleMatrixDetDef m N := (one_mul _).symm
      _ < ENNReal.ofReal (Real.exp (ε / 2)) * submoduleMatrixDetDef m N := ENNReal.mul_lt_mul_left hI0.ne' h_le_hyp_15188.ne hc1
      _ = _ := mul_comm _ _
  obtain ⟨γ₀, h_step_hyp_46566⟩ := iInf_lt_iff.1
    (show (⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, tensorPower m N (γ k)) < _ from hc)
  obtain ⟨diff_det_eq_of_matrix_lem_6, hP⟩ := iInf_lt_iff.1 h_step_hyp_46566
  set P := ∏ k, tensorPower m N (γ₀ k) with h_step_hyp_50862
  have artin_galois_le_lem_3434 : ∀ k, 0 < tensorPower m N (γ₀ k) := by
    intro k
    refine ENNReal.rpow_pos (hN.pos _ ?_) (hN.finite _).ne
    intro h
    have := Matrix.det_eq_zero_of_row_eq_zero (A := γ₀) k (fun j => by rw [show γ₀ k j = (γ₀ k) j from rfl, h]; rfl)
    rw [diff_det_eq_of_matrix_lem_6] at this; exact one_ne_zero this
  have h_step_hyp_31742 : ∀ k, tensorPower m N (γ₀ k) < ⊤ := fun k =>
    ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ m / 2) (hN.finite _).ne
  have h_lt_hyp_704 : ∀ k, 0 < (tensorPower m N (γ₀ k)).toReal := fun k => ENNReal.toReal_pos (artin_galois_le_lem_3434 k).ne' (h_step_hyp_31742 k).ne
  have h_step_hyp_29500 : P < ⊤ := ENNReal.prod_lt_top fun k _ => h_step_hyp_31742 k
  have h_prod_le_hyp_18 : P.toReal = ∏ k, (tensorPower m N (γ₀ k)).toReal := ENNReal.toReal_prod _ _
  have h_lt_hyp_200 : 0 < P.toReal := by rw [h_prod_le_hyp_18]; exact Finset.prod_pos fun k _ => h_lt_hyp_704 k
  have h_val_hyp_112 : P.toReal < (submoduleMatrixDetDef m N).toReal * Real.exp (ε / 2) := by
    have := (ENNReal.toReal_lt_toReal h_step_hyp_29500.ne (ENNReal.mul_ne_top h_le_hyp_15188.ne ENNReal.ofReal_ne_top)).2 hP
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  set θ := Real.exp (-(ε / (2 * (n + 1)))) with hθ
  have h_ne_zero_hyp_2022 : 0 < θ := Real.exp_pos _
  have h_le_hyp_10488 : θ < 1 := by
    have : 0 < ε / (2 * (n + 1)) := by positivity
    calc θ < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  have h_exp_hyp_94 : Real.exp (-(ε / 2)) < θ ^ n := by
    rw [hθ, ← Real.exp_nat_mul]
    apply Real.exp_lt_exp.2
    have h2 : (n : ℝ) * (ε / (2 * (n + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  let r : Fin n → ℝ := fun k => θ / (tensorPower m N (γ₀ k)).toReal
  have hr0 : ∀ k, 0 < r k := fun k => div_pos h_ne_zero_hyp_2022 (h_lt_hyp_704 k)
  refine ⟨fun k => ((r k : ℝ) : ℂ) • γ₀ k, fun k => ?_, ?_⟩
  · have h_eq_hyp_6708 : tensorPower m N (((r k : ℝ) : ℂ) • γ₀ k) = ENNReal.ofReal θ := by
      rw [witt_subspace_eq_lem_2484 m hm N hN.smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hr0 k).le,
        ← ENNReal.ofReal_toReal (h_step_hyp_31742 k).ne, ← ENNReal.ofReal_mul (hr0 k).le]
      congr 1
      exact div_mul_cancel₀ θ (h_lt_hyp_704 k).ne'
    rw [← combinatorics_graph_eq_lem_540 m hm N, h_eq_hyp_6708]
    exact ENNReal.rpow_lt_one ((ENNReal.ofReal_lt_one).2 h_le_hyp_10488) (by positivity)
  · have hdx : (Matrix.of fun k => ((r k : ℝ) : ℂ) • γ₀ k).det = (∏ k, ((r k : ℝ) : ℂ)) * γ₀.det := by
      rw [← Matrix.det_mul_column]
      rfl
    rw [hdx, diff_det_eq_of_matrix_lem_6, mul_one, norm_prod]
    simp only [Complex.norm_real, Real.norm_of_nonneg (hr0 _).le]
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ k, r k = θ ^ n / P.toReal := by
      simp only [r]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, h_prod_le_hyp_18]
    rw [mvpoly_poly_tot_deg_le_lem_206, lt_div_iff₀ h_lt_hyp_200, Real.exp_sub, Real.exp_neg, Real.exp_log h_step_hyp_62788]
    have hA : (Real.exp ε)⁻¹ * Real.exp (ε / 2) = Real.exp (-(ε / 2)) := by
      rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
    calc (submoduleMatrixDetDef m N).toReal⁻¹ / Real.exp ε * P.toReal
        < (submoduleMatrixDetDef m N).toReal⁻¹ / Real.exp ε * ((submoduleMatrixDetDef m N).toReal * Real.exp (ε / 2)) := by
          gcongr
      _ = Real.exp (-(ε / 2)) := by
          have := h_step_hyp_62788.ne'
          have := (Real.exp_pos ε).ne'
          rw [← hA]; field_simp
      _ < θ ^ n := h_exp_hyp_94

end CombinatoricsGraphNs696

open CombinatoricsGraphNs696 in
theorem CombinatoricsGraphNs696 : IsSchemesCurvesEqPred170 := by
  intro m n N hm hN
  refine ⟨matrix_linear_lt_lem_132 hm hN, matrix_det_norm_ne_zero_lem hN, fun a ha => matrix_linear_eq_lem_3196 a ha, matrix_linear_eq_lem_3940,
    fun γ hγ h1 => det_log_le_of_matrix_lem_2 hm hN γ hγ h1, ?_⟩
  intro L _ τ hi ε hε
  obtain ⟨x, h_step_hyp_16150, hxd⟩ := abs_exists_of_matrix_lem_2 hm hN ε hε
  have hU : IsOpen ((⋂ k, {x : Fin n → Fin n → ℂ | N (x k) < 1}) ∩
      {x | Real.exp (-Real.log (submoduleMatrixDetDef m N).toReal - ε) < ‖(Matrix.of x).det‖}) := by
    apply IsOpen.inter
    · exact isOpen_iInter_of_finite fun k =>
        isOpen_lt (hN.continuous.comp (continuous_apply k)) continuous_const
    · exact isOpen_lt continuous_const (continuous_norm.comp
        (Continuous.matrix_det (A := fun x : Fin n → Fin n → ℂ => Matrix.of x) continuous_id))
  obtain ⟨y, hy, hyU⟩ := (abs_mem_lem_428 τ hi).exists_mem_open hU ⟨x, Set.mem_iInter.2 h_step_hyp_16150, hxd⟩
  choose g hg using hy
  have diff_det_eq_of_matrix_lem_6 : τ (Matrix.of g).det = (Matrix.of y).det := by
    rw [RingHom.map_det]; congr 1; ext k j; simp [hg]
  have hpos : 0 < ‖τ (Matrix.of g).det‖ := by rw [diff_det_eq_of_matrix_lem_6]; exact (Real.exp_pos _).trans hyU.2
  refine ⟨Matrix.of g, ?_, fun k => ?_, ?_⟩
  · intro h; rw [h, map_zero, norm_zero] at hpos; exact lt_irrefl _ hpos
  · have e : (fun j => τ (Matrix.of g k j)) = y k := by funext j; simp [hg]
    rw [e]; exact (Set.mem_iInter.1 hyU.1 k).le
  · have := (Real.lt_log_iff_exp_lt hpos).2 (by rw [diff_det_eq_of_matrix_lem_6]; exact hyU.2)
    linarith

end Arithmetic2.Parshin.SchemeSetting

import Proofs.MatrixLinear.CoreArithmeticNs2522ExpAbsSum

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem CombinatoricsGraphNs10.InjSurjStruct (h : CombinatoricsGraphNs10 Ω) : WittSubspaceWeightNs2 (2 * (g + 1).factorial) Ω := by
  intro x
  have h1 := h.hermite.form x
  have h2 : ∑ i, x i ^ 2 ≤ 2 * ∑ i, (Ω.map im) i i * x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := h.core_arithmetic_ne_zero_lem_442 i
    rw [map_apply]
    nlinarith [sq_nonneg (x i)]
  rw [matrixMatrixDef_162]
  push_cast
  linarith

theorem CombinatoricsGraphNs10.absDef_314 (h : CombinatoricsGraphNs10 Ω) : MatrixLinearNs1282 Ω := h.InjSurjStruct.absDef_314 h.symm

theorem CombinatoricsGraphNs10.combinatorics_graph_le_of_abs_lem_34 (h : CombinatoricsGraphNs10 Ω) {v : Fin g → ℝ} {r : ℝ} (core_arithmetic_eq_lem_15176 : ∀ i, |v i| ≤ r) :
    matrixMatrixDef_162 Ω v ≤ g ^ 2 * r ^ 2 * matrixSumMatrixDef_2 Ω := by
  have h1 : ∀ i j, v i * ((Ω i j).im * v j) ≤ g * r ^ 2 * (Ω j j).im := fun i j => by
    have hs : |(Ω i j).im| ≤ g * (Ω j j).im := h.hermite.size i j
    have hr : 0 ≤ r := (abs_nonneg _).trans (core_arithmetic_eq_lem_15176 i)
    calc v i * ((Ω i j).im * v j) ≤ |v i| * (|(Ω i j).im| * |v j|) := by
          rw [← abs_mul, ← abs_mul]; exact le_abs_self _
      _ ≤ r * (g * (Ω j j).im * r) := by
          have := (abs_nonneg _).trans hs
          gcongr
          exacts [core_arithmetic_eq_lem_15176 i, core_arithmetic_eq_lem_15176 j]
      _ = _ := by ring
  calc matrixMatrixDef_162 Ω v = ∑ i, ∑ j, v i * ((Ω i j).im * v j) := by
        simp [matrixMatrixDef_162, dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ _i : Fin g, ∑ j, g * r ^ 2 * (Ω j j).im :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, matrixSumMatrixDef_2]
        ring

theorem CombinatoricsGraphNs10.combinatorics_graph_le_of_abs_lem_26 (h : CombinatoricsGraphNs10 Ω) {v : Fin g → ℝ} (core_arithmetic_eq_lem_15176 : ∀ i, 1 / 4 ≤ |v i|) :
    matrixSumMatrixDef_2 Ω / (16 * (g + 1).factorial) ≤ matrixMatrixDef_162 Ω v := by
  have h1 := h.hermite.form v
  have h2 : matrixSumMatrixDef_2 Ω ≤ 16 * ∑ i, (Ω.map im) i i * v i ^ 2 := by
    rw [Finset.mul_sum, matrixSumMatrixDef_2]
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 := h.core_arithmetic_ne_zero_lem_442 i
    have h4 : (1 / 4 : ℝ) ^ 2 ≤ v i ^ 2 := by
      rw [← sq_abs (v i)]
      exact pow_le_pow_left₀ (by norm_num) (core_arithmetic_eq_lem_15176 i) 2
    rw [map_apply]
    nlinarith
  rw [div_le_iff₀ (by positivity), matrixMatrixDef_162]
  linarith

theorem closed_matrix_abs_le_lem (g : ℕ) : IsClosed {Ω : Matrix (Fin g) (Fin g) ℂ | CombinatoricsGraphNs10 Ω} := by
  have e : {Ω : Matrix (Fin g) (Fin g) ℂ | CombinatoricsGraphNs10 Ω} = {Ω | Ωᵀ = Ω} ∩ (⋂ i, ⋂ j, {Ω | |(Ω i j).re| ≤ 1 / 2}) ∩
      (⋂ i, {Ω | 1 / 2 ≤ (Ω i i).im}) ∩ (⋂ i, ⋂ j, {Ω | |(Ω i j).im| ≤ (g : ℝ) * (Ω j j).im}) ∩
      ⋂ x : Fin g → ℝ, {Ω | ∑ i, (Ω i i).im * x i ^ 2 ≤
        (g + 1).factorial * ∑ i, x i * ∑ j, (Ω i j).im * x j} := by
    ext Ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨⟨⟨h.symm, h.abs_le_fld_4⟩, h.core_arithmetic_ne_zero_lem_442⟩, h.hermite.size⟩, h.hermite.form⟩,
      fun h => ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩⟩
  rw [e]
  refine ((((isClosed_eq (by fun_prop) (by fun_prop)).inter ?_).inter ?_).inter ?_).inter ?_
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun x => isClosed_le (by fun_prop) (by fun_prop)

theorem compact_abs_le_lem_2 (g : ℕ) (T : ℝ) :
    IsCompact {Ω : Matrix (Fin g) (Fin g) ℂ | CombinatoricsGraphNs10 Ω ∧ matrixSumMatrixDef_2 Ω ≤ T} := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin g => Set.univ.pi fun _ : Fin g =>
      Metric.closedBall (0 : ℂ) (1 / 2 + g * T)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine IsCompact.of_isClosed_subset (s := Set.univ.pi fun _ : Fin g => Set.univ.pi fun _ : Fin g =>
    Metric.closedBall (0 : ℂ) (1 / 2 + g * T)) hK ?_ ?_
  · have hc : IsClosed {Ω : Matrix (Fin g) (Fin g) ℂ | matrixSumMatrixDef_2 Ω ≤ T} :=
      isClosed_le (by unfold matrixSumMatrixDef_2; fun_prop) continuous_const
    exact (closed_matrix_abs_le_lem g).inter hc
  · rintro Ω ⟨h, hT⟩ i - j -
    have h1 : (Ω j j).im ≤ T := (Finset.single_le_sum (f := fun i => (Ω i i).im)
      (fun i _ => le_trans (by norm_num) (h.core_arithmetic_ne_zero_lem_442 i)) (Finset.mem_univ j)).trans hT
    have hs : |(Ω i j).im| ≤ g * (Ω j j).im := h.hermite.size i j
    rw [mem_closedBall_zero_iff]
    refine (norm_le_abs_re_add_abs_im _).trans (add_le_add (h.abs_le_fld_4 i j) (hs.trans ?_))
    gcongr

end CoreArithmeticNs2522

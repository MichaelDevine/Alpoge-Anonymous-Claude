import Proofs.Matrix.MatrixComplexNormLe

namespace AuxNs4304

open AuxNs2092.K Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem AuxNs143.aux_sym_325 (h : AuxNs143 Ω) : AuxNs4698 (2 * (g + 1).factorial) Ω := by
  intro x
  have h1 := h.hermite.form x
  have h2 : ∑ i, x i ^ 2 ≤ 2 * ∑ i, (Ω.map im) i i * x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := h.aux_sym_6074 i
    rw [map_apply]
    nlinarith [sq_nonneg (x i)]
  rw [matrixComplexDef_105]
  push_cast
  linarith

theorem AuxNs143.aux_sym_5808 (h : AuxNs143 Ω) : aux_sym_4990 Ω := h.aux_sym_325.aux_sym_5808 h.symm

theorem AuxNs143.aux_le_lem_8914 (h : AuxNs143 Ω) {v : Fin g → ℝ} {r : ℝ} (aux_sym_6589 : ∀ i, |v i| ≤ r) :
    matrixComplexDef_105 Ω v ≤ g ^ 2 * r ^ 2 * matrixComplexSumDef_3 Ω := by
  have h1 : ∀ i j, v i * ((Ω i j).im * v j) ≤ g * r ^ 2 * (Ω j j).im := fun i j => by
    have hs : |(Ω i j).im| ≤ g * (Ω j j).im := h.hermite.size i j
    have hr : 0 ≤ r := (abs_nonneg _).trans (aux_sym_6589 i)
    calc v i * ((Ω i j).im * v j) ≤ |v i| * (|(Ω i j).im| * |v j|) := by
          rw [← abs_mul, ← abs_mul]; exact le_abs_self _
      _ ≤ r * (g * (Ω j j).im * r) := by
          have := (abs_nonneg _).trans hs
          gcongr
          exacts [aux_sym_6589 i, aux_sym_6589 j]
      _ = _ := by ring
  calc matrixComplexDef_105 Ω v = ∑ i, ∑ j, v i * ((Ω i j).im * v j) := by
        simp [matrixComplexDef_105, dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ _i : Fin g, ∑ j, g * r ^ 2 * (Ω j j).im :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, matrixComplexSumDef_3]
        ring

theorem AuxNs143.aux_le_lem_5948 (h : AuxNs143 Ω) {v : Fin g → ℝ} (aux_sym_6589 : ∀ i, 1 / 4 ≤ |v i|) :
    matrixComplexSumDef_3 Ω / (16 * (g + 1).factorial) ≤ matrixComplexDef_105 Ω v := by
  have h1 := h.hermite.form v
  have h2 : matrixComplexSumDef_3 Ω ≤ 16 * ∑ i, (Ω.map im) i i * v i ^ 2 := by
    rw [Finset.mul_sum, matrixComplexSumDef_3]
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 := h.aux_sym_6074 i
    have h4 : (1 / 4 : ℝ) ^ 2 ≤ v i ^ 2 := by
      rw [← sq_abs (v i)]
      exact pow_le_pow_left₀ (by norm_num) (aux_sym_6589 i) 2
    rw [map_apply]
    nlinarith
  rw [div_le_iff₀ (by positivity), matrixComplexDef_105]
  linarith

theorem matrix_complex_lem_35 (g : ℕ) : IsClosed {Ω : Matrix (Fin g) (Fin g) ℂ | AuxNs143 Ω} := by
  have e : {Ω : Matrix (Fin g) (Fin g) ℂ | AuxNs143 Ω} = {Ω | Ωᵀ = Ω} ∩ (⋂ i, ⋂ j, {Ω | |(Ω i j).re| ≤ 1 / 2}) ∩
      (⋂ i, {Ω | 1 / 2 ≤ (Ω i i).im}) ∩ (⋂ i, ⋂ j, {Ω | |(Ω i j).im| ≤ (g : ℝ) * (Ω j j).im}) ∩
      ⋂ x : Fin g → ℝ, {Ω | ∑ i, (Ω i i).im * x i ^ 2 ≤
        (g + 1).factorial * ∑ i, x i * ∑ j, (Ω i j).im * x j} := by
    ext Ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨⟨⟨h.symm, h.fld_385⟩, h.aux_sym_6074⟩, h.hermite.size⟩, h.hermite.form⟩,
      fun h => ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩⟩
  rw [e]
  refine ((((isClosed_eq (by fun_prop) (by fun_prop)).inter ?_).inter ?_).inter ?_).inter ?_
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun x => isClosed_le (by fun_prop) (by fun_prop)

theorem compact_le_lem_4 (g : ℕ) (T : ℝ) :
    IsCompact {Ω : Matrix (Fin g) (Fin g) ℂ | AuxNs143 Ω ∧ matrixComplexSumDef_3 Ω ≤ T} := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin g => Set.univ.pi fun _ : Fin g =>
      Metric.closedBall (0 : ℂ) (1 / 2 + g * T)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine IsCompact.of_isClosed_subset (s := Set.univ.pi fun _ : Fin g => Set.univ.pi fun _ : Fin g =>
    Metric.closedBall (0 : ℂ) (1 / 2 + g * T)) hK ?_ ?_
  · have hc : IsClosed {Ω : Matrix (Fin g) (Fin g) ℂ | matrixComplexSumDef_3 Ω ≤ T} :=
      isClosed_le (by unfold matrixComplexSumDef_3; fun_prop) continuous_const
    exact (matrix_complex_lem_35 g).inter hc
  · rintro Ω ⟨h, hT⟩ i - j -
    have h1 : (Ω j j).im ≤ T := (Finset.single_le_sum (f := fun i => (Ω i i).im)
      (fun i _ => le_trans (by norm_num) (h.aux_sym_6074 i)) (Finset.mem_univ j)).trans hT
    have hs : |(Ω i j).im| ≤ g * (Ω j j).im := h.hermite.size i j
    rw [mem_closedBall_zero_iff]
    refine (norm_le_abs_re_add_abs_im _).trans (add_le_add (h.fld_385 i j) (hs.trans ?_))
    gcongr

end AuxNs4304

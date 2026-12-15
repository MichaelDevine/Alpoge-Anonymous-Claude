module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleCalculusMultiplicativeSpectrumP
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleProdEq2Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs328
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix
variable {A : MatrixLinearNs110} {σ : ConvexMeasureNs1342} {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] (d : ConvexMeasureNs62 A)
  {a : ℝ} {X X' : IsMultiplicativeSpectrumPoint A σ} {t : X.AbelianHeightsNs14 ρ} {t' : X'.AbelianHeightsNs14 ρ}

def convex_measure_eq_lem_7024 (X : IsMultiplicativeSpectrumPoint A σ) (t : X.AbelianHeightsNs14 ρ) (J : ℕ) : ℝ := d.matrixDef_868 (X.S J) (t J)

def Full (X : IsMultiplicativeSpectrumPoint A σ) (t : X.AbelianHeightsNs14 ρ) : Prop :=
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((X.S J).map (t J) : A.M.Sub ρ) = ⊤

theorem ConvexMeasureCalculusNs2.coreArithmeticDef_8 (h : ConvexMeasureCalculusNs2 a X' t' X t) (full : Full X' t') : Full X t := by
  obtain ⟨g, -, hg⟩ := h
  filter_upwards [hg, full] with J hg matrix_eq_zero_lem_168
  rw [eq_top_iff, ← matrix_eq_zero_lem_168]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, (hg x hx).1, (hg x hx).2.symm⟩
theorem card_eq_lem_38 (A : MatrixLinearNs110) (ρ : Type) [Fintype ρ] : ConvexMeasureNs826.matrixLinearDef_900 (⊤ : A.M.Sub ρ) = Fintype.card ρ := by
  rw [ConvexMeasureNs826.card_eq_lem_38, A.mass, mul_one]
theorem ConvexMeasureCalculusNs2.card_eq_lem_282 (h : ConvexMeasureCalculusNs2 a X' t' X t) (full : Full X' t') :
    TensorLiouvilleNs120 σ (convex_measure_eq_lem_7024 d X' t') fun J => convex_measure_eq_lem_7024 d X t J + Fintype.card ρ * a * σ.u J := by
  obtain ⟨g, hg, hS⟩ := id h
  refine TensorLiouvilleNs120.polynomial_rings_eq_lem_18 (K := Fintype.card ρ + 1) (by positivity) fun ε hε => ?_
  filter_upwards [hS, full, h.coreArithmeticDef_8 full, hg ε hε, (IsMultiplicativeSpectrumPoint.card_eq_lem_392 X X').log_le_lem_942 (div_pos hε three_pos)]
    with J hS hJ' matrix_eq_zero_lem_168 h_step_hyp_36114 ideal_iff_lem_88
  have := d.prod_eq_lem_2 (X.word J) (X'.word J) (Real.exp_pos _) h_step_hyp_36114
    (submodule_matrix_iff_lem_4.2 fun x hx => (hS x hx).1)
    (fun x hx => by simp [matrix_eq_lem_788, core_arithmetic_eq_lem_24950, (hS x hx).2]) (hJ'.trans matrix_eq_zero_lem_168.symm)
  rw [matrix_eq_zero_lem_168, card_eq_lem_38, Real.log_exp] at this
  simp only [convex_measure_eq_lem_7024, Fintype.card_sum] at *
  nlinarith
theorem ConvexMeasureCalculusNs2.core_arithmetic_prop_of_tendsto_lem (h : ConvexMeasureCalculusNs2 a X' t' X t) (full : Full X' t') {x' x : ℝ}
    (h' : Tendsto (fun J => convex_measure_eq_lem_7024 d X' t' J / σ.u J) σ.𝒰 (𝓝 x'))
    (h'' : Tendsto (fun J => convex_measure_eq_lem_7024 d X t J / σ.u J) σ.𝒰 (𝓝 x)) : x' ≤ x + Fintype.card ρ * a :=
  (h.card_eq_lem_282 d full).core_arithmetic_prop_of_tendsto_lem h' <|
    (h''.add (tendsto_log_eq_lem_24 σ _)).congr fun _ => (add_div _ _ _).symm
theorem ConvexMeasureCalculusNs2.convex_measure_eq_lem_5796 (h : ConvexMeasureCalculusNs2 0 X' t' X t) (full : Full X' t') :
    TensorLiouvilleNs120 σ (convex_measure_eq_lem_7024 d X' t') (convex_measure_eq_lem_7024 d X t) := by
  simpa using h.card_eq_lem_282 d full
theorem convex_measure_eq_lem_3280 {s : X'.AbelianHeightsNs14 ρ'} (w : X'.AbelianHeightsNs14 ρ) (full : Full X t) (matrix_linear_iff_lem_466 : Full X' s) :
    TensorLiouvilleNs120 σ (fun J => convex_measure_eq_lem_7024 d X t J + convex_measure_eq_lem_7024 d X' s J)
      (convex_measure_eq_lem_7024 d (X.sum_eq_lem_52 X') fun J => fromBlocks (t J) (w J) 0 (s J)) := by
  intro ε hε
  filter_upwards [full, matrix_linear_iff_lem_466, (IsMultiplicativeSpectrumPoint.card_eq_lem_392 X X').log_le_lem_942 hε] with J matrix_eq_zero_lem_168 hJ' ideal_iff_lem_88
  have := d.det_eq_lem_342 (X.word J) (X'.word J) (w J) matrix_eq_zero_lem_168 hJ'
  simp only [convex_measure_eq_lem_7024, Fintype.card_sum] at *
  linarith
theorem convex_measure_eq_of_matrix_lem_10 {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') {S : A.M.Sub ι}
    {S' : A.M.Sub ι'}
    (hS : A.ConvexMeasureNs104 S) {t : Matrix ρ ι ℚ} {t' : Matrix ρ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) : d.matrixDef_868 S' t' = d.matrixDef_868 S t := by
  classical
  have ha : matrixDef_274 ℚ e = IsCoreArithmeticExistsPred526 ℚ e.symm := by ext; simp [matrixDef_274, IsCoreArithmeticExistsPred526, Equiv.eq_symm_apply]
  obtain rfl : t' = t.submatrix id e.symm := by ext k i; simpa using ht k (e.symm i)
  rw [show S' = combinatoricsGraphDef_24 e S from CoreArithmeticNs170.Sub.ext fun x => by
    simp [hm, ha, -matrix_linear_eq_lem_10712, matrix_linear_eq_lem_7196, Equiv.comp_symm_eq]]
  exact d.matrix_linear_eq_of_matrix_lem_244 e (.refl ρ) hS t

theorem tendsto_card_eq_lem_8 (φ : ℝ) : Full (IsMultiplicativeSpectrumPoint.top A σ ρ) (matrixDef_846 σ ρ φ) := by
  classical
  exact .of_forall fun J => CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_8 (s := (IsExpLePred34 (σ.u J) (-φ))⁻¹ • 1)
    (by simp [matrixDef_846, (log_exp_abs_le_lem_12 _ _).ne'])
theorem tendsto_card_eq_lem_4 (φ : ℝ) :
    Tendsto (fun J => convex_measure_eq_lem_7024 d (IsMultiplicativeSpectrumPoint.top A σ ρ) (matrixDef_846 σ ρ φ) J / σ.u J) σ.𝒰
      (𝓝 (Fintype.card ρ * -φ)) := by
  classical
  refine ((tendsto_log_eq_lem_10 σ (-φ)).const_mul (Fintype.card ρ : ℝ)).congr fun J => ?_
  rw [convex_measure_eq_lem_7024, matrixDef_846, d.matrix_linear_eq_of_matrix_lem_562 convex_measure_eq_lem_3958 _ (log_exp_abs_le_lem_12 _ _).ne', d.matrix_eq_zero_lem_36 convex_measure_eq_lem_3958, CoreArithmeticNs170.Sub.matrix_eq_lem,
    card_eq_lem_38, abs_of_pos (by exact_mod_cast log_exp_abs_le_lem_12 _ _), zero_add, mul_div_assoc]
omit [Fintype ρ] in
theorem ConvexMeasureCalculusNs2.core_arithmetic_eq_lem_310 (t : X.AbelianHeightsNs14 ρ) (ϑ h_step_hyp_49074 : ℝ) :
    ConvexMeasureCalculusNs2 (h_step_hyp_49074 - ϑ) X (fun J => IsExpLePred34 (σ.u J) h_step_hyp_49074 • t J) X fun J => IsExpLePred34 (σ.u J) ϑ • t J := by
  refine .matrix_linear_prop_of_matrix_det_lem_2 (c := fun J => IsExpLePred34 (σ.u J) h_step_hyp_49074 * (IsExpLePred34 (σ.u J) ϑ)⁻¹)
    (sub_eq_add_neg h_step_hyp_49074 ϑ ▸ (abs_lt_lem_396 σ h_step_hyp_49074).mul (log_abs_le_lem_34 σ ϑ)) fun J => ?_
  rw [smul_smul, mul_assoc, inv_mul_cancel₀ (log_exp_abs_le_lem_12 _ _).ne', mul_one]
theorem convex_measure_eq_lem_836 (φ φ' : ℝ) :
    ConvexMeasureCalculusNs2 (φ - φ') (IsMultiplicativeSpectrumPoint.top A σ ρ) (matrixDef_846 σ ρ φ') (IsMultiplicativeSpectrumPoint.top A σ ρ) (matrixDef_846 σ ρ φ) := by
  classical
  exact (ConvexMeasureCalculusNs2.core_arithmetic_eq_lem_310 (X := IsMultiplicativeSpectrumPoint.top A σ ρ) (fun _ => 1) (-φ) (-φ')).mono (by linarith)
theorem TensorLiouvilleNs168.tendsto_eq_lem_446 {c : ℝ} (h : TensorLiouvilleNs168 σ c t) : ConvexMeasureCalculusNs2 0 X t (IsMultiplicativeSpectrumPoint.top A σ ρ) (matrixDef_846 σ ρ (-c)) := by
  classical
  refine ⟨fun J => (IsExpLePred34 (σ.u J) c)⁻¹ • t J, by simpa using TensorLiouvilleNs168.smul (log_abs_le_lem_34 σ c) h, ?_⟩
  exact .of_forall fun J x _ => ⟨submodule_iff_lem_4 _, by
    rw [convex_measure_eq_lem_6260, neg_neg, convex_measure_eq_lem_5700, smul_smul, mul_inv_cancel₀ (log_exp_abs_le_lem_12 _ _).ne', one_smul]⟩
theorem tendsto_eq_lem_628 {φ φ' : ℝ} (h : ConvexMeasureCalculusNs2 0 (IsMultiplicativeSpectrumPoint.top A σ ρ) (matrixDef_846 σ ρ φ) X t)
    (h' : ConvexMeasureCalculusNs2 0 X t (IsMultiplicativeSpectrumPoint.top A σ ρ) (matrixDef_846 σ ρ φ')) :
    Tendsto (fun J => convex_measure_eq_lem_7024 d X t J / σ.u J) σ.𝒰 (𝓝 (tendstoDef_26 σ.𝒰 fun J => convex_measure_eq_lem_7024 d X t J / σ.u J)) :=
  tendsto_eq_lem_368 (h.convex_measure_eq_lem_5796 d (tendsto_card_eq_lem_8 φ)) (h'.convex_measure_eq_lem_5796 d (h.coreArithmeticDef_8 (tendsto_card_eq_lem_8 φ)))
    (tendsto_card_eq_lem_4 d φ) (tendsto_card_eq_lem_4 d φ')
end ConvexMeasureNs328
end PlacedTensorLiouville

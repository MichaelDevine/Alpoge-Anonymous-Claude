module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCalculusMultiplicativeSpectrumP
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleProdEq2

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
  obtain ⟨g, -, h⟩ := h
  filter_upwards [h, full] with J h full
  refine top_le_iff.1 (full ▸ ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, (h x hx).1, (h x hx).2.symm⟩

theorem card_eq_lem_38 (A : MatrixLinearNs110) (ρ : Type) [Fintype ρ] : ConvexMeasureNs826.matrixLinearDef_900 (⊤ : A.M.Sub ρ) = Fintype.card ρ := by
  rw [ConvexMeasureNs826.card_eq_lem_38, A.mass, mul_one]

theorem ConvexMeasureCalculusNs2.card_eq_lem_282 (h : ConvexMeasureCalculusNs2 a X' t' X t) (full : Full X' t') :
    TensorLiouvilleNs120 σ (convex_measure_eq_lem_7024 d X' t') fun J => convex_measure_eq_lem_7024 d X t J + Fintype.card ρ * a * σ.u J := by
  have matrix_linear_iff_lem_466 := h.coreArithmeticDef_8 full
  obtain ⟨g, n, h⟩ := h
  refine .polynomial_rings_eq_lem_18 (K := Fintype.card ρ + 3) (by positivity) fun ε hε => ?_
  filter_upwards [h, full, matrix_linear_iff_lem_466, n ε hε, (X.card_eq_lem_318.add X'.card_eq_lem_318).log_le_lem_942 hε] with J h full matrix_linear_iff_lem_466 n coreArithmeticDef_2634
  have := d.prod_eq_lem_2 (X.word J) (X'.word J) (Real.exp_pos _) n (t := t J) (t' := t' J)
    (submodule_matrix_iff_lem_4.2 fun x hx => (h x hx).1)
    (fun x hx => by rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.submodule_iff_lem_2, matrix_eq_lem_788, core_arithmetic_eq_lem_24950, (h x hx).2, sub_self])
    (full.trans matrix_linear_iff_lem_466.symm)
  rw [matrix_linear_iff_lem_466, card_eq_lem_38, Real.log_exp] at this
  unfold convex_measure_eq_lem_7024
  linarith

theorem ConvexMeasureCalculusNs2.core_arithmetic_prop_of_tendsto_lem (h : ConvexMeasureCalculusNs2 a X' t' X t) (full : Full X' t') {x' x : ℝ}
    (h' : Tendsto (fun J => convex_measure_eq_lem_7024 d X' t' J / σ.u J) σ.𝒰 (𝓝 x'))
    (h'' : Tendsto (fun J => convex_measure_eq_lem_7024 d X t J / σ.u J) σ.𝒰 (𝓝 x)) : x' ≤ x + Fintype.card ρ * a :=
  (h.card_eq_lem_282 d full).core_arithmetic_prop_of_tendsto_lem h' (by simpa only [add_div] using h''.add (tendsto_log_eq_lem_24 σ _))

theorem ConvexMeasureCalculusNs2.convex_measure_eq_lem_5796 (h : ConvexMeasureCalculusNs2 0 X' t' X t) (full : Full X' t') : TensorLiouvilleNs120 σ (convex_measure_eq_lem_7024 d X' t') (convex_measure_eq_lem_7024 d X t) := by
  simpa only [mul_zero, zero_mul, add_zero] using h.card_eq_lem_282 d full

theorem convex_measure_eq_lem_3280 {s : X'.AbelianHeightsNs14 ρ'} (w : X'.AbelianHeightsNs14 ρ) (full : Full X t) (matrix_linear_iff_lem_466 : Full X' s) :
    TensorLiouvilleNs120 σ (fun J => convex_measure_eq_lem_7024 d X t J + convex_measure_eq_lem_7024 d X' s J) (convex_measure_eq_lem_7024 d (X.sum_eq_lem_52 X') fun J => fromBlocks (t J) (w J) 0 (s J)) := by
  intro ε hε
  filter_upwards [full, matrix_linear_iff_lem_466, (X.card_eq_lem_318.add X'.card_eq_lem_318).log_le_lem_942 hε] with J full matrix_linear_iff_lem_466 coreArithmeticDef_2634
  have := d.det_eq_lem_342 (X.word J) (X'.word J) (w J) full matrix_linear_iff_lem_466
  unfold convex_measure_eq_lem_7024
  linarith

theorem convex_measure_eq_of_matrix_lem_10 {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.ConvexMeasureNs104 S) {t : Matrix ρ ι ℚ} {t' : Matrix ρ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) : d.matrixDef_868 S' t' = d.matrixDef_868 S t := by
  have key : ∀ z : ι → A.M.W, arithmeticAction A.M.W (matrixDef_274 ℚ e) z = fun k => z (e.symm k) :=
    matrix_linear_eq_of_matrix_lem_370 e.symm _ (fun k => by simp [matrixDef_274]) fun k i h => by simp [matrixDef_274, ← Equiv.eq_symm_apply, h]
  have h₁ : S' = combinatoricsGraphDef_24 e S := submodule_iff_lem_212 fun x => (hm x).trans
    ⟨fun h => ⟨_, h, by simp [key]⟩, by rintro ⟨z, hz, rfl⟩; simpa [key, Function.comp_def] using hz⟩
  have h₂ : t' = t.submatrix (Equiv.refl ρ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.matrix_linear_eq_of_matrix_lem_244 e (Equiv.refl ρ) hS]

theorem tendsto_card_eq_lem_8 (φ : ℝ) : Full (IsMultiplicativeSpectrumPoint.top A σ ρ) (matrixDef_846 σ ρ φ) := .of_forall fun J => by
  classical
  rw [matrixDef_846, matrix_linear_eq_of_matrix_lem_842 (log_exp_abs_le_lem_12 _ _).ne'.isUnit, CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem tendsto_card_eq_lem_4 (φ : ℝ) :
    Tendsto (fun J => convex_measure_eq_lem_7024 d (IsMultiplicativeSpectrumPoint.top A σ ρ) (matrixDef_846 σ ρ φ) J / σ.u J) σ.𝒰 (𝓝 (Fintype.card ρ * -φ)) := by
  classical
  refine ((tendsto_log_eq_lem_10 σ (-φ)).const_mul _).congr fun J => ?_
  have pos := log_exp_abs_le_lem_12 (σ.u J) (-φ)
  rw [convex_measure_eq_lem_7024, matrixDef_846, d.matrix_linear_eq_of_matrix_lem_562 convex_measure_eq_lem_3958 _ pos.ne', d.matrix_eq_zero_lem_36 convex_measure_eq_lem_3958, CoreArithmeticNs170.Sub.matrix_eq_lem, card_eq_lem_38, zero_add,
    ← Rat.cast_abs, abs_of_pos pos, mul_div_assoc]

omit [Fintype ρ] in
theorem ConvexMeasureCalculusNs2.core_arithmetic_eq_lem_310 (t : X.AbelianHeightsNs14 ρ) (ϑ h_step_hyp_49074 : ℝ) :
    ConvexMeasureCalculusNs2 (h_step_hyp_49074 - ϑ) X (fun J => IsExpLePred34 (σ.u J) h_step_hyp_49074 • t J) X fun J => IsExpLePred34 (σ.u J) ϑ • t J :=
  .matrix_linear_prop_of_matrix_det_lem_2 ((abs_lt_lem_396 σ h_step_hyp_49074).mul (log_abs_le_lem_34 σ ϑ)) fun J => by
    rw [smul_smul, inv_mul_cancel_right₀ (log_exp_abs_le_lem_12 _ _).ne']

theorem convex_measure_eq_lem_836 (φ φ' : ℝ) : ConvexMeasureCalculusNs2 (φ - φ') (IsMultiplicativeSpectrumPoint.top A σ ρ) (matrixDef_846 σ ρ φ') (IsMultiplicativeSpectrumPoint.top A σ ρ) (matrixDef_846 σ ρ φ) := by
  classical
  exact (ConvexMeasureCalculusNs2.core_arithmetic_eq_lem_310 (X := IsMultiplicativeSpectrumPoint.top A σ ρ) (fun _ => 1) (-φ) (-φ')).mono (by linarith)

theorem TensorLiouvilleNs168.tendsto_eq_lem_446 {c : ℝ} (h : TensorLiouvilleNs168 σ c t) : ConvexMeasureCalculusNs2 0 X t (IsMultiplicativeSpectrumPoint.top A σ ρ) (matrixDef_846 σ ρ (-c)) := by
  refine ⟨_, (h.smul (log_abs_le_lem_34 σ (- -c))).mono (by linarith), .of_forall fun J x _ => ⟨submodule_iff_lem_4 _, ?_⟩⟩
  rw [convex_measure_eq_lem_6260, convex_measure_eq_lem_5700, smul_smul, mul_inv_cancel₀ (log_exp_abs_le_lem_12 _ _).ne', one_smul]

theorem tendsto_eq_lem_628 {φ φ' : ℝ} (h : ConvexMeasureCalculusNs2 0 (IsMultiplicativeSpectrumPoint.top A σ ρ) (matrixDef_846 σ ρ φ) X t)
    (h' : ConvexMeasureCalculusNs2 0 X t (IsMultiplicativeSpectrumPoint.top A σ ρ) (matrixDef_846 σ ρ φ')) :
    Tendsto (fun J => convex_measure_eq_lem_7024 d X t J / σ.u J) σ.𝒰 (𝓝 (tendstoDef_26 σ.𝒰 fun J => convex_measure_eq_lem_7024 d X t J / σ.u J)) :=
  tendsto_eq_lem_368 (h.convex_measure_eq_lem_5796 d (tendsto_card_eq_lem_8 φ)) (h'.convex_measure_eq_lem_5796 d (h.coreArithmeticDef_8 (tendsto_card_eq_lem_8 φ)))
    (tendsto_card_eq_lem_4 d φ) (tendsto_card_eq_lem_4 d φ')

end ConvexMeasureNs328
end PlacedTensorLiouville

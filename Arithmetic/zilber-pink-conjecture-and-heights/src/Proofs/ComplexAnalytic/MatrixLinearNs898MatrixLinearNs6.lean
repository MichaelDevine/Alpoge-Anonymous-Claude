import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs898Prime258
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428.MatrixLinearNs898
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
variable {G g r : ℕ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l m n : Type} {x : E}
def MatrixLinearNs6 (f : E → Matrix m n ℂ) (x : E) : Prop := ∀ i j, AnalyticAt ℝ (fun y => f y i j) x
theorem MatrixLinearNs6.mul [Fintype m] {f : E → Matrix l m ℂ} {k : E → Matrix m n ℂ} (h : MatrixLinearNs6 f x) (h' : MatrixLinearNs6 k x) :
    MatrixLinearNs6 (fun y => f y * k y) x := fun i j => by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun a _ => (h i a).mul (h' a j)
variable [Fintype n] [DecidableEq n] {f : E → Matrix n n ℂ}
theorem MatrixLinearNs6.det (h : MatrixLinearNs6 f x) : AnalyticAt ℝ (fun y => (f y).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem MatrixLinearNs6.core_arithmetic_eq_lem_90 (h : MatrixLinearNs6 f x) (h0 : (f x).det ≠ 0) : MatrixLinearNs6 (fun y => (f y)⁻¹) x := fun i j => by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply, smul_eq_mul]
  refine (h.det.inv h0).mul (MatrixLinearNs6.det (f := fun y => (f y).updateRow j (Pi.single i 1)) fun a b => ?_)
  simp only [updateRow_apply]
  split_ifs
  exacts [analyticAt_const, h a b]
theorem MatrixLinearNs6.matrix_linear_prop_of_mvpoly_poly_lem_16 (h : MatrixLinearNs6 f x) (φ : Matrix n n ℂ →ₗ[ℂ] ℂ) (c : Matrix n n ℂ) : AnalyticAt ℝ (fun y => φ (f y - c)) x :=
  (((LinearMap.toContinuousLinearMap (φ ∘ₗ (Matrix.ofLinearEquiv ℂ).toLinearMap)).restrictScalars ℝ).analyticAt _).comp
    (AnalyticAt.pi fun i => AnalyticAt.pi fun j => (h i j).sub (analyticAt_const (v := c i j)))
end

theorem cont_abs_eq_lem_18 (x : complexAnalyticDef_90 G) : MatrixLinearNs6 (fun y => matrixDef_106 (sym y)) x := by
  rintro (i | i) j
  · simp only [matrixDef_106, fromRows_apply_inl, matrix_linear_lt_lem_224]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : complexAnalyticDef_106 G => ℂ) _).analyticAt x
  · exact analyticAt_const (v := (1 : ArtinGaloisNs1088 G) i j)
theorem complex_analytic_eq_lem_1006 (val_fld_1812 : IsDetIffPred6) {x : complexAnalyticDef_90 (g + r)} (hx : sym x ∈ absDef_574 g r) : MatrixLinearNs6 (fun y => matrixLinearDef_1292 (sym y)) x := by
  have h : MatrixLinearNs6 (fun y : complexAnalyticDef_90 (g + r) => matrixLinearDef_1116 (sym y)) x := by
    rintro i (j | j)
    · exact cont_abs_eq_lem_18 x i j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp only [matrixLinearDef_1116, fromCols_apply_inr, of_apply, Fin.addCases_left, Fin.addCases_right]
      · exact AnalyticAt.comp (g := conjCLE) (conjCLE.analyticAt _) (cont_abs_eq_lem_18 x i (Fin.castAdd r j))
      · exact analyticAt_const
  have h' : MatrixLinearNs6 (fun _ : complexAnalyticDef_90 (g + r) => (fromBlocks (I • 1) 0 0 (-I • 1) : AbelianHeightsNs14 (g + r) ℂ)) x := fun _ _ => analyticAt_const
  unfold matrixLinearDef_1292
  exact MatrixLinearNs6.mul (MatrixLinearNs6.mul h h') (MatrixLinearNs6.core_arithmetic_eq_lem_90 h (val_fld_1812 g r _ hx).1)

theorem complex_analytic_eq_lem_542 : IsComplexAnalyticEqPred114 := by
  intro _ c2 val_fld_1812 _ g r 𝔩 T
  have k := Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (OptimalSubvarieties.core_arithmetic_le_lem 𝔩)
  refine ⟨fun d e _ _ h S Γ H ⟨polynomial_rings_lt_lem_158, σ, h1, h2⟩ q hq => ⟨H.mem q hq, (k _).1 fun φ hφ => ?_⟩,
    fun α Δ h1 h2 h3 u hu h4 t ht => ⟨h3 t ht, (k _).1 fun φ hφ => ?_⟩⟩
  · exact c2 _ d e h S Γ H.polynomial_rings_iff_lem_290 H.conn.2 (fun p => φ (matrixLinearDef_1292 (sym p.2.1) - matrixLinearDef_1292 T)) (fun p hp =>
      AnalyticAt.comp (f := fun p : WittSubspaceNs134 (g + r) d e => p.2.1) ((complex_analytic_eq_lem_1006 val_fld_1812 (H.mem p hp)).matrix_linear_prop_of_mvpoly_poly_lem_16 φ _)
        (analyticAt_fst.comp analyticAt_snd)) ⟨polynomial_rings_lt_lem_158, σ, h1, h2.mono fun w hw => ⟨hw.1, (k _).2 hw.2.2 φ hφ⟩⟩ q hq
  · exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ) (f := fun t => φ (matrixLinearDef_1292 (sym (α t)) - matrixLinearDef_1292 T))
      (fun s hs => ((complex_analytic_eq_lem_1006 val_fld_1812 (h3 s hs)).matrix_linear_prop_of_mvpoly_poly_lem_16 φ _).comp (h2 s hs).restrictScalars) h1 hu
      (h4.mono fun s hs => (k _).2 hs.2 φ hφ) ht

theorem artinGaloisDef_26 (T T' : ArtinGaloisNs1088 G) : matrixDef_792 T * matrixDef_106 T' = T' - T := by
  rw [matrixDef_792, matrixDef_106, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one, sub_eq_add_neg]
theorem complex_analytic_eq_of_det_lem_4 {T : ArtinGaloisNs1088 (g + r)} (h : (matrixLinearDef_1116 T).det ≠ 0) : matrixDef_792 T * matrixLinearDef_1292 T = -I • matrixDef_792 T := by
  have e : matrixDef_792 T * matrixLinearDef_1116 T * (fromBlocks (I • 1) 0 0 (-I • 1) : AbelianHeightsNs14 (g + r) ℂ) = -I • (matrixDef_792 T * matrixLinearDef_1116 T) := by
    rw [matrixLinearDef_1116, mul_fromCols, artinGaloisDef_26, sub_self, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp
  rw [matrixLinearDef_1292, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ h.isUnit]

theorem complex_analytic_eq_lem_680 : IsComplexAnalyticEqPred132 := by
  intro _ val_fld_1812 _ g r 𝔩 α hα h
  have h0 := h.self_of_nhds.1
  have hs : Continuous (sym : complexAnalyticDef_90 (g + r) → _) := continuous_matrix fun i j => by
    simp only [matrix_linear_lt_lem_224]; exact continuous_apply _
  have t1 := (hs.tendsto _).comp (hasDerivAt_iff_tendsto_slope_zero.1 hα.differentiableAt.hasDerivAt)
  have t2 : Tendsto (fun t => matrixLinearDef_1292 (sym (α t))) (𝓝[≠] 0) (𝓝 (matrixLinearDef_1292 (sym (α 0)))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      (complex_analytic_eq_lem_1006 val_fld_1812 h0 i j).continuousAt.tendsto.comp hα.continuousAt)
  have hc : Continuous fun p : AbelianHeightsNs14 (g + r) ℂ × ArtinGaloisNs1088 (g + r) => (2 * I) • p.2 -
      matrixDef_792 (sym (α 0)) * (p.1 - matrixLinearDef_1292 (sym (α 0))) * (fromRows (1 : ArtinGaloisNs1088 (g + r)) (0 : ArtinGaloisNs1088 (g + r)) * p.2) := by
    have c1 : Continuous fun p : AbelianHeightsNs14 (g + r) ℂ × ArtinGaloisNs1088 (g + r) => (2 * I) • p.2 := continuous_snd.const_smul (2 * I)
    have c2 : Continuous fun p : AbelianHeightsNs14 (g + r) ℂ × ArtinGaloisNs1088 (g + r) => p.1 - matrixLinearDef_1292 (sym (α 0)) := continuous_fst.sub continuous_const
    exact c1.sub (((continuous_const (y := matrixDef_792 (sym (α 0)))).matrix_mul c2).matrix_mul
      ((continuous_const (y := fromRows (1 : ArtinGaloisNs1088 (g + r)) (0 : ArtinGaloisNs1088 (g + r)))).matrix_mul continuous_snd))
  have := (submodule_abs_mem_lem_20 𝔩 (sym (α 0))).closed_of_finiteDimensional.mem_of_tendsto ((hc.tendsto _).comp (t2.prodMk_nhds t1)) (by
    filter_upwards [nhdsWithin_le_nhds h] with t ht
    have a1 : matrixDef_792 (sym (α 0)) * (matrixLinearDef_1292 (sym (α t)) - matrixLinearDef_1292 (sym (α 0))) * matrixDef_106 (sym (α 0)) ∈ submodule_abs_mem_lem_20 𝔩 (sym (α 0)) := by
      refine Submodule.span_induction (p := fun A _ => matrixDef_792 (sym (α 0)) * A * matrixDef_106 (sym (α 0)) ∈ submodule_abs_mem_lem_20 𝔩 (sym (α 0)))
        ?_ (by simp) (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) ht.2
      · rintro _ ⟨A, hA, rfl⟩; exact Submodule.subset_span ⟨A, hA, rfl⟩
      · rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem ha hb
      · rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c ha
    have a2 : matrixLinearDef_1292 (sym (α t)) * matrixDef_106 (sym (α t)) = I • matrixDef_106 (sym (α t)) := (((val_fld_1812 g r _ ht.1).2.1 _).2 rfl).1
    have a3 : sym (t⁻¹ • (α (0 + t) - α 0)) = t⁻¹ • (sym (α t) - sym (α 0)) := by ext i j; simp [matrix_linear_lt_lem_224]
    have polynomial_rings_le_lem_1128 : fromRows (1 : ArtinGaloisNs1088 (g + r)) (0 : ArtinGaloisNs1088 (g + r)) * (sym (α t) - sym (α 0)) = matrixDef_106 (sym (α t)) - matrixDef_106 (sym (α 0)) := by
      rw [fromRows_mul]; ext (i | i) j <;> simp [matrixDef_106]
    have polynomial_rings_le_lem_1056 : matrixDef_792 (sym (α 0)) * (matrixLinearDef_1292 (sym (α t)) - matrixLinearDef_1292 (sym (α 0))) * matrixDef_106 (sym (α t)) = (2 * I) • (sym (α t) - sym (α 0)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, a2, complex_analytic_eq_of_det_lem_4 (val_fld_1812 g r _ h0).1, Matrix.mul_smul, Matrix.smul_mul, artinGaloisDef_26]
      module
    simp only [Function.comp_apply]
    rw [a3, Matrix.mul_smul, Matrix.mul_smul, polynomial_rings_le_lem_1128, Matrix.mul_sub _ (matrixDef_106 _), polynomial_rings_le_lem_1056, smul_comm (2 * I), ← smul_sub, sub_sub_cancel]
    exact Submodule.smul_mem _ _ a1)
  simp only [sub_self, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at this
  exact (Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero I_ne_zero)).1 this

end OptimalSubvarieties.MatrixLinearNs1428.MatrixLinearNs898

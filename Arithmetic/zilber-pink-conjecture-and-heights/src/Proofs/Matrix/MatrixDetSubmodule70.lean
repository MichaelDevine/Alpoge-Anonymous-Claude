import Mathlib
import Proofs.Matrix.MatrixDetTrace32
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475.aux_sym_3340
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
variable {G g r : ℕ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l m n : Type} {x : E}
def AuxNs31 (f : E → Matrix m n ℂ) (x : E) : Prop := ∀ i j, AnalyticAt ℝ (fun y => f y i j) x
theorem AuxNs31.mul [Fintype m] {f : E → Matrix l m ℂ} {k : E → Matrix m n ℂ} (h : AuxNs31 f x) (h' : AuxNs31 k x) :
    AuxNs31 (fun y => f y * k y) x := fun i j => by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun a _ => (h i a).mul (h' a j)
variable [Fintype n] [DecidableEq n] {f : E → Matrix n n ℂ}
theorem AuxNs31.det (h : AuxNs31 f x) : AnalyticAt ℝ (fun y => (f y).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem AuxNs31.aux_decl_130 (h : AuxNs31 f x) (h0 : (f x).det ≠ 0) : AuxNs31 (fun y => (f y)⁻¹) x := fun i j => by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply, smul_eq_mul]
  refine (h.det.inv h0).mul (AuxNs31.det (f := fun y => (f y).updateRow j (Pi.single i 1)) fun a b => ?_)
  simp only [updateRow_apply]
  split_ifs
  exacts [analyticAt_const, h a b]
theorem AuxNs31.aux_sym_378 (h : AuxNs31 f x) (φ : Matrix n n ℂ →ₗ[ℂ] ℂ) (c : Matrix n n ℂ) : AnalyticAt ℝ (fun y => φ (f y - c)) x :=
  (((LinearMap.toContinuousLinearMap (φ ∘ₗ (Matrix.ofLinearEquiv ℂ).toLinearMap)).restrictScalars ℝ).analyticAt _).comp
    (AnalyticAt.pi fun i => AnalyticAt.pi fun j => (h i j).sub (analyticAt_const (v := c i j)))
end

theorem aux_lem_25111 (x : complexDef_360 G) : AuxNs31 (fun y => aux_sym_1179 (sym y)) x := by
  rintro (i | i) j
  · simp only [aux_sym_1179, fromRows_apply_inl, aux_eq_lem_7784]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : aux_sym_6959 G => ℂ) _).analyticAt x
  · exact analyticAt_const (v := (1 : aux_sym_3628 G) i j)
theorem aux_lem_32346 (aux_sym_3185 : auxDef_11251) {x : complexDef_360 (g + r)} (hx : sym x ∈ aux_sym_10858 g r) : AuxNs31 (fun y => aux_sym_8744 (sym y)) x := by
  have h : AuxNs31 (fun y : complexDef_360 (g + r) => aux_sym_7649 (sym y)) x := by
    rintro i (j | j)
    · exact aux_lem_25111 x i j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp only [aux_sym_7649, fromCols_apply_inr, of_apply, Fin.addCases_left, Fin.addCases_right]
      · exact AnalyticAt.comp (g := conjCLE) (conjCLE.analyticAt _) (aux_lem_25111 x i (Fin.castAdd r j))
      · exact analyticAt_const
  have h' : AuxNs31 (fun _ : complexDef_360 (g + r) => (fromBlocks (I • 1) 0 0 (-I • 1) : AuxNs196 (g + r) ℂ)) x := fun _ _ => analyticAt_const
  unfold aux_sym_8744
  exact AuxNs31.mul (AuxNs31.mul h h') (AuxNs31.aux_decl_130 h (aux_sym_3185 g r _ hx).1)

theorem aux_lem_17586 : auxDef_4417 := by
  intro _ c2 aux_sym_3185 _ g r 𝔩 T
  have k := Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (aux_sym_2832.aux_sym_13 𝔩)
  refine ⟨fun d e _ _ h S Γ H ⟨aux_sym_6643, σ, h1, h2⟩ q hq => ⟨H.mem q hq, (k _).1 fun φ hφ => ?_⟩,
    fun α Δ h1 h2 h3 u hu h4 t ht => ⟨h3 t ht, (k _).1 fun φ hφ => ?_⟩⟩
  · exact c2 _ d e h S Γ H.aux_sym_5928 H.conn.2 (fun p => φ (aux_sym_8744 (sym p.2.1) - aux_sym_8744 T)) (fun p hp =>
      AnalyticAt.comp (f := fun p : aux_sym_953 (g + r) d e => p.2.1) ((aux_lem_32346 aux_sym_3185 (H.mem p hp)).aux_sym_378 φ _)
        (analyticAt_fst.comp analyticAt_snd)) ⟨aux_sym_6643, σ, h1, h2.mono fun w hw => ⟨hw.1, (k _).2 hw.2.2 φ hφ⟩⟩ q hq
  · exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ) (f := fun t => φ (aux_sym_8744 (sym (α t)) - aux_sym_8744 T))
      (fun s hs => ((aux_lem_32346 aux_sym_3185 (h3 s hs)).aux_sym_378 φ _).comp (h2 s hs).restrictScalars) h1 hu
      (h4.mono fun s hs => (k _).2 hs.2 φ hφ) ht

theorem aux_sym_165 (T T' : aux_sym_3628 G) : aux_sym_9036 T * aux_sym_1179 T' = T' - T := by
  rw [aux_sym_9036, aux_sym_1179, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one, sub_eq_add_neg]
theorem eq_of_det_lem_15 {T : aux_sym_3628 (g + r)} (h : (aux_sym_7649 T).det ≠ 0) : aux_sym_9036 T * aux_sym_8744 T = -I • aux_sym_9036 T := by
  have e : aux_sym_9036 T * aux_sym_7649 T * (fromBlocks (I • 1) 0 0 (-I • 1) : AuxNs196 (g + r) ℂ) = -I • (aux_sym_9036 T * aux_sym_7649 T) := by
    rw [aux_sym_7649, mul_fromCols, aux_sym_165, sub_self, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp
  rw [aux_sym_8744, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ h.isUnit]

theorem aux_lem_22103 : auxDef_5495 := by
  intro _ aux_sym_3185 _ g r 𝔩 α hα h
  have h0 := h.self_of_nhds.1
  have hs : Continuous (sym : complexDef_360 (g + r) → _) := continuous_matrix fun i j => by
    simp only [aux_eq_lem_7784]; exact continuous_apply _
  have t1 := (hs.tendsto _).comp (hasDerivAt_iff_tendsto_slope_zero.1 hα.differentiableAt.hasDerivAt)
  have t2 : Tendsto (fun t => aux_sym_8744 (sym (α t))) (𝓝[≠] 0) (𝓝 (aux_sym_8744 (sym (α 0)))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      (aux_lem_32346 aux_sym_3185 h0 i j).continuousAt.tendsto.comp hα.continuousAt)
  have hc : Continuous fun p : AuxNs196 (g + r) ℂ × aux_sym_3628 (g + r) => (2 * I) • p.2 -
      aux_sym_9036 (sym (α 0)) * (p.1 - aux_sym_8744 (sym (α 0))) * (fromRows (1 : aux_sym_3628 (g + r)) (0 : aux_sym_3628 (g + r)) * p.2) := by
    have c1 : Continuous fun p : AuxNs196 (g + r) ℂ × aux_sym_3628 (g + r) => (2 * I) • p.2 := continuous_snd.const_smul (2 * I)
    have c2 : Continuous fun p : AuxNs196 (g + r) ℂ × aux_sym_3628 (g + r) => p.1 - aux_sym_8744 (sym (α 0)) := continuous_fst.sub continuous_const
    exact c1.sub (((continuous_const (y := aux_sym_9036 (sym (α 0)))).matrix_mul c2).matrix_mul
      ((continuous_const (y := fromRows (1 : aux_sym_3628 (g + r)) (0 : aux_sym_3628 (g + r)))).matrix_mul continuous_snd))
  have := (aux_sym_5617 𝔩 (sym (α 0))).closed_of_finiteDimensional.mem_of_tendsto ((hc.tendsto _).comp (t2.prodMk_nhds t1)) (by
    filter_upwards [nhdsWithin_le_nhds h] with t ht
    have a1 : aux_sym_9036 (sym (α 0)) * (aux_sym_8744 (sym (α t)) - aux_sym_8744 (sym (α 0))) * aux_sym_1179 (sym (α 0)) ∈ aux_sym_5617 𝔩 (sym (α 0)) := by
      refine Submodule.span_induction (p := fun A _ => aux_sym_9036 (sym (α 0)) * A * aux_sym_1179 (sym (α 0)) ∈ aux_sym_5617 𝔩 (sym (α 0)))
        ?_ (by simp) (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) ht.2
      · rintro _ ⟨A, hA, rfl⟩; exact Submodule.subset_span ⟨A, hA, rfl⟩
      · rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem ha hb
      · rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c ha
    have a2 : aux_sym_8744 (sym (α t)) * aux_sym_1179 (sym (α t)) = I • aux_sym_1179 (sym (α t)) := (((aux_sym_3185 g r _ ht.1).2.1 _).2 rfl).1
    have a3 : sym (t⁻¹ • (α (0 + t) - α 0)) = t⁻¹ • (sym (α t) - sym (α 0)) := by ext i j; simp [aux_eq_lem_7784]
    have aux_sym_6438 : fromRows (1 : aux_sym_3628 (g + r)) (0 : aux_sym_3628 (g + r)) * (sym (α t) - sym (α 0)) = aux_sym_1179 (sym (α t)) - aux_sym_1179 (sym (α 0)) := by
      rw [fromRows_mul]; ext (i | i) j <;> simp [aux_sym_1179]
    have aux_sym_6135 : aux_sym_9036 (sym (α 0)) * (aux_sym_8744 (sym (α t)) - aux_sym_8744 (sym (α 0))) * aux_sym_1179 (sym (α t)) = (2 * I) • (sym (α t) - sym (α 0)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, a2, eq_of_det_lem_15 (aux_sym_3185 g r _ h0).1, Matrix.mul_smul, Matrix.smul_mul, aux_sym_165]
      module
    simp only [Function.comp_apply]
    rw [a3, Matrix.mul_smul, Matrix.mul_smul, aux_sym_6438, Matrix.mul_sub _ (aux_sym_1179 _), aux_sym_6135, smul_comm (2 * I), ← smul_sub, sub_sub_cancel]
    exact Submodule.smul_mem _ _ a1)
  simp only [sub_self, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at this
  exact (Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero I_ne_zero)).1 this

end aux_sym_2832.aux_sym_5475.aux_sym_3340

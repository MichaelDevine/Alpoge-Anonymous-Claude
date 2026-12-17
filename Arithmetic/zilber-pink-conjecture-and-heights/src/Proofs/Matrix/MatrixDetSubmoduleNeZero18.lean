import Proofs.Matrix.MatrixTraceLinearMapEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.Ab
open Matrix Complex Filter Topology Metric aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P
open aux_sym_6671.aux_sym_298 (AuxStruct68)

theorem aux_sym_357 {κ : Type} [Fintype κ] {m : ℕ} (A : κ → Fin m → ℂ) (h : ∀ w, (∀ i, A i ⬝ᵥ w = 0) → w = 0) :
    ∃ I : Fin m → κ, (of fun i => A (I i)).det ≠ 0 := by
  obtain ⟨ι, a, ha, sp, li⟩ := exists_linearIndependent' ℂ A
  have := Fintype.ofInjective a ha
  have r : Fintype.card ι = m := by
    rw [← finrank_span_eq_card li, sp]
    exact (rank_eq_finrank_span_row (of A)).symm.trans ((LinearMap.finrank_range_of_inj (f := (of A).mulVecLin)
      (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun w e => h w (congrFun e)))).trans (Module.finrank_fin_fun ℂ))
  let e := (Fintype.equivFinOfCardEq r).symm
  exact ⟨a ∘ e, ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := of fun i => A (a (e i)))).1
    (li.comp e e.injective))).ne_zero⟩

theorem aux_lem_7321 {N : ℕ} : aux_sym_13 (⊤ : aux_sym_5898 N) = ⊤ := eq_top_iff.2 fun v _ => pi_eq_sum_univ' v ▸ sum_mem fun i _ =>
  Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by
    simp [aux_sym_135, aux_sym_8218, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]⟩)

theorem aux_sym_7368 (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (aux_sym_10256 : F.aux_sym_3740) : auxDef_628 := fun D M κ _ θ 𝒯 _ _ b c y hy => by
  obtain ⟨G, g1, g2⟩ := aux_sym_53 c hc ce hy
  refine ⟨?_, aux_sym_357 (fun i => Fin.cons (θ y i) fun p => fderiv ℂ (fun v => θ (c.pt v) i) (c.cd y) (Pi.single p 1)) fun w h => ?_⟩
  · rw [← (aux_sym_10256 D ⊤ y ⟨hy, fun _ _ _ _ => trivial, fun _ _ => L.aux_lem_29828⟩).2.2.2.2.2.2.1, AuxStruct54.slice, aux_lem_7321, top_inf_eq]
    exact le_antisymm ((show c.N = (G * (D.pm y * c.B)).rank by rw [g1, rank_one, Fintype.card_fin]).trans_le
      ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _)))
      (((congrArg rank g2).symm.trans_le (rank_mul_le_left _ _)).trans (rank_le_width _))
  obtain ⟨m1, aux_sym_1112, -⟩ := c.bij.2 y hy
  have h' : ∀ i, fderiv ℂ (fun v => θ (c.pt v) i) (c.cd y) (Fin.tail w) = -(θ y i * w 0) := fun i => by
    have := h i
    rw [dotProduct, Fin.sum_univ_succ] at this
    rw [pi_eq_sum_univ' (Fin.tail w), map_sum]
    exact (Finset.sum_congr rfl fun p _ => (map_smul _ _ _).trans (mul_comm _ _)).trans (eq_neg_of_add_eq_zero_right this)
  suffices t : Fin.tail w = 0 by
    obtain ⟨i, e⟩ := Function.ne_iff.1 (b.model.ne y hy)
    have := h' i
    rw [t, map_zero, zero_eq_neg] at this
    exact funext (Fin.cases ((mul_eq_zero.1 this).resolve_left e) (congrFun t))
  generalize Fin.tail w = t at h'
  generalize c.cd y = v at h' m1 aux_sym_1112
  subst aux_sym_1112
  by_contra t0
  obtain ⟨r, aux_sym_6612, s⟩ := Metric.mem_nhds_iff.1 ((Continuous.tendsto' (f := fun s : ℂ => v + s • t) (by fun_prop) 0 v
    (by simp)).eventually (c.op.1.mem_nhds m1))
  have m : ∀ x ∈ ball (0 : ℂ) 1, v + x • (r : ℂ) • t ∈ c.Ω := fun x hx => by
    rw [smul_smul]
    refine s (mem_ball_zero_iff.2 ?_)
    rw [norm_mul, norm_real, Real.norm_of_nonneg aux_sym_6612.le]
    exact mul_lt_of_lt_one_left aux_sym_6612 (mem_ball_zero_iff.1 hx)
  have u0 : (r : ℂ) • t ≠ 0 := smul_ne_zero (ofReal_ne_zero.2 aux_sym_6612.ne') t0
  have h'' : ∀ i, fderiv ℂ (fun v => θ (c.pt v) i) v ((r : ℂ) • t) = -(r * w 0) * θ (c.pt v) i := fun i => by
    rw [map_smul, h', smul_eq_mul]; ring
  generalize (r : ℂ) • t = u at m u0 h''
  have dl : ∀ x, HasDerivAt (fun x : ℂ => v + x • u) u x := fun x => by
    simpa using ((hasDerivAt_id x).smul_const u).const_add v
  have aux_sym_7769 : ∀ i, ∀ x ∈ ball (0 : ℂ) 1, HasDerivAt (fun x : ℂ => D.co D.y₀ (c.pt (v + x • u)) i) ((c.B *ᵥ u) i) x := fun i x hx =>
    ((hasDerivAt_pi.1 (c.B.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (dl x))) i).congr_of_eventuallyEq
      ((isOpen_ball.eventually_mem hx).mono fun z hz => congrFun (aux_sym_298.aux_sym_3719.aux_lem_31147 c (m z hz)) i)
  have z : v + (0 : ℂ) • u = v := by simp
  have hf : (2⁻¹ : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_inv, Complex.norm_two]; norm_num
  refine u0 (c.op.2.2.2.1 ((funext fun i => (aux_sym_7769 i 0 (mem_ball_self one_pos)).deriv.symm.trans
    (b.aux_sym_8220 (fun x => c.pt (v + x • u)) ⟨fun i x hx => (aux_sym_7769 i x hx).differentiableAt.differentiableWithinAt,
      fun x hx => (c.bij.1 _ (m x hx)).1, 2⁻¹, hf, fun e => ?_⟩ (-(r * w 0)) (fun j => ?_) i)).trans (mulVec_zero _).symm))
  · have := congrArg c.cd e
    simp only [z, (c.bij.1 _ (m _ hf)).2, (c.bij.1 _ m1).2] at this
    exact smul_ne_zero (inv_ne_zero two_ne_zero) u0 (add_eq_left.1 this)
  · simp only [z, ← h'']
    exact ((((aux_sym_8271 c).1 (b.aux_sym_5811 j).1).differentiableAt (c.op.1.mem_nhds m1)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (dl 0) z.symm).deriv

end aux_sym_6671.aux_sym_2902.Ab

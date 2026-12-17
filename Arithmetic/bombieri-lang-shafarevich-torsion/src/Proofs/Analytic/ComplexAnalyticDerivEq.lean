import Proofs.MvPolynomial.MvpolyMatrixDet30

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace aux_sym_7646.aux_sym_8701
namespace aux_sym_6276
variable {n : ℕ} {A X Y : E n →L[ℝ] E n}
theorem aux_eq_lem_1993 (X : E n →L[ℝ] E n) (v : E n) : aux_sym_19 X v = (1 / 2 : ℝ) • (X v + I • X (I • v)) := rfl
theorem aux_eq_lem_13516 (X Y : E n →L[ℝ] E n) : aux_sym_19 (X - Y) = aux_sym_19 X - aux_sym_19 Y := ContinuousLinearMap.ext fun v => by
  simp only [aux_eq_lem_1993, ContinuousLinearMap.sub_apply, smul_sub, smul_add]
  abel
theorem aux_eq_lem_16191 (X Y : E n →L[ℝ] E n) : aux_sym_19 (X + Y) = aux_sym_19 X + aux_sym_19 Y := ContinuousLinearMap.ext fun v => by
  simp only [aux_eq_lem_1993, ContinuousLinearMap.add_apply, smul_add]
  abel
theorem aux_lem_17549 (h : auxDef_5531 A) : aux_sym_19 A = 0 := ContinuousLinearMap.ext fun v => by
  rw [aux_eq_lem_1993, h v, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel, smul_zero, ContinuousLinearMap.zero_apply]
theorem aux_eq_lem_5789 (h : auxDef_5531 A) (X : E n →L[ℝ] E n) : aux_sym_19 (A ∘L X) = A ∘L aux_sym_19 X := ContinuousLinearMap.ext fun v => by
  simp only [aux_eq_lem_1993, ContinuousLinearMap.comp_apply, map_smul, map_add, h _]
theorem aux_lem_3363 {f : E n → E n} {y : E n} (h : DifferentiableAt ℂ f y) : auxDef_5531 (fderiv ℝ f y) := fun v => by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact (fderiv ℂ f y).map_smul I v
theorem aux_sym_216 {τ W W' : E n → E n} {y : E n} (a : AnalyticAt ℂ τ y) (w : DifferentiableAt ℝ W y) (w' : DifferentiableAt ℝ W' (τ y))
    (h : DifferentiableAt ℂ (fun y => W' (τ y) - fderiv ℝ τ y (W y)) y) : aux_sym_19 (fderiv ℝ W' (τ y) ∘L fderiv ℝ τ y) = fderiv ℝ τ y ∘L aux_sym_19 (fderiv ℝ W y) := by
  have e : fderiv ℝ τ =ᶠ[𝓝 y] ContinuousLinearMap.restrictScalarsL ℂ (E n) (E n) ℝ ℝ ∘ fderiv ℂ τ :=
    a.eventually_analyticAt.mono fun z b => (b.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
  have d := ((ContinuousLinearMap.restrictScalarsL ℂ (E n) (E n) ℝ ℝ).hasFDerivAt.comp y (a.fderiv.differentiableAt.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq e
  have g := (w'.hasFDerivAt.comp y (a.differentiableAt.restrictScalars ℝ).hasFDerivAt).fun_sub (d.clm_apply w.hasFDerivAt)
  have z := aux_lem_17549 (aux_lem_3363 h)
  rw [show fderiv ℝ (fun y => W' (τ y) - fderiv ℝ τ y (W y)) y = _ from g.fderiv, aux_eq_lem_13516, aux_eq_lem_16191, aux_eq_lem_5789 (aux_lem_3363 a.differentiableAt), sub_eq_zero] at z
  rw [z, aux_lem_17549 (A := ContinuousLinearMap.flip _ _), add_zero]
  intro v
  show fderiv ℂ (fderiv ℂ τ) y (I • v) (W y) = I • fderiv ℂ (fderiv ℂ τ) y v (W y)
  rw [map_smul, ContinuousLinearMap.smul_apply]
variable {M : Type} [TopologicalSpace M] {c c' c'' : AuxStruct121 n M} {x : M}
theorem ev (m : x ∈ c.source) (m' : x ∈ c'.source) : ∀ᶠ y in 𝓝 (c x), y ∈ c.target ∧ c.symm y ∈ c'.source :=
  Eventually.and (c.open_target.mem_nhds (c.map_source m)) ((c.tendsto_symm m).eventually (c'.open_source.mem_nhds m'))
theorem aux_sym_9211 (m : x ∈ c.source) (m' : x ∈ c'.source) (c'' : AuxStruct121 n M) : c'' ∘ c.symm =ᶠ[𝓝 (c x)] (c'' ∘ c'.symm) ∘ c' ∘ c.symm :=
  (ev m m').mono fun _ h => congrArg c'' (c'.left_inv h.2).symm
theorem aux_sym_5931 (m : x ∈ c.source) (c' : AuxStruct121 n M) : (c' ∘ c.symm) (c x) = c' x := congrArg c' (c.left_inv m)
theorem aux_eq_lem_780 (m : x ∈ c.source) : aux_sym_79 c c (c x) = .id ℝ _ :=
  (EventuallyEq.fderiv_eq (f := id) (c.eventually_right_inverse' m)).trans fderiv_id
variable [ChartedSpace (E n) M]
theorem aux_sym_3635 (h : complexDerivDef_28 c) (h' : complexDerivDef_28 c') (m : x ∈ c.source) (m' : x ∈ c'.source) : DifferentiableAt ℂ (c' ∘ c.symm) (c x) :=
  (DifferentiableAt.comp (c x) ((aux_sym_5931 m _).symm ▸ (h' x x ⟨m', mem_chart_source _ x⟩).2) (h x x ⟨m, mem_chart_source _ x⟩).1).congr_of_eventuallyEq
    (aux_sym_9211 m (mem_chart_source _ x) c')
theorem aux_sym_5811 (h : complexDerivDef_28 c) (h' : complexDerivDef_28 c') (m : x ∈ c.source) (m' : x ∈ c'.source) : complexEventuallyNhdsDef_25 (c' ∘ c.symm) (c x) := (ev m m').mono fun y p => by
  have := aux_sym_3635 h h' (c.map_target p.1) p.2
  rwa [c.right_inv p.1] at this
theorem aux_decl_49 (h : complexDerivDef_28 c) (h' : complexDerivDef_28 c') (h'' : complexDerivDef_28 c'') (m : x ∈ c.source) (m' : x ∈ c'.source) (m'' : x ∈ c''.source) :
    aux_sym_79 c' c'' (c' x) ∘L aux_sym_79 c c' (c x) = aux_sym_79 c c'' (c x) := by
  rw [aux_sym_79, aux_sym_79, aux_sym_79, (aux_sym_9211 m m' c'').fderiv_eq, fderiv_comp (c x) ((aux_sym_5931 m c').symm ▸ (aux_sym_3635 h' h'' m' m'').restrictScalars ℝ) ((aux_sym_3635 h h' m m').restrictScalars ℝ), aux_sym_5931 m]
theorem aux_sym_6979 (p : complexDerivDef_28 (chartAt (E n) x)) (h : complexDerivDef_28 c) (h' : complexDerivDef_28 c') (m : x ∈ c.source) (m' : x ∈ c'.source) : auxDef_3953 c (c x) ∘L toP c' (c' x) = aux_sym_79 c' c (c' x) := by
  rw [auxDef_3953, toP, c.left_inv m, c'.left_inv m', aux_decl_49 h' p h m' (mem_chart_source _ x) m]

theorem _root_.aux_sym_7646.aux_sym_8701.aux_lem_22642 : complexAnalyticNormDef → auxDef_266 := by
  intro aux_sym_5420 n Z 𝓦 H
  refine ⟨fun h => ?_, fun h μ μ' ex => ?_⟩
  · have : ∀ x, ∃ (c' : AuxStruct121 n Z.M) (W' : E n → E n), ∀ c W, 𝓦 c W x → 𝓦 c' W' x := fun x => by
      by_cases q : ∃ c W, 𝓦 c W x
      · obtain ⟨c, W, q⟩ := q
        exact ⟨c, W, fun _ _ _ => q⟩
      · exact ⟨chartAt _ x, 0, fun c W r => absurd ⟨c, W, r⟩ q⟩
    choose k V hk using this
    refine ⟨fun x => toP (k x) (k x x) ∘L fderiv ℝ (V x) (k x x) ∘L auxDef_3953 (k x) (k x x), fun c W x q => ?_⟩
    obtain ⟨p, m, e⟩ := H c W x q
    refine ⟨p, m, (e.and (ev m m)).mono fun y ⟨⟨s, q⟩, t, m₀⟩ => ⟨s, ?_⟩⟩
    obtain ⟨z, m, rfl⟩ : ∃ z ∈ c.source, c z = y := ⟨_, m₀, c.right_inv t⟩
    rw [c.left_inv m] at q
    obtain ⟨p', m', e'⟩ := H _ _ z (hk z c W q)
    have r := aux_sym_216 (aux_sym_5420 n _ _ _ (aux_sym_5811 p p' m m')) (s.differentiableAt (by simp)) ((aux_sym_5931 m (k z)).symm ▸ e'.self_of_nhds.1.differentiableAt (by simp))
      (h c W _ _ z q (hk z c W q)).self_of_nhds
    rw [aux_sym_5931 m] at r
    have u : auxDef_3530 (fun x => toP (k x) (k x x) ∘L fderiv ℝ (V x) (k x x) ∘L auxDef_3953 (k x) (k x x)) c (c z) = aux_sym_79 (k z) c (k z z) ∘L fderiv ℝ (V z) (k z z) ∘L aux_sym_79 c (k z) (c z) := by
      rw [auxDef_3530, c.left_inv m, ← aux_sym_6979 (Z.aux_sym_5811 z) p p' m m', ← aux_sym_6979 (Z.aux_sym_5811 z) p' p m' m]
      rfl
    rw [u, aux_eq_lem_5789 (A := aux_sym_79 _ _ _) (aux_lem_3363 (aux_sym_3635 p' p m' m)), show aux_sym_19 (_ ∘L aux_sym_79 c (k z) (c z)) = aux_sym_79 c (k z) (c z) ∘L _ from r, ← ContinuousLinearMap.comp_assoc,
      aux_decl_49 p p' p m m' m, aux_eq_lem_780 m, ContinuousLinearMap.id_comp]
  · choose k V V' l l' q using ex
    refine ⟨fun x => toP (k x) (k x x) ((V x - V' x) (k x x)), fun x => ⟨k x, (l x).1, (l x).2.1, ?_⟩⟩
    have e : auxDef_14233 (fun x => toP (k x) (k x x) ((V x - V' x) (k x x))) (k x) =ᶠ[𝓝 (k x x)] V x - V' x :=
      ((H _ _ x (q x)).2.2.and (ev (l x).2.1 (l x).2.1)).mono fun y ⟨⟨_, r⟩, t, m₀⟩ => by
        obtain ⟨z, m, rfl⟩ : ∃ z ∈ (k x).source, k x z = y := ⟨_, m₀, (k x).right_inv t⟩
        rw [(k x).left_inv m] at r
        rw [auxDef_14233, (k x).left_inv m, h _ _ _ _ z (q z) r, ← aux_sym_6979 (Z.aux_sym_5811 z) (l x).1 (l z).1 m (l z).2.1]
        rfl
    filter_upwards [e.eventuallyEq_nhds, (l x).2.2, (l' x).2.2] with y e a b
    refine ⟨(a.1.sub b.1).congr_of_eventuallyEq e, ?_⟩
    rw [e.fderiv_eq, fderiv_sub (a.1.differentiableAt (by simp)) (b.1.differentiableAt (by simp)), aux_eq_lem_13516, ← a.2, ← b.2, ← aux_eq_lem_13516, auxDef_3530, auxDef_3530, auxDef_3530, Pi.sub_apply,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

end aux_sym_6276
end aux_sym_7646.aux_sym_8701

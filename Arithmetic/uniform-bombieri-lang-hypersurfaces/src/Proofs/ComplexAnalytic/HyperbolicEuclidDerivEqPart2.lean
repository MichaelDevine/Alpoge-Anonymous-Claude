import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace Arithmetic2.Hyperbolic

variable {N n : ℕ}

private lemma euclid_deriv_eq_of_mvpoly_poly_lem_8 (G : MvPolynomial (Fin N) ℂ) (y : Space2 N) :
    HasFDerivAt (fun p : Space2 N => MvPolynomial.eval p G)
      (∑ i, MvPolynomial.eval y (MvPolynomial.pderiv i G) • ContinuousLinearMap.proj i : Space2 N →L[ℂ] ℂ) y := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.pderiv_C] using hasFDerivAt_const (MvPolynomial.eval y (MvPolynomial.C a)) y
  | add p q hp hq =>
    convert hp.add hq using 1
    · ext x; simp
    · simp [add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    convert hp.mul (hasFDerivAt_apply i y) using 1
    · ext x; simp
    · ext v
      simp [MvPolynomial.pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      simp only [apply_ite, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring_nf

private lemma mvpoly_poly_eq_lem_776 (G : MvPolynomial (Fin N) ℂ) (y : Space2 N) :
    AnalyticAt ℂ (fun p : Space2 N => MvPolynomial.eval p G) y := by
  exact AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (Space2 N)) G y trivial

private lemma complex_analytic_prop_of_mvpoly_poly_lem_8 (C : Cone N n) {y : Space2 N} {μ : Fin C.val_fld_3402 → Fin C.count}
    {h : MvPolynomial (Fin N) ℂ} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (hh : MvPolynomial.eval y h ≠ 0)
    (hμ : ∀ j, h * C.eqn j ∈ Ideal.span (Set.range fun a => C.eqn (μ a))) {V : Space2 N}
    (hV : ∀ a, deriv_sum_eq_lem_42 (C.eqn (μ a)) y ⬝ᵥ V = 0) : C.ConvexMeasureConeNs6 y V := by
  intro j
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hμ j)
  have key : MvPolynomial.eval y h • deriv_sum_eq_lem_42 (C.eqn j) y = ∑ a, MvPolynomial.eval y (c a) • deriv_sum_eq_lem_42 (C.eqn (μ a)) y := by
    ext i
    have := congrArg (fun P => MvPolynomial.eval y (MvPolynomial.pderiv i P)) hc
    simp [hy.2] at this
    simp [deriv_sum_eq_lem_42, this]
  have h2 := congrArg (· ⬝ᵥ V) key
  simp only [smul_dotProduct, smul_eq_mul] at h2
  rw [sum_dotProduct] at h2
  simp [smul_dotProduct, hV] at h2
  tauto

private lemma complex_analytic_mem_of_mvpoly_poly_lem_2 (C : Cone N n) {μ : Fin C.val_fld_3402 → Fin C.count} {h : MvPolynomial (Fin N) ℂ}
    (hμ : ∀ j, h * C.eqn j ∈ Ideal.span (Set.range fun a => C.eqn (μ a))) {p : Space2 N} (hp : p ≠ 0)
    (hh : MvPolynomial.eval p h ≠ 0) (hz : ∀ a, MvPolynomial.eval p (C.eqn (μ a)) = 0) : p ∈ C.matrix_linear_nonempty_lem_12 := by
  refine ⟨hp, fun j => ?_⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hμ j)
  have := congrArg (MvPolynomial.eval p) hc
  simp [hz] at this
  tauto

private lemma complex_analytic_exists_lem_54 (hC : IsMvpolyPolyCompactIffPred) (C : Cone N n) {y : Space2 N} {B L : Fin (n + 1) → Space2 N}
    (hB : C.IsFrame y B) (hL : ∀ a b, L a ⬝ᵥ B b = if a = b then 1 else 0) :
    ∃ (S : Set (Space2 N × (Fin (n + 1) → Space2 N))) (W : Set (Space2 (n + 1) × (Fin (n + 1) → Space2 N)))
      (g : Space2 (n + 1) × (Fin (n + 1) → Space2 N) → Space2 N),
      IsOpen S ∧ (y, L) ∈ S ∧ IsOpen W ∧ ((fun a => L a ⬝ᵥ y), L) ∈ W ∧
      (∀ p q L', p ∈ C.matrix_linear_nonempty_lem_12 → q ∈ C.matrix_linear_nonempty_lem_12 → (p, L') ∈ S → (q, L') ∈ S →
        (∀ a, L' a ⬝ᵥ p = L' a ⬝ᵥ q) → p = q) ∧
      ∀ w ∈ W, AnalyticAt ℂ g w ∧ g w ∈ C.matrix_linear_nonempty_lem_12 ∧ (g w, w.2) ∈ S ∧ ∀ a, w.2 a ⬝ᵥ g w = w.1 a := by
  classical
  obtain ⟨hy, hBt, hBi⟩ := hB
  obtain ⟨μ, -, h, hh, hμ⟩ := C.smooth y hy.1 hy.2
  let f : Space2 N × (Fin (n + 1) → Space2 N) → (Fin C.val_fld_3402 → ℂ) × Space2 (n + 1) × (Fin (n + 1) → Space2 N) :=
    fun x => (fun a => MvPolynomial.eval x.1 (C.eqn (μ a)), fun a => x.2 a ⬝ᵥ x.1, x.2)
  let tensorLiouvilleDef_136 := ContinuousLinearMap.fst ℂ (Space2 N) (Fin (n + 1) → Space2 N)
  let tensorLiouvilleDef_94 := ContinuousLinearMap.snd ℂ (Space2 N) (Fin (n + 1) → Space2 N)
  let mvpolyPolySuppDef_10 : Fin (n + 1) → Fin N → (Space2 N × (Fin (n + 1) → Space2 N)) →L[ℂ] ℂ :=
    fun a i => (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.proj a).comp tensorLiouvilleDef_94)
  let pt : Fin N → (Space2 N × (Fin (n + 1) → Space2 N)) →L[ℂ] ℂ := fun i => (ContinuousLinearMap.proj i).comp tensorLiouvilleDef_136
  have matrix_eq_lem_2288 : ∀ x, AnalyticAt ℂ f x := by
    intro x
    refine AnalyticAt.prod ?_ (AnalyticAt.prod ?_ analyticAt_snd)
    · exact analyticAt_pi_iff.2 fun a => (mvpoly_poly_eq_lem_776 _ _).comp analyticAt_fst
    · refine analyticAt_pi_iff.2 fun a => ?_
      have : (fun x : Space2 N × (Fin (n + 1) → Space2 N) => x.2 a ⬝ᵥ x.1) = ∑ i, fun x => mvpolyPolySuppDef_10 a i x * pt i x := by
        ext x; simp [dotProduct, mvpolyPolySuppDef_10, pt, tensorLiouvilleDef_136, tensorLiouvilleDef_94]
      rw [this]
      exact Finset.analyticAt_sum _ fun i _ => ((mvpolyPolySuppDef_10 a i).analyticAt x).mul ((pt i).analyticAt x)
  let h_step_hyp_7170 : Fin C.val_fld_3402 → Space2 N →L[ℂ] ℂ :=
    fun a => ∑ i, MvPolynomial.eval y (MvPolynomial.pderiv i (C.eqn (μ a))) • ContinuousLinearMap.proj i
  let D : (Space2 N × (Fin (n + 1) → Space2 N)) →L[ℂ] (Fin C.val_fld_3402 → ℂ) × Space2 (n + 1) × (Fin (n + 1) → Space2 N) :=
    (ContinuousLinearMap.pi fun a => (h_step_hyp_7170 a).comp tensorLiouvilleDef_136).prod
      ((ContinuousLinearMap.pi fun a => ∑ i, (L a i • pt i + y i • mvpolyPolySuppDef_10 a i)).prod tensorLiouvilleDef_94)
  have hD : HasFDerivAt f D (y, L) := by
    refine HasFDerivAt.prodMk ?_ (HasFDerivAt.prodMk ?_ tensorLiouvilleDef_94.hasFDerivAt)
    · exact hasFDerivAt_pi.2 fun a => (euclid_deriv_eq_of_mvpoly_poly_lem_8 _ _).comp (y, L) hasFDerivAt_fst
    · refine hasFDerivAt_pi.2 fun a => ?_
      have : (fun x : Space2 N × (Fin (n + 1) → Space2 N) => x.2 a ⬝ᵥ x.1) = fun x => ∑ i, mvpolyPolySuppDef_10 a i x * pt i x := by
        ext x; simp [dotProduct, mvpolyPolySuppDef_10, pt, tensorLiouvilleDef_136, tensorLiouvilleDef_94]
      rw [this]
      exact HasFDerivAt.fun_sum fun i _ => ((mvpolyPolySuppDef_10 a i).hasFDerivAt.mul (pt i).hasFDerivAt).congr_fderiv (by
        ext u <;> simp [mvpolyPolySuppDef_10, pt, tensorLiouvilleDef_136, tensorLiouvilleDef_94, add_comm])
  have hinj : Function.Injective D := by
    intro u v huv
    have h0 : D (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have h3 : (u - v).2 = 0 := congrArg (fun z => z.2.2) h0
    have h2 : ∀ a, L a ⬝ᵥ (u - v).1 = 0 := by
      intro a
      have := congrFun (congrArg (fun z => z.2.1) h0) a
      simpa [D, mvpolyPolySuppDef_10, pt, tensorLiouvilleDef_136, tensorLiouvilleDef_94, h3, dotProduct] using this
    have h1 : ∀ a, deriv_sum_eq_lem_42 (C.eqn (μ a)) y ⬝ᵥ (u - v).1 = 0 := by
      intro a
      have := congrFun (congrArg (fun z => z.1) h0) a
      simpa [D, h_step_hyp_7170, tensorLiouvilleDef_136, deriv_sum_eq_lem_42, dotProduct] using this
    have h_mem_hyp_2074 := ((hC N n C).2.2 y hy).2.2.1 B ⟨hy, hBt, hBi⟩ _ (complex_analytic_prop_of_mvpoly_poly_lem_8 C hy hh hμ h1)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h_mem_hyp_2074
    have hc0 : ∀ a, c a = 0 := by
      intro a
      have := h2 a
      rw [← hc, dotProduct_sum] at this
      simpa [dotProduct_smul, hL] using this
    have h4 : (u - v).1 = 0 := by rw [← hc]; simp [hc0]
    exact sub_eq_zero.1 (Prod.ext h4 h3)
  have hdim : Module.finrank ℂ (Space2 N × (Fin (n + 1) → Space2 N)) =
      Module.finrank ℂ ((Fin C.val_fld_3402 → ℂ) × Space2 (n + 1) × (Fin (n + 1) → Space2 N)) := by
    have := C.dim
    simp only [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Module.finrank_self, mul_one]
    omega
  let e := (LinearMap.linearEquivOfInjective (D : _ →ₗ[ℂ] _) hinj hdim).toContinuousLinearEquiv
  have he : (e : (Space2 N × (Fin (n + 1) → Space2 N)) →L[ℂ] _) = D := ContinuousLinearMap.ext fun x => rfl
  have hstrict : HasStrictFDerivAt f (e : (Space2 N × (Fin (n + 1) → Space2 N)) →L[ℂ] _) (y, L) := by
    rw [he, ← hD.fderiv]; exact (matrix_eq_lem_2288 _).hasStrictFDerivAt
  let MatrixLinearNs1918 := hstrict.toOpenPartialHomeomorph f
  let O : Set (Space2 N × (Fin (n + 1) → Space2 N)) := {x | x.1 ≠ 0 ∧ MvPolynomial.eval x.1 h ≠ 0 ∧
    fderiv ℂ f x ∈ range ((↑) : ((Space2 N × (Fin (n + 1) → Space2 N)) ≃L[ℂ]
      ((Fin C.val_fld_3402 → ℂ) × Space2 (n + 1) × (Fin (n + 1) → Space2 N))) → _ →L[ℂ] _)}
  have hfd : Continuous (fderiv ℂ f) := by
    have hf' : AnalyticOnNhd ℂ f univ := fun x _ => matrix_eq_lem_2288 x
    exact continuous_iff_continuousAt.2 fun x => ((hf'.fderiv_of_isOpen isOpen_univ) x (mem_univ x)).continuousAt
  have hO : IsOpen O := (isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_ne_fun (Continuous.comp (MvPolynomial.continuous_eval (p := h)) continuous_fst) continuous_const).inter
      (ContinuousLinearEquiv.isOpen.preimage hfd))
  let R := MatrixLinearNs1918.restrOpen O hO
  have hR : ∀ x, R x = f x := fun x => rfl
  have hfy : f (y, L) = (0, (fun a => L a ⬝ᵥ y), L) := by
    simp only [f, Prod.mk.injEq, and_true, and_true]
    exact funext fun a => hy.2 (μ a)
  have hsrc : (y, L) ∈ R.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hstrict.mem_toOpenPartialHomeomorph_source, hy.1, hh, e, he.trans hD.fderiv.symm⟩
  refine ⟨R.source, {w | ((0 : Fin C.val_fld_3402 → ℂ), w) ∈ R.target}, fun w => (R.symm (0, w)).1, R.open_source, hsrc,
    R.open_target.preimage (continuous_const.prodMk continuous_id), ?_, ?_, ?_⟩
  · show (0, ((fun a => L a ⬝ᵥ y), L)) ∈ R.target
    rw [← hfy, ← hR]; exact R.map_source hsrc
  · intro p q L' hp hq hpS h_mem_hyp_2486 hpq
    have hf2 : R (p, L') = R (q, L') := by
      rw [hR, hR]
      simp only [f, Prod.mk.injEq, and_true]
      exact ⟨funext fun a => (hp.2 (μ a)).trans (hq.2 (μ a)).symm, funext hpq⟩
    exact congrArg Prod.fst (R.injOn hpS h_mem_hyp_2486 hf2)
  · intro w hw
    have hz : R.symm (0, w) ∈ R.source := R.map_target hw
    have hfz : f (R.symm (0, w)) = (0, w) := R.right_inv hw
    rw [OpenPartialHomeomorph.restrOpen_source] at hz
    obtain ⟨-, matrix_linear_eq_lem_13028, hz2, i, hi⟩ := hz
    have hz3 : (R.symm (0, w)).2 = w.2 := congrArg (fun u => u.2.2) hfz
    refine ⟨?_, complex_analytic_mem_of_mvpoly_poly_lem_2 C hμ matrix_linear_eq_lem_13028 hz2 fun a => congrFun (congrArg (fun u => u.1) hfz) a, ?_, ?_⟩
    · have h1 : AnalyticAt ℂ (fun w : Space2 (n + 1) × (Fin (n + 1) → Space2 N) => ((0 : Fin C.val_fld_3402 → ℂ), w)) w :=
        analyticAt_const.prod analyticAt_id
      have h2 : AnalyticAt ℂ R.symm (0, w) := R.analyticAt_symm hw (matrix_eq_lem_2288 _) hi.symm
      exact analyticAt_fst.comp (h2.comp h1)
    · have : ((R.symm (0, w)).1, w.2) = R.symm (0, w) := Prod.ext rfl hz3.symm
      rw [this]; exact R.map_target hw
    · intro a
      have := congrFun (congrArg (fun u => u.2.1) hfz) a
      simp only [f] at this
      rw [← hz3]; exact this

private lemma mvpoly_poly_compact_eq_zero_lem_2 (C : Cone N n) (T : ℝ) :
    IsCompact {x : Space2 N × (Fin (n + 1) → Space2 N) × (Fin (n + 1) → Space2 N) |
      (∀ j, MvPolynomial.eval x.1 (C.eqn j) = 0) ∧ (∀ b j, deriv_sum_eq_lem_42 (C.eqn j) x.1 ⬝ᵥ x.2.2 b = 0) ∧
      ‖x.1‖ ≤ T ∧ 1 ≤ T * ‖x.1‖ ∧ ‖x.2.2‖ ≤ T ∧ ‖x.2.1‖ ≤ T ∧
      ∀ a b, x.2.1 a ⬝ᵥ x.2.2 b = if a = b then 1 else 0} := by
  have hg : ∀ j, Continuous fun p : Space2 N => deriv_sum_eq_lem_42 (C.eqn j) p := fun j =>
    continuous_pi fun i => MvPolynomial.continuous_eval _
  have hL : Continuous fun x : Space2 N × (Fin (n + 1) → Space2 N) × (Fin (n + 1) → Space2 N) => x.2.1 :=
    continuous_fst.comp continuous_snd
  have hB : Continuous fun x : Space2 N × (Fin (n + 1) → Space2 N) × (Fin (n + 1) → Space2 N) => x.2.2 :=
    continuous_snd.comp continuous_snd
  apply Metric.isCompact_of_isClosed_isBounded
  · simp only [ofPred_and, ofPred_forall]
    exact IsClosed.inter (isClosed_iInter fun j =>
        isClosed_eq ((MvPolynomial.continuous_eval _).comp continuous_fst) continuous_const) <|
      IsClosed.inter (isClosed_iInter fun b => isClosed_iInter fun j =>
        isClosed_eq (((hg j).comp continuous_fst).dotProduct ((continuous_apply b).comp hB)) continuous_const) <|
      IsClosed.inter (isClosed_le continuous_fst.norm continuous_const) <|
      IsClosed.inter (isClosed_le continuous_const (continuous_const.mul continuous_fst.norm)) <|
      IsClosed.inter (isClosed_le hB.norm continuous_const) <|
      IsClosed.inter (isClosed_le hL.norm continuous_const) <|
      isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_eq (((continuous_apply a).comp hL).dotProduct ((continuous_apply b).comp hB)) continuous_const
  · refine (isBounded_closedBall (x := 0) (r := T)).subset fun x hx => ?_
    obtain ⟨-, -, h1, -, h3, h4, -⟩ := hx
    rw [mem_closedBall_zero_iff, norm_prod_le_iff, norm_prod_le_iff]
    exact ⟨h1, h4, h3⟩

private lemma compact_norm_abs_exists_lem (C : Cone N n) (T : ℝ) :
    IsCompact {k : Space2 N × (Fin (n + 1) → Space2 N) | ∃ B, C.IsFrame k.1 B ∧ ‖k.1‖ ≤ T ∧ 1 ≤ T * ‖k.1‖ ∧
      ‖B‖ ≤ T ∧ ‖k.2‖ ≤ T ∧ ∀ a b, k.2 a ⬝ᵥ B b = if a = b then 1 else 0} := by
  convert (mvpoly_poly_compact_eq_zero_lem_2 C T).image (f := fun x => (x.1, x.2.1)) (by fun_prop) using 1
  ext ⟨y, L⟩
  simp only [mem_ofPred_eq, mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨B, ⟨⟨-, hy⟩, htan, -⟩, h1, h2, h3, h4, hd⟩
    exact ⟨y, L, B, ⟨hy, fun b j => htan b j, h1, h2, h3, h4, hd⟩, rfl, rfl⟩
  · rintro ⟨y', L', B, ⟨hy, htan, h1, h2, h3, h4, hd⟩, rfl, rfl⟩
    refine ⟨B, ⟨⟨?_, hy⟩, fun b j => htan b j, ?_⟩, h1, h2, h3, h4, hd⟩
    · rintro rfl
      norm_num at h2
    · rw [Fintype.linearIndependent_iff]
      intro c hc a
      have := congrArg (fun v => L' a ⬝ᵥ v) hc
      simpa [dotProduct_sum, dotProduct_smul, hd] using this

theorem complex_analytic_eq_lem_172 : IsCoreArithmeticEqPred2066 := by
  classical
  intro hC N n C T
  set K : Set (Space2 N × (Fin (n + 1) → Space2 N)) := {k | ∃ B, C.IsFrame k.1 B ∧ ‖k.1‖ ≤ T ∧ 1 ≤ T * ‖k.1‖ ∧
      ‖B‖ ≤ T ∧ ‖k.2‖ ≤ T ∧ ∀ a b, k.2 a ⬝ᵥ B b = if a = b then 1 else 0} with h_step_hyp_26958
  have hK : IsCompact K := compact_norm_abs_exists_lem C T
  have hloc : ∀ k ∈ K, ∃ (S : Set (Space2 N × (Fin (n + 1) → Space2 N)))
      (W : Set (Space2 (n + 1) × (Fin (n + 1) → Space2 N))) (g : Space2 (n + 1) × (Fin (n + 1) → Space2 N) → Space2 N),
      IsOpen S ∧ k ∈ S ∧ IsOpen W ∧ ((fun a => k.2 a ⬝ᵥ k.1), k.2) ∈ W ∧
      (∀ p q L', p ∈ C.matrix_linear_nonempty_lem_12 → q ∈ C.matrix_linear_nonempty_lem_12 → (p, L') ∈ S → (q, L') ∈ S → (∀ a, L' a ⬝ᵥ p = L' a ⬝ᵥ q) → p = q) ∧
      ∀ w ∈ W, AnalyticAt ℂ g w ∧ g w ∈ C.matrix_linear_nonempty_lem_12 ∧ (g w, w.2) ∈ S ∧ ∀ a, w.2 a ⬝ᵥ g w = w.1 a := by
    rintro ⟨y, L⟩ ⟨B, hB, -, -, -, -, hL⟩
    exact complex_analytic_exists_lem_54 hC C hB hL
  choose! S W g hSo h_step_hyp_19120 h_eq_hyp_8942 h_eq_hyp_678 h_mvpoly_poly_hyp_42 hW using hloc
  have h_subset_hyp_146 : ∀ k ∈ K, k.1 ∈ C.matrix_linear_nonempty_lem_12 := fun k ⟨B, hB, _⟩ => hB.1
  obtain ⟨μ, hμ, hμK⟩ := lebesgue_number_lemma_of_metric hK (c := fun k : K => S k) (fun k => hSo k k.2)
    (fun k hk => mem_iUnion.2 ⟨⟨k, hk⟩, h_step_hyp_19120 k hk⟩)
  have uniq : ∀ k ∈ K, ∀ p q L', p ∈ C.matrix_linear_nonempty_lem_12 → q ∈ C.matrix_linear_nonempty_lem_12 → dist p k.1 < μ → dist q k.1 < μ → dist L' k.2 < μ →
      (∀ a, L' a ⬝ᵥ p = L' a ⬝ᵥ q) → p = q := by
    intro k hk p q L' hp hq hpk h_step_hyp_58130 h_eq_hyp_8506 hpq
    obtain ⟨i, hi⟩ := hμK k hk
    exact h_mvpoly_poly_hyp_42 i i.2 p q L' hp hq (hi (by rw [mem_ball, Prod.dist_eq]; exact max_lt hpk h_eq_hyp_8506))
      (hi (by rw [mem_ball, Prod.dist_eq]; exact max_lt h_step_hyp_58130 h_eq_hyp_8506)) hpq
  let CoreArithmeticNs3170 : Space2 N × (Fin (n + 1) → Space2 N) × Space2 (n + 1) → Space2 N → Prop := fun q p =>
    p ∈ C.matrix_linear_nonempty_lem_12 ∧ dist p q.1 < μ / 2 ∧ ∀ a, q.2.1 a ⬝ᵥ (p - q.1) = q.2.2 a
  let E : Space2 N × (Fin (n + 1) → Space2 N) × Space2 (n + 1) → Space2 N := fun q =>
    if h : ∃ p, CoreArithmeticNs3170 q p then h.choose else q.1
  have hE : ∀ q, (∃ p, CoreArithmeticNs3170 q p) → CoreArithmeticNs3170 q (E q) := fun q h => by
    simp only [E, h, ↓reduceDIte]; exact h.choose_spec
  have h_step_hyp_32464 : ∀ q p, CoreArithmeticNs3170 q p → (∀ p', CoreArithmeticNs3170 q p' → p' = p) → E q = p := fun q p hp hu => hu _ (hE q ⟨p, hp⟩)
  let τ : Space2 N × (Fin (n + 1) → Space2 N) × Space2 (n + 1) → Space2 (n + 1) × (Fin (n + 1) → Space2 N) :=
    fun q => (fun a => q.2.1 a ⬝ᵥ q.1 + q.2.2 a, q.2.1)
  have hτ : ∀ q, AnalyticAt ℂ τ q := by
    intro q
    have hf : AnalyticAt ℂ (fun q : Space2 N × (Fin (n + 1) → Space2 N) × Space2 (n + 1) => q.1) q := analyticAt_fst
    have hs : AnalyticAt ℂ (fun q : Space2 N × (Fin (n + 1) → Space2 N) × Space2 (n + 1) => q.2.1) q :=
      analyticAt_fst.comp analyticAt_snd
    have ht : AnalyticAt ℂ (fun q : Space2 N × (Fin (n + 1) → Space2 N) × Space2 (n + 1) => q.2.2) q :=
      analyticAt_snd.comp analyticAt_snd
    have h0 := analyticAt_pi_iff.1 hf
    have h2 := analyticAt_pi_iff.1 ht
    have h1 : ∀ a i, AnalyticAt ℂ (fun q : Space2 N × (Fin (n + 1) → Space2 N) × Space2 (n + 1) => q.2.1 a i) q :=
      fun a i => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hs a) i
    refine AnalyticAt.prod ?_ hs
    rw [analyticAt_pi_iff]
    intro a
    simp only [dotProduct]
    exact (Finset.analyticAt_fun_sum _ fun i _ => (h1 a i).fun_mul (h0 i)).fun_add (h2 a)
  have h_mem_hyp_126 : ∀ k ∈ K, g k ((fun a => k.2 a ⬝ᵥ k.1), k.2) = k.1 := by
    intro k hk
    obtain ⟨-, h2, h3, h4⟩ := hW k hk _ (h_eq_hyp_678 k hk)
    exact h_mvpoly_poly_hyp_42 k hk _ _ _ h2 (h_subset_hyp_146 k hk) h3 (h_step_hyp_19120 k hk) h4
  let U : Space2 N × (Fin (n + 1) → Space2 N) → Set (Space2 N × (Fin (n + 1) → Space2 N) × Space2 (n + 1)) := fun k =>
    {q | dist q.1 k.1 < μ / 4} ∩ {q | dist q.2.1 k.2 < μ} ∩ τ ⁻¹' (W k ∩ g k ⁻¹' ball k.1 (μ / 4))
  have hUo : ∀ k ∈ K, IsOpen (U k) := by
    intro k hk
    refine ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)).inter ?_
    have matrix_linear_mem_lem_2216 : ContinuousOn (g k) (W k) := fun w hw => (hW k hk w hw).1.continuousAt.continuousWithinAt
    exact (matrix_linear_mem_lem_2216.isOpen_inter_preimage (h_eq_hyp_8942 k hk) isOpen_ball).preimage
      (continuous_iff_continuousAt.2 fun q => (hτ q).continuousAt)
  have h_step_hyp_42946 : ∀ k ∈ K, ∀ q ∈ U k, CoreArithmeticNs3170 q (g k (τ q)) ∧ E q = g k (τ q) := by
    intro k hk q hq
    obtain ⟨⟨polynomial_rings_eq_lem_774, norm_le_lem_540⟩, hqW, h_step_hyp_23992⟩ := hq
    change dist q.1 k.1 < μ / 4 at polynomial_rings_eq_lem_774
    change dist q.2.1 k.2 < μ at norm_le_lem_540
    rw [mem_preimage, mem_ball] at h_step_hyp_23992
    obtain ⟨-, hp, -, h_eq_hyp_1596⟩ := hW k hk _ hqW
    have h_step_hyp_41746 : ∀ a, q.2.1 a ⬝ᵥ g k (τ q) = q.2.1 a ⬝ᵥ q.1 + q.2.2 a := h_eq_hyp_1596
    have key : ∀ p', CoreArithmeticNs3170 q p' → ∀ a, q.2.1 a ⬝ᵥ p' = q.2.1 a ⬝ᵥ q.1 + q.2.2 a := by
      intro p' hp' a
      have := hp'.2.2 a
      rw [dotProduct_sub] at this
      rw [← this]; ring
    have h_step_hyp_58940 : CoreArithmeticNs3170 q (g k (τ q)) := ⟨hp, by linarith [dist_triangle (g k (τ q)) k.1 q.1, dist_comm q.1 k.1],
      fun a => by rw [dotProduct_sub, h_step_hyp_41746 a]; ring⟩
    refine ⟨h_step_hyp_58940, h_step_hyp_32464 q _ h_step_hyp_58940 fun p' hp' => uniq k hk p' _ q.2.1 hp'.1 hp ?_ ?_ norm_le_lem_540 fun a => by
      rw [key p' hp' a, h_step_hyp_41746 a]⟩
    · linarith [dist_triangle p' q.1 k.1, hp'.2.1]
    · linarith
  have hK0 : IsCompact ((fun k : Space2 N × (Fin (n + 1) → Space2 N) => (k.1, k.2, (0 : Space2 (n + 1)))) '' K) :=
    hK.image (by fun_prop)
  obtain ⟨ε, hε, h_step_hyp_1248⟩ := lebesgue_number_lemma_of_metric hK0 (c := fun k : K => U k) (fun k => hUo k k.2) (by
    rintro _ ⟨k, hk, rfl⟩
    refine mem_iUnion.2 ⟨⟨k, hk⟩, ?_⟩
    have h_step_hyp_30222 : τ (k.1, k.2, 0) = ((fun a => k.2 a ⬝ᵥ k.1), k.2) := by simp [τ]
    refine ⟨⟨by simp; positivity, by simp; positivity⟩, ?_, ?_⟩ <;> simp only [mem_preimage, h_step_hyp_30222]
    · exact h_eq_hyp_678 k hk
    · rw [h_mem_hyp_126 k hk]; exact mem_ball_self (by positivity))
  refine ⟨ε / 2, by positivity, E, ?_⟩
  intro y B L hB hyT h_step_hyp_5276 h_le_hyp_9770 h_ne_zero_hyp_832 hL
  have hk : (y, L) ∈ K := ⟨B, hB, hyT, h_step_hyp_5276, h_le_hyp_9770, h_ne_zero_hyp_832, hL⟩
  refine ⟨?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  · have h_step_hyp_58940 : CoreArithmeticNs3170 (y, L, 0) y := ⟨hB.1, by simp; positivity, fun a => by simp⟩
    refine h_step_hyp_32464 _ y h_step_hyp_58940 fun p' hp' => uniq (y, L) hk p' y L hp'.1 hB.1 ?_ (by simp; positivity)
      (by simp; positivity) fun a => ?_
    · have := hp'.2.1
      simp only at this ⊢
      linarith
    · have := hp'.2.2 a
      rw [dotProduct_sub] at this
      simpa [sub_eq_zero] using this
  · obtain ⟨i, hi⟩ := h_step_hyp_1248 (y, L, 0) ⟨(y, L), hk, rfl⟩
    have hsub : ball (y, L, v) (ε / 2) ⊆ U i := fun q hq => hi (by
      rw [mem_ball] at hq ⊢
      have : dist (y, L, v) (y, L, (0 : Space2 (n + 1))) ≤ ε / 2 := by
        simpa [Prod.dist_eq] using core_arithmetic_eq_lem_15176
      linarith [dist_triangle q (y, L, v) (y, L, 0)])
    have hxU := hsub (mem_ball_self (by positivity))
    obtain ⟨h_step_hyp_58940, h_step_hyp_10822⟩ := h_step_hyp_42946 i i.2 _ hxU
    have heq : (fun q => g i (τ q)) =ᶠ[𝓝 (y, L, v)] E :=
      eventually_of_mem (ball_mem_nhds _ (by positivity)) fun q hq => (h_step_hyp_42946 i i.2 q (hsub hq)).2.symm
    rw [h_step_hyp_10822]
    exact ⟨((hW i i.2 _ hxU.2.1).1.comp (hτ _)).congr heq, h_step_hyp_58940.1, h_step_hyp_58940.2.2⟩

end Arithmetic2.Hyperbolic

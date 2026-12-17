import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace aux_sym_5167.AuxNs5459

variable {N n : ℕ}

private lemma deriv_eval_of_mvpoly_lem_3 (G : MvPolynomial (Fin N) ℂ) (y : AuxStruct22 N) :
    HasFDerivAt (fun p : AuxStruct22 N => MvPolynomial.eval p G)
      (∑ i, MvPolynomial.eval y (MvPolynomial.pderiv i G) • ContinuousLinearMap.proj i : AuxStruct22 N →L[ℂ] ℂ) y := by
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

private lemma aux_sym_3368 (G : MvPolynomial (Fin N) ℂ) (y : AuxStruct22 N) :
    AnalyticAt ℂ (fun p : AuxStruct22 N => MvPolynomial.eval p G) y := by
  exact AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (AuxStruct22 N)) G y trivial

private lemma of_mvpoly_ideal_lem_16 (C : Cone N n) {y : AuxStruct22 N} {μ : Fin C.fld_1519 → Fin C.count}
    {h : MvPolynomial (Fin N) ℂ} (hy : y ∈ C.aux_sym_8060) (hh : MvPolynomial.eval y h ≠ 0)
    (hμ : ∀ j, h * C.eqn j ∈ Ideal.span (Set.range fun a => C.eqn (μ a))) {V : AuxStruct22 N}
    (hV : ∀ a, aux_sym_5438 (C.eqn (μ a)) y ⬝ᵥ V = 0) : C.AuxNs410 y V := by
  intro j
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hμ j)
  have key : MvPolynomial.eval y h • aux_sym_5438 (C.eqn j) y = ∑ a, MvPolynomial.eval y (c a) • aux_sym_5438 (C.eqn (μ a)) y := by
    ext i
    have := congrArg (fun P => MvPolynomial.eval y (MvPolynomial.pderiv i P)) hc
    simp [hy.2] at this
    simp [aux_sym_5438, this]
  have h2 := congrArg (· ⬝ᵥ V) key
  simp only [smul_dotProduct, smul_eq_mul] at h2
  rw [sum_dotProduct] at h2
  simp [smul_dotProduct, hV] at h2
  tauto

private lemma mem_of_mvpoly_ideal_lem_11 (C : Cone N n) {μ : Fin C.fld_1519 → Fin C.count} {h : MvPolynomial (Fin N) ℂ}
    (hμ : ∀ j, h * C.eqn j ∈ Ideal.span (Set.range fun a => C.eqn (μ a))) {p : AuxStruct22 N} (hp : p ≠ 0)
    (hh : MvPolynomial.eval p h ≠ 0) (hz : ∀ a, MvPolynomial.eval p (C.eqn (μ a)) = 0) : p ∈ C.aux_sym_8060 := by
  refine ⟨hp, fun j => ?_⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hμ j)
  have := congrArg (MvPolynomial.eval p) hc
  simp [hz] at this
  tauto

private lemma complex_analytic_eq_lem_7 (hC : complexDef_582) (C : Cone N n) {y : AuxStruct22 N} {B L : Fin (n + 1) → AuxStruct22 N}
    (hB : C.AuxNs564 y B) (hL : ∀ a b, L a ⬝ᵥ B b = if a = b then 1 else 0) :
    ∃ (S : Set (AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N))) (W : Set (AuxStruct22 (n + 1) × (Fin (n + 1) → AuxStruct22 N)))
      (g : AuxStruct22 (n + 1) × (Fin (n + 1) → AuxStruct22 N) → AuxStruct22 N),
      IsOpen S ∧ (y, L) ∈ S ∧ IsOpen W ∧ ((fun a => L a ⬝ᵥ y), L) ∈ W ∧
      (∀ p q L', p ∈ C.aux_sym_8060 → q ∈ C.aux_sym_8060 → (p, L') ∈ S → (q, L') ∈ S →
        (∀ a, L' a ⬝ᵥ p = L' a ⬝ᵥ q) → p = q) ∧
      ∀ w ∈ W, AnalyticAt ℂ g w ∧ g w ∈ C.aux_sym_8060 ∧ (g w, w.2) ∈ S ∧ ∀ a, w.2 a ⬝ᵥ g w = w.1 a := by
  classical
  obtain ⟨hy, hBt, hBi⟩ := hB
  obtain ⟨μ, -, h, hh, hμ⟩ := C.smooth y hy.1 hy.2
  let f : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) → (Fin C.fld_1519 → ℂ) × AuxStruct22 (n + 1) × (Fin (n + 1) → AuxStruct22 N) :=
    fun x => (fun a => MvPolynomial.eval x.1 (C.eqn (μ a)), fun a => x.2 a ⬝ᵥ x.1, x.2)
  let aux_sym_6641 := ContinuousLinearMap.fst ℂ (AuxStruct22 N) (Fin (n + 1) → AuxStruct22 N)
  let aux_sym_4129 := ContinuousLinearMap.snd ℂ (AuxStruct22 N) (Fin (n + 1) → AuxStruct22 N)
  let aux_sym_1184 : Fin (n + 1) → Fin N → (AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N)) →L[ℂ] ℂ :=
    fun a i => (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.proj a).comp aux_sym_4129)
  let pt : Fin N → (AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N)) →L[ℂ] ℂ := fun i => (ContinuousLinearMap.proj i).comp aux_sym_6641
  have aux_sym_8343 : ∀ x, AnalyticAt ℂ f x := by
    intro x
    refine AnalyticAt.prod ?_ (AnalyticAt.prod ?_ analyticAt_snd)
    · exact analyticAt_pi_iff.2 fun a => (aux_sym_3368 _ _).comp analyticAt_fst
    · refine analyticAt_pi_iff.2 fun a => ?_
      have : (fun x : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) => x.2 a ⬝ᵥ x.1) = ∑ i, fun x => aux_sym_1184 a i x * pt i x := by
        ext x; simp [dotProduct, aux_sym_1184, pt, aux_sym_6641, aux_sym_4129]
      rw [this]
      exact Finset.analyticAt_sum _ fun i _ => ((aux_sym_1184 a i).analyticAt x).mul ((pt i).analyticAt x)
  let h_step_6278 : Fin C.fld_1519 → AuxStruct22 N →L[ℂ] ℂ :=
    fun a => ∑ i, MvPolynomial.eval y (MvPolynomial.pderiv i (C.eqn (μ a))) • ContinuousLinearMap.proj i
  let D : (AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N)) →L[ℂ] (Fin C.fld_1519 → ℂ) × AuxStruct22 (n + 1) × (Fin (n + 1) → AuxStruct22 N) :=
    (ContinuousLinearMap.pi fun a => (h_step_6278 a).comp aux_sym_6641).prod
      ((ContinuousLinearMap.pi fun a => ∑ i, (L a i • pt i + y i • aux_sym_1184 a i)).prod aux_sym_4129)
  have hD : HasFDerivAt f D (y, L) := by
    refine HasFDerivAt.prodMk ?_ (HasFDerivAt.prodMk ?_ aux_sym_4129.hasFDerivAt)
    · exact hasFDerivAt_pi.2 fun a => (deriv_eval_of_mvpoly_lem_3 _ _).comp (y, L) hasFDerivAt_fst
    · refine hasFDerivAt_pi.2 fun a => ?_
      have : (fun x : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) => x.2 a ⬝ᵥ x.1) = fun x => ∑ i, aux_sym_1184 a i x * pt i x := by
        ext x; simp [dotProduct, aux_sym_1184, pt, aux_sym_6641, aux_sym_4129]
      rw [this]
      exact HasFDerivAt.fun_sum fun i _ => ((aux_sym_1184 a i).hasFDerivAt.mul (pt i).hasFDerivAt).congr_fderiv (by
        ext u <;> simp [aux_sym_1184, pt, aux_sym_6641, aux_sym_4129, add_comm])
  have hinj : Function.Injective D := by
    intro u v huv
    have h0 : D (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have h3 : (u - v).2 = 0 := congrArg (fun z => z.2.2) h0
    have h2 : ∀ a, L a ⬝ᵥ (u - v).1 = 0 := by
      intro a
      have := congrFun (congrArg (fun z => z.2.1) h0) a
      simpa [D, aux_sym_1184, pt, aux_sym_6641, aux_sym_4129, h3, dotProduct] using this
    have h1 : ∀ a, aux_sym_5438 (C.eqn (μ a)) y ⬝ᵥ (u - v).1 = 0 := by
      intro a
      have := congrFun (congrArg (fun z => z.1) h0) a
      simpa [D, h_step_6278, aux_sym_6641, aux_sym_5438, dotProduct] using this
    have h_step_26873 := ((hC N n C).2.2 y hy).2.2.1 B ⟨hy, hBt, hBi⟩ _ (of_mvpoly_ideal_lem_16 C hy hh hμ h1)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h_step_26873
    have hc0 : ∀ a, c a = 0 := by
      intro a
      have := h2 a
      rw [← hc, dotProduct_sum] at this
      simpa [dotProduct_smul, hL] using this
    have h4 : (u - v).1 = 0 := by rw [← hc]; simp [hc0]
    exact sub_eq_zero.1 (Prod.ext h4 h3)
  have hdim : Module.finrank ℂ (AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N)) =
      Module.finrank ℂ ((Fin C.fld_1519 → ℂ) × AuxStruct22 (n + 1) × (Fin (n + 1) → AuxStruct22 N)) := by
    have := C.dim
    simp only [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Module.finrank_self, mul_one]
    omega
  let e := (LinearMap.linearEquivOfInjective (D : _ →ₗ[ℂ] _) hinj hdim).toContinuousLinearEquiv
  have he : (e : (AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N)) →L[ℂ] _) = D := ContinuousLinearMap.ext fun x => rfl
  have hstrict : HasStrictFDerivAt f (e : (AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N)) →L[ℂ] _) (y, L) := by
    rw [he, ← hD.fderiv]; exact (aux_sym_8343 _).hasStrictFDerivAt
  let aux_sym_7579 := hstrict.toOpenPartialHomeomorph f
  let O : Set (AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N)) := {x | x.1 ≠ 0 ∧ MvPolynomial.eval x.1 h ≠ 0 ∧
    fderiv ℂ f x ∈ range ((↑) : ((AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N)) ≃L[ℂ]
      ((Fin C.fld_1519 → ℂ) × AuxStruct22 (n + 1) × (Fin (n + 1) → AuxStruct22 N))) → _ →L[ℂ] _)}
  have hfd : Continuous (fderiv ℂ f) := by
    have hf' : AnalyticOnNhd ℂ f univ := fun x _ => aux_sym_8343 x
    exact continuous_iff_continuousAt.2 fun x => ((hf'.fderiv_of_isOpen isOpen_univ) x (mem_univ x)).continuousAt
  have hO : IsOpen O := (isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_ne_fun (Continuous.comp (MvPolynomial.continuous_eval (p := h)) continuous_fst) continuous_const).inter
      (ContinuousLinearEquiv.isOpen.preimage hfd))
  let R := aux_sym_7579.restrOpen O hO
  have hR : ∀ x, R x = f x := fun x => rfl
  have hfy : f (y, L) = (0, (fun a => L a ⬝ᵥ y), L) := by
    simp only [f, Prod.mk.injEq, and_true, and_true]
    exact funext fun a => hy.2 (μ a)
  have hsrc : (y, L) ∈ R.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hstrict.mem_toOpenPartialHomeomorph_source, hy.1, hh, e, he.trans hD.fderiv.symm⟩
  refine ⟨R.source, {w | ((0 : Fin C.fld_1519 → ℂ), w) ∈ R.target}, fun w => (R.symm (0, w)).1, R.open_source, hsrc,
    R.open_target.preimage (continuous_const.prodMk continuous_id), ?_, ?_, ?_⟩
  · show (0, ((fun a => L a ⬝ᵥ y), L)) ∈ R.target
    rw [← hfy, ← hR]; exact R.map_source hsrc
  · intro p q L' hp hq hpS h_step_32101 hpq
    have hf2 : R (p, L') = R (q, L') := by
      rw [hR, hR]
      simp only [f, Prod.mk.injEq, and_true]
      exact ⟨funext fun a => (hp.2 (μ a)).trans (hq.2 (μ a)).symm, funext hpq⟩
    exact congrArg Prod.fst (R.injOn hpS h_step_32101 hf2)
  · intro w hw
    have hz : R.symm (0, w) ∈ R.source := R.map_target hw
    have hfz : f (R.symm (0, w)) = (0, w) := R.right_inv hw
    rw [OpenPartialHomeomorph.restrOpen_source] at hz
    obtain ⟨-, aux_sym_10234, hz2, i, hi⟩ := hz
    have hz3 : (R.symm (0, w)).2 = w.2 := congrArg (fun u => u.2.2) hfz
    refine ⟨?_, mem_of_mvpoly_ideal_lem_11 C hμ aux_sym_10234 hz2 fun a => congrFun (congrArg (fun u => u.1) hfz) a, ?_, ?_⟩
    · have h1 : AnalyticAt ℂ (fun w : AuxStruct22 (n + 1) × (Fin (n + 1) → AuxStruct22 N) => ((0 : Fin C.fld_1519 → ℂ), w)) w :=
        analyticAt_const.prod analyticAt_id
      have h2 : AnalyticAt ℂ R.symm (0, w) := R.analyticAt_symm hw (aux_sym_8343 _) hi.symm
      exact analyticAt_fst.comp (h2.comp h1)
    · have : ((R.symm (0, w)).1, w.2) = R.symm (0, w) := Prod.ext rfl hz3.symm
      rw [this]; exact R.map_target hw
    · intro a
      have := congrFun (congrArg (fun u => u.2.1) hfz) a
      simp only [f] at this
      rw [← hz3]; exact this

private lemma mvpoly_compact_eq_zero_lem (C : Cone N n) (T : ℝ) :
    IsCompact {x : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) × (Fin (n + 1) → AuxStruct22 N) |
      (∀ j, MvPolynomial.eval x.1 (C.eqn j) = 0) ∧ (∀ b j, aux_sym_5438 (C.eqn j) x.1 ⬝ᵥ x.2.2 b = 0) ∧
      ‖x.1‖ ≤ T ∧ 1 ≤ T * ‖x.1‖ ∧ ‖x.2.2‖ ≤ T ∧ ‖x.2.1‖ ≤ T ∧
      ∀ a b, x.2.1 a ⬝ᵥ x.2.2 b = if a = b then 1 else 0} := by
  have hg : ∀ j, Continuous fun p : AuxStruct22 N => aux_sym_5438 (C.eqn j) p := fun j =>
    continuous_pi fun i => MvPolynomial.continuous_eval _
  have hL : Continuous fun x : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) × (Fin (n + 1) → AuxStruct22 N) => x.2.1 :=
    continuous_fst.comp continuous_snd
  have hB : Continuous fun x : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) × (Fin (n + 1) → AuxStruct22 N) => x.2.2 :=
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

private lemma compact_norm_le_lem (C : Cone N n) (T : ℝ) :
    IsCompact {k : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) | ∃ B, C.AuxNs564 k.1 B ∧ ‖k.1‖ ≤ T ∧ 1 ≤ T * ‖k.1‖ ∧
      ‖B‖ ≤ T ∧ ‖k.2‖ ≤ T ∧ ∀ a b, k.2 a ⬝ᵥ B b = if a = b then 1 else 0} := by
  convert (mvpoly_compact_eq_zero_lem C T).image (f := fun x => (x.1, x.2.1)) (by fun_prop) using 1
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

theorem aux_lem_5887 : auxDef_9811 := by
  classical
  intro hC N n C T
  set K : Set (AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N)) := {k | ∃ B, C.AuxNs564 k.1 B ∧ ‖k.1‖ ≤ T ∧ 1 ≤ T * ‖k.1‖ ∧
      ‖B‖ ≤ T ∧ ‖k.2‖ ≤ T ∧ ∀ a b, k.2 a ⬝ᵥ B b = if a = b then 1 else 0} with h_step_23840
  have hK : IsCompact K := compact_norm_le_lem C T
  have hloc : ∀ k ∈ K, ∃ (S : Set (AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N)))
      (W : Set (AuxStruct22 (n + 1) × (Fin (n + 1) → AuxStruct22 N))) (g : AuxStruct22 (n + 1) × (Fin (n + 1) → AuxStruct22 N) → AuxStruct22 N),
      IsOpen S ∧ k ∈ S ∧ IsOpen W ∧ ((fun a => k.2 a ⬝ᵥ k.1), k.2) ∈ W ∧
      (∀ p q L', p ∈ C.aux_sym_8060 → q ∈ C.aux_sym_8060 → (p, L') ∈ S → (q, L') ∈ S → (∀ a, L' a ⬝ᵥ p = L' a ⬝ᵥ q) → p = q) ∧
      ∀ w ∈ W, AnalyticAt ℂ g w ∧ g w ∈ C.aux_sym_8060 ∧ (g w, w.2) ∈ S ∧ ∀ a, w.2 a ⬝ᵥ g w = w.1 a := by
    rintro ⟨y, L⟩ ⟨B, hB, -, -, -, -, hL⟩
    exact complex_analytic_eq_lem_7 hC C hB hL
  choose! S W g hSo h_step_16911 h_step_51250 h_step_4176 h_step_13458 hW using hloc
  have h_step_28159 : ∀ k ∈ K, k.1 ∈ C.aux_sym_8060 := fun k ⟨B, hB, _⟩ => hB.1
  obtain ⟨μ, hμ, hμK⟩ := lebesgue_number_lemma_of_metric hK (c := fun k : K => S k) (fun k => hSo k k.2)
    (fun k hk => mem_iUnion.2 ⟨⟨k, hk⟩, h_step_16911 k hk⟩)
  have uniq : ∀ k ∈ K, ∀ p q L', p ∈ C.aux_sym_8060 → q ∈ C.aux_sym_8060 → dist p k.1 < μ → dist q k.1 < μ → dist L' k.2 < μ →
      (∀ a, L' a ⬝ᵥ p = L' a ⬝ᵥ q) → p = q := by
    intro k hk p q L' hp hq hpk h_step_51432 h_step_48636 hpq
    obtain ⟨i, hi⟩ := hμK k hk
    exact h_step_13458 i i.2 p q L' hp hq (hi (by rw [mem_ball, Prod.dist_eq]; exact max_lt hpk h_step_48636))
      (hi (by rw [mem_ball, Prod.dist_eq]; exact max_lt h_step_51432 h_step_48636)) hpq
  let aux_sym_8606 : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) × AuxStruct22 (n + 1) → AuxStruct22 N → Prop := fun q p =>
    p ∈ C.aux_sym_8060 ∧ dist p q.1 < μ / 2 ∧ ∀ a, q.2.1 a ⬝ᵥ (p - q.1) = q.2.2 a
  let E : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) × AuxStruct22 (n + 1) → AuxStruct22 N := fun q =>
    if h : ∃ p, aux_sym_8606 q p then h.choose else q.1
  have hE : ∀ q, (∃ p, aux_sym_8606 q p) → aux_sym_8606 q (E q) := fun q h => by
    simp only [E, h, ↓reduceDIte]; exact h.choose_spec
  have h_step_28614 : ∀ q p, aux_sym_8606 q p → (∀ p', aux_sym_8606 q p' → p' = p) → E q = p := fun q p hp hu => hu _ (hE q ⟨p, hp⟩)
  let τ : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) × AuxStruct22 (n + 1) → AuxStruct22 (n + 1) × (Fin (n + 1) → AuxStruct22 N) :=
    fun q => (fun a => q.2.1 a ⬝ᵥ q.1 + q.2.2 a, q.2.1)
  have hτ : ∀ q, AnalyticAt ℂ τ q := by
    intro q
    have hf : AnalyticAt ℂ (fun q : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) × AuxStruct22 (n + 1) => q.1) q := analyticAt_fst
    have hs : AnalyticAt ℂ (fun q : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) × AuxStruct22 (n + 1) => q.2.1) q :=
      analyticAt_fst.comp analyticAt_snd
    have ht : AnalyticAt ℂ (fun q : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) × AuxStruct22 (n + 1) => q.2.2) q :=
      analyticAt_snd.comp analyticAt_snd
    have h0 := analyticAt_pi_iff.1 hf
    have h2 := analyticAt_pi_iff.1 ht
    have h1 : ∀ a i, AnalyticAt ℂ (fun q : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) × AuxStruct22 (n + 1) => q.2.1 a i) q :=
      fun a i => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hs a) i
    refine AnalyticAt.prod ?_ hs
    rw [analyticAt_pi_iff]
    intro a
    simp only [dotProduct]
    exact (Finset.analyticAt_fun_sum _ fun i _ => (h1 a i).fun_mul (h0 i)).fun_add (h2 a)
  have h_step_1417 : ∀ k ∈ K, g k ((fun a => k.2 a ⬝ᵥ k.1), k.2) = k.1 := by
    intro k hk
    obtain ⟨-, h2, h3, h4⟩ := hW k hk _ (h_step_4176 k hk)
    exact h_step_13458 k hk _ _ _ h2 (h_step_28159 k hk) h3 (h_step_16911 k hk) h4
  let U : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) → Set (AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) × AuxStruct22 (n + 1)) := fun k =>
    {q | dist q.1 k.1 < μ / 4} ∩ {q | dist q.2.1 k.2 < μ} ∩ τ ⁻¹' (W k ∩ g k ⁻¹' ball k.1 (μ / 4))
  have hUo : ∀ k ∈ K, IsOpen (U k) := by
    intro k hk
    refine ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)).inter ?_
    have aux_sym_8786 : ContinuousOn (g k) (W k) := fun w hw => (hW k hk w hw).1.continuousAt.continuousWithinAt
    exact (aux_sym_8786.isOpen_inter_preimage (h_step_51250 k hk) isOpen_ball).preimage
      (continuous_iff_continuousAt.2 fun q => (hτ q).continuousAt)
  have h_step_37940 : ∀ k ∈ K, ∀ q ∈ U k, aux_sym_8606 q (g k (τ q)) ∧ E q = g k (τ q) := by
    intro k hk q hq
    obtain ⟨⟨aux_sym_1386, aux_sym_5010⟩, hqW, h_step_21268⟩ := hq
    change dist q.1 k.1 < μ / 4 at aux_sym_1386
    change dist q.2.1 k.2 < μ at aux_sym_5010
    rw [mem_preimage, mem_ball] at h_step_21268
    obtain ⟨-, hp, -, h_step_9312⟩ := hW k hk _ hqW
    have h_step_36826 : ∀ a, q.2.1 a ⬝ᵥ g k (τ q) = q.2.1 a ⬝ᵥ q.1 + q.2.2 a := h_step_9312
    have key : ∀ p', aux_sym_8606 q p' → ∀ a, q.2.1 a ⬝ᵥ p' = q.2.1 a ⬝ᵥ q.1 + q.2.2 a := by
      intro p' hp' a
      have := hp'.2.2 a
      rw [dotProduct_sub] at this
      rw [← this]; ring
    have h_step_52168 : aux_sym_8606 q (g k (τ q)) := ⟨hp, by linarith [dist_triangle (g k (τ q)) k.1 q.1, dist_comm q.1 k.1],
      fun a => by rw [dotProduct_sub, h_step_36826 a]; ring⟩
    refine ⟨h_step_52168, h_step_28614 q _ h_step_52168 fun p' hp' => uniq k hk p' _ q.2.1 hp'.1 hp ?_ ?_ aux_sym_5010 fun a => by
      rw [key p' hp' a, h_step_36826 a]⟩
    · linarith [dist_triangle p' q.1 k.1, hp'.2.1]
    · linarith
  have hK0 : IsCompact ((fun k : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) => (k.1, k.2, (0 : AuxStruct22 (n + 1)))) '' K) :=
    hK.image (by fun_prop)
  obtain ⟨ε, hε, h_step_1064⟩ := lebesgue_number_lemma_of_metric hK0 (c := fun k : K => U k) (fun k => hUo k k.2) (by
    rintro _ ⟨k, hk, rfl⟩
    refine mem_iUnion.2 ⟨⟨k, hk⟩, ?_⟩
    have h_step_26672 : τ (k.1, k.2, 0) = ((fun a => k.2 a ⬝ᵥ k.1), k.2) := by simp [τ]
    refine ⟨⟨by simp; positivity, by simp; positivity⟩, ?_, ?_⟩ <;> simp only [mem_preimage, h_step_26672]
    · exact h_step_4176 k hk
    · rw [h_step_1417 k hk]; exact mem_ball_self (by positivity))
  refine ⟨ε / 2, by positivity, E, ?_⟩
  intro y B L hB hyT h_step_4636 h_step_34827 h_step_23698 hL
  have hk : (y, L) ∈ K := ⟨B, hB, hyT, h_step_4636, h_step_34827, h_step_23698, hL⟩
  refine ⟨?_, fun v aux_sym_6589 => ?_⟩
  · have h_step_52168 : aux_sym_8606 (y, L, 0) y := ⟨hB.1, by simp; positivity, fun a => by simp⟩
    refine h_step_28614 _ y h_step_52168 fun p' hp' => uniq (y, L) hk p' y L hp'.1 hB.1 ?_ (by simp; positivity)
      (by simp; positivity) fun a => ?_
    · have := hp'.2.1
      simp only at this ⊢
      linarith
    · have := hp'.2.2 a
      rw [dotProduct_sub] at this
      simpa [sub_eq_zero] using this
  · obtain ⟨i, hi⟩ := h_step_1064 (y, L, 0) ⟨(y, L), hk, rfl⟩
    have hsub : ball (y, L, v) (ε / 2) ⊆ U i := fun q hq => hi (by
      rw [mem_ball] at hq ⊢
      have : dist (y, L, v) (y, L, (0 : AuxStruct22 (n + 1))) ≤ ε / 2 := by
        simpa [Prod.dist_eq] using aux_sym_6589
      linarith [dist_triangle q (y, L, v) (y, L, 0)])
    have hxU := hsub (mem_ball_self (by positivity))
    obtain ⟨h_step_52168, h_step_9502⟩ := h_step_37940 i i.2 _ hxU
    have heq : (fun q => g i (τ q)) =ᶠ[𝓝 (y, L, v)] E :=
      eventually_of_mem (ball_mem_nhds _ (by positivity)) fun q hq => (h_step_37940 i i.2 q (hsub hq)).2.symm
    rw [h_step_9502]
    exact ⟨((hW i i.2 _ hxU.2.1).1.comp (hτ _)).congr heq, h_step_52168.1, h_step_52168.2.2⟩

end aux_sym_5167.AuxNs5459

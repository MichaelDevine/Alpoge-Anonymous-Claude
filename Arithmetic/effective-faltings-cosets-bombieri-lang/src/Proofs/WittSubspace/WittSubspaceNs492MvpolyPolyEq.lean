import Proofs.WittSubspace.WittSubspaceNs492SubmoduleEqPred10

namespace ExplicitBounds.WittSubspaceNs492

open Filter Topology Polynomial
variable {E T I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [AddCommGroup T] [Fintype I]
  {p : T → I → ℂ}

theorem mvpoly_poly_eq_lem_1016 {P : MvPolynomial (I ⊕ I) ℂ} {m : ℕ × ℕ}
    (h : P.IsWeightedHomogeneous
    (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) m) (c c' : ℂ) (x y : I → ℂ) :
    MvPolynomial.eval (Sum.elim (c • x) (c' • y)) P =
      c ^ m.1 * c' ^ m.2 * MvPolynomial.eval (Sum.elim x y) P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← h (MvPolynomial.mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by
    simp)]
  simp [Prod.fst_sum, Prod.snd_sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem diff_eq_lem_96 (h : WittSubspaceStruct80 2 p) :
    ∃ Φ : I → I → (I → ℂ) × (I → ℂ) → ℂ,
    (∀ i i', Differentiable ℂ (Φ i i')) ∧ ∀ i i' (c c' : ℂ) a b,
      Φ i i' (c • p a, c' • p b) = c ^ 2 * c' ^ 2 * (p (a + b) i * p (a - b) i') := by
  choose P h1 h2 using fun i i' => h.law i i' Fin.elim0
  refine ⟨fun i i' v => MvPolynomial.eval (Sum.elim v.1 v.2) (P i i'), fun i i' v =>
    (AnalyticAt.aeval_mvPolynomial (fun s => ?_) _).differentiableAt, fun i i' c c' a b => ?_⟩
  · cases s
    exacts [analyticAt_pi_iff.1 analyticAt_fst _, analyticAt_pi_iff.1 analyticAt_snd _]
  · simp [mvpoly_poly_eq_lem_1016 (h1 i i'), h2]

theorem witt_subspace_eq_of_cont_lem (h : WittSubspaceStruct80 2 p) (a b : T) :
    ∃ F F' : (I → ℂ) × (I → ℂ) → I → ℂ,
    Continuous F ∧ Continuous F' ∧ F (p a, p b) = p (a + b) ∧ F' (p a, p b) = p (a - b) ∧
      ∀ (c c' : ℂ) a' b', (∃ d : ℂ, F (c • p a', c' • p b') = d • p (a' + b')) ∧
        ∃ d : ℂ, F' (c • p a', c' • p b') = d • p (a' - b') := by
  obtain ⟨Φ, h1, h2⟩ := diff_eq_lem_96 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne (a + b))
  obtain ⟨i', hi'⟩ := Function.ne_iff.1 (h.ne (a - b))
  have e := fun i i' => h2 i i' 1 1 a b
  simp only [one_smul, one_pow, one_mul, Pi.zero_apply] at e hi hi'
  have := fun i i' => (h1 i i').continuous
  refine ⟨fun v k => Φ k i' v / p (a - b) i', fun v k => Φ i k v / p (a + b) i, by fun_prop,
    by fun_prop, funext fun k => ?_, funext fun k => ?_, fun c c' a' b' =>
      ⟨⟨c ^ 2 * c' ^ 2 * p (a' - b') i' / p (a - b) i', funext fun k => ?_⟩,
        c ^ 2 * c' ^ 2 * p (a' + b') i / p (a + b) i, funext fun k => ?_⟩⟩
  · simp only [e, mul_div_cancel_right₀ _ hi']
  · simp only [e, mul_div_cancel_left₀ _ hi]
  all_goals
    simp only [h2, Pi.smul_apply, smul_eq_mul]
    ring

theorem diff_eq_of_cont_lem_4 {h k : E → ℂ} {z : E} (h₁ : DifferentiableAt ℂ h z)
    (h₀ : h z = 0)
    (hk : ContinuousAt k z) : DifferentiableAt ℂ (fun w => k w * h w) z := by
  refine HasFDerivAt.differentiableAt (f' := k z • fderiv ℂ h z) (.of_isLittleO ?_)
  have a := (Asymptotics.isLittleO_one_iff ℂ).2 (tendsto_sub_nhds_zero_iff.2 hk)
  have b := a.mul_isBigO (Asymptotics.isBigO_refl (fun w => h w - h z) _)
  simp only [one_mul] at b
  refine ((b.trans_isBigO h₁.isBigO_sub).add
    (h₁.hasFDerivAt.isLittleO.const_mul_left (k z))).congr_left fun w => ?_
  simp [h₀]
  ring

theorem cont_eq_of_diff_on_diff_lem_2 {W : Set E} (hW : IsOpen W) {f : (E → ℂ)[X]}
    (hf : ∀ n, DifferentiableOn ℂ (f.coeff n) W) {X : Type} [TopologicalSpace X] {u : X → E}
    {r : X → ℂ} {x : X} (hu : ContinuousAt u x) (hr : ContinuousAt r x) (hx : u x ∈ W) :
    ContinuousAt (fun y => f.eval₂ (Pi.evalRingHom _ (u y)) (r y)) x := by
  simp only [eval₂_eq_sum_range]
  exact tendsto_finsetSum _ fun n _ =>
    (((hf n).continuousOn.continuousAt (hW.mem_nhds hx)).comp hu).mul (hr.pow n)

theorem diff_on_diff_exists_of_cont_lem {W : Set E} (hW : IsOpen W) {r : E → ℂ} (hr : ∀ z ∈ W,
    ContinuousAt r z) (d : ℕ) :
    ∀ f : (E → ℂ)[X], f.natDegree ≤ d → (∀ n, DifferentiableOn ℂ (f.coeff n) W) →
      (∃ z ∈ W, f.map (Pi.evalRingHom _ z) ≠ 0) →
        (∀ z ∈ W, f.eval₂ (Pi.evalRingHom _ z) (r z) = 0) →
      ∃ W' ⊆ W, IsOpen W' ∧ W'.Nonempty ∧ DifferentiableOn ℂ r W' := by
  have c : ∀ (f : (E → ℂ)[X]) z, (derivative f).map (Pi.evalRingHom _ z) = 0 →
      f.eval₂ (Pi.evalRingHom _ z) (r z) = 0 → f.map (Pi.evalRingHom _ z) = 0 := fun f z a b => by
    rw [← derivative_map] at a
    rw [eval₂_eq_eval_map, eq_C_of_derivative_eq_zero a, eval_C] at b
    rw [eq_C_of_derivative_eq_zero a, b, C_0]
  induction d with
  | zero =>
    rintro f h1 - ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ h4
    exact (matrix_linear_ne_zero_lem_38 (c f z (by rw [derivative_of_natDegree_zero (Nat.le_zero.1 h1), Polynomial.map_zero])
      (h4 z matrix_linear_mem_lem_1776))).elim
  | succ d ih =>
    rintro f h1 h2 ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ h4
    have d2 : ∀ n, DifferentiableOn ℂ ((derivative f).coeff n) W := fun n => by
      rw [coeff_derivative]
      exact (h2 _).mul (differentiableOn_const (n + 1 : ℂ))
    by_cases e : ∀ z ∈ W, (derivative f).eval₂ (Pi.evalRingHom _ z) (r z) = 0
    · exact ih _ ((natDegree_derivative_le f).trans (by omega)) d2
        ⟨z, matrix_linear_mem_lem_1776, fun a => matrix_linear_ne_zero_lem_38 (c f z a (h4 z matrix_linear_mem_lem_1776))⟩ e
    push Not at e
    refine ⟨{z | z ∈ W ∧ (derivative f).eval₂ (Pi.evalRingHom _ z) (r z) ≠ 0}, fun _ h => h.1,
      isOpen_iff_mem_nhds.2 fun y hy => (hW.eventually_mem hy.1).and
        ((cont_eq_of_diff_on_diff_lem_2 hW d2 continuousAt_id (hr y hy.1) hy.1).eventually_ne hy.2), e,
      fun y hy => DifferentiableAt.differentiableWithinAt ?_⟩
    let D : E → ℂ := fun w => ∑ n ∈ Finset.range (f.natDegree + 1),
      f.coeff n w * ∑ i ∈ Finset.range n, r w ^ i * r y ^ (n - 1 - i)
    have D1 : ContinuousAt D y := tendsto_finsetSum _ fun n _ =>
      ((h2 n).continuousOn.continuousAt (hW.mem_nhds hy.1)).mul
        (tendsto_finsetSum _ fun i _ => ((hr y hy.1).pow i).mul_const _)
    have D2 : D y ≠ 0 := fun a => hy.2 (by
      rw [← a, derivative_apply, sum_over_range _ (by simp), eval₂_finsetSum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp [geom_sum₂_self, mul_assoc])
    have MatrixLinearNs238 : ∀ w, D w * (r w - r y) = f.eval₂ (Pi.evalRingHom _ w) (r w) -
        f.eval₂ (Pi.evalRingHom _ w) (r y) := fun w => by
      rw [eval₂_eq_sum_range, eval₂_eq_sum_range, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_assoc, geom_sum₂_mul, mul_sub]
      rfl
    have := (diff_eq_of_cont_lem_4 (h := fun w =>
      f.eval₂ (Pi.evalRingHom _ w) (r y)) (by
      simp only [eval₂_eq_sum_range]
      exact .fun_sum fun n _ => ((h2 n).differentiableAt (hW.mem_nhds hy.1)).mul_const _)
      (h4 y hy.1) (D1.inv₀ D2)).const_sub (r y)
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [hW.mem_nhds hy.1, D1.eventually_ne D2] with w abelianHeightsDef_260 complexAnalyticDef_38
    have := MatrixLinearNs238 w
    rw [h4 w abelianHeightsDef_260] at this
    rw [Pi.inv_apply]
    field_simp
    linear_combination this

theorem witt_subspace_ne_zero_lem_6 (ne : ∀ a, p a ≠ 0) {K L : AddSubgroup T}
    (par : ∀ a b, (∃ c : ℂ, p a = c • p b) → a - b ∈ L) (b : T) (R : I → I → Finset ℂ)
    (h : ∀ a ∈ K, ∀ i k, p (a + b) i ≠ 0 → p (a + b) k / p (a + b) i ∈ R i k) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ a ∈ K, n • a ∈ L := by
  classical
  have : ∀ y : K.map (QuotientAddGroup.mk' L), ∃ (a : T) (i : I), (a : T ⧸ L) = y ∧ a ∈ K ∧
      p (a + b) i ≠ 0 := by
    rintro ⟨_, a, ha, rfl⟩
    exact (Function.ne_iff.1 (ne (a + b))).elim fun i hi => ⟨a, i, rfl, ha, hi⟩
  choose a i a1 a2 a3 using this
  have : Finite (K.map (QuotientAddGroup.mk' L)) := Finite.of_injective
    (β := I × (I → Finset.univ.biUnion fun s : I × I => R s.1 s.2))
    (fun y => (i y, fun k => ⟨_, Finset.mem_biUnion.2
      ⟨(i y, k), Finset.mem_univ _, h _ (a2 y) _ k (a3 y)⟩⟩)) fun y y' e => by
      have e1 : i y = i y' := congrArg Prod.fst e
      refine Subtype.ext ((a1 y).symm.trans (Eq.trans (QuotientAddGroup.eq_iff_sub_mem.2 ?_)
        (a1 y')))
      rw [← add_sub_add_right_eq_sub _ _ b]
      refine par _ _ ⟨p (a y + b) (i y) / p (a y' + b) (i y'), funext fun k => ?_⟩
      have e2 : p (a y + b) k / p (a y + b) (i y) = p (a y' + b) k / p (a y' + b) (i y') :=
        congrArg Subtype.val (congrFun (congrArg Prod.snd e) k)
      have := a3 y
      have := a3 y'
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp at e2 ⊢
      exact e2
  exact ⟨Nat.card (K.map (QuotientAddGroup.mk' L)), Nat.card_pos.ne', fun k hk => by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
    exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨_, k, hk, rfl⟩ : K.map _)))⟩

theorem witt_subspace_prop_of_diff_on_diff_lem_2 (h : WittSubspaceStruct80 2 p)
    (G : AddSubgroup (E × T)) (L : AddSubgroup T)
    (tot : ∀ z, ∃ a, (z, a) ∈ G) (par : ∀ a b, (∃ c : ℂ, p a = c • p b) ↔ a - b ∈ L)
    (ker : ∀ a, (0, a) ∈ G → a ∈ L) (cl : IsClosed {v | ∃ (a : T) (c : ℂ), v = c • p a})
    {W : Set E} (hW : IsOpen W) (h₀ : W.Nonempty) (f : I → I → (E → ℂ)[X])
    (f₁ : ∀ i k n, DifferentiableOn ℂ ((f i k).coeff n) W)
    (f₂ : ∀ i k, ∀ z ∈ W, (f i k).map (Pi.evalRingHom _ z) ≠ 0)
    (f₃ : ∀ i k z a, z ∈ W → (z, a) ∈ G → p a i ≠ 0 →
      (f i k).eval₂ (Pi.evalRingHom _ z) (p a k / p a i) = 0) (x : E) :
    ∃ q : E → I → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
      ∀ a, (z, a) ∈ G → ∃ c : ℂ, p a = c • q z := by
  classical
  choose α hα using tot
  have cont_eq_zero_lem : ∀ {z a b}, (z, a) ∈ G → (z, b) ∈ G → a - b ∈ L := fun ha hb =>
    ker _ (by simpa using sub_mem ha hb)
  let Γ : Set (E × (I → ℂ)) := {y | ∃ a, (y.1, a) ∈ G ∧ ∃ c : ℂ, y.2 = c • p a}
  have g1 : ∀ {z a}, (z, a) ∈ G → (z, p a) ∈ closure Γ := fun ha =>
    subset_closure ⟨_, ha, 1, (one_smul _ _).symm⟩
  have g2 : ∀ {z w a b}, (z, p a) ∈ closure Γ → (w, p b) ∈ closure Γ →
      (z + w, p (a + b)) ∈ closure Γ ∧ (z - w, p (a - b)) ∈ closure Γ := fun {z w a b} ha hb => by
    obtain ⟨F, F', c1, c2, e1, e2, matrix_linear_eq_lem_9940⟩ := witt_subspace_eq_of_cont_lem h a b
    rw [← e1, ← e2]
    refine ⟨map_mem_closure₂ (f := fun y y' : E × (I → ℂ) => (y.1 + y'.1, F (y.2, y'.2)))
      (by fun_prop) ha hb ?_, map_mem_closure₂
        (f := fun y y' : E × (I → ℂ) => (y.1 - y'.1, F' (y.2, y'.2))) (by fun_prop) ha hb ?_⟩
    all_goals rintro ⟨z, _⟩ ⟨a, ha, c, rfl⟩ ⟨w, _⟩ ⟨b, hb, c', rfl⟩
    exacts [⟨_, add_mem ha hb, (matrix_linear_eq_lem_9940 c c' a b).1⟩, ⟨_, sub_mem ha hb, (matrix_linear_eq_lem_9940 c c' a b).2⟩]
  let K : AddSubgroup T :=
    { carrier := {a | (0, p a) ∈ closure Γ}
      zero_mem' := g1 G.zero_mem
      add_mem' := fun ha hb => by simpa using (g2 ha hb).1
      neg_mem' := fun ha => by simpa using (g2 (g1 G.zero_mem) ha).2 }
  obtain ⟨z₀, hz⟩ := h₀
  have coreArithmeticDef_2204 : ∀ i k a, (z₀, p a) ∈ closure Γ → p a i ≠ 0 →
      (f i k).eval₂ (Pi.evalRingHom _ z₀) (p a k / p a i) = 0 := fun i k a ha hi => by
    have ci : ∀ l, ContinuousAt (fun y : E × (I → ℂ) => y.2 l) (z₀, p a) := fun l => by fun_prop
    refine isClosed_singleton.mem_of_frequently_of_tendsto ?_ (cont_eq_of_diff_on_diff_lem_2 hW (f₁ i k)
      continuousAt_fst ((ci k).div₀ (ci i) hi) hz)
    refine ((mem_closure_iff_frequently.1 ha).and_eventually (((ci i).eventually_ne hi).and
      (continuousAt_fst.eventually (hW.mem_nhds hz)))).mono ?_
    rintro ⟨z, _⟩ ⟨⟨b, hb, c, rfl⟩, h1, h2⟩
    have := f₃ i k z b h2 hb (right_ne_zero_of_mul h1)
    rwa [← mul_div_mul_left _ _ (left_ne_zero_of_mul h1)] at this
  obtain ⟨n, n0, hn⟩ :=
    witt_subspace_ne_zero_lem_6 h.ne (K := K) (fun a b => (par a b).1) (α z₀)
    (fun i k => ((f i k).map (Pi.evalRingHom _ z₀)).roots.toFinset) fun a ha i k hi => by
      rw [Multiset.mem_toFinset, mem_roots (f₂ i k _ hz), IsRoot, ← eval₂_eq_eval_map]
      exact coreArithmeticDef_2204 i k _ (by simpa using (g2 ha (g1 (hα z₀))).1) hi
  have nn : ∀ z : E, (z, n • α ((n : ℂ)⁻¹ • z)) ∈ G := fun z => by
    have := nsmul_mem (hα ((n : ℂ)⁻¹ • z)) n
    rwa [Prod.smul_mk, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n0)] at this
  have sc : ∀ i (c : ℂ) (v : I → ℂ), c • v ≠ 0 → ((c • v) i)⁻¹ • c • v = (v i)⁻¹ • v :=
    fun i c v e => by
      rw [Pi.smul_apply, smul_eq_mul, smul_smul, mul_inv_rev,
        inv_mul_cancel_right₀ (left_ne_zero_of_smul e)]
  have matrix_linear_le_lem_368 : ∀ i z, p (α z) i ≠ 0 → ContinuousAt (fun z => (p (α z) i)⁻¹ • p (α z)) z := by
    intro i z hi
    refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
    obtain ⟨v, v1, v2⟩ := (isCompact_sphere (0 : I → ℂ) 1).ultrafilter_le_nhds'
      (U.map fun w => ((‖p (α ((n : ℂ)⁻¹ • w))‖ : ℂ)⁻¹) • p (α ((n : ℂ)⁻¹ • w)))
      (mem_map.2 (Eventually.of_forall fun w => by simp [norm_smul, h.ne]))
    obtain ⟨a, c, rfl⟩ := cl.mem_of_tendsto v2 (.of_forall fun w => ⟨_, _, rfl⟩)
    have c0 : c ≠ 0 := by rintro rfl; simp at v1
    have v3 := Tendsto.const_smul v2 c⁻¹
    simp only [inv_smul_smul₀ c0, smul_smul] at v3
    have matrix_linear_le_lem_1238 : ∀ k : ℕ, ∃ d : E → ℂ, Tendsto (fun w => d w • p (k • α ((n : ℂ)⁻¹ • w))) U
        (𝓝 (p (k • a))) := fun k => by
      induction k with
      | zero => exact ⟨fun _ => 1, by simp⟩
      | succ k ih =>
        obtain ⟨d, hd⟩ := ih
        obtain ⟨F, _, c1, -, e1, -, matrix_linear_eq_lem_9940⟩ := witt_subspace_eq_of_cont_lem h (k • a) a
        choose d' hd' using fun w => (matrix_linear_eq_lem_9940 (d w) _ (k • α ((n : ℂ)⁻¹ • w)) (α ((n : ℂ)⁻¹ • w))).1
        refine ⟨d', ?_⟩
        simp only [succ_nsmul, ← hd', ← e1]
        exact (c1.tendsto _).comp (hd.prodMk_nhds v3)
    obtain ⟨d, hd⟩ := matrix_linear_le_lem_1238 n
    have primeSpectrumIdealPrimeDef_4 : ((n : ℂ)⁻¹ • z, p a) ∈ closure Γ := mem_closure_of_tendsto
      ((Tendsto.const_smul hU _).prodMk_nhds v3) (.of_forall fun w => ⟨_, hα _, _, rfl⟩)
    obtain ⟨e, he⟩ := (par (α z) (n • a)).2 (by
      have := hn (α _ - a) (show (0, _) ∈ closure Γ by
        simpa using (g2 (g1 (hα ((n : ℂ)⁻¹ • z))) primeSpectrumIdealPrimeDef_4).2)
      simpa [smul_sub] using add_mem (cont_eq_zero_lem (hα z) (nn z)) this)
    rw [he] at hi
    beta_reduce
    rw [he, sc _ _ _ (he ▸ h.ne _)]
    refine ((((continuous_apply i).continuousAt.inv₀ (right_ne_zero_of_mul hi)).smul
      continuousAt_id).tendsto.comp hd).congr' ((hd.eventually_ne (h.ne _)).mono fun w hw => ?_)
    obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := (par _ _).2 (cont_eq_zero_lem (hα w) (nn w))
    beta_reduce
    rw [matrix_linear_eq_zero_lem_1192, sc _ _ _ (matrix_linear_eq_zero_lem_1192 ▸ h.ne _)]
    exact sc _ _ _ hw
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne (α z₀))
  have o : IsOpen {z | p (α z) i ≠ 0} := isOpen_iff_mem_nhds.2 fun z e =>
    ((((continuous_apply i).continuousAt.comp (matrix_linear_le_lem_368 i z e)).eventually_ne (y := 0)
      (by simpa using e)).mono fun w hw => by simpa using hw :)
  obtain ⟨W', abelianHeightsDef_260, complexAnalyticDef_38, ⟨z₁, complexAnalyticDef_128⟩, complexAnalyticDef_66⟩ : ∃ W' ⊆ W ∩ {z | p (α z) i ≠ 0}, IsOpen W' ∧ W'.Nonempty ∧
      ∀ k ∈ Finset.univ, DifferentiableOn ℂ (fun z => ((p (α z) i)⁻¹ • p (α z)) k) W' := by
    induction (Finset.univ : Finset I) using Finset.induction_on with
    | empty => exact ⟨_, subset_rfl, hW.inter o, ⟨z₀, hz, hi⟩, by simp⟩
    | insert k s _ ih =>
      obtain ⟨W₁, a1, a2, ⟨y, a3⟩, polynomial_rings_le_lem_1128⟩ := ih
      obtain ⟨W₂, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ :=
        diff_on_diff_exists_of_cont_lem a2 (r := fun z => ((p (α z) i)⁻¹ • p (α z)) k)
        (fun z e => (continuous_apply k).continuousAt.comp (matrix_linear_le_lem_368 i z (a1 e).2)) _ (f i k) le_rfl
        (fun n => (f₁ i k n).mono fun z e => (a1 e).1) ⟨y, a3, f₂ i k y (a1 a3).1⟩
        fun z e => by simpa [div_eq_inv_mul] using f₃ i k z _ (a1 e).1 (hα z) (a1 e).2
      exact ⟨W₂, mvpoly_poly_eq_lem_1986.trans a1, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, Finset.forall_mem_insert .. |>.2
        ⟨polynomial_rings_exists_lem_690, fun k hk => (polynomial_rings_le_lem_1128 k hk).mono mvpoly_poly_eq_lem_1986⟩⟩
  obtain ⟨Φ, h1, h2⟩ := diff_eq_lem_96 h
  obtain ⟨i', hi'⟩ := Function.ne_iff.1 (h.ne (α z₁ - α (x - z₁)))
  let q : E → I → ℂ := fun z k => Φ k i' ((p (α (z - (x - z₁))) i)⁻¹ • p (α (z - (x - z₁))),
    (1 : ℂ) • p (α (x - z₁)))
  have witt_subspace_eq_lem_336 : ∀ z, q z = ((p (α (z - (x - z₁))) i)⁻¹ ^ 2 * p (α (z - (x - z₁)) - α (x - z₁)) i') •
      p (α (z - (x - z₁)) + α (x - z₁)) := fun z => funext fun k => by
    simp only [q, h2, Pi.smul_apply, smul_eq_mul]
    ring
  have core_arithmetic_exists_lem_182 : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z := by
    have : ∀ᶠ z in 𝓝 x, z - (x - z₁) ∈ W' := (continuousAt_id.sub continuousAt_const).eventually
      (complexAnalyticDef_38.mem_nhds (by simpa using complexAnalyticDef_128))
    refine this.mono fun z e => differentiableAt_pi.2 fun k => (h1 k i' _).comp z (.prodMk
      (differentiableAt_pi.2 fun l => ?_) (differentiableAt_const _))
    exact ((complexAnalyticDef_66 l (Finset.mem_univ l)).differentiableAt (complexAnalyticDef_38.mem_nhds e)).comp z
      (differentiableAt_id.sub_const _)
  refine ⟨q, (core_arithmetic_exists_lem_182.and (core_arithmetic_exists_lem_182.self_of_nhds.continuousAt.eventually_ne (y := 0) ?_)).mono
    fun z e => ⟨e.1, fun a ha => ?_⟩⟩
  · rw [witt_subspace_eq_lem_336, sub_sub_cancel]
    exact smul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (abelianHeightsDef_260 complexAnalyticDef_128).2)) hi') (h.ne _)
  · obtain ⟨c, hc⟩ := (par _ _).2 (cont_eq_zero_lem ha (by simpa using add_mem (hα (z - (x - z₁))) (hα (x - z₁))))
    have := e.2
    rw [witt_subspace_eq_lem_336] at this ⊢
    exact ⟨c * _⁻¹, by rw [mul_smul, inv_smul_smul₀ (left_ne_zero_of_smul this), hc]⟩

end ExplicitBounds.WittSubspaceNs492

section

open ExplicitBounds.AbelianVariety ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace ExplicitBounds.WittSubspaceNs492

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : artinGaloisDef_1604} {e : artinGaloisDef_782 →+* ℂ} {B : SchemesCurvesPointsNs M}
    {w : B.X ⟶ B.X}
  {j : MatrixStruct42 (Fin g) →+ SchemesCurvesPointsNs2 B (e.comp (algebraMap M artinGaloisDef_782))} {σ : RingAut ℂ}
section WittSubspaceNs1056
variable {W : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {T : W →ₗ[ℚ] W}

def IsMatrixDetSumNeZeroPred (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) {κ : Type} [Fintype κ] (e f : κ → W) (w : W) : W :=
  w - (∑ i, β w (f i) • e i - ∑ i, β w (e i) • f i)

end WittSubspaceNs1056

theorem det_ne_zero_of_matrix_lem_4 {E : Matrix (Fin g) (Fin g) ℂ} (h : H.PosDef) {c : ℝ}
    (hc : 0 < c)
    (artin_galois_prop_of_ideal_lem_22 : ∀ i j, ((Nᴴ * H * N) i j).im = 0) (complexAnalyticDef_42 : ∀ i j, ((Eᴴ * H * E) i j).im = 0)
    (coreArithmeticDef_570 : ∀ i j, ((Nᴴ * H * E) i j).im = if i = j then c else 0) :
    N.det ≠ 0 ∧ ComplexAnalyticNs12 (N⁻¹ * E) := by
  have real : ∀ {A : Matrix (Fin g) (Fin g) ℂ}, (∀ i j, (A i j).im = 0) → A.map star = A :=
    fun hA => Matrix.ext fun i j => Complex.conj_eq_iff_im.2 (hA i j)
  have val_lt_lem_128 : ∀ (A : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ),
      star (A *ᵥ z) = A.map star *ᵥ star z := fun A z => by
    ext i; simp [mulVec, dotProduct]
  have mm : ∀ A B : Matrix (Fin g) (Fin g) ℂ, (A * B).map star = A.map star * B.map star :=
    fun A B => by ext i j; simp [mul_apply]
  have matrix_linear_le_lem_368 : ∀ A : Matrix (Fin g) (Fin g) ℂ, Aᴴ = (A.map star)ᵀ := fun A => rfl
  have c0 : (2 * Complex.I * c : ℂ) ≠ 0 := by simp [hc.ne']
  have convexMeasureDef_96 : Nᴴ * H * E - (Nᴴ * H * E).map star = (2 * Complex.I * c : ℂ) • 1 := by
    ext i j
    have := coreArithmeticDef_570 i j
    rw [Matrix.sub_apply, map_apply, Complex.star_def, Complex.sub_conj, this, Matrix.smul_apply,
      Matrix.one_apply]
    split_ifs <;> simp
    ring
  have inj : ∀ z, N *ᵥ z = 0 → z = 0 := fun z hz => by
    have h1 : (Nᴴ * H * N) *ᵥ star z = 0 := by
      rw [← real artin_galois_prop_of_ideal_lem_22, ← val_lt_lem_128, ← mulVec_mulVec, hz, mulVec_zero, star_zero]
    have h2 : N *ᵥ star z = 0 := by
      by_contra hn
      have := h.dotProduct_mulVec_pos hn
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h1] at this
      simp at this
    have h3 : ∀ y, N *ᵥ y = 0 → (Nᴴ * H * E)ᴴ *ᵥ y = 0 := fun y hy => by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← mulVec_mulVec,
        ← mulVec_mulVec, hy, mulVec_zero, mulVec_zero]
    have h4 := congrArg star (h3 _ h2)
    rw [val_lt_lem_128, star_star, star_zero] at h4
    have h5 : (Nᴴ * H * E)ᴴ.map star = (Nᴴ * H * E)ᵀ := Matrix.ext fun _ _ => star_star _
    have core_arithmetic_eq_lem_23628 := congrArg (fun A => Aᵀ *ᵥ z) convexMeasureDef_96
    simp only [transpose_sub, sub_mulVec] at core_arithmetic_eq_lem_23628
    rw [← h5, h4, ← matrix_linear_le_lem_368, h3 z hz, transpose_smul, transpose_one, smul_mulVec, one_mulVec,
      sub_zero] at core_arithmetic_eq_lem_23628
    exact (smul_eq_zero.1 core_arithmetic_eq_lem_23628.symm).resolve_left c0
  have inj' : Function.Injective N.mulVec :=
    (injective_iff_map_eq_zero N.mulVecLin).2 inj
  have d0 : N.det ≠ 0 := fun h0 => by
    obtain ⟨v, v0, core_arithmetic_eq_lem_15176⟩ := exists_mulVec_eq_zero_iff.2 h0
    exact v0 (inj v core_arithmetic_eq_lem_15176)
  have hG := h.conjTranspose_mul_mul_same inj'
  obtain ⟨Ω, rfl⟩ : ∃ Ω, E = N * Ω := ⟨N⁻¹ * E, by rw [mul_nonsing_inv_cancel_left _ _ d0.isUnit]⟩
  rw [nonsing_inv_mul_cancel_left _ _ d0.isUnit]
  refine ⟨d0, ?_⟩
  have e1 : Nᴴ * H * (N * Ω) = Nᴴ * H * N * Ω := by simp only [Matrix.mul_assoc]
  have e2 : (N * Ω)ᴴ * H * (N * Ω) = Ωᴴ * (Nᴴ * H * N * Ω) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e1] at convexMeasureDef_96
  rw [e2] at complexAnalyticDef_42
  have matrixLinearDef_1292 := real artin_galois_prop_of_ideal_lem_22
  generalize Nᴴ * H * N = G at *
  have subsetLogPrice : Gᵀ = G := by rw [← matrixLinearDef_1292, ← matrix_linear_le_lem_368, hG.1.eq, matrixLinearDef_1292]
  rw [mm, matrixLinearDef_1292] at convexMeasureDef_96
  have linear_recurrence_eq_lem_486 : G * Ω.map star = G * Ω - (2 * Complex.I * c : ℂ) • 1 := by rw [← convexMeasureDef_96]; abel
  have linear_recurrence_eq_lem_500 : Ωᴴ * G = Ωᵀ * G - (2 * Complex.I * c : ℂ) • 1 := by
    have := congrArg transpose linear_recurrence_eq_lem_486
    rwa [transpose_mul, transpose_sub, transpose_mul, subsetLogPrice, transpose_smul, transpose_one] at this
  have linear_recurrence_eq_lem_320 := real complexAnalyticDef_42
  have linear_recurrence_eq_lem_844 : Ωᴴ.map star = Ωᵀ := by ext; simp
  rw [mm, mm, matrixLinearDef_1292, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_486, ← Matrix.mul_assoc Ωᴴ, linear_recurrence_eq_lem_500, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc, sub_right_inj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul] at linear_recurrence_eq_lem_320
  have IsMatrixSumEqPred2 : Ωᵀ = Ω := smul_right_injective _ c0 linear_recurrence_eq_lem_320
  refine ⟨IsMatrixSumEqPred2, ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Fin g) (Fin g) ℂ, Y = (Ω.map Complex.im).map (↑) := ⟨_, rfl⟩
  have core_arithmetic_le_lem_1694 : Ω - Ω.map star = (2 * Complex.I : ℂ) • Y := by
    ext i j
    rw [Matrix.sub_apply, map_apply, Complex.star_def, Complex.sub_conj, hY]
    simp
    ring
  have y2 : G * Y = (c : ℂ) • 1 := by
    rw [← Matrix.mul_sub, core_arithmetic_le_lem_1694, Matrix.mul_smul, mul_smul _ (c : ℂ)] at convexMeasureDef_96
    exact smul_right_injective _ (by simp) convexMeasureDef_96
  have h_val_hyp_172 : Y = (c : ℂ) • G⁻¹ := by
    have := congrArg (G⁻¹ * ·) y2
    simpa only [nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 hG.isUnit),
      Matrix.mul_smul, Matrix.mul_one] using this
  have IsWittSubspaceLtPred50 : Y.PosDef := h_val_hyp_172 ▸ hG.inv.smul (by exact_mod_cast hc)
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simpa using congrArg Complex.im (congrFun (congrFun IsMatrixSumEqPred2 i) j)
  · have := IsWittSubspaceLtPred50.dotProduct_mulVec_pos (x := matrixDef_856 x) fun h0 => hx (funext fun i => by
      simpa [matrixDef_856] using congrFun h0 i)
    have e : star (matrixDef_856 x) ⬝ᵥ Y *ᵥ matrixDef_856 x =
      ((star x ⬝ᵥ Ω.map Complex.im *ᵥ x : ℝ) : ℂ) := by
      simp [hY, matrixDef_856, dotProduct, mulVec]
    rw [e] at this
    exact_mod_cast this

theorem witt_subspace_eq_lem_2638 (h : ComplexAnalyticNs12 Ω) {a b : MatrixStruct42 (Fin g)}
    (e : matrixDef_640 Ω a = matrixDef_640 Ω b) : a = b := by
  obtain ⟨P, hP⟩ := h.complex_analytic_eq_lem_676
  exact P.injective (by rwa [hP])

end ExplicitBounds.WittSubspaceNs492

end

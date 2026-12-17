import Proofs.Matrix.MatrixLinearMapRingHomEq13
import Proofs.Matrix.MatrixComplexEventuallyNeZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.Ab
open Matrix Complex Filter Topology aux_sym_6671.aux_sym_10665.P
open MvPolynomial (eval isHomogeneous_one isHomogeneous_zero)
open aux_sym_10665 (aux_sym_364)
open aux_sym_298.aux_sym_9507 (aux_lem_7335)
variable {D : AuxStruct54} (K : AuxStruct76 D) (aux_sym_7353 : mvpolyTraceRingHomDef) {d : aux_sym_8668 D} {ι : Type}

theorem nhds_exists_of_complex_analytic_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : ι → E → ℂ} {v : E} (a : ∀ i, AnalyticAt ℂ (F i) v)
    (s : Finset ι) (h : ∀ᶠ w in 𝓝 v, ∏ i ∈ s, F i w = 0) : ∃ i, F i =ᶠ[𝓝 v] 0 := by
  induction s using Finset.cons_induction with
  | empty => exact (one_ne_zero h.self_of_nhds).elim
  | cons i s m ih =>
    simp only [Finset.prod_cons] at h
    exact (aux_sym_94 (a i) (Finset.analyticAt_fun_prod s fun i _ => a i) h).elim (⟨i, ·⟩) ih
theorem aux_sym_9502 {S : Set (aux_sym_3583 D.n ℝ)} (o : AuxNs231 D S) {x : aux_sym_3583 D.n ℝ} (h : x ∈ S) : 𝓝[S] x = 𝓝[D.X] x :=
  le_antisymm (nhdsWithin_mono _ fun z e => (o z e).1) (nhdsWithin_le_of_mem (o x h).2)
theorem aux_lem_18622 (c : aux_sym_298.AuxStruct68 D) {S : Set (aux_sym_3583 D.n ℝ)} (o : AuxNs231 D S) : LocallyPathConnectedSpace S :=
  (IsOpenEmbedding.of_continuous_injective_isOpenMap (f := fun x : S => c.cd x) (c.aux_sym_5420.2.mono fun z e => (o z e).1).restrict
    (fun x z e => Subtype.ext ((c.bij.2 _ (o x x.2).1).2.1.symm.trans ((congrArg c.pt e).trans (c.bij.2 _ (o z z.2).1).2.1)))
    (.of_nhds_le fun x W m => (((aux_lem_29810 c (o x x.2).1).1 (aux_sym_9502 o x.2 ▸ (aux_lem_20678 x (p := fun z => c.cd z ∈ W)).2 m)).and
      (c.op.1.eventually_mem (c.bij.2 _ (o x x.2).1).1)).mono fun v e => (c.bij.1 v e.2).2 ▸ e.1)).locallyPathConnectedSpace

include aux_sym_7353
theorem prod_mem_of_finset_lem_28 {k : ι → ℕ} {f f' : ι → aux_sym_6710 D} (h : ∀ i, K.J d (k i) (f i) (f' i)) (s : Finset ι) :
    K.J d (∑ i ∈ s, k i) (fun y => ∏ i ∈ s, f i y) fun y => ∏ i ∈ s, f' i y := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa only [map_one, mul_zero, Finset.sum_empty, Finset.prod_empty] using
      (aux_sym_7353 D K d).2.2.2.2.1 Empty 0 0 0 0 1 (fun i => i.elim) (isHomogeneous_one _ _)
  | cons i s m ih =>
    simp only [Finset.prod_cons, Finset.sum_cons]
    exact (((aux_sym_7353 D K d).2.2.2.1 _ _ _ (h i)).2.2.2.2 _ _ _ 1 ih).1
theorem sum_mem_of_finset_lem_31 {k : ℕ} {f f' : ι → aux_sym_6710 D} (h : ∀ i, K.J d k (f i) (f' i)) (s : Finset ι) :
    K.J d k (fun y => ∑ i ∈ s, f i y) fun y => ∑ i ∈ s, f' i y := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa only [map_zero, one_mul, Finset.sum_empty] using
      (aux_sym_7353 D K d).2.2.2.2.1 Empty 1 k 0 0 0 (fun i => i.elim) (isHomogeneous_zero _ _ _)
  | cons i s m ih =>
    have := (((aux_sym_7353 D K d).2.2.2.1 _ _ _ (h i)).2.2.2.2 _ _ _ 1 ih).2 rfl
    rw [map_one, one_smul, one_smul] at this
    simp only [Finset.sum_cons]
    exact this

omit aux_sym_7353 in
theorem aux_sym_205 (cn : aux_sym_10665.auxDef_10560) (aux_sym_6198 : aux_sym_10665.subalgebraComplexDef_3) [Fintype ι] {k : ι → ℕ} {f : ι → aux_sym_6710 D} (h : ∀ i, aux_sym_9784 D (k i) (f i)) :
    ∃ (B : Type) (_ : Fintype B) (ρ : B → aux_sym_5527 D.n), (∀ b, ρ b ∈ D.aux_sym_5807 3 ∧ ∀ i, aux_sym_9784 D (k i) (aux_sym_10665.aux_sym_120 D (ρ b) (k i) (f i))) ∧
      (∀ γ ∈ D.aux_sym_5807 3, ∃ b, ∀ i, ∀ y ∈ D.X, aux_sym_10665.aux_sym_120 D γ (k i) (f i) y = aux_sym_10665.aux_sym_120 D (ρ b) (k i) (f i) y) ∧
      (∀ b b', (∀ i, ∀ y ∈ D.X, aux_sym_10665.aux_sym_120 D (ρ b) (k i) (f i) y = aux_sym_10665.aux_sym_120 D (ρ b') (k i) (f i) y) → b = b') ∧
      ∀ w : B ⊕ B → ι, D.AuxStruct153 3 (∑ t, k (w t)) fun y => ∑ b, ∏ t, aux_sym_10665.aux_sym_120 D (ρ b) (k (w t)) (f (w t)) y := by
  let Ψ := fun γ i (y : D.X) => aux_sym_10665.aux_sym_120 D γ (k i) (f i) y
  have aux_sym_4494 : (Ψ '' D.aux_sym_5807 3).Finite := (Set.Finite.pi' fun i => (h i).2).subset (by rintro _ ⟨γ, a, rfl⟩ i; exact ⟨γ, a, rfl⟩)
  have := aux_sym_4494.fintype
  choose ρ h_step_16186 aux_sym_5470 using fun b : Ψ '' D.aux_sym_5807 3 => b.2
  have aux_sym_5355 := fun b i => ((aux_sym_6198 D).2.2 _ (k i) _ (aux_lem_7335 (h_step_16186 b))).1 (h i).1
  have c1 : ∀ γ ∈ D.aux_sym_5807 3, ∃ b, ∀ i, ∀ y ∈ D.X, aux_sym_10665.aux_sym_120 D γ (k i) (f i) y = aux_sym_10665.aux_sym_120 D (ρ b) (k i) (f i) y := fun γ a =>
    ⟨⟨_, γ, a, rfl⟩, fun i y hy => (congrFun (congrFun (aux_sym_5470 ⟨_, γ, a, rfl⟩) i) ⟨y, hy⟩).symm⟩
  have c2 : ∀ b b', (∀ i, ∀ y ∈ D.X, aux_sym_10665.aux_sym_120 D (ρ b) (k i) (f i) y = aux_sym_10665.aux_sym_120 D (ρ b') (k i) (f i) y) → b = b' := fun b b' e =>
    Subtype.ext ((aux_sym_5470 b).symm.trans ((funext fun i => funext fun y : D.X => e i y y.2).trans (aux_sym_5470 b')))
  refine ⟨_, this, ρ, fun b => ⟨h_step_16186 b, fun i => ⟨aux_sym_5355 b i, (h i).2.subset ?_⟩⟩, c1, c2, fun w => ⟨aux_sym_5526 _ fun b =>
    Finset.prod_fn Finset.univ (fun t => aux_sym_10665.aux_sym_120 D (ρ b) (k (w t)) (f (w t))) ▸ (aux_sym_10006 D).prod_mem fun t _ => aux_sym_5355 b _,
      fun δ a y hy => ?_⟩⟩
  · rintro _ ⟨γ, a, rfl⟩
    exact ⟨_, mul_mem (h_step_16186 b) a, funext fun y : D.X => (aux_sym_7718 cn a y.2).symm⟩
  choose π hπ using fun b => c1 _ (mul_mem (h_step_16186 b) a)
  have e : ∀ b i, ∀ y ∈ D.X, aux_sym_10665.aux_sym_120 D (ρ b) (k i) (f i) (aux_sym_47 δ y) = D.aux_sym_9256 (aux_sym_364 D δ) y ^ k i * aux_sym_10665.aux_sym_120 D (ρ (π b)) (k i) (f i) y :=
    fun b i y hy => by
      rw [← hπ b i y hy, ← aux_sym_7718 cn a hy]
      exact (mul_div_cancel₀ _ (pow_ne_zero _ (aux_sym_8275 cn (aux_lem_7335 a) hy).1)).symm
  have aux_sym_8152 : Function.Bijective π := Finite.injective_iff_bijective.1 fun b b' p => c2 b b' fun i y hy => by
    have m := aux_sym_9938 (aux_lem_7335 (inv_mem a)) hy
    rw [← aux_sym_3653 δ⁻¹ y, inv_inv, e b i _ m, e b' i _ m, p]
  simp only [e _ _ y hy, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  exact congrArg _ (aux_sym_8152.sum_comp fun b => ∏ t, aux_sym_10665.aux_sym_120 D (ρ b) (k (w t)) (f (w t)) y)

omit K in
theorem aux_lem_13823 (cn : aux_sym_10665.auxDef_10560) (aux_sym_6198 : aux_sym_10665.subalgebraComplexDef_3) (aux_sym_822 : aux_sym_7375) (aux_sym_2 : aux_sym_6966) (id : auxDef_4442) (pf : aux_sym_7729) (aux_sym_3724 : auxDef_11151) (un : auxDef_10752) : auxDef_10205 :=
    fun D K k r θ h_step_3882 c θ' S ι _ j f o _ ex m aux_sym_7980 rk => by
  have := aux_lem_18622 K.toAuxStruct68 o
  obtain ⟨e, aux_sym_1889, -⟩ := aux_sym_2 D
  let J : Option ι → ℕ := fun i => i.elim 0 j
  let F : Option ι → aux_sym_6710 D := fun i => i.elim 1 f
  have s1 : ∀ γ, aux_sym_10665.aux_sym_120 D γ (k * J none) (F none) = 1 := fun γ => funext fun y => (congrArg (1 / ·) (pow_zero _)).trans (div_one _)
  have aux_sym_4399 : ∀ i, aux_sym_9784 D (k * J i) (F i) := Option.rec ⟨(aux_sym_10006 D).one_mem, (Set.finite_singleton 1).subset (by
    rintro _ ⟨γ, -, rfl⟩; exact funext fun y => congrFun (s1 γ) y)⟩ rk
  obtain ⟨B, _, ρ, r1, r2, aux_sym_1252, aux_sym_8663⟩ := aux_sym_205 cn aux_sym_6198 aux_sym_4399
  have : Nonempty B := (r2 1 (one_mem _)).nonempty
  simp only [← Finset.mul_sum] at aux_sym_8663
  choose P hP aux_sym_2418 using fun w => h_step_3882.2.2.2.2 _ _ (aux_sym_8663 w)
  have aux_sym_4629 := fun (d : aux_sym_8668 D) i f h => (aux_sym_3724 D K _ f _ d.ok.1 ((pf D K k r θ h_step_3882 _ d.ok.1 i).1 f h)).1 d rfl
  have aux_sym_1952 := fun (d : aux_sym_8668 D) k f f' h => ((aux_sym_7353 D K d).2.2.2.1 k f f' h).2.2.2.1
  let AuxStruct77 := fun x (G : aux_sym_3583 D.n ℝ → Option ι → ℂ) => ∃ d, aux_sym_6738 K k θ θ' c.σ x d ∧ ∀ i, K.J d (k * J i) (F i) (G · i)
  have cg : ∀ x, ∀ g g', AuxStruct77 x g → g =ᶠ[𝓝[D.X] x] g' → AuxStruct77 x g' := fun x g g' ⟨d, a, b⟩ h =>
    ⟨d, a, fun i => (aux_sym_1952 d _ _ _ (b i) _).2 (a.2.1 ▸ h.mono fun z p => congrFun p i)⟩
  have aux_sym_2072 : ∀ x ∈ S, ∃ g : B → aux_sym_3583 D.n ℝ → Option ι → ℂ, (∀ b i, complexEventuallyNhdsDef_25 D (g b · i) x) ∧ (∀ᶠ z in 𝓝[D.X] x, (∀ b, g b z none = 1) ∧
      ∀ w : B ⊕ B → Option ι, ∑ b, ∏ t, g b z (w t) = eval (θ' z) ((P w).map (c.σ : ℂ →+* ℂ))) ∧ (∀ b, AuxStruct77 x (g b)) ∧
      (∀ h, AuxStruct77 x h → ∃ b, g b =ᶠ[𝓝[D.X] x] h) ∧ ∀ b b', g b =ᶠ[𝓝[D.X] x] g b' → b = b' := fun x hx => by
    obtain ⟨d, d1, rfl, d3⟩ := ex x hx
    choose g hg using fun b i => aux_sym_4629 d _ _ ((r1 b).2 i)
    refine ⟨fun b z i => g b i z, fun b i => ((aux_sym_7353 D K d).2.2.2.1 _ _ _ (hg b i)).2.1, (eventually_all.2 fun b =>
      (aux_sym_1952 d _ _ _ (hg b none) 1).1 ?_).and (eventually_all.2 fun w => (aux_sym_1952 d _ _ _ (sum_mem_of_finset_lem_31 K aux_sym_7353 (fun b => prod_mem_of_finset_lem_28 K aux_sym_7353
        (fun t => hg b (w t)) Finset.univ) Finset.univ) _).1 ?_), fun b => ?_, fun h ⟨d', a, p⟩ => ?_, fun b b' p => aux_sym_1252 b b' fun i => ?_⟩
    · rw [s1]
      exact prod_mem_of_finset_lem_28 K aux_sym_7353 (k := fun i : Empty => 0) (f := 0) (f' := 0) (fun i => i.elim) ∅
    · rw [← Finset.mul_sum, ← d1]
      exact (nhds_iff_lem K aux_sym_7353 ((aux_sym_7353 D K d).2.2.2.2.1 _ _ _ _ _ _ d3 (hP w))).2 (eventually_mem_nhdsWithin.mono fun z p => (aux_sym_2418 w z p).symm)
    · obtain ⟨d', a1, a2, a3⟩ := aux_sym_8248 K cn aux_sym_822 aux_sym_7353 d (r1 b).1
      exact ⟨d', ⟨a1.trans d1, a2, fun i => a3 _ _ _ ((nhds_iff_lem K aux_sym_7353 (d3 i)).2 (eventually_mem_nhdsWithin.mono fun z p =>
        (aux_eq_lem_11283 cn (h_step_3882.2.2.1 i) (r1 b).1 p).symm))⟩, fun i => a3 _ _ _ (hg b i)⟩
    · obtain ⟨-, β, aux_sym_8407, -, -, aux_sym_6691⟩ := un D K k r θ h_step_3882 e d d' θ' aux_sym_1889 d3 (a.1.trans d1.symm) a.2.1 a.2.2
      obtain ⟨b, q⟩ := r2 β aux_sym_8407
      exact ⟨b, (eventually_all.2 fun i => (aux_sym_1952 d _ _ _ (hg b i) _).1 ((nhds_iff_lem K aux_sym_7353 ((aux_sym_6691 _ _ _).1 (p i))).2
        (eventually_mem_nhdsWithin.mono (q i)))).mono fun z => funext⟩
    · exact (id D _).2.2 _ D.X (fun z p => ⟨p, self_mem_nhdsWithin⟩) isPreconnected_connectedComponentIn
        (fun z p => ⟨(id D _).1.1 ((r1 b).2 i).1.1 z p, (id D _).1.1 ((r1 b').2 i).1.1 z p⟩) _ d.ok.1
        ((nhds_iff_lem K aux_sym_7353 ((aux_sym_1952 d _ _ _ (hg b i) _).2 (p.mono fun z q => congrFun q i))).1 (hg b' i))
  choose h₀ hh using fun i => aux_sym_4629 c _ _ (aux_sym_4399 i)
  obtain ⟨G, g1, g2⟩ := mono (AuxStruct77 := AuxStruct77) (B := B) (fun x hx g g' a b => cg x g g' a (aux_sym_9502 o hx ▸ b)) (fun x₀ hx₀ => by
    obtain ⟨g₀, a1, a2, -⟩ := aux_sym_2072 x₀ hx₀
    refine ⟨g₀, ?_⟩
    filter_upwards [self_mem_nhdsWithin, (aux_sym_9502 o hx₀).le (eventually_eventually_nhdsWithin.2 a2), (aux_sym_9502 o hx₀).le
      (eventually_all.2 fun b => eventually_all.2 fun i => ((id D _).2.1 _ (o _ hx₀).1 (a1 b i)).2.1)] with x hx a2 a1
    obtain ⟨g, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ := aux_sym_2072 x hx
    have aux_sym_4537 := (o x hx).1
    have : ∀ b, ∃ b', g b =ᶠ[𝓝[D.X] x] g₀ b' := fun b => by
      by_contra! n
      choose i hi using fun b' => not_forall.1 fun p : ∀ i, ∀ᶠ z in 𝓝[D.X] x, g b z i = g₀ b' z i =>
        n b' ((eventually_all.2 p).mono fun z => funext)
      obtain ⟨b', p⟩ := nhds_exists_of_complex_analytic_lem (fun b' => ((aux_sym_9192 K.toAuxStruct68 aux_sym_4537).1 (aux_sym_8407 b (i b'))).sub ((aux_sym_9192 K.toAuxStruct68 aux_sym_4537).1 (a1 b' (i b'))))
        Finset.univ (((aux_lem_29810 K.toAuxStruct68 aux_sym_4537).1 (aux_sym_6691.and a2)).mono fun v ⟨p, q⟩ =>
          (aux_sym_7527 _ _ p.1 q.1 (fun w => (p.2 w).trans (q.2 w).symm) b).elim fun b' p =>
            Finset.prod_eq_zero (Finset.mem_univ b') (sub_eq_zero.2 (congrFun p _)))
      exact hi b' ((aux_lem_29810 K.toAuxStruct68 aux_sym_4537).2 (p.mono fun v => sub_eq_zero.1))
    choose π hπ using this
    have sj := Finite.injective_iff_surjective.1 fun b b' (p : π b = π b') => aux_sym_7089 b b' ((hπ b).trans (p ▸ (hπ b').symm))
    rw [aux_sym_9502 o hx]
    refine ⟨sj.forall.2 fun b => cg _ _ _ (aux_sym_5404 b) (hπ b), fun h p => ?_⟩
    obtain ⟨b, q⟩ := aux_sym_9087 h p
    exact ⟨π b, (hπ b).symm.trans q, sj.forall.2 fun b' q' => congrArg π (aux_sym_7089 _ _ ((hπ b').trans (q'.trans q.symm)))⟩)
    m (g₀ := fun z i => h₀ i z) ⟨c, ⟨rfl, rfl, aux_sym_7980⟩, hh⟩
  exact ⟨fun i z => G z (some i), fun i => (aux_sym_1952 c _ _ _ (hh (some i)) _).2 (aux_sym_9502 o m ▸ g1.mono fun z p => congrFun p _),
    fun x hx => (g2 x hx).imp fun d a => ⟨a.1, fun i => a.2 (some i)⟩⟩

end aux_sym_6671.aux_sym_2962.Ab

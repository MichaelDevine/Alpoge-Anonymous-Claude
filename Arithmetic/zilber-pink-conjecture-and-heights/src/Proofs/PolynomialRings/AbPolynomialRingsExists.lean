import Proofs.CoreArithmetic.AbCoreArithmeticEventually
import Proofs.CoreArithmetic.AbPolynomialRings558

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.Ab
open Matrix Complex Filter Topology PureShimura.CombinatoricsGraphNs1064.P
open MvPolynomial (eval isHomogeneous_one isHomogeneous_zero)
open CombinatoricsGraphNs1064 (IsAbsPropPred2)
open ComplexAnalyticNs6.WittSubspaceNs1056 (combinatorics_graph_le_lem_676)
variable {D : PolynomialRingsNs280} (K : CoreArithmeticNs812 D) (det_deriv_eq_lem_6 : IsBijIffPred) {d : CoreArithmeticNs3204 D} {ι : Type}

theorem polynomial_rings_exists_of_prod_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : ι → E → ℂ} {v : E} (a : ∀ i, AnalyticAt ℂ (F i) v)
    (s : Finset ι) (h : ∀ᶠ w in 𝓝 v, ∏ i ∈ s, F i w = 0) : ∃ i, F i =ᶠ[𝓝 v] 0 := by
  induction s using Finset.cons_induction with
  | empty => exact (one_ne_zero h.self_of_nhds).elim
  | cons i s m ih =>
    simp only [Finset.prod_cons] at h
    exact (matrix_linear_prop_of_mvpoly_poly_lem_2 (a i) (Finset.analyticAt_fun_prod s fun i _ => a i) h).elim (⟨i, ·⟩) ih
theorem normSumDef_16 {S : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (o : CoreArithmeticNs112 D S) {x : IsPolynomialRingsEqPred490 D.n ℝ} (h : x ∈ S) : 𝓝[S] x = 𝓝[D.X] x :=
  le_antisymm (nhdsWithin_mono _ fun z e => (o z e).1) (nhdsWithin_le_of_mem (o x h).2)
theorem polynomial_rings_eq_lem_4114 (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) {S : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (o : CoreArithmeticNs112 D S) : LocallyPathConnectedSpace S :=
  (IsOpenEmbedding.of_continuous_injective_isOpenMap (f := fun x : S => c.cd x) (c.matrix_linear_eq_lem_6810.2.mono fun z e => (o z e).1).restrict
    (fun x z e => Subtype.ext ((c.bij.2 _ (o x x.2).1).2.1.symm.trans ((congrArg c.pt e).trans (c.bij.2 _ (o z z.2).1).2.1)))
    (.of_nhds_le fun x W m => (((poly_iff_lem_26 c (o x x.2).1).1 (normSumDef_16 o x.2 ▸ (core_arithmetic_eq_lem_15990 x (p := fun z => c.cd z ∈ W)).2 m)).and
      (c.op.1.eventually_mem (c.bij.2 _ (o x x.2).1).1)).mono fun v e => (c.bij.1 v e.2).2 ▸ e.1)).locallyPathConnectedSpace

include det_deriv_eq_lem_6
theorem card_prod_mem_lem_52 {k : ι → ℕ} {f f' : ι → IsMatrixDetPrimeExistsPred2 D} (h : ∀ i, K.J d (k i) (f i) (f' i)) (s : Finset ι) :
    K.J d (∑ i ∈ s, k i) (fun y => ∏ i ∈ s, f i y) fun y => ∏ i ∈ s, f' i y := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa only [map_one, mul_zero, Finset.sum_empty, Finset.prod_empty] using
      (det_deriv_eq_lem_6 D K d).2.2.2.2.1 Empty 0 0 0 0 1 (fun i => i.elim) (isHomogeneous_one _ _)
  | cons i s m ih =>
    simp only [Finset.prod_cons, Finset.sum_cons]
    exact (((det_deriv_eq_lem_6 D K d).2.2.2.1 _ _ _ (h i)).2.2.2.2 _ _ _ 1 ih).1
theorem sum_mem_of_card_lem_6 {k : ℕ} {f f' : ι → IsMatrixDetPrimeExistsPred2 D} (h : ∀ i, K.J d k (f i) (f' i)) (s : Finset ι) :
    K.J d k (fun y => ∑ i ∈ s, f i y) fun y => ∑ i ∈ s, f' i y := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa only [map_zero, one_mul, Finset.sum_empty] using
      (det_deriv_eq_lem_6 D K d).2.2.2.2.1 Empty 1 k 0 0 0 (fun i => i.elim) (isHomogeneous_zero _ _ _)
  | cons i s m ih =>
    have := (((det_deriv_eq_lem_6 D K d).2.2.2.1 _ _ _ (h i)).2.2.2.2 _ _ _ 1 ih).2 rfl
    rw [map_one, one_smul, one_smul] at this
    simp only [Finset.sum_cons]
    exact this

omit det_deriv_eq_lem_6 in
theorem IsSubmoduleIffPred (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (polynomialRingsDef_692 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) [Fintype ι] {k : ι → ℕ} {f : ι → IsMatrixDetPrimeExistsPred2 D} (h : ∀ i, PolynomialRingsNs2058 D (k i) (f i)) :
    ∃ (B : Type) (_ : Fintype B) (ρ : B → matrixLinearDef_768 D.n), (∀ b, ρ b ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ ∀ i, PolynomialRingsNs2058 D (k i) (CombinatoricsGraphNs1064.idealIdealDef D (ρ b) (k i) (f i))) ∧
      (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ b, ∀ i, ∀ y ∈ D.X, CombinatoricsGraphNs1064.idealIdealDef D γ (k i) (f i) y = CombinatoricsGraphNs1064.idealIdealDef D (ρ b) (k i) (f i) y) ∧
      (∀ b b', (∀ i, ∀ y ∈ D.X, CombinatoricsGraphNs1064.idealIdealDef D (ρ b) (k i) (f i) y = CombinatoricsGraphNs1064.idealIdealDef D (ρ b') (k i) (f i) y) → b = b') ∧
      ∀ w : B ⊕ B → ι, D.ArtinGaloisNs1316 3 (∑ t, k (w t)) fun y => ∑ b, ∏ t, CombinatoricsGraphNs1064.idealIdealDef D (ρ b) (k (w t)) (f (w t)) y := by
  let Ψ := fun γ i (y : D.X) => CombinatoricsGraphNs1064.idealIdealDef D γ (k i) (f i) y
  have artin_galois_mem_lem_526 : (Ψ '' D.core_arithmetic_eq_of_matrix_lem_476 3).Finite := (Set.Finite.pi' fun i => (h i).2).subset (by rintro _ ⟨γ, a, rfl⟩ i; exact ⟨γ, a, rfl⟩)
  have := artin_galois_mem_lem_526.fintype
  choose ρ h_step_hyp_18308 matrix_linear_eq_zero_lem_828 using fun b : Ψ '' D.core_arithmetic_eq_of_matrix_lem_476 3 => b.2
  have finrankDef_12 := fun b i => ((polynomialRingsDef_692 D).2.2 _ (k i) _ (combinatorics_graph_le_lem_676 (h_step_hyp_18308 b))).1 (h i).1
  have c1 : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ b, ∀ i, ∀ y ∈ D.X, CombinatoricsGraphNs1064.idealIdealDef D γ (k i) (f i) y = CombinatoricsGraphNs1064.idealIdealDef D (ρ b) (k i) (f i) y := fun γ a =>
    ⟨⟨_, γ, a, rfl⟩, fun i y hy => (congrFun (congrFun (matrix_linear_eq_zero_lem_828 ⟨_, γ, a, rfl⟩) i) ⟨y, hy⟩).symm⟩
  have c2 : ∀ b b', (∀ i, ∀ y ∈ D.X, CombinatoricsGraphNs1064.idealIdealDef D (ρ b) (k i) (f i) y = CombinatoricsGraphNs1064.idealIdealDef D (ρ b') (k i) (f i) y) → b = b' := fun b b' e =>
    Subtype.ext ((matrix_linear_eq_zero_lem_828 b).symm.trans ((funext fun i => funext fun y : D.X => e i y y.2).trans (matrix_linear_eq_zero_lem_828 b')))
  refine ⟨_, this, ρ, fun b => ⟨h_step_hyp_18308 b, fun i => ⟨finrankDef_12 b i, (h i).2.subset ?_⟩⟩, c1, c2, fun w => ⟨artin_galois_lt_of_sum_lem _ fun b =>
    Finset.prod_fn Finset.univ (fun t => CombinatoricsGraphNs1064.idealIdealDef D (ρ b) (k (w t)) (f (w t))) ▸ (CoreArithmeticNs3660 D).prod_mem fun t _ => finrankDef_12 b _,
      fun δ a y hy => ?_⟩⟩
  · rintro _ ⟨γ, a, rfl⟩
    exact ⟨_, mul_mem (h_step_hyp_18308 b) a, funext fun y : D.X => (matrix_eq_lem_2122 cn a y.2).symm⟩
  choose π hπ using fun b => c1 _ (mul_mem (h_step_hyp_18308 b) a)
  have e : ∀ b i, ∀ y ∈ D.X, CombinatoricsGraphNs1064.idealIdealDef D (ρ b) (k i) (f i) (arithmeticAction δ y) = D.detDef_26 (IsAbsPropPred2 D δ) y ^ k i * CombinatoricsGraphNs1064.idealIdealDef D (ρ (π b)) (k i) (f i) y :=
    fun b i y hy => by
      rw [← hπ b i y hy, ← matrix_eq_lem_2122 cn a hy]
      exact (mul_div_cancel₀ _ (pow_ne_zero _ (schemesCurvesDef_654 cn (combinatorics_graph_le_lem_676 a) hy).1)).symm
  have norm_exists_lem_166 : Function.Bijective π := Finite.injective_iff_bijective.1 fun b b' p => c2 b b' fun i y hy => by
    have m := polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 (inv_mem a)) hy
    rw [← matrix_linear_eq_lem_4446 δ⁻¹ y, inv_inv, e b i _ m, e b' i _ m, p]
  simp only [e _ _ y hy, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  exact congrArg _ (norm_exists_lem_166.sum_comp fun b => ∏ t, CombinatoricsGraphNs1064.idealIdealDef D (ρ b) (k (w t)) (f (w t)) y)

omit K in
theorem log_height_finrank_exists_lem_6 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (polynomialRingsDef_692 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (artinGaloisDef_132 : IsArtinGaloisEqPred1432) (tensor_liouville_eq_lem : MatrixLinearNs1772) (id : IsDiffAnalyticSubmoduleNeZeroPred) (pf : MatrixLinearNs1980) (polynomial_rings_prop_lem_664 : IsCardExistsPred114) (un : MatrixStruct100) : IsPolynomialRingsExistsPred372 :=
    fun D K k r θ h_step_hyp_4424 c θ' S ι _ j f o _ ex m IsDerivExistsPred14 rk => by
  have := polynomial_rings_eq_lem_4114 K.toComplexAnalyticNs30 o
  obtain ⟨e, matrix_linear_eq_lem_2184, -⟩ := tensor_liouville_eq_lem D
  let J : Option ι → ℕ := fun i => i.elim 0 j
  let F : Option ι → IsMatrixDetPrimeExistsPred2 D := fun i => i.elim 1 f
  have s1 : ∀ γ, CombinatoricsGraphNs1064.idealIdealDef D γ (k * J none) (F none) = 1 := fun γ => funext fun y => (congrArg (1 / ·) (pow_zero _)).trans (div_one _)
  have prod_eq_of_mvpoly_poly_lem_28 : ∀ i, PolynomialRingsNs2058 D (k * J i) (F i) := Option.rec ⟨(CoreArithmeticNs3660 D).one_mem, (Set.finite_singleton 1).subset (by
    rintro _ ⟨γ, -, rfl⟩; exact funext fun y => congrFun (s1 γ) y)⟩ rk
  obtain ⟨B, _, ρ, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := IsSubmoduleIffPred cn polynomialRingsDef_692 prod_eq_of_mvpoly_poly_lem_28
  have : Nonempty B := (r2 1 (one_mem _)).nonempty
  simp only [← Finset.mul_sum] at matrix_linear_le_lem_1950
  choose P hP coreArithmeticDef_660 using fun w => h_step_hyp_4424.2.2.2.2 _ _ (matrix_linear_le_lem_1950 w)
  have val_lt_lem_128 := fun (d : CoreArithmeticNs3204 D) i f h => (polynomial_rings_prop_lem_664 D K _ f _ d.ok.1 ((pf D K k r θ h_step_hyp_4424 _ d.ok.1 i).1 f h)).1 d rfl
  have cont_eq_zero_lem := fun (d : CoreArithmeticNs3204 D) k f f' h => ((det_deriv_eq_lem_6 D K d).2.2.2.1 k f f' h).2.2.2.1
  let ArtinGaloisNs636 := fun x (G : IsPolynomialRingsEqPred490 D.n ℝ → Option ι → ℂ) => ∃ d, ArtinGaloisNs1958 K k θ θ' c.σ x d ∧ ∀ i, K.J d (k * J i) (F i) (G · i)
  have cg : ∀ x, ∀ g g', ArtinGaloisNs636 x g → g =ᶠ[𝓝[D.X] x] g' → ArtinGaloisNs636 x g' := fun x g g' ⟨d, a, b⟩ h =>
    ⟨d, a, fun i => (cont_eq_zero_lem d _ _ _ (b i) _).2 (a.2.1 ▸ h.mono fun z p => congrFun p i)⟩
  have core_arithmetic_eq_lem_4396 : ∀ x ∈ S, ∃ g : B → IsPolynomialRingsEqPred490 D.n ℝ → Option ι → ℂ, (∀ b i, IsMatrixLinearEventuallyPred26 D (g b · i) x) ∧ (∀ᶠ z in 𝓝[D.X] x, (∀ b, g b z none = 1) ∧
      ∀ w : B ⊕ B → Option ι, ∑ b, ∏ t, g b z (w t) = eval (θ' z) ((P w).map (c.σ : ℂ →+* ℂ))) ∧ (∀ b, ArtinGaloisNs636 x (g b)) ∧
      (∀ h, ArtinGaloisNs636 x h → ∃ b, g b =ᶠ[𝓝[D.X] x] h) ∧ ∀ b b', g b =ᶠ[𝓝[D.X] x] g b' → b = b' := fun x hx => by
    obtain ⟨d, d1, rfl, d3⟩ := ex x hx
    choose g hg using fun b i => val_lt_lem_128 d _ _ ((r1 b).2 i)
    refine ⟨fun b z i => g b i z, fun b i => ((det_deriv_eq_lem_6 D K d).2.2.2.1 _ _ _ (hg b i)).2.1, (eventually_all.2 fun b =>
      (cont_eq_zero_lem d _ _ _ (hg b none) 1).1 ?_).and (eventually_all.2 fun w => (cont_eq_zero_lem d _ _ _ (sum_mem_of_card_lem_6 K det_deriv_eq_lem_6 (fun b => card_prod_mem_lem_52 K det_deriv_eq_lem_6
        (fun t => hg b (w t)) Finset.univ) Finset.univ) _).1 ?_), fun b => ?_, fun h ⟨d', a, p⟩ => ?_, fun b b' p => matrix_linear_le_lem_238 b b' fun i => ?_⟩
    · rw [s1]
      exact card_prod_mem_lem_52 K det_deriv_eq_lem_6 (k := fun i : Empty => 0) (f := 0) (f' := 0) (fun i => i.elim) ∅
    · rw [← Finset.mul_sum, ← d1]
      exact (core_arithmetic_iff_lem_472 K det_deriv_eq_lem_6 ((det_deriv_eq_lem_6 D K d).2.2.2.2.1 _ _ _ _ _ _ d3 (hP w))).2 (eventually_mem_nhdsWithin.mono fun z p => (coreArithmeticDef_660 w z p).symm)
    · obtain ⟨d', a1, a2, a3⟩ := absDef_436 K cn artinGaloisDef_132 det_deriv_eq_lem_6 d (r1 b).1
      exact ⟨d', ⟨a1.trans d1, a2, fun i => a3 _ _ _ ((core_arithmetic_iff_lem_472 K det_deriv_eq_lem_6 (d3 i)).2 (eventually_mem_nhdsWithin.mono fun z p =>
        (core_arithmetic_mem_lem_912 cn (h_step_hyp_4424.2.2.1 i) (r1 b).1 p).symm))⟩, fun i => a3 _ _ _ (hg b i)⟩
    · obtain ⟨-, β, mvpoly_poly_eq_lem_1986, -, -, polynomial_rings_eq_lem_4406⟩ := un D K k r θ h_step_hyp_4424 e d d' θ' matrix_linear_eq_lem_2184 d3 (a.1.trans d1.symm) a.2.1 a.2.2
      obtain ⟨b, q⟩ := r2 β mvpoly_poly_eq_lem_1986
      exact ⟨b, (eventually_all.2 fun i => (cont_eq_zero_lem d _ _ _ (hg b i) _).1 ((core_arithmetic_iff_lem_472 K det_deriv_eq_lem_6 ((polynomial_rings_eq_lem_4406 _ _ _).1 (p i))).2
        (eventually_mem_nhdsWithin.mono (q i)))).mono fun z => funext⟩
    · exact (id D _).2.2 _ D.X (fun z p => ⟨p, self_mem_nhdsWithin⟩) isPreconnected_connectedComponentIn
        (fun z p => ⟨(id D _).1.1 ((r1 b).2 i).1.1 z p, (id D _).1.1 ((r1 b').2 i).1.1 z p⟩) _ d.ok.1
        ((core_arithmetic_iff_lem_472 K det_deriv_eq_lem_6 ((cont_eq_zero_lem d _ _ _ (hg b i) _).2 (p.mono fun z q => congrFun q i))).1 (hg b' i))
  choose h₀ hh using fun i => val_lt_lem_128 c _ _ (prod_eq_of_mvpoly_poly_lem_28 i)
  obtain ⟨G, g1, g2⟩ := mono (ArtinGaloisNs636 := ArtinGaloisNs636) (B := B) (fun x hx g g' a b => cg x g g' a (normSumDef_16 o hx ▸ b)) (fun x₀ hx₀ => by
    obtain ⟨g₀, a1, a2, -⟩ := core_arithmetic_eq_lem_4396 x₀ hx₀
    refine ⟨g₀, ?_⟩
    filter_upwards [self_mem_nhdsWithin, (normSumDef_16 o hx₀).le (eventually_eventually_nhdsWithin.2 a2), (normSumDef_16 o hx₀).le
      (eventually_all.2 fun b => eventually_all.2 fun i => ((id D _).2.1 _ (o _ hx₀).1 (a1 b i)).2.1)] with x hx a2 a1
    obtain ⟨g, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := core_arithmetic_eq_lem_4396 x hx
    have IsMatrixLinearLePred76 := (o x hx).1
    have : ∀ b, ∃ b', g b =ᶠ[𝓝[D.X] x] g₀ b' := fun b => by
      by_contra! n
      choose i hi using fun b' => not_forall.1 fun p : ∀ i, ∀ᶠ z in 𝓝[D.X] x, g b z i = g₀ b' z i =>
        n b' ((eventually_all.2 p).mono fun z => funext)
      obtain ⟨b', p⟩ := polynomial_rings_exists_of_prod_lem (fun b' => ((complex_analytic_iff_lem_56 K.toComplexAnalyticNs30 IsMatrixLinearLePred76).1 (mvpoly_poly_eq_lem_1986 b (i b'))).sub ((complex_analytic_iff_lem_56 K.toComplexAnalyticNs30 IsMatrixLinearLePred76).1 (a1 b' (i b'))))
        Finset.univ (((poly_iff_lem_26 K.toComplexAnalyticNs30 IsMatrixLinearLePred76).1 (polynomial_rings_eq_lem_4406.and a2)).mono fun v ⟨p, q⟩ =>
          (core_arithmetic_iff_lem_726 _ _ p.1 q.1 (fun w => (p.2 w).trans (q.2 w).symm) b).elim fun b' p =>
            Finset.prod_eq_zero (Finset.mem_univ b') (sub_eq_zero.2 (congrFun p _)))
      exact hi b' ((poly_iff_lem_26 K.toComplexAnalyticNs30 IsMatrixLinearLePred76).2 (p.mono fun v => sub_eq_zero.1))
    choose π hπ using this
    have sj := Finite.injective_iff_surjective.1 fun b b' (p : π b = π b') => core_arithmetic_le_lem_4402 b b' ((hπ b).trans (p ▸ (hπ b').symm))
    rw [normSumDef_16 o hx]
    refine ⟨sj.forall.2 fun b => cg _ _ _ (polynomial_rings_eq_lem_3516 b) (hπ b), fun h p => ?_⟩
    obtain ⟨b, q⟩ := polynomial_rings_exists_lem_690 h p
    exact ⟨π b, (hπ b).symm.trans q, sj.forall.2 fun b' q' => congrArg π (core_arithmetic_le_lem_4402 _ _ ((hπ b').trans (q'.trans q.symm)))⟩)
    m (g₀ := fun z i => h₀ i z) ⟨c, ⟨rfl, rfl, IsDerivExistsPred14⟩, hh⟩
  exact ⟨fun i z => G z (some i), fun i => (cont_eq_zero_lem c _ _ _ (hh (some i)) _).2 (normSumDef_16 o m ▸ g1.mono fun z p => congrFun p _),
    fun x hx => (g2 x hx).imp fun d a => ⟨a.1, fun i => a.2 (some i)⟩⟩

end PureShimura.MatrixLinearNs826.Ab

import Proofs.MatrixLinear.CoreArithmeticNs16DerivEventually10

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.CoreArithmeticNs16
open PureShimura PureShimura.PolynomialRingsNs280 PureShimura.MatrixLinearNs826 PureShimura.MatrixLinearNs826.CoreArithmeticNs1408 Matrix Complex Filter Topology
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 CoreArithmeticNs1730)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62)
open ComplexAnalyticNs6.WittSubspaceNs1056 (combinatorics_graph_le_lem_676)

section
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} (H : PolynomialRingsNs2228) {k w r M : ℕ} {θ θ' θ₂ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {ψ ψ₂ : IsPolynomialRingsEqPred490 D.n ℝ → IsPolynomialRingsEqPred490 D.n ℝ} {J J₂ f f' : IsMatrixDetPrimeExistsPred2 D}
  {x y : IsPolynomialRingsEqPred490 D.n ℝ} {z z' : ℂ × IsPolynomialRingsEqPred490 D.n ℂ} {ξ : IsPolynomialRingsEqPred490 D.n ℂ} {d d₂ : CoreArithmeticNs3204 D} {g e : CoreArithmeticNs1920 D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : matrixLinearDef_768 D.n}
theorem tensor_liouville_prop_lem_228 (li : SumStruct4) (Λ : CoreArithmeticNs1920 r ℂ) {O : ValuationSubring ℂ} {π : ℂ} (p0 : π ≠ 0) (p1 : O.valuation π < 1)
    (s : ⊤ ≤ Submodule.span ℂ {v | ∃ l, O.valuation l = O.valuation π ∧ Λ *ᵥ v = l • v}) :
    (∀ (f : _ → ℂ) a, AnalyticAt ℂ f 0 → f 0 ≠ 0 → (∀ᶠ v in 𝓝 0, f (Λ *ᵥ v) = a * f v) → ∀ᶠ v in 𝓝 0, f v = f 0) ∧
      ∀ Φ, AnalyticAt ℂ Φ 0 → (∀ᶠ v in 𝓝 0, Φ (Λ *ᵥ v) = Λ *ᵥ Φ v) → ∃ L : IsPolynomialRingsEqPred490 r ℂ →L[ℂ] IsPolynomialRingsEqPred490 r ℂ, Φ =ᶠ[𝓝 0] L := by
  obtain ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ := exists_linearIndependent ℂ {v | ∃ l, O.valuation l = O.valuation π ∧ Λ *ᵥ v = l • v}
  let b₀ := Module.Basis.mk matrix_linear_le_lem_2088 (by rwa [Subtype.range_coe, t2])
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin r) ℂ (IsPolynomialRingsEqPred490 r ℂ), ∀ i, b i ∈ t := ⟨b₀.reindex (b₀.indexEquiv (Pi.basisFun ℂ _)), by simp [b₀]⟩
  choose l l1 sqrtNormIntegralDef using fun i => t1 (hb i)
  let T := b.equivFunL
  have e : ∀ v, T.symm (l * v) = Λ *ᵥ T.symm v := fun v => by
    refine (b.equivFun_symm_apply _).trans (.trans ?_ (congrArg _ (b.equivFun_symm_apply v).symm))
    simp [mulVec_sum, mulVec_smul, sqrtNormIntegralDef, smul_smul, mul_comm]
  have z : Tendsto T (𝓝 0) (𝓝 0) := T.continuous.tendsto' _ _ (map_zero _)
  have k := fun (f : _ → ℂ) a (u : AnalyticAt ℂ f 0) (v : ∀ᶠ v in 𝓝 0, f (Λ *ᵥ v) = a * f v) => li r l (f ∘ T.symm) O π a p0 p1 l1
    (u.comp_of_eq (T.symm.analyticAt 0) (map_zero _)) (((T.symm.continuous.tendsto' _ _ (map_zero _)).eventually v).mono fun v m =>
      (congrArg f (e v)).trans m)
  refine ⟨fun f a u n v => (z.eventually ((k f a u v).1 ?_)).mono fun v m => by simpa using m, fun Φ u v => ⟨T.symm.toContinuousLinearMap ∘L
    .pi (fun i => fderiv ℂ ((fun v => T (Φ v) i) ∘ T.symm) 0) ∘L T.toContinuousLinearMap, (z.eventually (eventually_all.2 fun i =>
      (k (fun v => T (Φ v) i) (l i) (analyticAt_pi_iff.1 ((T.analyticAt _).comp u) i) (v.mono fun v m => ?_)).2 (l1 i))).mono fun v m =>
        T.eq_symm_apply.2 (funext fun i => by simpa using m i)⟩⟩
  · simpa [n] using v.self_of_nhds.symm
  · rw [m, ← T.symm_apply_apply (Φ v), ← e, T.apply_symm_apply, T.apply_symm_apply]; rfl
theorem torusFourierDef (a : CoreArithmeticNs1730 D g) : g.map ofReal * g⁻¹.map ofReal = 1 := by rw [← sum_iff_lem, mul_nonsing_inv g a.1.1]; simp
theorem matrix_linear_prop_lem_1574 {κ : Type} {j a : ℕ} {u : _ → κ → ℂ} (a0 : 0 < a) (p : CoreArithmeticNs1462 D (fun z => σ z = z) j θ (prodDef_104 D a u)) (hx : x ∈ D.X) (hy : y ∈ D.X)
    (n : u x ≠ 0) : ConvexMeasureNs1122 (σ ∘ θ y) (θ x) → ConvexMeasureNs1122 (σ ∘ u y) (u x) := fun ⟨s, _, e⟩ => by
  obtain ⟨t, P, t0, p⟩ := p
  refine polynomial_rings_eq_of_prod_lem (t := t * s ^ j / σ t) a0 n fun I => ((p I).2.2 x hx).trans ?_
  have := (map_prod σ _ _).symm.trans ((congrArg σ ((p I).2.2 y hy)).trans ((map_mul _ _ _).trans
    (congrArg _ (MvPolynomial.map_eval (σ : ℂ →+* ℂ) _ _))))
  rw [show MvPolynomial.map _ (P I) = P I from MvPolynomial.ext _ _ fun m => (MvPolynomial.coeff_map _ _ m).trans ((p I).2.1 m)] at this
  erw [this, e, ← hom (p I).1, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ ((map_ne_zero σ).2 t0)]
  rfl
theorem mvpoly_poly_eventually_lem_24 {κ : Type} {a : ℕ} {u u' : _ → κ → ℂ} (j : K.CombinatoricsGraphNs80 d k u u') : K.CombinatoricsGraphNs80 d (k * a) (prodDef_104 D a u) (prodDef_104 D a u') := fun I => by
  simpa [prodDef_104] using mvpoly_poly_eq_lem_2290 K d j (MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun l _ => MvPolynomial.isHomogeneous_X ℂ (I l))
include H
theorem core_arithmetic_eq_lem_14846 {κ : Type} {j : ℕ} {u : _ → κ → ℂ} (h : K.CombinatoricsGraphNs80 d k θ θ') (e : ∀ᶠ y in 𝓝[D.X] d.y', ψ y ∈ D.X ∧ θ' y = J y • θ (ψ y))
    (p : CoreArithmeticNs1462 D (fun z => d.σ z = z) j θ u) : ∃ t : ℂ, t ≠ 0 ∧ K.CombinatoricsGraphNs80 d (k * j) u fun y i => t * J y ^ j * u (ψ y) i := by
  obtain ⟨t, P, t0, p⟩ := p
  refine ⟨d.σ t / t, div_ne_zero ((map_ne_zero _).2 t0) t0, fun i => ((artinGaloisDef_1574 H (MatrixLinearNs1220.matrix_linear_eq_lem_4650 H.det_deriv_eq_lem_6 (MatrixLinearNs1220.matrix_linear_eq_lem_10238 H.det_deriv_eq_lem_6 (mvpoly_poly_eq_lem_2290 K d h (p i).1) t)
    (fun x m => ((p i).2.2 x m).symm) fun _ _ => rfl)).2.2 _).2 (e.mono fun y m => ?_)⟩
  rw [show MvPolynomial.map _ (P i) = P i from MvPolynomial.ext _ _ fun m => (MvPolynomial.coeff_map _ _ m).trans ((p i).2.1 m)]
  simp only [Pi.smul_apply, smul_eq_mul, m.2, (p i).2.2 _ m.1]
  erw [← hom (p i).1]
  field_simp
theorem statement_type_bridge (a : d₂.σ = d.σ) (b : d₂.y = d.y) (c : d₂.y' = d.y') (e : d₂.h = d.h) (j : K.J d₂ k f f') : K.J d k f ((d₂.s / d.s) ^ k • f') := by
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, h_lt_hyp_1872, h_eq_hyp_2792⟩ := (H.det_deriv_eq_lem_6 D K d).2.2.2.2.2.1 _ (div_ne_zero d₂.ok.2.2.2.1 d.ok.2.2.2.1)
  rw [mul_div_cancel₀ _ d.ok.2.2.2.1] at h_lt_hyp_1872
  obtain rfl : d₂ = u := by cases d₂; cases u; simp_all
  exact (h_eq_hyp_2792 _ _ _).1 j
theorem matrix_linear_ne_zero_lem_30 {a : ℕ} {t : ℂ} (a0 : 0 < a) (t0 : t ≠ 0) (j : K.CombinatoricsGraphNs80 d k θ θ') (u : K.CombinatoricsGraphNs80 d (k * a) (prodDef_104 D a θ) fun y I => t * prodDef_104 D a θ y I)
    (h : ∀ i, IsMatrixLinearEventuallyPred26 D (θ · i) d.y') (n : θ d.y' ≠ 0) : ∃ s : ℂ, s ≠ 0 ∧ K.CombinatoricsGraphNs80 d k θ fun y => s • θ y := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  have c := fun f o => ((H.it D f).2.1 _ d.ok.2.1 o).1.tendsto
  have v := ((eventually_all.2 fun I => ((artinGaloisDef_1574 H (mvpoly_poly_eventually_lem_24 j I)).2.2 _).1 (u I)).and ((c _ (h i)).eventually_ne n)).mono fun y m =>
    And.intro m (show (θ' y i / θ y i) ^ a = t by simpa [prodDef_104, div_pow, div_eq_iff (pow_ne_zero a m.2)] using m.1 fun _ => i)
  have z : ∀ {y}, (θ' y i / θ y i) ^ a = t → θ' y i / θ y i ≠ 0 := fun e o => t0 (by rw [← e, o, zero_pow a0.ne'])
  refine ⟨_, z (v.self_of_nhdsWithin d.ok.2.1).2, fun l => ((artinGaloisDef_1574 H (j l)).2.2 _).2 ((v.and (matrix_linear_exists_of_poly_lem a0 ((c _ (artinGaloisDef_1574 H (j i)).2.1).div (c _ (h i)) n)
    (v.mono fun _ m => m.2))).mono fun y m => ?_)⟩
  obtain ⟨s, -, e⟩ := polynomial_rings_eq_of_prod_lem a0 (fun o => z m.1.2 (by rw [o]; simp)) m.1.1.1
  simp only [← m.2, Pi.div_apply, e, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ m.1.1.2]
theorem complex_analytic_eq_lem_1024 (d : CoreArithmeticNs3204 D) (K : CoreArithmeticNs812 D) (a : CoreArithmeticNs1730 D g) (hy : y ∈ D.X) (h : IsMatrixLinearEventuallyPred26 D f (g *ᵥ y)) : IsMatrixLinearEventuallyPred26 D (idealIdealDef D g k f) y :=
  let ⟨_, _, e, _, _, j⟩ := core_arithmetic_eq_of_matrix_lem_504 (K := K) H d a hy; e ▸ (artinGaloisDef_1574 H (j k f h)).1
theorem PolynomialRingsNs2010.matrix_linear_eq_lem_120 (l : PolynomialRingsNs2010 K k θ θ' ψ J x) (d : CoreArithmeticNs3204 D) (a : CoreArithmeticNs1730 D g) : ∃ J', PolynomialRingsNs2010 K k (fun y i => idealIdealDef D g k (θ · i) y) θ' (g⁻¹ *ᵥ ψ ·) J' x ∧
    ∀ᶠ y in 𝓝[D.X] x, ∀ w f, matrix_det_eq_lem w ψ J f y = matrix_det_eq_lem w (g⁻¹ *ᵥ ψ ·) J' (idealIdealDef D g w f) y := by
  have b := ((H.cn D).2.1 g a).1
  have m := b.2 _ l.convex_measure_mem_lem_12
  have e : ∀ᶠ y in 𝓝[D.X] x, ∀ w f, matrix_det_eq_lem w ψ J f y = matrix_det_eq_lem w (g⁻¹ *ᵥ ψ ·) (matrix_det_eq_lem 1 ψ J (idealIdealDef D g⁻¹ 1 1)) (idealIdealDef D g w f) y := l.e.mono fun y u w f => by
    rw [matrix_det_eq_lem, ← MatrixLinearNs826.K.ideal_iff_lem_122 H.cn (k := w) (f := f) u.1, ← mul_nonsing_inv g a.1.1, ← MatrixLinearNs826.K.matrix_eq_lem_2272 H.cn g b u.1]
    simp only [matrix_det_eq_lem, idealIdealDef, Pi.one_apply]
    ring
  refine ⟨_, ⟨l.m, l.artin_galois_prop_lem_1672 (complex_analytic_eq_lem_1024 H d K b l.convex_measure_mem_lem_12 ⟨1, analyticAt_const, .of_forall fun _ => rfl⟩), fun i => ?_, (l.e.and e).mono fun y u =>
    ⟨b.2 _ u.1.1, funext fun i => (congrFun u.1.2 i).trans (u.2 k (θ · i))⟩, mul_ne_zero (pow_ne_zero _ l.n)
      (one_div_ne_zero (pow_ne_zero _ (MatrixLinearNs826.K.IsAbsPropPred42 H.cn b l.convex_measure_mem_lem_12).1))⟩, e⟩
  convert l.artin_galois_prop_lem_1672 (w := 0) (complex_analytic_eq_lem_1024 (k := 0) (f := (K.cd · i)) H d K b l.convex_measure_mem_lem_12 ((core_arithmetic_iff_lem_150 K m).2 ((analyticAt_pi_iff.1 analyticAt_id i).congr
    (mem_of_superset (K.op.1.mem_nhds (K.bij.2 _ m).1) fun v o => (congrFun (K.bij.1 v o).2 i).symm)))) using 2
  simp [matrix_det_eq_lem, idealIdealDef]
theorem convexMeasureDef_36 (K : CoreArithmeticNs812 D) {α} (hx : x ∈ D.X) (n : ArtinGaloisNs2082 D x α) : ∃ g β, CoreArithmeticNs1730 D g ∧ CoreArithmeticNs1730 D β ∧ g *ᵥ D.y₀ = x ∧ β *ᵥ D.y₀ = D.y₀ ∧ submoduleMatrixMatrixDef_2 α * g = g * β ∧
    (∀ u a, IsMatrixLinearEventuallyPred26 D u D.y₀ → u D.y₀ ≠ 0 → (∀ᶠ y in 𝓝[D.X] D.y₀, u (β *ᵥ y) = a * u y) → ∀ᶠ y in 𝓝[D.X] D.y₀, u y = u D.y₀) ∧
    ∀ φ : _ → IsPolynomialRingsEqPred490 D.n ℝ, (∀ i, IsMatrixLinearEventuallyPred26 D (fun y => K.cd (φ y) i) D.y₀) → (∀ᶠ y in 𝓝[D.X] D.y₀, φ y ∈ D.X ∧ φ (β *ᵥ y) = β *ᵥ φ y) →
      ∃ L : IsPolynomialRingsEqPred490 K.N ℂ →L[ℂ] IsPolynomialRingsEqPred490 K.N ℂ, ∀ᶠ y in 𝓝[D.X] D.y₀, K.cd (φ y) = L (K.cd y) := by
  obtain ⟨v, -, e, -⟩ := ((H.gp D).2.2.2.2 _ mvpoly_poly_coeff_le_lem_62).2.2.1 x hx
  obtain ⟨g, a, rfl⟩ : ∃ g, CoreArithmeticNs1730 D g ∧ x = g *ᵥ D.y₀ := ⟨_, L.det_mem_lem_16 D v, e⟩
  obtain ⟨q, -, f, O, π, p0, p1, s⟩ := n
  have m : ∀ {g h}, CoreArithmeticNs1730 D g → CoreArithmeticNs1730 D h → CoreArithmeticNs1730 D (g * h) := fun u v =>
    ⟨⟨by rw [det_mul]; exact u.1.1.mul v.1.1, L.MatrixLinearNs2814.mul u.1.2 v.1.2⟩, fun y o => by rw [← mulVec_mulVec]; exact u.2 _ (v.2 y o)⟩
  have b := m ((H.cn D).2.1 g a).1 (m (MatrixLinearNs826.K.matrix_linear_mem_lem_54 q.1) a)
  have mvpoly_poly_eq_lem_1986 : (g⁻¹ * (submoduleMatrixMatrixDef_2 α * g)) *ᵥ D.y₀ = D.y₀ := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, show submoduleMatrixMatrixDef_2 α *ᵥ _ = _ from f, mulVec_mulVec, nonsing_inv_mul g a.1.1, one_mulVec]
  have polynomial_rings_eq_lem_4406 : g⁻¹ * (submoduleMatrixMatrixDef_2 α * g) * g⁻¹ = g⁻¹ * submoduleMatrixMatrixDef_2 α := by rw [← mul_assoc, mul_nonsing_inv_cancel_right _ _ a.1.1]
  refine ⟨g, _, a, b, rfl, mvpoly_poly_eq_lem_1986, (mul_nonsing_inv_cancel_left _ _ a.1.1).symm, ?_⟩
  generalize g⁻¹ * (submoduleMatrixMatrixDef_2 α * g) = β at *
  have polynomial_rings_eq_lem_3516 := (L.matrix_linear_eq_of_matrix_lem_1158 β _).symm.trans (congrArg mvpoly_poly_eq_lem_10 mvpoly_poly_eq_lem_1986)
  have c : ∀ y ∈ D.X, K.cd (β *ᵥ y) = (K.A * β.map ofReal * K.B) *ᵥ K.cd y := fun y o => by
    rw [← core_arithmetic_eq_zero_lem_638 K (K.cd _), (K.bij.2 _ (b.2 y o)).2.2, SchemesCurvesNs.MatrixLinearNs1944.matrix_norm_eq_lem_10 (core_arithmetic_mem_lem_1164 b.1).2 (torusFourierDef b) polynomial_rings_eq_lem_3516 (L.matrix_linear_eq_of_matrix_lem_1158 β y).symm, ← mulVec_mulVec,
      ← mulVec_mulVec, (K.bij.2 y o).2.2]; rfl
  have z : K.cd D.y₀ = 0 := K.op.2.2.2.1 (((K.bij.2 _ mvpoly_poly_coeff_le_lem_62).2.2.trans mvpoly_poly_supp_eq_zero_lem_18).trans (mulVec_zero _).symm)
  have z' : K.pt 0 = D.y₀ := z ▸ (K.bij.2 _ mvpoly_poly_coeff_le_lem_62).2.1
  have o : ∀ᶠ v in 𝓝 0, K.cd (K.pt v) = v ∧ K.pt ((K.A * β.map ofReal * K.B) *ᵥ v) = β *ᵥ K.pt v :=
    mem_of_superset (K.op.1.mem_nhds (z ▸ (K.bij.2 _ mvpoly_poly_coeff_le_lem_62).1)) fun v o => let ⟨p, q⟩ := K.bij.1 v o
      ⟨q, (congrArg K.pt ((c _ p).trans (congrArg _ q)).symm).trans (K.bij.2 _ (b.2 _ p)).2.1⟩
  obtain ⟨l1, sqrtNormIntegralDef⟩ := tensor_liouville_prop_lem_228 H.li (K.A * β.map ofReal * K.B) p0 p1 fun w _ => by
    have := (s.trans (iSup₂_le fun l u v o => (Submodule.mem_comap (f := (K.A * g⁻¹.map ofReal).mulVecLin)).2 (Submodule.subset_span
      (s := {v | ∃ l, O.valuation l = O.valuation π ∧ (K.A * β.map ofReal * K.B) *ᵥ v = l • v}) ⟨l, u, by
        rw [mulVecLin_apply, ← mulVec_smul, ← show coeff_deg_sum_mem_lem D α *ᵥ v = _ from Module.End.mem_eigenspace_iff.1 o, mulVec_mulVec, mulVec_mulVec,
          Matrix.mul_assoc _ K.B, ← Matrix.mul_assoc K.B, K.matrixLinearDef_184.2, Matrix.mul_assoc, ← mul_assoc, (SchemesCurvesNs.MatrixLinearNs1944.matrix_linear_eq_lem_6248 (core_arithmetic_mem_lem_1164 b.1).2 polynomial_rings_eq_lem_3516).1, ← K.matrixLinearDef_184.2,
          mul_assoc, ← sum_iff_lem, polynomial_rings_eq_lem_4406, sum_iff_lem, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, K.matrixLinearDef_184.1, Matrix.one_mul, coeff_deg_sum_mem_lem]⟩)))
      ⟨g.map ofReal *ᵥ K.B *ᵥ w, rfl⟩
    rwa [Submodule.mem_comap, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec _ (D.pm _), ← (SchemesCurvesNs.MatrixLinearNs1944.matrix_linear_eq_lem_6248 (core_arithmetic_mem_lem_1164 a.1).2 (L.matrix_linear_eq_of_matrix_lem_1158 g _).symm).1,
      ← mulVec_mulVec _ _ (D.pm _), core_arithmetic_eq_lem_176, mulVec_mulVec, Matrix.mul_assoc _ _ (g.map ofReal), mul_eq_one_comm.1 (torusFourierDef a), Matrix.mul_one, mulVec_mulVec, K.matrixLinearDef_184.1,
      one_mulVec] at this
  simp only [Ab.poly_iff_lem_26 K.toComplexAnalyticNs30 mvpoly_poly_coeff_le_lem_62, core_arithmetic_iff_lem_150 K mvpoly_poly_coeff_le_lem_62, z]
  refine ⟨fun u t p n q => z' ▸ l1 _ t p (z'.symm ▸ n :) ((q.and o).mono fun v m => (congrArg u m.2.2).trans m.1), fun φ p q =>
    (sqrtNormIntegralDef _ (analyticAt_pi_iff.2 p) ((q.and o).mono fun v m => ?_)).imp fun L u => (u.and o).mono fun v m => m.2.1.symm ▸ m.1⟩
  rw [m.2.2, m.1.2, c _ m.1.1]
theorem matrix_linear_eq_lem_13488 (c2 : IsPolynomialRingsEqPred1016) : IsPolynomialRingsEventuallyPred24 := fun D α u a c hc n h n0 e => by
  obtain ⟨K⟩ := c2 D
  obtain ⟨g, β, p, q, rfl, -, s, l, -⟩ := convexMeasureDef_36 H K hc n
  have b := ((H.cn D).2.1 g p).1
  have i : ∀ v, g *ᵥ g⁻¹ *ᵥ v = v := fun v => by rw [mulVec_mulVec, mul_nonsing_inv g p.1.1, one_mulVec]
  have t := tendsto_eq_lem_388 b hc
  rw [mulVec_mulVec, nonsing_inv_mul g p.1.1, one_mulVec] at t
  simpa [idealIdealDef, i] using t.eventually (l (idealIdealDef D g 0 u) a (complex_analytic_eq_lem_1024 H ⟨.refl ℂ, _, _, 1, 1, hc, hc, ⟨by simp, by simp⟩, one_ne_zero, by
    simpa using ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_eq_zero_lem_112 (CombinatoricsGraphNs1064.P.IsConvexMeasureExistsPred2 hc)⟩ K p mvpoly_poly_coeff_le_lem_62 h) (by simpa [idealIdealDef] using n0) (((tendsto_eq_lem_388 p mvpoly_poly_coeff_le_lem_62).eventually e).mono fun y m => by
      simpa [idealIdealDef, ← s] using (congrArg u (mulVec_mulVec y (submoduleMatrixMatrixDef_2 α) g)).symm.trans m))
end

end PureShimuraBounds.PolynomialRingsNs1402.CoreArithmeticNs16

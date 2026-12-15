import Proofs.ComplexAnalytic.MatrixLinearNs826AnalyticTendstoNorm
import Proofs.CoreArithmetic.AbCoreArithmeticEventually
import Proofs.CoreArithmetic.KCoreArithmeticEqPart12

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura.MatrixLinearNs826.MatrixLinearNs1220
open Matrix Complex Filter Topology PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs826.Ab
open CombinatoricsGraphNs1064 (IsAbsPropPred2)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open ComplexAnalyticNs6.WittSubspaceNs1056 (combinatorics_graph_le_lem_676)
open MvPolynomial (eval)
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (artinGaloisDef_132 : IsArtinGaloisEqPred1432) (det_deriv_eq_lem_6 : IsBijIffPred) (it : IsDiffAnalyticSubmoduleNeZeroPred) (polynomialRingsDef_692 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) {k M N : ℕ} {f g f' g' : IsMatrixDetPrimeExistsPred2 D}
  {y : IsPolynomialRingsEqPred490 D.n ℝ} {β γ δ : matrixLinearDef_768 D.n} {c : CoreArithmeticNs3204 D}

theorem core_arithmetic_le_lem_6248 (d : M ∣ N) : D.core_arithmetic_eq_of_matrix_lem_476 N ≤ D.core_arithmetic_eq_of_matrix_lem_476 M := by
  exact Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
theorem polynomial_rings_ne_zero_lem_456 : CoreArithmeticNs112 D D.X := by
  exact fun _ h => ⟨h, self_mem_nhdsWithin⟩
theorem matrix_exists_lem_174 : idealIdealDef D (submoduleMatrixMatrixDef_2 (submoduleDef_162 γ)) k f = CombinatoricsGraphNs1064.idealIdealDef D γ k f := by
  rw [K.matrix_eq_lem_332, show submoduleMatrixMatrixDef_2 (submoduleDef_162 γ) = L.artinGaloisDef_1108 ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _]
theorem IsMvpolyPolyCoeffEventuallyPred (primeDef_258 : AbelianHeightsNs16.IsMatrixLinearLtPred70) (D : PolynomialRingsNs280) (h : 0 < N) : ∃ Δ : Set (matrixLinearDef_768 D.n), Δ.Finite ∧ Δ ⊆ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧
    ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ δ ∈ Δ, γ * δ⁻¹ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N := by
  exact K.abelian_heights_eq_lem_8 fun z => ((primeDef_258 D).1 N h).2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right (core_arithmetic_le_lem_6248 (one_dvd 3)) z)
theorem matrix_linear_dvd_lem_88 (h : 0 < N) : Finite {M // 3 ∣ M ∧ M ∣ N} := by
  exact ((Set.finite_Iic N).subset (t := {M | 3 ∣ M ∧ M ∣ N}) fun _ m => Nat.le_of_dvd h m.2).to_subtype

section
include cn
theorem core_arithmetic_exists_lem_526 (m : D.ArtinGaloisNs1316 M k f) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (hy : y ∈ D.X) : CombinatoricsGraphNs1064.idealIdealDef D γ k f y = f y := by
  exact (congrArg (· / _) (m.2 γ h y hy)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k (schemesCurvesDef_654 cn (combinatorics_graph_le_lem_676 h) hy).1))
theorem matrix_linear_eq_lem_336 (m : D.ArtinGaloisNs1316 M k f) (h : δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (e : γ * δ⁻¹ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (hy : y ∈ D.X) :
    CombinatoricsGraphNs1064.idealIdealDef D δ k f y = CombinatoricsGraphNs1064.idealIdealDef D γ k f y := by
  rw [← inv_mul_cancel_right γ δ, ← matrix_eq_lem_2122 cn h hy]
  exact congrArg (· / _) (core_arithmetic_exists_lem_526 cn m e (polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 h) hy)).symm
include polynomialRingsDef_692 in
theorem artinGaloisDef_56 (primeDef_258 : AbelianHeightsNs16.IsMatrixLinearLtPred70) (h0 : 0 < M) (m : D.ArtinGaloisNs1316 M k f) (h : β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : PolynomialRingsNs2058 D k (CombinatoricsGraphNs1064.idealIdealDef D β k f) ∧ PolynomialRingsNs2058 D k f := by
  obtain ⟨Δ, a, b, e⟩ := IsMvpolyPolyCoeffEventuallyPred primeDef_258 D h0
  have : (fun γ (y : D.X) => CombinatoricsGraphNs1064.idealIdealDef D γ k f y) '' D.core_arithmetic_eq_of_matrix_lem_476 3 ⊆ (fun γ (y : D.X) => CombinatoricsGraphNs1064.idealIdealDef D γ k f y) '' Δ := by
    rintro _ ⟨γ, p, rfl⟩
    exact (e γ p).imp fun δ q => ⟨q.1, funext fun y => matrix_linear_eq_lem_336 cn m (b q.1) q.2 y.2⟩
  refine ⟨⟨((polynomialRingsDef_692 D).2.2 β k f (combinatorics_graph_le_lem_676 h)).1 m.1, ((a.image _).subset this).subset ?_⟩, m.1, (a.image _).subset this⟩
  rintro _ ⟨γ, p, rfl⟩
  exact ⟨β * γ, mul_mem h p, funext fun y => (matrix_eq_lem_2122 cn p y.2).symm⟩
theorem matrix_linear_prop_lem_2216 (d : 3 ∣ M) {S : Set (matrixLinearDef_768 D.n)} (s : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ Subgroup.closure (S ∩ D.core_arithmetic_eq_of_matrix_lem_476 M)) (m : f ∈ D.IsNormAbsExistsPred8)
    (h : ∀ γ ∈ S, γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M → ∀ y ∈ D.X, CombinatoricsGraphNs1064.idealIdealDef D γ k f y = f y) : D.ArtinGaloisNs1316 M k f := by
  have : ∀ γ ∈ Subgroup.closure (S ∩ D.core_arithmetic_eq_of_matrix_lem_476 M), γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ ∀ y ∈ D.X, CombinatoricsGraphNs1064.idealIdealDef D γ k f y = f y := fun γ p => by
    induction p using Subgroup.closure_induction with
    | mem γ p => exact ⟨core_arithmetic_le_lem_6248 d p.2, h γ p.1 p.2⟩
    | one => exact ⟨one_mem _, fun y hy => by
        rw [CombinatoricsGraphNs1064.idealIdealDef, core_arithmetic_eq_lem_248, show IsAbsPropPred2 D 1 = 1 from L.matrix_eq_lem_1670, core_arithmetic_eq_lem_21562 cn hy, one_pow, div_one]⟩
    | mul γ δ _ _ a b => exact ⟨mul_mem a.1 b.1, fun y hy => (matrix_eq_lem_2122 cn b.1 hy).symm.trans
        ((congrArg (· / _) (a.2 _ (polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 b.1) hy))).trans (b.2 y hy))⟩
    | inv γ _ a => exact ⟨inv_mem a.1, fun y hy => (congrArg (· / _) (a.2 _ (polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 (inv_mem a.1)) hy)).symm).trans
        (core_arithmetic_eq_lem_22528 cn a.1 hy)⟩
  exact ⟨m, fun γ p y hy => ((div_eq_iff (pow_ne_zero k (schemesCurvesDef_654 cn (combinatorics_graph_le_lem_676 p) hy).1)).1 ((this γ (s p)).2 y hy)).trans
    (mul_comm _ _)⟩
end

include det_deriv_eq_lem_6
theorem matrix_linear_eq_lem_4650 (h : K.J c k f f') (a : ∀ x ∈ D.X, f x = g x) (b : ∀ x ∈ D.X, f' x = g' x) : K.J c k g g' := by
  exact (core_arithmetic_iff_lem_472 K det_deriv_eq_lem_6 ((((det_deriv_eq_lem_6 D K c).2.2.2.1 _ _ _ h).2.2.2.1 g').2 (eventually_mem_nhdsWithin.mono b))).2
    (eventually_mem_nhdsWithin.mono a)
theorem matrix_linear_eq_lem_10238 (h : K.J c k f f') (a : ℂ) : K.J c k (a • f) (c.σ a • f') := by
  have := (((det_deriv_eq_lem_6 D K c).2.2.2.1 _ _ _ h).2.2.2.2 _ _ _ (a - 1) h).2 rfl
  rwa [map_sub, map_one, sub_smul, sub_smul, one_smul, one_smul, sub_add_cancel, sub_add_cancel] at this
theorem mvpoly_poly_eq_zero_lem_236 {κ : Type} {θ θ' : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} (h : K.CombinatoricsGraphNs80 c k θ θ') : ConvexMeasureNs1122 (θ' c.y') (c.σ ∘ θ c.y) := by
  exact ⟨_, pow_ne_zero k c.ok.2.2.2.1, funext fun i => ((det_deriv_eq_lem_6 D K c).2.2.2.1 _ _ _ (h i)).2.2.1⟩
include it in
theorem polyIdealPrimeDef {r j : ℕ} {θ θ' : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (B : ComplexAnalyticNs18 M k θ) (h : K.CombinatoricsGraphNs80 c k θ θ') {P : MvPolynomial (Fin r) ℂ}
    (p : P.IsHomogeneous j) (z : ∀ x ∈ D.X, eval (θ' x) (P.map (c.σ : ℂ →+* ℂ)) = 0) : ∀ x ∈ D.X, eval (θ x) P = 0 := by
  obtain ⟨⟨_, B, -⟩, -⟩ := B
  obtain ⟨_, -, u⟩ := B.full
  have a := (det_deriv_eq_lem_6 D K c).2.2.2.2.1 _ _ _ _ _ P h p
  exact (it D _).2.2 0 _ polynomial_rings_ne_zero_lem_456 isPreconnected_connectedComponentIn (fun x m => ⟨(it D _).1.1 ((u j _).2
    ⟨P, p, fun _ _ => rfl⟩).1.1 x m, 0, analyticAt_const, .of_forall fun _ => rfl⟩) _ c.ok.1 ((core_arithmetic_iff_lem_472 K det_deriv_eq_lem_6 a).1
      (matrix_linear_eq_lem_4650 det_deriv_eq_lem_6 (matrix_linear_eq_lem_10238 det_deriv_eq_lem_6 a 0) (fun _ _ => zero_mul _) fun x m => by simp [z x m]))
include cn it in
theorem matrix_eq_lem_1402 {r : ℕ} {η : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (d : 3 ∣ M) (B : ComplexAnalyticNs18 M k η) (R : IsMvpolyPolyMatrixIffPred6 η) {S : Set (matrixLinearDef_768 D.n)}
    (s : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ Subgroup.closure (S ∩ D.core_arithmetic_eq_of_matrix_lem_476 M)) : ∃ Q : Set (IsPolynomialRingsEqPred490 D.n ℝ), Q.Finite ∧ (∀ q ∈ Q, D.CombinatoricsGraphNs366 q) ∧
    ∀ (σ : ℂ ≃+* ℂ) (η' : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ), (∀ i, (η' · i) ∈ D.IsNormAbsExistsPred8) → (∀ x ∈ D.X,
      (∃ c : CoreArithmeticNs3204 D, c.σ = σ ∧ c.y' = x ∧ (x ∈ Q → c.y = x) ∧ K.CombinatoricsGraphNs80 c k η η') ∧ ∃ c : CoreArithmeticNs3204 D, c.y' = x ∧ K.CombinatoricsGraphNs80 c k η η' ∧
        ∀ γ ∈ S, ∀ i, K.J c k (CombinatoricsGraphNs1064.idealIdealDef D γ k (η · i)) (CombinatoricsGraphNs1064.idealIdealDef D γ k (η' · i))) → ∃ t : ℂ, t ≠ 0 ∧ ∀ x ∈ D.X, η' x = t • η x := by
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, R⟩ := R
  refine ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, fun σ η' m h => ?_⟩
  choose A hA using fun i => show ∃ a : Fin r → ℂ, ∀ x ∈ D.X, η' x i = a ⬝ᵥ η x by
    obtain ⟨P, p, e⟩ := B.2.2.2.2 1 (η' · i) ((mul_one k).symm ▸ matrix_linear_prop_lem_2216 cn d s (m i) fun γ a b x hx => by
      obtain ⟨c, rfl, u, v⟩ := (h x hx).2
      exact (((((det_deriv_eq_lem_6 D K c).2.2.2.1 _ _ _ (u i)).2.2.2.1 _).1 (matrix_linear_eq_lem_4650 det_deriv_eq_lem_6 (v γ a i) (fun _ => core_arithmetic_exists_lem_526 cn (B.2.2.1 i) b)
        fun _ _ => rfl)).eq_of_nhdsWithin hx).symm)
    rw [← MvPolynomial.mem_homogeneousSubmodule, MvPolynomial.homogeneousSubmodule_one_eq_span_X,
      Submodule.mem_span_range_iff_exists_fun] at p
    obtain ⟨a, rfl⟩ := p
    exact ⟨a, fun x hx => (e x hx).trans (by simp [dotProduct])⟩
  have e : ∀ x ∈ D.X, of A *ᵥ η x = η' x := fun x hx => funext fun i => (hA i x hx).symm
  obtain ⟨t, t0, ht⟩ := R σ (of A) (fun x hx => by
    obtain ⟨c, rfl, rfl, u, v⟩ := (h x hx).1
    exact ⟨c.y, c.ok.1, (e _ hx).symm ▸ mvpoly_poly_eq_zero_lem_236 det_deriv_eq_lem_6 v, u⟩) fun j P p => ⟨fun z x hx => by
      obtain ⟨c, rfl, rfl, -, v⟩ := (h x hx).1
      have := ((det_deriv_eq_lem_6 D K c).2.2.2.1 _ _ _ ((det_deriv_eq_lem_6 D K c).2.2.2.2.1 _ _ _ _ _ P v p)).2.2.1
      simp only [z _ c.ok.1, map_zero] at this
      rw [e _ hx]
      exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ c.ok.2.2.2.1), fun z => by
      obtain ⟨c, rfl, -, -, v⟩ := (h _ mvpoly_poly_coeff_le_lem_62).1
      exact polyIdealPrimeDef det_deriv_eq_lem_6 it B v p fun x hx => e x hx ▸ z x hx⟩
  exact ⟨t, t0, fun x hx => by rw [← e x hx, ht, smul_mulVec, one_mulVec]⟩

include cn it polynomialRingsDef_692 in
theorem matrix_linear_lt_lem_188 (primeDef_258 : AbelianHeightsNs16.IsMatrixLinearLtPred70) (fg : FinitelyGeneratedOfDegree) (el : IsAbsExistsPred82) (ex : IsComplexAnalyticEventuallyPred8) : IsComplexAnalyticEventuallyPred2 := by
  intro D K Y N h0
  have h3 : 0 < 3 * N := by positivity
  obtain ⟨Δ, d1, d2, d3⟩ := IsMvpolyPolyCoeffEventuallyPred primeDef_258 D h3
  obtain ⟨S, s1, s2⟩ := (Subgroup.fg_iff _).1 (fg D _ h3)
  have witt_subspace_eq_lem_2272 : S ⊆ D.core_arithmetic_eq_of_matrix_lem_476 (3 * N) := s1 ▸ Subgroup.subset_closure
  have := matrix_linear_dvd_lem_88 h3
  let ι := {M // 3 ∣ M ∧ M ∣ 3 * N}
  have := Fintype.ofFinite ι
  have b := fun M : ι => Y.bs M (Nat.pos_of_dvd_of_pos M.2.2 h3) M.2.1
  choose j hj using fun M => (b M).1
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using fun M : ι => matrix_eq_lem_1402 (K := K) cn det_deriv_eq_lem_6 it M.2.1 (b M).2.1 (b M).2.2 (S := S ∪ Δ) fun γ p => by
    obtain ⟨δ, u, v⟩ := d3 γ (core_arithmetic_le_lem_6248 M.2.1 p)
    rw [← inv_mul_cancel_right γ δ]
    exact mul_mem (Subgroup.closure_mono (Set.subset_inter Set.subset_union_left fun a q => core_arithmetic_le_lem_6248 M.2.2 (witt_subspace_eq_lem_2272 q)) (s1.ge v))
      (Subgroup.subset_closure ⟨.inr u, inv_mem_iff.1 ((mul_mem_cancel_left p).1 (core_arithmetic_le_lem_6248 M.2.2 v))⟩)
  let o : ι := ⟨3, dvd_rfl, dvd_mul_right _ _⟩
  refine (ex D K _ _ _ (b o).2.1 (Σ M : ι, Fin (Y.r M)) (fun a => j a.1) (fun a x => Y.η a.1 x a.2) (submoduleDef_162 '' (S ∪ Δ)) _
    (fun a => hj a.1 ▸ (artinGaloisDef_56 cn polynomialRingsDef_692 primeDef_258 (Nat.pos_of_dvd_of_pos a.1.2.2 h3) ((b a.1).2.1.2.2.1 a.2) (one_mem _)).2)
    ((s2.union d1).image _) (Set.forall_mem_image.2 fun γ p => (el D).2.2.1 γ (p.elim (fun p => core_arithmetic_le_lem_6248 o.2.2 (witt_subspace_eq_lem_2272 p)) (d2 ·)))
    (Set.finite_iUnion witt_subspace_eq_lem_336) fun q p => (Set.mem_iUnion.1 p).elim fun M => core_arithmetic_exists_lem_182 M q).mono fun σ ⟨θ', f', _, m, h⟩ x hx => ?_
  have e : ∀ (d : CoreArithmeticNs3204 D) γ, Eqv K (Y.w 3) (Y.η 3) d θ' (fun a : Σ M : ι, Fin (Y.r M) => j a.1) (fun a x => Y.η a.1 x a.2) f'
      (submoduleDef_162 γ) → ∀ (M : ι) i, K.J d (Y.w M) (CombinatoricsGraphNs1064.idealIdealDef D γ (Y.w M) (Y.η M · i)) (CombinatoricsGraphNs1064.idealIdealDef D γ (Y.w M) (f' ⟨M, i⟩)) :=
    fun d γ a M i => by rw [← matrix_exists_lem_174, ← matrix_exists_lem_174, hj M]; exact a.2 ⟨M, i⟩
  choose t t0 ht using fun M : ι => matrix_linear_ne_zero_lem_334 M σ (fun x i => f' ⟨M, i⟩ x) (fun i => m _) fun x hx => by
    obtain ⟨⟨c, u, v, w⟩, d, u', v', w'⟩ := h x hx
    exact ⟨⟨c, u.1, u.2.1, fun q => v (Set.mem_iUnion.2 ⟨M, q⟩), fun i => hj M ▸ w ⟨M, i⟩⟩, d, u'.2.1,
      fun i => hj M ▸ v' ⟨M, i⟩, fun γ p => e d γ (w' _ ⟨γ, p, rfl⟩) M⟩
  obtain ⟨d, u, -, w⟩ := (h x hx).2
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (t o) (b o).2.1.2.1
  have h_lt_hyp_930 : τ ≠ 0 := fun z => t0 o (by rw [← hτ, z, zero_pow (b o).2.1.2.1.ne'])
  obtain ⟨c, c1, -, c2, -, -, matrix_linear_eq_lem_12938⟩ := (det_deriv_eq_lem_6 D K d).2.2.2.2.2.1 τ h_lt_hyp_930
  have a : ∀ M : ι, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ i, K.J c (Y.w M) (CombinatoricsGraphNs1064.idealIdealDef D γ (Y.w M) (Y.η M · i))
      ((t M / τ ^ Y.w M) • CombinatoricsGraphNs1064.idealIdealDef D γ (Y.w M) (Y.η M · i)) := fun M γ p i => by
    obtain ⟨δ, q, q'⟩ := d3 γ p
    have r := fun x => matrix_linear_eq_lem_336 cn ((b M).2.1.2.2.1 i) (d2 q) (core_arithmetic_le_lem_6248 M.2.2 q') (y := x)
    rw [matrix_linear_eq_lem_12938, smul_smul, mul_div_cancel₀ _ (pow_ne_zero _ h_lt_hyp_930)]
    refine matrix_linear_eq_lem_4650 det_deriv_eq_lem_6 (e d δ (w _ ⟨δ, .inr q, rfl⟩) M i) r fun x m => ?_
    rw [Pi.smul_apply, ← r x m]
    exact (congrArg (· / _) (congrFun (ht M _ (polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 (d2 q)) m)) i)).trans (mul_div_assoc _ _ _)
  refine ⟨c, c1.trans u.1, c2.trans u.2.1, fun i => ?_, fun M p q => ⟨_, div_ne_zero (t0 ⟨M, p, q.mul_left 3⟩)
    (pow_ne_zero _ h_lt_hyp_930), a ⟨M, p, q.mul_left 3⟩⟩⟩
  have r := fun x => core_arithmetic_exists_lem_526 cn ((b o).2.1.2.2.1 i) (one_mem _) (y := x)
  exact matrix_linear_eq_lem_4650 det_deriv_eq_lem_6 (a o 1 (one_mem _) i) r fun x m => by rw [hτ, div_self (t0 o), one_smul]; exact r x m

include artinGaloisDef_132 in
theorem polynomial_rings_eq_lem_5700 (c : CoreArithmeticNs3204 D) (h : β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (hy : y ∈ D.X) : ∃ m : CoreArithmeticNs3204 D, m.σ = .refl ℂ ∧ m.y = y ∧ m.y' = arithmeticAction β y ∧
    ∀ k f, IsMatrixLinearEventuallyPred26 D f (arithmeticAction β y) → K.J m k (CombinatoricsGraphNs1064.idealIdealDef D β k f) f := by
  have a := core_arithmetic_mem_lem_812 (combinatorics_graph_le_lem_676 h)
  obtain ⟨t, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402⟩ := (det_deriv_eq_lem_6 D K c).2.2.2.2.2.2.2.2.2 _ a.1 _ hy _ (a.2.2 _ hy)
  refine ⟨t, t1, t2, matrix_linear_le_lem_2088, fun k f o => (((det_deriv_eq_lem_6 D K t).2.2.2.2.2.2.2.2.1 t1).2 _ _ _).2 ⟨matrix_linear_le_lem_2088 ▸ o,
    eventually_mem_nhdsWithin.mono fun x hx => ?_⟩⟩
  rw [matrix_linear_eq_lem_12402, one_pow, one_smul, matrix_linear_lt_lem_352, diff_on_diff_eq_lem_22, core_arithmetic_iff_lem_176 K artinGaloisDef_132 h hx]
  rfl
include cn artinGaloisDef_132 it polynomialRingsDef_692 in
theorem witt_subspace_eq_lem_40 {Y : PolynomialRingsNs2078 D} {σ : ℂ ≃+* ℂ} (h0 : 0 < N) (h : ∀ x ∈ D.X, ∃ c : CoreArithmeticNs3204 D, c.σ = σ ∧ c.y' = x ∧ ArtinGaloisNs636 K Y N c) :
    WittSubspaceNs134 σ (ArtinGaloisNs636 K Y N) := by
  refine fun y hy => ⟨?_, h y hy⟩
  have B := (Y.bs 3 three_pos dvd_rfl).2.1
  obtain ⟨𝒯, b, -⟩ := B.1
  obtain ⟨x, hx, s, s0, e⟩ := b.model.image (σ ∘ Y.η 3 y) (fun z => b.model.ne y hy (funext fun i =>
    (map_eq_zero σ).1 (congrFun z i))) ((b.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 y hy).imp fun T p => ⟨p.1, fun z => p.2 ((map_eq_zero σ).1
      ((map_prod σ _ _).trans z))⟩) fun j P p z => by
    obtain ⟨c, rfl, -, u, -⟩ := h y hy
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (c.σ : ℂ →+* ℂ) c.σ.surjective P
    have := congrArg (c.σ : ℂ →+* ℂ) (polyIdealPrimeDef det_deriv_eq_lem_6 it B u (p.of_map c.σ.injective) z y hy)
    rwa [MvPolynomial.map_eval, map_zero] at this
  obtain ⟨c, rfl, rfl, u, v⟩ := h x hx
  obtain ⟨s', s1, e'⟩ := mvpoly_poly_eq_zero_lem_236 det_deriv_eq_lem_6 u
  obtain ⟨β, p, rfl⟩ := (b.sep _ c.ok.1 _ hy).1 ⟨c.σ.symm (s / s'), (map_ne_zero _).2 (div_ne_zero s0 s1), funext fun i =>
    c.σ.injective ((congrFun e i).trans (by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, c.σ.apply_symm_apply,
        show c.σ _ = s' * _ from congrFun e' i, ← mul_assoc, div_mul_cancel₀ _ s1]))⟩
  obtain ⟨m, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩ := polynomial_rings_eq_lem_5700 (K := K) artinGaloisDef_132 det_deriv_eq_lem_6 c p c.ok.1
  obtain ⟨n, n1, polynomial_rings_not_lem_24, -, polynomial_rings_le_lem_1608⟩ := polynomial_rings_eq_lem_5700 (K := K) artinGaloisDef_132 det_deriv_eq_lem_6 c p hx
  obtain ⟨l, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, -, -, core_arithmetic_le_lem_2090⟩ := (det_deriv_eq_lem_6 D K m).2.2.2.2.2.2.1
  obtain ⟨d, d1, d2, d3, -, -, -, core_arithmetic_le_lem_3474⟩ := (det_deriv_eq_lem_6 D K l).2.2.2.2.2.2.2.1 c (core_arithmetic_le_lem_1308.trans log_sum_prod_exists_lem).symm
  obtain ⟨a, a1, a2, -, -, -, -, polynomial_rings_le_lem_1128⟩ := (det_deriv_eq_lem_6 D K d).2.2.2.2.2.2.2.1 n (polynomial_rings_not_lem_24.trans d3.symm)
  have w : ∀ k (t : ℂ), ∀ f ∈ D.IsNormAbsExistsPred8, K.J c k (CombinatoricsGraphNs1064.idealIdealDef D β k f) (t • CombinatoricsGraphNs1064.idealIdealDef D β k f) → K.J a k f (t • f) := fun k t f o j => by
    have := matrix_linear_eq_lem_10238 det_deriv_eq_lem_6 (polynomial_rings_le_lem_1608 k f ((it D f).1.1 o.1 _ (polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 p) hx))) t
    rw [n1] at this
    exact polynomial_rings_le_lem_1128 _ _ _ _ (core_arithmetic_le_lem_3474 _ _ _ _ ((core_arithmetic_le_lem_2090 _ _ _).1 (val_fld_1812 k f ((it D f).1.1 o.1 _ hy))) j) this
  refine ⟨a, by rw [a1, d1, l1, m1, n1]; rfl, a2.trans (d2.trans (sqrtNormIntegralDef.trans abelian_heights_eq_lem_2914)), fun i => ?_, fun M q q' => (v M q q').imp
    fun t z => ⟨z.1, fun γ o i => w _ _ _ (((polynomialRingsDef_692 D).2.2 γ _ _ (combinatorics_graph_le_lem_676 o)).1 ((Y.bs M (Nat.pos_of_dvd_of_pos q' h0) q).2.1.2.2.1
      i).1) (matrix_linear_eq_lem_4650 det_deriv_eq_lem_6 (z.2 _ (mul_mem o p) i) (fun x m => (matrix_eq_lem_2122 cn p m).symm) fun x m => congrArg (t * ·) (matrix_eq_lem_2122 cn p m).symm)⟩⟩
  have r := fun x m => (core_arithmetic_exists_lem_526 cn (B.2.2.1 i) p (y := x) m).symm
  simpa only [one_smul] using w _ 1 _ (B.2.2.1 i).1 (matrix_linear_eq_lem_4650 det_deriv_eq_lem_6 (u i) r fun x m => (r x m).trans (one_mul _).symm)
include cn it polynomialRingsDef_692 in
theorem matrix_linear_eq_lem_8860 (primeDef_258 : AbelianHeightsNs16.IsMatrixLinearLtPred70) (IsMatrixSumEqPred2 : IsCoreArithmeticLtPred76) (pf : MatrixLinearNs1980) (polynomial_rings_prop_lem_664 : IsCardExistsPred114) (sp : IsMatrixLinearEventuallyPred32) (mvpoly_poly_le_of_submodule_lem : IsPolynomialRingsExistsPred372) (matrixLinearDef_486 : IsMatrixLinearExistsPred546) (Y : PolynomialRingsNs2078 D) (h0 : 0 < N) :
    ∃ b : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ b, σ z = z) → ∀ x ∈ D.X, ∃ c : CoreArithmeticNs3204 D, c.σ = σ ∧ c.y' = x ∧ ArtinGaloisNs636 K Y N c := by
  classical
  have B := (Y.bs 3 three_pos dvd_rfl).2.1
  obtain ⟨Δ, d1, d2, d3⟩ := IsMvpolyPolyCoeffEventuallyPred primeDef_258 D h0
  obtain ⟨⟨𝒢, g1, g2, coreArithmeticDef_2204⟩, -⟩ := IsMatrixSumEqPred2 D K _ _ _ B
  have := matrix_linear_dvd_lem_88 h0
  have := d1.to_subtype
  have := g1.fintype
  let ι := Σ M : {M // 3 ∣ M ∧ M ∣ N}, Fin (Y.r M) × Δ
  have := Fintype.ofFinite ι
  have b := fun M : {M // 3 ∣ M ∧ M ∣ N} => Y.bs M (Nat.pos_of_dvd_of_pos M.2.2 h0) M.2.1
  choose j hj using fun M => (b M).1
  have r : ∀ a : ι, PolynomialRingsNs2058 D (Y.w 3 * j a.1) (CombinatoricsGraphNs1064.idealIdealDef D a.2.2 (Y.w a.1) (Y.η a.1 · a.2.1)) := fun a =>
    hj a.1 ▸ (artinGaloisDef_56 cn polynomialRingsDef_692 primeDef_258 (Nat.pos_of_dvd_of_pos a.1.2.2 h0) ((b a.1).2.1.2.2.1 _) (d2 a.2.2.2)).1
  have P := pf D K _ _ _ B _ mvpoly_poly_coeff_le_lem_62
  choose mvpoly_poly_eq_lem_1986 h1 using fun i => (polynomial_rings_prop_lem_664 D K _ _ _ mvpoly_poly_coeff_le_lem_62 ((P 1).1 (Y.η 3 · i) (by
    rw [mul_one]; exact (artinGaloisDef_56 cn polynomialRingsDef_692 primeDef_258 three_pos (B.2.2.1 i) (one_mem _)).2))).2.1
  choose polynomial_rings_eq_lem_4406 h2 using fun a : 𝒢 × Fin D.n × Fin D.n => (polynomial_rings_prop_lem_664 D K _ _ _ mvpoly_poly_coeff_le_lem_62 ((P _).2 _ (g2 _ a.1.2) a.2.1 a.2.2)).2.1
  choose polynomial_rings_eq_lem_3516 h3 using fun a => (polynomial_rings_prop_lem_664 D K _ _ _ mvpoly_poly_coeff_le_lem_62 ((P _).1 _ (r a))).2.1
  refine ⟨Finset.univ.biUnion mvpoly_poly_eq_lem_1986 ∪ Finset.univ.biUnion polynomial_rings_eq_lem_4406 ∪ Finset.univ.biUnion polynomial_rings_eq_lem_3516 ∪
    Finset.univ.image fun a : Fin D.n × Fin D.n => D.mvpoly_poly_coeff_ne_zero_lem D.y₀ a.1 a.2, fun σ h x hx => ?_⟩
  simp only [Finset.forall_mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.forall_mem_image,
    forall_exists_index, forall_true_left] at h
  obtain ⟨⟨⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, linear_recurrence_eq_lem_320⟩, linear_recurrence_eq_lem_844⟩ := h
  let c : CoreArithmeticNs3204 D := ⟨σ, _, _, 1, 1, mvpoly_poly_coeff_le_lem_62, mvpoly_poly_coeff_le_lem_62, ⟨by simp, by simp⟩, one_ne_zero, by
    rw [show (D.mvpoly_poly_coeff_ne_zero_lem D.y₀).map σ = D.mvpoly_poly_coeff_ne_zero_lem D.y₀ from Matrix.ext fun i j => @linear_recurrence_eq_lem_844 (i, j), mul_one, one_mul, ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_eq_zero_lem_112 D.mem]⟩
  have u : K.CombinatoricsGraphNs80 c (Y.w 3) (Y.η 3) (Y.η 3) := fun i => by
    simpa only [mul_one] using h1 i c rfl rfl rfl rfl fun z => linear_recurrence_eq_lem_486 z i
  obtain ⟨f', v, w⟩ := mvpoly_poly_le_of_submodule_lem D K _ _ _ B c _ _ ι _ _ polynomial_rings_ne_zero_lem_456 (matrixLinearDef_486 D _ mvpoly_poly_coeff_le_lem_62).2.1 (fun x hx => by
    obtain ⟨G, p, q⟩ := coreArithmeticDef_2204 x hx
    obtain ⟨𝒯, t, -⟩ := B.1
    obtain ⟨s1, s2⟩ := sp D K _ _ _ B c _ _ _ G.2 _ (g2 G p) u (fun i l => h2 (⟨G, p⟩, i, l) c rfl rfl rfl rfl fun z => linear_recurrence_eq_lem_500 z _)
      polynomial_rings_ne_zero_lem_456 isPreconnected_connectedComponentIn mvpoly_poly_coeff_le_lem_62 (fun y hy => ⟨fun i => (it D _).1.1 (t.artin_galois_prop_lem_1672 i).1 y hy,
        fun i l => (it D _).1.1 ((g2 G p).1 i l).1 y hy⟩) x hx
    obtain ⟨y, hy, e⟩ := s1 𝒯 t (t.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 x hx) (t.model.ne x hx)
    exact (s2 y hy q e).imp fun d z => ⟨z.1, z.2.2.1, z.2.2.2.1⟩) mvpoly_poly_coeff_le_lem_62 u r
  obtain ⟨d, a, a'⟩ := w x hx
  refine ⟨d, a.1, a.2.1, a.2.2, fun M p q => ⟨1, one_ne_zero, fun γ o i => ?_⟩⟩
  obtain ⟨δ, s, s'⟩ := d3 γ o
  have z := fun x => matrix_linear_eq_lem_336 cn ((b ⟨M, p, q⟩).2.1.2.2.1 i) (d2 s) (core_arithmetic_le_lem_6248 q s') (y := x)
  have e := (it D _).2.2 _ _ polynomial_rings_ne_zero_lem_456 isPreconnected_connectedComponentIn (fun y hy => ⟨(w y hy).elim fun d z => z.1.2.1 ▸
    ((det_deriv_eq_lem_6 D K d).2.2.2.1 _ _ _ (z.2 _)).2.1, (it D _).1.1 (r _).1.1 y hy⟩) _ mvpoly_poly_coeff_le_lem_62 ((((det_deriv_eq_lem_6 D K c).2.2.2.1 _ _ _
      (v ⟨⟨M, p, q⟩, i, δ, s⟩)).2.2.2.1 _).1 (h3 _ c rfl rfl rfl rfl fun z => linear_recurrence_eq_lem_320 z _))
  have := matrix_linear_eq_lem_4650 det_deriv_eq_lem_6 (a' ⟨⟨M, p, q⟩, i, δ, s⟩) z fun x m => (e m).trans (z x m)
  rw [one_smul]
  exact hj ⟨M, p, q⟩ ▸ this
include cn artinGaloisDef_132 it polynomialRingsDef_692 in
theorem matrix_linear_eq_lem_3488 (primeDef_258 : AbelianHeightsNs16.IsMatrixLinearLtPred70) (IsMatrixSumEqPred2 : IsCoreArithmeticLtPred76) (pf : MatrixLinearNs1980) (polynomial_rings_prop_lem_664 : IsCardExistsPred114) (sp : IsMatrixLinearEventuallyPred32) (mvpoly_poly_le_of_submodule_lem : IsPolynomialRingsExistsPred372) (matrixLinearDef_486 : IsMatrixLinearExistsPred546) (matrixLinearDef_1292 : IsMatrixLinearExistsPred648) (norm_sum_eq_lem_28 : IsComplexAnalyticEventuallyPred2) : IsComplexAnalyticExistsPred68 := by
  intro D K Y N h0
  obtain ⟨b, hb⟩ := matrix_linear_eq_lem_8860 (K := K) cn det_deriv_eq_lem_6 it polynomialRingsDef_692 primeDef_258 IsMatrixSumEqPred2 pf polynomial_rings_prop_lem_664 sp mvpoly_poly_le_of_submodule_lem matrixLinearDef_486 Y h0
  have T := fun σ => witt_subspace_eq_lem_40 (K := K) (Y := Y) (σ := σ) cn artinGaloisDef_132 det_deriv_eq_lem_6 it polynomialRingsDef_692 h0
  exact matrixLinearDef_1292
    { carrier := {σ | WittSubspaceNs134 σ (ArtinGaloisNs636 K Y N)}
      one_mem' := T _ (hb _ fun _ _ => rfl)
      mul_mem' := fun p q => T _ fun x hx => by
        obtain ⟨d, rfl, rfl, u, v⟩ := (p x hx).2
        obtain ⟨c, rfl, e, u', v'⟩ := (q _ d.ok.1).2
        obtain ⟨a, a1, -, a2, -, -, -, a3⟩ := (det_deriv_eq_lem_6 D K c).2.2.2.2.2.2.2.1 d e.symm
        refine ⟨a, a1, a2, fun i => a3 _ _ _ _ (u' i) (u i), fun M m m' => ?_⟩
        obtain ⟨t, t0, w⟩ := v M m m'
        obtain ⟨s, s0, w'⟩ := v' M m m'
        exact ⟨_, mul_ne_zero ((map_ne_zero d.σ).2 s0) t0, fun γ o i => by
          rw [← smul_smul]; exact a3 _ _ _ _ (w' γ o i) (matrix_linear_eq_lem_10238 det_deriv_eq_lem_6 (w γ o i) s)⟩
      inv_mem' := fun p => T _ fun x hx => by
        obtain ⟨c, rfl, rfl, u, v⟩ := (p x hx).1
        obtain ⟨a, a1, -, a2, -, -, a3⟩ := (det_deriv_eq_lem_6 D K c).2.2.2.2.2.2.1
        refine ⟨a, a1, a2, fun i => (a3 _ _ _).1 (u i), fun M m m' => (v M m m').elim fun t w =>
          ⟨_, (map_ne_zero a.σ).2 (inv_ne_zero w.1), fun γ o i => ?_⟩⟩
        simpa only [inv_smul_smul₀ w.1] using matrix_linear_eq_lem_10238 det_deriv_eq_lem_6 ((a3 _ _ _).1 (w.2 γ o i)) t⁻¹ }
    b (fun σ h => T σ (hb σ h)) ((norm_sum_eq_lem_28 D K Y N h0).mono T)

omit det_deriv_eq_lem_6
theorem all : True ∧ True := (fun _ _ => ⟨trivial, trivial⟩) @matrix_linear_lt_lem_188 @matrix_linear_eq_lem_3488
end PureShimura.MatrixLinearNs826.MatrixLinearNs1220

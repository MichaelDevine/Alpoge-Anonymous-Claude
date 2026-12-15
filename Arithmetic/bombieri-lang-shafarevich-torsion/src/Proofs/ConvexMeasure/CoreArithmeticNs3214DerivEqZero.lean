import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
set_option autoImplicit false

noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace ConvexMeasureNs1820
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : ConvexMeasureNs1070 n V} {Z : MatrixLinearNs2890 n}

theorem deriv_eq_zero_lem {f g : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] g) : G.IsConvexMeasureEqPred148 f y = G.IsConvexMeasureEqPred148 g y := by
  simp only [ConvexMeasureNs1070.IsConvexMeasureEqPred148, ConvexMeasureNs1070.sumDef_238, ConvexMeasureNs1070.matrixLinearDef_544, core_arithmetic_eq_zero_lem_70, polynomialRingsDef_2, h.fderiv_eq]

theorem convex_measure_eq_zero_lem_18 (y : E n) : G.IsConvexMeasureEqPred148 (fun _ => 0) y = 0 := by
  simp [ConvexMeasureNs1070.IsConvexMeasureEqPred148, ConvexMeasureNs1070.sumDef_238, ConvexMeasureNs1070.matrixLinearDef_544, core_arithmetic_eq_zero_lem_70, polynomialRingsDef_2]

variable [FiniteDimensional ℂ V] (C : PolynomialRingsNs32) (K : ArtinGaloisNs80 G Z) {c : ComplexAnalyticNs64 n Z.M} (sc : IsDetLtPred c) {A : Set (E n)} (a : A ⊆ c.target)
include C sc a

theorem core_arithmetic_eq_lem_236 (s s' : K.S) {F g : E n → V} (z : ∀ x ∉ c.source, K.ι s' x = 0) (r : ∀ y ∈ c.target, G.rep (K.ι s') c y = g y) (matrixLinearDef_936 : ∀ y ∉ A, g y = 0)
    (hF : ∀ y ∈ A, G.rep (K.ι s) c y = F y) : K.P.Q s s' = ∫ y, G.q (F y) (g y) := by
  have e1 : ∫ x in c.source, G.q (K.ι s x) (K.ι s' x) / (Z.g x).det ∂K.μ = ∫ x, G.q (K.ι s x) (K.ι s' x) / (Z.g x).det ∂K.μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x m => by rw [z x m, map_zero, zero_div]
  have e2 := ((C.CoreArithmeticNs3264 n V G Z).1 _ _ ((K.range _).1 ⟨s, rfl⟩) ((K.range _).1 ⟨s', rfl⟩)).2 K.μ K.convex_measure_eq_lem_7024 c sc _ Set.Subset.rfl c.open_source.measurableSet
  have matrix_linear_eq_lem_9940 : ∫ y in c.target, G.q (F y) (g y) = ∫ y, G.q (F y) (g y) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y m => by rw [matrixLinearDef_936 y fun w => m (a w), map_zero]
  rw [c.image_source_eq_target] at e2
  refine ((C.CoreArithmeticNs2762 n V G Z K).2.2.2.2.2.2.2.1 s s').trans (e1.symm.trans (e2.trans (Eq.trans (setIntegral_congr_fun c.open_target.measurableSet fun y m => ?_) matrix_linear_eq_lem_9940)))
  change G.q (G.rep (K.ι s) c y) (G.rep (K.ι s') c y) = G.q (F y) (g y)
  by_cases w : y ∈ A
  · rw [r y m, hF y w]
  · rw [r y m, matrixLinearDef_936 y w, map_zero, map_zero]

theorem mvpoly_poly_eq_lem (u v : K.S) {f : E n → V} (t : ConvexMeasureNs42 A f) (e : K.ι v = G.ext c f) : K.P.Q (K.d u) v = -K.P.Q u (K.d v) := by
  have R := C.D2 n V G Z
  have finrank_exists_lem_34 := (R.2.2.1 _ ((K.range _).1 ⟨u, rfl⟩)).2 c sc
  have IsMatrixDetNeZeroPred8 := (R.2.2.1 _ ((K.range _).1 ⟨v, rfl⟩)).2 c sc
  obtain ⟨-, x1, core_arithmetic_le_lem_5742⟩ := R.2.2.2 c A f sc a t
  rw [← e] at x1 core_arithmetic_le_lem_5742
  obtain ⟨A₁, k, i, l⟩ := exists_compact_between t.1 c.open_target a
  obtain ⟨A', f', t', e'⟩ := (C.CoreArithmeticNs3312.2 n V A₁ c.target (G.rep (K.ι u) c) k c.open_target l fun y m => (finrank_exists_lem_34 y m).1.contDiffWithinAt).1
  rw [core_arithmetic_eq_lem_236 C K sc a (K.d u) v (F := G.IsConvexMeasureEqPred148 f') (g := f) (fun x m => by rw [e]; exact Set.indicator_of_notMem m _) x1 t.2.2 fun y m => by
      rw [K.d_eq, (finrank_exists_lem_34 y (a m)).2]
      exact deriv_eq_zero_lem (mem_of_superset (mem_interior_iff_mem_nhds.1 (i m)) fun z w => (e' z w).symm),
    core_arithmetic_eq_lem_236 C K sc a u (K.d v) (F := f') (g := G.IsConvexMeasureEqPred148 f) (fun x m => by rw [K.d_eq, core_arithmetic_le_lem_5742]; exact Set.indicator_of_notMem m _) (fun y m => by
      rw [K.d_eq, (IsMatrixDetNeZeroPred8 y m).2]
      exact deriv_eq_zero_lem (mem_of_superset (c.open_target.mem_nhds m) x1)) (fun y m => (deriv_eq_zero_lem (mem_of_superset (t.1.isClosed.isOpen_compl.mem_nhds m) t.2.2)).trans (convex_measure_eq_zero_lem_18 y))
      fun y m => (e' y (interior_subset (i m))).symm]
  exact C.PolynomialRingsNs606 n V G A' A f' f t' t

end ConvexMeasureNs1820

theorem convex_measure_eq_lem_1056 : PolynomialRingsNs32 → IsConvexMeasureEqPred74 := by
  intro C n V _ _ _ G Z K u v
  have R := C.D2 n V G Z
  obtain ⟨m, x, A, χ, P, -⟩ := C.CoreArithmeticNs3312.1 n Z (fun x => chartAt (E n) x) (fun _ => Set.univ) fun x => ⟨Z.artin_galois_prop_lem_1672 x, mem_chart_source _ x, univ_mem⟩
  generalize (fun l => chartAt (E n) (x l)) = c at P
  have sc : ∀ l, IsDetLtPred (c l) := fun l => ((C.D1 n Z).1 _ (P.artin_galois_prop_lem_1672 l)).1
  have t : ∀ l, ConvexMeasureNs42 (A l) fun y => χ l y ^ 2 • G.rep (K.ι v) (c l) y := fun l =>
    (C.CoreArithmeticNs3312.2 n V (A l) (c l).target (G.rep (K.ι v) (c l)) (P.test l).1 (c l).open_target (P.sub l) fun y w =>
      ((R.2.2.1 _ ((K.range _).1 ⟨v, rfl⟩)).2 _ (sc l) y w).1.contDiffWithinAt).2 ℝ V (ContinuousLinearMap.lsmul ℝ ℝ) (fun y => χ l y ^ 2)
        ⟨(P.test l).1, (P.test l).2.1.pow 2, fun y w => by simp only [(P.test l).2.2 y w, zero_pow two_ne_zero]⟩
  choose s hs using fun l => (K.range _).2 (R.2.2.2 (c l) (A l) _ (sc l) (P.sub l) (t l)).1
  have e : v = ∑ l, s l := K.inj (funext fun z => by
    rw [map_sum, Finset.sum_apply, ← one_smul ℝ (K.ι v z), ← P.sum z, Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hs, ConvexMeasureNs1070.ext]
    by_cases w : z ∈ (c l).source
    · rw [Set.indicator_of_mem w, Set.indicator_of_mem w, ContinuousLinearMap.map_smul_of_tower, ← ((R.1 _ z).2 _ (sc l) w).1]
    · rw [Set.indicator_of_notMem w, Set.indicator_of_notMem w, zero_smul])
  have h := fun l => ConvexMeasureNs1820.mvpoly_poly_eq_lem C K (sc l) (P.sub l) u (s l) (t l) (hs l)
  have q : ∀ (a : K.S) (b : Fin m → K.S), K.P.Q a (∑ l, b l) = ∑ l, K.P.Q a (b l) := fun a b => by simp only [MatrixLinearNs696.Q, map_sum, inner_sum]
  clear hs t
  rw [e, map_sum, q, q, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => h l

end ProjectiveVarieties.CoreArithmeticNs3214

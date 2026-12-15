import Proofs.PolynomialRings.MixedShimuraBoundsArtinGaloisNs2926
import Proofs.MatrixLinear.EMatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.E
open Matrix Complex PureShimura PureShimura.L MixedShimura PureShimuraBounds.K PureShimuraBounds.PolynomialRingsNs274 Set
open MixedShimura.S hiding matrix_linear_mem_of_finrank_submodule_lem MatrixLinearNs2040
open PureShimuraBounds (ContainsSpecialLinear A PolynomialRingsNs410 IsArtinGaloisEqPred1018 PolynomialRingsNs712 IsCombinatoricsGraphLePred60 ArtinGaloisNs818 MatrixLinearNs1734)
open MatrixLinearNs2372 (coefficientNorm)
open OptimalSubvarieties (linearRecurrenceDef IsMatrixLinearIffPred110 IsMatrixLinearIffPred138 IsDetIffPred6 absDef_574)
variable {n m g r i j a b R : ℕ} {D : SchemesCurvesNs262 n} {F : ℕ → ℕ}

theorem IsCoreArithmeticEqPred10 (l : coefficientNorm) (M : IsMatrixLinearIffPred110) (LinearRecurrenceNs110 : IsMatrixLinearIffPred138) (MatrixLinearNs2616 : IsDetIffPred6) {y₀ v₀ s₀} (h : ConvexMeasureNs26 D y₀) (core_arithmetic_eq_lem_15176 : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2) {L' : MatrixMatrixSumStruct m} {α β}
    (A : MatrixLinearNs42 D L' α β) (k : PolynomialRingsNs2078 D g r) (S : CoreArithmeticNs82 D k.χ) (p : ∀ j, MixedShimura.S.MatrixLinearNs2040 D y₀ (matrix_det_eq_lem_2 ℝ (k.χ j))) {CoreArithmeticNs3580 E ρ π e sg pr μ₀}
    (o : matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ = matrix_linear_prop_of_mvpoly_poly_lem_2 D (mvpolyPolyMvpolyDef_246 D y₀ v₀ s₀)) : ∃ ε : CoreArithmeticNs40 D μ₀ r ⟨⟨m, L', _, A.matrix_linear_nonempty_lem_12 h⟩, CoreArithmeticNs3580, E, ρ, π, e, sg, pr⟩ (D.u.map (k.s ℚ)),
      ε.ρ = k.ρ ℚ M ∧ ε.α = α := by
  have c : ∀ x i j, k.ρ ℚ M x (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r (.inl i)) (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r (.inr (.inr j))) = (mvpolyPolyMvpolyDef_106 ℚ (k.E j) *ᵥ x) i := fun x i j => by
    simp [PolynomialRingsNs2078.ρ, PolynomialRingsNs2078.ρ₀, linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920, PolynomialRingsNs2078.v]
  have c' : ∀ (v : Fin r → IsPolynomialRingsEqPred490 n ℚ), (fun i => ∑ j, k.ρ ℚ M (v j) (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r (.inl i)) (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r (.inr (.inr j)))) =
      ∑ j, mvpolyPolyMvpolyDef_106 ℚ (k.E j) *ᵥ v j := fun v => funext fun i => by simp only [c, Finset.sum_apply]
  refine ⟨⟨k.ρ ℚ M, α, fun μ => Classical.epsilon fun x =>
    x ∈ absDef_574 g r ×ˢ PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L' (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y₀) ∧ mvpoly_poly_eq_lem_10 x.2 = I • mvpolyPolyMvpolyDef_106 ℂ α *ᵥ μ ∧ OptimalSubvarieties.matrixLinearDef_1292 x.1 = (2 * I) • k.ρ ℂ M μ, ⟨?_, fun B => ?_⟩,
    fun x => ⟨?_, A.hom x, k.matrix_linear_eq_lem_1758 M (normSumDef_16 h) x⟩, ⟨A.inj_exists_of_matrix_lem, k.inj S M A h, ?_, fun x q => (A.matrix_linear_iff_lem_946 (R := ℚ) q).1⟩, fun μ x => ?_,
    ⟨mapsTo_univ _ _, fun u a v b q => funext fun j => ?_, fun u _ => ⟨_, fun j => k.polynomial_rings_eq_lem_4284 u, (c' _).trans (k.submodule_abs_le_of_matrix_lem u)⟩⟩, fun s q d i => ?_⟩, rfl, rfl⟩
  · rintro _ ⟨x, -, rfl⟩
    exact isSymm_diagonal _
  · rw [(M g r).2.2.1]
    exact ⟨fun ⟨_, ⟨x, a, b⟩, d⟩ => ⟨x, a, by rw [d, ← b, k.matrix_linear_eq_zero_lem_828 M (D.low a)]⟩, fun ⟨x, a, b⟩ => ⟨_, ⟨x, a, rfl⟩, b.trans (k.matrix_linear_eq_zero_lem_828 M (D.low a))⟩⟩
  · exact (((M g r).2.1 ℚ _ _).2 ⟨_, _, _, k.matrix_linear_eq_lem_12732 (normSumDef_16 h) x, isSymm_diagonal _, rfl⟩).imp_right fun q => ⟨_, q⟩
  · rw [eq_neg_iff_add_eq_zero, ← map_zero (k.ρ ℚ M), ← one_smul ℚ (OptimalSubvarieties.IsConvexMeasureLtPred g r), ← matrix_eq_lem_1438 D.w, k.matrix_linear_iff_lem_576, OptimalSubvarieties.IsConvexMeasureLtPred,
      ((M g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    refine (k.matrix_linear_iff_lem_876 M).2 ⟨(k.matrix_linear_eq_zero_lem_1350 (R := ℚ) S).imp_right fun q => ?_, ?_⟩
    · rw [complex_analytic_lt_lem_8, q]; simp [absDef_436]
    · simp [matrix_linear_eq_zero_lem_1528 polynomial_rings_lt_lem_158, k.matrix_linear_iff_lem_906 S]
  · have := k.rel (μ := μ) S M A h l LinearRecurrenceNs110 MatrixLinearNs2616 p core_arithmetic_eq_lem_15176 hs
    rw [o, show ∑ i, μ i • OptimalSubvarieties.toC (k.ρ ℚ M (Pi.single i 1)) = _ from k.sum_lt_lem_128 M μ]
    refine ⟨fun q => q.2 ▸ Classical.epsilon_spec (this.1 q.1), fun q => ⟨this.2 ⟨x, q⟩, ?_⟩⟩
    have q' := Classical.epsilon_spec (this.1 (this.2 ⟨x, q⟩))
    exact Prod.ext (matrix_linear_eq_lem_5806 l M LinearRecurrenceNs110 MatrixLinearNs2616 q.1.1 q'.1.1 (q.2.2.trans q'.2.2.symm))
      (funext fun i => ofReal_injective (congrFun (q.2.1.trans q'.2.1.symm) i))
  · simpa [mulVec_sum, k.matrix_linear_eq_lem_10732, matrix_linear_eq_zero_lem_806 (a j), matrix_linear_eq_zero_lem_806 (b j), -mulVec_mulVec] using
      congrArg (mvpolyPolyMvpolyDef_106 ℚ (k.F j) *ᵥ ·) ((c' u).symm.trans (q.trans (c' v)))
  · obtain ⟨-, w⟩ | ⟨-, -, N, p⟩ := S
    · rw [← (polynomial_rings_exists_lem_626 q).2.2, (matrix_linear_eq_zero_lem_1528 (IsMvpolyPolyLtPred w s)).2.2]; rfl
    obtain ⟨j, j', p⟩ := p i
    have t : ∀ j, ∃ z : ℤ, 2 * (2 * k.χ j ⬝ᵥ s) = z := fun j => ⟨_, (Rat.coe_int_num_of_den_eq_one (by
      simpa [k.matrix_linear_eq_zero_lem_828 M q, linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920, PolynomialRingsNs2078.s, polynomial_rings_exists_lem_626 q, matrix_eq_lem_1438] using d (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r (.inr (.inl j))) (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r (.inr (.inr j))))).symm⟩
    obtain ⟨z, a⟩ := t j
    obtain ⟨z', b⟩ := t j'
    rw [p s, a, b]
    exact_mod_cast Rat.den_intCast (N * (z - z'))
theorem artin_galois_le_lem_1066 (g : PolynomialRingsNs712 F) (B : ContainsSpecialLinear R) (k : ℕ) (h : j + 9 * i ≤ 9 * k := by omega) : A j ((coreArithmeticDef_1832 g B).convex_measure_le_lem_54 i) ≤ (coreArithmeticDef_1832 g B).convex_measure_le_lem_54 k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : i ≤ k)
  exact (core_arithmetic_le_lem_2526 g (by omega) _).trans (Function.iterate_add_apply F m i R).ge
theorem matrix_le_lem_198 {K β : Type} [Field K] [PureShimuraBounds.MatrixLinearNs44 K β] {x : β} (h : IsArtinGaloisEqPred1018 K a x) (l : a ≤ b) : IsArtinGaloisEqPred1018 K b x := fun j => polynomial_rings_le_lem_1476 (h j) l
theorem combinatorics_graph_le_lem_3198 {σ τ : Type} {α : Matrix σ τ ℚ} (h : MatrixLinearNs1734 a α) (l : a ≤ b) : MatrixLinearNs1734 b α := fun i j => polynomial_rings_le_lem_1476 (h i j) l
theorem matrix_linear_le_lem_600 {L : MatrixMatrixSumStruct n} (h : PureShimuraBounds.ConvexMeasurePermNs L a) (l : a ≤ b) : PureShimuraBounds.ConvexMeasurePermNs L b := ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Nat.cast_le.2 l)⟩
theorem matrix_linear_le_lem_2262 {D : PolynomialRingsNs280} (h : ArtinGaloisNs818 D a) (l : a ≤ b) : ArtinGaloisNs818 D b := ⟨h.1.trans l, matrix_linear_le_lem_600 h.2.1 l, matrix_le_lem_198 h.2.2 l⟩
theorem matrix_linear_le_lem_362 {B : CoreArithmeticNs3622 g} (h : MatrixLinearNs2200 B a) (l : a ≤ b) : MatrixLinearNs2200 B b := ⟨matrix_linear_le_lem_2262 h.1 l, matrix_linear_le_lem_2262 h.2.1 l, matrix_linear_le_lem_2262 h.2.2.1 l, fun i => combinatorics_graph_le_lem_3198 (h.2.2.2 i) l⟩
theorem matrix_linear_eq_lem_4618 {x : IsPolynomialRingsEqPred490 n ℚ} (h : AbelianHeightsNs252 a x) (l : a ≤ b) : AbelianHeightsNs252 b x := fun i => ⟨(h i).1.trans l, (h i).2.trans l⟩
theorem matrix_linear_le_lem_1934 {x : IsPolynomialRingsEqPred490 n ℚ} (h : AbelianHeightsNs252 a x) : IsArtinGaloisEqPred1018 ℚ a x := fun i => poly_coeff_nat_deg_eq_lem (h i.1).1 (h i.1).2
theorem submodule_le_lem_136 (h : ConvexMeasurePermNs D a) (l : a ≤ b) : ConvexMeasurePermNs D b := ⟨h.1.trans l, (matrix_linear_le_lem_600 ⟨h.1, h.2.1⟩ l).2, matrix_linear_eq_lem_4618 h.2.2.1 l,
  h.2.2.2.trans (Submodule.span_mono fun _ q => ⟨q.1, matrix_linear_eq_lem_4618 q.2 l⟩)⟩
theorem submodule_le_lem_244 {μ₀} {B : CoreArithmeticNs3622 g} {𝔲} {e : CoreArithmeticNs40 D μ₀ r B 𝔲} (h : IsMatrixExistsPred86 e a) (l : a ≤ b) : IsMatrixExistsPred86 e b :=
  ⟨submodule_le_lem_136 h.1 l, h.2.1.trans l, matrix_linear_le_lem_362 h.2.2.1 l, combinatorics_graph_le_lem_3198 h.2.2.2.1 l, fun i => combinatorics_graph_le_lem_3198 (h.2.2.2.2.1 i) l, h.2.2.2.2.2.trans
    (Submodule.span_mono fun _ q => ⟨q.1, q.2.imp fun _ q => ⟨fun i j => (q.1 i j).trans (Nat.cast_le.2 l), q.2⟩⟩)⟩
theorem idealIdealDef {s : Sc} (h : ConvexMeasurePermNs D a) (l : a ≤ s.R) : PolynomialRingsNs1906 s D.L 0 ∧ LinearRecurrenceNs138 ℚ s D.w 0 := ⟨⟨matrix_linear_le_lem_600 ⟨h.1, h.2.1⟩ l⟩, ⟨matrix_le_lem_198 (matrix_linear_le_lem_1934 h.2.2.1) l⟩⟩

theorem matrix_linear_exists_lem_394 (x : CoreArithmeticStruct268) (γ : PolynomialRingsNs712 F) (sumDef_200 : PureShimuraBounds.IsPolynomialRingsExistsPred146 F) (matrix_linear_exists_of_lin_indep_matrix_lem : IsPolynomialRingsExistsPred346 F) : IsCardSumExistsPred10 (IsCombinatoricsGraphLePred60 F) := by
  rintro n D _ ⟨y₀, v₀, s₀, h₀, core_arithmetic_eq_lem_15176, hs, rfl⟩ R B matrix_linear_le_lem_2338
  obtain ⟨s, e⟩ : ∃ s, s = coreArithmeticDef_1832 γ B := ⟨_, rfl⟩
  have st : ∀ {j i} k, j + 9 * i ≤ 9 * k → A j (s.convex_measure_le_lem_54 i) ≤ s.convex_measure_le_lem_54 k := fun k l => e ▸ artin_galois_le_lem_1066 γ B k l
  have mvpoly_poly_ideal_mem_lem_34 : ∀ i, F (s.convex_measure_le_lem_54 i) = s.convex_measure_le_lem_54 (i + 1) := fun i => e ▸ ((coreArithmeticDef_1832 γ B).computable_eq_lem_30 i).symm
  rw [show IsCombinatoricsGraphLePred60 F R = s.convex_measure_le_lem_54 99 from e ▸ rfl]
  replace matrix_linear_le_lem_2338 : ∀ i, ConvexMeasurePermNs D (s.convex_measure_le_lem_54 i) := fun i => submodule_le_lem_136 matrix_linear_le_lem_2338 (e ▸ (coreArithmeticDef_1832 γ B).up (i := 0))
  clear e
  have := fun i => (idealIdealDef (s := coreArithmeticDef_2880 (s.abs_lt_lem_418 i)) (matrix_linear_le_lem_2338 i) le_rfl).1
  have := fun i => (idealIdealDef (s := coreArithmeticDef_2880 (s.abs_lt_lem_418 i)) (matrix_linear_le_lem_2338 i) le_rfl).2
  obtain ⟨m, L', α, β, a, ⟨c1⟩, ⟨c2⟩⟩ := matrix_linear_exists_lem_1498 (s := coreArithmeticDef_2880 (s.abs_lt_lem_418 0)) (D := D)
  replace c1 := matrix_linear_le_lem_600 c1 (st 7 (by omega))
  replace c2 := matrix_le_lem_198 c2 (st 8 (by omega))
  obtain ⟨_, o, matrix_linear_eq_lem_12938⟩ := sumDef_200 m L' _ (s.abs_lt_lem_418 7) c1 _ (a.matrix_linear_nonempty_lem_12 h₀)
  obtain ⟨y, q, rfl, -⟩ := a.combinatorics_graph_eq_lem_462 h₀ o
  have h := LinearRecurrenceNatNs8.convex_measure_le_lem_18 q
  rw [mvpoly_poly_ideal_mem_lem_34] at matrix_linear_eq_lem_12938
  have : LinearRecurrenceNs138 ℚ (coreArithmeticDef_2880 (s.abs_lt_lem_418 8)) α 0 := ⟨c2⟩
  have : LinearRecurrenceNs138 ℝ (coreArithmeticDef_2880 (s.abs_lt_lem_418 8)) (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y) 0 := ⟨matrix_linear_eq_lem_12938⟩
  have : LinearRecurrenceNs138 ℝ (coreArithmeticDef_2880 (s.abs_lt_lem_418 15)) y 0 := ⟨matrix_le_lem_198 (matrix_linear_eq_lem_762 (s.abs_lt_lem_418 8) h a) (st 15 (by omega))⟩
  obtain ⟨r, matrix_linear_iff_lem_120, χ, p, S, combinatoricsGraphDef_634⟩ := matrix_linear_eq_lem_9862 (s.abs_lt_lem_418 15) h
  replace combinatoricsGraphDef_634 := matrix_le_lem_198 combinatoricsGraphDef_634 (st 20 (by omega))
  have : CoreArithmeticNs1070 s n 0 := ⟨(matrix_linear_le_lem_2338 0).1⟩
  have : CoreArithmeticNs1070 s r 1 := ⟨matrix_linear_iff_lem_120.trans (absDef s _ _)⟩
  obtain ⟨_, _⟩ := idealIdealDef (s := sum_eq_lem_62 0 (s.abs_lt_lem_418 20)) (matrix_linear_le_lem_2338 20) le_rfl
  have : CoreArithmeticNs1070 (sum_eq_lem_62 0 (s.abs_lt_lem_418 20)) r 0 := ⟨absDef s _ 20⟩
  have : LinearRecurrenceNs138 ℚ (sum_eq_lem_62 0 (s.abs_lt_lem_418 20)) χ 0 := ⟨combinatoricsGraphDef_634⟩
  obtain ⟨g, convexMeasureDef_662, k, rfl, combinatoricsGraphDef_290⟩ := matrix_linear_eq_lem_96 (s := sum_eq_lem_62 0 (s.abs_lt_lem_418 20)) h χ p
  have : CoreArithmeticNs1070 s g 2 := ⟨convexMeasureDef_662.trans (absDef s _ _)⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 (s.abs_lt_lem_418 22)) g 0 := ⟨absDef s _ 22⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 (s.abs_lt_lem_418 22)) r 0 := ⟨absDef s _ 22⟩
  have : LinearRecurrenceNs138 ℚ (coreArithmeticDef_2880 (s.abs_lt_lem_418 22)) k.χ 0 := ⟨matrix_le_lem_198 combinatoricsGraphDef_634 s.up⟩
  have : ∀ j, LinearRecurrenceNs138 ℚ (coreArithmeticDef_2880 (s.abs_lt_lem_418 22)) (k.F j) 0 := fun j => ⟨matrix_le_lem_198 (combinatoricsGraphDef_290 j).1.al ((polynomial_rings_le_lem_586 4 _ _).trans
    ((ack_le_ack (by omega) (absDef s (s.convex_measure_le_lem_54 20 + (20 * (r * n) + 20)) 21)).trans (st (j := 1) 22 (by omega))))⟩
  have polynomial_rings_prop_lem_1164 := matrix_linear_prop_lem_1558 (s := coreArithmeticDef_2880 (s.abs_lt_lem_418 22)) k fun j => (combinatoricsGraphDef_290 j).2
  obtain ⟨⟨_, CoreArithmeticNs3580, E, ρ, π, e, sg, pr⟩, rfl, polynomialRingsDef_692⟩ := matrix_linear_exists_of_lin_indep_matrix_lem g ⟨m, L', _, a.matrix_linear_nonempty_lem_12 h⟩ _ (absDef s _ 8) ⟨s.abs_lt_lem_418 8, matrix_linear_le_lem_600 c1 s.up, matrix_linear_eq_lem_12938⟩
  obtain ⟨ε, e1, e2⟩ := IsCoreArithmeticEqPred10 x.G.f.val_fld_574 x.l.val_fld_388 x.l.val_fld_1226 x.l.val_fld_5166 h core_arithmetic_eq_lem_15176 hs a k S p (sg := sg) (pr := pr)
    (connectedComponentIn_eq ((matrix_linear_iff_lem_266 h₀ core_arithmetic_eq_lem_15176 hs).2 ⟨y, q, _, core_arithmetic_eq_lem_15176, _, hs, rfl⟩))
  have := fun i : Fin n => (inferInstance : LinearRecurrenceNs138 ℚ (coreArithmeticDef_2880 (s.abs_lt_lem_418 22)) (Pi.single i 1 : IsPolynomialRingsEqPred490 n ℚ) 1)
  refine ⟨g, r, _, _, ε, matrix_linear_le_lem_2338 _, absDef s _ _, matrix_linear_le_lem_362 polynomialRingsDef_692 ((mvpoly_poly_ideal_mem_lem_34 8).trans_le s.up), fun i j => (congrArg (PolynomialRingsNs410 _ <| · i j) e2).mpr (polynomial_rings_le_lem_1476 (c2 (i, j, ())) s.up),
    fun i => (congrArg (fun f : _ →ₗ[ℚ] _ => MatrixLinearNs1734 _ (f _)) e1).mpr (combinatorics_graph_le_lem_3198 (polynomial_rings_prop_lem_1164 _).2 (st 99 (by omega))),
    Submodule.map_le_iff_le_comap.2 ((matrix_linear_le_lem_2338 22).2.2.2.trans (Submodule.span_le.2 fun z o => ?_))⟩
  have : LinearRecurrenceNs138 ℚ (coreArithmeticDef_2880 (s.abs_lt_lem_418 22)) z 1 := ⟨matrix_le_lem_198 (matrix_linear_le_lem_1934 o.2) (P.matrix_linear_le_lem_576 1 _)⟩
  have : LinearRecurrenceNs138 ℚ s (k.s ℚ z) 26 := ⟨matrix_le_lem_198 (polynomial_rings_prop_lem_1164 z).1.al (st 26 (by omega))⟩
  choose c hc using fun i j => den CoreArithmeticNs186.norm_le_lem_130 (polynomial_rings_exists_lem_10 s 26 (q := k.s ℚ z i j))
  rw [SetLike.mem_coe, Submodule.mem_comap, ← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 (s.convex_measure_le_lem_54 26).factorial_ne_zero)]
  refine Submodule.subset_span ⟨Submodule.smul_mem _ _ ⟨z, o.1, rfl⟩, of c, fun i j => abs_exists_lem_156 CoreArithmeticNs186.norm_le_lem_130 ?_, Matrix.ext hc⟩
  rw [of_apply, hc]
  exact polynomial_rings_exists_lem_10 s 99
end MixedShimuraBounds.E

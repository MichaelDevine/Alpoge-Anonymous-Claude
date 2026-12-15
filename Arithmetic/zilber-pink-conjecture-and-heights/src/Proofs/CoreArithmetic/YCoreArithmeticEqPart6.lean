import Proofs.CombinatoricsGraph.YMvpolyPolySupp
import Proofs.MatrixLinear.LMatrixLinearMemPart2
import Proofs.CoreArithmetic.FinitelyGeneratedOfDegreTendstoNormEventually

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064.Y
open Matrix Complex Filter Topology Metric
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2 IsArtinGaloisExistsPred448)
open PureShimura.N.CoreArithmeticNs322 (matrix_linear_eq_lem_2506)
open PureShimura.CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 core_arithmetic_mem_lem_812)
open PureShimura.L (artinGaloisDef_1108 matrix_linear_eq_lem_8980 matrix_eq_lem_940 matrix_linear_eq_lem_7176)
variable {D : PolynomialRingsNs280} {γ : matrixLinearDef_768 D.n}

theorem core_arithmetic_eq_lem_6568 (γ δ : matrixLinearDef_768 D.n) (x : IsPolynomialRingsEqPred490 D.n ℝ) : arithmeticAction γ (arithmeticAction δ x) = arithmeticAction (γ * δ) x :=
  (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x) (matrix_eq_lem_940 γ δ).symm)
theorem core_arithmetic_mem_lem_162 (x : IsPolynomialRingsEqPred490 D.n ℝ) : arithmeticAction 1 x = x := (congrArg (· *ᵥ x) L.matrix_eq_lem_1670).trans (one_mulVec x)
theorem polynomial_rings_ne_zero_lem_158 (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) {x : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) : arithmeticAction γ x ∈ D.X := h.2.subset ⟨x, hx, rfl⟩
theorem core_arithmetic_eq_lem_7524 (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) (Z : IsPolynomialRingsEqPred490 D.n ℂ) : D.e2 (IsAbsPropPred2 D γ *ᵥ Z) * IsAbsPropPred2 D γ = IsAbsPropPred2 D γ * D.e2 Z := by
  have e : ad D.L ℂ (IsAbsPropPred2 D γ *ᵥ Z) * IsAbsPropPred2 D γ = IsAbsPropPred2 D γ * ad D.L ℂ Z := ((core_arithmetic_mem_lem_812 h).1.2 Z).symm
  rw [PolynomialRingsNs280.e2, PolynomialRingsNs280.e2, add_mul, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, sq, sq, mul_assoc, e, ← mul_assoc,
    e, one_mul, mul_one, mul_assoc]
theorem sum_eq_lem_1252 (R : Type) [CommRing R] (γ : matrixLinearDef_768 D.n) {m : ℕ} (N : Fin m → IsPolynomialRingsEqPred490 D.n ℤ) (z : Fin m → R) :
    (∑ j, z j • fun i => ((γ.1 *ᵥ N j) i : R)) = artinGaloisDef_1108 R γ *ᵥ ∑ j, z j • fun i => (N j i : R) := by
  rw [mulVec_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [mulVec_smul]; congr 1; exact funext fun i => RingHom.map_mulVec (Int.castRingHom R) γ.1 (N j) i
theorem core_arithmetic_prop_lem_3974 (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) (a : D.MatrixLinearNs1498) (z : Fin a.m → ℂ) {x y : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X)
    (t : D.SchemesCurvesNs116 (a.sumDef_266 z) x y) : MatrixLinearNs34 D (D.e2 (IsAbsPropPred2 D γ *ᵥ a.sumDef_266 z)) ∧ D.SchemesCurvesNs116 (IsAbsPropPred2 D γ *ᵥ a.sumDef_266 z) (arithmeticAction γ x) (arithmeticAction γ y) := by
  have a1 : MatrixLinearNs34 D (D.e2 (IsAbsPropPred2 D γ *ᵥ a.sumDef_266 z)) := by
    rw [← mul_nonsing_inv_cancel_right (IsAbsPropPred2 D γ) (D.e2 _) (core_arithmetic_mem_lem_812 h).1.1, core_arithmetic_eq_lem_7524 h]
    exact matrix_linear_eq_lem_2506 (matrix_linear_eq_lem_2506 (core_arithmetic_mem_lem_812 h).1 (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a z)) (N.CoreArithmeticNs322.matrix_linear_eq_lem_110 (core_arithmetic_mem_lem_812 h).1 (mul_nonsing_inv _ (core_arithmetic_mem_lem_812 h).1.1))
  exact ⟨a1, (core_arithmetic_eq_lem_9512 artinGaloisDef_260 hx (core_arithmetic_mem_lem_812 h).1 ((core_arithmetic_mem_lem_812 h).2.2 x hx) a1).2
    (core_arithmetic_eq_lem_7524 h _ ▸ (core_arithmetic_eq_lem_9512 artinGaloisDef_260 hx (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a z) t (core_arithmetic_mem_lem_812 h).1).1 ((core_arithmetic_mem_lem_812 h).2.2 y t.1))⟩
theorem convex_measure_eq_lem_2610 (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) (a : D.MatrixLinearNs1498) {z : Fin a.m → ℂ} (hz : ∀ j, 0 ≤ (z j).im)
    {x y : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) (t : D.SchemesCurvesNs116 (IsAbsPropPred2 D γ *ᵥ a.sumDef_266 z) (arithmeticAction γ x) y) : ∃ y', D.SchemesCurvesNs116 (a.sumDef_266 z) x y' ∧ y = arithmeticAction γ y' :=
  (a.pos z hz x hx).imp fun _ t' => ⟨t', (card_exists_lem_116 artinGaloisDef_260 (polynomial_rings_ne_zero_lem_158 h hx) (core_arithmetic_prop_lem_3974 artinGaloisDef_260 h a z hx t').1 t).symm.trans
    (card_exists_lem_116 artinGaloisDef_260 (polynomial_rings_ne_zero_lem_158 h hx) (core_arithmetic_prop_lem_3974 artinGaloisDef_260 h a z hx t').1 (core_arithmetic_prop_lem_3974 artinGaloisDef_260 h a z hx t').2)⟩
def coreArithmeticDef_292 (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) (a : D.MatrixLinearNs1498) : D.MatrixLinearNs1498 where
  m := a.m
  N j := γ.1 *ᵥ a.N j
  K := arithmeticAction γ '' a.K
  matrix_linear_exists_lem_198 := ⟨a.matrix_linear_exists_lem_198.1.image (continuous_const.matrix_mulVec continuous_id), Set.image_subset_iff.2 fun _ m => polynomial_rings_ne_zero_lem_158 h (a.matrix_linear_exists_lem_198.2 m)⟩
  ind := a.ind.map' γ.1.mulVecLin (LinearMap.ker_eq_bot.2 (mulVec_injective_of_isUnit γ.isUnit))
  polynomialRingsDef_124 i j k := ⟨by rw [mulVec_mulVec, ← h.1, ← mulVec_mulVec, (a.polynomialRingsDef_124 i j k).1, mulVec_zero], γ.isUnit.mul_right_cancel (by
    rw [mul_assoc, ← h.1, ← mul_assoc, mul_assoc _ _ γ.1, ← h.1, ← mul_assoc, ← h.1, mul_assoc γ.1, mul_assoc γ.1,
      (a.polynomialRingsDef_124 i j k).2, mul_zero, zero_mul])⟩
  pos z hz x hx := by
    obtain ⟨x', m, rfl⟩ := h.2.superset hx
    obtain ⟨y, t⟩ := a.pos z hz x' m
    exact ⟨_, by rw [sum_eq_lem_1252]; exact (core_arithmetic_prop_lem_3974 artinGaloisDef_260 h a z m t).2⟩
  IsMvpolyPolyCardExistsPred10 := by
    obtain ⟨B, hB⟩ := a.IsMvpolyPolyCardExistsPred10
    refine ⟨‖LinearMap.toContinuousLinearMap (artinGaloisDef_1108 ℝ γ).mulVecLin‖ * B, ?_⟩
    rintro t ht _ ⟨x, hx, rfl⟩ y tr
    rw [sum_eq_lem_1252] at tr ⊢
    obtain ⟨y, t', rfl⟩ := convex_measure_eq_lem_2610 artinGaloisDef_260 h a (z := fun j => I * t j) (fun j => by simpa using ht j) (a.matrix_linear_exists_lem_198.2 hx) tr
    exact (congrArg _ (mulVec_add _ _ _).symm).trans_le (((LinearMap.toContinuousLinearMap (artinGaloisDef_1108 ℝ γ).mulVecLin).le_opNorm
      _).trans (mul_le_mul_of_nonneg_left (hB t ht x hx y t') (norm_nonneg _)))
theorem core_arithmetic_eq_lem_2210 (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) (a : D.MatrixLinearNs1498) (z : Fin a.m → ℂ) :
    (coreArithmeticDef_292 artinGaloisDef_260 h a).sumDef_266 z = IsAbsPropPred2 D γ *ᵥ a.sumDef_266 z := sum_eq_lem_1252 ℂ γ a.N z
theorem core_arithmetic_prop_lem_2880 (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (cn : IsDiffAbsExistsPred) (h_step_hyp_5834 : IsTensorLiouvilleIffPred8) (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) (h' : IsMatrixLinearEqPred634 D.L D.y₀ γ⁻¹) {a : D.MatrixLinearNs1498} {k f}
    (l : AbelianHeightsNs112 a k f) : AbelianHeightsNs112 (coreArithmeticDef_292 artinGaloisDef_260 h a) k (idealIdealDef D γ⁻¹ k f) := by
  obtain ⟨ε, ε0, l⟩ := l
  obtain ⟨-, C, c, hC⟩ := (h_step_hyp_5834 D).2.1 (IsAbsPropPred2 D γ⁻¹)
  obtain ⟨R, hR⟩ := (coreArithmeticDef_292 artinGaloisDef_260 h a).matrix_linear_exists_lem_198.1.isBounded.exists_norm_le
  refine ⟨ε / ((|C| + 1) * (1 + |R|) ^ c) ^ k, by positivity, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ z y hz t
  have b : ‖D.detDef_26 (IsAbsPropPred2 D γ⁻¹) (arithmeticAction γ x)‖ ≤ (|C| + 1) * (1 + |R|) ^ c := (hC _ (polynomial_rings_ne_zero_lem_158 h (a.matrix_linear_exists_lem_198.2 hx))).trans (by
    gcongr
    exacts [(le_abs_self C).trans (le_add_of_nonneg_right zero_le_one), (hR _ ⟨x, hx, rfl⟩).trans (le_abs_self R)])
  have c1 := ((cn D).1 _ (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 _ z) _ (polynomial_rings_ne_zero_lem_158 h (a.matrix_linear_exists_lem_198.2 hx)) y t).2.1 (IsAbsPropPred2 D γ⁻¹)
  have c2 := ((cn D).1 _ (core_arithmetic_mem_lem_812 h').1 _ (polynomial_rings_ne_zero_lem_158 h (a.matrix_linear_exists_lem_198.2 hx)) _ ((core_arithmetic_mem_lem_812 h').2.2 _ (polynomial_rings_ne_zero_lem_158 h (a.matrix_linear_exists_lem_198.2 hx)))).2.1
    (D.e2 (a.sumDef_266 z))
  have n0 := norm_pos_iff.2 ((cn D).1 _ (core_arithmetic_mem_lem_812 h').1 _ t.1 _ ((core_arithmetic_mem_lem_812 h').2.2 _ t.1)).1
  rw [core_arithmetic_eq_lem_2210 artinGaloisDef_260 h a z] at t c1 ⊢
  obtain ⟨y, t', rfl⟩ := convex_measure_eq_lem_2610 artinGaloisDef_260 h a hz (a.matrix_linear_exists_lem_198.2 hx) t
  rw [← core_arithmetic_eq_lem_7524 h', mulVec_mulVec, show IsAbsPropPred2 D γ⁻¹ * IsAbsPropPred2 D γ = 1 from (matrix_linear_eq_lem_8980 γ).2, one_mulVec, c2, core_arithmetic_eq_lem_6568, inv_mul_cancel,
    core_arithmetic_mem_lem_162] at c1
  rw [idealIdealDef, core_arithmetic_eq_lem_6568, inv_mul_cancel, core_arithmetic_mem_lem_162, norm_div, norm_pow, le_div_iff₀ (pow_pos n0 k), mul_assoc, ← mul_pow,
    ← norm_mul, mul_comm (D.detDef_26 _ _), ← c1, norm_mul, mul_pow ‖_‖, div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← mul_assoc]
  exact mul_le_mul (l x hx z y hz t') (pow_le_pow_left₀ (norm_nonneg _) b k) (pow_nonneg (norm_nonneg _) k)
    (norm_nonneg _)

def IsCoreArithmeticExistsPred194 : Prop := ∀ (D : PolynomialRingsNs280) (M : ℕ) U y, 0 < M → D.ArtinGaloisNs1668 U y → ∃ 𝒞 : Set D.MatrixLinearNs1498, 𝒞.Finite ∧
  (∀ x ∈ D.submoduleAbsDef U y, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ a ∈ 𝒞, arithmeticAction γ x ∈ a.set) ∧
  ∀ a ∈ 𝒞, a.K ⊆ D.submoduleAbsDef U y ∧ (∀ j, submoduleDef_248 (a.N j) ∈ U) ∧ ∃ k f, 0 < k ∧ D.ArtinGaloisNs1316 M k f ∧ AbelianHeightsNs112 a k f
theorem core_arithmetic_eq_lem_7916 (red : IsArtinGaloisExistsPred504) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (lv : F.CanonicalHeights) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (IsProdLePred14 : F.IsAbsLtPred10) (cn : IsDiffAbsExistsPred) (h_step_hyp_5834 : IsTensorLiouvilleIffPred8) (bp : IsTensorLiouvilleExistsPred30) : IsCoreArithmeticExistsPred194 := by
  intro D M U y M0 h
  obtain ⟨c, PP, c0, red⟩ := red D
  have ia := fun γ : D.core_arithmetic_eq_of_matrix_lem_476 3 => (((lv D 3).1 γ.1).1 γ.2).1
  have ib := fun γ (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) => (((lv D 3).1 γ⁻¹).1 (inv_mem g)).1
  have q : ∀ γ : matrixLinearDef_768 D.n, (submoduleMatrixMatrixDef_2 (submoduleDef_162 γ)).mulVec = arithmeticAction γ := fun γ => by
    rw [show submoduleMatrixMatrixDef_2 (submoduleDef_162 γ) = artinGaloisDef_1108 ℝ γ by ext; simp [submoduleMatrixMatrixDef_2, submoduleDef_162]]; rfl
  have absDef_436 := fun γ : D.core_arithmetic_eq_of_matrix_lem_476 3 => complex_analytic_eq_lem_634 D D _ U y ((lv D 3).2 _ (ia γ)) h
  choose 𝒞 f1 f2 linear_recurrence_eq_lem_228 using fun p : matrixLinearDef_768 D.n × D.core_arithmetic_eq_of_matrix_lem_476 3 => bp D M p.1 c _ _ M0 c0 (absDef_436 p.2).1
  have : NeZero M := ⟨M0.ne'⟩
  obtain ⟨T, T1, MatrixLinearNs352, PolynomialRingsNs1402⟩ := Set.Finite.exists_subset_finite_image_eq
    (s := {p : matrixLinearDef_768 D.n × D.core_arithmetic_eq_of_matrix_lem_476 3 | p.1 ∈ PP ∧ (arithmeticAction p.2.1 '' D.submoduleAbsDef U y ∩ {x | D.PolynomialRingsNs6 p.1 c x}).Nonempty})
    (f := fun p => (p.1, arithmeticAction p.2.1 '' D.submoduleAbsDef U y, artinGaloisDef_1108 (ZMod M) p.2.1)) ((PP.finite_toSet.prod ((PP.finite_toSet.biUnion
      fun P _ => IsProdLePred14 D P c U y c0 h).prod Set.finite_univ)).subset (Set.image_subset_iff.2 fun p m =>
        ⟨m.1, Set.mem_biUnion m.1 ⟨⟨_, ia p.2, rfl⟩, m.2⟩, trivial⟩)) subset_rfl
  refine ⟨⋃ p ∈ T, coreArithmeticDef_292 artinGaloisDef_260 (ib _ p.2.2) '' 𝒞 p, MatrixLinearNs352.biUnion fun p _ => (f1 p).image _, fun x hx => ?_, fun a m => ?_⟩
  · obtain ⟨γ, g, P, hP, r⟩ := red x hx.1
    obtain ⟨p, hp, e⟩ := PolynomialRingsNs1402.ge ⟨(P, ⟨γ, g⟩), ⟨hP, _, ⟨x, hx, rfl⟩, r⟩, rfl⟩
    obtain ⟨rfl, e1, e2⟩ : p.1 = P ∧ arithmeticAction p.2.1 '' D.submoduleAbsDef U y = arithmeticAction γ '' D.submoduleAbsDef U y ∧ artinGaloisDef_1108 (ZMod M) p.2.1 = artinGaloisDef_1108 (ZMod M) γ := by
      simpa only [Prod.mk.injEq] using e
    obtain ⟨a, ha, t, t0, x', m, tr⟩ := f2 p (arithmeticAction γ x) (by rw [← (absDef_436 p.2).2.1, q, e1]; exact ⟨x, hx, rfl⟩) r
    refine ⟨p.2.1⁻¹ * γ, ((lv D M).1 _).2 ⟨ia ⟨_, mul_mem (inv_mem p.2.2) g⟩, fun i j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩, _,
      Set.mem_biUnion hp ⟨a, ha, rfl⟩, t, t0, _, ⟨x', m, rfl⟩, ?_⟩
    · have := matrix_eq_lem_940 (R := ZMod M) p.2.1⁻¹ γ
      rw [← e2, (matrix_linear_eq_lem_8980 _).2, ← L.matrix_eq_lem_1670] at this
      rw [Matrix.sub_apply, Int.cast_sub]; exact sub_eq_zero.2 (congrFun (congrFun this i) j)
    · rw [← core_arithmetic_eq_lem_6568]
      exact (congrArg (D.SchemesCurvesNs116 · _ _) (core_arithmetic_eq_lem_2210 artinGaloisDef_260 (ib _ p.2.2) a _)).mpr (core_arithmetic_prop_lem_3974 artinGaloisDef_260 (ib _ p.2.2) a _ (a.matrix_linear_exists_lem_198.2 m) tr).2
  · obtain ⟨p, -, a, ha, rfl⟩ := Set.mem_iUnion₂.1 m
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, k, f, linear_recurrence_eq_lem_476, hf, l⟩ := linear_recurrence_eq_lem_228 p a ha
    refine ⟨?_, fun j => ?_, k, _, linear_recurrence_eq_lem_476, ((h_step_hyp_5834 D).2.2 _ k f (ib _ (inv_mem p.2.2))).2.1 M hf,
      core_arithmetic_prop_lem_2880 artinGaloisDef_260 cn h_step_hyp_5834 _ (ib _ (inv_mem p.2.2)) l⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨x', hx', rfl⟩ := (absDef_436 p.2).2.1.ge (mvpoly_poly_eq_lem_1986 hx)
      rwa [q, core_arithmetic_eq_lem_6568, inv_mul_cancel, core_arithmetic_mem_lem_162]
    · obtain ⟨x, hx, e⟩ := polynomial_rings_eq_lem_4406 j
      have : submoduleDef_248 ((coreArithmeticDef_292 artinGaloisDef_260 (ib _ p.2.2) a).N j) = artinGaloisDef_1108 ℚ p.2.1⁻¹ *ᵥ submoduleDef_248 (a.N j) :=
        funext fun i => RingHom.map_mulVec (Int.castRingHom ℚ) _ (a.N j) i
      rwa [this, ← e, show (submoduleDef_162 p.2.1).mulVecLin x = artinGaloisDef_1108 ℚ p.2.1 *ᵥ x from rfl, mulVec_mulVec, (matrix_linear_eq_lem_8980 _).2, one_mulVec]
theorem witt_subspace_prop_lem_592 (h : IsCoreArithmeticExistsPred194) : FinitelyGeneratedOfDegree.IsCoreArithmeticExistsPred302 := fun D M M0 _ => by
  obtain ⟨𝒞, a, b, c⟩ := h D M ⊤ D.y₀ M0 ⟨mvpoly_poly_coeff_le_lem_62, fun _ _ _ _ => trivial, fun _ _ => L.matrix_linear_mem_lem_2534⟩
  exact ⟨𝒞, a, fun y hy => b y ⟨hy, L.matrix_linear_mem_lem_2534⟩, fun x hx => (c x hx).2.2⟩

end PureShimura.CombinatoricsGraphNs1064.Y

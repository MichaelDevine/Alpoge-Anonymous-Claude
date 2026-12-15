import Proofs.CombinatoricsGraph.PureShimuraBoundsPolynomialRingsEq
import Proofs.CoreArithmetic.MCoreArithmeticExists
import Proofs.ArtinGalois.PolynomialRingsNs1896ArtinGaloisMem

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.PolynomialRingsNs1896
open Matrix PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.TensorLiouvilleNs16.T
open ArtinGaloisNs1350 (CombinatoricsGraphNs618 ArtinGaloisNs300 Is MatrixLinearNs2814)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {ε : m.κ ≃ Fin (C.r 3)} {W : ArtinGaloisNs530 D C s K}
  {ψ : W.F ≃+* T.F} {i : Fin (C.r 3)} {M p : ℕ} {b : W.F} {x : T.X} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {B : Subgroup T.G} {V : ValuationSubring ℂ}
  {l N : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l} (A : W.SchemesCurvesNs726 H N)
theorem core_arithmetic_prop_lem_1176 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (core_arithmetic_prop_of_prime_lem_8 : ConvexMeasureNs1604.IsIdealExistsPred12) (star : ConvexMeasureNs1604.PolynomialRingsStruct424) (matrix_linear_le_of_matrix_lem_2 : ConvexMeasureNs1604.IsPolynomialRingsIffPred54) (matrixDef_726 : SchemesCurvesNs.cardSumZmodDef) (matrix_linear_iff_lem_120 : MatrixLinearNs832.matrixMatrixDef_282) (off : IsTotDegExistsPred8) (convex_measure_eq_lem_2560 : IsAbsIffPred12) (a1 : CombinatoricsGraphNs6)
    (a3 : MatrixLinearNs2338) (artin_galois_eq_lem_2278 : MatrixLinearNs14.IsValSumExistsPred) (matrixLinearDef_580 : PureShimuraBounds.M.IsMatrixLinearLtPred26 S) (all : PureShimuraBounds.M.IsPrimeExistsPred136 ℱ S) (core_arithmetic_exists_lem_408 : PureShimuraBounds.M.IsMatrixLinearEqPred664 ℱ) (matrix_linear_eq_lem_6756 : PureShimuraBounds.M.IsCoprimeMemPred6 ℱ S) (matrix_linear_eq_zero_lem_1428 : PureShimuraBounds.M.CombinatoricsGraphNs560 ℱ S) (artinGaloisDef_1594 : PureShimuraBounds.M.IsMatrixLinearEqPred950 ℱ) (a2 : PureShimuraBounds.M.MatrixLinearNs2 ℱ S)
    (nm : PureShimuraBounds.M.combinatoricsGraphDef_78 ℱ S) (matrix_linear_exists_lem_1506 : PureShimuraBounds.M.IsCoreArithmeticExistsPred270 ℱ) (matrix_linear_le_lem_2338 : PureShimuraBounds.M.IsMatrixLinearExistsPred296 ℱ S) (polynomial_rings_le_lem_1056 : PureShimuraBounds.C.IsPrimeValAbsExistsPred ℱ) : PureShimuraBounds.M.coreArithmeticDef_2528 (fun R => ℱ (ℱ R)) S := by
  intro D 𝔱 T o m x R combinatoricsGraphDef_40 z₀ xs ε li
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 combinatoricsGraphDef_40.1.1
  have := combinatoricsGraphDef_40.1.2.1.1
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := combinatoricsGraphDef_40.2.1
  have is := z₀.is
  have rat := xs.linear_recurrence_le_lem
  have tac_step_4 := core_arithmetic_exists_lem_408 T m R z₀.mvpoly_poly_eq_lem_12
  have abs_ne_zero_lem_140 := matrix_linear_eq_lem_6756 D _ 3 T o m R z₀
  have al := fun p hp n v => PureShimuraBounds.M.prime_le_lem_86 (all D D R combinatoricsGraphDef_40.1 combinatoricsGraphDef_40.1) (p := p) hp v n
  have up := artinGaloisDef_1594 T m R z₀.mvpoly_poly_eq_lem_12.1
  replace a2 := a2 D _ 3 T o m R z₀ rfl
  have linear_recurrence_eq_zero_of_submodule_matrix_lem_4 := matrix_linear_eq_zero_lem_1428 D _ 3 R combinatoricsGraphDef_40.1 z₀.convex_measure_le_lem_54 (matrix_linear_iff_lem_120 D _ 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1 combinatoricsGraphDef_40.2.2.1
  replace matrixLinearDef_580 := matrixLinearDef_580 D _ 3 T o m R z₀ rfl
  have core_arithmetic_le_lem_306 : m.WittSubspaceNs42 (PureShimuraBounds.M.CardStruct150 R) x := xs.coreArithmeticDef_352
  obtain ⟨s, l, H, ν, 𝒬, E₀, matrixLinearDef_1370, matrixMatrixDef_114⟩ := matrix_linear_exists_lem_1506 D R combinatoricsGraphDef_40.1
  obtain ⟨R', _, N₀, matrixLinearDef_216, _, -, val_iff_lem_160, polynomial_rings_le_lem_1056⟩ := polynomial_rings_le_lem_1056 T D o _ m is _ ε (ℱ R) s l H ν 𝒬 E₀ is li (matrix_linear_le_lem_2338 D _ 3 T o m R z₀) matrixLinearDef_1370 matrixMatrixDef_114
    (nm D _ R rfl combinatoricsGraphDef_40.1 3 z₀.convex_measure_le_lem_54).ζ
  have sh : PolynomialRingsNs1196.IsCoreArithmeticEqPred2142 s H (-ν) := ⟨matrixLinearDef_1370.submodule_eq_lem_354.1, matrixLinearDef_1370.submodule_eq_lem_354.2.1, fun i => by rw [matrixLinearDef_1370.submodule_eq_lem_354.2.2, dotProduct_neg, neg_add_eq_sub]⟩
  have le : (PureShimuraBounds.M.CardStruct150 R ≤ PureShimuraBounds.M.CardStruct150 R' ∧ PureShimuraBounds.M.CardStruct150 (ℱ R) ≤ PureShimuraBounds.M.CardStruct150 R') ∧ PureShimuraBounds.M.CardStruct150 (ℱ R) ≤ PureShimuraBounds.M.CardStruct150 R' ∧ PureShimuraBounds.M.CardStruct150 R ≤ PureShimuraBounds.M.CardStruct150 R' := ⟨⟨PureShimuraBounds.M.combinatorics_graph_le_of_abs_lem_36, PureShimuraBounds.M.combinatorics_graph_le_of_abs_lem_36⟩, PureShimuraBounds.M.combinatorics_graph_le_of_abs_lem_36, PureShimuraBounds.M.combinatorics_graph_le_of_abs_lem_36⟩
  have k₀ : PureShimuraBounds.M.CardStruct150 R' ≤ PureShimuraBounds.M.CardStruct150 (ℱ (ℱ R)) := PureShimuraBounds.M.combinatorics_graph_le_of_abs_lem_36
  obtain ⟨W, ψ, sz, t, un, polynomial_rings_le_lem_1056⟩ := polynomial_rings_le_lem_1056
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, matrix_linear_eq_zero_lem_944, core_arithmetic_eq_lem_2278⟩ := polynomial_rings_le_lem_1056 id
  obtain ⟨g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184, matrix_linear_eq_lem_266, matrix_linear_eq_lem_11610, finrank_eq_lem_10, prop_fld_1818, matrix_linear_eq_zero_lem_256, abs_exists_lem_148⟩ := a1 D _ s _ T o m ε W ψ l H N₀ t
  obtain ⟨h1, h2⟩ := a2 s _ ε W ψ l H N₀ t le.1.2
  obtain ⟨h3, a3⟩ := a3 D _ s _ T o m ε W ψ l H N₀ t f1 f2
  have A : W.SchemesCurvesNs726 H N₀ := ⟨f1, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184, matrix_linear_eq_lem_266, matrix_linear_eq_lem_11610, finrank_eq_lem_10, prop_fld_1818, matrix_linear_eq_zero_lem_256, h1, h3, f2, linear_recurrence_eq_lem_228, h2, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, matrix_linear_eq_zero_lem_944, core_arithmetic_eq_lem_2278⟩
  clear f1 f2 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836 linear_recurrence_eq_lem_360 linear_recurrence_iff_lem_14 matrix_linear_eq_zero_lem_944 core_arithmetic_eq_lem_2278 g1 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278 artin_galois_eq_lem_1364 artin_galois_eq_lem_4184 matrix_linear_eq_lem_266 matrix_linear_eq_lem_11610 finrank_eq_lem_10 prop_fld_1818 matrix_linear_eq_zero_lem_256 h1 h2 h3 polynomial_rings_le_lem_1056
  have b := matrix_linear_le_of_matrix_lem_2 T D D o 1 _ m ⟨1, complex_analytic_ne_zero_lem_18⟩ is
  have nd : ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → CoreArithmeticNs226 p → (¬ p ∣ 3 * Nat.card (GL (Fin D.n) (ZMod 3)) ∧ ℱ R < p ∧ ℱ R < p) ∧ ℱ R < p ∧ ℱ R < p :=
    fun p hp n v => have q := not_le.1 (mt (fun h => (hp.dvd_factorial.2 h).trans val_iff_lem_160) n)
      ⟨⟨((PureShimuraBounds.M.card_prod_zmod_mem_lem diffOnDiffProdDef R D.n three_pos :) p hp q v.V v.lt).2 3 Nat.prime_three dvd_rfl, q, q⟩, q, q⟩
  have core_arithmetic_le_lem_1308 : ∀ d, 0 < d → ConvexMeasureNs412 (3 * d ^ 2) := fun d h => ⟨by positivity, dvd_mul_right _ _⟩
  refine ⟨s, l, H, -ν, N₀, _, W, sh, ⟨PureShimuraBounds.M.combinatorics_graph_le_of_abs_lem_28 matrixLinearDef_1370.sz.1 (diffOnDiffProdDef.polynomial_rings_eq_lem _), matrixLinearDef_216, k₀, sz⟩, (Nat.factorial_dvd_factorial (by omega)).trans val_iff_lem_160, le.1.1, A, fun p hp n v d hd => ?_, abs_exists_lem_148, fun p hp n v r m₀ δ matrixLinearDef_1624 => ?_⟩ <;>
    obtain ⟨⟨p0, p1, p2⟩, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := nd p hp n v
  · obtain ⟨B, L, q, u⟩ := b.2.2.2.2 _ (core_arithmetic_le_lem_1308 d hd.1).1 (core_arithmetic_le_lem_1308 d hd.1).2
    exact ⟨a3 _ _ B (core_arithmetic_le_lem_1308 d hd.1) (val_eq_of_prime_lem_40 hp v.lt n) L (core_arithmetic_prop_of_prime_lem_8 T m _ p (tac_step_4 p hp p1 _ v.lt) B q (u p hp ⟨(core_arithmetic_le_lem_1308 d hd.1).1, fun r a c =>
      (a.dvd_mul.1 c).elim (fun e => (Nat.prime_dvd_prime_iff_eq a Nat.prime_three).1 e ▸ p0) fun e => hd.2 r a (a.dvd_of_dvd_pow e)⟩)),
      artin_galois_mem_lem_908 A t convex_measure_eq_lem_2560 fun g k => (abs_ne_zero_lem_140 p hp p2 _ v.lt v.lt (al p hp core_arithmetic_ne_zero_lem_70 v).2.1 d (hp.coprime_iff_not_dvd.2 fun e =>
        hd.2 p hp e (dvd_mul_right _ _)).symm (.inl hd) g k g (Subgroup.mem_zpowers g)).1⟩
  have core_arithmetic_iff_lem_736 : ¬ p ∣ 3 := mt (·.mul_right _) p0
  have matrix_linear_eq_lem_12938 := (hp.coprime_iff_not_dvd.2 core_arithmetic_iff_lem_736).symm
  have measurableDef_2 : ∀ (M : ℕ) B, M.Coprime p → ConvexMeasureNs1604.ConvexMeasureCellNs8 (D' := D) o 1 M B → m.ConvexMeasureSitesNs B → m.SchemesCurvesNs856 v.V B := fun M B c L q =>
    matrixLinearDef_1624.matrix_linear_le_lem_224.measurableDef_2 M B c q.le fun g γ h e => (L g).2 ⟨γ, h, by simpa using e⟩
  have et' : ∀ M, ConvexMeasureNs412 M → M.Coprime p → W.SchemesCurvesNs856 v.V.toSubring M := fun M lv c =>
    let ⟨_, L, q, _⟩ := b.2.2.2.2 M lv.1 lv.2; a3 _ M _ lv (val_eq_of_prime_lem_40 hp v.lt n) L (measurableDef_2 M _ c L q)
  have pr : ∀ a ∈ PureShimuraBounds.M.CardStruct150 R', a ∈ v.V → ∃ z : ℤ, (a - z) / p ∈ v.V := fun a h k => (val_lt_of_prime_lem_4 hp v.lt k (matrixLinearDef_1624.one a h k)).imp fun z =>
    un p v hp n _ (sub_mem h (intCast_mem _ z))
  refine ⟨⟨hp, fun h => (hp.dvd_mul.1 h).elim core_arithmetic_iff_lem_736 n, matrixLinearDef_1624.matrix_linear_prop_of_prime_lem_26.1, pr⟩, et', fun d c => ⟨et' _ (core_arithmetic_le_lem_1308 d (Nat.pos_of_ne_zero fun e =>
    hp.ne_one (by simpa [e] using c))) (matrix_linear_eq_lem_12938.mul_left (c.pow_left 2)), artin_galois_mem_lem_908 A t convex_measure_eq_lem_2560 fun g => matrixLinearDef_1624.matrix_linear_le_lem_224.iso d g c⟩, norm_integral_eq_of_measurable_lem A t convex_measure_eq_lem_2560 matrixLinearDef_1624.matrix_linear_le_lem_224.tac_step_4,
    (al p hp core_arithmetic_ne_zero_lem_70 v).2.1, norm_le_of_abs_lem_10 t matrix_linear_le_of_matrix_lem_2 convex_measure_eq_lem_2560 A v, norm_le_of_abs_lem_20 t matrix_linear_le_of_matrix_lem_2 convex_measure_eq_lem_2560 A artin_galois_eq_lem_2278 matrixLinearDef_1624.matrix_linear_le_lem_224.tac_step_4 (up p hp matrix_linear_le_lem_512 _ v.lt) measurableDef_2, fun σ M i lv c => ?_,
    fun σ d α β y y' u u' _ => off D _ p v σ d α β y y' _ _ u u' matrixLinearDef_1624.matrix_linear_prop_of_prime_lem_26.1, fun b _ => tensor_liouville_le_lem_2 matrixLinearDef_1624.matrix_linear_prop_of_prime_lem_26.2 b⟩
  have := A.fin.1
  have fx := artin_galois_mem_lem_438 hp.ne_zero matrixLinearDef_1624.matrix_linear_prop_of_prime_lem_26.1 pr i
  obtain ⟨matrix_linear_mem_lem_616, ⟨u, mk⟩, -⟩ := linear_recurrence_eq_zero_of_submodule_matrix_lem_4 σ fun a h => fx a (le.2.1 h)
  obtain ⟨_, _, _, _, ⟨⟨pt, -⟩, -⟩, -⟩ := matrixLinearDef_1624.matrix_linear_le_lem_224.matrix_linear_le_of_matrix_lem_2
  have cg : ∀ M : ℕ, M.Coprime p → MatrixLinearNs774 M (u M) 1 := fun M c => ((matrixLinearDef_1624.prod_mem_of_submodule_lem_12.tower M 0 c).2.1 AlgebraicNumbers σ _ u (fun i i' => by
    simpa only [witt_subspace_prop_lem_668] using mem_algebraicClosure_iff.2 (((b.2.1 x).2.1 rat).2 i i'))
      (fun a h k => i a h (isIntegral_trans a k.isIntegral).isAlgebraic) (polynomial_rings_eq_of_inj_lem_26 t matrix_linear_le_of_matrix_lem_2 pt) mk).1
  obtain ⟨B, L, q, -⟩ := b.2.2.2.2 M lv.1 lv.2
  obtain ⟨Φ, matrix_linear_prop_lem_62, abelianHeightsDef_16, co, mv⟩ := matrixLinearDef_580 σ _ _ u M B (fun a h => fx a (le.2.2 h)) mk lv.1 L q (cg _ (matrix_linear_eq_lem_12938.mul_left c))
  exact ⟨_, _, u, mk, cg M c, fun Ψ act _ _ => polynomial_rings_eq_lem_5384 A t convex_measure_eq_lem_2560 matrixDef_726 matrixLinearDef_1624.matrix_linear_le_lem_224.tac_step_4 lv L q matrix_linear_mem_lem_616 mk (cg _ (matrix_linear_eq_lem_12938.mul_left c)) matrix_linear_prop_lem_62 mv (fun f h =>
    (star T m _ p matrixLinearDef_1624.matrix_linear_le_lem_224.tac_step_4 B σ Φ x q (measurableDef_2 M B c L q) matrix_linear_prop_lem_62 (fun a k h => i a h k) abelianHeightsDef_16 co pt rat (mv x x u (by rwa [witt_subspace_prop_lem_668])
      (cg _ (matrix_linear_eq_lem_12938.mul_left c)) fun k => (fx _ (le.2.2 (core_arithmetic_le_lem_306 k))).symm) f h).imp_right And.left) pt act⟩
end PureShimura.PolynomialRingsNs526.PolynomialRingsNs1896

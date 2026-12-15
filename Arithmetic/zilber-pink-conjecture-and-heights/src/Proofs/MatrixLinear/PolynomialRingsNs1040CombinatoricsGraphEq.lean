import Proofs.PolynomialRings.PolynomialRingsNs1040CoeffTotDeg
import Proofs.PolynomialRings.MPolynomialRingsEqPart3
import Proofs.CoreArithmetic.PolynomialRingsNs1040ConvexMeasure34
import Proofs.CombinatoricsGraph.PureShimuraBoundsPolynomialRingsEq
import Proofs.PolynomialRings.BExists46
import Proofs.MatrixLinear.FinitelyGeneratedOfDegreMatrixLinearNs1992
import Proofs.CombinatoricsGraph.KMatrixLinearEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.PolynomialRingsNs1040
open MvPolynomial PureShimuraBounds.K PolynomialRingsNs274 PureShimura PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimuraBounds.ArtinGaloisNs2270
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {R : ℕ} {ι : Type} {b : ι → T.R}
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem combinatorics_graph_eq_lem_3330 {κ : Type} [Fintype κ] (B : ContainsSpecialLinear R) (n : Fintype.card κ ≤ R) {G : (κ → ℂ) → Prop} (g : IsArtinGaloisEqPred1512 R G) {P : ι → MvPolynomial κ ℂ}
    (p : ∀ I, PolynomialRingsNs8 R (P I)) (s : Finset κ) : IsArtinGaloisEqPred256 IsMvpolyPolyValNePred (A 1 R) fun O (_ : Unit) => ¬ ∃ u, G u ∧ (∀ i, u i ∈ O.1 ∧ (i ∈ s → O.1.valuation (u i) = 1)) ∧
      ∀ I, ¬ O.1.valuation (eval u (P I)) = 1 := by
  classical
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) (Fintype.card κ) 0 := ⟨n⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 B) g).IsNormLePred22.comp
  have := fun I => CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := witt_subspace_le_lem_560 B) (p I)
  exact polynomial_rings_prop_of_abs_lem_6 B
theorem val_exists_lem_200 [Fintype ι] (h : MatrixLinearNs14 m R) (s : ∀ I, IsMultiplicativeSpectrumPoint m R (b I)) (n : ∀ x, ∃ I, T.ev x (b I) ≠ 0) :
    Ab (A 1 R) fun _ V => (∀ I, b I ∈ m.A V ⊤) ∧ ∀ x, m.ArtinGaloisNs1088 V x → ∃ I, V.valuation (T.ev x (b I)) = 1 := by
  choose P p e using s
  have ev : ∀ x I, T.ev x (b I) = eval (polynomial_rings_eq_lem_4492 m x) (map (algebraMap AlgebraicNumbers ℂ) (P I)) := fun x I => by rw [e, comp_aeval_apply, eval_map]; rfl
  obtain ⟨N, p0, o⟩ := MatrixLinearNs14.B.val_exists_lem_46 (m := m) b (fun I => (m.full _).2 ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨_, (e I).symm⟩)) n
  refine fun q hq l V v => ⟨fun I => ?_, fun x k => by_contra fun z => ?_⟩
  · rw [e, (P I).as_sum, map_sum]
    exact sum_mem fun μ _ => by
      rw [aeval_monomial]
      exact mul_mem (matrix_linear_mem_lem_932 _ (matrix_linear_mem_lem_436 (K.P.coeff_ne_zero_lem_18 (algebraMap AlgebraicNumbers ℂ) ((p I).2 μ)) q hq ((IsIdealAbsExistsPred le_rfl).trans_lt l) V v :))
        (prod_mem fun i _ => pow_mem (m.core_arithmetic_mem_lem_880 _ _) _)
  obtain ⟨c, c1, c2⟩ := (supp_val_iff_lem.1 k).2
  refine CoreArithmeticNs186.matrix_linear_ne_zero_lem_16 _ (fun O _ => ¬ ∃ u, u ∈ Set.range (polynomial_rings_eq_lem_4492 m) ∧ (∀ i, u i ∈ O ∧ (i ∈ c.support → O.valuation (u i) = 1)) ∧
    ∀ I, ¬ O.valuation (eval u (map (algebraMap AlgebraicNumbers ℂ) (P I))) = 1) (matrix_linear_mem_of_mvpoly_poly_lem_134 h.1) (combinatorics_graph_eq_lem_3330 h.1 h.2.1 h.2.2.2.2.2 (fun I => ⟨le_trans (Finset.sup_mono
      (support_map_subset (algebraMap AlgebraicNumbers ℂ) (P I))) (p I).1, fun μ => by rw [coeff_map]; exact K.P.coeff_ne_zero_lem_18 _ ((p I).2 μ)⟩) _) (fun n => ?_) q hq l V v
    ⟨_, ⟨x, rfl⟩, fun i => ⟨k.1 i, c2 i⟩, fun I t => z ⟨I, ev x I ▸ t⟩⟩
  obtain ⟨q, hq, l, O, v, -⟩ := Z.PolynomialRingsNs1040.norm_lt_of_prime_lem 1 (N + n) one_pos
  refine ⟨q, hq, by omega, O, v, ?_⟩
  rintro ⟨_, ⟨x, rfl⟩, u, z⟩
  obtain ⟨I, t⟩ := (o q hq (Nat.not_dvd_of_pos_of_lt p0 (by omega)) O v).2 x (supp_val_iff_lem.2 ⟨fun i => (u i).1, c, c1, fun i => (u i).2⟩)
  exact z I (ev x I ▸ t)
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem matrix_linear_prop_of_card_prod_lem (B : ContainsSpecialLinear R) {Y : Type} {U : Set Y} {r r' a a' : ℕ} {θ : Y → Fin r → ℂ} {θ' : Y → Fin r' → ℂ} {f : ι → Fin a → Fin r}
    {f' : m.κ → Fin a' → Fin r'} {π : T.X → Y} (p : ∀ x, π x ∈ U) (mvpoly_poly_ideal_mem_lem_34 : ∀ y ∈ U, ∃ x, ∀ u : ℂˣ, π (u • x) = y) (fx : ∀ I, b I ∈ T.polynomial_rings_exists_lem m.Γ)
    (v : ∀ x, ∃ s ≠ 0, ∀ I, T.ev x (b I) = s * ∏ k, θ (π x) (f I k)) (v' : ∀ x, ∃ s ≠ 0, ∀ i, polynomial_rings_eq_lem_4492 m x i = s * ∏ k, θ' (π x) (f' i k))
    (g : IsArtinGaloisEqPred1512 R (IsPolynomialRingsExistsPred280 U θ' θ)) (l : r ≤ R ∧ r' ≤ R ∧ a ≤ R ∧ a' ≤ R ∧ Fintype.card m.κ ≤ R) (ξ I J) :
    ArtinGaloisNs2632 ℂ (A 2 (A 1 R)) (polynomial_rings_eq_lem_4492 m ξ) (T.ev ξ (b I) / T.ev ξ (b J)) := by
  have k : ∀ x (s : ℂ), s ≠ 0 → T.ev x (b I) / T.ev x (b J) = (∏ k, (s • θ (π x)) (f I k)) / ∏ k, (s • θ (π x)) (f J k) := fun x s n => by
    obtain ⟨c, c0, q⟩ := v x
    simp [q, Finset.prod_mul_distrib, mul_div_mul_left, c0, n]
  refine ((CoreArithmeticNs186.polynomial_rings_eq_lem_1386 (m.κ → ℂ) ℂ _ (matrix_linear_mem_of_mvpoly_poly_lem_134 B) (IsIdealAbsExistsPred (by simpa [diff_deriv_eq_lem, MatrixLinearNs44.ι] using l.2.2.2.2)) (P.IsCoreArithmeticEqPred2 (matrix_linear_mem_of_mvpoly_poly_lem_134 B) (k := 1)) (fun _ u => ∃ p q s, IsPolynomialRingsExistsPred280 U θ' θ (p, q) ∧
    ¬ s = 0 ∧ (∀ i, u.1 i = s * ∏ k, p (f' i k)) ∧ (∏ k, q (f J k) = 0 → u.2 = 0) ∧ (¬ ∏ k, q (f J k) = 0 → u.2 * ∏ k, q (f J k) = ∏ k, q (f I k)))
      ?_ () _ _ ?_).2 ((Set.countable_singleton (T.ev ξ (b I) / T.ev ξ (b J))).mono ?_)).1
  · generalize IsPolynomialRingsExistsPred280 U θ' θ = G at g
    have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) r 0 := ⟨l.1⟩
    have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) r' 0 := ⟨l.2.1⟩
    have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) a 0 := ⟨l.2.2.1⟩
    have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) a' 0 := ⟨l.2.2.2.1⟩
    have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) (Fintype.card m.κ) 0 := ⟨l.2.2.2.2⟩
    have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 B) g).comp
    exact polynomial_rings_prop_of_abs_lem_6 B
  · obtain ⟨s, n, w⟩ := v' ξ
    exact ⟨_, _, s, ⟨_, p ξ, 1, 1, one_ne_zero, one_ne_zero, rfl⟩, n, fun i => (w i).trans (by rw [one_smul]),
      fun z => (k ξ 1 one_ne_zero).trans (div_eq_zero_iff.2 (.inr z)), fun z => (eq_div_iff z).1 (k ξ 1 one_ne_zero)⟩
  rintro d ⟨_, _, s, ⟨y, o, t', t, n', n, ⟨⟩⟩, s0, q, z, z'⟩
  obtain ⟨x, w⟩ := mvpoly_poly_ideal_mem_lem_34 y o
  obtain ⟨c, c0, w'⟩ := v' x
  obtain ⟨u, e⟩ : ∃ u : ℂˣ, polynomial_rings_eq_lem_4492 m ξ = polynomial_rings_eq_lem_4492 m (u • x) := ⟨Units.mk0 _ (div_ne_zero (mul_ne_zero s0 (pow_ne_zero a' n')) c0),
    _root_.funext fun i => (q i).trans (Eq.trans (by
      rw [show T.ev x _ = _ from w' i, ← one_smul ℂˣ x, w, ← mul_assoc, Units.val_mk0, div_mul_cancel₀ _ c0]
      simp [Finset.prod_mul_distrib, mul_assoc]) (schemes_curves_eq_lem_1672 _ x i).symm)⟩
  replace e : ∀ I, T.ev ξ (b I) = T.ev (u • x) (b I) := fun I => by
    obtain ⟨P, i⟩ := (aeval m.z).mem_range.1 ((Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 (fx I)))
    rw [← i, comp_aeval_apply, comp_aeval_apply]; exact congrArg (aeval · P) e
  rw [Set.mem_singleton_iff, e, e, k _ t n, w]
  exact (em _).elim (fun y => (z y).trans (div_eq_zero_iff.2 (.inr y)).symm) fun y => (eq_div_iff y).2 (z' y)
theorem card_abs_le_lem_130 {n : ℕ} (B : ContainsSpecialLinear R) : MatrixLinearNs1734 R (1 : CoreArithmeticNs1920 n ℚ) := fun i j => by
  rw [Matrix.one_apply]; split_ifs
  exacts [Int.cast_one (R := ℚ) ▸ polynomial_rings_le_of_abs_lem_8 (by exact_mod_cast P.IsCoreArithmeticEqPred2 B (k := 1)) (P.IsCoreArithmeticEqPred2 B), polynomial_rings_le_lem_102 (P.IsCoreArithmeticEqPred2 B)]
end PureShimuraBounds.M.PolynomialRingsNs1040
namespace PureShimura.MatrixLinearNs14.B
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 MvPolynomial PureShimura.ConvexMeasureNs1604 PureShimuraBounds PureShimuraBounds.ArtinGaloisNs2270
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 matrixMatrixDef_106 coeff_deg_sum_mem_lem CoreArithmeticNs226 CoreArithmeticNs812 IsArtinGaloisExistsPred334 AbelianHeightsNs314 IsMultiplicativeSpectrumPoint convex_measure_le_lem_54)
theorem matrix_linear_prop_lem_1042 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (fl : PureShimura.F.CanonicalHeights) (mvpolyPolyDef_720 : IsComplexAnalyticExistsPred80) (artin_galois_eq_lem_2278 : IsValSumExistsPred) (mvpoly_poly_eq_lem_1986 : IsPolynomialRingsIffPred54) (fr : ConvexMeasureStruct12) (ta : IsIdealExistsPred12) {S : WittSubspaceNs1120} (nm : ExplicitInequalities F S) (matrixDetMatrixDef_20 : M.IsMatrixExistsPred248 F S)
    (hk : M.IsMatrixLinearEqPred678 F S) (sp : M.IsMatrixLinearEqPred664 F) (sr : M.IsMatrixLinearEventuallyPred32 F) (core_arithmetic_eq_lem_22208 : M.IsPolynomialRingsExistsPred142 F) (complexAnalyticDef_140 : M.IsCardExistsPred6 F) : M.IsMvpolyPolyValIffPred2 (IsCombinatoricsGraphLePred60 F) S := by
  rintro D _ M T o m R ⟨I, rfl⟩
  obtain ⟨B, -, ⟨p0, t0, convexMeasureDef_642⟩, ms, d, h⟩ := I.sz
  have is := I.is
  have core_arithmetic_le_lem_1308 : PureShimuraBounds.ConvexMeasureSitesNs 3 R := ⟨three_pos, dvd_rfl, K.P.IsCoreArithmeticEqPred2 B.1⟩
  have e : ∀ x, o.pr x = IsConvexMeasureExistsPred2 (D' := D) o 1 x := fun x => (matrix_linear_ne_zero_lem_240 _).symm
  obtain ⟨T', o', q⟩ := matrixDetMatrixDef_20 D R 2 (fun _ => D) (fun _ => 1) ![3, M] two_pos (K.P.IsCoreArithmeticEqPred2 B.1) B
    (Fin.forall_fin_two.2 ⟨⟨⟨d, h⟩, B, core_arithmetic_le_lem_1308⟩, ⟨d, h⟩, B, p0, t0, convexMeasureDef_642⟩)
  obtain ⟨m₃, I₃⟩ : ∃ m, PureShimuraBounds.M.ArtinGaloisNs846 (F R) o' 1 (S.C D) 3 m := q 0
  obtain ⟨m', I'⟩ : ∃ m, PureShimuraBounds.M.ArtinGaloisNs846 (F R) o' 1 (S.C D) M m := q 1
  have matrixLinearDef_1292 := nm.matrixLinearDef_1292 D D 1 0 M 3 R B B ⟨p0, t0, convexMeasureDef_642⟩ core_arithmetic_le_lem_1308 (PureShimuraBounds.M.PolynomialRingsNs1040.card_abs_le_lem_130 B.1) (fun _ => PolynomialRingsNs274.polynomial_rings_le_lem_102 (K.P.IsCoreArithmeticEqPred2 B.1)) ⟨fun x => by simp,
    ⟨by simp [ad], eq_bot_iff.2 (Submodule.span_le.2 (by
      rintro _ ⟨x, -, x', b, rfl⟩
      obtain rfl : x' = 0 := (show D.submoduleDef_14 0 ≤ ⊥ from sInf_le ⟨fun _ _ _ t => t ▸ mulVec_zero _, zero_mem _⟩) b
      exact mulVec_zero _))⟩, fun y k => by rwa [add_zero, show submoduleMatrixMatrixDef_2 1 *ᵥ y = y from matrix_linear_ne_zero_lem_240 y]⟩
  have subsetLogPrice := (hk _ _ _ _ _ _ _ _ I₃).1 _ _ _ m' 1 1 I' (PureShimuraBounds.M.PolynomialRingsNs1040.card_abs_le_lem_130 I'.sz.1.1) (by rw [map_one])
  have cm := (hk _ _ _ _ _ _ _ _ I).2
  obtain ⟨⟨matrix_linear_le_lem_238, ⟨w, abelianHeightsDef_260, -, polynomial_rings_lt_lem_158, complexAnalyticDef_38, -, complexAnalyticDef_128⟩, -⟩, i₃, i', s₃, s'⟩ := And.intro (nm.nm D 3 R B core_arithmetic_le_lem_1308) (And.intro I₃.is (And.intro I'.is
    (And.intro I₃.sz.2.2.2.1 I'.sz.2.2.2.1)))
  clear I I₃ I' q
  generalize S.C D = C at *
  obtain ⟨A', l', matrixLinearDef_832, al⟩ := (mvpoly_poly_eq_lem_1986 T' D D o' 1 C m₃ ⟨d, h⟩ i₃).2.2.2.2 M p0 t0
  obtain ⟨_, _, c₃⟩ := polynomial_rings_exists_lem_74 mvpolyPolyDef_720 h i₃
  obtain ⟨A₃, l₃⟩ := matrix_abs_exists_lem_16 (D' := D) o 1 3
  have := mvpolyPolyDef_720 T D D o 1 C M m 3 w ⟨d, h⟩ p0 t0 is three_pos dvd_rfl ⟨polynomial_rings_lt_lem_158, fun j f => ⟨complexAnalyticDef_128 j f, fun ⟨P, a, b⟩ =>
    CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.witt_subspace_eq_lem_792 fl (MatrixLinearNs826.K.polynomial_rings_eq_of_mvpoly_poly_lem_42 complexAnalyticDef_38 a) b⟩⟩ A₃ l₃
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 polynomial_rings_lt_lem_158
  obtain ⟨a, matrix_linear_eq_lem_13958⟩ := Nat.exists_eq_add_one.2 T.kpos
  have a1 := (matrix_linear_eq_lem_13958.ge.trans ms.1.2.2.2.2.1).trans (g.polynomial_rings_eq_lem R)
  rw [matrix_linear_eq_lem_13958] at this
  obtain ⟨b₀, s, q, -⟩ := this
  have ne := fun x => Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (artin_galois_mem_lem_414 (o := o) h x))
  have v₀ : ∀ x, MatrixLinearNs2262 (fun I => T.ev x (b₀ I)) (C.θ 3 (IsConvexMeasureExistsPred2 o 1 x)) := fun x => ⟨s x, ((q fun _ => (ne x).choose).2.2 x).1, fun I => ((q I).2.2 x).2⟩
  have fx := fun I γ k => (q I).2.1 γ ((l₃ γ).2 (((is.core_arithmetic_eq_of_matrix_lem_476 γ).1 k).imp fun _ => And.imp_left fun s => MatrixLinearNs806.core_arithmetic_le_lem_6248 t0 s))
  obtain ⟨ξ, convexMeasureDef_464⟩ := (core_arithmetic_eq_lem_22208 T m R ms.1).2.1
  obtain ⟨r1, a', a2, f', v'⟩ := PureShimuraBounds.M.PolynomialRingsNs1040.combinatoricsGraphDef_34 is (ms.1.2.1.trans (g.polynomial_rings_eq_lem R))
  have B' : ContainsSpecialLinear (F R) := B.1.trans (g.polynomial_rings_eq_lem R)
  obtain ⟨c, c0, matrix_linear_le_lem_2338⟩ := complexAnalyticDef_140 T m _ (ms.1.up (IsIdealAbsExistsPred (IsIdealAbsExistsPred (g.polynomial_rings_eq_lem R)))) _ b₀ ξ _ (IsIdealAbsExistsPred (IsIdealAbsExistsPred abelianHeightsDef_260)) (IsIdealAbsExistsPred (by simpa using tensorPower (j := 0) B' matrix_linear_le_lem_238 a1)) convexMeasureDef_464 (fun I => ⟨fx I, (q I).1,
    PureShimuraBounds.M.PolynomialRingsNs1040.matrix_linear_prop_of_card_prod_lem B' (f := id) (π := o.pr) matrix_linear_mem_lem_2062 (fun y k => ⟨o.sec y, fun u => ((o.im.2 _ _).2 ⟨u, rfl⟩).symm.trans (o.sc y k).1⟩) fx
      (fun x => by simp only [add_zero]; exact v₀ x) v' matrixLinearDef_1292 ⟨matrix_linear_le_lem_238, r1, a1, a2, ms.1.2.1.trans (g.polynomial_rings_eq_lem R)⟩ ξ I⟩)
    fun x => let ⟨l, n⟩ := ne x; ⟨_, ((v₀ x).matrix_linear_ne_zero_of_matrix_lem_2 l).2 n⟩
  obtain ⟨b, dg, vr, matrix_linear_le_lem_2338⟩ : ∃ b : (Fin (a + 1) → Fin (C.r 3)) → T.R, (∀ I, T.PolynomialRingsNs64 (w + 1) (b I) ∧ True) ∧ (∀ x, MatrixLinearNs2262 (fun I => T.ev x (b I)) (C.θ 3 (IsConvexMeasureExistsPred2 o 1 x))) ∧
      ∀ I, PureShimuraBounds.M.IsMultiplicativeSpectrumPoint m (F (F (F R))) (b I) := ⟨fun I => c • b₀ I, fun I => ⟨by simpa [Algebra.smul_def] using zmod_eq_lem_358 (matrix_linear_mem_lem_526 c) (q I).1, trivial⟩,
    fun x => let ⟨s, n, e⟩ := v₀ x; ⟨c * s, mul_ne_zero (fun z => c0 (Subtype.ext z)) n, fun I => (map_smul _ _ _).trans
      ((congrArg (c.1 * ·) (e I)).trans (mul_assoc _ _ _).symm)⟩, fun I => (matrix_linear_le_lem_2338 I).up (g.mono ((core_arithmetic_le_lem_2860.trans_le (core_arithmetic_le_lem_5182 (by omega))).trans (g.le _)))⟩
  simp only [MatrixLinearNs832.IsMatrixLinearExistsPred618, e, Set.mem_setOf_eq]
  refine ⟨fun y k s => (cm y k s).imp fun _ => And.imp_right (·.up (g.IsMatrixLinearLePred76 1)), fun p hp z V lt _ => ?_⟩
  have tac_step_4 := sp T m R ms p hp ((g.IsMatrixLinearLePred76 1).trans_lt z) V lt
  have matrix_linear_prop_of_submodule_val_lem := sp T' m₃ _ s₃ p hp ((g.IsMatrixLinearLePred76 2).trans_lt z) V lt
  have un := PureShimuraBounds.M.PolynomialRingsNs1040.val_exists_lem_200 (ms.1.up ((g.polynomial_rings_eq_lem _).trans ((g.polynomial_rings_eq_lem _).trans (g.polynomial_rings_eq_lem _)))) matrix_linear_le_lem_2338 (fun x => let ⟨l, n⟩ := ne x; ⟨_, ((vr x).matrix_linear_ne_zero_of_matrix_lem_2 l).2 n⟩) p hp
    ((((core_arithmetic_le_lem_5182 (by omega)).trans (g.le _)).trans (g.IsMatrixLinearLePred76 4)).trans_lt z) V lt
  have iso := ((sr T' m₃ _ (s₃.1.up (g.polynomial_rings_eq_lem _))).1 m' 1 (s'.1.up (g.polynomial_rings_eq_lem _)) subsetLogPrice).2.2.2 p hp ((g.IsMatrixLinearLePred76 3).trans_lt z) V lt
  have nd := al p hp (PureShimuraBounds.M.card_prod_zmod_mem_lem g R D.n p0 B.2.1.1 convexMeasureDef_642 B.1 p hp ((g.IsMatrixLinearLePred76 1).trans_lt z) V lt)
  replace c₃ := c₃ p ⟨V, lt⟩ matrix_linear_prop_of_submodule_val_lem
  have c : CoreArithmeticNs782 o 1 C m ⟨V, lt⟩ w b := ⟨⟨d, h⟩, combinatorics_graph_ne_zero_lem_314 h p0 t0 is mvpolyPolyDef_720, tac_step_4, fun I => ⟨(dg I).1, un.1 I⟩, vr, un.2, fun x => by
    obtain ⟨x', r⟩ := matrix_linear_exists_lem_1266 h o' (artin_galois_mem_lem_414 (o := o) h x)
    rw [val_iff_lem_386 h p0 t0 is, ← r, ← val_iff_lem_386 h p0 t0 i', ← c₃.polynomial_rings_eq_lem_4404]
    exact exists_congr fun t => by simpa only [one_smul] using iso.2 (t • x')⟩
  refine ⟨tac_step_4, fun x => (c.polynomial_rings_eq_lem_4404 x).symm, fun k P hP x r ⟨i, s⟩ => ?_, ?_, fun N j A co l measurableDef_2 => ?_⟩
  · obtain ⟨j, f, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792⟩ := c.val_lt_lem_294 artin_galois_eq_lem_2278 three_pos dvd_rfl (polynomial_rings_eq_of_mvpoly_poly_lem_432 hP i) (S := D.core_arithmetic_eq_of_matrix_lem_476 M) is.core_arithmetic_eq_of_matrix_lem_476 (fun _ s => MatrixLinearNs806.core_arithmetic_le_lem_6248 t0 s)
      ⟨tac_step_4, m.op.1, le_rfl, c.artin_galois_eq_lem_10162 ta⟩ r s
    exact ⟨j, f, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, fun x' r t u => ⟨i, core_arithmetic_le_lem_3792 x' r t u⟩⟩
  · rintro rfl
    obtain ⟨_, _, z⟩ := polynomial_rings_exists_lem_74 mvpolyPolyDef_720 h is
    exact ⟨zmodZmodDef (z p _ tac_step_4) artin_galois_eq_lem_2278 ta is.core_arithmetic_eq_of_matrix_lem_476, fun _ _ => core_arithmetic_eq_lem_20708 (z p _ tac_step_4)⟩
  have n0 : 0 < N := Nat.pos_of_ne_zero fun z => hp.ne_one (by simpa [z] using co)
  have p1 := Nat.mul_pos p0 n0
  replace l : IsPolynomialRingsIffPred26 o 1 (convex_measure_le_lem_54 ⟨V, lt⟩ D (M * N) j) A := fun g => by simpa only [Matrix.one_mul, Matrix.mul_one] using l g
  have le := polynomial_rings_le_lem_1242 is.core_arithmetic_eq_of_matrix_lem_476 (Dvd.intro _ rfl) l
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670⟩ := c.polynomial_rings_eq_lem_48 artin_galois_eq_lem_2278 fr ta p0 t0 is.core_arithmetic_eq_of_matrix_lem_476 p1 (Dvd.intro _ rfl) l measurableDef_2
  obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, -⟩ := c₃.polynomial_rings_eq_lem_48 artin_galois_eq_lem_2278 fr ta three_pos dvd_rfl i₃.core_arithmetic_eq_of_matrix_lem_476 p0 t0 (polynomial_rings_lt_lem_64 l') (ta _ _ _ _ matrix_linear_prop_of_submodule_val_lem _ matrixLinearDef_832 nd)
  refine ⟨fun y y' s => ⟨?_, fun γ k s => core_arithmetic_le_lem_2850 y γ (core_arithmetic_eq_lem_9840 y γ k (core_arithmetic_le_lem_3670 _ _ s)).1 s⟩, c.polynomial_rings_eq_lem_3776 p1 (t0.mul_right _) artin_galois_eq_lem_2278 l le measurableDef_2, fun i F IsMvpolyPolyCardExistsPred10 x =>
    c.val_lt_lem_294 artin_galois_eq_lem_2278 (Nat.mul_pos three_pos n0) (Dvd.intro _ rfl) IsMvpolyPolyCardExistsPred10 l (fun _ s => MatrixLinearNs806.core_arithmetic_le_lem_6248 (mul_dvd_mul_right t0 N) s.1)
      ⟨tac_step_4, (c.core_arithmetic_prop_lem_12 p1 l).2.1, le, measurableDef_2⟩⟩
  obtain ⟨γ, k, s⟩ := mvpolyPolyDef_950 _ _ s
  obtain ⟨γ', k', s⟩ := core_arithmetic_le_lem_4728 _ _ s
  exact ⟨γ' * γ, mul_mem (MatrixLinearNs806.core_arithmetic_le_lem_6248 t0 k') k, (WittSubspaceNs26.core_arithmetic_eq_lem_24950 γ' γ y).symm ▸ s⟩

end PureShimura.MatrixLinearNs14.B

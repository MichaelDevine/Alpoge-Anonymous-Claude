import Proofs.MatrixLinear.JMvpolyPolyEq
import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearIff
import Proofs.MatrixLinear.MatrixLinearNs160CardAbsLe

set_option autoImplicit false
noncomputable section
namespace MixedShimura.J
open PureShimura PureShimura.L MixedShimura.L CoreArithmeticNs3622 Matrix Polynomial
open PureShimura.MatrixLinearNs806.MatrixLinearNs1610 (tendstoDef_18 coreArithmeticDef_2656 mvpoly_poly_eq_lem_28 core_arithmetic_iff_lem_100 core_arithmetic_iff_lem_34 core_arithmetic_iff_lem_196 core_arithmetic_iff_lem_662 core_arithmetic_eq_lem_11070 core_arithmetic_iff_lem_994 core_arithmetic_iff_lem_788)
open PureShimura.MatrixLinearNs806.MatrixLinearNs1450 (polynomialRingsDef_2 mono propIndicator)
open OptimalSubvarieties (zmodDef_96 subsetEqualIndicator MatrixLinearNs1276)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {E E₂ : PolynomialRingsNs280} {e : Fin E.n ⊕ Fin E.n ≃ Fin E₂.n} (q : MatrixLinearNs806.MatrixLinearStruct24 e)
include q
theorem matrix_linear_iff_lem_168 {U : MatrixLinearNs1520 E.n} (s : E.Sub U) {X : ℕ} (h : MatrixLinearNs806.MatrixLinearNs1724 U X) (h' : MatrixLinearNs806.MatrixLinearNs1724 (MatrixLinearNs806.matrixLinearDef_916 E U U) X) : ∃ G, E₂.Sub G ∧ MatrixLinearNs806.MatrixLinearNs1724 G X ∧
    ∀ a b, tendstoDef_18 e a b ∈ matrixLinearDef_666 G ↔ (∀ x ∈ U, ad E.L ℝ b *ᵥ matrix_linear_prop_of_prime_lem_26 x ∈ matrixLinearDef_666 U) ∧ a - b ∈ matrixLinearDef_666 U := by
  let G := matrixLinearDef_962 (e ∘ .inr) (norm_integral_eq_of_measurable_lem E U U) ⊓ U.comap (LinearMap.funLeft ℚ ℚ (e ∘ .inl) - LinearMap.funLeft ℚ ℚ (e ∘ .inr))
  have m : ∀ a b, tendstoDef_18 e a b ∈ G ↔ b ∈ norm_integral_eq_of_measurable_lem E U U ∧ a - b ∈ U := fun a b => by
    show MatrixLinearNs806.card_abs_prod_le_lem e a b ∘ (e ∘ .inr) ∈ norm_integral_eq_of_measurable_lem E U U ∧ MatrixLinearNs806.card_abs_prod_le_lem e a b ∘ (e ∘ .inl) - MatrixLinearNs806.card_abs_prod_le_lem e a b ∘ (e ∘ .inr) ∈ U ↔ _
    rw [tensorLiouvilleDef_136, tensorLiouvilleDef_94]
  have t : MatrixLinearNs806.matrixLinearDef_916 E U U = norm_integral_eq_of_measurable_lem E U U := Submodule.ext fun a => by
    simp only [MatrixLinearNs806.matrixLinearDef_916, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
    exact forall₂_congr fun x _ => by rw [matrix_eq_lem_1910, neg_mem_iff]
  rw [t] at h'
  refine ⟨G, fun a u b v => ?_, fun z u => ?_, fun a b => ?_⟩
  · obtain ⟨⟨a, a', rfl⟩, b, b', rfl⟩ := And.intro (core_arithmetic_iff_lem_196 e a) (core_arithmetic_iff_lem_196 e b)
    rw [m] at u v
    rw [MatrixLinearNs806.MatrixLinearNs1610.core_arithmetic_eq_lem_24304 q, m]
    refine ⟨matrix_linear_iff_lem_824 le_rfl _ u.1 _ v.1, ?_⟩
    convert add_mem (s _ u.2 _ v.2) (sub_mem (u.1 _ v.2) (v.1 _ u.2)) using 1
    rw [matrix_eq_lem_1910 b']
    simp only [matrix_linear_eq_lem_7996, sub_mulVec, mulVec_sub]; abel
  · obtain ⟨a, b, rfl⟩ := core_arithmetic_iff_lem_196 e z
    rw [m] at u
    rw [show tendstoDef_18 e a b = tendstoDef_18 e (a - b) 0 + tendstoDef_18 e b b by rw [core_arithmetic_eq_lem_11070, sub_add_cancel, zero_add]]
    let W := Submodule.span ℚ {x ∈ G | ∃ a, x = submoduleDef_248 a ∧ ∀ i, |a i| ≤ X}
    exact W.add_mem (propIndicator (W := W.comap (coreArithmeticDef_2656 ℚ e ∘ₗ LinearMap.inl ℚ _ _)) h (fun c k o => Submodule.subset_span
        ⟨(m _ _).2 ⟨zero_mem _, by simpa using k⟩, tendstoDef_18 e c 0, by rw [core_arithmetic_iff_lem_994]; rfl, N.core_arithmetic_prop_lem_2150 (P := (|·| ≤ (X : ℤ))) o (by simp)⟩) u.2)
      (propIndicator (W := W.comap (coreArithmeticDef_2656 ℚ e ∘ₗ LinearMap.id.prod LinearMap.id)) h' (fun c k o => Submodule.subset_span
        ⟨(m _ _).2 ⟨k, by simp⟩, tendstoDef_18 e c c, by rw [core_arithmetic_iff_lem_994]; rfl, N.core_arithmetic_prop_lem_2150 (P := (|·| ≤ (X : ℤ))) o o⟩) u.1)
  · rw [← matrix_linear_iff_lem_514]
    simp only [matrix_linear_iff_lem_1258, ← forall_and]
    refine forall_congr' fun φ => ?_
    rw [show φ ∘ tendstoDef_18 e a b = tendstoDef_18 e (φ ∘ a) (φ ∘ b) from matrix_linear_eq_lem_12088 φ, m, show φ ∘ (a - b) = φ ∘ a - φ ∘ b from funext fun i => φ.map_sub _ _]
theorem matrix_linear_exists_lem_1348 (x : CoreArithmeticStruct38) (matrix_linear_le_lem_2338 : MatrixLinearNs806.IsMatrixLinearExistsPred296) : ∃ c : ℕ, ∀ (N : ℕ) y y', CoreArithmeticNs1070 E N y y' → ∃ G, E₂.ConvexMeasureNs1540 G (tendstoDef_18 e y' y) ∧ (∃ N' ≤ (N + 2) ^ c, E₂.SchemesCurvesNs30 G N') ∧
    ∀ w, E₂.ConvexMeasureNs1540 G (tendstoDef_18 e y' w) → w ∈ E.submoduleAbsDef (E.submoduleDef_14 y) y := by
  obtain ⟨c, PP, hc, R⟩ := x.red E
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (matrix_linear_le_lem_2338 E) (matrix_linear_le_lem_2338 E₂)
  choose C1 h1 using fun P : matrixLinearDef_768 E.n => MatrixLinearNs806.MatrixLinearNs160.abs_exists_lem_68 x.abs_exists_lem_68 P hc
  obtain ⟨k, hk⟩ := polynomialRingsDef_2 (((C (PP.sup C1) * .X ^ 2 + 2) ^ a + C (PP.sup C1) * .X ^ 2 + 2) ^ b)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, ?_⟩
  rintro N y _ ⟨U, n, ⟨o, -⟩, hm, d, nN, η, hη, v, m, rfl⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := R y o.1
  have g := (((x.lv E 3).1 γ).1 hγ).1
  obtain ⟨o', t, -⟩ := WittSubspaceNs26.mvpoly_poly_eq_lem_4 x.lv x.complex_analytic_eq_lem_634 g o
  have l := Finset.le_sup (f := C1) hP
  have s1 := mono (Y := PP.sup C1 * N ^ 2) (h1 P _ _ n r o' (WittSubspaceNs26.matrix_linear_eq_lem_7278 g d)).1 (by gcongr; exact_mod_cast nN)
  obtain ⟨G, g1, g2, coreArithmeticDef_2204⟩ := matrix_linear_iff_lem_168 q o'.2.1 (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))
  have m' := t.le ⟨v, m, rfl⟩
  have ad : E₂.ConvexMeasureNs1540 G (tendstoDef_18 e (arithmeticAction γ v) (arithmeticAction γ y)) := ⟨(core_arithmetic_iff_lem_788 q _ _).2 ⟨m'.1, o'.1⟩, g1, (coreArithmeticDef_2204 _ _).2 ⟨o'.2.2, m'.2⟩⟩
  obtain ⟨N', nb, deriv_norm_integral_le_lem_2⟩ := (hb _ _ g2).1 _ (abelian_heights_eq_lem_404 ad)
  have p := (((x.lv E₂ 3).1 _).1 ((core_arithmetic_iff_lem_34 q x.lv dvd_rfl _).2 ⟨_, mul_mem hη (inv_mem hγ), _, inv_mem hγ, rfl⟩)).1
  have e1 : arithmeticAction (mvpoly_poly_eq_lem_28 e (η * γ⁻¹) γ⁻¹) (tendstoDef_18 e (arithmeticAction γ v) (arithmeticAction γ y)) = tendstoDef_18 e (arithmeticAction η v) y := by
    rw [core_arithmetic_iff_lem_100, ← WittSubspaceNs26.core_arithmetic_eq_lem_24950, ← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel_right, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248]
  have polynomial_rings_not_lem_24 := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 x.lv x.complex_analytic_eq_lem_634 p (abelian_heights_eq_lem_404 ad)).1
  refine ⟨_, e1 ▸ ⟨polynomial_rings_not_lem_24.1, polynomial_rings_not_lem_24.2.1, WittSubspaceNs26.matrix_linear_mem_lem_124 ad.2.2⟩, ⟨N', nb.trans (hk _), WittSubspaceNs26.matrix_linear_eq_lem_7278 p deriv_norm_integral_le_lem_2⟩, fun w u => ?_⟩
  have u1 := WittSubspaceNs26.matrix_linear_mem_lem_124 (γ := (mvpoly_poly_eq_lem_28 e (η * γ⁻¹) γ⁻¹)⁻¹) u.2.2
  have e2 : tendstoDef_18 e (arithmeticAction η v) w = arithmeticAction (mvpoly_poly_eq_lem_28 e (η * γ⁻¹) γ⁻¹) (tendstoDef_18 e (arithmeticAction γ v) (arithmeticAction γ w)) := by
    rw [core_arithmetic_iff_lem_100, ← WittSubspaceNs26.core_arithmetic_eq_lem_24950, ← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel_right, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248]
  rw [artin_galois_eq_lem_118, e2, ← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248] at u1
  have abelianHeightsDef_260 := ((core_arithmetic_iff_lem_788 q _ _).1 u.1).2
  obtain ⟨w', complexAnalyticDef_38, complexAnalyticDef_128⟩ := t.ge (show arithmeticAction γ w ∈ _ from ⟨WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 g abelianHeightsDef_260, by simpa using sub_mem m'.2 ((coreArithmeticDef_2204 _ _).1 u1).2⟩)
  have := congrArg (arithmeticAction γ⁻¹) complexAnalyticDef_128
  rw [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, ← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248, WittSubspaceNs26.core_arithmetic_eq_lem_248] at this
  exact submodule_exists_lem_20 hm (this ▸ complexAnalyticDef_38)
end
variable {g r M : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} {p z : B.P r} (a : CoreArithmeticStruct268) (l1 : IsFinrankIffPred4) (IsMatrixSumEqPred2 : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲)
theorem combinatorics_graph_le_lem_2542 {l : B.L r} {N N' : ℕ} (h : MatrixLinearNs466 l N) (u : N ≤ N') : MatrixLinearNs466 l N' := ⟨OptimalSubvarieties.convex_measure_eventually_lem_94 h.1 u, h.2.imp fun _ v => ⟨v.1.trans u, v.2⟩⟩
def IsMatrixLinearExistsPred64 {B₂ : CoreArithmeticNs3622 (g + g)} (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n) (𝔲 : OptimalSubvarieties.Sub r) (s : B.P r) (N : ℕ) (p : B.P r) : Prop :=
  ∃ l, ConvexMeasureNs1540 l (combinatoricsGraphDef_306 e s p) ∧ MatrixLinearNs466 l N ∧ ∀ z ∈ B.X r, ConvexMeasureNs1540 l (combinatoricsGraphDef_306 e s z) → z ∈ submoduleAbsDef (tensorLiouvilleDef_70 𝔲 p) p
include a l1 IsMatrixSumEqPred2
theorem statement_type_bridge (h : p ∈ B.X r) (u : z ∈ submoduleAbsDef (tensorLiouvilleDef_70 𝔲 p) p) (m : finrankDef_12 (tensorLiouvilleDef_70 𝔲 p) p ≤ finrankDef_12 (tensorLiouvilleDef_70 𝔲 z) z) : submoduleAbsDef (tensorLiouvilleDef_70 𝔲 p) p = submoduleAbsDef (tensorLiouvilleDef_70 𝔲 z) z := by
  have L := (l1 g r B).2
  obtain ⟨n, k⟩ := (L _ p).1 ((l1 g r B).1 𝔲 IsMatrixSumEqPred2 p h).1
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, -⟩ := ((L _ p).2 n).2.2.1 z u
  have le := artin_galois_le_lem_2424 (𝔲 := 𝔲) a ((k z).1 u) le_sup_right
  rw [← polynomial_rings_not_lem_24]
  exact ((((L _ z).2 n1).2.2.2 _ ((L _ z).1 ((l1 g r B).1 𝔲 IsMatrixSumEqPred2 z (((L _ p).2 n).2.1 u)).1).1).2.2.2.2
    (by rwa [inf_eq_right.2 le, convexMeasureDef_106])).antisymm (polynomial_rings_subset_lem_54 le)
theorem core_arithmetic_prop_lem_1610 (h : p ∈ B.X r) (u : z ∈ submoduleAbsDef (subsetEqualIndicator g 𝔲, ⊥) p) : z ∈ B.X r ∧ submoduleAbsDef (tensorLiouvilleDef_70 𝔲 z) z = submoduleAbsDef (tensorLiouvilleDef_70 𝔲 p) p ∧
    finrankDef_12 (tensorLiouvilleDef_70 𝔲 z) z = finrankDef_12 (tensorLiouvilleDef_70 𝔲 p) p := by
  have L := (l1 g r B).2
  have k : ∀ p ∈ B.X r, ∀ z ∈ submoduleAbsDef (subsetEqualIndicator g 𝔲, ⊥) p, z ∈ submoduleAbsDef (tensorLiouvilleDef_70 𝔲 p) p ∧ tensorLiouvilleDef_70 𝔲 z ≤ tensorLiouvilleDef_70 𝔲 p := fun p h z u =>
    (and_iff_left_of_imp fun v => artin_galois_le_lem_2424 a ((((L _ p).1 ((l1 g r B).1 𝔲 IsMatrixSumEqPred2 p h).1).2 z).1 v) le_sup_right).2
      (polynomial_rings_subset_lem_54 ⟨le_sup_right, bot_le⟩ u)
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, -⟩ := (L _ p).2 ((l1 g r B).1 𝔲 IsMatrixSumEqPred2 p h).2.1
  rw [(k p h z u).2.antisymm (k z (polynomial_rings_not_lem_24 u) p ((convexMeasureDef_106 z u).2.1.ge n1)).2]
  obtain ⟨-, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756, -⟩ := ((L _ p).2 ((L _ p).1 ((l1 g r B).1 𝔲 IsMatrixSumEqPred2 p h).1).1).2.2.1 z (k p h z u).1
  exact ⟨polynomial_rings_not_lem_24 u, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩
theorem core_arithmetic_le_lem_4974 (x : CoreArithmeticStruct38) (y : CoreArithmeticStruct132) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (two : MeasurableExpNormStruct) {B₂ : CoreArithmeticNs3622 (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : MatrixLinearNs806.MatrixLinearStruct24 e) :
    ∃ c : ℕ, ∀ (N : ℕ), ∀ s ∈ B.X r, ∀ p ∈ B.X r, OptimalSubvarieties.MatrixLinearNs1842.IsCoreArithmeticExistsPred424 𝔲 N s.1 p.1 → CoreArithmeticNs1070 B.E N (B.IsMatrixLinearLePred p) (B.IsMatrixLinearLePred s) → ∀ z ∈ submoduleAbsDef (subsetEqualIndicator g 𝔲, ⊥) p,
      ∀ γ₁ γ, MatrixLinearNs1276 γ₁ → MatrixLinearNs1276 γ → ∀ δ₁ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, IsMatrixLinearExistsPred64 e 𝔲 (matrix_linear_eq_lem_120 γ₁ δ₁ s) ((N + 2) ^ c) (matrix_linear_eq_lem_120 γ δ z) := by
  obtain ⟨E₂, e₂, q₂⟩ := y.pd B.E B.E
  obtain ⟨c, hc⟩ := matrix_linear_exists_lem_1348 q₂ x y.matrix_linear_le_lem_2338
  obtain ⟨-, c', absDef_436⟩ := two g r B B B₂ e E₂ e₂ q q₂
  obtain ⟨N₀, artinGaloisDef_260⟩ := OptimalSubvarieties.N.matrix_linear_iff_lem_658 (g := g) a.G a.l IsMatrixSumEqPred2 g r
  obtain ⟨k, hk⟩ := polynomialRingsDef_2 (((.X + 2) ^ c + 2) ^ c' + (.X + C N₀))
  simp only [eval_add, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, ?_⟩
  rintro N s hs p hp ⟨𝔮, n, nN, a1, a2, a3⟩ nb z hz γ₁ γ i₁ i δ₁ d₁ δ d
  obtain ⟨G, g1, ⟨n', g2, coreArithmeticDef_2204⟩, artin_galois_eq_lem_10278⟩ := hc N _ _ nb
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322⟩ := absDef_436 G
  obtain ⟨n₂, wittMvpolyPolyDef_84, u4⟩ := u1 _ _ (abelian_heights_eq_lem_404 g1) coreArithmeticDef_2204
  obtain ⟨𝔥, h1, h2⟩ := artinGaloisDef_260 𝔮 _ n a1 a2
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -⟩ := core_arithmetic_prop_lem_1610 a l1 IsMatrixSumEqPred2 hp hz
  have mvpoly_poly_eq_lem_1986 : ConvexMeasureNs1540 (𝔥, U) (combinatoricsGraphDef_306 e s z) := (core_arithmetic_eq_lem_20322 𝔥 s z).2 ⟨(h2 _ hs.1 _ matrix_linear_mem_lem_1776.1).2 ⟨p.1, ⟨hp.1, by simpa using neg_mem hz.1.2⟩, a1⟩,
    by rwa [sub_eq_zero.1 (submodule_eq_zero_lem_6.le hz.2.2)]⟩
  have polynomial_rings_eq_lem_4406 : MatrixLinearNs466 (B := B₂) (𝔥, U) ((N + 2) ^ k) := ⟨OptimalSubvarieties.convex_measure_eventually_lem_94 h1 (((Nat.add_le_add_right (by exact_mod_cast nN) _).trans le_add_self).trans (hk N)),
    n₂, ((wittMvpolyPolyDef_84.trans (by gcongr)).trans le_self_add).trans (hk N), u4⟩
  obtain ⟨γ₂, i₂, -, e1⟩ := (a.l.val_fld_366 g r g r).2.1 γ₁ γ i₁ i
  have e2 : ∀ w ∈ B.X r, matrix_linear_eq_lem_120 γ₂ (mvpoly_poly_eq_lem_28 e δ₁ δ) (combinatoricsGraphDef_306 e s w) = combinatoricsGraphDef_306 e (matrix_linear_eq_lem_120 γ₁ δ₁ s) (matrix_linear_eq_lem_120 γ δ w) := fun w h =>
    Prod.ext (e1 _ hs.1 _ h.1) (core_arithmetic_iff_lem_100 _ _ _ _)
  obtain ⟨_, -, -, -, t⟩ := (poly_exists_lem_24 _ (r + r) B₂).1 γ₂ i₂ _ ((core_arithmetic_iff_lem_34 q x.lv dvd_rfl _).2 ⟨_, d₁, _, d, rfl⟩)
  obtain ⟨l, -, -, t1, t2⟩ := t (𝔥, U)
  have L := (l1 _ (r + r) B₂).2
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := (L _ _).1 mvpoly_poly_eq_lem_1986
  obtain ⟨-, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, -⟩ := t2 _ n1
  refine ⟨l, e2 z matrix_linear_mem_lem_1776 ▸ matrix_linear_le_lem_2088 mvpoly_poly_eq_lem_1986, t1 _ polynomial_rings_eq_lem_4406, fun w h u => ?_⟩
  have abelianHeightsDef_260 := (artin_galois_mem_lem_78 poly_exists_lem_24 l1 IsMatrixSumEqPred2 (OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l i) (inv_mem d) h).1
  have complexAnalyticDef_38 := norm_exists_lem_180 a (OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l i) δ⁻¹ h
  rw [inv_inv, inv_inv] at complexAnalyticDef_38
  obtain ⟨v, v1, v2⟩ := matrix_linear_lt_lem_352.ge ((((L _ _).1 (matrix_linear_le_lem_2088 mvpoly_poly_eq_lem_1986)).2 _).2 u)
  have v3 := congrArg (matrix_linear_eq_lem_120 γ₂⁻¹ (mvpoly_poly_eq_lem_28 e δ₁ δ)⁻¹) v2
  rw [norm_exists_lem_180 a i₂ _ (((L _ _).2 n1).2.1 v1), ← complexAnalyticDef_38, ← e2 _ abelianHeightsDef_260, norm_exists_lem_180 a i₂ _ ⟨((a.l.val_fld_366 g r g r).1 _ _).1.2 ⟨hs.1, abelianHeightsDef_260.1⟩,
    (core_arithmetic_iff_lem_788 q _ _).2 ⟨hs.2, abelianHeightsDef_260.2⟩⟩] at v3
  obtain ⟨matrix_linear_le_lem_1238, primeSpectrumIdealPrimeDef_4⟩ := (core_arithmetic_eq_lem_20322 𝔥 s _).1 (v3 ▸ (polynomial_rings_not_lem_24 v).1 v1)
  obtain ⟨T, v6, h_step_hyp_39770⟩ := (h2 _ hs.1 _ abelianHeightsDef_260.1).1 matrix_linear_le_lem_1238
  refine (artin_galois_mem_lem_78 poly_exists_lem_24 l1 IsMatrixSumEqPred2 i d matrix_linear_mem_lem_1776).2.1.le ⟨_, matrix_linear_ne_zero_lem_38.ge ⟨⟨abelianHeightsDef_260.1, ?_⟩, artin_galois_eq_lem_10278 _ primeSpectrumIdealPrimeDef_4⟩, complexAnalyticDef_38⟩
  simpa [tensorLiouvilleDef_70] using sub_mem (a3 _ (OptimalSubvarieties.matrix_linear_mem_lem_1500 _ hs.1) T v6.1 h_step_hyp_39770).2 (OptimalSubvarieties.linear_recurrence_iff_lem_90 le_sup_right v6.2)
end MixedShimura.J

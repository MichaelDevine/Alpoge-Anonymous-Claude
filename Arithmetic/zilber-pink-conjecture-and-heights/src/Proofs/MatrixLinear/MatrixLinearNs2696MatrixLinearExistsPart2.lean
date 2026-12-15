import Proofs.ArtinGalois.TopCoreArithmeticNs2402
import Proofs.MatrixLinear.MatrixLinearNs160CardAbsLe
import Proofs.MatrixLinear.MatrixLinearNs1232ComplexAnalytic42

set_option autoImplicit false
noncomputable section
namespace PureShimura.Top.MatrixLinearNs2696
open Matrix PureShimura.L PureShimura.PolynomialRingsNs280 PureShimura.MatrixLinearNs1232 PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1450
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat)

theorem matrix_linear_exists_lem_1276 (matrix_linear_exists_lem_470 : IsArtinGaloisExistsPred504) (artin_galois_le_lem_820 : IsAbsExistsPred70) (lv : F.CanonicalHeights) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (E : PolynomialRingsNs280) (N₀ : ℕ) : ∃ k : ℕ, ∀ y (A B G H : MatrixLinearNs1520 E.n) X,
    (∀ U ∈ [A, B, G, H], E.ArtinGaloisNs1668 U y ∧ ∃ N ≤ X + N₀, E.SchemesCurvesNs30 U N) → E.ArtinGaloisNs1668 ((A ⊔ B ⊔ G) ⊓ H) y →
      ∃ N ≤ (X + 2) ^ k, E.SchemesCurvesNs30 ((A ⊔ B ⊔ G) ⊓ H) N := by
  obtain ⟨c, PP, hc, R⟩ := matrix_linear_exists_lem_470 E
  obtain ⟨a, ha⟩ := matrix_linear_le_lem_2338 E
  choose C1 h1 using fun P : matrixLinearDef_768 E.n => MatrixLinearNs160.abs_exists_lem_68 artin_galois_le_lem_820 P hc
  obtain ⟨k, hk⟩ := polynomialRingsDef_2 (((C (PP.sup C1) * (.X + C N₀) ^ 2 + 2) ^ a + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, fun y A B G H X h o => ?_⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := R y o.1
  have g := (((lv E 3).1 γ).1 hγ).1
  have l := Finset.le_sup (f := C1) hP
  have s : ∀ U ∈ [A, B, G, H], MatrixLinearNs1724 (U.map (submoduleDef_162 γ).mulVecLin) (PP.sup C1 * (X + N₀) ^ 2) := fun U m => by
    obtain ⟨o, N, b, d⟩ := h U m
    exact mono (h1 P _ _ N r (WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 g o).1 (WittSubspaceNs26.matrix_linear_eq_lem_7278 g d)).1 (by gcongr)
  have core_arithmetic_iff_lem_206 : ∀ x, (submoduleDef_162 γ⁻¹).mulVecLin ((submoduleDef_162 γ).mulVecLin x) = x := fun x =>
    (mulVec_mulVec x _ _).trans ((congrArg (· *ᵥ x) (matrix_linear_eq_lem_8980 (R := ℚ) γ).2).trans (one_mulVec x))
  have s' := ((ha _ _ (abs_eq_lem_14 (abs_eq_lem_14 (s A (by simp)) (s B (by simp))) (s G (by simp)))).2 _ (s H (by simp))).1
  rw [← Submodule.map_sup, ← Submodule.map_sup, ← Submodule.map_inf _ (Function.LeftInverse.injective core_arithmetic_iff_lem_206)] at s'
  obtain ⟨N, nb, deriv_norm_integral_le_lem_2⟩ := (ha _ _ s').1 _ (WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 g o).1
  have := WittSubspaceNs26.matrix_linear_eq_lem_7278 (((lv E 3).1 γ⁻¹).1 (inv_mem hγ)).1 deriv_norm_integral_le_lem_2
  rw [← Submodule.map_comp, show (submoduleDef_162 γ⁻¹).mulVecLin ∘ₗ (submoduleDef_162 γ).mulVecLin = LinearMap.id from LinearMap.ext core_arithmetic_iff_lem_206,
    Submodule.map_id] at this
  exact ⟨N, nb.trans (hk _), this⟩

variable {D D' : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {V : MatrixLinearNs1520 D'.n} {y : IsPolynomialRingsEqPred490 D.n ℝ} {y' : IsPolynomialRingsEqPred490 D'.n ℝ} {W : Submodule ℚ (IsPolynomialRingsEqPred490 D.n ℚ × IsPolynomialRingsEqPred490 D'.n ℚ)} {N : ℕ}
theorem matrix_linear_iff_lem_1104 : D.ArtinGaloisNs1668 U y ↔ y ∈ D.X ∧ D.Sub U ∧ ∀ x ∈ U, ∀ φ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ (φ ∘ y) *ᵥ x ∈ U := by
  simp only [ArtinGaloisNs1668, matrix_linear_iff_lem_1258, submodule_mem_lem_92]
def idealSumDef (W : Submodule ℚ (IsPolynomialRingsEqPred490 D.n ℚ × IsPolynomialRingsEqPred490 D'.n ℚ)) : MatrixLinearNs1520 (coeffDef_22 D D').n := W.map (coreArithmeticDef_2656 ℚ)
theorem matrix_inj_eq_lem_10 : Function.Injective (coreArithmeticDef_2656 ℚ (n := D.n) (n' := D'.n)) := fun _ _ e => Prod.ext_iff.2 ((core_arithmetic_iff_lem_662 _ _ _ _).1 e)
theorem submodule_eq_lem_68 (W' : Submodule ℚ (IsPolynomialRingsEqPred490 D.n ℚ × IsPolynomialRingsEqPred490 D'.n ℚ)) : idealSumDef W ⊔ idealSumDef W' = idealSumDef (W ⊔ W') := (Submodule.map_sup W W' (coreArithmeticDef_2656 ℚ)).symm
theorem submodule_mem_lem_434 (W' : Submodule ℚ (IsPolynomialRingsEqPred490 D.n ℚ × IsPolynomialRingsEqPred490 D'.n ℚ)) : idealSumDef W ⊓ idealSumDef W' = idealSumDef (W ⊓ W') := (Submodule.map_inf (coreArithmeticDef_2656 ℚ) matrix_inj_eq_lem_10).symm
theorem matrix_linear_mem_lem_1306 (h : y ∈ D.X) (h' : y' ∈ D'.X) (s : ∀ p ∈ W, ∀ q ∈ W, (ad D.L ℚ p.1 *ᵥ q.1, ad D'.L ℚ p.2 *ᵥ q.2) ∈ W)
    (t : ∀ q ∈ W, ∀ φ : ℝ →ₗ[ℚ] ℚ, (ad D.L ℚ (φ ∘ y) *ᵥ q.1, ad D'.L ℚ (φ ∘ y') *ᵥ q.2) ∈ W) :
    (coeffDef_22 D D').ArtinGaloisNs1668 (idealSumDef W) (tendstoDef_18 y y') := by
  have e : ∀ a b (q : IsPolynomialRingsEqPred490 D.n ℚ × IsPolynomialRingsEqPred490 D'.n ℚ), coreArithmeticDef_2656 ℚ (ad D.L ℚ a *ᵥ q.1, ad D'.L ℚ b *ᵥ q.2) =
      ad (contDef_4 D.L D'.L) ℚ (tendstoDef_18 a b) *ᵥ tendstoDef_18 q.1 q.2 := fun a b q => by rw [core_arithmetic_eq_lem_2720, inj_lt_lem_12]; rfl
  refine matrix_linear_iff_lem_1104.2 ⟨(core_arithmetic_iff_lem_788 y y').2 ⟨h, h'⟩, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact ⟨_, s p hp q hq, e _ _ q⟩
  · rintro _ ⟨q, hq, rfl⟩ φ
    exact ⟨_, t q hq φ, (e _ _ q).trans (congrArg (fun u => ad (contDef_4 D.L D'.L) ℚ u *ᵥ tendstoDef_18 q.1 q.2) (core_arithmetic_eq_lem_16482 y y' φ).symm)⟩
theorem matrix_linear_eq_lem_10996 (h : D.ArtinGaloisNs1668 U y) (h' : D'.ArtinGaloisNs1668 V y') : (coeffDef_22 D D').ArtinGaloisNs1668 (idealSumDef (U.prod V)) (tendstoDef_18 y y') :=
  matrix_linear_mem_lem_1306 h.1 h'.1 (fun _ a _ b => ⟨h.2.1 _ a.1 _ b.1, h'.2.1 _ a.2 _ b.2⟩)
    fun _ a φ => ⟨(matrix_linear_iff_lem_1104.1 h).2.2 _ a.1 φ, (matrix_linear_iff_lem_1104.1 h').2.2 _ a.2 φ⟩
theorem core_arithmetic_iff_lem_994 (a : IsPolynomialRingsEqPred490 D.n ℤ) (a' : IsPolynomialRingsEqPred490 D'.n ℤ) : submoduleDef_248 (tendstoDef_18 a a') = tendstoDef_18 (submoduleDef_248 a) (submoduleDef_248 a') := core_arithmetic_eq_lem_16482 a a' Int.cast
theorem matrix_linear_eq_lem_4250 (a b : IsPolynomialRingsEqPred490 D.n ℤ) (a' b' : IsPolynomialRingsEqPred490 D'.n ℤ) (x x') :
    ((N : ℚ) • submoduleDef_248 (tendstoDef_18 a a') - submoduleDef_248 (tendstoDef_18 b b')) ⬝ᵥ matrix_linear_mem_lem_2370 (contDef_4 D.L D'.L) ℚ *ᵥ tendstoDef_18 x x' =
      ((N : ℚ) • submoduleDef_248 a - submoduleDef_248 b) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x + ((N : ℚ) • submoduleDef_248 a' - submoduleDef_248 b') ⬝ᵥ matrix_linear_mem_lem_2370 D'.L ℚ *ᵥ x' := by
  simp only [core_arithmetic_iff_lem_994, matrix_linear_eq_lem_11048, inj_lt_lem_12, sub_dotProduct, smul_dotProduct, matrix_linear_eq_lem_10860, smul_eq_mul]
  ring
theorem core_arithmetic_eq_of_coprime_norm_lem (h : (coeffDef_22 D D').SchemesCurvesNs30 (idealSumDef (U.prod V)) N) : D.SchemesCurvesNs30 U N := ⟨h.1, fun a => by
  obtain ⟨b, ⟨p, m, e⟩, o⟩ := h.2 (tendstoDef_18 a 0)
  obtain ⟨b, b', rfl⟩ := core_arithmetic_iff_lem_196 (n := D.n) (n' := D'.n) b
  refine ⟨b, ((core_arithmetic_iff_lem_662 _ _ _ _).1 (e.trans (core_arithmetic_iff_lem_994 b b'))).1 ▸ m.1, fun x hx => ?_⟩
  have := (matrix_linear_eq_lem_4250 a b 0 b' x 0).symm.trans (o _ ⟨(x, 0), ⟨hx, zero_mem _⟩, rfl⟩)
  rwa [mulVec_zero, dotProduct_zero, add_zero] at this⟩
theorem artin_galois_exists_lem_330 (h : D'.SchemesCurvesNs30 V N) : (coeffDef_22 D D').SchemesCurvesNs30 (idealSumDef ((⊥ : MatrixLinearNs1520 D.n).prod V)) N := ⟨h.1, fun a => by
  obtain ⟨a, a', rfl⟩ := core_arithmetic_iff_lem_196 (n := D.n) (n' := D'.n) a
  obtain ⟨b, m, o⟩ := h.2 a'
  refine ⟨tendstoDef_18 0 b, ⟨(submoduleDef_248 0, submoduleDef_248 b), ⟨funext fun _ => Int.cast_zero, m⟩, (core_arithmetic_iff_lem_994 0 b).symm⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (matrix_linear_eq_lem_4250 a 0 a' b p.1 p.2).trans (by rw [o _ hp.2, show p.1 = 0 from hp.1, mulVec_zero, dotProduct_zero, add_zero])⟩
theorem matrix_linear_eq_zero_lem_1252 : D.Sub (D.cen U) := fun a ha b hb => matrix_linear_iff_lem_1120.2 fun x hx => by
  rw [matrix_linear_eq_lem_128, matrix_linear_iff_lem_1120.1 ha x hx, matrix_linear_iff_lem_1120.1 hb x hx, sum_eq_zero_lem_176, zero_mulVec, mulVec_zero, add_zero]
theorem matrix_linear_mem_lem_1752 (h : ∀ x ∈ U, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x = 0) : y ∈ matrixLinearDef_666 (D.cen U) := matrix_linear_iff_lem_1258.2 fun φ => matrix_linear_iff_lem_1120.2 fun x hx => by
  rw [matrix_eq_lem_1910, ← submodule_mem_lem_92, h x hx, neg_eq_zero]
  exact funext fun _ => φ.map_zero

theorem artin_galois_eq_lem_6830 (matrix_linear_exists_lem_470 : IsArtinGaloisExistsPred504) (artin_galois_le_lem_820 : IsAbsExistsPred70) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) : IsArtinGaloisExistsPred522 := fun D D' α z mvpoly_poly_le_of_submodule_lem => by
  have matrix_linear_le_of_matrix_lem_2 : ∀ x v, α *ᵥ ad D.L ℚ x *ᵥ v = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ v := fun x v => by
    rw [mulVec_mulVec, mvpoly_poly_le_of_submodule_lem.lie, mulVec_mulVec]
  have coreArithmeticDef_1264 : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ z ∈ D'.submoduleDef_14 z := matrix_linear_iff_lem_1258.1 (submodule_iff_lem_170.2 fun _ => And.right)
  have matrixLinearDef_184 : ∀ t ∈ D'.submoduleDef_14 z, ∀ t' ∈ D'.submoduleDef_14 z, ad D'.L ℚ t *ᵥ t' = 0 := fun t a t' b =>
    mvpoly_poly_le_of_submodule_lem.cen.2.le (Submodule.subset_span ⟨t, a, t', b, rfl⟩)
  have l : D'.submoduleDef_14 z ≤ D'.cen (LinearMap.range α.mulVecLin) := sInf_le ⟨matrix_linear_eq_zero_lem_1252, matrix_linear_mem_lem_1752 (by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, ← matrix_eq_lem_1592, mulVec_mulVec, mvpoly_poly_le_of_submodule_lem.cen.1, zero_mulVec])⟩
  have cm : ∀ x, ∀ t ∈ D'.submoduleDef_14 z, ad D'.L ℚ (α *ᵥ x) *ᵥ t = 0 := fun x t a => matrix_linear_iff_lem_1120.1 (l a) _ ⟨x, rfl⟩
  generalize D'.submoduleDef_14 z = T at coreArithmeticDef_1264 matrixLinearDef_184 cm
  have polynomial_rings_eq_lem_4406 : ∀ x x', ∀ t ∈ T, ∀ t' ∈ T, ad D'.L ℚ (α *ᵥ x + t) *ᵥ (α *ᵥ x' + t') = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x x' t a t' b => by
    rw [matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, mulVec_add, cm x t' b, matrixLinearDef_184 t a t' b, matrix_eq_lem_1910 t, cm x' t a, matrix_linear_le_of_matrix_lem_2, neg_zero, add_zero,
      add_zero, add_zero]
  have absDef_232 : ∀ (φ : ℝ →ₗ[ℚ] ℚ) y, φ ∘ (submoduleMatrixMatrixDef_2 α *ᵥ y + z) = α *ᵥ (φ ∘ y) + φ ∘ z := fun φ y => by
    rw [← matrix_iff_lem_134]; exact funext fun _ => φ.map_add _ _
  let K := LinearMap.ker α.mulVecLin
  have h_mvpoly_poly_hyp_122 : ∀ y ∈ D.X, D.ConvexMeasureNs1540 (D.cen K) y := fun y h => ⟨h, matrix_linear_eq_zero_lem_1252, matrix_linear_mem_lem_1752 fun x hx => mvpoly_poly_le_of_submodule_lem.ker x hx y h⟩
  have no : ∀ y ∈ D.X, (coeffDef_22 D D').ArtinGaloisNs1668 (idealSumDef α.mulVecLin.graph) (tendstoDef_18 y (submoduleMatrixMatrixDef_2 α *ᵥ y + z)) ∧
      (coeffDef_22 D D').ArtinGaloisNs1668 (idealSumDef ((⊥ : MatrixLinearNs1520 D.n).prod T)) (tendstoDef_18 y (submoduleMatrixMatrixDef_2 α *ᵥ y + z)) ∧
      (coeffDef_22 D D').ArtinGaloisNs1668 (idealSumDef ((D.cen K).prod (⊥ : MatrixLinearNs1520 D'.n))) (tendstoDef_18 y (submoduleMatrixMatrixDef_2 α *ᵥ y + z)) := fun y h => by
    have h' := mvpoly_poly_le_of_submodule_lem.mem y h
    refine ⟨matrix_linear_mem_lem_1306 h h' (fun p a q b => ?_) fun q b φ => ?_, matrix_linear_eq_lem_10996 (WittSubspaceNs26.submodule_eq_zero_lem_40 h) (matrix_linear_iff_lem_1104.2 ⟨h', fun t a t' b => ?_,
      fun t a φ => ?_⟩), matrix_linear_eq_lem_10996 (abelian_heights_eq_lem_404 (h_mvpoly_poly_hyp_122 y h)) (WittSubspaceNs26.submodule_eq_zero_lem_40 h')⟩
    · rw [LinearMap.mem_graph_iff] at a b ⊢
      rw [a, b]; exact (matrix_linear_le_of_matrix_lem_2 _ _).symm
    · rw [LinearMap.mem_graph_iff] at b ⊢
      rw [b, absDef_232]; simpa only [add_zero, mulVecLin_apply] using polynomial_rings_eq_lem_4406 (φ ∘ y) q.1 _ (coreArithmeticDef_1264 φ) 0 T.zero_mem
    · rw [matrixLinearDef_184 t a t' b]; exact zero_mem _
    · rw [absDef_232, matrix_linear_eq_lem_7480, add_mulVec, cm _ t a, matrixLinearDef_184 _ (coreArithmeticDef_1264 φ) t a, add_zero]; exact zero_mem _
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := no _ (mem_connectedComponentIn D.mem)
  obtain ⟨WittSubspaceWeightNs10, d1⟩ := (core_arithmetic_le_lem_6338 _ _ _ n1).1
  obtain ⟨N2, d2⟩ := (core_arithmetic_le_lem_6338 _ _ _ polynomial_rings_not_lem_24).1
  obtain ⟨MatrixLinearNs1366, d3⟩ := (core_arithmetic_le_lem_6338 _ _ _ convexMeasureDef_106).1
  obtain ⟨k, hk⟩ := matrix_linear_exists_lem_1276 matrix_linear_exists_lem_470 artin_galois_le_lem_820 lv complex_analytic_eq_lem_634 (coeffDef_22 D D') (WittSubspaceWeightNs10 + N2 + MatrixLinearNs1366)
  refine ⟨k, fun y h N' ⟨V, a1, a2, d⟩ => ?_⟩
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := no y h
  let U := D.cen K ⊓ (V ⊔ T).comap α.mulVecLin
  have key : ∀ x ∈ U, ∀ x' ∈ U, ∃ u ∈ V, ∃ u' ∈ V, ad D'.L ℚ u *ᵥ u' = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x hx x' hx' => by
    obtain ⟨u, a, t, b, e⟩ := Submodule.mem_sup.1 hx.2
    obtain ⟨u', a', t', b', e'⟩ := Submodule.mem_sup.1 hx'.2
    exact ⟨u, a, u', a', by
      rw [eq_add_neg_of_add_eq e, eq_add_neg_of_add_eq e']; exact polynomial_rings_eq_lem_4406 x x' _ (neg_mem b) _ (neg_mem b')⟩
  have h_eq_hyp_1158 : D.ConvexMeasureNs1540 U y := ⟨h, fun x hx x' hx' => ⟨matrix_linear_eq_zero_lem_1252 x hx.1 x' hx'.1, by
      obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
      exact Submodule.mem_sup_left (show α *ᵥ _ ∈ V from e ▸ a1.2.1 u a u' a')⟩,
    matrix_linear_iff_lem_1258.2 fun φ => ⟨matrix_linear_iff_lem_1258.1 (h_mvpoly_poly_hyp_122 y h).2.2 φ, show α *ᵥ _ ∈ V ⊔ T from eq_sub_of_add_eq (absDef_232 φ y).symm ▸
      sub_mem (Submodule.mem_sup_left (matrix_linear_iff_lem_1258.1 a1.2.2 φ)) (Submodule.mem_sup_right (coreArithmeticDef_1264 φ))⟩⟩
  have e : (idealSumDef α.mulVecLin.graph ⊔ idealSumDef ((⊥ : MatrixLinearNs1520 D.n).prod V) ⊔ idealSumDef ((⊥ : MatrixLinearNs1520 D.n).prod T)) ⊓ idealSumDef ((D.cen K).prod ⊥) =
      idealSumDef (U.prod ⊥) := by
    rw [submodule_eq_lem_68, submodule_eq_lem_68, submodule_mem_lem_434]
    refine congrArg idealSumDef (Submodule.ext fun p => ⟨fun ⟨a, b⟩ => ⟨⟨b.1, ?_⟩, b.2⟩, fun ⟨a, b⟩ => ⟨?_, a.1, b⟩⟩)
    · obtain ⟨_, a', t, ht, rfl⟩ := Submodule.mem_sup.1 a
      obtain ⟨g, hg, u, hu, rfl⟩ := Submodule.mem_sup.1 a'
      have : α.mulVecLin (g.1 + u.1 + t.1) = -(u.2 + t.2) := by
        rw [show u.1 = 0 from hu.1, show t.1 = 0 from ht.1, add_zero, add_zero, ← (LinearMap.mem_graph_iff _ _).1 hg,
          eq_neg_iff_add_eq_zero, ← add_assoc]
        exact b.2
      exact show α.mulVecLin (g.1 + u.1 + t.1) ∈ V ⊔ T from this ▸ neg_mem (Submodule.add_mem_sup hu.2 ht.2)
    · obtain ⟨u, hu, t, ht, e⟩ := Submodule.mem_sup.1 a.2
      have : p = (p.1, u + t) + (0, -u) + (0, -t) := Prod.ext (by simp) ((show p.2 = 0 from b).trans (by simp))
      exact this ▸ Submodule.add_mem_sup (Submodule.add_mem_sup ((LinearMap.mem_graph_iff _ _).2 e) ⟨rfl, neg_mem hu⟩)
        ⟨rfl, neg_mem ht⟩
  have o := matrix_linear_eq_lem_10996 (abelian_heights_eq_lem_404 h_eq_hyp_1158) (WittSubspaceNs26.submodule_eq_zero_lem_40 a1.1)
  rw [← e] at o
  obtain ⟨N, nb, deriv_norm_integral_le_lem_2⟩ := hk _ _ _ _ _ N' (List.forall_mem_cons.2 ⟨⟨n1, WittSubspaceWeightNs10, by omega, d1⟩, List.forall_mem_cons.2
    ⟨⟨matrix_linear_eq_lem_10996 (WittSubspaceNs26.submodule_eq_zero_lem_40 h) (abelian_heights_eq_lem_404 a1), N', by omega, artin_galois_exists_lem_330 d⟩, List.forall_mem_cons.2 ⟨⟨polynomial_rings_not_lem_24, N2, by omega, d2⟩,
      List.forall_mem_singleton.2 ⟨convexMeasureDef_106, MatrixLinearNs1366, by omega, d3⟩⟩⟩⟩) o
  rw [e] at deriv_norm_integral_le_lem_2
  refine ⟨N, ⟨U, h_eq_hyp_1158, fun x hx x' hx' => ?_, core_arithmetic_eq_of_coprime_norm_lem deriv_norm_integral_le_lem_2⟩, nb⟩
  obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
  have l' : D'.submoduleDef_14 (submoduleMatrixMatrixDef_2 α *ᵥ y + z) ≤ (D.submoduleDef_14 y).map α.mulVecLin ⊔ T := sInf_le ⟨fun p hp q hq => by
      obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.1 hp
      obtain ⟨_, ⟨m', hm', rfl⟩, t', ht', rfl⟩ := Submodule.mem_sup.1 hq
      exact Submodule.mem_sup_left ⟨_, (matrix_linear_eq_lem_13516 h).2.1 m hm m' hm', (polynomial_rings_eq_lem_4406 m m' t ht t' ht').symm⟩,
    matrix_linear_iff_lem_1258.2 fun φ => absDef_232 φ y ▸ Submodule.add_mem_sup ⟨_, matrix_linear_iff_lem_1258.1 (matrix_linear_eq_lem_13516 h).2.2 φ, rfl⟩ (coreArithmeticDef_1264 φ)⟩
  obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, e'⟩ := Submodule.mem_sup.1 (l' (a2 u a u' a'))
  have c := sub_mem (matrix_linear_eq_zero_lem_1252 x hx.1 x' hx'.1) ((sInf_le (h_mvpoly_poly_hyp_122 y h).2 : D.submoduleDef_14 y ≤ _) hm)
  have f : α *ᵥ (ad D.L ℚ x *ᵥ x' - m) = t := by rw [mulVec_sub, ← e, ← e']; exact add_sub_cancel_left _ _
  rw [show ad D.L ℚ x *ᵥ x' = m from sub_eq_zero.1 ?_]
  · exact hm
  generalize ad D.L ℚ x *ᵥ x' - m = w at c f
  refine WittSubspaceNs26.matrix_linear_eq_zero_lem_812 (U := ⊤) ⟨h, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534⟩ trivial fun v _ => ?_
  rw [matrix_linear_eq_lem_12614]
  refine (isNilpotent_trace_of_isNilpotent ⟨2, ext_of_mulVec_single fun i => ?_⟩).eq_zero
  rw [pow_two, zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, matrix_eq_lem_1910 w, neg_eq_zero]
  refine matrix_linear_iff_lem_1120.1 c _ (show α *ᵥ _ = 0 from ?_)
  rw [matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_1910 w, mulVec_neg, matrix_linear_le_of_matrix_lem_2, f, cm _ t ht, neg_zero, mulVec_zero]

end PureShimura.Top.MatrixLinearNs2696

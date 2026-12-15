import Proofs.MatrixLinear.MatrixLinearNs44CoreArithmetic934
import Proofs.PolynomialRings.MatrixLinearNs44ArtinGaloisNe

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44
open Matrix Set PureShimura.AbelianHeightsNs16 PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (PolynomialRingsDegreesNs)
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2 AbelianHeightsNs314)
variable {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {ι : Type} [Fintype ι] {u : IsPolynomialRingsEqPred490 D.n ℝ → ι → ℂ} {k : ℕ}

theorem combinatorics_graph_le_lem_2708 {K d} {x : ι → ℂ} (h : CoreArithmeticNs3204 K d x) (e : ℕ) : (d + 2) ^ e ≤ (d + 1) ^ (2 * e) := by
  obtain ⟨Q, a, b⟩ := h
  obtain ⟨w, c, -⟩ := b (RingEquiv.refl ℂ) fun _ _ => rfl
  have := (Finset.card_pos.2 ⟨w, c⟩).trans_le a
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) e
theorem matrix_eq_lem_942 {K d} {x y : ι → ℂ} (h : CoreArithmeticNs3204 K d x) (h' : CoreArithmeticNs3204 K d y) : CoreArithmeticNs3204 K (d * d) fun p : ι × ι => x p.1 * y p.2 := by
  classical
  obtain ⟨Q, a, b⟩ := h
  obtain ⟨R, a', b'⟩ := h'
  refine ⟨(Q ×ˢ R).image fun w p => w.1 p.1 * w.2 p.2, Finset.card_image_le.trans ((Finset.card_product _ _).le.trans
    (Nat.mul_le_mul a a')), fun σ f => ?_⟩
  obtain ⟨_, c, s, s0, rfl⟩ := b σ f
  obtain ⟨_, c', t, t0, rfl⟩ := b' σ f
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product c c'), s * t, mul_ne_zero s0 t0, funext fun p => by
    simp [mul_mul_mul_comm]⟩
variable (v : ConvexMeasureNs1330)
include v
omit [Fintype ι] in
theorem combinatorics_graph_prop_lem_1328 {E : PolynomialRingsNs280} {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : MatrixLinearStruct24 e) {Δ} (g : IsMatrixLinearIffPred64 e Γ Γ Δ) (c : SchemesCurvesNs954 D Γ k u) :
    SchemesCurvesNs954 E Δ k (artin_galois_exists_lem_240 e u u) := by
  refine ⟨fun p => ⟨mul_mem (show _ ∈ finrankDef_12 E from polynomial_rings_mem_lem_274 h v.ch (c.finrankDef_12 p.1).1) (polynomial_rings_mem_lem_628 h v.ch (c.finrankDef_12 p.2).1),
    fun γ m z a => ?_⟩, fun z a o => ?_, fun z a z' a' ⟨s, s0, o⟩ => ?_⟩ <;> obtain ⟨x, y, rfl⟩ := core_arithmetic_iff_lem_196 e z <;>
    obtain ⟨a, b⟩ := (core_arithmetic_iff_lem_788 h x y).1 a
  · obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    simp only [core_arithmetic_iff_lem_100, polynomial_rings_eq_lem_5854, IsAbsPropPred2, mvpoly_poly_supp_eq_lem_38, core_arithmetic_eq_lem_17064 h v.ch a b]
    exact (congrArg₂ _ ((c.finrankDef_12 p.1).2 α i x a) ((c.finrankDef_12 p.2).2 β j y b)).trans (by rw [mul_pow, mul_mul_mul_comm]; rfl)
  · obtain ⟨i, p⟩ := Function.ne_iff.1 (c.ne x a)
    obtain ⟨j, q⟩ := Function.ne_iff.1 (c.ne y b)
    exact mul_ne_zero p q ((polynomial_rings_eq_lem_5854 u u (i, j)).symm.trans (congrFun o _))
  · obtain ⟨x', y', rfl⟩ := core_arithmetic_iff_lem_196 e z'
    obtain ⟨a', b'⟩ := (core_arithmetic_iff_lem_788 h x' y').1 a'
    have o : ∀ i j, u x' i * u y' j = s * (u x i * u y j) := fun i j => by simpa only [polynomial_rings_eq_lem_5854, Pi.smul_apply, smul_eq_mul] using congrFun o (i, j)
    obtain ⟨i₀, p⟩ := Function.ne_iff.1 (c.ne x' a')
    obtain ⟨j₀, q⟩ := Function.ne_iff.1 (c.ne y' b')
    obtain ⟨α, i, _, rfl, rfl⟩ := c.sep x a x' a' (matrix_linear_eq_lem_1584 (c.ne x a) (c.ne x' a') fun i j => mul_right_cancel₀ q (by
      linear_combination u x i * o j j₀ - u x j * o i j₀))
    obtain ⟨β, j, _, rfl, rfl⟩ := c.sep y b y' b' (matrix_linear_eq_lem_1584 (c.ne y b) (c.ne y' b') fun i j => mul_right_cancel₀ p (by
      linear_combination u y i * o i₀ j - u y j * o i₀ i))
    exact ⟨_, (g _).2 ⟨α, i, β, j, rfl⟩, _, rfl, (core_arithmetic_iff_lem_100 _ _ _ _).symm⟩
theorem prime_spectrum_ideal_norm_ideal_le_lem_2 (norm_sum_eq_lem_28 : MatrixLinearNs2598) (ms : IsCoreArithmeticLePred84) (convexMeasureDef_320 : IsMatrixExistsPred116) {S : WittSubspaceNs1120} (artinGaloisDef_132 : IsArtinGaloisEqPred1432 S) (ar : SchemesCurvesGaloisNs D.L D.y₀ Γ) (c : SchemesCurvesNs954 D Γ k u)
    (s : Finset ℂ) : ∃ e : ℕ, ∀ d, ∀ x ∈ D.X, ∀ φ, IsSubmoduleMatrixMemPred2 D.L D.L (D.submoduleDef_14 x) φ → submoduleMatrixMatrixDef_2 φ *ᵥ x ∈ D.X → CoreArithmeticNs3204 s d (u x) →
      CoreArithmeticNs3204 s d (u (submoduleMatrixMatrixDef_2 φ *ᵥ x)) → ∃ N : ℕ, 0 < N ∧ N ≤ (d + 2) ^ e ∧ ∀ a, submoduleDef_248 a ∈ D.submoduleDef_14 x → ∃ b, (N : ℚ) • φ *ᵥ submoduleDef_248 a = submoduleDef_248 b := by
  obtain ⟨E, e, h⟩ := matrix_eq_lem_36 D D
  obtain ⟨Δ, g, b⟩ := matrix_linear_exists_lem_410 h v ar ar
  obtain ⟨m, ga⟩ := galois_mem_lem_4 v norm_sum_eq_lem_28 b (combinatorics_graph_prop_lem_1328 v h g c) ms artinGaloisDef_132 s
  obtain ⟨l, convexMeasureDef_320⟩ := convexMeasureDef_320 D D E e h
  obtain ⟨r, hr⟩ := MatrixLinearNs1450.polynomialRingsDef_2 (((Polynomial.X * Polynomial.X + 2) ^ m + 2) ^ l)
  refine ⟨r, fun d x i φ p j q q' => ?_⟩
  have z := (core_arithmetic_iff_lem_788 h _ _).2 ⟨i, j⟩
  obtain ⟨γ, o, t⟩ := ga (d * d) _ z ((funext (polynomial_rings_eq_lem_5854 u u)).symm ▸ matrix_eq_lem_942 q q')
  rw [matrix_linear_eq_lem_4008 v (matrix_linear_iff_lem_886 v.lv (b.1 γ o)) z] at t
  obtain ⟨α, -, β, -, rfl⟩ := (g γ).1 o
  have linear_recurrence_eq_lem_486 : E.submoduleDef_14 (tendstoDef_18 e x (submoduleMatrixMatrixDef_2 φ *ᵥ x)) ≤ (D.submoduleDef_14 x).map ((coreArithmeticDef_2656 ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := matrix_linear_le_lem_1848 ⟨z, by
    rintro _ ⟨a, w, rfl⟩ _ ⟨a', w', rfl⟩
    exact ⟨_, (L.matrix_linear_eq_lem_13516 i).2.1 a w a' w', (congrArg (tendstoDef_18 e _) (p a w a' w')).trans (core_arithmetic_eq_lem_24304 h _ _ _ _).symm⟩,
    L.matrix_linear_iff_lem_1258.2 fun ψ => ⟨_, L.matrix_linear_iff_lem_1258.1 (L.matrix_linear_eq_lem_13516 i).2.2 ψ, (congrArg (tendstoDef_18 e _) (L.matrix_iff_lem_134 ψ φ x).symm).trans (matrix_linear_iff_lem_416 ψ).symm⟩⟩
  have linear_recurrence_eq_lem_500 : ∀ a b, submoduleDef_162 (mvpoly_poly_eq_lem_28 e α β) *ᵥ tendstoDef_18 e a b = tendstoDef_18 e (submoduleDef_162 α *ᵥ a) (submoduleDef_162 β *ᵥ b) := fun a b => by rw [submoduleDef_162, mvpoly_poly_supp_eq_lem_38, inj_lt_lem_12]; rfl
  have linear_recurrence_eq_lem_320 : ∀ (γ : matrixLinearDef_768 D.n) a, submoduleDef_162 γ⁻¹ *ᵥ submoduleDef_162 γ *ᵥ a = a := fun γ a => by
    rw [mulVec_mulVec, show submoduleDef_162 γ⁻¹ * submoduleDef_162 γ = 1 from (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by
      rw [Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]), one_mulVec]
  have linear_recurrence_eq_lem_844 : ∀ b, card_abs_prod_le_lem e 0 b ∈ (E.submoduleDef_14 (tendstoDef_18 e x (submoduleMatrixMatrixDef_2 φ *ᵥ x))).map (submoduleDef_162 (mvpoly_poly_eq_lem_28 e α β)).mulVecLin → b = 0 := fun b ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ => by
    obtain ⟨a, -, rfl⟩ := linear_recurrence_eq_lem_486 abelianHeightsDef_260
    obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := (core_arithmetic_iff_lem_662 _ _ _ _).1 ((linear_recurrence_eq_lem_500 a (φ *ᵥ a)).symm.trans complexAnalyticDef_38)
    rw [← y2, ← linear_recurrence_eq_lem_320 α a, core_arithmetic_le_lem_1694, mulVec_zero, mulVec_zero, mulVec_zero]
  obtain ⟨N, n0, n1, polynomial_rings_not_lem_24⟩ := convexMeasureDef_320 _ _ t fun b w _ => linear_recurrence_eq_lem_844 b w
  refine ⟨N, n0, n1.trans (by simpa using hr d), fun a w => ?_⟩
  obtain ⟨y, core_arithmetic_le_lem_1694⟩ := artin_galois_iff_lem_76.1 (matrix_linear_le_lem_1848 (matrix_linear_eq_lem_7956 h (L.matrix_linear_eq_lem_13516 z)) w)
  obtain ⟨a', -, y2⟩ := linear_recurrence_eq_lem_486 core_arithmetic_le_lem_1694
  obtain ⟨rfl, rfl⟩ : a' = submoduleDef_248 a ∧ φ *ᵥ a' = y := (core_arithmetic_iff_lem_662 _ _ _ _).1 y2
  obtain ⟨f, h_val_hyp_172⟩ := polynomial_rings_not_lem_24 (α.1 *ᵥ a) (submoduleDef_162 β *ᵥ φ *ᵥ submoduleDef_248 a) ⟨_, core_arithmetic_le_lem_1694, (linear_recurrence_eq_lem_500 _ _).trans (congrArg (tendstoDef_18 e · _) (WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974 _ a).symm)⟩
    fun b w => by simp [linear_recurrence_eq_lem_844 b w, matrixLinearDef_2]
  exact ⟨β⁻¹.1 *ᵥ f, by rw [WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974, ← h_val_hyp_172, mulVec_smul]; exact congrArg _ (linear_recurrence_eq_lem_320 β _).symm⟩

theorem artin_galois_iff_lem_538 (supp_coeff_eq_lem_16 : IsAbsIffPred12) (g : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1) (c : ConvexMeasureNs240 D.L D.y₀ Γ) : ∃ u : IsPolynomialRingsEqPred490 D.n ℝ → Fin c.r → ℂ, SchemesCurvesNs954 D Γ c.k u ∧
    ∀ s d y, c.PolynomialRingsLemmasNs s d y ↔ y ∈ D.X ∧ PolynomialRingsDegreesNs (Subfield.closure (s : Set ℂ)) d (u y) := by
  obtain ⟨B, d1, d2, d3⟩ := supp_coeff_eq_lem_16 D
  refine ⟨fun y i => c.f i (B y), ⟨fun i => let ⟨a, b, t⟩ := (d3 Γ g _).1 _ (c.form i); ⟨matrix_linear_mem_lem_2300 v.nu a t, b⟩,
    fun y m z => (c.ne y _ (d1 y m)).elim fun i w => w (congrFun z i), fun x m y m' ⟨s, _, e⟩ =>
      (c.sep x _ y _ (d1 x m) (d1 y m') fun i j => ?_).imp fun _ t => ⟨t.1, x, rfl, t.2⟩⟩, fun s d y => and_congr_right fun m =>
    exists_congr fun K => and_congr_right fun _ => and_congr_right fun _ => ⟨fun t i j => t _ (d1 y m) j i, fun t F f i j => ?_⟩⟩
  · rw [show c.f j (B y) = s * c.f j (B x) from congrFun e j, show c.f i (B y) = s * c.f i (B x) from congrFun e i]
    ring
  · obtain ⟨r, abelianHeightsDef_526, e⟩ := d2 y F f
    rw [e Γ _ _ (c.form i), e Γ _ _ (c.form j), mul_div_mul_left _ _ (pow_ne_zero _ abelianHeightsDef_526)]
    exact t j i
theorem artin_galois_prop_lem_2850 (norm_sum_eq_lem_28 : MatrixLinearNs2598) (supp_coeff_eq_lem_16 : IsAbsIffPred12) (cr : IsInjExistsPred36) (S : WittSubspaceNs1120) (ar : SchemesCurvesGaloisNs D.L D.y₀ Γ) : IsArtinGaloisExistsPred90 D.L D.y₀ Γ := by
  have h := polynomial_rings_prop_lem_952 v ar
  refine ⟨?_, fun c => ?_⟩
  · obtain ⟨r, k, u, c, b⟩ := cr D Γ ar
    obtain ⟨B, -, d2, d3⟩ := supp_coeff_eq_lem_16 D
    choose f f1 f2 using fun i => (d3 Γ h.g1 k).2 _ (c.finrankDef_12 i).1.1 (c.finrankDef_12 i).2 (b i)
    have q : ∀ y F, IsFrame D.L D.y₀ y F → ConvexMeasureNs1122 (u y) fun i => f i F := fun y F t => let ⟨s, s0, e⟩ := d2 y F t
      ⟨_, pow_ne_zero k s0, funext fun i => (e Γ k _ (f1 i)).trans (congrArg _ (f2 i y t.1))⟩
    have n : ∀ y F, IsFrame D.L D.y₀ y F → (fun i => f i F) ≠ 0 := fun y F t => let ⟨_, s0, e⟩ := q y F t
      e ▸ smul_ne_zero s0 (c.ne y t.1)
    exact ⟨⟨r, k, f, f1, fun y F t => Function.ne_iff.1 (n y F t), fun x F y G t t' m => (c.sep x t.1 y t'.1 (matrix_linear_eq_lem_12252 (q x F t)
      (matrix_linear_eq_lem_12252 (matrix_linear_eq_lem_1584 (n x F t) (n y G t') m) (matrix_linear_eq_lem_3008 (q y G t'))))).imp fun _ ⟨a, _, i, j⟩ => ⟨a, i ▸ j⟩⟩⟩
  · obtain ⟨u, a, b⟩ := artin_galois_iff_lem_538 v supp_coeff_eq_lem_16 h.g1 c
    obtain ⟨s, t⟩ := matrix_linear_exists_lem_312 v norm_sum_eq_lem_28 ar a S
    unfold dim chains_2 Subvariety
    rw [h.e]
    exact ⟨s, fun T i d J j => have m := CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_subset_lem_24 ((h.snd v).1 T i).1 j
      (t J m (Nat.le_zero.1 ((h.matrix_linear_le_lem_1994 v i j).trans_eq d))).imp fun d w => (b s d J).2 ⟨m, w⟩⟩
omit v in
theorem abs_exists_lem_524 {y} (m : y ∈ D.X) : IsLeast {U | MatrixLinearNs622 D.L U y} (D.submoduleDef_14 y) := ⟨(L.matrix_linear_eq_lem_13516 m).2, fun _ a => matrix_linear_le_lem_1848 ⟨m, a⟩⟩

theorem all (fb : MvpolyPolyIdealStruct148) (sc : IsSchemesCurvesExistsPred36) (IsNormLePred22 : IsPolynomialRingsExistsPred364) (norm_sum_eq_lem_28 : MatrixLinearNs2598) (supp_coeff_eq_lem_16 : IsAbsIffPred12) (convexMeasureDef_320 : IsMatrixExistsPred116) (ms : IsCoreArithmeticLePred84) (cr : IsInjExistsPred36) (dg : IsArtinGaloisExistsPred578) (c2 : CoreArithmeticStruct154)
    (complexAnalyticDef_134 : IsCoreArithmeticExistsPred274) (zp : ZilberPink) (artinGaloisDef_132 : ∃ S, IsArtinGaloisEqPred1432 S) : IsDiscrEqPred := fun n L J Γ m ar => by
  obtain ⟨S, artinGaloisDef_132⟩ := artinGaloisDef_132
  have h := polynomial_rings_prop_lem_952 v (D := ⟨n, L, J, m⟩) ar
  refine ⟨(core_arithmetic_prop_lem_934 v zp h).1, (core_arithmetic_prop_lem_934 v zp h).2, matrix_linear_eq_lem_10776 v zp h, ncard_eq_lem v zp fb sc IsNormLePred22 norm_sum_eq_lem_28 supp_coeff_eq_lem_16 dg c2 complexAnalyticDef_134 S h.ar, artin_galois_prop_lem_2850 v norm_sum_eq_lem_28 supp_coeff_eq_lem_16 cr S h.ar,
    fun c s => ?_, fun c s => ?_⟩ <;> obtain ⟨u, a, b⟩ := artin_galois_iff_lem_538 v supp_coeff_eq_lem_16 h.g1 c
  · obtain ⟨e, t⟩ := galois_mem_lem_4 v norm_sum_eq_lem_28 h.ar a ms artinGaloisDef_132 s
    refine ⟨2 * e, fun d y w => ?_⟩
    obtain ⟨i, j⟩ := (b s d y).1 w
    have q := matrix_linear_exists_lem_382 (a.ne y i) j
    obtain ⟨γ, g, o⟩ := t d y i q
    have z := polynomial_rings_mem_lem_578 v.lv (h.g1 g) i
    obtain ⟨⟨l1, sqrtNormIntegralDef⟩, core_arithmetic_le_lem_1308⟩ := h.submodule_lt_lem v z
    refine ⟨γ, g, _, abs_exists_lem_524 z, MatrixLinearNs1450.mono o (combinatorics_graph_le_lem_2708 q e), (congrFun (congrFun (matrix_linear_mem_lem_198 (D := ⟨n, L, J, m⟩)) _) _).symm ▸
      ⟨⟨l1, (congrArg (· ∈ _) (matrix_linear_eq_lem_4446 γ y)).mp (h.core_arithmetic_eq_lem_90 ((h.snd v).1 _ l1).1 (inv_mem g) sqrtNormIntegralDef)⟩, fun T w =>
        core_arithmetic_le_lem_1308 ⟨w.1, h.core_arithmetic_eq_lem_90 ((h.snd v).1 T w.1).1 g w.2⟩⟩⟩
  · obtain ⟨e, t⟩ := prime_spectrum_ideal_norm_ideal_le_lem_2 v norm_sum_eq_lem_28 ms convexMeasureDef_320 artinGaloisDef_132 h.ar a s
    refine ⟨2 * e, fun d y U φ l p w w' => ?_⟩
    obtain ⟨i, j⟩ := (b s d y).1 w
    obtain ⟨i', j'⟩ := (b s d _).1 w'
    obtain rfl := l.unique (abs_exists_lem_524 i)
    exact (t d y i φ p i' (matrix_linear_exists_lem_382 (a.ne y i) j) (matrix_linear_exists_lem_382 (a.ne _ i') j')).imp fun N o =>
      ⟨o.1, o.2.1.trans (combinatorics_graph_le_lem_2708 (matrix_linear_exists_lem_382 (a.ne y i) j) e), o.2.2⟩

end PureShimura.MatrixLinearNs44

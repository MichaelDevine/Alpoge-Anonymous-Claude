import Proofs.PolynomialRings.MixedShimuraBoundsPolynomialRingsPred48
import Proofs.PolynomialRings.JConvexMeasureEq
import Proofs.MatrixLinear.MatrixLinearNs1036SumEq1106
import Proofs.MatrixLinear.MatrixLinearNs1450SubmoduleAbsMem
import Proofs.LinearRecurrence.CoreArithmeticNs2858DerivEq656
import Proofs.CoreArithmetic.KSumEq62
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearMem
import Proofs.CoreArithmetic.PMatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace MixedShimura.J
section
open PureShimura PureShimura.L MixedShimura.L CoreArithmeticNs3622 Matrix Polynomial
open PureShimura.MatrixLinearNs806.MatrixLinearNs1610 (tendstoDef_18 coreArithmeticDef_2656 mvpoly_poly_eq_lem_28 core_arithmetic_iff_lem_100 core_arithmetic_iff_lem_34 core_arithmetic_iff_lem_196 core_arithmetic_iff_lem_662 core_arithmetic_eq_lem_11070 core_arithmetic_iff_lem_994 core_arithmetic_iff_lem_788)
open PureShimura.MatrixLinearNs806.MatrixLinearNs1450 (mono propIndicator)
open OptimalSubvarieties (zmodDef_96 subsetEqualIndicator MatrixLinearNs1276)
open PureShimuraBounds.K (Sc absDef)
open PureShimuraBounds.ArtinGaloisNs2270 (coreArithmeticDef_2344)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def PolynomialRingsNs1156 (D : PolynomialRingsNs280) (C : ℕ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ U N, D.ArtinGaloisNs1668 U (arithmeticAction γ y) → D.SchemesCurvesNs30 U N → MatrixLinearNs806.MatrixLinearNs1724 U (C * N ^ 2)
theorem artin_galois_mem_lem_1260 {D : PolynomialRingsNs280} {b c : ℕ} (h : PureShimuraBounds.IsArtinGaloisExistsPred506 D b) (k : PureShimuraBounds.MatrixLinearNs1524 D b c) : PolynomialRingsNs1156 D c := fun y m => (h y m).imp fun _ u =>
  ⟨u.1, fun U N o d => by
    obtain ⟨v, p⟩ := MatrixLinearNs806.submodule_exists_lem_24 d
    refine MatrixLinearNs806.MatrixLinearNs160.computable_le_lem_16 p o fun i => Submodule.subset_span ⟨(p.2 _).1, _, rfl, fun j => ?_⟩
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact_mod_cast k U _ N v u.2 o p j i⟩
def CombinatoricsGraphGenNs {E E₂ : PolynomialRingsNs280} (e : Fin E.n ⊕ Fin E.n ≃ Fin E₂.n) (c : ℕ) : Prop := ∀ (N : ℕ) y y', CoreArithmeticNs1070 E N y y' → ∃ G, E₂.ConvexMeasureNs1540 G (tendstoDef_18 e y' y) ∧
  (∃ N' ≤ (N + 2) ^ c, E₂.SchemesCurvesNs30 G N') ∧ ∀ w, E₂.ConvexMeasureNs1540 G (tendstoDef_18 e y' w) → w ∈ E.submoduleAbsDef (E.submoduleDef_14 y) y
theorem matrix_linear_exists_lem_212 (𝔰 : Sc) {E E₂ : PolynomialRingsNs280} {e : Fin E.n ⊕ Fin E.n ≃ Fin E₂.n} (q : MatrixLinearNs806.MatrixLinearStruct24 e) (x : CoreArithmeticStruct38) {c a b : ℕ} (R : PolynomialRingsNs1156 E c) (ha : coreArithmeticDef_2344 E a)
    (hb : coreArithmeticDef_2344 E₂ b) (core_arithmetic_le_lem_4728 : PureShimuraBounds.K.CoreArithmeticNs1070 𝔰 c 5) (core_arithmetic_le_lem_2850 : PureShimuraBounds.K.CoreArithmeticNs1070 𝔰 a 5) (core_arithmetic_le_lem_3670 : PureShimuraBounds.K.CoreArithmeticNs1070 𝔰 b 5) : ∃ k, PureShimuraBounds.K.CoreArithmeticNs1070 𝔰 k 12 ∧ CombinatoricsGraphGenNs e k := by
  obtain ⟨k, core_arithmetic_le_lem_3792, hk⟩ : ∃ k, PureShimuraBounds.K.CoreArithmeticNs1070 𝔰 k 12 ∧ ∀ N : ℕ, ((c * N ^ 2 + 2) ^ a + c * N ^ 2 + 2) ^ b ≤ (N + 2) ^ k :=
    ⟨((c * 2 ^ 2 + 2) ^ a + c * 2 ^ 2 + 2) ^ b, ⟨absDef 𝔰 _ _⟩, fun N => by
      have := (PureShimuraBounds.CoreArithmeticNs2858.deriv_eq_lem_656 (((C c * .X ^ 2 + 2) ^ a + C c * .X ^ 2 + 2) ^ b) N).le
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at this
      exact this⟩
  refine ⟨k, core_arithmetic_le_lem_3792, ?_⟩
  rintro N y _ ⟨U, n, ⟨o, -⟩, hm, d, nN, η, hη, v, m, rfl⟩
  obtain ⟨γ, hγ, r⟩ := R y o.1
  have g := (((x.lv E 3).1 γ).1 hγ).1
  obtain ⟨o', t, -⟩ := WittSubspaceNs26.mvpoly_poly_eq_lem_4 x.lv x.complex_analytic_eq_lem_634 g o
  have s1 := mono (Y := c * N ^ 2) (r _ n o' (WittSubspaceNs26.matrix_linear_eq_lem_7278 g d)) (by gcongr; exact_mod_cast nN)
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
variable {g r : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r}
theorem matrix_linear_mem_lem_200 (𝔰 : Sc) (a : CoreArithmeticStruct268) (l1 : IsFinrankIffPred4) (IsMatrixSumEqPred2 : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲) (x : CoreArithmeticStruct38) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) {B₂ : CoreArithmeticNs3622 (g + g)}
    {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : MatrixLinearNs806.MatrixLinearStruct24 e) {E₂ : PolynomialRingsNs280} {e₂ : Fin B.E.n ⊕ Fin B.E.n ≃ Fin E₂.n} {c c' N₀ : ℕ} (hc : CombinatoricsGraphGenNs e₂ c)
    (absDef_436 : MixedShimuraBounds.IsPolynomialRingsPropPred48 r B B B₂ e e₂ c') (linear_recurrence_exists_of_matrix_lem_4 : OptimalSubvarieties.MatrixLinearNs1724 𝔲 N₀) (core_arithmetic_le_lem_4728 : PureShimuraBounds.K.CoreArithmeticNs1070 𝔰 c 12) (core_arithmetic_le_lem_2850 : PureShimuraBounds.K.CoreArithmeticNs1070 𝔰 c' 3) (core_arithmetic_le_lem_3670 : PureShimuraBounds.K.CoreArithmeticNs1070 𝔰 N₀ 0) :
    ∃ k : ℕ, PureShimuraBounds.K.CoreArithmeticNs1070 𝔰 k 17 ∧ ∀ (N : ℕ), ∀ s ∈ B.X r, ∀ p ∈ B.X r, OptimalSubvarieties.MatrixLinearNs1842.IsCoreArithmeticExistsPred424 𝔲 N s.1 p.1 → CoreArithmeticNs1070 B.E N (B.IsMatrixLinearLePred p) (B.IsMatrixLinearLePred s) →
      ∀ z ∈ submoduleAbsDef (subsetEqualIndicator g 𝔲, ⊥) p, ∀ γ₁ γ, MatrixLinearNs1276 γ₁ → MatrixLinearNs1276 γ → ∀ δ₁ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3,
        IsMatrixLinearExistsPred64 e 𝔲 (matrix_linear_eq_lem_120 γ₁ δ₁ s) ((N + 2) ^ k) (matrix_linear_eq_lem_120 γ δ z) := by
  have artinGaloisDef_260 := OptimalSubvarieties.MatrixLinearNs1036.matrix_linear_iff_lem_316 (g := g) a.G a.l IsMatrixSumEqPred2 linear_recurrence_exists_of_matrix_lem_4 g r
  obtain ⟨k, core_arithmetic_le_lem_3792, hk⟩ : ∃ k, PureShimuraBounds.K.CoreArithmeticNs1070 𝔰 k 17 ∧ ∀ N : ℕ, ((N + 2) ^ c + 2) ^ c' + (N + N₀) ≤ (N + 2) ^ k :=
    ⟨((2 + 2) ^ c + 2) ^ c' + (2 + N₀), ⟨absDef 𝔰 _ _⟩, fun N => by
      simpa only [eval_add, eval_pow, eval_C, eval_X, eval_ofNat] using (PureShimuraBounds.CoreArithmeticNs2858.deriv_eq_lem_656 (((.X + 2) ^ c + 2) ^ c' + (.X + C N₀)) N).le⟩
  refine ⟨k, core_arithmetic_le_lem_3792, ?_⟩
  rintro N s hs p hp ⟨𝔮, n, nN, a1, a2, a3⟩ tac_step z hz γ₁ γ i₁ i δ₁ d₁ δ d
  obtain ⟨G, g1, ⟨n', g2, coreArithmeticDef_2204⟩, artin_galois_eq_lem_10278⟩ := hc N _ _ tac_step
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
end

open PureShimura MixedShimura.L CoreArithmeticNs3622 MvPolynomial
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open OptimalSubvarieties (MatrixLinearNs1276 artin_galois_eq_zero_of_mvpoly_poly_lem_26)
open OptimalSubvarieties.N (mvpoly_poly_eq_lem_74)
open CoreArithmeticNs1418 (PolynomialRingsNs232 PolynomialRingsNs2300)
theorem mvpoly_poly_iff_lem_170 {α κ α' κ' : Type} {u : α' → MvPolynomial α ℂ} {w : κ' → MvPolynomial κ ℂ} {n k : ℕ} (hu : ∀ i, (u i).IsHomogeneous n)
    (hw : ∀ j, (w j).IsHomogeneous 1) {P : MvPolynomial (α' × κ') ℂ} (hP : P.IsHomogeneous k) : ∃ f : α × κ → MvPolynomial (α × κ) ℂ,
      (∀ c, (f c).IsHomogeneous ((n + 1) * k)) ∧ ∀ x y x' y', x ≠ 0 → y ≠ 0 → ConvexMeasureNs1122 (fun i => eval x (u i)) x' → ConvexMeasureNs1122 (fun j => eval y (w j)) y' →
        ((∀ c, eval (fun i => x i.1 * y i.2) (f c) = 0) ↔ eval (fun i => x' i.1 * y' i.2) P = 0) := by
  refine ⟨fun c => aeval (fun i => rename (·, c.2) (u i.1) * rename (Prod.mk c.1) (w i.2)) P,
    fun c => hP.aeval _ fun i => (hu _).rename_isHomogeneous.mul (hw _).rename_isHomogeneous, ?_⟩
  rintro x y _ _ x0 sumDef_200 ⟨s, s0, rfl⟩ ⟨t, t0, rfl⟩
  have e1 : ∀ c : α × κ, eval (fun i : α × κ => x i.1 * y i.2) (aeval (fun i => rename (·, c.2) (u i.1) * rename (Prod.mk c.1) (w i.2)) P) =
      (y c.2 ^ n * x c.1) ^ k * eval (fun i : α' × κ' => eval x (u i.1) * eval y (w i.2)) P := fun c => by
    rw [← artin_galois_eq_zero_of_mvpoly_poly_lem_26 hP]
    refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (eval · P) (funext fun i => ?_))
    change eval (fun i : α × κ => x i.1 * y i.2) _ = _
    rw [map_mul, eval_rename, eval_rename, show (fun i : α × κ => x i.1 * y i.2) ∘ (·, c.2) = y c.2 • x from funext fun _ => mul_comm _ _,
      show (fun i : α × κ => x i.1 * y i.2) ∘ Prod.mk c.1 = x c.1 • y from rfl, artin_galois_eq_zero_of_mvpoly_poly_lem_26 (hu _), artin_galois_eq_zero_of_mvpoly_poly_lem_26 (hw _), Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : eval (fun i : α' × κ' => (s • fun i => eval x (u i)) i.1 * (t • fun j => eval y (w j)) i.2) P =
      (s * t) ^ k * eval (fun i : α' × κ' => eval x (u i.1) * eval y (w i.2)) P := by
    rw [← artin_galois_eq_zero_of_mvpoly_poly_lem_26 hP]
    exact congrArg (eval · P) (funext fun i => mul_mul_mul_comm s (eval x (u i.1)) t (eval y (w i.2)))
  obtain ⟨⟨i, IsMvpolyPolyMvpolyLePred2⟩, j, yj⟩ := And.intro (Function.ne_iff.1 x0) (Function.ne_iff.1 sumDef_200)
  rw [e2]
  simp only [e1]
  exact ⟨fun h => by rw [(mul_eq_zero.1 (h (i, j))).resolve_left (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ yj) IsMvpolyPolyMvpolyLePred2)), mul_zero],
    fun h c => by rw [(mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (mul_ne_zero s0 t0)), mul_zero]⟩
variable {g r M : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r}
theorem mvpoly_poly_mem_of_deg_lem (Y : OptimalSubvarieties.B.CoreArithmeticNs104) (hM : 0 < M) (h2 : 2 ∣ M) (D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) {n : ℕ} (d : ∀ i, (D.α i).degree = n) {γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r)}
    (h : MatrixLinearNs1276 γ) : ∃ u : Fin D.n → MvPolynomial (OptimalSubvarieties.tensorLiouvilleDef_74 g r M) ℂ, (∀ i, (u i).IsHomogeneous n) ∧
      ∀ T ∈ OptimalSubvarieties.absDef_574 g r, ConvexMeasureNs1122 (fun i => eval (OptimalSubvarieties.co M T) (u i)) (D.θ (MatrixLinearNs2372.arithmeticAction γ.1 T)) := by
  obtain ⟨π, m, H⟩ := Y.combinatorics_graph_ne_zero_lem_286 hM h2 h
  refine ⟨fun i => aeval (fun k => C (MatrixLinearNs2372.ex (m (k.1, π.symm k.2) / (4 * M))) * X (k.1, π.symm k.2)) (monomial (D.α i) (1 : ℂ)),
    fun i => by simpa only [one_mul] using (isHomogeneous_monomial (1 : ℂ) (d i)).aeval _ fun k => isHomogeneous_C_mul_X _ _, fun T hT => ?_⟩
  obtain ⟨s, s0, e⟩ := H T hT
  refine ⟨s ^ n, pow_ne_zero _ s0, funext fun i => ?_⟩
  have e' : OptimalSubvarieties.co M (MatrixLinearNs2372.arithmeticAction γ.1 T) = s • fun k => eval (OptimalSubvarieties.co M T) (C (MatrixLinearNs2372.ex (m (k.1, π.symm k.2) / (4 * M))) * X (k.1, π.symm k.2)) :=
    funext fun k => by
      have := e (k.1, π.symm k.2)
      simp only [Equiv.apply_symm_apply] at this
      refine this.trans ?_
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, eval_C, eval_X, mul_assoc]
  rw [← OptimalSubvarieties.MatrixLinearNs1036.sum_eq_lem_1106, e']
  exact (artin_galois_eq_zero_of_mvpoly_poly_lem_26 (isHomogeneous_monomial (1 : ℂ) (d i)) _ _).trans (congrArg (s ^ n * ·) (eval₂Hom_bind₁ _ _ _ _).symm)
theorem mvpoly_poly_mem_lem_314 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (h_step_hyp_5834 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) {D : PolynomialRingsNs280} {k m : ℕ} {θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin m → ℂ} (bs : MatrixLinearNs826.ComplexAnalyticNs18 M k θ) {δ : matrixLinearDef_768 D.n}
    (h : PureShimura.IsMatrixLinearEqPred634 D.L D.y₀ δ) : ∃ w : Fin m → MvPolynomial (Fin m) ℂ, (∀ j, (w j).IsHomogeneous 1) ∧
      ∀ y ∈ D.X, ConvexMeasureNs1122 (fun j => eval (θ y) (w j)) (θ (arithmeticAction δ y)) := by
  choose w abelianHeightsDef_260 complexAnalyticDef_38 using fun j => bs.2.2.2.2 1 (CombinatoricsGraphNs1064.idealIdealDef D δ k (θ · j)) (by rw [mul_one]; exact ((h_step_hyp_5834 D).2.2 δ k _ h).2.1 M (bs.2.2.1 j))
  refine ⟨w, abelianHeightsDef_260, fun y m => ⟨_, pow_ne_zero k (CombinatoricsGraphNs1064.P.schemesCurvesDef_654 cn h m).1, funext fun j => ?_⟩⟩
  rw [Pi.smul_apply, smul_eq_mul, ← complexAnalyticDef_38 j y m, CombinatoricsGraphNs1064.idealIdealDef, mul_div_cancel₀ _ (pow_ne_zero k (CombinatoricsGraphNs1064.P.schemesCurvesDef_654 cn h m).1)]
theorem mvpoly_poly_lt_lem_14 (a : CoreArithmeticStruct268) (x₀ : CoreArithmeticStruct38) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (h_step_hyp_5834 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (hM : 0 < M) (h2 : 2 ∣ M) {𝒯} (coreArithmeticDef_2492 : OptimalSubvarieties.DetStruct g r M 𝒯)
    (D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) {k₀ m R d : ℕ} {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → Fin m → ℂ} (bs : MatrixLinearNs826.ComplexAnalyticNs18 M k₀ θ) (d1 : ∀ i, (D.α i).degree ≤ R) {V}
    (hV : PolynomialRingsNs2300 (B.X r) (artin_galois_exists_lem_240 D.θ θ) Set.univ R V) (d2 : 4 * M ≤ d) (d3 : (R + 1) * R ≤ d) (γ) (i : MatrixLinearNs1276 γ) (δ) (j : δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3)
    (Z : OptimalSubvarieties.CoreArithmeticStepNs2 g r M 𝔲) (core_arithmetic_le_lem_3474 : ∀ i, (Z.β' i).degree = 4 * M) : ∃ (β : Type) (f : β → MvPolynomial (OptimalSubvarieties.tensorLiouvilleDef_74 g r M × Fin m) ℂ),
      (∀ k, PolynomialRingsNs232 Set.univ d (f k)) ∧ ∀ z ∈ B.X r, (∀ k, eval (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ z) (f k) = 0) ↔ z ∈ matrix_linear_eq_lem_120 γ δ '' V ∧ z.1 ∈ Z.Z := by
  obtain ⟨𝒢, h1, rfl⟩ := hV
  obtain ⟨n, n1, polynomial_rings_not_lem_24⟩ : ∃ n ≤ R, ∀ i, (D.α i).degree = n := by
    rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
    exacts [⟨0, R.zero_le, isEmptyElim⟩, ⟨_, d1 i, fun j => (D.hom j i).1⟩]
  choose k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using fun P : 𝒢 => (h1 P.1 P.2).1
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := mvpoly_poly_mem_of_deg_lem (OptimalSubvarieties.MatrixLinearNs1036.val_iff_lem_12 a.G a.l a.b) hM h2 D polynomial_rings_not_lem_24 (OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l i)
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := mvpoly_poly_mem_lem_314 x₀.cone h_step_hyp_5834 bs (((x₀.lv B.D 3).1 _).1 (inv_mem j)).1
  choose f f1 f2 using fun P : 𝒢 => mvpoly_poly_iff_lem_170 u1 abelianHeightsDef_260 (linear_recurrence_eq_lem_500 P)
  have IsWittSubspaceLtPred50 := fun n => (isHomogeneous_monomial (1 : ℂ) (Z.deg n)).sub (isHomogeneous_monomial 1 rfl)
  refine ⟨_, Sum.elim (fun c : 𝒢 × _ => f c.1 c.2) fun c : _ × Fin m => rename (·, c.2) (monomial (Z.β c.1) 1 - monomial (Z.β' c.1) 1),
    ?_, fun z h => ?_⟩
  · rintro (c | c)
    exacts [⟨⟨_, (Nat.mul_le_mul (Nat.succ_le_succ n1) (linear_recurrence_eq_lem_486 c.1)).trans d3, f1 _ _⟩, fun _ => trivial⟩,
      ⟨⟨_, (core_arithmetic_le_lem_3474 c.1).trans_le d2, (IsWittSubspaceLtPred50 c.1).rename_isHomogeneous⟩, fun _ => trivial⟩]
  obtain ⟨h_step_hyp_59978, hb, -⟩ := bs.1
  have e := norm_exists_lem_180 a (OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l i) δ⁻¹ h
  rw [inv_inv, inv_inv] at e
  have linear_recurrence_eq_lem_228 : ∀ P, (∀ c, eval (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ z) (f P c) = 0) ↔ eval (artin_galois_exists_lem_240 D.θ θ (matrix_linear_eq_lem_120 γ⁻¹ δ⁻¹ z)) P.1 = 0 := fun P => f2 P _ _ _ _
    (let ⟨_, v⟩ := (coreArithmeticDef_2492.off _ h.1).2 none; Function.ne_iff.2 ⟨_, v⟩) (hb.model.ne _ h.2) (core_arithmetic_eq_lem_20322 _ h.1) (complexAnalyticDef_38 _ h.2)
  have h_eventually_hyp_96 : ∀ j, artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ z ∘ (·, j) = θ z.2 j • OptimalSubvarieties.co M z.1 := fun j => funext fun _ => mul_comm _ _
  obtain ⟨j₀, h_val_hyp_172⟩ := Function.ne_iff.1 (hb.model.ne _ h.2)
  refine Sum.forall.trans (and_congr (Prod.forall.trans ((forall_congr' linear_recurrence_eq_lem_228).trans ⟨fun v => ⟨_, ⟨(artin_galois_mem_lem_78 poly_exists_lem_24 l1 D.symm (OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l i)
    (inv_mem j) h).1, fun P c => v ⟨P, c⟩⟩, e⟩, ?_⟩)) ⟨fun v => ⟨h.1, funext fun n => ?_⟩, fun v c => ?_⟩)
  · rintro ⟨z', v, rfl⟩ P
    rw [norm_exists_lem_180 a i δ v.1]
    exact v.2 P.1 P.2
  · have := v (n, j₀)
    rw [Sum.elim_inr, eval_rename, h_eventually_hyp_96, artin_galois_eq_zero_of_mvpoly_poly_lem_26 (IsWittSubspaceLtPred50 _), map_sub, ← mvpoly_poly_eq_lem_74, ← mvpoly_poly_eq_lem_74] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ h_val_hyp_172))
  · rw [Sum.elim_inr, eval_rename, h_eventually_hyp_96, artin_galois_eq_zero_of_mvpoly_poly_lem_26 (IsWittSubspaceLtPred50 _), map_sub, ← mvpoly_poly_eq_lem_74, ← mvpoly_poly_eq_lem_74, v.2, sub_self, mul_zero]
end MixedShimura.J

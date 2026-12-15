import Proofs.PolynomialRings.CoreArithmeticNs1984PolynomialRingsNs2168
import Proofs.CoreArithmetic.MatrixLinearNs1452MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs1984
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402 PolynomialRingsNs280 IsLocalRing
open Ideal (mem_span_singleton)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Lie (MatrixLinearNs34)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)

theorem det_coprime_eq_lem : MatrixLinearStruct116 fun p _ _ H _ _ _ => ∀ (A : Type) [CommRing A], MatrixLinearNs1720 p A → MatrixLinearNs1452.ArtinGaloisNs636 H A := fun _ _ H s =>
  ⟨(matrix_linear_mem_lem_2370 H.L ℤ).det.natAbs + 3, by omega, fun _ p _ hp c _ A _ P => s.tac_step_4 le_rfl (by
    obtain ⟨u, v, e⟩ : IsCoprime (p : A) _ := Nat.Coprime.cast (hp.coprime_iff_not_dvd.2 fun d => (hp.dvd_factorial.1 d).not_gt c)
    exact isUnit_of_mul_isUnit_right (schemes_curves_eq_lem_1380 P.2 isUnit_one (b := v * _) ⟨-u, by linear_combination e⟩))⟩
section
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {A W : Type} [CommRing A] [CommRing W] {σ : W →+* W} {g g' : CoreArithmeticNs1920 n W}
theorem matrix_mem_lem_22 (h : g ∈ PolynomialRingsNs1530 H μ σ) (h' : g' ∈ PolynomialRingsNs1530 H μ σ) : g * g' ∈ PolynomialRingsNs1530 H μ σ := ⟨mul_mem h.1 h'.1, by rw [Matrix.map_mul, h.2, h'.2]⟩
theorem matrix_linear_mem_lem_180 (h : IsSchemesCurvesMemPred4 H g) (h' : IsSchemesCurvesMemPred4 H g') : IsSchemesCurvesMemPred4 H (g * g') :=
  ⟨(linear_recurrence_eq_lem_954 (polynomial_rings_exists_lem_10 h.1) (polynomial_rings_exists_lem_10 h'.1)).1, fun F _ f => by rw [Matrix.map_mul]; exact mul_mem (h.2 F f) (h'.2 F f)⟩
theorem matrix_linear_le_lem_780 (h : IsSchemesCurvesMemPred4 H g) (z : W →+* A) : IsSchemesCurvesMemPred4 H (g.map z) := ⟨(polynomial_rings_prop_lem_392 (polynomial_rings_exists_lem_10 h.1) z).1, fun F _ f => h.2 F (f.comp z)⟩
variable (γ : MatrixLinearNs1452.ArtinGaloisNs636 H W) (h : g ∈ PolynomialRingsNs1530 H μ σ)
include γ h
theorem core_arithmetic_mem_lem_352 : IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) g := ⟨γ.matrix_linear_prop_lem_1686 h.1, fun i j => not_imp_comm.1 ((γ.matrix_linear_le_lem_1216 h.1).2 i j)⟩
theorem core_arithmetic_mem_lem_1032 : g⁻¹ ∈ PolynomialRingsNs1530 H μ σ := let ⟨_, a, e, _⟩ := γ.matrix_linear_exists_lem_162 h.1
  ⟨inv_eq_right_inv e ▸ a, by rw [sum_iff_lem_76 (det_eq_of_matrix_lem_126 (core_arithmetic_mem_lem_352 γ h)), h.2]⟩
theorem prime_eq_lem_78 : IsSchemesCurvesMemPred4 H g := ⟨γ.matrix_linear_prop_lem_1686 h.1, fun _ _ f => MatrixLinearNs1452.matrix_surj_le_lem f γ.two (MatrixLinearNs1452.matrix_linear_le_lem_906 le_top h.1)⟩
end

variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] (e : ConvexMeasureNs1330 D 𝒞 p)
def ArtinGaloisNs1958 {Q : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime], ConvexMeasureNs1330 D C p → ℕ → Prop} (_ : IsPrimePrimeExistsPred Q) : Prop := ∃ c, Q e c
structure PolynomialRingsNs2228 : Prop where
  coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22
  sum_eq_lem_1098 : IsAbsSumLePred38
  sumZmodDef_10 : IsIdealPrimeAbsExistsPred2
  el : IsIdealExistsPred70
  eps : SumStruct6
  witt_subspace_eq_lem_800 : IsCoreArithmeticExistsPred112
  polynomial_rings_eq_lem_3320 : IsSchemesCurvesIffPred44
  nb : ConvexMeasureNs918
  span : IsSubmoduleAbsProdEventuallyPred
structure WittSubspaceNs754 (𝔥 : PolynomialRingsNs2228) : Prop where
  h3 : 3 < p
  tac_step_4 : MatrixLinearNs1452.ArtinGaloisNs636 e.H e.W
  fb : ArtinGaloisNs1958 e (toE (toP PureShimura.SchemesCurvesNs588.matrix_norm_sum_eq_lem))
  witt_subspace_eq_lem_800 : ArtinGaloisNs1958 e 𝔥.witt_subspace_eq_lem_800
  polynomial_rings_eq_lem_3320 : ArtinGaloisNs1958 e (toE (toP 𝔥.polynomial_rings_eq_lem_3320))
  nb : ArtinGaloisNs1958 e 𝔥.nb
  span : ArtinGaloisNs1958 e 𝔥.span
theorem mvpolyPolyDef_32 (𝔥 : PolynomialRingsNs2228) : IsPrimePrimeExistsPred fun e _ => WittSubspaceNs754 e 𝔥 :=
  schemes_curves_eq_lem_2998 (toE (toP det_coprime_eq_lem)) <| schemes_curves_eq_lem_2998 (toE (toP PureShimura.SchemesCurvesNs588.matrix_norm_sum_eq_lem)) <| schemes_curves_eq_lem_2998 𝔥.witt_subspace_eq_lem_800 <| schemes_curves_eq_lem_2998 (toE (toP 𝔥.polynomial_rings_eq_lem_3320)) <| schemes_curves_eq_lem_2998 𝔥.nb <| schemes_curves_eq_lem_2998 𝔥.span <|
    abelianHeightsDef_230 fun _ _ p _ e _ h3 _ a _ b _ c _ d _ f _ g => ⟨h3, g _ (𝔥.coeff_nat_deg_sum_iff_lem.2 p e.toLoc).2.1, ⟨0, f⟩, ⟨0, d⟩, ⟨0, c⟩, ⟨0, b⟩, ⟨0, a⟩⟩
structure CoreArithmeticNs2996 (k : ℕ) where
  M : ℕ
  matrixDef_390 : M.Coprime p
  a : CoreArithmeticNs3552 e (3 * M)
  ha : a ∈ e.𝒜 (3 * M)
  U : mvpolyPolySuppDef_14 e
  φ : a.R →+* a.R
  I : matrixLinearDef_1556 a U φ k
  mvpoly_poly_le_of_submodule_lem : CoreArithmeticNs3762.Lift a φ
  nb : CoreArithmeticNs1070 a U I.x
variable {e} {k : ℕ} {J J' : CoreArithmeticNs2996 e k} {z : J.U.S →+* e.W} {z' : J'.U.S →+* e.W} {α β : CoreArithmeticNs1920 D.n ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {E E' E₀ : ArtinGaloisNs1316 e}
  {g g' c h s : ArtinGaloisNs1350 e} {𝔥 : PolynomialRingsNs2228}
abbrev CoreArithmeticNs2996.ArtinGaloisNs2186 (J : CoreArithmeticNs2996 e k) (z : J.U.S →+* e.W) := J.a.ArtinGaloisNs2186 ((e.ι.comp z).comp J.I.x)
theorem CoreArithmeticNs2996.subsetEqualIndicator (J : CoreArithmeticNs2996 e k) (z : J.U.S →+* e.W) : IsUnit (J.I.e.map z).det := core_arithmetic_le_lem_1128 (matrix_linear_le_lem_780 J.I.fr.1 z).1.1
theorem matrix_mem_lem_186 (u : mvpolyPolyDef_574 e g = mvpolyPolyDef_574 e g') : g = g' := Matrix.map_injective (Subtype.val_injective.comp (inj_eq_lem_368 e.toLoc)) u
theorem matrix_eq_lem_820 : mvpolyPolyDef_574 e (1 : ArtinGaloisNs1350 e) = 1 := map_one (e.w.V.subtype.comp e.ι).mapMatrix
theorem core_arithmetic_mem_lem_1090 : CoreArithmeticNs170 D p α → CoreArithmeticNs170 D p β → CoreArithmeticNs170 D p (α * β) := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.mul_left c, complex_analytic_prop_lem_10 b d⟩
theorem core_arithmetic_eq_lem_3408 : CoreArithmeticNs170 D p α → CoreArithmeticNs170 D p α⁻¹ := fun ⟨_, a, b⟩ => ⟨_, a, core_arithmetic_eq_lem_25606 b⟩
theorem artin_galois_ne_zero_lem_134 (h : ArtinGaloisNs3002 D D 1 α) : CoreArithmeticNs170 D p α := ⟨1, Nat.coprime_one_left p, h⟩
theorem core_arithmetic_iff_lem_72 : z ∈ towerBound J.I E₀ ↔ z ∈ J.U.CoreArithmeticStepNs2 ∧ ConvexMeasureGenNs J.U (IsAbsExistsPred258 J.I E₀ 1) z :=
  and_congr_right' (forall_congr' fun _ => imp_congr_left ⟨fun h z _ o => h z o, fun h z o => h z o.1 o⟩)
theorem polynomial_rings_iff_of_det_abs_lem : g ∈ CoreArithmeticNs1650 e k E₀ ↔ g ∈ PolynomialRingsNs1530 e.H e.μ e.artinGaloisDef_1360 ∧ ∀ J : CoreArithmeticNs2996 e k, ∀ z ∈ IsAbsExistsPred258 J.I E₀ g, ConvexMeasureGenNs J.U (IsAbsExistsPred258 J.I E₀ 1) z :=
  and_congr_right' ⟨fun h J _ o => (core_arithmetic_iff_lem_72.1 (h _ J.matrixDef_390 _ J.ha _ _ J.I J.mvpoly_poly_le_of_submodule_lem J.nb o)).2, fun h M c a m U φ I l n z o =>
    (core_arithmetic_iff_lem_72 (J := ⟨M, c, a, m, U, φ, I, l, n⟩)).2 ⟨o.1, h ⟨M, c, a, m, U, φ, I, l, n⟩ z o⟩⟩

namespace WittSubspaceNs754
variable (κ : WittSubspaceNs754 e 𝔥) {A : Type} [CommRing A] {φ : A →+* A}
include κ
theorem convexMeasureDef_8 : SchemesCurvesNs410 p e.W := core_arithmetic_eq_lem_20546 𝔥.coeff_nat_deg_sum_iff_lem e.toLoc
theorem mvpoly_poly_le_of_submodule_lem : Lift p e.artinGaloisDef_1360 := (𝔥.coeff_nat_deg_sum_iff_lem.2 p e.toLoc).2.2.2.1
theorem core_arithmetic_eq_lem_192 : p ≠ 2 := by have := κ.h3; omega
theorem IsAnalyticLtPred (J : CoreArithmeticNs2996 e k) : (e.complex_analytic_eq_lem_4 J.a J.φ).ConvexMeasureSitesNs2 p e.H e.μ ⊤ := let ⟨_, h⟩ := κ.witt_subspace_eq_lem_800; ((h _ _ J.ha).2 _ J.mvpoly_poly_le_of_submodule_lem).1
variable (P : MatrixLinearNs1720 p A) (l : Lift p φ)
include P l
theorem ex {R : Type} [CommRing R] {a : CoreArithmeticNs812 e.s.N e.s.m R} (o : a.ConvexMeasureSitesNs2 p e.H e.μ ⊤) (x : R →+* A) :
    (∃ G, CoreArithmeticNs2796 p e.H a φ x G) ∧ ∀ G, CoreArithmeticNs2796 p e.H a φ x G → coreArithmeticDef_382 p e.H e.μ ⊤ G :=
  let ⟨_, h⟩ := κ.fb
  (h _ _ a o A φ x P l).imp (·.exists) fun h G b => (h G b).1
variable {v : J.U.S →+* A} {G G' ε : CoreArithmeticNs1920 e.s.N A} (b : CoreArithmeticNs2796 p e.H (e.complex_analytic_eq_lem_4 J.a J.φ) φ (v.comp J.I.x) G) (u : IsUnit ε) (f : CoreArithmeticNs3732 e.H e.μ ε)
  (t : ConvexMeasureNs1308 p e.H e.μ k G') (o : ConvexMeasureCellNs6 φ G G' ε)
include b u f t o
theorem polynomialRingsDef_124 : ConvexMeasureCellNs6 φ G (J.I.c.G.map v) (J.I.e.map v) :=
  let ⟨_, h⟩ := κ.polynomial_rings_eq_lem_3320
  polynomial_rings_prop_lem_2042 κ.convexMeasureDef_8.1 P κ.core_arithmetic_eq_lem_192 (κ.IsAnalyticLtPred J) J.I b ((((h _ _ _ (κ.IsAnalyticLtPred J) _ rfl _ J.U κ.convexMeasureDef_8 κ.mvpoly_poly_le_of_submodule_lem).2 k J.I).2 A φ v G P l b).1 (schemes_curves_exists_lem_158 u f (polynomial_rings_eq_lem_2450 t) o))
theorem polynomial_rings_eq_lem_3886 (q : (polynomial_rings_eq_lem_4420 p A).IsPrime) : ∃ x : CoreArithmeticNs1920 _ (ZMod (p ^ k)), LinearRecurrenceNatNs8 p k (J.I.e.map v) (matrixMatrixDef_208 A x * ε) :=
  (convex_measure_eq_lem_4656 κ.convexMeasureDef_8.1 P l (core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658) q t (matrix_eq_lem_1314 v J.I.ok.2.2) (matrix_linear_le_lem_816 (IsCoreArithmeticEqPred1214 J.I.fr.2.1 v) (det_eq_lem f (core_arithmetic_le_lem_1128 u)))
    (matrix_eq_lem_252 (matrix_eq_lem_2564 u o) (κ.polynomialRingsDef_124 P l b u f t o))).imp fun _ h =>
      polynomial_rings_eq_lem_6474 (polynomial_rings_eq_lem_4762 (nonsing_inv_mul_cancel_right _ _ (core_arithmetic_le_lem_1128 u)).symm) (polynomial_rings_eq_lem_4968 ε h)
omit P l b u f t o

theorem trans (s : z ∈ J.U.CoreArithmeticStepNs2) (s' : z' ∈ J'.U.CoreArithmeticStepNs2) (hβ : CoreArithmeticNs170 D p β) (on : J.ArtinGaloisNs2186 z y E) (val_fld_6358 : J'.ArtinGaloisNs2186 z' (mvpoly_poly_eq_lem_4 β y) E')
    (hc : E' * coeff_deg_sum_mem_lem β = mvpolyPolyDef_574 e c * E) (hh : LinearRecurrenceNatNs8 p k (J'.I.e.map z' * c) (h * J.I.e.map z)) (hg : LinearRecurrenceNatNs8 p k (h * g) g')
    (L : ArtinGaloisNs1516 J.U (IsAbsExistsPred258 J.I E₀ g) z) : ArtinGaloisNs1516 J'.U (IsAbsExistsPred258 J'.I E₀ g') z' := by
  obtain ⟨_, sp⟩ := κ.span
  obtain ⟨_, n⟩ := κ.nb
  obtain ⟨_, coreArithmeticDef_926⟩ := κ.witt_subspace_eq_lem_800
  obtain ⟨_, cn⟩ := κ.polynomial_rings_eq_lem_3320
  obtain ⟨M, matrixDef_390, -, b, hb, η, g₁, η', g₂, E₁, T, π, ρ, x, w, ws, o, o', hπ, matrixLinearDef_510, h_step_hyp_25148, t1, t2, h_step_hyp_55690, h_step_hyp_14156, rfl, rfl, h_le_hyp_1852⟩ :=
    (sp _ J.matrixDef_390 _ J.ha _ J'.matrixDef_390 _ J'.ha).2 β _ _ _ _ y E E' z s z' s' hβ J.nb J'.nb on val_fld_6358 1 (Nat.coprime_one_left p)
  have nb : ∀ v : T.S →+* e.w.V, v.comp T.j = e.ι → ∃ y E, b.ArtinGaloisNs2186 (v.comp x) y E := fun v j => b.ex _ _ _ _ h_le_hyp_1852 fun r d => by
    obtain ⟨t, u⟩ := ((n M matrixDef_390 b hb).1 r d).2 T.S T.j x T.pad matrixLinearDef_510
    exact (congrArg v u).symm.trans ((DFunLike.congr_fun j t).trans (congrArg e.ι ((DFunLike.congr_fun ws t).symm.trans (congrArg w u))))
  obtain ⟨-, ⟨u1, -⟩, f1, -, c1, -⟩ := (sp M matrixDef_390 b hb _ J.matrixDef_390 _ J.ha).1 η g₁ 1 ⟨T.S, T.j, x ∘ b.t, T.pad, t2⟩ x (artin_galois_ne_zero_lem_134 complex_analytic_ne_zero_lem_18) o ⟨fun _ => rfl, nb⟩
  obtain ⟨-, ⟨core_arithmetic_eq_lem_20322, -⟩, f2, -, c2, -⟩ := (sp M matrixDef_390 b hb _ J'.matrixDef_390 _ J'.ha).1 η' g₂ β ⟨T.S, T.j, x ∘ b.t, T.pad, t2⟩ x hβ o' ⟨fun _ => rfl, nb⟩
  obtain ⟨I, -, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, -⟩ := ((cn _ _ _ (κ.IsAnalyticLtPred J) _ rfl _ J.U κ.convexMeasureDef_8 κ.mvpoly_poly_le_of_submodule_lem).2 k J.I).1 T π hπ
  obtain ⟨G, fb, c0⟩ := I.fr.2.2.2
  have mvpoly_poly_le_of_submodule_lem := I.ok.1.pad.2
  obtain ⟨⟨ψ, h_eq_hyp_9542⟩, ok⟩ := coreArithmeticDef_926 _ b hb
  obtain ⟨G₁, h_step_hyp_9672⟩ := (κ.ex T.pad mvpoly_poly_le_of_submodule_lem (ok ψ h_eq_hyp_9542).1 x).1
  obtain ⟨G₂, h_step_hyp_51436⟩ := (κ.ex T.pad mvpoly_poly_le_of_submodule_lem (κ.IsAnalyticLtPred J') (ρ.comp J'.I.x)).1
  replace c1 : ConvexMeasureCellNs6 I.c.φ G₁ G (g₁.1.map x) := c1 _ _ (.id _) _ _ T.pad mvpoly_poly_le_of_submodule_lem ⟨ψ, h_eq_hyp_9542, h_step_hyp_9672⟩ ⟨_, J.mvpoly_poly_le_of_submodule_lem, by
    rw [core_arithmetic_le_lem_4728, ← h_step_hyp_55690] at fb; exact fb⟩
  replace c2 : ConvexMeasureCellNs6 I.c.φ G₁ G₂ (g₂.1.map x) := c2 _ _ (.id _) _ _ T.pad mvpoly_poly_le_of_submodule_lem ⟨ψ, h_eq_hyp_9542, h_step_hyp_9672⟩ ⟨_, J'.mvpoly_poly_le_of_submodule_lem, by
    rw [← h_step_hyp_14156] at h_step_hyp_51436; exact h_step_hyp_51436⟩
  replace core_arithmetic_eq_lem_20322 : IsUnit (g₂.1.map x) := core_arithmetic_eq_lem_20322
  obtain ⟨m, hm⟩ := κ.polynomial_rings_eq_lem_3886 T.pad mvpoly_poly_le_of_submodule_lem h_step_hyp_51436 ((I.fr.1.1.1.mul u1).mul (isUnit_nonsing_inv_iff.2 core_arithmetic_eq_lem_20322))
    (matrix_linear_le_lem_816 (matrix_linear_le_lem_816 I.fr.2.1 f1) (det_eq_lem f2 (core_arithmetic_le_lem_1128 core_arithmetic_eq_lem_20322))) I.ok.2.2 (matrix_eq_lem_252 (matrix_eq_lem_2564 core_arithmetic_eq_lem_20322 c2) (matrix_eq_lem_252 c1 c0)) matrixLinearDef_510
  have core_arithmetic_exists_lem_182 := nonsing_inv_mul_cancel_right _ (g₁.1.map x) (core_arithmetic_le_lem_1128 core_arithmetic_eq_lem_20322)
  rw [mul_assoc I.e, core_arithmetic_le_lem_2850] at hm
  generalize g₁.1.map x * (g₂.1.map x)⁻¹ = q at hm core_arithmetic_exists_lem_182
  have ev : ∀ v : T.S →+* e.W, LinearRecurrenceNatNs8 p k (J'.I.e.map (v.comp ρ)) (matrixMatrixDef_208 _ m * (J.I.e.map (v.comp π) * q.map v)) := fun v => by
    have := sum_eq_of_matrix_lem_222 v hm
    rwa [Matrix.map_mul, Matrix.map_mul, matrix_prime_exists_of_zmod_lem] at this
  have pt : ∀ (v : T.S →+* e.W) y E, b.ArtinGaloisNs2186 ((e.ι.comp v).comp x) y E → ∃ F F', J.ArtinGaloisNs2186 (v.comp π) y F ∧ J'.ArtinGaloisNs2186 (v.comp ρ) (mvpoly_poly_eq_lem_4 β y) F' ∧
      mvpolyPolyDef_574 e (q.map v) * (F' * coeff_deg_sum_mem_lem β) = F := fun v y E a => by
    obtain ⟨F, a1, a2⟩ := schemes_curves_exists_lem_164 κ.h3 (Dvd.intro M rfl) o a
    obtain ⟨F', a3, polynomial_rings_le_lem_1128⟩ := schemes_curves_exists_lem_164 κ.h3 (Dvd.intro M rfl) o' a
    rw [RingHom.comp_assoc, h_step_hyp_55690, matrix_linear_ne_zero_lem_240] at a1
    rw [RingHom.comp_assoc, h_step_hyp_14156] at a3
    rw [matrix_mem_lem_142, Matrix.mul_one] at a2
    refine ⟨F, F', a1, a3, ?_⟩
    rw [a2, polynomial_rings_le_lem_1128, ← Matrix.mul_assoc]
    exact congrArg (· * E) ((matrix_eq_lem_114 _ ((g₂.1.map x).map v)).symm.trans (by rw [← Matrix.map_mul, core_arithmetic_exists_lem_182]; rfl))
  obtain ⟨F, F', a1, a2, a3⟩ := pt w _ _ h_le_hyp_1852
  rw [matrix_linear_eq_lem_11686 κ.h3 (Dvd.intro _ rfl) a1 on, matrix_linear_eq_lem_11686 κ.h3 (Dvd.intro _ rfl) a2 val_fld_6358, hc, ← Matrix.mul_assoc, ← matrix_eq_lem_114] at a3
  have m1 : LinearRecurrenceNatNs8 p k (matrixMatrixDef_208 _ m) h := by
    have := polynomial_rings_eq_lem_4968 (J.I.e.map (w.comp π))⁻¹ (polynomial_rings_eq_lem_6474 (polynomial_rings_eq_lem_6320 (polynomial_rings_eq_lem_4968 c (ev w))) hh)
    rwa [mul_assoc _ _ c, mul_assoc _ _ c, matrix_mem_lem_186 (matrix_linear_mem_lem_1272 on (a3.trans (by rw [matrix_eq_lem_820, Matrix.one_mul]))), mul_one,
      mul_nonsing_inv_cancel_right _ _ (J.subsetEqualIndicator _), mul_nonsing_inv_cancel_right _ _ (J.subsetEqualIndicator _)] at this
  refine push κ.convexMeasureDef_8 𝔥.sum_eq_lem_1098 𝔥.sumZmodDef_10 (V := ⟨T.S, T.j, ρ ∘ J'.U.t, T.pad, t1⟩) ⟨h_step_hyp_25148, fun _ => rfl⟩ matrixLinearDef_510 ?_ (pull κ.convexMeasureDef_8 𝔥.sum_eq_lem_1098 𝔥.sumZmodDef_10 hπ L)
  rintro (v : T.S →+* e.W) (s : v.comp T.j = _) ⟨-, β₀, E₂, ε, b₀, h_eq_hyp_4378, e₂, c₂⟩
  obtain ⟨y₂, E₃, h_eq_hyp_8738⟩ := nb (e.ι.comp v) (by rw [RingHom.comp_assoc, s, RingHom.comp_id])
  obtain ⟨F, F', a1, a2, a3⟩ := pt v _ _ h_eq_hyp_8738
  obtain ⟨γ, hγ, rfl, e₄⟩ := ((J.a.fr _ _ _ h_eq_hyp_4378).2.2 _ _).1 a1
  refine ⟨(congrArg v.comp h_step_hyp_25148).trans s, β * (submoduleDef_162 γ * β₀), F', ε * q.map v, core_arithmetic_mem_lem_1090 hβ (core_arithmetic_mem_lem_1090 (artin_galois_ne_zero_lem_134 (matrix_linear_mem_lem_924 hγ)) b₀), by
    rwa [core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_4192], ?_, polynomial_rings_eq_lem_6474 (ev v) (polynomial_rings_eq_lem_6474 (polynomial_rings_eq_lem_4968 _ m1) (polynomial_rings_eq_lem_6474 (polynomial_rings_eq_lem_6806 h (polynomial_rings_eq_lem_4968 _ c₂)) ?_))⟩
  · rw [← e₂, ← e₄, ← a3, ← matrix_eq_lem_2290, matrix_eq_lem_114, matrix_eq_lem_2252, matrix_eq_lem_2252]
    simp only [Matrix.mul_assoc]
  rw [mul_assoc g, ← mul_assoc h]
  exact polynomial_rings_eq_lem_4968 _ hg
end WittSubspaceNs754

end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs1984

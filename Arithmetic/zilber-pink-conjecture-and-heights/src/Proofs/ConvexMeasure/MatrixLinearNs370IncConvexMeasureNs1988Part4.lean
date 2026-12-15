module

public import Proofs.ConvexMeasure.ScLogCardLe
import Proofs.ConvexMeasure.LiftConeConvexMeasure714Part2
import Proofs.ConvexMeasure.WittSubspaceNs122ShadowLogEq14
import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3
import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (ArtinGaloisNs1154 zmod_le_lem_72 abs_le_lem_1176 convex_measure_le_lem_368 convex_measure_lt_lem_312 convex_measure_iff_lem_368)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_3976 convex_measure_eq_lem_3402 IsPrimeCardLePred convex_measure_eq_lem_3392 convex_measure_eq_lem_3806 convex_measure_iff_lem_194)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_3732)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ArtinGaloisNs1154
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ArtinGaloisNs1154 (hat)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ArtinGaloisNs1154
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Lift
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Lift (convex_measure_eventually_lem_156 convex_measure_eq_lem_994 convex_measure_le_lem_1404 IsAbsMemPred4 convex_measure_eventually_lem_26 convexMeasureDef_714)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Lift
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506 (convex_measure_le_lem_1206)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2124
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2124 (core_arithmetic_eventually_of_abs_lem mono)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2124
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.PolynomialRingsNs922
export _root_.PlacedTensorLiouville.MatrixLinearNs370.PolynomialRingsNs922 (convex_measure_eq_of_measurable_lem)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.PolynomialRingsNs922
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ}

abbrev ConvexMeasureNs1988 (A : MatrixLinearNs110) (n C₀ : ℕ) (s : Sc) :=
  ∀ p : PolynomialRingsNs922 C₀ s.J, ConvexMeasureIncNs (p := p.1) (A.res p.1) n s.lam s.IsConvexMeasureLePred
def ConvexMeasureNs256 {s : Sc} (𝒮 : ConvexMeasureNs1988 A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : PolynomialRingsNs922 C₀ s.J, (towerBound → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : towerBound → ℤ) : Prop :=
  ConvexMeasureNs2124 ς fun p => ∀ E, ConvexMeasureNs1482 s E V → dist (A.primeDef_126 p.1 y) ((𝒮 p).convexMeasureDef_4 (x p E)) ≤ e

section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {CoreArithmeticNs632 : primeZmodDef_40 p} {lam η : ℝ} (S : ConvexMeasureIncNs CoreArithmeticNs632 n lam η)
theorem ConvexMeasureIncNs.prime_iff_lem_38 (x y : S.W.M.F) : dist (S.convexMeasureDef_4 x) (S.convexMeasureDef_4 y) = dist x y :=
  (ConvexMeasureNs826.convex_measure_eq_lem_3730 S.φ S.matrixLinearDef_900).dist_eq x y
theorem ConvexMeasureIncNs.convex_measure_eq_lem_510 (x y : S.W.M.F) : S.convexMeasureDef_4 (x ⊞₂ y) = S.convexMeasureDef_4 x ⊞₂ S.convexMeasureDef_4 y :=
  ConvexMeasureNs826.convex_measure_eq_lem_1150 _ _ x y
theorem ConvexMeasureIncNs.convex_measure_eq_zero_lem_566 (c : ℝ≥0) (x : S.W.M.F) : S.convexMeasureDef_4 (c • x) = c • S.convexMeasureDef_4 x :=
  ConvexMeasureNs826.convex_measure_eq_zero_lem_1064 _ _ c x
theorem ConvexMeasureIncNs.convex_measure_eq_lem_6066 (g : convexMeasureDef_312) (x : S.W.M.F) : S.convexMeasureDef_4 (g • x) = g • S.convexMeasureDef_4 x :=
  S.convex_measure_eq_lem_3386 g x
theorem ConvexMeasureIncNs.convex_measure_eq_lem_3000 (a : ℝ≥0) (x : S.W.M.F) : S.convexMeasureDef_4 (x.convex_measure_le_lem_8 a) = (S.convexMeasureDef_4 x).convex_measure_le_lem_8 a :=
  ConvexMeasureNs826.convex_measure_eq_lem_4680 _ _ a x
theorem ConvexMeasureIncNs.convex_measure_eq_zero_lem_978 (x : S.W.M.F) : (S.convexMeasureDef_4 x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem ∧ norm_integral_eq_of_measurable_lem (S.convexMeasureDef_4 x) = norm_integral_eq_of_measurable_lem x :=
  ⟨ConvexMeasureNs826.convex_measure_iff_lem_26 _ _ x, convex_measure_eq_lem_3402 _ _ x⟩
theorem ConvexMeasureIncNs.convex_measure_eq_zero_lem_332 : S.convexMeasureDef_4 0 = 0 :=
  ConvexMeasureNs826.convex_measure_eq_zero_lem_734 _ _
theorem ConvexMeasureIncNs.convex_measure_iff_lem_276 {Γ : Type} {Z : towerBound → Γ} (h : Loc Z) : S.convexMeasureDef_4 (IsMvpolyPolyIdealEqZeroPred12 S.W Z) = IsMvpolyPolyIdealEqZeroPred12 CoreArithmeticNs632 Z :=
  S.prop_fld_184 _ (convex_measure_eq_lem_3392 h)
theorem ConvexMeasureIncNs.abs_mem_lem_372 (I : Finset CombinatoricsGraphNs16) : S.convexMeasureDef_4 (convexMeasureDef_424 S.W I) = convexMeasureDef_424 CoreArithmeticNs632 I :=
  S.prop_fld_184 _ (convex_measure_eq_lem_3806 I)
theorem ConvexMeasureIncNs.abs_mem_lem_264 (Γ : Subgroup convexMeasureDef_312) [Finite Γ] (x : S.W.M.F) :
    S.convexMeasureDef_4 (CoreArithmeticNs176.proj {y | ∀ g ∈ Γ, g • y = y} x) =
      CoreArithmeticNs176.proj {y | ∀ g ∈ Γ, g • y = y} (S.convexMeasureDef_4 x) := by
  have := Fintype.ofFinite Γ
  have : IsIsometricSMul Γ S.W.M.F := ⟨fun g : Γ => isometry_smul _ (g : convexMeasureDef_312)⟩
  have : IsIsometricSMul Γ CoreArithmeticNs632.M.F := ⟨fun g : Γ => isometry_smul _ (g : convexMeasureDef_312)⟩
  have e : ∀ (X : Type) [MulAction convexMeasureDef_312 X],
      {y : X | ∀ g ∈ Γ, g • y = y} = MulAction.fixedPoints Γ X :=
    fun _ _ => Set.ext fun y => ⟨fun h g => h g.1 g.2, fun h g hg => h ⟨g, hg⟩⟩
  have h1 : ∑ _g ∈ (Finset.univ : Finset Γ), (1 / Fintype.card Γ : ℝ) = 1 := by simp
  rw [e, e, ← CoreArithmeticNs176.card_eq_lem_222 x, ← CoreArithmeticNs176.card_eq_lem_222 (S.convexMeasureDef_4 x)]
  refine (CoreArithmeticNs176.core_arithmetic_eq_lem_22438 _ _ _ (fun _ _ => by positivity) h1
    (ConvexMeasureNs826.convex_measure_eq_lem_3730 S.φ S.matrixLinearDef_900)).trans ?_
  congr 1
  funext g
  exact S.convex_measure_eq_lem_3386 (g : convexMeasureDef_312) x
theorem ConvexMeasureIncNs.convex_measure_eq_of_inj_zmod_lem_4 {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    (z : Fin k → S.W.M.F) (s : ℤ) : S.convexMeasureDef_4 (IsConvexMeasureExistsPred82 p c z s) = IsConvexMeasureExistsPred82 p c (fun v => S.convexMeasureDef_4 (z v)) s :=
  (convex_measure_prop_lem_618 p hc S.φ S.matrixLinearDef_900 z s).symm
end Inc

namespace ConvexMeasureNs256
variable {s : Sc} {𝒮 : ConvexMeasureNs1988 A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : PolynomialRingsNs922 C₀ s.J, (towerBound → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : towerBound → ℤ}
theorem mono (h : ConvexMeasureNs256 𝒮 ς e y x V) {h_step_hyp_27018 e' : ℝ} (h_le_hyp_12106 : ς ≤ h_step_hyp_27018) (he : e ≤ e') :
    ConvexMeasureNs256 𝒮 h_step_hyp_27018 e' y x V :=
  ConvexMeasureNs2124.mono h h_le_hyp_12106 fun _ hp E hE => (hp E hE).trans he
theorem g (h : ConvexMeasureNs256 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : convexMeasureDef_312) :
    ConvexMeasureNs256 𝒮 ς e (g • y) x (convex_measure_eq_lem_1760 g V) :=
  ConvexMeasureNs2124.mono h le_rfl fun p hp E hE => by
    have hat : ConvexMeasureNs1482 s (convex_measure_eq_lem_1760 g⁻¹ E) V := by simpa only [ConvexMeasureNs1908.convex_measure_exists_lem_26] using hE.convex_measure_eq_lem_1760 (hV.convex_measure_eq_lem_1760 g) g⁻¹
    rw [← ConvexMeasureNs1908.convex_measure_eq_lem_6624 g E, ← hx p g _ hat.1, ConvexMeasureIncNs.convex_measure_eq_lem_6066, convex_measure_eq_lem_3732, _root_.dist_smul]
    exact hp _ hat
end ConvexMeasureNs256
private theorem log_card_zmod_le_lem_8 (n C₀ : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ p : PolynomialRingsNs922 C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [convex_measure_eventually_lem_10 1, convex_measure_le_lem_3816 (n * (C₀ + 1)) 1, convex_measure_le_lem_3066 1 1, convex_measure_eventually_lem_42 1] with s ht hl matrix_eq_zero_lem_168 hJ1 p
  have h_lt_hyp_1466 : 0 < s.J := by linarith
  have lp : Real.log (p.1 : ℕ) ≤ Real.log 2 + C₀ * s.t := by
    rw [Sc.t, ← Real.log_pow, ← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by exact_mod_cast p.1.2.pos) p.2.2
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  nlinarith [Real.log_two_lt_d9, mul_le_mul_of_nonneg_left lp (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
set_option linter.unusedVariables false in
theorem convex_measure_ne_lem_106 (h₀ : 10 ≤ C₀) (c : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (ς e : ℝ)
    (y : A.M.F) x (V V' : towerBound → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (IsMvpolyPolyIdealEqZeroPred12 (𝒮 p).W)) → ArtinGaloisNs1154 s n C₀ V' →
    card_abs_prod_le_lem (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → ConvexMeasureNs256 𝒮 ς e y x V →
    ConvexMeasureNs256 𝒮 ς (e + s.convexMeasureDef_126 c) y x V' := by
  filter_upwards [convex_measure_eventually_lem_42 4, convex_measure_eventually_lem_46 4, convex_measure_le_lem_1010 (c + 1), log_card_zmod_le_lem_8 n C₀, convex_measure_lt_lem_288] with
    s matrix_eq_zero_lem_168 hl coreArithmeticDef_620 card ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx hV' h_step_hyp_16600 h
  refine ConvexMeasureNs2124.mono h le_rfl fun p hp E hE => ?_
  obtain ⟨E₁, u₁, h₁⟩ := hV'.2 p
  have i : s.J⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) matrix_eq_zero_lem_168
  have i0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  have k : 4 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 := by rw [pow_succ]; nlinarith [pow_nonneg i0 4]
  have hat : ConvexMeasureNs1482 s E₁ V :=
    ⟨u₁, (ConvexMeasureNs506.convex_measure_le_lem_1206 h₁ h_step_hyp_16600 fun ω a b => by simp_all [matrixLinearDef_666]).trans (by linarith)⟩
  have F : ConvexMeasureNs1908.ConvexMeasureOrderNs2 (ZMod ((p.1 : ℕ) ^ n)) (2 * s.J⁻¹ ^ 4) (s.convexMeasureDef_126 c) :=
    ⟨by nlinarith [pow_le_pow_left₀ i0 i 4], (mul_le_mul_of_nonneg_right
      (hl.trans (le_self_pow₀ (by linarith) (by omega))) (Real.sqrt_nonneg _)).trans
      ((coreArithmeticDef_620 _ _ (by positivity) (by rw [pow_succ]; nlinarith [pow_nonneg i0 3]) (card p)).trans
        (anti (by omega)))⟩
  have := F.convex_measure_le_lem_3234 (ϱ := 1) (hx p).1 (by simpa only [one_smul] using (hx p).2) u₁ hE.1
    (ConvexMeasureNs1908.convex_measure_ne_of_zmod_lem_6 ⟨u₁, h₁.trans (by linarith [pow_nonneg i0 5])⟩ hE)
  rw [NNReal.coe_one, one_mul] at this
  linarith [dist_triangle (A.primeDef_126 p.1 y) ((𝒮 p).convexMeasureDef_4 (x p E₁)) ((𝒮 p).convexMeasureDef_4 (x p E)),
    ConvexMeasureIncNs.prime_iff_lem_38 (𝒮 p) (x p E₁) (x p E), hp E₁ hat]
variable (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem convex_measure_exists_lem_458 (c : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x
    (V : towerBound → ℤ), (∀ p E, MatrixLinearNs1134 E → ConvexMeasureExactNs2 (x p E) ∧ norm_integral_eq_of_measurable_lem (x p E) ≤ 1 ∧ (x p E).integrable_integral_eq_of_tendsto_lem = 0) →
    ArtinGaloisNs1154 s n C₀ V → ς < 1 → e ≤ 1 / 2 → IsRat d y R B → ConvexMeasureNs256 𝒮 ς e y x V →
    ∃ y', IsRat d y' (s.t + 1) B ∧ ConvexMeasureNs256 𝒮 ς (e + s.convexMeasureDef_126 c) y' x V := by
  filter_upwards [convex_measure_le_lem_2518, convex_measure_eventually_lem_10 100, convex_measure_eventually_lem_46 2, convex_measure_le_lem_368 (c + 1), ArtinGaloisNs1154.hat, convex_measure_lt_lem_312 h₀,
    convex_measure_lt_lem_288] with
    s ⟨_, core_arithmetic_prop_lem_1342, _⟩ h_le_hyp_11280 polynomial_rings_mem_of_mvpoly_poly_lem_170 clip submoduleDef_50 IsPrimeCardLePred ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx hV h_le_hyp_12106 he hy h
  set a := s.t.toNNReal
  have ha : (a : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  have t1 : s.convexMeasureDef_126 (c + 1) ≤ 1 / 2 := (anti (by omega : 1 ≤ c + 1)).trans
    (by rw [Sc.convexMeasureDef_126, pow_one, inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
  have h_eq_hyp_3786 : 10 ≤ √s.t := (Real.le_sqrt' (by norm_num)).2 (by norm_num; linarith)
  have step : ∀ p E, ConvexMeasureNs1482 s E V → dist (A.primeDef_126 p.1 y) ((𝒮 p).convexMeasureDef_4 (x p E)) ≤ e →
      dist (A.primeDef_126 p.1 (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254) ((𝒮 p).convexMeasureDef_4 (x p E)) ≤ e + s.convexMeasureDef_126 (c + 1) ∧
        |(y.convex_measure_le_lem_8 a).integrable_integral_eq_of_tendsto_lem| ≤ e + s.convexMeasureDef_126 (c + 1) := by
    intro p E hE hd
    obtain ⟨sg, n1, m0⟩ := hx p E hE.1
    have k := abs_le_lem_1176 (show mass_2 ((A.res p.1).M.Sub Unit) = 1 from (A.res p.1).mass)
      ((A.primeDef_126 p.1 y).convex_measure_le_lem_8 a) ((((𝒮 p).convex_measure_eq_zero_lem_978 _).1).trans m0)
    have q := clip (x p E) a sg
      (by rw [ha, pow_succ]; nlinarith [one_le_pow₀ (by linarith : 1 ≤ s.lam) (n := c)])
      (by rw [ha]; nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ s.t), convex_measure_eq_zero_lem_728 (x p E)])
    rw [← ConvexMeasureIncNs.prime_iff_lem_38 (𝒮 p), ConvexMeasureIncNs.convex_measure_eq_lem_3000, dist_comm] at q
    have l := (FilteredRingGrading.abs_integral_eq_lem_10 a).dist_le_mul (A.primeDef_126 p.1 y) ((𝒮 p).convexMeasureDef_4 (x p E))
    rw [Lift.core_arithmetic_eq_zero_lem_838, MatrixLinearNs110.convex_measure_lt_lem_308, ← (convex_measure_eq_lem_1674 p.1 (y.convex_measure_le_lem_8 a)).1, MatrixLinearNs110.convex_measure_lt_lem_308]
    simp only [NNReal.coe_one, one_mul] at l
    constructor <;> linarith [k.1, k.2,
      dist_triangle ((A.primeDef_126 p.1 y).convex_measure_le_lem_8 a) (((𝒮 p).convexMeasureDef_4 (x p E)).convex_measure_le_lem_8 a) ((𝒮 p).convexMeasureDef_4 (x p E))]
  obtain ⟨p, hp⟩ := ConvexMeasureNs2124.core_arithmetic_eventually_of_abs_lem h h_le_hyp_12106 IsPrimeCardLePred
  obtain ⟨E, hE⟩ := submoduleDef_50 hV p
  have := (step p E hE (hp E hE)).2
  exact ⟨_, (hy.convex_measure_le_lem_8 hA a).mono (by rw [ha]; linarith) le_rfl, ConvexMeasureNs2124.mono h le_rfl fun p hp E hE =>
    (step p E hE (hp E hE)).1.trans (by linarith [anti (by omega : c ≤ c + 1)])⟩
theorem convex_measure_eventually_lem_98 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) {Γ : Type} (Z : towerBound → Γ)
    (v : A.M.F) (R B : ℝ) (polynomial_rings_exists_lem_180 : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c →
    B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (absDef_484 Z v) ≤ s.convexMeasureDef_126 c ∧ ConvexMeasureNs2124 (s.convexMeasureDef_126 c) fun p =>
      dist (A.primeDef_126 p.1 w) ((𝒮 p).convexMeasureDef_4 (absDef_484 Z (polynomial_rings_exists_lem_180 p))) ≤
        dist (A.primeDef_126 p.1 v) ((𝒮 p).convexMeasureDef_4 (polynomial_rings_exists_lem_180 p)) + s.convexMeasureDef_126 c := by
  obtain ⟨C', hC'⟩ := Lift.convex_measure_le_lem_1404 hA h₀ (c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [hC', convex_measure_eventually_lem_46 1, convex_measure_eventually_lem_106 3 0 c, convex_measure_lt_lem_288] with
    s mean hl matrix_linear_le_lem_2088 ⟨_, _, pos, anti⟩ 𝒮 Γ Z v R B polynomial_rings_exists_lem_180 IsConvexMeasureExistsPred82 core_arithmetic_eq_lem_15176 hR hB
  have := PolynomialRingsNs922.convex_measure_eq_of_measurable_lem C₀ s.J
  obtain ⟨I, hI, hIp⟩ := ((Lift.convex_measure_eventually_lem_156 IsConvexMeasureExistsPred82 v (pos (c + 2))).and
    (Filter.eventually_all.2 fun p => Lift.convex_measure_eventually_lem_156 IsConvexMeasureExistsPred82 (polynomial_rings_exists_lem_180 p) (pos (c + 2)))).exists
  have := Lift.convex_measure_eq_lem_994 Z I
  obtain ⟨w, hw, d₁, convexMeasureDef_102⟩ :=
    mean (Lift.convexMeasureDef_714 Z I) v R B core_arithmetic_eq_lem_15176 (hR.trans (pow_le_pow_right₀ hl (by omega))) hB
  simp only [pow_zero, mul_one, add_zero] at matrix_linear_le_lem_2088
  have := anti (by omega : c + 1 ≤ c + 2)
  refine ⟨w, hw, by linarith [dist_triangle w (Lift.IsAbsMemPred4 (Lift.convexMeasureDef_714 Z I) v) (absDef_484 Z v)],
    convexMeasureDef_102.mono (by linarith [pos (c + 1)]) fun p hp => ?_⟩
  have := hIp p
  rw [← ConvexMeasureIncNs.prime_iff_lem_38 (𝒮 p), ConvexMeasureIncNs.abs_mem_lem_264] at this
  linarith [Lift.convex_measure_eventually_lem_26 (Lift.convexMeasureDef_714 Z I) (A.primeDef_126 p.1 v) ((𝒮 p).convexMeasureDef_4 (polynomial_rings_exists_lem_180 p)),
    dist_triangle4 (A.primeDef_126 p.1 w)
    (Lift.IsAbsMemPred4 (Lift.convexMeasureDef_714 Z I) (A.primeDef_126 p.1 v)) (Lift.IsAbsMemPred4 (Lift.convexMeasureDef_714 Z I) ((𝒮 p).convexMeasureDef_4 (polynomial_rings_exists_lem_180 p)))
    ((𝒮 p).convexMeasureDef_4 (absDef_484 Z (polynomial_rings_exists_lem_180 p)))]
theorem core_arithmetic_eq_of_prime_lem_4 (c : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (v : A.M.F) (R B : ℝ)
    (polynomial_rings_exists_lem_180 : ∀ p, (𝒮 p).W.M.F), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ConvexMeasureNs2124 (s.convexMeasureDef_126 c) fun p =>
      norm_integral_eq_of_measurable_lem (absDef_564 (polynomial_rings_exists_lem_180 p)) ≤ dist (A.primeDef_126 p.1 v) ((𝒮 p).convexMeasureDef_4 (polynomial_rings_exists_lem_180 p)) + s.convexMeasureDef_126 c := by
  obtain ⟨C', hC'⟩ := convex_measure_eventually_lem_98 hA h₀ (c + 1)
  filter_upwards [hC', convex_measure_eventually_lem_46 1, convex_measure_eventually_lem_106 2 0 c, convex_measure_lt_lem_288] with
    s op hl t2 ⟨_, _, pos, _⟩ 𝒮 v R B polynomial_rings_exists_lem_180 core_arithmetic_eq_lem_15176 hR hB
  simp only [pow_zero, mul_one, add_zero] at t2
  obtain ⟨w, -, d₁, convexMeasureDef_102⟩ := op 𝒮 (fun _ => ()) v R B polynomial_rings_exists_lem_180 ⟨∅, fun _ _ _ => rfl⟩ core_arithmetic_eq_lem_15176
    (hR.trans (pow_le_pow_right₀ hl (by omega))) hB
  simp only [convex_measure_iff_lem_194] at d₁ convexMeasureDef_102
  rw [(convex_measure_iff_lem_368 v).1 (convex_measure_eq_lem_3976 core_arithmetic_eq_lem_15176.mean)] at d₁
  refine convexMeasureDef_102.mono (by linarith [pos (c + 1)]) fun p hp => ?_
  have h1 := dist_triangle ((𝒮 p).convexMeasureDef_4 (absDef_564 (polynomial_rings_exists_lem_180 p))) (A.primeDef_126 p.1 w) 0
  have h2 := (convex_measure_eq_lem_1674 p.1 w).2
  rw [← ((𝒮 p).convex_measure_eq_zero_lem_978 _).2]
  unfold norm_integral_eq_of_measurable_lem at h2 ⊢
  rw [dist_comm] at hp
  linarith
theorem log_eventually_lem_24 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R D : ℝ) (coeff_exists_lem_24 : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' →
    Real.log q + Real.log q' ≤ s.t ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) (coeff_exists_lem_24 p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * s.t ^ 2) (3 * D + s.lam ^ C') ∧
      dist w (absDef_484 B.X w) ≤ s.convexMeasureDef_126 c ∧
      norm_integral_eq_of_measurable_lem w ≤ 3 * norm_integral_eq_of_measurable_lem z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ ConvexMeasureNs2124 (s.convexMeasureDef_126 c) fun p =>
        let e := 3 * dist (A.primeDef_126 p.1 z) ((𝒮 p).convexMeasureDef_4 (coeff_exists_lem_24 p)) + 20
        let u := IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B (coeff_exists_lem_24 p)
        dist (B.g 6 • A.primeDef_126 p.1 w) ((𝒮 p).convexMeasureDef_4 (absDef_484 B.MatrixLinearNs2568 u)) ≤ e ∧ norm_integral_eq_of_measurable_lem (absDef_564 u) ≤ e ∧
          norm_integral_eq_of_measurable_lem (absDef_564 (absDef_484 B.MatrixLinearNs2568 u)) ≤ e := by
  obtain ⟨C₁, complex_analytic_ne_zero_lem_6⟩ := Lift.convex_measure_prop_of_sum_lem_22 hA h₀ (c + 4)
  obtain ⟨C₂, proj⟩ := convex_measure_eventually_lem_98 hA h₀ (c + 4)
  refine ⟨C₁ + C₂ + 1, ?_⟩
  filter_upwards [complex_analytic_ne_zero_lem_6, proj, core_arithmetic_eq_of_prime_lem_4 hA h₀ (c + 4), ConvexMeasureNs1908.convex_measure_eventually_lem_170 h₀, convex_measure_le_lem_2518, convex_measure_eventually_lem_46 23,
    convex_measure_le_lem_3066 1 (C₁ + C₂), convex_measure_eventually_lem_42 3, convex_measure_eventually_lem_106 18 0 c, convex_measure_lt_lem_288] with
    s complex_analytic_ne_zero_lem_6 proj co prime ⟨polynomial_rings_eq_lem_2624, core_arithmetic_prop_lem_1342, _⟩ hl h_step_hyp_51740 val_fld_5744 h_le_hyp_14382
    ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D coeff_exists_lem_24 hq hq' hH hz hR hD hfix
  simp only [pow_zero, mul_one, one_mul, add_zero] at h_le_hyp_14382 h_step_hyp_51740
  have h1 : (1 : ℝ) ≤ s.lam := by linarith
  have tensorPower : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ h1 h
  have := anti (by omega : c + 1 ≤ c + 4)
  have t1 : s.convexMeasureDef_126 (c + 4) ≤ 1 := by simpa [Sc.convexMeasureDef_126] using anti (Nat.zero_le (c + 4))
  have := pos (c + 4)
  have p2 := pow_nonneg (by linarith : (0 : ℝ) ≤ s.lam) C₂
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : 3 * R + 2 * s.lam * s.t ^ 2 + 18 ≤ s.lam ^ (c + 4) := by
    rw [pow_succ s.lam (c + 3)]
    have := one_le_pow₀ (n := c + 3) h1
    have := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ s.lam ^ (c + 3))
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) core_arithmetic_prop_lem_1342 2)
      (by linarith : 0 ≤ s.lam)
    nlinarith [tensorPower (by omega : c ≤ c + 3), tensorPower (by omega : 3 ≤ c + 3)]
  have witt_subspace_eq_lem_336 := tensorPower (by omega : C₁ ≤ C₁ + C₂)
  have core_arithmetic_exists_lem_182 := tensorPower (by omega : C₂ ≤ C₁ + C₂)
  have matrixDetMatrixDef_18 : 3 * D + s.lam ^ C₁ + s.lam ^ C₂ + s.lam ^ C₂ ≤ 2 * s.J ^ 2 := by nlinarith
  obtain ⟨w₀, r₀, n₀, m₀⟩ := complex_analytic_ne_zero_lem_6 (fun v => B.g (convexMeasureDef_106 v) • z) R D B.I (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam)
    (fun v => hz.g hA _)
    (hR.trans (tensorPower (by omega))) hD (by rwa [Lift.log_eq_lem_14 B hq hq']) (Lift.convex_measure_le_lem_2680 (by linarith))
  obtain ⟨w₂, r₂, d₂, m₂⟩ := proj 𝒮 (IsPrimeLePred116 B.I) w₀ _ _ (fun p => IsConvexMeasureExistsPred82 (p.1 : ℕ) (fun v => (convexMeasureDef_106 v : ℤ))
    (fun v => B.g (convexMeasureDef_106 v) • coeff_exists_lem_24 p) 6 ⊞₂ convexMeasureDef_858 s.IsConvexMeasureLePred s.lam • convexMeasureDef_424 (𝒮 p).W B.I) (discr_measurable_eq_lem B.I).1 r₀
    (by linarith) (by linarith)
  obtain ⟨w, r, d, m₃⟩ := proj 𝒮 B.X ((B.g 6)⁻¹ • w₂) _ _
    (fun p => (B.g 6)⁻¹ • IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B (coeff_exists_lem_24 p))
    ⟨_, zmod_le_lem_72 _ _⟩ (r₂.g hA _) (by linarith) (by linarith)
  have m₄ := co 𝒮 w₂ _ _ (fun p => IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B (coeff_exists_lem_24 p)) r₂ (by linarith) (by linarith)
  have h_eq_hyp_8108 := co 𝒮 (B.g 6 • w) _ _ (fun p => absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B (coeff_exists_lem_24 p))) (r.g hA _)
    (by linarith) (by linarith)
  have matrix_linear_eq_lem_8260 : ∀ (g : convexMeasureDef_312) (u : A.M.F), norm_integral_eq_of_measurable_lem (g • u) = norm_integral_eq_of_measurable_lem u := fun g u => by
    rw [norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, ← _root_.dist_smul g u 0, convex_measure_eq_zero_lem_972]
  have matrix_linear_ne_zero_lem_334 : 3 * s.lam ^ (C₁ + C₂) ≤ s.lam ^ (C₁ + C₂ + 1) := by rw [pow_succ]; nlinarith
  refine ⟨w, r.mono (by nlinarith [pow_le_pow_left₀ (by norm_num) polynomial_rings_eq_lem_2624 2]) (by linarith), ?_, ?_, ?_⟩
  · exact (CoreArithmeticNs176.convex_measure_le_lem_2912 ((closed_abs_eq_lem_2 B.X).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 B.X).2) w
      (ConvexMeasureNs1908.convex_measure_le_lem_1530 B.X ((B.g 6)⁻¹ • w₂))).trans (d.trans (by linarith))
  · have := Lift.convex_measure_le_lem_3418 (IsPrimeLePred116 B.I) w₀
    have := Lift.convex_measure_le_lem_3418 B.X ((B.g 6)⁻¹ • w₂)
    simp only [Fin.sum_univ_three, matrix_linear_eq_lem_8260, Lift.log_eq_lem_14 B hq hq'] at n₀ this
    unfold norm_integral_eq_of_measurable_lem at *
    linarith [dist_triangle w (absDef_484 B.X ((B.g 6)⁻¹ • w₂)) 0, dist_triangle w₂ (absDef_484 (IsPrimeLePred116 B.I) w₀) 0]
  · refine ((((m₀.core_arithmetic_eq_lem_264 m₂).core_arithmetic_eq_lem_264 m₃).core_arithmetic_eq_lem_264 m₄).core_arithmetic_eq_lem_264 h_eq_hyp_8108).mono (by linarith)
      fun p ⟨⟨⟨⟨h₀', h₂⟩, h₃⟩, h₄⟩, h₅⟩ => ?_
    rw [← Lift.convex_measure_eq_lem_5104 B hq hq' (prime p) _ (hfix p), ConvexMeasureIncNs.convex_measure_eq_lem_510, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566,
      ConvexMeasureIncNs.convex_measure_eq_of_inj_zmod_lem_4 _ (inj_zmod_mem_lem (prime p)), ConvexMeasureIncNs.abs_mem_lem_372] at h₂
    have := h₀' fun v => (𝒮 p).convexMeasureDef_4 (B.g (convexMeasureDef_106 v) • coeff_exists_lem_24 p)
    simp only [convex_measure_eq_lem_3732, ConvexMeasureIncNs.convex_measure_eq_lem_6066, _root_.dist_smul, Fin.sum_univ_three] at this h₂ h₃ h₅
    rw [← _root_.dist_smul (B.g 6) (A.primeDef_126 p.1 w), ← ConvexMeasureIncNs.convex_measure_eq_lem_6066, convex_measure_eq_lem_4778, smul_inv_smul] at h₃
    dsimp only [Box.MatrixLinearNs2568] at h₅ ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370

import Proofs.CoreArithmetic.CoreArithmeticNs2088CoreArithmeticEq
import Proofs.PolynomialRings.ArtinGaloisNs2176PolynomialRingsCard
import Proofs.CoreArithmetic.CoreArithmeticNs3352CoreArithmetic3428
import Proofs.CoreArithmetic.CoreArithmeticNs2980CoreArithmeticEqPart2
import Proofs.CoreArithmetic.JMatrixLinearNs718

set_option autoImplicit false
set_option exponentiation.threshold 999
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3352
open PureShimura PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1968 PureShimuraBounds.Y CoreArithmeticNs2088
@[reducible] def polynomialRingsDef_452 (R₀ : ℕ) : MvpolyPolyStruct20 where
  F x := ack 6 (x + R₀)
  mono _ _ h := ack_mono_right 6 (Nat.add_le_add_right h _)
  le x := ack_mono_right 6 (x.le_add_right _)
  artin_galois_eq_lem_2136 a := ⟨(PureShimuraBounds.C.CoreArithmeticNs1386 · a), MatrixLinearNs2610.artin_galois_eq_lem_9770⟩
  derivDef_58 D := .convexMeasureDef_16 fun R => CoreArithmeticNs3740.ArtinGaloisNs72 D → ∃ c ≤ R, coreArithmeticDef_1044 D c
  lc S D := .convexMeasureDef_16 (ArtinGaloisNs846 S D)
  primeDef_224 _ _ _ := fun ⟨_, l, h⟩ => ⟨let ⟨_, _, h, _⟩ := h.env; h.2.1.trans l, poly_iff_of_inj_lem h.hasDerivDef_8 l⟩
variable {R₀ R : ℕ}
theorem MatrixLinearNs298 (j : ℕ) (h : R₀ ≤ R) : A j R₀ ≤ A j R := (ack_mono_right 6 : Monotone (ack 6)).iterate j h
theorem top {P : ℕ → Prop} (h : ∃ c ≤ R₀, P c) : letI := polynomialRingsDef_452 R₀; WittSubspaceNs304 .top (convex_measure_le_lem_54 1) CoreArithmeticNs3798 P :=
  letI := polynomialRingsDef_452 R₀
  let ⟨c, a, b⟩ := h
  .intro c (b := ⟨fun R _ => (a.trans ((R₀.le_add_left R).trans (lt_ack_right 6 _).le)).trans (mono_eq_lem_126 (j := 1) (by decide) le_rfl)⟩) b
theorem polynomial_rings_prop_lem_16 (o : SchemesCurvesNs36) (a : ArtinGaloisNs2270.IsSumExistsPred4 R₀) : @PolynomialRingsNs2228 (polynomialRingsDef_452 R₀) :=
  letI := polynomialRingsDef_452 R₀
  { env := fun S D s => by
      obtain ⟨⟨g, c, ζ⟩, u, h⟩ := (IsMvpolyPolyLtPred4 (S := (PolynomialRingsNs2010 S D).core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 D)) (k := convex_measure_le_lem_54 1) (F := fun x => (CoreArithmeticNs3798 x.1).core_arithmetic_eq_lem_264 ((CoreArithmeticNs3798 x.2.1).core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 x.2.2)))
        (P := fun x : CoreArithmeticNs3436 D (S.C D) × ℕ × ℂ => IsAlgebraic ℚ x.2.2 ∧ ∀ (p : ℕ) [Fact p.Prime] (v : PolynomialRingsNs1684.ArtinGaloisNs2550 p), x.2.1 < p → ArtinGaloisNs1064.LinearRecurrenceNatNs8 v →
          v.σ x.2.2 = x.2.2 → ∃ e : ConvexMeasureNs1330 D (S.C D) p, e.v = v ∧ e.toCoreArithmeticNs3436 = x.1) 0 (let ⟨g, c, ζ, h⟩ := core_arithmetic_eq_lem_24010 o S D s; ⟨(g, c, ζ), h⟩)
        fun R _ ⟨⟨R', l, i⟩, _⟩ => let ⟨g, ζ, u, v, w⟩ := i.env; let u := MatrixLinearNs2610.matrix_linear_subset_lem_74 u l
          ⟨(g, R', ζ), ⟨⟨u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1, fun a => u.2.2.2.2.2.2 _ a.2⟩, l, poly_iff_of_inj_lem v l⟩, MatrixLinearNs2610.bij_iff_lem v, w⟩).ex
      exact .intro g (b := ⟨fun R s => (u.le R s).1⟩) (.intro c (b := ⟨fun R s => (u.le R s).2.1⟩) (.intro ζ (b := ⟨fun R s => (u.le R s).2.2⟩) h))
    ExpStruct28 := fun S D c => mvpoly_poly_coeff_ne_zero_lem 0 (core_arithmetic_eq_lem_22956 o S D c) fun _ _ ⟨⟨_, l, i⟩, _⟩ => (i.artin_galois_eq_lem_2130 c).1.imp fun _ h => ⟨h.1.trans l, h.2⟩
    zmodZmodDef_192 := fun D c => mvpoly_poly_coeff_ne_zero_lem 0 (core_arithmetic_eq_lem_11122 o D c) fun _ _ ⟨_, _, l, i⟩ => (i c).imp fun _ h => ⟨h.1.trans l, h.2⟩
    ch := top a.2.1
    hd := top a.2.2
    core_arithmetic_eq_lem_13294 := fun D C s K N g d J f => mvpoly_poly_coeff_ne_zero_lem 7 (core_arithmetic_eq_lem_17848 o D C s K N g d J f) fun R b ⟨c, t, u, v, w⟩ =>
      ⟨_, le_rfl, core_arithmetic_eq_lem_13294 (ArtinGaloisNs2176.matrix_linear_nonempty_lem_12 PureShimuraBounds.K.CoreArithmeticNs186.polynomial_rings_eq_lem_1386) D C s K N g R f b c t d J u v w⟩
    gen := fun {D C} s {K N} g f ζ z => artin_galois_eq_lem_736 5 (AbelianHeightsNs490.gen (core_arithmetic_eq_lem_10382 o) g z) fun R b ⟨c, t, u, v⟩ =>
      let ⟨n, l, h⟩ := ArtinGaloisNs2176.gen PureShimuraBounds.K.CoreArithmeticNs186.affineHeight (ArtinGaloisNs2176.matrix_linear_nonempty_lem_12 PureShimuraBounds.K.CoreArithmeticNs186.polynomial_rings_eq_lem_1386) D C s K N g R f b c t ζ u v; ⟨n, ArtinGaloisNs2270.IsIdealAbsExistsPred l, _, le_rfl, h⟩
    hb := fun S D s t => mvpoly_poly_coeff_ne_zero_lem 30 (core_arithmetic_eq_lem_9140 o S D s t) fun _ _ ⟨⟨R, l, i⟩, _⟩ => (core_arithmetic_prop_lem_3428 (core_arithmetic_eq_lem_3994 o) (core_arithmetic_eq_lem_7528 o) (core_arithmetic_eq_lem_2672 o)
      (core_arithmetic_eq_lem_9182 o) (core_arithmetic_eq_lem_5142 o) (core_arithmetic_eq_lem_21012 o) (core_arithmetic_eq_lem_25492 o) S D R s t i).imp fun _ h => ⟨h.1.trans (MatrixLinearNs298 _ l), h.2⟩
    cn := CoreArithmeticNs2980.linear_recurrence_mem_lem_52
    IsNormAbsLtPred := CoreArithmeticNs2980.linear_recurrence_eq_lem_132 (core_arithmetic_eq_lem_9706 o) (core_arithmetic_eq_lem_8362 o) (core_arithmetic_eq_lem_24894 o) (CoreArithmeticNs2980.core_arithmetic_eq_lem_12704 (core_arithmetic_eq_lem_21716 o))
    ce := CoreArithmeticNs2980.core_arithmetic_eq_lem_7218 (core_arithmetic_eq_lem_9706 o) (core_arithmetic_eq_lem_8362 o) }
theorem abs_le_of_mono_lem_12 {h : ℕ} (b : ContainsSpecialLinear R) (e : h ≤ 99 := by decide) : letI := polynomialRingsDef_452 R; MatrixLinearNs2282 (convex_measure_le_lem_54 h) R ≤ ack 8 R := by
  letI := polynomialRingsDef_452 R
  have t : ∀ x, 2 ^ (x + 2) ≤ ack 3 x := fun x => by have := Nat.two_pow_pos x; rw [ack_three, pow_add, pow_add]; omega
  have a : ∀ k, MatrixLinearNs2282 k R ≤ A (2 * k) R := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k i =>
      have := matrix_linear_le_lem_576 k R
      have := @Nat.lt_two_pow_self (MatrixLinearNs2282 k R)
      rw [MatrixLinearNs2282, Function.iterate_succ_apply', mul_add, ArtinGaloisNs2270.core_arithmetic_eq_lem_4466, ArtinGaloisNs2270.core_arithmetic_eq_lem_4466]
      exact ack_mono_right 6 (le_trans (by rw [pow_add]; unfold MatrixLinearNs2282 at *; omega) ((t _).trans (ack_le_ack (by decide) i)))
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((by decide : 1 ≤ 65536).trans b)
  have c : convex_measure_le_lem_54 h ≤ 2 ^ (r - 1) := ((Nat.pow_le_pow_left (show Nat.pow 10 100 ≤ 2 ^ 400 by decide) h).trans_eq (pow_mul 2 400 h).symm).trans
    (Nat.pow_le_pow_right two_pos (by unfold ContainsSpecialLinear at b; omega))
  have d := @Nat.lt_two_pow_self r
  have f : 2 ^ (r - 1) ≤ 2 ^ r := Nat.pow_le_pow_right two_pos (r.sub_le 1)
  rw [ack_succ_succ 7]
  exact (a _).trans ((J.polynomial_rings_le_lem_856 6 _ _).trans (ack_mono_right 7 (le_trans (by rw [pow_add]; omega) ((t r).trans (ack_mono_left r (by decide))))))
theorem exit : AbsStruct26 := fun w S D R r₀ _ s i r2 l => by
  letI := polynomialRingsDef_452 R
  have o : SchemesCurvesNs36 := ⟨w.schemesCurvesDef_654, w.ch⟩
  haveI := polynomial_rings_prop_lem_16 o i.abs
  have x : ((PolynomialRingsNs2010 S D).core_arithmetic_eq_lem_264 ((CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 r₀))).p R :=
    ⟨⟨R, le_rfl, i⟩, ⟨⟨R, le_rfl, let ⟨_, _, h, _⟩ := i.env; h.1⟩, R, le_rfl, fun c => (i.artin_galois_eq_lem_2130 c).2.1⟩, l⟩
  refine ⟨?_, fun t => ?_⟩
  · obtain ⟨c, h⟩ := (core_arithmetic_eq_lem_11076 o S D s r₀ r2).core_arithmetic_eq_lem_15082
    obtain ⟨c', a, h⟩ := h.core_arithmetic_eq_zero_lem_8 x
    obtain ⟨ζ, b, h⟩ := h.core_arithmetic_eq_zero_lem_8 x
    exact ⟨c, c', a.trans (abs_le_of_mono_lem_12 i.abs.1), ζ, poly_iff_of_inj_lem b (abs_le_of_mono_lem_12 i.abs.1), h⟩
  · obtain ⟨c, h⟩ := (core_arithmetic_eq_lem_13918 o S (core_arithmetic_eq_lem_24810 o) D s t r₀ r2).core_arithmetic_eq_lem_15082
    obtain ⟨c', a, h⟩ := h.core_arithmetic_eq_zero_lem_8 x
    exact ⟨c, c', a.trans (abs_le_of_mono_lem_12 i.abs.1), h⟩
end PureShimuraBounds.CoreArithmeticNs3352

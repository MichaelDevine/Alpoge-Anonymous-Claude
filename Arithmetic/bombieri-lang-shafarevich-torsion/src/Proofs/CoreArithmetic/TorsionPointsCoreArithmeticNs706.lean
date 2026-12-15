import Proofs.SchemesCurves.TorsionPointsIntegralExists
import Proofs.CoreArithmetic.TorsionPointsMatrixLinearNs2264

set_option autoImplicit false
noncomputable section
namespace TorsionPoints
open AbelianSetting Module Matrix CategoryTheory MonObj
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure CoreArithmeticNs706 : Prop where
  polynomial_rings_ne_zero_of_matrix_abs_lem : IsArtinGaloisExistsPred476
  num : CoreArithmeticNs938
  card_le_of_mvpoly_poly_lem_20 : TensorLiouvilleNs22
  bas : IsMvpolyPolySumExistsPred10
  polynomialRingsDef_528 : IsPolyDiscrFinrankExistsPred2
  matrixLinearDef_1116 : MvpolyPolyCoeffStruct60
  matrix_linear_eq_of_mvpoly_poly_lem_274 : IsMvpolyPolyDerivIffPred2
  matrix_linear_prop_lem_2132 : IsIdealPrimeSumFrequentlyPred
  schemes_curves_eq_lem_1618 : IsSchemesCurvesEqPred294
  up : TensorLiouvilleNs96
  schemes_curves_eq_lem_3080 : IsSchemesCurvesEqPred274
  core_arithmetic_eq_lem_2488 : IsFinrankExistsPred174
  res : CoreArithmeticNs1856
  convex_measure_exists_lem_240 : IsAnalyticExistsPred8
  tendsto_eq_lem_376 : MatrixStruct92
  schemes_curves_eq_lem_3722 : CoreArithmeticNs3928
  schemes_curves_eq_lem_968 : IsSchemesCurvesEqPred52
  tsub : IsSchemesCurvesEqPred328
  schemes_curves_exists_lem_294 : IsSchemesCurvesLePred22
  combinatorics_graph_eq_lem_4596 : CombinatoricsGraphNs588

theorem core_arithmetic_eq_lem_23580 {K : Ground} {A : AbelianVariety K} {g} (Φ : MatrixLinearNs718 A g) (u) : IsMatrixInjIffPred (Φ.up u) := fun n =>
  ⟨u.injective.comp (Φ.IsMatrixMatrixExistsPred12 n).1, fun P => by
    obtain ⟨Q, rfl⟩ := u.surjective P
    rw [← map_pow, u.map_eq_one_iff, ← (Φ.IsMatrixMatrixExistsPred12 n).2]
    exact exists_congr fun _ => u.injective.eq_iff⟩

namespace CoreArithmeticNs706
variable (o : CoreArithmeticNs706) {g d R : ℕ} (s : Sc (32 * (g + 1) ^ 2) R)
include o s

omit o in
theorem le : 4 * g ≤ R := (s.2 g (by nlinarith)).2.2

theorem convexMeasureDef_48 {K : Ground} [NumberField K] (A B : AbelianVariety K) (e : Algebraic2 →+* ℂ) (l : finrank ℚ K ≤ d)
    (a : A.primeSpectrumDef_2 ≤ g) (b : B.primeSpectrumDef_2 ≤ g) {Φ : MatrixLinearNs718 A A.primeSpectrumDef_2} {Φ' : MatrixLinearNs718 B B.primeSpectrumDef_2} (p : Real e Φ)
    (p' : Real e Φ') : ∃ (k : AlgClosureLoc10) (r : SchemesCurvesNs450 k →* CoreArithmeticNs92 K) (c : _), TensorRestricts e r ∧ IsCoreArithmeticEqPred1126 c ∧ CoreArithmeticNs66 Φ.L Φ'.L r c (tensorPower 61 R d) := by
  have q := le s
  obtain ⟨k₁, f₁, d₁, m₁, h₁⟩ := o.core_arithmetic_eq_lem_2488 K A A e _ Φ R p s.1 (by omega)
  obtain ⟨k₂, f₂, d₂, -, h₂⟩ := o.core_arithmetic_eq_lem_2488 K B B e _ Φ' R p' s.1 (by omega)
  obtain ⟨k, l₁, l₂, f, IsHasSumEqPred, c, hc⟩ := o.polynomialRingsDef_528 k₁ k₂ f₁ f₂
  obtain ⟨r, hr⟩ := o.res K e k fun x => l₁ (m₁ x)
  obtain ⟨χ, hχ⟩ := o.matrix_linear_eq_of_mvpoly_poly_lem_274 K
  refine ⟨k, r, c, hr, hc, (o.polynomial_rings_ne_zero_of_matrix_abs_lem _ _ _ Φ.L Φ'.L g R k r c χ (by simp; omega) (by simp; omega) s f hc
    ⟨hχ A e _ Φ p, o.matrix_linear_prop_lem_2132 K A A e _ _ Φ Φ p p, h₁ k l₁ r hr⟩ ⟨hχ B e _ Φ' p', o.matrix_linear_prop_lem_2132 K B B e _ _ Φ' Φ' p' p', h₂ k l₂ r hr⟩
    (o.matrix_linear_prop_lem_2132 K A B e _ _ Φ Φ' p p') (o.matrix_linear_prop_lem_2132 K B A e _ _ Φ' Φ p' p)).mono
    (o.num.1 60 2 61 R _ _ s.1 (by omega) (by omega) (IsHasSumEqPred.trans (le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul
      (d₁.trans (Nat.mul_le_mul_left _ l)) (d₂.trans (Nat.mul_le_mul_left _ l))) 2)
      ((o.num.2.1 0 R d s.1).2.2 0 (Nat.zero_le _)).2.2)))⟩

theorem core_arithmetic_le_lem_104 (h : tensorPower 99 R d ≤ bound g d) : tensorPower 61 R d ≤ bound g d ∧ tensorPower 1 R (tensorPower 61 R d) ≤ bound g d :=
  ⟨(o.num.1 61 0 99 R _ _ s.1 (by omega) (by omega) (o.num.2.1 0 R _ s.1).1).trans h,
    (o.num.1 1 61 99 R _ _ s.1 (by omega) (by omega) le_rfl).trans h⟩
end CoreArithmeticNs706

theorem matrix_linear_eq_lem_8706 {α : Type} {S T : Set α} {a b : ℕ} (h : T.encard ≤ a) (l : a ≤ b) (s : S ⊆ T) :
    ∃ F : Finset α, F.card ≤ b ∧ ∀ x, x ∈ F ↔ x ∈ S := by
  have f := (Set.finite_of_encard_le_coe h).subset s
  refine ⟨f.toFinset, le_trans (ENat.natCast_le_natCast.1 ?_) l, fun _ => f.mem_toFinset⟩
  rw [← f.encard_eq_coe_toFinset_card]
  exact (Set.encard_le_encard s).trans h

theorem finrank_abs_eq_lem (o : CoreArithmeticNs706) : IsFinrankCardExistsPred10 := fun g d => by
  rcases d.eq_zero_or_pos with rfl | d₀
  · exact ⟨∅, Nat.zero_le _, by simp, fun K _ A l => absurd l finrank_pos.not_ge⟩
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.core_arithmetic_le_lem_104 s (h d d₀)
  have q := CoreArithmeticNs706.le s
  obtain ⟨S, c, m⟩ := matrix_linear_eq_lem_8706 (S := {O | Order (tensorPower 61 R d) O ∧ IsSaturated O.toAddSubgroup})
    (o.card_le_of_mvpoly_poly_lem_20 (Fin g ⊕ Fin g) R (tensorPower 61 R d) s.1 (by simp; omega)).1 z.2 fun _ b => ⟨b.1.1, b.2⟩
  refine ⟨S, c, fun O b => ((m O).1 b).1.mono z.1, ?_⟩
  rintro K _ A l rfl
  obtain ⟨e, -⟩ := (o.convex_measure_exists_lem_240 K A A (Classical.arbitrary _)).1
  obtain ⟨Φ, p⟩ := o.matrixLinearDef_1116 K A A e
  obtain ⟨u, hu⟩ := o.up K A A
  obtain ⟨k, r, c, -, -, P⟩ := o.convexMeasureDef_48 s A A e l le_rfl le_rfl p p
  obtain ⟨v, O, a₁, a₂, a₃⟩ := P.ord ⊥
  obtain ⟨v', O', b₁, b₂, b₃⟩ := P.ord ⊤
  exact ⟨⟨O, (m O).2 ⟨a₁, a₂⟩, o.tendsto_eq_lem_376 _ _ _ _ _ _ v O (core_arithmetic_eq_lem_23580 Φ u) (o.schemes_curves_eq_lem_3080 K A A e _ _ Φ Φ u u p p hu hu) a₃⟩,
    O', (m O').2 ⟨b₁, b₂⟩, o.tendsto_eq_lem_376 _ _ _ A.toGrp _ _ v' O' Φ.IsMatrixMatrixExistsPred12 (o.schemes_curves_eq_lem_1618 K A A e _ _ Φ Φ p p) b₃⟩

theorem finrank_abs_eq_lem_10 (o : CoreArithmeticNs706) : IsFinrankCardExistsPred6 := fun g d => by
  rcases d.eq_zero_or_pos with rfl | d₀
  · exact ⟨∅, Nat.zero_le _, by simp, fun K _ A l => absurd l finrank_pos.not_ge⟩
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.core_arithmetic_le_lem_104 s (h d d₀)
  have q := CoreArithmeticNs706.le s
  obtain ⟨S, c, m⟩ := matrix_linear_eq_lem_8706 (o.card_le_of_mvpoly_poly_lem_20 (Fin g ⊕ Fin g) R (tensorPower 61 R d) s.1 (by simp; omega)).2 z.2 subset_rfl
  refine ⟨S, c, fun x b => SchemesCurvesNs262.mono z.1 ((m x).1 b), ?_⟩
  rintro K _ A l rfl σ
  obtain ⟨⟨e, rfl⟩, a, b⟩ := o.convex_measure_exists_lem_240 K A A σ
  refine ⟨a, fun Λ hΛ => ?_⟩
  obtain ⟨Φ, p⟩ := o.matrixLinearDef_1116 K A A e
  obtain ⟨k, r, c, -, -, P⟩ := o.convexMeasureDef_48 s A A e l le_rfl le_rfl p p
  obtain ⟨v, j, E, a₁, a₂, a₃⟩ := P.matrix_linear_eq_lem_5466
  obtain ⟨Q, hQ⟩ := b e _ Φ Λ p hΛ
  exact ⟨_, j, E, o.bas _ _ Λ Q _ j v hQ a₁, a₂, (m _).2 a₃⟩

theorem artin_galois_prop_lem_1618 (o : CoreArithmeticNs706) : PolynomialRingsNs24 := fun g d K _ A B l a b => by
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.core_arithmetic_le_lem_104 s (h d (finrank_pos.trans_le l))
  have q := CoreArithmeticNs706.le s
  obtain ⟨e, -⟩ := (o.convex_measure_exists_lem_240 K A A (Classical.arbitrary _)).1
  obtain ⟨Φ, p⟩ := o.matrixLinearDef_1116 K A A e
  obtain ⟨Φ', p'⟩ := o.matrixLinearDef_1116 K B B e
  obtain ⟨u, hu⟩ := o.up K A A
  obtain ⟨u', hu'⟩ := o.up K B B
  obtain ⟨k, r, c, hr, hc, P⟩ := o.convexMeasureDef_48 s A B e l a b p p'
  have w : tensorPower 61 R d ^ card (CoreArithmeticNs2522.ConvexMeasureNs60 A.primeSpectrumDef_2) ≤ bound g d :=
    ((o.num.2.1 0 R _ s.1).2.2 _ (by simp; omega)).2.1.trans z.2
  have P' := P.mono z.1
  have D := o.schemes_curves_eq_lem_1618 K A B e _ _ Φ Φ' p p'
  have D₀ := o.schemes_curves_eq_lem_1618 K A A e _ _ Φ Φ p p
  have T := o.schemes_curves_exists_lem_294 K A A e _ Φ k r c _ _ hr hc w P.tor
  exact ⟨⟨o.schemes_curves_eq_lem_3722 _ _ _ _ A.toGrp B.toGrp _ _ _ _ _ Φ.IsMatrixMatrixExistsPred12 Φ'.IsMatrixMatrixExistsPred12 D w (P.iso ⊤),
    o.schemes_curves_eq_lem_3722 _ _ _ _ _ _ _ _ _ _ _ (core_arithmetic_eq_lem_23580 Φ u) (core_arithmetic_eq_lem_23580 Φ' u') (o.schemes_curves_eq_lem_3080 K A B e _ _ Φ Φ' u u' p p' hu hu') w (P.iso ⊥)⟩,
    (o.schemes_curves_eq_lem_968 K A B _ _ Φ Φ' _).1 D P'.core_arithmetic_le_lem_5018, o.tsub K A A _ Φ _ D₀ P'.sub P'.mvpoly_poly_ideal_eq_zero_lem_18, (o.schemes_curves_eq_lem_968 K A B _ _ Φ Φ' _).2 D₀ P'.IsAbsExistsPred156,
    T, o.combinatorics_graph_eq_lem_4596 K A A Φ _ T⟩

end TorsionPoints

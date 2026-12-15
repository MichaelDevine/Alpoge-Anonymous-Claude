module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart28

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Lift
open CoreArithmeticNs3666 CoreArithmeticNs176

def convexMeasureDef_714 {Γ : Type} (Z : towerBound → Γ) (I : Finset CombinatoricsGraphNs16) : Subgroup convexMeasureDef_312 where
  carrier := {g | convex_measure_eq_lem_1760 g Z = Z ∧ Renaming g.1 I}
  mul_mem' hg hh := ⟨convex_measure_iff_lem_130.2 (mul_mem (convex_measure_iff_lem_130.1 hg.1) (convex_measure_iff_lem_130.1 hh.1)), hg.2.mul hh.2⟩
  one_mem' := ⟨rfl, Renaming.mvpoly_poly_eq_lem I⟩
  inv_mem' hg := ⟨convex_measure_iff_lem_130.2 (inv_mem (convex_measure_iff_lem_130.1 hg.1)), hg.2.core_arithmetic_eq_lem_90⟩

theorem convex_measure_eq_lem_994 {Γ : Type} (Z : towerBound → Γ) (I : Finset CombinatoricsGraphNs16) : Finite (convexMeasureDef_714 Z I) :=
  have := convex_measure_eq_lem_6522 I
  Finite.of_injective (fun g : convexMeasureDef_714 Z I => (⟨g.1.1, g.2.2⟩ : convexMeasureDef_252 I))
    fun _ _ e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))

section Cone
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] [MulAction convexMeasureDef_312 X] [IsIsometricSMul convexMeasureDef_312 X]
  [SMulCommClass convexMeasureDef_312 ℝ≥0 X]

abbrev IsAbsMemPred4 (S : Subgroup convexMeasureDef_312) (u : X) : X := proj {y | ∀ g ∈ S, g • y = y} u

theorem abs_le_lem_1574 (S : Subgroup convexMeasureDef_312) : ConvexMeasureNs650 {y : X | ∀ g ∈ S, g • y = y} :=
  (closed_abs_mem_lem_4 (S : Set convexMeasureDef_312)).1.convex_measure_eq_of_closed_lem (closed_abs_mem_lem_4 _).2

theorem convex_measure_eventually_lem_26 (S : Subgroup convexMeasureDef_312) (u u' : X) : dist (IsAbsMemPred4 S u) (IsAbsMemPred4 S u') ≤ dist u u' := by
  simpa only [NNReal.coe_one, one_mul] using (convex_measure_exists_lem_332 (abs_le_lem_1574 (X := X) S)).dist_le_mul u u'

theorem convex_measure_eventually_lem_156 {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ I in atTop, dist (IsAbsMemPred4 (convexMeasureDef_714 Z I) u) (absDef_484 Z u) ≤ ε := by
  obtain ⟨I, -, h⟩ := abs_exists_lem_102 IsConvexMeasureExistsPred82 u hε ∅
  refine eventually_atTop.2 ⟨I, fun I' hI' => ?_⟩
  have e : {y : X | ∀ g ∈ convexMeasureDef_714 Z I', g • y = y} =
      {y | ∀ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g Z = Z → Renaming g.1 I' → g • y = y} :=
    Set.ext fun y => ⟨fun h g hg hr => h g ⟨hg, hr⟩, fun h g hg => h g hg.1 hg.2⟩
  rw [IsAbsMemPred4, e]
  exact h I' hI'

def IsConvexMeasureLePred50 {S : Subgroup convexMeasureDef_312} {N : ℕ} (θ : Fin N → S) (u : X) (i : ℕ) : X :=
  if h : i < N then (θ ⟨i, h⟩).1 • u else u

theorem convex_measure_le_lem_3490 (S : Subgroup convexMeasureDef_312) [Fintype S] {u : X} {R : ℝ} (hu : norm_integral_eq_of_measurable_lem u ≤ R) {N : ℕ}
    (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (convexMeasureDef_132 (IsConvexMeasureLePred50 θ u) N) (IsAbsMemPred4 S u) ^ 2) ≤ R ^ 2 / N := by
  have h0 : 0 ≤ norm_integral_eq_of_measurable_lem u := dist_nonneg
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow]
  exact (card_abs_sum_le_lem_34 S u hN).trans (by gcongr)

end Cone

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {C₀ : ℕ}

theorem convex_measure_eq_lem_2388 (P) {S : Subgroup convexMeasureDef_312} {N : ℕ} (θ : Fin N → S) (v : A.M.F) (i : ℕ) :
    A.primeDef_126 P (IsConvexMeasureLePred50 θ v i) = IsConvexMeasureLePred50 θ (A.primeDef_126 P v) i := by
  unfold IsConvexMeasureLePred50
  split_ifs
  exacts [convex_measure_eq_lem_3732 P _ v, rfl]

private theorem convex_measure_le_lem_2456 {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have x0 : 0 < l ^ c := pow_pos (by linarith) c
  have e : l ^ (5 * c + 1) = (l ^ c) ^ 5 * l := by rw [← pow_mul, pow_succ, mul_comm c]
  have MatrixLinearNs996 : 0 < N := by nlinarith [pow_pos x0 5]
  have key : 3 * (R ^ 2 / N) * (l ^ c) ^ 3 ≤ 1 := by
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_one MatrixLinearNs996]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hR 2) (pow_pos x0 3).le,
      pow_pos x0 5]
  rw [inv_pow, div_le_iff₀ (inv_pos.2 x0), show (l ^ c)⁻¹ ^ 2 * (l ^ c)⁻¹ = 1 / (l ^ c) ^ 3 by ring,
    le_div_iff₀ (by positivity)]
  exact key

theorem convex_measure_le_lem_1404 (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀) (c : ℕ) :
    ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (S : Subgroup convexMeasureDef_312) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (IsAbsMemPred4 S v) ≤ 2 * s.convexMeasureDef_126 c ∧
      ConvexMeasureNs2124 (2 * s.convexMeasureDef_126 c) fun p : PolynomialRingsNs922 C₀ s.J =>
        dist (A.primeDef_126 p.1 w) (IsAbsMemPred4 S (A.primeDef_126 p.1 v)) ≤ 2 * s.convexMeasureDef_126 c := by
  obtain ⟨C', ops⟩ := convex_measure_le_lem_1316 hA h₀ (5 * c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [ops, convex_measure_eventually_lem_46 3, convex_measure_lt_lem_288] with s ops hl ⟨_, _, pos, anti⟩ S _ v R B core_arithmetic_eq_lem_15176 hR hB
  have := Fintype.ofFinite S
  have matrixDef_726 := (core_arithmetic_eq_lem_15176.range.abs_le_lem_2132 (convex_measure_eq_lem_2252 A)).1
  obtain ⟨N, hN, hN'⟩ : ∃ N : ℕ, s.lam ^ (5 * c + 1) ≤ N ∧ (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have := Nat.ceil_lt_add_one (pow_pos (by linarith : (0 : ℝ) < s.lam) (5 * c + 1)).le
    have := one_le_pow₀ (n := 5 * c + 1) (by linarith : (1 : ℝ) ≤ s.lam)
    exact ⟨_, Nat.le_ceil _, by nlinarith [pow_succ s.lam (5 * c + 1)]⟩
  have MatrixLinearNs996 : 0 < N := Nat.cast_pos.1 ((pow_pos (by linarith) _).trans_le hN)
  have matrix_linear_le_lem_2338 : 3 * (R ^ 2 / N) / s.convexMeasureDef_126 c ≤ s.convexMeasureDef_126 c ^ 2 :=
    convex_measure_le_lem_2456 hl (dist_nonneg.trans matrixDef_726) hR hN
  have t1 : s.convexMeasureDef_126 c ≤ 1 := by simpa [Sc.convexMeasureDef_126] using anti (Nat.zero_le c)
  have matrix_linear_eq_lem_12402 : s.convexMeasureDef_126 (5 * c + 2) ≤ s.convexMeasureDef_126 c := anti (by omega)
  have sq : ∀ x : ℝ, x ^ 2 ≤ 3 * (R ^ 2 / N) / s.convexMeasureDef_126 c → 0 ≤ x → x ≤ s.convexMeasureDef_126 c := fun x hx h =>
    (pow_le_pow_iff_left₀ h (pos c).le two_ne_zero).1 (hx.trans matrix_linear_le_lem_2338)
  obtain ⟨θ, h_step_hyp_58218, hθ⟩ := ConvexMeasureNs2124.choice
    (fun θ : Fin N → S => dist (convexMeasureDef_132 (IsConvexMeasureLePred50 θ v) N) (IsAbsMemPred4 S v) ^ 2)
    (fun θ p => dist (convexMeasureDef_132 (IsConvexMeasureLePred50 θ (A.primeDef_126 p.1 v)) N) (IsAbsMemPred4 S (A.primeDef_126 p.1 v)) ^ 2)
    (fun _ => by positivity) (fun _ _ => by positivity) (convex_measure_le_lem_3490 S matrixDef_726 MatrixLinearNs996) (pos c)
    (ConvexMeasureNs2124.core_arithmetic_eq_lem_180 (le_refl 0) fun p => convex_measure_le_lem_3490 S ((convex_measure_eq_lem_1674 p.1 v).2.trans_le matrixDef_726) MatrixLinearNs996)
  obtain ⟨w, rat, sum_ne_zero_of_abs_lem, convexMeasureDef_102⟩ := ops (IsConvexMeasureLePred50 θ v) N R B MatrixLinearNs996
    (fun i hi => by rw [IsConvexMeasureLePred50, dif_pos hi]; exact core_arithmetic_eq_lem_15176.g hA _) hN'
    (hR.trans (pow_le_pow_right₀ (by linarith) (by omega))) hB
  have linear_recurrence_eq_lem_96 := sq _ (h_step_hyp_58218.trans (le_div_self (by positivity) (pos c) t1)) dist_nonneg
  refine ⟨w, rat, (dist_triangle _ _ _).trans (by linarith),
    (convexMeasureDef_102.core_arithmetic_eq_lem_264 hθ).mono (by linarith) fun p hp => ?_⟩
  rw [congrArg (convexMeasureDef_132 · N) (funext (convex_measure_eq_lem_2388 p.1 θ v))] at hp
  linarith [sq _ hp.2 dist_nonneg,
    dist_triangle (A.primeDef_126 p.1 w) (convexMeasureDef_132 (IsConvexMeasureLePred50 θ (A.primeDef_126 p.1 v)) N) (IsAbsMemPred4 S (A.primeDef_126 p.1 v))]

end PlacedTensorLiouville.MatrixLinearNs370.Lift

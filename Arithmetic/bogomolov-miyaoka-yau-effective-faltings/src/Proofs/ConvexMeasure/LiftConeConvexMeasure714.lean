module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart2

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
  haveI := convex_measure_eq_lem_6522 I
  Finite.of_injective (fun g : convexMeasureDef_714 Z I => (⟨g.1.1, g.2.2⟩ : convexMeasureDef_252 I)) fun _ _ h =>
    Subtype.ext (Subtype.ext (Subtype.mk.inj h))

section Cone
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] [MulAction convexMeasureDef_312 X] [IsIsometricSMul convexMeasureDef_312 X]
  [SMulCommClass convexMeasureDef_312 ℝ≥0 X]

abbrev IsAbsMemPred4 (S : Subgroup convexMeasureDef_312) (u : X) : X := proj {y | ∀ g ∈ S, g • y = y} u

theorem abs_le_lem_1574 (S : Subgroup convexMeasureDef_312) : ConvexMeasureNs650 {y : X | ∀ g ∈ S, g • y = y} :=
  (closed_abs_mem_lem_4 (S : Set convexMeasureDef_312)).1.convex_measure_eq_of_closed_lem (closed_abs_mem_lem_4 (S : Set convexMeasureDef_312)).2
theorem convex_measure_eventually_lem_26 (S : Subgroup convexMeasureDef_312) (u u' : X) : dist (IsAbsMemPred4 S u) (IsAbsMemPred4 S u') ≤ dist u u' := by
  simpa only [NNReal.coe_one, one_mul] using (convex_measure_exists_lem_332 (abs_le_lem_1574 S)).dist_le_mul u u'

theorem convex_measure_eventually_lem_156 {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ I in atTop, dist (IsAbsMemPred4 (convexMeasureDef_714 Z I) u) (absDef_484 Z u) ≤ ε := by
  obtain ⟨I, -, hI⟩ := abs_exists_lem_102 IsConvexMeasureExistsPred82 u hε ∅
  filter_upwards [eventually_ge_atTop I] with I' hI'
  have e : {y : X | ∀ g ∈ convexMeasureDef_714 Z I', g • y = y} = {y | ∀ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g Z = Z → Renaming g.1 I' → g • y = y} :=
    Set.ext fun _ => ⟨fun h g h₁ h₂ => h g ⟨h₁, h₂⟩, fun h g hg => h g hg.1 hg.2⟩
  rw [IsAbsMemPred4, e]
  exact hI I' hI'

def IsConvexMeasureLePred50 {S : Subgroup convexMeasureDef_312} {N : ℕ} (θ : Fin N → S) (u : X) (i : ℕ) : X :=
  if h : i < N then (θ ⟨i, h⟩).1 • u else u

theorem convex_measure_le_lem_3490 (S : Subgroup convexMeasureDef_312) [Fintype S] {u : X} {R : ℝ} (hu : norm_integral_eq_of_measurable_lem u ≤ R) {N : ℕ} (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (convexMeasureDef_132 (IsConvexMeasureLePred50 θ u) N) (IsAbsMemPred4 S u) ^ 2) ≤ R ^ 2 / N := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine (card_abs_sum_le_lem_34 S u hN).trans ?_
  gcongr
  exact convex_measure_eq_zero_lem_728 u
end Cone

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {C₀ : ℕ}

theorem convex_measure_eq_lem_2388 (P) {S : Subgroup convexMeasureDef_312} {N : ℕ} (θ : Fin N → S) (v : A.M.F) (i : ℕ) :
    A.primeDef_126 P (IsConvexMeasureLePred50 θ v i) = IsConvexMeasureLePred50 θ (A.primeDef_126 P v) i := by
  unfold IsConvexMeasureLePred50
  split_ifs
  exacts [convex_measure_eq_lem_3732 P _ v, rfl]

private theorem convex_measure_le_lem_2456 {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  have val_fld_4070 : 0 < N := lt_of_lt_of_le (by positivity) hN
  calc 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ l * ((l ^ c) ^ 2 / l ^ (5 * c + 1)) / l⁻¹ ^ c := by gcongr
    _ = (l⁻¹ ^ c) ^ 2 := by
      simp only [inv_pow]
      field_simp
      ring

theorem convex_measure_le_lem_1404 (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (S : Subgroup convexMeasureDef_312) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (IsAbsMemPred4 S v) ≤ 2 * s.convexMeasureDef_126 c ∧
      ConvexMeasureNs2124 (2 * s.convexMeasureDef_126 c) fun p : PolynomialRingsNs922 C₀ s.J => dist (A.primeDef_126 p.1 w) (IsAbsMemPred4 S (A.primeDef_126 p.1 v)) ≤ 2 * s.convexMeasureDef_126 c := by
  obtain ⟨C', hC'⟩ := convex_measure_le_lem_1316 hA h₀ (5 * c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [hC', convex_measure_eventually_lem_46 3, convex_measure_lt_lem_288] with s mean hl ⟨_, _, pos, anti⟩ S _ v R B core_arithmetic_eq_lem_15176 hR hB
  have := Fintype.ofFinite S
  have h1 : 1 ≤ s.lam := by linarith
  set N := ⌈s.lam ^ (5 * c + 1)⌉₊
  have low : s.lam ^ (5 * c + 1) ≤ N := Nat.le_ceil _
  have hN : 0 < N := Nat.ceil_pos.2 (by positivity)
  have up : (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have : (N : ℝ) < s.lam ^ (5 * c + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    have : 1 ≤ s.lam ^ (5 * c + 1) := one_le_pow₀ h1
    rw [pow_succ s.lam (5 * c + 1)]
    nlinarith
  have abs_sum_le_lem_246 : norm_integral_eq_of_measurable_lem v ≤ R := (core_arithmetic_eq_lem_15176.range.abs_le_lem_2132 A.mass).1
  have small := convex_measure_le_lem_2456 hl ((convex_measure_eq_zero_lem_728 v).trans abs_sum_le_lem_246) hR low
  have h_le_hyp_8912 : s.convexMeasureDef_126 c ≤ 1 := by simpa [Sc.convexMeasureDef_126] using anti (Nat.zero_le c)
  have h_step_hyp_59644 : s.convexMeasureDef_126 (5 * c + 2) ≤ s.convexMeasureDef_126 c := anti (by omega)
  obtain ⟨θ, hθ, h_mem_hyp_4152⟩ := ConvexMeasureNs2124.choice (C₀ := C₀) (J := s.J) (ε' := 0)
    (fun θ : Fin N → S => dist (convexMeasureDef_132 (IsConvexMeasureLePred50 θ v) N) (IsAbsMemPred4 S v) ^ 2)
    (fun θ p => dist (convexMeasureDef_132 (IsConvexMeasureLePred50 θ (A.primeDef_126 p.1 v)) N) (IsAbsMemPred4 S (A.primeDef_126 p.1 v)) ^ 2)
    (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (convex_measure_le_lem_3490 S abs_sum_le_lem_246 hN) (pos c)
    (ConvexMeasureNs2124.core_arithmetic_eq_lem_180 le_rfl fun p => convex_measure_le_lem_3490 S ((convex_measure_eq_lem_1674 p.1 v).2.trans_le abs_sum_le_lem_246) hN)
  have rat : ∀ i < N, IsRat d (IsConvexMeasureLePred50 θ v i) R B := fun i hi => by
    rw [IsConvexMeasureLePred50, dite_eq_left hi]
    exact core_arithmetic_eq_lem_15176.g hA _
  obtain ⟨w, hw, sum_ne_zero_of_abs_lem, h_step_hyp_38958⟩ := mean _ N R B hN rat up (hR.trans (pow_le_pow_right₀ h1 (by omega))) hB
  refine ⟨w, hw, ?_, (h_step_hyp_38958.core_arithmetic_eq_lem_264 h_mem_hyp_4152).mono (by linarith) fun p ⟨h₁, h₂⟩ => ?_⟩
  · have : dist (convexMeasureDef_132 (IsConvexMeasureLePred50 θ v) N) (IsAbsMemPred4 S v) ≤ s.convexMeasureDef_126 c :=
      (sq_le_sq₀ dist_nonneg (pos c).le).1 (hθ.trans ((le_div_self (by positivity) (pos c) h_le_hyp_8912).trans small))
    linarith [dist_triangle w (convexMeasureDef_132 (IsConvexMeasureLePred50 θ v) N) (IsAbsMemPred4 S v)]
  · simp only [convex_measure_eq_lem_2388] at h₁
    have := (sq_le_sq₀ dist_nonneg (pos c).le).1 (h₂.trans small)
    linarith [dist_triangle (A.primeDef_126 p.1 w) (convexMeasureDef_132 (IsConvexMeasureLePred50 θ (A.primeDef_126 p.1 v)) N) (IsAbsMemPred4 S (A.primeDef_126 p.1 v))]

end PlacedTensorLiouville.MatrixLinearNs370.Lift

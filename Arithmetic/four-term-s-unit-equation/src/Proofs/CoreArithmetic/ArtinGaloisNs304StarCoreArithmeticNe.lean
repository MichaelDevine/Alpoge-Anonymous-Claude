import Proofs.CombinatoricsGraph.ArtinGaloisNs304GermCombinatoricsGraphEq

noncomputable section
namespace Arithmetic2.ArtinGaloisNs304
open Arithmetic2.CoreArithmeticNs2070 Classical
namespace CombinatoricsGraphNs606

section Star
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
  (H : ComplexAnalyticNs64 l D z c) {a ρ : PadicAlgCl p} (h : ConvexMeasureNs1540 c a ρ) (o : Bool)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem core_arithmetic_ne_zero_lem_440 (g : F) : matrixLinearDef_900 (convexMeasureDef_860 H h o g) = matrixLinearDef_900 (H.v a ρ g) := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero]
  · exact (combinatorics_graph_ne_zero_lem_176 H h o hg).2.1

theorem core_arithmetic_eq_zero_lem_892 {g : F} (hg : g ≠ 0) {n : ℤ} (hn : PolynomialRingsNs1906 H a ρ o g n) : IsPolynomialRingsIffPred48 (convexMeasureDef_860 H h o g) = n :=
  (combinatorics_graph_ne_zero_lem_176 H h o hg).2.2.2 n hn

theorem core_arithmetic_eq_zero_lem_450 (t : K) : IsPolynomialRingsIffPred48 (convexMeasureDef_860 H h o (ι t)) = 0 := by
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero]; exact combinatorics_graph_iff_lem_156.2
  · exact core_arithmetic_eq_zero_lem_892 H h o ((map_ne_zero _).2 ht) (combinatorics_graph_lt_lem_382 H o t)

theorem abs_ne_zero_lem_88 {x : F} (hx : H.v a ρ x < 1) : convexMeasureDef_860 H h o x < 1 := by
  by_cases h0 : x = 0
  · rw [h0, map_zero]; exact zero_lt_one
  rw [← map_one (H.v a ρ), abs_lt_lem_12 H h0 one_ne_zero, map_one, combinatorics_graph_eq_zero_lem_122.1] at hx
  rw [← not_le, combinatorics_graph_iff_lem_286 one_ne_zero (combinatorics_graph_iff_lem_192 _ h0), core_arithmetic_ne_zero_lem_440, combinatorics_graph_eq_zero_lem_122.1]
  rintro (h' | h')
  exacts [absurd h' hx.not_gt, absurd h'.1 hx.ne']

theorem abs_exists_lem_14 (w : Valuation F Γ) {s : F} (hs : s ≠ 0) (n : ℤ) : IsPolynomialRingsIffPred48 (w (s ^ n)) = n * IsPolynomialRingsIffPred48 (w s) := by
  induction n using Int.induction_on with
  | zero => simp [combinatorics_graph_eq_zero_lem_122.2]
  | succ n ih =>
    rw [zpow_add_one₀ hs, map_mul, (combinatorics_graph_eq_lem_5830 (combinatorics_graph_iff_lem_192 _ (zpow_ne_zero _ hs)) (combinatorics_graph_iff_lem_192 _ hs)).2, ih]; ring
  | pred n ih =>
    rw [zpow_sub_one₀ hs, map_mul, (combinatorics_graph_eq_lem_5830 (combinatorics_graph_iff_lem_192 _ (zpow_ne_zero _ hs)) (combinatorics_graph_iff_lem_192 _ (inv_ne_zero hs))).2, ih,
      (combinatorics_graph_eq_lem_3772 w hs).2]; ring

theorem abs_ne_zero_lem_70 (g : F) (hg : convexMeasureDef_860 H h o g ≤ 1) : ∃ t : K, convexMeasureDef_860 H h o (g - ι t) < 1 := by
  rcases hg.lt_or_eq with hg | hg
  · exact ⟨0, by simpa using hg⟩
  have matrixLinearDef_936 : g ≠ 0 := fun e => by simp [e] at hg
  have s0 := mvpoly_poly_tot_deg_exists_lem_10 H h a
  have matrix_linear_le_lem_1054 : IsPolynomialRingsIffPred48 (convexMeasureDef_860 H h o (z - ι a)) ≠ 0 := by
    rw [core_arithmetic_eq_zero_lem_892 H h o s0 (norm_le_lem_268 H h o a)]
    have := norm_pos_iff.2 h.2.1
    cases o <;> simp [this]
  have key := propIndicator H h (fun g => ∃ (t : K) (n : ℤ) (x : F), t ≠ 0 ∧ convexMeasureDef_860 H h o (x - 1) < 1 ∧
      g = ι t * (z - ι a) ^ n * x) (fun t ht => ⟨t, 0, 1, ht, by simp, by simp⟩) ?_
    (fun x hx => ⟨1, 0, x, one_ne_zero, abs_ne_zero_lem_88 H h o (hx a ρ h), by simp⟩) ?_ ?_ g matrixLinearDef_936
  · obtain ⟨t, n, x, ht, hx, e⟩ := key
    have t0 : ι t ≠ 0 := (map_ne_zero _).2 ht
    have e1 : convexMeasureDef_860 H h o (ι t) * convexMeasureDef_860 H h o ((z - ι a) ^ n) = 1 := by
      rw [← hg, e, map_mul, map_mul, combinatorics_graph_eq_lem_3950 _ hx, mul_one]
    have e2 := (combinatorics_graph_eq_lem_5830 (combinatorics_graph_iff_lem_192 (convexMeasureDef_860 H h o) t0) (combinatorics_graph_iff_lem_192 (convexMeasureDef_860 H h o) (zpow_ne_zero n s0))).2
    rw [e1, combinatorics_graph_eq_zero_lem_122.2, core_arithmetic_eq_zero_lem_450, abs_exists_lem_14 _ s0, zero_add, eq_comm, mul_eq_zero] at e2
    obtain rfl := e2.resolve_right matrix_linear_le_lem_1054
    rw [zpow_zero, map_one, mul_one] at e1
    refine ⟨t, ?_⟩
    rw [e, zpow_zero, mul_one, ← mul_sub_one, map_mul, e1, one_mul]
    exact hx
  · intro α
    rcases lt_trichotomy (convexMeasureDef_860 H h o (ι (a - α))) (convexMeasureDef_860 H h o (z - ι a)) with t | t | t
    · refine ⟨1, 1, 1 + ι (a - α) / (z - ι a), one_ne_zero, ?_, ?_⟩
      · rw [add_sub_cancel_left, map_div₀]
        exact (div_lt_one₀ (zero_lt_iff.2 (combinatorics_graph_iff_lem_192 _ s0))).2 t
      · rw [map_one, one_mul, zpow_one, mul_add, mul_one, mul_div_cancel₀ _ s0, map_sub]; ring
    · exact absurd (t ▸ core_arithmetic_eq_zero_lem_450 H h o _) matrix_linear_le_lem_1054
    · have t0 : ι (a - α) ≠ 0 := fun e => by rw [e, map_zero] at t; exact not_lt_zero' t
      refine ⟨a - α, 0, 1 + (z - ι a) / ι (a - α), (map_ne_zero ι).1 t0, ?_, ?_⟩
      · rw [add_sub_cancel_left, map_div₀]
        exact (div_lt_one₀ (zero_lt_iff.2 (combinatorics_graph_iff_lem_192 _ t0))).2 t
      · rw [zpow_zero, mul_one, mul_add, mul_one, mul_div_cancel₀ _ t0, map_sub]; ring
  · rintro _ _ - - ⟨t, n, x, ht, hx, rfl⟩ ⟨t', n', x', ht', hx', rfl⟩
    refine ⟨t * t', n + n', x * x', mul_ne_zero ht ht', ?_, by rw [map_mul, zpow_add₀ s0]; ring⟩
    have e : x * x' - 1 = x * (x' - 1) + (x - 1) := by ring
    rw [e]
    exact Valuation.map_add_lt _ (by rw [map_mul, combinatorics_graph_eq_lem_3950 _ hx, one_mul]; exact hx') hx
  · rintro _ - ⟨t, n, x, ht, hx, rfl⟩
    have x1 := combinatorics_graph_eq_lem_3950 _ hx
    have x0 : x ≠ 0 := fun e => by simp [e] at x1
    refine ⟨t⁻¹, -n, x⁻¹, inv_ne_zero ht, ?_, by rw [map_inv₀, zpow_neg, mul_inv, mul_inv]⟩
    have e : x⁻¹ - 1 = -((x - 1) / x) := by field_simp; ring
    rw [e, Valuation.map_neg, map_div₀, x1, div_one]
    exact hx

include h in
theorem core_arithmetic_exists_lem_618 (g : F) : ∃ t : K, H.v a ρ g = H.v a ρ (ι t) := by
  by_cases matrixLinearDef_936 : g = 0
  · exact ⟨0, by simp [matrixLinearDef_936]⟩
  refine propIndicator H h (fun g => ∃ t : K, H.v a ρ g = H.v a ρ (ι t)) (fun t _ => ⟨t, rfl⟩) (fun α => ⟨_, val_lt_lem_14 H h α⟩)
    (fun x hx => ⟨1, by rw [combinatorics_graph_eq_lem_3950 _ (hx a ρ h), map_one, map_one]⟩) ?_ ?_ g matrixLinearDef_936
  · rintro x y - - ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s * t, by rw [map_mul, map_mul, map_mul, hs, ht]⟩
  · rintro x - ⟨s, hs⟩
    exact ⟨s⁻¹, by rw [map_inv₀, map_inv₀, map_inv₀, hs]⟩

variable (pick : PadicAlgCl p → PadicAlgCl p)
  (h1 : ∀ b, ‖b - a‖ ≤ ‖ρ‖ → ‖pick b - b‖ < ‖ρ‖ ∧ (ArtinGaloisNs846 c (pick b) ∨ pick b = 0))
  (h2 : ∀ b b', ‖b - b'‖ < ‖ρ‖ → pick b = pick b')

variable (a ρ) in
abbrev MatrixLinearRingNs4 : Type := Option {b : PadicAlgCl p // ‖b - a‖ ≤ ‖ρ‖ ∧ pick b = b}
def MatrixLinearRingNs4.matrix_linear_le_lem_368 (d : MatrixLinearRingNs4 a ρ pick) : K := Option.elim d a (·.1)

include h h1 in
theorem MatrixLinearRingNs4.val_eq_lem_8 (d : MatrixLinearRingNs4 a ρ pick) : ConvexMeasureNs1540 c (MatrixLinearRingNs4.matrix_linear_le_lem_368 pick d) ρ ∧ ‖a - MatrixLinearRingNs4.matrix_linear_le_lem_368 pick d‖ ≤ ‖ρ‖ := by
  rcases d with _ | ⟨b, hb, e⟩
  · exact ⟨h, by simp [MatrixLinearRingNs4.matrix_linear_le_lem_368]⟩
  · have hb' : ‖a - b‖ ≤ ‖ρ‖ := by rwa [norm_sub_rev]
    have hi := (h1 b hb).2
    rw [e] at hi
    exact ⟨⟨hi, h.2.1, h.2.2.1, move h.2.2.2 hb'⟩, hb'⟩

def MatrixLinearRingNs4.deriv_norm_integral_le_lem_2 (b : K) : MatrixLinearRingNs4 a ρ pick := if hb : ‖b - a‖ ≤ ‖ρ‖ then
  some ⟨pick b, (det_eq_lem_342 _ b a).trans (max_le (h1 b hb).1.le hb), h2 _ _ (h1 b hb).1⟩ else none

def MatrixLinearRingNs4.convexMeasureDef_8 (d : MatrixLinearRingNs4 a ρ pick) : Valuation F Γ := convexMeasureDef_860 H (MatrixLinearRingNs4.val_eq_lem_8 h pick h1 d).1 (Option.isNone d)

include h2 in
theorem MatrixLinearRingNs4.core_arithmetic_prop_lem_8 (g : F) (hg : g ≠ 0) : (Function.support fun d => IsPolynomialRingsIffPred48 (MatrixLinearRingNs4.convexMeasureDef_8 H h pick h1 d g)).Finite ∧
    ∑ᶠ d, IsPolynomialRingsIffPred48 (MatrixLinearRingNs4.convexMeasureDef_8 H h pick h1 d g) = 0 := by
  have zero : ∀ g : F, (∀ d, IsPolynomialRingsIffPred48 (MatrixLinearRingNs4.convexMeasureDef_8 H h pick h1 d g) = 0) →
      (Function.support fun d => IsPolynomialRingsIffPred48 (MatrixLinearRingNs4.convexMeasureDef_8 H h pick h1 d g)).Finite ∧ ∑ᶠ d, IsPolynomialRingsIffPred48 (MatrixLinearRingNs4.convexMeasureDef_8 H h pick h1 d g) = 0 :=
    fun g e => by simp [e]
  refine propIndicator H h (fun g => (Function.support fun d => IsPolynomialRingsIffPred48 (MatrixLinearRingNs4.convexMeasureDef_8 H h pick h1 d g)).Finite ∧
    ∑ᶠ d, IsPolynomialRingsIffPred48 (MatrixLinearRingNs4.convexMeasureDef_8 H h pick h1 d g) = 0) (fun t _ => zero _ fun d => core_arithmetic_eq_zero_lem_450 H _ _ t) (fun α => ?_)
    (fun x hx => zero _ fun d => (congrArg IsPolynomialRingsIffPred48 (combinatorics_graph_eq_lem_3950 (MatrixLinearRingNs4.convexMeasureDef_8 H h pick h1 d)
      (abs_ne_zero_lem_88 H (MatrixLinearRingNs4.val_eq_lem_8 h pick h1 d).1 _ (hx _ _ (MatrixLinearRingNs4.val_eq_lem_8 h pick h1 d).1)))).trans combinatorics_graph_eq_zero_lem_122.2) ?_ ?_ g hg
  · have e : ∀ d, IsPolynomialRingsIffPred48 (MatrixLinearRingNs4.convexMeasureDef_8 H h pick h1 d (z - ι α)) = if Option.isNone d then
        (if ‖α - MatrixLinearRingNs4.matrix_linear_le_lem_368 pick d‖ ≤ ‖ρ‖ then -1 else 0) else if ‖α - MatrixLinearRingNs4.matrix_linear_le_lem_368 pick d‖ < ‖ρ‖ then 1 else 0 := fun d =>
      core_arithmetic_eq_zero_lem_892 H (MatrixLinearRingNs4.val_eq_lem_8 h pick h1 d).1 _ (mvpoly_poly_tot_deg_exists_lem_10 H h α) (norm_le_lem_268 H (MatrixLinearRingNs4.val_eq_lem_8 h pick h1 d).1 _ α)
    by_cases hα : ‖α - a‖ ≤ ‖ρ‖
    · have sub : (Function.support fun d => IsPolynomialRingsIffPred48 (MatrixLinearRingNs4.convexMeasureDef_8 H h pick h1 d (z - ι α))) ⊆
          ({none, MatrixLinearRingNs4.deriv_norm_integral_le_lem_2 pick h1 h2 α} : Finset (MatrixLinearRingNs4 a ρ pick)) := by
        rintro (_ | ⟨b, hb, artin_galois_le_lem_2990⟩) hd
        · simp
        · have : ‖α - b‖ < ‖ρ‖ := by_contra fun hn => hd ((e _).trans (if_neg hn))
          simp [MatrixLinearRingNs4.deriv_norm_integral_le_lem_2, hα, h2 _ _ this, artin_galois_le_lem_2990]
      refine ⟨(Finset.finite_toSet _).subset sub, ?_⟩
      have hp : ‖α - pick α‖ < ‖ρ‖ := by rw [norm_sub_rev]; exact (h1 α hα).1
      rw [finsum_eq_sum_of_support_subset _ sub, Finset.sum_pair (by simp [MatrixLinearRingNs4.deriv_norm_integral_le_lem_2, hα]), e, e]
      simp [MatrixLinearRingNs4.deriv_norm_integral_le_lem_2, MatrixLinearRingNs4.matrix_linear_le_lem_368, hα, hp]
    · refine zero _ ?_
      rintro (_ | ⟨b, hb, artin_galois_le_lem_2990⟩)
      · simp [e, MatrixLinearRingNs4.matrix_linear_le_lem_368, hα]
      · have : ¬ ‖α - b‖ < ‖ρ‖ := fun hn => hα ((det_eq_lem_342 α b a).trans (max_le hn.le hb))
        simp [e, MatrixLinearRingNs4.matrix_linear_le_lem_368, this]
  · rintro x y hx hy ⟨f1, s1⟩ ⟨f2, s2⟩
    have e : (fun d => IsPolynomialRingsIffPred48 (MatrixLinearRingNs4.convexMeasureDef_8 H h pick h1 d (x * y))) =
        fun d => IsPolynomialRingsIffPred48 (MatrixLinearRingNs4.convexMeasureDef_8 H h pick h1 d x) + IsPolynomialRingsIffPred48 (MatrixLinearRingNs4.convexMeasureDef_8 H h pick h1 d y) :=
      funext fun d => by rw [map_mul, (combinatorics_graph_eq_lem_5830 (combinatorics_graph_iff_lem_192 _ hx) (combinatorics_graph_iff_lem_192 _ hy)).2]
    beta_reduce
    rw [e, finsum_add_distrib f1 f2, s1, s2]
    exact ⟨(f1.union f2).subset (Function.support_add _ _), rfl⟩
  · rintro x hx ⟨f1, s1⟩
    have e : (fun d => IsPolynomialRingsIffPred48 (MatrixLinearRingNs4.convexMeasureDef_8 H h pick h1 d x⁻¹)) = fun d => -IsPolynomialRingsIffPred48 (MatrixLinearRingNs4.convexMeasureDef_8 H h pick h1 d x) :=
      funext fun d => (combinatorics_graph_eq_lem_3772 _ hx).2
    beta_reduce
    rw [e, finsum_neg_distrib, s1]
    exact ⟨f1.subset fun d hd e => hd (by simp only [e, neg_zero]), rfl⟩

theorem MatrixLinearRingNs4.size (d : MatrixLinearRingNs4 a ρ pick) (g : F) : matrixLinearDef_900 (MatrixLinearRingNs4.convexMeasureDef_8 H h pick h1 d g) = matrixLinearDef_900 (H.v a ρ g) := by
  rw [H.statement_type_bridge a ρ _ ρ h (MatrixLinearRingNs4.val_eq_lem_8 h pick h1 d).1 rfl (MatrixLinearRingNs4.val_eq_lem_8 h pick h1 d).2]
  exact core_arithmetic_ne_zero_lem_440 H _ _ g

include h2 in
theorem MatrixLinearRingNs4.lin_indep_eq_lem (g : F) (hg : ∀ d, MatrixLinearRingNs4.convexMeasureDef_8 H h pick h1 d g ≤ 1) : ∃ t : K, H.v a ρ (g - ι t) < 1 := by
  obtain ⟨t, ht⟩ : ∃ t : K, MatrixLinearRingNs4.convexMeasureDef_8 H h pick h1 none (g - ι t) < 1 := abs_ne_zero_lem_70 H _ _ g (hg none)
  refine ⟨t, not_le.1 fun hn => ?_⟩
  have matrixLinearDef_936 : g - ι t ≠ 0 := fun e => by simp [e] at hn
  have matrix_linear_le_lem_368 : ∀ d, MatrixLinearRingNs4.convexMeasureDef_8 H h pick h1 d (ι t) ≤ 1 := fun d => by
    have e : ι t = g - (g - ι t) := by ring
    have h0 : MatrixLinearRingNs4.convexMeasureDef_8 H h pick h1 none (ι t) ≤ 1 := by
      rw [e]; exact Valuation.map_sub_le _ (hg none) ht.le
    by_cases t0 : ι t = 0
    · simp [t0]
    have o : ∀ d, IsPolynomialRingsIffPred48 (MatrixLinearRingNs4.convexMeasureDef_8 H h pick h1 d (ι t)) = 0 := fun d => core_arithmetic_eq_zero_lem_450 H _ _ t
    rw [combinatorics_graph_iff_lem_286 (combinatorics_graph_iff_lem_192 _ t0) one_ne_zero, MatrixLinearRingNs4.size, o] at h0 ⊢
    exact h0
  rw [combinatorics_graph_iff_lem_286 one_ne_zero (combinatorics_graph_iff_lem_192 _ matrixLinearDef_936), combinatorics_graph_eq_zero_lem_122.1] at hn
  rw [← not_le, combinatorics_graph_iff_lem_286 one_ne_zero (combinatorics_graph_iff_lem_192 _ matrixLinearDef_936), combinatorics_graph_eq_zero_lem_122.1, combinatorics_graph_eq_zero_lem_122.2, MatrixLinearRingNs4.size, not_or, not_and, not_le] at ht
  have convexMeasureDef_642 := (hn.resolve_left ht.1).1
  obtain ⟨f, s⟩ := MatrixLinearRingNs4.core_arithmetic_prop_lem_8 H h pick h1 h2 _ matrixLinearDef_936
  have := single_le_finsum none f fun d => (combinatorics_graph_iff_lem_132 (combinatorics_graph_iff_lem_192 _ matrixLinearDef_936) ((MatrixLinearRingNs4.size H h pick h1 d _).trans convexMeasureDef_642.symm)).1
    (Valuation.map_sub_le _ (hg d) (matrix_linear_le_lem_368 d))
  exact absurd (ht.2 convexMeasureDef_642) (not_lt.2 (s ▸ this))

def MatrixLinearRingNs4.star : CoreArithmeticNs212 p K F D where
  Dir := MatrixLinearRingNs4 a ρ pick
  polynomial_rings_lt_lem_158 := H.v a ρ
  w := MatrixLinearRingNs4.convexMeasureDef_8 H h pick h1
  δ0 := H.δ a
  δ d := H.δ (MatrixLinearRingNs4.matrix_linear_le_lem_368 pick d)
  small := by
    have := combinatorics_graph_lt_of_prime_norm_lem_6 H.toCoreArithmeticNs228 a ρ (s := (p : K)) (t := 1) (by
      rw [log_prime_val_iff_lem, norm_one]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
    simpa using this
  prop_fld_810 := H.real a ρ
  size := MatrixLinearRingNs4.size H h pick h1
  const d t := core_arithmetic_eq_zero_lem_450 H _ _ t
  scale := core_arithmetic_exists_lem_618 H h
  value d g hg := abs_ne_zero_lem_70 H _ _ g hg
  fin g := by
    by_cases matrixLinearDef_936 : g = 0
    · simp [matrixLinearDef_936, combinatorics_graph_iff_lem_156.2]
    · exact (MatrixLinearRingNs4.core_arithmetic_prop_lem_8 H h pick h1 h2 g matrixLinearDef_936).1
  sum g := by
    by_cases matrixLinearDef_936 : g = 0
    · simp [matrixLinearDef_936, combinatorics_graph_iff_lem_156.2]
    · exact (MatrixLinearRingNs4.core_arithmetic_prop_lem_8 H h pick h1 h2 g matrixLinearDef_936).2
  regular := MatrixLinearRingNs4.lin_indep_eq_lem H h pick h1 h2
  matrix_linear_eq_lem_1908 := H.ap a ρ h
  ap d := combinatorics_graph_eq_lem_436 H _ _
  compat d := H.compat a _ ρ h (MatrixLinearRingNs4.val_eq_lem_8 h pick h1 d).1 (MatrixLinearRingNs4.val_eq_lem_8 h pick h1 d).2
end Star

theorem core_arithmetic_nonempty_of_prime_norm_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : MatrixLinearNs52 l D) (j : A.I)
    {a ρ : PadicAlgCl p} (h : ConvexMeasureNs1540 (A.c j) a ρ) (pick : PadicAlgCl p → PadicAlgCl p)
    (h1 : ∀ b, ‖b - a‖ ≤ ‖ρ‖ → ‖pick b - b‖ < ‖ρ‖ ∧ (ArtinGaloisNs846 (A.c j) (pick b) ∨ pick b = 0))
    (h2 : ∀ b b', ‖b - b'‖ < ‖ρ‖ → pick b = pick b') : Nonempty (NormNormStruct4 A j a ρ pick) := by
  refine ⟨{
    S := MatrixLinearRingNs4.star (A.H j) h pick h1 h2
    matrix_linear_eq_lem_3254 := MatrixLinearRingNs4.matrix_linear_le_lem_368 pick
    top := none
    deriv_norm_integral_le_lem_2 := MatrixLinearRingNs4.deriv_norm_integral_le_lem_2 pick h1 h2
    polynomial_rings_lt_lem_158 := rfl
    side := fun d => ⟨?_, rfl⟩
    prop_fld_96 := rfl
    norm_ne_fld := fun b hb => by rw [MatrixLinearRingNs4.deriv_norm_integral_le_lem_2, dif_pos hb]; exact ⟨Option.some_ne_none _, rfl⟩
    all := ?_ }⟩
  · have key : SchemesCurvesNs40 A j (MatrixLinearRingNs4.matrix_linear_le_lem_368 pick d) ρ (Option.isNone d) (MatrixLinearRingNs4.convexMeasureDef_8 (A.H j) h pick h1 d) := fun g hg => by
      obtain ⟨-, e1, e2, -⟩ := combinatorics_graph_ne_zero_lem_176 (A.H j) (MatrixLinearRingNs4.val_eq_lem_8 h pick h1 d).1 (Option.isNone d) hg
      rw [PolynomialRingsNs1906, ← e1] at e2
      exact e2
    convert key using 1
    · rcases d with _ | b
      · exact decide_eq_true rfl
      · exact decide_eq_false (Option.some_ne_none _)
    · rfl
  · rintro (_ | ⟨b, hb, e⟩) hd
    · exact absurd rfl hd
    · refine ⟨hb, ?_⟩
      show _ = MatrixLinearRingNs4.deriv_norm_integral_le_lem_2 pick h1 h2 b
      rw [MatrixLinearRingNs4.deriv_norm_integral_le_lem_2, dif_pos hb]
      exact congrArg some (Subtype.ext e.symm)

end CombinatoricsGraphNs606

end Arithmetic2.ArtinGaloisNs304

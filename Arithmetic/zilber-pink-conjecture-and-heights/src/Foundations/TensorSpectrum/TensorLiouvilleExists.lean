module
public import Foundations.TensorSpectrum.SubsetEqualIndicatorPart2
public import Mathlib.Analysis.SpecificLimits.Basic
public import Foundations.TensorSpectrum.CombinatoricsGraphNs1028CoreArithmeticNs104Part2
public import Foundations.TensorSpectrum.CombinatoricsGraphNs1028CoreArithmeticNs782Part2
public import Mathlib.Order.PiLex
public import Mathlib.Data.Prod.Lex
public import Foundations.TensorSpectrum.CombinatoricsGraphNs1028BitonicCompareSwap
public import Foundations.TensorSpectrum.CoreArithmeticLePart2
public import Foundations.TensorSpectrum.MatrixLinearEqPart2
public import Foundations.TensorSpectrum.CoreArithmeticNs636Zmod156Part2
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

namespace TensorSpectrum
open Finset Filter Topology

lemma tensor_liouville_exists_of_cont_closed_lem {A Z : Type} [TopologicalSpace A] {s : Set A} {t : Set (A × (Z → Z → ℝ))}
    (ht : IsClosed t) (IsMvpolyPolyCardExistsPred10 : Z → Z → A → ℝ) (hb : ∀ z w, Continuous (IsMvpolyPolyCardExistsPred10 z w))
    (H : ∀ a ∈ s, ∃ b, (a, b) ∈ t ∧ ∀ z w, 0 ≤ b z w ∧ b z w ≤ IsMvpolyPolyCardExistsPred10 z w a) {a} (ha : a ∈ closure s) :
    ∃ b, (a, b) ∈ t := by
  choose! E h1 h2 using H
  obtain ⟨U, hs, hU⟩ := mem_closure_iff_ultrafilter.1 ha
  choose b _ hl using fun z w => (isCompact_Icc (a := 0) (b := IsMvpolyPolyCardExistsPred10 z w a + 1)).ultrafilter_le_nhds
    (U.map fun a => E a z w) (by
      rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
      filter_upwards [hs, hU (((hb z w).tendsto a).eventually (gt_mem_nhds (lt_add_one _)))]
        with x h h' using ⟨(h2 x h z w).1, (h2 x h z w).2.trans h'.le⟩)
  exact ⟨b, ht.mem_of_tendsto (f := fun a => (a, E a)) (b := U) (Tendsto.prodMk_nhds hU
    (tendsto_pi_nhds.2 fun z => tendsto_pi_nhds.2 fun w => hl z w)) (mem_of_superset hs h1)⟩

variable {K : Type} [Field K] {Y : Type}

def Base (K Y : Type) [Field K] : Set (Y → Y → ℝ) := {D | ∃ (V : Type) (_ : Fintype V)
  (_ : DecidableEq V) (_ : Inhabited V) (φ : PlacedSiteTensor K V → ℝ) (s : ℝ) (f : Y → V), IsMultiplicativeSpectrumPoint φ ∧ 0 < s ∧
  D = fun x y => s * d φ (f x) (f y)}

lemma Base.IsMvpolyPolyCardExistsPred10 {Z : Type} {D : Z → Z → ℝ} (h : D ∈ Base K Z) (matrix_linear_eq_lem_6810 : Z → Z) (z w : Z) :
    0 ≤ D z w ∧ D z w ≤ D (matrix_linear_eq_lem_6810 z) z + D (matrix_linear_eq_lem_6810 z) (matrix_linear_eq_lem_6810 w) + D (matrix_linear_eq_lem_6810 w) w := by
  obtain ⟨V, _, _, _, φ, s, f, h, s0, rfl⟩ := h
  refine ⟨mul_nonneg s0.le (h.tensor_liouville_eq_zero_lem_14 ..), ?_⟩
  simp only [← mul_add]; gcongr
  linarith [h.det_eq_lem_342 (f z) (f (matrix_linear_eq_lem_6810 z)) (f w), h.det_eq_lem_342 (f (matrix_linear_eq_lem_6810 z)) (f (matrix_linear_eq_lem_6810 w)) (f w),
    log_card_ne_zero_lem (φ := φ) (f z) (f (matrix_linear_eq_lem_6810 z))]

lemma Base.IsAbsExistsPred10 {D} (h : D ∈ Base K Y) {ε : ℝ} (ε0 : 0 < ε) : ∃ d' ∈ Base K (Y ⊕ Y × Y × ℝ),
    (∀ u v, d' (.inl u) (.inl v) = D u v) ∧ (∀ x y r, d' (.inl x) (.inr (x, y, r)) ≤ D x y) ∧
    ∀ r, 0 ≤ r → r ≤ 1 → ∀ x y, d' (.inl x) (.inr (x, y, r)) ≤ r * D x y ∧
      d' (.inr (x, y, r)) (.inl y) ≤ (1 - r) * D x y + ε ∧
      (∀ r', r ≤ r' → r' ≤ 1 → d' (.inr (x, y, r)) (.inr (x, y, r')) ≤ (r' - r) * D x y + ε) ∧
      ∀ x' y', d' (.inr (x, y, r)) (.inr (x', y', r)) ≤ (1 - r) * D x x' + r * D y y' + ε := by
  obtain ⟨V, _, _, _, φ, s, f, h, s0, rfl⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt (s / ε)
  have n0 : (0:ℝ) < n := lt_trans (by positivity) hn
  rw [div_lt_iff₀ ε0] at hn
  let _ : Inhabited (V ⊕ V × V × Fin (n + 1)) := ⟨.inl default⟩
  obtain ⟨φ', h', -, e, H⟩ := h.coreArithmeticDef_1216 (W := V ⊕ V × V × Fin (n + 1)) .inl (by exact_mod_cast n0)
    (fun ω => Sum.elim id fun q => if ω < q.2.2 then q.2.1 else q.1) fun _ _ => rfl
  obtain ⟨k, hk⟩ : ∃ k : ℝ → Fin (n + 1), ∀ r, (k r).1 = min ⌊r * n⌋₊ n :=
    ⟨fun r => ⟨_, Nat.lt_succ_of_le (min_le_right ..)⟩, fun _ => rfl⟩
  have combinatoricsGraphDef_234 := fun r => Nat.le_of_lt_succ (k r).2
  have linear_recurrence_eq_lem_486 : ∀ r, 0 ≤ r → r ≤ 1 → ((k r).1 : ℝ) ≤ r * n ∧ r * n ≤ (k r).1 + 1 := fun r abelianHeightsDef_526 r1 => by
    rw [hk, min_eq_left (Nat.floor_le_of_le (mul_le_of_le_one_left n0.le r1))]
    exact ⟨Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩
  have two : ∀ r (A B : ℝ), ∑ ω ∈ range n, (if ω < (k r).1 then A else B) =
      (k r).1 * A + (n - (k r).1) * B := fun r A B => by
    rw [sum_congr rfl (g := fun ω => B + (if ω < (k r).1 then 1 else 0) * (A - B)) fun ω _ => by
      split_ifs <;> ring, sum_add_distrib, ← sum_mul, sum_boole,
      show (range n).filter (· < (k r).1) = range (k r).1 by ext; have := combinatoricsGraphDef_234 r; simp; omega]
    simp; ring
  have a1 := fun x y r => (H (.inl x) (.inr (x, y, k r))).trans (le_of_eq
    ((sum_congr rfl fun ω _ => apply_ite (d φ x) ..).trans (two r _ _)))
  have a2 := fun x y r => (H (.inr (x, y, k r)) (.inl y)).trans (le_of_eq
    ((sum_congr rfl fun ω _ => apply_ite (d φ · y) ..).trans (two r _ _)))
  have polynomial_rings_le_lem_1128 := fun x y x' y' r => (H (.inr (x, y, k r)) (.inr (x', y', k r))).trans (le_of_eq
    ((sum_congr rfl fun ω _ => apply_ite₂ (d φ) ..).trans (two r _ _)))
  simp only [h.tensor_liouville_eq_zero_lem_36] at a1 a2 polynomial_rings_le_lem_1128
  have fin : ∀ {u v : ℝ}, n * u ≤ n * v + 1 → s * u ≤ s * v + ε := fun q =>
    le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left q s0.le]) n0
  refine ⟨_, ⟨_, _, _, ‹_›, φ', s, Sum.map f fun q => (f q.1, f q.2.1, k q.2.2), h', s0, rfl⟩,
    fun u v => by simp [e], fun x y r => ?_, fun r abelianHeightsDef_526 r1 x y => ⟨?_, ?_, fun r' l l' => ?_,
    fun x' y' => ?_⟩⟩ <;> simp only [Sum.map_inl, Sum.map_inr, mul_left_comm _ s, ← mul_add s] <;>
    have d0 := h.tensor_liouville_eq_zero_lem_14 (f x) (f y) <;> have d1 := h.core_arithmetic_le_lem_1652 (f x) (f y)
  · refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ n0) s0.le
    linarith [a1 (f x) (f y) r, mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 (combinatoricsGraphDef_234 r)) d0]
  · refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ n0) s0.le
    linarith [a1 (f x) (f y) r, mul_le_mul_of_nonneg_right (linear_recurrence_eq_lem_486 r abelianHeightsDef_526 r1).1 d0]
  · exact fin (by linarith [a2 (f x) (f y) r, mul_le_mul_of_nonneg_right (linear_recurrence_eq_lem_486 r abelianHeightsDef_526 r1).2 d0])
  · have := (H (.inr (f x, f y, k r)) (.inr (f x, f y, k r'))).trans (le_of_eq (h.sum_lt_lem_174 (by
      simp only [hk]; gcongr) (combinatoricsGraphDef_234 r') ..))
    rw [h.tensor_liouville_eq_zero_lem_36] at this
    exact fin (by linarith [mul_le_mul_of_nonneg_right (linear_recurrence_eq_lem_486 r abelianHeightsDef_526 r1).2 d0,
      mul_le_mul_of_nonneg_right (linear_recurrence_eq_lem_486 r' (abelianHeightsDef_526.trans l) l').1 d0])
  · exact fin (by linarith [polynomial_rings_le_lem_1128 (f x) (f y) (f x') (f y') r, h.core_arithmetic_le_lem_1652 (f x) (f x'),
      mul_le_mul_of_nonneg_right (linear_recurrence_eq_lem_486 r abelianHeightsDef_526 r1).2 (h.tensor_liouville_eq_zero_lem_14 (f x) (f x')),
      mul_le_mul_of_nonneg_right (linear_recurrence_eq_lem_486 r abelianHeightsDef_526 r1).1 (h.tensor_liouville_eq_zero_lem_14 (f y) (f y'))])

lemma abs_le_lem_2022 {F G : (Y → Y → ℝ) → ℝ} {D} (h : D ∈ closure (Base K Y)) (hF : Continuous F)
    (hG : Continuous G) (H : ∀ D ∈ Base K Y, F D ≤ G D) : F D ≤ G D :=
  closure_minimal H (isClosed_le hF hG) h

macro "tac_step_34" : tactic => `(tactic| (
  simp only [Set.ofPred_and, Set.ofPred_forall]
  repeat' first
    | exact isClosed_closure.preimage continuous_snd
    | exact isClosed_le (by fun_prop) (by fun_prop)
    | exact isClosed_eq (by fun_prop) (by fun_prop)
    | apply IsClosed.inter
    | refine isClosed_iInter fun _ => ?_))

lemma tensor_liouville_le_lem_248 {D} (h : D ∈ closure (Base K Y)) (x y z) : D x z ≤ D x y + D y z :=
  abs_le_lem_2022 (F := fun D => D x z) (G := fun D => D x y + D y z) h (by fun_prop) (by fun_prop) (by
    rintro _ ⟨V, _, _, _, φ, s, f, h, s0, rfl⟩
    simp only [← mul_add]; exact mul_le_mul_of_nonneg_left (h.det_eq_lem_342 ..) s0.le)

end TensorSpectrum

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
  choose! E hE using H
  obtain ⟨U, hU, h_step_hyp_40784⟩ := mem_closure_iff_ultrafilter.1 ha
  have : ∀ z w, ∃ c, Tendsto (fun x => E x z w) U (𝓝 c) := fun z w => by
    obtain ⟨c, -, hc⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map fun x => E x z w)
      (tendsto_principal.2 (by
        filter_upwards [hU, ((hb z w).continuousAt.mono_left h_step_hyp_40784).eventually_lt_const
          (lt_add_one _)] with x hx hl
        exact ⟨((hE x hx).2 z w).1, ((hE x hx).2 z w).2.trans hl.le⟩))
    exact ⟨c, hc⟩
  choose b hb' using this
  refine ⟨b, ht.mem_of_tendsto ((tendsto_id.mono_left h_step_hyp_40784).prodMk_nhds
    (tendsto_pi_nhds.2 fun z => tendsto_pi_nhds.2 (hb' z))) ?_⟩
  filter_upwards [hU] with x hx using (hE x hx).1

variable {K : Type} [Field K] {Y : Type}

def Base (K Y : Type) [Field K] : Set (Y → Y → ℝ) := {D | ∃ (V : Type) (_ : Fintype V)
  (_ : DecidableEq V) (_ : Inhabited V) (φ : PlacedSiteTensor K V → ℝ) (s : ℝ) (f : Y → V), IsMultiplicativeSpectrumPoint φ ∧ 0 < s ∧
  D = fun x y => s * d φ (f x) (f y)}

lemma Base.IsMvpolyPolyCardExistsPred10 {Z : Type} {D : Z → Z → ℝ} (h : D ∈ Base K Z) (matrix_linear_eq_lem_6810 : Z → Z) (z w : Z) :
    0 ≤ D z w ∧ D z w ≤ D (matrix_linear_eq_lem_6810 z) z + D (matrix_linear_eq_lem_6810 z) (matrix_linear_eq_lem_6810 w) + D (matrix_linear_eq_lem_6810 w) w := by
  obtain ⟨V, _, _, _, φ, s, f, hφ, s0, rfl⟩ := h
  have := hφ.det_eq_lem_342 (f z) (f (matrix_linear_eq_lem_6810 z)) (f w)
  have := hφ.det_eq_lem_342 (f (matrix_linear_eq_lem_6810 z)) (f (matrix_linear_eq_lem_6810 w)) (f w)
  exact ⟨mul_nonneg s0.le (hφ.tensor_liouville_eq_zero_lem_14 ..), by nlinarith [log_card_ne_zero_lem (φ := φ) (f z) (f (matrix_linear_eq_lem_6810 z))]⟩

lemma Base.IsAbsExistsPred10 {D} (h : D ∈ Base K Y) {ε : ℝ} (ε0 : 0 < ε) : ∃ d' ∈ Base K (Y ⊕ Y × Y × ℝ),
    (∀ u v, d' (.inl u) (.inl v) = D u v) ∧ (∀ x y r, d' (.inl x) (.inr (x, y, r)) ≤ D x y) ∧
    ∀ r, 0 ≤ r → r ≤ 1 → ∀ x y, d' (.inl x) (.inr (x, y, r)) ≤ r * D x y ∧
      d' (.inr (x, y, r)) (.inl y) ≤ (1 - r) * D x y + ε ∧
      (∀ r', r ≤ r' → r' ≤ 1 → d' (.inr (x, y, r)) (.inr (x, y, r')) ≤ (r' - r) * D x y + ε) ∧
      ∀ x' y', d' (.inr (x, y, r)) (.inr (x', y', r)) ≤ (1 - r) * D x x' + r * D y y' + ε := by
  obtain ⟨V, _, _, _, φ, s, f, hφ, s0, rfl⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt (s / ε)
  have n0 : (0:ℝ) < n := (div_pos s0 ε0).trans hn
  have linear_recurrence_exists_of_matrix_lem_4 : s < n * ε := (div_lt_iff₀ ε0).1 hn
  let W := V ⊕ V × V × Fin (n + 1)
  let σ : ℕ → W → V := fun ω => Sum.elim id fun t => if ω < (t.2.2 : ℕ) then t.2.1 else t.1
  obtain ⟨φ', h', -, e, H⟩ := hφ.coreArithmeticDef_1216 (W := W) Sum.inl (Nat.cast_pos.1 n0) σ fun _ _ => rfl
  let k : ℝ → ℕ := fun r => min ⌊r * n⌋₊ n
  have combinatoricsGraphDef_234 : ∀ r, k r ≤ n := fun r => min_le_right _ _
  have tensorKronecker : ∀ r, 0 ≤ r → r ≤ 1 → (k r : ℝ) ≤ r * n ∧ r * n < k r + 1 := fun r abelianHeightsDef_526 r1 => by
    simp only [k, min_eq_left (Nat.floor_le_of_le (by nlinarith) : ⌊r * n⌋₊ ≤ n)]
    exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  let F : Y ⊕ Y × Y × ℝ → W := Sum.elim (fun x => .inl (f x))
    fun t => .inr (f t.1, f t.2.1, ⟨k t.2.2, Nat.lt_succ_of_le (combinatoricsGraphDef_234 _)⟩)
  have h_step_hyp_31444 : ∀ ω x, σ ω (F (.inl x)) = f x := fun _ _ => rfl
  have h_step_hyp_570 : ∀ ω t, σ ω (F (.inr t)) = if ω < k t.2.2 then f t.2.1 else f t.1 := fun _ _ => rfl
  have B : ∀ a b M, s * ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) ≤ M * n → s * d φ' a b ≤ M :=
    fun a b M h => by nlinarith [H a b]
  have S : ∀ j ≤ n, ∀ a b c e, ∑ ω ∈ range n, d φ (if ω < j then a else b)
      (if ω < j then c else e) = j * d φ a c + (n - j : ℝ) * d φ b e := fun j hj a b c e => by
    simp only [apply_ite₂ (d φ)]
    rw [← sum_range_add_sum_Ico _ hj, sum_ite_of_true fun _ => mem_range.1,
      sum_ite_of_false fun ω h => (mem_Ico.1 h).1.not_gt]
    simp [Nat.cast_sub hj]
  refine ⟨fun p q => s * d φ' (F p) (F q), ⟨W, inferInstance, inferInstance, inferInstance, φ',
    s, F, h', s0, rfl⟩, fun u v => congrArg (s * ·) (e ..), fun x y r => ?_,
    fun r abelianHeightsDef_526 r1 x y => ?_⟩
  · refine B _ _ _ ?_
    have := S (k r) (combinatoricsGraphDef_234 r) (f x) (f x) (f y) (f x)
    have h_le_hyp_5484 : (k r : ℝ) ≤ n := by exact_mod_cast combinatoricsGraphDef_234 r
    simp only [h_step_hyp_31444, h_step_hyp_570, ite_self, hφ.tensor_liouville_eq_zero_lem_36, mul_zero, add_zero] at this ⊢
    rw [this]
    nlinarith [mul_nonneg (mul_nonneg s0.le (hφ.tensor_liouville_eq_zero_lem_14 (f x) (f y))) (sub_nonneg.2 h_le_hyp_5484)]
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := tensorKronecker r abelianHeightsDef_526 r1
  refine ⟨B _ _ _ ?_, B _ _ _ ?_, fun r' h1 h2 => B _ _ _ ?_, fun x' y' => B _ _ _ ?_⟩
  · have := S (k r) (combinatoricsGraphDef_234 r) (f x) (f x) (f y) (f x)
    simp only [h_step_hyp_31444, h_step_hyp_570, ite_self, hφ.tensor_liouville_eq_zero_lem_36, mul_zero, add_zero] at this ⊢
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_486 (mul_nonneg s0.le (hφ.tensor_liouville_eq_zero_lem_14 (f x) (f y)))]
  · have := S (k r) (combinatoricsGraphDef_234 r) (f y) (f x) (f y) (f y)
    simp only [h_step_hyp_31444, h_step_hyp_570, ite_self, hφ.tensor_liouville_eq_zero_lem_36, mul_zero, zero_add] at this ⊢
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_500.le (mul_nonneg s0.le (hφ.tensor_liouville_eq_zero_lem_14 (f x) (f y))),
      mul_le_mul_of_nonneg_left (hφ.core_arithmetic_le_lem_1652 (f x) (f y)) s0.le]
  · obtain ⟨k1', matrix_linear_eq_lem_1882⟩ := tensorKronecker r' (abelianHeightsDef_526.trans h1) h2
    have km : k r ≤ k r' := min_le_min_right _ (Nat.floor_mono (by nlinarith))
    have := hφ.sum_lt_lem_174 km (combinatoricsGraphDef_234 r') (f y) (f y) (f x)
    simp only [h_step_hyp_570, hφ.tensor_liouville_eq_zero_lem_36, mul_zero, zero_add] at this ⊢
    rw [this]
    have : (k r' : ℝ) - k r ≤ (r' - r) * n + 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg s0.le (hφ.tensor_liouville_eq_zero_lem_14 (f x) (f y))),
      mul_le_mul_of_nonneg_left (hφ.core_arithmetic_le_lem_1652 (f x) (f y)) s0.le]
  · have := S (k r) (combinatoricsGraphDef_234 r) (f y) (f x) (f y') (f x')
    simp only [h_step_hyp_570] at this ⊢
    rw [this]
    have := mul_le_one₀ (by linarith : r * n - k r ≤ 1) (hφ.tensor_liouville_eq_zero_lem_14 (f x) (f x'))
      (hφ.core_arithmetic_le_lem_1652 (f x) (f x'))
    nlinarith [mul_le_mul_of_nonneg_left this s0.le,
      mul_nonneg s0.le (mul_nonneg (sub_nonneg.2 linear_recurrence_eq_lem_486) (hφ.tensor_liouville_eq_zero_lem_14 (f y) (f y')))]

lemma abs_le_lem_2022 {F G : (Y → Y → ℝ) → ℝ} {D} (h : D ∈ closure (Base K Y)) (hF : Continuous F)
    (hG : Continuous G) (H : ∀ D ∈ Base K Y, F D ≤ G D) : F D ≤ G D :=
  closure_minimal H (isClosed_le hF hG) h

lemma tensor_liouville_le_lem_248 {D} (h : D ∈ closure (Base K Y)) (x y z) : D x z ≤ D x y + D y z :=
  abs_le_lem_2022 (F := fun D => D x z) (G := fun D => D x y + D y z) h (by fun_prop) (by fun_prop)
    fun D hD => by
      obtain ⟨V, _, _, _, φ, s, f, hφ, s0, rfl⟩ := hD
      simp only [← mul_add]
      exact mul_le_mul_of_nonneg_left (hφ.det_eq_lem_342 ..) s0.le

end TensorSpectrum

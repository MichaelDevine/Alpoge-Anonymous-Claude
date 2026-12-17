module
public import Foundations.SubsetEqualityIndicatorVariant2
public import Mathlib.Analysis.SpecificLimits.Basic
public import Foundations.Finset.FinsetDefs2
public import Foundations.LinearMap.FinrankLinearMapSubgroup2
public import Mathlib.Order.PiLex
public import Mathlib.Data.Prod.Lex
public import Foundations.Finset.FinsetList
public import Foundations.LinearMap.LinearMapFinsetCardLe2
public import Foundations.Finset.FinsetSumEq2
public import Foundations.ZMod.ZmodList2
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section


namespace aux_sym_6343
open Finset Filter Topology

lemma mem_of_continuous_lem_5 {A Z : Type} [TopologicalSpace A] {s : Set A} {t : Set (A × (Z → Z → ℝ))}
    (ht : IsClosed t) (aux_sym_2926 : Z → Z → A → ℝ) (hb : ∀ z w, Continuous (aux_sym_2926 z w))
    (H : ∀ a ∈ s, ∃ b, (a, b) ∈ t ∧ ∀ z w, 0 ≤ b z w ∧ b z w ≤ aux_sym_2926 z w a) {a} (ha : a ∈ closure s) :
    ∃ b, (a, b) ∈ t := by
  choose! E hE using H
  obtain ⟨U, hU, h_step_36029⟩ := mem_closure_iff_ultrafilter.1 ha
  have : ∀ z w, ∃ c, Tendsto (fun x => E x z w) U (𝓝 c) := fun z w => by
    obtain ⟨c, -, hc⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map fun x => E x z w)
      (tendsto_principal.2 (by
        filter_upwards [hU, ((hb z w).continuousAt.mono_left h_step_36029).eventually_lt_const
          (lt_add_one _)] with x hx hl
        exact ⟨((hE x hx).2 z w).1, ((hE x hx).2 z w).2.trans hl.le⟩))
    exact ⟨c, hc⟩
  choose b hb' using this
  refine ⟨b, ht.mem_of_tendsto ((tendsto_id.mono_left h_step_36029).prodMk_nhds
    (tendsto_pi_nhds.2 fun z => tendsto_pi_nhds.2 (hb' z))) ?_⟩
  filter_upwards [hU] with x hx using (hE x hx).1

variable {K : Type} [Field K] {Y : Type}

def Base (K Y : Type) [Field K] : Set (Y → Y → ℝ) := {D | ∃ (V : Type) (_ : Fintype V)
  (_ : DecidableEq V) (_ : Inhabited V) (φ : aux_decl_822 K V → ℝ) (s : ℝ) (f : Y → V), aux_sym_5458 φ ∧ 0 < s ∧
  D = fun x y => s * d φ (f x) (f y)}

lemma Base.aux_sym_2926 {Z : Type} {D : Z → Z → ℝ} (h : D ∈ Base K Z) (aux_sym_5420 : Z → Z) (z w : Z) :
    0 ≤ D z w ∧ D z w ≤ D (aux_sym_5420 z) z + D (aux_sym_5420 z) (aux_sym_5420 w) + D (aux_sym_5420 w) w := by
  obtain ⟨V, _, _, _, φ, s, f, hφ, s0, rfl⟩ := h
  have := hφ.aux_sym_9805 (f z) (f (aux_sym_5420 z)) (f w)
  have := hφ.aux_sym_9805 (f (aux_sym_5420 z)) (f (aux_sym_5420 w)) (f w)
  exact ⟨mul_nonneg s0.le (hφ.aux_sym_1976 ..), by nlinarith [aux_sym_336 (φ := φ) (f z) (f (aux_sym_5420 z))]⟩

lemma Base.aux_decl_279 {D} (h : D ∈ Base K Y) {ε : ℝ} (ε0 : 0 < ε) : ∃ d' ∈ Base K (Y ⊕ Y × Y × ℝ),
    (∀ u v, d' (.inl u) (.inl v) = D u v) ∧ (∀ x y r, d' (.inl x) (.inr (x, y, r)) ≤ D x y) ∧
    ∀ r, 0 ≤ r → r ≤ 1 → ∀ x y, d' (.inl x) (.inr (x, y, r)) ≤ r * D x y ∧
      d' (.inr (x, y, r)) (.inl y) ≤ (1 - r) * D x y + ε ∧
      (∀ r', r ≤ r' → r' ≤ 1 → d' (.inr (x, y, r)) (.inr (x, y, r')) ≤ (r' - r) * D x y + ε) ∧
      ∀ x' y', d' (.inr (x, y, r)) (.inr (x', y', r)) ≤ (1 - r) * D x x' + r * D y y' + ε := by
  obtain ⟨V, _, _, _, φ, s, f, hφ, s0, rfl⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt (s / ε)
  have n0 : (0:ℝ) < n := (div_pos s0 ε0).trans hn
  have aux_sym_7584 : s < n * ε := (div_lt_iff₀ ε0).1 hn
  let W := V ⊕ V × V × Fin (n + 1)
  let σ : ℕ → W → V := fun ω => Sum.elim id fun t => if ω < (t.2.2 : ℕ) then t.2.1 else t.1
  obtain ⟨φ', h', -, e, H⟩ := hφ.aux_sym_4646 (W := W) Sum.inl (Nat.cast_pos.1 n0) σ fun _ _ => rfl
  let k : ℝ → ℕ := fun r => min ⌊r * n⌋₊ n
  have aux_sym_3546 : ∀ r, k r ≤ n := fun r => min_le_right _ _
  have aux_sym_6806 : ∀ r, 0 ≤ r → r ≤ 1 → (k r : ℝ) ≤ r * n ∧ r * n < k r + 1 := fun r aux_sym_6612 r1 => by
    simp only [k, min_eq_left (Nat.floor_le_of_le (by nlinarith) : ⌊r * n⌋₊ ≤ n)]
    exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  let F : Y ⊕ Y × Y × ℝ → W := Sum.elim (fun x => .inl (f x))
    fun t => .inr (f t.1, f t.2.1, ⟨k t.2.2, Nat.lt_succ_of_le (aux_sym_3546 _)⟩)
  have h_step_27737 : ∀ ω x, σ ω (F (.inl x)) = f x := fun _ _ => rfl
  have h_step_457 : ∀ ω t, σ ω (F (.inr t)) = if ω < k t.2.2 then f t.2.1 else f t.1 := fun _ _ => rfl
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
    fun r aux_sym_6612 r1 x y => ?_⟩
  · refine B _ _ _ ?_
    have := S (k r) (aux_sym_3546 r) (f x) (f x) (f y) (f x)
    have h_step_19737 : (k r : ℝ) ≤ n := by exact_mod_cast aux_sym_3546 r
    simp only [h_step_27737, h_step_457, ite_self, hφ.aux_sym_5506, mul_zero, add_zero] at this ⊢
    rw [this]
    nlinarith [mul_nonneg (mul_nonneg s0.le (hφ.aux_sym_1976 (f x) (f y))) (sub_nonneg.2 h_step_19737)]
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := aux_sym_6806 r aux_sym_6612 r1
  refine ⟨B _ _ _ ?_, B _ _ _ ?_, fun r' h1 h2 => B _ _ _ ?_, fun x' y' => B _ _ _ ?_⟩
  · have := S (k r) (aux_sym_3546 r) (f x) (f x) (f y) (f x)
    simp only [h_step_27737, h_step_457, ite_self, hφ.aux_sym_5506, mul_zero, add_zero] at this ⊢
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_5336 (mul_nonneg s0.le (hφ.aux_sym_1976 (f x) (f y)))]
  · have := S (k r) (aux_sym_3546 r) (f y) (f x) (f y) (f y)
    simp only [h_step_27737, h_step_457, ite_self, hφ.aux_sym_5506, mul_zero, zero_add] at this ⊢
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_5555.le (mul_nonneg s0.le (hφ.aux_sym_1976 (f x) (f y))),
      mul_le_mul_of_nonneg_left (hφ.d_le_one (f x) (f y)) s0.le]
  · obtain ⟨k1', aux_sym_1630⟩ := aux_sym_6806 r' (aux_sym_6612.trans h1) h2
    have km : k r ≤ k r' := min_le_min_right _ (Nat.floor_mono (by nlinarith))
    have := hφ.sum_lt_lem_32 km (aux_sym_3546 r') (f y) (f y) (f x)
    simp only [h_step_457, hφ.aux_sym_5506, mul_zero, zero_add] at this ⊢
    rw [this]
    have : (k r' : ℝ) - k r ≤ (r' - r) * n + 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg s0.le (hφ.aux_sym_1976 (f x) (f y))),
      mul_le_mul_of_nonneg_left (hφ.d_le_one (f x) (f y)) s0.le]
  · have := S (k r) (aux_sym_3546 r) (f y) (f x) (f y') (f x')
    simp only [h_step_457] at this ⊢
    rw [this]
    have := mul_le_one₀ (by linarith : r * n - k r ≤ 1) (hφ.aux_sym_1976 (f x) (f x'))
      (hφ.d_le_one (f x) (f x'))
    nlinarith [mul_le_mul_of_nonneg_left this s0.le,
      mul_nonneg s0.le (mul_nonneg (sub_nonneg.2 aux_sym_5336) (hφ.aux_sym_1976 (f y) (f y')))]

lemma aux_lem_26977 {F G : (Y → Y → ℝ) → ℝ} {D} (h : D ∈ closure (Base K Y)) (hF : Continuous F)
    (hG : Continuous G) (H : ∀ D ∈ Base K Y, F D ≤ G D) : F D ≤ G D :=
  closure_minimal H (isClosed_le hF hG) h

lemma aux_le_lem_9535 {D} (h : D ∈ closure (Base K Y)) (x y z) : D x z ≤ D x y + D y z :=
  aux_lem_26977 (F := fun D => D x z) (G := fun D => D x y + D y z) h (by fun_prop) (by fun_prop)
    fun D hD => by
      obtain ⟨V, _, _, _, φ, s, f, hφ, s0, rfl⟩ := hD
      simp only [← mul_add]
      exact mul_le_mul_of_nonneg_left (hφ.aux_sym_9805 ..) s0.le

end aux_sym_6343

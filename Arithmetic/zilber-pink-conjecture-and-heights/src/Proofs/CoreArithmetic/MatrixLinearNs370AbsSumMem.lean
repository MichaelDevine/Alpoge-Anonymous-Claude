module

public import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {P : Set X} {x y z u u' : X}
  {φ ψ : X → ℝ}

omit [CoreArithmeticNs176 X] in
theorem abs_sum_mem_lem_50 (hx : x ∈ P) (hy : y ∈ P) (h : ∀ z ∈ P, tensorLiouvilleDef_126 z x = tensorLiouvilleDef_126 z y) : x = y := by
  refine dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp ?_)
  linarith [h x hx, h y hy, abs_le_lem_16 x y, convex_measure_eq_zero_lem_266 x, convex_measure_eq_zero_lem_266 y, convex_measure_eq_lem_500 x y]

private theorem core_arithmetic_eq_of_abs_lem_58 {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {u : σ → X} {c : σ → A} :
    ∀ l : List σ, (∀ i ∈ l, r (u i) (c i)) → r ((l.map u).foldr (· ⊞₂ ·) 0) (l.map c).sum
  | [], _ => zero
  | a :: l, h => add _ _ _ _ (h a (by simp)) (core_arithmetic_eq_of_abs_lem_58 zero add l fun i hi => h i (by simp [hi]))

theorem sum_mem_lem_336 {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {s : Finset σ} {u : σ → X} {c : σ → A}
    (h : ∀ i ∈ s, r (u i) (c i)) : r (core_arithmetic_prop_lem_1546 s u) (∑ i ∈ s, c i) := by
  simpa only [core_arithmetic_prop_lem_1546, Finset.sum_map_toList] using
    core_arithmetic_eq_of_abs_lem_58 zero add s.toList fun i hi => h i (Finset.mem_toList.mp hi)

theorem combinatorics_graph_eq_lem_2762 {Y : Type} [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y] {K : Set X} (hK : ConvexMeasureNs650 K)
    {f : X → Y}
    (hf : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) = dist x y) {u : ℕ → X} (hu : ∀ i, u i ∈ K) (N : ℕ) :
    f (IsPolynomialRingsExistsPred102 u N) = IsPolynomialRingsExistsPred102 (fun i => f (u i)) N := by
  have : CoreArithmeticNs176 K := hK.convex_measure_mem_lem_2
  have : Nonempty K := ⟨⟨u 0, hu 0⟩⟩
  have : Nonempty Y := ⟨f (u 0)⟩
  have h0 : ∀ i ∈ Finset.range (N + 1), 0 ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have h1 : ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  have core_arithmetic_eq_lem_15176 := core_arithmetic_eq_lem_22438 _ _ (fun i => (⟨u i, hu i⟩ : K)) h0 h1 isometry_subtype_coe
  have hi : Isometry fun p : K => f p := Isometry.of_dist_eq fun p q => hf p p.2 q q.2
  exact (congrArg f core_arithmetic_eq_lem_15176.symm).trans (core_arithmetic_eq_lem_22438 _ _ _ h0 h1 hi)

structure CombinatoricsGraphNs372 (P : Set X) (x : X) (φ : X → ℝ) : Prop where
  mem : x ∈ P
  integral_eq_lem_164 : ∀ z ∈ P, tensorLiouvilleDef_126 z x = φ z
  matrix_linear_eq_lem_3368 : ∃ x' ∈ P, ∀ z ∈ P, tensorLiouvilleDef_126 z x' = -φ z

namespace CombinatoricsGraphNs372
theorem convex_measure_exists_lem_304 (h : CombinatoricsGraphNs372 P x φ) : ∃ x', x ⊞₂ x' = 0 ∧ ∀ z ∈ P, CoreArithmeticNs3666.ConvexMeasureNs1122 x x' z := by
  obtain ⟨x', hx', e'⟩ := h.matrix_linear_eq_lem_3368
  have h1 := h.integral_eq_lem_164 x h.mem
  have h2 := e' x h.mem
  refine ⟨x', convex_measure_eq_zero_lem_138 ((pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).mp ?_)
    (by linarith [convex_measure_eq_zero_lem_266 x]), fun z hz => ?_⟩
  · linarith [convex_measure_eq_zero_lem_266 x, convex_measure_eq_zero_lem_266 x', h.integral_eq_lem_164 x' hx', e' x' hx', convex_measure_eq_lem_500 x x']
  simp [CoreArithmeticNs3666.ConvexMeasureNs1122, h.integral_eq_lem_164 z hz, e' z hz]

omit [CoreArithmeticNs176 X] in
theorem combinatorics_graph_eq_lem_3126 {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, CoreArithmeticNs3666.ConvexMeasureNs1122 n n' z) :
    CombinatoricsGraphNs372 P n fun z => tensorLiouvilleDef_126 z n :=
  ⟨hn, fun _ _ => rfl, n', hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz)⟩

omit [CoreArithmeticNs176 X] in
theorem combinatorics_graph_eq_lem_3930 {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, CoreArithmeticNs3666.ConvexMeasureNs1122 n n' z) :
    CombinatoricsGraphNs372 P n' fun z => -tensorLiouvilleDef_126 z n :=
  ⟨hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz), n, hn, fun _ _ => (neg_neg _).symm⟩

omit [CoreArithmeticNs176 X] in
theorem congr (h : CombinatoricsGraphNs372 P x φ) (e : ∀ z ∈ P, φ z = ψ z) : CombinatoricsGraphNs372 P x ψ :=
  let ⟨x', hx', e'⟩ := h.matrix_linear_eq_lem_3368
  ⟨h.mem, fun z hz => (h.integral_eq_lem_164 z hz).trans (e z hz), x', hx', fun z hz => by
    rw [e' z hz, e z hz]⟩

omit [CoreArithmeticNs176 X] in
theorem convex_measure_mem_lem_14 (h : CombinatoricsGraphNs372 P x φ) (h' : CombinatoricsGraphNs372 P y ψ) (e : ∀ z ∈ P, φ z = ψ z) : x = y :=
  abs_sum_mem_lem_50 h.mem h'.mem fun z hz => by rw [h.integral_eq_lem_164 z hz, h'.integral_eq_lem_164 z hz, e z hz]

theorem convex_measure_le_lem_3684 (h : CombinatoricsGraphNs372 P x φ) (hu : u ∈ P) (hz : z ∈ P) :
    tensorLiouvilleDef_126 z (u ⊞₂ x) = tensorLiouvilleDef_126 z u + tensorLiouvilleDef_126 z x :=
  let ⟨_, ho, hp⟩ := h.convex_measure_exists_lem_304
  (hp u hu).convex_measure_le_lem_3684 ho (hp z hz)

theorem convex_measure_eq_lem_18 (h : CombinatoricsGraphNs372 P x φ) (hu : u ∈ P) (hu' : u' ∈ P) : u ⊞₂ u' ⊞₂ x = u ⊞₂ (u' ⊞₂ x) :=
  let ⟨_, ho, hp⟩ := h.convex_measure_exists_lem_304
  (hp u hu).convex_measure_eq_lem_18 ho (hp u' hu')

theorem combinatorics_graph_eq_lem_2886 (h : CombinatoricsGraphNs372 P x φ) {v : ℕ → X} (core_arithmetic_eq_lem_15176 : ∀ i, v i ∈ P) (N : ℕ) :
    IsPolynomialRingsExistsPred102 v N ⊞₂ x = IsPolynomialRingsExistsPred102 (fun i => v i ⊞₂ x) N :=
  let ⟨_, ho, hp⟩ := h.convex_measure_exists_lem_304
  combinatorics_graph_eq_lem_2762 (abs_eq_zero_lem_22 ho) (f := (· ⊞₂ x)) (fun _ ha _ hb => ConvexMeasureNs1122.convex_measure_eq_lem_7224 ho ha hb)
    (fun i => hp _ (core_arithmetic_eq_lem_15176 i)) N

variable (hP : ConvexMeasureConeNs22 P)
include hP
theorem mvpoly_poly_eq_lem_20 : CombinatoricsGraphNs372 P 0 fun _ => 0 :=
  ⟨hP.zero, fun z _ => convex_measure_eq_zero_lem_128 z, 0, hP.zero, fun z _ => by simp⟩

theorem smul (h : CombinatoricsGraphNs372 P x φ) (c : ℝ≥0) : CombinatoricsGraphNs372 P (c • x) fun z => c * φ z :=
  let ⟨x', hx', e'⟩ := h.matrix_linear_eq_lem_3368
  ⟨hP.smul c x h.mem, fun z hz => by rw [convex_measure_eq_lem_5064, h.integral_eq_lem_164 z hz], c • x',
    hP.smul c x' hx', fun z hz => by rw [convex_measure_eq_lem_5064, e' z hz, mul_neg]⟩

theorem box (h : CombinatoricsGraphNs372 P x φ) (h' : CombinatoricsGraphNs372 P y ψ) : CombinatoricsGraphNs372 P (x ⊞₂ y) fun z => φ z + ψ z := by
  obtain ⟨x', hx', e⟩ := h.matrix_linear_eq_lem_3368
  obtain ⟨y', hy', e'⟩ := h'.matrix_linear_eq_lem_3368
  have g' : CombinatoricsGraphNs372 P y' fun z => -ψ z :=
    ⟨hy', e', y, h'.mem, fun z hz => by rw [h'.integral_eq_lem_164 z hz, neg_neg]⟩
  refine ⟨hP.box x h.mem y h'.mem, fun z hz => ?_, x' ⊞₂ y', hP.box x' hx' y' hy', fun z hz => ?_⟩
  · rw [h'.convex_measure_le_lem_3684 h.mem hz, h.integral_eq_lem_164 z hz, h'.integral_eq_lem_164 z hz]
  · rw [g'.convex_measure_le_lem_3684 hx' hz, e z hz, e' z hz, neg_add]

theorem core_arithmetic_prop_lem_1546 {σ : Type} {s : Finset σ} {v : σ → X} {χ : σ → X → ℝ}
    (h : ∀ i ∈ s, CombinatoricsGraphNs372 P (v i) (χ i)) : CombinatoricsGraphNs372 P (core_arithmetic_prop_lem_1546 s v) fun z => ∑ i ∈ s, χ i z :=
  (sum_mem_lem_336 (r := fun x (φ : X → ℝ) => CombinatoricsGraphNs372 P x φ) (CombinatoricsGraphNs372.mvpoly_poly_eq_lem_20 hP)
    (fun _ _ _ _ a b => CombinatoricsGraphNs372.box hP a b) h).congr fun z _ => Finset.sum_apply z s χ

theorem core_arithmetic_eq_of_matrix_lem_476 {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, CoreArithmeticNs3666.ConvexMeasureNs1122 n n' z) (α : ℝ) :
    CombinatoricsGraphNs372 P (core_arithmetic_eq_of_matrix_lem_476 n n' α) fun z => α * tensorLiouvilleDef_126 z n := by
  refine (CombinatoricsGraphNs372.box hP (CombinatoricsGraphNs372.smul hP (combinatorics_graph_eq_lem_3126 hn hn' h) α.toNNReal)
    (CombinatoricsGraphNs372.smul hP (combinatorics_graph_eq_lem_3930 hn hn' h) (-α).toNNReal)).congr fun z _ => ?_
  simp only [Real.coe_toNNReal']
  linear_combination tensorLiouvilleDef_126 z n * max_zero_sub_max_neg_zero_eq_self α

theorem convex_measure_eq_lem_5384 (h : CombinatoricsGraphNs372 P x φ) (h' : CombinatoricsGraphNs372 P y ψ) (hu : u ∈ P) (hu' : u' ∈ P) :
    (u ⊞₂ x) ⊞₂ (u' ⊞₂ y) = (u ⊞₂ u') ⊞₂ (x ⊞₂ y) := by
  rw [← h'.convex_measure_eq_lem_18 (hP.box u hu x h.mem) hu', convex_measure_eq_lem_5090 (u ⊞₂ x) u', ← h.convex_measure_eq_lem_18 hu' hu, convex_measure_eq_lem_5090 u' u,
    h'.convex_measure_eq_lem_18 (hP.box u hu u' hu') h.mem]
end CombinatoricsGraphNs372

end PlacedTensorLiouville.MatrixLinearNs370

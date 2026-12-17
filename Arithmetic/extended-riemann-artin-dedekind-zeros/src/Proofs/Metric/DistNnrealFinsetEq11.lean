module

public import Proofs.Metric.DistNnrealFinsetEq12

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {P : Set X} {x y z u u' : X}
  {φ ψ : X → ℝ}

omit [AuxNs355 X] in
theorem aux_eq_lem_15132 (hx : x ∈ P) (hy : y ∈ P) (h : ∀ z ∈ P, aux_sym_6129 z x = aux_sym_6129 z y) : x = y := by
  refine dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp ?_)
  linarith [h x hx, h y hy, dist_lem x y, aux_sym_2604 x, aux_sym_2604 y, aux_sym_876 x y]

private theorem list_sum_mem_lem_2 {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {u : σ → X} {c : σ → A} :
    ∀ l : List σ, (∀ i ∈ l, r (u i) (c i)) → r ((l.map u).foldr (· ⊞₂ ·) 0) (l.map c).sum
  | [], _ => zero
  | a :: l, h => add _ _ _ _ (h a (by simp)) (list_sum_mem_lem_2 zero add l fun i hi => h i (by simp [hi]))

theorem sum_mem_of_finset_lem_15 {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {s : Finset σ} {u : σ → X} {c : σ → A}
    (h : ∀ i ∈ s, r (u i) (c i)) : r (aux_sym_4518 s u) (∑ i ∈ s, c i) := by
  simpa only [aux_sym_4518, Finset.sum_map_toList] using
    list_sum_mem_lem_2 zero add s.toList fun i hi => h i (Finset.mem_toList.mp hi)

theorem eq_of_dist_lem_5 {Y : Type} [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y] {K : Set X} (hK : AuxNs2133 K)
    {f : X → Y}
    (hf : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) = dist x y) {u : ℕ → X} (hu : ∀ i, u i ∈ K) (N : ℕ) :
    f (aux_sym_2528 u N) = aux_sym_2528 (fun i => f (u i)) N := by
  have : AuxNs355 K := hK.aux_lem_152
  have : Nonempty K := ⟨⟨u 0, hu 0⟩⟩
  have : Nonempty Y := ⟨f (u 0)⟩
  have h0 : ∀ i ∈ Finset.range (N + 1), 0 ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have h1 : ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  have aux_sym_6589 := aux_eq_lem_14478 _ _ (fun i => (⟨u i, hu i⟩ : K)) h0 h1 isometry_subtype_coe
  have hi : Isometry fun p : K => f p := Isometry.of_dist_eq fun p q => hf p p.2 q q.2
  exact (congrArg f aux_sym_6589.symm).trans (aux_eq_lem_14478 _ _ _ h0 h1 hi)

structure AuxNs2493 (P : Set X) (x : X) (φ : X → ℝ) : Prop where
  mem : x ∈ P
  aux_sym_4277 : ∀ z ∈ P, aux_sym_6129 z x = φ z
  aux_sym_2786 : ∃ x' ∈ P, ∀ z ∈ P, aux_sym_6129 z x' = -φ z

namespace AuxNs2493
theorem aux_lem_18324 (h : AuxNs2493 P x φ) : ∃ x', x ⊞₂ x' = 0 ∧ ∀ z ∈ P, aux_sym_10020.aux_sym_5591 x x' z := by
  obtain ⟨x', hx', e'⟩ := h.aux_sym_2786
  have h1 := h.aux_sym_4277 x h.mem
  have h2 := e' x h.mem
  refine ⟨x', aux_eq_zero_lem_249 ((pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).mp ?_)
    (by linarith [aux_sym_2604 x]), fun z hz => ?_⟩
  · linarith [aux_sym_2604 x, aux_sym_2604 x', h.aux_sym_4277 x' hx', e' x' hx', aux_sym_876 x x']
  simp [aux_sym_10020.aux_sym_5591, h.aux_sym_4277 z hz, e' z hz]

omit [AuxNs355 X] in
theorem aux_lem_16995 {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, aux_sym_10020.aux_sym_5591 n n' z) :
    AuxNs2493 P n fun z => aux_sym_6129 z n :=
  ⟨hn, fun _ _ => rfl, n', hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz)⟩

omit [AuxNs355 X] in
theorem aux_lem_20983 {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, aux_sym_10020.aux_sym_5591 n n' z) :
    AuxNs2493 P n' fun z => -aux_sym_6129 z n :=
  ⟨hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz), n, hn, fun _ _ => (neg_neg _).symm⟩

omit [AuxNs355 X] in
theorem congr (h : AuxNs2493 P x φ) (e : ∀ z ∈ P, φ z = ψ z) : AuxNs2493 P x ψ :=
  let ⟨x', hx', e'⟩ := h.aux_sym_2786
  ⟨h.mem, fun z hz => (h.aux_sym_4277 z hz).trans (e z hz), x', hx', fun z hz => by
    rw [e' z hz, e z hz]⟩

omit [AuxNs355 X] in
theorem aux_lem_392 (h : AuxNs2493 P x φ) (h' : AuxNs2493 P y ψ) (e : ∀ z ∈ P, φ z = ψ z) : x = y :=
  aux_eq_lem_15132 h.mem h'.mem fun z hz => by rw [h.aux_sym_4277 z hz, h'.aux_sym_4277 z hz, e z hz]

theorem aux_lem_27896 (h : AuxNs2493 P x φ) (hu : u ∈ P) (hz : z ∈ P) :
    aux_sym_6129 z (u ⊞₂ x) = aux_sym_6129 z u + aux_sym_6129 z x :=
  let ⟨_, ho, hp⟩ := h.aux_lem_18324
  (hp u hu).aux_lem_27896 ho (hp z hz)

theorem aux_lem_58 (h : AuxNs2493 P x φ) (hu : u ∈ P) (hu' : u' ∈ P) : u ⊞₂ u' ⊞₂ x = u ⊞₂ (u' ⊞₂ x) :=
  let ⟨_, ho, hp⟩ := h.aux_lem_18324
  (hp u hu).aux_lem_58 ho (hp u' hu')

theorem aux_eq_lem_7775 (h : AuxNs2493 P x φ) {v : ℕ → X} (aux_sym_6589 : ∀ i, v i ∈ P) (N : ℕ) :
    aux_sym_2528 v N ⊞₂ x = aux_sym_2528 (fun i => v i ⊞₂ x) N :=
  let ⟨_, ho, hp⟩ := h.aux_lem_18324
  eq_of_dist_lem_5 (aux_lem_3139 ho) (f := (· ⊞₂ x)) (fun _ ha _ hb => aux_sym_5591.dist_lem_19 ho ha hb)
    (fun i => hp _ (aux_sym_6589 i)) N

variable (hP : AuxNs5943 P)
include hP
theorem aux_sym_256 : AuxNs2493 P 0 fun _ => 0 :=
  ⟨hP.zero, fun z _ => aux_eq_zero_lem_235 z, 0, hP.zero, fun z _ => by simp⟩

theorem smul (h : AuxNs2493 P x φ) (c : ℝ≥0) : AuxNs2493 P (c • x) fun z => c * φ z :=
  let ⟨x', hx', e'⟩ := h.aux_sym_2786
  ⟨hP.smul c x h.mem, fun z hz => by rw [eq_of_nnreal_lem_359, h.aux_sym_4277 z hz], c • x',
    hP.smul c x' hx', fun z hz => by rw [eq_of_nnreal_lem_359, e' z hz, mul_neg]⟩

theorem box (h : AuxNs2493 P x φ) (h' : AuxNs2493 P y ψ) : AuxNs2493 P (x ⊞₂ y) fun z => φ z + ψ z := by
  obtain ⟨x', hx', e⟩ := h.aux_sym_2786
  obtain ⟨y', hy', e'⟩ := h'.aux_sym_2786
  have g' : AuxNs2493 P y' fun z => -ψ z :=
    ⟨hy', e', y, h'.mem, fun z hz => by rw [h'.aux_sym_4277 z hz, neg_neg]⟩
  refine ⟨hP.box x h.mem y h'.mem, fun z hz => ?_, x' ⊞₂ y', hP.box x' hx' y' hy', fun z hz => ?_⟩
  · rw [h'.aux_lem_27896 h.mem hz, h.aux_sym_4277 z hz, h'.aux_sym_4277 z hz]
  · rw [g'.aux_lem_27896 hx' hz, e z hz, e' z hz, neg_add]

theorem aux_sym_4518 {σ : Type} {s : Finset σ} {v : σ → X} {χ : σ → X → ℝ}
    (h : ∀ i ∈ s, AuxNs2493 P (v i) (χ i)) : AuxNs2493 P (aux_sym_4518 s v) fun z => ∑ i ∈ s, χ i z :=
  (sum_mem_of_finset_lem_15 (r := fun x (φ : X → ℝ) => AuxNs2493 P x φ) (AuxNs2493.aux_sym_256 hP)
    (fun _ _ _ _ a b => AuxNs2493.box hP a b) h).congr fun z _ => Finset.sum_apply z s χ

theorem aux_sym_5807 {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, aux_sym_10020.aux_sym_5591 n n' z) (α : ℝ) :
    AuxNs2493 P (aux_sym_5807 n n' α) fun z => α * aux_sym_6129 z n := by
  refine (AuxNs2493.box hP (AuxNs2493.smul hP (aux_lem_16995 hn hn' h) α.toNNReal)
    (AuxNs2493.smul hP (aux_lem_20983 hn hn' h) (-α).toNNReal)).congr fun z _ => ?_
  simp only [Real.coe_toNNReal']
  linear_combination aux_sym_6129 z n * max_zero_sub_max_neg_zero_eq_self α

theorem aux_eq_lem_11881 (h : AuxNs2493 P x φ) (h' : AuxNs2493 P y ψ) (hu : u ∈ P) (hu' : u' ∈ P) :
    (u ⊞₂ x) ⊞₂ (u' ⊞₂ y) = (u ⊞₂ u') ⊞₂ (x ⊞₂ y) := by
  rw [← h'.aux_lem_58 (hP.box u hu x h.mem) hu', aux_sym_7494 (u ⊞₂ x) u', ← h.aux_lem_58 hu' hu, aux_sym_7494 u' u,
    h'.aux_lem_58 (hP.box u hu u' hu') h.mem]
end AuxNs2493

end aux_sym_4249.aux_sym_1256

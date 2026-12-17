module

public import Proofs.Finset.NnrealFinsetListEqZero

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {P : Set X} {x y z u u' : X} {φ ψ : X → ℝ}

omit [AuxNs355 X] in
theorem aux_eq_lem_15132 (hx : x ∈ P) (hy : y ∈ P) (h : ∀ z ∈ P, aux_sym_6129 z x = aux_sym_6129 z y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_lem, ← aux_sym_2604, ← aux_sym_2604, h x hx, ← h y hy, aux_sym_876 y x]
  ring

theorem sum_mem_of_finset_lem_15 {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {s : Finset σ} {u : σ → X} {c : σ → A}
    (h : ∀ i ∈ s, r (u i) (c i)) : r (aux_sym_4518 s u) (∑ i ∈ s, c i) := by
  have list : ∀ l : List σ, (∀ i ∈ l, r (u i) (c i)) → r ((l.map u).foldr (· ⊞₂ ·) 0) (l.map c).sum := by
    intro l
    induction l with
    | nil => exact fun _ => zero
    | cons a l ih =>
      exact fun hl => add _ _ _ _ (hl a List.mem_cons_self) (ih fun i hi => hl i (List.mem_cons_of_mem a hi))
  rw [← Finset.sum_map_toList]
  exact list _ fun i hi => h i (Finset.mem_toList.1 hi)

theorem eq_of_dist_lem_5 {Y : Type} [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y] {K : Set X} (hK : AuxNs2133 K) {f : X → Y}
    (hf : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) = dist x y) {u : ℕ → X} (hu : ∀ i, u i ∈ K) (N : ℕ) :
    f (aux_sym_2528 u N) = aux_sym_2528 (fun i => f (u i)) N := by
  have := hK.aux_lem_152
  have : Nonempty K := hK.ne.to_subtype
  have h0 : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have h1 : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
  have iso : Isometry fun x : K => f x := Isometry.of_dist_eq fun x y => hf x x.2 y y.2
  have e₁ := aux_eq_lem_14478 _ _ (fun i => (⟨u i, hu i⟩ : K)) h0 h1 isometry_subtype_coe
  have e₂ := aux_eq_lem_14478 _ _ (fun i => (⟨u i, hu i⟩ : K)) h0 h1 iso
  rw [aux_sym_2528, aux_sym_2528, ← e₂, e₁]

structure AuxNs2493 (P : Set X) (x : X) (φ : X → ℝ) : Prop where
  mem : x ∈ P
  aux_sym_4277 : ∀ z ∈ P, aux_sym_6129 z x = φ z
  aux_sym_2786 : ∃ x' ∈ P, ∀ z ∈ P, aux_sym_6129 z x' = -φ z

namespace AuxNs2493
theorem aux_lem_18324 (h : AuxNs2493 P x φ) : ∃ x', x ⊞₂ x' = 0 ∧ ∀ z ∈ P, aux_sym_10020.aux_sym_5591 x x' z := by
  obtain ⟨x', hx', e⟩ := h.aux_sym_2786
  have cross : aux_sym_6129 x x' = -aux_sym_2804 x ^ 2 := by rw [e x h.mem, ← h.aux_sym_4277 x h.mem, aux_sym_2604]
  have sq : aux_sym_2804 x' ^ 2 = aux_sym_2804 x ^ 2 := by
    rw [← aux_sym_2604, e x' hx', ← h.aux_sym_4277 x' hx', aux_sym_876, cross, neg_neg]
  exact ⟨x', aux_eq_zero_lem_249 ((sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 sq) cross.le,
    fun z hz => by rw [aux_sym_10020.aux_sym_5591, h.aux_sym_4277 z hz, e z hz, add_neg_cancel]⟩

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
  ⟨h.mem, fun z hz => (h.aux_sym_4277 z hz).trans (e z hz),
    h.aux_sym_2786.imp fun _ hx' => ⟨hx'.1, fun z hz => by rw [hx'.2 z hz, e z hz]⟩⟩

omit [AuxNs355 X] in
theorem aux_lem_392 (h : AuxNs2493 P x φ) (h' : AuxNs2493 P y ψ) (e : ∀ z ∈ P, φ z = ψ z) : x = y :=
  aux_eq_lem_15132 h.mem h'.mem fun z hz => by rw [h.aux_sym_4277 z hz, h'.aux_sym_4277 z hz, e z hz]

theorem aux_lem_27896 (h : AuxNs2493 P x φ) (hu : u ∈ P) (hz : z ∈ P) : aux_sym_6129 z (u ⊞₂ x) = aux_sym_6129 z u + aux_sym_6129 z x :=
  let ⟨_, o, k⟩ := h.aux_lem_18324
  aux_sym_10020.aux_sym_5591.aux_lem_27896 o (k u hu) (k z hz)

theorem aux_lem_58 (h : AuxNs2493 P x φ) (hu : u ∈ P) (hu' : u' ∈ P) : u ⊞₂ u' ⊞₂ x = u ⊞₂ (u' ⊞₂ x) :=
  let ⟨_, o, k⟩ := h.aux_lem_18324
  aux_sym_10020.aux_sym_5591.aux_lem_58 o (k u hu) (k u' hu')

theorem aux_eq_lem_7775 (h : AuxNs2493 P x φ) {v : ℕ → X} (aux_sym_6589 : ∀ i, v i ∈ P) (N : ℕ) :
    aux_sym_2528 v N ⊞₂ x = aux_sym_2528 (fun i => v i ⊞₂ x) N :=
  let ⟨_, o, k⟩ := h.aux_lem_18324
  eq_of_dist_lem_5 (f := (· ⊞₂ x)) (aux_lem_3139 o) (fun _ ha _ hb => aux_sym_10020.aux_sym_5591.dist_lem_19 o ha hb) (fun i => k _ (aux_sym_6589 i)) N

variable (hP : AuxNs5943 P)
include hP
theorem aux_sym_256 : AuxNs2493 P 0 fun _ => 0 :=
  ⟨hP.zero, fun z _ => aux_eq_zero_lem_235 z, 0, hP.zero, fun z _ => by rw [aux_eq_zero_lem_235, neg_zero]⟩

theorem smul (h : AuxNs2493 P x φ) (c : ℝ≥0) : AuxNs2493 P (c • x) fun z => c * φ z := by
  obtain ⟨x', hx', e⟩ := h.aux_sym_2786
  exact ⟨hP.smul c x h.mem, fun z hz => by rw [eq_of_nnreal_lem_359, h.aux_sym_4277 z hz], c • x', hP.smul c x' hx',
    fun z hz => by rw [eq_of_nnreal_lem_359, e z hz, mul_neg]⟩

theorem box (h : AuxNs2493 P x φ) (h' : AuxNs2493 P y ψ) : AuxNs2493 P (x ⊞₂ y) fun z => φ z + ψ z := by
  obtain ⟨x', hx', e⟩ := h.aux_sym_2786
  obtain ⟨y', hy', e'⟩ := h'.aux_sym_2786
  have aux_sym_8717 : AuxNs2493 P y' fun z => -ψ z :=
    ⟨hy', e', y, h'.mem, fun z hz => by rw [h'.aux_sym_4277 z hz, neg_neg]⟩
  exact ⟨hP.box x h.mem y h'.mem, fun z hz => by rw [h'.aux_lem_27896 h.mem hz, h.aux_sym_4277 z hz, h'.aux_sym_4277 z hz],
    x' ⊞₂ y', hP.box x' hx' y' hy', fun z hz => by rw [aux_sym_8717.aux_lem_27896 hx' hz, e z hz, e' z hz, neg_add]⟩

theorem aux_sym_4518 {σ : Type} {s : Finset σ} {v : σ → X} {χ : σ → X → ℝ} (h : ∀ i ∈ s, AuxNs2493 P (v i) (χ i)) :
    AuxNs2493 P (aux_sym_4518 s v) fun z => ∑ i ∈ s, χ i z :=
  (sum_mem_of_finset_lem_15 (r := AuxNs2493 P) (aux_sym_256 hP) (fun _ _ _ _ => box hP) h).congr fun z _ => Finset.sum_apply z s χ

theorem aux_sym_5807 {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, aux_sym_10020.aux_sym_5591 n n' z) (α : ℝ) :
    AuxNs2493 P (aux_sym_5807 n n' α) fun z => α * aux_sym_6129 z n := by
  refine (((aux_lem_16995 hn hn' h).smul hP _).box hP ((aux_lem_20983 hn hn' h).smul hP _)).congr fun z _ => ?_
  rw [Real.coe_toNNReal', Real.coe_toNNReal', mul_neg, ← sub_eq_add_neg, ← sub_mul, max_zero_sub_max_neg_zero_eq_self]

theorem aux_eq_lem_11881 (h : AuxNs2493 P x φ) (h' : AuxNs2493 P y ψ) (hu : u ∈ P) (hu' : u' ∈ P) :
    (u ⊞₂ x) ⊞₂ (u' ⊞₂ y) = (u ⊞₂ u') ⊞₂ (x ⊞₂ y) := by
  rw [← h'.aux_lem_58 (hP.box u hu x h.mem) hu', aux_sym_7494 (u ⊞₂ x) u', ← h.aux_lem_58 hu' hu, aux_sym_7494 u' u,
    h'.aux_lem_58 (hP.box u hu u' hu') h.mem]
end AuxNs2493

end aux_sym_4249.aux_sym_1256

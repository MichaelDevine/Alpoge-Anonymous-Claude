module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticEqPart12

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def IsSumEqZeroPred6 {J P : Type} [Fintype J] (S : J → F) (ν : J → P) (v : J → F) (p : P) : F :=
  ∑ j, propIndicator (S j = 1 ∧ ν j = p) * v j

namespace CoreArithmeticNs628
section
variable {J P P' : Type} [Fintype J] [Fintype P] {S v : J → F} {ν : J → P}

lemma abs_eq_zero_lem_48 {p : P} (h : ∀ j, S j = 1 → ν j ≠ p) : IsSumEqZeroPred6 S ν v p = 0 := by
  exact Finset.sum_eq_zero fun j _ => by rw [core_arithmetic_eq_zero_lem_742 fun h' => h j h'.1 h'.2, zero_mul]

lemma core_arithmetic_eq_of_inj_lem_48 (h : Set.InjOn ν {j | S j = 1}) {j : J} (hj : S j = 1) : IsSumEqZeroPred6 S ν v (ν j) = v j := by
  unfold IsSumEqZeroPred6
  rw [Fintype.sum_eq_single j fun i hi => by
    rw [core_arithmetic_eq_zero_lem_742 fun h' => hi (h h'.1 hj h'.2), zero_mul], core_arithmetic_eq_zero_lem_194 ⟨hj, rfl⟩, one_mul]

lemma abs_iff_lem_160 (h : Set.InjOn ν {j | S j = 1}) {p : P} : IsSumEqZeroPred6 S ν S p = 1 ↔ ∃ j, S j = 1 ∧ ν j = p := by
  constructor
  · intro h1
    by_contra hn
    simp only [not_exists, not_and] at hn
    rw [abs_eq_zero_lem_48 hn] at h1
    exact zero_ne_one h1
  · rintro ⟨j, hj, rfl⟩
    exact (core_arithmetic_eq_of_inj_lem_48 h hj).trans hj

lemma core_arithmetic_eq_of_abs_lem_4 (h : Set.InjOn ν {j | S j = 1}) (ν' : P → P') (p : P') :
    IsSumEqZeroPred6 (IsSumEqZeroPred6 S ν S) ν' (IsSumEqZeroPred6 S ν v) p = IsSumEqZeroPred6 S (fun j => ν' (ν j)) v p := by
  have key : ∀ j, ∑ q, propIndicator (IsSumEqZeroPred6 S ν S q = 1 ∧ ν' q = p) * (propIndicator (S j = 1 ∧ ν j = q) * v j) =
      propIndicator (S j = 1 ∧ ν' (ν j) = p) * v j := fun j => by
    rw [Fintype.sum_eq_single (ν j) fun q hq => by rw [core_arithmetic_eq_zero_lem_742 (p := S j = 1 ∧ ν j = q) fun h' => hq h'.2.symm, zero_mul, mul_zero]]
    by_cases hj : S j = 1
    · rw [core_arithmetic_eq_of_inj_lem_48 h hj]; simp [hj]
    · simp [hj]
  calc IsSumEqZeroPred6 (IsSumEqZeroPred6 S ν S) ν' (IsSumEqZeroPred6 S ν v) p
      = ∑ q, propIndicator (IsSumEqZeroPred6 S ν S q = 1 ∧ ν' q = p) * ∑ j, propIndicator (S j = 1 ∧ ν j = q) * v j := rfl
    _ = ∑ j, ∑ q, propIndicator (IsSumEqZeroPred6 S ν S q = 1 ∧ ν' q = p) * (propIndicator (S j = 1 ∧ ν j = q) * v j) := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => key j

end

variable [Val]

def CoreArithmeticNs1894 (s : ℕ) (Kv : Type) {J P : Type} [Fintype J] (CoreArithmeticNs3170 : (J → F) → Prop) (ν : (J → F) → J → P) : Prop :=
  (∀ S, CoreArithmeticNs3170 S → Set.InjOn (ν S) {j | S j = 1}) ∧
  TensorLiouvilleNs122 s fun x : J ⊕ (J ⊕ P) × Kv → F => propIndicator (CoreArithmeticNs3170 (fun j => x (.inl j)) ∧ ∀ p k, x (.inr (.inr p, k)) =
    IsSumEqZeroPred6 (fun j => x (.inl j)) (ν fun j => x (.inl j)) (fun j => x (.inr (.inl j, k))) p)

def CoreArithmeticNs1294 {T : ℕ} (s : ℕ) (Kv : Type) {Q Q' : Type} [Fintype Q] (CoreArithmeticNs3170 : (BitHypercube T × Q → F) → Prop)
    (ν : (BitHypercube T × Q → F) → BitHypercube T × Q → BitHypercube T × Q') : Prop :=
  (∀ S, CoreArithmeticNs3170 S → Set.InjOn (ν S) {p | S p = 1}) ∧
  TensorLiouvilleNs180 s fun x : BitHypercube T → Q ⊕ (Q ⊕ Q') × Kv → F => propIndicator (CoreArithmeticNs3170 (fun p => x p.1 (.inl p.2)) ∧ ∀ g q k,
    x g (.inr (.inr q, k)) = IsSumEqZeroPred6 (fun p => x p.1 (.inl p.2)) (ν fun p => x p.1 (.inl p.2))
      (fun p => x p.1 (.inr (.inl p.2, k))) (g, q))

variable {T s s' : ℕ} {Kv Q Q₁ Q₂ : Type} [Fintype Kv] [Fintype Q] [Fintype Q₁]

def shift (ν : (Q → F) → Q → Q₁) (sh : Q₁ → BitHypercube T) (S : BitHypercube T × Q → F) (p : BitHypercube T × Q) : BitHypercube T × Q₁ :=
  (p.1 + sh (ν (fun q => S (p.1, q)) p.2), ν (fun q => S (p.1, q)) p.2)

omit [Val] in
lemma core_arithmetic_eq_lem_5762 (ν : (Q → F) → Q → Q₁) (sh : Q₁ → BitHypercube T) (S v : BitHypercube T × Q → F) (g : BitHypercube T) (p : Q₁) :
    IsSumEqZeroPred6 S (shift ν sh S) v (g + sh p, p) =
      IsSumEqZeroPred6 (fun q => S (g, q)) (ν fun q => S (g, q)) (fun q => v (g, q)) p := by
  simp only [IsSumEqZeroPred6]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single g fun g' hg => Finset.sum_eq_zero fun q _ => by
    rw [core_arithmetic_eq_zero_lem_742, zero_mul]
    rintro ⟨-, he⟩
    simp only [shift, Prod.mk.injEq] at he
    rw [he.2] at he
    exact hg (add_right_cancel he.1)]
  refine Finset.sum_congr rfl fun q _ => congrArg (· * _) (core_arithmetic_eq_lem_7614 ?_)
  simp only [shift, Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by rw [h.2], h.2⟩⟩

lemma CoreArithmeticNs1894.shift {CoreArithmeticNs3170 : (Q → F) → Prop} {ν : (Q → F) → Q → Q₁} (h : CoreArithmeticNs1894 s Kv CoreArithmeticNs3170 ν) (sh : Q₁ → BitHypercube T) :
    CoreArithmeticNs1294 s Kv (fun S => ∀ g, CoreArithmeticNs3170 fun q => S (g, q)) (shift ν sh) := by
  refine ⟨fun S hS => ?_, ?_⟩
  · rintro ⟨g₁, q₁⟩ h₁ ⟨g₂, q₂⟩ h₂ he
    simp only [CoreArithmeticNs628.shift, Prod.mk.injEq] at he
    obtain ⟨e₁, e₂⟩ := he
    rw [e₂] at e₁
    obtain rfl : g₁ = g₂ := add_right_cancel e₁
    rw [h.1 _ (hS g₁) h₁ h₂ e₂]
  · have H := prod_eq_lem_326 (T := T) (tensor_liouville_eq_lem_614 h.2 fun i : Q ⊕ (Q ⊕ Q₁) × Kv =>
      (Sum.elim (fun q => ((0 : BitHypercube T), Sum.inl q))
        (fun c => (c.1.elim (fun _ => 0) sh, Sum.inr c)) i : BitHypercube T × (Q ⊕ (Q ⊕ Q₁) × Kv)))
    refine tensor_liouville_eq_lem_310 H le_rfl fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero, prod_eq_lem_438]
    refine core_arithmetic_eq_lem_7614 ⟨fun ⟨hG, hO⟩ g => ⟨hG g, fun p k => ?_⟩, fun H => ⟨fun g => (H g).1, fun g q k => ?_⟩⟩
    · rw [hO, core_arithmetic_eq_lem_5762]
    · have e := (H (g - sh q)).2 q k
      rw [sub_add_cancel] at e
      rw [e]
      conv_rhs => rw [← sub_add_cancel g (sh q)]
      exact (core_arithmetic_eq_lem_5762 ν sh (fun p => x p.1 (Sum.inl p.2)) (fun p => x p.1 (Sum.inr (Sum.inl p.2, k))) _ _).symm

lemma CoreArithmeticNs1294.comp {G : (BitHypercube T × Q → F) → Prop} {ν : (BitHypercube T × Q → F) → BitHypercube T × Q → BitHypercube T × Q₁}
    {G' : (BitHypercube T × Q₁ → F) → Prop} {ν' : (BitHypercube T × Q₁ → F) → BitHypercube T × Q₁ → BitHypercube T × Q₂}
    (h : CoreArithmeticNs1294 s (Option Kv) G ν) (h' : CoreArithmeticNs1294 s' Kv G' ν') :
    CoreArithmeticNs1294 (card Q₁ * (card Kv + 1) + (s + s')) Kv (fun S => G S ∧ G' (IsSumEqZeroPred6 S (ν S) S))
      fun S p => ν' (IsSumEqZeroPred6 S (ν S) S) (ν S p) := by
  refine ⟨fun S ⟨hG, hG'⟩ => ?_, ?_⟩
  · intro p₁ h₁ p₂ h₂ he
    have a₁ : IsSumEqZeroPred6 S (ν S) S (ν S p₁) = 1 := (core_arithmetic_eq_of_inj_lem_48 (h.1 S hG) h₁).trans h₁
    have a₂ : IsSumEqZeroPred6 S (ν S) S (ν S p₂) = 1 := (core_arithmetic_eq_of_inj_lem_48 (h.1 S hG) h₂).trans h₂
    exact h.1 S hG h₁ h₂ (h'.1 _ hG' a₁ a₂ he)
  · let r₁ : Q ⊕ (Q ⊕ Q₁) × Option Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
      Sum.elim (fun q => .inl (.inl q)) fun c =>
        c.1.elim (fun q => c.2.elim (.inl (.inl q)) fun k => .inl (.inr (.inl q, k))) fun q₁ => .inr (q₁, c.2)
    let r₂ : Q₁ ⊕ (Q₁ ⊕ Q₂) × Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
      Sum.elim (fun q₁ => .inr (q₁, none)) fun c =>
        c.1.elim (fun q₁ => .inr (q₁, some c.2)) fun q₂ => .inl (.inr (.inr q₂, c.2))
    have H := tensor_liouville_eq_of_sum_lem_2 (B := Q₁ × Option Kv)
      (matrix_eq_lem_692 (tensor_liouville_eq_lem_668 h.2 (f := fun z i => z (r₁ i)) fun i => ⟨r₁ i, id, fun _ => rfl⟩)
        (tensor_liouville_eq_lem_668 h'.2 (f := fun z i => z (r₂ i)) fun i => ⟨r₂ i, id, fun _ => rfl⟩))
    refine tensor_liouville_eq_lem_310 H (le_of_eq (by rw [Fintype.card_prod, Fintype.card_option])) fun x => ?_
    simp only [r₁, r₂, Sum.elim_inl, Sum.elim_inr, ← prod_eq_lem_524]
    refine (TensorLiouvilleNs80.sum_eq_lem_2570 (fun g (c : Q₁ × Option Kv) => IsSumEqZeroPred6 (fun p => x p.1 (Sum.inl p.2))
      (ν fun p => x p.1 (Sum.inl p.2)) (fun p => c.2.elim (x p.1 (Sum.inl p.2)) fun k => x p.1 (Sum.inr (Sum.inl p.2, k)))
      (g, c.1)) fun b => ?_).symm
    constructor
    · rintro ⟨⟨hG, hb⟩, hG', hO⟩
      have hb' : b = (fun g (c : Q₁ × Option Kv) => IsSumEqZeroPred6 (fun p => x p.1 (Sum.inl p.2))
      (ν fun p => x p.1 (Sum.inl p.2)) (fun p => c.2.elim (x p.1 (Sum.inl p.2)) fun k => x p.1 (Sum.inr (Sum.inl p.2, k)))
      (g, c.1)) := funext fun g => funext fun c => by
        rw [hb]; rcases c with ⟨q, _ | k⟩ <;> rfl
      subst hb'
      simp only [Option.elim, Prod.mk.eta] at hG' hO
      refine ⟨rfl, ⟨hG, hG'⟩, fun g q k => ?_⟩
      rw [hO, core_arithmetic_eq_of_abs_lem_4 (h.1 _ hG)]
    · rintro ⟨rfl, ⟨hG, hG'⟩, hO⟩
      refine ⟨⟨hG, fun g q o => by cases o <;> rfl⟩, ?_, fun g q k => ?_⟩
      · simpa only [Option.elim, Prod.mk.eta] using hG'
      · simp only [Option.elim, Prod.mk.eta]
        rw [hO, core_arithmetic_eq_of_abs_lem_4 (h.1 _ hG)]

lemma CoreArithmeticNs1294.mono {G : (BitHypercube T × Q → F) → Prop} {ν : (BitHypercube T × Q → F) → BitHypercube T × Q → BitHypercube T × Q₂}
    (h : CoreArithmeticNs1294 s Kv G ν) (hs : s ≤ s') : CoreArithmeticNs1294 s' Kv G ν := by
  exact ⟨h.1, tensor_liouville_eq_lem_310 h.2 hs fun _ => rfl⟩

omit [Val] in
lemma abs_sum_le_lem_122 {D : Type} [Fintype D] {ν : (Q → F) → Q → Q₁} (col : Q₁ → D) (ι : D → BitHypercube T) {S : BitHypercube T × Q → F}
    (h : Set.InjOn (shift ν (fun p => ι (col p)) S) {p | S p = 1}) (g : BitHypercube T) :
    wt (fun p => IsSumEqZeroPred6 S (shift ν (fun p => ι (col p)) S) S (g, p)) ≤
      ∑ d, #{q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d} := by
  have hsub : ({p | IsSumEqZeroPred6 S (shift ν (fun p => ι (col p)) S) S (g, p) = 1} : Finset Q₁) ⊆
      Finset.univ.biUnion fun d => ({q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d} : Finset Q).image
        (ν fun q => S (g - ι d, q)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, abs_iff_lem_160 h] at hp
    obtain ⟨⟨g', q⟩, hq, he⟩ := hp
    simp only [shift, Prod.mk.injEq] at he
    obtain ⟨e₁, e₂⟩ := he
    rw [e₂] at e₁
    obtain rfl : g' = g - ι (col p) := eq_sub_of_add_eq e₁
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
    exact ⟨col p, q, ⟨hq, by rw [e₂]⟩, e₂⟩
  unfold wt
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun d _ => Finset.card_image_le

end CoreArithmeticNs628
end
end PlacedTensorLiouville.PlaquetteModels

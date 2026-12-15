module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticEqPart7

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

lemma abs_eq_zero_lem_48 {p : P} (h : ∀ j, S j = 1 → ν j ≠ p) : IsSumEqZeroPred6 S ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [core_arithmetic_eq_zero_lem_742 fun e => h j e.1 e.2, zero_mul]

lemma core_arithmetic_eq_of_inj_lem_48 (h : Set.InjOn ν {j | S j = 1}) {j : J} (hj : S j = 1) : IsSumEqZeroPred6 S ν v (ν j) = v j := by
  rw [IsSumEqZeroPred6, Fintype.sum_eq_single j fun i hi => by rw [core_arithmetic_eq_zero_lem_742 fun e => hi (h e.1 hj e.2), zero_mul]]
  simp [hj]

lemma abs_iff_lem_160 (h : Set.InjOn ν {j | S j = 1}) {p : P} : IsSumEqZeroPred6 S ν S p = 1 ↔ ∃ j, S j = 1 ∧ ν j = p := by
  refine ⟨fun e => by_contra fun n => ?_, ?_⟩
  · rw [abs_eq_zero_lem_48 fun j a b => n ⟨j, a, b⟩] at e
    exact zero_ne_one e
  · rintro ⟨j, hj, rfl⟩
    rw [core_arithmetic_eq_of_inj_lem_48 h hj, hj]

lemma core_arithmetic_eq_of_abs_lem_4 (h : Set.InjOn ν {j | S j = 1}) (ν' : P → P') (p : P') :
    IsSumEqZeroPred6 (IsSumEqZeroPred6 S ν S) ν' (IsSumEqZeroPred6 S ν v) p = IsSumEqZeroPred6 S (fun j => ν' (ν j)) v p := by
  have key : ∀ j, ∑ q, propIndicator (IsSumEqZeroPred6 S ν S q = 1 ∧ ν' q = p) * (propIndicator (S j = 1 ∧ ν j = q) * v j) =
      propIndicator (S j = 1 ∧ ν' (ν j) = p) * v j := fun j => by
    rw [Fintype.sum_eq_single (ν j) fun q hq => by rw [core_arithmetic_eq_zero_lem_742 (p := _ ∧ ν j = q) fun e => hq e.2.symm]; simp]
    by_cases hj : S j = 1
    · simp [core_arithmetic_eq_of_inj_lem_48 h hj, hj]
    · simp [hj]
  conv_rhs => rw [IsSumEqZeroPred6, ← sum_congr rfl fun j _ => key j, sum_comm]
  exact sum_congr rfl fun q _ => by rw [IsSumEqZeroPred6.eq_1 S ν v, mul_sum]

lemma abs_eq_lem_1496 (h : Set.InjOn ν {j | S j = 1}) {ν' : P → P'} (h' : Set.InjOn ν' {p | IsSumEqZeroPred6 S ν S p = 1}) :
    Set.InjOn (fun j => ν' (ν j)) {j | S j = 1} := fun i hi j hj e =>
  h hi hj (h' ((abs_iff_lem_160 h).2 ⟨i, hi, rfl⟩) ((abs_iff_lem_160 h).2 ⟨j, hj, rfl⟩) e)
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
  rw [IsSumEqZeroPred6, Fintype.sum_prod_type, Fintype.sum_eq_single g fun g' hg => sum_eq_zero fun q _ => ?_]
  · refine sum_congr rfl fun q _ => congrArg (· * _) (core_arithmetic_eq_lem_7614 (and_congr_right fun _ => ?_))
    simp only [shift, Prod.mk.injEq]
    exact ⟨fun e => e.2, fun e => ⟨by rw [e], e⟩⟩
  · rw [core_arithmetic_eq_zero_lem_742, zero_mul]
    simp only [shift, Prod.mk.injEq]
    rintro ⟨-, e, rfl⟩
    exact hg (add_right_cancel e)

lemma CoreArithmeticNs1894.shift {CoreArithmeticNs3170 : (Q → F) → Prop} {ν : (Q → F) → Q → Q₁} (h : CoreArithmeticNs1894 s Kv CoreArithmeticNs3170 ν) (sh : Q₁ → BitHypercube T) :
    CoreArithmeticNs1294 s Kv (fun S => ∀ g, CoreArithmeticNs3170 fun q => S (g, q)) (shift ν sh) := by
  refine ⟨fun S hS p hp p' hp' e => ?_, ?_⟩
  · obtain ⟨g, q⟩ := p
    obtain ⟨g', q'⟩ := p'
    simp only [CoreArithmeticNs628.shift, Prod.mk.injEq] at e
    obtain rfl : g = g' := add_right_cancel (e.2 ▸ e.1)
    exact congrArg _ (h.1 _ (hS g) hp hp' e.2)
  refine tensor_liouville_eq_lem_310 (prod_eq_lem_326 (tensor_liouville_eq_lem_614 h.2 fun i => (i.elim (fun _ => 0) fun r => r.1.elim (fun _ => 0) sh, i))) le_rfl
    fun x => ?_
  simp only [prod_eq_lem_438, Sum.elim_inl, Sum.elim_inr, add_zero, forall_and]
  refine core_arithmetic_eq_lem_7614 (and_congr_right fun _ => ⟨fun H g p k => ?_, fun H g p k => ?_⟩)
  · rw [H, core_arithmetic_eq_lem_5762]
  · rw [← sub_add_cancel g (sh p), H, core_arithmetic_eq_lem_5762]

lemma CoreArithmeticNs1294.comp {G : (BitHypercube T × Q → F) → Prop} {ν : (BitHypercube T × Q → F) → BitHypercube T × Q → BitHypercube T × Q₁}
    {G' : (BitHypercube T × Q₁ → F) → Prop} {ν' : (BitHypercube T × Q₁ → F) → BitHypercube T × Q₁ → BitHypercube T × Q₂}
    (h : CoreArithmeticNs1294 s (Option Kv) G ν) (h' : CoreArithmeticNs1294 s' Kv G' ν') :
    CoreArithmeticNs1294 (card Q₁ * (card Kv + 1) + (s + s')) Kv (fun S => G S ∧ G' (IsSumEqZeroPred6 S (ν S) S))
      fun S p => ν' (IsSumEqZeroPred6 S (ν S) S) (ν S p) := by
  refine ⟨fun S hS => abs_eq_lem_1496 (h.1 S hS.1) (h'.1 _ hS.2), ?_⟩
  let r₁ : Q ⊕ (Q ⊕ Q₁) × Option Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
    Sum.elim (fun q => .inl (.inl q)) fun r => r.1.elim
      (fun q => r.2.elim (.inl (.inl q)) fun k => .inl (.inr (.inl q, k))) fun p => .inr (p, r.2)
  let r₂ : Q₁ ⊕ (Q₁ ⊕ Q₂) × Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
    Sum.elim (fun p => .inr (p, none)) fun r => r.1.elim
      (fun p => .inr (p, some r.2)) fun p => .inl (.inr (.inr p, r.2))
  refine tensor_liouville_eq_lem_310 (tensor_liouville_eq_of_sum_lem_2 (matrix_eq_lem_692 (tensor_liouville_eq_lem_668 (f := fun y i => y (r₁ i)) h.2 fun _ => .polynomialRingsDef_42 _)
    (tensor_liouville_eq_lem_668 (f := fun y i => y (r₂ i)) h'.2 fun _ => .polynomialRingsDef_42 _))) (by simp) fun x => ?_
  simp only [r₁, r₂, Sum.elim_inl, Sum.elim_inr, tensor_liouville_eq_zero_lem_10, Option.forall, Option.elim_none, Option.elim_some]
  generalize (fun p : BitHypercube T × Q => x p.1 (.inl p.2)) = S
  refine (TensorLiouvilleNs80.sum_eq_lem_2570 (fun g b => IsSumEqZeroPred6 S (ν S) (b.2.elim S fun k p => x p.1 (.inr (.inl p.2, k))) (g, b.1))
    fun u => ⟨?_, ?_⟩).symm
  · rintro ⟨⟨g₁, m₁⟩, g₂, m₂⟩
    have e : (fun p : BitHypercube T × Q₁ => u p.1 (p.2, none)) = IsSumEqZeroPred6 S (ν S) S := funext fun p => (m₁ _ _).1
    refine ⟨funext₂ fun g b => ?_, ⟨g₁, e ▸ g₂⟩, fun g q k => ?_⟩
    · rcases b with ⟨p, _ | k⟩
      exacts [(m₁ g p).1, (m₁ g p).2 k]
    · rw [m₂, e, ← core_arithmetic_eq_of_abs_lem_4 (h.1 S g₁)]
      exact congrArg (IsSumEqZeroPred6 _ _ · _) (funext fun p => (m₁ _ _).2 k)
  · rintro ⟨rfl, ⟨g₁, g₂⟩, m⟩
    exact ⟨⟨g₁, fun g p => ⟨rfl, fun _ => rfl⟩⟩, g₂, fun g q k => (m g q k).trans (core_arithmetic_eq_of_abs_lem_4 (h.1 S g₁) _ _).symm⟩

lemma CoreArithmeticNs1294.mono {G : (BitHypercube T × Q → F) → Prop} {ν : (BitHypercube T × Q → F) → BitHypercube T × Q → BitHypercube T × Q₂}
    (h : CoreArithmeticNs1294 s Kv G ν) (hs : s ≤ s') : CoreArithmeticNs1294 s' Kv G ν := ⟨h.1, matrixMatrixDef_14.mono h.2 hs⟩

omit [Val] in
lemma abs_sum_le_lem_122 {D : Type} [Fintype D] {ν : (Q → F) → Q → Q₁} (col : Q₁ → D) (ι : D → BitHypercube T) {S : BitHypercube T × Q → F}
    (h : Set.InjOn (shift ν (fun p => ι (col p)) S) {p | S p = 1}) (g : BitHypercube T) :
    wt (fun p => IsSumEqZeroPred6 S (shift ν (fun p => ι (col p)) S) S (g, p)) ≤
      ∑ d, #{q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d} := by
  refine (card_le_card (t := univ.biUnion fun d => image (ν fun q => S (g - ι d, q))
    {q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d}) fun p hp => ?_).trans
    (card_biUnion_le.trans (sum_le_sum fun d _ => card_image_le))
  obtain ⟨⟨g', q⟩, a, e⟩ := (abs_iff_lem_160 h).1 (mem_filter.1 hp).2
  simp only [shift, Prod.mk.injEq] at e
  obtain rfl : g' = g - ι (col p) := eq_sub_of_add_eq (e.2 ▸ e.1)
  exact mem_biUnion.2 ⟨col p, mem_univ _, mem_image.2 ⟨q, mem_filter.2 ⟨mem_univ _, a, congrArg col e.2⟩, e.2⟩⟩

end CoreArithmeticNs628
end
end PlacedTensorLiouville.PlaquetteModels

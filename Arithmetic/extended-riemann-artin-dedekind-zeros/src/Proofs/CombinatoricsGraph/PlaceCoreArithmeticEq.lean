module
public import Proofs.CoreArithmetic.PlaceMatrixLinearEqPart2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.Place
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

variable {J J' P Q C Kv ι : Type} {s s' T : ℕ}

lemma core_arithmetic_eq_lem_25108 {B : Type} [Fintype B] {p : (BitHypercube T → ι ⊕ B → F) → Prop} {q : (BitHypercube T → ι → F) → Prop}
    (h : TensorLiouvilleNs180 s fun x => propIndicator (p x)) (f : (BitHypercube T → ι → F) → BitHypercube T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : TensorLiouvilleNs180 (card B + s) fun x => propIndicator (q x) :=
  tensor_liouville_eq_lem_310 (tensor_liouville_eq_of_sum_lem_2 h) le_rfl fun x => (TensorLiouvilleNs80.sum_eq_lem_2570 (f x) fun b => e x b).symm

lemma core_arithmetic_eq_lem_25764 {p q : (BitHypercube T → ι → F) → Prop} (h : TensorLiouvilleNs180 s fun x => propIndicator (p x)) (h' : TensorLiouvilleNs180 s' fun x => propIndicator (q x)) :
    TensorLiouvilleNs180 (s + s') fun x => propIndicator (p x ∧ q x) :=
  tensor_liouville_eq_lem_310 (matrix_eq_lem_692 h h') le_rfl fun x => prod_eq_lem_524 _ _

lemma core_arithmetic_eq_lem_20752 {I : Type} [Fintype I] {p : I → (BitHypercube T → ι → F) → Prop} (h : ∀ i, TensorLiouvilleNs180 s fun x => propIndicator (p i x)) :
    TensorLiouvilleNs180 (card I * s) fun x => propIndicator (∀ i, p i x) := by
  have key (S : Finset I) : TensorLiouvilleNs180 (S.card * s) fun x => propIndicator (∀ i ∈ S, p i x) := by
    induction S using Finset.induction_on with
    | empty => exact tensor_liouville_eq_lem_310 (tensor_liouville_eq_lem_788.loc (T := T) (tensor_liouville_eq_lem_76 (s := 0) (ι := ι))) (by simp) fun x => by simp [propIndicator]
    | insert a S ha ih =>
      exact tensor_liouville_eq_lem_310 (core_arithmetic_eq_lem_25764 (h a) ih) (by rw [Finset.card_insert_of_notMem ha]; exact le_of_eq (by ring))
        fun x => by simp [forall_eq_or_imp]
  exact tensor_liouville_eq_lem_310 (key univ) (by simp) fun x => by simp

variable [Fintype J] [Fintype J']

def CombinatoricsGraphNs392 (Kv : Type) (s : ℕ) (CoreArithmeticNs3170 : (J → C → F) → Prop) (φ : (J → C → F) → J → Option P) : Prop :=
  TensorLiouvilleNs122 s fun x : (J ⊕ P) × (C ⊕ Kv) → F => propIndicator (CoreArithmeticNs3170 (fun a t => x (.inl a, .inl t)) ∧
    ∀ p r, x (.inr p, r) = matrix_linear_eq_lem_120 (φ fun a t => x (.inl a, .inl t)) (fun a => x (.inl a, r)) p)

def CoreArithmeticNs1694 (Kv : Type) (s : ℕ) (CoreArithmeticNs3170 : (BitHypercube T × J → C → F) → Prop)
    (Ψ : (BitHypercube T × J → C → F) → BitHypercube T × J → Option (BitHypercube T × P)) : Prop :=
  TensorLiouvilleNs180 s fun x : BitHypercube T → (J ⊕ P) × (C ⊕ Kv) → F => propIndicator (CoreArithmeticNs3170 (fun o t => x o.1 (.inl o.2, .inl t)) ∧
    ∀ g p r, x g (.inr p, r) = matrix_linear_eq_lem_120 (Ψ fun o t => x o.1 (.inl o.2, .inl t)) (fun o => x o.1 (.inl o.2, r)) (g, p))

lemma CoreArithmeticNs1694.mono {CoreArithmeticNs3170 : (BitHypercube T × J → C → F) → Prop} {Ψ : (BitHypercube T × J → C → F) → BitHypercube T × J → Option (BitHypercube T × P)}
    (h : CoreArithmeticNs1694 Kv s CoreArithmeticNs3170 Ψ) (hs : s ≤ s') : CoreArithmeticNs1694 Kv s' CoreArithmeticNs3170 Ψ :=
  tensor_liouville_eq_lem_310 h hs fun _ => rfl

lemma CombinatoricsGraphNs392.tac_step_26 {CoreArithmeticNs3170 : (J → C → F) → Prop} {φ : (J → C → F) → J → Option P} (h : CombinatoricsGraphNs392 Kv s CoreArithmeticNs3170 φ) (d : P → BitHypercube T) :
    CoreArithmeticNs1694 Kv s (fun c => ∀ g, CoreArithmeticNs3170 fun a => c (g, a)) fun c => tac_step_26 d fun g => φ fun a => c (g, a) := by
  refine tensor_liouville_eq_lem_310 (prod_eq_lem_326 (T := T) (tensor_liouville_eq_lem_614 h fun y => ((Sum.elim 0 d y.1 : BitHypercube T), y))) le_rfl fun x => ?_
  rw [← sum_prod_iff_lem_12]; congr 1
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, eq_iff_iff]
  constructor
  · rintro ⟨hG, hm⟩ g
    refine ⟨hG g, fun p r => ?_⟩
    rw [hm (g + d p) p r, core_arithmetic_eq_lem_10730]
  · intro H
    refine ⟨fun g => (H g).1, fun g p r => ?_⟩
    have e := (H (g - d p)).2 p r; rw [sub_add_cancel] at e
    have e2 := core_arithmetic_eq_lem_10730 (d := d) (φ := fun g => φ fun a t => x g (.inl a, .inl t))
      (fun o => x o.1 (.inl o.2, r)) (g - d p) p
    rw [sub_add_cancel] at e2; rw [e, e2]

def core_arithmetic_prop_lem_1306 {O G : Type} [Fintype O] (Ψ : O → Option (G × (J' ⊕ P))) (c : O → C → F) (o : G × J') (t : C) : F :=
  matrix_linear_eq_lem_120 (artin_galois_eq_lem_6632 Ψ) (c · t) o

lemma CoreArithmeticNs1694.val_mem_lem [Fintype C] [Fintype Kv] {CoreArithmeticNs3170 : (BitHypercube T × J → C → F) → Prop} {h_step_hyp_42778 : (BitHypercube T × J' → C → F) → Prop}
    {Ψ : (BitHypercube T × J → C → F) → BitHypercube T × J → Option (BitHypercube T × (J' ⊕ P))}
    {h_step_hyp_19362 : (BitHypercube T × J' → C → F) → BitHypercube T × J' → Option (BitHypercube T × Q)} (h : CoreArithmeticNs1694 Kv s CoreArithmeticNs3170 Ψ) (h' : CoreArithmeticNs1694 Kv s' h_step_hyp_42778 h_step_hyp_19362) :
    CoreArithmeticNs1694 Kv (card J' * (card C + card Kv) + (s + s')) (fun c => CoreArithmeticNs3170 c ∧ h_step_hyp_42778 (core_arithmetic_prop_lem_1306 (Ψ c) c))
      fun c => val_mem_lem (Ψ c) (h_step_hyp_19362 (core_arithmetic_prop_lem_1306 (Ψ c) c)) := by
  let r1 : (J ⊕ (J' ⊕ P)) × (C ⊕ Kv) → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) := fun i =>
    i.1.elim (fun a => .inl (.inl a, i.2)) fun k => k.elim (fun j => .inr (j, i.2)) fun p => .inl (.inr (.inr p), i.2)
  let r2 : (J' ⊕ Q) × (C ⊕ Kv) → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) := fun i =>
    i.1.elim (fun j => .inr (j, i.2)) fun q => .inl (.inr (.inl q), i.2)
  have H := core_arithmetic_eq_lem_25764 (tensor_liouville_eq_lem_668 (f := fun z i => z (r1 i)) h fun i => ⟨r1 i, id, fun _ => rfl⟩)
    (tensor_liouville_eq_lem_668 (f := fun z i => z (r2 i)) h' fun i => ⟨r2 i, id, fun _ => rfl⟩)
  let c : (BitHypercube T → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) → F) → BitHypercube T × J → C → F := fun x o t => x o.1 (.inl o.2, .inl t)
  have H2 := core_arithmetic_eq_lem_25108 (q := fun x => (CoreArithmeticNs3170 (c x) ∧ h_step_hyp_42778 (core_arithmetic_prop_lem_1306 (Ψ (c x)) (c x))) ∧ ∀ g p r,
      x g (.inr p, r) = matrix_linear_eq_lem_120 (Place.val_mem_lem (Ψ (c x)) (h_step_hyp_19362 (core_arithmetic_prop_lem_1306 (Ψ (c x)) (c x)))) (fun o => x o.1 (.inl o.2, r)) (g, p)) H
    (fun x g IsCardProdExistsPred12 => matrix_linear_eq_lem_120 (artin_galois_eq_lem_6632 (Ψ (c x))) (fun o => x o.1 (.inl o.2, IsCardProdExistsPred12.2)) (g, IsCardProdExistsPred12.1)) ?_
  · rw [show card J' * (card C + card Kv) = card (J' × (C ⊕ Kv)) by simp]
    exact H2
  intro x b
  constructor
  · rintro ⟨⟨hG, h1⟩, hG', h2⟩
    have hb : b = fun g IsCardProdExistsPred12 => matrix_linear_eq_lem_120 (artin_galois_eq_lem_6632 (Ψ (c x))) (fun o => x o.1 (.inl o.2, IsCardProdExistsPred12.2)) (g, IsCardProdExistsPred12.1) := by
      funext g IsCardProdExistsPred12
      rw [core_arithmetic_eq_lem_24656]; exact h1 g (.inl IsCardProdExistsPred12.1) IsCardProdExistsPred12.2
    subst hb
    refine ⟨rfl, ⟨hG, hG'⟩, fun g p r => ?_⟩
    cases p with
    | inl q => rw [core_arithmetic_eq_lem_15066]; exact h2 g q r
    | inr p => rw [core_arithmetic_eq_lem_23430]; exact h1 g (.inr p) r
  · rintro ⟨rfl, ⟨hG, hG'⟩, hq⟩
    refine ⟨⟨hG, fun g p r => ?_⟩, hG', fun g q r => ?_⟩
    · cases p with
      | inl j => exact core_arithmetic_eq_lem_24656 (Ψ := Ψ (c x)) _ (g, j)
      | inr p => have e := hq g (.inr p) r; rw [core_arithmetic_eq_lem_23430] at e; exact e
    · have e := hq g (.inl q) r; rw [core_arithmetic_eq_lem_15066] at e; exact e

end
end PlacedTensorLiouville.PlaquetteModels.Place

module

public import Proofs.CoreArithmetic.PlaceMatrixLinearEq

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
  tensor_liouville_eq_lem_310 (tensor_liouville_eq_of_sum_lem_2 h) le_rfl fun x => (TensorLiouvilleNs80.sum_eq_lem_2570 _ (e x)).symm

lemma core_arithmetic_eq_lem_25764 {p q : (BitHypercube T → ι → F) → Prop} (h : TensorLiouvilleNs180 s fun x => propIndicator (p x)) (h' : TensorLiouvilleNs180 s' fun x => propIndicator (q x)) :
    TensorLiouvilleNs180 (s + s') fun x => propIndicator (p x ∧ q x) := tensor_liouville_eq_lem_310 (matrix_eq_lem_692 h h') le_rfl fun _ => prod_eq_lem_524 _ _

lemma core_arithmetic_eq_lem_20752 {I : Type} [Fintype I] {p : I → (BitHypercube T → ι → F) → Prop} (h : ∀ i, TensorLiouvilleNs180 s fun x => propIndicator (p i x)) :
    TensorLiouvilleNs180 (card I * s) fun x => propIndicator (∀ i, p i x) := by
  have key : ∀ S : Finset I, TensorLiouvilleNs180 (#S * s) fun x => propIndicator (∀ i ∈ S, p i x) := fun S => by
    induction S using Finset.induction_on with
    | empty => exact tensor_liouville_eq_lem_310 (matrixMatrixDef_14.loc (tensor_liouville_eq_lem_76 (s := 0))) (by simp) fun x => by simp
    | insert i S hi ih => exact tensor_liouville_eq_lem_310 (core_arithmetic_eq_lem_25764 (h i) ih) (by simp [hi, add_mul, add_comm]) fun x => by simp
  simpa using key univ

variable [Fintype J] [Fintype J']

def CombinatoricsGraphNs392 (Kv : Type) (s : ℕ) (CoreArithmeticNs3170 : (J → C → F) → Prop) (φ : (J → C → F) → J → Option P) : Prop :=
  TensorLiouvilleNs122 s fun x : (J ⊕ P) × (C ⊕ Kv) → F => propIndicator (CoreArithmeticNs3170 (fun a t => x (.inl a, .inl t)) ∧
    ∀ p r, x (.inr p, r) = matrix_linear_eq_lem_120 (φ fun a t => x (.inl a, .inl t)) (fun a => x (.inl a, r)) p)

def CoreArithmeticNs1694 (Kv : Type) (s : ℕ) (CoreArithmeticNs3170 : (BitHypercube T × J → C → F) → Prop)
    (Ψ : (BitHypercube T × J → C → F) → BitHypercube T × J → Option (BitHypercube T × P)) : Prop :=
  TensorLiouvilleNs180 s fun x : BitHypercube T → (J ⊕ P) × (C ⊕ Kv) → F => propIndicator (CoreArithmeticNs3170 (fun o t => x o.1 (.inl o.2, .inl t)) ∧
    ∀ g p r, x g (.inr p, r) = matrix_linear_eq_lem_120 (Ψ fun o t => x o.1 (.inl o.2, .inl t)) (fun o => x o.1 (.inl o.2, r)) (g, p))

lemma CoreArithmeticNs1694.mono {CoreArithmeticNs3170 : (BitHypercube T × J → C → F) → Prop} {Ψ : (BitHypercube T × J → C → F) → BitHypercube T × J → Option (BitHypercube T × P)}
    (h : CoreArithmeticNs1694 Kv s CoreArithmeticNs3170 Ψ) (hs : s ≤ s') : CoreArithmeticNs1694 Kv s' CoreArithmeticNs3170 Ψ := matrixMatrixDef_14.mono h hs

lemma CombinatoricsGraphNs392.tac_step_26 {CoreArithmeticNs3170 : (J → C → F) → Prop} {φ : (J → C → F) → J → Option P} (h : CombinatoricsGraphNs392 Kv s CoreArithmeticNs3170 φ) (d : P → BitHypercube T) :
    CoreArithmeticNs1694 Kv s (fun c => ∀ g, CoreArithmeticNs3170 fun a => c (g, a)) fun c => tac_step_26 d fun g => φ fun a => c (g, a) := by
  refine tensor_liouville_eq_lem_310 (prod_eq_lem_326 (tensor_liouville_eq_lem_614 h fun y => (y.1.elim 0 d, y))) le_rfl fun x => ?_
  simp only [prod_eq_lem_438, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, forall_and]
  refine core_arithmetic_eq_lem_7614 (and_congr_right' ⟨fun H g p r => by rw [H, core_arithmetic_eq_lem_10730], fun H g p r => ?_⟩)
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + d p := ⟨g - d p, by simp⟩
  rw [H, core_arithmetic_eq_lem_10730]

def core_arithmetic_prop_lem_1306 {O G : Type} [Fintype O] (Ψ : O → Option (G × (J' ⊕ P))) (c : O → C → F) (o : G × J') (t : C) : F :=
  matrix_linear_eq_lem_120 (artin_galois_eq_lem_6632 Ψ) (c · t) o

lemma CoreArithmeticNs1694.val_mem_lem [Fintype C] [Fintype Kv] {CoreArithmeticNs3170 : (BitHypercube T × J → C → F) → Prop} {h_step_hyp_42778 : (BitHypercube T × J' → C → F) → Prop}
    {Ψ : (BitHypercube T × J → C → F) → BitHypercube T × J → Option (BitHypercube T × (J' ⊕ P))}
    {h_step_hyp_19362 : (BitHypercube T × J' → C → F) → BitHypercube T × J' → Option (BitHypercube T × Q)} (h : CoreArithmeticNs1694 Kv s CoreArithmeticNs3170 Ψ) (h' : CoreArithmeticNs1694 Kv s' h_step_hyp_42778 h_step_hyp_19362) :
    CoreArithmeticNs1694 Kv (card J' * (card C + card Kv) + (s + s')) (fun c => CoreArithmeticNs3170 c ∧ h_step_hyp_42778 (core_arithmetic_prop_lem_1306 (Ψ c) c))
      fun c => val_mem_lem (Ψ c) (h_step_hyp_19362 (core_arithmetic_prop_lem_1306 (Ψ c) c)) := by
  have h1 := tensor_liouville_eq_lem_668 (f := fun (y : (J ⊕ Q ⊕ P) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) → F) (i : (J ⊕ J' ⊕ P) × (C ⊕ Kv)) =>
    y (i.1.elim (fun a => .inl (.inl a, i.2)) (Sum.elim (fun a => .inr (a, i.2)) fun p => .inl (.inr (.inr p), i.2))))
    h fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have h2 := tensor_liouville_eq_lem_668 (f := fun (y : (J ⊕ Q ⊕ P) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) → F) (i : (J' ⊕ Q) × (C ⊕ Kv)) =>
    y (i.1.elim (fun a => .inr (a, i.2)) fun p => .inl (.inr (.inl p), i.2))) h' fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _
  refine tensor_liouville_eq_lem_310 (core_arithmetic_eq_lem_25108 (core_arithmetic_eq_lem_25764 h1 h2) (fun x g i => matrix_linear_eq_lem_120 (artin_galois_eq_lem_6632 (Ψ fun o t => x o.1 (.inl o.2, .inl t)))
    (fun o => x o.1 (.inl o.2, i.2)) (g, i.1)) fun x b => ?_) (by simp) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall (α := J'), Sum.forall (α := Q), core_arithmetic_eq_lem_15066, core_arithmetic_eq_lem_23430]
  constructor
  · rintro ⟨⟨g1, e1⟩, g2, e2⟩
    obtain rfl : b = fun g i => matrix_linear_eq_lem_120 (artin_galois_eq_lem_6632 (Ψ fun o t => x o.1 (.inl o.2, .inl t)))
        (fun o => x o.1 (.inl o.2, i.2)) (g, i.1) :=
      funext₂ fun g i => ((e1 g).1 i.1 i.2).trans (core_arithmetic_eq_lem_24656 _ (g, i.1)).symm
    exact ⟨rfl, ⟨g1, g2⟩, fun g => ⟨e2 g, (e1 g).2⟩⟩
  · rintro ⟨rfl, ⟨g1, g2⟩, e⟩
    exact ⟨⟨g1, fun g => ⟨fun _ _ => core_arithmetic_eq_lem_24656 .., (e g).2⟩⟩, g2, fun g => (e g).1⟩

end
end PlacedTensorLiouville.PlaquetteModels.Place

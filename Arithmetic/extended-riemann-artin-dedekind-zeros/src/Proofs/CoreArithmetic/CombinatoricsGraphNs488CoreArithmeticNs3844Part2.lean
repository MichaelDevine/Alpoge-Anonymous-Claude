module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs488CoreArithmeticNs1548Part2
public import Proofs.CoreArithmetic.PlaquetteModelsSum8
public import Mathlib.Data.Fintype.Sort

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CombinatoricsGraphNs488
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

variable {I I' WittSubspaceNs754 Kv : Type} {n : ℕ}

def CoreArithmeticNs3844 (X : I → WittSubspaceNs754 ⊕ Option Kv → F) : Prop :=
  ∀ p q, X p (.inr none) = 1 → X q (.inr none) = 1 → (∀ t, X p (.inl t) = X q (.inl t)) →
    ∀ k, X p (.inr k) = X q (.inr k)

def MatrixLinearNs42 [LT I] (T : WittSubspaceNs754 → Prop) (X : I → WittSubspaceNs754 ⊕ Option Kv → F) : Prop :=
  ∀ p q u, p < q → q < u → X p (.inr none) = 1 → X q (.inr none) = 1 → X u (.inr none) = 1 →
  (∀ t, T t → X p (.inl t) = X u (.inl t)) → ∀ t, T t → X p (.inl t) = X q (.inl t)

def matrix_linear_prop_of_mvpoly_poly_lem_14 (X : Fin (n + 1) → WittSubspaceNs754 ⊕ Option Kv → F) : Fin (n + 1) → Fin (n + 1) :=
  Fin.induction 0 fun p l => if X p.succ (.inr none) = 1 then p.succ else l

section
variable (X : Fin (n + 1) → WittSubspaceNs754 ⊕ Option Kv → F)

lemma core_arithmetic_eq_zero_lem_378 : matrix_linear_prop_of_mvpoly_poly_lem_14 X 0 = 0 := rfl
lemma core_arithmetic_eq_lem_17100 (p : Fin n) :
    matrix_linear_prop_of_mvpoly_poly_lem_14 X p.succ = if X p.succ (.inr none) = 1 then p.succ else matrix_linear_prop_of_mvpoly_poly_lem_14 X p.castSucc := rfl

lemma core_arithmetic_le_lem_5214 (q : Fin (n + 1)) :
    matrix_linear_prop_of_mvpoly_poly_lem_14 X q ≤ q ∧ ∀ p ≤ q, X p (.inr none) = 1 → p ≤ matrix_linear_prop_of_mvpoly_poly_lem_14 X q ∧ X (matrix_linear_prop_of_mvpoly_poly_lem_14 X q) (.inr none) = 1 := by
  induction q using Fin.induction with
  | zero => simp [core_arithmetic_eq_zero_lem_378, Fin.le_zero_iff]
  | succ q ih =>
    rw [core_arithmetic_eq_lem_17100]
    split_ifs with hq
    · exact ⟨le_rfl, fun p hp _ => ⟨hp, hq⟩⟩
    · exact ⟨ih.1.trans Fin.castSucc_lt_succ.le, fun p hp h =>
        ih.2 p (Fin.le_castSucc_iff.2 (hp.lt_of_ne fun e => hq (e ▸ h))) h⟩

def MatrixLinearExpansionNs : Prop := ∀ p : Fin n, CoreArithmeticNs3844 fun c : Bool => X (cond c p.succ (matrix_linear_prop_of_mvpoly_poly_lem_14 X p.castSucc))

lemma abs_iff_lem_180 (c : MatrixLinearNs42 (fun _ => True) X) : MatrixLinearExpansionNs X ↔ CoreArithmeticNs3844 X := by
  refine ⟨fun h => ?_, fun h p a b => h _ _⟩
  suffices key : ∀ q p, p ≤ q → X p (.inr none) = 1 → X q (.inr none) = 1 →
      (∀ t, X p (.inl t) = X q (.inl t)) → ∀ k, X p (.inr k) = X q (.inr k) from
    fun p q hp hq ht k => (le_total p q).elim (key q p · hp hq ht k)
      fun e => (key p q e hq hp (fun t => (ht t).symm) k).symm
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    intro p hpq hp hq ht k
    obtain rfl | hlt := hpq.eq_or_lt
    · rfl
    obtain rfl | ⟨q, rfl⟩ := Fin.eq_zero_or_eq_succ q
    · simp at hlt
    obtain ⟨matrix_linear_eq_lem_8968, hl⟩ := (core_arithmetic_le_lem_5214 X q.castSucc).2 p (Fin.le_castSucc_iff.2 hlt) hp
    have hlq := (core_arithmetic_le_lem_5214 X q.castSucc).1.trans_lt Fin.castSucc_lt_succ
    have hk t : X p (.inl t) = X (matrix_linear_prop_of_mvpoly_poly_lem_14 X q.castSucc) (.inl t) :=
      matrix_linear_eq_lem_8968.eq_or_lt.elim (· ▸ rfl) fun e => c p _ _ e hlq hp hl hq (fun t _ => ht t) t trivial
    exact (ih _ hlq p matrix_linear_eq_lem_8968 hp hl hk k).trans
      (h q false true hl hq (fun t => (hk t).symm.trans (ht t)) k)

lemma core_arithmetic_iff_lem_998 (U : Fin (n + 1) → WittSubspaceNs754 ⊕ Option Kv → F) :
    (∀ p, U p = X (matrix_linear_prop_of_mvpoly_poly_lem_14 X p)) ↔ U 0 = X 0 ∧ ∀ (p : Fin n) i,
    (X p.succ (.inr none) = 1 → U p.succ i = X p.succ i) ∧
      (X p.succ (.inr none) ≠ 1 → U p.succ i = U p.castSucc i) := by
  refine ⟨fun h => by simp +contextual [h, core_arithmetic_eq_lem_17100, core_arithmetic_eq_zero_lem_378], fun ⟨h0, hs⟩ p => ?_⟩
  induction p using Fin.induction with
  | zero => exact h0
  | succ p ih =>
    funext i
    rw [core_arithmetic_eq_lem_17100]
    split_ifs with hp <;> simp [hs, hp, ih]
end

variable [Fintype WittSubspaceNs754] [Fintype Kv]

lemma core_arithmetic_eq_lem_1690 {ι : Type} (u : Bool → WittSubspaceNs754 ⊕ Option Kv → ι) :
    IsTensorLiouvilleEqPred58 (10 ^ 6 * (card WittSubspaceNs754 + card Kv + 2)) fun x => propIndicator (CoreArithmeticNs3844 fun c i => x (u c i)) := by
  refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_526 _ _ _ _ (LinearRecurrenceNs152.polynomialRingsDef_42 (u true (.inr none))) <|
    tensor_liouville_eq_lem_526 _ _ _ _ (LinearRecurrenceNs152.polynomialRingsDef_42 (u false (.inr none))) <|
    tensor_liouville_eq_lem_614 (combinatorics_graph_prop_lem_1394 (σ := 1) (by simp)) fun p => u p.1 p.2) fun x => ?_) (by simp; omega)
  split_ifs <;> simp_all [CoreArithmeticNs3844, Deduction]

lemma core_arithmetic_eq_lem_14728 : IsTensorLiouvilleEqPred58 (10 ^ 7 * ((n + 1) * (card WittSubspaceNs754 + card Kv + 1)))
    fun x : Fin (n + 1) × (WittSubspaceNs754 ⊕ Option Kv) → F => propIndicator (MatrixLinearExpansionNs x.curry) := by
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (B := Fin (n + 1) × (WittSubspaceNs754 ⊕ Option Kv))
    (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780 (core_arithmetic_eq_lem_4814 (f := fun y i => y (.inr (0, i))) (g := fun y i => y (.inl (0, i)))
      (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (card_eq_lem_458 fun p : Fin n => card_eq_lem_458 fun i =>
        tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (p.succ, .inr none))) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (p.succ, i)))
          (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (p.succ, i))) fun a b c => a = 1 → b = c)
        (tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (p.succ, .inr none))) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (p.succ, i)))
          (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (p.castSucc, i))) fun a b c => a ≠ 1 → b = c)))
      (card_eq_lem_458 fun p : Fin n => core_arithmetic_eq_lem_1690 fun c i => cond c (.inl (p.succ, i)) (.inr (p.castSucc, i))))
    (fun x pi => x (matrix_linear_prop_of_mvpoly_poly_lem_14 x.curry pi.1, pi.2)) fun x b => ?_) ?_
  · have e := core_arithmetic_iff_lem_998 x.curry b.curry
    constructor
    · rintro ⟨h1, h2⟩
      obtain rfl : b = _ := funext fun pi => congrFun (e.2 h1 pi.1) pi.2
      exact ⟨rfl, fun p => by simpa [CoreArithmeticNs3844] using h2 p⟩
    · rintro ⟨rfl, h⟩
      exact ⟨e.1 fun p => rfl, fun p => by simpa [CoreArithmeticNs3844] using h p⟩
  · simp
    nlinarith

lemma core_arithmetic_eq_lem_12326 [Fintype I] [LinearOrder I] [Nonempty I] : ∃ Φ : (I × (WittSubspaceNs754 ⊕ Option Kv) → F) → ConvexMeasureNs1494,
    IsTensorLiouvilleEqPred58 (10 ^ 7 * (card I * (card WittSubspaceNs754 + card Kv + 1))) Φ ∧ (∀ x, TensorLiouvilleNs178 (Φ x)) ∧
    ∀ x, MatrixLinearNs42 (fun _ => True) x.curry → Φ x = propIndicator (CoreArithmeticNs3844 x.curry) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := I))
  let o := monoEquivOfFin I hn
  rw [hn]
  refine ⟨_, tensor_liouville_eq_lem_614 core_arithmetic_eq_lem_14728 (Prod.map o id), fun _ => TensorLiouvilleNs178.propIndicator _,
    fun x hx => core_arithmetic_eq_lem_7614 ?_⟩
  exact (abs_iff_lem_180 (fun p k => x (o p, k)) fun p q u h h' =>
    hx _ _ _ (o.lt_iff_lt.2 h) (o.lt_iff_lt.2 h')).trans
    ⟨fun H p q => by simpa using H (o.symm p) (o.symm q), fun H p q => H (o p) (o q)⟩

end
end PlacedTensorLiouville.PlaquetteModels.CombinatoricsGraphNs488

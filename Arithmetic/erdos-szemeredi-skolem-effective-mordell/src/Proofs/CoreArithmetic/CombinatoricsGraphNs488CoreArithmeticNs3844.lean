module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs488CoreArithmeticNs1548
public import Proofs.CombinatoricsGraph.PlaquetteModelsSum8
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

def CoreArithmeticNs3844 (X : I → WittSubspaceNs754 ⊕ Option Kv → F) : Prop := ∀ p q, X p (.inr none) = 1 → X q (.inr none) = 1 →
  (∀ t, X p (.inl t) = X q (.inl t)) → ∀ k, X p (.inr k) = X q (.inr k)

def MatrixLinearNs42 [LT I] (T : WittSubspaceNs754 → Prop) (X : I → WittSubspaceNs754 ⊕ Option Kv → F) : Prop := ∀ p q u, p < q → q < u →
  X p (.inr none) = 1 → X q (.inr none) = 1 → X u (.inr none) = 1 →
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
  | zero => simp [core_arithmetic_eq_zero_lem_378]
  | succ q ih =>
    rw [core_arithmetic_eq_lem_17100]
    split_ifs with r
    · exact ⟨le_rfl, fun p l _ => ⟨l, r⟩⟩
    · exact ⟨ih.1.trans q.castSucc_lt_succ.le, fun p l a =>
        ih.2 p (Fin.le_castSucc_iff.2 (l.lt_of_ne fun j => r (j ▸ a))) a⟩

def MatrixLinearExpansionNs : Prop := ∀ p : Fin n, CoreArithmeticNs3844 fun c : Bool => X (cond c p.succ (matrix_linear_prop_of_mvpoly_poly_lem_14 X p.castSucc))

lemma abs_iff_lem_180 (c : MatrixLinearNs42 (fun _ => True) X) : MatrixLinearExpansionNs X ↔ CoreArithmeticNs3844 X := by
  refine ⟨fun H p q => ?_, fun H p _ _ => H _ _⟩
  wlog l : p ≤ q generalizing p q
  · exact fun a b t i => (this q p (le_of_not_ge l) b a (fun j => (t j).symm) i).symm
  induction q using WellFoundedLT.induction with | ind q ih => ?_
  obtain rfl | l := l.eq_or_lt
  · simp
  cases q using Fin.cases with | zero => simp at l | succ q => ?_
  intro a b t i
  obtain ⟨f1, f2⟩ := (core_arithmetic_le_lem_5214 X _).2 p (Fin.le_castSucc_iff.2 l) a
  have linear_recurrence_eq_lem_228 := (core_arithmetic_le_lem_5214 X _).1.trans_lt q.castSucc_lt_succ
  have g : ∀ j, X p (.inl j) = X (matrix_linear_prop_of_mvpoly_poly_lem_14 X q.castSucc) (.inl j) := fun j =>
    f1.eq_or_lt.elim (fun e => e ▸ rfl) fun e => c _ _ _ e linear_recurrence_eq_lem_228 a f2 b (fun j _ => t j) j trivial
  exact (ih _ linear_recurrence_eq_lem_228 f1 a f2 g i).trans (H q false true f2 b (fun j => (g j).symm.trans (t j)) i)

lemma core_arithmetic_iff_lem_998 (U : Fin (n + 1) → WittSubspaceNs754 ⊕ Option Kv → F) : (∀ p, U p = X (matrix_linear_prop_of_mvpoly_poly_lem_14 X p)) ↔ U 0 = X 0 ∧ ∀ (p : Fin n) i,
    (X p.succ (.inr none) = 1 → U p.succ i = X p.succ i) ∧
      (X p.succ (.inr none) ≠ 1 → U p.succ i = U p.castSucc i) := by
  refine ⟨fun H => by simp +contextual [H, core_arithmetic_eq_zero_lem_378, core_arithmetic_eq_lem_17100], fun ⟨a, b⟩ p => ?_⟩
  induction p using Fin.induction with
  | zero => exact a
  | succ p ih =>
    rw [core_arithmetic_eq_lem_17100]
    split_ifs with r
    exacts [funext fun i => (b p i).1 r, (funext fun i => (b p i).2 r).trans ih]
end

variable [Fintype WittSubspaceNs754] [Fintype Kv]

lemma core_arithmetic_eq_lem_1690 {ι : Type} (u : Bool → WittSubspaceNs754 ⊕ Option Kv → ι) :
    IsTensorLiouvilleEqPred58 (10 ^ 6 * (card WittSubspaceNs754 + card Kv + 2)) fun x => propIndicator (CoreArithmeticNs3844 fun c i => x (u c i)) :=
  tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_526 _ _ _ _ (.polynomialRingsDef_42 (u true (.inr none))) (tensor_liouville_eq_lem_526 _ _ _ _ (.polynomialRingsDef_42 (u false (.inr none)))
    (tensor_liouville_eq_lem_614 (combinatorics_graph_prop_lem_1394 (σ := 1) (by simp)) fun y : Bool × _ => u y.1 y.2))) (by simp; omega))
    fun x => by split_ifs <;> simp [CoreArithmeticNs3844, Deduction, *]

lemma core_arithmetic_eq_lem_14728 : IsTensorLiouvilleEqPred58 (10 ^ 7 * ((n + 1) * (card WittSubspaceNs754 + card Kv + 1)))
    fun x : Fin (n + 1) × (WittSubspaceNs754 ⊕ Option Kv) → F => propIndicator (MatrixLinearExpansionNs x.curry) := by
  let V := Fin (n + 1) × (WittSubspaceNs754 ⊕ Option Kv)
  have x : ∀ p i, LinearRecurrenceNs152 fun z : V ⊕ V → F => z (.inl (p, i)) := fun _ _ => .polynomialRingsDef_42 _
  have u : ∀ p i, LinearRecurrenceNs152 fun z : V ⊕ V → F => z (.inr (p, i)) := fun _ _ => .polynomialRingsDef_42 _
  have start := core_arithmetic_eq_lem_4814 (u 0) (x 0)
  have step := card_eq_lem_458 fun p : Fin n => card_eq_lem_458 fun i => tensor_liouville_eq_lem_780
    (tensor_liouville_eq_lem_718 (x p.succ (.inr none)) (u p.succ i) (x p.succ i) fun r u v => r = 1 → u = v)
    (tensor_liouville_eq_lem_718 (x p.succ (.inr none)) (u p.succ i) (u p.castSucc i) fun r u v => r ≠ 1 → u = v)
  have test := card_eq_lem_458 fun p : Fin n =>
    core_arithmetic_eq_lem_1690 (ι := V ⊕ V) fun c i => cond c (.inl (p.succ, i)) (.inr (p.castSucc, i))
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780 start step) test) (fun x y => x (matrix_linear_prop_of_mvpoly_poly_lem_14 x.curry y.1, y.2)) fun x u => ?_)
    (by simp [V]; nlinarith)
  have e : (u = fun y => x (matrix_linear_prop_of_mvpoly_poly_lem_14 x.curry y.1, y.2)) ↔ ∀ p, u.curry p = x.curry (matrix_linear_prop_of_mvpoly_poly_lem_14 x.curry p) := by
    simp [funext_iff, V]
  refine (and_congr_left' (e.trans (core_arithmetic_iff_lem_998 ..)).symm).trans (and_congr_right fun a => ?_)
  refine forall_congr' fun p => iff_of_eq (congrArg _ ?_)
  subst a
  ext (_ | _) <;> rfl

lemma core_arithmetic_eq_lem_12326 [Fintype I] [LinearOrder I] [Nonempty I] : ∃ Φ : (I × (WittSubspaceNs754 ⊕ Option Kv) → F) → ConvexMeasureNs1494,
    IsTensorLiouvilleEqPred58 (10 ^ 7 * (card I * (card WittSubspaceNs754 + card Kv + 1))) Φ ∧ (∀ x, TensorLiouvilleNs178 (Φ x)) ∧
    ∀ x, MatrixLinearNs42 (fun _ => True) x.curry → Φ x = propIndicator (CoreArithmeticNs3844 x.curry) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  refine ⟨_, tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_614 (core_arithmetic_eq_lem_14728 (n := n)) (Prod.map o id)) (by rw [e]), fun _ => TensorLiouvilleNs178.propIndicator _,
    fun x c => core_arithmetic_eq_lem_7614 ?_⟩
  refine (abs_iff_lem_180 _ fun p q u l1 sqrtNormIntegralDef => c _ _ _ (o.strictMono l1) (o.strictMono sqrtNormIntegralDef)).trans ?_
  exact (o.surjective.forall₂ (p := fun p q => x.curry p (.inr none) = 1 → x.curry q (.inr none) = 1 →
    (∀ t, x.curry p (.inl t) = x.curry q (.inl t)) → ∀ k, x.curry p (.inr k) = x.curry q (.inr k))).symm

end
end PlacedTensorLiouville.PlaquetteModels.CombinatoricsGraphNs488

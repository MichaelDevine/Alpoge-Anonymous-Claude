module

public import Proofs.CoreArithmetic.CoreArithmeticNs3254PolynomialRingsNs1248Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3254CombinatoricsGraphNePart2
import Proofs.CombinatoricsGraph.HeightTransferConvexMeasureReductionPart2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
open Finset CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i : ℕ} {p : TensorLiouvilleNs32} {J WittSubspaceNs754 : Type} [Fintype J] [Fintype WittSubspaceNs754] (A : CoreArithmeticNs2606 x w)

def IsSumProdEqPred6 (D i : ℕ) (p : TensorLiouvilleNs32) : Prop := ∀ (y : Bool → CoreArithmeticNs1946 x w → F) t,
  CoreArithmeticNs1322 D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st =>
    ∑ a, propIndicator (IsCoreArithmeticEqPred2872 a st) * ∑ m, ∑ θ, ∑ σ,
      ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))
abbrev complex_analytic_mem_lem (b : Bool) : MatrixLinearNs192 x w ⊕ PolynomialRingsNs1658 x w := .inl (.inl (.inl (.inl b)))
def PolynomialRingsNs1186 (c : J → Bool ⊕ WittSubspaceNs754 → F) (y : J → CoreArithmeticNs1946 x w → F) (t : J → Bool × CoreArithmeticNs1946 x w → F)
    (v : J → MatrixLinearNs192 x w ⊕ PolynomialRingsNs1658 x w → F) : ConvexMeasureNs1494 :=
  propIndicator (convexMeasureDef_100 c) * (propIndicator (∀ j, v j = v (coreArithmeticDef_2282 c j)) *
    ∏ j, val_exists_lem A (c j) (fun k => v j (.inl k)) (fun k => v j (.inr k)) (y j) (t j))

variable {A}
lemma sum_eq_lem_118 {R : Type} {a : Bool ⊕ R → F} (h : core_arithmetic_eq_lem_15176 a ≤ 1) (k : Bool → ℕ) :
    ∑ st : tensorLiouvilleDef_140, propIndicator ((fun c => if st = some c then 1 else 0) = k) * propIndicator (IsCoreArithmeticEqPred2872 a st) =
      (propIndicator ((fun c => if a (.inl c) = 1 then 1 else 0) = k) : ConvexMeasureNs1494) := by
  obtain ⟨s, hs⟩ := HeightTransfer.combinatorics_graph_iff_lem_94 (a := Sum.elim (fun c => a (.inl c)) Empty.elim) h
  have hs' : ∀ st, IsCoreArithmeticEqPred2872 a st ↔ st = s := hs
  simp only [hs', mul_comm _ (propIndicator (_ = s)), sum_exists_lem_338, (hs' s).2 rfl _, core_arithmetic_iff_lem_890]

lemma core_arithmetic_eq_lem_3860 (h0 : CombinatoricsGraphNs858 A) (h1 : CombinatoricsGraphNs422 A) (h2 : IsSumProdEqPred6 A D i p) (y y' : CoreArithmeticNs1946 x w → F)
    (t t' : Bool × CoreArithmeticNs1946 x w → F) :
    ConvexMeasureNs88 D i p 1 0 (fun _ : Unit => propIndicator (y = y') * IsCoreArithmeticEqPred2136 t * IsCoreArithmeticEqPred2136 t')
      (fun _ (v : MatrixLinearNs192 x w ⊕ PolynomialRingsNs1658 x w → F) =>
        A false (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y fun k => v (.inr k)) t)) *
        (A true (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y' fun k => v (.inr k)) t')) *
          IsCoreArithmeticEqPred2136 t'))
      fun _ v c => if v (complex_analytic_mem_lem c) = 1 then 1 else 0 := by
  refine (core_arithmetic_eq_lem_124 (m' := 0) (ConvexMeasureNs88.mvpoly_poly_eq_lem fun _ => h2 (fun b => cond b y' y) t) (fun _ => IsCoreArithmeticEqPred2136 t')
    (fun _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem) fun _ => (convex_measure_le_lem_1518 _).trans (by simp)).congr
    (fun _ => by simp only [← tensor_liouville_eq_zero_lem_10, cond_false, cond_true, IsCoreArithmeticEqPred2136]; ring) fun _ k => ?_
  conv_lhs => rw [sum_eq_lem_2646, sum_eq_lem_2646, sum_eq_lem_2646]
  simp only [complex_analytic_mem_lem, Sum.elim_inl, Sum.elim_inr, mul_sum, Fintype.prod_bool, cond_true, cond_false,
    sum_comm (s := (univ : Finset tensorLiouvilleDef_140))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun m _ => sum_congr rfl fun θ _ =>
    sum_congr rfl fun σ _ => ?_
  rw [h0 _ _ t' t]
  by_cases ha : core_arithmetic_eq_lem_15176 a ≤ 1
  · erw [← sum_eq_lem_118 ha k, sum_mul]
    exact sum_congr rfl fun st _ => by ring
  · rw [not_not.1 (mt (fun h => (h1 false a m θ y σ t h).2.2.2.1) ha)]
    simp

lemma core_arithmetic_eq_zero_lem_874 (t : Bool × CoreArithmeticNs1946 x w → F) : ConvexMeasureNs88 D i p 1 0 (fun _ : Unit => IsCoreArithmeticEqPred2136 t)
    (fun _ (v : MatrixLinearNs192 x w ⊕ PolynomialRingsNs1658 x w → F) =>
      propIndicator ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) * IsCoreArithmeticEqPred2136 t)
    fun _ v c => if v (complex_analytic_mem_lem c) = 1 then 1 else 0 := by
  have z (v : MatrixLinearNs192 x w ⊕ PolynomialRingsNs1658 x w → F) :
      ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) ↔ v = 0 := by
    simp only [funext_iff, Pi.zero_apply, Sum.forall (α := MatrixLinearNs192 x w) (β := PolynomialRingsNs1658 x w)]
  refine ((ConvexMeasureNs88.const (f := fun _ : Unit => IsCoreArithmeticEqPred2136 t) (m := 0) (fun _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem)
    fun _ => (convex_measure_le_lem_1518 _).trans (by simp)).mono zero_le_one le_rfl).congr (fun _ => rfl)
    fun _ k => ?_
  simp only [core_arithmetic_eq_lem_7614 (z _), mul_left_comm _ (propIndicator (_ = (0 : MatrixLinearNs192 x w ⊕ PolynomialRingsNs1658 x w → F))), sum_exists_lem_338]
  simp [complex_analytic_mem_lem]

lemma prod_eq_lem_114 (h0 : CombinatoricsGraphNs858 A) (h1 : CombinatoricsGraphNs422 A) (h2 : IsSumProdEqPred6 A D i p) (c : J → Bool ⊕ WittSubspaceNs754 → F)
    (y : J → CoreArithmeticNs1946 x w → F) (t : J → Bool × CoreArithmeticNs1946 x w → F) :
    ConvexMeasureNs88 D i p (card J) 0
      (fun _ : Unit => propIndicator (convexMeasureDef_100 c ∧ ∀ i j, IsCoreArithmeticEqPred4 c i j → ∀ k, y i k = y j k) * ∏ j, IsCoreArithmeticEqPred2136 (t j))
      (fun _ => PolynomialRingsNs1186 A c y t) fun _ v b => wt fun j => v j (complex_analytic_mem_lem b) * c j (.inl false) := by
  by_cases hV : convexMeasureDef_100 c
  swap
  · exact core_arithmetic_eq_lem_254 (fun _ => by simp [hV]) fun _ _ => by simp [PolynomialRingsNs1186, hV]
  have hπ := core_arithmetic_iff_lem_406 c hV
  have pair (j : {j // CoreArithmeticNs42 c j}) : ConvexMeasureNs88 D i p 1 0
      (fun _ : Unit => if coreArithmeticDef_2282 c j = j then IsCoreArithmeticEqPred2136 (t j) else
        propIndicator (y j = y (coreArithmeticDef_2282 c j)) * IsCoreArithmeticEqPred2136 (t j) * IsCoreArithmeticEqPred2136 (t (coreArithmeticDef_2282 c j)))
      (fun _ (v : MatrixLinearNs192 x w ⊕ PolynomialRingsNs1658 x w → F) =>
        val_exists_lem A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j) *
          if coreArithmeticDef_2282 c j = j then 1 else val_exists_lem A (c (coreArithmeticDef_2282 c j)) (fun k => v (.inl k))
            (fun k => v (.inr k)) (y (coreArithmeticDef_2282 c j)) (t (coreArithmeticDef_2282 c j)))
      fun _ v b => if v (complex_analytic_mem_lem b) = 1 then 1 else 0 := by
    by_cases n : coreArithmeticDef_2282 c j = j
    · exact (core_arithmetic_eq_zero_lem_874 (t j)).congr (fun _ => if_pos n) fun _ k => sum_congr rfl fun v _ => by
        simp [val_exists_lem, n, core_arithmetic_ne_lem_114 hπ n]
    · obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ := core_arithmetic_ne_lem_134 hπ n j.2
      exact (core_arithmetic_eq_lem_3860 h0 h1 h2 (y j) (y (coreArithmeticDef_2282 c j)) (t j) (t (coreArithmeticDef_2282 c j))).congr (fun _ => if_neg n)
        fun _ k => sum_congr rfl fun v _ => by simp [val_exists_lem, n, a1, a2, a3, polynomial_rings_le_lem_1128]
  refine core_arithmetic_prop_lem_2638 (n := fun _ v b => ∑ j : {j // CoreArithmeticNs42 c j}, if v j (complex_analytic_mem_lem b) = 1 then 1 else 0)
    (((ConvexMeasureNs88.sum_prod_mem_of_mvpoly_poly_lem pair).mono (by simpa using Fintype.card_subtype_le _) (by simp)).congr
      (fun _ => ?_) fun _ k => ?_) ?_
  · rw [core_arithmetic_eq_lem_7614 (and_iff_right hV), core_arithmetic_eq_lem_7614 (core_arithmetic_iff_lem_698 hπ y), ← prod_eq_lem_438, ← prod_mul_distrib,
      prod_pair (core_arithmetic_iff_lem_964 hπ)]
    refine prod_congr rfl fun j _ => ?_
    by_cases n : coreArithmeticDef_2282 c j = j
    · simp [n, core_arithmetic_ne_lem_114 hπ n]
    · obtain ⟨a1, -, a3, -⟩ := core_arithmetic_ne_lem_134 hπ n j.2
      have e k : y (coreArithmeticDef_2282 c j) k = y j k ↔ y j k = y (coreArithmeticDef_2282 c j) k := eq_comm
      simp only [if_neg n, (hπ j.1).1, a1, a3, eq_self_iff_true, true_implies, e, funext_iff]
      rw [mul_mul_mul_comm, tensor_liouville_eq_zero_lem_10, and_self, mul_assoc]
  · simp only [PolynomialRingsNs1186, core_arithmetic_eq_zero_lem_194 hV, one_mul]
    exact core_arithmetic_eq_of_sum_prod_lem (core_arithmetic_iff_lem_964 hπ) (fun (u : _ → _ → F) =>
        propIndicator ((fun b => ∑ j, if u j (complex_analytic_mem_lem b) = 1 then 1 else 0) = k))
      fun j v => val_exists_lem A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j)
  · intro _ v hF
    ext b
    unfold PolynomialRingsNs1186 at hF
    rw [sum_eq_lem_726, ← sum_subtype (univ.filter (CoreArithmeticNs42 c)) (by simp)
      fun j => if v j (complex_analytic_mem_lem b) = 1 then 1 else 0, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    have mk := (coreArithmeticDef_100 h1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul (right_ne_zero_of_mul hF)) j
      (mem_univ _))).1
    rcases core_arithmetic_eq_zero_lem_560 (v j (complex_analytic_mem_lem b)) with e | e
    · simp [e]
    · have act : c j (.inl true) = 1 := not_not.1 fun o =>
        one_ne_zero (e.symm.trans (congrFun (mk.1 o) (.inl (.inl b))))
      rcases core_arithmetic_eq_zero_lem_560 (c j (.inl false)) with r | r <;> simp [e, r, CoreArithmeticNs42, act]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254

module

public import Proofs.CoreArithmetic.CoreArithmeticNs3254PolynomialRingsNs1248
public import Proofs.CoreArithmetic.CoreArithmeticNs3254CombinatoricsGraphNe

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
  CoreArithmeticNs1322 D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st => ∑ a, propIndicator (IsCoreArithmeticEqPred2872 a st) * ∑ m, ∑ θ, ∑ σ,
    ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))
abbrev complex_analytic_mem_lem (b : Bool) : MatrixLinearNs192 x w ⊕ PolynomialRingsNs1658 x w := .inl (.inl (.inl (.inl b)))
def PolynomialRingsNs1186 (c : J → Bool ⊕ WittSubspaceNs754 → F) (y : J → CoreArithmeticNs1946 x w → F) (t : J → Bool × CoreArithmeticNs1946 x w → F) (v : J → MatrixLinearNs192 x w ⊕ PolynomialRingsNs1658 x w → F) : ConvexMeasureNs1494 :=
  propIndicator (convexMeasureDef_100 c) * (propIndicator (∀ j, v j = v (coreArithmeticDef_2282 c j)) *
    ∏ j, val_exists_lem A (c j) (fun k => v j (.inl k)) (fun k => v j (.inr k)) (y j) (t j))

variable {A}
lemma sum_eq_lem_118 {R : Type} {a : Bool ⊕ R → F} (h : core_arithmetic_eq_lem_15176 a ≤ 1) (k : Bool → ℕ) :
    ∑ st : tensorLiouvilleDef_140, propIndicator ((fun c => if st = some c then 1 else 0) = k) * propIndicator (IsCoreArithmeticEqPred2872 a st) =
      (propIndicator ((fun c => if a (.inl c) = 1 then 1 else 0) = k) : ConvexMeasureNs1494) := by
  obtain ⟨s, hs⟩ : ∃ s : tensorLiouvilleDef_140, ∀ c, a (.inl c) = 1 ↔ s = some c := by
    simp only [core_arithmetic_eq_lem_15176, sum_eq_lem_726, Fintype.sum_bool] at h
    by_cases h0 : a (.inl false) = 1 <;> by_cases h1 : a (.inl true) = 1
    · simp [h0, h1] at h
    exacts [⟨some false, by simp [h0, h1]⟩, ⟨some true, by simp [h0, h1]⟩, ⟨none, by simp [h0, h1]⟩]
  have e : ∀ st, IsCoreArithmeticEqPred2872 a st ↔ st = s := fun st => by
    refine ⟨fun o => ?_, fun o c => by rw [o, ← core_arithmetic_eq_lem_7614 (hs c), sum_prod_iff_lem]⟩
    have o' : ∀ c, s = some c ↔ st = some c := fun c => by rw [← hs, o c, core_arithmetic_iff_lem_890]
    rcases st with _ | b
    · rcases s with _ | b
      exacts [rfl, (o' b).1 rfl]
    · exact ((o' b).2 rfl).symm
  simp only [e, hs, mul_comm _ (propIndicator (_ = s)), sum_exists_lem_338]

lemma core_arithmetic_eq_lem_3860 (h0 : CombinatoricsGraphNs858 A) (h1 : CombinatoricsGraphNs422 A) (h2 : IsSumProdEqPred6 A D i p) (y y' : CoreArithmeticNs1946 x w → F) (t t' : Bool × CoreArithmeticNs1946 x w → F) :
    ConvexMeasureNs88 D i p 1 0 (fun _ : Unit => propIndicator (y = y') * IsCoreArithmeticEqPred2136 t * IsCoreArithmeticEqPred2136 t')
      (fun _ (v : MatrixLinearNs192 x w ⊕ PolynomialRingsNs1658 x w → F) =>
        A false (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y fun k => v (.inr k)) t)) *
        (A true (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y' fun k => v (.inr k)) t')) * IsCoreArithmeticEqPred2136 t'))
      fun _ v c => if v (complex_analytic_mem_lem c) = 1 then 1 else 0 := by
  refine (core_arithmetic_eq_lem_124 (m' := 0) (ConvexMeasureNs88.mvpoly_poly_eq_lem fun _ : Unit => h2 (cond · y' y) t) (fun _ => IsCoreArithmeticEqPred2136 t') (fun _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem)
    fun _ => by simpa [IsCoreArithmeticEqPred2136] using convex_measure_le_lem_1518 _).congr (fun _ => by simp only [IsCoreArithmeticEqPred2136, ← tensor_liouville_eq_zero_lem_10, cond]; ring) fun _ k => ?_
  simp only [sum_eq_lem_2646, Sum.elim_inl, Sum.elim_inr, mul_sum, Fintype.prod_bool, cond, h0 _ _ t' t]
  simp only [sum_comm (s := (univ : Finset tensorLiouvilleDef_140))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => sum_congr rfl fun m _ => sum_congr rfl fun θ _ =>
    sum_congr rfl fun σ _ => ?_
  by_cases z : A false (Sum.elim (Sum.elim (Sum.elim (Sum.elim a a') m) θ) (Sum.elim (Sum.elim y σ) t)) = 0
  · simp only [z, mul_zero, zero_mul, sum_const_zero]
  refine (congrArg (· * _) (sum_eq_lem_118 (h1 _ _ _ _ _ _ _ z).2.2.2.1 k).symm).trans ?_
  rw [sum_mul]
  exact sum_congr rfl fun st _ => by ring

lemma core_arithmetic_eq_zero_lem_874 (t : Bool × CoreArithmeticNs1946 x w → F) : ConvexMeasureNs88 D i p 1 0 (fun _ : Unit => IsCoreArithmeticEqPred2136 t)
    (fun _ (v : MatrixLinearNs192 x w ⊕ PolynomialRingsNs1658 x w → F) => propIndicator ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) * IsCoreArithmeticEqPred2136 t)
    fun _ v c => if v (complex_analytic_mem_lem c) = 1 then 1 else 0 := by
  refine ((ConvexMeasureNs88.const (f := fun _ : Unit => IsCoreArithmeticEqPred2136 t) (m := 0) (fun _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem)
    fun _ => by simpa [IsCoreArithmeticEqPred2136] using convex_measure_le_lem_1518 _).mono zero_le_one le_rfl).congr (fun _ => rfl) fun _ k => ?_
  have e : ∀ v : MatrixLinearNs192 x w ⊕ PolynomialRingsNs1658 x w → F, ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) ↔ v = 0 := fun v => by
    simp [funext_iff]
  simp only [e, mul_left_comm _ (propIndicator (_ = (0 : MatrixLinearNs192 x w ⊕ PolynomialRingsNs1658 x w → F))), sum_exists_lem_338]
  simp

lemma prod_eq_lem_114 (h0 : CombinatoricsGraphNs858 A) (h1 : CombinatoricsGraphNs422 A) (h2 : IsSumProdEqPred6 A D i p) (c : J → Bool ⊕ WittSubspaceNs754 → F) (y : J → CoreArithmeticNs1946 x w → F)
    (t : J → Bool × CoreArithmeticNs1946 x w → F) :
    ConvexMeasureNs88 D i p (card J) 0 (fun _ : Unit => propIndicator (convexMeasureDef_100 c ∧ ∀ i j, IsCoreArithmeticEqPred4 c i j → ∀ k, y i k = y j k) * ∏ j, IsCoreArithmeticEqPred2136 (t j))
      (fun _ => PolynomialRingsNs1186 A c y t) fun _ v b => wt fun j => v j (complex_analytic_mem_lem b) * c j (.inl false) := by
  by_cases core_arithmetic_eq_lem_15176 : convexMeasureDef_100 c
  swap
  · exact core_arithmetic_eq_lem_254 (fun _ => by simp [core_arithmetic_eq_lem_15176]) fun _ _ => by simp [PolynomialRingsNs1186, core_arithmetic_eq_lem_15176]
  have h := core_arithmetic_iff_lem_406 c core_arithmetic_eq_lem_15176
  let f := fun j (v : MatrixLinearNs192 x w ⊕ PolynomialRingsNs1658 x w → F) => val_exists_lem A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j)
  let g := fun j => propIndicator (c j (.inl true) = 1 → ∀ k, y j k = y (coreArithmeticDef_2282 c j) k) * IsCoreArithmeticEqPred2136 (t j)
  have one : ∀ j : {j // CoreArithmeticNs42 c j}, ConvexMeasureNs88 D i p 1 0 (fun _ : Unit => g j * if coreArithmeticDef_2282 c j = j then 1 else g (coreArithmeticDef_2282 c j))
      (fun _ v => f j v * if coreArithmeticDef_2282 c j = j then 1 else f (coreArithmeticDef_2282 c j) v)
      fun _ v b => if v (complex_analytic_mem_lem b) = 1 then 1 else 0 := fun ⟨j, a⟩ => by
    by_cases n : coreArithmeticDef_2282 c j = j
    · simpa only [f, g, val_exists_lem, n, core_arithmetic_ne_lem_114 h n, ite_true, ite_false, mul_one, false_imp_iff, core_arithmetic_eq_zero_lem_910, one_mul]
        using core_arithmetic_eq_zero_lem_874 (t j)
    · have k := core_arithmetic_ne_lem_134 h n a
      refine (core_arithmetic_eq_lem_3860 h0 h1 h2 (y j) (y (coreArithmeticDef_2282 c j)) (t j) (t (coreArithmeticDef_2282 c j))).congr (fun _ => ?_) fun _ _ => ?_
      · simp only [g, n, k, ite_false, true_imp_iff, (h j).1, ← funext_iff (f := y _)]
        by_cases e : y j = y (coreArithmeticDef_2282 c j) <;> simp [e]
      · simp only [f, val_exists_lem, n, k, ite_true, ite_false]
  refine core_arithmetic_prop_lem_2638 (n := fun _ v b => ∑ j : {j // CoreArithmeticNs42 c j}, if v j (complex_analytic_mem_lem b) = 1 then 1 else 0)
    (((ConvexMeasureNs88.sum_prod_mem_of_mvpoly_poly_lem one).mono (by simpa using Fintype.card_subtype_le _) (by simp)).congr (fun _ => ?_) fun _ k => ?_)
    fun _ v z => funext fun b => ?_
  · rw [core_arithmetic_eq_lem_7614 (and_iff_right core_arithmetic_eq_lem_15176), core_arithmetic_iff_lem_698 h, ← prod_eq_lem_438, ← prod_mul_distrib, prod_pair (core_arithmetic_iff_lem_964 h)]
  · simp only [PolynomialRingsNs1186, core_arithmetic_eq_lem_15176, core_arithmetic_eq_zero_lem_910, one_mul]
    exact core_arithmetic_eq_of_sum_prod_lem (core_arithmetic_iff_lem_964 h) (fun v : {j // CoreArithmeticNs42 c j} → MatrixLinearNs192 x w ⊕ PolynomialRingsNs1658 x w → F =>
      propIndicator ((fun b => ∑ j, if v j (complex_analytic_mem_lem b) = 1 then 1 else 0) = k)) f
  · have z := fun j => (coreArithmeticDef_100 h1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul (right_ne_zero_of_mul z)) j
      (mem_univ _))).1.1
    rw [← sum_subtype (univ.filter (CoreArithmeticNs42 c)) (by simp) fun j => if v j (complex_analytic_mem_lem b) = 1 then 1 else 0, sum_filter,
      sum_eq_lem_726]
    refine sum_congr rfl fun j _ => ?_
    by_cases a : v j (complex_analytic_mem_lem b) = 1
    · have := not_not.1 fun o => core_arithmetic_iff_lem_12.2 (congrFun (z j o) (.inl (.inl b))) a
      simp [a, CoreArithmeticNs42, this]
    · simp [core_arithmetic_iff_lem_12.1 a]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254

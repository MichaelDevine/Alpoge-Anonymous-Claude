module

public import Proofs.CombinatoricsGraph.HeightTransferCombinatoricsGraphNs194

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.HeightTransfer
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J}

namespace CombinatoricsGraphNs194
variable (C : CombinatoricsGraphNs194 π)
def coreArithmeticDef_2282 (p : J × Bool) : J × Bool := (C.σ p.2 p.1, p.2)
abbrev CoreArithmeticNs42 := {p : J × Bool // ¬ C.convexMeasureDef_652 p.2 p.1}
lemma combinatorics_graph_iff_lem_442 (p : J × Bool) : C.coreArithmeticDef_2282 p = p ↔ C.σ p.2 p.1 = p.1 := by simp [coreArithmeticDef_2282, Prod.ext_iff]
lemma combinatorics_graph_iff_lem_420 (p : J × Bool) : C.coreArithmeticDef_2282 (C.coreArithmeticDef_2282 p) = p := by simp [coreArithmeticDef_2282, C.inv]
lemma derivDef_2 (p : J × Bool) : C.coreArithmeticDef_2282 (C.coreArithmeticDef_2282 p) = p ∧ (C.coreArithmeticDef_2282 p = p → ¬ C.convexMeasureDef_652 p.2 p.1) ∧
    (C.coreArithmeticDef_2282 p ≠ p → (¬ C.convexMeasureDef_652 (C.coreArithmeticDef_2282 p).2 (C.coreArithmeticDef_2282 p).1 ↔ ¬ ¬ C.convexMeasureDef_652 p.2 p.1)) :=
  ⟨C.combinatorics_graph_iff_lem_420 p, fun h t => C.combinatorics_graph_iff_lem_166 t ((C.combinatorics_graph_iff_lem_442 p).1 h), fun h => not_congr (C.combinatorics_graph_iff_lem_338 (mt (C.combinatorics_graph_iff_lem_442 p).2 h))⟩
def rep (p : J × Bool) : C.CoreArithmeticNs42 :=
  if h : C.convexMeasureDef_652 p.2 p.1 then ⟨C.coreArithmeticDef_2282 p, fun t => (C.combinatorics_graph_iff_lem_338 (C.combinatorics_graph_iff_lem_166 h)).1 t h⟩ else ⟨p, h⟩
lemma combinatorics_graph_eq_lem_5870 (r : C.CoreArithmeticNs42) : C.rep r.1 = r := dif_neg r.2
lemma combinatorics_graph_eq_lem_3770 (p : J × Bool) : C.rep (C.coreArithmeticDef_2282 p) = C.rep p := by
  have := C.derivDef_2 p
  unfold rep
  split_ifs <;> simp only [Subtype.mk.injEq] <;> grind
lemma sum_lt_lem_92 (p : J × Bool) : (C.rep p).1 = p ∨ (C.rep p).1 = C.coreArithmeticDef_2282 p := by
  unfold rep; split_ifs <;> simp

lemma combinatorics_graph_eq_of_sum_lem_26 {V : Type} [Fintype V] (G : (J × Bool → V) → ConvexMeasureNs1494) :
    ∑ m : J × Bool → V, propIndicator (∀ p, m p = m (C.coreArithmeticDef_2282 p)) * G m = ∑ μ : C.CoreArithmeticNs42 → V, G fun p => μ (C.rep p) := by
  refine (Fintype.sum_of_injective (fun (μ : C.CoreArithmeticNs42 → V) p => μ (C.rep p)) (fun μ μ' e => funext fun r => ?_) _ _
    (fun m n => ?_) fun μ => ?_).symm
  · simpa [C.combinatorics_graph_eq_lem_5870] using congrFun e r
  · refine mul_eq_zero_of_left (core_arithmetic_eq_zero_lem_742 fun e => n ⟨fun r => m r, funext fun p => ?_⟩) _
    rcases C.sum_lt_lem_92 p with t | t <;> simp only [t, ← e]
  · rw [core_arithmetic_eq_zero_lem_194 fun p => by simp only [C.combinatorics_graph_eq_lem_3770], one_mul]
end CombinatoricsGraphNs194

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (ConvexMeasureNs1100 R w ⊕ Bool × L → F) → ConvexMeasureNs1494) (c : J → Option (Bool × Fin τ) → F)

def core_arithmetic_eq_lem_23790 (x : J × Bool × L → F) (y : (J × PolynomialRingsNs1906 R) × coreArithmeticDef_2398 R τ w → F) : ConvexMeasureNs1494 :=
  ∏ j, CombinatoricsGraphNs1088 e₁ e₂ e₃ A (Fintype.equivFin J j)
    (Sum.elim (Sum.elim (c j) fun p => x (j, p)) fun p => y ((j, p.1), p.2))
def matrixLinearDef_28 (x : J × Bool × L → F) (v : J × L → F) (p : J × Bool) (q : Bool × L) : F :=
  if q.1 = p.2 then x (p.1, q) else v (p.1, q.2)
def CombinatoricsGraphNs194.idealIdealDef (C : CombinatoricsGraphNs194 π) (m : J × Bool → ConvexMeasureNs1100 R w → F) : (J × PolynomialRingsNs1906 R) × coreArithmeticDef_2398 R τ w → F :=
  core_arithmetic_le_lem_12 e₁ e₂ e₃ c (C.u k) fun j q => m (j, q.1) q.2
def CombinatoricsGraphNs194.IsConvexMeasureExistsPred2 (C : CombinatoricsGraphNs194 π) (X : J × Bool → Bool × L → F) (r : J × Bool) (μ : ConvexMeasureNs1100 R w → F) : ConvexMeasureNs1494 :=
  if C.coreArithmeticDef_2282 r = r then propIndicator (μ = 0 ∧ ∀ i, X r (false, i) = X r (true, i))
  else ∏ b, A b (Sum.elim μ (X (cond b (C.coreArithmeticDef_2282 r) r)))

def IsCombinatoricsGraphNeZeroPred10 : Prop := ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → ∀ j i, a j = 0 → θ (j, i) = 0

variable {A c}
lemma combinatorics_graph_eq_zero_lem_402 (h2 : IsCombinatoricsGraphNeZeroPred10 A) {g g' m x} (h : coreArithmeticDef_1732 A g g' m x ≠ 0) (j i) (t : m (.inl j) ≠ 1) :
    m (.inr (j, i)) = 0 := by
  rw [coreArithmeticDef_1732, ← Sum.elim_comp_inl_inr m] at h
  have t : m (.inl j) = 0 := (core_arithmetic_eq_zero_lem_560 _).resolve_right t
  split_ifs at h
  exacts [h2 _ _ _ _ h j i t, h2 _ _ _ _ h j i t, congrFun (prod_eq_lem_388 h).1 (.inr (j, i))]

lemma combinatorics_graph_iff_lem_38 (hk : card J ≤ 2 ^ k) (h : WittSubspaceNs1054 c π) (C : CombinatoricsGraphNs194 π) (y : (J × PolynomialRingsNs1906 R) × coreArithmeticDef_2398 R τ w → F)
    (m : J → Bool × ConvexMeasureNs1100 R w → F) : (∀ j, IsCoreArithmeticPropPred34 e₁ e₂ e₃ (Fintype.equivFin J j) (c j) (fun p => y ((j, p.1), p.2))
      (C.u k j) (m j)) ↔ y = core_arithmetic_le_lem_12 e₁ e₂ e₃ c (C.u k) m := by
  refine ⟨fun n => funext fun p => (n p.1.1).1 (p.1.2, p.2), fun e j => ⟨fun p => congrFun e _, ?_, fun t p => ?_⟩⟩
  · simpa [funext (C.combinatorics_graph_le_lem_302 hk _ _)] using (C.convexMeasureDef_462 C.a).2 rfl (π⁻¹ j)
  · simp [CombinatoricsGraphNs194.u, (Equiv.symm_apply_eq π).2 (h.idle j t).symm]

theorem sum_eq_lem_20 (hk : card J ≤ 2 ^ k) (h2 : IsCombinatoricsGraphNeZeroPred10 A) (h : WittSubspaceNs1054 c π) (C : CombinatoricsGraphNs194 π) (x y) :
    core_arithmetic_eq_lem_23790 e₁ e₂ e₃ A c x y * CoreArithmeticInjNs2 y = ∑ v, ∑ m : J × Bool → ConvexMeasureNs1100 R w → F, propIndicator (∀ p, m p = m (C.coreArithmeticDef_2282 p)) *
      (propIndicator (y = C.idealIdealDef e₁ e₂ e₃ c m) *
        ∏ p, coreArithmeticDef_1732 A (propIndicator (C.convexMeasureDef_652 p.2 p.1)) (propIndicator (C.convexMeasureDef_652 p.2 (C.σ p.2 p.1))) (m p) (matrixLinearDef_28 x v p)) := by
  simp only [core_arithmetic_eq_lem_23790, CombinatoricsGraphNs1088, ← sum_prod_eq_lem_138, sum_mul]
  rw [Fintype.sum_eq_single (C.u k), ← sum_eq_lem_208]
  swap
  · intro u hu
    refine sum_eq_zero fun v _ => sum_eq_zero fun m _ => by_contra fun n => hu ?_
    simp only [mul_eq_zero, not_or, coreArithmeticDef_22, prod_mul_distrib, prod_eq_lem_438] at n
    have ok := prod_eq_lem_388 n.1.1
    obtain rfl : y = core_arithmetic_le_lem_12 e₁ e₂ e₃ c u m := funext fun p => (ok p.1.1).1 (p.1.2, p.2)
    exact combinatorics_graph_eq_lem_1044 e₁ e₂ e₃ h C (fun j => (ok j).2.1) (fun j => (ok j).2.2) n.2
  refine sum_congr rfl fun v _ => (tensor_liouville_eq_of_sum_lem_14 _).trans (sum_congr rfl fun m _ => ?_)
  simp only [coreArithmeticDef_22, prod_mul_distrib, prod_eq_lem_438, Sum.elim_inl, Sum.elim_inr, combinatorics_graph_iff_lem_38 e₁ e₂ e₃ hk h C, C.combinatorics_graph_eq_lem_4164 hk,
    Fintype.prod_prod_type, Bool.cond_true, Bool.cond_false]
  rw [mul_comm]
  change CoreArithmeticInjNs2 y * (propIndicator (y = C.idealIdealDef e₁ e₂ e₃ c m) * ∏ j, ∏ s, coreArithmeticDef_1732 A _ _ (m (j, s)) (matrixLinearDef_28 x v (j, s))) = _
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  obtain rfl := prod_eq_lem_388 (left_ne_zero_of_mul z)
  refine (combinatorics_graph_eq_lem_1276 e₁ e₂ e₃ hk h C _ fun s y j i t => combinatorics_graph_eq_zero_lem_402 h2 (prod_ne_zero_iff.1 (prod_ne_zero_iff.1
    (right_ne_zero_of_mul z) y (mem_univ _)) s (mem_univ _)) j i t).trans (core_arithmetic_eq_lem_7614 ?_)
  exact ⟨fun H p => funext (H p.2 p.1), fun H s y => congrFun (H (y, s))⟩

lemma combinatorics_graph_prop_of_prod_lem_8 (C : CombinatoricsGraphNs194 π) (μ : C.CoreArithmeticNs42 → ConvexMeasureNs1100 R w → F) (X : J × Bool → Bool × L → F) :
    ∏ p : J × Bool, coreArithmeticDef_1732 A (propIndicator (C.convexMeasureDef_652 p.2 p.1)) (propIndicator (C.convexMeasureDef_652 p.2 (C.σ p.2 p.1))) (μ (C.rep p)) (X p) =
      ∏ r : C.CoreArithmeticNs42, C.IsConvexMeasureExistsPred2 A X r (μ r) := by
  rw [prod_pair C.derivDef_2]
  refine prod_congr (by ext; simp) fun r _ => ?_
  rw [C.combinatorics_graph_eq_lem_3770, C.combinatorics_graph_eq_lem_5870, CombinatoricsGraphNs194.IsConvexMeasureExistsPred2]
  by_cases n : C.coreArithmeticDef_2282 r = r
  · simp [coreArithmeticDef_1732, n, (C.combinatorics_graph_iff_lem_442 _).1 n, r.2, funext_iff (α := L)]
  · have := (C.combinatorics_graph_iff_lem_338 (mt (C.combinatorics_graph_iff_lem_442 _).2 n)).2 r.2
    simp only [n, ite_false, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
    simp [coreArithmeticDef_1732, CombinatoricsGraphNs194.coreArithmeticDef_2282, r.2, this, mul_comm]

theorem combinatorics_graph_prop_of_sum_prod_lem_8 (hk : card J ≤ 2 ^ k) (h2 : IsCombinatoricsGraphNeZeroPred10 A) (h : WittSubspaceNs1054 c π) (C : CombinatoricsGraphNs194 π) (x)
    (G : ((J × PolynomialRingsNs1906 R) × coreArithmeticDef_2398 R τ w → F) → ConvexMeasureNs1494) : ∑ y, G y * (core_arithmetic_eq_lem_23790 e₁ e₂ e₃ A c x y * CoreArithmeticInjNs2 y) =
      ∑ v, ∑ μ : C.CoreArithmeticNs42 → ConvexMeasureNs1100 R w → F, G (C.idealIdealDef e₁ e₂ e₃ c fun p => μ (C.rep p)) *
        ∏ r : C.CoreArithmeticNs42, C.IsConvexMeasureExistsPred2 A (matrixLinearDef_28 x v) r (μ r) := by
  simp only [sum_eq_lem_20 e₁ e₂ e₃ hk h2 h C, C.combinatorics_graph_eq_of_sum_lem_26, combinatorics_graph_prop_of_prod_lem_8, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun v _ => sum_comm.trans (sum_congr rfl fun μ _ => ?_))
  simp only [mul_left_comm (G _), sum_exists_lem_338]

lemma combinatorics_graph_eq_lem_2732 (hk : card J ≤ 2 ^ k) (h2 : IsCombinatoricsGraphNeZeroPred10 A) (h : WittSubspaceNs1054 c π) (C : CombinatoricsGraphNs194 π) {x y}
    (n : core_arithmetic_eq_lem_23790 e₁ e₂ e₃ A c x y * CoreArithmeticInjNs2 y ≠ 0) :
    ∃ m : J × Bool → ConvexMeasureNs1100 R w → F, (∀ p, m p = m (C.coreArithmeticDef_2282 p)) ∧ y = C.idealIdealDef e₁ e₂ e₃ c m := by
  rw [sum_eq_lem_20 e₁ e₂ e₃ hk h2 h C] at n
  obtain ⟨v, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨m, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  exact ⟨m, prod_eq_lem_388 (left_ne_zero_of_mul n), prod_eq_lem_388 (left_ne_zero_of_mul (right_ne_zero_of_mul n))⟩

lemma sum_eq_lem_1820 (C : CombinatoricsGraphNs194 π) (x : J × Bool × L → F) :
    (propIndicator (∀ y i, x (y, false, i) = x (π y, true, i)) : ConvexMeasureNs1494) =
      ∑ v, propIndicator (∀ p i, matrixLinearDef_28 x v p (false, i) = matrixLinearDef_28 x v (C.coreArithmeticDef_2282 p) (true, i)) := by
  simp only [Prod.forall, Bool.forall_bool, forall_and, matrixLinearDef_28, CombinatoricsGraphNs194.coreArithmeticDef_2282, ← C.comp, ite_true, ite_false,
    Bool.false_eq_true, Bool.true_eq_false]
  exact (sum_eq_lem_2162 (fun v h y i => (h.1 y i).trans (h.2 _ i)) fun h => ⟨fun p => x (C.σ false p.1, false, p.2),
    ⟨fun y i => by simp [C.inv], fun y i => by simpa [C.inv] using h (C.σ false y) i⟩, fun v h =>
    funext fun p => by simpa [C.inv] using (h.1 (C.σ false p.1) p.2).symm⟩).symm

end
end PlacedTensorLiouville.PlaquetteModels.HeightTransfer

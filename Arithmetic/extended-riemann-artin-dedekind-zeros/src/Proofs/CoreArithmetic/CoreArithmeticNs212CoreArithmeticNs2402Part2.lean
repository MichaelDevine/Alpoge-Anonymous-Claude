module
public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraphNs734

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214.CoreArithmeticNs212
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev CoreArithmeticNs2402 := Bool ⊕ Unit → F

private def coreArithmeticDef_1624 : F × F × F ≃ CoreArithmeticNs2402 where
  toFun x := Sum.elim (fun c => cond c x.2.1 x.1) fun _ => x.2.2
  invFun b := (b (.inl false), b (.inl true), b (.inr ()))
  left_inv _ := rfl
  right_inv b := by
    funext c
    rcases c with (_ | _) | _ <;> rfl

def tensorLiouvilleDef_16 (b : CoreArithmeticNs2402) : Bool ⊕ Bool :=
  if b (.inl false) = 1 then .inr false else if b (.inl true) = 1 then .inr true else .inl (b (.inr ()) = 1)
def valid (b : CoreArithmeticNs2402) : Prop :=
  (b (.inl false) = 1 → b (.inl true) = 0 ∧ b (.inr ()) = 0) ∧ (b (.inl true) = 1 → b (.inr ()) = 0)
def IsSumEqZeroPred4 (act : Prop) (b : CoreArithmeticNs2402) : Prop := (act → valid b) ∧ (¬ act → b = 0)

lemma sum_eq_lem_1460 {K : Type} [AddCommMonoid K] (f : F → K) : ∑ t, f t = f 0 + f 1 := by
  exact Fin.sum_univ_two f
lemma core_arithmetic_eq_of_sum_lem_64 {K : Type} [AddCommMonoid K] (f : CoreArithmeticNs2402 → K) :
    ∑ b, f b = ∑ u : F, ∑ v : F, ∑ w : F, f (Sum.elim (fun c => cond c v u) fun _ => w) := by
  rw [← (coreArithmeticDef_1624.sum_comp f)]
  simp only [Fintype.sum_prod_type]
  rfl

variable (ψ : Bool ⊕ Bool → ConvexMeasureNs1494) (act : Prop)
def coreArithmeticDef_1672 (s : tensorLiouvilleDef_140) : ConvexMeasureNs1494 :=
  if act then s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b) else propIndicator (s = none)
def coreArithmeticDef_2134 (b : CoreArithmeticNs2402) : ConvexMeasureNs1494 := propIndicator (IsSumEqZeroPred4 act b) * if act then ψ (tensorLiouvilleDef_16 b) else 1

variable {ψ act}
lemma core_arithmetic_prop_lem_1608 {D i : ℕ} {p : TensorLiouvilleNs32} {I : Prop}
    (h : CoreArithmeticNs1322 D i p I fun s => s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b)) :
    CoreArithmeticNs1322 D i p (act → I) (coreArithmeticDef_1672 ψ act) := by
  by_cases ha : act
  · have e : (act → I) = I := propext ⟨fun f => f ha, fun x _ => x⟩
    have g : coreArithmeticDef_1672 ψ act = fun s => s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b) := by
      funext s; simp [coreArithmeticDef_1672, ha]
    rw [e, g]; exact h
  · have e : (act → I) = True := propext ⟨fun _ => trivial, fun _ x => absurd x ha⟩
    have g : coreArithmeticDef_1672 ψ act = fun s => propIndicator (s = none) := by
      funext s; simp [coreArithmeticDef_1672, ha]
    rw [e, g]; exact CoreArithmeticNs1322.core_arithmetic_eq_lem_36 p

lemma core_arithmetic_eq_of_sum_lem_66 (s : tensorLiouvilleDef_140) :
    coreArithmeticDef_1672 ψ act s = ∑ b : CoreArithmeticNs2402, propIndicator (∀ c, b (.inl c) = propIndicator (s = some c)) * coreArithmeticDef_2134 ψ act b := by
  rw [core_arithmetic_eq_of_sum_lem_64]
  by_cases ha : act <;> rcases s with _ | _ | _ <;>
    simp [sum_eq_lem_1460, coreArithmeticDef_1672, coreArithmeticDef_2134, IsSumEqZeroPred4, valid, tensorLiouvilleDef_16, propIndicator, ha, Bool.forall_bool, funext_iff, Sum.forall]

lemma core_arithmetic_eq_zero_lem_324 {b : CoreArithmeticNs2402} (h0 : b (.inl false) = 1) (h1 : b (.inl true) = 1) : coreArithmeticDef_2134 ψ act b = 0 := by
  have hn : ¬ IsSumEqZeroPred4 act b := by
    rintro ⟨core_arithmetic_eq_lem_15176, hz⟩
    by_cases ha : act
    · have h' := ((core_arithmetic_eq_lem_15176 ha).1 h0).1
      rw [h1] at h' 
      exact one_ne_zero h'
    · have h' := congrFun (hz ha) (.inl false)
      rw [h0] at h'
      exact one_ne_zero h'
  simp [coreArithmeticDef_2134, core_arithmetic_eq_zero_lem_742 hn]

lemma core_arithmetic_lt_lem_686 {b : CoreArithmeticNs2402} (h : (tensorLiouvilleDef_16 b).isRight) : b (.inl false) = 1 ∨ b (.inl true) = 1 := by
  unfold tensorLiouvilleDef_16 at h
  split_ifs at h with h1 h2 <;> simp_all

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214.CoreArithmeticNs212

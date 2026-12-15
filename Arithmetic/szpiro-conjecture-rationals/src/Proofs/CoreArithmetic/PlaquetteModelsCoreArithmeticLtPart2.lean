module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs228
public import Proofs.CombinatoricsGraph.PlaquetteModelsArtinGaloisExists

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

namespace CoreArithmeticNs1944
variable [Val] {J J' WittSubspaceNs754 P Y W₀ W₁ : Type} [Fintype J] [Fintype J']

def IsCoreArithmeticLtPred64 (j : J') : ℕ := Fintype.equivFin J' j

lemma core_arithmetic_lt_lem_204 (j : J') : IsCoreArithmeticLtPred64 j < card J' := (Fintype.equivFin J' j).2
lemma core_arithmetic_exists_lem_450 {i j : J'} (h : IsCoreArithmeticLtPred64 i = IsCoreArithmeticLtPred64 j) : i = j := (Fintype.equivFin J').injective (Fin.ext h)
lemma core_arithmetic_eq_lem_19492 {n : ℕ} (h : n < card J') : ∃ j : J', IsCoreArithmeticLtPred64 j = n :=
  ⟨(Fintype.equivFin J').symm ⟨n, h⟩, by simp [IsCoreArithmeticLtPred64]⟩

def coreArithmeticDef_2368 (cd : ℕ → WittSubspaceNs754 → F) (S : J → Prop) (j : J) : Bool ⊕ WittSubspaceNs754 → F :=
  Sum.elim (fun b => cond b (propIndicator (S j)) 0) (cd (artinGaloisDef_56 S j))
def IsCoreArithmeticLtPred2 (cd : ℕ → WittSubspaceNs754 → F) (S : J → Prop) (j : J') : Bool ⊕ WittSubspaceNs754 → F :=
  Sum.elim (fun b => cond b (propIndicator (IsCoreArithmeticLtPred64 j < combinatoricsGraphDef_36 S)) 1) (cd (IsCoreArithmeticLtPred64 j))
def IsCoreArithmeticEqPred2074 (cd : ℕ → WittSubspaceNs754 → F) (c : J → Bool ⊕ WittSubspaceNs754 → F) (c' : J' → Bool ⊕ WittSubspaceNs754 → F) : Prop :=
  c = coreArithmeticDef_2368 cd (fun j => c j (.inl true) = 1) ∧ c' = IsCoreArithmeticLtPred2 cd fun j => c j (.inl true) = 1
def CoreArithmeticNs3538 (c : J → Bool ⊕ WittSubspaceNs754 → F) (c' : J' → Bool ⊕ WittSubspaceNs754 → F) (v : J → Y) (v' : J' → Y) : Prop :=
  IsCombinatoricsGraphExistsPred22 (fun i => Sum.elim c c' i (.inl true) = 1) (fun i => Sum.elim c c' i (.inl false))
    (fun i k => Sum.elim c c' i (.inr k)) (Sum.elim v v')

variable {cd : ℕ → WittSubspaceNs754 → F} {S : J → Prop}

lemma core_arithmetic_iff_lem_1026 (c : J → Bool ⊕ WittSubspaceNs754 → F) (c' : J' → Bool ⊕ WittSubspaceNs754 → F) :
    IsCoreArithmeticEqPred2074 cd c c' ∧ (∀ j, c j (.inl true) = 1 ↔ S j) ↔ c = coreArithmeticDef_2368 cd S ∧ c' = IsCoreArithmeticLtPred2 cd S := by
  constructor
  · rintro ⟨h, e⟩
    rwa [IsCoreArithmeticEqPred2074, funext fun j => propext (e j)] at h
  · rintro ⟨rfl, rfl⟩
    have e : ∀ j, coreArithmeticDef_2368 cd S j (.inl true) = 1 ↔ S j := fun j => core_arithmetic_iff_lem_890
    exact ⟨by rw [IsCoreArithmeticEqPred2074, funext fun j => propext (e j)]; exact ⟨rfl, rfl⟩, e⟩

lemma core_arithmetic_iff_lem_660 (hS : combinatoricsGraphDef_36 S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b) (v : J → Y)
    (v' : J' → Y) : CoreArithmeticNs3538 (coreArithmeticDef_2368 cd S) (IsCoreArithmeticLtPred2 cd S) v v' ↔ ∀ j j', S j → artinGaloisDef_56 S j = IsCoreArithmeticLtPred64 j' → v j = v' j' := by
  have lt : ∀ j, S j → artinGaloisDef_56 S j < card J' := fun j h => (abs_lt_lem_484 h).trans_le hS
  simp only [CoreArithmeticNs3538, IsCombinatoricsGraphExistsPred22, Sum.forall, Sum.exists, Sum.elim_inl, Sum.elim_inr, coreArithmeticDef_2368, IsCoreArithmeticLtPred2, cond, core_arithmetic_iff_lem_890]
  constructor
  · rintro ⟨H, -⟩ j j' a e
    obtain ⟨m, -, -, r, -⟩ | ⟨m, -, -, -, q, -, u⟩ := H j a
    · exact absurd rfl r
    · obtain h | h := u j' (e ▸ abs_lt_lem_484 a) (by rw [e])
      · exact absurd h (by simp)
      · rw [q, Sum.inr.inj h]
  · intro H
    refine ⟨fun j a => ?_, fun j' a => ?_⟩
    · obtain ⟨j', e⟩ := core_arithmetic_eq_lem_19492 (lt j a)
      refine .inr ⟨j', e ▸ abs_lt_lem_484 a, by rw [e], zero_ne_one, H j j' a e.symm, fun i b t => ?_, fun i b t => ?_⟩
      · exact .inl (congrArg _ (tensor_liouville_lt_lem_4 b a (hcd _ (lt j a) _ (lt i b) t).symm))
      · exact .inr (congrArg _ (core_arithmetic_exists_lem_450 ((hcd _ (lt j a) _ (core_arithmetic_lt_lem_204 i) t).symm.trans e.symm)))
    · obtain ⟨j, b, e⟩ := tensor_liouville_exists_of_abs_lem a
      refine .inl ⟨j, b, by rw [e], one_ne_zero, (H j j' b e).symm, fun i b' t => ?_, fun i b' t => ?_⟩
      · exact .inr (congrArg _ (tensor_liouville_lt_lem_4 b' b ((hcd _ (core_arithmetic_lt_lem_204 j') _ (lt i b') t).symm.trans e.symm)))
      · exact .inl (congrArg _ (core_arithmetic_exists_lem_450 (hcd _ (core_arithmetic_lt_lem_204 j') _ (core_arithmetic_lt_lem_204 i) t).symm))

lemma prod_eq_zero_of_sum_lem_2 [Fintype Y] [Zero Y] (hS : combinatoricsGraphDef_36 S ≤ card J') (p : J → Y) (V : Y → ConvexMeasureNs1494) :
    ∑ y : J' → Y, propIndicator (∀ j j', S j → artinGaloisDef_56 S j = IsCoreArithmeticLtPred64 j' → p j = y j') *
      ∏ j', (if IsCoreArithmeticLtPred64 j' < combinatoricsGraphDef_36 S then V (y j') else propIndicator (y j' = 0)) = ∏ j, if S j then V (p j) else 1 := by
  have one : ∀ j' : J', ∑ v : Y, propIndicator (∀ j, S j → artinGaloisDef_56 S j = IsCoreArithmeticLtPred64 j' → p j = v) *
      (if IsCoreArithmeticLtPred64 j' < combinatoricsGraphDef_36 S then V v else propIndicator (v = 0)) =
      (core_arithmetic_eq_lem_62 S (IsCoreArithmeticLtPred64 j')).elim 1 fun j => if S j then V (p j) else 1 := fun j' => by
    rcases e : core_arithmetic_eq_lem_62 S (IsCoreArithmeticLtPred64 j') with _ | j
    · have h := core_arithmetic_iff_lem_598.1 e
      have : ∀ v, ∀ j, S j → artinGaloisDef_56 S j = IsCoreArithmeticLtPred64 j' → p j = v := fun v j a b => absurd (abs_lt_lem_484 a) (b ▸ h.not_gt)
      simpa [core_arithmetic_eq_zero_lem_194 (this _), h.not_gt] using sum_exists_lem_338 (K := ConvexMeasureNs1494) (0 : Y) fun _ => 1
    · obtain ⟨a, b⟩ := core_arithmetic_iff_lem_410.1 e
      have : ∀ v, (∀ i, S i → artinGaloisDef_56 S i = IsCoreArithmeticLtPred64 j' → p i = v) ↔ p j = v := fun v =>
        ⟨fun h => h j a b, fun h i a' b' => by rwa [tensor_liouville_lt_lem_4 a' a (b'.trans b.symm)]⟩
      have l : IsCoreArithmeticLtPred64 j' < combinatoricsGraphDef_36 S := b ▸ abs_lt_lem_484 a
      simp [this, l, a]
  rw [← prod_eq_lem_548 (fun j' : J' => core_arithmetic_eq_lem_62 S (IsCoreArithmeticLtPred64 j')) _ fun j h => ?_]
  · simp only [← one, ← sum_prod_eq_lem_138]
    refine sum_congr rfl fun y _ => ?_
    rw [prod_mul_distrib, prod_eq_lem_438, core_arithmetic_eq_lem_7614 forall_comm]
  · have a : S j := by_contra fun a => h (by simp [a])
    obtain ⟨j', e⟩ := core_arithmetic_eq_lem_19492 ((abs_lt_lem_484 a).trans_le hS)
    exact ⟨j', core_arithmetic_iff_lem_410.2 ⟨a, e.symm⟩, fun i q => core_arithmetic_exists_lem_450 ((core_arithmetic_iff_lem_410.1 q).2.symm.trans e.symm)⟩

def coreArithmeticDef_414 (PolynomialRingsNs748 : (P ⊕ W₀ → F) → ConvexMeasureNs1494) (a : F) (p : P → F) (w : W₀ → F) : ConvexMeasureNs1494 :=
  if a = 1 then propIndicator (w = 0) else PolynomialRingsNs748 (Sum.elim p w)
def sumDef_250 (PolynomialRingsNs748 : (P ⊕ W₀ → F) → ConvexMeasureNs1494) (a : F) (p : P → F) (w : W₀ → F) : ConvexMeasureNs1494 :=
  if a = 1 then PolynomialRingsNs748 (Sum.elim p w) else propIndicator (p = 0 ∧ w = 0)

variable [Fintype P] [Fintype W₀] [Fintype W₁] [Fintype WittSubspaceNs754]

lemma sum_eq_lem_1292 (PolynomialRingsNs748 : (P ⊕ W₀ → F) → ConvexMeasureNs1494) {E : (W₀ → F) → ConvexMeasureNs1494} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, coreArithmeticDef_414 PolynomialRingsNs748 (propIndicator s) p w * E w = if s then 1 else ∑ w, PolynomialRingsNs748 (Sum.elim p w) * E w := by
  by_cases a : s <;> simp [coreArithmeticDef_414, a, h]
lemma sum_eq_zero_lem_72 (PolynomialRingsNs748 : (P ⊕ W₀ → F) → ConvexMeasureNs1494) {E : (W₀ → F) → ConvexMeasureNs1494} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, sumDef_250 PolynomialRingsNs748 (propIndicator s) p w * E w = if s then ∑ w, PolynomialRingsNs748 (Sum.elim p w) * E w else propIndicator (p = 0) := by
  by_cases a : s
  · simp [sumDef_250, a]
  · by_cases b : p = 0 <;> simp [sumDef_250, a, b, h]

def core_arithmetic_eq_lem_23790 (cd : ℕ → WittSubspaceNs754 → F) (R₀ : (P ⊕ W₀ → F) → ConvexMeasureNs1494) (R₁ : (P ⊕ W₁ → F) → ConvexMeasureNs1494) (S : J → Prop) (p : J → P → F)
    (c : J → Bool ⊕ WittSubspaceNs754 → F) (c' : J' → Bool ⊕ WittSubspaceNs754 → F) (y : J' → P → F) (w : J → W₀ → F) (w' : J' → W₁ → F) : ConvexMeasureNs1494 :=
  propIndicator (IsCoreArithmeticEqPred2074 cd c c') * ((∏ j, propIndicator (c j (.inl true) = 1 ↔ S j) * coreArithmeticDef_414 R₀ (c j (.inl true)) (p j) (w j)) *
    ∏ j', sumDef_250 R₁ (c' j' (.inl true)) (y j') (w' j'))

theorem sum_prod_eq_of_inj_lem_2 (hS : combinatoricsGraphDef_36 S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b)
    (R₀ : (P ⊕ W₀ → F) → ConvexMeasureNs1494) (R₁ : (P ⊕ W₁ → F) → ConvexMeasureNs1494) {E₀ : (W₀ → F) → ConvexMeasureNs1494} {E₁ : (W₁ → F) → ConvexMeasureNs1494} (h₀ : E₀ 0 = 1)
    (h₁ : E₁ 0 = 1) {coreArithmeticDef_1004 : (P → F) → Y} (hp : coreArithmeticDef_1004.Injective) (p : J → P → F) :
    ∑ c, ∑ c' : J' → Bool ⊕ WittSubspaceNs754 → F, ∑ y, ∑ w, ∑ w', core_arithmetic_eq_lem_23790 cd R₀ R₁ S p c c' y w w' *
      (propIndicator (CoreArithmeticNs3538 c c' (fun j => coreArithmeticDef_1004 (p j)) fun j => coreArithmeticDef_1004 (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      ∏ j, if S j then ∑ w, R₁ (Sum.elim (p j) w) * E₁ w else ∑ w, R₀ (Sum.elim (p j) w) * E₀ w := by
  have split : ∀ c (c' : J' → Bool ⊕ WittSubspaceNs754 → F) y w w', core_arithmetic_eq_lem_23790 cd R₀ R₁ S p c c' y w w' *
      (propIndicator (CoreArithmeticNs3538 c c' (fun j => coreArithmeticDef_1004 (p j)) fun j => coreArithmeticDef_1004 (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      propIndicator (c = coreArithmeticDef_2368 cd S) * (propIndicator (c' = IsCoreArithmeticLtPred2 cd S) * (propIndicator (CoreArithmeticNs3538 c c' (fun j => coreArithmeticDef_1004 (p j)) fun j => coreArithmeticDef_1004 (y j)) *
        ((∏ j, coreArithmeticDef_414 R₀ (c j (.inl true)) (p j) (w j) * E₀ (w j)) *
          ∏ j, sumDef_250 R₁ (c' j (.inl true)) (y j) (w' j) * E₁ (w' j)))) := fun c c' y w w' => by
    rw [← mul_assoc (propIndicator (c = _)), tensor_liouville_eq_zero_lem_10, ← core_arithmetic_eq_lem_7614 (core_arithmetic_iff_lem_1026 c c'), ← tensor_liouville_eq_zero_lem_10]
    simp only [core_arithmetic_eq_lem_23790, prod_mul_distrib, prod_eq_lem_438]
    ring
  simp only [split, ← mul_sum, ← sum_mul, sum_exists_lem_338]
  rw [sum_prod_eq_lem_138 fun j w => coreArithmeticDef_414 R₀ (coreArithmeticDef_2368 cd S j (.inl true)) (p j) w * E₀ w]
  simp only [fun y : J' → P → F => sum_prod_eq_lem_138 fun j w => sumDef_250 R₁ (IsCoreArithmeticLtPred2 cd S j (.inl true)) (y j) w * E₁ w]
  simp only [core_arithmetic_iff_lem_660 hS hcd, hp.eq_iff, coreArithmeticDef_2368, IsCoreArithmeticLtPred2, Sum.elim_inl, cond, sum_eq_lem_1292 _ h₀, sum_eq_zero_lem_72 _ h₁,
    mul_left_comm (propIndicator _), ← mul_sum]
  rw [prod_eq_zero_of_sum_lem_2 hS p fun v => ∑ w, R₁ (Sum.elim v w) * E₁ w, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by split_ifs <;> simp

end CoreArithmeticNs1944
end
end PlacedTensorLiouville.PlaquetteModels

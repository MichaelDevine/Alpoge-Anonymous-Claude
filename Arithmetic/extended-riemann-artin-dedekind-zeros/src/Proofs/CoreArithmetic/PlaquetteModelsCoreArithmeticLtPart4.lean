module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs228Part2
public import Proofs.CombinatoricsGraph.PlaquetteModelsArtinGaloisExistsPart2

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

lemma core_arithmetic_lt_lem_204 (j : J') : IsCoreArithmeticLtPred64 j < card J' := by
  exact (Fintype.equivFin J' j).2
lemma core_arithmetic_exists_lem_450 {i j : J'} (h : IsCoreArithmeticLtPred64 i = IsCoreArithmeticLtPred64 j) : i = j := by
  exact (Fintype.equivFin J').injective (Fin.ext h)
lemma core_arithmetic_eq_lem_19492 {n : ℕ} (h : n < card J') : ∃ j : J', IsCoreArithmeticLtPred64 j = n := by
  exact ⟨(Fintype.equivFin J').symm ⟨n, h⟩, by simp [IsCoreArithmeticLtPred64]⟩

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
  have key : ∀ c : J → Bool ⊕ WittSubspaceNs754 → F, (∀ j, c j (.inl true) = 1 ↔ S j) → (fun j => c j (.inl true) = 1) = S :=
    fun c h => funext fun j => propext (h j)
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [key c h3] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    have h3 : ∀ j, coreArithmeticDef_2368 cd S j (.inl true) = 1 ↔ S j := fun j => by simp [coreArithmeticDef_2368, core_arithmetic_eq_lem_3558]
    exact ⟨⟨by rw [key _ h3], by rw [key _ h3]⟩, h3⟩

lemma core_arithmetic_iff_lem_660 (hS : combinatoricsGraphDef_36 S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b) (v : J → Y)
    (v' : J' → Y) : CoreArithmeticNs3538 (coreArithmeticDef_2368 cd S) (IsCoreArithmeticLtPred2 cd S) v v' ↔ ∀ j j', S j → artinGaloisDef_56 S j = IsCoreArithmeticLtPred64 j' → v j = v' j' := by
  have act : ∀ q : Prop, (propIndicator q : F) = 1 → q := fun q h => by rwa [core_arithmetic_eq_lem_3558] at h
  have hN : ∀ j, S j → artinGaloisDef_56 S j < card J' := fun j hj => (abs_lt_lem_484 hj).trans_le hS
  constructor
  · intro H j j' hj e
    obtain ⟨i, -, ht, hr, core_arithmetic_eq_lem_15176, -⟩ := H (.inl j) (show (propIndicator (S j) : F) = 1 from core_arithmetic_eq_zero_lem_194 hj)
    rcases i with i | i
    · exact (hr rfl).elim
    · have ht' : cd (artinGaloisDef_56 S j) = cd (IsCoreArithmeticLtPred64 i) := ht
      obtain rfl : i = j' := core_arithmetic_exists_lem_450 ((hcd _ (hN j hj) _ (core_arithmetic_lt_lem_204 i) ht').symm.trans e)
      exact core_arithmetic_eq_lem_15176
  · intro H i hi
    rcases i with j | j'
    · have hj : S j := act (S j) hi
      obtain ⟨j', hj'⟩ := core_arithmetic_eq_lem_19492 (hN j hj)
      refine ⟨.inr j', show (propIndicator (IsCoreArithmeticLtPred64 j' < combinatoricsGraphDef_36 S) : F) = 1 from core_arithmetic_eq_zero_lem_194 (hj' ▸ abs_lt_lem_484 hj),
        show cd (artinGaloisDef_56 S j) = cd (IsCoreArithmeticLtPred64 j') by rw [hj'], show (0 : F) ≠ 1 from zero_ne_one, H j j' hj hj'.symm, ?_⟩
      rintro (k | k) hk ht
      · have hk' : S k := act (S k) hk
        have ht' : cd (artinGaloisDef_56 S j) = cd (artinGaloisDef_56 S k) := ht
        exact .inl (congrArg _ (tensor_liouville_lt_lem_4 hk' hj (hcd _ (hN j hj) _ (hN k hk') ht').symm))
      · have ht' : cd (artinGaloisDef_56 S j) = cd (IsCoreArithmeticLtPred64 k) := ht
        exact .inr (congrArg _ (core_arithmetic_exists_lem_450 ((hcd _ (hN j hj) _ (core_arithmetic_lt_lem_204 k) ht').symm.trans hj'.symm)))
    · obtain ⟨j, hj, e⟩ := tensor_liouville_exists_of_abs_lem (act (IsCoreArithmeticLtPred64 j' < combinatoricsGraphDef_36 S) hi)
      refine ⟨.inl j, show (propIndicator (S j) : F) = 1 from core_arithmetic_eq_zero_lem_194 hj,
        show cd (IsCoreArithmeticLtPred64 j') = cd (artinGaloisDef_56 S j) by rw [e], show (1 : F) ≠ 0 from one_ne_zero, (H j j' hj e).symm, ?_⟩
      rintro (k | k) hk ht
      · have hk' : S k := act (S k) hk
        have ht' : cd (IsCoreArithmeticLtPred64 j') = cd (artinGaloisDef_56 S k) := ht
        exact .inr (congrArg _ (tensor_liouville_lt_lem_4 hk' hj ((hcd _ (core_arithmetic_lt_lem_204 j') _ (hN k hk') ht').symm.trans e.symm)))
      · have ht' : cd (IsCoreArithmeticLtPred64 j') = cd (IsCoreArithmeticLtPred64 k) := ht
        exact .inl (congrArg _ (core_arithmetic_exists_lem_450 (hcd _ (core_arithmetic_lt_lem_204 j') _ (core_arithmetic_lt_lem_204 k) ht').symm))

lemma prod_eq_zero_of_sum_lem_2 [Fintype Y] [Zero Y] (hS : combinatoricsGraphDef_36 S ≤ card J') (p : J → Y) (V : Y → ConvexMeasureNs1494) :
    ∑ y : J' → Y, propIndicator (∀ j j', S j → artinGaloisDef_56 S j = IsCoreArithmeticLtPred64 j' → p j = y j') *
      ∏ j', (if IsCoreArithmeticLtPred64 j' < combinatoricsGraphDef_36 S then V (y j') else propIndicator (y j' = 0)) = ∏ j, if S j then V (p j) else 1 := by
  have hQ : ∀ y : J' → Y, (∀ j j', S j → artinGaloisDef_56 S j = IsCoreArithmeticLtPred64 j' → p j = y j') ↔
      ∀ j', ∀ j, core_arithmetic_eq_lem_62 S (IsCoreArithmeticLtPred64 j') = some j → p j = y j' := fun y => by
    simp only [core_arithmetic_iff_lem_410]
    exact ⟨fun h j' j hj => h j j' hj.1 hj.2, fun h j j' hj e => h j' j ⟨hj, e⟩⟩
  have e1 : ∀ y : J' → Y, propIndicator (∀ j j', S j → artinGaloisDef_56 S j = IsCoreArithmeticLtPred64 j' → p j = y j') *
      ∏ j', (if IsCoreArithmeticLtPred64 j' < combinatoricsGraphDef_36 S then V (y j') else propIndicator (y j' = 0)) =
      ∏ j', (propIndicator (∀ j, core_arithmetic_eq_lem_62 S (IsCoreArithmeticLtPred64 j') = some j → p j = y j') *
        (if IsCoreArithmeticLtPred64 j' < combinatoricsGraphDef_36 S then V (y j') else propIndicator (y j' = 0))) := fun y => by
    rw [core_arithmetic_eq_lem_7614 (hQ y), ← prod_eq_lem_438 (fun j' => ∀ j, core_arithmetic_eq_lem_62 S (IsCoreArithmeticLtPred64 j') = some j → p j = y j'),
      ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun y _ => e1 y, sum_prod_eq_lem_138 (X := fun _ : J' => Y) (fun j' y => propIndicator (∀ j, core_arithmetic_eq_lem_62 S (IsCoreArithmeticLtPred64 j') = some j → p j = y) *
    (if IsCoreArithmeticLtPred64 j' < combinatoricsGraphDef_36 S then V y else propIndicator (y = 0)))]
  rw [← prod_eq_lem_548 (fun j' : J' => core_arithmetic_eq_lem_62 S (IsCoreArithmeticLtPred64 j')) (fun j => if S j then V (p j) else 1) ?_]
  · refine Finset.prod_congr rfl fun j' _ => ?_
    rcases hn : core_arithmetic_eq_lem_62 S (IsCoreArithmeticLtPred64 j') with _ | j
    · have hc : ¬ IsCoreArithmeticLtPred64 j' < combinatoricsGraphDef_36 S := not_lt.2 (core_arithmetic_iff_lem_598.1 hn)
      simp [hc, tensor_liouville_eq_lem_104]
    · obtain ⟨hj, e⟩ := core_arithmetic_iff_lem_410.1 hn
      have hc : IsCoreArithmeticLtPred64 j' < combinatoricsGraphDef_36 S := e ▸ abs_lt_lem_484 hj
      have hi : ∀ y, (∀ j₀, some j = some j₀ → p j₀ = y) ↔ p j = y := fun y => by simp
      simp only [hc, ↓reduceIte, hi, sum_eq_lem_2570, Option.elim, hj]
  · intro j hj
    have hS' : S j := by by_contra h; exact hj (by simp [h])
    obtain ⟨j', hj'⟩ := core_arithmetic_eq_lem_19492 ((abs_lt_lem_484 hS').trans_le hS)
    refine ⟨j', core_arithmetic_iff_lem_410.2 ⟨hS', hj'.symm⟩, fun i hi => core_arithmetic_exists_lem_450 ((core_arithmetic_iff_lem_410.1 hi).2.symm.trans hj'.symm)⟩

def coreArithmeticDef_414 (PolynomialRingsNs748 : (P ⊕ W₀ → F) → ConvexMeasureNs1494) (a : F) (p : P → F) (w : W₀ → F) : ConvexMeasureNs1494 :=
  if a = 1 then propIndicator (w = 0) else PolynomialRingsNs748 (Sum.elim p w)
def sumDef_250 (PolynomialRingsNs748 : (P ⊕ W₀ → F) → ConvexMeasureNs1494) (a : F) (p : P → F) (w : W₀ → F) : ConvexMeasureNs1494 :=
  if a = 1 then PolynomialRingsNs748 (Sum.elim p w) else propIndicator (p = 0 ∧ w = 0)

variable [Fintype P] [Fintype W₀] [Fintype W₁] [Fintype WittSubspaceNs754]

lemma sum_eq_lem_1292 (PolynomialRingsNs748 : (P ⊕ W₀ → F) → ConvexMeasureNs1494) {E : (W₀ → F) → ConvexMeasureNs1494} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, coreArithmeticDef_414 PolynomialRingsNs748 (propIndicator s) p w * E w = if s then 1 else ∑ w, PolynomialRingsNs748 (Sum.elim p w) * E w := by
  by_cases hs : s
  · simp [coreArithmeticDef_414, hs, sum_exists_lem_338, h]
  · simp [coreArithmeticDef_414, hs]
lemma sum_eq_zero_lem_72 (PolynomialRingsNs748 : (P ⊕ W₀ → F) → ConvexMeasureNs1494) {E : (W₀ → F) → ConvexMeasureNs1494} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, sumDef_250 PolynomialRingsNs748 (propIndicator s) p w * E w = if s then ∑ w, PolynomialRingsNs748 (Sum.elim p w) * E w else propIndicator (p = 0) := by
  by_cases hs : s
  · simp [sumDef_250, hs]
  · rw [core_arithmetic_eq_zero_lem_742 hs]
    simp only [sumDef_250, hs, zero_ne_one, ↓reduceIte, ← tensor_liouville_eq_zero_lem_10, mul_assoc]
    rw [← Finset.mul_sum, sum_exists_lem_338, h, mul_one]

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
  classical
  have h_exists_hyp_160 : ∀ (c : J → Bool ⊕ WittSubspaceNs754 → F) (c' : J' → Bool ⊕ WittSubspaceNs754 → F) (y : J' → P → F) (w : J → W₀ → F)
      (w' : J' → W₁ → F), core_arithmetic_eq_lem_23790 cd R₀ R₁ S p c c' y w w' = propIndicator (c = coreArithmeticDef_2368 cd S) * propIndicator (c' = IsCoreArithmeticLtPred2 cd S) *
      ((∏ j, coreArithmeticDef_414 R₀ (c j (.inl true)) (p j) (w j)) * ∏ j', sumDef_250 R₁ (c' j' (.inl true)) (y j') (w' j')) := by
    intro c c' y w w'
    have key : propIndicator (IsCoreArithmeticEqPred2074 cd c c') * propIndicator (∀ j, c j (.inl true) = 1 ↔ S j) = (propIndicator (c = coreArithmeticDef_2368 cd S) * propIndicator (c' = IsCoreArithmeticLtPred2 cd S) : ConvexMeasureNs1494) := by
      rw [tensor_liouville_eq_zero_lem_10, core_arithmetic_eq_lem_7614 (core_arithmetic_iff_lem_1026 c c'), ← tensor_liouville_eq_zero_lem_10]
    rw [core_arithmetic_eq_lem_23790, Finset.prod_mul_distrib, prod_eq_lem_438, ← key]
    ring
  rw [Finset.sum_eq_single (coreArithmeticDef_2368 cd S) (fun c _ hc => by simp [h_exists_hyp_160, hc]) (by simp),
    Finset.sum_eq_single (IsCoreArithmeticLtPred2 cd S) (fun c _ hc => by simp [h_exists_hyp_160, hc]) (by simp)]
  simp only [h_exists_hyp_160, core_arithmetic_eq_lem_7614 (core_arithmetic_iff_lem_660 hS hcd _ _), hp.eq_iff, core_arithmetic_eq_zero_lem_910, one_mul]
  simp only [coreArithmeticDef_2368, IsCoreArithmeticLtPred2, Sum.elim_inl, Bool.cond_true]
  calc _ = ∑ y : J' → P → F, propIndicator (∀ j j', S j → artinGaloisDef_56 S j = IsCoreArithmeticLtPred64 j' → p j = y j') *
          ((∏ j, ∑ x, coreArithmeticDef_414 R₀ (propIndicator (S j)) (p j) x * E₀ x) *
            ∏ j', ∑ x, sumDef_250 R₁ (propIndicator (IsCoreArithmeticLtPred64 j' < combinatoricsGraphDef_36 S)) (y j') x * E₁ x) := Finset.sum_congr rfl fun y _ => by
        rw [← sum_prod_eq_lem_138 (X := fun _ : J => W₀ → F) (fun j x => coreArithmeticDef_414 R₀ (propIndicator (S j)) (p j) x * E₀ x),
          ← sum_prod_eq_lem_138 (X := fun _ : J' => W₁ → F) (fun j' x => sumDef_250 R₁ (propIndicator (IsCoreArithmeticLtPred64 j' < combinatoricsGraphDef_36 S)) (y j') x * E₁ x),
          Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w' _ => ?_
        simp only [Finset.prod_mul_distrib]
        ring
    _ = (∑ y : J' → P → F, propIndicator (∀ j j', S j → artinGaloisDef_56 S j = IsCoreArithmeticLtPred64 j' → p j = y j') *
          ∏ j', (if IsCoreArithmeticLtPred64 j' < combinatoricsGraphDef_36 S then ∑ w, R₁ (Sum.elim (y j') w) * E₁ w else propIndicator (y j' = 0))) *
        ∏ j, (if S j then 1 else ∑ w, R₀ (Sum.elim (p j) w) * E₀ w) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [sum_eq_lem_1292 R₀ h₀, sum_eq_zero_lem_72 R₁ h₁]
      ring
    _ = _ := by
      have hs := prod_eq_zero_of_sum_lem_2 (J' := J') hS p (fun x => ∑ w, R₁ (Sum.elim x w) * E₁ w)
      rw [hs, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> simp

end CoreArithmeticNs1944
end
end PlacedTensorLiouville.PlaquetteModels

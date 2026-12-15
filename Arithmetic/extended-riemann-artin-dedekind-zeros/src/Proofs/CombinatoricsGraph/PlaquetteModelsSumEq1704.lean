module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticLtPart4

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
open CoreArithmeticNs214
variable [Val] {ι J J' R WittSubspaceNs754 P W₀ : Type} [Fintype J] [Fintype J'] [Fintype R] {T s w k i₀ σ : ℕ}

lemma sum_eq_lem_1704 {s : J → ℕ} {p : J → (ι → F) → Prop} (h : ∀ j, TensorLiouvilleNs122 (s j) fun x => propIndicator (p j x)) :
    TensorLiouvilleNs122 (∑ j, s j) fun x => propIndicator (∀ j, p j x) := by
  exact (TensorLiouvilleNs122.sum_prod_eq_lem_80 h).mono le_rfl fun x => prod_eq_lem_438 _

lemma sum_prod_eq_lem_58 {s : J → ℕ} {Θ : J → (BitHypercube T → ι → F) → ConvexMeasureNs1494} (h : ∀ j, TensorLiouvilleNs180 (s j) (Θ j)) :
    TensorLiouvilleNs180 (∑ j, s j) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, TensorLiouvilleNs180 (∑ j ∈ S, s j) fun x => ∏ j ∈ S, Θ j x := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact tensor_liouville_eq_lem_310 (matrixMatrixDef_14.loc (tensor_liouville_eq_lem_76 (s := 0))) (by simp) fun x => by simp
    | insert a S ha ih =>
      exact tensor_liouville_eq_lem_310 (matrixMatrixDef_14.mul (h a) ih) (by rw [Finset.sum_insert ha]) fun x => Finset.prod_insert ha
  exact key univ

lemma core_arithmetic_iff_lem_418 [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, LinearRecurrenceNs152 (a · j)) (ho : LinearRecurrenceNs152 o) :
    TensorLiouvilleNs122 (5 * card J + 1) fun x => propIndicator (o x = 1 ↔ ∃ j, a x j = 1) := by
  have H := TensorLiouvilleNs80.TensorLiouvilleStruct24 (card J) (a := fun _ _ => 0) (b := fun x i => a x ((Fintype.equivFin J).symm i))
    (ci := fun _ => 0) (co := o) (fun _ => Comp.LinearRecurrenceNs152.const 0) (fun i => ha _) (Comp.LinearRecurrenceNs152.const 0) ho
  refine tensor_liouville_eq_lem_960 H fun x => core_arithmetic_eq_lem_7614 (iff_congr Iff.rfl ?_)
  have z : ∀ {n} (b : Fin n → F), matrixDef_726 b = 0 ↔ b = fun _ => 0 := fun b => by
    rw [← inj_eq_lem_192.eq_iff, show matrixDef_726 (fun _ : Fin _ => (0 : F)) = 0 by simp [inj_sum_eq_lem_4]]
  rw [show matrixDef_726 (fun _ : Fin (card J) => (0 : F)) = 0 from (z _).2 rfl]
  simp only [zero_ne_one, and_false, or_false, Nat.pos_iff_ne_zero, ne_eq, z, funext_iff, not_forall]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨Fintype.equivFin J i, by simp [hi]⟩
  · rintro ⟨j, hj⟩; exact ⟨_, (core_arithmetic_eq_zero_lem_560 _).resolve_left hj⟩

lemma core_arithmetic_iff_lem_806 [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, LinearRecurrenceNs152 (a · j)) (ho : LinearRecurrenceNs152 o)
    (matrix_eq_zero_lem_168 : card J < 2 ^ w) : TensorLiouvilleNs122 (1006 * (card J + w + 1)) fun x => propIndicator (o x = 1 ↔ σ < wt (a x)) := by
  have hm : min σ (card J) < 2 ^ w := lt_of_le_of_lt (min_le_right _ _) matrix_eq_zero_lem_168
  have hW := core_arithmetic_eq_lem_22002 (ι := ι ⊕ Fin w) (J := J) (w := w) (a := fun y j => a (fun i => y (.inl i)) j)
    (o := fun y i => y (.inr i)) (fun j => (ha j).core_arithmetic_eq_lem_22754 _) (fun i => Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _)
  have hC := TensorLiouvilleNs80.TensorLiouvilleStruct24 w (ι := ι ⊕ Fin w) (a := fun _ => normDef_18 w (min σ (card J))) (b := fun y i => y (.inr i))
    (ci := fun _ => 0) (co := fun y => o fun i => y (.inl i)) (fun _ => Comp.LinearRecurrenceNs152.const _)
    (fun _ => Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _) (Comp.LinearRecurrenceNs152.const 0) (ho.core_arithmetic_eq_lem_22754 _)
  have H := card_eq_lem_180 (q := fun x => o x = 1 ↔ σ < wt (a x)) (tensor_liouville_eq_lem_780 hW hC) (fun x => normDef_18 w (wt (a x)))
    fun x b => by
      have hJx : wt (a x) ≤ card J := Finset.card_le_univ _
      have hw : wt (a x) < 2 ^ w := lt_of_le_of_lt hJx matrix_eq_zero_lem_168
      show (matrixDef_726 b = wt (a x) ∧ (o x = 1 ↔ matrixDef_726 (normDef_18 w (min σ (card J))) < matrixDef_726 b ∨
        matrixDef_726 (normDef_18 w (min σ (card J))) = matrixDef_726 b ∧ (0 : F) = 1)) ↔ _
      simp only [abs_le_lem_134 hm, zero_ne_one, and_false, or_false]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨core_arithmetic_eq_lem_9354 h1, h2.trans ?_⟩
        rw [h1]; omega
      · rintro ⟨rfl, h2⟩
        refine ⟨abs_le_lem_134 hw, h2.trans ?_⟩
        rw [abs_le_lem_134 hw]; omega
  exact tensor_liouville_eq_lem_548 H (by simp only [Fintype.card_fin]; omega)

def coreArithmeticDef_106 (i₀ : ℕ) (j : Fin k × Bool) : ℕ × Bool := (i₀ + j.1, j.2)
abbrev TensorLiouvilleUltraNs (convexMeasureDef_462 : R → Option (ℕ × Bool)) (j : ℕ × Bool) := {r // convexMeasureDef_462 r = some j}

variable {convexMeasureDef_462 : R → Option (ℕ × Bool)}
lemma sum_le_lem_1498 (κ : R → F) (j) : card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 κ j = wt fun r : TensorLiouvilleUltraNs convexMeasureDef_462 j => κ r := by
  simp only [card_le_of_mvpoly_poly_lem_20, wt, ← Fintype.card_subtype]
  exact (Fintype.card_congr
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun r => convexMeasureDef_462 r = some j) (fun r => κ r = 1))).symm
lemma card_le_of_sum_lem_6 : ∑ j : Fin k × Bool, card (TensorLiouvilleUltraNs convexMeasureDef_462 (coreArithmeticDef_106 i₀ j)) ≤ card R := by
  rw [← Fintype.card_sigma]
  refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
  rintro ⟨i, r, hr⟩ ⟨i', r', hr'⟩ (h : r = r')
  subst h
  have e : coreArithmeticDef_106 i₀ i = coreArithmeticDef_106 i₀ i' := Option.some_injective _ (hr.symm.trans hr')
  simp only [coreArithmeticDef_106, Prod.mk.injEq, add_right_inj] at e
  have hi : i = i' := Prod.ext (Fin.ext e.1) e.2
  subst hi; rfl
lemma core_arithmetic_eq_lem_4482 (hl : ∀ r j, convexMeasureDef_462 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (j : ℕ × Bool) :
    (∀ κ, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 κ j = 0) ∨ ∃ i : Fin k × Bool, coreArithmeticDef_106 i₀ i = j := by
  by_cases h : i₀ ≤ j.1 ∧ j.1 < i₀ + k
  · exact Or.inr ⟨(⟨j.1 - i₀, by omega⟩, j.2), Prod.ext (show i₀ + (j.1 - i₀) = j.1 by omega) rfl⟩
  · left; intro κ
    simp only [card_le_of_mvpoly_poly_lem_20, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro r - ⟨hr, -⟩
    exact h (hl r j hr)
lemma core_arithmetic_lt_lem_786 (hl : ∀ r j, convexMeasureDef_462 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : R → F) :
    ¬ CoreArithmeticNs3170 σ convexMeasureDef_462 κ ↔ ∃ i : Fin k × Bool, σ < card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 κ (coreArithmeticDef_106 i₀ i) := by
  simp only [CoreArithmeticNs3170, not_forall, not_le]
  constructor
  · rintro ⟨j, hj⟩
    rcases core_arithmetic_eq_lem_4482 hl j with h | ⟨i, rfl⟩
    · rw [h κ] at hj; exact absurd hj (Nat.not_lt_zero _)
    · exact ⟨i, hj⟩
  · rintro ⟨i, hi⟩; exact ⟨_, hi⟩
lemma sum_le_lem_348 (hl : ∀ r j, convexMeasureDef_462 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : J → R → F) :
    (∀ j, ∑ q, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ q) j ≤ σ) ↔ ∀ i : Fin k × Bool, ∑ q, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ q) (coreArithmeticDef_106 i₀ i) ≤ σ := by
  refine ⟨fun h i => h _, fun h j => ?_⟩
  rcases core_arithmetic_eq_lem_4482 hl j with h0 | ⟨i, rfl⟩
  · simp [h0]
  · exact h i

lemma core_arithmetic_le_of_sum_lem_40 {σ₁ N : ℕ} (hl : ∀ r j, convexMeasureDef_462 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (h : 2 * k * σ ≤ σ₁ * N)
    {κ : J → R → F} (hκ : ∀ j, ∑ q, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ q) j ≤ σ) : combinatoricsGraphDef_36 (fun q => ¬ CoreArithmeticNs3170 σ₁ convexMeasureDef_462 (κ q)) ≤ N := by
  have h1 : (σ₁ + 1) * combinatoricsGraphDef_36 (fun q => ¬ CoreArithmeticNs3170 σ₁ convexMeasureDef_462 (κ q)) ≤
      ∑ q, ∑ i : Fin k × Bool, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ q) (coreArithmeticDef_106 i₀ i) := by
    unfold combinatoricsGraphDef_36
    rw [mul_comm, ← smul_eq_mul]
    refine le_trans (Finset.card_nsmul_le_sum _ (fun q => ∑ i : Fin k × Bool, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ q) (coreArithmeticDef_106 i₀ i)) _
      fun q hq => ?_) (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    have hq' : ¬ CoreArithmeticNs3170 σ₁ convexMeasureDef_462 (κ q) := by simpa using hq
    obtain ⟨i, hi⟩ := (core_arithmetic_lt_lem_786 hl _).1 hq'
    exact le_trans hi (Finset.single_le_sum (f := fun i => card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ q) (coreArithmeticDef_106 i₀ i))
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  have h2 : ∑ q, ∑ i : Fin k × Bool, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ q) (coreArithmeticDef_106 i₀ i) ≤ 2 * k * σ := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ i : Fin k × Bool, σ := Finset.sum_le_sum fun i _ => hκ _
      _ = 2 * k * σ := by simp [mul_comm]
  by_contra H
  push Not at H
  nlinarith

lemma core_arithmetic_iff_lem_794 [Nonempty ι] (hl : ∀ r j, convexMeasureDef_462 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hR : card R < 2 ^ w)
    {κ : (ι → F) → R → F} {o : (ι → F) → F} (hκ : ∀ r, LinearRecurrenceNs152 (κ · r)) (ho : LinearRecurrenceNs152 o) :
    TensorLiouvilleNs122 (3000 * (card R + (k + 1) * (w + 1))) fun x => propIndicator (o x = 1 ↔ ¬ CoreArithmeticNs3170 σ convexMeasureDef_462 (κ x)) := by
  have H1 := sum_eq_lem_1704 (ι := ι ⊕ (Fin k × Bool)) fun i : Fin k × Bool =>
    core_arithmetic_iff_lem_806 (σ := σ) (J := TensorLiouvilleUltraNs convexMeasureDef_462 (coreArithmeticDef_106 i₀ i)) (w := w) (a := fun y r => κ (fun j => y (.inl j)) r.1)
      (o := fun y => y (.inr i)) (fun r => (hκ r.1).core_arithmetic_eq_lem_22754 _) (Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _)
      (lt_of_le_of_lt (Fintype.card_subtype_le _) hR)
  have H2 := core_arithmetic_iff_lem_418 (ι := ι ⊕ (Fin k × Bool)) (a := fun y i => y (.inr i)) (o := fun y => o fun j => y (.inl j))
    (fun i => Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _) (ho.core_arithmetic_eq_lem_22754 _)
  have H := card_eq_lem_180 (q := fun x => o x = 1 ↔ ¬ CoreArithmeticNs3170 σ convexMeasureDef_462 (κ x)) (tensor_liouville_eq_lem_780 H1 H2)
    (fun x i => propIndicator (σ < card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ x) (coreArithmeticDef_106 i₀ i))) fun x b => by
      show ((∀ i, b i = 1 ↔ σ < wt fun r : TensorLiouvilleUltraNs convexMeasureDef_462 (coreArithmeticDef_106 i₀ i) => κ x r) ∧ (o x = 1 ↔ ∃ i, b i = 1)) ↔ _
      simp only [← sum_le_lem_1498, core_arithmetic_lt_lem_786 hl, funext_iff, core_arithmetic_iff_lem_458]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2.trans (exists_congr h1)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2.trans (exists_congr h1).symm⟩
  refine tensor_liouville_eq_lem_548 H ?_
  have hs := card_le_of_sum_lem_6 (convexMeasureDef_462 := convexMeasureDef_462) (k := k) (i₀ := i₀)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  nlinarith

lemma sum_le_lem_1144 {Q : Type} [Fintype Q] (hl : ∀ r j, convexMeasureDef_462 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k)
    (hQ : card Q * card R ≤ 2 ^ T) {κ : (ι → F) → Q → R → F} (hκ : ∀ q r, LinearRecurrenceNs152 (κ · q r)) :
    TensorLiouvilleNs180 (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2)) fun x : BitHypercube T → ι → F =>
      propIndicator (∀ j, ∑ q : BitHypercube T × Q, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ (x q.1) q.2) j ≤ σ) := by
  have hb : ∀ i : Fin k × Bool, TensorLiouvilleNs180 (10 ^ 5 * (card (Q × TensorLiouvilleUltraNs convexMeasureDef_462 (coreArithmeticDef_106 i₀ i)) + (T + 1) ^ 2))
      fun x : BitHypercube T → ι → F => propIndicator (∑ g, wt (fun p : Q × TensorLiouvilleUltraNs convexMeasureDef_462 (coreArithmeticDef_106 i₀ i) => κ (x g) p.1 p.2.1) ≤ σ) :=
    fun i => by
      have hc : card (Q × TensorLiouvilleUltraNs convexMeasureDef_462 (coreArithmeticDef_106 i₀ i)) ≤ 2 ^ T := by
        rw [Fintype.card_prod]
        exact le_trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)) hQ
      exact sum_le_lem_810 (ι := ι) (T := T) (J := Q × TensorLiouvilleUltraNs convexMeasureDef_462 (coreArithmeticDef_106 i₀ i)) (a := fun x p => κ x p.1 p.2.1)
        (fun p => hκ _ _) σ hc
  have sum_eq_lem_694 : ∀ {A B : Type} [Fintype A] [Fintype B] (f : A → B → F),
      wt (fun p : A × B => f p.1 p.2) = ∑ a, wt (f a) := by
    intro A B _ _ f
    simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  refine tensor_liouville_eq_lem_310 (sum_prod_eq_lem_58 hb) ?_ fun x => ?_
  · have hs := card_le_of_sum_lem_6 (convexMeasureDef_462 := convexMeasureDef_462) (k := k) (i₀ := i₀)
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    nlinarith
  · rw [prod_eq_lem_438]
    refine core_arithmetic_eq_lem_7614 ((sum_le_lem_348 hl (fun q : BitHypercube T × Q => κ (x q.1) q.2)).trans (forall_congr' fun i => ?_))
    rw [Fintype.sum_prod_type]
    simp only [sum_le_lem_1498]
    exact iff_of_eq (congrArg (· ≤ σ) (Finset.sum_congr rfl fun g _ =>
      (sum_eq_lem_694 fun (q : Q) (r : TensorLiouvilleUltraNs convexMeasureDef_462 (coreArithmeticDef_106 i₀ i)) => κ (x g) q r).symm))

def tensorLiouvilleDef_16 (e : WittSubspaceNs754 ≃ Fin w) (n : ℕ) (t : WittSubspaceNs754) : F := normDef_18 w n (e t)
lemma core_arithmetic_iff_lem_926 (e : WittSubspaceNs754 ≃ Fin w) {n : ℕ} (h : n < 2 ^ w) (t : WittSubspaceNs754 → F) :
    t = tensorLiouvilleDef_16 e n ↔ matrixDef_726 (fun i => t (e.symm i)) = n := by
  constructor
  · rintro rfl
    simp only [tensorLiouvilleDef_16, Equiv.apply_symm_apply]
    exact abs_le_lem_134 h
  · intro ht
    funext t'
    simpa [tensorLiouvilleDef_16] using congrFun (core_arithmetic_eq_lem_9354 ht) (e t')
lemma abs_lt_lem_328 (e : WittSubspaceNs754 ≃ Fin w) {N : ℕ} (h : N ≤ 2 ^ w) : ∀ a < N, ∀ b < N, tensorLiouvilleDef_16 e a = tensorLiouvilleDef_16 e b → a = b := by
  intro a ha b hb hab
  have h1 := (core_arithmetic_iff_lem_926 e (lt_of_lt_of_le ha h) (tensorLiouvilleDef_16 e a)).1 rfl
  have h2 := (core_arithmetic_iff_lem_926 e (lt_of_lt_of_le hb h) (tensorLiouvilleDef_16 e a)).1 hab
  exact h1.symm.trans h2

lemma combinatorics_graph_eq_lem_2328 [Nonempty ι] [Fintype WittSubspaceNs754] (e : WittSubspaceNs754 ≃ Fin w) (matrix_eq_zero_lem_168 : card J < 2 ^ w) (hJ' : card J' ≤ 2 ^ w)
    {c : (ι → F) → J → Bool ⊕ WittSubspaceNs754 → F} {c' : (ι → F) → J' → Bool ⊕ WittSubspaceNs754 → F} (hc : ∀ j t, LinearRecurrenceNs152 (c · j t))
    (hc' : ∀ j t, LinearRecurrenceNs152 (c' · j t)) :
    TensorLiouvilleNs122 (10 * (card J + card J' + 1) * (w + 1)) fun x => propIndicator (IsCoreArithmeticEqPred2074 (tensorLiouvilleDef_16 e) (c x) (c' x)) := by
  have h_step_hyp_13734 : card WittSubspaceNs754 = w := by simpa using Fintype.card_congr e
  have Hc := tensor_liouville_eq_lem_648 (ι := ι ⊕ Fin (card J + 1) × Fin w) (J := J) (w := w)
    (act := fun y j => c (fun i => y (.inl i)) j (.inl true)) (r := fun y t k => y (.inr (t, k)))
    (fun j => (hc j _).core_arithmetic_eq_lem_22754 _) (fun t k => Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _)
  have Hn : ∀ j : J, TensorLiouvilleNs122 (1 + card WittSubspaceNs754) fun y : ι ⊕ Fin (card J + 1) × Fin w → F =>
      propIndicator (c (fun i => y (.inl i)) j (.inl false) = 0 ∧
        ∀ t, c (fun i => y (.inl i)) j (.inr t) = y (.inr (Fin.castSucc (Fintype.equivFin J j), e t))) :=
    fun j => tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_718 (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) => c (fun i => y (.inl i)) j (.inl false)) ((hc j _).core_arithmetic_eq_lem_22754 _)
        (Comp.LinearRecurrenceNs152.const 0) (Comp.LinearRecurrenceNs152.const 0) fun a _ _ => a = 0)
      (tensor_liouville_eq_lem_960 (core_arithmetic_eq_lem_4814 (K := WittSubspaceNs754) (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) t => c (fun i => y (.inl i)) j (.inr t))
        (g := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) t => y (.inr (Fin.castSucc (Fintype.equivFin J j), e t))) (fun t => (hc j _).core_arithmetic_eq_lem_22754 _)
        (fun t => Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _)) fun y => core_arithmetic_eq_lem_7614 funext_iff.symm)
  have CoreArithmeticNs1650 : ∀ j' : J', TensorLiouvilleNs122 (1 + (card WittSubspaceNs754 + (5 * w + 1))) fun y : ι ⊕ Fin (card J + 1) × Fin w → F =>
      propIndicator (c' (fun i => y (.inl i)) j' (.inl false) = 1 ∧
        (∀ t, c' (fun i => y (.inl i)) j' (.inr t) = normDef_18 w (IsCoreArithmeticLtPred64 j') (e t)) ∧
        (c' (fun i => y (.inl i)) j' (.inl true) = 1 ↔
          matrixDef_726 (normDef_18 w (IsCoreArithmeticLtPred64 j')) < matrixDef_726 (fun i => y (.inr (Fin.last _, i))) ∨
          matrixDef_726 (normDef_18 w (IsCoreArithmeticLtPred64 j')) = matrixDef_726 (fun i => y (.inr (Fin.last _, i))) ∧ (0 : F) = 1)) :=
    fun j' => tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_718 (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) => c' (fun i => y (.inl i)) j' (.inl false)) ((hc' j' _).core_arithmetic_eq_lem_22754 _)
        (Comp.LinearRecurrenceNs152.const 0) (Comp.LinearRecurrenceNs152.const 0) fun a _ _ => a = 1)
      (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_960 (core_arithmetic_eq_lem_4814 (K := WittSubspaceNs754) (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) t => c' (fun i => y (.inl i)) j' (.inr t))
          (g := fun _ t => normDef_18 w (IsCoreArithmeticLtPred64 j') (e t)) (fun t => (hc' j' _).core_arithmetic_eq_lem_22754 _) (fun t => Comp.LinearRecurrenceNs152.const _))
          fun y => core_arithmetic_eq_lem_7614 funext_iff.symm)
        (TensorLiouvilleNs80.TensorLiouvilleStruct24 w (a := fun _ => normDef_18 w (IsCoreArithmeticLtPred64 j')) (b := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) i => y (.inr (Fin.last _, i)))
          (ci := fun _ => 0) (co := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) => c' (fun i => y (.inl i)) j' (.inl true)) (fun _ => Comp.LinearRecurrenceNs152.const _)
          (fun _ => Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _) (Comp.LinearRecurrenceNs152.const 0) ((hc' j' _).core_arithmetic_eq_lem_22754 _)))
  have H := core_arithmetic_eq_lem_13424 (G := Fin (card J + 1)) (w := w)
    (v := fun x g => matrix_linear_le_lem_368 (fun j => c x j (.inl true) = 1) g)
    (fun x g => lt_of_le_of_lt (Finset.card_le_univ _) matrix_eq_zero_lem_168)
    (p := fun x n => (∀ j, c x j (.inl false) = 0 ∧
        ∀ t, c x j (.inr t) = normDef_18 w (n (Fin.castSucc (Fintype.equivFin J j))) (e t)) ∧
      ∀ j', c' x j' (.inl false) = 1 ∧ (∀ t, c' x j' (.inr t) = normDef_18 w (IsCoreArithmeticLtPred64 j') (e t)) ∧
        (c' x j' (.inl true) = 1 ↔ IsCoreArithmeticLtPred64 j' < n (Fin.last _)))
    Hc (tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_780 (card_eq_lem_458 Hn) (card_eq_lem_458 CoreArithmeticNs1650)) fun y => core_arithmetic_eq_lem_7614 ?_)
  · refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_960 H fun x => core_arithmetic_eq_lem_7614 ?_) ?_
    · have hrk : ∀ j, artinGaloisDef_56 (fun j => c x j (.inl true) = 1) j =
          matrix_linear_le_lem_368 (fun j => c x j (.inl true) = 1) (Fintype.equivFin J j) := fun j => rfl
      have core_arithmetic_mem_lem_832 : matrix_linear_le_lem_368 (fun j => c x j (.inl true) = 1) (card J) = combinatoricsGraphDef_36 fun j => c x j (.inl true) = 1 := by
        rw [abs_eq_lem_686]; unfold combinatoricsGraphDef_36; convert rfl
      simp only [IsCoreArithmeticEqPred2074, coreArithmeticDef_2368, IsCoreArithmeticLtPred2, funext_iff, Sum.forall, Bool.forall_bool, Sum.elim_inl, Sum.elim_inr,
        Bool.cond_true, Bool.cond_false, tensorLiouvilleDef_16, sum_prod_iff_lem, Fin.val_castSucc, Fin.val_last, core_arithmetic_mem_lem_832, core_arithmetic_iff_lem_458, hrk,
        forall_and, and_true]
      tauto
    · simp only [Fintype.card_fin, h_step_hyp_13734]
      nlinarith
  · have hb : ∀ g i, y (.inr (g, i)) = normDef_18 w (matrixDef_726 fun i => y (.inr (g, i))) i := fun g i => congrFun (core_arithmetic_eq_lem_9354 (a := fun i => y (.inr (g, i))) rfl) i
    have polynomial_rings_eq_lem_5442 : ∀ j' : J', IsCoreArithmeticLtPred64 j' < 2 ^ w := fun j' => lt_of_lt_of_le (core_arithmetic_lt_lem_204 j') hJ'
    simp only [abs_le_lem_134 (polynomial_rings_eq_lem_5442 _), zero_ne_one, and_false, or_false]
    simp only [← hb]

variable [Fintype P] [Fintype W₀] {PolynomialRingsNs748 : (P ⊕ W₀ → F) → ConvexMeasureNs1494} {a : (ι → F) → F} {p : (ι → F) → P → F}
  {y : (ι → F) → W₀ → F}
lemma core_arithmetic_eq_lem_5220 [Nonempty ι] (h : IsTensorLiouvilleEqPred58 s PolynomialRingsNs748) (ha : LinearRecurrenceNs152 a) (hp : ∀ i, LinearRecurrenceNs152 (p · i)) (hy : ∀ i, LinearRecurrenceNs152 (y · i)) :
    TensorLiouvilleNs122 (10 * card W₀ + 10 * s) fun x => coreArithmeticDef_414 PolynomialRingsNs748 (a x) (p x) (y x) := by
  have hl : ∀ i, LinearRecurrenceNs152 fun x => Sum.elim (p x) (y x) i := by
    rintro (i | i)
    exacts [hp i, hy i]
  exact tensor_liouville_eq_lem_960 (core_arithmetic_eq_lem_6644 ha (core_arithmetic_eq_lem_4814 hy fun _ => Comp.LinearRecurrenceNs152.const 0) ((TensorLiouvilleNs122.lift h).comp hl)) fun x => rfl
lemma core_arithmetic_eq_lem_23842 [Nonempty ι] (h : IsTensorLiouvilleEqPred58 s PolynomialRingsNs748) (ha : LinearRecurrenceNs152 a) (hp : ∀ i, LinearRecurrenceNs152 (p · i)) (hy : ∀ i, LinearRecurrenceNs152 (y · i)) :
    TensorLiouvilleNs122 (10 * s + 10 * (card P + card W₀)) fun x => sumDef_250 PolynomialRingsNs748 (a x) (p x) (y x) := by
  have hl : ∀ i, LinearRecurrenceNs152 fun x => Sum.elim (p x) (y x) i := by
    rintro (i | i)
    exacts [hp i, hy i]
  exact tensor_liouville_eq_lem_960 (core_arithmetic_eq_lem_6644 ha ((TensorLiouvilleNs122.lift h).comp hl)
    (tensor_liouville_eq_lem_780 (core_arithmetic_eq_lem_4814 hp fun _ => Comp.LinearRecurrenceNs152.const 0) (core_arithmetic_eq_lem_4814 hy fun _ => Comp.LinearRecurrenceNs152.const 0))) fun x => rfl

end CoreArithmeticNs1944
end
end PlacedTensorLiouville.PlaquetteModels

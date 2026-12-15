module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticLtPart2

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
    TensorLiouvilleNs122 (∑ j, s j) fun x => propIndicator (∀ j, p j x) := tensor_liouville_eq_lem_960 (TensorLiouvilleNs122.sum_prod_eq_lem_80 h) fun _ => (prod_eq_lem_438 _).symm

lemma sum_prod_eq_lem_58 {s : J → ℕ} {Θ : J → (BitHypercube T → ι → F) → ConvexMeasureNs1494} (h : ∀ j, TensorLiouvilleNs180 (s j) (Θ j)) :
    TensorLiouvilleNs180 (∑ j, s j) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, TensorLiouvilleNs180 (∑ j ∈ S, s j) fun x => ∏ j ∈ S, Θ j x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact tensor_liouville_eq_lem_310 (matrixMatrixDef_14.loc (tensor_liouville_eq_lem_76 (s := 0))) (by simp) fun _ => by simp
    | insert j S hj ih => exact tensor_liouville_eq_lem_310 (matrixMatrixDef_14.mul (h j) ih) (by simp [hj]) fun _ => prod_insert hj
  exact key univ

lemma core_arithmetic_iff_lem_418 [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, LinearRecurrenceNs152 (a · j)) (ho : LinearRecurrenceNs152 o) :
    TensorLiouvilleNs122 (5 * card J + 1) fun x => propIndicator (o x = 1 ↔ ∃ j, a x j = 1) := by
  let e := (Fintype.equivFin J).symm
  refine tensor_liouville_eq_lem_960 (PlaquetteModels.TensorLiouvilleNs80.TensorLiouvilleStruct24 (card J) (a := fun _ => 0) (fun _ => LinearRecurrenceNs152.const _) (fun i => ha (e i)) (LinearRecurrenceNs152.const 0) ho)
    fun x => core_arithmetic_eq_lem_7614 (iff_congr Iff.rfl ?_)
  have z : matrixDef_726 (0 : Fin (card J) → F) = 0 := by simp [inj_sum_eq_lem_4]
  simp only [zero_ne_one, and_false, or_false, z, pos_iff_ne_zero]
  rw [← z, inj_eq_lem_192.ne_iff, Function.ne_iff, e.surjective.exists]
  exact exists_congr fun i => by rcases core_arithmetic_eq_zero_lem_560 (a x (e i)) with h | h <;> simp [h]

lemma core_arithmetic_iff_lem_806 [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, LinearRecurrenceNs152 (a · j)) (ho : LinearRecurrenceNs152 o)
    (matrix_eq_zero_lem_168 : card J < 2 ^ w) : TensorLiouvilleNs122 (1006 * (card J + w + 1)) fun x => propIndicator (o x = 1 ↔ σ < wt (a x)) := by
  have le : ∀ x, wt (a x) ≤ card J := fun x => card_le_univ _
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (B := Fin w) (tensor_liouville_eq_lem_780 (core_arithmetic_eq_lem_22002 (fun j => (ha j).core_arithmetic_eq_lem_22754 Sum.inl) fun i => LinearRecurrenceNs152.polynomialRingsDef_42 (.inr i))
    (PlaquetteModels.TensorLiouvilleNs80.TensorLiouvilleStruct24 w (fun i => LinearRecurrenceNs152.const (normDef_18 w (min σ (card J)) i)) (fun i => LinearRecurrenceNs152.polynomialRingsDef_42 (.inr i)) (LinearRecurrenceNs152.const 0)
      (ho.core_arithmetic_eq_lem_22754 Sum.inl))) (fun x => normDef_18 w (wt (a x))) fun x u => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false,
    abs_le_lem_134 ((min_le_right σ _).trans_lt matrix_eq_zero_lem_168)]
  have e : matrixDef_726 u = wt (a x) ↔ u = normDef_18 w (wt (a x)) := ⟨core_arithmetic_eq_lem_9354, fun h => h ▸ abs_le_lem_134 ((le x).trans_lt matrix_eq_zero_lem_168)⟩
  rw [← e]
  refine and_congr_right fun h => iff_congr Iff.rfl ?_
  have h' : matrixDef_726 u = wt (a x) := h
  have := le x
  change min σ (card J) < matrixDef_726 u ↔ σ < wt (a x)
  omega

def coreArithmeticDef_106 (i₀ : ℕ) (j : Fin k × Bool) : ℕ × Bool := (i₀ + j.1, j.2)
abbrev TensorLiouvilleUltraNs (convexMeasureDef_462 : R → Option (ℕ × Bool)) (j : ℕ × Bool) := {r // convexMeasureDef_462 r = some j}

variable {convexMeasureDef_462 : R → Option (ℕ × Bool)}
lemma sum_le_lem_1498 (κ : R → F) (j) : card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 κ j = wt fun r : TensorLiouvilleUltraNs convexMeasureDef_462 j => κ r := by
  rw [card_le_of_mvpoly_poly_lem_20, wt]
  exact (card_bij (fun r _ => r.1) (fun r h => by simpa [r.2] using h) (fun _ _ _ _ => Subtype.ext)
    fun r h => by simpa [and_comm] using h).symm
lemma card_le_of_sum_lem_6 : ∑ j : Fin k × Bool, card (TensorLiouvilleUltraNs convexMeasureDef_462 (coreArithmeticDef_106 i₀ j)) ≤ card R := by
  rw [← Fintype.card_sigma]
  refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
  rintro ⟨j, r, h⟩ ⟨j', r', h'⟩ (rfl : r = r')
  have e := Option.some.inj (h.symm.trans h')
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain rfl : j = j' := Prod.ext (Fin.ext (Nat.add_left_cancel e1)) e2
  rfl
lemma core_arithmetic_eq_lem_4482 (hl : ∀ r j, convexMeasureDef_462 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (j : ℕ × Bool) :
    (∀ κ, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 κ j = 0) ∨ ∃ i : Fin k × Bool, coreArithmeticDef_106 i₀ i = j := by
  by_cases h : ∃ r, convexMeasureDef_462 r = some j
  · obtain ⟨r, h⟩ := h
    have := hl r j h
    exact .inr ⟨(⟨j.1 - i₀, by omega⟩, j.2), Prod.ext (by simp only [coreArithmeticDef_106]; omega) rfl⟩
  · exact .inl fun κ => card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ q => h ⟨r, q.1⟩)
lemma core_arithmetic_lt_lem_786 (hl : ∀ r j, convexMeasureDef_462 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : R → F) :
    ¬ CoreArithmeticNs3170 σ convexMeasureDef_462 κ ↔ ∃ i : Fin k × Bool, σ < card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 κ (coreArithmeticDef_106 i₀ i) := by
  simp only [CoreArithmeticNs3170, not_forall, not_le]
  refine ⟨fun ⟨j, h⟩ => ?_, fun ⟨i, h⟩ => ⟨_, h⟩⟩
  obtain e | ⟨i, rfl⟩ := core_arithmetic_eq_lem_4482 hl j
  exacts [absurd h (by simp [e]), ⟨i, h⟩]
lemma sum_le_lem_348 (hl : ∀ r j, convexMeasureDef_462 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : J → R → F) :
    (∀ j, ∑ q, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ q) j ≤ σ) ↔ ∀ i : Fin k × Bool, ∑ q, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ q) (coreArithmeticDef_106 i₀ i) ≤ σ := by
  refine ⟨fun h i => h _, fun h j => ?_⟩
  obtain e | ⟨i, rfl⟩ := core_arithmetic_eq_lem_4482 hl j
  exacts [by simp [e], h i]

lemma core_arithmetic_le_of_sum_lem_40 {σ₁ N : ℕ} (hl : ∀ r j, convexMeasureDef_462 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (h : 2 * k * σ ≤ σ₁ * N)
    {κ : J → R → F} (hκ : ∀ j, ∑ q, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ q) j ≤ σ) : combinatoricsGraphDef_36 (fun q => ¬ CoreArithmeticNs3170 σ₁ convexMeasureDef_462 (κ q)) ≤ N := by
  refine Nat.le_of_mul_le_mul_left (c := σ₁ + 1) ?_ σ₁.succ_pos
  calc (σ₁ + 1) * combinatoricsGraphDef_36 (fun q => ¬ CoreArithmeticNs3170 σ₁ convexMeasureDef_462 (κ q))
      ≤ ∑ q, ∑ i : Fin k × Bool, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ q) (coreArithmeticDef_106 i₀ i) := by
        rw [combinatoricsGraphDef_36, card_filter, mul_sum]
        refine sum_le_sum fun q _ => ?_
        split_ifs with a
        · simp
        · obtain ⟨i, hi⟩ := (core_arithmetic_lt_lem_786 hl _).1 a
          exact (mul_one _).le.trans (hi.succ_le.trans
            (single_le_sum (f := fun i => card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ q) (coreArithmeticDef_106 i₀ i)) (fun _ _ => zero_le) (mem_univ i)))
    _ ≤ ∑ i : Fin k × Bool, σ := by rw [sum_comm]; exact sum_le_sum fun i _ => hκ _
    _ ≤ (σ₁ + 1) * N := by simp; nlinarith

lemma core_arithmetic_iff_lem_794 [Nonempty ι] (hl : ∀ r j, convexMeasureDef_462 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hR : card R < 2 ^ w)
    {κ : (ι → F) → R → F} {o : (ι → F) → F} (hκ : ∀ r, LinearRecurrenceNs152 (κ · r)) (ho : LinearRecurrenceNs152 o) :
    TensorLiouvilleNs122 (3000 * (card R + (k + 1) * (w + 1))) fun x => propIndicator (o x = 1 ↔ ¬ CoreArithmeticNs3170 σ convexMeasureDef_462 (κ x)) := by
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (B := Fin k × Bool) (tensor_liouville_eq_lem_780 (sum_eq_lem_1704 fun i => core_arithmetic_iff_lem_806 (σ := σ)
    (fun r : TensorLiouvilleUltraNs convexMeasureDef_462 (coreArithmeticDef_106 i₀ i) => (hκ r).core_arithmetic_eq_lem_22754 Sum.inl) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr i)) ((Fintype.card_subtype_le _).trans_lt hR))
    (core_arithmetic_iff_lem_418 (fun i => LinearRecurrenceNs152.polynomialRingsDef_42 (.inr i)) (ho.core_arithmetic_eq_lem_22754 Sum.inl))) (fun x i => propIndicator (σ < card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ x) (coreArithmeticDef_106 i₀ i)))
    fun x u => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← sum_le_lem_1498, funext_iff, core_arithmetic_iff_lem_458, core_arithmetic_lt_lem_786 hl]
    exact and_congr_right fun h => by simp only [h]
  · have := card_le_of_sum_lem_6 (convexMeasureDef_462 := convexMeasureDef_462) (k := k) (i₀ := i₀)
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    nlinarith [Nat.zero_le (k * w)]

lemma sum_le_lem_1144 {Q : Type} [Fintype Q] (hl : ∀ r j, convexMeasureDef_462 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k)
    (hQ : card Q * card R ≤ 2 ^ T) {κ : (ι → F) → Q → R → F} (hκ : ∀ q r, LinearRecurrenceNs152 (κ · q r)) :
    TensorLiouvilleNs180 (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2)) fun x : BitHypercube T → ι → F =>
      propIndicator (∀ j, ∑ q : BitHypercube T × Q, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ (x q.1) q.2) j ≤ σ) := by
  refine tensor_liouville_eq_lem_310 (sum_prod_eq_lem_58 fun i : Fin k × Bool => sum_le_lem_810 (J := Q × TensorLiouvilleUltraNs convexMeasureDef_462 (coreArithmeticDef_106 i₀ i))
    (fun p => hκ p.1 p.2) σ ?_) ?_ fun x => ?_
  · rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)).trans hQ
  · have := Nat.mul_le_mul_left (card Q) (card_le_of_sum_lem_6 (convexMeasureDef_462 := convexMeasureDef_462) (k := k) (i₀ := i₀))
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    nlinarith
  · rw [prod_eq_lem_438, sum_le_lem_348 hl]
    simp only [sum_le_lem_1498, wt, card_filter, Fintype.sum_prod_type]

def tensorLiouvilleDef_16 (e : WittSubspaceNs754 ≃ Fin w) (n : ℕ) (t : WittSubspaceNs754) : F := normDef_18 w n (e t)
lemma core_arithmetic_iff_lem_926 (e : WittSubspaceNs754 ≃ Fin w) {n : ℕ} (h : n < 2 ^ w) (t : WittSubspaceNs754 → F) :
    t = tensorLiouvilleDef_16 e n ↔ matrixDef_726 (fun i => t (e.symm i)) = n := by
  refine ⟨fun q => by simpa [q, tensorLiouvilleDef_16] using abs_le_lem_134 h, fun q => funext fun i => ?_⟩
  simpa [tensorLiouvilleDef_16] using congrFun (core_arithmetic_eq_lem_9354 q) (e i)
lemma abs_lt_lem_328 (e : WittSubspaceNs754 ≃ Fin w) {N : ℕ} (h : N ≤ 2 ^ w) : ∀ a < N, ∀ b < N, tensorLiouvilleDef_16 e a = tensorLiouvilleDef_16 e b → a = b :=
  fun a ha b hb q => ((core_arithmetic_iff_lem_926 e (ha.trans_le h) _).1 rfl).symm.trans ((core_arithmetic_iff_lem_926 e (hb.trans_le h) _).1 q)

lemma combinatorics_graph_eq_lem_2328 [Nonempty ι] [Fintype WittSubspaceNs754] (e : WittSubspaceNs754 ≃ Fin w) (matrix_eq_zero_lem_168 : card J < 2 ^ w) (hJ' : card J' ≤ 2 ^ w)
    {c : (ι → F) → J → Bool ⊕ WittSubspaceNs754 → F} {c' : (ι → F) → J' → Bool ⊕ WittSubspaceNs754 → F} (hc : ∀ j t, LinearRecurrenceNs152 (c · j t))
    (hc' : ∀ j t, LinearRecurrenceNs152 (c' · j t)) :
    TensorLiouvilleNs122 (10 * (card J + card J' + 1) * (w + 1)) fun x => propIndicator (IsCoreArithmeticEqPred2074 (tensorLiouvilleDef_16 e) (c x) (c' x)) := by
  have lt : ∀ (S : J → Prop) t, matrix_linear_le_lem_368 S t < 2 ^ w := fun S t => (card_le_univ _).trans_lt matrix_eq_zero_lem_168
  have v : ∀ t, LinearRecurrenceNs152 fun x : ι ⊕ Fin (card J + 1) × Fin w → F => x (.inr t) := fun t => LinearRecurrenceNs152.polynomialRingsDef_42 _
  refine (core_arithmetic_eq_lem_13424 (G := Fin (card J + 1)) (v := fun x g => matrix_linear_le_lem_368 (c x · (.inl true) = 1) g) (fun x g => lt _ _)
    (p := fun x n => (∀ j, c x j (.inl false) = 0 ∧
        matrixDef_726 (fun i => c x j (.inr (e.symm i))) = n (Fintype.equivFin J j).castSucc) ∧
      ∀ j, (c' x j (.inl false) = 1 ∧ (fun t => c' x j (.inr t)) = tensorLiouvilleDef_16 e (IsCoreArithmeticLtPred64 j)) ∧
        (c' x j (.inl true) = 1 ↔ IsCoreArithmeticLtPred64 j < n (.last _)))
    (tensor_liouville_eq_lem_648 (fun j => (hc j _).core_arithmetic_eq_lem_22754 Sum.inl) fun t i => v (t, i))
    (tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_780
      (card_eq_lem_458 fun j => tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_718 ((hc j (.inl false)).core_arithmetic_eq_lem_22754 Sum.inl) (.const 0) (.const 0) fun a _ _ => a = 0)
        (core_arithmetic_eq_lem_4814 (fun i => (hc j (.inr (e.symm i))).core_arithmetic_eq_lem_22754 Sum.inl) fun i => v ((Fintype.equivFin J j).castSucc, i)))
      (card_eq_lem_458 fun j => tensor_liouville_eq_lem_780
        (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_718 ((hc' j (.inl false)).core_arithmetic_eq_lem_22754 Sum.inl) (.const 0) (.const 0) fun a _ _ => a = 1)
          (core_arithmetic_eq_lem_4814 (fun t => (hc' j (.inr t)).core_arithmetic_eq_lem_22754 Sum.inl) fun t => .const (tensorLiouvilleDef_16 e (IsCoreArithmeticLtPred64 j) t)))
        (PlaquetteModels.TensorLiouvilleNs80.TensorLiouvilleStruct24 w (fun i => .const (normDef_18 w (IsCoreArithmeticLtPred64 j) i)) (fun i => v (.last _, i)) (.const 0)
          ((hc' j (.inl true)).core_arithmetic_eq_lem_22754 Sum.inl)))) fun x => ?_)).mono ?_ fun x => core_arithmetic_eq_lem_7614 ?_
  · simp only [inj_eq_lem_192.eq_iff, zero_ne_one, and_false, or_false, abs_le_lem_134 ((core_arithmetic_lt_lem_204 _).trans_le hJ')]
  · simp only [Fintype.card_fin, Fintype.card_congr e]
    nlinarith [Nat.zero_le (card J * w), Nat.zero_le (card J' * w)]
  · have e1 : ∀ (S : J → Prop) j, matrix_linear_le_lem_368 S (Fintype.equivFin J j).castSucc = artinGaloisDef_56 S j := fun _ _ => rfl
    have e2 : ∀ S : J → Prop, matrix_linear_le_lem_368 S (Fin.last (card J)) = combinatoricsGraphDef_36 S := abs_eq_lem_686
    have schemes_curves_lt_lem_130 : ∀ (S : J → Prop) j, artinGaloisDef_56 S j < 2 ^ w := fun S j => lt S (Fintype.equivFin J j)
    simp only [e1, e2, ← fun S j => core_arithmetic_iff_lem_926 e (schemes_curves_lt_lem_130 S j) fun t => c x j (.inr t)]
    simp only [IsCoreArithmeticEqPred2074, funext_iff, coreArithmeticDef_2368, IsCoreArithmeticLtPred2, Sum.forall, Bool.forall_bool, Sum.elim_inl, Sum.elim_inr, cond, sum_prod_iff_lem,
      and_true, core_arithmetic_iff_lem_458]
    exact and_congr Iff.rfl (forall_congr' fun j => by tauto)

variable [Fintype P] [Fintype W₀] {PolynomialRingsNs748 : (P ⊕ W₀ → F) → ConvexMeasureNs1494} {a : (ι → F) → F} {p : (ι → F) → P → F}
  {y : (ι → F) → W₀ → F}
lemma core_arithmetic_eq_lem_5220 [Nonempty ι] (h : IsTensorLiouvilleEqPred58 s PolynomialRingsNs748) (ha : LinearRecurrenceNs152 a) (hp : ∀ i, LinearRecurrenceNs152 (p · i)) (hy : ∀ i, LinearRecurrenceNs152 (y · i)) :
    TensorLiouvilleNs122 (10 * card W₀ + 10 * s) fun x => coreArithmeticDef_414 PolynomialRingsNs748 (a x) (p x) (y x) :=
  core_arithmetic_eq_lem_6644 ha (core_arithmetic_eq_lem_4814 hy fun _ => .const 0) ((TensorLiouvilleNs122.lift h).comp (g := fun x => Sum.elim (p x) (y x)) (Sum.rec hp hy))
lemma core_arithmetic_eq_lem_23842 [Nonempty ι] (h : IsTensorLiouvilleEqPred58 s PolynomialRingsNs748) (ha : LinearRecurrenceNs152 a) (hp : ∀ i, LinearRecurrenceNs152 (p · i)) (hy : ∀ i, LinearRecurrenceNs152 (y · i)) :
    TensorLiouvilleNs122 (10 * s + 10 * (card P + card W₀)) fun x => sumDef_250 PolynomialRingsNs748 (a x) (p x) (y x) :=
  core_arithmetic_eq_lem_6644 ha ((TensorLiouvilleNs122.lift h).comp (g := fun x => Sum.elim (p x) (y x)) (Sum.rec hp hy))
    (tensor_liouville_eq_lem_780 (core_arithmetic_eq_lem_4814 hp fun _ => .const 0) (core_arithmetic_eq_lem_4814 hy fun _ => .const 0))

end CoreArithmeticNs1944
end
end PlacedTensorLiouville.PlaquetteModels

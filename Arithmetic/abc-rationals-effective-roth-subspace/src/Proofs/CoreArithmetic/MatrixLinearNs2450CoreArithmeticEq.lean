module

public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.MatrixLinearNs2450
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι : Type} {T s s' : ℕ}

lemma core_arithmetic_eq_lem_25108 {B : Type} [Fintype B] {p : (BitHypercube T → ι ⊕ B → F) → Prop} {q : (BitHypercube T → ι → F) → Prop}
    (h : TensorLiouvilleNs180 s fun x => propIndicator (p x)) (f : (BitHypercube T → ι → F) → BitHypercube T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : TensorLiouvilleNs180 (card B + s) fun x => propIndicator (q x) :=
  tensor_liouville_eq_lem_310 (tensor_liouville_eq_of_sum_lem_2 h) le_rfl fun x => (PlaquetteModels.TensorLiouvilleNs80.sum_eq_lem_2570 _ (e x)).symm

lemma core_arithmetic_eq_lem_25764 {p q : (BitHypercube T → ι → F) → Prop} (h : TensorLiouvilleNs180 s fun x => propIndicator (p x)) (h' : TensorLiouvilleNs180 s' fun x => propIndicator (q x)) :
    TensorLiouvilleNs180 (s + s') fun x => propIndicator (p x ∧ q x) :=
  tensor_liouville_eq_lem_310 (matrix_eq_lem_692 h h') le_rfl fun _ => prod_eq_lem_524 _ _

lemma prod_eq_lem_132 {J : Type} [Fintype J] {Θ : J → (BitHypercube T → ι → F) → ConvexMeasureNs1494} (h : ∀ j, TensorLiouvilleNs180 s (Θ j)) :
    TensorLiouvilleNs180 (card J * s) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, TensorLiouvilleNs180 (#S * s) fun x => ∏ j ∈ S, Θ j x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact tensor_liouville_eq_lem_310 (matrixMatrixDef_14.loc (tensor_liouville_eq_lem_76 (s := 0))) (by simp) fun _ => by simp
    | insert j S hj ih =>
      exact tensor_liouville_eq_lem_310 (matrix_eq_lem_692 (h j) ih) (by rw [card_insert_of_notMem hj]; linarith) fun _ => prod_insert hj
  exact key univ

lemma core_arithmetic_eq_lem_20752 {J : Type} [Fintype J] {p : J → (BitHypercube T → ι → F) → Prop} (h : ∀ j, TensorLiouvilleNs180 s fun x => propIndicator (p j x)) :
    TensorLiouvilleNs180 (card J * s) fun x => propIndicator (∀ j, p j x) :=
  tensor_liouville_eq_lem_310 (prod_eq_lem_132 h) le_rfl fun _ => sum_prod_iff_lem_12 _

lemma core_arithmetic_eq_lem_23936 {p : (ι → F) → Prop} (h : TensorLiouvilleNs122 s fun x => propIndicator (p x)) :
    TensorLiouvilleNs180 s fun x : BitHypercube T → ι → F => propIndicator (∀ g, p (x g)) :=
  tensor_liouville_eq_lem_310 (matrixMatrixDef_14.loc h) le_rfl fun _ => sum_prod_iff_lem_12 _

lemma core_arithmetic_eq_lem_10770 {p : (BitHypercube T × ι → F) → Prop} (h : TensorLiouvilleNs122 s fun x => propIndicator (p x)) :
    TensorLiouvilleNs180 s fun x : BitHypercube T → ι → F => propIndicator (∀ g, p fun q => x (g + q.1) q.2) :=
  tensor_liouville_eq_lem_310 (prod_eq_lem_326 h) le_rfl fun _ => sum_prod_iff_lem_12 _

def sumDef_362 (f : BitHypercube T → ℕ) (S : Finset (Fin T)) (g : BitHypercube T) : ℕ :=
  ∑ U ∈ S.powerset, f (g + ∑ i ∈ U, Pi.single i 1)

omit [Val] in
lemma core_arithmetic_eq_lem_10104 (f : BitHypercube T → ℕ) (g : BitHypercube T) : sumDef_362 f ∅ g = f g := by simp [sumDef_362]

omit [Val] in
lemma core_arithmetic_eq_lem_9498 (f : BitHypercube T → ℕ) {S : Finset (Fin T)} {i : Fin T} (hi : i ∉ S) (g : BitHypercube T) :
    sumDef_362 f (insert i S) g = sumDef_362 f S g + sumDef_362 f S (g + Pi.single i 1) := by
  rw [sumDef_362, sum_powerset_insert hi]
  refine congrArg _ (sum_congr rfl fun U hU => ?_)
  rw [sum_insert fun h => hi (mem_powerset.1 hU h), add_assoc]

omit [Val] in
lemma sum_mem_lem_1800 (f : BitHypercube T → ℕ) (g : BitHypercube T) : sumDef_362 f univ g = ∑ g', f g' := by
  have val : ∀ (U : Finset (Fin T)) (k : Fin T), (∑ i ∈ U, Pi.single i 1 : BitHypercube T) k = if k ∈ U then 1 else 0 :=
    fun U k => by simp [Finset.sum_apply, Pi.single_apply]
  have inj : Function.Injective fun U : Finset (Fin T) => g + ∑ i ∈ U, Pi.single i 1 := fun U U' h => by
    ext k
    have := congrFun (add_left_cancel h) k
    rw [val, val] at this
    by_cases h1 : k ∈ U <;> by_cases h2 : k ∈ U' <;> simp_all
  rw [sumDef_362, powerset_univ]
  exact ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by simp⟩).sum_comp f

lemma core_arithmetic_eq_lem_3848 {w : ℕ} (S : Finset (Fin T)) : ∀ {ι : Type} [Nonempty ι] {a o : (ι → F) → Fin w → F},
    (∀ i, LinearRecurrenceNs152 (a · i)) → (∀ i, LinearRecurrenceNs152 (o · i)) → TensorLiouvilleNs180 (#S * (7 * w + 1) + w) fun x : BitHypercube T → ι → F =>
      propIndicator (∀ g, matrixDef_726 (o (x g)) = sumDef_362 (fun g => matrixDef_726 (a (x g))) S g) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine tensor_liouville_eq_lem_310 (core_arithmetic_eq_lem_23936 (core_arithmetic_eq_lem_4814 ho ha)) (by simp) fun x => core_arithmetic_eq_lem_7614 ?_
    simp only [core_arithmetic_eq_lem_10104, inj_eq_lem_192.eq_iff]
  | insert i S hi ih =>
    intro ι _ a o ha ho
    have add := TensorLiouvilleStruct14 w (ι := BitHypercube T × (ι ⊕ Fin w)) (a := fun x k => x (0, .inr k))
      (b := fun x k => x (Pi.single i 1, .inr k)) (c := fun x => o fun j => x (0, .inl j))
      (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun k => (ho k).core_arithmetic_eq_lem_22754 fun j => ((0 : BitHypercube T), Sum.inl j)) (LinearRecurrenceNs152.const 0)
    refine tensor_liouville_eq_lem_310 (core_arithmetic_eq_lem_25108 (core_arithmetic_eq_lem_25764 (ih (a := fun x => a fun j => x (.inl j)) (o := fun x k => x (.inr k))
      (fun k => (ha k).core_arithmetic_eq_lem_22754 Sum.inl) fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (core_arithmetic_eq_lem_10770 add))
      (fun x g => normDef_18 w (sumDef_362 (fun g => matrixDef_726 (a (x g))) S g)) fun x b => ?_) ?_ fun _ => rfl
    · simp only [Sum.elim_inl, Sum.elim_inr, add_zero, ZMod.val_zero, core_arithmetic_eq_lem_9498 _ hi]
      refine ⟨fun h => ⟨funext fun g => core_arithmetic_eq_lem_9354 (h.1 g), fun g => by rw [h.2, h.1, h.1]⟩, fun h => ?_⟩
      have hb : ∀ g, matrixDef_726 (b g) = sumDef_362 (fun g => matrixDef_726 (a (x g))) S g := fun g => by
        have := sum_lt_lem_102 (o (x g))
        rw [h.1]; exact abs_le_lem_134 (by rw [h.2] at this; omega)
      exact ⟨hb, fun g => by rw [h.2, ← hb, ← hb]⟩
    · rw [card_insert_of_notMem hi, Fintype.card_fin]; linarith

lemma sum_eq_lem_356 [Nonempty ι] {w : ℕ} {a o : (ι → F) → Fin w → F} (ha : ∀ i, LinearRecurrenceNs152 (a · i)) (ho : ∀ i, LinearRecurrenceNs152 (o · i)) :
    TensorLiouvilleNs180 (T * (7 * w + 1) + w) fun x : BitHypercube T → ι → F => propIndicator (∀ g, matrixDef_726 (o (x g)) = ∑ g', matrixDef_726 (a (x g'))) :=
  tensor_liouville_eq_lem_310 (core_arithmetic_eq_lem_3848 univ ha ho) (by simp) fun x => by simp only [sum_mem_lem_1800]

variable {C : Type} [Fintype C] {r v w : ℕ}

omit [Val] in
lemma sum_le_lem_464 (vr : C → Fin r) (n : C → ℕ) (j : Fin r) :
    ∑ k : {k // k ≤ j}, ∑ c : {c // vr c = k.1}, n c = ∑ c with vr c ≤ j, n c := by
  rw [← sum_fiberwise_of_maps_to (t := univ.filter (· ≤ j)) (g := vr) (by simp),
    sum_subtype (p := (· ≤ j)) _ (by simp)]
  refine sum_congr rfl fun k _ => (sum_subtype _ (fun c => ?_) _).symm
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ k.2, h⟩⟩

lemma sum_eq_lem_808 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, LinearRecurrenceNs152 (y · c i)) (ho : ∀ k i, LinearRecurrenceNs152 (o · k i)) : TensorLiouvilleNs122 (1000 * (card C * (v + 1) + r * (w + 1))) fun x =>
      propIndicator (∀ k, matrixDef_726 (o x k) = ∑ c : {c // vr c = k}, matrixDef_726 (y x c)) := by
  refine (TensorLiouvilleNs122.sum_prod_eq_lem_80 fun k => sum_eq_lem_1834 (J := {c // vr c = k}) (fun c => hy c.1) (ho k)).mono (le_of_eq ?_)
    fun x => prod_eq_lem_438 _
  have : ∑ k, card {c // vr c = k} = card C := by
    rw [← Fintype.card_sigma]; exact Fintype.card_congr (Equiv.sigmaFiberEquiv vr)
  simp only [add_assoc, ← mul_sum, sum_add_distrib, ← sum_mul, this]
  simp [mul_add]

lemma sum_le_lem_1036 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, LinearRecurrenceNs152 (y · c i)) (ho : ∀ k i, LinearRecurrenceNs152 (o · k i)) :
    TensorLiouvilleNs122 (1000 * (card C * (v + 1) + r * (r + 3) * (w + 1))) fun x =>
      propIndicator (∀ j, matrixDef_726 (o x j) = ∑ c with vr c ≤ j, matrixDef_726 (y x c)) := by
  have tree := fun j : Fin r => tensor_liouville_eq_lem_548 (s' := 1000 * (r * (w + 1) + w + 1))
    (sum_eq_lem_1834 (ι := ι ⊕ Fin r × Fin w) (J := {k // k ≤ j}) (a := fun x k i => x (.inr (k.1, i)))
      (fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun i => (ho j i).core_arithmetic_eq_lem_22754 Sum.inl) (by
        gcongr; exact (Fintype.card_subtype_le _).trans (by simp))
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 (sum_eq_lem_808 vr (ι := ι ⊕ Fin r × Fin w) (o := fun x k i => x (.inr (k, i)))
    (fun c i => (hy c i).core_arithmetic_eq_lem_22754 Sum.inl) fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (card_eq_lem_458 tree))
    (fun x p => normDef_18 w (∑ c : {c // vr c = p.1}, matrixDef_726 (y x c)) p.2) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← sum_le_lem_464]
    refine ⟨fun h => ⟨funext fun p => congrFun (core_arithmetic_eq_lem_9354 (h.1 p.1)) p.2, fun j => by simp only [h.2, h.1]⟩,
      fun h => ?_⟩
    have hb : ∀ k, matrixDef_726 (fun i => b (k, i)) = ∑ c : {c // vr c = k}, matrixDef_726 (y x c) := fun k => by
      rw [h.1]
      refine abs_le_lem_134 (k := ∑ c : {c // vr c = k}, matrixDef_726 (y x c)) (lt_of_le_of_lt ?_ (sum_lt_lem_102 (o x k)))
      rw [h.2]
      exact single_le_sum (f := fun k' : {k' // k' ≤ k} => ∑ c : {c // vr c = k'.1}, matrixDef_726 (y x c))
        (fun _ _ => Nat.zero_le _) (mem_univ ⟨k, le_rfl⟩)
    exact ⟨hb, fun j => by simp only [h.2, hb]⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w)]

lemma sum_le_lem_654 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, LinearRecurrenceNs152 (y · c i)) (ho : ∀ k i, LinearRecurrenceNs152 (o · k i)) :
    TensorLiouvilleNs180 (1000 * (card C * (v + 1) + r * (T + r + 4) * (w + 1))) fun x : BitHypercube T → ι → F =>
      propIndicator (∀ j g, matrixDef_726 (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, matrixDef_726 (y (x g') c)) := by
  refine tensor_liouville_eq_lem_310 (core_arithmetic_eq_lem_25108 (core_arithmetic_eq_lem_25764
    (core_arithmetic_eq_lem_23936 (sum_le_lem_1036 vr (ι := ι ⊕ Fin r × Fin w) (o := fun x k i => x (.inr (k, i)))
      (fun c i => (hy c i).core_arithmetic_eq_lem_22754 Sum.inl) fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _))
    (core_arithmetic_eq_lem_20752 fun j : Fin r => sum_eq_lem_356 (ι := ι ⊕ Fin r × Fin w) (a := fun x i => x (.inr (j, i)))
      (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun i => (ho j i).core_arithmetic_eq_lem_22754 Sum.inl))
    (fun x g p => normDef_18 w (∑ c with vr c ≤ p.1, matrixDef_726 (y (x g) c)) p.2) fun x b => ?_) ?_ fun _ => rfl
  · simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨fun h => ⟨funext₂ fun g p => congrFun (core_arithmetic_eq_lem_9354 (h.1 g p.1)) p.2, fun j g => by simp only [h.2, h.1]⟩,
      fun h => ?_⟩
    have hb : ∀ g j, matrixDef_726 (fun i => b g (j, i)) = ∑ c with vr c ≤ j, matrixDef_726 (y (x g) c) := fun g j => by
      rw [h.1]
      refine abs_le_lem_134 (k := ∑ c with vr c ≤ j, matrixDef_726 (y (x g) c)) (lt_of_le_of_lt ?_ (sum_lt_lem_102 (o (x g) j)))
      rw [h.2]
      exact single_le_sum (f := fun g' => ∑ c with vr c ≤ j, matrixDef_726 (y (x g') c)) (fun _ _ => Nat.zero_le _)
        (mem_univ g)
    exact ⟨hb, fun j g => by simp only [h.2, hb]⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * T), Nat.zero_le (r * T * w)]

end
end PlacedTensorLiouville.PlaquetteModels.MatrixLinearNs2450

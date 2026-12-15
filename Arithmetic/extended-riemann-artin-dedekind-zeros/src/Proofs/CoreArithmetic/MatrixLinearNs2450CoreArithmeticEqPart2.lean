module
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132Part2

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
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : TensorLiouvilleNs180 (card B + s) fun x => propIndicator (q x) := by
  exact tensor_liouville_eq_lem_310 (tensor_liouville_eq_of_sum_lem_2 h) le_rfl fun x => (TensorLiouvilleNs80.sum_eq_lem_2570 (f x) (e x)).symm

lemma core_arithmetic_eq_lem_25764 {p q : (BitHypercube T → ι → F) → Prop} (h : TensorLiouvilleNs180 s fun x => propIndicator (p x)) (h' : TensorLiouvilleNs180 s' fun x => propIndicator (q x)) :
    TensorLiouvilleNs180 (s + s') fun x => propIndicator (p x ∧ q x) := by
  exact tensor_liouville_eq_lem_310 (matrix_eq_lem_692 h h') le_rfl fun x => prod_eq_lem_524 _ _

lemma prod_eq_lem_132 {J : Type} [Fintype J] {Θ : J → (BitHypercube T → ι → F) → ConvexMeasureNs1494} (h : ∀ j, TensorLiouvilleNs180 s (Θ j)) :
    TensorLiouvilleNs180 (card J * s) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, TensorLiouvilleNs180 (#S * s) fun x => ∏ j ∈ S, Θ j x := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact tensor_liouville_eq_lem_310 (matrixMatrixDef_14.loc (tensor_liouville_eq_lem_76 (ι := ι) (s := 0))) (by simp) fun x => by simp
    | insert j S hj ih =>
      exact tensor_liouville_eq_lem_310 (matrix_eq_lem_692 (h j) ih) (by rw [card_insert_of_notMem hj]; nlinarith)
        fun x => prod_insert hj
  simpa using key univ

lemma core_arithmetic_eq_lem_20752 {J : Type} [Fintype J] {p : J → (BitHypercube T → ι → F) → Prop} (h : ∀ j, TensorLiouvilleNs180 s fun x => propIndicator (p j x)) :
    TensorLiouvilleNs180 (card J * s) fun x => propIndicator (∀ j, p j x) := by
  exact tensor_liouville_eq_lem_310 (prod_eq_lem_132 h) le_rfl fun x => sum_prod_iff_lem_12 _

lemma core_arithmetic_eq_lem_23936 {p : (ι → F) → Prop} (h : TensorLiouvilleNs122 s fun x => propIndicator (p x)) :
    TensorLiouvilleNs180 s fun x : BitHypercube T → ι → F => propIndicator (∀ g, p (x g)) := by
  exact tensor_liouville_eq_lem_310 (matrixMatrixDef_14.loc h) le_rfl fun x => sum_prod_iff_lem_12 _

lemma core_arithmetic_eq_lem_10770 {p : (BitHypercube T × ι → F) → Prop} (h : TensorLiouvilleNs122 s fun x => propIndicator (p x)) :
    TensorLiouvilleNs180 s fun x : BitHypercube T → ι → F => propIndicator (∀ g, p fun q => x (g + q.1) q.2) := by
  exact tensor_liouville_eq_lem_310 (prod_eq_lem_326 h) le_rfl fun x => sum_prod_iff_lem_12 _

def sumDef_362 (f : BitHypercube T → ℕ) (S : Finset (Fin T)) (g : BitHypercube T) : ℕ :=
  ∑ U ∈ S.powerset, f (g + ∑ i ∈ U, Pi.single i 1)

omit [Val] in
lemma core_arithmetic_eq_lem_10104 (f : BitHypercube T → ℕ) (g : BitHypercube T) : sumDef_362 f ∅ g = f g := by
  simp [sumDef_362]

omit [Val] in
lemma core_arithmetic_eq_lem_9498 (f : BitHypercube T → ℕ) {S : Finset (Fin T)} {i : Fin T} (hi : i ∉ S) (g : BitHypercube T) :
    sumDef_362 f (insert i S) g = sumDef_362 f S g + sumDef_362 f S (g + Pi.single i 1) := by
  unfold sumDef_362
  rw [sum_powerset_insert hi]
  congr 1
  refine sum_congr rfl fun U hU => ?_
  have : i ∉ U := fun h => hi (mem_powerset.1 hU h)
  rw [sum_insert this, add_assoc]

omit [Val] in
lemma sum_mem_lem_1800 (f : BitHypercube T → ℕ) (g : BitHypercube T) : sumDef_362 f univ g = ∑ g', f g' := by
  unfold sumDef_362
  rw [powerset_univ]
  have hinj : Function.Injective fun U : Finset (Fin T) => g + ∑ i ∈ U, (Pi.single i 1 : BitHypercube T) := by
    intro U U' hU
    have h2 := add_left_cancel hU
    ext j
    have := congrFun h2 j
    simp only [Finset.sum_apply, Pi.single_apply, sum_ite_eq', eq_comm (a := j)] at this
    by_cases a : j ∈ U <;> by_cases b : j ∈ U' <;> simp_all
  have hbij : Function.Bijective fun U : Finset (Fin T) => g + ∑ i ∈ U, (Pi.single i 1 : BitHypercube T) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩
  exact Fintype.sum_bijective _ hbij _ _ fun _ => rfl

lemma core_arithmetic_eq_lem_3848 {w : ℕ} (S : Finset (Fin T)) : ∀ {ι : Type} [Nonempty ι] {a o : (ι → F) → Fin w → F},
    (∀ i, LinearRecurrenceNs152 (a · i)) → (∀ i, LinearRecurrenceNs152 (o · i)) → TensorLiouvilleNs180 (#S * (7 * w + 1) + w) fun x : BitHypercube T → ι → F =>
      propIndicator (∀ g, matrixDef_726 (o (x g)) = sumDef_362 (fun g => matrixDef_726 (a (x g))) S g) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine tensor_liouville_eq_lem_310 (core_arithmetic_eq_lem_23936 (core_arithmetic_eq_lem_4814 ho ha)) (by simp) fun x => core_arithmetic_eq_lem_7614 ?_
    simp only [core_arithmetic_eq_lem_10104]
    exact forall_congr' fun g => inj_eq_lem_192.eq_iff
  | insert i S hi ih =>
    intro ι _ a o ha ho
    have h1 := ih (ι := ι ⊕ Fin w) (a := fun y => a fun j => y (.inl j)) (o := fun y k => y (.inr k))
      (fun k => (ha k).core_arithmetic_eq_lem_22754 _) (fun k => LinearRecurrenceNs152.polynomialRingsDef_42 _)
    have h2 := core_arithmetic_eq_lem_10770 (T := T) (TensorLiouvilleStruct14 w (ι := BitHypercube T × (ι ⊕ Fin w))
      (a := fun y k => y (0, .inr k)) (b := fun y k => y (Pi.single i 1, .inr k))
      (c := fun y k => o (fun j => y (0, .inl j)) k) (ci := fun _ => 0)
      (fun k => LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun k => LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun k => (ho k).core_arithmetic_eq_lem_22754 _) (LinearRecurrenceNs152.const 0))
    refine tensor_liouville_eq_lem_310 (core_arithmetic_eq_lem_25108 (q := fun x => ∀ g, matrixDef_726 (o (x g)) = sumDef_362 (fun g => matrixDef_726 (a (x g))) (insert i S) g)
      (core_arithmetic_eq_lem_25764 h1 h2) (fun x g => normDef_18 w (sumDef_362 (fun g => matrixDef_726 (a (x g))) S g)) ?_)
      (by rw [card_insert_of_notMem hi, Fintype.card_fin]; ring_nf; omega) fun _ => rfl
    intro x b
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero, ZMod.val_zero]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨funext fun g => core_arithmetic_eq_lem_9354 (h1 g), fun g => ?_⟩
      rw [h2 g, core_arithmetic_eq_lem_9498 _ hi, h1, h1]
    · rintro ⟨rfl, hq⟩
      have hlt : ∀ g, sumDef_362 (fun g => matrixDef_726 (a (x g))) S g < 2 ^ w := fun g => by
        have h3 := hq g
        rw [core_arithmetic_eq_lem_9498 _ hi] at h3
        have := sum_lt_lem_102 (o (x g))
        omega
      refine ⟨fun g => abs_le_lem_134 (hlt g), fun g => ?_⟩
      rw [abs_le_lem_134 (hlt _), abs_le_lem_134 (hlt _), ← core_arithmetic_eq_lem_9498 _ hi, hq]

lemma sum_eq_lem_356 [Nonempty ι] {w : ℕ} {a o : (ι → F) → Fin w → F} (ha : ∀ i, LinearRecurrenceNs152 (a · i)) (ho : ∀ i, LinearRecurrenceNs152 (o · i)) :
    TensorLiouvilleNs180 (T * (7 * w + 1) + w) fun x : BitHypercube T → ι → F => propIndicator (∀ g, matrixDef_726 (o (x g)) = ∑ g', matrixDef_726 (a (x g'))) := by
  exact tensor_liouville_eq_lem_310 (core_arithmetic_eq_lem_3848 univ ha ho) (by simp) fun x => core_arithmetic_eq_lem_7614 (forall_congr' fun g => by rw [sum_mem_lem_1800])

variable {C : Type} [Fintype C] {r v w : ℕ}

omit [Val] in
lemma sum_le_lem_464 (vr : C → Fin r) (n : C → ℕ) (j : Fin r) :
    ∑ k : {k // k ≤ j}, ∑ c : {c // vr c = k.1}, n c = ∑ c with vr c ≤ j, n c := by
  rw [← sum_fiberwise_of_maps_to (s := {c | vr c ≤ j}) (t := {k | k ≤ j}) (g := vr) (by simp)]
  rw [sum_subtype ({k | k ≤ j} : Finset (Fin r)) (p := fun k => k ≤ j) (by simp)]
  refine sum_congr rfl fun k _ => (sum_subtype _ (fun c => ?_) n).symm
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ k.2, h⟩⟩

lemma sum_eq_lem_808 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, LinearRecurrenceNs152 (y · c i)) (ho : ∀ k i, LinearRecurrenceNs152 (o · k i)) : TensorLiouvilleNs122 (1000 * (card C * (v + 1) + r * (w + 1))) fun x =>
      propIndicator (∀ k, matrixDef_726 (o x k) = ∑ c : {c // vr c = k}, matrixDef_726 (y x c)) := by
  have hk : ∀ k : Fin r, TensorLiouvilleNs122 (1000 * (card {c // vr c = k} * (v + 1) + w + 1))
      fun x => propIndicator (matrixDef_726 (o x k) = ∑ c : {c // vr c = k}, matrixDef_726 (y x c)) := fun k =>
    sum_eq_lem_1834 (J := {c // vr c = k}) (a := fun x c => y x c.1) (o := fun x => o x k) (fun c i => hy c i)
      (fun i => ho k i)
  have hC : ∑ k : Fin r, card {c // vr c = k} = card C := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv vr)]
  refine TensorLiouvilleNs122.mono (TensorLiouvilleNs122.sum_prod_eq_lem_80 hk) ?_ fun x => (sum_prod_iff_lem_12 _).symm
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, hC]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring_nf; omega

lemma sum_le_lem_1036 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, LinearRecurrenceNs152 (y · c i)) (ho : ∀ k i, LinearRecurrenceNs152 (o · k i)) :
    TensorLiouvilleNs122 (1000 * (card C * (v + 1) + r * (r + 3) * (w + 1))) fun x =>
      propIndicator (∀ j, matrixDef_726 (o x j) = ∑ c with vr c ≤ j, matrixDef_726 (y x c)) := by
  have hf := sum_eq_lem_808 vr (ι := ι ⊕ (Fin r × Fin w)) (v := v) (w := w)
    (y := fun (x : ι ⊕ (Fin r × Fin w) → F) c i => y (fun j => x (.inl j)) c i)
    (o := fun (x : ι ⊕ (Fin r × Fin w) → F) (k : Fin r) (i : Fin w) => x (.inr (k, i))) (fun c i => (hy c i).core_arithmetic_eq_lem_22754 _) (fun k i => LinearRecurrenceNs152.polynomialRingsDef_42 _)
  have ht : ∀ j : Fin r, TensorLiouvilleNs122 (1000 * (r * (w + 1) + w + 1)) fun x : ι ⊕ (Fin r × Fin w) → F =>
      propIndicator (matrixDef_726 (fun i => o (fun l => x (.inl l)) j i) = ∑ k : {k // k ≤ j}, matrixDef_726 fun i => x (.inr (k.1, i))) := fun j =>
    tensor_liouville_eq_lem_548 (sum_eq_lem_1834 (ι := ι ⊕ (Fin r × Fin w)) (J := {k // k ≤ j}) (v := w) (w := w)
      (a := fun (x : ι ⊕ (Fin r × Fin w) → F) (k : {k // k ≤ j}) (i : Fin w) => x (.inr (k.1, i)))
      (o := fun (x : ι ⊕ (Fin r × Fin w) → F) i => o (fun l => x (.inl l)) j i) (fun k i => LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun i => (ho j i).core_arithmetic_eq_lem_22754 _))
      (by have := Fintype.card_subtype_le (fun k : Fin r => k ≤ j); simp only [Fintype.card_fin] at this; nlinarith)
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (q := fun x => ∀ j, matrixDef_726 (o x j) = ∑ c with vr c ≤ j, matrixDef_726 (y x c)) (tensor_liouville_eq_lem_780 hf (card_eq_lem_458 ht))
    (fun x p => normDef_18 w (∑ c : {c // vr c = p.1}, matrixDef_726 (y x c)) p.2) ?_) (by simp only [Fintype.card_prod, Fintype.card_fin]; ring_nf; omega)
  intro x b
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun p => congrFun (core_arithmetic_eq_lem_9354 (h1 p.1)) p.2, fun j => ?_⟩
    rw [h2 j, ← sum_le_lem_464 vr (fun c => matrixDef_726 (y x c)) j]
    exact sum_congr rfl fun k _ => h1 k.1
  · rintro ⟨rfl, hq⟩
    have hlt : ∀ k, ∑ c : {c // vr c = k}, matrixDef_726 (y x c) < 2 ^ w := fun k => by
      have h3 : ∑ c : {c // vr c = k}, matrixDef_726 (y x c) ≤ ∑ c with vr c ≤ k, matrixDef_726 (y x c) := by
        rw [← sum_le_lem_464 vr (fun c => matrixDef_726 (y x c)) k]
        exact single_le_sum (f := fun k' : {k' // k' ≤ k} => ∑ c : {c // vr c = k'.1}, matrixDef_726 (y x c))
          (fun _ _ => Nat.zero_le _) (mem_univ ⟨k, le_rfl⟩)
      have := sum_lt_lem_102 (o x k)
      rw [hq k] at this
      omega
    refine ⟨fun k => abs_le_lem_134 (hlt k), fun j => ?_⟩
    rw [hq j, ← sum_le_lem_464 vr (fun c => matrixDef_726 (y x c)) j]
    exact sum_congr rfl fun k _ => (abs_le_lem_134 (hlt k.1)).symm

lemma sum_le_lem_654 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, LinearRecurrenceNs152 (y · c i)) (ho : ∀ k i, LinearRecurrenceNs152 (o · k i)) :
    TensorLiouvilleNs180 (1000 * (card C * (v + 1) + r * (T + r + 4) * (w + 1))) fun x : BitHypercube T → ι → F =>
      propIndicator (∀ j g, matrixDef_726 (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, matrixDef_726 (y (x g') c)) := by
  have hl := core_arithmetic_eq_lem_23936 (T := T) (sum_le_lem_1036 vr (ι := ι ⊕ (Fin r × Fin w))
    (v := v) (w := w) (y := fun (x : ι ⊕ (Fin r × Fin w) → F) c i => y (fun j => x (.inl j)) c i)
    (o := fun (x : ι ⊕ (Fin r × Fin w) → F) (j : Fin r) (i : Fin w) => x (.inr (j, i)))
    (fun c i => (hy c i).core_arithmetic_eq_lem_22754 _) (fun k i => LinearRecurrenceNs152.polynomialRingsDef_42 _))
  have ht := core_arithmetic_eq_lem_20752 (T := T) fun j : Fin r => sum_eq_lem_356 (ι := ι ⊕ (Fin r × Fin w)) (T := T) (w := w)
    (a := fun (x : ι ⊕ (Fin r × Fin w) → F) (i : Fin w) => x (.inr (j, i)))
    (o := fun (x : ι ⊕ (Fin r × Fin w) → F) (i : Fin w) => o (fun k => x (.inl k)) j i) (fun i => LinearRecurrenceNs152.polynomialRingsDef_42 _)
    (fun i => (ho j i).core_arithmetic_eq_lem_22754 _)
  refine tensor_liouville_eq_lem_310 (core_arithmetic_eq_lem_25108 (q := fun x => ∀ j g, matrixDef_726 (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, matrixDef_726 (y (x g') c))
    (core_arithmetic_eq_lem_25764 hl ht) (fun x g p => normDef_18 w (∑ c with vr c ≤ p.1, matrixDef_726 (y (x g) c)) p.2) ?_)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; ring_nf; omega) fun _ => rfl
  intro x b
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun g => funext fun p => congrFun (core_arithmetic_eq_lem_9354 (h1 g p.1)) p.2, fun j g => ?_⟩
    rw [h2 j g]
    exact sum_congr rfl fun g' _ => h1 g' j
  · rintro ⟨rfl, hq⟩
    have hlt : ∀ g j, ∑ c with vr c ≤ j, matrixDef_726 (y (x g) c) < 2 ^ w := fun g j => by
      have h3 := single_le_sum (f := fun g' => ∑ c with vr c ≤ j, matrixDef_726 (y (x g') c))
        (fun _ _ => Nat.zero_le _) (mem_univ g)
      have := sum_lt_lem_102 (o (x g) j)
      rw [hq j g] at this
      omega
    refine ⟨fun g j => abs_le_lem_134 (hlt g j), fun j g => ?_⟩
    rw [hq j g]
    exact sum_congr rfl fun g' _ => (abs_le_lem_134 (hlt g' j)).symm

end
end PlacedTensorLiouville.PlaquetteModels.MatrixLinearNs2450

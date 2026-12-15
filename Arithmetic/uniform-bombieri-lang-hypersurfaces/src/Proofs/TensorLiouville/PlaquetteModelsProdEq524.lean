module

public import Proofs.TensorLiouville.PlaquetteModelsModuleUnit
import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic12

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
variable [V₀ : Val]
lemma prod_eq_lem_524 (p q : Prop) : (propIndicator (p ∧ q) : ConvexMeasureNs1494) = propIndicator p * propIndicator q := (tensor_liouville_eq_zero_lem_10 ..).symm
lemma sum_prod_iff_lem_12 {J : Type} [Fintype J] (p : J → Prop) : (propIndicator (∀ j, p j) : ConvexMeasureNs1494) = ∏ j, propIndicator (p j) := (prod_eq_lem_438 ..).symm
lemma TensorLiouvilleNs80.sum_eq_lem_2570 {A} [Fintype A] {p : A → Prop} {q : Prop} (a : A) (h : ∀ b, p b ↔ b = a ∧ q) :
    ∑ b, (propIndicator (p b) : ConvexMeasureNs1494) = propIndicator q := by
  simp only [h, prod_eq_lem_524]
  rw [sum_eq_single a (fun b _ hb => by simp [propIndicator, hb]) (by simp)]; simp [propIndicator]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → ConvexMeasureNs1494}
lemma TensorLiouvilleNs80.sum_eq_lem_944 {A B : Type} [Fintype A] [Fintype B] (f : (A ⊕ B → F) → ConvexMeasureNs1494) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun u => by
    congr 1; funext i; cases i <;> rfl

namespace TensorLiouvilleNs122
lemma mono (h : TensorLiouvilleNs122 s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : TensorLiouvilleNs122 s' Ψ :=
  let ⟨A, C, a, c, d, f, g, i, j⟩ := h
  ⟨A, C, a, c, d, f, g.trans hs, i.trans hs, fun x => e x ▸ j x⟩
lemma comp (h : TensorLiouvilleNs122 s Φ) {g : (κ → F) → ι → F} (hg : ∀ i, LinearRecurrenceNs152 fun x => g x i) : TensorLiouvilleNs122 s fun x => Φ (g x) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ e using hg
  refine ⟨A, C, _, _, fun c t => (arg c t).map r id,
    fun c => (rel c).core_arithmetic_prop_lem_12 fun t => Sum.elim φ (fun _ => id) (arg c t), h1, h2, fun x => (h3 _).trans ?_⟩
  simp only [CoreArithmeticNs638.core_arithmetic_eq_lem_15990]
  refine sum_congr rfl fun a _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  cases arg c t
  exacts [e _ _, rfl]
lemma val {f g k : (ι → F) → F} (hf : LinearRecurrenceNs152 f) (hg : LinearRecurrenceNs152 g) (hk : LinearRecurrenceNs152 k) (p : F → F → F → ConvexMeasureNs1494)
    (hp : ∀ a b c, TensorLiouvilleNs178 (p a b c) := by tac_step_10) : TensorLiouvilleNs122 1 fun x => p (f x) (g x) (k x) := by
  choose q hq using hp
  refine comp (Φ := fun v : Fin 3 → F => p (v 0) (v 1) (v 2)) (g := fun x => ![f x, g x, k x])
    ⟨Empty, Unit, inferInstance, inferInstance, fun _ => Sum.elim .inl fun _ => .inl 0,
      fun _ => .inl fun v => q (v 0) (v 1) (v 2), by simp, by simp, fun x => ?_⟩
    fun i => by fin_cases i <;> assumption
  simp [CoreArithmeticNs638.ev, hq]
lemma tensor_liouville_eq_lem_910 [Nonempty ι] {i : ℕ} {ψ : (κ → F) → SignType × ℤ} (h : V₀.ConvexMeasureNs74 i ψ) {g : (ι → F) → κ → F}
    (hg : ∀ k, LinearRecurrenceNs152 (g · k)) : TensorLiouvilleNs122 1 fun x => PlaquetteModels.mono i (ψ (g x)) := by
  obtain ⟨t, e, h_step_hyp_20834, hφ⟩ := h
  choose r φ hr using hg
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨Empty, Unit, inferInstance, inferInstance,
    fun _ => Sum.elim (fun _ => .inl i₀) fun k => .inl (Function.extend e r (fun _ => i₀) k),
    fun _ => .inr (t, fun _ => 1, Function.extend e φ fun _ => id), by simp, by simp, fun x => ?_⟩
  simp [CoreArithmeticNs638.ev, h_step_hyp_20834, hφ, e.injective.extend_apply, ← hr]
omit V₀ in
lemma lift' {V V' : Val} (h : V.Le V') (H : @TensorLiouvilleNs122 V _ s Φ) : @TensorLiouvilleNs122 V' _ s Φ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose sumDef_440 r e using fun c => CoreArithmeticNs638.convex_measure_prop_lem_20 h (rel c)
  refine ⟨A, C, _, _, fun c t => arg c (r c t), sumDef_440, h1, h2, fun x => (h3 x).trans ?_⟩
  exact sum_congr rfl fun a _ => prod_congr rfl fun c _ => (e c _).symm
lemma lift (H : IsTensorLiouvilleEqPred58 s Φ) : TensorLiouvilleNs122 s Φ := lift' (Val.core_arithmetic_eq_lem_6808 V₀) H
lemma mvpoly_poly_eq_lem {f g k : (ι → F) → F} (hf : LinearRecurrenceNs152 f) (hg : LinearRecurrenceNs152 g) (hk : LinearRecurrenceNs152 k) (p : F → F → F → Prop) :
    TensorLiouvilleNs122 1 fun x => propIndicator (p (f x) (g x) (k x)) := val hf hg hk fun a b c => propIndicator (p a b c)
lemma sum_prod_eq_lem_80 {J : Type} [Fintype J] {s : J → ℕ} {Φ : J → (ι → F) → ConvexMeasureNs1494} (h : ∀ j, TensorLiouvilleNs122 (s j) (Φ j)) :
    TensorLiouvilleNs122 (∑ j, s j) fun x => ∏ j, Φ j x := by
  choose A C core_arithmetic_le_lem_4728 core_arithmetic_le_lem_3670 arg rel h1 h2 h3 using h
  refine ⟨Σ j, A j, Σ j, C j, inferInstance, inferInstance,
    fun c t => (arg c.1 c.2 t).map id (Sigma.mk c.1), fun c => rel c.1 c.2,
    by simpa using sum_le_sum fun j _ => h1 j, by simpa using sum_le_sum fun j _ => h2 j, fun x => ?_⟩
  simp only [h3, Fintype.prod_sum, Fintype.prod_sigma]
  refine Fintype.sum_equiv (Equiv.piCurry fun j (_ : A j) => F).symm _ _ fun a =>
    prod_congr rfl fun j _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  cases arg j c t <;> rfl
lemma mul (h : TensorLiouvilleNs122 s Φ) (h' : TensorLiouvilleNs122 s' Ψ) : TensorLiouvilleNs122 (s + s') fun x => Φ x * Ψ x :=
  (sum_prod_eq_lem_80 (J := Bool) (s := fun b => cond b s s') (Φ := fun b => cond b Φ Ψ) fun b => by cases b <;> assumption).mono
    (by simp) fun x => by simp
lemma core_arithmetic_eq_lem_264 {p q : (ι → F) → Prop} (h : TensorLiouvilleNs122 s fun x => propIndicator (p x)) (h' : TensorLiouvilleNs122 s' fun x => propIndicator (q x)) :
    TensorLiouvilleNs122 (s + s') fun x => propIndicator (p x ∧ q x) := (h.mul h').mono le_rfl fun _ => (prod_eq_lem_524 _ _).symm
lemma all {J : Type} [Fintype J] {p : J → (ι → F) → Prop} (h : ∀ j, TensorLiouvilleNs122 s fun x => propIndicator (p j x)) :
    TensorLiouvilleNs122 (Fintype.card J * s) fun x => propIndicator (∀ j, p j x) := (sum_prod_eq_lem_80 h).mono (by simp) fun _ => (sum_prod_iff_lem_12 _).symm
lemma core_arithmetic_prop_lem_8 {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs122 s Φ) :
    TensorLiouvilleNs122 (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => Equiv.sumAssoc _ _ _ (arg c t), rel,
    by simpa using h1, by omega, fun x => ?_⟩
  simp only [h3, TensorLiouvilleNs80.sum_eq_lem_944]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases arg c t with (_ | _) | _ <;> rfl
lemma elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : TensorLiouvilleNs122 s fun x => propIndicator (p x)) (f : (ι → F) → B → F) (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) :
    TensorLiouvilleNs122 (Fintype.card B + s) fun x => propIndicator (q x) := h.core_arithmetic_prop_lem_8.mono le_rfl fun x => TensorLiouvilleNs80.sum_eq_lem_2570 _ (e x)
end TensorLiouvilleNs122

lemma TensorLiouvilleNs80.TensorLiouvilleStruct24 (n : ℕ) : ∀ {ι : Type} {a b : (ι → F) → Fin n → F} {ci co : (ι → F) → F}, (∀ i, LinearRecurrenceNs152 fun x => a x i) →
    (∀ i, LinearRecurrenceNs152 fun x => b x i) → LinearRecurrenceNs152 ci → LinearRecurrenceNs152 co →
    TensorLiouvilleNs122 (5 * n + 1) fun x => propIndicator (co x = 1 ↔ matrixDef_726 (a x) < matrixDef_726 (b x) ∨ matrixDef_726 (a x) = matrixDef_726 (b x) ∧ ci x = 1) := by
  induction n with
  | zero => exact fun _ _ hi ho => (TensorLiouvilleNs122.mvpoly_poly_eq_lem ho hi hi fun o i _ => o = 1 ↔ i = 1).mono le_rfl fun x => by simp [inj_sum_eq_lem_4]
  | succ n ih =>
    intro ι a b ci co ha hb hi ho
    have v : ∀ t, LinearRecurrenceNs152 fun x : ι ⊕ Bool → F => x (.inr t) := fun t => LinearRecurrenceNs152.polynomialRingsDef_42 _
    refine (((TensorLiouvilleNs122.mvpoly_poly_eq_lem (v false) ((ha 0).core_arithmetic_eq_lem_22754 Sum.inl) ((hb 0).core_arithmetic_eq_lem_22754 Sum.inl) fun e p q => e = p + q).core_arithmetic_eq_lem_264
      (((TensorLiouvilleNs122.mvpoly_poly_eq_lem (v false) (v true) (hi.core_arithmetic_eq_lem_22754 Sum.inl) fun e c i => e = 0 → c = i).core_arithmetic_eq_lem_264
        (TensorLiouvilleNs122.mvpoly_poly_eq_lem (v false) (v true) ((hb 0).core_arithmetic_eq_lem_22754 Sum.inl) fun e c q => e = 1 → c = q)).core_arithmetic_eq_lem_264
      (ih (a := fun x i => a (fun j => x (.inl j)) i.succ) (b := fun x i => b (fun j => x (.inl j)) i.succ)
        (fun i => (ha _).core_arithmetic_eq_lem_22754 Sum.inl) (fun i => (hb _).core_arithmetic_eq_lem_22754 Sum.inl) (v true) (ho.core_arithmetic_eq_lem_22754 Sum.inl)))).elim
      (fun x t => cond t (if a x 0 = b x 0 then ci x else b x 0) (a x 0 + b x 0)) fun x u => ?_).mono
      (by simp; omega) fun _ => rfl
    have e : ∀ c : Fin (n + 1) → F, matrixDef_726 c = (c 0).val + 2 * matrixDef_726 fun i => c i.succ := fun c => by
      simp only [inj_sum_eq_lem_4, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
      congr 1; exact sum_congr rfl fun i _ => by ring
    simp only [Sum.elim_inl, Sum.elim_inr, e (a x), e (b x), funext_iff, Bool.forall_bool, cond]
    generalize (matrixDef_726 fun i => a x i.succ) = A, (matrixDef_726 fun i => b x i.succ) = B, a x 0 = p, b x 0 = q, ci x = i,
      u false = y, u true = z
    have k : ∀ p q i y z : F, y = p + q ∧ (y = 0 → z = i) ∧ (y = 1 → z = q) ↔
      y = p + q ∧ z = if p = q then i else q := by decide
    have linear_recurrence_eq_lem_500 : ∀ p q i : F, (if p = q then i else q) = 1 ↔ p.val < q.val ∨ p.val = q.val ∧ i = 1 := by decide
    rw [← and_assoc, k]
    refine and_congr_right fun h => iff_congr Iff.rfl ?_
    have := ZMod.val_lt p; have := ZMod.val_lt q
    rw [h.2, linear_recurrence_eq_lem_500]
    by_cases hi : i = 1 <;> simp only [hi, and_true, and_false, or_false] <;> omega

lemma TensorLiouvilleNs122.tensor_liouville_lt_lem [Nonempty ι] {n n'} {a b : (ι → F) → Fin n → F} {a' b' : (ι → F) → Fin n' → F}
    (ha : ∀ i, LinearRecurrenceNs152 fun x => a x i) (hb : ∀ i, LinearRecurrenceNs152 fun x => b x i) (ha' : ∀ i, LinearRecurrenceNs152 fun x => a' x i)
    (hb' : ∀ i, LinearRecurrenceNs152 fun x => b' x i) : TensorLiouvilleNs122 (5 * (n + n') + 3) fun x =>
      propIndicator (matrixDef_726 (a x) * 2 ^ n' + matrixDef_726 (a' x) < matrixDef_726 (b x) * 2 ^ n' + matrixDef_726 (b' x)) := by
  refine (((TensorLiouvilleNs80.TensorLiouvilleStruct24 n' (fun i => (ha' i).core_arithmetic_eq_lem_22754 Sum.inl) (fun i => (hb' i).core_arithmetic_eq_lem_22754 Sum.inl) (LinearRecurrenceNs152.const 0)
    (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr ()))).core_arithmetic_eq_lem_264 (TensorLiouvilleNs80.TensorLiouvilleStruct24 n (fun i => (ha i).core_arithmetic_eq_lem_22754 Sum.inl) (fun i => (hb i).core_arithmetic_eq_lem_22754 Sum.inl)
    (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr ())) (LinearRecurrenceNs152.const 1))).elim (fun x _ => Comp.propIndicator (matrixDef_726 (a' x) < matrixDef_726 (b' x))) fun x u => ?_).mono
    (by simp; omega) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, true_iff, funext_iff, Unique.forall_iff]
  have k : (u () = 1 ↔ matrixDef_726 (a' x) < matrixDef_726 (b' x)) ↔ u () = Comp.propIndicator (matrixDef_726 (a' x) < matrixDef_726 (b' x)) :=
    ⟨fun h => by rw [← h, Comp.tensor_liouville_eq_lem_104], fun h => by rw [h]; simp [Comp.propIndicator]⟩
  rw [← k]
  refine and_congr_right fun h => ?_
  have := sum_lt_lem_102 (a' x); have := sum_lt_lem_102 (b' x)
  rw [h]
  show matrixDef_726 (a x) < matrixDef_726 (b x) ∨ matrixDef_726 (a x) = matrixDef_726 (b x) ∧ matrixDef_726 (a' x) < matrixDef_726 (b' x) ↔ _
  rcases lt_trichotomy (matrixDef_726 (a x)) (matrixDef_726 (b x)) with l | l | l
  · have := Nat.mul_le_mul_right (2 ^ n') (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega
  · rw [l]; omega
  · have := Nat.mul_le_mul_right (2 ^ n') (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega

lemma sum_prod_iff_lem (a : F) : propIndicator (a = 1) = a := Comp.tensor_liouville_eq_lem_104 a
lemma prod_eq_of_sum_lem_30 : TensorLiouvilleNs122 s Φ ↔ ∃ (A ArtinGaloisNs2926 : Type) (_ : Fintype A) (_ : Fintype ArtinGaloisNs2926) (arg : ArtinGaloisNs2926 → ArtinGaloisNs1916 → ι ⊕ A)
    (rel : ArtinGaloisNs2926 → CoreArithmeticNs638), card A ≤ s ∧ card ArtinGaloisNs2926 ≤ s ∧
    ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t) := Iff.rfl
lemma tensor_liouville_eq_lem_548 (h : TensorLiouvilleNs122 s Φ) (hs : s ≤ s') : TensorLiouvilleNs122 s' Φ := h.mono hs fun _ => rfl
lemma tensor_liouville_eq_lem_960 (h : TensorLiouvilleNs122 s Φ) (e : ∀ x, Ψ x = Φ x) : TensorLiouvilleNs122 s Ψ := h.mono le_rfl fun x => (e x).symm
lemma tensor_liouville_eq_lem_614 (h : TensorLiouvilleNs122 s Φ) (r : ι → κ) : TensorLiouvilleNs122 s fun x => Φ fun i => x (r i) := h.comp fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _
lemma tensor_liouville_eq_lem_718 {f g k : (ι → F) → F} (hf : LinearRecurrenceNs152 f) (hg : LinearRecurrenceNs152 g) (hk : LinearRecurrenceNs152 k) (p : F → F → F → Prop) :
    TensorLiouvilleNs122 1 fun x => propIndicator (p (f x) (g x) (k x)) := TensorLiouvilleNs122.mvpoly_poly_eq_lem hf hg hk p
lemma card_prod_eq_lem_10 {J : Type} [Fintype J] {Φ : J → (ι → F) → ConvexMeasureNs1494} (h : ∀ j, TensorLiouvilleNs122 s (Φ j)) :
    TensorLiouvilleNs122 (Fintype.card J * s) fun x => ∏ j, Φ j x := tensor_liouville_eq_lem_548 (TensorLiouvilleNs122.sum_prod_eq_lem_80 h) (by simp)
lemma tensor_liouville_eq_lem_780 {p q : (ι → F) → Prop} (h : TensorLiouvilleNs122 s fun x => propIndicator (p x)) (h' : TensorLiouvilleNs122 s' fun x => propIndicator (q x)) :
    TensorLiouvilleNs122 (s + s') fun x => propIndicator (p x ∧ q x) := TensorLiouvilleNs122.core_arithmetic_eq_lem_264 h h'
lemma card_eq_lem_458 {J : Type} [Fintype J] {p : J → (ι → F) → Prop} (h : ∀ j, TensorLiouvilleNs122 s fun x => propIndicator (p j x)) :
    TensorLiouvilleNs122 (Fintype.card J * s) fun x => propIndicator (∀ j, p j x) := TensorLiouvilleNs122.all h
lemma tensor_liouville_prop_of_card_sum_lem {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs122 s Φ) :
    TensorLiouvilleNs122 (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := h.core_arithmetic_prop_lem_8
lemma card_eq_lem_180 {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : TensorLiouvilleNs122 s fun x => propIndicator (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) : TensorLiouvilleNs122 (Fintype.card B + s) fun x => propIndicator (q x) :=
  TensorLiouvilleNs122.elim h f e

lemma CoreArithmeticNs2252.use [Fintype κ] {g : (ι → F) → κ → F} (h : CoreArithmeticNs2252 s g) {Φ : (ι ⊕ κ → F) → ConvexMeasureNs1494} (h' : TensorLiouvilleNs122 s' Φ) :
    TensorLiouvilleNs122 (Fintype.card κ + (s + s')) fun x => Φ (Sum.elim x (g x)) :=
  tensor_liouville_eq_lem_960 (tensor_liouville_prop_of_card_sum_lem ((TensorLiouvilleNs122.lift h).mul h')) fun x => (sum_exists_lem_338 (g x) fun b => Φ (Sum.elim x b)).symm

def artinGaloisDef_56 {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
def convexMeasureDef_48 {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i : ℕ) : V :=
  if h : ∃ j, S j ∧ artinGaloisDef_56 S j = i then v h.choose else 0
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma abs_lt_lem_484 (h : S j) : artinGaloisDef_56 S j < #{j | S j} :=
  card_lt_card ⟨fun i hi => by simp at hi ⊢; exact hi.1, fun hh => by simpa [h] using @hh j⟩
lemma tensor_liouville_lt_lem_4 (h : S i) (h' : S j) (e : artinGaloisDef_56 S i = artinGaloisDef_56 S j) : i = j := by
  have k : ∀ i j, S i → Fintype.equivFin J i < Fintype.equivFin J j → artinGaloisDef_56 S i < artinGaloisDef_56 S j := fun i j h l =>
    card_lt_card ⟨fun a ha => by simp at ha ⊢; exact ⟨ha.1, ha.2.trans l⟩,
      fun hh => by simpa [h, l] using @hh i⟩
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with l | l | l
  exacts [absurd e (k _ _ h l).ne, (Equiv.injective _) l, absurd e (k _ _ h' l).ne']
lemma tensor_liouville_exists_of_abs_lem {n : ℕ} (h : n < #{j | S j}) : ∃ j, S j ∧ artinGaloisDef_56 S j = n := by
  have := surj_on_of_inj_on_of_card_le (s := {j | S j}) (t := range #{j | S j}) (fun j _ => artinGaloisDef_56 S j)
    (fun a ha => mem_range.2 (abs_lt_lem_484 (by simpa using ha)))
    (fun a b ha hb => tensor_liouville_lt_lem_4 (by simpa using ha) (by simpa using hb)) (by simp) n (mem_range.2 h)
  simpa [eq_comm] using this
lemma tensor_liouville_exists_lem_44 (h : S j) : convexMeasureDef_48 S v (artinGaloisDef_56 S j) = v j := by
  have : ∃ i, S i ∧ artinGaloisDef_56 S i = artinGaloisDef_56 S j := ⟨j, h, rfl⟩
  rw [convexMeasureDef_48, dif_pos this, tensor_liouville_lt_lem_4 this.choose_spec.1 h this.choose_spec.2]
lemma tensor_liouville_eq_zero_of_abs_lem_2 {n : ℕ} (h : #{j | S j} ≤ n) : convexMeasureDef_48 S v n = 0 :=
  dif_neg fun ⟨_, a, b⟩ => by have := abs_lt_lem_484 a; omega
end

end
end PlacedTensorLiouville.PlaquetteModels

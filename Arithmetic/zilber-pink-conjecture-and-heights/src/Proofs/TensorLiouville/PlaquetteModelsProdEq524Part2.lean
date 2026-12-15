module

public import Proofs.TensorLiouville.PlaquetteModelsModuleUnit
import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic12Part2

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
lemma prod_eq_lem_524 (p q : Prop) : (propIndicator (p ∧ q) : ConvexMeasureNs1494) = propIndicator p * propIndicator q := (tensor_liouville_eq_zero_lem_10 p q).symm
lemma sum_prod_iff_lem_12 {J : Type} [Fintype J] (p : J → Prop) : (propIndicator (∀ j, p j) : ConvexMeasureNs1494) = ∏ j, propIndicator (p j) :=
  (prod_eq_lem_438 p).symm
lemma TensorLiouvilleNs80.sum_eq_lem_2570 {A} [Fintype A] {p : A → Prop} {q : Prop} (a : A) (h : ∀ b, p b ↔ b = a ∧ q) :
    ∑ b, (propIndicator (p b) : ConvexMeasureNs1494) = propIndicator q := by
  simp only [h, ← tensor_liouville_eq_zero_lem_10]
  simp [tensor_liouville_eq_lem_104]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → ConvexMeasureNs1494}

namespace TensorLiouvilleNs122
lemma mono (h : TensorLiouvilleNs122 s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : TensorLiouvilleNs122 s' Ψ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  exact ⟨A, C, _, _, arg, rel, h1.trans hs, h2.trans hs, fun x => (e x).symm.trans (h3 x)⟩
lemma comp (h : TensorLiouvilleNs122 s Φ) {g : (κ → F) → ι → F} (hg : ∀ i, LinearRecurrenceNs152 fun x => g x i) :
    TensorLiouvilleNs122 s fun x => Φ (g x) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ hφ using hg
  refine ⟨A, C, _, _, fun c t => (arg c t).map r id,
    fun c => (rel c).core_arithmetic_prop_lem_12 fun t => Sum.elim φ (fun _ => id) (arg c t), h1, h2, fun x => ?_⟩
  refine (h3 (g x)).trans (Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun c _ => ?_)
  rw [CoreArithmeticNs638.core_arithmetic_eq_lem_15990]
  congr 1
  funext t
  dsimp only
  rcases arg c t with i | b
  exacts [hφ i x, rfl]
lemma val {f g k : (ι → F) → F} (hf : LinearRecurrenceNs152 f) (hg : LinearRecurrenceNs152 g) (hk : LinearRecurrenceNs152 k) (p : F → F → F → ConvexMeasureNs1494)
    (hp : ∀ a b c, TensorLiouvilleNs178 (p a b c) := by tac_step_10) : TensorLiouvilleNs122 1 fun x => p (f x) (g x) (k x) := by
  obtain ⟨i, φ, hf⟩ := hf
  obtain ⟨j, ψ, hg⟩ := hg
  obtain ⟨l, χ, hk⟩ := hk
  choose q hq using hp
  exact ⟨Empty, Unit, inferInstance, inferInstance, fun _ => Sum.elim (fun t => .inl (![i, j, l] t))
    fun _ => .inl i, fun _ => .inl fun v => q (φ (v 0)) (ψ (v 1)) (χ (v 2)), by simp, by simp,
    fun x => by
      rw [Fintype.sum_unique, Fintype.prod_unique]; simp only [hf, hg, hk]; exact hq _ _ _⟩
lemma tensor_liouville_eq_lem_910 [Nonempty ι] {i : ℕ} {ψ : (κ → F) → SignType × ℤ} (h : V₀.ConvexMeasureNs74 i ψ) {g : (ι → F) → κ → F}
    (hg : ∀ k, LinearRecurrenceNs152 (g · k)) : TensorLiouvilleNs122 1 fun x => PlaquetteModels.mono i (ψ (g x)) := by
  obtain ⟨t, e, ht, hψ⟩ := h
  choose r φ hr using hg
  refine ⟨Empty, Unit, inferInstance, inferInstance,
      fun _ => Sum.elim (fun _ => .inl (Classical.arbitrary ι))
      fun j => .inl (Function.extend e r (fun _ => Classical.arbitrary ι) j),
    fun _ => .inr (t, fun _ => 1, Function.extend e φ fun _ => id), by simp, by simp, fun x => ?_⟩
  have hx : g x = fun k => φ k (x (r k)) := funext fun k => hr k x
  simp [CoreArithmeticNs638.ev, ht, hψ, e.injective.extend_apply, hx]
omit V₀ in
lemma lift' {V V' : Val} (h : V.Le V') (H : @TensorLiouvilleNs122 V _ s Φ) : @TensorLiouvilleNs122 V' _ s Φ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose f r hf using fun c => CoreArithmeticNs638.convex_measure_prop_lem_20 h (rel c)
  exact ⟨A, C, _, _, fun c t => arg c (r c t), f, h1, h2, fun x => (h3 x).trans
    (Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun c _ => (hf c _).symm)⟩
lemma lift (H : IsTensorLiouvilleEqPred58 s Φ) : TensorLiouvilleNs122 s Φ := lift' (Val.core_arithmetic_eq_lem_6808 _) H
lemma mvpoly_poly_eq_lem {f g k : (ι → F) → F} (hf : LinearRecurrenceNs152 f) (hg : LinearRecurrenceNs152 g) (hk : LinearRecurrenceNs152 k) (p : F → F → F → Prop) :
    TensorLiouvilleNs122 1 fun x => propIndicator (p (f x) (g x) (k x)) := val hf hg hk fun a b c => propIndicator (p a b c)
lemma sum_prod_eq_lem_80 {J : Type} [Fintype J] {s : J → ℕ} {Φ : J → (ι → F) → ConvexMeasureNs1494} (h : ∀ j, TensorLiouvilleNs122 (s j) (Φ j)) :
    TensorLiouvilleNs122 (∑ j, s j) fun x => ∏ j, Φ j x := by
  choose A C iA iC arg rel h1 h2 h3 using h
  refine ⟨Σ j, A j, Σ j, C j, inferInstance, inferInstance,
    fun c t => (arg c.1 c.2 t).map id fun a => ⟨c.1, a⟩,
    fun c => rel c.1 c.2, by simpa using Finset.sum_le_sum fun j _ => h1 j,
    by simpa using Finset.sum_le_sum fun j _ => h2 j, fun x => ?_⟩
  refine ((Finset.prod_congr rfl fun j _ => h3 j x).trans (sum_prod_eq_lem_34 _).symm).trans
    (Finset.sum_congr rfl fun u _ => ?_)
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun c _ => ?_
  congr 1
  funext t
  dsimp only
  rcases arg j c t with i | a <;> rfl
lemma mul (h : TensorLiouvilleNs122 s Φ) (h' : TensorLiouvilleNs122 s' Ψ) : TensorLiouvilleNs122 (s + s') fun x => Φ x * Ψ x :=
  (sum_prod_eq_lem_80 (J := Bool) (s := fun b => cond b s s') (Φ := fun b => cond b Φ Ψ) fun b => by
    cases b
    exacts [h', h]).mono (by simp [Fintype.sum_bool]) fun x => by simp [Fintype.prod_bool]
lemma core_arithmetic_eq_lem_264 {p q : (ι → F) → Prop} (h : TensorLiouvilleNs122 s fun x => propIndicator (p x)) (h' : TensorLiouvilleNs122 s' fun x => propIndicator (q x)) :
    TensorLiouvilleNs122 (s + s') fun x => propIndicator (p x ∧ q x) := (h.mul h').mono le_rfl fun x => tensor_liouville_eq_zero_lem_10 _ _
lemma core_arithmetic_prop_lem_8 {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs122 s Φ) :
    TensorLiouvilleNs122 (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, inferInstance, fun c t => Equiv.sumAssoc _ _ _ (arg c t), rel,
    by simp; omega, by omega, fun x => ?_⟩
  refine Eq.trans ?_ (sum_eq_lem_2580 _).symm
  refine Finset.sum_congr rfl fun b _ => (h3 _).trans
    (Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun c _ => ?_)
  congr 1
  funext t
  dsimp only
  rcases arg c t with (i | b') | a' <;> rfl
lemma elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : TensorLiouvilleNs122 s fun x => propIndicator (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) :
    TensorLiouvilleNs122 (Fintype.card B + s) fun x => propIndicator (q x) :=
  h.core_arithmetic_prop_lem_8.mono le_rfl fun x => TensorLiouvilleNs80.sum_eq_lem_2570 (p := fun b => p (Sum.elim x b)) (f x) (e x)
end TensorLiouvilleNs122

private lemma tensor_liouville_iff_lem_28 (a : F) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma tensor_liouville_iff_lem_32 (a b c E C o : F) (A B : ℕ) :
    (((E = a + b ∧ (E = 0 → C = c)) ∧ (E = 1 → C = b)) ∧ (o = 1 ↔ A < B ∨ A = B ∧ C = 1)) ↔
      (E = a + b ∧ C = if a = b then c else b) ∧
        (o = 1 ↔ a.val + 2 * A < b.val + 2 * B ∨ a.val + 2 * A = b.val + 2 * B ∧ c = 1) := by
  refine (and_congr_left' ?_).trans (and_congr_right fun hE => iff_congr Iff.rfl ?_)
  · revert a b c E C
    decide
  · obtain ⟨-, rfl⟩ := hE
    rcases tensor_liouville_iff_lem_28 a with rfl | rfl <;> rcases tensor_liouville_iff_lem_28 b with rfl | rfl <;> rcases tensor_liouville_iff_lem_28 c with rfl | rfl <;>
      simp +decide [ZMod.val_one] <;> first | omega | (constructor <;> intro <;> omega)

lemma TensorLiouvilleNs80.TensorLiouvilleStruct24 (n : ℕ) : ∀ {ι : Type} {a b : (ι → F) → Fin n → F} {ci co : (ι → F) → F},
    (∀ i, LinearRecurrenceNs152 fun x => a x i) →
    (∀ i, LinearRecurrenceNs152 fun x => b x i) → LinearRecurrenceNs152 ci → LinearRecurrenceNs152 co →
    TensorLiouvilleNs122 (5 * n + 1) fun x =>
      propIndicator (co x = 1 ↔ matrixDef_726 (a x) < matrixDef_726 (b x) ∨ matrixDef_726 (a x) = matrixDef_726 (b x) ∧ ci x = 1) := by
  induction n with
  | zero =>
    intro ι a b ci co ha hb hci matrix_linear_eq_lem_10524
    exact TensorLiouvilleNs122.mono (TensorLiouvilleNs122.mvpoly_poly_eq_lem matrix_linear_eq_lem_10524 hci hci fun o c _ => (o = 1 ↔ c = 1)) le_rfl fun x => by simp [inj_sum_eq_lem_4]
  | succ n ih =>
    intro ι a b ci co ha hb hci matrix_linear_eq_lem_10524
    have E := LinearRecurrenceNs152.polynomialRingsDef_42 (ι := ι ⊕ Bool) (.inr false)
    have C := LinearRecurrenceNs152.polynomialRingsDef_42 (ι := ι ⊕ Bool) (.inr true)
    have hn : ∀ v : Fin (n + 1) → F, matrixDef_726 v = (v 0).val + 2 * matrixDef_726 fun i => v i.succ := fun v => by
      simp only [inj_sum_eq_lem_4, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    refine TensorLiouvilleNs122.mono (TensorLiouvilleNs122.elim (TensorLiouvilleNs122.core_arithmetic_eq_lem_264 (TensorLiouvilleNs122.core_arithmetic_eq_lem_264 (TensorLiouvilleNs122.core_arithmetic_eq_lem_264
      (TensorLiouvilleNs122.mvpoly_poly_eq_lem E ((ha 0).core_arithmetic_eq_lem_22754 Sum.inl) ((hb 0).core_arithmetic_eq_lem_22754 Sum.inl) fun e u v => e = u + v)
      (TensorLiouvilleNs122.mvpoly_poly_eq_lem E C (hci.core_arithmetic_eq_lem_22754 Sum.inl) fun e c d => e = 0 → c = d))
      (TensorLiouvilleNs122.mvpoly_poly_eq_lem E C ((hb 0).core_arithmetic_eq_lem_22754 Sum.inl) fun e c v => e = 1 → c = v))
      (ih (fun i => (ha i.succ).core_arithmetic_eq_lem_22754 Sum.inl) (fun i => (hb i.succ).core_arithmetic_eq_lem_22754 Sum.inl) C
        (matrix_linear_eq_lem_10524.core_arithmetic_eq_lem_22754 Sum.inl)))
      (fun x t => if t then (if a x 0 = b x 0 then ci x else b x 0) else a x 0 + b x 0)
      fun x t => ?_) (by simp only [Fintype.card_bool]; omega) fun _ => rfl
    rw [hn (a x), hn (b x), funext_iff, Bool.forall_bool]
    exact tensor_liouville_iff_lem_32 ..

private lemma tensor_liouville_iff_lem (t : Unit → F) (A B A' B' N : ℕ) (hA : A' < N) (hB : B' < N) :
    ((t () = 1 ↔ A' < B' ∨ A' = B' ∧ (0 : F) = 1) ∧ ((1 : F) = 1 ↔ A < B ∨ A = B ∧ t () = 1)) ↔
      t = (fun _ => Comp.propIndicator (A' < B')) ∧ A * N + A' < B * N + B' := by
  rw [show t = (fun _ => Comp.propIndicator (A' < B')) ↔ t () = Comp.propIndicator (A' < B') from
    ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩]
  generalize t () = u
  have key : A < B ∨ A = B ∧ A' < B' ↔ A * N + A' < B * N + B' := by
    rcases lt_trichotomy A B with h1 | rfl | h1
    · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this
      omega
    · omega
    · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this
      omega
  rcases tensor_liouville_iff_lem_28 u with rfl | rfl <;> by_cases hx : A' < B' <;> simp +decide [hx, Comp.propIndicator, ← key]

lemma TensorLiouvilleNs122.tensor_liouville_lt_lem [Nonempty ι] {n n'} {a b : (ι → F) → Fin n → F} {a' b' : (ι → F) → Fin n' → F}
    (ha : ∀ i, LinearRecurrenceNs152 fun x => a x i) (hb : ∀ i, LinearRecurrenceNs152 fun x => b x i) (ha' : ∀ i, LinearRecurrenceNs152 fun x => a' x i)
    (hb' : ∀ i, LinearRecurrenceNs152 fun x => b' x i) : TensorLiouvilleNs122 (5 * (n + n') + 3) fun x =>
      propIndicator (matrixDef_726 (a x) * 2 ^ n' + matrixDef_726 (a' x) < matrixDef_726 (b x) * 2 ^ n' + matrixDef_726 (b' x)) := by
  have u := LinearRecurrenceNs152.polynomialRingsDef_42 (ι := ι ⊕ Unit) (.inr ())
  exact TensorLiouvilleNs122.mono (TensorLiouvilleNs122.elim (TensorLiouvilleNs122.core_arithmetic_eq_lem_264 (TensorLiouvilleNs80.TensorLiouvilleStruct24 n' (fun i => (ha' i).core_arithmetic_eq_lem_22754 Sum.inl)
    (fun i => (hb' i).core_arithmetic_eq_lem_22754 Sum.inl) (LinearRecurrenceNs152.const 0) u)
    (TensorLiouvilleNs80.TensorLiouvilleStruct24 n (fun i => (ha i).core_arithmetic_eq_lem_22754 Sum.inl) (fun i => (hb i).core_arithmetic_eq_lem_22754 Sum.inl) u (LinearRecurrenceNs152.const 1)))
    (fun x _ => Comp.propIndicator (matrixDef_726 (a' x) < matrixDef_726 (b' x))) fun x t =>
      tensor_liouville_iff_lem t (matrixDef_726 (a x)) (matrixDef_726 (b x)) (matrixDef_726 (a' x)) (matrixDef_726 (b' x)) _ (sum_lt_lem_102 _) (sum_lt_lem_102 _))
    (by simp only [Fintype.card_unit]; omega) fun _ => rfl

lemma sum_prod_iff_lem (a : F) : propIndicator (a = 1) = a := Comp.tensor_liouville_eq_lem_104 a
lemma prod_eq_of_sum_lem_30 : TensorLiouvilleNs122 s Φ ↔ ∃ (A ArtinGaloisNs2926 : Type) (_ : Fintype A) (_ : Fintype ArtinGaloisNs2926) (arg : ArtinGaloisNs2926 → ArtinGaloisNs1916 → ι ⊕ A)
    (rel : ArtinGaloisNs2926 → CoreArithmeticNs638), card A ≤ s ∧ card ArtinGaloisNs2926 ≤ s ∧
    ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t) := Iff.rfl
lemma tensor_liouville_eq_lem_548 (h : TensorLiouvilleNs122 s Φ) (hs : s ≤ s') : TensorLiouvilleNs122 s' Φ := h.mono hs fun _ => rfl
lemma tensor_liouville_eq_lem_960 (h : TensorLiouvilleNs122 s Φ) (e : ∀ x, Ψ x = Φ x) : TensorLiouvilleNs122 s Ψ := h.mono le_rfl fun x => (e x).symm
lemma tensor_liouville_eq_lem_614 (h : TensorLiouvilleNs122 s Φ) (r : ι → κ) : TensorLiouvilleNs122 s fun x => Φ fun i => x (r i) :=
  h.comp fun i => LinearRecurrenceNs152.polynomialRingsDef_42 (r i)
lemma tensor_liouville_eq_lem_718 {f g k : (ι → F) → F} (hf : LinearRecurrenceNs152 f) (hg : LinearRecurrenceNs152 g) (hk : LinearRecurrenceNs152 k) (p : F → F → F → Prop) :
    TensorLiouvilleNs122 1 fun x => propIndicator (p (f x) (g x) (k x)) := TensorLiouvilleNs122.mvpoly_poly_eq_lem hf hg hk p
lemma card_prod_eq_lem_10 {J : Type} [Fintype J] {Φ : J → (ι → F) → ConvexMeasureNs1494} (h : ∀ j, TensorLiouvilleNs122 s (Φ j)) :
    TensorLiouvilleNs122 (Fintype.card J * s) fun x => ∏ j, Φ j x := (TensorLiouvilleNs122.sum_prod_eq_lem_80 h).mono (by simp) fun _ => rfl
lemma tensor_liouville_eq_lem_780 {p q : (ι → F) → Prop} (h : TensorLiouvilleNs122 s fun x => propIndicator (p x))
    (h' : TensorLiouvilleNs122 s' fun x => propIndicator (q x)) : TensorLiouvilleNs122 (s + s') fun x => propIndicator (p x ∧ q x) := h.core_arithmetic_eq_lem_264 h'
lemma card_eq_lem_458 {J : Type} [Fintype J] {p : J → (ι → F) → Prop}
    (h : ∀ j, TensorLiouvilleNs122 s fun x => propIndicator (p j x)) : TensorLiouvilleNs122 (Fintype.card J * s) fun x => propIndicator (∀ j, p j x) :=
  (card_prod_eq_lem_10 h).mono le_rfl fun x => prod_eq_lem_438 fun j => p j x
lemma tensor_liouville_prop_of_card_sum_lem {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs122 s Φ) :
    TensorLiouvilleNs122 (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := h.core_arithmetic_prop_lem_8
lemma card_eq_lem_180 {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : TensorLiouvilleNs122 s fun x => propIndicator (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) : TensorLiouvilleNs122 (Fintype.card B + s) fun x => propIndicator (q x) :=
  h.elim f e

lemma CoreArithmeticNs2252.use [Fintype κ] {g : (ι → F) → κ → F} (h : CoreArithmeticNs2252 s g) {Φ : (ι ⊕ κ → F) → ConvexMeasureNs1494}
    (h' : TensorLiouvilleNs122 s' Φ) : TensorLiouvilleNs122 (Fintype.card κ + (s + s')) fun x => Φ (Sum.elim x (g x)) :=
  tensor_liouville_eq_lem_960 (tensor_liouville_prop_of_card_sum_lem ((TensorLiouvilleNs122.lift h).mul h')) fun x => (sum_exists_lem_338 (g x) fun b => Φ (Sum.elim x b)).symm

def artinGaloisDef_56 {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
def convexMeasureDef_48 {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i : ℕ) : V :=
  if h : ∃ j, S j ∧ artinGaloisDef_56 S j = i then v h.choose else 0
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma abs_lt_lem_484 (h : S j) : artinGaloisDef_56 S j < #{j | S j} := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i => ?_).2 ⟨j, by simpa, by simp⟩)
  simp +contextual
lemma tensor_liouville_lt_lem_4 (h : S i) (h' : S j) (e : artinGaloisDef_56 S i = artinGaloisDef_56 S j) : i = j := by
  have key : ∀ {i j}, S i → Fintype.equivFin J i < Fintype.equivFin J j → artinGaloisDef_56 S i < artinGaloisDef_56 S j :=
    fun {i j} hi hij => Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun k hk => by
      simp at hk ⊢
      exact ⟨hk.1, hk.2.trans hij⟩).2 ⟨i, by simp [hi, hij], by simp⟩)
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with hl | hl | hl
  · exact absurd e (key h hl).ne
  · exact (Fintype.equivFin J).injective hl
  · exact absurd e (key h' hl).ne'
lemma tensor_liouville_exists_of_abs_lem {n : ℕ} (h : n < #{j | S j}) : ∃ j, S j ∧ artinGaloisDef_56 S j = n := by
  obtain ⟨j, hj, e⟩ := Finset.surj_on_of_inj_on_of_card_le (s := {j | S j})
    (t := Finset.range #{j | S j}) (fun j _ => artinGaloisDef_56 S j)
    (fun j hj => Finset.mem_range.2 (abs_lt_lem_484 (Finset.mem_filter.1 hj).2))
    (fun _ _ h1 h2 e => tensor_liouville_lt_lem_4 (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2 e) (by simp) n
    (Finset.mem_range.2 h)
  exact ⟨j, (Finset.mem_filter.1 hj).2, e.symm⟩
lemma tensor_liouville_exists_lem_44 (h : S j) : convexMeasureDef_48 S v (artinGaloisDef_56 S j) = v j := by
  have hx : ∃ i, S i ∧ artinGaloisDef_56 S i = artinGaloisDef_56 S j := ⟨j, h, rfl⟩
  rw [convexMeasureDef_48, dif_pos hx, tensor_liouville_lt_lem_4 hx.choose_spec.1 h hx.choose_spec.2]
lemma tensor_liouville_eq_zero_of_abs_lem_2 {n : ℕ} (h : #{j | S j} ≤ n) : convexMeasureDef_48 S v n = 0 := by
  rw [convexMeasureDef_48, dif_neg]
  rintro ⟨j, hj, e⟩
  have := abs_lt_lem_484 hj
  omega
end

end
end PlacedTensorLiouville.PlaquetteModels

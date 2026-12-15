module

public import Proofs.CombinatoricsGraph.TensorLiouvilleNs30ConvexMeasure4Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.TensorLiouvilleNs30
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable [Val] {H G IsCoreArithmeticEqPred2670 MatrixLinearNs1586 L Y P ι : Type} [Fintype H] [Fintype G] [Fintype IsCoreArithmeticEqPred2670] [Fintype MatrixLinearNs1586] [Fintype L] [Fintype Y]
  [Fintype P] [Nonempty ι] {κ σ R : ℕ}

structure ArtinGaloisNs1154 (H G IsCoreArithmeticEqPred2670 MatrixLinearNs1586 L Y : Type) [Fintype H] [Fintype G] [Fintype IsCoreArithmeticEqPred2670] [Fintype MatrixLinearNs1586] [Fintype L] [Fintype Y]
    (κ σ R : ℕ) : Prop where
  pos : 0 < card IsCoreArithmeticEqPred2670
  slots : 2 * κ ≤ card IsCoreArithmeticEqPred2670
  log : 2 * card IsCoreArithmeticEqPred2670 ≤ 2 ^ σ
  bits : card (CoreArithmeticNs2402 ⊕ MatrixLinearNs1586) + card (H × L) + card L + card ((H × G) × Y) + card H + 1 ≤ R

def tensor_liouville_prop_lem_2 (m R σ : ℕ) : ℕ := m * (R + σ + 1) * (σ + 1) ^ 2

omit [Val] in
lemma combinatorics_graph_le_lem_1210 (m R σ : ℕ) : m * R + m * (σ + 1) ≤ tensor_liouville_prop_lem_2 m R σ := by
  rw [tensor_liouville_prop_lem_2, ← mul_add, add_assoc]
  exact Nat.le_mul_of_pos_right _ (by positivity)

variable {T : CombinatoricsGraphNs932 H G MatrixLinearNs1586 L Y} (hd : TensorLiouvilleNs122 1 T.MatrixLinearNs2504) (core_arithmetic_eq_lem_15176 : ∀ v, TensorLiouvilleNs122 1 (T.zmodDef_386 v)) (hF : ArtinGaloisNs1154 H G IsCoreArithmeticEqPred2670 MatrixLinearNs1586 L Y κ σ R)
include hF

lemma combinatorics_graph_eq_lem_3218 {c : (ι → F) → IsCoreArithmeticEqPred2670 → CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 → F} (hc : ∀ j k, LinearRecurrenceNs152 (c · j k)) (s : tensorLiouvilleDef_140) :
    TensorLiouvilleNs122 (400 * tensor_liouville_prop_lem_2 (card IsCoreArithmeticEqPred2670) R σ) fun x => propIndicator (TensorLiouvilleNs76 κ s (c x)) := by
  refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_640 (w := σ) hc (by have := hF.log; have := hF.pos; omega) s) ?_
  have := combinatorics_graph_le_lem_1210 (card IsCoreArithmeticEqPred2670) R σ
  have := Nat.mul_le_mul_right (σ + 1) (show card IsCoreArithmeticEqPred2670 + 1 ≤ 2 * card IsCoreArithmeticEqPred2670 by have := hF.pos; omega)
  nlinarith [Nat.zero_le (card IsCoreArithmeticEqPred2670 * R)]

lemma combinatorics_graph_eq_lem_3440 {K : Type} [Fintype K] (hK : card K ≤ R) {act : (ι → F) → IsCoreArithmeticEqPred2670 → F} {val : (ι → F) → IsCoreArithmeticEqPred2670 → K → F}
    {out : (ι → F) → Fin (2 * κ) → K → F} (ha : ∀ j, LinearRecurrenceNs152 (act · j)) (h1 : ∀ j k, LinearRecurrenceNs152 (val · j k))
    (h2 : ∀ j k, LinearRecurrenceNs152 (out · j k)) : TensorLiouvilleNs122 (200000 * tensor_liouville_prop_lem_2 (card IsCoreArithmeticEqPred2670) R σ) fun x =>
      propIndicator (∀ i : Fin (2 * κ), out x i = convexMeasureDef_48 (act x · = 1) (val x) i) := by
  have := hF.slots
  refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_704 ι IsCoreArithmeticEqPred2670 K σ (2 * κ) act val out (by have := hF.log; omega) ha h1 h2) ?_
  calc _ ≤ 10 ^ 5 * (2 * card IsCoreArithmeticEqPred2670) * (R + σ + 1) * (σ + 1) ^ 2 := by gcongr; omega
    _ = _ := by rw [tensor_liouville_prop_lem_2]; ring

include hd in
lemma combinatorics_graph_eq_lem_708 {c : (ι → F) → IsCoreArithmeticEqPred2670 → CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 → F} {sl : (ι → F) → Fin (2 * κ) → H × L → F} (hc : ∀ j k, LinearRecurrenceNs152 (c · j k))
    (hs : ∀ j k, LinearRecurrenceNs152 (sl · j k)) : TensorLiouvilleNs122 (200003 * tensor_liouville_prop_lem_2 (card IsCoreArithmeticEqPred2670) R σ) fun x => T.zmodZmodDef_58 (c x) (sl x) := by
  have hb := hF.bits
  have w : ∀ t, LinearRecurrenceNs152 fun x : ι ⊕ IsCoreArithmeticEqPred2670 × H × L → F => x (.inr t) := fun t => LinearRecurrenceNs152.polynomialRingsDef_42 _
  refine tensor_liouville_eq_lem_548 (tensor_liouville_prop_of_card_sum_lem (B := IsCoreArithmeticEqPred2670 × H × L) ((tensor_liouville_eq_lem_780
    (card_eq_lem_458 fun q : IsCoreArithmeticEqPred2670 × H × L => tensor_liouville_eq_lem_718 ((hc q.1 fail).core_arithmetic_eq_lem_22754 Sum.inl) (w q) (w q) fun a b _ => a ≠ 1 → b = 0)
    (combinatorics_graph_eq_lem_3440 hF (K := H × L) (by omega) (fun j => (hc j fail).core_arithmetic_eq_lem_22754 Sum.inl) (fun j k => w (j, k))
      fun j k => (hs j k).core_arithmetic_eq_lem_22754 Sum.inl)).mul (card_prod_eq_lem_10 fun b : IsCoreArithmeticEqPred2670 => hd.comp
        (g := fun x => Sum.elim (c (fun i => x (.inl i)) b) fun p => x (.inr (b, p))) ?_))) ?_
  · rintro (k | k); exacts [(hc b k).core_arithmetic_eq_lem_22754 Sum.inl, w _]
  · have := combinatorics_graph_le_lem_1210 (card IsCoreArithmeticEqPred2670) R σ
    have := Nat.mul_le_mul_left (card IsCoreArithmeticEqPred2670) (show card (H × L) ≤ R by omega)
    have := Nat.mul_le_mul_left (card IsCoreArithmeticEqPred2670) (show 1 ≤ R by omega)
    rw [Fintype.card_prod IsCoreArithmeticEqPred2670]
    omega

include hd in
lemma combinatorics_graph_eq_lem_2816 (e : CoreArithmeticNs1872 κ H IsCoreArithmeticEqPred2670 MatrixLinearNs1586 L P) {Θ : (ι → F) → P → F} (hΘ : ∀ p, LinearRecurrenceNs152 (Θ · p)) :
    TensorLiouvilleNs122 (card P + 200403 * tensor_liouville_prop_lem_2 (card IsCoreArithmeticEqPred2670) R σ) fun x => T.matrix_linear_exists_of_poly_lem e (Θ x) :=
  tensor_liouville_eq_lem_548 ((card_eq_lem_458 fun p : P => tensor_liouville_eq_lem_718 (hΘ p) (hΘ p) (hΘ p) fun a _ _ => (¬ ∃ a, e a = p) → a = 0).mul
    ((combinatorics_graph_eq_lem_3218 hF (fun _ _ => hΘ _) none).mul (combinatorics_graph_eq_lem_708 hd hF (fun _ _ => hΘ _) fun _ _ => hΘ _))) (by omega)

include core_arithmetic_eq_lem_15176 in
lemma core_arithmetic_prop_lem_3148 (e : CoreArithmeticNs1872 κ H IsCoreArithmeticEqPred2670 MatrixLinearNs1586 L P) (v : H) {Θ : (ι → F) → P → F} {x : (ι → F) → IsCoreArithmeticEqPred2670 → L → F}
    {w : (ι → F) → IsCoreArithmeticEqPred2670 → (Bool × G) × Y → F} (hΘ : ∀ p, LinearRecurrenceNs152 (Θ · p)) (hx : ∀ b l, LinearRecurrenceNs152 (x · b l))
    (hw : ∀ b l, LinearRecurrenceNs152 (w · b l)) : TensorLiouvilleNs122 (200001 * tensor_liouville_prop_lem_2 (card IsCoreArithmeticEqPred2670) R σ) fun a => T.coreArithmeticDef_22 e v (Θ a) (x a) (w a) := by
  have hb := hF.bits
  refine tensor_liouville_eq_lem_548 ((combinatorics_graph_eq_lem_3440 hF (K := L) (by omega) (fun j => hΘ _) hx fun j k => hΘ _).mul
    (card_prod_eq_lem_10 fun b : IsCoreArithmeticEqPred2670 => (core_arithmetic_eq_lem_15176 v).comp
      (g := fun a => Sum.elim (fun k => Θ a (e (.inl (b, k)))) (Sum.elim (x a b) (w a b))) ?_)) ?_
  · rintro (k | k | k); exacts [hΘ _, hx _ _, hw _ _]
  · have := combinatorics_graph_le_lem_1210 (card IsCoreArithmeticEqPred2670) R σ
    have := Nat.mul_le_mul_left (card IsCoreArithmeticEqPred2670) (show 1 ≤ R by omega)
    omega

omit hF in
include hd core_arithmetic_eq_lem_15176 in
lemma sum_eq_lem_596 (fl : G → Equiv.Perm H) {c : (ι → F) → CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 → F} {x : (ι → F) → H × L → F} (hc : ∀ k, LinearRecurrenceNs152 (c · k))
    (hx : ∀ k, LinearRecurrenceNs152 (x · k)) : TensorLiouvilleNs122 (card ((H × G) × Y) + (1 + card H * 1)) fun a => ∑ u, T.core_arithmetic_eq_lem_17920 fl (c a) (x a) u := by
  refine tensor_liouville_prop_of_card_sum_lem (B := (H × G) × Y) ((hd.comp
    (g := fun a => Sum.elim (c fun i => a (.inl i)) (x fun i => a (.inl i))) ?_).mul (card_prod_eq_lem_10 fun v : H => (core_arithmetic_eq_lem_15176 v).comp
      (g := fun a => Sum.elim (c fun i => a (.inl i)) (Sum.elim (fun l => x (fun i => a (.inl i)) (v, l))
        fun p => a (.inr (convexMeasureDef_4 fl v p.1, p.2)))) ?_))
  · rintro (k | k); exacts [(hc k).core_arithmetic_eq_lem_22754 Sum.inl, (hx k).core_arithmetic_eq_lem_22754 Sum.inl]
  · rintro (k | k | k); exacts [(hc k).core_arithmetic_eq_lem_22754 Sum.inl, (hx _).core_arithmetic_eq_lem_22754 Sum.inl, LinearRecurrenceNs152.polynomialRingsDef_42 _]

include hd core_arithmetic_eq_lem_15176 in
lemma combinatorics_graph_eq_lem_3938 (fl : G → Equiv.Perm H) (s : tensorLiouvilleDef_140) {X : (ι → F) → IsCoreArithmeticEqPred2670 → H × L → F} (hX : ∀ b k, LinearRecurrenceNs152 (X · b k)) :
    TensorLiouvilleNs122 (402 * tensor_liouville_prop_lem_2 (card IsCoreArithmeticEqPred2670) R σ) fun a => T.core_arithmetic_eq_lem_23790 fl κ s (X a) := by
  have hb := hF.bits
  have w : ∀ t, LinearRecurrenceNs152 fun x : ι ⊕ IsCoreArithmeticEqPred2670 × (CoreArithmeticNs2402 ⊕ MatrixLinearNs1586) → F => x (.inr t) := fun t => LinearRecurrenceNs152.polynomialRingsDef_42 _
  refine (tensor_liouville_prop_of_card_sum_lem (B := IsCoreArithmeticEqPred2670 × (CoreArithmeticNs2402 ⊕ MatrixLinearNs1586)) ((combinatorics_graph_eq_lem_3218 hF (fun j k => w (j, k)) s).mul
    (card_prod_eq_lem_10 fun b : IsCoreArithmeticEqPred2670 => sum_eq_lem_596 hd core_arithmetic_eq_lem_15176 fl (fun k => w (b, k)) fun k => (hX b k).core_arithmetic_eq_lem_22754 Sum.inl))).mono ?_ fun a => ?_
  · have := combinatorics_graph_le_lem_1210 (card IsCoreArithmeticEqPred2670) R σ
    have := Nat.mul_le_mul_left (card IsCoreArithmeticEqPred2670) (show card (CoreArithmeticNs2402 ⊕ MatrixLinearNs1586) ≤ R by omega)
    have := Nat.mul_le_mul_left (card IsCoreArithmeticEqPred2670) (show card ((H × G) × Y) + (1 + card H * 1) ≤ R by omega)
    rw [Fintype.card_prod IsCoreArithmeticEqPred2670]
    omega
  · rw [CombinatoricsGraphNs932.core_arithmetic_eq_lem_23790, ← sum_eq_lem_208]; rfl

end
end PlacedTensorLiouville.PlaquetteModels.TensorLiouvilleNs30

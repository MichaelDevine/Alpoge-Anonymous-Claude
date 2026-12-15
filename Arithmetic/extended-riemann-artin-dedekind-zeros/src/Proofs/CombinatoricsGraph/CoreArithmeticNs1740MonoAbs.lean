module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic2562Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs1740
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

def monoAbsDef (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | κ + 1 => 2 ^ κ * a + 1

def ArtinGaloisNs950 (a κ n : ℕ) : Prop := monoAbsDef a κ ≤ n ∧ n < monoAbsDef a (κ + 1)

variable {a j k n κ w : ℕ}

lemma ArtinGaloisNs950.le (h : ArtinGaloisNs950 a κ n) : n ≤ 2 ^ κ * a := by
  exact Nat.lt_succ_iff.mp h.2

lemma core_arithmetic_exists_lem_438 (h : n ≤ 2 ^ j * a) : ∃ κ : Fin (j + 1), ArtinGaloisNs950 a κ n := by
  have hex : ∃ κ, n < monoAbsDef a (κ + 1) := ⟨j, Nat.lt_succ_of_le h⟩
  refine ⟨⟨Nat.find hex, Nat.lt_succ_of_le (Nat.find_min' hex (Nat.lt_succ_of_le h))⟩, ?_, Nat.find_spec hex⟩
  show monoAbsDef a (Nat.find hex) ≤ n
  rcases hκ : Nat.find hex with _ | m
  · exact Nat.zero_le _
  · exact Nat.le_of_not_lt (Nat.find_min hex (show m < Nat.find hex by omega))

lemma abs_le_lem_1788 (hκ : κ ≤ j + 1) (ha : a ≤ 2 ^ k) : monoAbsDef a κ < 2 ^ (j + k + 1 + 1) := by
  cases κ with
  | zero => show 0 < _; positivity
  | succ m =>
    have h1 : 2 ^ m * a ≤ 2 ^ (j + k) := by
      rw [pow_add]; exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) ha
    have h2 : 2 ^ (j + k + 1 + 1) = 4 * 2 ^ (j + k) := by ring
    have h3 : 0 < 2 ^ (j + k) := by positivity
    simp only [monoAbsDef]; omega

section
variable {G Q J ι : Type} [Fintype G] [Fintype Q] [Fintype J]

lemma sum_eq_lem_726 (S : G × Q × J → F) : wt S = ∑ p : G × Q, wt fun i => S (p.1, p.2, i) := by
  simp only [wt, Finset.card_filter, Fintype.sum_prod_type]

lemma core_arithmetic_le_lem_1036 {N : ℕ} (a0 : 0 < a) (hN : card G * card Q ≤ N) (S : G × Q × J → F) (h : wt S ≤ a * N) :
    2 ^ κ * wt (fun p : G × Q => (propIndicator (ArtinGaloisNs950 a κ (wt fun i => S (p.1, p.2, i))) : F)) ≤ 2 * N := by
  have hw : ∀ P : G × Q → Prop, wt (fun p : G × Q => (propIndicator (P p) : F)) = #{p | P p} := by
    intro P; simp only [wt, core_arithmetic_iff_lem_890]
  rw [hw]
  cases κ with
  | zero =>
    have h1 := Finset.card_le_univ ({p | ArtinGaloisNs950 a 0 (wt fun i => S (p.1, p.2, i))} : Finset (G × Q))
    rw [Fintype.card_prod] at h1
    simp only [pow_zero, one_mul]; omega
  | succ m =>
    set T := ({p | ArtinGaloisNs950 a (m + 1) (wt fun i => S (p.1, p.2, i))} : Finset (G × Q))
    have key : #T * (2 ^ m * a) ≤ a * N := calc
      #T * (2 ^ m * a) = ∑ p ∈ T, 2 ^ m * a := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ T, wt fun i => S (p.1, p.2, i) := Finset.sum_le_sum fun p hp => by
            have := (Finset.mem_filter.mp hp).2.1; simp only [monoAbsDef] at this; omega
      _ ≤ wt S := by
        rw [sum_eq_lem_726 S]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
      _ ≤ a * N := h
    have h2 : #T * 2 ^ m ≤ N := by
      have : a * (#T * 2 ^ m) ≤ a * N := by rw [show a * (#T * 2 ^ m) = #T * (2 ^ m * a) by ring]; exact key
      exact Nat.le_of_mul_le_mul_left this a0
    calc 2 ^ (m + 1) * #T = 2 * (#T * 2 ^ m) := by ring
      _ ≤ 2 * N := by omega

lemma core_arithmetic_lt_lem_730 {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, LinearRecurrenceNs152 (act · i)) (ho : LinearRecurrenceNs152 o)
    (matrix_eq_zero_lem_168 : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    TensorLiouvilleNs122 (20 * (card J + 1) * (w + 1)) fun x => propIndicator (o x = propIndicator (wt (act x) < n)) := by
  classical
  let B := Fin (card J + 1) × Fin (w + 1)
  have : Nonempty (ι ⊕ B) := ⟨.inr (0, 0)⟩
  have hct : ∀ (x : ι → F) (t : ℕ), matrix_linear_le_lem_368 (act x · = 1) t < 2 ^ (w + 1) := fun x t => by
    have : matrix_linear_le_lem_368 (act x · = 1) t ≤ card J := by unfold matrix_linear_le_lem_368; exact Finset.card_le_univ _
    omega
  have core_arithmetic_eq_lem_7230 : ∀ x : ι → F, #{j | act x j = 1} < 2 ^ (w + 1) := fun x =>
    (Finset.card_le_univ _).trans_lt matrix_eq_zero_lem_168
  have h1 := tensor_liouville_eq_lem_648 (ι := ι ⊕ B) (act := fun y => act fun i => y (.inl i))
    (r := fun y t k => y (.inr (t, k)))
    (fun j => by obtain ⟨i, φ, e⟩ := ha j; exact ⟨.inl i, φ, fun y => e _⟩)
    (fun t k => ⟨.inr (t, k), id, fun _ => rfl⟩)
  have h2 := TensorLiouvilleNs80.TensorLiouvilleStruct24 (w + 1) (ι := ι ⊕ B) (a := fun y k => y (.inr (Fin.last _, k)))
    (b := fun _ => normDef_18 (w + 1) n) (ci := fun _ => 0) (co := fun y => o fun i => y (.inl i))
    (fun k => ⟨.inr (Fin.last _, k), id, fun _ => rfl⟩)
    (fun k => ⟨.inr (0, 0), fun _ => normDef_18 (w + 1) n k, fun _ => rfl⟩)
    ⟨.inr (0, 0), fun _ => 0, fun _ => rfl⟩
    (by obtain ⟨i, φ, e⟩ := ho; exact ⟨.inl i, φ, fun y => e _⟩)
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 h1 h2) (fun x p => normDef_18 (w + 1) (matrix_linear_le_lem_368 (act x · = 1) p.1) p.2) fun x b => ?_) ?_
  · have h_eq_hyp_8556 : ∀ t : ℕ, matrixDef_726 (normDef_18 (w + 1) (matrix_linear_le_lem_368 (act x · = 1) t)) = matrix_linear_le_lem_368 (act x · = 1) t :=
      fun t => abs_le_lem_134 (hct x t)
    simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨hb, ho'⟩
      have hb' : b = fun p => normDef_18 (w + 1) (matrix_linear_le_lem_368 (act x · = 1) p.1) p.2 := by
        funext ⟨t, k⟩
        exact congrFun (core_arithmetic_eq_lem_9354 (hb t)) k
      refine ⟨hb', ?_⟩
      subst hb'
      rw [core_arithmetic_iff_lem_458, ho']
      simp [abs_eq_lem_686, abs_le_lem_134 hn, wt]
      convert Iff.rfl using 2
      rw [abs_le_lem_134]
      · congr
      · exact (Finset.card_le_univ _).trans_lt matrix_eq_zero_lem_168
    · rintro ⟨rfl, hq⟩
      refine ⟨fun t => h_eq_hyp_8556 t, ?_⟩
      rw [core_arithmetic_iff_lem_458] at hq
      rw [hq]; simp [abs_eq_lem_686, abs_le_lem_134 hn, wt]
      convert Iff.rfl using 2
      rw [abs_le_lem_134]
      · congr
      · exact (Finset.card_le_univ _).trans_lt matrix_eq_zero_lem_168
  · simp only [B, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (card J), Nat.zero_le w]

lemma core_arithmetic_eq_lem_14816 {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, LinearRecurrenceNs152 (act · i)) (ho : LinearRecurrenceNs152 o)
    (matrix_eq_zero_lem_168 : card J ≤ 2 ^ j * a) (hk : a ≤ 2 ^ k) (hκ : κ ≤ j) :
    TensorLiouvilleNs122 (50 * (card J + 1) * (j + k + 2)) fun x => propIndicator (o x = propIndicator (ArtinGaloisNs950 a κ (wt (act x)))) := by
  classical
  have : Nonempty (ι ⊕ Bool) := ⟨.inr false⟩
  have hJ' : card J < 2 ^ (j + k + 1 + 1) := by
    have : 2 ^ j * a ≤ 2 ^ (j + k) := by rw [pow_add]; exact Nat.mul_le_mul_left _ hk
    have h2 : 2 ^ (j + k + 1 + 1) = 4 * 2 ^ (j + k) := by ring
    have h3 : 0 < 2 ^ (j + k) := by positivity
    omega
  have ha' : ∀ i, LinearRecurrenceNs152 fun y : ι ⊕ Bool → F => act (fun l => y (.inl l)) i := fun i => by
    obtain ⟨l, φ, e⟩ := ha i; exact ⟨.inl l, φ, fun y => e _⟩
  have h1 := core_arithmetic_lt_lem_730 (o := fun y => y (.inr false)) (n := monoAbsDef a κ) ha' ⟨.inr false, id, fun _ => rfl⟩ hJ'
    (abs_le_lem_1788 (by omega) hk)
  have h2 := core_arithmetic_lt_lem_730 (o := fun y => y (.inr true)) (n := monoAbsDef a (κ + 1)) ha' ⟨.inr true, id, fun _ => rfl⟩ hJ'
    (abs_le_lem_1788 (by omega) hk)
  have h3 := tensor_liouville_eq_lem_718 (f := fun y : ι ⊕ Bool → F => o fun i => y (.inl i)) (g := fun y => y (.inr false))
    (k := fun y => y (.inr true)) (by obtain ⟨l, φ, e⟩ := ho; exact ⟨.inl l, φ, fun y => e _⟩)
    ⟨.inr false, id, fun _ => rfl⟩ ⟨.inr true, id, fun _ => rfl⟩ (fun o p q => (o = 1 ↔ p ≠ 1 ∧ q = 1))
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780 h1 h2) h3)
    (fun x b => if b then propIndicator (wt (act x) < monoAbsDef a (κ + 1)) else propIndicator (wt (act x) < monoAbsDef a κ)) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨⟨hf, ht⟩, hc⟩
      refine ⟨funext fun b' => ?_, ?_⟩
      · cases b' <;> simp [hf, ht]
      · rw [core_arithmetic_iff_lem_458, hc, hf, ht]
        simp only [ne_eq, core_arithmetic_iff_lem_890, ArtinGaloisNs950, not_lt]
    · rintro ⟨rfl, hq⟩
      rw [core_arithmetic_iff_lem_458] at hq
      simp only [Bool.false_eq_true, ↓reduceIte, true_and, hq, ne_eq, core_arithmetic_iff_lem_890, ArtinGaloisNs950, not_lt]
  · simp only [Fintype.card_bool]
    nlinarith [Nat.zero_le (card J), Nat.zero_le (j + k)]

end

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs1740

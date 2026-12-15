module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs3738
public import Proofs.CoreArithmetic.CoreArithmeticNs1740AlgClosureLoc10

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

lemma core_arithmetic_eq_lem_25108 {T s : ℕ} {ι B : Type} [Fintype B] {p : (BitHypercube T → ι ⊕ B → F) → Prop} {q : (BitHypercube T → ι → F) → Prop}
    (h : TensorLiouvilleNs180 s fun x => propIndicator (p x)) (f : (BitHypercube T → ι → F) → BitHypercube T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : TensorLiouvilleNs180 (card B + s) fun x => propIndicator (q x) :=
  tensor_liouville_eq_lem_310 (tensor_liouville_eq_of_sum_lem_2 h) le_rfl fun x => (PlaquetteModels.TensorLiouvilleNs80.sum_eq_lem_2570 _ (e x)).symm

lemma core_arithmetic_eq_lem_5054 {T s a : ℕ} {ι κ A : Type} [Fintype A] {f : (BitHypercube T → ι → F) → ConvexMeasureNs1494} {g : (BitHypercube T → κ → F) → ConvexMeasureNs1494}
    {P : (BitHypercube T → ι → F) → Prop} (U : (BitHypercube T → ι → F) → BitHypercube T → A → F) (hA : card A ≤ a)
    (hL : IsTensorLiouvilleEqPred28 s 0 fun x : BitHypercube T → ι ⊕ A → F =>
      propIndicator (P (fun h i => x h (.inl i)) ∧ (fun h i => x h (.inr i)) = U fun h i => x h (.inl i)))
    (r : (ι ⊕ A → F) → κ → F) (hr : ∀ k, LinearRecurrenceNs152 (r · k)) (e : ∀ x, P x → f x = g fun h => r (Sum.elim (x h) (U x h))) :
    CoreArithmeticNs3216 s 0 a (fun x => propIndicator (P x) * f x) g := by
  refine ⟨A, inferInstance, _, r, hA, hL, fun _ => TensorLiouvilleNs178.propIndicator _, hr, fun x => ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, prod_eq_lem_524, mul_assoc, ← mul_sum]
  rw [sum_exists_lem_338 (U x) fun u => g fun h => r (Sum.elim (x h) (u h))]
  by_cases h : P x
  · rw [e x h]
  · rw [core_arithmetic_eq_zero_lem_742 h, zero_mul, zero_mul]

lemma core_arithmetic_le_lem_3018 {c d j W a t k T P q n : ℕ} (hq : q ≤ W) (hn : n ≤ c * (j + 1) * P * a) (hT : T ≤ a * (t + 1))
    (a0 : 0 < a) (P0 : 0 < P) :
    q * (1 + n * (2 + t)) + (q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) +
      d * (j + 1) ^ 4 * W * (n * (2 + t) + T + 1)) ≤
      (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) := by
  obtain ⟨u, hu⟩ : ∃ u, u = P * a * (t + k + 1) := ⟨_, rfl⟩
  have u1 : a * (t + 1) ≤ u := by
    rw [hu, mul_assoc]; exact le_trans (by gcongr; omega) (Nat.le_mul_of_pos_left _ P0)
  have u0 : 0 < a * (t + 1) := by positivity
  have h1 : n * (2 + t) ≤ 2 * c * (j + 1) * u :=
    (Nat.mul_le_mul hn (show 2 + t ≤ 2 * (t + k + 1) by omega)).trans_eq (by rw [hu]; ring)
  have h2 : u ≤ (j + 1) * u := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : n * (2 + t) + T + 1 ≤ (2 * c + 2) * ((j + 1) * u) := by linarith
  have matrix_linear_le_lem_512 : ∀ e ≤ 4, (j + 1) ^ e ≤ (j + 1) ^ 4 := fun e h => Nat.pow_le_pow_right (by omega) h
  have h4 : q * (1 + n * (2 + t)) ≤ W * ((j + 1) ^ 4 * ((2 * c + 2) * ((j + 1) * u))) :=
    Nat.mul_le_mul hq (le_trans (by omega) (h3.trans (Nat.le_mul_of_pos_left _ (by positivity))))
  have h5 : q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) ≤ W * (c * ((j + 1) ^ 4 * ((j + 1) * u))) :=
    Nat.mul_le_mul hq (le_trans (le_of_eq (by rw [hu]; ring))
      (Nat.mul_le_mul_left c (Nat.mul_le_mul_right ((j + 1) * u) (matrix_linear_le_lem_512 1 (by omega)))))
  have core_arithmetic_eq_lem_23628 := Nat.mul_le_mul_left (d * (j + 1) ^ 4 * W) h3
  rw [show (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) =
    (d + 1) * (3 * c + 2) * (W * ((j + 1) ^ 4 * ((j + 1) * u))) by rw [hu]; ring]
  have : 0 ≤ d * c * (W * ((j + 1) ^ 4 * ((j + 1) * u))) := Nat.zero_le _
  linarith

lemma core_arithmetic_exists_lem_400 : ∃ c, ∀ (T W a j k κ : ℕ) (Q J WittSubspaceNs754 Kv : Type) [Fintype Q] [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T →
    T ≤ a * (card WittSubspaceNs754 + card Kv + 1) →
    ∃ (Q₁ J₁ : Type) (_ : Fintype Q₁) (_ : Fintype J₁) (CoreArithmeticNs3170 : (BitHypercube T × Q × J → F) → Prop)
      (Z : (BitHypercube T → Q × J × AlgClosureLoc10 WittSubspaceNs754 Kv → F) → BitHypercube T → Q₁ × J₁ × AlgClosureLoc10 WittSubspaceNs754 Kv → F),
      2 ^ κ * card Q₁ ≤ c * (j + 1) ^ 3 * W ∧ card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → CoreArithmeticNs3170 S) ∧
      (∀ x, CoreArithmeticNs3170 (fun p => x p.1 (p.2.1, p.2.2, arithmeticAction)) → prodDef_10 (Z x) =
        ∏ g, ∏ q, if ArtinGaloisNs950 a κ (wt fun i => x g (q, i, arithmeticAction)) then CoreArithmeticInjNs2 fun p => x g (q, p) else 1) ∧
      TensorLiouvilleNs180 (c * (j + 1) ^ 5 * 2 ^ j * W * a * (card WittSubspaceNs754 + card Kv + k + 1))
        fun x : BitHypercube T → Q × J × AlgClosureLoc10 WittSubspaceNs754 Kv ⊕ Q₁ × J₁ × AlgClosureLoc10 WittSubspaceNs754 Kv → F =>
          propIndicator (CoreArithmeticNs3170 (fun p => x p.1 (.inl (p.2.1, p.2.2, arithmeticAction))) ∧
            (fun g p => x g (.inr p)) = Z fun g p => x g (.inl p)) := by
  obtain ⟨c, H⟩ := core_arithmetic_exists_lem_1320
  obtain ⟨d, D⟩ := coreArithmeticDef_2396
  refine ⟨(d + 1) * (3 * c + 2), fun T W a j k κ Q J WittSubspaceNs754 Kv _ _ _ _ hQ matrix_eq_zero_lem_168 hk a0 hκ hW hW' hT => ?_⟩
  obtain ⟨J₁, _, Y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := H a j k κ J WittSubspaceNs754 Kv matrix_eq_zero_lem_168 hk a0 hκ
  obtain ⟨Q₁, _, ArtinGaloisNs636, ν, d1, d2, d3, core_arithmetic_le_lem_3474⟩ := D T W j κ Q (J₁ × AlgClosureLoc10 WittSubspaceNs754 Kv) hQ hκ hW hW'
  let fl : (BitHypercube T × Q × J → F) → BitHypercube T × Q → F := fun S p => propIndicator (ArtinGaloisNs950 a κ (wt fun i => S (p.1, p.2, i)))
  let fx : (BitHypercube T → Q × J × AlgClosureLoc10 WittSubspaceNs754 Kv → F) → BitHypercube T × Q → F := fun x => fl fun p => x p.1 (p.2.1, p.2.2, arithmeticAction)
  refine ⟨Q₁, J₁, inferInstance, inferInstance, fun S => ArtinGaloisNs636 (fl S),
    fun x g p => IsSumEqZeroPred6 (fx x) (ν (fx x)) (fun r => Y (fun s => x r.1 (r.2, s)) p.2) (g, p.1),
    d1.trans (by gcongr; nlinarith), core_arithmetic_le_lem_1694.trans (by gcongr; nlinarith), fun S h => d2 _ ?_, fun x h => ?_, ?_⟩
  · rw [mul_assoc] at h ⊢
    exact core_arithmetic_le_lem_1036 a0 (by simpa [mul_comm] using hQ) S h
  · rw [prodDef_10, ← Fintype.prod_prod_type', ← Fintype.prod_prod_type']
    refine (prod_eq_of_abs_lem (d3 _ h) (fun r => Y fun s => x r.1 (r.2, s)) CoreArithmeticInjNs2 (abs_eq_lem_830 fun _ => zero_ne_one)).trans
      (prod_congr rfl fun r _ => ?_)
    by_cases q : ArtinGaloisNs950 a κ (wt fun i => x r.1 (r.2, i, arithmeticAction))
    · rw [ite_eq_left q, ite_eq_left (core_arithmetic_eq_zero_lem_194 q), y2 _ q]
    · rw [ite_eq_right q, ite_eq_right fun o => q (core_arithmetic_iff_lem_890.1 o)]
  refine matrixMatrixDef_14.mono (core_arithmetic_eq_lem_25108 (B := Q × (Unit ⊕ J₁ × AlgClosureLoc10 WittSubspaceNs754 Kv)) (tensor_liouville_eq_lem_310 (matrix_eq_lem_692 (matrixMatrixDef_14.loc (card_eq_lem_458 fun q : Q =>
    tensor_liouville_eq_lem_614 h_val_hyp_172 (Sum.elim (fun s => .inl (.inl (q, s))) fun s => .inr (q, s))))
    (tensor_liouville_eq_lem_668 (f := fun x => Sum.elim (fun q => x (.inr (q, .inl ()))) fun p =>
      p.1.elim (fun q => x (.inr (q, .inr p.2))) fun q => x (.inl (.inr (q, p.2)))) core_arithmetic_le_lem_3474 ?_)) le_rfl
      fun x => by rw [prod_eq_lem_438, tensor_liouville_eq_zero_lem_10])
    (fun x g p => Sum.elim (fun _ => fx (fun g s => x g (.inl s)) (g, p.1)) (Y fun s => x g (.inl (p.1, s))) p.2)
    fun x b => ?_) ?_
  · rintro (q | ⟨q | q, p⟩) <;> exact .polynomialRingsDef_42 _
  · simp only [Sum.elim_inl, Sum.elim_inr]
    refine (and_congr_left' ⟨fun h => funext₂ fun g p => congrFun (h g p.1) p.2, fun h g q => h ▸ rfl⟩).trans
      (and_congr_right ?_)
    rintro rfl
    exact and_congr_right' ⟨fun h => funext₂ fun g p => h g p.1 p.2, fun h g q p => congrFun₂ h g (q, p)⟩
  · have e : card (AlgClosureLoc10 WittSubspaceNs754 Kv) = 2 + (card WittSubspaceNs754 + card Kv) := by simp [add_assoc]
    simp only [Fintype.card_prod, e, Fintype.card_sum (α := Unit),           Fintype.card_unit]
    exact core_arithmetic_le_lem_3018 hQ (core_arithmetic_le_lem_1694.trans (by gcongr)) hT a0 (Nat.two_pow_pos      j)

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs1740

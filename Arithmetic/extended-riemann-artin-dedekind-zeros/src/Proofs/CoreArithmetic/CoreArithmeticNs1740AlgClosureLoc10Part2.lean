module

public import Proofs.CoreArithmetic.PlaquetteModelsTendstoCardNcardPart2
public import Proofs.CombinatoricsGraph.CoreArithmeticNs1740MonoAbs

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

abbrev AlgClosureLoc10 (WittSubspaceNs754 Kv : Type) := (Bool ⊕ WittSubspaceNs754) ⊕ Kv
abbrev arithmeticAction {WittSubspaceNs754 Kv : Type} : AlgClosureLoc10 WittSubspaceNs754 Kv := .inl (.inl true)

section
variable {J P V WittSubspaceNs754 Kv : Type} [Fintype J] {S : J → F} {ν : J → P}

lemma core_arithmetic_exists_of_abs_lem_8 (h : Set.InjOn ν {i | S i = 1}) {i : J} (hi : S i = 1) (v : J → F) :
    IsSumEqZeroPred6 S ν v (ν i) = v i := by
  rw [IsSumEqZeroPred6, Fintype.sum_eq_single i fun j hj => by
    rw [core_arithmetic_eq_zero_lem_742 fun e => hj (h e.1 hi e.2), zero_mul]]
  simp [hi]

lemma core_arithmetic_eq_zero_lem_668 {p : P} (h : ¬ ∃ i, S i = 1 ∧ ν i = p) (v : J → F) : IsSumEqZeroPred6 S ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [core_arithmetic_eq_zero_lem_742 fun e => h ⟨j, e⟩, zero_mul]

lemma abs_eq_lem_830 {x : P × AlgClosureLoc10 WittSubspaceNs754 Kv → F} (h : ∀ i, x (i, arithmeticAction) ≠ 1) : CoreArithmeticInjNs2 x = 1 :=
  core_arithmetic_eq_zero_lem_194 ⟨fun i hi => absurd hi (h i), fun i _ m => absurd m.1 (h i)⟩

lemma core_arithmetic_eq_of_abs_lem_16 (x : J × AlgClosureLoc10 WittSubspaceNs754 Kv → F) (hS : ∀ i, S i = x (i, arithmeticAction))
    (h : Set.InjOn ν {i | S i = 1}) :
    CoreArithmeticInjNs2 (fun p : P × AlgClosureLoc10 WittSubspaceNs754 Kv => IsSumEqZeroPred6 S ν (fun i => x (i, p.2)) p.1) = CoreArithmeticInjNs2 x := by
  rw [core_arithmetic_prop_lem_2592 (K := Unit) (fun _ => x) _ (fun _ => ν) (fun p hp => by_contra fun n =>
    zero_ne_one ((core_arithmetic_eq_zero_lem_668 (fun ⟨i, a, b⟩ => n ⟨(), i, (hS i).symm.trans a, b⟩) _).symm.trans
      hp)) fun _ i hi => ?_, Fintype.prod_unique]
  have e := core_arithmetic_exists_of_abs_lem_8 h ((hS _).trans hi)
  exact ⟨fun _ => e _, fun _ => e _, fun _ _ _ => rfl, fun j hj =>
    ⟨h ((hS _).trans hi) ((hS _).trans hj), forall_congr' fun _ => by
      dsimp only; rw [e, core_arithmetic_exists_of_abs_lem_8 h ((hS _).trans hj)]⟩⟩

lemma prod_eq_of_abs_lem [Fintype P] (h : Set.InjOn ν {i | S i = 1}) (Y : J → V → F)
    (Φ : (V → F) → ConvexMeasureNs1494) (h0 : Φ 0 = 1) :
    ∏ p, Φ (fun c => IsSumEqZeroPred6 S ν (Y · c) p) = ∏ i, if S i = 1 then Φ (Y i) else 1 := by
  rw [← prod_filter]
  refine (prod_of_injOn ν (by simpa using h)
    (fun _ _ => mem_univ _) (fun p _ hp => ?_) fun i hi => ?_).symm
  · rw [← h0]; congr 1; funext c
    exact core_arithmetic_eq_zero_lem_668 (fun ⟨i, a, b⟩ => hp ⟨i, by simpa using a, b⟩) _
  · congr 1; funext c; exact (core_arithmetic_exists_of_abs_lem_8 h (by simpa using hi) (Y · c)).symm
end

lemma core_arithmetic_exists_lem_1320 : ∃ c, ∀ (a j k κ : ℕ) (J WittSubspaceNs754 Kv : Type) [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv],
    card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j →
    ∃ (J₁ : Type) (_ : Fintype J₁) (Y : (J × AlgClosureLoc10 WittSubspaceNs754 Kv → F) → J₁ × AlgClosureLoc10 WittSubspaceNs754 Kv → F),
      card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ x, ArtinGaloisNs950 a κ (wt fun i => x (i, arithmeticAction)) → CoreArithmeticInjNs2 (Y x) = CoreArithmeticInjNs2 x) ∧
      CoreArithmeticNs2252 (c * (j + 1) ^ 2 * 2 ^ j * a * (card WittSubspaceNs754 + card Kv + k + 1))
        fun x => Sum.elim (fun _ : Unit => propIndicator (ArtinGaloisNs950 a κ (wt fun i => x (i, arithmeticAction)))) (Y x) := by
  obtain ⟨c, hc⟩ := convex_measure_le_lem_46
  refine ⟨60 * c + 300, fun a j k κ J WittSubspaceNs754 Kv _ _ _ matrix_eq_zero_lem_168 ha a0 hκ => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  have hJ' : card J ≤ 2 ^ i * (2 ^ κ * a) := matrix_eq_zero_lem_168.trans_eq (by rw [pow_add]; ring)
  obtain ⟨J₁, _, ν, c1, c2, matrix_linear_eq_lem_12938⟩ := hc J (AlgClosureLoc10 WittSubspaceNs754 Kv) i (2 ^ κ * a) (κ + k) hJ'
    (by rw [pow_add]; exact Nat.mul_le_mul_left _ ha)
  refine ⟨J₁, inferInstance, fun x => if ArtinGaloisNs950 a κ (wt fun i => x (i, arithmeticAction)) then
      fun q => IsSumEqZeroPred6 (fun i => x (i, arithmeticAction)) (ν fun i => x (i, arithmeticAction)) (fun i => x (i, q.2)) q.1
    else 0, ?_, fun x hx => ?_, ?_⟩
  · exact c1.trans (by rw [← mul_assoc]; gcongr <;> omega)
  · simp only [hx, ↓reduceIte]; exact core_arithmetic_eq_of_abs_lem_16 x (fun _ => rfl) (c2 _ hx.le)
  unfold CoreArithmeticNs2252
  refine TensorLiouvilleNs122.mono (TensorLiouvilleNs122.mul (core_arithmetic_eq_lem_14816 (act := fun z i => z (.inl (i, arithmeticAction)))
    (o := fun z => z (.inr (.inl ()))) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (LinearRecurrenceNs152.polynomialRingsDef_42 _) matrix_eq_zero_lem_168 ha hκ)
    (core_arithmetic_eq_lem_6644 (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (.inl ())))
    (tensor_liouville_eq_lem_614 matrix_linear_eq_lem_12938 (Sum.elim (fun j => .inl (j, arithmeticAction)) fun q => Sum.elim (fun j => .inl (j, q.2))
      (fun p => .inr (.inr (p, q.2))) q.1))
    (core_arithmetic_eq_lem_4814 (f := fun z q => z (.inr (.inr q))) (g := fun _ _ => 0) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)
      fun _ => (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (.inl ()))).map fun _ => 0))) ?_ fun z => ?_
  · have e1 : card J₁ ≤ c * (κ + i + 1) * (2 ^ i * (2 ^ κ * a)) :=
      c1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left c (by omega))
        (Nat.le_mul_of_pos_left _ (by positivity)))
    have e2 : 0 < 2 ^ i * (2 ^ κ * a) := by positivity
    have hM : κ + i + k + 1 + (card WittSubspaceNs754 + card Kv) ≤ (κ + i + 1) * (card WittSubspaceNs754 + card Kv + k + 1) := by
      nlinarith [Nat.zero_le ((κ + i) * (card WittSubspaceNs754 + card Kv + k))]
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool]
    calc _ ≤ (60 * c + 300) * ((κ + i + 1) * ((2 ^ i * (2 ^ κ * a)) *
          ((κ + i + 1) * (card WittSubspaceNs754 + card Kv + k + 1)))) := ?_
      _ = _ := by ring
    generalize 2 ^ i * (2 ^ κ * a) = N at hJ' e1 e2 ⊢
    generalize (κ + i + 1) * (card WittSubspaceNs754 + card Kv + k + 1) = M at hM ⊢
    calc _ ≤ 50 * (2 * N) * (2 * M) + (10 * (c * (κ + i + 1) * N * (3 * M)) +
          10 * (c * (κ + i + 1) * N * (3 * M))) := by gcongr <;> omega
      _ ≤ _ := by nlinarith [Nat.le_mul_of_pos_left (N * M) (show 0 < κ + i + 1 by omega),
        Nat.zero_le (N * M)]
  · have key : ∀ g h : Unit ⊕ J₁ × AlgClosureLoc10 WittSubspaceNs754 Kv → F,
        g = h ↔ g (.inl ()) = h (.inl ()) ∧ ∀ q, g (.inr q) = h (.inr q) :=
      fun _ _ => ⟨fun e => e ▸ ⟨rfl, fun _ => rfl⟩, fun ⟨a, b⟩ => funext fun t => by
        rcases t with _ | q; exacts [a, b q]⟩
    simp only [core_arithmetic_eq_lem_15616, tensor_liouville_eq_zero_lem_10, key, Sum.elim_inl, Sum.elim_inr]
    refine core_arithmetic_eq_lem_7614 ?_
    by_cases hC : ArtinGaloisNs950 a κ (wt fun i => z (.inl (i, arithmeticAction))) <;>
      by_cases ho : z (.inr (.inl ())) = 1 <;>
      simp [hC, ho, ArtinGaloisNs950.le, IsSumEqZeroPred6, funext_iff, Prod.forall]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs1740

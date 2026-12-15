module

public import Proofs.CoreArithmetic.PlaquetteModelsTendstoCardNcard
public import Proofs.CoreArithmetic.CoreArithmeticNs1740MonoAbs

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

lemma core_arithmetic_exists_of_abs_lem_8 (h : Set.InjOn ν {i | S i = 1}) {i : J} (hi : S i = 1) (v : J → F) : IsSumEqZeroPred6 S ν v (ν i) = v i := by
  rw [IsSumEqZeroPred6, Fintype.sum_eq_single i fun j n => mul_eq_zero_of_left (core_arithmetic_eq_zero_lem_742 fun o => n (h o.1 hi o.2)) _,
    core_arithmetic_eq_zero_lem_194 ⟨hi, rfl⟩, one_mul]

lemma core_arithmetic_eq_zero_lem_668 {p : P} (h : ¬ ∃ i, S i = 1 ∧ ν i = p) (v : J → F) : IsSumEqZeroPred6 S ν v p = 0 :=
  sum_eq_zero fun i _ => mul_eq_zero_of_left (core_arithmetic_eq_zero_lem_742 fun o => h ⟨i, o⟩) _

lemma abs_eq_lem_830 {x : P × AlgClosureLoc10 WittSubspaceNs754 Kv → F} (h : ∀ i, x (i, arithmeticAction) ≠ 1) : CoreArithmeticInjNs2 x = 1 :=
  core_arithmetic_eq_zero_lem_194 ⟨fun i m => absurd m (h i), fun i _ m => absurd m.1 (h i)⟩

lemma core_arithmetic_eq_of_abs_lem_16 (x : J × AlgClosureLoc10 WittSubspaceNs754 Kv → F) (hS : ∀ i, S i = x (i, arithmeticAction)) (h : Set.InjOn ν {i | S i = 1}) :
    CoreArithmeticInjNs2 (fun p : P × AlgClosureLoc10 WittSubspaceNs754 Kv => IsSumEqZeroPred6 S ν (fun i => x (i, p.2)) p.1) = CoreArithmeticInjNs2 x := by
  have q : ∀ i, x (i, arithmeticAction) = 1 → ∀ c, IsSumEqZeroPred6 S ν (fun i => x (i, c)) (ν i) = x (i, c) :=
    fun i m c => core_arithmetic_exists_of_abs_lem_8 h ((hS i).trans m) _
  refine (core_arithmetic_prop_lem_2592 (K := Unit) (fun _ => x) _ (fun _ => ν) (fun p m => ?_) fun _ i m => ⟨fun _ => q i m _,
    fun _ => q i m _, fun _ _ _ => rfl, fun j m' => ⟨fun o => h ((hS i).trans m) ((hS j).trans m') o,
    by simp only [q i m, q j m']⟩⟩).trans (Fintype.prod_unique _)
  by_contra n
  refine zero_ne_one ((core_arithmetic_eq_zero_lem_668 (fun ⟨i, a, b⟩ => n ⟨(), i, (hS i).symm.trans a, b⟩) _).symm.trans m)

lemma prod_eq_of_abs_lem [Fintype P] (h : Set.InjOn ν {i | S i = 1}) (Y : J → V → F) (Φ : (V → F) → ConvexMeasureNs1494) (h0 : Φ 0 = 1) :
    ∏ p, Φ (fun c => IsSumEqZeroPred6 S ν (Y · c) p) = ∏ i, if S i = 1 then Φ (Y i) else 1 := by
  rw [← prod_filter]
  refine (prod_of_injOn ν (by simpa using h) (by simp) (fun p _ n => ?_) fun i m => ?_).symm
  · rw [← h0]
    exact congrArg Φ (funext fun c => core_arithmetic_eq_zero_lem_668 (by simpa using n) _)
  · exact congrArg Φ (funext fun c => (core_arithmetic_exists_of_abs_lem_8 h (mem_filter.1 m).2 (Y · c)).symm)
end

lemma core_arithmetic_exists_lem_1320 : ∃ c, ∀ (a j k κ : ℕ) (J WittSubspaceNs754 Kv : Type) [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv],
    card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j →
    ∃ (J₁ : Type) (_ : Fintype J₁) (Y : (J × AlgClosureLoc10 WittSubspaceNs754 Kv → F) → J₁ × AlgClosureLoc10 WittSubspaceNs754 Kv → F), card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ x, ArtinGaloisNs950 a κ (wt fun i => x (i, arithmeticAction)) → CoreArithmeticInjNs2 (Y x) = CoreArithmeticInjNs2 x) ∧
      CoreArithmeticNs2252 (c * (j + 1) ^ 2 * 2 ^ j * a * (card WittSubspaceNs754 + card Kv + k + 1))
        fun x => Sum.elim (fun _ : Unit => propIndicator (ArtinGaloisNs950 a κ (wt fun i => x (i, arithmeticAction)))) (Y x) := by
  obtain ⟨c, H⟩ := convex_measure_le_lem_46
  refine ⟨60 * c + 300, fun a j k κ J WittSubspaceNs754 Kv _ _ _ matrix_eq_zero_lem_168 hk a0 hκ => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  obtain ⟨J₁, _, ν, c1, c2, matrix_linear_eq_lem_12938⟩ := H J (AlgClosureLoc10 WittSubspaceNs754 Kv) i (2 ^ κ * a) (κ + k) (matrix_eq_zero_lem_168.trans_eq (by ring))
    (by rw [pow_add]; exact Nat.mul_le_mul_left _ hk)
  refine ⟨J₁, inferInstance, fun x p => if ArtinGaloisNs950 a κ (wt fun i => x (i, arithmeticAction)) then
    IsSumEqZeroPred6 (fun i => x (i, arithmeticAction)) (ν fun i => x (i, arithmeticAction)) (fun i => x (i, p.2)) p.1 else 0,
    c1.trans (by rw [mul_assoc (_ * _)]; gcongr <;> omega), fun x h => ?_, ?_⟩
  · simp only [h, ite_true]
    exact core_arithmetic_eq_of_abs_lem_16 x (fun _ => rfl) (c2 _ h.le)
  have fl : LinearRecurrenceNs152 fun x : J × AlgClosureLoc10 WittSubspaceNs754 Kv ⊕ Unit ⊕ J₁ × AlgClosureLoc10 WittSubspaceNs754 Kv → F => x (.inr (.inl ())) := .polynomialRingsDef_42 _
  refine ((core_arithmetic_eq_lem_14816 (act := fun x i => x (.inl (i, arithmeticAction))) (fun _ => .polynomialRingsDef_42 _) fl matrix_eq_zero_lem_168 hk hκ).mul (core_arithmetic_eq_lem_6644 fl
    (tensor_liouville_eq_lem_614 matrix_linear_eq_lem_12938 (Sum.elim (fun i => .inl (i, arithmeticAction)) fun p =>
      p.1.elim (fun i => .inl (i, p.2)) fun i => .inr (.inr (i, p.2))))
    (core_arithmetic_eq_lem_4814 (f := fun x p => x (.inr (.inr p))) (g := fun _ _ => 0) (fun _ => .polynomialRingsDef_42 _) fun _ => .const _))).mono
    ?_ fun x => ?_
  · have e : card (AlgClosureLoc10 WittSubspaceNs754 Kv) = 2 + card WittSubspaceNs754 + card Kv := by simp
    rw [Fintype.card_prod, e]
    have hN : 0 < 2 ^ (κ + i) * a := by positivity
    have h_eq_hyp_2988 : card J₁ ≤ c * (κ + i + 1) * (2 ^ (κ + i) * a)           := c1.trans (by gcongr; omega)
    rw [show 2 ^ i * (2 ^ κ * a) = 2 ^ (κ + i) * a by ring, mul_assoc      _ (2 ^ _) a]
    generalize 2 ^ (κ + i) * a = N at *
    obtain ⟨M, hM⟩ : ∃ M, M = (κ + i + 1) * (card WittSubspaceNs754 + card Kv + k + 1) := ⟨_, rfl⟩
    have hM' : 2 + card WittSubspaceNs754 + card Kv + (κ + k) + i + 1 ≤ 3 * M := by
      rw [hM]; nlinarith [Nat.zero_le ((κ + i) * (card WittSubspaceNs754 + card Kv + k))]
    have h1 : 50 * (card J + 1) * (κ + i + k + 2) ≤ 50 * (2 * N) * (3 * M) := by gcongr <;> omega
    have h2 : c * (i + 1) * N * (2 + card WittSubspaceNs754 + card Kv + (κ + k) + i + 1) ≤ c * (κ + i + 1) * N * (3 * M) := by
      gcongr; omega
    have h3 : card J₁ * (2 + card WittSubspaceNs754 + card Kv) ≤ c * (κ + i + 1) * N * (3 * M) := Nat.mul_le_mul h_eq_hyp_2988 (by omega)
    have h4 : N * M ≤ (κ + i + 1) * (N * M) := Nat.le_mul_of_pos_left _ (by omega)
    rw [show (60 * c + 300) * (κ + i + 1) ^ 2 * N * (card WittSubspaceNs754 + card Kv + k + 1) =
      (60 * c + 300) * (κ + i + 1) * N * M by rw [hM]; ring]
    linarith
  · rw [core_arithmetic_eq_lem_15616, tensor_liouville_eq_zero_lem_10]
    refine core_arithmetic_eq_lem_7614 ?_
    simp only [funext_iff, Sum.forall, Unique.forall_iff, Sum.elim_inl, Sum.elim_inr, Prod.forall (α := J₁)]
    refine and_congr_right fun h => ?_
    rw [h, core_arithmetic_iff_lem_890]
    by_cases q : ArtinGaloisNs950 a κ (wt fun i => x (.inl (i, arithmeticAction)))
    · simp only [q, q.le, ite_true, true_and, not_true, false_imp_iff, and_true, true_imp_iff, IsSumEqZeroPred6]
    · simp only [q, ite_false, false_imp_iff, true_and, not_false_iff, true_imp_iff]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs1740

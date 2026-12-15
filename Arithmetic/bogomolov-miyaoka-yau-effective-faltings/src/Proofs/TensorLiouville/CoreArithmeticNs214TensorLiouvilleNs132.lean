module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraphNs734
public import Proofs.CoreArithmetic.PlaquetteModelsMatrixLinearEq
import Proofs.CoreArithmetic.CoreArithmeticNs214CoreArithmetic1866
import Proofs.TensorLiouville.TensorLiouvilleNs30Use

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def TensorLiouvilleNs132 [Val] (D j : ℕ) (p : TensorLiouvilleNs32) (l s : ℕ) : Prop := ∃ A : IsAnalyticCompactExpExistsPred (ArtinGaloisJoinNs l), IsSumProdExistsPred8 D j p A ∧
  ∀ row st side, ArtinGaloisNs444 s (A row st side) ∧ ∀ a, WittSubspaceNs1200 j (j + 1) (A row st side a) ∧ norm_integral_eq_of_measurable_lem D (A row st side a) ≤ 2 ^ (2 * s)
def TensorLiouvilleNs142 [Val] (D j : ℕ) (p : TensorLiouvilleNs32) (l s : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    (fl : G → Equiv.Perm H) (β ld : ℕ) : Prop := ∀ q : H, ∃ A : IsLogSumNeZeroPred6 (ArtinGaloisJoinNs l) H G β ld, IsCombinatoricsGraphPropPred24 D j p fl (· + q) A ∧
  ∀ st v, ArtinGaloisNs444 s (A st v) ∧ ∀ a, WittSubspaceNs1200 j (j + 1) (A st v a) ∧ norm_integral_eq_of_measurable_lem D (A st v a) ≤ 2 ^ (2 * s)

theorem tensor_liouville_prop_lem_6 [Val] {D j l s : ℕ} {p : TensorLiouvilleNs32} (h : CoreArithmeticNs2110 D j p 4 (2 ^ l) s) :
    TensorLiouvilleNs132 D j p l (1000 * (s + 2 ^ l)) := core_arithmetic_prop_lem_808 h

def IsAbsExistsPred174 {k d : ℕ} (g : Fin d → BitHypercube k) (β ld K C C' b n : ℕ) (φ : (Fin (K * n) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧ ∀ (V : Val) (D j l : ℕ), V.ConvexMeasureNs74 j φ → (C + C' + b) * n ≤ D →
    n ∣ 2 ^ l → K * n ≤ 2 ^ l → TensorLiouvilleNs142 D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * matrixLinearDef_900 (2 ^ l)⟩ l
      (K * 2 ^ l * matrixLinearDef_900 (2 ^ l)) (fun i => Equiv.addRight (g i)) β ld

theorem tensor_liouville_exists_lem_82 (h : LinearCapacityExpanderRouting) : ∃ K₀ : ℕ, ∀ ν k₀ : ℕ, ∃ k ≥ k₀, ∃ (d : ℕ) (g : Fin d → BitHypercube k) (β ld : ℕ),
    0 < d ∧ d ^ ν ≤ 2 ^ k ∧ 0 < β ∧ (ld + 1) * d ≤ K₀ * β ∧ ∃ n₀ b K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C →
      K * (C + b) ≤ C' → n₀ * (C + C') ^ 3 ≤ n → ∃ φ, IsAbsExistsPred174 g β ld K C C' b n φ := by
  obtain ⟨K₀, h⟩ := h
  refine ⟨K₀ + 1, fun ν k₀ => ?_⟩
  obtain ⟨k, hk, d, g, β, ld, hd, hν, hβ, hg, h_diff_hyp_84, n₀, b, h⟩ := h ν k₀
  obtain ⟨n₁, h₁⟩ := TensorLiouvilleNs30.tensor_liouville_exists_lem_112 b
  have hK : 0 < TensorLiouvilleNs30.IsTensorLiouvilleLePred (2 ^ k) d β ld := by unfold TensorLiouvilleNs30.IsTensorLiouvilleLePred; omega
  refine ⟨k, hk, d, g, β, ld, hd, hν, by omega, by rw [add_mul, add_mul]; omega,
    n₀ + n₁ + 2 * TensorLiouvilleNs30.IsTensorLiouvilleLePred (2 ^ k) d β ld, b, _, hK, fun C C' n hC hC' hn => ?_⟩
  have h1 : 1 ≤ C' := (Nat.mul_pos hK (by omega)).trans_le hC'
  have h2 : ∀ a ≤ n₀ + n₁ + 2 * TensorLiouvilleNs30.IsTensorLiouvilleLePred (2 ^ k) d β ld, a * (C + C') ^ 3 ≤ n := fun a ha =>
    (Nat.mul_le_mul_right _ ha).trans hn
  obtain ⟨φ, h3, h4⟩ := TensorLiouvilleNs30.tensor_liouville_prop_of_submodule_lem hd (by omega) hg (h C C' n hC h1 (h2 _ (by omega))) le_rfl hC hC'
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans (h2 _ (by omega))) (h₁ _ n (by omega) (h2 _ (by omega)))
  exact ⟨φ, h3, h4⟩

lemma TensorLiouvilleNs132.mono [Val] {D j l s s' : ℕ} {p p' : TensorLiouvilleNs32} (h : TensorLiouvilleNs132 D j p l s) (h0 : s ≤ s') (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : TensorLiouvilleNs132 D j p' l s' := by
  obtain ⟨A, ⟨ψ, det_eq_lem_342, hψ⟩, hA⟩ := h
  exact ⟨A, ⟨ψ, fun x => (det_eq_lem_342 x).mono h1 h2 h3 h4, hψ⟩, fun row st side => ⟨tensor_liouville_eq_lem_548 (hA row st side).1 h0, fun a =>
    ⟨((hA row st side).2 a).1, ((hA row st side).2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩⟩
lemma TensorLiouvilleNs142.mono [Val] {D j l s s' β ld : ℕ} {p p' : TensorLiouvilleNs32} {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {fl : G → Equiv.Perm H} (h : TensorLiouvilleNs142 D j p l s fl β ld) (h0 : s ≤ s') (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : TensorLiouvilleNs142 D j p' l s' fl β ld := fun q => by
  obtain ⟨A, det_eq_lem_342, hA⟩ := h q
  exact ⟨A, fun x => (det_eq_lem_342 x).mono h1 h2 h3 h4, fun st v => ⟨tensor_liouville_eq_lem_548 (hA st v).1 h0, fun a =>
    ⟨((hA st v).2 a).1, ((hA st v).2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩⟩

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214

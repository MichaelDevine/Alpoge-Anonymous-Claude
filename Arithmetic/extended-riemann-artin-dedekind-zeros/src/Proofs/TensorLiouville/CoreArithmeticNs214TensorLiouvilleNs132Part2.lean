module
public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraphNs734
public import Proofs.CoreArithmetic.PlaquetteModelsMatrixLinearEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs214CoreArithmetic1866Part2
import Proofs.TensorLiouville.TensorLiouvilleNs30UsePart2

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
    TensorLiouvilleNs132 D j p l (1000 * (s + 2 ^ l)) := by
  obtain ⟨A, hA, hW⟩ := core_arithmetic_prop_lem_808 h
  exact ⟨A, hA, hW⟩

def IsAbsExistsPred174 {k d : ℕ} (g : Fin d → BitHypercube k) (β ld K C C' b n : ℕ) (φ : (Fin (K * n) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧ ∀ (V : Val) (D j l : ℕ), V.ConvexMeasureNs74 j φ → (C + C' + b) * n ≤ D →
    n ∣ 2 ^ l → K * n ≤ 2 ^ l → TensorLiouvilleNs142 D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * matrixLinearDef_900 (2 ^ l)⟩ l
      (K * 2 ^ l * matrixLinearDef_900 (2 ^ l)) (fun i => Equiv.addRight (g i)) β ld

theorem tensor_liouville_exists_lem_82 (h : LinearCapacityExpanderRouting) : ∃ K₀ : ℕ, ∀ ν k₀ : ℕ, ∃ k ≥ k₀, ∃ (d : ℕ) (g : Fin d → BitHypercube k) (β ld : ℕ),
    0 < d ∧ d ^ ν ≤ 2 ^ k ∧ 0 < β ∧ (ld + 1) * d ≤ K₀ * β ∧ ∃ n₀ b K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C →
      K * (C + b) ≤ C' → n₀ * (C + C') ^ 3 ≤ n → ∃ φ, IsAbsExistsPred174 g β ld K C C' b n φ := by
  obtain ⟨IsMvpolyPolyTotDegEqZeroPred2, hR⟩ := h
  refine ⟨IsMvpolyPolyTotDegEqZeroPred2 + 1, fun ν k₀ => ?_⟩
  obtain ⟨k, hk, d, g, β, ld, hd, h_deg_hyp_16, h_step_hyp_50158, hg, h_diff_hyp_84, n₀, b, hN⟩ := hR ν k₀
  obtain ⟨n₁, hn₁⟩ := TensorLiouvilleNs30.tensor_liouville_exists_lem_112 b
  have hβ : 0 < β := lt_of_lt_of_le hd h_step_hyp_50158
  set K := TensorLiouvilleNs30.IsTensorLiouvilleLePred (2 ^ k) d β ld with h_step_hyp_26958
  have hK0 : 0 < K := by simp only [h_step_hyp_26958, TensorLiouvilleNs30.IsTensorLiouvilleLePred]; omega
  refine ⟨k, hk, d, g, β, ld, hd, h_deg_hyp_16, hβ, by nlinarith, n₀ + n₁ + 2 * K, b, K, hK0, fun C C' n hC hC' hn => ?_⟩
  have hS : 1 ≤ (C + C') ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h_le_hyp_4982 : 1 ≤ C' := le_trans (by nlinarith) hC'
  have e := Nat.mul_le_mul_left (n₀ + n₁ + 2 * K) hS
  obtain ⟨φ, hφ, hA⟩ := TensorLiouvilleNs30.tensor_liouville_prop_of_submodule_lem (J := (C + C' + b) * n) hd hβ hg
    (hN C C' n hC h_le_hyp_4982 (by nlinarith) ) le_rfl hC hC' (by nlinarith) (hn₁ (C + C') n (by omega) (by nlinarith))
  exact ⟨φ, hφ, fun V D j l hV hD hm hl q => hA V D j l hV hD hm hl q⟩

lemma TensorLiouvilleNs132.mono [Val] {D j l s s' : ℕ} {p p' : TensorLiouvilleNs32} (h : TensorLiouvilleNs132 D j p l s) (h0 : s ≤ s') (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : TensorLiouvilleNs132 D j p' l s' := by
  obtain ⟨A, ⟨ψ, hψ, hA⟩, hW⟩ := h
  refine ⟨A, ⟨ψ, fun x => (hψ x).mono h1 h2 h3 h4, hA⟩, fun row st side => ⟨tensor_liouville_eq_lem_548 (hW row st side).1 h0, fun a => ?_⟩⟩
  obtain ⟨he, hn⟩ := (hW row st side).2 a
  exact ⟨he, hn.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
lemma TensorLiouvilleNs142.mono [Val] {D j l s s' β ld : ℕ} {p p' : TensorLiouvilleNs32} {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {fl : G → Equiv.Perm H} (h : TensorLiouvilleNs142 D j p l s fl β ld) (h0 : s ≤ s') (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : TensorLiouvilleNs142 D j p' l s' fl β ld := by
  intro q
  obtain ⟨A, hA, hW⟩ := h q
  refine ⟨A, fun x => (hA x).mono h1 h2 h3 h4, fun st v => ⟨tensor_liouville_eq_lem_548 (hW st v).1 h0, fun a => ?_⟩⟩
  obtain ⟨he, hn⟩ := (hW st v).2 a
  exact ⟨he, hn.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214

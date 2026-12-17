module
public import Proofs.Measure.MeasurePrimeEventuallyLe5
import Proofs.Measure.MeasureFilterDistLe31
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasurePrimeEventuallyLe2
public import Proofs.Measure.MeasureEventuallyFilterLe46

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
variable {K : Type} [Field K] [Infinite K] {W : AuxStruct53 K}
private theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_7 (c : ℕ)
    (h_step_16647 : 14 * c + 7 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, 20 ≤ s.lam ∧ 0 < s.J ∧ ∃ N : ℕ, 0 < N ∧
    (s.lam ^ c) ^ 2 ≤ N * s.aux_sym_1530 (c + 1) ^ 2 ∧ 16 * s.J⁻¹ * N ^ 2 * (s.lam ^ c) ^ 4 ≤ s.aux_sym_1530 (c + 1) ^ 2 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_19 20 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 64 (14 * c + 6) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))] with s hl hJ₁ aux_sym_5952
  clear h_step_16647
  have pos : 0 < s.lam := by linarith
  have one : 1 ≤ s.lam ^ (4 * c + 2) := one_le_pow₀ (by linarith)
  have low := Nat.le_ceil (s.lam ^ (4 * c + 2))
  have up : (⌈s.lam ^ (4 * c + 2)⌉₊ : ℝ) ≤ 2 * s.lam ^ (4 * c + 2) := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans one)]
  refine ⟨hl, by linarith, ⌈s.lam ^ (4 * c + 2)⌉₊, Nat.ceil_pos.2 (by positivity), ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right low (sq_nonneg _))
    rw [Sc.aux_sym_1530, inv_pow]
    field_simp
    ring
  · calc _ ≤ 16 * (64 * s.lam ^ (14 * c + 6))⁻¹ * (2 * s.lam ^ (4 * c + 2)) ^ 2 * (s.lam ^ c) ^ 4 := by gcongr
      _ = s.aux_sym_1530 (c + 1) ^ 2 := by rw [Sc.aux_sym_1530, inv_pow]; field_simp; ring
theorem _root_.aux_sym_5167.aux_sym_2357.split (c : ℕ)
    (h_step_16647 : 14 * c + 7 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ {K : Type} [Field K] [Infinite K] (W : AuxStruct53 K) [W.IsDense]
    (L : AuxNs2646 W.M W.mass) {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] (ν : ι → K) (ϑ R m : ℝ)
    (E : aux_sym_1797 → Γ) (Z : aux_sym_1797 → Δ) (x aux_sym_10735 z : ι → W.M.F) (x₀ : W.M.F) (c₀ : K) (χ h_step_30717 ξ : aux_sym_6440 L.S),
    AuxNs96 ν s.J⁻¹ → s.aux_sym_1530 c ≤ ϑ → R ≤ s.lam ^ c → 0 ≤ m → AuxNs2909 E → Indep E Z →
    (∀ i, AuxNs3846 (x i) ∧ aux_sym_34 E (x i) ∧ aux_sym_740 (aux_sym_10735 i) R ∧ dist (aux_sym_10735 i) (x i) ≤ s.aux_sym_1530 (c + 1)) → AuxNs3846 x₀ → aux_sym_34 E x₀ →
    (∀ i, aux_sym_34 Z (z i) ∧ aux_sym_740 (z i) R ∧ aux_sym_2804 (z i) ≤ m) →
    aux_sym_740 χ R → L.integralEnnrealNnrealDef χ ≠ ∞ → ϑ * (L.integralEnnrealNnrealDef χ).toReal ≤ 1 →
    (∀ i, dist (L.aux_sym_7362 (ν i) χ) (x i) ≤ 3) → dist (L.aux_sym_7362 c₀ χ) x₀ ≤ 3 →
    L.AuxNs83 ν ϑ z h_step_30717 → aux_sym_740 h_step_30717 R → L.AuxNs83 ν ϑ (fun i => aux_sym_10735 i ⊞₂ z i) ξ → aux_sym_740 ξ (2 * R) →
    dist (L.aux_sym_7362 c₀ ξ) (x₀ ⊞₂ L.aux_sym_7362 c₀ h_step_30717) ^ 2 ≤ 100 * (m + 1) := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_7 c (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))] with s ⟨hl, aux_sym_5952, N, hN, hκ, hε⟩ K _ _ W _ L ι Γ Δ _ _ _ ν ϑ R m E Z x aux_sym_10735 z x₀ c₀ χ h_step_30717 ξ
    hν aux_sym_4395 hR _ hE hi hx n₀ f₀ hz hχ fin h_step_53737 aux_sym_3679 aux_sym_8290 h₀ r₀ h r
  clear h_step_16647
  have pos : 0 < s.lam := by linarith
  have h_step_46397 : 0 ≤ ϑ := le_trans (by unfold Sc.aux_sym_1530; positivity) aux_sym_4395
  have h_step_8504 : 1 ≤ ϑ * s.lam ^ c := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right aux_sym_4395 (by positivity))
    rw [Sc.aux_sym_1530, ← mul_pow, inv_mul_cancel₀ pos.ne', one_pow]
  have hτ : s.lam ^ c * s.aux_sym_1530 (c + 1) ≤ 1 / 20 := by
    rw [Sc.aux_sym_1530, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ pos.ne', one_pow, one_mul, one_div]
    gcongr
  exact AuxNs4126.dist_le_lem_259 hν (by positivity) (one_le_pow₀ (by linarith)) h_step_8504 hR hτ hN hκ hε hE hi hx n₀ f₀ hz hχ fin h_step_53737
    aux_sym_3679 aux_sym_8290 h₀ r₀ (aux_lem_9481 L h_step_46397 (fun i => (hz i).1) h₀) h r
end aux_sym_4249.aux_sym_1256

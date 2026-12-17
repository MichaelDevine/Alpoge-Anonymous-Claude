module
public import Proofs.Measure.MeasurableMeasureZmod54
public import Proofs.Measure.MeasureZmodPrimeEq72
public import Proofs.Measure.MeasurePrimeFilterEq11
public import Proofs.Measure.MeasurableMeasureZmod61

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.MeasurableMeasureNs101

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}
variable {ι : Type} [Fintype ι]

def zmodNnrealFinsetDef_19 (S : aux_sym_10109 D) (n : ℕ) (N' : Finset (OnePoint (ZMod p))) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0)
    (φ : ℕ → ℝ → ℝ≥0) (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) : aux_sym_3096 p W.M :=
  aux_sym_4518 (Finset.range n ×ˢ Finset.univ) (fun q : ℕ × ι => γ q.1 q.2 • zmodNnrealFinsetDef S n N' (U q.2) q.1 E₁ E₂) ⊞₂
    AuxNs4528.aux_sym_2745 _ (zmodNnrealDef_14 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))

def nnrealSumDef_14 (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m μ => ∑ i, γ m i * aux_sym_9676 (U i) μ

def nnrealFinsetSumDef (n : ℕ) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun j μ => φ j μ + ∑ m ∈ (Finset.range n).filter (j < ·), nnrealSumDef_14 U γ m μ


private theorem nnreal_card_le_of_measurable_lem_5 {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {U U' : Set ℝ} (hU : MeasurableSet U) (hU' : MeasurableSet U') (hUI : U ⊆ aux_decl_165 p)
    (h_step_19257 : U' ⊆ aux_decl_165 p) {m m' : ℕ} (hm : m < n) (hm' : m' < n) (aux_sym_8036 : m ≠ m' ∨ integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U') = 0)
    (s : OnePoint (ZMod p)) :
    aux_sym_6129 (zmodNnrealDef_14 S n (nnrealDef_63 U m (N'.card : ℝ≥0)⁻¹) (nnrealDef_76 U m (N'.card : ℝ≥0)⁻¹) E₁ E₂ s)
             (zmodNnrealDef_14 S n (nnrealDef_63 U' m' (N'.card : ℝ≥0)⁻¹) (nnrealDef_76 U' m' (N'.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      aux_sym_6129 (zmodNnrealFinsetDef S n N' U m E₁ E₂) (zmodNnrealFinsetDef S n N' U' m' E₁ E₂) := by
  classical
  set K := N'.card with hK
  set ε : ℝ≥0 := (K : ℝ≥0)⁻¹ with h_step_14735
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h_step_2971 : (3 : ℝ) ≤ K := by exact_mod_cast hk
  have h_step_30304 : (ε : ℝ) = (K : ℝ)⁻¹ := by rw [h_step_14735, NNReal.coe_inv, NNReal.coe_natCast]
  have h_step_11661 : (ε : ℝ) ≤ 3⁻¹ := by rw [h_step_30304]; exact inv_anti₀ (by norm_num) h_step_2971
  have aux_sym_3785 : ε ≤ 1 := by
    have : (ε : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have h_step_16847 : ε ≤ 1 - ε := by
    rw [le_tsub_iff_right aux_sym_3785]
    have : (ε : ℝ) + ε ≤ 1 := by linarith
    exact_mod_cast this
  have hle : ∀ (V : Set ℝ) (j : ℕ), ∀ i, ∀ μ ∈ aux_decl_165 p, auxDef_5939 j (aux_sym_9676 V) i μ ≤ auxDef_5939 (j + 1) (aux_sym_9676 V) i μ := by
    intro V j i μ _
    unfold auxDef_5939
    split_ifs <;> first | omega | simp
  have h_step_23559 := MeasurableMeasureNs101.aux_lem_15404 hU hUI (show m + 1 ≤ n by omega)
  have aux_sym_10470 := MeasurableMeasureNs101.aux_lem_15404 hU hUI hm.le
  have h_step_51310 := MeasurableMeasureNs101.aux_lem_15404 hU' h_step_19257 (show m' + 1 ≤ n by omega)
  have h_step_31560 := MeasurableMeasureNs101.aux_lem_15404 hU' h_step_19257 hm'.le
  rw [eq_of_zmod_lem_341 S (of_measurable_nnreal_lem_4 hU hUI hm) (of_measurable_nnreal_lem_4 hU' h_step_19257 hm') (of_measurable_nnreal_lem_18 hU hUI hm aux_sym_3785)
    (of_measurable_nnreal_lem_18 hU' h_step_19257 hm' aux_sym_3785) (fun i μ _ => aux_le_lem_3543 h_step_16847 i μ)
    (fun i μ _ => aux_le_lem_3543 h_step_16847 i μ) hE s]
  simp only [zmodNnrealFinsetDef]
  rw [aux_sym_3973]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_of_zmod_lem_6 N' _ _) (by positivity))
  rw [sum_eq_lem_180 N' _ (aux_decl_156 p n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 (m' + 1) (aux_sym_9676 U')) +
      aux_decl_156 p n (auxDef_5939 m (aux_sym_9676 U)) (auxDef_5939 m' (aux_sym_9676 U')))
    (aux_decl_156 p n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m' (aux_sym_9676 U')) + aux_decl_156 p n (auxDef_5939 m (aux_sym_9676 U)) (auxDef_5939 (m' + 1) (aux_sym_9676 U')))
    (fun v _ => eq_of_zmod_lem_341 S h_step_23559 h_step_51310 aux_sym_10470 h_step_31560 (hle U m) (hle U' m') hE v)
    (fun v _ w _ hvw => eq_of_zmod_lem_116 S h_step_23559 h_step_51310 aux_sym_10470 h_step_31560 (hle U m) (hle U' m') hE hvw)]
  simp only [nnreal_lt_lem_29, nnreal_lt_lem_2, nnreal_lt_lem_16, finset_sum_of_nnreal_lem, aux_eq_lem_9078 hUI, aux_eq_lem_9078 h_step_19257]
  rcases aux_sym_8036 with aux_sym_8036 | hP
  · have hs : (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else if k = m then 1 - ε else 0 : ℝ≥0) : ℝ) *
          ((if k < m' then (1 : ℝ≥0) else if k = m' then 1 - ε else 0 : ℝ≥0) : ℝ)) +
        (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else if k = m then ε else 0 : ℝ≥0) : ℝ) *
          ((if k < m' then (1 : ℝ≥0) else if k = m' then ε else 0 : ℝ≥0) : ℝ)) =
        (ε : ℝ) * ((∑ k ∈ Finset.range n, ((if k < m + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ)) +
          (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ))) +
        (1 - ε) * ((∑ k ∈ Finset.range n, ((if k < m + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ)) +
          (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> first | omega | ((try simp only [NNReal.coe_sub aux_sym_3785, NNReal.coe_one, NNReal.coe_zero]); ring)
    have key : ∀ A B : ℝ, (K : ℝ)⁻¹ * (K : ℝ)⁻¹ * (K * A + K * (K - 1) * B) = (K : ℝ)⁻¹ * A + (1 - (K : ℝ)⁻¹) * B := by
      intro A B
      field_simp
    rw [h_step_30304] at hs ⊢
    rw [key]
    apply le_of_eq
    linear_combination (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U')) * hs
  · rw [hP]
    simp

private theorem zmod_nnreal_le_of_measurable_lem_3 (hW : auxDef_5356) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ} (hm : m < n)
    {φ : ℕ → ℝ → ℝ≥0} (hφ : AuxNs5949 n φ) (s : OnePoint (ZMod p)) :
    aux_sym_6129 (zmodNnrealDef_14 S n φ φ E₁ E₂ s) (zmodNnrealDef_14 S n (nnrealDef_63 U m (N'.card : ℝ≥0)⁻¹) (nnrealDef_76 U m (N'.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (zmodNnrealDef_14 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) (zmodNnrealFinsetDef S n N' U m E₁ E₂) := by
  classical
  set K := N'.card with hK
  set ε : ℝ≥0 := (K : ℝ≥0)⁻¹ with h_step_14735
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h_step_2971 : (3 : ℝ) ≤ K := by exact_mod_cast hk
  have h_step_30304 : (ε : ℝ) = (K : ℝ)⁻¹ := by rw [h_step_14735, NNReal.coe_inv, NNReal.coe_natCast]
  have h_step_11661 : (ε : ℝ) ≤ 3⁻¹ := by rw [h_step_30304]; exact inv_anti₀ (by norm_num) h_step_2971
  have aux_sym_3785 : ε ≤ 1 := by
    have : (ε : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have h_step_16847 : ε ≤ 1 - ε := by
    rw [le_tsub_iff_right aux_sym_3785]
    have : (ε : ℝ) + ε ≤ 1 := by linarith
    exact_mod_cast this
  have h_step_23559 := MeasurableMeasureNs101.aux_lem_15404 hU hUI (show m + 1 ≤ n by omega)
  have aux_sym_10470 := MeasurableMeasureNs101.aux_lem_15404 hU hUI hm.le
  have hle : ∀ i, ∀ μ ∈ aux_decl_165 p, auxDef_5939 m (aux_sym_9676 U) i μ ≤ auxDef_5939 (m + 1) (aux_sym_9676 U) i μ := by
    intro i μ _
    unfold auxDef_5939
    split_ifs <;> first | omega | simp
  refine le_trans (le_of_eq ?_) (card_sum_le_of_measurable_lem_2 S hW hU hUI hm hk hE _)
  have hsum : ∀ w ∈ N', aux_sym_6129 (zmodNnrealDef_14 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))
      (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w) =
        aux_decl_156 p n φ (auxDef_5939 (m + 1) (aux_sym_9676 U)) + aux_decl_156 p n φ (auxDef_5939 m (aux_sym_9676 U)) := by
    intro w _
    rw [← zmod_eq_lem_187 S hφ hE w]
    exact eq_of_zmod_lem_341 S hφ h_step_23559 hφ aux_sym_10470 (fun _ _ _ => le_rfl) hle hE w
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hK0.ne',
    eq_of_zmod_lem_341 S hφ (of_measurable_nnreal_lem_4 hU hUI hm) hφ (of_measurable_nnreal_lem_18 hU hUI hm aux_sym_3785) (fun _ _ _ => le_rfl)
      (fun i μ _ => aux_le_lem_3543 h_step_16847 i μ) hE s]
  simp only [nnreal_lt_lem_29, nnreal_lt_lem_2, nnreal_lt_lem_16, finset_sum_eq_of_nnreal_lem_4, aux_eq_lem_9078 hUI]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> first | omega | ((try simp only [NNReal.coe_sub aux_sym_3785, NNReal.coe_one, NNReal.coe_zero]) <;> ring)

omit [Fact p.Prime] in
private theorem finset_sum_lt_of_nnreal_lem (j : ℕ) (τ : ℕ → ℝ≥0) (hτ : n ≤ j → τ j = 0) (c : ℝ≥0) :
    ∑ m ∈ Finset.range n, (if j < m then τ m else if j = m then c * τ m else 0) =
      ∑ m ∈ (Finset.range n).filter (j < ·), τ m + c * τ j := by
  classical
  rw [Finset.sum_ite, Finset.sum_ite_eq]
  congr 1
  by_cases hj : j < n
  · simp [hj]
  · simp [hj, hτ (by omega)]

omit [Fact p.Prime] in
private theorem finset_sum_mem_of_nnreal_lem_4 {U : ι → Set ℝ} {γ : ℕ → ι → ℝ≥0} (hγ : ∀ m, n ≤ m → γ m = 0)
    (φ : ℕ → ℝ → ℝ≥0) {ε : ℝ≥0} (hε : ε ≤ 1) :
    (∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 • nnrealDef_63 (U q.2) q.1 ε) + φ =
      fun m μ => nnrealFinsetSumDef n U γ φ m μ + nnrealSumDef_14 U γ m μ - ε * nnrealSumDef_14 U γ m μ := by
  funext j μ
  have hτ : n ≤ j → nnrealSumDef_14 U γ j μ = 0 := fun h => by simp [nnrealSumDef_14, hγ j h]
  have h1 : ∀ m, ∑ i, γ m i * nnrealDef_63 (U i) m ε j μ =
      if j < m then nnrealSumDef_14 U γ m μ else if j = m then (1 - ε) * nnrealSumDef_14 U γ m μ else 0 := by
    intro m
    unfold nnrealDef_63 nnrealSumDef_14
    split_ifs <;> simp [Finset.mul_sum, mul_left_comm]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_product, h1]
  rw [finset_sum_lt_of_nnreal_lem j _ hτ, tsub_mul, one_mul]
  simp only [nnrealFinsetSumDef]
  rw [add_tsub_assoc_of_le (mul_le_of_le_one_left zero_le hε)]
  ring

omit [Fact p.Prime] in
private theorem finset_sum_mem_of_nnreal_lem_5 {U : ι → Set ℝ} {γ : ℕ → ι → ℝ≥0} (hγ : ∀ m, n ≤ m → γ m = 0)
    (φ : ℕ → ℝ → ℝ≥0) (ε : ℝ≥0) :
    (∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 • nnrealDef_76 (U q.2) q.1 ε) + φ =
      fun m μ => nnrealFinsetSumDef n U γ φ m μ + ε * nnrealSumDef_14 U γ m μ := by
  funext j μ
  have hτ : n ≤ j → nnrealSumDef_14 U γ j μ = 0 := fun h => by simp [nnrealSumDef_14, hγ j h]
  have h1 : ∀ m, ∑ i, γ m i * nnrealDef_76 (U i) m ε j μ =
      if j < m then nnrealSumDef_14 U γ m μ else if j = m then ε * nnrealSumDef_14 U γ m μ else 0 := by
    intro m
    unfold nnrealDef_76 nnrealSumDef_14
    split_ifs <;> simp [Finset.mul_sum, mul_left_comm]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_product, h1]
  rw [finset_sum_lt_of_nnreal_lem j _ hτ]
  simp only [nnrealFinsetSumDef]
  ring

theorem zmod_nnreal_le_of_measurable_lem_2 (hW : auxDef_5356) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    {U : ι → Set ℝ} (h_step_14736 : ∀ i, MeasurableSet (U i)) (aux_sym_6465 : Pairwise (Function.onFun Disjoint U))
    (hUI : ∀ i, U i ⊆ aux_decl_165 p) (γ : ℕ → ι → ℝ≥0) (hγ : ∀ m, n ≤ m → γ m = 0) {φ : ℕ → ℝ → ℝ≥0} (hφ : AuxNs5949 n φ) :
    (zmodNnrealFinsetDef_19 S n N' U γ φ E₁ E₂).AuxNs1207 ∧ (∀ s', aux_sym_34 (aux_sym_352 E₁ E₂) ((zmodNnrealFinsetDef_19 S n N' U γ φ E₁ E₂).aux_sym_347 s')) ∧
      (∀ s : OnePoint (ZMod p), (zmodNnrealFinsetDef_19 S n N' U γ φ E₁ E₂).aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s) =
        zmodNnrealDef_14 S n (fun m μ => nnrealFinsetSumDef n U γ φ m μ + nnrealSumDef_14 U γ m μ - (N'.card : ℝ≥0)⁻¹ * nnrealSumDef_14 U γ m μ)
          (fun m μ => nnrealFinsetSumDef n U γ φ m μ + (N'.card : ℝ≥0)⁻¹ * nnrealSumDef_14 U γ m μ) E₁ E₂ s) ∧
      ∀ (N : Finset (OnePoint (aux_sym_7932 p))) (z : OnePoint (aux_sym_7932 p) → W.M.F),
        (∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) * AuxNs4528.AuxNs6552 N z (zmodNnrealFinsetDef S n N' (U q.2) q.1 E₁ E₂)) +
            AuxNs4528.AuxNs6552 N z (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) (zmodNnrealDef_14 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) ≤
          AuxNs4528.AuxNs6552 N z (zmodNnrealFinsetDef_19 S n N' U γ φ E₁ E₂) := by
  classical
  set K := N'.card with hK
  set ε : ℝ≥0 := (K : ℝ≥0)⁻¹ with h_step_14735
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h_step_2971 : (3 : ℝ) ≤ K := by exact_mod_cast hk
  have h_step_30304 : (ε : ℝ) = (K : ℝ)⁻¹ := by rw [h_step_14735, NNReal.coe_inv, NNReal.coe_natCast]
  have h_step_11661 : (ε : ℝ) ≤ 3⁻¹ := by rw [h_step_30304]; exact inv_anti₀ (by norm_num) h_step_2971
  have aux_sym_3785 : ε ≤ 1 := by
    have : (ε : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have h_step_16847 : ε ≤ 1 - ε := by
    rw [le_tsub_iff_right aux_sym_3785]
    have : (ε : ℝ) + ε ≤ 1 := by linarith
    exact_mod_cast this
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℕ × ι → aux_sym_3096 p W.M, ξ = fun q => γ q.1 q.2 • zmodNnrealFinsetDef S n N' (U q.2) q.1 E₁ E₂ :=
    ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : aux_sym_3096 p W.M,
      c₀ = AuxNs4528.aux_sym_2745 _ (zmodNnrealDef_14 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) := ⟨_, rfl⟩
  have h_step_12266 : ∀ q, ξ q = γ q.1 q.2 • zmodNnrealFinsetDef S n N' (U q.2) q.1 E₁ E₂ := fun q => by rw [hξ]
  have hsum : zmodNnrealFinsetDef_19 S n N' U γ φ E₁ E₂ = aux_sym_4518 (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀ := by
    rw [hξ, hc₀]
    rfl
  have h_step_40041 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), q.1 < n :=
    fun q hq => Finset.mem_range.1 (Finset.mem_product.1 hq).1
  have hfin : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (ξ q).AuxNs1207 := fun q hq => by
    rw [h_step_12266]
    exact (of_measurable_card_lem S hW (h_step_14736 q.2) (hUI q.2) (h_step_40041 q hq) hk hE).smul _
  have h_step_39915 : c₀.AuxNs1207 := by
    rw [hc₀]
    exact aux_sym_6479.aux_lem_25337 _
  have h_step_19817 : (aux_sym_4518 (Finset.range n ×ˢ Finset.univ) ξ).AuxNs1207 := (sum_le_of_finset_lem_110 _ ξ hfin ∅ fun _ => 0).1
  refine ⟨hsum ▸ h_step_19817.box h_step_39915, ?_, ?_, ?_⟩
  · intro s' g hg
    have h_step_27897 : ∀ y : W.M.F, aux_sym_3844.aux_decl_926 (W.act.hom g) (W.fld_1840 g Unit) y = g • y := fun y => rfl
    have h_step_25907 : AuxNs4528.hom (W.act.hom g) (W.fld_1840 g Unit) (aux_sym_4518 (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀) =
        aux_sym_4518 (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀ := by
      rw [aux_eq_lem_2898, eq_of_finset_lem_33]
      congr 1
      · refine aux_sym_4366.aux_eq_lem_11186 fun q hq => ?_
        rw [h_step_12266, zmodNnrealFinsetDef, aux_sym_8794, aux_lem_5346, aux_lem_5346, ← aux_eq_lem_4104]
        have hz : (fun v => aux_sym_3844.aux_decl_926 (W.act.hom g) (W.fld_1840 g Unit)
            (zmodNnrealDef_14 S n (auxDef_5939 (q.1 + 1) (aux_sym_9676 (U q.2))) (auxDef_5939 q.1 (aux_sym_9676 (U q.2))) E₁ E₂
              (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v))) =
            fun v => zmodNnrealDef_14 S n (auxDef_5939 (q.1 + 1) (aux_sym_9676 (U q.2))) (auxDef_5939 q.1 (aux_sym_9676 (U q.2))) E₁ E₂
              (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) := by
          funext v
          rw [h_step_27897]
          exact AuxNs4250.aux_sym_34.of_zmod_lem_104 S (MeasurableMeasureNs101.aux_lem_15404 (h_step_14736 q.2) (hUI q.2) (h_step_40041 q hq))
            (MeasurableMeasureNs101.aux_lem_15404 (h_step_14736 q.2) (hUI q.2) (h_step_40041 q hq).le) hE _ g hg
        rw [hz]
      · refine AuxNs4528.aux_eq_lem_763 _ _ fun t => ?_
        rw [AuxNs4528.aux_eq_lem_14799, hc₀, AuxNs4528.aux_eq_lem_12057, h_step_27897]
        exact AuxNs4250.aux_sym_34.of_zmod_lem_104 S hφ hφ hE _ g hg
    rw [hsum]
    calc g • (aux_sym_4518 (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀).aux_sym_347 s' =
        aux_sym_3844.aux_decl_926 (W.act.hom g) (W.fld_1840 g Unit) ((aux_sym_4518 (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀).aux_sym_347 s') :=
          (h_step_27897 _).symm
      _ = (AuxNs4528.hom (W.act.hom g) (W.fld_1840 g Unit) (aux_sym_4518 (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀)).aux_sym_347 s' :=
          (AuxNs4528.aux_eq_lem_14799 _ _ _ _).symm
      _ = (aux_sym_4518 (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀).aux_sym_347 s' := by rw [h_step_25907]
  · intro s
    obtain ⟨ℒ, h_step_50765, hmem⟩ := nnreal_mem_of_zmod_lem S hE s
    have h_step_55255 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), AuxNs5949 n (nnrealDef_63 (U q.2) q.1 ε) :=
      fun q hq => of_measurable_nnreal_lem_4 (h_step_14736 q.2) (hUI q.2) (h_step_40041 q hq)
    have h_step_36498 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), AuxNs5949 n (nnrealDef_76 (U q.2) q.1 ε) :=
      fun q hq => of_measurable_nnreal_lem_18 (h_step_14736 q.2) (hUI q.2) (h_step_40041 q hq) aux_sym_3785
    have hfq : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (ξ q).aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s) =
        γ q.1 q.2 • zmodNnrealDef_14 S n (nnrealDef_63 (U q.2) q.1 ε) (nnrealDef_76 (U q.2) q.1 ε) E₁ E₂ s := by
      intro q hq
      rw [h_step_12266, AuxNs4528.aux_eq_lem_6979, nnreal_card_of_measurable_lem_3 S hW (h_step_14736 q.2) (hUI q.2) (h_step_40041 q hq) hk hE s]
    have h_step_38112 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
        γ q.1 q.2 • zmodNnrealDef_14 S n (nnrealDef_63 (U q.2) q.1 ε) (nnrealDef_76 (U q.2) q.1 ε) E₁ E₂ s ∈ ℒ :=
      fun q hq => h_step_50765.smul _ _ (hmem _ _ (h_step_55255 q hq) (h_step_36498 q hq))
    have hB : (aux_sym_4518 (Finset.range n ×ˢ Finset.univ) ξ).aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s) =
        aux_sym_4518 (Finset.range n ×ˢ Finset.univ) fun q =>
          γ q.1 q.2 • zmodNnrealDef_14 S n (nnrealDef_63 (U q.2) q.1 ε) (nnrealDef_76 (U q.2) q.1 ε) E₁ E₂ s := by
      rw [eq_of_finset_lem_125 _ ξ _ ⟨ℒ, h_step_50765, fun q hq => (hfq q hq).symm ▸ h_step_38112 q hq⟩ ?_]
      · exact aux_sym_4366.aux_eq_lem_11186 hfq
      · intro q hq q' hq' aux_sym_8036
        rw [hfq q hq, hfq q' hq', h_step_12266, h_step_12266, aux_sym_3973, aux_sym_3973]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine nnreal_card_le_of_measurable_lem_5 S hk hE (h_step_14736 q.2) (h_step_14736 q'.2) (hUI q.2) (hUI q'.2) (h_step_40041 q hq) (h_step_40041 q' hq') ?_ s
        by_cases hmm : q.1 = q'.1
        · exact Or.inr (aux_eq_zero_lem_1485 (aux_sym_6465 fun h => aux_sym_8036 (Prod.ext hmm h)))
        · exact Or.inl hmm
    have hr : c₀.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s) = zmodNnrealDef_14 S n φ φ E₁ E₂ s := by
      rw [hc₀, AuxNs4528.aux_eq_lem_12057, zmod_eq_lem_187 S hφ hE s]
    have h_step_28198 : aux_sym_6129 ((aux_sym_4518 (Finset.range n ×ˢ Finset.univ) ξ).aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s))
        (c₀.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s)) ≤ aux_sym_6129 (aux_sym_4518 (Finset.range n ×ˢ Finset.univ) ξ) c₀ := by
      rw [hB, hr, aux_sym_876, aux_sym_4366.sum_eq_lem_800 h_step_50765 (hmem _ _ hφ hφ) h_step_38112,
        aux_sym_876 (aux_sym_4518 (Finset.range n ×ˢ Finset.univ) ξ) c₀]
      refine le_trans (Finset.sum_le_sum fun q hq => ?_) (sum_le_of_finset_lem_48 c₀ _ ξ)
      rw [h_step_12266, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, hc₀]
      exact mul_le_mul_of_nonneg_left (zmod_nnreal_le_of_measurable_lem_3 S hW hk hE (h_step_14736 q.2) (hUI q.2) (h_step_40041 q hq) hφ s)
        (by positivity)
    rw [hsum, AuxNs4528.aux_eq_lem_11007 _ _ _ h_step_28198, hB, hr, sum_mem_of_zmod_nnreal_lem S hE s _ _ _ _ h_step_55255 h_step_36498,
      ← eq_of_zmod_lem_200 S (sum_mem_of_nnreal_finset_lem_8 _ fun q hq => of_nnreal_lem_244 (h_step_55255 q hq) _) hφ
        (sum_mem_of_nnreal_finset_lem_8 _ fun q hq => of_nnreal_lem_244 (h_step_36498 q hq) _) hφ hE s,
      finset_sum_mem_of_nnreal_lem_4 hγ φ aux_sym_3785, finset_sum_mem_of_nnreal_lem_5 hγ φ]
  · intro N z
    have h1 := (sum_le_of_finset_lem_110 _ ξ hfin N z).2
    have h2 := AuxNs4528.aux_le_lem_7187 N z h_step_19817 h_step_39915
    have h3 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), AuxNs4528.AuxNs6552 N z (ξ q) =
        (γ q.1 q.2 : ℝ) * AuxNs4528.AuxNs6552 N z (zmodNnrealFinsetDef S n N' (U q.2) q.1 E₁ E₂) := fun q _ => by
      rw [h_step_12266]
      exact AuxNs4528.eq_of_nnreal_lem_238 N z _ _
    rw [Finset.sum_congr rfl h3] at h1
    rw [hc₀] at h2
    rw [hsum, hc₀]
    linarith

end aux_sym_9833.Cone

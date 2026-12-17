module
public import Proofs.Measure.MeasureZmodPrimeLe83
public import Proofs.Measure.MeasureMatrixDet37
public import Proofs.Measure.MeasurableMeasureZmod56
public import Proofs.Measure.MeasurableMeasureZmodEq19
public import Proofs.Measure.MeasurableMeasureZmodEq18
public import Proofs.Measure.MeasurableMeasureZmodLe28
public import Proofs.Measure.MeasurableMeasureZmod54
public import Proofs.Measure.MeasureIntegrableZmod2
public import Proofs.Measure.MeasurableMeasureIntegrable158
public import Proofs.Measure.MeasureIntegralPrimeEqZero4
public import Proofs.Measure.MeasureMatrixZmodLe10
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasurableMeasureIntegrable154
public import Proofs.Measure.MeasurableMeasureIntegrableEqZero9

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs6085
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : aux_sym_1797 → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : aux_sym_1797 → ZMod (p ^ n)}


def nnrealFinsetSumDef_4 (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_13 N (a - c) m))

set_option maxHeartbeats 800000 in
theorem measurable_zmod_eq_zero_lem (hW : auxDef_5356) (ha : ∀ w, AuxNs5949 n (a w)) (hc : ∀ w, AuxNs5949 n (c w))
    (hac : ∀ w m, ∀ μ ∈ aux_decl_165 p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ) (hk : 3 ≤ N.card)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (aux_sym_6589 : v ∉ N) (hF : AuxNs6901 E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : aux_sym_1797 → Δ'}
    (hZ' : Indep L Z') :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ)
      (a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0),
      (∀ i, MeasurableSet (U i)) → Pairwise (Function.onFun Disjoint U) → (⋃ i, U i) = aux_decl_165 p →
      (∀ i, ∃ lo : ℝ, 0 < lo ∧ U i ⊆ Set.Icc lo ((1 + δ) * lo)) →
      (∀ w, AuxNs5949 n (a' w) ∧ AuxNs5949 n (c' w)) →
      (∀ w m, ∀ μ ∈ aux_decl_165 p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ) →
      (∀ w m, ∀ μ ∈ aux_decl_165 p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ) →
      (∀ m, n ≤ m → γ m = 0) → AuxNs5949 n φ →
      (∀ m, ∀ μ ∈ aux_decl_165 p, (1 - 2 * (N.card : ℝ≥0)⁻¹) * nnrealSumDef_14 U γ m μ = zmodNnrealFinsetDef_13 N (a' - c') m μ ∧
        nnrealFinsetSumDef n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * nnrealSumDef_14 U γ m μ = zmodNnrealFinsetDef_26 N a' c' m μ) →
      t * aux_sym_127 p n (zmodNnrealFinsetDef_26 N a c) +
          ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_13 N (a - c) m)) (aux_sym_9833.aux_sym_23 p fun μ => min t μ.toNNReal) +
          N.card * t * aux_sym_6129 (aux_sym_9505 W (aux_sym_352 L Z')) y₀ - 3 * t * nnrealFinsetSumDef_4 p n N a c / (N.card - 2) - K * δ ≤
        ∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
            AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (t • aux_sym_9505 W (aux_sym_352 L Z')) (zmodNnrealFinsetDef S n N (U q.2) q.1 E₁ E₂) +
          aux_sym_6129 (t • aux_sym_9505 W (aux_sym_352 L Z')) (zmodNnrealDef_14 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) +
          aux_sym_6129 (t • aux_sym_9505 W (aux_sym_352 L Z')) ((N.card : ℝ≥0) • y₀) := by
  classical
  set k : ℝ := (N.card : ℝ) with h_step_4589
  set Λ : ℝ := (measureEnnrealDef p).real Set.univ with h_step_35466
  set G : ℝ := nnrealFinsetSumDef_4 p n N a c with h_step_15761
  have aux_sym_9068 : (3 : ℝ) ≤ k := by rw [h_step_4589]; exact_mod_cast hk
  have h_step_24673 : 0 ≤ Λ := measureReal_nonneg
  have aux_sym_9449 : (0 : ℝ) ≤ t := t.2
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨10 * t * n * k * Λ + t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ), ?_⟩
  intro δ hδ hδ1 ι _ U a' c' γ φ h_step_14736 aux_sym_6465 hUc h_step_8077 hst h_step_51276 aux_sym_446 hγ hφ hrel
  have hUI : ∀ i, U i ⊆ aux_decl_165 p := fun i => hUc ▸ Set.subset_iUnion U i
  choose lo h_step_54627 hlo using h_step_8077
  have ha' : ∀ w, AuxNs5949 n (a' w) := fun w => (hst w).1
  have hc' : ∀ w, AuxNs5949 n (c' w) := fun w => (hst w).2
  set e : ℝ := k⁻¹ with h_step_43349
  have he0 : 0 ≤ e := by positivity
  have h_step_44514 : e * k = 1 := by rw [h_step_43349]; field_simp
  have h_step_9279 : 3 * e ≤ 1 := by
    have : e * 3 ≤ e * k := mul_le_mul_of_nonneg_left aux_sym_9068 he0
    linarith
  have heR : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = e := by simp [h_step_43349, h_step_4589]
  have h_step_1831 : 2 * (N.card : ℝ≥0)⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; rw [← h_step_4589, ← h_step_43349]; linarith
  have hcR : ((1 - 2 * (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 - 2 * e := by
    rw [NNReal.coe_sub h_step_1831]; push_cast; rw [← h_step_4589, ← h_step_43349]
  set hi : ι → ℝ := fun i => (1 + δ) * lo i with h_step_20243
  set ℓ : ι → ℝ := fun i => integralPrimeNnrealDef_3 p (aux_sym_9676 (U i)) with h_step_46911
  set aux_sym_1530 : ι → ℝ := fun i => ((min t (hi i).toNNReal : ℝ≥0) : ℝ) with h_step_25181
  have h_step_6812 : ∀ i, 0 ≤ ℓ i := fun i => integral_nonneg fun μ => NNReal.coe_nonneg _
  have hti : ∀ i, 0 ≤ aux_sym_1530 i ∧ aux_sym_1530 i ≤ t := fun i => ⟨NNReal.coe_nonneg _, by
    simp only [h_step_25181, NNReal.coe_min]; exact min_le_left _ _⟩
  have h_step_19085 : ∀ i, ∀ μ ∈ U i, μ ≤ hi i := fun i μ hμ => (hlo i hμ).2
  have h_step_5248 : ∀ i, 0 ≤ hi i := fun i => by simp only [h_step_20243]; nlinarith [h_step_54627 i]
  have hρ : ∀ i, 0 ≤ 1 - lo i / hi i ∧ 1 - lo i / hi i ≤ δ := fun i => by
    have hl := h_step_54627 i
    have hq : lo i / hi i = 1 / (1 + δ) := by
      simp only [h_step_20243]; field_simp
    rw [hq]
    constructor
    · rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · have h1 : 1 - δ ≤ 1 / (1 + δ) := by rw [le_div_iff₀ (by linarith)]; nlinarith
      linarith
  set x : W.M.F := t • aux_sym_9505 W (aux_sym_352 L Z') with h_step_5469
  have h_step_19583 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (γ q.1 q.2 : ℝ) * (q.1 * t * ℓ q.2 + aux_sym_1530 q.2 * ℓ q.2 * (1 - 3 * e)) -
          (γ q.1 q.2 : ℝ) * (t * ℓ q.2 * (2 * n + 1) * δ) ≤
        (γ q.1 q.2 : ℝ) * AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) x (zmodNnrealFinsetDef S n N (U q.2) q.1 E₁ E₂) := by
    intro q hq
    have hm : q.1 < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    have h := nnreal_card_le_of_measurable_lem_2 S (N := N) hW (h_step_14736 q.2) (hUI q.2) (h_step_54627 q.2) (h_step_5248 q.2) (hlo q.2) hm hk hE aux_sym_6589 hF t hZ'
    rw [← h_step_4589, ← h_step_43349] at h
    have h_step_29846 : (0 : ℝ) ≤ γ q.1 q.2 := (γ q.1 q.2).2
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ h_step_29846
    have hm' : (q.1 : ℝ) + 1 ≤ n := by exact_mod_cast hm
    have hb : aux_sym_1530 q.2 * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2)) ≤ t * ℓ q.2 * (2 * n + 1) * δ := by
      have h1 : (2 * (q.1 : ℝ) + 1) * (1 - lo q.2 / hi q.2) ≤ (2 * n + 1) * δ :=
        mul_le_mul (by linarith) (hρ q.2).2 (hρ q.2).1 (by linarith)
      have h2 : 0 ≤ (2 * (q.1 : ℝ) + 1) * (1 - lo q.2 / hi q.2) := mul_nonneg (by positivity) (hρ q.2).1
      calc aux_sym_1530 q.2 * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2))
          ≤ t * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hti q.2).2 (h_step_6812 q.2)) h2
        _ ≤ t * ℓ q.2 * ((2 * n + 1) * δ) := mul_le_mul_of_nonneg_left h1 (mul_nonneg aux_sym_9449 (h_step_6812 q.2))
        _ = t * ℓ q.2 * (2 * n + 1) * δ := by ring
    simp only [h_step_46911, h_step_25181] at h hb ⊢
    linarith
  have h_step_26222 := Finset.sum_le_sum h_step_19583
  rw [Finset.sum_sub_distrib] at h_step_26222
  set Q := Finset.range n ×ˢ (Finset.univ : Finset ι) with hQ
  set aux_sym_10453 : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * (q.1 * ℓ q.2) with h_step_7161
  set S0 : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * ℓ q.2 with h_step_12135
  set St : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * aux_sym_1530 q.2 * ℓ q.2 with h_step_6255
  have hP1 : ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * (q.1 * t * ℓ q.2 + aux_sym_1530 q.2 * ℓ q.2 * (1 - 3 * e)) =
      t * aux_sym_10453 + (1 - 3 * e) * St := by
    rw [h_step_7161, h_step_6255, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hP2 : ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * (t * ℓ q.2 * (2 * n + 1) * δ) = t * (2 * n + 1) * δ * S0 := by
    rw [h_step_12135, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [hP1, hP2] at h_step_26222
  have h_step_54849 : 0 ≤ S0 := Finset.sum_nonneg fun q _ => mul_nonneg (γ q.1 q.2).2 (h_step_6812 q.2)
  have h_step_49531 : St ≤ t * S0 := by
    rw [h_step_6255, h_step_12135, Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => by
      have h1 := mul_le_mul_of_nonneg_right (hti q.2).2 (h_step_6812 q.2)
      have h_step_29846 : (0 : ℝ) ≤ γ q.1 q.2 := (γ q.1 q.2).2
      have h2 := mul_le_mul_of_nonneg_left h1 h_step_29846
      linarith
  have hτ : ∀ m, integralPrimeNnrealDef_3 p (nnrealSumDef_14 U γ m) = ∑ i, (γ m i : ℝ) * ℓ i := fun m => (integrable_sum_eq_of_measurable_lem hW h_step_14736 hUI γ m).2
  have h_step_50624 : ∑ m ∈ Finset.range n, (m : ℝ) * integralPrimeNnrealDef_3 p (nnrealSumDef_14 U γ m) = aux_sym_10453 := by
    rw [h_step_7161, hQ, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hτ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h_step_18775 : ∑ m ∈ Finset.range n, integralPrimeNnrealDef_3 p (nnrealSumDef_14 U γ m) = S0 := by
    rw [h_step_12135, hQ, Finset.sum_product]
    exact Finset.sum_congr rfl fun m _ => hτ m
  have h_step_38663 : aux_sym_127 p n (zmodNnrealFinsetDef_26 N a' c') = aux_sym_127 p n φ + aux_sym_10453 + e * S0 := by
    rw [finset_sum_eq_of_measurable_lem hW h_step_14736 hUI γ hφ ((N.card : ℝ≥0)⁻¹) (C := zmodNnrealFinsetDef_26 N a' c') fun m μ hμ => (hrel m μ hμ).2, heR]
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, h_step_50624, h_step_18775]
    ring
  have hG' : nnrealFinsetSumDef_4 p n N a' c' = (1 - 2 * e) * S0 := by
    unfold nnrealFinsetSumDef_4
    rw [← h_step_18775, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [eq_of_nnreal_lem_66 hUI γ m _ fun μ hμ => (hrel m μ hμ).1, hcR]
  have h_step_26482 : ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_13 N (a' - c') m)) (aux_sym_9833.aux_sym_23 p fun μ => min t μ.toNNReal) ≤
      (1 - 2 * e) * St := by
    rw [h_step_6255, hQ, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have h := nnreal_sum_le_of_measurable_lem hW h_step_14736 hUI γ m _ (fun μ hμ => (hrel m μ hμ).1) t h_step_19085
    rw [hcR] at h
    exact h
  set D' : ℝ := n * (k * (2 * δ)) * Λ with h_step_17383
  have hD0 : 0 ≤ k * (2 * δ) := by positivity
  have h_step_52326 : aux_sym_127 p n (zmodNnrealFinsetDef_26 N a c) ≤ aux_sym_127 p n (zmodNnrealFinsetDef_26 N a' c') + D' := by
    have aux_sym_9897 : ∑ _j ∈ Finset.range n, k * (2 * δ) * Λ = D' := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h_step_17383]; ring
    unfold aux_sym_9833.Cone.aux_sym_127
    rw [← aux_sym_9897, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨hm1, C1, aux_sym_9197⟩ := measurable_le_of_zmod_nnreal_lem (N := N) ha hc j
    obtain ⟨aux_sym_3668, aux_sym_2246, aux_sym_2752⟩ := measurable_le_of_zmod_nnreal_lem (N := N) ha' hc' j
    refine le_of_nnreal_lem_204 hm1 aux_sym_3668 aux_sym_9197 aux_sym_2752 hD0 fun μ hμ => ?_
    have := card_le_of_zmod_nnreal_lem_13 (N := N) j μ fun w => aux_sym_446 w j μ hμ
    rw [← h_step_4589] at this
    linarith [le_abs_self ((zmodNnrealFinsetDef_26 N a c j μ : ℝ) - zmodNnrealFinsetDef_26 N a' c' j μ)]
  have hgm : ∀ (a₁ c₁ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0), (∀ w, AuxNs5949 n (a₁ w)) → (∀ w, AuxNs5949 n (c₁ w)) →
      ∀ m, Measurable (zmodNnrealFinsetDef_13 N (a₁ - c₁) m) := fun a₁ c₁ h1 h2 m =>
    measurable_of_zmod_nnreal_lem_2 m fun w => ((h1 w).1 m).sub ((h2 w).1 m)
  have h_step_49878 : ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_13 N (a - c) m)) (aux_sym_9833.aux_sym_23 p fun μ => min t μ.toNNReal) ≤
      ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_13 N (a' - c') m)) (aux_sym_9833.aux_sym_23 p fun μ => min t μ.toNNReal) +
        D' * t := by
    have aux_sym_9897 : ∑ _j ∈ Finset.range n, k * (2 * δ) * t * Λ = D' * t := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h_step_17383]; ring
    rw [← aux_sym_9897, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    have h := le_of_nnreal_lem_186 (hgm a c ha hc m) (hgm a' c' ha' hc' m) (fun μ hμ => card_le_of_zmod_nnreal_lem_12 (N := N) hW _ m hμ)
      (fun μ hμ => card_le_of_zmod_nnreal_lem_12 (N := N) hW _ m hμ) hD0 (fun μ hμ => by
        have := card_le_of_zmod_nnreal_lem_2 (N := N) m μ fun w => aux_sym_446 w m μ hμ
        rw [← h_step_4589] at this
        linarith [le_abs_self ((zmodNnrealFinsetDef_13 N (a - c) m μ : ℝ) - zmodNnrealFinsetDef_13 N (a' - c') m μ)]) t
    exact h
  have h_step_10888 : nnrealFinsetSumDef_4 p n N a' c' ≤ G + D' := by
    rw [h_step_15761]
    have aux_sym_9897 : ∑ _j ∈ Finset.range n, k * (2 * δ) * Λ = D' := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h_step_17383]; ring
    unfold nnrealFinsetSumDef_4
    rw [← aux_sym_9897, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    refine le_of_nnreal_lem_204 (hgm a' c' ha' hc' m) (hgm a c ha hc m) (fun μ hμ => card_le_of_zmod_nnreal_lem_12 (N := N) hW _ m hμ)
      (fun μ hμ => card_le_of_zmod_nnreal_lem_12 (N := N) hW _ m hμ) hD0 fun μ hμ => ?_
    have := card_le_of_zmod_nnreal_lem_2 (N := N) m μ fun w => aux_sym_446 w m μ hμ
    rw [← h_step_4589] at this
    linarith [neg_abs_le ((zmodNnrealFinsetDef_13 N (a - c) m μ : ℝ) - zmodNnrealFinsetDef_13 N (a' - c') m μ)]
  have h_step_13949 := zmod_le_of_nnreal_lem_2 S hφ hE hF t hZ'
  have hy : aux_sym_6129 x ((N.card : ℝ≥0) • y₀) = k * t * aux_sym_6129 (aux_sym_9505 W (aux_sym_352 L Z')) y₀ := by
    rw [h_step_5469, aux_sym_3973, NNReal.coe_natCast, ← h_step_4589]; ring
  have aux_sym_969 : 1 ≤ k - 2 := by linarith
  have aux_sym_5187 : 1 - 2 * e = e * (k - 2) := by linarith [h_step_44514]
  have h_step_21241 : 3 * t * nnrealFinsetSumDef_4 p n N a' c' / (k - 2) = 3 * t * e * S0 := by
    rw [hG', aux_sym_5187]; field_simp
  have aux_sym_2075 : 3 * t * nnrealFinsetSumDef_4 p n N a' c' / (k - 2) ≤ 3 * t * G / (k - 2) + 3 * t * D' := by
    have e1 : 3 * t * nnrealFinsetSumDef_4 p n N a' c' / (k - 2) - 3 * t * G / (k - 2) =
        3 * t * (nnrealFinsetSumDef_4 p n N a' c' - G) / (k - 2) := by ring
    have e2 : 3 * t * (nnrealFinsetSumDef_4 p n N a' c' - G) / (k - 2) ≤ 3 * t * D' / (k - 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [h_step_10888]) (by positivity : (0 : ℝ) ≤ 3 * t))
        (by linarith)
    have aux_sym_7858 : 3 * t * D' / (k - 2) ≤ 3 * t * D' := div_le_self (by positivity) aux_sym_969
    linarith
  have h_step_16789 : S0 ≤ 3 * (G + 2 * k * n * Λ) := by
    have h1 : (1 - 2 * e) * S0 ≤ G + D' := hG' ▸ h_step_10888
    have h2 : D' ≤ 2 * k * n * Λ := by
      rw [h_step_17383]
      have : n * (k * (2 * δ)) * Λ = 2 * k * n * Λ * δ := by ring
      rw [this]
      have h0 : 0 ≤ 2 * k * n * Λ := by positivity
      have := mul_le_mul_of_nonneg_left hδ1 h0
      linarith
    have h3 : S0 ≤ 3 * ((1 - 2 * e) * S0) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * (1 - 2 * e) - 1) h_step_54849
      linarith
    linarith
  have h_step_34697 : D' = 2 * n * k * Λ * δ := by rw [h_step_17383]; ring
  have h_step_10082 : t * (2 * n + 1) * δ * S0 ≤ t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ) * δ := by
    have h0 : 0 ≤ t * (2 * n + 1) * δ := by positivity
    calc t * (2 * n + 1) * δ * S0 ≤ t * (2 * n + 1) * δ * (3 * (G + 2 * k * n * Λ)) :=
          mul_le_mul_of_nonneg_left h_step_16789 h0
      _ = t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ) * δ := by ring
  have h_step_37835 : t * D' + D' * t + 3 * t * D' ≤ 10 * t * n * k * Λ * δ :=
    le_of_eq (by rw [h_step_34697]; ring)
  have h_step_26516 : 0 ≤ t * e * S0 := by positivity
  have h_step_10171 : e * St ≤ t * e * S0 := by
    have := mul_le_mul_of_nonneg_left h_step_49531 he0
    linarith
  have hA1 : t * aux_sym_127 p n (zmodNnrealFinsetDef_26 N a c) ≤ t * (aux_sym_127 p n φ + aux_sym_10453 + e * S0 + D') :=
    mul_le_mul_of_nonneg_left (by linarith [h_step_52326, h_step_38663]) aux_sym_9449
  rw [← h_step_5469] at h_step_13949
  linarith [h_step_26222, h_step_13949, hy, h_step_49878, h_step_26482, aux_sym_2075, h_step_21241, h_step_10082, h_step_37835, h_step_10171, h_step_26516, hA1]


end aux_sym_9833.AuxNs6085

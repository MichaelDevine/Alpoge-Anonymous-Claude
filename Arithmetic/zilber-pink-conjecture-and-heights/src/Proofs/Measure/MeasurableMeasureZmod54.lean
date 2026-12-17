module
public import Proofs.Measure.MeasurableMeasureZmod64
public import Proofs.Measure.MeasureZmodPrimeLe83
public import Proofs.Measure.MeasurableMeasureIntegral123
public import Proofs.Measure.MeasurableMeasureZmodEq15
public import Proofs.Topology.FilterContinuousDistEqZero2
public import Proofs.Measure.MeasurableMeasureZmodLt3
public import Proofs.Measure.MeasurableMeasureZmodMem4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.AuxNs5862

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

theorem of_measurable_card_lem (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) : (zmodNnrealFinsetDef S n N U m E₁ E₂).AuxNs1207 := by
  unfold zmodNnrealFinsetDef aux_sym_8794
  exact (aux_lem_17755 p _ _).fin.smul _

theorem nnreal_card_of_measurable_lem_3 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : OnePoint (ZMod p)) :
    (zmodNnrealFinsetDef S n N U m E₁ E₂).aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s) =
      zmodNnrealDef_14 S n (nnrealDef_63 U m (N.card : ℝ≥0)⁻¹) (nnrealDef_76 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s := by
  have aux_sym_6142 : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  unfold zmodNnrealFinsetDef
  rw [AuxNs4528.aux_eq_lem_6979, eq_of_zmod_lem_134, nnreal_card_of_measurable_lem S hW hU hUI hm hk hE s, smul_smul, inv_mul_cancel₀ aux_sym_6142, one_smul]

theorem card_eq_of_measurable_lem_2 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) :
    aux_sym_2804 (zmodNnrealFinsetDef S n N U m E₁ E₂) ^ 2 = (2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
  rw [← AuxNs4528.aux_eq_lem_8989 _ (aux_sym_138 (K := aux_sym_7932 p) p ((0 : ZMod p) : OnePoint (ZMod p))), nnreal_card_of_measurable_lem_3 S hW hU hUI hm hk hE,
    AuxNs4630.nnreal_card_of_measurable_lem_4 S hU hUI hm hk hE]

theorem card_sum_le_of_measurable_lem_2 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (r : W.M.F) :
    (N.card : ℝ)⁻¹ * ∑ w ∈ N, aux_sym_6129 r (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w) ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ r) (zmodNnrealFinsetDef S n N U m E₁ E₂) := by
  unfold zmodNnrealFinsetDef
  rw [eq_of_nnreal_lem_359]
  have h := sum_le_of_zmod_lem_3 N (fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v) r
  have h' : ∑ w ∈ N, aux_sym_6129 r (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w) =
      ∑ w ∈ N, aux_sym_6129 (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w) r :=
    Finset.sum_congr rfl fun w _ => aux_sym_876 _ _
  rw [h']
  push_cast
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem card_le_of_measurable_lem (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) : (zmodNnrealFinsetDef S n N U m E₁ E₂).aux_sym_92 ≤ (1 - 2 * (N.card : ℝ)⁻¹) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
  have hK : (N.card : ℝ) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have hε : 0 ≤ (N.card : ℝ)⁻¹ := by positivity
  have aux_sym_4448 := AuxNs4630.sum_eq_lem_498 S (N := N) (U := U) (m := m) (E₁ := E₁) (E₂ := E₂)
  have hn := AuxNs4630.card_eq_of_measurable_lem S hW hU hUI hm hk hE
  have aux_sym_4595 : (zmodNnrealFinsetDef S n N U m E₁ E₂).aux_sym_92 = (N.card : ℝ)⁻¹ * (aux_sym_8794 N (fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v)).aux_sym_92 := by
    simp [zmodNnrealFinsetDef, AuxNs4528.aux_sym_92, AuxNs4528.aux_eq_lem_6298, ENNReal.toReal_mul]
  have hc : ∑ v ∈ N, AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) ((fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v) v) (aux_sym_8794 N (fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v)) ≤
      ∑ _v ∈ N, (N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)) :=
    Finset.sum_le_sum fun v _ => AuxNs4630.card_le_of_measurable_zmod_lem_6 S hW hU hUI hm hk hE v
  rw [Finset.sum_const, nsmul_eq_mul] at hc
  rw [aux_sym_4595, aux_sym_4448, hn]
  calc (N.card : ℝ)⁻¹ * (∑ v ∈ N, AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) ((fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v) v) (aux_sym_8794 N (fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v)) -
        (N.card : ℝ) ^ 2 * ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)))
      ≤ (N.card : ℝ)⁻¹ * ((N.card : ℝ) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))) -
        (N.card : ℝ) ^ 2 * ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))) := by
        gcongr
    _ = (1 - 2 * (N.card : ℝ)⁻¹) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
        field_simp
        ring

theorem card_sum_le_of_measurable_lem (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (θ : OnePoint (ZMod p) → ℝ≥0) (hθ : ∀ v ∈ N, θ v ≤ 1) :
    (∑ v ∈ N, (θ v : ℝ)) * (2 * m + 1 - (N.card : ℝ)⁻¹) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) - (1 - 2 * (N.card : ℝ)⁻¹) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) ≤
      ∑ v ∈ N, AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (θ v • zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v) (zmodNnrealFinsetDef S n N U m E₁ E₂) - (zmodNnrealFinsetDef S n N U m E₁ E₂).aux_sym_92 := by
  have hK : (N.card : ℝ) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have hε : 0 ≤ (N.card : ℝ)⁻¹ := by positivity
  have aux_sym_4448 := AuxNs4630.sum_eq_lem_498 S (N := N) (U := U) (m := m) (E₁ := E₁) (E₂ := E₂)
  have hn := AuxNs4630.card_eq_of_measurable_lem S hW hU hUI hm hk hE
  have aux_sym_4595 : (zmodNnrealFinsetDef S n N U m E₁ E₂).aux_sym_92 = (N.card : ℝ)⁻¹ * (aux_sym_8794 N (fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v)).aux_sym_92 := by
    simp [zmodNnrealFinsetDef, AuxNs4528.aux_sym_92, AuxNs4528.aux_eq_lem_6298, ENNReal.toReal_mul]
  have hcon : ∀ v, AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (θ v • (fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v) v) (zmodNnrealFinsetDef S n N U m E₁ E₂) =
      (N.card : ℝ)⁻¹ * AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (θ v • (fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v) v) (aux_sym_8794 N (fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v)) := by
    intro v
    unfold zmodNnrealFinsetDef
    rw [AuxNs4528.eq_of_nnreal_lem_86]
    push_cast
    rfl
  have key : ∀ v ∈ N, (θ v : ℝ) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))) -
      ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)) - AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) ((fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v) v) (aux_sym_8794 N (fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v))) ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (θ v • (fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v) v) (aux_sym_8794 N (fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v)) := by
    intro v aux_sym_6589
    have hc := AuxNs4630.card_le_of_measurable_zmod_lem_6 S hW hU hUI hm hk hE v
    have h_step_37396 : (θ v : ℝ) ≤ 1 := by exact_mod_cast hθ v aux_sym_6589
    have h_step_54337 : (0 : ℝ) ≤ θ v := (θ v).2
    have h_step_48339 := AuxNs4528.aux_lem_17396 (aux_sym_8794 N (fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v)) (aux_sym_138 (K := aux_sym_7932 p) p v) 0 ((fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v) v) (θ v) ⟨h_step_54337, h_step_37396⟩
    beta_reduce at h_step_48339
    rw [AuxNs4528.aux_eq_zero_lem_1836, aux_sym_10020.AuxNs3948.eq_of_nnreal_lem_538 _ (hθ v aux_sym_6589)] at h_step_48339
    nlinarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at hsum
  simp only [hcon, ← Finset.mul_sum]
  rw [aux_sym_4595, aux_sym_4448, hn]
  have e1 : (N.card : ℝ)⁻¹ * ((∑ v ∈ N, (θ v : ℝ)) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)))) = (∑ v ∈ N, (θ v : ℝ)) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)) := by
    field_simp
  have e2 : (N.card : ℝ)⁻¹ * ((N.card : ℝ) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)))) - (N.card : ℝ)⁻¹ * ((N.card : ℝ) ^ 2 * ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))) =
      (1 - 2 * (N.card : ℝ)⁻¹) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
    field_simp
    ring
  have hm' := mul_le_mul_of_nonneg_left hsum hε
  nlinarith [e1, e2, hm']

theorem nnreal_card_le_of_measurable_lem (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, AuxNs5949 n (a v))
    (hc : ∀ v, AuxNs5949 n (c v)) (hac : ∀ v i, ∀ μ ∈ aux_decl_165 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (ω : OnePoint (ZMod p) → ℝ≥0) (hω : ∀ v ∈ N, ∀ μ ∈ U, a v m μ - c v m μ = ω v * μ.toNNReal)
    (hg : ∀ μ ∈ U, 0 < zmodNnrealFinsetDef_13 N (a - c) m μ) {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Indep (aux_sym_352 E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, aux_sym_34 Z (y v)) (s : OnePoint (ZMod p)) :
    aux_sym_6129 (zmodNnrealDef_14 S n (zmodNnrealFinsetDef_12 N a c) (zmodNnrealFinsetDef_26 N a c) E₁ E₂ s)
             (zmodNnrealDef_14 S n (nnrealDef_63 U m (N.card : ℝ≥0)⁻¹) (nnrealDef_76 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => zmodNnrealDef_14 S n (a (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v))
        (c (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) E₁ E₂ (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂
          y (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (zmodNnrealFinsetDef S n N U m E₁ E₂) := by
  classical
  have aux_sym_6142 : (N.card : ℝ) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have h_step_53579 : (N.card : ℝ)⁻¹ * N.card = 1 := inv_mul_cancel₀ aux_sym_6142
  have aux_sym_3785 := AuxNs4630.aux_le_lem_5225 hk
  have hb := AuxNs4630.of_measurable_nnreal_lem hU hUI hm 1 le_rfl (AuxNs4630.nnreal_lt_lem_24 (U := U) m)
  have he := AuxNs4630.of_measurable_nnreal_lem hU hUI hm 0 zero_le (AuxNs4630.nnreal_lt_lem_15 (U := U) m)
  have h_step_42796 := AuxNs4630.aux_le_lem_8513 (AuxNs4630.nnreal_lt_lem_15 (U := U) m) (AuxNs4630.nnreal_lt_lem_24 (U := U) m)
    le_rfl zero_le
  have hmeas := AuxNs4630.measurable_nnreal_le_lem_2 hU hUI
  set κ := integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) with hκ
  have aux_sym_10268 : ∀ v ∈ N, AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (min (ω v) 1 • zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U))
        (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v) (zmodNnrealFinsetDef S n N U m E₁ E₂) +
      ((∑ i ∈ Finset.range m, (integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a v i)) (aux_sym_9676 U) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c v i)) (aux_sym_9676 U))) -
        2 * m * ((min (ω v) 1 : ℝ≥0) : ℝ) * κ +
        (N.card : ℝ)⁻¹ * (integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a v m)) (aux_sym_9676 U) - ((min (ω v) 1 : ℝ≥0) : ℝ) * κ) +
        (1 - (N.card : ℝ)⁻¹) * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c v m)) (aux_sym_9676 U)) ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (zmodNnrealDef_14 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) (zmodNnrealFinsetDef S n N U m E₁ E₂) := by
    intro v aux_sym_6589
    obtain ⟨ha', hc', h_step_26302, hsa, aux_sym_9897⟩ := of_measurable_lem_48 hU hUI hm (ha v) (hc v) (hac v) (hω v aux_sym_6589)
    set θ := min (ω v) 1 with hθ
    set a' := a v - θ • auxDef_5939 (m + 1) (aux_sym_9676 U) with h_step_10003
    set c' := c v - θ • auxDef_5939 m (aux_sym_9676 U) with h_step_7631
    have h_step_37396 : θ ≤ 1 := min_le_right _ _
    have h_step_28844 : AuxNs5949 n (θ • auxDef_5939 (m + 1) (aux_sym_9676 U)) := of_measurable_nnreal_lem_28 hU hUI hm h_step_37396
    have h_step_10715 : AuxNs5949 n (θ • auxDef_5939 m (aux_sym_9676 U)) := of_measurable_nnreal_lem_28 hU hUI hm.le h_step_37396
    have hx : zmodNnrealDef_14 S n (a v) (c v) E₁ E₂ v =
        θ • zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v ⊞₂ zmodNnrealDef_14 S n a' c' E₁ E₂ v := by
      conv_lhs => rw [← hsa, ← aux_sym_9897]
      rw [eq_of_zmod_lem_200 S h_step_28844 ha' h_step_10715 hc' hE, eq_of_zmod_nnreal_lem_33 S hb he θ hE]
    have hy0 : 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (y v)) (zmodNnrealFinsetDef S n N U m E₁ E₂) := by
      have h := card_sum_le_of_measurable_lem_2 S hW hU hUI hm hk hE (y v)
      have h0 : ∑ w ∈ N, aux_sym_6129 (y v) (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w) = 0 :=
        Finset.sum_eq_zero fun w _ => by
          rw [aux_sym_876]
          exact aux_eq_zero_lem_338 aux_sym_5944 (of_zmod_nnreal_lem_47 S hb he hE w).1 (of_zmod_nnreal_lem_47 S hb he hE w).2 (hy v aux_sym_6589)
      rw [h0, mul_zero] at h
      exact h
    have hX := card_sum_le_of_measurable_lem_2 S hW hU hUI hm hk hE (zmodNnrealDef_14 S n a' c' E₁ E₂ v)
    have hP := eq_of_zmod_lem_341 S ha' hb hc' he h_step_26302 (fun i μ _ => h_step_42796 i μ) hE v
    have hQ : ∀ w, w ≠ v → aux_sym_6129 (zmodNnrealDef_14 S n a' c' E₁ E₂ v) (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w) =
        aux_decl_156 p n a' (auxDef_5939 m (aux_sym_9676 U)) + aux_decl_156 p n c' (auxDef_5939 (m + 1) (aux_sym_9676 U)) :=
      fun w hw => eq_of_zmod_lem_116 S ha' hb hc' he h_step_26302 (fun i μ _ => h_step_42796 i μ) hE (Ne.symm hw)
    have hsum : ∑ w ∈ N, aux_sym_6129 (zmodNnrealDef_14 S n a' c' E₁ E₂ v) (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w) =
        (aux_decl_156 p n a' (auxDef_5939 (m + 1) (aux_sym_9676 U)) + aux_decl_156 p n c' (auxDef_5939 m (aux_sym_9676 U))) +
          ((N.card : ℝ) - 1) * (aux_decl_156 p n a' (auxDef_5939 m (aux_sym_9676 U)) + aux_decl_156 p n c' (auxDef_5939 (m + 1) (aux_sym_9676 U))) := by
      have hsplit : ∀ w ∈ N, aux_sym_6129 (zmodNnrealDef_14 S n a' c' E₁ E₂ v) (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w) =
          (aux_decl_156 p n a' (auxDef_5939 m (aux_sym_9676 U)) + aux_decl_156 p n c' (auxDef_5939 (m + 1) (aux_sym_9676 U))) +
            (if w = v then (aux_decl_156 p n a' (auxDef_5939 (m + 1) (aux_sym_9676 U)) + aux_decl_156 p n c' (auxDef_5939 m (aux_sym_9676 U))) -
              (aux_decl_156 p n a' (auxDef_5939 m (aux_sym_9676 U)) + aux_decl_156 p n c' (auxDef_5939 (m + 1) (aux_sym_9676 U))) else 0) := by
        intro w _
        by_cases hwv : w = v
        · subst hwv; rw [if_pos rfl, hP]; ring
        · rw [if_neg hwv, hQ w hwv, add_zero]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_eq' N v, if_pos aux_sym_6589]
      ring
    have aux_sym_6483 := finset_sum_eq_of_nnreal_lem hUI hm a' 1 (AuxNs4630.nnreal_lt_lem_24 (U := U) m)
    have h_step_6834 := finset_sum_eq_of_nnreal_lem hUI hm a' 0 (AuxNs4630.nnreal_lt_lem_15 (U := U) m)
    have h_step_4682 := finset_sum_eq_of_nnreal_lem hUI hm c' 1 (AuxNs4630.nnreal_lt_lem_24 (U := U) m)
    have h_step_41748 := finset_sum_eq_of_nnreal_lem hUI hm c' 0 (AuxNs4630.nnreal_lt_lem_15 (U := U) m)
    have h_step_48612 : ∀ i, a v i = (θ • auxDef_5939 (m + 1) (aux_sym_9676 U)) i + a' i := fun i => by
      conv_lhs => rw [← hsa]
      rfl
    have h_step_31198 : ∀ i, c v i = (θ • auxDef_5939 m (aux_sym_9676 U)) i + c' i := fun i => by
      conv_lhs => rw [← aux_sym_9897]
      rfl
    have aux_sym_7135 : ∀ i, i ≤ m → integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a v i)) (aux_sym_9676 U) = integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a' i)) (aux_sym_9676 U) + θ * κ := by
      intro i hi
      refine eq_of_measurable_nnreal_lem hU hUI (ha'.1 i) ⟨ha'.2.1.choose, fun μ => ha'.2.1.choose_spec i μ⟩ θ ?_
      rw [h_step_48612 i, Pi.smul_apply]
      unfold auxDef_5939
      rw [if_pos (by omega)]
    have aux_sym_3851 : ∀ i, i < m → integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c v i)) (aux_sym_9676 U) = integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c' i)) (aux_sym_9676 U) + θ * κ := by
      intro i hi
      refine eq_of_measurable_nnreal_lem hU hUI (hc'.1 i) ⟨hc'.2.1.choose, fun μ => hc'.2.1.choose_spec i μ⟩ θ ?_
      rw [h_step_31198 i, Pi.smul_apply]
      unfold auxDef_5939
      rw [if_pos hi]
    have h_step_31144 : c v m = c' m := by
      rw [h_step_31198 m]
      simp [auxDef_5939]
    have h_step_31216 : ∑ i ∈ Finset.range m, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a' i)) (aux_sym_9676 U) =
        ∑ i ∈ Finset.range m, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a v i)) (aux_sym_9676 U) - m * θ * κ := by
      rw [Finset.sum_congr rfl fun i hi => aux_sym_7135 i (Finset.mem_range.1 hi).le, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have h_step_13241 : ∑ i ∈ Finset.range m, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c' i)) (aux_sym_9676 U) =
        ∑ i ∈ Finset.range m, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c v i)) (aux_sym_9676 U) - m * θ * κ := by
      rw [Finset.sum_congr rfl fun i hi => aux_sym_3851 i (Finset.mem_range.1 hi), Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have h_step_47264 := aux_sym_7135 m le_rfl
    rw [h_step_31144] at *
    have h1 := AuxNs4528.aux_le_lem_10053 (zmodNnrealFinsetDef S n N U m E₁ E₂) (aux_sym_138 (K := aux_sym_7932 p) p v) (zmodNnrealDef_14 S n (a v) (c v) E₁ E₂ v) (y v)
    have h2 := AuxNs4528.aux_le_lem_10053 (zmodNnrealFinsetDef S n N U m E₁ E₂) (aux_sym_138 (K := aux_sym_7932 p) p v)
      (θ • zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ v) (zmodNnrealDef_14 S n a' c' E₁ E₂ v)
    rw [← hx] at h2
    rw [hsum, aux_sym_6483, h_step_6834, h_step_4682, h_step_41748, h_step_31216, h_step_13241] at hX
    rw [Finset.sum_add_distrib]
    push_cast at hX ⊢
    have key : (N.card : ℝ)⁻¹ * (((∑ i ∈ Finset.range m, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a v i)) (aux_sym_9676 U) - m * θ * κ) +
        1 * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a' m)) (aux_sym_9676 U) + (∑ i ∈ Finset.range m, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c v i)) (aux_sym_9676 U) - m * θ * κ + 0 * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c' m)) (aux_sym_9676 U))) +
        ((N.card : ℝ) - 1) * ((∑ i ∈ Finset.range m, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a v i)) (aux_sym_9676 U) - m * θ * κ + 0 * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a' m)) (aux_sym_9676 U)) +
          (∑ i ∈ Finset.range m, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c v i)) (aux_sym_9676 U) - m * θ * κ + 1 * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c' m)) (aux_sym_9676 U)))) =
        ∑ i ∈ Finset.range m, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a v i)) (aux_sym_9676 U) + ∑ i ∈ Finset.range m, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c v i)) (aux_sym_9676 U) -
          2 * m * θ * κ + (N.card : ℝ)⁻¹ * (integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a v m)) (aux_sym_9676 U) - θ * κ) +
          (1 - (N.card : ℝ)⁻¹) * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c' m)) (aux_sym_9676 U) := by
      rw [h_step_47264]
      linear_combination (∑ i ∈ Finset.range m, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a v i)) (aux_sym_9676 U) +
        ∑ i ∈ Finset.range m, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c v i)) (aux_sym_9676 U) - 2 * m * θ * κ + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c' m)) (aux_sym_9676 U)) * h_step_53579
    linarith
  have aux_sym_8921 : AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => zmodNnrealDef_14 S n (a (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v))
        (c (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) E₁ E₂ (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v) ⊞₂
          y (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) (zmodNnrealFinsetDef S n N U m E₁ E₂) =
      ∑ v ∈ N, AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (zmodNnrealDef_14 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) (zmodNnrealFinsetDef S n N U m E₁ E₂) -
        (zmodNnrealFinsetDef S n N U m E₁ E₂).aux_sym_92 := by
    unfold AuxNs4528.AuxNs6552
    rw [Finset.sum_map]
    simp only [AuxNs5099.eq_of_zmod_lem_284]
  have hcon := card_sum_le_of_measurable_lem S hW hU hUI hm hk hE (fun v => min (ω v) 1) (fun v _ => min_le_right _ _)
  have h_step_22636 := Finset.sum_le_sum aux_sym_10268
  rw [Finset.sum_add_distrib] at h_step_22636
  have hA := aux_lem_30060 hW ha hc hac (N := N)
  have hC := aux_lem_5679 hW ha hc hac (N := N)
  have hCA : ∀ i, ∀ μ ∈ aux_decl_165 p, zmodNnrealFinsetDef_26 N a c i μ ≤ zmodNnrealFinsetDef_12 N a c i μ := fun i μ hμ => (aux_le_lem_7058 hW ha hc hac i μ hμ).1
  have aux_sym_6184 := AuxNs4630.of_measurable_nnreal_lem hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (AuxNs4630.nnreal_lt_lem_26 (U := U) m _)
  have h_step_7437 := AuxNs4630.of_measurable_nnreal_lem hU hUI hm (N.card : ℝ≥0)⁻¹ aux_sym_3785 (AuxNs4630.nnreal_lt_lem_20 (U := U) m _)
  have h_step_21099 := AuxNs4630.aux_le_lem_8513 (AuxNs4630.nnreal_lt_lem_20 (U := U) m (N.card : ℝ≥0)⁻¹) (AuxNs4630.nnreal_lt_lem_26 (U := U) m _)
    le_rfl (AuxNs4630.nnreal_card_le_lem_2 hk)
  rw [eq_of_zmod_lem_341 S hA aux_sym_6184 hC h_step_7437 hCA (fun i μ _ => h_step_21099 i μ) hE s,
    finset_sum_eq_of_nnreal_lem hUI hm _ _ (AuxNs4630.nnreal_lt_lem_26 m _), finset_sum_eq_of_nnreal_lem hUI hm _ _ (AuxNs4630.nnreal_lt_lem_20 m _), aux_sym_8921,
    NNReal.coe_sub aux_sym_3785]
  have htA : ∑ i ∈ Finset.range m, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_12 N a c i)) (aux_sym_9676 U) +
      ∑ i ∈ Finset.range m, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_26 N a c i)) (aux_sym_9676 U) =
      ∑ v ∈ N, ∑ i ∈ Finset.range m, (integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a v i)) (aux_sym_9676 U) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c v i)) (aux_sym_9676 U)) := by
    rw [← Finset.sum_add_distrib, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => sum_mem_of_measurable_zmod_lem hW hU hUI ha hc hac i
  have h_step_5902 : integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_12 N a c m)) (aux_sym_9676 U) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_26 N a c m)) (aux_sym_9676 U) =
      ∑ v ∈ N, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a v m)) (aux_sym_9676 U) + ∑ v ∈ N, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c v m)) (aux_sym_9676 U) := by
    rw [sum_mem_of_measurable_zmod_lem (N := N) hW hU hUI ha hc hac m, Finset.sum_add_distrib]
  have h_step_24235 := nnreal_sum_mem_of_measurable_lem hU hUI ha hc hac ω hω hg
  beta_reduce at hcon
  have hR : ∑ v ∈ N, ((∑ i ∈ Finset.range m, (integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a v i)) (aux_sym_9676 U) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c v i)) (aux_sym_9676 U))) -
        2 * m * ((min (ω v) 1 : ℝ≥0) : ℝ) * κ +
        (N.card : ℝ)⁻¹ * (integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a v m)) (aux_sym_9676 U) - ((min (ω v) 1 : ℝ≥0) : ℝ) * κ) +
        (1 - (N.card : ℝ)⁻¹) * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c v m)) (aux_sym_9676 U)) =
      (∑ v ∈ N, ∑ i ∈ Finset.range m, (integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a v i)) (aux_sym_9676 U) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c v i)) (aux_sym_9676 U))) -
        2 * m * (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ +
        (N.card : ℝ)⁻¹ * ((∑ v ∈ N, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a v m)) (aux_sym_9676 U)) - (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ) +
        (1 - (N.card : ℝ)⁻¹) * ∑ v ∈ N, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c v m)) (aux_sym_9676 U) := by
    rw [eq_comm]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [hR] at h_step_22636
  have hfin : (∑ i ∈ Finset.range m, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_12 N a c i)) (aux_sym_9676 U) +
        (1 - (N.card : ℝ)⁻¹) * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_12 N a c m)) (aux_sym_9676 U)) +
      (∑ i ∈ Finset.range m, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_26 N a c i)) (aux_sym_9676 U) +
        (N.card : ℝ)⁻¹ * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_26 N a c m)) (aux_sym_9676 U)) =
      ((∑ v ∈ N, ∑ i ∈ Finset.range m, (integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a v i)) (aux_sym_9676 U) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c v i)) (aux_sym_9676 U))) -
        2 * m * (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ +
        (N.card : ℝ)⁻¹ * ((∑ v ∈ N, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a v m)) (aux_sym_9676 U)) - (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ) +
        (1 - (N.card : ℝ)⁻¹) * ∑ v ∈ N, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c v m)) (aux_sym_9676 U)) +
      ((∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * (2 * m + 1 - (N.card : ℝ)⁻¹) * κ - (1 - 2 * (N.card : ℝ)⁻¹) * κ) := by
    linear_combination htA + (1 / 2 : ℝ) * h_step_5902 + (1 / 2 - (N.card : ℝ)⁻¹) * h_step_24235
  push_cast
  linarith [h_step_22636, hcon, hfin]


end aux_sym_9833.Cone

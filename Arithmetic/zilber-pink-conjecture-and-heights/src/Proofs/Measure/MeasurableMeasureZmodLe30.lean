module
public import Proofs.Measure.MeasurableMeasureZmodLe28
public import Proofs.Measure.MeasurableMeasureMatrixEq10
public import Proofs.Measure.MeasurableMeasureMatrix22
public import Proofs.Measure.MeasurableMeasurePrime14

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs2527
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

theorem card_le_of_measurable_zmod_lem_5 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {lo hi : ℝ} (hlo : 0 < lo)
    (h_step_52389 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    {v : OnePoint (ZMod p)} (aux_sym_6589 : v ∉ N) {L L' : aux_sym_1797 → ZMod (p ^ n)} (hF : AuxNs6901 E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) {r : ℝ≥0}
    (hr : (r : ℝ) ≤ hi) (hra : ∀ μ ∈ aux_decl_165 p, r ≤ a (n - 1) μ) (h_step_36781 : ∀ μ ∈ U, c m μ + r ≤ a m μ) :
    aux_decl_156 p n (a + c) (auxDef_5939 m (aux_sym_9676 U)) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c m)) (aux_sym_9676 U) +
        r * integralPrimeNnrealDef_3 p (aux_sym_9676 U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (zmodPrimeNnrealDef_6 S n a L ⊞₂ zmodPrimeNnrealDef_6 S n c L') (zmodNnrealFinsetDef S n N U m E₁ E₂) := by
  classical
  have h_step_14446 := AuxNs6610.AuxNs6901.aux_lem_10183 hE hF
  have hL : AuxNs2909 L := AuxNs2909.aux_decl_90 h_step_14446
  have hL' : AuxNs2909 L' := AuxNs2909.snd h_step_14446
  have hi : Indep L L' := AuxNs2909.aux_lem_150 h_step_14446
  have hβ := MeasurableMeasureNs73.of_nnreal_lem_123 n r
  have ha' := MeasurableMeasureNs73.of_nnreal_lem_325 ha r
  have hb := AuxNs6610.of_measurable_lem_11 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := AuxNs6610.of_measurable_lem_11 (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ aux_decl_165 p, auxDef_5939 m (aux_sym_9676 U) i μ ≤ auxDef_5939 (m + 1) (aux_sym_9676 U) i μ ∧
      auxDef_5939 (m + 1) (aux_sym_9676 U) (i + 1) μ ≤ auxDef_5939 m (aux_sym_9676 U) i μ := by
    intro i μ _
    simp only [auxDef_5939]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have hA : zmodPrimeNnrealDef_6 S n a L = zmodPrimeNnrealDef_6 S n (auxDef_5939 n (fun _ : ℝ => r)) L ⊞₂ zmodPrimeNnrealDef_6 S n (MeasurableMeasureNs73.aux_sym_6712 n r a) L := by
    rw [← aux_eq_lem_14879 S hβ ha' hL]
    exact congrFun (aux_eq_lem_9027 S fun i μ hμ => MeasurableMeasureNs73.eq_of_nnreal_lem_239 ha hra i μ hμ) L
  have h_step_18726 : AuxNs5949 n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have fx := (S.aux_lem_5543 hL).2 _ (aux_sym_6999 S hβ (E := L))
  have fx' := (S.aux_lem_5543 hL).2 _ (aux_sym_6999 S ha' (E := L))
  have h_step_1982 := (S.aux_lem_5543 hL).2 _ (aux_sym_6999 S ha (E := L))
  have aux_sym_10730 := (S.aux_lem_5543 hL').2 _ (aux_sym_6999 S h_step_18726 (E := L'))
  have h_step_11047 := (S.aux_lem_5543 hL').2 _ (aux_sym_6999 S hc (E := L'))
  rw [hA] at h_step_1982
  have h_step_45794 := (dist_eq_lem_155 hi fx.1 fx'.1 h_step_1982.1 fx.2 fx'.2 aux_sym_10730.2 h_step_11047.2).2.2
  rw [aux_eq_zero_lem_1251 S hL', aux_sym_4274, aux_sym_3680] at h_step_45794
  have hsplit : zmodPrimeNnrealDef_6 S n a L ⊞₂ zmodPrimeNnrealDef_6 S n c L' = zmodPrimeNnrealDef_6 S n (auxDef_5939 n (fun _ : ℝ => r)) L ⊞₂
      (zmodPrimeNnrealDef_6 S n (MeasurableMeasureNs73.aux_sym_6712 n r a) L ⊞₂ zmodPrimeNnrealDef_6 S n c L') := by
    rw [hA, h_step_45794]
  have aux_sym_903 := AuxNs4528.aux_le_lem_10053 (ξ := zmodNnrealFinsetDef S n N U m E₁ E₂) (s := aux_sym_138 (K := aux_sym_7932 p) p v)
    (z := zmodPrimeNnrealDef_6 S n (auxDef_5939 n (fun _ : ℝ => r)) L) (z' := zmodPrimeNnrealDef_6 S n (MeasurableMeasureNs73.aux_sym_6712 n r a) L ⊞₂ zmodPrimeNnrealDef_6 S n c L')
  have h_step_26231 := card_le_of_measurable_zmod_lem S hW hU hUI hlo h_step_52389 hm hk hE aux_sym_6589 hF (r := fun _ : ℝ => r) measurable_const
    ⟨r, fun _ => le_rfl⟩ (t := r) hr (fun _ _ => le_rfl)
  have hgen := card_sum_le_of_measurable_lem_2 S hW hU hUI hm hk hE (zmodPrimeNnrealDef_6 S n (MeasurableMeasureNs73.aux_sym_6712 n r a) L ⊞₂ zmodPrimeNnrealDef_6 S n c L')
  have h_step_7190 : 0 < N.card := by omega
  have aux_sym_6804 : (0 : ℝ) < N.card := by exact_mod_cast h_step_7190
  have hsum : (N.card : ℝ) * (aux_decl_156 p n (MeasurableMeasureNs73.aux_sym_6712 n r a + c) (auxDef_5939 m (aux_sym_9676 U)) +
      ∑ i ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (MeasurableMeasureNs73.aux_sym_6712 n r a i ⊓ c i))
        (aux_sym_9833.aux_sym_23 p (auxDef_5939 (m + 1) (aux_sym_9676 U) i - auxDef_5939 m (aux_sym_9676 U) i))) ≤
      ∑ w ∈ N, aux_sym_6129 (zmodPrimeNnrealDef_6 S n (MeasurableMeasureNs73.aux_sym_6712 n r a) L ⊞₂ zmodPrimeNnrealDef_6 S n c L')
        (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w => aux_sym_6129 (zmodPrimeNnrealDef_6 S n (MeasurableMeasureNs73.aux_sym_6712 n r a) L ⊞₂ zmodPrimeNnrealDef_6 S n c L')
        (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w)) _
      (fun w _ => finset_sum_le_of_zmod_lem_6 S ha' hc hb he hint hE hF w)
    rw [nsmul_eq_mul] at h
    exact h
  have h_step_41060 := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr aux_sym_6804).le
  rw [← mul_assoc, inv_mul_cancel₀ aux_sym_6804.ne', one_mul] at h_step_41060
  have h_step_24235 := MeasurableMeasureNs73.finset_sum_mem_of_measurable_lem hW hU hUI ha hc hm hra h_step_36781
  rw [hsplit]
  linarith [aux_sym_903, h_step_26231, hgen, h_step_41060, h_step_24235]


theorem card_le_of_measurable_zmod_lem_3 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {lo hi : ℝ} (hlo : 0 < lo)
    (h_step_52389 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    {v : OnePoint (ZMod p)} (aux_sym_6589 : v ∉ N) {L L' : aux_sym_1797 → ZMod (p ^ n)} (hF : AuxNs6901 E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (hac : ∀ i, ∀ μ ∈ aux_decl_165 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (h_step_13206 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    aux_decl_156 p n (a + c) (auxDef_5939 m (aux_sym_9676 U)) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c m)) (aux_sym_9676 U) +
        θ * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) * (1 - (2 * n + 2) * (N.card : ℝ)⁻¹) ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (zmodPrimeNnrealDef_6 S n a L ⊞₂ zmodPrimeNnrealDef_6 S n c L') (zmodNnrealFinsetDef S n N U m E₁ E₂) := by
  rw [MeasurableMeasureNs73.of_measurable_lem_46 hW hU hUI ha hc hm]
  exact card_le_of_measurable_zmod_lem_4 S hW hU hUI hlo h_step_52389 hm hk hE aux_sym_6589 hF ha hc hac hθ h_step_13206


end aux_sym_9833.Cone.AuxNs2527

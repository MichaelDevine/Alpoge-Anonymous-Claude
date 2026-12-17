module

public import Proofs.Measure.MeasureEventuallyFilterLe57
public import Proofs.Measure.MeasureFilterDist27

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4126
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256 _root_.aux_sym_4249.aux_sym_1256.AuxNs4126
open aux_sym_10020

theorem dist_le_lem_183 {X : Type} [MetricSpace X] [MulAction auxDef_4947 X] [IsIsometricSMul auxDef_4947 X] (g : auxDef_4947)
    (x y : X) : dist (g • x) x ≤ dist (g • y) y + 2 * dist x y := by
  linarith [dist_triangle4 (g • x) (g • y) y x, dist_smul g x y, dist_comm y x]

section
variable {K : Type} [Field K] [Infinite K] {W : AuxStruct53 K} {ι Δ : Type} [Fintype ι]

def AuxNs55 (L : AuxNs2646 W.M W.mass) (ν : ι → K) (ϑ R τ D : ℝ) (Z : aux_sym_1797 → Δ) (z : ι → W.M.F)
    (u : W.M.F) : Prop :=
  ∀ {Γ : Type} [Fintype Γ] (E : aux_sym_1797 → Γ) (x aux_sym_10735 : ι → W.M.F) (x₀ : W.M.F) (χ : aux_sym_6440 L.S) (g : auxDef_4947)
    (δ : ℝ), AuxNs2909 E → Indep E Z →
    (∀ i, AuxNs3846 (x i) ∧ aux_sym_34 E (x i) ∧ aux_sym_740 (aux_sym_10735 i) R ∧ dist (aux_sym_10735 i) (x i) ≤ τ) → AuxNs3846 x₀ →
    aux_sym_34 E x₀ → aux_sym_740 χ R → L.integralEnnrealNnrealDef χ ≠ ∞ → ϑ * (L.integralEnnrealNnrealDef χ).toReal ≤ 1 →
    (∀ i, dist (L.aux_sym_7362 (ν i) χ) (x i) ≤ 3) → dist (L.aux_sym_7362 0 χ) x₀ ≤ 3 →
    (∀ i, dist (g • (aux_sym_10735 i ⊞₂ z i)) (aux_sym_10735 i ⊞₂ z i) ≤ δ) → dist (g • (x₀ ⊞₂ u)) (x₀ ⊞₂ u) ≤ δ + D
end

theorem eventually_le_lem_12 :
    ∀ᶠ s : Sc in aux_decl_282, 0 < s.aux_sym_1530 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.aux_sym_1530 16 := by
  filter_upwards [eventually_le_lem_19 1, eventually_le_lem_51 4 21] with s hl aux_sym_5952
  refine ⟨by unfold Sc.aux_sym_1530; positivity, by linarith, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.aux_sym_1530 16 := by rw [Sc.aux_sym_1530, inv_pow]; field_simp; ring

theorem eventually_le_lem_33 : ∀ᶠ s : Sc in aux_decl_282, ∀ {K : Type} [Field K] [Infinite K] (W : AuxStruct53 K)
    [W.IsDense] (L : AuxNs2646 W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ)
    (Z : aux_sym_1797 → Δ) (z : ι → W.M.F) (h_step_30717 : aux_sym_6440 L.S), AuxNs96 ν s.J⁻¹ →
    (∀ i, aux_sym_34 Z (z i) ∧ aux_sym_740 (z i) (s.lam ^ 5) ∧ aux_sym_2804 (z i) ≤ m) →
    L.AuxNs83 ν (s.aux_sym_1530 16) z h_step_30717 → aux_sym_740 h_step_30717 (s.lam ^ 5) →
    AuxNs55 L ν (s.aux_sym_1530 16) (s.lam ^ 5) (s.aux_sym_1530 17) (20 * √(m + 1)) Z z (L.aux_sym_7362 0 h_step_30717) := by
  filter_upwards [_root_.aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.split 16, eventually_le_lem_12, eventually_le_lem_19 1] with s sp ⟨pos, h_step_17229, cardDef_69⟩ hl
    K _ _ W _ L ι Δ _ _ ν m Z z h_step_30717 hν hz h₀ r₀
  intro Γ _ E x aux_sym_10735 x₀ χ g δ hE hi hx n₀ f₀ hχ fin h_step_53737 aux_sym_3679 aux_sym_8290 hg
  have hm : 0 ≤ m := (aux_sym_6881 _).trans (hz (Classical.arbitrary ι)).2.2
  have aux_sym_5829 : ∀ i, aux_sym_740 (aux_sym_10735 i ⊞₂ z i) (2 * s.lam ^ 5) := fun i => by
    simpa [two_mul] using (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, hξ, h_step_23846⟩ := L.aux_lem_249 hν pos (by positivity) cardDef_69 _ aux_sym_5829
  have sq := sp W L ν (s.aux_sym_1530 16) (s.lam ^ 5) m E Z x aux_sym_10735 z x₀ 0 χ h_step_30717 ξ hν le_rfl
    (pow_le_pow_right₀ hl (by norm_num)) hm hE hi hx n₀ f₀ hz hχ fin h_step_53737 aux_sym_3679 aux_sym_8290 h₀ r₀ hξ h_step_23846
  have aux_sym_6609 := (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (sq.trans
    (by rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num : _ ≤ (10 * √(m + 1)) ^ 2))
  have move := dist_le_lem_159 L pos.le g hξ hξ hg ⟨_, _, hν, pos, by positivity, cardDef_69, aux_sym_5829⟩ 0
  linarith [dist_le_lem_183 g (x₀ ⊞₂ L.aux_sym_7362 0 h_step_30717) (L.aux_sym_7362 0 ξ), dist_comm (L.aux_sym_7362 0 ξ) (x₀ ⊞₂ L.aux_sym_7362 0 h_step_30717)]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4126

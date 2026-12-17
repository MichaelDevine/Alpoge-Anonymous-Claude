module
public import Proofs.Measure.MeasureEventuallyFilterLe46
public import Proofs.Measure.MeasureFilterDist27
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasureEventuallyFilterLe6
public import Proofs.Measure.MeasureEventuallyFilterLe55

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4126
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
section
variable {K : Type} [Field K] [Infinite K] {W : AuxStruct53 K} {ι Δ : Type} [Fintype ι]
end
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_12 : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, 0 < s.aux_sym_1530 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.aux_sym_1530 16 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_19 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 4 21 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))] with s hl aux_sym_5952
  have pos : 0 < s.lam := by linarith
  refine ⟨by unfold Sc.aux_sym_1530; positivity, pos.le, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.aux_sym_1530 16 := by rw [Sc.aux_sym_1530, inv_pow]; field_simp; ring
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_33 : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ {K : Type} [Field K] [Infinite K] (W : AuxStruct53 K) [W.IsDense]
    (L : AuxNs2646 W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ) (Z : aux_sym_1797 → Δ)
    (z : ι → W.M.F) (h_step_30717 : aux_sym_6440 L.S), AuxNs96 ν s.J⁻¹ → (∀ i, aux_sym_34 Z (z i) ∧ aux_sym_740 (z i) (s.lam ^ 5) ∧ aux_sym_2804 (z i) ≤ m) →
    L.AuxNs83 ν (s.aux_sym_1530 16) z h_step_30717 → aux_sym_740 h_step_30717 (s.lam ^ 5) →
    AuxNs55 L ν (s.aux_sym_1530 16) (s.lam ^ 5) (s.aux_sym_1530 17) (20 * √(m + 1)) Z z (L.aux_sym_7362 0 h_step_30717) := by
  filter_upwards [aux_sym_5167.aux_sym_2357.split 16 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_12,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s hs ⟨aux_sym_4395, hl, hπ⟩ hl₁ K _ _ W _ L ι Δ _ _ ν m Z z h_step_30717 hν hz h₀ r₀
    Γ _ E x aux_sym_10735 x₀ χ g δ hE hi hx n₀ f₀ hχ fin dg aux_sym_3679 aux_sym_8290 hg
  have hm : 0 ≤ m := (aux_sym_6881 _).trans (hz (Classical.arbitrary ι)).2.2
  have range : ∀ i, aux_sym_740 (aux_sym_10735 i ⊞₂ z i) (2 * s.lam ^ 5) := fun i => two_mul (s.lam ^ 5) ▸ (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, h, r⟩ := L.aux_lem_249 hν aux_sym_4395 (by positivity) hπ _ range
  have close := hs W L ν _ _ m E Z x aux_sym_10735 z x₀ 0 χ h_step_30717 ξ hν le_rfl (pow_le_pow_right₀ hl₁ (by norm_num)) hm hE hi hx n₀ f₀
    hz hχ fin dg aux_sym_3679 aux_sym_8290 h₀ r₀ h r
  have close' : dist (L.aux_sym_7362 0 ξ) (x₀ ⊞₂ L.aux_sym_7362 0 h_step_30717) ≤ 10 * √(m + 1) := by
    refine (abs_le_of_sq_le_sq' (close.trans_eq ?_) (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have move := dist_le_lem_159 L aux_sym_4395.le g h h hg ⟨_, _, hν, aux_sym_4395, by positivity, hπ, range⟩ 0
  linarith [dist_le_lem_183 g (x₀ ⊞₂ L.aux_sym_7362 0 h_step_30717) (L.aux_sym_7362 0 ξ), dist_comm (L.aux_sym_7362 0 ξ) (x₀ ⊞₂ L.aux_sym_7362 0 h_step_30717)]
end aux_sym_4249.aux_sym_1256.AuxNs4126

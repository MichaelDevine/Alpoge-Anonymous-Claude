import Proofs.Measure.MeasurePrimeEventuallyLe
import Proofs.Measure.MeasureZmodPrimeLe24
import Proofs.Measure.MeasureZmodPrimeEq18
import Proofs.Measure.MeasureZmodPrimeEq4
import Proofs.Measure.MeasurePrimeEventuallyDefs4
import Proofs.Measure.MeasureZmodPrimeLe31
import Proofs.Measure.MeasureZmodEventuallyDefs7
import Proofs.Measure.MeasureZmodEventuallyEq2

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020 AuxNs1721
variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_9 (c : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] (h_step_16647 : 4 * c + 5 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) :
        ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (W : zmodPrimeDef_17 p.1) [W.IsDense]
    (x x' : (aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : aux_sym_1797 → ℤ) (Q : ℤ)
    (E' : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n)),
    AuxStruct273 x → AuxStruct273 x' → Le x (aux_sym_9505 W) → Le x' (aux_sym_9505 W) → Loc X → Loc Y →
            AuxNs2627 s n C₀ (fun ω => X ω + Q * Y ω) →
    AuxNs2909 E' → Indep E' (fun ω => X ω + Q * Y ω) → aux_sym_297 (fun ω => E' ω ≠ aux_sym_4713 _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, AuxNs2909 (aux_sym_352 E₁ E₂) ∧ aux_sym_297 (fun ω => E₁ ω ≠ aux_sym_4713 _ X ω ∨ E₂ ω ≠ aux_sym_4713 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, aux_sym_7357 s E (fun ω => X ω + Q * Y ω) →
        dist (aux_decl_921 (fun ω => X ω + Q * Y ω) (x (aux_decl_292 E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.aux_sym_1530 c := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_lem_21 n h₀,
    aux_sym_5167.aux_sym_2357.aux_lem_10138 (c + 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_50 8 0 c (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ aux_sym_1480 h_step_8013 hi h_step_37805
  clear h_step_16647
  obtain ⟨L₀, h_step_52476, h_step_4487⟩ := aux_sym_1480.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := aux_sym_5167.aux_sym_2357.dist_le_of_zmod_lem_16 (num p) hx hx' le h_step_52476 h_step_4487 h_step_8013 hi h_step_37805
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (aux_le_lem_2907 s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith
end aux_sym_4249.aux_sym_1256

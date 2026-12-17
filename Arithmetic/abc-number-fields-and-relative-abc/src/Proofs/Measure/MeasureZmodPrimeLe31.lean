import Proofs.Measure.MeasureZmodEventuallyDefs2
import Proofs.Measure.MeasurePrimeEventuallyDefs4
import Proofs.Measure.MeasureZmodEventuallyDefs7
import Proofs.Measure.MeasureZmodPrimeEq18

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1721
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : aux_sym_5167.aux_sym_2357.aux_sym_25 s n C₀ p)
include h
theorem _root_.aux_sym_5167.aux_sym_2357.dist_le_of_zmod_lem_16 {x x' : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F} {X Y : aux_sym_1797 → ℤ} {Q : ℤ}
    {E' L₀ : aux_sym_1797 → ZMod (p ^ n)} (hx : AuxStruct273 x)
    (hx' : AuxStruct273 x') (le : Le x (aux_sym_9505 W)) (h_step_52476 : AuxNs2909 L₀)
    (h_step_4487 : aux_sym_297 (fun ω => L₀ ω ≠ aux_sym_4713 _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (h_step_8013 : AuxNs2909 E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (h_step_37805 : aux_sym_297 (fun ω => E' ω ≠ aux_sym_4713 _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, AuxNs2909 (aux_sym_352 E₁ E₂) ∧ aux_sym_297 (fun ω => E₁ ω ≠ aux_sym_4713 _ X ω ∨ E₂ ω ≠ aux_sym_4713 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, aux_sym_7357 s E (fun ω => X ω + Q * Y ω) →
        dist (aux_decl_921 (fun ω => X ω + Q * Y ω) (x (aux_decl_292 E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * aux_sym_10288 s := by
  obtain ⟨aux_sym_4813, aux_sym_9858⟩ := h.aux_sym_182 4
  obtain ⟨h_step_7304, aux_sym_7098⟩ := h.aux_sym_182 3
  set V := fun ω => X ω + Q * Y ω with hV
  have aux_sym_3082 : auxDef_10189 (aux_sym_4713 (p ^ n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, h_step_54936, iL, aux_sym_7517⟩ := aux_lem_16378 hi.symm aux_sym_3082 h_step_52476
  replace aux_sym_7517 := aux_sym_7517.trans h_step_4487
  obtain ⟨u₁, i₁⟩ := aux_lem_11754 (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) h_step_54936
      (aux_lem_28188 iL (aux_sym_10186 _ _))
    (by aux_lem_18450)
  refine ⟨_, E', aux_lem_10183 u₁ h_step_8013 i₁, ?_, fun E hE => ?_⟩
  · refine (aux_le_lem_2945 aux_sym_7517 h_step_37805 fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, aux_sym_4713, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show aux_decl_292 (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q =
      L from funext fun ω => by simp [aux_decl_292], aux_sym_7494,
    aux_eq_lem_2134 iL.symm (aux_sym_2975 _ _) (hx'.aux_sym_3123 _ h_step_8013) (hx'.eqv.aux_sym_35 h_step_8013)
        ((hx.eqv.aux_sym_35 h_step_54936).mono (aux_sym_10186 _ _))]
  have d₁ := dist_le_lem_357 h.aux_le_lem_2037 h.zmod_log_le_lem_15 hx.eqv (aux_lem_29449 le) h_step_54936 hi.2.1 aux_sym_3082 aux_sym_7517 (by linarith)
  have d₂ := aux_sym_3679 h.aux_le_lem_2037 h.zmod_log_le_lem_15 hx.eqv (aux_lem_29449 le) h_step_54936 hE.1
    ((aux_le_lem_2945 aux_sym_7517 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans
        (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (aux_decl_921 V (x L)) (x E) (x L)]
end aux_sym_4249.aux_sym_1256.AuxNs1721

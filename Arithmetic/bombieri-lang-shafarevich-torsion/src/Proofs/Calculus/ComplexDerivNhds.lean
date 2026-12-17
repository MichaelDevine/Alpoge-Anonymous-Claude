import Proofs.Measure.MeasurableMeasureIntegrable23

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff
namespace aux_sym_7646.aux_sym_8701.AuxNs249
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : AuxNs3443 n V)
theorem aux_lem_20936 : ContDiff ℝ ∞ (aux_sym_19 : (E n →L[ℝ] E n) → _) :=
  (contDiff_id.add (contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const))).const_smul (1 / 2 : ℝ)
theorem term (ζ : E n →L[ℝ] ℂ) (a : V →L[ℂ] V) : ContDiff ℝ ∞ fun X : E n →L[ℝ] E n => G.e (ζ ∘L aux_sym_19 X) * a :=
  ((G.e.contDiff.mul (contDiff_const (c := a))).restrict_scalars ℝ).comp (contDiff_const.clm_comp aux_lem_20936)
theorem aux_lem_4575 : ContDiff ℝ ∞ G.aux_sym_1211 := ContDiff.sum fun _ _ => term G _ _
theorem aux_lem_33251 : ContDiff ℝ ∞ G.complexDef_100 := (ContDiff.sum fun _ _ => term G _ _).neg
theorem aux_lem_894 : ContDiff ℝ ∞ G.aux_sym_1850 :=
  (G.i.contDiff.sub ((G.i.contDiff.comp (contDiff_id.const_smul Complex.I)).const_smul Complex.I)).const_smul (1 / 2 : ℂ)
theorem aux_decl_204 {W : E n → E n} {y : E n} (h : ContDiffAt ℝ ∞ W y) : ContDiffAt ℝ ∞ (fderiv ℝ W) y := h.fderiv_right (by simp)
theorem aux_eq_lem_5923 {X Y : E n →L[ℝ] E n} (h : aux_sym_19 X = aux_sym_19 Y) : G.aux_sym_1211 X = G.aux_sym_1211 Y ∧ G.complexDef_100 X = G.complexDef_100 Y := by
  unfold AuxNs3443.aux_sym_1211 AuxNs3443.complexDef_100
  rw [h]
  exact ⟨rfl, rfl⟩
theorem aux_eq_lem_10742 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.auxDef_4781 f y = G.auxDef_4781 f' y := by
  unfold AuxNs3443.auxDef_4781 aux_decl_11
  rw [h.fderiv_eq]
end aux_sym_7646.aux_sym_8701.AuxNs249

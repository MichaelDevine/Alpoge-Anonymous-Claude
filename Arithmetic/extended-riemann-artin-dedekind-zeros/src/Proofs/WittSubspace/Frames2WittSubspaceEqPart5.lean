module

public import Proofs.WittSubspace.Frames2WittSubspaceEqPart4
public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
open PlacedTensorLiouville ArtinDedekindLSeries.WittSubspaceNs408

namespace WittSubspaceNs530

variable {p : ℕ} [Fact p.Prime]

theorem witt_subspace_eq_zero_of_coeff_lem_4 {x : WittSubspaceNs46 p} (hx : x.coeff 0 = 0) : (p : WittSubspaceNs46 p) ∣ x := by
  have det_exists_lem_30 : x ∈ RingHom.ker (WittVector.constantCoeff : WittSubspaceNs46 p →+* MatrixLinearNs370.AlgClosureLoc6 p) := by
    rw [RingHom.mem_ker, WittVector.constantCoeff_apply, hx]
  rwa [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at det_exists_lem_30

def wittCoeffDef_18 {u : WittSubspaceNs46 p} (hu : IsUnit u) : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ :=
  (hu.map (WittVector.constantCoeff : WittSubspaceNs46 p →+* MatrixLinearNs370.AlgClosureLoc6 p)).unit

theorem witt_coeff_eq_lem_108 {u : WittSubspaceNs46 p} (hu : IsUnit u) : (wittCoeffDef_18 hu : MatrixLinearNs370.AlgClosureLoc6 p) = u.coeff 0 := by
  simp [wittCoeffDef_18, WittVector.constantCoeff_apply]

def wittTeichmullerDef_4 {u : WittSubspaceNs46 p} (hu : IsUnit u) : WittSubspaceNs46 p :=
  WittVector.teichmuller p (((wittCoeffDef_18 hu)⁻¹ : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) : MatrixLinearNs370.AlgClosureLoc6 p) * u

theorem witt_teichmuller_eq_lem_36 {u : WittSubspaceNs46 p} (hu : IsUnit u) :
    WittVector.teichmuller p (wittCoeffDef_18 hu : MatrixLinearNs370.AlgClosureLoc6 p) * wittTeichmullerDef_4 hu = u := by
  rw [wittTeichmullerDef_4, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem witt_teichmuller_coeff_dvd_lem {u : WittSubspaceNs46 p} (hu : IsUnit u) : (wittTeichmullerDef_4 hu).coeff 0 = 1 := by
  rw [← WittVector.constantCoeff_apply, wittTeichmullerDef_4, map_mul, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, WittVector.constantCoeff_apply, ← witt_coeff_eq_lem_108 hu, Units.inv_mul]

theorem witt_dvd_lem {u : WittSubspaceNs46 p} (hu : IsUnit u) : (p : WittSubspaceNs46 p) ∣ wittTeichmullerDef_4 hu - 1 := by
  apply witt_subspace_eq_zero_of_coeff_lem_4
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply, witt_teichmuller_coeff_dvd_lem, sub_self]

theorem witt_teichmuller_matrix_eq_lem_4 {u : WittSubspaceNs46 p} (hu : IsUnit u) : IsUnit (wittTeichmullerDef_4 hu) :=
  ((wittCoeffDef_18 hu)⁻¹.isUnit.map (WittVector.teichmuller p)).mul hu

theorem matrix_prop_of_coeff_lem {A σ : Type} [DecidableEq σ] [Fintype σ] {v : σ → WittSubspaceNs46 p}
    (core_arithmetic_eq_lem_15176 : ∀ α, (v α).coeff 0 = 1) {w : Matrix σ A (WittSubspaceNs46 p)} (hw : IsFrame w) : IsFrame (Matrix.diagonal v * w) := by
  have hrows : (fun α l => ((Matrix.diagonal v * w) α l).coeff 0) = fun α l => (w α l).coeff 0 := by
    funext α l
    rw [Matrix.diagonal_mul, ← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply, core_arithmetic_eq_lem_15176, one_mul,
      WittVector.constantCoeff_apply]
  unfold IsFrame
  rw [hrows]
  exact hw

end WittSubspaceNs530

open WittSubspaceNs530 in
theorem witt_subspace_eq_lem_1808 : WittSubspaceNs530 := by
  intro h_ne_zero_hyp_354 h_step_hyp_24002 h_step_hyp_13604 h_step_hyp_19804 p _ _ W n ζ ξ κ hn hp2 hex h_step_hyp_50694 hT A σ _ _ _ Z w a u IsConvexMeasureExistsPred82 hw hu
  classical
  set t : σ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ := fun α => wittCoeffDef_18 (hu α)
  set v : σ → WittSubspaceNs46 p := fun α => wittTeichmullerDef_4 (hu α)
  have h_eq_hyp_8270 : (Matrix.of fun α l => u α * w α l) =
      Matrix.diagonal (fun α => WittVector.teichmuller p (t α : MatrixLinearNs370.AlgClosureLoc6 p)) * (Matrix.diagonal v * w) := by
    ext α l
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, ← mul_assoc, witt_teichmuller_eq_lem_36]
  have h_step_hyp_57910 : IsUnit (Matrix.diagonal fun α => WittVector.teichmuller p (t α : MatrixLinearNs370.AlgClosureLoc6 p)).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => (t α).isUnit.map (WittVector.teichmuller p)
  have h_step_hyp_44282 : IsUnit (Matrix.diagonal v).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => witt_teichmuller_matrix_eq_lem_4 (hu α)
  rw [h_eq_hyp_8270, h_step_hyp_24002 h_ne_zero_hyp_354 p W n ζ ξ κ hn hp2 hex h_step_hyp_50694 hT _ a h_step_hyp_57910
      (fun E hE => h_step_hyp_13604 h_ne_zero_hyp_354 p W n ζ ξ κ hn hp2 hex h_step_hyp_50694 hT E a t hE) Z _ IsConvexMeasureExistsPred82
      (matrix_prop_of_coeff_lem (fun α => witt_teichmuller_coeff_dvd_lem (hu α)) hw),
    h_step_hyp_24002 h_ne_zero_hyp_354 p W n ζ ξ κ hn hp2 hex h_step_hyp_50694 hT _ a h_step_hyp_44282
      (fun E hE => h_step_hyp_19804 h_ne_zero_hyp_354 p W n ζ ξ κ hn hp2 hex h_step_hyp_50694 hT E a v hE fun α => witt_dvd_lem (hu α)) Z w IsConvexMeasureExistsPred82 hw]

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2

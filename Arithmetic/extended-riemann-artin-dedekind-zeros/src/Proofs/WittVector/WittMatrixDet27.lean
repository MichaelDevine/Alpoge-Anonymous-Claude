module

public import Proofs.WittVector.WittMatrixDet22
public import Proofs.Measure.MeasurableMeasureIntegral75

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_10207.AuxNs2450

namespace AuxNs3209

variable {p : ℕ} [Fact p.Prime]

theorem of_coeff_lem_17 {x : AuxNs265 p} (hx : x.coeff 0 = 0) : (p : AuxNs265 p) ∣ x := by
  have aux_sym_5181 : x ∈ RingHom.ker (WittVector.constantCoeff : AuxNs265 p →+* aux_sym_1256.aux_sym_7932 p) := by
    rw [RingHom.mem_ker, WittVector.constantCoeff_apply, hx]
  rwa [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at aux_sym_5181

def wittRingHomDef_11 {u : AuxNs265 p} (hu : IsUnit u) : (aux_sym_1256.aux_sym_7932 p)ˣ :=
  (hu.map (WittVector.constantCoeff : AuxNs265 p →+* aux_sym_1256.aux_sym_7932 p)).unit

theorem coeff_lem_69 {u : AuxNs265 p} (hu : IsUnit u) : (wittRingHomDef_11 hu : aux_sym_1256.aux_sym_7932 p) = u.coeff 0 := by
  simp [wittRingHomDef_11, WittVector.constantCoeff_apply]

def wittDef_34 {u : AuxNs265 p} (hu : IsUnit u) : AuxNs265 p :=
  WittVector.teichmuller p (((wittRingHomDef_11 hu)⁻¹ : (aux_sym_1256.aux_sym_7932 p)ˣ) : aux_sym_1256.aux_sym_7932 p) * u

theorem witt_eq_lem_28 {u : AuxNs265 p} (hu : IsUnit u) :
    WittVector.teichmuller p (wittRingHomDef_11 hu : aux_sym_1256.aux_sym_7932 p) * wittDef_34 hu = u := by
  rw [wittDef_34, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem coeff_eq_lem_95 {u : AuxNs265 p} (hu : IsUnit u) : (wittDef_34 hu).coeff 0 = 1 := by
  rw [← WittVector.constantCoeff_apply, wittDef_34, map_mul, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, WittVector.constantCoeff_apply, ← coeff_lem_69 hu, Units.inv_mul]

theorem aux_lem_2360 {u : AuxNs265 p} (hu : IsUnit u) : (p : AuxNs265 p) ∣ wittDef_34 hu - 1 := by
  apply of_coeff_lem_17
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply, coeff_eq_lem_95, sub_self]

theorem aux_lem_20072 {u : AuxNs265 p} (hu : IsUnit u) : IsUnit (wittDef_34 hu) :=
  ((wittRingHomDef_11 hu)⁻¹.isUnit.map (WittVector.teichmuller p)).mul hu

theorem matrix_of_coeff_lem {A σ : Type} [DecidableEq σ] [Fintype σ] {v : σ → AuxNs265 p}
    (aux_sym_6589 : ∀ α, (v α).coeff 0 = 1) {w : Matrix σ A (AuxNs265 p)} (hw : AuxNs564 w) : AuxNs564 (Matrix.diagonal v * w) := by
  have hrows : (fun α l => ((Matrix.diagonal v * w) α l).coeff 0) = fun α l => (w α l).coeff 0 := by
    funext α l
    rw [Matrix.diagonal_mul, ← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply, aux_sym_6589, one_mul,
      WittVector.constantCoeff_apply]
  unfold AuxNs564
  rw [hrows]
  exact hw

end AuxNs3209

open AuxNs3209 in
theorem aux_sym_5723 : AuxNs3209 := by
  intro h_step_10567 h_step_21275 h_step_12002 h_step_17529 p _ _ W n ζ ξ κ hn hp2 hex h_step_44887 hT A σ _ _ _ Z w a u aux_sym_5944 hw hu
  classical
  set t : σ → (aux_sym_1256.aux_sym_7932 p)ˣ := fun α => wittRingHomDef_11 (hu α)
  set v : σ → AuxNs265 p := fun α => wittDef_34 (hu α)
  have h_step_47478 : (Matrix.of fun α l => u α * w α l) =
      Matrix.diagonal (fun α => WittVector.teichmuller p (t α : aux_sym_1256.aux_sym_7932 p)) * (Matrix.diagonal v * w) := by
    ext α l
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, ← mul_assoc, witt_eq_lem_28]
  have h_step_51243 : IsUnit (Matrix.diagonal fun α => WittVector.teichmuller p (t α : aux_sym_1256.aux_sym_7932 p)).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => (t α).isUnit.map (WittVector.teichmuller p)
  have h_step_39123 : IsUnit (Matrix.diagonal v).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => aux_lem_20072 (hu α)
  rw [h_step_47478, h_step_21275 h_step_10567 p W n ζ ξ κ hn hp2 hex h_step_44887 hT _ a h_step_51243
      (fun E hE => h_step_12002 h_step_10567 p W n ζ ξ κ hn hp2 hex h_step_44887 hT E a t hE) Z _ aux_sym_5944
      (matrix_of_coeff_lem (fun α => coeff_eq_lem_95 (hu α)) hw),
    h_step_21275 h_step_10567 p W n ζ ξ κ hn hp2 hex h_step_44887 hT _ a h_step_39123
      (fun E hE => h_step_17529 h_step_10567 p W n ζ ξ κ hn hp2 hex h_step_44887 hT E a v hE fun α => aux_lem_2360 (hu α)) Z w aux_sym_5944 hw]

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100

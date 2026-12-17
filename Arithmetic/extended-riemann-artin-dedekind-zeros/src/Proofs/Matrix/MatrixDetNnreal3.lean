module

public import Proofs.WittVector.WittMatrixDet22
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_10207.AuxNs2450

namespace AuxNs3212

def matrixDef_228 {R σ : Type} [CommRing R] [DecidableEq σ] (α γ : σ) (c : R) : Matrix σ σ R :=
  (1 : Matrix σ σ R).updateRow α (Pi.single α (1 : R) + c • (Pi.single γ (1 : R) : σ → R))

theorem det_eq_lem_25 {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (c : R) :
    (matrixDef_228 α γ c).det = 1 := by
  have aux_sym_10077 : ∀ k : σ, (Pi.single k (1 : R) : σ → R) = (1 : Matrix σ σ R) k := by
    intro k
    ext l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  unfold matrixDef_228
  rw [aux_sym_10077 α, aux_sym_10077 γ, Matrix.det_updateRow_add_smul_self _ h, Matrix.det_one]

theorem eq_of_matrix_lem_199 {R σ A : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (w : Matrix σ A R)
    (α γ : σ) (c : R) : w.updateRow α (w α + c • w γ) = matrixDef_228 α γ c * w := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixDef_228, Matrix.mul_apply, Matrix.updateRow_self, Pi.single_apply, Finset.sum_add_distrib,
      add_mul]
  · simp [matrixDef_228, Matrix.mul_apply, Matrix.updateRow_ne hk, Matrix.one_apply]

end AuxNs3212

theorem aux_lem_21084 : AuxNs3212 := by
  intro hN h_step_14193 hSB p _ _ W n ζ ξ κ hn hp hex h_step_39066 hT hU A σ _ _ _ _ Z w a α γ i χ aux_sym_8036 aux_sym_5944 hw h_step_21305
  rw [AuxNs3212.eq_of_matrix_lem_199]
  refine h_step_14193 hN p W n ζ ξ κ hn hp hex h_step_39066 hT (AuxNs3212.matrixDef_228 α γ ((p : AuxNs265 p) ^ i * χ)) a ?_ ?_ Z w aux_sym_5944 hw
  · rw [AuxNs3212.det_eq_lem_25 aux_sym_8036]
    exact isUnit_one
  · intro E hE
    exact hSB hN p W n ζ ξ κ hn hp hex h_step_39066 hT hU E a α γ i χ aux_sym_8036 hE h_step_21305

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100

module

public import Proofs.WittSubspace.Frames2WittSubspaceEqPart4
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ArtinDedekindLSeries.WittSubspaceNs408

namespace MatrixLinearNs1256

def matrixDetDef_52 {R σ : Type} [CommRing R] [DecidableEq σ] (α γ : σ) (c : R) : Matrix σ σ R :=
  (1 : Matrix σ σ R).updateRow α (Pi.single α (1 : R) + c • (Pi.single γ (1 : R) : σ → R))

theorem det_eq_lem_156 {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (c : R) :
    (matrixDetDef_52 α γ c).det = 1 := by
  have artin_galois_le_lem_3434 : ∀ k : σ, (Pi.single k (1 : R) : σ → R) = (1 : Matrix σ σ R) k := by
    intro k
    ext l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  unfold matrixDetDef_52
  rw [artin_galois_le_lem_3434 α, artin_galois_le_lem_3434 γ, Matrix.det_updateRow_add_smul_self _ h, Matrix.det_one]

theorem matrix_linear_eq_of_matrix_lem_330 {R σ A : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (w : Matrix σ A R)
    (α γ : σ) (c : R) : w.updateRow α (w α + c • w γ) = matrixDetDef_52 α γ c * w := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixDetDef_52, Matrix.mul_apply, Matrix.updateRow_self, Pi.single_apply, Finset.sum_add_distrib,
      add_mul]
  · simp [matrixDetDef_52, Matrix.mul_apply, Matrix.updateRow_ne hk, Matrix.one_apply]

end MatrixLinearNs1256

theorem matrix_linear_eq_lem_8950 : MatrixLinearNs1256 := by
  intro hN h_step_hyp_16080 hSB p _ _ W n ζ ξ κ hn hp hex h_eq_hyp_6812 hT hU A σ _ _ _ _ Z w a α γ i χ coeff_ne_zero_of_val_lem IsConvexMeasureExistsPred82 hw h_step_hyp_24042
  rw [MatrixLinearNs1256.matrix_linear_eq_of_matrix_lem_330]
  refine h_step_hyp_16080 hN p W n ζ ξ κ hn hp hex h_eq_hyp_6812 hT (MatrixLinearNs1256.matrixDetDef_52 α γ ((p : WittSubspaceNs46 p) ^ i * χ)) a ?_ ?_ Z w IsConvexMeasureExistsPred82 hw
  · rw [MatrixLinearNs1256.det_eq_lem_156 coeff_ne_zero_of_val_lem]
    exact isUnit_one
  · intro E hE
    exact hSB hN p W n ζ ξ κ hn hp hex h_eq_hyp_6812 hT hU E a α γ i χ coeff_ne_zero_of_val_lem hE h_step_hyp_24042

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2

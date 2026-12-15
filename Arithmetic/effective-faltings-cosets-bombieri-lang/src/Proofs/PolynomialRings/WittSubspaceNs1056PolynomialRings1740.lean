import Proofs.PolynomialRings.WittSubspaceNs1056WittSubspaceRelations
import Proofs.MatrixLinear.WittSubspaceNs1056MatrixLinearNs2316
import Proofs.MatrixLinear.AMatrixLinearLe

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

theorem polynomial_rings_prop_lem_1740 (h_step_hyp_25156 : ArtinGaloisNs2116) (h_step_hyp_41018 : WittSubspaceNs1074) (h_eq_hyp_8428 : PolynomialRingsNs166) (h_step_hyp_55878 : MatrixLinearNs2316)
    (h_step_hyp_31798 : MatrixLinearNs284) (h_step_hyp_21620 : PolynomialRingsNs1636) (h_step_hyp_42678 : WittSubspaceNs294) (h_step_hyp_45034 : WittSubspaceMiscNs) (h_eq_hyp_5814 : WittSubspaceFreeNs)
    (hInv : PolynomialRingsNs1116) (h_step_hyp_41170 : WittSubspaceNs864) (hRoot : WittSubspaceNs154) (h_le_hyp_4390 : WittSubspaceNs164) (h_step_hyp_29026 : MatrixLinearNs1148)
    (h_step_hyp_61290 : PolynomialRingsNs1606) (h_step_hyp_38192 : WittSubspaceNs798) (h_step_hyp_56518 : MvpolyPolyInjStruct) (h_step_hyp_19804 : WittSubspaceRelationsNs4)
    (h_step_hyp_47012 : WittSubspaceNs244) : MvpolyPolyPrimeStruct16 := by
  intro q s l m κ d r k hC hd hq hr hl hk p _ hp L τ hτ
  have hE : 1 ≤ absDef_218 d q s l m κ (d + 1) := by
    unfold absDef_218 absDef_384
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hX : 0 < 100 * d * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) (by positivity)
  have hY : 0 < wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 d q s l m κ (d + 1) := by omega
  have hSB : IsCardLePred44 d q r s l m κ =
      100 * d * q * r ^ 4 * (wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 d q s l m κ (d + 1)) := rfl
  have norm_le_lem_480 : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * d * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * d * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ absDef_218 d q s l m κ (d + 1) := by
      unfold absDef_218 absDef_384
      have : 1 ≤ (8 * d) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 d q s l m κ (d + 1)) hX
    omega
  have cert : ∀ i, ∃ (h : MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) h ∈
        IsSubmoduleAbsWittExistsPred p (MatrixLinearNs370.AlgClosureLoc6 p) m (L.root i) (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ :=
    fun i => hC p (MatrixLinearNs370.AlgClosureLoc6 p) (L.root i) (r ^ 2) (L.inj_coeff_eq_fld i) norm_le_lem_480 hκ
  choose h δ hh using cert
  refine ⟨mvpolyPolySumDef_84 d (wittSubspaceDef_772 q s l m) (absDef_218 d q s l m κ) δ, ?_⟩
  rw [← h_step_hyp_21620 (MatrixLinearNs370.AlgClosureLoc6 p) d r (wittSubspaceDef_772 q s l m) (absDef_218 d q s l m κ) h δ]
  have h_le_hyp_916 : 2 * (IsCardLePred44 d q r s l m κ / 2) ≤ k := by omega
  refine Arithmetic2.A.matrix_linear_prop_of_submodule_lem_28 (F := fun j => IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) (MatrixLinearNs370.AlgClosureLoc6 p)
    (IsMvpolyPolyProdLePred (MatrixLinearNs370.AlgClosureLoc6 p) d r (wittSubspaceDef_772 q s l m) (absDef_218 d q s l m κ) h δ j)) hd h_le_hyp_916 ?_ ?_ ?_
  · exact h_step_hyp_47012 hInv h_step_hyp_41170 hRoot h_le_hyp_4390 h_step_hyp_29026 h_step_hyp_61290 h_step_hyp_38192 h_step_hyp_56518
      (h_step_hyp_19804 hInv h_step_hyp_41170 hRoot h_le_hyp_4390 h_step_hyp_29026 h_step_hyp_61290 h_step_hyp_38192 h_step_hyp_56518) h_step_hyp_42678 h_step_hyp_45034 h_eq_hyp_5814 h_step_hyp_25156 h_step_hyp_41018 q s l m κ d r k hd (by omega) hr hl hk p hp L h δ
      (fun i => ⟨(hh i).2.1, (hh i).2.2.1, (hh i).2.2.2⟩) τ hτ
  · intro j hj _
    exact h_step_hyp_55878 h_step_hyp_25156 h_step_hyp_41018 h_eq_hyp_8428 q s l m κ d r k hd (by omega) hr hk p hp L h δ
      (fun i => ⟨(hh i).1, (hh i).2.1, (hh i).2.2.1⟩) j hj
  · intro j hj1 hj2
    obtain ⟨h1, h2⟩ := h_step_hyp_31798 q s l m κ d r hd (by omega) hr p (MatrixLinearNs370.AlgClosureLoc6 p) h δ
      (fun i => ⟨(hh i).2.1, (hh i).2.2.1⟩) τ hτ j hj1 hj2
    exact ⟨supp_iff_lem_50.2 fun a ha => le_trans (supp_iff_lem_50.1 h1 a ha) (by exact_mod_cast hk), h2⟩

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056

import Proofs.WittSubspace.WittSubspaceNs702WittSubspaceRule
import Proofs.WittSubspace.AllDegreesFormRuleSumZmodEq

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace WittSubspaceNs650
variable {p : ℕ} [Fact p.Prime]

theorem witt_subspace_eq_lem_660 [NeZero p] (y : WittSubspaceNs46 p) : IsFrame (matrixZmodDef_6 y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [matrixZmodDef_6] at this

end WittSubspaceNs650

open WittSubspaceNs650 in
theorem matrix_eq_zero_lem_86 : WittSubspaceNs650 := by
  intro lim polynomial_rings_eq_lem_4394 levels val_fld_2784 p _ _ W _ D S U lam m hU hI ok o ho ξ val_fld_48 ι IsArtinGaloisEqPred2082 c t hξ h_step_hyp_30254 h_step_hyp_26672 hunif
  by_cases hc : o + 1 ≤ c ∨ t = 0
  · refine polynomial_rings_eq_lem_4394 p W D S U lam m hU hI ok o ho ξ val_fld_48 hξ h_step_hyp_30254 _ _ hunif (witt_subspace_eq_lem_660 _) fun k => ?_
    cases k
    · exact ⟨1, by simp [matrixZmodDef_6]⟩
    · refine ⟨0, ?_⟩
      simp only [matrixZmodDef_6, Matrix.of_apply, ite_true, Int.cast_zero, sub_zero]
      rcases hc with hc | hc
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hc) _
      · simp [hc]
  push Not at hc
  obtain ⟨hc, ht⟩ := hc
  have matrix_linear_eq_lem_10524 : c ≤ o := Nat.lt_succ_iff.1 hc
  set u : (AlgClosureLoc6 p)ˣ := Units.mk0 t ht
  set X := polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)
  set V := zmodZmodDef_158 IsArtinGaloisEqPred2082 X 0 with hV
  set V' : Bool → towerBound → ZMod (p ^ (o + 1)) := fun b ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (V b ω) with hV'
  set e : Unit × Fin (m + 1) → ℝ≥0 := Pi.single ((), ⟨o, ho⟩) 1
  set e' : Unit × Fin (o + 1) → ℝ≥0 := Pi.single ((), Fin.last o) 1 with matrix_linear_eq_zero_lem_1192
  set polynomial_rings_lt_lem_158 : Matrix Unit Bool (WittSubspaceNs46 p) := matrixZmodDef_6 ((p : WittSubspaceNs46 p) ^ c) with hw0
  have h_step_hyp_59378 : MatrixLinearNs1134 fun ω b => V' b ω := core_arithmetic_eq_of_zmod_lem_28 hunif (k := fun _ => o + 1) fun _ => by omega
  obtain ⟨⟨N, hN, h_le_hyp_1094, h_tot_deg_le_hyp_6⟩, N', hN', h_le_hyp_6818, h_step_hyp_33090⟩ :=
    levels p W D S U lam m hU hI ok o ho ξ val_fld_48 ι IsArtinGaloisEqPred2082 hξ h_step_hyp_30254 h_step_hyp_26672 hunif
  obtain ⟨C, hC⟩ := val_fld_2784 p W D S U lam m hU hI ok o ho ι c u IsArtinGaloisEqPred2082 N N' matrix_linear_eq_lem_10524 h_step_hyp_26672 hunif h_le_hyp_1094 h_tot_deg_le_hyp_6 h_le_hyp_6818 h_step_hyp_33090
  have hint : val_fld_48 V' polynomial_rings_lt_lem_158 e' = ξ V polynomial_rings_lt_lem_158 e :=
    polynomial_rings_eq_lem_4394 p W D S U lam m hU hI ok o ho ξ val_fld_48 hξ h_step_hyp_30254 V polynomial_rings_lt_lem_158 hunif (witt_subspace_eq_lem_660 _) fun k => by
      cases k
      · exact ⟨1, by simp [hw0, matrixZmodDef_6]⟩
      · exact ⟨(p : ℤ) ^ c, by simp [hw0, matrixZmodDef_6]⟩
  have hy : val_fld_48 V' polynomial_rings_lt_lem_158 e' = S.G (artinGaloisDef_1432 U) (o + 1) (o + 1)
      (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)) := by
    set L : Bool → ℤ := fun b => if b then (p : ℤ) ^ c else 1 with hL
    have val_fld_5668 : L false = 1 := rfl
    have artin_galois_le_lem_3434 : (Matrix.of fun (_ : Unit) β => ((L β : ℤ) : WittSubspaceNs46 p)) = polynomial_rings_lt_lem_158 := by
      ext _ b
      cases b <;> simp [hL, hw0, matrixZmodDef_6]
    have hY := WittSubspaceRuleNs.sum_zmod_eq_lem_50 h_step_hyp_59378 L val_fld_5668
    rw [← artin_galois_le_lem_3434, WittSubspaceRuleNs.matrix_sum_zmod_eq_lem_4 h_step_hyp_30254.2 h_step_hyp_59378 L val_fld_5668, matrix_linear_eq_zero_lem_1192, S.combinatorics_graph_eq_lem_618 ok.pf hY, Fin.val_last]
    congr 1
    funext ω
    have hle : o + 1 ≤ m + 1 := by omega
    simp only [Fintype.sum_bool, hL, hV', hV, zmodZmodDef_158, ite_true, Bool.false_eq_true, ite_false, zero_mul, add_zero,
      Int.cast_one, one_mul, Int.cast_pow, Int.cast_natCast]
    rw [MatrixLinearNs370.zmod_le_lem_42 hle, MatrixLinearNs370.zmod_le_lem_74 hle, MatrixLinearNs370.zmod_eq_lem_752 hle (_ ^ c), map_pow, map_natCast]
    ring
  have htu : ((u : (AlgClosureLoc6 p)ˣ) : AlgClosureLoc6 p) = t := rfl
  have hx : IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 (N.tor p D (wittSubspaceDef_788 D u)) • S.G (artinGaloisDef_1432 U) (o + 1) (o + 1)
      (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (ξ V (matrixZmodDef_6 ((p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p t)) e) := by
    have h : IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 (N.tor p D (wittSubspaceDef_788 D u)) • ξ V polynomial_rings_lt_lem_158 e) (ξ V (wittTeichmullerMatrixDef_2 true u polynomial_rings_lt_lem_158) e) :=
      hN.2 polynomial_rings_lt_lem_158 e u (witt_subspace_eq_lem_660 _)
    have mvpoly_poly_supp_mem_lem_114 : wittTeichmullerMatrixDef_2 true u polynomial_rings_lt_lem_158 = matrixZmodDef_6 ((p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b <;> simp [wittTeichmullerMatrixDef_2, hw0, matrixZmodDef_6, htu, mul_comm]
    rw [mvpoly_poly_supp_mem_lem_114, ← hint, hy] at h
    exact h
  have hx' : IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 (N'.tor p D (wittSubspaceDef_788 D u⁻¹)) • S.G (artinGaloisDef_1432 U) (o + 1) (o + 1)
      (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (val_fld_48 V' (matrixZmodDef_6 ((p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p t)) e') := by
    have h : IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 (N'.tor p D (wittSubspaceDef_788 D u⁻¹)) • val_fld_48 V' polynomial_rings_lt_lem_158 e')
        (val_fld_48 V' (wittTeichmullerMatrixDef_2 false u⁻¹ polynomial_rings_lt_lem_158) e') :=
      hN'.2 polynomial_rings_lt_lem_158 e' u⁻¹ (witt_subspace_eq_lem_660 _)
    have hfr : IsFrame (wittTeichmullerMatrixDef_2 false u⁻¹ polynomial_rings_lt_lem_158) := by
      refine linearIndependent_unique_iff.2 fun h0 => ?_
      have := congrFun h0 false
      simp [wittTeichmullerMatrixDef_2, hw0, matrixZmodDef_6, htu, ht] at this
    have hunit : val_fld_48 V' (Matrix.of fun α l => WittVector.teichmuller p t * wittTeichmullerMatrixDef_2 false u⁻¹ polynomial_rings_lt_lem_158 α l) e' =
        val_fld_48 V' (wittTeichmullerMatrixDef_2 false u⁻¹ polynomial_rings_lt_lem_158) e' := h_step_hyp_30254.2.unit V' (wittTeichmullerMatrixDef_2 false u⁻¹ polynomial_rings_lt_lem_158) e' (fun _ => WittVector.teichmuller p t) h_step_hyp_59378 hfr
      fun _ => (Ne.isUnit ht).map (WittVector.teichmuller p)
    have artin_galois_le_lem_3434 : (Matrix.of fun α l => WittVector.teichmuller p t * wittTeichmullerMatrixDef_2 false u⁻¹ polynomial_rings_lt_lem_158 α l) =
        matrixZmodDef_6 ((p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b
      · simp [wittTeichmullerMatrixDef_2, hw0, matrixZmodDef_6, htu, ← map_mul, mul_inv_cancel₀ ht]
      · simp [wittTeichmullerMatrixDef_2, hw0, matrixZmodDef_6, mul_comm]
    rw [← hunit, artin_galois_le_lem_3434, hy] at h
    exact h
  exact WittSubspaceRuleNs.witt_subspace_eq_lem_2438 lim hx' hx ⟨C, hC⟩

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

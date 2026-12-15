import Proofs.WittSubspace.WittSubspaceNs702MatrixZmod6Part2
import Proofs.CoreArithmetic.AllDegreesFormRuleCoreArithmeticEq
import Proofs.MatrixLinear.WittSubspaceNs702CoreArithmetic918

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

open WittSubspaceNs650 in
theorem matrix_eq_zero_lem_138 : IsWittSubspaceEqPred1100 := by
  intro lim polynomial_rings_eq_lem_4394 levels val_fld_2784 p _ _ W _ D S U lam m hU hI ok o ho ξ val_fld_48 ι IsArtinGaloisEqPred2082 c t hξ h_step_hyp_30254 h_step_hyp_26672
      hoff hunif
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
    levels p W D S U lam m hU hI ok o ho ξ val_fld_48 ι IsArtinGaloisEqPred2082 hξ h_step_hyp_30254 h_step_hyp_26672 hoff hunif
  obtain ⟨C, hC⟩ := val_fld_2784 p W D S U lam m hU hI ok o ho ι c u IsArtinGaloisEqPred2082 N N' matrix_linear_eq_lem_10524 h_step_hyp_26672 hunif h_le_hyp_1094 h_tot_deg_le_hyp_6
      h_le_hyp_6818 h_step_hyp_33090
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
    rw [← artin_galois_le_lem_3434, WittSubspaceRuleNs.matrix_sum_zmod_eq_lem_4 h_step_hyp_30254.2 h_step_hyp_59378 L val_fld_5668, matrix_linear_eq_zero_lem_1192, S.combinatorics_graph_eq_lem_618 ok.pf hY,
        Fin.val_last]
    congr 1
    funext ω
    have hle : o + 1 ≤ m + 1 := by omega
    simp only [Fintype.sum_bool, hL, hV', hV, zmodZmodDef_158, ite_true, Bool.false_eq_true, ite_false,
        zero_mul, add_zero,
      Int.cast_one, one_mul, Int.cast_pow, Int.cast_natCast]
    rw [MatrixLinearNs370.zmod_le_lem_42 hle, MatrixLinearNs370.zmod_le_lem_74 hle, MatrixLinearNs370.zmod_eq_lem_752 hle (_ ^ c), map_pow,
        map_natCast]
    ring
  have htu : ((u : (AlgClosureLoc6 p)ˣ) : AlgClosureLoc6 p) = t := rfl
  have hx : IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 (N.tor p D (wittSubspaceDef_788 D u)) • S.G (artinGaloisDef_1432 U) (o + 1) (o + 1)
      (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (ξ V (matrixZmodDef_6 ((p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p t)) e) := by
    have h : IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 (N.tor p D (wittSubspaceDef_788 D u)) • ξ V polynomial_rings_lt_lem_158 e)
        (ξ V (wittTeichmullerMatrixDef_2 true u polynomial_rings_lt_lem_158) e) :=
      hN.2 polynomial_rings_lt_lem_158 e u (witt_subspace_eq_lem_660 _)
    have mvpoly_poly_supp_mem_lem_114 : wittTeichmullerMatrixDef_2 true u polynomial_rings_lt_lem_158 = matrixZmodDef_6 ((p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b <;> simp [wittTeichmullerMatrixDef_2, hw0, matrixZmodDef_6, htu, mul_comm]
    rw [mvpoly_poly_supp_mem_lem_114, ← hint, hy] at h
    exact h
  have hx' : IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 (N'.tor p D (wittSubspaceDef_788 D u⁻¹)) • S.G (artinGaloisDef_1432 U)
      (o + 1) (o + 1)
      (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (val_fld_48 V' (matrixZmodDef_6 ((p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p t)) e') := by
    have h : IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 (N'.tor p D (wittSubspaceDef_788 D u⁻¹)) • val_fld_48 V' polynomial_rings_lt_lem_158 e')
        (val_fld_48 V' (wittTeichmullerMatrixDef_2 false u⁻¹ polynomial_rings_lt_lem_158) e') :=
      hN'.2 polynomial_rings_lt_lem_158 e' u⁻¹ (witt_subspace_eq_lem_660 _)
    have hfr : IsFrame (wittTeichmullerMatrixDef_2 false u⁻¹ polynomial_rings_lt_lem_158) := by
      refine linearIndependent_unique_iff.2 fun h0 => ?_
      have := congrFun h0 false
      simp [wittTeichmullerMatrixDef_2, hw0, matrixZmodDef_6, htu, ht] at this
    have hunit : val_fld_48 V' (Matrix.of fun α l =>
        WittVector.teichmuller p t * wittTeichmullerMatrixDef_2 false u⁻¹ polynomial_rings_lt_lem_158 α l) e' =
        val_fld_48 V' (wittTeichmullerMatrixDef_2 false u⁻¹ polynomial_rings_lt_lem_158) e' := h_step_hyp_30254.2.unit V' (wittTeichmullerMatrixDef_2 false u⁻¹ polynomial_rings_lt_lem_158) e'
            (fun _ => WittVector.teichmuller p t) h_step_hyp_59378 hfr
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

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

def WittSubspaceNs862 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n)
      (ξ : MatrixZmodStruct10 W n) (κ : ℝ)
    (Z X : towerBound → ZMod (p ^ n)) (L : ZMod (p ^ n) → ConvexMeasureCellNs8 W.M), MatrixSumZmodStruct8 ζ ξ κ → MatrixSumZmodStruct4 ζ ξ →
    MatrixLinearNs1134 (fun ω b => zmodZmodDef_158 Z X 0 b ω) → (∀ z, IsZmodPropPred24 ζ ξ (zmodZmodDef_158 Z X z) false (L z)) →
    IsWittTeichmullerZmodEqPred2 ξ (zmodZmodDef_158 Z X 0) L

def WittSubspaceNs406 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n)
    (V : Bool → towerBound → ZMod (p ^ n)) (L : ZMod (p ^ n) → ConvexMeasureCellNs8 W.M), p ≠ 2 → MatrixSumZmodStruct4 ζ ξ →
    MatrixLinearNs1134 (fun ω b => V b ω) → IsWittTeichmullerZmodEqPred2 ξ V L → IsWittTeichmullerZmodEqPred ξ V L

def WittSubspaceNs996 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) (m : ℕ) (ζ : SchemesCurvesNs758 W (m + 1))
      (ξ : MatrixZmodStruct10 W (m + 1))
    (V : Bool → towerBound → ZMod (p ^ (m + 1))) (L : ZMod (p ^ (m + 1)) → ConvexMeasureCellNs8 W.M), MatrixSumZmodStruct4 ζ ξ →
    MatrixLinearNs1134 (fun ω b => V b ω) → IsWittTeichmullerZmodEqPred ξ V L → ∀ (z y : WittSubspaceNs46 p) (a : Unit × Fin (m + 1) → ℝ≥0),
      ∃ c : ℝ, ∀ᶠ D in atTop, ∀ x : WittSubspaceNs46 p, (WittVector.frobenius)^[D + m] x = z →
        MatrixLinearExpansionNs (convexMeasureDef_274 (coeffZmodWittDef L D x) • ξ V (matrixZmodDef_6 y) a) (ξ V (matrixZmodDef_6 (y + z)) a) (c / (p : ℝ) ^ D)

def IsWittSubspaceEqPred78 : Prop := IsPrimePropPred6 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : MatrixZmodStruct10 W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p))
      (X : MatrixLinearNs850 o Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)))
    (φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170) (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ), IsWittSubspaceEqPred172 S U lam o ξ →
    (∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) →
    MatrixLinearNs1134 (fun ω b => zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) 0 b ω) ∧
    ∀ z, IsZmodPropPred24 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (o + 1)) ξ
        (zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) z) false
      ((X.CombinatoricsGraphNs350 z).map hφ)

def IsWittSubspaceEqPred106 : Prop := IsPrimePropPred6 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : MatrixZmodStruct10 W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p))
      (X : MatrixLinearNs850 o Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)))
    (φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170) (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ), IsWittSubspaceEqPred172 S U lam o ξ →
    (∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) →
    ((X.CombinatoricsGraphNs350 0).map hφ).up =
      ξ (zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) 0) (matrixZmodDef_6 0)
          (Pi.single ((), Fin.last o) 1)

def IsWittSubspaceExistsPred254 : Prop := IsPrimePropPred6 fun {p} _ _ _ _ S U lam m =>
  (∀ o, ∃ val_fld_48, IsWittSubspaceEqPred172 S U lam o val_fld_48) → (IsMatrixZmodLtPred S U lam m fun _ => True) →
      IsWittEventuallyPred S U lam →
    ∀ ξ, IsWittSubspaceEqPred172 S U lam m ξ → WittZmodStruct (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1)) ξ (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

theorem core_arithmetic_eq_lem_7002 (val_fld_2784 : WittSubspaceNs862) (matrixDetZmodDef_4 : WittSubspaceNs406)
    (product : WittSubspaceNs996) (levels : IsWittSubspaceEqPred78) (base : IsWittSubspaceEqPred106) :
    IsPrimePropPred6 fun S U lam _ => IsWittEventuallyPred S U lam := by
  intro p _ _ W _ Dg S U lam _ hU hI ok o ξ ι Ω X φ hφ hξ e z
  have odd : p ≠ 2 := by have := S.val_fld_5902; omega
  obtain ⟨deriv_norm_eventually_lem, core_arithmetic_eq_of_matrix_lem_476⟩ := levels p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e
  have T := val_fld_2784 p W (o + 1) _ ξ _ (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o))
      (fun y => (X.CombinatoricsGraphNs350 y).map hφ)
    hξ.2 hξ.1.1 deriv_norm_eventually_lem core_arithmetic_eq_of_matrix_lem_476
  have CoreArithmeticNs1252 := matrixDetZmodDef_4 p W (o + 1) _ ξ _ _ odd hξ.1.1 deriv_norm_eventually_lem T
  obtain ⟨c, hc⟩ := product p W o _ ξ _ _ hξ.1.1 deriv_norm_eventually_lem CoreArithmeticNs1252 z 0 (Pi.single ((), Fin.last o) 1)
  refine ⟨c, hc.mono fun M hM x hx => ?_⟩
  rw [base p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e]
  simpa using hM x hx

theorem core_arithmetic_prop_lem_3020 (val_fld_2784 : WittSubspaceNs862) (matrixDetZmodDef_4 : WittSubspaceNs406)
    (product : WittSubspaceNs996) (levels : IsWittSubspaceEqPred78) (base : IsWittSubspaceEqPred106)
    (scheme_eq_lem_200 : IsWittSubspaceExistsPred254) :
    IsWittSubspaceExistsPred42 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ξ hξ
  exact scheme_eq_lem_200 p W Dg S U lam m hU hI ok full agree
    (core_arithmetic_eq_lem_7002 val_fld_2784 matrixDetZmodDef_4 product levels base p W Dg S U lam m hU hI ok) ξ hξ

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace WittSubspaceNs862

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def matrixPrimeSumDef_2 (r : ℤ) : Matrix Bool Bool ℤ :=
  Matrix.of fun α β => if α then (if β then 1 else 0) else (if β then r else 1)

omit [Fact p.Prime] in
theorem sum_zmod_eq_lem_2 (Z X : towerBound → ZMod (p ^ n)) (z : ZMod (p ^ n)) :
    zmodZmodDef_158 Z X z = fun α ω => ∑ β, ((matrixPrimeSumDef_2 (z.val : ℤ) α β : ℤ) : ZMod (p ^ n)) * zmodZmodDef_158 Z
        X 0 β ω := by
  funext α ω
  cases α <;> simp [zmodZmodDef_158, matrixPrimeSumDef_2]
  ring

omit [Fact p.Prime] in
theorem witt_subspace_eq_of_zmod_lem_22 {Z X : towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 fun ω b => zmodZmodDef_158 Z X 0 b ω)
    (z : ZMod (p ^ n)) :
    MatrixLinearNs1134 fun ω b => zmodZmodDef_158 Z X z b ω :=
  h.convex_measure_eq_lem_3554 fun ω ω' => by
    simp only [funext_iff, Bool.forall_bool, zmodZmodDef_158, zero_mul, add_zero, Bool.false_eq_true,
        ite_false, ite_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2], h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h2] at h1; exact add_right_cancel h1, h2⟩

omit [NeZero p] in
theorem core_arithmetic_prop_of_matrix_coeff_lem {w : Matrix Unit Bool (WittSubspaceNs46 p)} (h : (w () false).coeff 0 ≠ 0) :
    IsFrame w := by
  refine linearIndependent_unique_iff.2 fun h0 => h ?_
  simpa using congrFun h0 false

omit [NeZero p] in
theorem witt_subspace_eq_lem_660 (y : WittSubspaceNs46 p) : IsFrame (matrixZmodDef_6 y) :=
  core_arithmetic_prop_of_matrix_coeff_lem (by simp [matrixZmodDef_6])

omit [NeZero p] in
theorem witt_subspace_eq_lem_454 (r : ℤ) (s : WittSubspaceNs46 p) :
    matrixZmodDef_6 s * (matrixPrimeSumDef_2 r).map (Int.cast : ℤ → WittSubspaceNs46 p) = matrixZmodDef_6 ((r : WittSubspaceNs46 p) + s) := by
  refine Matrix.ext fun α β => ?_
  cases β <;> simp [Matrix.mul_apply, matrixZmodDef_6, matrixPrimeSumDef_2]
  ring

end WittSubspaceNs862

open WittSubspaceNs862 in
theorem witt_subspace_eq_lem_2060 : WittSubspaceNs862 := by
  intro p _ _ W n ζ ξ κ Z X L hF _ hU hL z t y a
  have h_eq_hyp_4974 := witt_subspace_eq_of_zmod_lem_22 hU z
  have pull : ∀ s, ξ (zmodZmodDef_158 Z X z) (matrixZmodDef_6 s) a =
      ξ (zmodZmodDef_158 Z X 0) (matrixZmodDef_6 ((z.val : WittSubspaceNs46 p) + s)) a := by
    intro s
    have e := hF.pull (zmodZmodDef_158 Z X 0) (matrixPrimeSumDef_2 (z.val : ℤ)) (matrixZmodDef_6 s) a hU
      (by rw [sum_zmod_eq_lem_2 Z X z] at h_eq_hyp_4974; exact h_eq_hyp_4974) (witt_subspace_eq_lem_660 s)
    rw [← sum_zmod_eq_lem_2, witt_subspace_eq_lem_454] at e
    simpa using e
  have hframe : IsFrame (wittTeichmullerMatrixDef_2 false t (matrixZmodDef_6 (y - (z.val : WittSubspaceNs46 p)))) :=
    core_arithmetic_prop_of_matrix_coeff_lem (by simp [wittTeichmullerMatrixDef_2, matrixZmodDef_6])
  have e1 : ξ (zmodZmodDef_158 Z X 0) (matrixZmodDef_6 y) a =
      ξ (zmodZmodDef_158 Z X z) (matrixZmodDef_6 (y - (z.val : WittSubspaceNs46 p))) a := by
    rw [pull, add_sub_cancel]
  have e2 : ξ (zmodZmodDef_158 Z X 0) (matrixZmodDef_6 ((z.val : WittSubspaceNs46 p) + WittVector.teichmuller p
      ((t⁻¹ : (AlgClosureLoc6 p)ˣ) : AlgClosureLoc6 p) *
      (y - (z.val : WittSubspaceNs46 p)))) a = ξ (zmodZmodDef_158 Z X z)
          (wittTeichmullerMatrixDef_2 false t (matrixZmodDef_6 (y - (z.val : WittSubspaceNs46 p)))) a := by
    rw [← pull, ← hF.unit (zmodZmodDef_158 Z X z) _ a
        (fun _ => WittVector.teichmuller p ((t⁻¹ : (AlgClosureLoc6 p)ˣ) : AlgClosureLoc6 p)) h_eq_hyp_4974 hframe
      fun _ => (Units.isUnit _).map (WittVector.teichmuller p)]
    congr 1
    ext α β
    cases β
    · simp [wittTeichmullerMatrixDef_2, matrixZmodDef_6, ← mul_assoc, ← map_mul]
    · simp [wittTeichmullerMatrixDef_2, matrixZmodDef_6]
  have h := (hL z).2 _ a t (witt_subspace_eq_lem_660 (y - (z.val : WittSubspaceNs46 p)))
  beta_reduce at h ⊢
  rw [← e1, ← e2] at h
  exact h

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 primeZmodDef_40)

namespace WittSubspaceNs406

theorem witt_subspace_eq_lem_1076 {p : ℕ} {L : Type} [CoreArithmeticExtendNs4 L] {e f : ℕ → ConvexMeasureLatticeNs L} {x : ℕ → FilteredRingGrading L}
    {y z : FilteredRingGrading L}
    (h : IsPrimeEventuallyPred8 p (fun D => e D • x D) y) (h' : IsPrimeEventuallyPred8 p (fun D => f D • y) z) :
    IsPrimeEventuallyPred8 p (fun D => f D • e D • x D) z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD'
  exact add_div c c' _ ▸ (hD.smul (f D)).trans hD'

variable {p : ℕ} [Fact p.Prime]

theorem witt_teichmuller_eq_lem_32 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : AlgClosureLoc6 p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : AlgClosureLoc6 p) * WittVector.teichmuller p (-1 : AlgClosureLoc6 p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  refine (mul_self_eq_one_iff.1 sq).resolve_left fun h => ?_
  have h0 := congrArg (fun x : WittSubspaceNs46 p => x.coeff 0) h
  simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h0
  have two : ((2 : ℕ) : AlgClosureLoc6 p) = 0 := by push_cast; linear_combination -h0
  have dvd : p ∣ 2 := (CharP.cast_eq_zero_iff (AlgClosureLoc6 p) p 2).1 two
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 dvd)

theorem zmod_eq_lem_28 (D : ℕ) : wittSubspaceDef_788 D (-1 : (AlgClosureLoc6 p)ˣ) = -1 :=
  Units.ext (by simp [wittSubspaceDef_788])

variable {W : primeZmodDef_40 p} {n : ℕ}

theorem witt_subspace_eq_of_zmod_lem_8 (L : ZMod (p ^ n) → ConvexMeasureCellNs8 W.M) (D : ℕ) (w : ZMod (p ^ n)) (u : (AlgClosureLoc6 p)ˣ) :
    convexMeasureDef_274 (wittZmodDef L D w (wittSubspaceDef_1002 D (u : AlgClosureLoc6 p))) =
      convexMeasureDef_274 ((L 0).tor p D (wittSubspaceDef_788 D u⁻¹)) * convexMeasureDef_274 ((L (w * 2⁻¹)).tor p D (wittSubspaceDef_788 D (-1))) *
        convexMeasureDef_274 ((L 0).tor p D (wittSubspaceDef_788 D (-1))) * convexMeasureDef_274 ((L 0).tor p D (wittSubspaceDef_788 D u)) := by
  have h : wittSubspaceDef_1002 D (u : AlgClosureLoc6 p) ≠ 0 := (wittSubspaceDef_788 D u).ne_zero
  have hu : Units.mk0 (wittSubspaceDef_1002 D (u : AlgClosureLoc6 p)) h = wittSubspaceDef_788 D u := Units.ext rfl
  have hi : wittSubspaceDef_788 D u⁻¹ = (wittSubspaceDef_788 D u)⁻¹ := map_inv (Units.map _) u
  unfold wittZmodDef
  simp only [h, ↓reduceDIte]
  rw [hu, zmodZmodDef_172, hi, zmod_eq_lem_28]
  simp only [map_mul, map_inv, mul_assoc]

end WittSubspaceNs406

open WittSubspaceNs406 in
theorem witt_subspace_eq_zero_lem_48 : WittSubspaceNs406 := by
  intro p _ _ W n ζ ξ V L hp h_eq_hyp_6812 hU hT w t y a
  by_cases ht : t = 0
  · subst ht
    refine ⟨0, .of_forall fun D => ?_⟩
    have root : wittSubspaceDef_1002 D (0 : AlgClosureLoc6 p) = 0 := map_zero _
    beta_reduce
    simp only [root, zmod_eq_lem_292, map_one, one_smul, zero_div, WittVector.teichmuller_zero, zero_mul,
        add_zero]
    exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ le_rfl
  · set u := Units.mk0 t ht
    have step := witt_subspace_eq_lem_1076 (witt_subspace_eq_lem_1076
        (witt_subspace_eq_lem_1076 (hT 0 u y a) (hT 0 (-1) _ a))
      (hT (w * 2⁻¹) (-1) _ a)) (hT 0 u⁻¹ _ a)
    convert step using 1
    · funext D
      rw [show t = (u : AlgClosureLoc6 p) from rfl, witt_subspace_eq_of_zmod_lem_8, mul_smul, mul_smul, mul_smul]
    · have hframe : IsFrame (matrixZmodDef_6 (y + WittVector.teichmuller p t * (w.val : WittSubspaceNs46 p))) := by
        refine linearIndependent_unique_iff.2 fun h => ?_
        have h1 := congrFun h false
        simp [matrixZmodDef_6] at h1
      refine h_eq_hyp_6812.congr V _ _ a hU hframe fun _ l => ?_
      cases l
      · simp [matrixZmodDef_6]
      · simp only [matrixZmodDef_6, Matrix.of_apply, ite_true, ZMod.val_zero, Nat.cast_zero, sub_zero,
            zero_add, inv_inv,
          Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one, inv_neg, inv_one,
              witt_teichmuller_eq_lem_32 hp]
        rw [show (u : AlgClosureLoc6 p) = t from rfl]
        have h_step_hyp_26376 : WittVector.teichmuller p t * WittVector.teichmuller p t⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ ht, map_one]
        have hw : (p : WittSubspaceNs46 p) ^ n ∣ (w.val : WittSubspaceNs46 p) - 2 * ((w * 2⁻¹).val : WittSubspaceNs46 p) := by
          have hcop : Nat.Coprime 2 (p ^ n) :=
            ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp)).pow_right n
          have h2 : (2 : ZMod (p ^ n)) * 2⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one 2 hcop
          have hz : (((w.val : ℤ) - 2 * ((w * 2⁻¹).val : ℤ) : ℤ) : ZMod (p ^ n)) = 0 := by
            push_cast
            simp only [ZMod.natCast_val, ZMod.cast_id', id]
            rw [mul_left_comm, h2, mul_one, sub_self]
          have hd := map_dvd (Int.castRingHom (WittSubspaceNs46 p))
              ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)
          rw [Int.coe_castRingHom] at hd
          push_cast at hd
          exact hd
        convert hw.mul_left (WittVector.teichmuller p t) using 1
        linear_combination (-y) * h_step_hyp_26376

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

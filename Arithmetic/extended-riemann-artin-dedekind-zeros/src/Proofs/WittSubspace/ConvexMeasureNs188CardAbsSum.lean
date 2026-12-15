module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.ConvexMeasure.ConvexMeasureNs1192MatrixPrimeAbs
public import Proofs.ConvexMeasure.ConvexMeasureNs1192ConvexMeasureEq
public import Proofs.WittSubspace.ConvexMeasureNs1192WittSubspaceEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1192ConvexMeasure612
public import Proofs.MatrixLinear.ConvexMeasureNs1192MatrixLinearLe
public import Proofs.MatrixLinear.MatrixLinearNs1536MatrixLinearEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1192SumEq1568
public import Proofs.MatrixLinear.MatrixLinearNs1650LowPart2

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
  {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ)

def IsCardAbsSumLePred2 (r : ℕ) : Fin (r + 1) → towerBound → ZMod (p ^ (m + 1)) := fun l => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)

def sumDef_132 (r : ℕ) : ℕ →₀ ℤ := ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) 1

def sumDef_224 (r : ℕ) : ℕ →₀ ℤ := ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ)

def IsWittSubspaceEventuallyPred2 (r : ℕ) : ConvexMeasureCellNs8 W.M := (X.core_arithmetic_le_lem_114 (-sumDef_224 r)).map hφ

namespace WittSubspaceNs480

theorem witt_subspace_prop_lem_602 {L : Type} [CoreArithmeticExtendNs4 L] {x x' : ℕ → FilteredRingGrading L} {y : FilteredRingGrading L}
    (h : ∃ c : ℝ, ∀ᶠ D in atTop, MatrixLinearExpansionNs (x D) (x' D) (c / (p : ℝ) ^ D)) (h' : IsPrimeEventuallyPred8 p x' y) :
    IsPrimeEventuallyPred8 p x y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', (hc.and hc').mono fun D hD => ?_⟩
  rw [add_div]
  exact hD.1.trans hD.2

theorem witt_subspace_prop_lem_594 {ξ : MatrixZmodStruct10 W (m + 1)} (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) (l : Fin (r + 1)) :
    IsZmodPropPred24 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1)) ξ (IsCardAbsSumLePred2 ι r) l ((X.matrixLinearDef_216 l).map hφ) := by
  obtain ⟨N, hN, mvpoly_poly_ideal_exists_lem_42, hdn⟩ := hξ.1.2 ι Fin.valEmbedding l (Pi.single l 1) (by simp)
  have hsum : (∑ k : Fin (r + 1), (Pi.single l 1 : Fin (r + 1) → ZMod (p ^ (m + 1))) k •
      (convexMeasureDef_40 (Fin.valEmbedding k) : IsSubmoduleIffPred42 p m)) = convexMeasureDef_40 (l : ℕ) := by
    simp [Pi.single_apply, ite_smul]
  have IsConvexMeasureExistsPred82 : Function.update (fun k : Fin (r + 1) => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (Fin.valEmbedding k) : IsSubmoduleIffPred42 p m)) l
      (polynomial_rings_iff_lem_218 ι (∑ k : Fin (r + 1), (Pi.single l 1 : Fin (r + 1) → ZMod (p ^ (m + 1))) k •
        (convexMeasureDef_40 (Fin.valEmbedding k) : IsSubmoduleIffPred42 p m))) = IsCardAbsSumLePred2 ι r := by
    rw [hsum]
    funext k
    by_cases hk : k = l
    · subst hk
      simp [IsCardAbsSumLePred2]
    · simp [Function.update_of_ne hk, IsCardAbsSumLePred2]
  rw [IsConvexMeasureExistsPred82] at hN
  have hNe : N = (X.matrixLinearDef_216 l).map hφ := by
    apply ConvexMeasureCellNs8.ext
    · rw [mvpoly_poly_ideal_exists_lem_42, hsum]
      show _ = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.matrixLinearDef_216 (l : ℕ)).up
      rw [X.matrix_linear_eq_lem_11110]
      exact (hX _ (Or.inl (Submodule.fg_span_singleton _))).symm
    · rw [hdn]
      show _ = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.matrixLinearDef_216 (l : ℕ)).deriv_norm_integral_le_lem_2
      rw [X.matrix_linear_mem_lem_578]
      exact (hX _ (Or.inr (submodule_eq_lem_464 _ _))).symm
  exact hNe ▸ hN

theorem witt_teichmuller_eq_lem_30 {ξ : MatrixZmodStruct10 W (m + 1)} (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) (s : (AlgClosureLoc6 p)ˣ)
    (a : Fin (r + 1) × Fin (m + 1) → ℝ≥0) (j : ℕ) (hj : j ≤ r + 1) :
    IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 (ConvexMeasureNs1192.matrixPrimeAbsDef (fun l => (X.matrixLinearDef_216 l).map hφ) p D (wittSubspaceDef_788 D s) j) •
        ξ (IsCardAbsSumLePred2 ι r) (matrixDef_820 r (1 : WittSubspaceNs46 p)) a)
      (ξ (IsCardAbsSumLePred2 ι r) (ConvexMeasureNs1192.IsMatrixPrimeLtPred r (WittVector.teichmuller p (s : AlgClosureLoc6 p)) j) a) := by
  have ht : IsUnit (WittVector.teichmuller p (s : AlgClosureLoc6 p)) := s.isUnit.map (WittVector.teichmuller p)
  induction j with
  | zero =>
    have h0 : ConvexMeasureNs1192.IsMatrixPrimeLtPred r (WittVector.teichmuller p (s : AlgClosureLoc6 p)) 0 = matrixDef_820 r (1 : WittSubspaceNs46 p) := by
      ext i l
      simp [ConvexMeasureNs1192.IsMatrixPrimeLtPred]
    refine ⟨0, Filter.Eventually.of_forall fun D => ?_⟩
    simp only [ConvexMeasureNs1192.matrixPrimeAbsDef, map_one, one_smul, h0, zero_div]
    exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ le_rfl
  | succ j ih =>
    have h_le_hyp_10940 : j < r + 1 := by omega
    obtain ⟨c, hc⟩ := ih (by omega)
    have h_step_hyp_24042 := (witt_subspace_prop_lem_594 S ι hφ hξ hX ⟨j, h_le_hyp_10940⟩).2
      (ConvexMeasureNs1192.IsMatrixPrimeLtPred r (WittVector.teichmuller p (s : AlgClosureLoc6 p)) j) a (s ^ j)
      (ConvexMeasureNs1192.matrix_det_eq_lem_198 ht j)
    have mvpoly_poly_supp_mem_lem_114 : wittTeichmullerMatrixDef_2 (⟨j, h_le_hyp_10940⟩ : Fin (r + 1)) (s ^ j)
        (ConvexMeasureNs1192.IsMatrixPrimeLtPred r (WittVector.teichmuller p (s : AlgClosureLoc6 p)) j) =
        ConvexMeasureNs1192.IsMatrixPrimeLtPred r (WittVector.teichmuller p (s : AlgClosureLoc6 p)) (j + 1) := by
      ext i l
      simp only [wittTeichmullerMatrixDef_2, ConvexMeasureNs1192.IsMatrixPrimeLtPred, Matrix.of_apply]
      by_cases hl : (l : ℕ) = j
      · have hl' : l = ⟨j, h_le_hyp_10940⟩ := Fin.ext hl
        subst hl'
        simp [Units.val_pow_eq_pow_val, map_pow]
      · have hl' : l ≠ ⟨j, h_le_hyp_10940⟩ := fun h => hl (by simp [h])
        have hlt : ((l : ℕ) < j + 1) ↔ ((l : ℕ) < j) := by omega
        simp only [hl', if_false, hlt]
    rw [mvpoly_poly_supp_mem_lem_114] at h_step_hyp_24042
    refine witt_subspace_prop_lem_602 ⟨c, hc.mono fun D hD => ?_⟩ h_step_hyp_24042
    have h_step_hyp_50694 : ConvexMeasureNs1192.matrixPrimeAbsDef (fun l => (X.matrixLinearDef_216 l).map hφ) p D (wittSubspaceDef_788 D s) (j + 1) =
        ((X.matrixLinearDef_216 j).map hφ).tor p D (wittSubspaceDef_788 D (s ^ j)) *
          ConvexMeasureNs1192.matrixPrimeAbsDef (fun l => (X.matrixLinearDef_216 l).map hφ) p D (wittSubspaceDef_788 D s) j := by
      simp [ConvexMeasureNs1192.matrixPrimeAbsDef, wittSubspaceDef_788, map_pow]
    rw [h_step_hyp_50694, map_mul, mul_smul]
    exact MatrixLinearExpansionNs.smul _ hD

end WittSubspaceNs480

open WittSubspaceNs480 in
theorem witt_subspace_eq_lem_2882 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) {ξ : MatrixZmodStruct10 W (m + 1)}
    (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) (s : (AlgClosureLoc6 p)ˣ) :
    IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 ((IsWittSubspaceEventuallyPred2 hφ (X := X) r).tor p D (wittSubspaceDef_788 D s))⁻¹ •
        zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 c U) (fun ω α => IsCardAbsSumLePred2 ι r α ω) 1)
      (ξ (IsCardAbsSumLePred2 ι r) (matrixDef_820 r (WittVector.teichmuller p (s : AlgClosureLoc6 p))) (convexMeasureDef_4 (m + 1) c)) := by
  have ht : IsUnit (WittVector.teichmuller p (s : AlgClosureLoc6 p)) := s.isUnit.map (WittVector.teichmuller p)
  obtain ⟨y, hy, hyΦ⟩ := ConvexMeasureNs1192.witt_subspace_exists_lem_10 S ι hφ hU hUI ok hX hc
  have h_step_hyp_24864 : artin_galois_eq_lem_1890 hφ y = zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 c U) (fun ω α => IsCardAbsSumLePred2 ι r α ω) 1 := hyΦ
  have hstart : zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 c U) (fun ω α => IsCardAbsSumLePred2 ι r α ω) 1 =
      ξ (IsCardAbsSumLePred2 ι r) (matrixDef_820 r (1 : WittSubspaceNs46 p)) (convexMeasureDef_4 (m + 1) c) :=
    ConvexMeasureNs1192.convex_measure_eq_lem_3118 S ι hU hUI hξ hc
  have hfin : ξ (IsCardAbsSumLePred2 ι r) (ConvexMeasureNs1192.IsMatrixPrimeLtPred r (WittVector.teichmuller p (s : AlgClosureLoc6 p)) (r + 1))
      (convexMeasureDef_4 (m + 1) c) = ξ (IsCardAbsSumLePred2 ι r) (matrixDef_820 r (WittVector.teichmuller p (s : AlgClosureLoc6 p))) (convexMeasureDef_4 (m + 1) c) :=
    ConvexMeasureNs1192.witt_subspace_eq_lem_1086 S ι hξ ht (convexMeasureDef_4 (m + 1) c)
  have hchain := witt_teichmuller_eq_lem_30 S ι hφ hξ hX s (convexMeasureDef_4 (m + 1) c) (r + 1) le_rfl
  rw [hfin] at hchain
  obtain ⟨c₀, hc₀⟩ := ConvexMeasureNs1192.sum_eq_lem_2496 X r hy (fun D => wittSubspaceDef_788 D s)
  refine witt_subspace_prop_lem_602 ⟨c₀, hc₀.mono fun D hD => ?_⟩ hchain
  have h1 := (convex_measure_iff_lem_46 hφ).2 (hD ())
  rw [convex_measure_eq_lem_1438, convex_measure_eq_lem_1438, h_step_hyp_24864, map_inv, ConvexMeasureCellNs8.convex_measure_eq_lem_3018 _ hφ, ConvexMeasureNs1192.convex_measure_eq_lem_5904 hφ, hstart] at h1
  rw [hstart]
  exact h1

theorem witt_subspace_prop_lem_154 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) :
    (IsWittSubspaceEventuallyPred2 hφ (X := X) r).deriv_norm_integral_le_lem_2 =
        zmodZmodDef_46 S (m + 1) (fun i => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (fun ω α => IsCardAbsSumLePred2 ι r α ω) 0 ∧
      (IsWittSubspaceEventuallyPred2 hφ (X := X) r).deriv_norm_integral_le_lem_2 = zmodDef_228 S (m + 1) (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U)) (fun ω α => IsCardAbsSumLePred2 ι r α ω) := by
  have hdn : (IsWittSubspaceEventuallyPred2 hφ (X := X) r).deriv_norm_integral_le_lem_2 = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 (sumDef_224 r)).up := by
    show ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 (-sumDef_224 r)).deriv_norm_integral_le_lem_2 = _
    rw [X.matrix_linear_eq_lem_6400]
    rfl
  have hb : zmodZmodDef_46 S (m + 1) (fun i => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U))
      (fun ω α => IsCardAbsSumLePred2 ι r α ω) 0 = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 (sumDef_224 r)).up :=
    ConvexMeasureNs1192.sum_eq_lem_462 S ι hφ hU hUI ok hX (fun i => (i : ℕ))
  have hinf : zmodDef_228 S (m + 1) (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U)) (fun ω α => IsCardAbsSumLePred2 ι r α ω) =
      zmodZmodDef_46 S (m + 1) (fun i => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (fun ω α => IsCardAbsSumLePred2 ι r α ω) 0 := by
    unfold zmodDef_228 zmodZmodDef_46 sumDef_528
    have hUT : (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U) ∘ Fin.rev) = fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) := by
      funext i
      have hi : r - (r + 1 - ((i : ℕ) + 1)) = (i : ℕ) := by omega
      simp only [Function.comp, convexMeasureDef_56, Fin.val_rev, hi]
    rw [hUT]
    congr 1
    funext ω
    simp [matrix_ne_lem_16]
  exact ⟨hdn.trans hb.symm, hdn.trans (hb.symm.trans hinf.symm)⟩

theorem witt_subspace_prop_lem_368 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) :
    (IsWittSubspaceEventuallyPred2 hφ (X := X) r).up ⊞₂ zmodZmodDef_46 S (m + 1) (artinGaloisDef_1596 r (m + 1) (artinGaloisDef_1432 U)) (fun ω α => IsCardAbsSumLePred2 ι r α ω) 0 =
      zmodZmodDef_46 S (m + 1) (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U)) (fun ω α => IsCardAbsSumLePred2 ι r α ω) 0 := by
  have hV : zmodZmodDef_46 S (m + 1) (artinGaloisDef_1596 r (m + 1) (artinGaloisDef_1432 U)) (fun ω α => IsCardAbsSumLePred2 ι r α ω) 0 =
      ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r : ℕ) : ℤ))).up :=
    ConvexMeasureNs1192.sum_eq_lem_462 S ι hφ hU hUI ok hX (fun _ => r)
  have hUt : zmodZmodDef_46 S (m + 1) (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U)) (fun ω α => IsCardAbsSumLePred2 ι r α ω) 0 =
      ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r - (l : ℕ) : ℕ) : ℤ))).up :=
    ConvexMeasureNs1192.sum_eq_lem_462 S ι hφ hU hUI ok hX (fun l => r - (l : ℕ))
  have hk : -sumDef_224 r + ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r : ℕ) : ℤ) =
      ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r - (l : ℕ) : ℕ) : ℤ) := by
    rw [sumDef_224, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finsupp.single_sub, Nat.cast_sub (Nat.lt_succ_iff.mp l.2)]
  rw [hV, hUt, ← hk, convex_measure_eq_zero_lem_582 X, ConvexMeasureNs826.convex_measure_eq_lem_1150]
  rfl

theorem witt_subspace_eq_lem_1780 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) :
    FilteredRingGrading.WittSubspacePointsNs4 (zmodZmodDef_46 S (m + 1) (artinGaloisDef_1596 r (m + 1) (artinGaloisDef_1432 U)) (fun ω α => IsCardAbsSumLePred2 ι r α ω) 0)
        (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 (-((r : ℤ) • sumDef_132 r))).up)
        (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 c U) (fun ω α => IsCardAbsSumLePred2 ι r α ω) 1) ∧
      FilteredRingGrading.WittSubspacePointsNs4 (zmodZmodDef_46 S (m + 1) (artinGaloisDef_1596 r (m + 1) (artinGaloisDef_1432 U)) (fun ω α => IsCardAbsSumLePred2 ι r α ω) 0)
        (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 (-((r : ℤ) • sumDef_132 r))).up) (IsWittSubspaceEventuallyPred2 hφ (X := X) r).up :=
  ConvexMeasureNs1192.sum_eq_lem_1568 S ι hφ hU hUI ok hX hc

end ArtinDedekindLSeries.ConvexMeasureNs188

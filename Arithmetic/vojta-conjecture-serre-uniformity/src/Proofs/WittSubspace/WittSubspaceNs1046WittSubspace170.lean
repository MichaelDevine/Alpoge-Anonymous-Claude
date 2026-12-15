import Proofs.CoreArithmetic.CoreArithmeticNs2430CoreArithmetic1952
import Proofs.WittSubspace.WittSubspaceOmegaNsOmegaWittSubspaceEq
import Proofs.MatrixLinear.MatrixLinearOmegaNsOmegaPolynomialRingsMem
import Proofs.WittSubspace.WittSubspaceNs792PrimeZmod46

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs370

namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430.WittSubspaceNs1046

variable {p : ℕ} [Fact p.Prime]

theorem witt_subspace_prop_lem_170 {M M' : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {Λ : ConvexMeasureNs2026.ConvexMeasureNs412 (AlgClosureLoc6 p)} (φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170) (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ)
    (c : ConvexMeasureNs2026.ConvexMeasureNs1422 Λ M) : (c.hom φ (hφ Unit)).PolynomialRingsNs64 ≤ c.PolynomialRingsNs64 :=
  MeasureTheory.lintegral_mono fun a => by
    simp only [ConvexMeasureNs2026.ConvexMeasureNs1422.hom, FilteredRingGrading.convex_measure_eq_lem_466]
    exact ConvexMeasureNs2026.ConvexMeasureNs1758.convex_measure_le_lem_2832 _ _ _

theorem witt_teichmuller_eq_lem_20 (k : ℕ) (u : AlgClosureLoc6 p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p u) = WittVector.teichmuller p (u ^ p ^ k) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    rw [WittVector.coeff_frobenius_charP]
    rcases i with _ | i
    · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, ← pow_mul, ← pow_succ]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos, WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
        zero_pow (Fact.out : p.Prime).ne_zero]

theorem witt_teichmuller_eq_lem_14 (k : ℕ) (t : AlgClosureLoc6 p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p (wittSubspaceDef_1002 k t)) = WittVector.teichmuller p t := by
  rw [witt_teichmuller_eq_lem_20, wittSubspaceDef_1002, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem witt_subspace_eq_lem_2438 (lim : CoreArithmeticNs2248) {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {x y : M.F} (h : IsPrimeEventuallyPred8 p (fun _ => x) y) :
    x = y :=
  (lim p M fun _ => x).2.1 x y ⟨0, Eventually.of_forall fun _ => by simpa using MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 x le_rfl⟩ h

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430.WittSubspaceNs1046

namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open WittSubspaceNs1046 WittSubspaceOmegaNs MatrixLinearOmegaNs WittSubspaceNs792

open Classical in
theorem witt_subspace_eq_lem_894 : WittSubspaceNs1046 := by
  intro lim abelian_heights_le_lem_94 p _ _ W n ζ ξ κ hn hp ex rule tr fr act A _ _ Z α γ j F hαγ IsConvexMeasureExistsPred82
  obtain ⟨b, hb⟩ := act (fun _ : Unit => (j : ℕ)) (fun _ => j.2) (primeZmodDef_46 Z α γ) (witt_subspace_eq_lem_2158 IsConvexMeasureExistsPred82 hαγ)
  set X := b.X ()
  have hX : IsWittSubspaceEventuallyPred4 X := abelian_heights_le_lem_94 p _ _ _ X hp
  have core_arithmetic_le_lem_5026 : ((X.CombinatoricsGraphNs350 0).map (b.matrixLinearDef_900 ())).up = artin_galois_eq_lem_1890 (b.matrixLinearDef_900 ()) (X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))) := by
    simp [ConvexMeasureCellNs8.map, MatrixLinearNs850.zmod_eq_lem_862, MatrixLinearNs1650.mvpolyPolyDef_42]
  have fibre : ∀ t : AlgClosureLoc6 p, artin_galois_eq_lem_1890 (b.matrixLinearDef_900 ()) (MatrixLinearNs2708.matrixLinearDef X 0 1 (t : OnePoint (AlgClosureLoc6 p))) =
      ξ Z (matrixZmodMatrixDef_14 α γ (WittVector.teichmuller p t) 1) (coreArithmeticDef_1952 α γ j) := by
    intro t
    rw [witt_subspace_eq_lem_1212 fr IsConvexMeasureExistsPred82 hαγ, ← zmod_eq_lem_758 b fr IsConvexMeasureExistsPred82]
    obtain ⟨c₂, hc₂⟩ := hb () (WittVector.teichmuller p t)
    by_cases ht : t = 0
    · subst ht
      have h0 : artin_galois_eq_lem_1890 (b.matrixLinearDef_900 ()) (X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))) =
          ξ (primeZmodDef_46 Z α γ) (matrixDef_474 () (WittVector.teichmuller p 0)) (Pi.single ((), j) 1) := by
        refine witt_subspace_eq_lem_2438 lim ⟨c₂, hc₂.mono fun D hD => ?_⟩
        have := hD 0 (by rw [WittVector.teichmuller_zero]; exact Function.iterate_fixed (map_zero _) _)
        rwa [witt_subspace_eq_lem_3034, map_one, one_smul, core_arithmetic_le_lem_5026] at this
      rw [zmod_eq_lem_756, artin_galois_eq_lem_1890, ConvexMeasureNs826.convex_measure_eq_lem_1150, ← artin_galois_eq_lem_1890, ← artin_galois_eq_lem_1890, h0]
    · obtain ⟨c₁, hc₁⟩ := witt_teichmuller_zmod_eq_lem X hp hX (Units.mk0 t ht)
      refine (witt_subspace_eq_lem_2438 lim ⟨c₂ + c₁, (hc₂.and hc₁).mono fun D ⟨h₂, h₁⟩ => ?_⟩).symm
      have e₂ := (h₂ _ (witt_teichmuller_eq_lem_14 (D + j) t)).symm.box (MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 (artin_galois_eq_lem_1890 (b.matrixLinearDef_900 ())
        ((b.X ()).ζ (coreArithmeticDef_62 ((p : ZMod (p ^ ((j : ℕ) + 1))) • convexMeasureDef_40 1)))) le_rfl)
      have e₁ := (convex_measure_iff_lem_46 (b.matrixLinearDef_900 ())).2 h₁
      rw [artin_galois_eq_lem_1890, ConvexMeasureNs826.convex_measure_eq_lem_1150, ← artin_galois_eq_lem_1890, ← artin_galois_eq_lem_1890, witt_subspace_eq_lem_1222, ← core_arithmetic_le_lem_5026] at e₁
      refine (e₂.trans e₁).mono (le_of_eq ?_)
      ring
  have core_arithmetic_eq_zero_lem_902 : matrixZmodMatrixDef_14 α γ (WittVector.teichmuller p (0 : AlgClosureLoc6 p)) (1 : Matrix A A (WittSubspaceNs46 p)) = 1 := by
    ext x l
    simp [matrixZmodMatrixDef_14, matrixMatrixDef_234, WittVector.teichmuller_zero]
  have mvpoly_poly_weighted_homog_eq_lem_6 : artin_galois_eq_lem_1890 (b.matrixLinearDef_900 ()) (MatrixLinearNs2708.matrixLinearDef X 0 1 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) = ξ Z 1 (coreArithmeticDef_1952 α γ j) := by
    rw [fibre, core_arithmetic_eq_zero_lem_902]
  have matrix_linear_eq_lem_3472 : norm_integral_eq_of_measurable_lem (MatrixLinearOmegaNs.polynomial_rings_mem_of_has_deriv_deriv_lem X) = norm_integral_eq_of_measurable_lem (ξ Z 1 (coreArithmeticDef_1952 α γ j)) := by
    rw [← mvpoly_poly_weighted_homog_eq_lem_6, artin_galois_eq_lem_1890, matrix_linear_iff_lem_204, ← MatrixLinearOmegaNs.convex_measure_eq_lem_3164, ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_4080]
  have h_step_hyp_51198 : ∀ x y : (b.Ω ()).F, tensorLiouvilleDef_126 x y = tensorLiouvilleDef_126 (artin_galois_eq_lem_1890 (b.matrixLinearDef_900 ()) x) (artin_galois_eq_lem_1890 (b.matrixLinearDef_900 ()) y) := fun x y =>
    (ConvexMeasureNs826.convex_measure_eq_lem_7356 _ _ x y).symm
  obtain ⟨g₁, g₂, g₃⟩ := witt_subspace_eq_lem_78 (j := j) fr IsConvexMeasureExistsPred82 hαγ
  have hsum : tensorLiouvilleDef_126 (X.matrixLinearDef_216 0).up (MatrixLinearNs2708.matrixLinearDef X 0 1 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) +
      tensorLiouvilleDef_126 (X.matrixLinearDef_216 0).deriv_norm_integral_le_lem_2 (MatrixLinearNs2708.matrixLinearDef X 0 1 ∞) ≤ κ := by
    have matrix_linear_eq_lem_3368 : tensorLiouvilleDef_126 (MatrixLinearNs2708.matrixLinearDef X 0 1 ∞) (X.matrixLinearDef_216 0).up + tensorLiouvilleDef_126 (MatrixLinearNs2708.matrixLinearDef X 0 1 ∞) (X.matrixLinearDef_216 0).deriv_norm_integral_le_lem_2 ≤ 0 := by
      have := convex_measure_le_lem_3684 (MatrixLinearNs2708.matrixLinearDef X 0 1 ∞) (X.matrixLinearDef_216 0).up (X.matrixLinearDef_216 0).deriv_norm_integral_le_lem_2
      rwa [(X.matrixLinearDef_216 0).matrix_linear_eq_lem_3368, convex_measure_eq_zero_lem_128] at this
    rw [convex_measure_eq_lem_500 (X.matrixLinearDef_216 0).deriv_norm_integral_le_lem_2, h_step_hyp_51198, MatrixLinearNs850.matrix_linear_eq_lem_11110, witt_subspace_eq_lem_466 b fr IsConvexMeasureExistsPred82, mvpoly_poly_weighted_homog_eq_lem_6, g₁]
    rw [convex_measure_eq_lem_500, h_step_hyp_51198 (X.matrixLinearDef_216 0).up, MatrixLinearNs850.matrix_linear_eq_lem_11110, witt_subspace_eq_lem_466 b fr IsConvexMeasureExistsPred82, zmod_eq_lem_248, zmod_eq_lem_850 b fr IsConvexMeasureExistsPred82, g₂] at matrix_linear_eq_lem_3368
    rw [zmod_eq_lem_248]
    linarith
  have hgen : ∃ a c : AlgClosureLoc6 p, a ≠ c ∧ a ≠ 0 ∧ a ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧
      κ ≤ norm_integral_eq_of_measurable_lem (MatrixLinearOmegaNs.polynomial_rings_mem_of_has_deriv_deriv_lem X) ^ 2 - tensorLiouvilleDef_126 (MatrixLinearNs2708.matrixLinearDef X 0 1 (a : AlgClosureLoc6 p)) (MatrixLinearNs2708.matrixLinearDef X 0 1 (c : AlgClosureLoc6 p)) := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgClosureLoc6 p))
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, a} : Finset (AlgClosureLoc6 p))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hc
    refine ⟨a, c, Ne.symm hc.2.2, ha.1, ha.2, hc.1, hc.2.1, ?_⟩
    rw [h_step_hyp_51198, fibre, fibre, witt_teichmuller_eq_lem_24 fr IsConvexMeasureExistsPred82 hαγ (Ne.symm hc.2.2), matrix_linear_eq_lem_3472, g₃]
    linarith
  obtain ⟨fin, dg, con⟩ := MatrixLinearOmegaNs.matrix_linear_prop_of_zmod_lem_28 X (zmod_eq_lem_248 X) hsum hgen
  have h_eq_hyp_986 := witt_subspace_prop_lem_170 (b.φ ()) (b.matrixLinearDef_900 ()) (MatrixLinearOmegaNs.polynomial_rings_mem_of_has_deriv_deriv_lem X)
  refine ⟨(MatrixLinearOmegaNs.polynomial_rings_mem_of_has_deriv_deriv_lem X).hom (b.φ ()) (b.matrixLinearDef_900 () Unit), ne_top_of_le_ne_top fin h_eq_hyp_986, ?_, ∅, Finset.disjoint_empty_left F,
    fun t _ t' ht' => ?_⟩
  · rw [witt_subspace_eq_lem_998 hαγ]
    exact (ENNReal.toReal_mono fin h_eq_hyp_986).trans dg
  · have hf : ((MatrixLinearOmegaNs.polynomial_rings_mem_of_has_deriv_deriv_lem X).hom (b.φ ()) (b.matrixLinearDef_900 () Unit)).convex_measure_eq_lem_120 (t : OnePoint (AlgClosureLoc6 p)) =
        ξ Z (matrixZmodMatrixDef_14 α γ t' 1) (coreArithmeticDef_1952 α γ j) := by
      rw [ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_eq_lem_2718, MatrixLinearOmegaNs.convex_measure_eq_lem_3164, ← artin_galois_eq_lem_1890, fibre, witt_teichmuller_coeff_eq_lem_22 fr IsConvexMeasureExistsPred82 hαγ t', ht']
    refine ⟨hf, ?_⟩
    have key : norm_integral_eq_of_measurable_lem (MatrixLinearOmegaNs.polynomial_rings_mem_of_has_deriv_deriv_lem X) ^ 2 ≤
        ((MatrixLinearOmegaNs.polynomial_rings_mem_of_has_deriv_deriv_lem X).hom (b.φ ()) (b.matrixLinearDef_900 () Unit)).convex_measure_le_lem_46 t (((MatrixLinearOmegaNs.polynomial_rings_mem_of_has_deriv_deriv_lem X).hom (b.φ ()) (b.matrixLinearDef_900 () Unit)).convex_measure_eq_lem_120 t) := by
      rw [ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_eq_lem_2718, ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_1708]
      exact con t
    rw [hf, matrix_linear_eq_lem_3472] at key
    exact key

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430

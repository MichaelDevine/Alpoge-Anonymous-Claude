import Proofs.CoreArithmetic.CoreArithmeticNs2430CoreArithmetic1952Part2
import Proofs.WittSubspace.WittSubspaceOmegaNsOmegaWittSubspaceEqPart2
import Proofs.WittSubspace.WittSubspaceNs792PrimeZmod46Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2430WittSubspaceWeightsPart2
import Proofs.WittSubspace.CoreArithmeticNs2430WittSubspaceMatrixPart3

section

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs370

namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430.WittSubspaceNs1046

variable {p : ℕ} [Fact p.Prime]

theorem witt_subspace_prop_lem_170 {M M' : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {Λ : ConvexMeasureNs2026.ConvexMeasureNs412 (AlgClosureLoc6 p)} (φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170)
    (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ)
    (c : ConvexMeasureNs2026.ConvexMeasureNs1422 Λ M) : (c.hom φ (hφ Unit)).PolynomialRingsNs64 ≤ c.PolynomialRingsNs64 :=
  MeasureTheory.lintegral_mono fun a => by
    simp only [ConvexMeasureNs2026.ConvexMeasureNs1422.hom, FilteredRingGrading.convex_measure_eq_lem_466]
    exact ConvexMeasureNs2026.ConvexMeasureNs1758.convex_measure_le_lem_2832 _ _ _

theorem witt_teichmuller_eq_lem_20 (k : ℕ) (u : AlgClosureLoc6 p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p u) =
        WittVector.teichmuller p (u ^ p ^ k) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    rw [WittVector.coeff_frobenius_charP]
    rcases i with _ | i
    · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, ← pow_mul,
          ← pow_succ]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
          WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
        zero_pow (Fact.out : p.Prime).ne_zero]

theorem witt_teichmuller_eq_lem_14 (k : ℕ) (t : AlgClosureLoc6 p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p (wittSubspaceDef_1002 k t)) =
        WittVector.teichmuller p t := by
  rw [witt_teichmuller_eq_lem_20, wittSubspaceDef_1002, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem witt_subspace_eq_lem_2438 (lim : CoreArithmeticNs2248) {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {x y : M.F}
    (h : IsPrimeEventuallyPred8 p (fun _ => x) y) :
    x = y :=
  (lim p M fun _ => x).2.1 x y ⟨0, Eventually.of_forall
      fun _ => by simpa using MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 x le_rfl⟩ h

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430.WittSubspaceNs1046

namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open WittSubspaceNs1046 WittSubspaceOmegaNs MatrixLinearOmegaNs WittSubspaceNs792

open Classical in
theorem witt_subspace_eq_lem_894 : WittSubspaceNs1046 := by
  intro lim abelian_heights_le_lem_94 p _ _ W n ζ ξ κ hn hp ex rule tr fr act A _ _ Z α γ j F hαγ IsConvexMeasureExistsPred82
  obtain ⟨b, hb⟩ := act (fun _ : Unit => (j : ℕ)) (fun _ => j.2) (primeZmodDef_46 Z α γ)
      (witt_subspace_eq_lem_2158 IsConvexMeasureExistsPred82 hαγ)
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
        have := hD 0 (by rw [WittVector.teichmuller_zero]; exact Function.iterate_fixed
                           (map_zero _) _)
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
  have mvpoly_poly_weighted_homog_eq_lem_6 : artin_galois_eq_lem_1890 (b.matrixLinearDef_900 ()) (MatrixLinearNs2708.matrixLinearDef X 0 1 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) =
      ξ Z 1 (coreArithmeticDef_1952 α γ j) := by
    rw [fibre, core_arithmetic_eq_zero_lem_902]
  have matrix_linear_eq_lem_3472 : norm_integral_eq_of_measurable_lem (MatrixLinearOmegaNs.polynomial_rings_mem_of_has_deriv_deriv_lem X) = norm_integral_eq_of_measurable_lem (ξ Z 1 (coreArithmeticDef_1952 α γ j)) := by
    rw [← mvpoly_poly_weighted_homog_eq_lem_6, artin_galois_eq_lem_1890, matrix_linear_iff_lem_204, ← MatrixLinearOmegaNs.convex_measure_eq_lem_3164, ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_4080]
  have h_step_hyp_51198 : ∀ x y : (b.Ω ()).F, tensorLiouvilleDef_126 x y = tensorLiouvilleDef_126 (artin_galois_eq_lem_1890 (b.matrixLinearDef_900 ()) x) (artin_galois_eq_lem_1890 (b.matrixLinearDef_900 ()) y) := fun x y =>
    (ConvexMeasureNs826.convex_measure_eq_lem_7356 _ _ x y).symm
  obtain ⟨g₁, g₂, g₃⟩ := witt_subspace_eq_lem_78 (j := j) fr IsConvexMeasureExistsPred82 hαγ
  have hsum : tensorLiouvilleDef_126 (X.matrixLinearDef_216 0).up (MatrixLinearNs2708.matrixLinearDef X 0 1 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) +
      tensorLiouvilleDef_126 (X.matrixLinearDef_216 0).deriv_norm_integral_le_lem_2 (MatrixLinearNs2708.matrixLinearDef X 0 1 ∞) ≤ κ := by
    have matrix_linear_eq_lem_3368 : tensorLiouvilleDef_126 (MatrixLinearNs2708.matrixLinearDef X 0 1 ∞) (X.matrixLinearDef_216 0).up + tensorLiouvilleDef_126 (MatrixLinearNs2708.matrixLinearDef X 0 1 ∞)
        (X.matrixLinearDef_216 0).deriv_norm_integral_le_lem_2 ≤ 0 := by
      have := convex_measure_le_lem_3684 (MatrixLinearNs2708.matrixLinearDef X 0 1 ∞) (X.matrixLinearDef_216 0).up (X.matrixLinearDef_216 0).deriv_norm_integral_le_lem_2
      rwa [(X.matrixLinearDef_216 0).matrix_linear_eq_lem_3368, convex_measure_eq_zero_lem_128] at this
    rw [convex_measure_eq_lem_500 (X.matrixLinearDef_216 0).deriv_norm_integral_le_lem_2, h_step_hyp_51198, MatrixLinearNs850.matrix_linear_eq_lem_11110, witt_subspace_eq_lem_466 b fr IsConvexMeasureExistsPred82, mvpoly_poly_weighted_homog_eq_lem_6, g₁]
    rw [convex_measure_eq_lem_500, h_step_hyp_51198 (X.matrixLinearDef_216 0).up, MatrixLinearNs850.matrix_linear_eq_lem_11110, witt_subspace_eq_lem_466 b fr IsConvexMeasureExistsPred82, zmod_eq_lem_248, zmod_eq_lem_850 b fr IsConvexMeasureExistsPred82,
        g₂] at matrix_linear_eq_lem_3368
    rw [zmod_eq_lem_248]
    linarith
  have hgen : ∃ a c : AlgClosureLoc6 p, a ≠ c ∧ a ≠ 0 ∧ a ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧
      κ ≤ norm_integral_eq_of_measurable_lem (MatrixLinearOmegaNs.polynomial_rings_mem_of_has_deriv_deriv_lem X) ^ 2 - tensorLiouvilleDef_126 (MatrixLinearNs2708.matrixLinearDef X 0 1 (a : AlgClosureLoc6 p))
          (MatrixLinearNs2708.matrixLinearDef X 0 1 (c : AlgClosureLoc6 p)) := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgClosureLoc6 p))
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, a} : Finset (AlgClosureLoc6 p))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hc
    refine ⟨a, c, Ne.symm hc.2.2, ha.1, ha.2, hc.1, hc.2.1, ?_⟩
    rw [h_step_hyp_51198, fibre, fibre, witt_teichmuller_eq_lem_24 fr IsConvexMeasureExistsPred82 hαγ (Ne.symm hc.2.2), matrix_linear_eq_lem_3472, g₃]
    linarith
  obtain ⟨fin, dg, con⟩ := MatrixLinearOmegaNs.matrix_linear_prop_of_zmod_lem_28 X (zmod_eq_lem_248 X) hsum hgen
  have h_eq_hyp_986 := witt_subspace_prop_lem_170 (b.φ ()) (b.matrixLinearDef_900 ()) (MatrixLinearOmegaNs.polynomial_rings_mem_of_has_deriv_deriv_lem X)
  refine ⟨(MatrixLinearOmegaNs.polynomial_rings_mem_of_has_deriv_deriv_lem X).hom (b.φ ()) (b.matrixLinearDef_900 () Unit), ne_top_of_le_ne_top fin h_eq_hyp_986, ?_, ∅,
      Finset.disjoint_empty_left F,
    fun t _ t' ht' => ?_⟩
  · rw [witt_subspace_eq_lem_998 hαγ]
    exact (ENNReal.toReal_mono fin h_eq_hyp_986).trans dg
  · have hf : ((MatrixLinearOmegaNs.polynomial_rings_mem_of_has_deriv_deriv_lem X).hom (b.φ ()) (b.matrixLinearDef_900 () Unit)).convex_measure_eq_lem_120 (t : OnePoint (AlgClosureLoc6 p)) =
        ξ Z (matrixZmodMatrixDef_14 α γ t' 1) (coreArithmeticDef_1952 α γ j) := by
      rw [ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_eq_lem_2718, MatrixLinearOmegaNs.convex_measure_eq_lem_3164, ← artin_galois_eq_lem_1890, fibre,
          witt_teichmuller_coeff_eq_lem_22 fr IsConvexMeasureExistsPred82 hαγ t', ht']
    refine ⟨hf, ?_⟩
    have key : norm_integral_eq_of_measurable_lem (MatrixLinearOmegaNs.polynomial_rings_mem_of_has_deriv_deriv_lem X) ^ 2 ≤
        ((MatrixLinearOmegaNs.polynomial_rings_mem_of_has_deriv_deriv_lem X).hom (b.φ ()) (b.matrixLinearDef_900 () Unit)).convex_measure_le_lem_46 t
            (((MatrixLinearOmegaNs.polynomial_rings_mem_of_has_deriv_deriv_lem X).hom (b.φ ()) (b.matrixLinearDef_900 () Unit)).convex_measure_eq_lem_120 t) := by
      rw [ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_eq_lem_2718, ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_1708]
      exact con t
    rw [hf, matrix_linear_eq_lem_3472] at key
    exact key

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

namespace CoreArithmeticNs2086

variable {n : ℕ} {σ B : Type}

theorem witt_subspace_le_lem_904 (a : Fin n → ℝ≥0) (i : Fin n) : core_arithmetic_eq_of_matrix_lem_476 a i = a i + core_arithmetic_eq_of_matrix_lem_476 a ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then a j else 0) =
      (if i = j then a j else 0) + if (i : ℕ) + 1 ≤ j then a j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have core_arithmetic_eq_lem_15176 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [core_arithmetic_eq_of_matrix_lem_476, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem convex_measure_eq_zero_lem_812 (a : Fin n → ℝ≥0) {l : ℕ} (h : n ≤ l) : core_arithmetic_eq_of_matrix_lem_476 a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

def coreArithmeticDef_972 (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (β : B) (l : ℕ) : ℝ≥0 :=
  core_arithmetic_eq_of_matrix_lem_476 (fun j => a (top β, j)) l - core_arithmetic_eq_of_matrix_lem_476 (fun j => a (bot β, j)) l

def polynomialRingsDef_610 [DecidableEq σ] [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  ∑ x : B × Fin n, coreArithmeticDef_972 top bot a x.1 x.2 • coreArithmeticDef_1952 (top x.1) (bot x.1) x.2

variable [DecidableEq σ] [Fintype B]

theorem core_arithmetic_eq_of_inj_lem_50 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : polynomialRingsDef_610 top bot a (top β, i) = coreArithmeticDef_972 top bot a β i := by
  simp only [polynomialRingsDef_610, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (β, i)]
  · simp [coreArithmeticDef_1952]
  · rintro ⟨β', j⟩ _ coeff_ne_zero_of_val_lem
    simp only [coreArithmeticDef_1952]
    rw [ite_eq_right, ite_eq_right, mul_zero]
    · rintro ⟨h, _⟩
      exact Sum.inl_ne_inr (@hinj (.inl β) (.inr β') h)
    · rintro ⟨h, hj⟩
      have hb : β = β' := Sum.inl_injective (@hinj (.inl β) (.inl β') h)
      exact coeff_ne_zero_of_val_lem (by rw [← hb, ← hj])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem core_arithmetic_eq_of_inj_lem_70 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : polynomialRingsDef_610 top bot a (bot β, i) = coreArithmeticDef_972 top bot a β ((i : ℕ) + 1) := by
  classical
  simp only [polynomialRingsDef_610, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h_abs_hyp_36 : ∀ x : B × Fin n, coreArithmeticDef_972 top bot a x.1 x.2 * coreArithmeticDef_1952 (top x.1) (bot x.1) x.2
      (bot β, i) =
      if x.1 = β ∧ (i : ℕ) + 1 = x.2 then coreArithmeticDef_972 top bot a β ((i : ℕ) + 1) else 0 := by
    rintro ⟨β', j⟩
    simp only [coreArithmeticDef_1952]
    rw [ite_eq_right (fun h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h.1.symm))]
    by_cases h : β' = β ∧ (i : ℕ) + 1 = j
    · obtain ⟨rfl, hj⟩ := h
      simp [hj]
    · rw [ite_eq_right h, ite_eq_right, mul_zero]
      rintro ⟨hb, hj⟩
      exact h ⟨Sum.inr_injective (@hinj (.inr β') (.inr β) hb.symm), hj⟩
  simp only [h_abs_hyp_36]
  by_cases hn : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (β, ⟨(i : ℕ) + 1, hn⟩)]
    · simp
    · rintro ⟨β', j⟩ _ coeff_ne_zero_of_val_lem
      rw [ite_eq_right]
      rintro ⟨rfl, hj⟩
      exact coeff_ne_zero_of_val_lem (by rw [Prod.mk.injEq]; exact ⟨rfl, Fin.ext hj.symm⟩)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, coreArithmeticDef_972, convex_measure_eq_zero_lem_812 _ (by omega), convex_measure_eq_zero_lem_812 _ (by omega), tsub_zero]
    rintro ⟨β', j⟩ _
    rw [ite_eq_right]
    rintro ⟨_, hj⟩
    have := j.isLt
    omega

theorem core_arithmetic_eq_zero_lem_850 (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (r : σ) (hr : ∀ β, r ≠ top β ∧ r ≠ bot β)
    (i : Fin n) : polynomialRingsDef_610 top bot a (r, i) = 0 := by
  simp only [polynomialRingsDef_610, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [coreArithmeticDef_1952]
  rw [ite_eq_right (fun h => (hr x.1).1 h.1), ite_eq_right (fun h => (hr x.1).2 h.1), mul_zero]

theorem polynomial_rings_le_lem_502 {x y : Fin n → ℝ≥0} (hI : IsConvexMeasureLePred8 x y) (i : Fin n) :
    core_arithmetic_eq_of_matrix_lem_476 x i - core_arithmetic_eq_of_matrix_lem_476 y i ≤ x i ∧ x i - (core_arithmetic_eq_of_matrix_lem_476 x i - core_arithmetic_eq_of_matrix_lem_476 y i) = core_arithmetic_eq_of_matrix_lem_476 y i - core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) ∧
    core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) - core_arithmetic_eq_of_matrix_lem_476 y ((i : ℕ) + 1) ≤ y i ∧
    y i - (core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) - core_arithmetic_eq_of_matrix_lem_476 y ((i : ℕ) + 1)) = core_arithmetic_eq_of_matrix_lem_476 y i - core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) := by
  obtain ⟨h1, -, h3⟩ := hI i
  obtain ⟨h_eq_hyp_8490, -, -⟩ := hI ((i : ℕ) + 1)
  have hx := witt_subspace_le_lem_904 x i
  have hy := witt_subspace_le_lem_904 y i
  have r1 : ((core_arithmetic_eq_of_matrix_lem_476 x i - core_arithmetic_eq_of_matrix_lem_476 y i : ℝ≥0) : ℝ) = core_arithmetic_eq_of_matrix_lem_476 x i - core_arithmetic_eq_of_matrix_lem_476 y i := NNReal.coe_sub h1
  have r2 : ((core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) - core_arithmetic_eq_of_matrix_lem_476 y ((i : ℕ) + 1) : ℝ≥0) : ℝ) =
      core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) - core_arithmetic_eq_of_matrix_lem_476 y ((i : ℕ) + 1) :=
    NNReal.coe_sub h_eq_hyp_8490
  have matrix_linear_le_lem_238 : ((core_arithmetic_eq_of_matrix_lem_476 y i - core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) : ℝ≥0) : ℝ) = core_arithmetic_eq_of_matrix_lem_476 y i - core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) :=
      NNReal.coe_sub h3
  have hx' : (core_arithmetic_eq_of_matrix_lem_476 x i : ℝ) = x i + core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) := by rw [hx, NNReal.coe_add]
  have hy' : (core_arithmetic_eq_of_matrix_lem_476 y i : ℝ) = y i + core_arithmetic_eq_of_matrix_lem_476 y ((i : ℕ) + 1) := by rw [hy, NNReal.coe_add]
  have h_eq_hyp_9622 : (core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) : ℝ) ≤ core_arithmetic_eq_of_matrix_lem_476 y i := NNReal.coe_le_coe.mpr h3
  have h_step_hyp_18510 : (core_arithmetic_eq_of_matrix_lem_476 y ((i : ℕ) + 1) : ℝ) ≤ core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) := NNReal.coe_le_coe.mpr h_eq_hyp_8490
  have l1 : core_arithmetic_eq_of_matrix_lem_476 x i - core_arithmetic_eq_of_matrix_lem_476 y i ≤ x i := by
    rw [← NNReal.coe_le_coe, r1]; linarith
  have core_arithmetic_le_lem_1308 : core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) - core_arithmetic_eq_of_matrix_lem_476 y ((i : ℕ) + 1) ≤ y i := by
    rw [← NNReal.coe_le_coe, r2]; linarith
  refine ⟨l1, ?_, core_arithmetic_le_lem_1308, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_sub l1, r1, matrix_linear_le_lem_238]; linarith
  · apply NNReal.eq
    rw [NNReal.coe_sub core_arithmetic_le_lem_1308, r2, matrix_linear_le_lem_238]; linarith

theorem core_arithmetic_le_of_inj_lem_2 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, IsConvexMeasureLePred8 (fun i => a (top β, i)) fun i => a (bot β, i)) : polynomialRingsDef_610 top bot a ≤ a := by
  rintro ⟨r, i⟩
  by_cases h : ∃ β, r = top β ∨ r = bot β
  · obtain ⟨β, rfl | rfl⟩ := h
    · rw [core_arithmetic_eq_of_inj_lem_50 top bot hinj]
      exact (polynomial_rings_le_lem_502 (hI β) i).1
    · rw [core_arithmetic_eq_of_inj_lem_70 top bot hinj]
      exact (polynomial_rings_le_lem_502 (hI β) i).2.2.1
  · push Not at h
    rw [core_arithmetic_eq_zero_lem_850 top bot a r h]
    simp

theorem core_arithmetic_eq_of_inj_lem_52 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, IsConvexMeasureLePred8 (fun i => a (top β, i)) fun i => a (bot β, i)) (β : B) (i : Fin n) :
    (a - polynomialRingsDef_610 top bot a) (top β, i) = (a - polynomialRingsDef_610 top bot a) (bot β, i) := by
  rw [Pi.sub_apply, Pi.sub_apply, core_arithmetic_eq_of_inj_lem_50 top bot hinj, core_arithmetic_eq_of_inj_lem_70 top bot hinj]
  exact (polynomial_rings_le_lem_502 (hI β) i).2.1.trans (polynomial_rings_le_lem_502 (hI β) i).2.2.2.symm

end CoreArithmeticNs2086

open CoreArithmeticNs2086

theorem core_arithmetic_exists_lem_1326 : CoreArithmeticNs2086 := by
  intro h_step_hyp_45620 h_le_hyp_1532 h_step_hyp_29370 h_step_hyp_42394 h_step_hyp_18454 h_step_hyp_3012 h_step_hyp_54214 h_step_hyp_30600 h_ne_zero_hyp_354 p _ _ W n ζ ξ κ hn hp2 h_step_hyp_10822 h_step_hyp_61142 h_le_hyp_5486 h_step_hyp_46990 h_step_hyp_45492
  refine h_step_hyp_45620 p W n ξ κ ζ h_step_hyp_46990 (h_le_hyp_1532 p W n ξ κ ζ h_step_hyp_46990 ?_)
  intro A σ B _ _ _ _ _ Z w a top bot k N s hU hF hinj hI hN hs
  classical
  have matrix_linear_le_lem_796 : ∀ x : B × Fin n, ∃ c, MatrixZmodStruct2 ξ κ Z w top bot N s a
      (coreArithmeticDef_972 top bot a x.1 x.2 • coreArithmeticDef_1952 (top x.1) (bot x.1) x.2) c := by
    rintro ⟨β, j⟩
    have coeff_ne_zero_of_val_lem : top β ≠ bot β := fun h => Sum.inl_ne_inr (@hinj (.inl β) (.inr β) h)
    obtain ⟨c, hc⟩ := h_step_hyp_54214 h_ne_zero_hyp_354 p W n ζ ξ κ hn hp2 h_step_hyp_10822 h_step_hyp_61142 h_le_hyp_5486 h_step_hyp_46990
      (h_step_hyp_3012 h_ne_zero_hyp_354 h_step_hyp_30600 p W n ζ ξ κ hn hp2 h_step_hyp_10822 h_step_hyp_61142 h_le_hyp_5486 h_step_hyp_46990 h_step_hyp_45492) Z w (top β) (bot β) j
      (insert ((s.coeff 0 : MatrixLinearNs370.AlgClosureLoc6 p))
          (Finset.univ.image fun v => ((N v : WittSubspaceNs46 p).coeff 0 : MatrixLinearNs370.AlgClosureLoc6 p)))
      coeff_ne_zero_of_val_lem hU hF
    exact ⟨_, h_step_hyp_18454 p W n ξ κ ζ h_step_hyp_46990 Z w top bot k N s a β j _ c hU hF hinj hI hc⟩
  choose c hc using matrix_linear_le_lem_796
  have hsum : ∀ S : Finset (B × Fin n), ∃ d, MatrixZmodStruct2 ξ κ Z w top bot N s a
      (∑ x ∈ S, coreArithmeticDef_972 top bot a x.1 x.2 • coreArithmeticDef_1952 (top x.1) (bot x.1) x.2 +
          (a - polynomialRingsDef_610 top bot a)) d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, zero_add]
      exact ⟨_, h_step_hyp_42394 p W n ξ κ ζ h_step_hyp_46990 Z w top bot k N s a _ hU hF hinj
          (core_arithmetic_eq_of_inj_lem_52 top bot hinj a hI)⟩
    | insert x S hx ih =>
      obtain ⟨d, hd⟩ := ih
      rw [Finset.sum_insert hx, add_assoc]
      exact ⟨_, h_step_hyp_29370 p W n ξ κ ζ h_step_hyp_46990 Z w top bot k N s a _ _ _ _ hU hF hinj hN (hc x) hd⟩
  obtain ⟨d, hd⟩ := hsum Finset.univ
  rw [← polynomialRingsDef_610, add_tsub_cancel_of_le (core_arithmetic_le_of_inj_lem_2 top bot hinj a hI)] at hd
  exact ⟨d, hd⟩

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

namespace WittSubspaceNs176

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem witt_subspace_prop_of_matrix_lem_24 {A : Type} (t : WittSubspaceNs46 p) {w : Matrix Bool A (WittSubspaceNs46 p)} (hw : IsFrame w) :
    IsFrame (matrixMatrixDef_24 t w) := by
  unfold IsFrame at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ α l, (matrixMatrixDef_24 t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
    intro α l
    cases α <;> simp [matrixMatrixDef_24, matrixMatrixDef_234, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
  have IsSubmoduleMatrixMatrixIffPred := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have hl := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row] at hl ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hl ⊢
    linear_combination hl)
  intro α
  have h0 := IsSubmoduleMatrixMatrixIffPred false
  have h1 := IsSubmoduleMatrixMatrixIffPred true
  cases α
  · simpa using h0
  · simp only [↓reduceIte] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0, zero_mul, add_zero] at h1
    exact h1

theorem witt_subspace_le_lem_638 {n : ℕ} (j : Fin n) (l : ℕ) :
    core_arithmetic_eq_of_matrix_lem_476 (fun i => wittSubspaceDef_758 j (false, i)) l = if l ≤ (j : ℕ) then 1 else 0 := by
  unfold core_arithmetic_eq_of_matrix_lem_476 wittSubspaceDef_758
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

theorem witt_subspace_le_lem_524 {n : ℕ} (j : Fin n) (l : ℕ) :
    core_arithmetic_eq_of_matrix_lem_476 (fun i => wittSubspaceDef_758 j (true, i)) l = if l + 1 ≤ (j : ℕ) then 1 else 0 := by
  unfold core_arithmetic_eq_of_matrix_lem_476 wittSubspaceDef_758
  simp only [↓reduceIte]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
    simp [hj]
  · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
    · simp only [show (i₀ : ℕ) = (j : ℕ) - 1 from rfl]
      split_ifs <;> first | rfl | omega
    · have coeff_ne_zero_of_val_lem : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
      simp [coeff_ne_zero_of_val_lem]

theorem witt_subspace_eq_lem_1444 {n : ℕ} (j : Fin n) :
    IsConvexMeasureLePred8 (fun i => wittSubspaceDef_758 j (false, i)) fun i => wittSubspaceDef_758 j (true, i) := by
  intro l
  rw [witt_subspace_le_lem_638, witt_subspace_le_lem_638, witt_subspace_le_lem_524]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp

theorem witt_subspace_eq_lem_2442 {n : ℕ} (j : Fin n) (κ : ℝ) :
    Heights.mass_2 n κ (fun i => wittSubspaceDef_758 j (false, i)) - Heights.mass_2 n κ
        (fun i => wittSubspaceDef_758 j (true, i)) = κ := by
  have hX : Heights.mass_2 n κ (fun i => wittSubspaceDef_758 j (false, i)) = ((j : ℕ) + 1) * κ := by
    unfold Heights.mass_2 wittSubspaceDef_758
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hY : Heights.mass_2 n κ (fun i => wittSubspaceDef_758 j (true, i)) = (j : ℕ) * κ := by
    unfold Heights.mass_2 wittSubspaceDef_758
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
      simp [hj]
    · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
      · have e : (i₀ : ℕ) + 1 = j := by simp only [i₀]; omega
        simp only [e, ↓reduceIte, NNReal.coe_one, one_mul]
        rw [← e]; push_cast; ring
      · have coeff_ne_zero_of_val_lem : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
        simp [coeff_ne_zero_of_val_lem]
  rw [hX, hY]; ring

theorem witt_subspace_eq_of_matrix_zmod_lem_2 {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n}
    {ξ : MatrixZmodStruct10 W n} {κ : ℝ}
    (hR : MatrixSumZmodStruct8 ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ n))
    {w w' : Matrix Bool A (WittSubspaceNs46 p)} (j : Fin n) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (hw : IsFrame w)
    (hw' : IsFrame w') :
    norm_integral_eq_of_measurable_lem (ξ Z w (wittSubspaceDef_758 j)) = norm_integral_eq_of_measurable_lem (ξ Z w' (wittSubspaceDef_758 j)) := by
  have h := hR.gram Z w (wittSubspaceDef_758 j) (wittSubspaceDef_758 j) IsConvexMeasureExistsPred82 hw
  have h' := hR.gram Z w' (wittSubspaceDef_758 j) (wittSubspaceDef_758 j) IsConvexMeasureExistsPred82 hw'
  rw [CoreArithmeticNs2318.convex_measure_eq_zero_lem_266] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (CoreArithmeticNs2318.convex_measure_eq_zero_lem_728 _) (CoreArithmeticNs2318.convex_measure_eq_zero_lem_728 _) two_ne_zero).1 h

theorem witt_subspace_eq_lem_1684 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * norm_integral_eq_of_measurable_lem x := by
  have h := CoreArithmeticNs3666.abs_eq_fld c 1 x
  rw [one_smul] at h
  rw [h, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end WittSubspaceNs176

open WittSubspaceNs176 in
theorem inj_eq_lem_124 : WittSubspaceNs176 := by
  intro p _ _ W n ζ ξ κ hR hC A _ _ Z w j k N c s IsConvexMeasureExistsPred82 hw hN hs hc
  have inj : Function.Injective (Sum.elim (fun _ : Unit => false) fun _ : Unit => true) := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all
  have law := hC Z w (wittSubspaceDef_758 j) (fun _ : Unit => false) (fun _ => true) k N
    (fun v => c v • ξ Z (matrixMatrixDef_24 (N v : WittSubspaceNs46 p) w) (wittSubspaceDef_758 j)) s IsConvexMeasureExistsPred82 hw inj
    (fun _ => witt_subspace_eq_lem_1444 j) hN hs
  have core_arithmetic_eq_lem_8050 : ∀ t : WittSubspaceNs46 p, norm_integral_eq_of_measurable_lem (ξ Z (matrixMatrixDef_24 t w) (wittSubspaceDef_758 j)) =
      norm_integral_eq_of_measurable_lem (ξ Z w (wittSubspaceDef_758 j)) :=
    fun t => witt_subspace_eq_of_matrix_zmod_lem_2 hR Z j IsConvexMeasureExistsPred82 (witt_subspace_prop_of_matrix_lem_24 t hw) hw
  refine le_trans (le_of_eq ?_) law
  simp only [Fintype.sum_unique, witt_subspace_eq_lem_2442]
  change _ = ∑ v, norm_integral_eq_of_measurable_lem (ξ Z w (wittSubspaceDef_758 j)) * (norm_integral_eq_of_measurable_lem (ξ Z w (wittSubspaceDef_758 j)) -
    dist (c v • ξ Z (matrixMatrixDef_24 (N v : WittSubspaceNs46 p) w) (wittSubspaceDef_758 j))
        (ξ Z (matrixMatrixDef_24 (N v : WittSubspaceNs46 p) w) (wittSubspaceDef_758 j))) - κ
  simp only [witt_subspace_eq_lem_1684 (hc _), core_arithmetic_eq_lem_8050, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430

end

end

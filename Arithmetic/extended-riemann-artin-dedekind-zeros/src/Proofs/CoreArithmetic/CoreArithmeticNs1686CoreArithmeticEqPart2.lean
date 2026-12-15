module

public import Proofs.ConvexMeasure.MatrixLinearNs1650PolynomialRings1108Part2
public import Proofs.MatrixLinear.CoreArithmeticNs1686MatrixLinearEqPart2
import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearEqPart3

@[expose] public section

open Filter
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs1686
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ) {ι : Type}
  {a b c d i D : ℕ} {k : ℕ →₀ ℤ} {N : CoreArithmeticNs3798 p m} {s q : ZMod (p ^ (m + 1))}

theorem core_arithmetic_eq_lem_402 {n : ConvexMeasureCellNs8 Ω} {y : Ω.F} (h : n.WittSubspacePointsNs4 y) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) :
    convexMeasureDef_274 (n.tor p D t) • y = y :=
  convex_measure_eq_lem_7458 fun a => ConvexMeasureCellNs8.convex_measure_iff_lem_206 (h a) _
theorem core_arithmetic_eq_lem_5246 {n : ConvexMeasureCellNs8 Ω} {y : Ω.F} (h : n.WittSubspacePointsNs4 y) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) :
    convexMeasureDef_274 (n.tor p D t)⁻¹ • y = y := by
  rw [← map_inv]
  exact core_arithmetic_eq_lem_402 h D t⁻¹
theorem core_arithmetic_eq_lem_9496 (g : MatrixLinearNs806 p m) (n : ConvexMeasureCellNs8 Ω) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) (y : Ω.F) :
    X.a g • convexMeasureDef_274 (n.tor p D t)⁻¹ • y = convexMeasureDef_274 ((X.coreArithmeticDef_2050 g n).tor p D t)⁻¹ • X.a g • y := by
  simp only [← map_inv, ← mul_smul, X.matrix_linear_eq_lem_6324]
theorem core_arithmetic_eq_lem_16206 {g : MatrixLinearNs806 p m} (h : MatrixLinearNs614 g k k) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) (y : Ω.F) :
    X.a g • convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 k).tor p D t)⁻¹ • y = convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 k).tor p D t)⁻¹ • X.a g • y := by
  rw [core_arithmetic_eq_lem_9496, X.sum_mem_lem_1464 h]
theorem core_arithmetic_eq_lem_24914 {g g' : MatrixLinearNs806 p m} (h : MatrixLinearNs614 g k k) (h' : MatrixLinearNs614 g' k k) : MatrixLinearNs614 (g * g') k k :=
  fun w => by rw [submodule_eq_lem_418, h' w, h w]
abbrev IsCoreArithmeticEqPred2 (a c : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single c 1

theorem core_arithmetic_ne_lem_202 (h : WittSubspaceNs66 a b c d) : MatrixLinearNs614 (zmodDef_138 q a b c d) (IsCoreArithmeticEqPred2 a c) (IsCoreArithmeticEqPred2 a c) :=
  core_arithmetic_eq_lem_24914 (submodule_abs_zmod_eq_lem (by simp [Finsupp.single_apply, h.ac, h.ac.symm]) q)
    (submodule_abs_zmod_eq_lem (by simp [Finsupp.single_apply, h.matrixLinearDef_184, h.complexAnalyticDef_134.symm, h.ad, h.cd]) q)
private theorem core_arithmetic_eq_lem_23840 (h : WittSubspaceNs66 a b c d) :
    (convexMeasureDef_476 a (convexMeasureDef_40 b) * convexMeasureDef_476 c (convexMeasureDef_40 d) : MatrixLinearNs806 p m) = convexMeasureDef_476 c (convexMeasureDef_40 d) * convexMeasureDef_476 a (convexMeasureDef_40 b) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [matrix_linear_eq_lem_154, matrix_linear_eq_lem_12624, Finsupp.erase_single_ne h.matrixLinearDef_184, Finsupp.erase_single_ne h.cd,
    Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.single_apply, h.ad.symm, h.complexAnalyticDef_134, if_false, smul_eq_mul, mul_zero,
    add_zero]
  abel

theorem core_arithmetic_eq_lem_12982 (h : a ≠ b) (hs : IsUnit s) : X.MatrixLinearNs1816 (Finsupp.single a 1) (absDef_232 i a b s) := by
  obtain ⟨c, d, f⟩ := zmod_exists_lem h
  have fg := matrix_linear_eq_zero_of_zmod_lem_16 0 c d s
  have h1 := ((((MatrixLinearNs850.MatrixLinearNs1816.matrix_linear_eq_lem_820 (X := X) (.inl fg) (matrix_linear_eq_lem_9184 (zmod_le_lem_46 f.ac f.ad))).add
    (X.convex_measure_prop_of_zmod_lem_312 f.cd hs)).map (core_arithmetic_ne_lem_202 (q := p ^ i) f) (.inl fg)).proj (fg.map _) c).proj
      ((fg.map _).map _) d
  erw [zmod_eq_lem_908 f] at h1
  rwa [IsCoreArithmeticEqPred2, Finsupp.erase_add, Finsupp.erase_add, Finsupp.erase_single_ne f.ac.symm,
    Finsupp.erase_single, Finsupp.erase_zero, add_zero, Finsupp.erase_single_ne f.ad.symm] at h1
def coreArithmeticDef_1746 (a c : ℕ) (N : CoreArithmeticNs3798 p m) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) : Ω.F :=
  convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (IsCoreArithmeticEqPred2 a c)).tor p D t)⁻¹ • X.ζ N

theorem core_arithmetic_eq_lem_9456 (h : WittSubspaceNs66 a b c d) (hs : IsUnit s) (t : ι → (AlgClosureLoc6 p)ˣ) :
    CoreArithmeticNs1194 p (fun D x => coreArithmeticDef_1746 X a c (absDef_232 i a b s) D (t x)) fun D x => X.polynomialRingsDef_1108 i a b s D (t x) := by
  have e := matrix_linear_eq_lem_9184 (zmod_le_lem_46 (i := i) (s := s) h.ac.symm h.complexAnalyticDef_134.symm)
  refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D x => ?_).trans ((MatrixLinearNs850.matrix_linear_eq_lem_13180 ((core_arithmetic_eq_lem_12982 X h.matrixLinearDef_184 hs).lin_indep_exists_lem ι)
    ((MatrixLinearNs850.MatrixLinearNs1816.matrix_linear_eq_lem_820 (.inl (matrix_linear_eq_zero_of_zmod_lem_16 i a b s)) e).lin_indep_exists_lem ι) fun x => (t x)⁻¹).trans
      (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D x => ?_))
  · simp only [coreArithmeticDef_1746, map_inv]
  · rw [map_mul, mul_smul, core_arithmetic_eq_lem_402 (X.sum_mem_lem_1840 (.inl (matrix_linear_eq_zero_of_zmod_lem_16 i a b s)) e)]
    simp only [MatrixLinearNs850.polynomialRingsDef_1108, MatrixLinearNs850.matrixLinearDef_216, map_inv]
theorem core_arithmetic_eq_lem_18766 (h : WittSubspaceNs66 a b c d) (t : (AlgClosureLoc6 p)ˣ) :
    X.a (convexMeasureDef_476 a (convexMeasureDef_40 b) * convexMeasureDef_476 c (convexMeasureDef_40 d)) • X.polynomialRingsDef_1108 i a b s D t =
      X.a (convexMeasureDef_476 a (convexMeasureDef_40 b)) • X.polynomialRingsDef_1108 i a b s D t := by
  have g := submodule_abs_zmod_eq_lem (a := c) (b := d) (k := Finsupp.single a 1)
    (by simp [Finsupp.single_apply, h.ac, h.ad]) (1 : ZMod (p ^ (m + 1)))
  rw [one_smul] at g
  rw [map_mul, mul_smul, MatrixLinearNs850.polynomialRingsDef_1108, MatrixLinearNs850.matrixLinearDef_216, core_arithmetic_eq_lem_16206 X g, X.matrix_linear_eq_lem_3236 _ (.inl (matrix_linear_eq_zero_of_zmod_lem_16 _ _ _ _)),
    matrix_linear_eq_lem_7960 _ (zmod_le_lem_46 h.ac.symm h.complexAnalyticDef_134.symm)]
abbrev ConvexMeasureNs564 (p : ℕ) [Fact p.Prime] : Type := {q : (AlgClosureLoc6 p)ˣ × (AlgClosureLoc6 p)ˣ // (q.1 : AlgClosureLoc6 p) + q.2 = 1}

theorem core_arithmetic_eq_lem_17168 (h : WittSubspaceNs66 a b c d) : CoreArithmeticNs1194 p (ι := ConvexMeasureNs564 p)
    (fun D x => X.a (convexMeasureDef_476 a (convexMeasureDef_40 b) * convexMeasureDef_476 c (convexMeasureDef_40 d)) •
      coreArithmeticDef_1746 X a c (matrix_linear_eq_lem_120 (zmodDef_138 q a b c d) (absDef_232 0 c d (-1))) D x.1.1)
    fun D x => coreArithmeticDef_1746 X a c (matrix_linear_eq_lem_120 (zmodDef_138 q a b c d) (absDef_232 0 c d 1)) D x.1.2 := by
  have prod_eq_of_matrix_sum_lem : ∀ N D t, coreArithmeticDef_1746 X c a N D t = coreArithmeticDef_1746 X a c N D t := fun _ _ _ => by
    simp only [coreArithmeticDef_1746, IsCoreArithmeticEqPred2, add_comm]
  have e := fun (s : ZMod (p ^ (m + 1))) (hs : IsUnit s) (t : ConvexMeasureNs564 p → (AlgClosureLoc6 p)ˣ) =>
    (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D x => prod_eq_of_matrix_sum_lem _ _ _).symm.trans (core_arithmetic_eq_lem_9456 X (i := 0) h.symm hs t)
  have r := ((e _ isUnit_one.neg fun x => x.1.1).smul fun _ _ =>
      X.a (convexMeasureDef_476 a (convexMeasureDef_40 b) * convexMeasureDef_476 c (convexMeasureDef_40 d))).trans ((CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D x => by
        rw [core_arithmetic_eq_lem_23840 h]; exact core_arithmetic_eq_lem_18766 X h.symm _).trans
          ((X.convex_measure_eq_lem_1514 h.cd).trans (e _ isUnit_one fun x => x.1.2).symm))
  refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D x => ?_).trans ((r.smul fun _ _ => X.a (zmodDef_138 q a b c d)).trans
    (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D x => ?_))
  rw [← mul_smul, ← map_mul, ← matrix_linear_eq_lem_3150 h, map_mul _ _ (zmodDef_138 q a b c d), mul_smul]
  all_goals simp only [coreArithmeticDef_1746, core_arithmetic_eq_lem_16206 X (core_arithmetic_ne_lem_202 h), X.matrix_linear_eq_lem_3236 _ (.inl (matrix_linear_eq_zero_of_zmod_lem_16 _ _ _ _))]
theorem zmod_eq_lem_24 (h : WittSubspaceNs66 a b c d) (hi : i ≤ m) (t : (AlgClosureLoc6 p)ˣ) :
    coreArithmeticDef_1746 X a c (matrix_linear_eq_lem_120 (zmodDef_138 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (absDef_232 0 c d s)) D t ⊞₂
        X.ζ (mvpoly_poly_coeff_ne_zero_lem 1 c d) =
      coreArithmeticDef_1746 X a c (absDef_232 i a b s) D t ⊞₂ X.ζ (mvpoly_poly_coeff_ne_zero_lem (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (mvpoly_poly_coeff_ne_zero_lem 1 c d) := by
  have fg := matrix_linear_eq_zero_of_zmod_lem_16 i a b s
  have e := X.witt_subspace_eq_of_mvpoly_poly_lem_350.mod (absDef_232 i a b s ⊔ mvpoly_poly_coeff_ne_zero_lem (p ^ (m + 1 - i)) c d) (mvpoly_poly_coeff_ne_zero_lem 1 c d) (.inl (fg.sup matrix_linear_eq_lem_12768))
    (.inl matrix_linear_eq_lem_12768)
  rw [sup_assoc, sup_eq_right.2 submodule_iff_lem_202, matrix_linear_eq_lem_9570 h, X.witt_subspace_eq_lem_1744 (.inl fg) (.inl matrix_linear_eq_lem_12768)
    ((submodule_eq_lem_130 h.cd).disjoint.symm.mono (le_inf (zmod_le_lem_46 h.ac.symm h.complexAnalyticDef_134.symm)
      (zmod_le_lem_46 h.ad.symm h.IsMvpolyPolyCardExistsPred10.symm)) (submodule_iff_lem_202 (q := p ^ (m + 1 - i))))] at e
  have e' := X.witt_subspace_eq_of_mvpoly_poly_lem_350.mod (matrix_linear_eq_lem_120 (zmodDef_138 (p ^ i) a b c d) (absDef_232 0 c d s)) (mvpoly_poly_coeff_ne_zero_lem 1 c d)
    (.inl ((matrix_linear_eq_zero_of_zmod_lem_16 0 c d s).map _)) (.inl matrix_linear_eq_lem_12768)
  rw [zmod_eq_lem_1156 h, zmod_eq_lem_546 h hi] at e'
  have := congrArg (convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (IsCoreArithmeticEqPred2 a c)).tor p D t)⁻¹ • ·) (e'.trans e.symm)
  simpa only [coreArithmeticDef_1746, ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, core_arithmetic_eq_lem_5246 (X.sum_mem_lem_1840 (.inl matrix_linear_eq_lem_12768) (matrix_linear_ne_lem_16 _))] using this
theorem core_arithmetic_le_lem_920 (h : WittSubspaceNs66 a b c d) :
    X.a (convexMeasureDef_476 a (convexMeasureDef_40 b) * convexMeasureDef_476 c (convexMeasureDef_40 d)) • X.ζ (mvpoly_poly_coeff_ne_zero_lem q c d) = X.ζ (mvpoly_poly_coeff_ne_zero_lem q c d) := by
  rw [X.matrix_linear_eq_lem_3236 _ (.inl matrix_linear_eq_lem_12768), submodule_eq_lem_418, matrix_linear_eq_lem_3116 h.cd, matrix_linear_eq_lem_7960 _ (zmod_iff_lem_26 h.ac h.ad)]
theorem core_arithmetic_eq_lem_14888 (h : WittSubspaceNs66 a b c d) (hi : i ≤ m) : CoreArithmeticNs1194 p (ι := ConvexMeasureNs564 p)
    (fun D x => X.a (convexMeasureDef_476 a (convexMeasureDef_40 b)) • X.polynomialRingsDef_1108 i a b (-1) D x.1.1 ⊞₂
      X.ζ (mvpoly_poly_coeff_ne_zero_lem (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (mvpoly_poly_coeff_ne_zero_lem 1 c d))
    fun D x => X.polynomialRingsDef_1108 i a b 1 D x.1.2 ⊞₂ X.ζ (mvpoly_poly_coeff_ne_zero_lem (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (mvpoly_poly_coeff_ne_zero_lem 1 c d) := by
  have z := fun q => CoreArithmeticNs1194.core_arithmetic_eq_lem_114 (p := p) fun _ (_ : ConvexMeasureNs564 p) => X.ζ (mvpoly_poly_coeff_ne_zero_lem q c d)
  have s₁ := ((core_arithmetic_eq_lem_9456 X (i := i) h isUnit_one.neg fun x : ConvexMeasureNs564 p => x.1.1).smul fun _ _ =>
    X.a (convexMeasureDef_476 a (convexMeasureDef_40 b) * convexMeasureDef_476 c (convexMeasureDef_40 d))).symm.box (z (p ^ (m + 1 - i))) |>.box (z 1)
  have s₂ := (core_arithmetic_eq_lem_9456 X (i := i) h isUnit_one fun x : ConvexMeasureNs564 p => x.1.2).box (z (p ^ (m + 1 - i)))
    |>.box (z 1)
  refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D x => ?_).trans (s₁.trans ((CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D x => ?_).trans
    (((core_arithmetic_eq_lem_17168 X (q := p ^ i) h).box (z 1)).trans
      ((CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D x => zmod_eq_lem_24 X h hi _).trans s₂))))
  · rw [core_arithmetic_eq_lem_18766 X h]
  · have e := congrArg (X.a (convexMeasureDef_476 a (convexMeasureDef_40 b) * convexMeasureDef_476 c (convexMeasureDef_40 d)) • ·)
      (zmod_eq_lem_24 X h hi (s := -1) (D := D) x.1.1)
    simp only [ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, core_arithmetic_le_lem_920 X h] at e
    exact e.symm
def CoreArithmeticNs1808 (a c d : ℕ) (x : Ω.F) : Prop := ∃ (A B : CoreArithmeticNs3798 p m) (n : ConvexMeasureCellNs8 Ω) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ),
  (A.FG ∧ A ≤ hyp 1 c ⊓ hyp 1 d) ∧ (B.FG ∧ B ≤ hyp 1 c ⊓ hyp 1 d) ∧ n.up = X.ζ A ∧
    n.deriv_norm_integral_le_lem_2 = X.ζ (hyp 1 a) ∧
    x = convexMeasureDef_274 (n.tor p D t)⁻¹ • X.ζ B

theorem core_arithmetic_eq_lem_12944 (h : WittSubspaceNs66 a b c d) (t : (AlgClosureLoc6 p)ˣ) : CoreArithmeticNs1808 X a c d (X.polynomialRingsDef_1108 i a b s D t) :=
  ⟨_, _, X.matrixLinearDef_216 a, D, t, ⟨submodule_zmod_eq_lem_32 _, le_inf (submodule_ne_lem (by simp [h.ac])) (submodule_ne_lem (by simp [h.ad]))⟩,
    ⟨matrix_linear_eq_zero_of_zmod_lem_16 i a b s, le_inf (zmod_le_lem_46 h.ac.symm h.complexAnalyticDef_134.symm) (zmod_le_lem_46 h.ad.symm h.IsMvpolyPolyCardExistsPred10.symm)⟩,
    X.matrix_linear_eq_lem_11110 a, X.matrix_linear_mem_lem_578 a, rfl⟩
theorem core_arithmetic_eq_lem_10664 (h : WittSubspaceNs66 a b c d) (t : (AlgClosureLoc6 p)ˣ) :
    CoreArithmeticNs1808 X a c d (X.a (convexMeasureDef_476 a (convexMeasureDef_40 b)) • X.polynomialRingsDef_1108 i a b s D t) := by
  have hm : matrix_linear_eq_lem_120 (convexMeasureDef_476 a (convexMeasureDef_40 b)) (absDef_232 i a b s) = absDef_232 i a b (s + 1) := by
    simpa using matrix_linear_eq_of_zmod_lem_68 (i := i) h.matrixLinearDef_184 s 1
  refine ⟨matrix_linear_eq_lem_120 (convexMeasureDef_476 a (convexMeasureDef_40 b)) (coreArithmeticDef_62 (convexMeasureDef_40 a)), absDef_232 i a b (s + 1), X.coreArithmeticDef_2050 (convexMeasureDef_476 a (convexMeasureDef_40 b)) (X.matrixLinearDef_216 a), D, t,
    ⟨(submodule_zmod_eq_lem_32 _).map _, ?_⟩, ⟨matrix_linear_eq_zero_of_zmod_lem_16 _ _ _ _, le_inf (zmod_le_lem_46 h.ac.symm h.complexAnalyticDef_134.symm)
      (zmod_le_lem_46 h.ad.symm h.IsMvpolyPolyCardExistsPred10.symm)⟩, ?_, ?_, ?_⟩
  · rw [submodule_eq_lem_302]
    exact le_inf (submodule_ne_lem (by simp [matrix_linear_eq_lem_12624, Finsupp.erase_apply, h.ac, h.ac.symm, h.complexAnalyticDef_134]))
      (submodule_ne_lem (by simp [matrix_linear_eq_lem_12624, Finsupp.erase_apply, h.ad, h.ad.symm, h.IsMvpolyPolyCardExistsPred10]))
  · change X.act.convexMeasureDef_370 _ (X.matrixLinearDef_216 a).up = _
    rw [X.matrix_linear_eq_lem_11110, X.zmod_eq_lem_226 _ _ (.inl (submodule_zmod_eq_lem_32 _))]
  · change X.act.convexMeasureDef_370 _ (X.matrixLinearDef_216 a).deriv_norm_integral_le_lem_2 = _
    rw [X.matrix_linear_mem_lem_578, X.zmod_eq_lem_226 _ _ (.inr (submodule_eq_lem_464 1 a)), matrix_linear_eq_lem_7960 _ le_rfl]
  · rw [MatrixLinearNs850.polynomialRingsDef_1108, core_arithmetic_eq_lem_9496, X.matrix_linear_eq_lem_3236 _ (.inl (matrix_linear_eq_zero_of_zmod_lem_16 _ _ _ _)), hm]
variable {X} {x : Ω.F}

theorem core_arithmetic_eq_lem_10762 : MatrixLinearNs1254 (hyp 1 c ⊓ hyp 1 d : CoreArithmeticNs3798 p m) :=
  (submodule_eq_lem_464 1 c).and (submodule_eq_lem_464 1 d)
theorem CoreArithmeticNs1808.polynomial_rings_prop_lem_2038 (h : WittSubspaceNs66 a b c d) (hx : CoreArithmeticNs1808 X a c d x) :
    (X.prod_mem_of_submodule_lem_12 matrix_linear_eq_lem_12768 core_arithmetic_eq_lem_10762 (submodule_eq_lem_130 h.cd)).WittSubspacePointsNs4 x := by
  obtain ⟨A, B, n, D, t, ⟨hA, hA'⟩, ⟨hB, hB'⟩, up, deriv_norm_integral_le_lem_2, rfl⟩ := hx
  have k := fun N hN e =>
    X.witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722.matrix_linear_prop_lem_2440 (matrix_linear_eq_lem_12768 (q := 1)) core_arithmetic_eq_lem_10762 (submodule_eq_lem_130 h.cd) (N := N) hN (.inr e)
  refine ConvexMeasureCellNs8.ConvexMeasureCellNs6.polynomial_rings_prop_lem_2038 (ConvexMeasureCellNs8.ConvexMeasureCellNs6.core_arithmetic_eq_lem_90 (ConvexMeasureCellNs8.convex_measure_eq_lem_7444 (m := n) ?_ ?_ _)) (k _ (.inl hB) hB')
  · rw [up]
    exact k _ (.inl hA) hA'
  · rw [deriv_norm_integral_le_lem_2]
    exact X.witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722.matrix_linear_prop_lem_216 matrix_linear_eq_lem_12768 core_arithmetic_eq_lem_10762 (submodule_eq_lem_130 h.cd) (.inr (submodule_eq_lem_464 1 a))
      (.inl (zmod_iff_lem_26 h.ac h.ad))
theorem CoreArithmeticNs1808.over (h : WittSubspaceNs66 a b c d) (hx : CoreArithmeticNs1808 X a c d x) :
    ∀ l ∈ ({c, d} : Finset ℕ), X.Over {N | MatrixLinearNs2552 1 l N} x := by
  obtain ⟨A, B, n, D, t, ⟨hA, hA'⟩, ⟨hB, hB'⟩, up, deriv_norm_integral_le_lem_2, rfl⟩ := hx
  intro l hl
  have hl' : hyp 1 c ⊓ hyp 1 d ≤ (hyp 1 l : CoreArithmeticNs3798 p m) ∧ l ≠ a := by
    simp at hl
    rcases hl with rfl | rfl <;> simp [h.ac.symm, h.ad.symm]
  refine MatrixLinearNs850.Over.tensor_liouville_prop_lem_2 (MatrixLinearNs850.MatrixLinearNs2312.core_arithmetic_eq_lem_90 (MatrixLinearNs850.MatrixLinearNs2312.polynomial_rings_eq_lem_74 (N := n) ?_ ?_ _))
    (MatrixLinearNs850.Over.zeta (.inl ⟨hB, hB'.trans hl'.1⟩))
  · rw [up]
    exact MatrixLinearNs850.Over.zeta (.inl ⟨hA, hA'.trans hl'.1⟩)
  · rw [deriv_norm_integral_le_lem_2]
    exact MatrixLinearNs850.Over.zeta (.inr ⟨submodule_eq_lem_464 1 a, (zmod_iff_lem_72 (v := convexMeasureDef_40 l)).2 (by simp [hl'.2])⟩)
theorem core_arithmetic_prop_lem_3894 (h : WittSubspaceNs66 a b c d) (hi : i ≤ m) {x y : ℕ → ι → Ω.F}
    (hx : ∀ D l, CoreArithmeticNs1808 X a c d (x D l))
    (hy : ∀ D l, CoreArithmeticNs1808 X a c d (y D l))
    (r : CoreArithmeticNs1194 p (fun D l => x D l ⊞₂ X.ζ (mvpoly_poly_coeff_ne_zero_lem (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (mvpoly_poly_coeff_ne_zero_lem 1 c d))
      fun D l => y D l ⊞₂ X.ζ (mvpoly_poly_coeff_ne_zero_lem (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (mvpoly_poly_coeff_ne_zero_lem 1 c d)) : CoreArithmeticNs1194 p x y := by
  have o := X.matrix_linear_eq_lem_7534 matrix_linear_eq_lem_12768 core_arithmetic_eq_lem_10762 (submodule_eq_lem_130 h.cd)
  have k := X.witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722.matrix_linear_prop_lem_2440 matrix_linear_eq_lem_12768 core_arithmetic_eq_lem_10762 (submodule_eq_lem_130 h.cd)
    (N := mvpoly_poly_coeff_ne_zero_lem (p ^ (m + 1 - i)) c d) (.inl matrix_linear_eq_lem_12768) (.inl submodule_iff_lem_202)
  obtain ⟨e, he⟩ := CoreArithmeticNs1194.witt_subspace_prop_lem_2 o (fun D l => o.convex_measure_eq_lem_6714 ((hx D l).polynomial_rings_prop_lem_2038 h) k)
    (fun D l => o.convex_measure_eq_lem_6714 ((hy D l).polynomial_rings_prop_lem_2038 h) k) r
  refine ⟨e, he.mono fun D hD l => MatrixLinearNs850.matrix_linear_prop_of_abs_lem 1 {c, d} (j := fun _ => i)
    (fun _ _ => hi.trans m.le_succ)
    ((hx D l).over h) ((hy D l).over h) ?_⟩
  rw [← zmod_mem_lem_38]
  exact hD l
variable (X) in
theorem core_arithmetic_eq_lem_13398 (hi : i ≤ m) (h : a ≠ b) : X.IsConvexMeasureEqPred18 i a b := by
  obtain ⟨c, d, f⟩ := zmod_exists_lem h
  exact core_arithmetic_prop_lem_3894 f hi (fun D l => core_arithmetic_eq_lem_10664 X f _) (fun D l => core_arithmetic_eq_lem_12944 X f _) (core_arithmetic_eq_lem_14888 X f hi)
end PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs1686

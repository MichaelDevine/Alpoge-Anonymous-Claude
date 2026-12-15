module

public import Proofs.ConvexMeasure.MatrixLinearNs1650PolynomialRings1108
public import Proofs.MatrixLinear.CoreArithmeticNs1686MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearEq

@[expose] public section

open Filter
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs1686
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ) {ι : Type}
  {a b c d i D : ℕ} {k : ℕ →₀ ℤ} {N : CoreArithmeticNs3798 p m} {s q : ZMod (p ^ (m + 1))}

theorem core_arithmetic_eq_lem_402 {n : ConvexMeasureCellNs8 Ω} {y : Ω.F} (h : n.WittSubspacePointsNs4 y) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) : convexMeasureDef_274 (n.tor p D t) • y = y :=
  convex_measure_eq_lem_7458 fun a => ConvexMeasureCellNs8.convex_measure_iff_lem_206 (h a) _

theorem core_arithmetic_eq_lem_5246 {n : ConvexMeasureCellNs8 Ω} {y : Ω.F} (h : n.WittSubspacePointsNs4 y) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) : convexMeasureDef_274 (n.tor p D t)⁻¹ • y = y := by
  rw [← map_inv, core_arithmetic_eq_lem_402 h]

theorem core_arithmetic_eq_lem_9496 (g : MatrixLinearNs806 p m) (n : ConvexMeasureCellNs8 Ω) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) (y : Ω.F) :
    X.a g • convexMeasureDef_274 (n.tor p D t)⁻¹ • y = convexMeasureDef_274 ((X.coreArithmeticDef_2050 g n).tor p D t)⁻¹ • X.a g • y := by
  rw [← map_inv, ← map_inv, smul_smul, X.matrix_linear_eq_lem_6324, mul_smul]

theorem core_arithmetic_eq_lem_16206 {g : MatrixLinearNs806 p m} (h : MatrixLinearNs614 g k k) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) (y : Ω.F) :
    X.a g • convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 k).tor p D t)⁻¹ • y = convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 k).tor p D t)⁻¹ • X.a g • y := by
  rw [core_arithmetic_eq_lem_9496, X.sum_mem_lem_1464 h]

theorem core_arithmetic_eq_lem_24914 {g g' : MatrixLinearNs806 p m} (h : MatrixLinearNs614 g k k) (h' : MatrixLinearNs614 g' k k) : MatrixLinearNs614 (g * g') k k := fun w => by
  rw [submodule_eq_lem_418, h' w, h w]

abbrev IsCoreArithmeticEqPred2 (a c : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single c 1

theorem core_arithmetic_ne_lem_202 (h : WittSubspaceNs66 a b c d) : MatrixLinearNs614 (zmodDef_138 q a b c d) (IsCoreArithmeticEqPred2 a c) (IsCoreArithmeticEqPred2 a c) :=
  core_arithmetic_eq_lem_24914 (submodule_abs_zmod_eq_lem (by simp [h.ac, h.ac.symm]) q)
    (submodule_abs_zmod_eq_lem (by simp [h.matrixLinearDef_184.symm, h.complexAnalyticDef_134, h.ad.symm, h.cd.symm]) q)

theorem core_arithmetic_eq_lem_12982 (h : a ≠ b) (hs : IsUnit s) : X.MatrixLinearNs1816 (Finsupp.single a 1) (absDef_232 i a b s) := by
  obtain ⟨c, d, h⟩ := zmod_exists_lem h
  have f₀ : X.MatrixLinearNs1816 (IsCoreArithmeticEqPred2 a c) (absDef_232 0 c d s) := .add
    (.matrix_linear_eq_lem_820 (.inl (matrix_linear_eq_zero_of_zmod_lem_16 _ _ _ _)) (matrix_linear_eq_lem_9184 (zmod_le_lem_46 h.ac h.ad))) (X.convex_measure_prop_of_zmod_lem_312 h.cd hs)
  have f₁ := f₀.map (core_arithmetic_ne_lem_202 (q := (p : ZMod (p ^ (m + 1))) ^ i) h) (.inl (matrix_linear_eq_zero_of_zmod_lem_16 _ _ _ _))
  have fg := (matrix_linear_iff_lem_656 (g := zmodDef_138 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d)).2 (matrix_linear_eq_zero_of_zmod_lem_16 0 c d s)
  have f₂ := (f₁.proj fg c).proj (fg.map _) d
  have e : ((IsCoreArithmeticEqPred2 a c).erase c).erase d = Finsupp.single a 1 := by simp [h.ac.symm, h.ad.symm]
  rwa [zmod_eq_lem_908 h, e] at f₂

def coreArithmeticDef_1746 (a c : ℕ) (N : CoreArithmeticNs3798 p m) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) : Ω.F := convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (IsCoreArithmeticEqPred2 a c)).tor p D t)⁻¹ • X.ζ N

theorem core_arithmetic_eq_lem_9456 (h : WittSubspaceNs66 a b c d) (hs : IsUnit s) (t : ι → (AlgClosureLoc6 p)ˣ) :
    CoreArithmeticNs1194 p (fun D x => coreArithmeticDef_1746 X a c (absDef_232 i a b s) D (t x)) fun D x => X.polynomialRingsDef_1108 i a b s D (t x) := by
  have k : (X.core_arithmetic_le_lem_114 (Finsupp.single c 1)).WittSubspacePointsNs4 (X.ζ (absDef_232 i a b s)) :=
    X.sum_mem_lem_1840 (.inl (matrix_linear_eq_zero_of_zmod_lem_16 _ _ _ _)) (matrix_linear_eq_lem_9184 (zmod_le_lem_46 h.ac.symm h.complexAnalyticDef_134.symm))
  have := MatrixLinearNs850.matrix_linear_eq_lem_13180 ((core_arithmetic_eq_lem_12982 X (i := i) h.matrixLinearDef_184 hs).lin_indep_exists_lem ι) (ConvexMeasureCellNs4.convex_measure_le_lem_2492 fun _ _ => k) fun x => (t x)⁻¹
  simp only [map_mul, mul_smul, core_arithmetic_eq_lem_402 k] at this
  simp only [map_inv (ConvexMeasureCellNs8.tor _ _ _)] at this
  exact this

theorem core_arithmetic_eq_lem_18766 (h : WittSubspaceNs66 a b c d) (t : (AlgClosureLoc6 p)ˣ) :
    X.a (convexMeasureDef_476 a (convexMeasureDef_40 b) * convexMeasureDef_476 c (convexMeasureDef_40 d)) • X.polynomialRingsDef_1108 i a b s D t = X.a (convexMeasureDef_476 a (convexMeasureDef_40 b)) • X.polynomialRingsDef_1108 i a b s D t := by
  have g : MatrixLinearNs614 (convexMeasureDef_476 c (convexMeasureDef_40 d : IsSubmoduleIffPred42 p m)) (Finsupp.single a 1) (Finsupp.single a 1) := by
    simpa using submodule_abs_zmod_eq_lem (k := Finsupp.single a 1) (a := c) (b := d) (by simp [h.ac.symm, h.ad.symm])
      (1 : ZMod (p ^ (m + 1)))
  rw [map_mul, mul_smul, MatrixLinearNs850.polynomialRingsDef_1108, MatrixLinearNs850.matrixLinearDef_216, core_arithmetic_eq_lem_16206 X g, X.matrix_linear_eq_lem_3236 _ (.inl (matrix_linear_eq_zero_of_zmod_lem_16 _ _ _ _)),
    matrix_linear_eq_lem_7960 _ (zmod_le_lem_46 h.ac.symm h.complexAnalyticDef_134.symm)]

abbrev ConvexMeasureNs564 (p : ℕ) [Fact p.Prime] : Type := {q : (AlgClosureLoc6 p)ˣ × (AlgClosureLoc6 p)ˣ // (q.1 : AlgClosureLoc6 p) + q.2 = 1}

theorem core_arithmetic_eq_lem_17168 (h : WittSubspaceNs66 a b c d) : CoreArithmeticNs1194 p (ι := ConvexMeasureNs564 p)
    (fun D x => X.a (convexMeasureDef_476 a (convexMeasureDef_40 b) * convexMeasureDef_476 c (convexMeasureDef_40 d)) • coreArithmeticDef_1746 X a c (matrix_linear_eq_lem_120 (zmodDef_138 q a b c d) (absDef_232 0 c d (-1))) D x.1.1)
    fun D x => coreArithmeticDef_1746 X a c (matrix_linear_eq_lem_120 (zmodDef_138 q a b c d) (absDef_232 0 c d 1)) D x.1.2 := by
  have comm : convexMeasureDef_476 a (convexMeasureDef_40 b) * convexMeasureDef_476 c (convexMeasureDef_40 d) = convexMeasureDef_476 c (convexMeasureDef_40 d) * convexMeasureDef_476 a (convexMeasureDef_40 b : IsSubmoduleIffPred42 p m) := by
    refine Subtype.ext (LinearEquiv.ext fun v => ?_)
    simp only [matrix_linear_eq_lem_154, matrix_linear_eq_lem_12624, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.erase_ne h.ac, Finsupp.erase_ne h.ac.symm, Finsupp.single_eq_of_ne h.ad,
      Finsupp.single_eq_of_ne h.complexAnalyticDef_134.symm, smul_eq_mul, mul_zero, add_zero]
    abel
  have base : CoreArithmeticNs1194 p (ι := ConvexMeasureNs564 p)
      (fun D x => X.a (convexMeasureDef_476 c (convexMeasureDef_40 d) * convexMeasureDef_476 a (convexMeasureDef_40 b)) • coreArithmeticDef_1746 X c a (absDef_232 0 c d (-1)) D x.1.1)
      fun D x => coreArithmeticDef_1746 X c a (absDef_232 0 c d 1) D x.1.2 := by
    refine ((core_arithmetic_eq_lem_9456 X h.symm isUnit_one.neg _).smul _).trans ?_
    simp only [core_arithmetic_eq_lem_18766 X h.symm]
    exact (X.convex_measure_eq_lem_1514 h.cd).trans (core_arithmetic_eq_lem_9456 X h.symm isUnit_one _).symm
  have move : ∀ s D t, coreArithmeticDef_1746 X a c (matrix_linear_eq_lem_120 (zmodDef_138 q a b c d) (absDef_232 0 c d s)) D t =
      X.a (zmodDef_138 q a b c d) • coreArithmeticDef_1746 X c a (absDef_232 0 c d s) D t := fun s D t => by
    rw [coreArithmeticDef_1746, coreArithmeticDef_1746, show IsCoreArithmeticEqPred2 c a = IsCoreArithmeticEqPred2 a c from add_comm _ _, core_arithmetic_eq_lem_16206 X (core_arithmetic_ne_lem_202 h),
      X.matrix_linear_eq_lem_3236 _ (.inl (matrix_linear_eq_zero_of_zmod_lem_16 _ _ _ _))]
  simp only [move, smul_smul, ← map_mul, matrix_linear_eq_lem_3150 h]
  simp only [map_mul X.a (zmodDef_138 q a b c d), mul_smul, comm]
  exact base.smul fun _ _ => X.a (zmodDef_138 q a b c d)

theorem zmod_eq_lem_24 (h : WittSubspaceNs66 a b c d) (hi : i ≤ m) (t : (AlgClosureLoc6 p)ˣ) :
    coreArithmeticDef_1746 X a c (matrix_linear_eq_lem_120 (zmodDef_138 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (absDef_232 0 c d s)) D t ⊞₂ X.ζ (mvpoly_poly_coeff_ne_zero_lem 1 c d) =
      coreArithmeticDef_1746 X a c (absDef_232 i a b s) D t ⊞₂ X.ζ (mvpoly_poly_coeff_ne_zero_lem (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (mvpoly_poly_coeff_ne_zero_lem 1 c d) := by
  have fix : ∀ q, convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (IsCoreArithmeticEqPred2 a c)).tor p D t)⁻¹ • X.ζ (mvpoly_poly_coeff_ne_zero_lem q c d) = X.ζ (mvpoly_poly_coeff_ne_zero_lem q c d) := fun q =>
    core_arithmetic_eq_lem_5246 (X.sum_mem_lem_1840 (.inl matrix_linear_eq_lem_12768) (matrix_linear_ne_lem_16 _)) D t
  have norm_exists_of_closed_lem : Disjoint (absDef_232 i a b s) (mvpoly_poly_coeff_ne_zero_lem ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d) :=
    (submodule_eq_lem_130 h.cd).disjoint.symm.mono
      (le_inf (zmod_le_lem_46 h.ac.symm h.complexAnalyticDef_134.symm) (zmod_le_lem_46 h.ad.symm h.IsMvpolyPolyCardExistsPred10.symm)) submodule_iff_lem_202
  rw [← fix 1, ← fix (p ^ (m + 1 - i)), coreArithmeticDef_1746, coreArithmeticDef_1746, ← ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, ← ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, ← ConvexMeasureLatticeNs.convex_measure_eq_lem_5054,
    ← X.witt_subspace_eq_lem_1744 (.inl (matrix_linear_eq_zero_of_zmod_lem_16 _ _ _ _)) (.inl matrix_linear_eq_lem_12768) norm_exists_of_closed_lem,
    X.witt_subspace_eq_of_mvpoly_poly_lem_350.mod _ _ (.inl (matrix_linear_iff_lem_656.2 (matrix_linear_eq_zero_of_zmod_lem_16 _ _ _ _))) (.inl matrix_linear_eq_lem_12768),
    X.witt_subspace_eq_of_mvpoly_poly_lem_350.mod (_ ⊔ _) _ (.inl ((matrix_linear_eq_zero_of_zmod_lem_16 _ _ _ _).sup matrix_linear_eq_lem_12768)) (.inl matrix_linear_eq_lem_12768), zmod_eq_lem_1156 h, zmod_eq_lem_546 h hi, matrix_linear_eq_lem_9570 h,
    sup_assoc, sup_eq_right.2 submodule_iff_lem_202]

theorem core_arithmetic_le_lem_920 (h : WittSubspaceNs66 a b c d) : X.a (convexMeasureDef_476 a (convexMeasureDef_40 b) * convexMeasureDef_476 c (convexMeasureDef_40 d)) • X.ζ (mvpoly_poly_coeff_ne_zero_lem q c d) = X.ζ (mvpoly_poly_coeff_ne_zero_lem q c d) := by
  rw [X.matrix_linear_eq_lem_3236 _ (.inl matrix_linear_eq_lem_12768), submodule_eq_lem_418, matrix_linear_eq_lem_3116 h.cd, matrix_linear_eq_lem_7960 _ (zmod_iff_lem_26 h.ac h.ad)]

theorem core_arithmetic_eq_lem_14888 (h : WittSubspaceNs66 a b c d) (hi : i ≤ m) : CoreArithmeticNs1194 p (ι := ConvexMeasureNs564 p)
    (fun D x => X.a (convexMeasureDef_476 a (convexMeasureDef_40 b)) • X.polynomialRingsDef_1108 i a b (-1) D x.1.1 ⊞₂ X.ζ (mvpoly_poly_coeff_ne_zero_lem (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (mvpoly_poly_coeff_ne_zero_lem 1 c d))
    fun D x => X.polynomialRingsDef_1108 i a b 1 D x.1.2 ⊞₂ X.ζ (mvpoly_poly_coeff_ne_zero_lem (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (mvpoly_poly_coeff_ne_zero_lem 1 c d) := by
  have r := (core_arithmetic_eq_lem_17168 X (q := p ^ i) h).box (CoreArithmeticNs1194.core_arithmetic_eq_lem_114 fun _ _ => X.ζ (mvpoly_poly_coeff_ne_zero_lem 1 c d))
  conv at r => enter [2, D, x]; rw [← core_arithmetic_le_lem_920 X h, ← ConvexMeasureLatticeNs.convex_measure_eq_lem_5054]
  simp only [zmod_eq_lem_24 X h hi, ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, core_arithmetic_le_lem_920 X h] at r
  have l := (core_arithmetic_eq_lem_9456 X (i := i) h isUnit_one.neg fun x : ConvexMeasureNs564 p => x.1.1).smul
    fun _ _ => X.a (convexMeasureDef_476 a (convexMeasureDef_40 b) * convexMeasureDef_476 c (convexMeasureDef_40 d))
  simp only [core_arithmetic_eq_lem_18766 X h] at l
  exact ((l.symm.box (.core_arithmetic_eq_lem_114 _)).box (.core_arithmetic_eq_lem_114 _)).trans
    (r.trans (((core_arithmetic_eq_lem_9456 X h isUnit_one _).box (.core_arithmetic_eq_lem_114 _)).box (.core_arithmetic_eq_lem_114 _)))

def CoreArithmeticNs1808 (a c d : ℕ) (x : Ω.F) : Prop := ∃ (A B : CoreArithmeticNs3798 p m) (n : ConvexMeasureCellNs8 Ω) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ),
  (A.FG ∧ A ≤ hyp 1 c ⊓ hyp 1 d) ∧ (B.FG ∧ B ≤ hyp 1 c ⊓ hyp 1 d) ∧ n.up = X.ζ A ∧ n.deriv_norm_integral_le_lem_2 = X.ζ (hyp 1 a) ∧
    x = convexMeasureDef_274 (n.tor p D t)⁻¹ • X.ζ B

theorem core_arithmetic_eq_lem_12944 (h : WittSubspaceNs66 a b c d) (t : (AlgClosureLoc6 p)ˣ) : CoreArithmeticNs1808 X a c d (X.polynomialRingsDef_1108 i a b s D t) :=
  ⟨_, _, X.matrixLinearDef_216 a, D, t, ⟨submodule_zmod_eq_lem_32 _, le_inf (submodule_ne_lem (by simp [h.ac.symm])) (submodule_ne_lem (by simp [h.ad.symm]))⟩,
    ⟨matrix_linear_eq_zero_of_zmod_lem_16 _ _ _ _, le_inf (zmod_le_lem_46 h.ac.symm h.complexAnalyticDef_134.symm) (zmod_le_lem_46 h.ad.symm h.IsMvpolyPolyCardExistsPred10.symm)⟩,
    X.matrix_linear_eq_lem_11110 a, X.matrix_linear_mem_lem_578 a, rfl⟩

theorem core_arithmetic_eq_lem_10664 (h : WittSubspaceNs66 a b c d) (t : (AlgClosureLoc6 p)ˣ) : CoreArithmeticNs1808 X a c d (X.a (convexMeasureDef_476 a (convexMeasureDef_40 b)) • X.polynomialRingsDef_1108 i a b s D t) := by
  refine ⟨matrix_linear_eq_lem_120 (convexMeasureDef_476 a (convexMeasureDef_40 b)) (coreArithmeticDef_62 (convexMeasureDef_40 a)), absDef_232 i a b (s + 1), X.coreArithmeticDef_2050 (convexMeasureDef_476 a (convexMeasureDef_40 b)) (X.matrixLinearDef_216 a), D, t,
    ⟨matrix_linear_iff_lem_656.2 (submodule_zmod_eq_lem_32 _), ?_⟩,
    ⟨matrix_linear_eq_zero_of_zmod_lem_16 _ _ _ _, le_inf (zmod_le_lem_46 h.ac.symm h.complexAnalyticDef_134.symm) (zmod_le_lem_46 h.ad.symm h.IsMvpolyPolyCardExistsPred10.symm)⟩, ?_, ?_, ?_⟩
  · rw [submodule_eq_lem_302, matrix_linear_eq_lem_12624]
    exact le_inf (submodule_ne_lem (by simp [h.ac.symm, h.complexAnalyticDef_134.symm]))
      (submodule_ne_lem (by simp [h.ad.symm, h.IsMvpolyPolyCardExistsPred10.symm]))
  · rw [← X.matrix_linear_eq_lem_3236 _ (.inl (submodule_zmod_eq_lem_32 _)), ← X.matrix_linear_eq_lem_11110]; rfl
  · rw [← matrix_linear_eq_lem_7960 (convexMeasureDef_40 b) (le_refl (hyp 1 a)), ← X.matrix_linear_eq_lem_3236 _ (.inr (submodule_eq_lem_464 _ _)), ← X.matrix_linear_mem_lem_578]; rfl
  · rw [MatrixLinearNs850.polynomialRingsDef_1108, core_arithmetic_eq_lem_9496, X.matrix_linear_eq_lem_3236 _ (.inl (matrix_linear_eq_zero_of_zmod_lem_16 _ _ _ _)), ← matrix_linear_eq_of_zmod_lem_68 h.matrixLinearDef_184, one_smul]

variable {X} {x : Ω.F}

theorem core_arithmetic_eq_lem_10762 : MatrixLinearNs1254 (hyp 1 c ⊓ hyp 1 d : CoreArithmeticNs3798 p m) := (submodule_eq_lem_464 _ _).convex_measure_prop_lem_8 (submodule_eq_lem_464 _ _)

theorem CoreArithmeticNs1808.polynomial_rings_prop_lem_2038 (h : WittSubspaceNs66 a b c d) (hx : CoreArithmeticNs1808 X a c d x) :
    (X.prod_mem_of_submodule_lem_12 matrix_linear_eq_lem_12768 core_arithmetic_eq_lem_10762 (submodule_eq_lem_130 h.cd)).WittSubspacePointsNs4 x := by
  obtain ⟨A, B, n, D, t, hA, hB, up, deriv_norm_integral_le_lem_2, rfl⟩ := hx
  have le := fun {N} => X.witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722.matrix_linear_prop_lem_2440 (N := N) matrix_linear_eq_lem_12768 core_arithmetic_eq_lem_10762 (submodule_eq_lem_130 h.cd)
  refine ConvexMeasureCellNs8.ConvexMeasureCellNs6.polynomial_rings_prop_lem_2038 (ConvexMeasureCellNs8.ConvexMeasureCellNs6.core_arithmetic_eq_lem_90 (ConvexMeasureCellNs8.convex_measure_eq_lem_7444 ?_ ?_ _)) (le (.inl hB.1) (.inr hB.2))
  · exact up ▸ le (.inl hA.1) (.inr hA.2)
  · exact deriv_norm_integral_le_lem_2 ▸ X.witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722.matrix_linear_prop_lem_216 matrix_linear_eq_lem_12768 core_arithmetic_eq_lem_10762 (submodule_eq_lem_130 h.cd) (.inr (submodule_eq_lem_464 _ _))
      (.inl (zmod_iff_lem_26 h.ac h.ad))

theorem CoreArithmeticNs1808.over (h : WittSubspaceNs66 a b c d) (hx : CoreArithmeticNs1808 X a c d x) :
    ∀ l ∈ ({c, d} : Finset ℕ), X.Over {N | MatrixLinearNs2552 1 l N} x := fun l hl => by
  obtain ⟨A, B, n, D, t, hA, hB, up, deriv_norm_integral_le_lem_2, rfl⟩ := hx
  obtain ⟨le, ne⟩ : (hyp 1 c ⊓ hyp 1 d : CoreArithmeticNs3798 p m) ≤ hyp 1 l ∧ a ≠ l := by
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact ⟨inf_le_left, h.ac⟩
    · obtain rfl := Finset.mem_singleton.1 hl
      exact ⟨inf_le_right, h.ad⟩
  refine .tensor_liouville_prop_lem_2 (.core_arithmetic_eq_lem_90 (.polynomial_rings_eq_lem_74 ?_ ?_ _)) (.zeta (.inl ⟨hB.1, hB.2.trans le⟩))
  · exact up ▸ .zeta (.inl ⟨hA.1, hA.2.trans le⟩)
  · exact deriv_norm_integral_le_lem_2 ▸ .zeta (.inr ⟨submodule_eq_lem_464 _ _, zmod_iff_lem_72.2 (Finsupp.single_eq_of_ne ne)⟩)

theorem core_arithmetic_prop_lem_3894 (h : WittSubspaceNs66 a b c d) (hi : i ≤ m) {x y : ℕ → ι → Ω.F} (hx : ∀ D l, CoreArithmeticNs1808 X a c d (x D l))
    (hy : ∀ D l, CoreArithmeticNs1808 X a c d (y D l))
    (r : CoreArithmeticNs1194 p (fun D l => x D l ⊞₂ X.ζ (mvpoly_poly_coeff_ne_zero_lem (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (mvpoly_poly_coeff_ne_zero_lem 1 c d))
      fun D l => y D l ⊞₂ X.ζ (mvpoly_poly_coeff_ne_zero_lem (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (mvpoly_poly_coeff_ne_zero_lem 1 c d)) : CoreArithmeticNs1194 p x y := by
  let n := X.prod_mem_of_submodule_lem_12 matrix_linear_eq_lem_12768 core_arithmetic_eq_lem_10762 (submodule_eq_lem_130 h.cd)
  have z : n.WittSubspacePointsNs4 (X.ζ (mvpoly_poly_coeff_ne_zero_lem (p ^ (m + 1 - i)) c d)) :=
    X.witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722.matrix_linear_prop_lem_2440 matrix_linear_eq_lem_12768 core_arithmetic_eq_lem_10762 (submodule_eq_lem_130 h.cd) (.inl matrix_linear_eq_lem_12768) (.inl submodule_iff_lem_202)
  obtain ⟨e, he⟩ := CoreArithmeticNs1194.witt_subspace_prop_lem_2 n.matrix_linear_eq_lem_3368 (fun D l => n.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 ((hx D l).polynomial_rings_prop_lem_2038 h) z)
    (fun D l => n.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 ((hy D l).polynomial_rings_prop_lem_2038 h) z) r
  refine ⟨e, he.mono fun D hD l => ?_⟩
  refine MatrixLinearNs850.matrix_linear_prop_of_abs_lem 1 {c, d} (j := fun _ => i) (fun _ _ => hi.trans m.le_succ) ((hx D l).over h) ((hy D l).over h) ?_
  exact zmod_mem_lem_38 (p := p) (m := m) c d i ▸ hD l

variable (X) in
theorem core_arithmetic_eq_lem_13398 (hi : i ≤ m) (h : a ≠ b) : X.IsConvexMeasureEqPred18 i a b := by
  obtain ⟨c, d, h⟩ := zmod_exists_lem h
  exact core_arithmetic_prop_lem_3894 h hi (fun _ _ => core_arithmetic_eq_lem_10664 X h _) (fun _ _ => core_arithmetic_eq_lem_12944 X h _) (core_arithmetic_eq_lem_14888 X h hi)

end PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs1686

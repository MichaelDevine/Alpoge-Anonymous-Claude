module

public import Proofs.ConvexMeasure.MatrixLinearNs370AbsZmod4Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}
open ConvexMeasureNs34
namespace ConvexMeasureNs1730
def poly_exists_lem_16 (u w : ArtinGaloisStruct14 p) (s : OnePoint (ZMod p)) : ArtinGaloisStruct14 p := s.elim w fun t => u + t • w
theorem convex_measure_lt_lem_198 (v : ArtinGaloisStruct14 p) : absZmodDef_4 v = poly_exists_lem_16 (e p 0) (zmodDef_72 matrixLinearDef_636 v) := by
  funext s; cases s <;> rfl
theorem convex_measure_lt_lem_260 : absZmodDef_34 = poly_exists_lem_16 (e p 0) (e p 1) := by funext s; cases s <;> rfl
theorem zmod_eq_lem_36 : absZmodDef_4 (e p 0) = absZmodDef_34 := by funext s; cases s <;> simp [absZmodDef_4, absZmodDef_34]
theorem zmod_eq_lem_100 : absZmodDef_34 ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [absZmodDef_34]
theorem convex_measure_eq_zero_lem_590 (g : MatrixLinearNs2728 p) (u w : ArtinGaloisStruct14 p) (s) :
    g.1 (poly_exists_lem_16 u w s) = poly_exists_lem_16 (g.1 u) (g.1 w) s := by
  cases s <;> simp [poly_exists_lem_16]
theorem convex_measure_ne_zero_lem_36 (v : ArtinGaloisStruct14 p) : IsZmodEventuallyPred p 0 (zmodDef_72 matrixLinearDef_636 v) = 0 := by
  simp only [IsZmodEventuallyPred, zmodDef_72, Finsupp.lapply_apply, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by simp [matrixLinearDef_636])
theorem abs_exists_lem_502 {v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) (s) : absZmodDef_4 v s ≠ 0 := by
  cases s with
  | infty => exact fun h => core_arithmetic_eq_lem_15176 (inj_eq_lem_320 matrixLinearDef_636 (h.trans (map_zero _).symm))
  | coe t => exact fun h => by simpa [absZmodDef_4, convex_measure_ne_zero_lem_36] using congrArg (IsZmodEventuallyPred p 0) h
theorem convex_measure_eq_lem_6356 {u : ArtinGaloisStruct14 p} {i : ℕ} (h : IsZmodEventuallyPred p i u = 1) :
    ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = u := by
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 (n := 1) ![u] ![IsZmodEventuallyPred p i]
    (fun j => by fin_cases j; exact convex_measure_eq_lem_5268 i)
    (fun j k => by fin_cases j; fin_cases k; simpa using h)
  exact ⟨g, by simpa using (hg 0).1⟩
theorem abs_eq_of_zmod_lem_4 (s : OnePoint (ZMod p)) : ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = absZmodDef_34 s := by
  cases s with
  | infty => exact convex_measure_eq_lem_6356 (i := 1) (by simp [absZmodDef_34])
  | coe t => exact convex_measure_eq_lem_6356 (i := 0) (by simp [absZmodDef_34])
theorem convex_measure_eq_lem_2122 {u w : ArtinGaloisStruct14 p} {i k : ℕ} (h₁ : IsZmodEventuallyPred p i u = 1) (h₂ : IsZmodEventuallyPred p i w = 0)
    (h₃ : IsZmodEventuallyPred p k u = 0) (h₄ : IsZmodEventuallyPred p k w = 1) :
    ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = u ∧ g.1 (e p 1) = w := by
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 (n := 2) ![u, w] ![IsZmodEventuallyPred p i, IsZmodEventuallyPred p k]
    (fun j => by fin_cases j <;> exact convex_measure_eq_lem_5268 _)
    (fun j l => by fin_cases j <;> fin_cases l <;> simp [h₁, h₂, h₃, h₄])
  exact ⟨g, by simpa using (hg 0).1, by simpa using (hg 1).1⟩
private theorem matrix_linear_eq_lem_11032 : (0 : ℕ) ∉ Set.range matrixLinearDef_636 := by
  rintro ⟨n, hn⟩; simp at hn
theorem zmod_exists_lem_46 (g : MatrixLinearNs2728 p) (v : ArtinGaloisStruct14 p) (s) :
    (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g).1 (absZmodDef_4 v s) = absZmodDef_4 (g.1 v) s := by
  cases s <;> simp [absZmodDef_4, matrix_linear_eq_lem_5276, matrix_linear_eq_lem_11764 matrixLinearDef_636 g matrix_linear_eq_lem_11032]
theorem abs_zmod_exists_lem (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  cases s with
  | infty => exact ⟨(0 : ZMod p), (1 : ZMod p), by simp, by simp, by simp⟩
  | coe r => exact ⟨OnePoint.infty, (r + 1 : ZMod p), by simp, by simp, by simp⟩
theorem zmod_eq_lem_928 {r : ZMod p} (hr : r ≠ 0) : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p) := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![r, 0; 0, 1] (by simpa using hr), ?_,
    fun s => ?_⟩ <;> simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite,
      Matrix.GeneralLinearGroup.mkOfDetNeZero]
theorem zmod_ne_zero_lem_102 : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
      γ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, s ≠ 0 → γ • (s : OnePoint (ZMod p)) = (s⁻¹ : ZMod p) := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp), ?_, ?_,
    fun s hs => ?_⟩ <;> simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite,
      Matrix.GeneralLinearGroup.mkOfDetNeZero, *]
theorem artin_galois_eq_lem_5160 (s : OnePoint (ZMod p)) : ∃ (g : MatrixLinearNs2728 p) (γ : GL (Fin 2) (ZMod p)),
    γ • ((0 : ZMod p) : OnePoint (ZMod p)) = s ∧
      ∀ (Y : ConvexMeasureNs34 a) c, a.convexMeasureDef_370 g (Y.F (absZmodDef_34 c)) = Y.F (absZmodDef_34 (γ • c)) := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := abs_zmod_exists_lem ((0 : ZMod p) : OnePoint (ZMod p))
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := abs_zmod_exists_lem s
  obtain ⟨g, γ, π, hs, -, -, hπ, -, hg⟩ := MatrixLinearNs2728.zmod_ne_zero_of_matrix_lem h₁ h₂ h₃ h₁' h₂' h₃'
  refine ⟨g, γ, by rw [← hπ, hs], fun Y c => ?_⟩
  obtain ⟨r, hr, matrix_linear_mem_lem_2216⟩ := (hg c).1
  rw [Y.prop_fld_178 g _ (matrix_linear_ne_zero_of_zmod_lem_20 c), matrix_linear_mem_lem_2216, Y.convex_measure_eq_lem_2454 r _ hr, hπ]
variable (X : ConvexMeasureNs34 a)
theorem convex_measure_eq_lem_1458 (g : MatrixLinearNs2728 p) : a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) (X.f 0) = X.f 0 := by
  rw [X.prop_fld_178 _ _ (matrix_linear_ne_zero_lem 0), matrix_linear_eq_lem_11764 matrixLinearDef_636 g matrix_linear_eq_lem_11032]
theorem convex_measure_eq_lem_3106 (g : MatrixLinearNs2728 p) : a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) (X.h 0) = X.h 0 :=
  (X.prop_fld_2368 _ _ (convex_measure_eq_lem_5268 0)).trans (congrArg X.H (matrix_linear_eq_lem_11004 matrixLinearDef_636 g matrix_linear_eq_lem_11032))
theorem convex_measure_eq_lem_3572 (i k n : ℕ) : a.convexMeasureDef_370 (primeDef_232 p i k) (X.f n) = X.f (Equiv.swap i k n) :=
  (X.prop_fld_178 _ _ (matrix_linear_ne_zero_lem n)).trans (congrArg X.F (matrix_linear_eq_lem_7648 _ _ n))
theorem zmod_ne_zero_lem_76 (i k n : ℕ) : a.convexMeasureDef_370 (primeDef_232 p i k) (X.h n) = X.h (Equiv.swap i k n) :=
  (X.prop_fld_2368 _ _ (convex_measure_eq_lem_5268 n)).trans (congrArg X.H (zmod_eq_lem_754 _ _ n))
theorem convex_measure_eq_of_zmod_lem_626 {r : ZMod p} (hr : r ≠ 0) {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p)) (v : ArtinGaloisStruct14 p) (s) :
    X.F (absZmodDef_4 (r • v) s) = X.F (absZmodDef_4 v (γ • s)) := by
  induction s using OnePoint.rec with
  | infty => rw [h₁]; simpa only [absZmodDef_4, map_smul] using X.convex_measure_eq_lem_2454 r _ hr
  | coe t => rw [h₂ t]; simp only [absZmodDef_4, map_smul, _root_.smul_smul, mul_comm t r]
private theorem zmod_eq_lem_366 (s : ZMod p) :
    (primeDef_232 p 0 1).1 (matrixLinearDef_976 (absZmodDef_42 (s : OnePoint (ZMod p)))) =
      (-1 : ZMod p) • absZmodDef_34 ((-s : ZMod p) : OnePoint (ZMod p)) := by
  have hw : absZmodDef_42 (s : OnePoint (ZMod p)) = zmodDef_334 (s • e p 0 + (-1 : ZMod p) • e p 1) := by
    rw [zmod_eq_lem_382, matrix_linear_eq_of_zmod_lem_158, matrix_linear_eq_of_zmod_lem_158, zmod_eq_lem_1004, zmod_eq_lem_1004]
    simp only [absZmodDef_42, neg_one_smul, sub_eq_add_neg]
  have coeff_ne_zero_of_val_lem : s • e p 0 + (-1 : ZMod p) • e p 1 ≠ 0 := fun h => by
    simpa [e] using congrArg (fun v : ArtinGaloisStruct14 p => v 1) h
  rw [hw, matrix_linear_ne_zero_lem_380 coeff_ne_zero_of_val_lem]
  simp only [primeDef_232, map_add, map_smul, matrix_linear_eq_lem_7648, Equiv.swap_apply_left, Equiv.swap_apply_right,
    absZmodDef_34]
  module
private theorem zmod_eq_lem_622 (s : ZMod p) :
    IsAbsZmodEqPred2 (primeDef_232 p 0 1) (zmodDef_334 (absZmodDef_34 (s : OnePoint (ZMod p)))) =
      (-1 : ZMod p) • absZmodDef_42 ((-s : ZMod p) : OnePoint (ZMod p)) := by
  have core_arithmetic_eq_lem_15176 : zmodDef_334 (absZmodDef_34 (s : OnePoint (ZMod p))) = IsZmodEventuallyPred p 0 + s • IsZmodEventuallyPred p 1 := by
    simp only [absZmodDef_34, zmod_eq_lem_382, matrix_linear_eq_of_zmod_lem_158, zmod_eq_lem_1004]
  rw [core_arithmetic_eq_lem_15176]
  simp only [IsAbsZmodEqPred2, LinearMap.add_comp, LinearMap.smul_comp]
  have h0 := zmod_eq_lem_754 (p := p) (Equiv.swap 0 1) (prime_eventually_lem_8 0 1) 0
  have h1 := zmod_eq_lem_754 (p := p) (Equiv.swap 0 1) (prime_eventually_lem_8 0 1) 1
  simp only [IsAbsZmodEqPred2, Equiv.swap_apply_left, Equiv.swap_apply_right] at h0 h1
  simp only [primeDef_232, h0, h1, absZmodDef_42]
  module
theorem convex_measure_eq_of_zmod_lem_60 {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (-1 * s : ZMod p)) (s) :
    a.convexMeasureDef_370 (primeDef_232 p 0 1) (X.det_sum_exists_lem.convex_measure_eq_lem_6218 s) = X.convex_measure_eq_lem_6218 (γ • s) := by
  have h_eq_hyp_1016 : ∀ (x y : M.F) (t : ℝ≥0), a.convexMeasureDef_370 (primeDef_232 p 0 1) (t • (x ⊞₂ y)) =
      t • (a.convexMeasureDef_370 (primeDef_232 p 0 1) x ⊞₂ a.convexMeasureDef_370 (primeDef_232 p 0 1) y) := by
    intros; simp only [ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_zero_lem_1064, convex_measure_eq_lem_1150]
  have h_eq_hyp_7700 : ∀ φ, MatrixLinearNs2146 p φ →
      a.convexMeasureDef_370 (primeDef_232 p 0 1) (X.H φ) = X.H (IsAbsZmodEqPred2 (primeDef_232 p 0 1) φ) := fun φ hφ => X.prop_fld_2368 _ φ hφ
  simp only [ConvexMeasureNs34.convex_measure_eq_lem_6218]
  rw [convex_measure_eq_lem_6536 X, convex_measure_eq_lem_5948 X (matrix_linear_eq_of_zmod_lem_28 s), h_eq_hyp_1016, h_eq_hyp_7700 _ (matrix_linear_ne_zero_lem_766 (matrix_linear_ne_zero_of_zmod_lem_20 s)),
    X.prop_fld_178 _ _ (matrix_linear_ne_zero_lem_390 (matrix_linear_eq_of_zmod_lem_28 s)), convex_measure_eq_lem_5090]
  induction s using OnePoint.rec with
  | infty =>
    simp only [h₁, absZmodDef_42, absZmodDef_34, matrix_linear_eq_lem_8736, zmod_eq_lem_1004, primeDef_232, matrix_linear_eq_lem_7648, zmod_eq_lem_754,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
  | coe t =>
    rw [h₂ t, neg_one_mul, zmod_eq_lem_366, zmod_eq_lem_622, X.convex_measure_eq_lem_2454 _ _ (by simp),
      X.convex_measure_ne_zero_lem_106 _ _ (by simp)]
theorem abs_eq_lem_738 (i : ℕ) : X.IsMatrixLinearEqPred1266 0 (X.f i) := by
  refine X.matrix_linear_eq_lem_12230.matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 0) (by simp) (matrix_linear_ne_zero_lem i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact Or.inr ⟨1, by simp⟩
  · exact Or.inl (by simp [matrix_linear_eq_lem_896, Ne.symm hi])
theorem abs_eq_lem_248 (i : ℕ) : X.IsMatrixLinearEqPred1266 0 (X.h i) := by
  refine X.matrix_linear_eq_lem_12230.matrix_linear_prop_of_zmod_lem_30 (convex_measure_eq_lem_5268 0) (by simp) (convex_measure_eq_lem_5268 i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact Or.inr ⟨1, by simp⟩
  · exact Or.inl (by simp [matrix_linear_eq_lem_896, hi])
theorem convex_measure_eq_lem_6922 (i : ℕ) : ConvexMeasureNs1122 (X.f 0) (X.h 0) (X.f i) := X.matrix_linear_eq_lem_3368.convex_measure_iff_lem_44.1 (abs_eq_lem_738 X i)
theorem convex_measure_eq_lem_764 (i : ℕ) : ConvexMeasureNs1122 (X.f 0) (X.h 0) (X.h i) := X.matrix_linear_eq_lem_3368.convex_measure_iff_lem_44.1 (abs_eq_lem_248 X i)
theorem convex_measure_eq_lem_1374 : X.IsMatrixLinearEqPred1266 0 X.V := X.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 (abs_eq_lem_738 X 0) (abs_eq_lem_738 X 1)
theorem convex_measure_eq_lem_866 : X.IsMatrixLinearEqPred1266 0 X.V' := X.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 (abs_eq_lem_248 X 0) (abs_eq_lem_248 X 1)
theorem convex_measure_eq_lem_6226 (s) : FilteredRingGrading.WittSubspacePointsNs4 X.V X.V' (X.F (absZmodDef_34 s)) := (X.matrix_linear_eq_lem_12230.matrix_linear_prop_lem_852 s).2.1
theorem convex_measure_eq_lem_6888 : ConvexMeasureNs1122 X.V X.V' (X.f 0) :=
  X.matrix_linear_ne_zero_lem_712.convex_measure_iff_lem_44.1 (by simpa only [zmod_eq_lem_100] using convex_measure_eq_lem_6226 X (0 : ZMod p))
theorem convex_measure_eq_lem_5306 : ConvexMeasureNs1122 X.V X.V' (X.h 0) :=
  X.matrix_linear_ne_zero_lem_712.convex_measure_iff_lem_44.1 (X.matrix_linear_eq_lem_12230.matrix_linear_prop_lem_852 OnePoint.infty).2.2
theorem convex_measure_eq_lem_2672 : X.f 1 = X.h 0 ⊞₂ X.V := by
  have h := X.matrix_linear_eq_lem_3368.convex_measure_eq_lem_4070 (abs_eq_lem_738 X 1)
  rw [convex_measure_eq_lem_5090 (X.f 1) (X.f 0), convex_measure_eq_lem_5090 (X.f 0 ⊞₂ X.f 1) (X.h 0)] at h
  exact h.symm
theorem convex_measure_eq_zero_lem_640 : X.h 1 = X.f 0 ⊞₂ X.V' := by
  have h := X.matrix_linear_eq_lem_3368.symm.convex_measure_eq_lem_4070 (abs_eq_lem_248 X 1).symm
  rw [convex_measure_eq_lem_5090 (X.h 1) (X.h 0), convex_measure_eq_lem_5090 (X.h 0 ⊞₂ X.h 1) (X.f 0)] at h
  exact h.symm
private theorem convex_measure_eq_zero_lem_660 : norm_integral_eq_of_measurable_lem X.V ^ 2 = 2 * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 := by
  rw [ConvexMeasureNs34.V, convex_measure_le_lem_3988, X.matrix_linear_eq_lem_3124 (matrix_linear_ne_zero_lem 1), X.prop_fld_870]
  ring
theorem convex_measure_eq_zero_lem_782 (s) : tensorLiouvilleDef_126 X.V (X.convex_measure_eq_lem_6218 s) = 0 := by
  classical
  have h := congrArg (fun x => norm_integral_eq_of_measurable_lem x ^ 2) (X.matrix_linear_eq_lem_5148 s).1
  have hl : tensorLiouvilleDef_126 (X.convex_measure_eq_lem_6218 s) (X.convex_measure_eq_lem_6218 s) = convex_measure_eq_lem_828 X X / 2 := by simpa using X.matrix_linear_eq_lem_12230.matrix_linear_eq_lem_4708 s s
  simp only [convex_measure_le_lem_3988, convex_measure_eq_lem_6884, X.matrix_linear_eq_lem_3124 (matrix_linear_ne_zero_of_zmod_lem_20 s), convex_measure_eq_lem_5064, mul_pow,
    convex_measure_eq_zero_lem_660] at h
  rw [convex_measure_eq_zero_lem_266, convex_measure_eq_lem_828, convex_measure_eq_zero_lem_266] at hl
  rw [convex_measure_eq_lem_500]
  push_cast at h
  linarith
theorem convex_measure_eq_lem_2226 (s) : tensorLiouvilleDef_126 (X.F (absZmodDef_34 s)) X.V = norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 := by
  have hV := X.matrix_linear_ne_zero_lem_712.smul (1 / 2 : ℝ≥0)
  have hx := X.matrix_linear_ne_zero_lem_712.convex_measure_eq_lem_2440 (X.matrix_linear_eq_lem_12230.matrix_linear_prop_lem_852 s).1 (1 / 2 : ℝ≥0)
  have hz := X.matrix_linear_ne_zero_lem_712.convex_measure_eq_lem_2440 X.matrix_linear_ne_zero_lem_712.convex_measure_eq_lem_3640 (1 / 2 : ℝ≥0)
  rw [← (X.matrix_linear_eq_lem_5148 s).1, convex_measure_eq_lem_500, hV.convex_measure_le_lem_3684 hx hz, convex_measure_eq_zero_lem_782, convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, convex_measure_eq_zero_lem_660]
  push_cast
  ring
theorem convex_measure_exists_lem_520 (s) : tensorLiouvilleDef_126 (X.F (absZmodDef_34 s)) (X.f 2) = 0 := by
  refine X.matrix_linear_eq_lem_12230.matrix_linear_eq_zero_of_lin_indep_zmod_lem_2 (LinearIndependent.pair_iff.2 fun r t h => ?_)
  have h2 : (r • absZmodDef_34 s + t • e p 2) 2 = 0 := by rw [h]; rfl
  have hs : absZmodDef_34 s 2 = 0 := by cases s <;> simp [absZmodDef_34, e]
  have ht : t = 0 := by simpa [hs, e] using h2
  subst ht
  exact ⟨by simpa [matrix_linear_ne_zero_of_zmod_lem_20 s] using h, rfl⟩
theorem convex_measure_eq_zero_lem_302 (s) : tensorLiouvilleDef_126 (X.F (absZmodDef_34 s)) (X.h 2) = 0 := by
  rw [X.matrix_linear_eq_lem_12230.integral_eq_lem_466 (convex_measure_eq_lem_5268 2) (matrix_linear_ne_zero_of_zmod_lem_20 s)]
  have hs : IsZmodEventuallyPred p 2 (absZmodDef_34 s) = 0 := by cases s <;> simp [absZmodDef_34, matrix_linear_eq_lem_896]
  simp [hs]

end ConvexMeasureNs1730
end PlacedTensorLiouville.MatrixLinearNs370

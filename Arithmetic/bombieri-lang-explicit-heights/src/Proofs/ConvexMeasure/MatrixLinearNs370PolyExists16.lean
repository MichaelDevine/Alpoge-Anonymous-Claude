module

public import Proofs.ConvexMeasure.MatrixLinearNs370AbsZmod4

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
theorem convex_measure_lt_lem_198 (v : ArtinGaloisStruct14 p) : absZmodDef_4 v = poly_exists_lem_16 (e p 0) (zmodDef_72 matrixLinearDef_636 v) := funext fun s => by cases s <;> rfl
theorem convex_measure_lt_lem_260 : absZmodDef_34 = poly_exists_lem_16 (e p 0) (e p 1) := funext fun s => by cases s <;> rfl
theorem zmod_eq_lem_36 : absZmodDef_4 (e p 0) = absZmodDef_34 := by rw [convex_measure_lt_lem_198, convex_measure_lt_lem_260, matrix_linear_eq_lem_4856, zmod_eq_lem_886]
theorem zmod_eq_lem_100 : absZmodDef_34 ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [absZmodDef_34]
theorem convex_measure_eq_zero_lem_590 (g : MatrixLinearNs2728 p) (u w : ArtinGaloisStruct14 p) (s) : g.1 (poly_exists_lem_16 u w s) = poly_exists_lem_16 (g.1 u) (g.1 w) s := by
  cases s <;> simp [poly_exists_lem_16]
theorem convex_measure_ne_zero_lem_36 (v : ArtinGaloisStruct14 p) : IsZmodEventuallyPred p 0 (zmodDef_72 matrixLinearDef_636 v) = 0 :=
  Finsupp.mapDomain_of_notMem_range v 0 (by simp)
theorem abs_exists_lem_502 {v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) (s) : absZmodDef_4 v s ≠ 0 := by
  cases s with
  | infty => exact fun h => core_arithmetic_eq_lem_15176 (inj_eq_lem_320 matrixLinearDef_636 (h.trans (map_zero _).symm))
  | coe s => exact fun h => by simpa [absZmodDef_4, convex_measure_ne_zero_lem_36] using congrArg (IsZmodEventuallyPred p 0) h
theorem convex_measure_eq_lem_6356 {u : ArtinGaloisStruct14 p} {i : ℕ} (h : IsZmodEventuallyPred p i u = 1) : ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = u := by
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 ![u] ![IsZmodEventuallyPred p i] (by simp [convex_measure_eq_lem_5268]) (by simp [h])
  exact ⟨g, (hg 0).1⟩
theorem abs_eq_of_zmod_lem_4 (s : OnePoint (ZMod p)) : ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = absZmodDef_34 s := by
  cases s with
  | infty => exact convex_measure_eq_lem_6356 (i := 1) (by simp [absZmodDef_34])
  | coe s => exact convex_measure_eq_lem_6356 (i := 0) (by simp [absZmodDef_34])
theorem convex_measure_eq_lem_2122 {u w : ArtinGaloisStruct14 p} {i k : ℕ} (h₁ : IsZmodEventuallyPred p i u = 1) (h₂ : IsZmodEventuallyPred p i w = 0) (h₃ : IsZmodEventuallyPred p k u = 0)
    (h₄ : IsZmodEventuallyPred p k w = 1) : ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = u ∧ g.1 (e p 1) = w := by
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 ![u, w] ![IsZmodEventuallyPred p i, IsZmodEventuallyPred p k] (by simp [convex_measure_eq_lem_5268])
    (by simp [h₁, h₂, h₃, h₄])
  exact ⟨g, (hg 0).1, (hg 1).1⟩
theorem zmod_exists_lem_46 (g : MatrixLinearNs2728 p) (v : ArtinGaloisStruct14 p) (s) : (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g).1 (absZmodDef_4 v s) = absZmodDef_4 (g.1 v) s := by
  rw [convex_measure_lt_lem_198, convex_measure_lt_lem_198, convex_measure_eq_zero_lem_590, matrix_linear_eq_lem_5276, matrix_linear_eq_lem_11764 matrixLinearDef_636 g (by simp)]

theorem abs_zmod_exists_lem (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  cases s with
  | infty => exact ⟨(0 : ZMod p), (1 : ZMod p), by simp⟩
  | coe s => exact ⟨OnePoint.infty, (s + 1 : ZMod p), by simp⟩
theorem zmod_eq_lem_928 {r : ZMod p} (hr : r ≠ 0) : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p) :=
  ⟨.mkOfDetNeZero !![r, 0; 0, 1] (by simpa using hr), by simp [OnePoint.smul_infty_eq_ite],
    fun s => by simp [OnePoint.smul_some_eq_ite]⟩
theorem zmod_ne_zero_lem_102 : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
      γ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, s ≠ 0 → γ • (s : OnePoint (ZMod p)) = (s⁻¹ : ZMod p) :=
  ⟨.mkOfDetNeZero !![0, 1; 1, 0] (by simp), by simp [OnePoint.smul_infty_eq_ite],
    by simp [OnePoint.smul_some_eq_ite], fun s hs => by simp [OnePoint.smul_some_eq_ite, hs]⟩
theorem artin_galois_eq_lem_5160 (s : OnePoint (ZMod p)) : ∃ (g : MatrixLinearNs2728 p) (γ : GL (Fin 2) (ZMod p)),
    γ • ((0 : ZMod p) : OnePoint (ZMod p)) = s ∧
      ∀ (Y : ConvexMeasureNs34 a) c, a.convexMeasureDef_370 g (Y.F (absZmodDef_34 c)) = Y.F (absZmodDef_34 (γ • c)) := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := abs_zmod_exists_lem ((0 : ZMod p) : OnePoint (ZMod p))
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := abs_zmod_exists_lem s
  obtain ⟨g, γ, π, hs, -, -, hπ, -, hg⟩ := MatrixLinearNs2728.zmod_ne_zero_of_matrix_lem h₁ h₂ h₃ h₁' h₂' h₃'
  refine ⟨g, γ, (hπ _).symm.trans hs, fun Y c => ?_⟩
  obtain ⟨⟨r, hr, eq⟩, -⟩ := hg c
  rw [Y.prop_fld_178 g _ (matrix_linear_ne_zero_of_zmod_lem_20 c), eq, Y.convex_measure_eq_lem_2454 r _ hr, hπ]

variable (X : ConvexMeasureNs34 a)
theorem convex_measure_eq_lem_1458 (g : MatrixLinearNs2728 p) : a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) (X.f 0) = X.f 0 := by
  rw [f, X.prop_fld_178 _ _ (matrix_linear_ne_zero_lem 0), matrix_linear_eq_lem_11764 matrixLinearDef_636 g (by simp)]
theorem convex_measure_eq_lem_3106 (g : MatrixLinearNs2728 p) : a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) (X.h 0) = X.h 0 :=
  (X.prop_fld_2368 _ _ (convex_measure_eq_lem_5268 0)).trans (congrArg X.H (matrix_linear_eq_lem_11004 matrixLinearDef_636 g (by simp)))
theorem convex_measure_eq_lem_3572 (i k n : ℕ) : a.convexMeasureDef_370 (primeDef_232 p i k) (X.f n) = X.f (Equiv.swap i k n) := by
  rw [f, X.prop_fld_178 _ _ (matrix_linear_ne_zero_lem n), primeDef_232, matrix_linear_eq_lem_7648]
theorem zmod_ne_zero_lem_76 (i k n : ℕ) : a.convexMeasureDef_370 (primeDef_232 p i k) (X.h n) = X.h (Equiv.swap i k n) :=
  (X.prop_fld_2368 _ _ (convex_measure_eq_lem_5268 n)).trans (congrArg X.H (zmod_eq_lem_754 _ _ n))
theorem convex_measure_eq_of_zmod_lem_626 {r : ZMod p} (hr : r ≠ 0) {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p)) (v : ArtinGaloisStruct14 p) (s) :
    X.F (absZmodDef_4 (r • v) s) = X.F (absZmodDef_4 v (γ • s)) := by
  cases s with
  | infty => simp only [h₁, absZmodDef_4, _root_.map_smul, X.convex_measure_eq_lem_2454 r _ hr]
  | coe s => simp only [h₂, absZmodDef_4, _root_.map_smul, _root_.smul_smul, mul_comm]
theorem convex_measure_eq_of_zmod_lem_60 {γ : GL (Fin 2) (ZMod p)} (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (-1 * s : ZMod p)) (s) :
    a.convexMeasureDef_370 (primeDef_232 p 0 1) (X.det_sum_exists_lem.convex_measure_eq_lem_6218 s) = X.convex_measure_eq_lem_6218 (γ • s) := by
  have form := matrix_linear_ne_zero_lem_766 (matrix_linear_ne_zero_of_zmod_lem_20 s)
  have vec := matrix_linear_ne_zero_lem_390 (matrix_linear_eq_of_zmod_lem_28 s)
  rw [convex_measure_eq_lem_6218, convex_measure_eq_lem_6218, convex_measure_eq_lem_6536, convex_measure_eq_lem_5948 X (matrix_linear_eq_of_zmod_lem_28 s), ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_zero_lem_1064, convex_measure_eq_lem_1150, convex_measure_eq_lem_5090]
  change _ • (a.convexMeasureDef_370 _ _ ⊞₂ a.convexMeasureDef_370 _ _) = _
  rw [X.prop_fld_178 _ _ vec, X.prop_fld_2368 _ _ form]
  have he (n) : (primeDef_232 p 0 1).1 (e p n) = e p (Equiv.swap 0 1 n) := matrix_linear_eq_lem_7648 _ _ n
  have hs (n) : IsZmodEventuallyPred p n ∘ₗ (primeDef_232 p 0 1).1.symm.toLinearMap = IsZmodEventuallyPred p (Equiv.swap 0 1 n) := zmod_eq_lem_754 _ _ n
  cases s with
  | infty => simp [h₁, absZmodDef_34, absZmodDef_42, he, hs]
  | coe s =>
    have ne : s • e p 0 + (-1 : ZMod p) • e p 1 ≠ 0 := fun h => by simpa using congrArg (IsZmodEventuallyPred p 1) h
    have vec : matrixLinearDef_976 (absZmodDef_42 (s : OnePoint (ZMod p))) = s • e p 0 + (-1 : ZMod p) • e p 1 := by
      rw [← matrix_linear_ne_zero_lem_380 ne, zmod_eq_lem_382, matrix_linear_eq_of_zmod_lem_158, matrix_linear_eq_of_zmod_lem_158, zmod_eq_lem_1004, zmod_eq_lem_1004, neg_one_smul,
        ← sub_eq_add_neg]
      rfl
    have neg : (-1 : ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero
    rw [h₂, vec, ← X.convex_measure_eq_lem_2454 (-1) (absZmodDef_34 _) neg, ← X.convex_measure_ne_zero_lem_106 (-1) (absZmodDef_42 _) neg]
    simp [absZmodDef_34, absZmodDef_42, he, hs, zmod_eq_lem_382, matrix_linear_eq_of_zmod_lem_158, LinearMap.add_comp, LinearMap.smul_comp, add_comm,
      sub_eq_add_neg]

theorem abs_eq_lem_738 (i : ℕ) : X.IsMatrixLinearEqPred1266 0 (X.f i) := by
  refine X.matrix_linear_eq_lem_12230.matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 0) (by simp) (matrix_linear_ne_zero_lem i) ?_
  rcases eq_or_ne 0 i with rfl | hi
  · exact .inr ⟨1, (_root_.one_smul _ _).symm⟩
  · exact .inl (by simp [hi])
theorem abs_eq_lem_248 (i : ℕ) : X.IsMatrixLinearEqPred1266 0 (X.h i) := by
  refine X.matrix_linear_eq_lem_12230.matrix_linear_prop_of_zmod_lem_30 (convex_measure_eq_lem_5268 0) (by simp) (convex_measure_eq_lem_5268 i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact .inr ⟨1, (_root_.one_smul _ _).symm⟩
  · exact .inl (by simp [hi])
theorem convex_measure_eq_lem_6922 (i : ℕ) : ConvexMeasureNs1122 (X.f 0) (X.h 0) (X.f i) := (X.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (abs_eq_lem_738 X i)
theorem convex_measure_eq_lem_764 (i : ℕ) : ConvexMeasureNs1122 (X.f 0) (X.h 0) (X.h i) := (X.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (abs_eq_lem_248 X i)
theorem convex_measure_eq_lem_1374 : X.IsMatrixLinearEqPred1266 0 X.V := (X.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).2 (ConvexMeasureNs1122.box X.matrix_linear_eq_lem_3368 (convex_measure_eq_lem_6922 X 0) (convex_measure_eq_lem_6922 X 1))
theorem convex_measure_eq_lem_866 : X.IsMatrixLinearEqPred1266 0 X.V' := (X.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).2 (ConvexMeasureNs1122.box X.matrix_linear_eq_lem_3368 (convex_measure_eq_lem_764 X 0) (convex_measure_eq_lem_764 X 1))
theorem convex_measure_eq_lem_6226 (s) : FilteredRingGrading.WittSubspacePointsNs4 X.V X.V' (X.F (absZmodDef_34 s)) := (X.matrix_linear_eq_lem_12230.matrix_linear_prop_lem_852 s).2.1
theorem convex_measure_eq_lem_6888 : ConvexMeasureNs1122 X.V X.V' (X.f 0) := by
  have := convex_measure_eq_lem_6226 X (0 : ZMod p)
  rw [zmod_eq_lem_100] at this
  exact (X.matrix_linear_ne_zero_lem_712.polynomial_rings_iff_lem_330 _).1 this
theorem convex_measure_eq_lem_5306 : ConvexMeasureNs1122 X.V X.V' (X.h 0) := (X.matrix_linear_ne_zero_lem_712.polynomial_rings_iff_lem_330 _).1 (X.matrix_linear_eq_lem_12230.matrix_linear_prop_lem_852 OnePoint.infty).2.2
theorem convex_measure_eq_lem_2672 : X.f 1 = X.h 0 ⊞₂ X.V := by
  rw [convex_measure_eq_lem_5090, V, convex_measure_eq_lem_5090 (X.f 0), ConvexMeasureNs1122.witt_subspace_prop_lem_2 X.matrix_linear_eq_lem_3368 (convex_measure_eq_lem_6922 X 1)]
theorem convex_measure_eq_zero_lem_640 : X.h 1 = X.f 0 ⊞₂ X.V' := by
  rw [convex_measure_eq_lem_5090, V', convex_measure_eq_lem_5090 (X.h 0), ConvexMeasureNs1122.witt_subspace_prop_lem_2 ((convex_measure_eq_lem_5090 _ _).trans X.matrix_linear_eq_lem_3368) (convex_measure_eq_lem_764 X 1).symm]
theorem convex_measure_eq_zero_lem_782 (s) : tensorLiouvilleDef_126 X.V (X.convex_measure_eq_lem_6218 s) = 0 := by
  have par (s) : ConvexMeasureNs1122 X.V X.V' (X.convex_measure_eq_lem_6218 s) := (X.matrix_linear_ne_zero_lem_712.polynomial_rings_iff_lem_330 _).1 (X.matrix_linear_eq_lem_12230.matrix_linear_prop_lem_852 s).1
  have pair {s t} (h : s ≠ t) : tensorLiouvilleDef_126 X.V (X.convex_measure_eq_lem_6218 s) + tensorLiouvilleDef_126 X.V (X.convex_measure_eq_lem_6218 t) = 0 := by
    rw [← ConvexMeasureNs1122.convex_measure_eq_lem_5946 X.matrix_linear_ne_zero_lem_712 (par s) (par t), show X.convex_measure_eq_lem_6218 s ⊞₂ X.convex_measure_eq_lem_6218 t = 0 from X.matrix_linear_eq_lem_6532 h, convex_measure_eq_zero_lem_128]
  obtain ⟨t, u, h₁, h₂, h₃⟩ := abs_zmod_exists_lem s
  linarith [pair h₁, pair h₂, pair h₃]
theorem convex_measure_eq_lem_2226 (s) : tensorLiouvilleDef_126 (X.F (absZmodDef_34 s)) X.V = norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 := by
  have par : ConvexMeasureNs1122 X.V X.V' (X.convex_measure_eq_lem_6218 s) := (X.matrix_linear_ne_zero_lem_712.polynomial_rings_iff_lem_330 _).1 (X.matrix_linear_eq_lem_12230.matrix_linear_prop_lem_852 s).1
  have h_step_hyp_6102 : norm_integral_eq_of_measurable_lem X.V ^ 2 = 2 * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 := by
    rw [V, convex_measure_le_lem_3988, X.prop_fld_870, X.matrix_linear_eq_lem_3124 (matrix_linear_ne_zero_lem 1)]; ring
  rw [← (X.matrix_linear_eq_lem_5148 s).1, convex_measure_eq_lem_500, ConvexMeasureNs1122.convex_measure_eq_lem_5946 X.matrix_linear_ne_zero_lem_712 par ((convex_measure_eq_lem_1828 X.matrix_linear_ne_zero_lem_712).smul _), convex_measure_eq_zero_lem_782,
    convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, h_step_hyp_6102]
  push_cast; ring
theorem convex_measure_exists_lem_520 (s) : tensorLiouvilleDef_126 (X.F (absZmodDef_34 s)) (X.f 2) = 0 := by
  obtain ⟨g, h₀, h₁⟩ : ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = absZmodDef_34 s ∧ g.1 (e p 1) = e p 2 := by
    cases s with
    | infty => exact convex_measure_eq_lem_2122 (i := 1) (k := 2) (by simp [absZmodDef_34]) (by simp) (by simp [absZmodDef_34]) (by simp)
    | coe s => exact convex_measure_eq_lem_2122 (i := 0) (k := 2) (by simp [absZmodDef_34]) (by simp) (by simp [absZmodDef_34]) (by simp)
  rw [f, ← h₀, ← h₁, ← X.prop_fld_178 _ _ (matrix_linear_ne_zero_lem 0), ← X.prop_fld_178 _ _ (matrix_linear_ne_zero_lem 1), ConvexMeasureNs1594.convexMeasureDef_370, ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_lem_2520, X.prop_fld_870]
theorem convex_measure_eq_zero_lem_302 (s) : tensorLiouvilleDef_126 (X.F (absZmodDef_34 s)) (X.h 2) = 0 := by
  classical
  rw [h, X.matrix_linear_eq_lem_12230.integral_eq_lem_466 (convex_measure_eq_lem_5268 2) (matrix_linear_ne_zero_of_zmod_lem_20 s), ite_eq_left (by cases s <;> simp [absZmodDef_34])]

end ConvexMeasureNs1730
end PlacedTensorLiouville.MatrixLinearNs370

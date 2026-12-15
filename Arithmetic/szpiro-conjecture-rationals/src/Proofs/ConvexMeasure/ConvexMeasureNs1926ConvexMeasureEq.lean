module

public import Proofs.ConvexMeasure.ConvexMeasureNs1926ZmodNe4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMem

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1926
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {X Y Z : ConvexMeasureNs34 a}

theorem convex_measure_eq_lem_3124 (h : ConvexMeasureNs92 Z X) (s) : ConvexMeasureNs1122 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') (Z.convex_measure_eq_lem_6218 s) :=
  (X.matrix_linear_ne_zero_lem_712.convex_measure_iff_lem_44.1 (h.matrix_linear_prop_lem_852 s).1).abs_eq_lem_10 _
theorem convex_measure_prop_lem_1724 (h : ConvexMeasureNs92 Z X) : ConvexMeasureNs1122 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V) ∧
    ConvexMeasureNs1122 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V') := by
  obtain ⟨-, f₀, h₁⟩ := h.matrix_linear_prop_lem_852 (0 : ZMod p)
  obtain ⟨-, f₁, h₀⟩ := h.matrix_linear_prop_lem_852 OnePoint.infty
  rw [zmod_eq_lem_100] at f₀
  rw [zmod_exists_lem_4] at h₁
  exact ⟨((X.matrix_linear_ne_zero_lem_712.convex_measure_iff_lem_44.1 (X.matrix_linear_ne_zero_lem_712.convex_measure_eq_lem_6714 f₀ f₁)).abs_eq_lem_10 _).smul _,
    ((X.matrix_linear_ne_zero_lem_712.convex_measure_iff_lem_44.1 (X.matrix_linear_ne_zero_lem_712.convex_measure_eq_lem_6714 h₀ h₁)).abs_eq_lem_10 _).smul _⟩

def convexMeasureDef_318 (Z X : ConvexMeasureNs34 a) : M.F := (1 / 2 : ℝ≥0) • Z.V ⊞₂ (1 / 2 : ℝ≥0) • X.V'

theorem convex_measure_eq_lem_4860 (h : ConvexMeasureNs92 Z X) (s t) :
    Z.F (absZmodDef_34 s) ⊞₂ X.H (absZmodDef_42 t) = (Z.convex_measure_eq_lem_6218 s ⊞₂ X.convex_measure_eq_lem_6218 t) ⊞₂ convexMeasureDef_318 Z X := by
  rw [← (Z.matrix_linear_eq_lem_5148 s).1, ← (X.matrix_linear_eq_lem_5148 t).2]
  exact ConvexMeasureNs1122.convex_measure_eq_lem_4540 (Z.matrix_linear_ne_zero_lem_712.smul _) (X.matrix_linear_ne_zero_lem_712.smul _).symm (convex_measure_eq_lem_3124 Z.matrix_linear_eq_lem_12230 s) (convex_measure_eq_lem_3124 h.symm t)
    (convex_measure_eq_lem_3124 h s).symm (convex_measure_eq_lem_3124 X.matrix_linear_eq_lem_12230 t).symm (convex_measure_prop_lem_1724 h).1.symm

theorem convex_measure_eq_lem_3954 (h : ConvexMeasureNs92 Z X) {s t} (hst : s ≠ t) :
    (Z.F (absZmodDef_34 s) ⊞₂ X.H (absZmodDef_42 t)) ⊞₂ (Z.F (absZmodDef_34 t) ⊞₂ X.H (absZmodDef_42 s)) = convexMeasureDef_318 Z X ⊞₂ convexMeasureDef_318 Z X := by
  obtain ⟨matrix_linear_eq_lem_3368, par⟩ := convex_measure_eq_zero_lem_826 (X.matrix_linear_ne_zero_lem_712.smul (1 / 2)).symm (Z.matrix_linear_ne_zero_lem_712.smul (1 / 2)) (convex_measure_prop_lem_1724 h).1.symm
    (convex_measure_prop_lem_1724 h).2.symm
  have abs_le_lem_984 := fun s t => ConvexMeasureNs1122.box matrix_linear_eq_lem_3368 (par _ (convex_measure_eq_lem_3124 h s).symm (convex_measure_eq_lem_3124 Z.matrix_linear_eq_lem_12230 s))
    (par _ (convex_measure_eq_lem_3124 X.matrix_linear_eq_lem_12230 t).symm (convex_measure_eq_lem_3124 h.symm t))
  have zero := (convex_measure_eq_zero_lem_826 (X.matrix_linear_eq_lem_6532 hst.symm) (Z.matrix_linear_eq_lem_6532 hst) (convex_measure_eq_lem_4784 h hst).symm (convex_measure_eq_lem_4784 h hst.symm)).1
  rw [convex_measure_eq_lem_4860 h, convex_measure_eq_lem_4860 h, convexMeasureDef_318,
    ConvexMeasureNs1122.convex_measure_eq_lem_4540 matrix_linear_eq_lem_3368 matrix_linear_eq_lem_3368 (abs_le_lem_984 s t) (abs_le_lem_984 t s) (abs_le_lem_984 s t) (abs_le_lem_984 t s) (convex_measure_eq_lem_1828 matrix_linear_eq_lem_3368), zero, convex_measure_eq_lem_2438]

theorem ConvexMeasureNs354.CombinatoricsGraphNs350 (hf : ConvexMeasureNs354 Z X) (h : ConvexMeasureNs92 Z X) {s t u} (hst : s ≠ t) (artin_galois_eq_lem_9628 : s ≠ u) :
    Z.F (absZmodDef_34 s) ⊞₂ X.H (absZmodDef_42 t) = Z.F (absZmodDef_34 s) ⊞₂ X.H (absZmodDef_42 u) := by
  rw [convex_measure_eq_lem_4860 h, convex_measure_eq_lem_4860 h, hf s t u hst artin_galois_eq_lem_9628]

theorem convex_measure_eq_lem_1158 {d : ArtinGaloisStruct14 p} {φ φ' : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (hφ' : MatrixLinearNs2146 p φ') (hd : φ d = 1)
    (hd' : φ' d = 1) (ne : φ ≠ φ') :
    ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = d ∧ IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0) = φ ∧ IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0 - IsZmodEventuallyPred p 1) = φ' := by
  have hψ : MatrixLinearNs2146 p (φ - φ') := ⟨sub_ne_zero.2 ne, by
    filter_upwards [hφ.2, hφ'.2] with n h₁ h₂
    simp [h₁, h₂]⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := LinearMap.surjective_of_ne_zero hψ.1 1
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 ![d, v - φ v • d] ![φ, φ - φ'] (by simp [Fin.forall_fin_two, hφ, hψ])
    (by simpa [Fin.forall_fin_two, hd, hd'] using core_arithmetic_eq_lem_15176)
  refine ⟨g, (hg 0).1, (hg 0).2, ?_⟩
  rw [IsAbsZmodEqPred2, LinearMap.sub_comp]
  exact (congrArg₂ (· - ·) (hg 0).2 (hg 1).2).trans (sub_sub_cancel φ φ')

theorem ConvexMeasureNs354.sum_eq_lem_32 (hf : ConvexMeasureNs354 Z X) (h : ConvexMeasureNs92 Z X) {d : ArtinGaloisStruct14 p} {φ φ' : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ)
    (hφ' : MatrixLinearNs2146 p φ') (hd : φ d ≠ 0) (hd' : φ' d ≠ 0) : Z.F d ⊞₂ X.H φ = Z.F d ⊞₂ X.H φ' := by
  rw [← X.convex_measure_ne_zero_lem_106 _ φ (inv_ne_zero hd), ← X.convex_measure_ne_zero_lem_106 _ φ' (inv_ne_zero hd')]
  by_contra ne
  obtain ⟨g, h₀, h₁, h₂⟩ := convex_measure_eq_lem_1158 (d := d) (hφ.smul (inv_ne_zero hd)) (hφ'.smul (inv_ne_zero hd'))
    (by simp [hd]) (by simp [hd']) fun e => ne (by rw [e])
  have key := congrArg (a.convexMeasureDef_370 g) (hf.CombinatoricsGraphNs350 h zmod_ne_lem_4 zero_ne_one')
  rw [core_arithmetic_eq_lem_24402, core_arithmetic_eq_lem_24402, Z.prop_fld_178 g _ (matrix_linear_ne_zero_of_zmod_lem_20 _), X.prop_fld_2368 g _ (matrix_linear_eq_of_zmod_lem_28 _), X.prop_fld_2368 g _ (matrix_linear_eq_of_zmod_lem_28 _),
    zmod_eq_lem_100, zmod_eq_lem_298, h₀] at key
  exact ne (h₁ ▸ h₂ ▸ key)

def convexMeasureDef_798 (d : ArtinGaloisStruct14 p) : PolynomialRingsNs232 p := Classical.epsilon fun φ => MatrixLinearNs2146 p φ ∧ φ d ≠ 0
theorem convex_measure_ne_zero_lem_38 {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : MatrixLinearNs2146 p (convexMeasureDef_798 d) ∧ convexMeasureDef_798 d d ≠ 0 := by
  obtain ⟨φ, hφ, h⟩ := matrix_linear_eq_of_lin_indep_zmod_lem_18 ![d] (by simpa using hd)
  exact Classical.epsilon_spec (p := fun φ => MatrixLinearNs2146 p φ ∧ φ d ≠ 0)
    ⟨φ 0, hφ 0, by simpa using (h 0 0).trans_ne one_ne_zero⟩
def convexMeasureDef_568 (Z X : ConvexMeasureNs34 a) (d : ArtinGaloisStruct14 p) : M.F := Z.F d ⊞₂ X.H (convexMeasureDef_798 d)

section MatrixLinearNs2836
variable (hf : ConvexMeasureNs354 Z X) (h : ConvexMeasureNs92 Z X)
include hf h
theorem ConvexMeasureNs354.convex_measure_eq_lem_1402 {d : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (hd : φ d ≠ 0) :
    convexMeasureDef_568 Z X d = Z.F d ⊞₂ X.H φ := by
  have hd' := convex_measure_ne_zero_lem_38 (d := d) fun e => hd (by rw [e, map_zero])
  exact hf.sum_eq_lem_32 h hd'.1 hφ hd'.2 hd
theorem ConvexMeasureNs354.convex_measure_ne_zero_lem_78 (i : ℕ) : convexMeasureDef_568 Z X (e p i) = Z.f i ⊞₂ X.h i :=
  hf.convex_measure_eq_lem_1402 h (convex_measure_eq_lem_5268 i) (by simp)
theorem ConvexMeasureNs354.convex_measure_eq_lem_6844 (g : MatrixLinearNs2728 p) (d) (hd : d ≠ 0) : a.convexMeasureDef_370 g (convexMeasureDef_568 Z X d) = convexMeasureDef_568 Z X (g.1 d) := by
  obtain ⟨hφ, h₁⟩ := convex_measure_ne_zero_lem_38 hd
  rw [hf.convex_measure_eq_lem_1402 h (d := g.1 d) (hφ.IsAbsZmodEqPred2 g) (by simpa using h₁), convexMeasureDef_568, core_arithmetic_eq_lem_24402, Z.prop_fld_178 g d hd, X.prop_fld_2368 g _ hφ]
theorem ConvexMeasureNs354.abs_eq_of_zmod_lem_8 (c : ZMod p) (d) (hc : c ≠ 0) : convexMeasureDef_568 Z X (c • d) = convexMeasureDef_568 Z X d := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [_root_.smul_zero]
  obtain ⟨hφ, h₁⟩ := convex_measure_ne_zero_lem_38 hd
  rw [hf.convex_measure_eq_lem_1402 h hφ (by simp [hc, h₁]), Z.convex_measure_eq_lem_2454 c d hc, convexMeasureDef_568]
theorem ConvexMeasureNs354.convex_measure_eq_lem_6672 : convexMeasureDef_568 Z X (e p 0 + e p 1) ⊞₂ convexMeasureDef_568 Z X (e p 1) =
    convexMeasureDef_568 Z X (e p 0) ⊞₂ convexMeasureDef_568 Z X (e p 1) := by
  have key : ∀ {s t}, s ≠ t → convexMeasureDef_568 Z X (absZmodDef_34 s) ⊞₂ convexMeasureDef_568 Z X (absZmodDef_34 t) = convexMeasureDef_318 Z X ⊞₂ convexMeasureDef_318 Z X := fun hst => by
    rw [hf.convex_measure_eq_lem_1402 h (matrix_linear_eq_of_zmod_lem_28 _) (mt matrix_linear_iff_of_zmod_lem_2.1 hst.symm),
      hf.convex_measure_eq_lem_1402 h (matrix_linear_eq_of_zmod_lem_28 _) (mt matrix_linear_iff_of_zmod_lem_2.1 hst), convex_measure_eq_lem_3954 h hst]
  have := (key zmod_ne_lem_90.symm).trans (key zmod_ne_lem_4).symm
  rwa [zmod_eq_lem_100, zmod_eq_lem_692] at this
end MatrixLinearNs2836

theorem core_arithmetic_eq_lem_16966 (X : ConvexMeasureNs34 a) (i : ℕ) : FilteredRingGrading.ConvexMeasureShiftNs (X.f i) (X.h i) := X.matrix_linear_eq_zero_lem_88 (convex_measure_eq_lem_5268 i) (by simp)
theorem matrix_linear_le_lem_2182 (h : ConvexMeasureNs92 Z X) (i j : ℕ) : ConvexMeasureNs1122 (X.f i) (X.h i) (Z.f j) :=
  (core_arithmetic_eq_lem_16966 X i).convex_measure_iff_lem_44.1 (h.matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 i) (by simp) (matrix_linear_ne_zero_lem j)
    ((eq_or_ne i j).elim (fun e => .inr ⟨1, by simp [e]⟩) fun ne => .inl (by simp [ne])))
theorem convex_measure_eq_zero_lem_680 (h : ConvexMeasureNs92 Z X) (i j : ℕ) : ConvexMeasureNs1122 (X.f i) (X.h i) (Z.h j) :=
  (core_arithmetic_eq_lem_16966 X i).convex_measure_iff_lem_44.1 (h.matrix_linear_prop_of_zmod_lem_30 (convex_measure_eq_lem_5268 i) (by simp) (convex_measure_eq_lem_5268 j)
    ((eq_or_ne j i).elim (fun e => .inr ⟨1, by simp [e]⟩) fun ne => .inl (by simp [ne])))
theorem convex_measure_eq_zero_lem_492 (h : ConvexMeasureNs92 Z X) {i j : ℕ} (ne : j ≠ i) : tensorLiouvilleDef_126 (Z.f i) (X.h j) = 0 := by
  rw [h.integral_eq_lem_466 (convex_measure_eq_lem_5268 j) (matrix_linear_ne_zero_lem i), ite_eq_left (by simp [ne])]
theorem convex_measure_eq_zero_lem_866 (h : ConvexMeasureNs92 Z X) : tensorLiouvilleDef_126 (Z.f 0) (X.f 1) = 0 := by
  have := matrix_linear_le_lem_2182 h 1 0
  rwa [ConvexMeasureNs1122, convex_measure_eq_zero_lem_492 h one_ne_zero, add_zero] at this
theorem convex_measure_eq_zero_lem_784 (h : ConvexMeasureNs92 Z X) : tensorLiouvilleDef_126 (Z.h 0) (X.h 1) = 0 := by
  have := convex_measure_eq_zero_lem_680 h 1 0
  rwa [ConvexMeasureNs1122, convex_measure_eq_lem_500, convex_measure_eq_zero_lem_492 h.symm zero_ne_one, zero_add] at this

def ConvexMeasureNs354.det_eq_lem_278 (hf : ConvexMeasureNs354 Z X) (h : ConvexMeasureNs92 Z X) : MatrixLinearNs2836 a where
  F := convexMeasureDef_568 Z X
  prop_fld_178 := hf.convex_measure_eq_lem_6844 h
  convex_measure_eq_lem_2454 := hf.abs_eq_of_zmod_lem_8 h
  mean := by rw [hf.convex_measure_ne_zero_lem_78 h, FilteredRingGrading.convex_measure_eq_lem_1062, Z.mean, X.matrix_linear_eq_zero_lem_978 (convex_measure_eq_lem_5268 0), add_zero]
  prop_fld_870 := by
    rw [hf.convex_measure_ne_zero_lem_78 h, hf.convex_measure_ne_zero_lem_78 h, ConvexMeasureNs1122.core_arithmetic_le_lem_5946 (core_arithmetic_eq_lem_16966 X 0).symm (core_arithmetic_eq_lem_16966 X 1).symm (matrix_linear_le_lem_2182 h 0 0).symm
      (matrix_linear_le_lem_2182 h 0 1).symm (convex_measure_eq_zero_lem_680 X.matrix_linear_eq_lem_12230 0 1).symm (matrix_linear_le_lem_2182 h 1 0).symm (matrix_linear_le_lem_2182 h 1 1).symm
      (convex_measure_eq_zero_lem_680 X.matrix_linear_eq_lem_12230 1 0).symm, Z.prop_fld_870, X.prop_fld_784, convex_measure_eq_lem_500, convex_measure_eq_zero_lem_492 h zero_ne_one, convex_measure_eq_zero_lem_492 h one_ne_zero]
    ring
  convex_measure_eq_of_lin_indep_zmod_lem_2 := hf.convex_measure_eq_lem_6672 h

theorem ConvexMeasureNs354.le (hf : ConvexMeasureNs354 Z X) (h : ConvexMeasureNs92 Z X) : Le X Z := by
  have IsArtinGaloisLtPred82 : ∀ i, (hf.det_eq_lem_278 h).F (e p i) = Z.f i ⊞₂ X.h i := hf.convex_measure_ne_zero_lem_78 h
  have coreArithmeticDef_776 : ∀ i, (hf.det_sum_exists_lem.det_eq_lem_278 h.det_sum_exists_lem).F (e p i) = Z.h i ⊞₂ X.f i := fun i =>
    (hf.det_sum_exists_lem.convex_measure_ne_zero_lem_78 h.det_sum_exists_lem i).trans (by rw [convex_measure_eq_lem_1302, convex_measure_eq_lem_6280])
  refine (convex_measure_eq_lem_3956 (hf.det_eq_lem_278 h) (hf.det_sum_exists_lem.det_eq_lem_278 h.det_sum_exists_lem) ?_ ?_).elim fun Y ⟨hF, hH⟩ => ?_
  rotate_left 2
  · have core_arithmetic_prop_lem_288 : ∀ i, Y.f i = Z.f i ⊞₂ X.h i := fun i => (hF _).trans (IsArtinGaloisLtPred82 i)
    have yh : ∀ i, Y.h i = Z.h i ⊞₂ X.f i := fun i => by rw [← coreArithmeticDef_776, ConvexMeasureNs34.h, hH _ (convex_measure_eq_lem_5268 i), matrix_linear_eq_lem_8736]
    have kf : ∀ i, X.IsMatrixLinearEqPred1266 0 (Y.f i) := fun i => X.matrix_linear_eq_lem_3368.convex_measure_iff_lem_44.2 <|
      core_arithmetic_prop_lem_288 i ▸ ConvexMeasureNs1122.box X.matrix_linear_eq_lem_3368 (matrix_linear_le_lem_2182 h 0 i) (convex_measure_eq_zero_lem_680 X.matrix_linear_eq_lem_12230 0 i)
    have val_fld_1420 : ∀ i, X.IsMatrixLinearEqPred1266 0 (Y.h i) := fun i => X.matrix_linear_eq_lem_3368.convex_measure_iff_lem_44.2 <|
      yh i ▸ ConvexMeasureNs1122.box X.matrix_linear_eq_lem_3368 (convex_measure_eq_zero_lem_680 h 0 i) (matrix_linear_le_lem_2182 X.matrix_linear_eq_lem_12230 0 i)
    refine ⟨Y, ConvexMeasureNs92.symm ⟨kf 0, val_fld_1420 0, kf 1, val_fld_1420 1⟩, ?_, ?_⟩
    · rw [core_arithmetic_prop_lem_288, convex_measure_eq_lem_5090, ConvexMeasureNs1122.witt_subspace_prop_lem_2 X.matrix_linear_eq_lem_3368.symm (matrix_linear_le_lem_2182 h 0 0).symm]
    · rw [yh, convex_measure_eq_lem_5090, ConvexMeasureNs1122.witt_subspace_prop_lem_2 X.matrix_linear_eq_lem_3368 (convex_measure_eq_zero_lem_680 h 0 0)]
  · rw [IsArtinGaloisLtPred82, coreArithmeticDef_776]
    exact (convex_measure_eq_zero_lem_826 X.matrix_linear_eq_lem_3368.symm Z.matrix_linear_eq_lem_3368 (matrix_linear_le_lem_2182 h 0 0).symm (convex_measure_eq_zero_lem_680 h 0 0).symm).1
  · rw [IsArtinGaloisLtPred82, coreArithmeticDef_776, ConvexMeasureNs1122.core_arithmetic_le_lem_5946 (core_arithmetic_eq_lem_16966 X 0).symm (core_arithmetic_eq_lem_16966 X 1) (matrix_linear_le_lem_2182 h 0 0).symm (convex_measure_eq_zero_lem_680 h 0 1).symm
      (matrix_linear_le_lem_2182 X.matrix_linear_eq_lem_12230 0 1).symm (matrix_linear_le_lem_2182 h 1 0) (convex_measure_eq_zero_lem_680 h 1 1) (convex_measure_eq_zero_lem_680 X.matrix_linear_eq_lem_12230 1 0), Z.prop_fld_1788,
      convex_measure_eq_zero_lem_784 h.symm, convex_measure_eq_zero_lem_866 h, convex_measure_eq_lem_500, convex_measure_eq_zero_lem_492 X.matrix_linear_eq_lem_12230 zero_ne_one]
    ring

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1926

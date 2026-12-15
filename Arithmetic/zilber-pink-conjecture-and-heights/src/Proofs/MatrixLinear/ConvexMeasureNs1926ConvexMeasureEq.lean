module

public import Proofs.ConvexMeasure.ConvexMeasureNs1926ZmodNe4Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1926
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}
  {X Y Z : ConvexMeasureNs34 a}

theorem convex_measure_eq_lem_3124 (h : ConvexMeasureNs92 Z X) (s) :
    ConvexMeasureNs1122 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') (Z.convex_measure_eq_lem_6218 s) :=
  (X.matrix_linear_ne_zero_lem_712.convex_measure_iff_lem_44.1 (h.matrix_linear_prop_lem_852 s).1).abs_eq_lem_10 _

theorem convex_measure_prop_lem_1724 (h : ConvexMeasureNs92 Z X) :
    ConvexMeasureNs1122 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V) ∧
    ConvexMeasureNs1122 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V') := by
  have k := fun s => (h.matrix_linear_prop_lem_852 s).2
  have matrix_linear_eventually_lem_148 := X.matrix_linear_ne_zero_lem_712.convex_measure_eq_lem_6714 (k ((0 : ZMod p) : OnePoint (ZMod p))).1 (k OnePoint.infty).1
  have h_zmod_eq_hyp_48 := X.matrix_linear_ne_zero_lem_712.convex_measure_eq_lem_6714 (k OnePoint.infty).2 (k ((0 : ZMod p) : OnePoint (ZMod p))).2
  simp only [zmod_eq_lem_100, zmod_exists_lem_4] at matrix_linear_eventually_lem_148 h_zmod_eq_hyp_48
  exact ⟨((X.matrix_linear_ne_zero_lem_712.convex_measure_iff_lem_44.1 matrix_linear_eventually_lem_148).smul _).abs_eq_lem_10 _,
    ((X.matrix_linear_ne_zero_lem_712.convex_measure_iff_lem_44.1 h_zmod_eq_hyp_48).smul _).abs_eq_lem_10 _⟩

def convexMeasureDef_318 (Z X : ConvexMeasureNs34 a) : M.F := (1 / 2 : ℝ≥0) • Z.V ⊞₂ (1 / 2 : ℝ≥0) • X.V'

theorem convex_measure_eq_lem_4860 (h : ConvexMeasureNs92 Z X) (s t) :
    Z.F (absZmodDef_34 s) ⊞₂ X.H (absZmodDef_42 t) = (Z.convex_measure_eq_lem_6218 s ⊞₂ X.convex_measure_eq_lem_6218 t) ⊞₂ convexMeasureDef_318 Z X := by
  rw [← (Z.matrix_linear_eq_lem_5148 s).1, ← (X.matrix_linear_eq_lem_5148 t).2, ConvexMeasureNs1122.convex_measure_eq_lem_4540 (Z.matrix_linear_ne_zero_lem_712.smul _)
    (X.matrix_linear_ne_zero_lem_712.symm.smul _) (convex_measure_eq_lem_3124 Z.matrix_linear_eq_lem_12230 s) (convex_measure_eq_lem_3124 h.symm t) (convex_measure_eq_lem_3124 h s).symm
    (convex_measure_eq_lem_3124 X.matrix_linear_eq_lem_12230 t).symm (convex_measure_prop_lem_1724 h).1.symm, convexMeasureDef_318]

theorem convex_measure_eq_lem_3954 (h : ConvexMeasureNs92 Z X) {s t} (hst : s ≠ t) :
    (Z.F (absZmodDef_34 s) ⊞₂ X.H (absZmodDef_42 t)) ⊞₂ (Z.F (absZmodDef_34 t) ⊞₂ X.H (absZmodDef_42 s)) =
      convexMeasureDef_318 Z X ⊞₂ convexMeasureDef_318 Z X := by
  have o : convexMeasureDef_318 Z X ⊞₂ ((1 / 2 : ℝ≥0) • Z.V' ⊞₂ (1 / 2 : ℝ≥0) • X.V) = 0 :=
    (convex_measure_eq_zero_lem_826 (X.matrix_linear_ne_zero_lem_712.symm.smul _) (Z.matrix_linear_ne_zero_lem_712.smul _) (convex_measure_prop_lem_1724 h).1.symm (convex_measure_prop_lem_1724 h).2.symm).1
  have k : ∀ s t, ConvexMeasureNs1122 (convexMeasureDef_318 Z X) ((1 / 2 : ℝ≥0) • Z.V' ⊞₂ (1 / 2 : ℝ≥0) • X.V)
      (Z.convex_measure_eq_lem_6218 s ⊞₂ X.convex_measure_eq_lem_6218 t) := fun s t =>
    (convex_measure_eq_zero_lem_826 (X.matrix_linear_ne_zero_lem_712.symm.smul _) (Z.matrix_linear_ne_zero_lem_712.smul _) (convex_measure_prop_lem_1724 h).1.symm (convex_measure_prop_lem_1724 h).2.symm).2 _
      (ConvexMeasureNs1122.box (X.matrix_linear_ne_zero_lem_712.smul _) (convex_measure_eq_lem_3124 h s) (convex_measure_eq_lem_3124 X.matrix_linear_eq_lem_12230 t)).symm
      (ConvexMeasureNs1122.box (Z.matrix_linear_ne_zero_lem_712.smul _) (convex_measure_eq_lem_3124 Z.matrix_linear_eq_lem_12230 s) (convex_measure_eq_lem_3124 h.symm t))
  rw [convex_measure_eq_lem_4860 h, convex_measure_eq_lem_4860 h, ConvexMeasureNs1122.convex_measure_eq_lem_4540 o o (k s t) (k t s) (k s t) (k t s) (convex_measure_eq_lem_1828 o),
    (convex_measure_eq_zero_lem_826 (X.matrix_linear_eq_lem_6532 hst.symm) (Z.matrix_linear_eq_lem_6532 hst) (convex_measure_ne_lem_118 h hst.symm) (convex_measure_eq_lem_4784 h hst.symm)).1,
    convex_measure_eq_lem_2438]

theorem ConvexMeasureNs354.CombinatoricsGraphNs350 (hf : ConvexMeasureNs354 Z X) (h : ConvexMeasureNs92 Z X) {s t u} (hst : s ≠ t) (artin_galois_eq_lem_9628 : s ≠ u) :
    Z.F (absZmodDef_34 s) ⊞₂ X.H (absZmodDef_42 t) = Z.F (absZmodDef_34 s) ⊞₂ X.H (absZmodDef_42 u) := by
  rw [convex_measure_eq_lem_4860 h, convex_measure_eq_lem_4860 h, hf s t u hst artin_galois_eq_lem_9628]

theorem convex_measure_eq_lem_1158 {d : ArtinGaloisStruct14 p} {φ φ' : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (hφ' : MatrixLinearNs2146 p φ')
    (hd : φ d = 1) (hd' : φ' d = 1) (ne : φ ≠ φ') :
    ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = d ∧ IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0) = φ ∧
      IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0 - IsZmodEventuallyPred p 1) = φ' := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := DFunLike.ne_iff.1 (sub_ne_zero.2 ne)
  obtain ⟨w, hw⟩ : ∃ w, φ w - φ' w = 1 := ⟨((φ - φ') v)⁻¹ • v, by
    rw [← LinearMap.sub_apply, map_smul, smul_eq_mul, inv_mul_cancel₀ core_arithmetic_eq_lem_15176]⟩
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 ![d, w - φ w • d] ![φ, φ - φ'] (fun i => by
      fin_cases i
      exacts [hφ, ⟨sub_ne_zero.2 ne, (hφ.2.and hφ'.2).mono fun n hn => by simp [hn.1, hn.2]⟩])
    fun i j => by
      fin_cases i <;> fin_cases j <;> simp [hd, hd']
      linear_combination hw
  refine ⟨g, (hg 0).1, (hg 0).2, ?_⟩
  simpa [LinearMap.sub_comp] using congrArg₂ (· - ·) (hg 0).2 (hg 1).2

theorem ConvexMeasureNs354.sum_eq_lem_32 (hf : ConvexMeasureNs354 Z X) (h : ConvexMeasureNs92 Z X) {d : ArtinGaloisStruct14 p} {φ φ' : PolynomialRingsNs232 p}
    (hφ : MatrixLinearNs2146 p φ) (hφ' : MatrixLinearNs2146 p φ') (hd : φ d ≠ 0) (hd' : φ' d ≠ 0) :
    Z.F d ⊞₂ X.H φ = Z.F d ⊞₂ X.H φ' := by
  rw [← X.convex_measure_ne_zero_lem_106 _ φ (inv_ne_zero hd), ← X.convex_measure_ne_zero_lem_106 _ φ' (inv_ne_zero hd')]
  by_cases hc : (φ d)⁻¹ • φ = (φ' d)⁻¹ • φ'
  · rw [hc]
  obtain ⟨g, h₀, h₁, h₂⟩ := convex_measure_eq_lem_1158 (d := d) (hφ.smul (inv_ne_zero hd))
    (hφ'.smul (inv_ne_zero hd')) (by simp [hd]) (by simp [hd']) hc
  have key := hf.CombinatoricsGraphNs350 h zmod_ne_lem_4 (zero_ne_one' (p := p))
  have e₁ : X.H ((φ d)⁻¹ • φ) = a.convexMeasureDef_370 g (X.H (absZmodDef_42 OnePoint.infty)) :=
    (congrArg X.H h₁.symm).trans (X.prop_fld_2368 g (absZmodDef_42 OnePoint.infty) (matrix_linear_eq_of_zmod_lem_28 _)).symm
  have e₂ : X.H ((φ' d)⁻¹ • φ') = a.convexMeasureDef_370 g (X.H (absZmodDef_42 ((1 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [X.prop_fld_2368 g _ (matrix_linear_eq_of_zmod_lem_28 _), zmod_eq_lem_298]; exact congrArg X.H h₂.symm
  rw [zmod_eq_lem_100] at key; rw [e₁, e₂, ← h₀, ← Z.prop_fld_178 g _ (matrix_linear_ne_zero_lem 0), ← core_arithmetic_eq_lem_24402, ← core_arithmetic_eq_lem_24402, key]

def convexMeasureDef_798 (d : ArtinGaloisStruct14 p) : PolynomialRingsNs232 p := Classical.epsilon fun φ => MatrixLinearNs2146 p φ ∧ φ d ≠ 0
theorem convex_measure_ne_zero_lem_38 {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : MatrixLinearNs2146 p (convexMeasureDef_798 d) ∧ convexMeasureDef_798 d d ≠ 0 := by
  obtain ⟨n, hn⟩ := Finsupp.ne_iff.1 hd
  exact Classical.epsilon_spec (p := fun φ : PolynomialRingsNs232 p => MatrixLinearNs2146 p φ ∧ φ d ≠ 0)
    ⟨IsZmodEventuallyPred p n, convex_measure_eq_lem_5268 n, hn⟩

def convexMeasureDef_568 (Z X : ConvexMeasureNs34 a) (d : ArtinGaloisStruct14 p) : M.F := Z.F d ⊞₂ X.H (convexMeasureDef_798 d)

section MatrixLinearNs2836
variable (hf : ConvexMeasureNs354 Z X) (h : ConvexMeasureNs92 Z X)
include hf h
theorem ConvexMeasureNs354.convex_measure_eq_lem_1402 {d : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (hd : φ d ≠ 0) :
    convexMeasureDef_568 Z X d = Z.F d ⊞₂ X.H φ :=
  have hd₀ : d ≠ 0 := by rintro rfl; exact hd (map_zero φ)
  hf.sum_eq_lem_32 h (convex_measure_ne_zero_lem_38 hd₀).1 hφ (convex_measure_ne_zero_lem_38 hd₀).2 hd

theorem ConvexMeasureNs354.convex_measure_ne_zero_lem_78 (i : ℕ) : convexMeasureDef_568 Z X (e p i) = Z.f i ⊞₂ X.h i :=
  hf.convex_measure_eq_lem_1402 h (convex_measure_eq_lem_5268 i) (by simp)

theorem ConvexMeasureNs354.convex_measure_eq_lem_6844 (g : MatrixLinearNs2728 p) (d) (hd : d ≠ 0) :
    a.convexMeasureDef_370 g (convexMeasureDef_568 Z X d) = convexMeasureDef_568 Z X (g.1 d) := by
  obtain ⟨hφ, h_diff_hyp_44⟩ := convex_measure_ne_zero_lem_38 hd
  rw [convexMeasureDef_568, core_arithmetic_eq_lem_24402, Z.prop_fld_178 g d hd, X.prop_fld_2368 g _ hφ]
  exact (hf.convex_measure_eq_lem_1402 h (hφ.IsAbsZmodEqPred2 g) (by simpa using h_diff_hyp_44)).symm

theorem ConvexMeasureNs354.abs_eq_of_zmod_lem_8 (c : ZMod p) (d) (hc : c ≠ 0) : convexMeasureDef_568 Z X (c • d) = convexMeasureDef_568 Z X d := by
  by_cases hd : d = 0
  · rw [hd, _root_.smul_zero]
  obtain ⟨hφ, h_diff_hyp_44⟩ := convex_measure_ne_zero_lem_38 hd
  rw [hf.convex_measure_eq_lem_1402 h hφ (by simp [h_diff_hyp_44, hc]), Z.convex_measure_eq_lem_2454 c d hc, convexMeasureDef_568]

theorem ConvexMeasureNs354.convex_measure_eq_lem_6672 : convexMeasureDef_568 Z X (e p 0 + e p 1) ⊞₂ convexMeasureDef_568 Z X (e p 1) =
    convexMeasureDef_568 Z X (e p 0) ⊞₂ convexMeasureDef_568 Z X (e p 1) := by
  have k : ∀ s t, s ≠ t → convexMeasureDef_568 Z X (absZmodDef_34 s) ⊞₂ convexMeasureDef_568 Z X (absZmodDef_34 t) = convexMeasureDef_318 Z X ⊞₂ convexMeasureDef_318 Z X :=
    fun s t hst => by
      rw [hf.convex_measure_eq_lem_1402 h (matrix_linear_eq_of_zmod_lem_28 t) (mt matrix_linear_iff_of_zmod_lem_2.1 hst.symm),
        hf.convex_measure_eq_lem_1402 h (matrix_linear_eq_of_zmod_lem_28 s) (mt matrix_linear_iff_of_zmod_lem_2.1 hst), convex_measure_eq_lem_3954 h hst]
  rw [← zmod_eq_lem_692, ← zmod_eq_lem_100]
  exact (k _ _ zmod_ne_lem_90.symm).trans (k _ _ zmod_ne_lem_4).symm

end MatrixLinearNs2836

theorem core_arithmetic_eq_lem_16966 (X : ConvexMeasureNs34 a) (i : ℕ) : FilteredRingGrading.ConvexMeasureShiftNs (X.f i) (X.h i) :=
  X.matrix_linear_eq_zero_lem_88 (convex_measure_eq_lem_5268 i) (by simp)

theorem matrix_linear_le_lem_2182 (h : ConvexMeasureNs92 Z X) (i j : ℕ) : ConvexMeasureNs1122 (X.f i) (X.h i) (Z.f j) := by
  refine (core_arithmetic_eq_lem_16966 X i).convex_measure_iff_lem_44.1 (h.matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 i) (by simp) (matrix_linear_ne_zero_lem j) ?_)
  rcases eq_or_ne i j with rfl | hij
  exacts [.inr ⟨1, (_root_.one_smul _ _).symm⟩, .inl (by simp [hij])]

theorem convex_measure_eq_zero_lem_680 (h : ConvexMeasureNs92 Z X) (i j : ℕ) : ConvexMeasureNs1122 (X.f i) (X.h i) (Z.h j) := by
  refine (core_arithmetic_eq_lem_16966 X i).convex_measure_iff_lem_44.1 (h.matrix_linear_prop_of_zmod_lem_30 (convex_measure_eq_lem_5268 i) (by simp) (convex_measure_eq_lem_5268 j) ?_)
  rcases eq_or_ne i j with rfl | hij
  exacts [.inr ⟨1, (_root_.one_smul _ _).symm⟩, .inl (by simp [Ne.symm hij])]

theorem convex_measure_eq_zero_lem_492 (h : ConvexMeasureNs92 Z X) {i j : ℕ} (ne : j ≠ i) : tensorLiouvilleDef_126 (Z.f i) (X.h j) = 0 := by
  rw [h.integral_eq_lem_466 (convex_measure_eq_lem_5268 j) (matrix_linear_ne_zero_lem i)]; simp [ne]

theorem convex_measure_eq_zero_lem_866 (h : ConvexMeasureNs92 Z X) : tensorLiouvilleDef_126 (Z.f 0) (X.f 1) = 0 :=
  h.matrix_linear_eq_zero_of_lin_indep_zmod_lem_2 (LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa using congrArg (IsZmodEventuallyPred p 0) hst, by simpa using congrArg (IsZmodEventuallyPred p 1) hst⟩)

theorem convex_measure_eq_zero_lem_784 (h : ConvexMeasureNs92 Z X) : tensorLiouvilleDef_126 (Z.h 0) (X.h 1) = 0 :=
  h.matrix_linear_eq_zero_of_lin_indep_zmod_lem (convex_measure_eq_lem_5268 0) (convex_measure_eq_lem_5268 1) (LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa using LinearMap.congr_fun hst (e p 0),
      by simpa using LinearMap.congr_fun hst (e p 1)⟩)

def ConvexMeasureNs354.det_eq_lem_278 (hf : ConvexMeasureNs354 Z X) (h : ConvexMeasureNs92 Z X) : MatrixLinearNs2836 a where
  F := convexMeasureDef_568 Z X
  prop_fld_178 := hf.convex_measure_eq_lem_6844 h
  convex_measure_eq_lem_2454 := hf.abs_eq_of_zmod_lem_8 h
  mean := by rw [hf.convex_measure_ne_zero_lem_78 h, FilteredRingGrading.convex_measure_eq_lem_1062, Z.mean, X.matrix_linear_eq_zero_lem_978 (convex_measure_eq_lem_5268 0), add_zero]
  prop_fld_870 := by
    rw [hf.convex_measure_ne_zero_lem_78 h, hf.convex_measure_ne_zero_lem_78 h, ConvexMeasureNs1122.core_arithmetic_le_lem_5946 (core_arithmetic_eq_lem_16966 X 0).symm (core_arithmetic_eq_lem_16966 X 1).symm
      (matrix_linear_le_lem_2182 h 0 0).symm (matrix_linear_le_lem_2182 h 0 1).symm (convex_measure_eq_zero_lem_680 X.matrix_linear_eq_lem_12230 0 1).symm (matrix_linear_le_lem_2182 h 1 0).symm
      (matrix_linear_le_lem_2182 h 1 1).symm (convex_measure_eq_zero_lem_680 X.matrix_linear_eq_lem_12230 1 0).symm, Z.prop_fld_870, X.prop_fld_784, convex_measure_eq_lem_500,
      convex_measure_eq_zero_lem_492 h zero_ne_one, convex_measure_eq_zero_lem_492 h one_ne_zero]; ring
  convex_measure_eq_of_lin_indep_zmod_lem_2 := hf.convex_measure_eq_lem_6672 h

theorem ConvexMeasureNs354.le (hf : ConvexMeasureNs354 Z X) (h : ConvexMeasureNs92 Z X) : Le X Z := by
  have hQ : ∀ i, (hf.det_eq_lem_278 h).F (e p i) = Z.f i ⊞₂ X.h i := hf.convex_measure_ne_zero_lem_78 h
  have hQ' : ∀ i, (hf.det_sum_exists_lem.det_eq_lem_278 h.det_sum_exists_lem).F (e p i) = Z.h i ⊞₂ X.f i := fun i =>
    (hf.det_sum_exists_lem.convex_measure_ne_zero_lem_78 h.det_sum_exists_lem i).trans (by rw [convex_measure_eq_lem_1302, convex_measure_eq_lem_6280])
  have o : FilteredRingGrading.ConvexMeasureShiftNs (Z.f 0 ⊞₂ X.h 0) (Z.h 0 ⊞₂ X.f 0) :=
    (convex_measure_eq_zero_lem_826 (core_arithmetic_eq_lem_16966 X 0).symm Z.matrix_linear_eq_lem_3368 (matrix_linear_le_lem_2182 h 0 0).symm (convex_measure_eq_zero_lem_680 h 0 0).symm).1
  obtain ⟨D, hF, hH⟩ := convex_measure_eq_lem_3956 (hf.det_eq_lem_278 h) (hf.det_sum_exists_lem.det_eq_lem_278 h.det_sum_exists_lem)
    (by rw [hQ, hQ']; exact o)
    (by
      rw [hQ, hQ', ConvexMeasureNs1122.core_arithmetic_le_lem_5946 (core_arithmetic_eq_lem_16966 X 0).symm (core_arithmetic_eq_lem_16966 X 1) (matrix_linear_le_lem_2182 h 0 0).symm
        (convex_measure_eq_zero_lem_680 h 0 1).symm (matrix_linear_le_lem_2182 X.matrix_linear_eq_lem_12230 0 1).symm (matrix_linear_le_lem_2182 h 1 0) (convex_measure_eq_zero_lem_680 h 1 1)
        (convex_measure_eq_zero_lem_680 X.matrix_linear_eq_lem_12230 1 0), Z.prop_fld_1788, convex_measure_eq_zero_lem_784 h.symm, convex_measure_eq_zero_lem_866 h, convex_measure_eq_lem_500 (X.h 0),
        convex_measure_eq_zero_lem_492 X.matrix_linear_eq_lem_12230 zero_ne_one]; simp)
  have hD : ∀ i, D.f i = Z.f i ⊞₂ X.h i := fun i => (hF _).trans (hQ i)
  have hD' : ∀ i, D.h i = Z.h i ⊞₂ X.f i := fun i => by
    show D.H (IsZmodEventuallyPred p i) = _; rw [hH _ (convex_measure_eq_lem_5268 i), matrix_linear_eq_lem_8736, hQ']
  have k : ∀ z, ConvexMeasureNs1122 (Z.f 0) (Z.h 0) z → ConvexMeasureNs1122 (X.h 0) (X.f 0) z → D.IsMatrixLinearEqPred1266 0 z := fun z hz hx => by
    show FilteredRingGrading.WittSubspacePointsNs4 (D.f 0) (D.h 0) z; rw [hD, hD']
    exact o.convex_measure_iff_lem_44.2
      ((convex_measure_eq_zero_lem_826 (core_arithmetic_eq_lem_16966 X 0).symm Z.matrix_linear_eq_lem_3368 (matrix_linear_le_lem_2182 h 0 0).symm (convex_measure_eq_zero_lem_680 h 0 0).symm).2 _ hx hz)
  refine ⟨D, ⟨k _ (matrix_linear_le_lem_2182 h.symm 0 0) (matrix_linear_le_lem_2182 X.matrix_linear_eq_lem_12230 0 0).symm,
    k _ (convex_measure_eq_zero_lem_680 h.symm 0 0) (convex_measure_eq_zero_lem_680 X.matrix_linear_eq_lem_12230 0 0).symm, k _ (matrix_linear_le_lem_2182 h.symm 0 1)
    (matrix_linear_le_lem_2182 X.matrix_linear_eq_lem_12230 0 1).symm, k _ (convex_measure_eq_zero_lem_680 h.symm 0 1) (convex_measure_eq_zero_lem_680 X.matrix_linear_eq_lem_12230 0 1).symm⟩, ?_, ?_⟩
  · rw [hD, convex_measure_eq_lem_5090 (X.f 0), ConvexMeasureNs1122.witt_subspace_prop_lem_2 (core_arithmetic_eq_lem_16966 X 0).symm (matrix_linear_le_lem_2182 h 0 0).symm]
  · rw [hD', convex_measure_eq_lem_5090 (X.h 0), ConvexMeasureNs1122.witt_subspace_prop_lem_2 (core_arithmetic_eq_lem_16966 X 0) (convex_measure_eq_zero_lem_680 h 0 0)]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1926

module

public import Proofs.MatrixLinear.MatrixLinearNs370ZmodEqZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs524
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {ι : ℕ ↪ ℕ}

theorem ConvexMeasureNs78.mono {s t : Finset ℕ} {φ : PolynomialRingsNs232 p} (h : ConvexMeasureNs78 s φ) (hst : s ⊆ t) : ConvexMeasureNs78 t φ :=
  fun l hl => h l fun hs => hl (hst hs)
theorem matrix_linear_eventually_lem_16 {φ : PolynomialRingsNs232 p} (h : MatrixLinearNs2146 p φ) : ∀ᶠ n in atTop, ConvexMeasureNs78 (Finset.range n) φ :=
  (eventually_forall_ge_atTop.2 h.2).mono fun _ => matrix_linear_iff_lem_1176.2
theorem ConvexMeasureNs78.matrix_linear_eq_lem_8790 {s : Finset ℕ} {φ : PolynomialRingsNs232 p} (h : ConvexMeasureNs78 s φ) (h₀ : φ ≠ 0) : MatrixLinearNs2146 p φ :=
  ⟨h₀, Nat.cofinite_eq_atTop ▸ s.eventually_cofinite_notMem.mono h⟩
theorem matrix_linear_ne_lem_126 (l : ℕ) : ConvexMeasureNs78 {l} (IsZmodEventuallyPred p l) := fun m hm => by
  simp [IsZmodEventuallyPred, Finsupp.single_eq_of_ne' (by simpa using hm : m ≠ l)]

def absDef_248 (W : primeZmodDef_40 p) (ι : ℕ ↪ ℕ) (φ : PolynomialRingsNs232 p) : W.M.F :=
  IsMatrixLinearIffPred128 W ι (Finset.range (sInf {n | ConvexMeasureNs78 (Finset.range n) φ})) φ
theorem matrix_linear_eq_lem_3522 [W.IsDense] {s : Finset ℕ} {φ : PolynomialRingsNs232 p} (h : ConvexMeasureNs78 s φ) : absDef_248 W ι φ = IsMatrixLinearIffPred128 W ι s φ := by
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  exact matrix_linear_eq_lem_3046 (Nat.sInf_mem (s := {n | ConvexMeasureNs78 (Finset.range n) φ}) ⟨n, h.mono hn⟩) h
theorem matrix_linear_eq_lem_6892 [W.IsDense] (l : ℕ) : absDef_248 W ι (IsZmodEventuallyPred p l) = convexMeasureDef_424 W (core_arithmetic_le_lem_6 p ι {l}) := by
  rw [matrix_linear_eq_lem_3522 (matrix_linear_ne_lem_126 l), IsMatrixLinearIffPred128, matrix_linear_eq_of_submodule_zmod_lem_16 (S := hyp {l} _) (d := 0) ⟨by simp, by simp⟩,
    convex_measure_eq_lem_5488 (Z' := fun _ => ()) (fun _ _ _ => rfl) fun _ _ _ => rfl, convex_measure_eq_zero_lem_312, convex_measure_eq_lem_2438]
  rintro d ⟨sub, ker⟩
  rw [Finsupp.support_subset_singleton.1 sub, show d l = 0 from ker, Finsupp.single_zero]
  exact Submodule.zero_mem _
theorem matrix_linear_eq_lem_12484 (l : ℕ) : IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι (e p l)) = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (core_arithmetic_le_lem_6 p ι {l})) := by
  rw [e, matrix_linear_eq_lem_716]
  exact convex_measure_eq_lem_5488 (fun _ _ h => (matrix_linear_iff_lem_726 ι).1 h l (by simp)) fun _ _ h => (matrix_linear_iff_lem_726 ι).2 (by simpa using h)

def core_arithmetic_eq_lem_22754 (ι : ℕ ↪ ℕ) : MatrixLinearNs2728 p →* convexMeasureDef_312 :=
  (rho p ι).comp (Subgroup.inclusion (show MatrixLinearNs2728 p ≤ MatrixLinearDigitsNs (ZMod p) from fun _ h => h))
theorem matrix_linear_eq_lem_8070 (g : MatrixLinearNs2728 p) (d : ArtinGaloisStruct14 p) : convex_measure_eq_lem_1760 (core_arithmetic_eq_lem_22754 ι g) (sum_eq_lem_32 p ι d) = sum_eq_lem_32 p ι (g.1 d) :=
  zmod_le_lem_22 ι polynomial_rings_le_lem_14 ⟨g.1, g.2⟩ d
def arithmeticAction (W : primeZmodDef_40 p) (ι : ℕ ↪ ℕ) : ConvexMeasureNs1594 (MatrixLinearNs2728 p) W.M where
  hom := (W.act.tensorLiouvilleDef_10 (core_arithmetic_eq_lem_22754 ι)).hom
  one := (W.act.tensorLiouvilleDef_10 (core_arithmetic_eq_lem_22754 ι)).one
  mul := (W.act.tensorLiouvilleDef_10 (core_arithmetic_eq_lem_22754 ι)).mul
  matrixLinearDef_900 g := W.prop_fld_1460 (core_arithmetic_eq_lem_22754 ι g)
theorem zmod_eq_lem_998 (g : MatrixLinearNs2728 p) (y : W.M.F) : (arithmeticAction W ι).convexMeasureDef_370 g y = core_arithmetic_eq_lem_22754 ι g • y := rfl

theorem supp_eq_of_zmod_lem_2 {g : MatrixLinearDigitsNs (ZMod p)} {n : ℕ} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g n) {d : ArtinGaloisStruct14 p} (hd : IsSuppSubsetPred2 p n d) : IsSuppSubsetPred2 p n (g.1 d) := by
  rw [← d.sum_single, map_finsuppSum]
  refine Finsupp.support_sum.trans (Finset.biUnion_subset.2 fun l hl => ?_)
  rw [← Finsupp.smul_single_one, g.1.map_smul]
  exact Finsupp.support_smul.trans (hg.2 l (Finset.mem_range.1 (hd hl)))

theorem matrix_linear_eq_lem_6194 [W.IsDense] (g : MatrixLinearNs2728 p) {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) :
    core_arithmetic_eq_lem_22754 ι g • absDef_248 W ι φ = absDef_248 W ι (φ ∘ₗ g.1.symm.toLinearMap) := by
  obtain ⟨n, hn, hg, hg'⟩ := ((matrix_linear_eventually_lem_16 hφ).and
    ((MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 ⟨g.1, g.2⟩).and (MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 ⟨g⁻¹.1, g⁻¹.2⟩))).exists
  have hn' : ConvexMeasureNs78 (Finset.range n) (φ ∘ₗ g.1.symm.toLinearMap) := matrix_linear_iff_lem_1176.2 fun l hl =>
    (congrArg φ (hg'.1 l hl)).trans (matrix_linear_iff_lem_1176.1 hn l hl)
  rw [matrix_linear_eq_lem_3522 hn, matrix_linear_eq_lem_3522 hn', matrix_linear_eq_lem_9850, IsMatrixLinearIffPred128,
    matrix_linear_eq_lem_4152 (g := core_arithmetic_eq_lem_22754 ι g) (I := core_arithmetic_le_lem_6 p ι (Finset.range n)) (matrix_linear_eq_of_zmod_lem_96 ι polynomial_rings_le_lem_14 hg)]
  have val : ∀ ω d, convex_measure_eq_lem_1760 (core_arithmetic_eq_lem_22754 ι g) (forms ι (hyp (Finset.range n) φ)) ω d = sum_eq_lem_32 p ι (g.1 d) ω :=
    fun ω d => congrFun (matrix_linear_eq_lem_8070 g d.1) ω
  refine congrArg (· ⊞₂ _) (convex_measure_eq_lem_5488 (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun d => ?_)
  · rw [val, val]
    exact congrFun h ⟨g.1 d, supp_eq_of_zmod_lem_2 hg d.2.1, by simpa using d.2.2⟩
  · have := congrFun h ⟨g.1.symm d, supp_eq_of_zmod_lem_2 hg' d.2.1, d.2.2⟩
    rwa [val, val, g.1.apply_symm_apply] at this

theorem matrix_linear_iff_of_zmod_lem {c : ZMod p} (hc : c ≠ 0) (φ : PolynomialRingsNs232 p) : absDef_248 W ι (c • φ) = absDef_248 W ι φ := by
  have computable_exists_lem_38 : ∀ s, ConvexMeasureNs78 s (c • φ) ↔ ConvexMeasureNs78 s φ := fun s => by simp [ConvexMeasureNs78, hc]
  have ker : ∀ s, hyp s (c • φ) = hyp s φ := fun s => by simp [hyp, hc]
  simp only [absDef_248, computable_exists_lem_38]
  rw [IsMatrixLinearIffPred128, ker, IsMatrixLinearIffPred128]

theorem lin_indep_zmod_eq_lem_10 {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : MatrixLinearNs1134 (sum_eq_lem_32 p ι d) :=
  (convex_measure_iff_lem_316.1 (matrix_linear_eq_of_lin_indep_zmod_lem_2 ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))).1 ()
theorem matrix_linear_prop_of_lin_indep_zmod_lem_2 {d d' : ArtinGaloisStruct14 p} (h : LinearIndependent (ZMod p) ![d, d']) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (sum_eq_lem_32 p ι d) (sum_eq_lem_32 p ι d')) :=
  (matrix_linear_eq_of_lin_indep_zmod_lem_2 ι _ h).comp (convex_measure_eq_lem_4216 (finTwoArrowEquiv _))
theorem lin_indep_zmod_eq_lem_4 : LinearIndependent (ZMod p) ![e p 0, e p 1] :=
  LinearIndependent.pair_iff.2 fun a b h => by
    simpa [e] using And.intro (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)
theorem lin_indep_zmod_eq_lem_2 {c : ZMod p} (hc : c ≠ 0) (E : towerBound → ZMod p) : IsMvpolyPolyIdealEqZeroPred12 W (fun ω => c * E ω) = IsMvpolyPolyIdealEqZeroPred12 W E :=
  convex_measure_eq_lem_5488 (fun _ _ h => congrArg (c * ·) h) fun _ _ h => mul_left_cancel₀ hc h
theorem matrix_linear_eq_of_lin_indep_zmod_lem {d d' : ArtinGaloisStruct14 p} (h : LinearIndependent (ZMod p) ![d, d']) :
    IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι (d + d')) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι d') = IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι d) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι d') := by
  rw [zmod_eq_lem_1160]
  exact convex_measure_eq_lem_2336 _ _ (matrix_linear_prop_of_lin_indep_zmod_lem_2 h)

variable [W.IsDense]
theorem matrix_linear_eq_of_zmod_lem_128 {φ : PolynomialRingsNs232 p} (hφ : ConvexMeasureNs78 {0, 1} φ) {d : ArtinGaloisStruct14 p} (hd : d ∈ hyp {0, 1} φ)
    (span : ∀ a b : ZMod p, φ (a • e p 0 + b • e p 1) = 0 → ∃ c : ZMod p, c • d = a • e p 0 + b • e p 1) :
    absDef_248 W ι φ = IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι d) ⊞₂ convexMeasureDef_424 W (core_arithmetic_le_lem_6 p ι {0, 1}) := by
  rw [matrix_linear_eq_lem_3522 hφ, IsMatrixLinearIffPred128, matrix_linear_eq_of_submodule_zmod_lem_16 hd]
  rintro d' ⟨sub, ker⟩
  have CombinatoricsGraphNs350 : d' = d' 0 • e p 0 + d' 1 • e p 1 := by
    ext l
    by_cases h₀ : l = 0
    · simp [e, h₀]
    by_cases h₁ : l = 1
    · simp [e, h₁]
    simpa [e, h₀, h₁, Finsupp.single_apply, Ne.symm h₀, Ne.symm h₁] using
      Finsupp.notMem_support_iff.1 fun h => by simpa [h₀, h₁] using sub h
  rw [CombinatoricsGraphNs350] at ker ⊢
  exact Submodule.mem_span_singleton.2 (span _ _ ker)

theorem matrix_linear_eq_lem_1872 : absDef_248 W ι (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1) ⊞₂ absDef_248 W ι (IsZmodEventuallyPred p 1) =
    absDef_248 W ι (IsZmodEventuallyPred p 0) ⊞₂ absDef_248 W ι (IsZmodEventuallyPred p 1) := by
  have s₀ : (e p 0).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s₁ : (e p 1).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s₂ : (-e p 1 + e p 0).support ⊆ {0, 1} :=
    Finsupp.support_add.trans (Finset.union_subset (by rwa [Finsupp.support_neg]) s₀)
  have w₀ : ConvexMeasureNs78 {0, 1} (IsZmodEventuallyPred p 0) := (matrix_linear_ne_lem_126 0).mono (by simp)
  have w₁ : ConvexMeasureNs78 {0, 1} (IsZmodEventuallyPred p 1) := (matrix_linear_ne_lem_126 1).mono (by simp)
  have w₂ : ConvexMeasureNs78 {0, 1} (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1) := fun l hl => by
    rw [LinearMap.add_apply, w₀ l hl, w₁ l hl, add_zero]
  have matrix_linear_eq_lem_3368 := disjoint_eq_lem_36 (W := W) (core_arithmetic_le_lem_6 p ι {0, 1})
  have matrix_linear_eq_zero_lem_88 := (convex_measure_eq_lem_5090 _ _).trans matrix_linear_eq_lem_3368
  have par : ∀ {d : ArtinGaloisStruct14 p}, d.support ⊆ {0, 1} → CoreArithmeticNs3666.ConvexMeasureNs1122 _ _ (IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι d)) := fun hd =>
    ConvexMeasureNs1122.symm ((matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (matrix_linear_eq_of_supp_lem_22 hd).polynomial_rings_prop_lem_2038)
  have val_exists_of_sum_lem_8 : ∀ {d d' : ArtinGaloisStruct14 p}, d.support ⊆ {0, 1} → d'.support ⊆ {0, 1} →
      (IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι d) ⊞₂ convexMeasureDef_424 W (core_arithmetic_le_lem_6 p ι {0, 1})) ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι d') ⊞₂ convexMeasureDef_424 W (core_arithmetic_le_lem_6 p ι {0, 1})) =
      IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι d) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι d') ⊞₂ convexMeasureDef_424 W (core_arithmetic_le_lem_6 p ι {0, 1}) ⊞₂ convexMeasureDef_424 W (core_arithmetic_le_lem_6 p ι {0, 1}) :=
    fun hd hd' => by
      rw [← ConvexMeasureNs1122.convex_measure_eq_lem_18 matrix_linear_eq_zero_lem_88 (ConvexMeasureNs1122.box matrix_linear_eq_zero_lem_88 (par hd) (convex_measure_eq_lem_1828 matrix_linear_eq_zero_lem_88)) (par hd'), convex_measure_eq_lem_5090 _ (IsMvpolyPolyIdealEqZeroPred12 W _),
        ← ConvexMeasureNs1122.convex_measure_eq_lem_18 matrix_linear_eq_zero_lem_88 (par hd') (par hd), convex_measure_eq_lem_5090 (IsMvpolyPolyIdealEqZeroPred12 W _) (IsMvpolyPolyIdealEqZeroPred12 W _)]
  have indep : LinearIndependent (ZMod p) ![-e p 1, e p 0] := LinearIndependent.pair_iff.2 fun a b h => by
    simpa [e] using And.intro (DFunLike.congr_fun h 1) (DFunLike.congr_fun h 0)
  rw [matrix_linear_eq_of_zmod_lem_128 w₂ ⟨s₂, by simp [e, IsZmodEventuallyPred]⟩, matrix_linear_eq_of_zmod_lem_128 w₁ ⟨s₀, by simp [e, IsZmodEventuallyPred]⟩,
    matrix_linear_eq_of_zmod_lem_128 w₀ ⟨s₁, by simp [e, IsZmodEventuallyPred]⟩, val_exists_of_sum_lem_8 s₂ s₀, val_exists_of_sum_lem_8 s₁ s₀, matrix_linear_eq_of_lin_indep_zmod_lem indep, ← neg_one_smul (ZMod p) (e p 1),
    norm_eq_lem_112, lin_indep_zmod_eq_lem_2 (by simp)]
  · exact fun a b h => ⟨b, by simp [show a = 0 by simpa [e, IsZmodEventuallyPred] using h]⟩
  · exact fun a b h => ⟨a, by simp [show b = 0 by simpa [e, IsZmodEventuallyPred] using h]⟩
  · exact fun a b h => ⟨a, by
      rw [eq_neg_of_add_eq_zero_right (show a + b = 0 by simpa [e, IsZmodEventuallyPred] using h)]
      module⟩

def convexMeasureDef_638 (W : primeZmodDef_40 p) [W.IsDense] (ι : ℕ ↪ ℕ) : ConvexMeasureNs34 (arithmeticAction W ι) where
  F d := IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι d)
  H := absDef_248 W ι
  prop_fld_178 g d _ := by rw [zmod_eq_lem_998, convex_measure_eq_lem_5350 _ (matrix_linear_eq_lem_1866 d), matrix_linear_eq_lem_8070]
  prop_fld_2368 g _ hφ := matrix_linear_eq_lem_6194 g hφ
  convex_measure_eq_lem_2454 c d hc := by rw [norm_eq_lem_112, lin_indep_zmod_eq_lem_2 hc]
  convex_measure_ne_zero_lem_106 _ φ hc := matrix_linear_iff_of_zmod_lem hc φ
  mean := (convex_measure_eq_lem_3042 (matrix_linear_eq_lem_1866 _)).integrable_integral_eq_of_tendsto_lem
  matrix_linear_eq_lem_3368 := by
    rw [matrix_linear_eq_lem_12484, matrix_linear_eq_lem_6892]
    exact disjoint_eq_lem_36 _
  prop_fld_870 := (convex_measure_eq_zero_lem_1022 (convex_measure_iff_lem_102.1 (matrix_linear_prop_of_lin_indep_zmod_lem_2 lin_indep_zmod_eq_lem_4)).2.2).2
  prop_fld_1788 := by
    rw [matrix_linear_eq_lem_6892]
    exact convex_measure_eq_zero_of_disjoint_lem_2 (disjoint_zmod_eq_lem_2 ι (by simp)) (convex_measure_eq_lem_3042 (matrix_linear_eq_lem_1866 _))
      (matrix_linear_eq_of_supp_lem_22 Finsupp.support_single_subset) (matrix_linear_eq_lem_10510 _)
  prop_fld_784 := by
    rw [matrix_linear_eq_lem_6892, matrix_linear_eq_lem_6892]
    exact convex_measure_eq_zero_of_disjoint_lem_2 (disjoint_zmod_eq_lem_2 ι (by simp)) (matrix_linear_eq_lem_8038 _) (matrix_linear_eq_lem_10510 _) (matrix_linear_eq_lem_10510 _)
  convex_measure_eq_of_lin_indep_zmod_lem_2 := matrix_linear_eq_of_lin_indep_zmod_lem lin_indep_zmod_eq_lem_4
  prop_fld_2308 := matrix_linear_eq_lem_1872
end ConvexMeasureNs524

end PlacedTensorLiouville.MatrixLinearNs370

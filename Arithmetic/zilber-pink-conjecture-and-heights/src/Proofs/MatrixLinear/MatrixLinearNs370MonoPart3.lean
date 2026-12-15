module

public import Proofs.MatrixLinear.WittSubspaceNs122ZmodEqZero

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (ConvexMeasureNs1594 convex_measure_eq_zero_lem_312 MatrixLinearNs2146 MatrixLinearNs2728 MatrixLinearDigitsNs H)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (ConvexMeasureNs34 convex_measure_eq_zero_of_disjoint_lem_2 convex_measure_eq_lem_4216 IsZmodEventuallyPred norm_eq_lem_112 submoduleDef)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (rho zmod_le_lem_22 matrix_linear_eq_of_zmod_lem_96 matrix_linear_eq_of_lin_indep_zmod_lem_2 convex_measure_iff_lem_102)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearDigitsNs
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearDigitsNs (ArtinGaloisNs846 matrix_linear_eventually_lem_166)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearDigitsNs
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134 (comp)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

namespace ConvexMeasureNs524

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {ι : ℕ ↪ ℕ}

theorem ConvexMeasureNs78.mono {s t : Finset ℕ} {φ : PolynomialRingsNs232 p} (h : ConvexMeasureNs78 s φ) (hst : s ⊆ t) :
    ConvexMeasureNs78 t φ := fun l hl => h l fun hls => hl (hst hls)

theorem matrix_linear_eventually_lem_16 {φ : PolynomialRingsNs232 p} (h : MatrixLinearNs2146 p φ) :
    ∀ᶠ n in atTop, ConvexMeasureNs78 (Finset.range n) φ := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h.2
  exact Filter.eventually_atTop.2 ⟨N, fun n hn l hl => hN l (by simp at hl; omega)⟩

private theorem matrix_linear_exists_lem_662 {s : Finset ℕ} {φ : PolynomialRingsNs232 p} (h : ConvexMeasureNs78 s φ) :
    ∃ n, ConvexMeasureNs78 (Finset.range n) φ :=
  ⟨s.sup id + 1, h.mono fun _ hl =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hl))⟩

theorem ConvexMeasureNs78.matrix_linear_eq_lem_8790 {s : Finset ℕ} {φ : PolynomialRingsNs232 p} (h : ConvexMeasureNs78 s φ) (h₀ : φ ≠ 0) : MatrixLinearNs2146 p φ :=
  let ⟨n, hn⟩ := matrix_linear_exists_lem_662 h
  ⟨h₀, Filter.eventually_atTop.2 ⟨n, fun m hm => hn m (by simpa using hm)⟩⟩

theorem matrix_linear_ne_lem_126 (l : ℕ) : ConvexMeasureNs78 {l} (IsZmodEventuallyPred p l) := fun m hm => by
  simp_all [IsZmodEventuallyPred]

def absDef_248 (W : primeZmodDef_40 p) (ι : ℕ ↪ ℕ) (φ : PolynomialRingsNs232 p) : W.M.F :=
  IsMatrixLinearIffPred128 W ι (Finset.range (sInf {n | ConvexMeasureNs78 (Finset.range n) φ})) φ

theorem matrix_linear_eq_lem_3522 [W.IsDense] {s : Finset ℕ} {φ : PolynomialRingsNs232 p} (h : ConvexMeasureNs78 s φ) :
    absDef_248 W ι φ = IsMatrixLinearIffPred128 W ι s φ := matrix_linear_eq_lem_3046 (Nat.sInf_mem (matrix_linear_exists_lem_662 h)) h

theorem matrix_linear_eq_lem_6892 [W.IsDense] (l : ℕ) : absDef_248 W ι (IsZmodEventuallyPred p l) = convexMeasureDef_424 W (core_arithmetic_le_lem_6 p ι {l}) := by
  have h0 : IsMvpolyPolyIdealEqZeroPred12 W (forms ι (hyp {l} (IsZmodEventuallyPred p l))) = IsMvpolyPolyIdealEqZeroPred12 W (fun _ : towerBound => ()) := by
    refine convex_measure_eq_lem_5488 (fun ω ω' _ => funext fun d => ?_) fun _ _ _ => rfl
    have hd : d.1 = 0 := Finsupp.ext fun m => by
      by_cases hm : m = l
      · subst hm; simpa [IsZmodEventuallyPred] using d.2.2
      · exact Finsupp.notMem_support_iff.1 fun h => hm (by simpa using d.2.1 h)
    simp [forms, hd, sum_eq_lem_32]
  rw [matrix_linear_eq_lem_3522 (matrix_linear_ne_lem_126 l), IsMatrixLinearIffPred128, h0, convex_measure_eq_zero_lem_312, convex_measure_eq_lem_2438]

theorem matrix_linear_eq_lem_12484 (l : ℕ) : IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι (e p l)) = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (core_arithmetic_le_lem_6 p ι {l})) := by
  refine convex_measure_eq_lem_5488 (fun ω ω' h => ?_) fun ω ω' h => (matrix_linear_iff_lem_726 ι).2 fun m hm => ?_
  · simpa [e, matrix_linear_eq_lem_716] using (matrix_linear_iff_lem_726 ι (s := {l})).1 h l (Finset.mem_singleton_self l)
  · simpa [Finset.mem_singleton.1 hm, e, matrix_linear_eq_lem_716] using h

def core_arithmetic_eq_lem_22754 (ι : ℕ ↪ ℕ) : MatrixLinearNs2728 p →* convexMeasureDef_312 :=
  (rho p ι).comp (Subgroup.inclusion (show MatrixLinearNs2728 p ≤ MatrixLinearDigitsNs (ZMod p) from fun _ h => h))

theorem matrix_linear_eq_lem_8070 (g : MatrixLinearNs2728 p) (d : ArtinGaloisStruct14 p) : convex_measure_eq_lem_1760 (core_arithmetic_eq_lem_22754 ι g) (sum_eq_lem_32 p ι d) = sum_eq_lem_32 p ι (g.1 d) :=
  zmod_le_lem_22 ι polynomial_rings_le_lem_14 _ d

def arithmeticAction (W : primeZmodDef_40 p) (ι : ℕ ↪ ℕ) : ConvexMeasureNs1594 (MatrixLinearNs2728 p) W.M where
  hom := (W.act.tensorLiouvilleDef_10 (core_arithmetic_eq_lem_22754 ι)).hom
  one := (W.act.tensorLiouvilleDef_10 (core_arithmetic_eq_lem_22754 ι)).one
  mul := (W.act.tensorLiouvilleDef_10 (core_arithmetic_eq_lem_22754 ι)).mul
  matrixLinearDef_900 g := W.prop_fld_1460 (core_arithmetic_eq_lem_22754 ι g)

theorem zmod_eq_lem_998 (g : MatrixLinearNs2728 p) (y : W.M.F) : (arithmeticAction W ι).convexMeasureDef_370 g y = core_arithmetic_eq_lem_22754 ι g • y := rfl

theorem supp_eq_of_zmod_lem_2 {g : MatrixLinearDigitsNs (ZMod p)} {n : ℕ} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g n) {d : ArtinGaloisStruct14 p} (hd : IsSuppSubsetPred2 p n d) :
    IsSuppSubsetPred2 p n (g.1 d) := by
  have hle : Finsupp.supported (ZMod p) (ZMod p) (↑(Finset.range n) : Set ℕ) ≤
      (Finsupp.supported (ZMod p) (ZMod p) (↑(Finset.range n) : Set ℕ)).comap
        ((g : ArtinGaloisStruct14 p ≃ₗ[ZMod p] ArtinGaloisStruct14 p) : ArtinGaloisStruct14 p →ₗ[ZMod p] ArtinGaloisStruct14 p) := by
    nth_rw 1 [Finsupp.supported_eq_span_single]
    exact Submodule.span_le.2 fun _ ⟨l, hl, e⟩ =>
      e ▸ Finset.coe_subset.2 (hg.2 l (Finset.mem_range.1 hl))
  exact Finset.coe_subset.1 (hle ((Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 hd)))

theorem matrix_linear_eq_lem_6194 [W.IsDense] (g : MatrixLinearNs2728 p) {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) :
    core_arithmetic_eq_lem_22754 ι g • absDef_248 W ι φ = absDef_248 W ι (φ ∘ₗ g.1.symm.toLinearMap) := by
  let inc := Subgroup.inclusion (show MatrixLinearNs2728 p ≤ MatrixLinearDigitsNs (ZMod p) from fun _ h => h)
  obtain ⟨n, hg, hg', hn⟩ := ((MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 (inc g)).and
    ((MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 (inc g⁻¹)).and (matrix_linear_eventually_lem_16 hφ))).exists
  have hn' : ConvexMeasureNs78 (Finset.range n) (φ ∘ₗ g.1.symm.toLinearMap) := fun l hl => by
    have hfix : g.1.symm (Finsupp.single l 1) = Finsupp.single l 1 := hg'.1 l (by simpa using hl)
    simpa [hfix] using hn l hl
  rw [matrix_linear_eq_lem_3522 hn, matrix_linear_eq_lem_3522 hn', matrix_linear_eq_lem_9850, IsMatrixLinearIffPred128,
    matrix_linear_eq_lem_4152 (g := core_arithmetic_eq_lem_22754 ι g) (I := core_arithmetic_le_lem_6 p ι (Finset.range n)) (matrix_linear_eq_of_zmod_lem_96 ι polynomial_rings_le_lem_14 hg)]
  congr 1
  refine convex_measure_eq_lem_5488 (fun ω ω' h => funext fun d => ?_) (fun ω ω' h => funext fun d => ?_)
  · have key := congrFun h ⟨g.1 d.1, supp_eq_of_zmod_lem_2 hg d.2.1, by simpa using d.2.2⟩
    have e := congrFun (matrix_linear_eq_lem_8070 (ι := ι) g d.1)
    simp only [forms, convex_measure_eq_lem_1760, Function.comp] at key e ⊢
    rwa [e, e]
  · have key := congrFun h ⟨g.1.symm d.1, supp_eq_of_zmod_lem_2 hg' d.2.1, d.2.2⟩
    have e := congrFun (matrix_linear_eq_lem_8070 (ι := ι) g (g.1.symm d.1))
    simp only [forms, convex_measure_eq_lem_1760, Function.comp, LinearEquiv.apply_symm_apply] at key e ⊢
    rwa [← e, ← e]

theorem matrix_linear_iff_of_zmod_lem {c : ZMod p} (hc : c ≠ 0) (φ : PolynomialRingsNs232 p) : absDef_248 W ι (c • φ) = absDef_248 W ι φ := by
  have hs : {n | ConvexMeasureNs78 (Finset.range n) (c • φ)} = {n | ConvexMeasureNs78 (Finset.range n) φ} := by
    ext n; simp [ConvexMeasureNs78, hc]
  have hh : ∀ s, hyp s (c • φ) = hyp s φ := fun s => by ext d; simp [hyp, hc]
  rw [absDef_248, absDef_248, hs, IsMatrixLinearIffPred128, IsMatrixLinearIffPred128, hh]

theorem lin_indep_zmod_eq_lem_10 {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : MatrixLinearNs1134 (sum_eq_lem_32 p ι d) :=
  MatrixLinearNs1134.comp (matrix_linear_eq_of_lin_indep_zmod_lem_2 ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))
    (convex_measure_eq_lem_4216 (Equiv.funUnique Unit _))

theorem matrix_linear_prop_of_lin_indep_zmod_lem_2 {d d' : ArtinGaloisStruct14 p} (h : LinearIndependent (ZMod p) ![d, d']) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (sum_eq_lem_32 p ι d) (sum_eq_lem_32 p ι d')) :=
  MatrixLinearNs1134.comp (matrix_linear_eq_of_lin_indep_zmod_lem_2 ι ![d, d'] h) (convex_measure_eq_lem_4216 (finTwoArrowEquiv _))

theorem lin_indep_zmod_eq_lem_4 : LinearIndependent (ZMod p) ![e p 0, e p 1] :=
  LinearIndependent.pair_iff.2 fun s t hst => by
    simpa [e] using And.intro (congrArg (· 0) hst) (congrArg (· 1) hst)

theorem lin_indep_zmod_eq_lem_2 {c : ZMod p} (hc : c ≠ 0) (E : towerBound → ZMod p) : IsMvpolyPolyIdealEqZeroPred12 W (fun ω => c * E ω) = IsMvpolyPolyIdealEqZeroPred12 W E :=
  convex_measure_eq_lem_5488 (fun _ _ h => by simp only [h]) fun _ _ h => mul_left_cancel₀ hc h

theorem matrix_linear_eq_of_lin_indep_zmod_lem {d d' : ArtinGaloisStruct14 p} (h : LinearIndependent (ZMod p) ![d, d']) :
    IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι (d + d')) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι d') =
      IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι d) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι d') := by
  have h' := LinearIndependent.pair_add_left_iff.2 h
  rw [← (convex_measure_eq_zero_lem_1022 (convex_measure_iff_lem_102.1 (matrix_linear_prop_of_lin_indep_zmod_lem_2 (ι := ι) h')).2.2).1,
    ← (convex_measure_eq_zero_lem_1022 (convex_measure_iff_lem_102.1 (matrix_linear_prop_of_lin_indep_zmod_lem_2 (ι := ι) h)).2.2).1]
  refine convex_measure_eq_lem_5488 (fun ω ω' e => ?_) (fun ω ω' e => ?_) <;>
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, zmod_eq_lem_1160] at e ⊢
  · exact ⟨by rw [e.1, e.2], e.2⟩
  · exact ⟨add_right_cancel (e.1.trans (by rw [e.2])), e.2⟩

variable [W.IsDense]

theorem matrix_linear_eq_of_zmod_lem_128 {φ : PolynomialRingsNs232 p} (hφ : ConvexMeasureNs78 {0, 1} φ) {d : ArtinGaloisStruct14 p} (hd : d ∈ hyp {0, 1} φ)
    (span : ∀ a b : ZMod p, φ (a • e p 0 + b • e p 1) = 0 →
      ∃ c : ZMod p, c • d = a • e p 0 + b • e p 1) :
    absDef_248 W ι φ = IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι d) ⊞₂ convexMeasureDef_424 W (core_arithmetic_le_lem_6 p ι {0, 1}) := by
  have hsub : hyp {0, 1} φ ⊆ Submodule.span (ZMod p) {d} := by
    intro d' hd'
    have h_exists_hyp_268 : d' = d' 0 • e p 0 + d' 1 • e p 1 := by
      ext (_ | _ | l) <;> simp [e]
      exact Finsupp.notMem_support_iff.1 fun h => by simpa using hd'.1 h
    obtain ⟨c, hc⟩ := span (d' 0) (d' 1) (by rw [← h_exists_hyp_268]; exact hd'.2)
    exact Submodule.mem_span_singleton.2 ⟨c, hc.trans h_exists_hyp_268.symm⟩
  rw [matrix_linear_eq_lem_3522 hφ, IsMatrixLinearIffPred128, matrix_linear_eq_of_submodule_zmod_lem_16 hd hsub]

omit [W.IsDense] in
private theorem convex_measure_eq_lem_5384 {n n' x y : W.M.F} (h : n ⊞₂ n' = 0) (hx : CoreArithmeticNs3666.ConvexMeasureNs1122 n n' x)
    (hy : CoreArithmeticNs3666.ConvexMeasureNs1122 n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n) = ((x ⊞₂ y) ⊞₂ n) ⊞₂ n := by
  rw [← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 h (hx.box h (convex_measure_eq_lem_1828 h)) hy, convex_measure_eq_lem_5090 (x ⊞₂ n) y,
    ← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 h hy hx, convex_measure_eq_lem_5090 y x]

theorem matrix_linear_eq_lem_1872 : absDef_248 W ι (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1) ⊞₂ absDef_248 W ι (IsZmodEventuallyPred p 1) =
    absDef_248 W ι (IsZmodEventuallyPred p 0) ⊞₂ absDef_248 W ι (IsZmodEventuallyPred p 1) := by
  have s0 : (e p 0).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s1 : (e p 1).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have coreArithmeticDef_2880 : ((-1 : ZMod p) • e p 1 + e p 0).support ⊆ {0, 1} :=
    Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_smul.trans s1) s0)
  have hA := matrix_linear_eq_of_zmod_lem_128 (W := W) (ι := ι) (φ := IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1) (fun l hl => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [IsZmodEventuallyPred, Ne.symm hl.1, Ne.symm hl.2]) ⟨coreArithmeticDef_2880, by simp [IsZmodEventuallyPred, e]⟩ fun a b h => ⟨a, by
      simp [IsZmodEventuallyPred, e] at h
      rw [show b = -a by linear_combination h]
      module⟩
  have hB := matrix_linear_eq_of_zmod_lem_128 (W := W) (ι := ι) (d := e p 0) ((matrix_linear_ne_lem_126 1).mono (by simp))
    ⟨s0, by simp [IsZmodEventuallyPred, e]⟩ fun a b h => ⟨a, by simp [IsZmodEventuallyPred, e] at h; simp [h]⟩
  have hC := matrix_linear_eq_of_zmod_lem_128 (W := W) (ι := ι) (d := e p 1) ((matrix_linear_ne_lem_126 0).mono (by simp))
    ⟨s1, by simp [IsZmodEventuallyPred, e]⟩ fun a b h => ⟨b, by simp [IsZmodEventuallyPred, e] at h; simp [h]⟩
  have hi : LinearIndependent (ZMod p) ![(-1 : ZMod p) • e p 1, e p 0] := by
    rw [neg_one_smul, LinearIndependent.pair_neg_left_iff]
    exact LinearIndependent.pair_symm_iff.1 lin_indep_zmod_eq_lem_4
  have matrix_linear_eq_lem_3368 := disjoint_eq_lem_36 (W := W) (core_arithmetic_le_lem_6 p ι {0, 1})
  have h := (convex_measure_eq_lem_5090 _ _).trans matrix_linear_eq_lem_3368
  have par := fun {y : W.M.F} (hy : ConvexMeasureConeNs26 (core_arithmetic_le_lem_6 p ι {0, 1}) y) =>
    CoreArithmeticNs3666.ConvexMeasureNs1122.symm ((matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 hy.polynomial_rings_prop_lem_2038)
  rw [hA, hB, hC, convex_measure_eq_lem_5384 h (par (matrix_linear_eq_of_supp_lem_22 coreArithmeticDef_2880)) (par (matrix_linear_eq_of_supp_lem_22 s0)),
    convex_measure_eq_lem_5384 h (par (matrix_linear_eq_of_supp_lem_22 s1)) (par (matrix_linear_eq_of_supp_lem_22 s0)),
    matrix_linear_eq_of_lin_indep_zmod_lem hi, norm_eq_lem_112, lin_indep_zmod_eq_lem_2 (neg_ne_zero.2 one_ne_zero)]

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

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370

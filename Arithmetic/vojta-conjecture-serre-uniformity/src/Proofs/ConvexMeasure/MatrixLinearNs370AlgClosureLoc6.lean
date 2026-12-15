module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNe
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure746
public import Proofs.MatrixLinear.MatrixLinearNs370DigitsZmodZmod
import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinearNs2878
import Proofs.ConvexMeasure.MatrixLinearNs370PeriodicWittSubspaceExists
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticMem

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable (p : ℕ) [Fact p.Prime]

abbrev AlgClosureLoc6 : Type := AlgebraicClosure (ZMod p)
def ConvexMeasureNs1140 (γ : ℝ → ℝ≥0) : Prop := Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)
def zmodDef_38 : Measure ℝ := (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity fun μ => ENNReal.ofReal μ⁻¹
def zmodDef_6 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (s : OnePoint (ZMod p)) : M.F :=
  convexMeasureDef_844 p (N.map (linear_recurrence_le_lem p)) (fun v => z (Function.invFun (linear_recurrence_le_lem p) v)) (linear_recurrence_le_lem p s)
def IsSuppSubsetPred2 (i : ℕ) (d : ArtinGaloisStruct14 p) : Prop := d.support ⊆ Finset.range i
def IsAbsZmodEqZeroPred (i : ℕ) (φ : PolynomialRingsNs232 p) : Prop := ∀ l < i, φ (Finsupp.single l 1) = 0
def absZmodDef_44 (d d' : ArtinGaloisStruct14 p) : OnePoint (ZMod p) → ArtinGaloisStruct14 p
  | OnePoint.infty => d'
  | (s : ZMod p) => d + s • d'

structure ConvexMeasureNs198 (M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) where
  M₀ : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)
  mass : M₀.mass_2 = 1
  a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M₀
  X : ConvexMeasureNs34 a
  B : ConvexMeasureNs1978 X
  φ : M₀.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170
  matrixLinearDef_900 : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := M) (φ.app ι S) = ConvexMeasureNs826.matrixLinearDef_900 S

variable {p} {M M' : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)}
structure ConvexMeasureNs426 (𝒦 : Set M.F) : Prop where
  cone : ConvexMeasureConeNs22 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z s, (∀ v ∈ N, z v ∈ 𝒦) → zmodDef_6 p N z s ∈ 𝒦
structure ConvexMeasureNs372 (𝒦 : Set (M.F × M'.F)) : Prop where
  zero : (0, 0) ∈ 𝒦
  smul : ∀ (c : ℝ≥0) x x', (x, x') ∈ 𝒦 → (c • x, c • x') ∈ 𝒦
  box : ∀ x x' y y', (x, x') ∈ 𝒦 → (y, y') ∈ 𝒦 → (x ⊞₂ y, x' ⊞₂ y') ∈ 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z z' s, (∀ v ∈ N, (z v, z' v) ∈ 𝒦) → (zmodDef_6 p N z s, zmodDef_6 p N z' s) ∈ 𝒦
set_option linter.unusedVariables false in
theorem abs_le_lem_2308 (hM : M.mass_2 = 1) (u : M.F) : ConvexMeasureNs426 {x | 0 ≤ tensorLiouvilleDef_126 u x} where
  cone := (closed_abs_le_lem_2 u).1
  closed := (closed_abs_le_lem_2 u).2
  fib N z s hz := by
    refine le_trans ?_ ((sum_le_lem_424 p _ _ _ u).trans_eq (convex_measure_eq_lem_500 _ _))
    refine Finset.sum_nonneg fun v core_arithmetic_eq_lem_15176 => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
    rw [Function.leftInverse_invFun (linear_recurrence_le_lem p).injective, convex_measure_eq_lem_500]
    exact hz w hw
set_option linter.unusedVariables false in
theorem abs_prop_lem (hM : M.mass_2 = 1) {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') : ConvexMeasureNs426 {x | FilteredRingGrading.WittSubspacePointsNs4 n n' x} where
  cone := ⟨(h.polynomial_rings_iff_lem_330 _).2 (convex_measure_eq_zero_lem_1000 n n'), fun c x hx => (h.polynomial_rings_iff_lem_330 _).2 (ConvexMeasureNs1122.smul ((h.polynomial_rings_iff_lem_330 x).1 hx) c),
    fun x hx y hy => (h.polynomial_rings_iff_lem_330 _).2 (ConvexMeasureNs1122.box h ((h.polynomial_rings_iff_lem_330 x).1 hx) ((h.polynomial_rings_iff_lem_330 y).1 hy))⟩
  closed := (abs_eq_lem_1020 h).closed
  fib N z s hz := convex_measure_prop_lem_498 p _ _ _ h fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
    rw [Function.leftInverse_invFun (linear_recurrence_le_lem p).injective]
    exact hz w hw
private theorem ConvexMeasureNs426.computable_eq_lem_10 {𝒦 : Set M.F} (h : ConvexMeasureNs426 𝒦) : ConvexMeasureNs372 {x : M.F × M'.F | x.1 ∈ 𝒦} :=
  ⟨h.cone.zero, fun c x _ => h.cone.smul c x, fun _ _ _ _ hx hy => h.cone.box _ hx _ hy,
    h.closed.preimage continuous_fst, fun N z _ s => h.fib N z s⟩
private theorem ConvexMeasureNs372.convex_measure_eq_lem_5930 {𝒦 : Set (M.F × M'.F)} (h : ConvexMeasureNs372 𝒦) : MatrixLinearNs2878 p 𝒦 :=
  ⟨h.closed, fun c x => h.smul c x.1 x.2, fun _ hx _ hy => h.box _ _ _ _ hx hy,
    fun z z' s hz => h.fib Finset.univ z z' s fun v _ => hz v⟩

section h_step_hyp_25340
set_option linter.unusedSectionVars false
theorem ConvexMeasureNs1140.const (c : ℝ≥0) : ConvexMeasureNs1140 p fun _ => c := ConvexMeasureNs884.measurable_eq_lem_54 c
theorem ConvexMeasureNs1140.add {γ γ' : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) (h' : ConvexMeasureNs1140 p γ') : ConvexMeasureNs1140 p (γ + γ') :=
  ConvexMeasureNs884.measurable_eq_lem_214 ⟨γ, h⟩ ⟨γ', h'⟩
theorem ConvexMeasureNs1140.mul {γ γ' : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) (h' : ConvexMeasureNs1140 p γ') : ConvexMeasureNs1140 p (γ * γ') := by
  obtain ⟨C, hC⟩ := h.2
  obtain ⟨C', hC'⟩ := h'.2
  refine ⟨h.1.mul h'.1, C * C', ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact mul_le_mul' (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)
theorem ConvexMeasureNs1140.smul {γ : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) (c : ℝ≥0) : ConvexMeasureNs1140 p (c • γ) := ConvexMeasureNs884.measurable_eq_lem_108 c ⟨γ, h⟩
omit [Fact p.Prime] in
private theorem ConvexMeasureNs1140.core_arithmetic_le_lem_78 {γ γ' : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) (h' : Measurable γ') (le : ∀ μ, γ' μ ≤ γ μ) :
    ConvexMeasureNs1140 p γ' := by
  obtain ⟨C, hC⟩ := h.2
  refine ⟨h', C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (le μ).trans (hC ⟨μ, hμ, rfl⟩)
theorem ConvexMeasureNs1140.core_arithmetic_prop_lem_12 {γ γ' : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) (h' : Measurable γ') : ConvexMeasureNs1140 p (γ - γ') :=
  h.core_arithmetic_le_lem_78 (h.1.sub h') fun _ => tsub_le_self
theorem ConvexMeasureNs1140.min {γ γ' : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) (h' : Measurable γ') : ConvexMeasureNs1140 p (γ ⊓ γ') :=
  h.core_arithmetic_le_lem_78 (h.1.inf h') fun _ => inf_le_left
theorem ConvexMeasureNs1140.convex_measure_prop_of_measurable_lem_4 {γ : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) {I : Set ℝ} (hI : MeasurableSet I) :
    ConvexMeasureNs1140 p (I.indicator γ) := h.core_arithmetic_le_lem_78 (h.1.indicator hI) (Set.indicator_le_self I γ)
theorem ConvexMeasureNs1140.polynomial_rings_eq_lem_6 : ConvexMeasureNs1140 p Real.toNNReal := by
  refine ⟨measurable_real_toNNReal, Real.toNNReal p, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_toNNReal hμ.2.le
private def ConvexMeasureNs1140.convexMeasureDef_166 {γ : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) : ConvexMeasureNs884 (p := p) := ⟨γ, h⟩
end h_step_hyp_25340

namespace ConvexMeasureNs198
variable (B : ConvexMeasureNs198 p M)
open Classical in
def F (γ : ℝ → ℝ≥0) (d : ArtinGaloisStruct14 p) : M.F :=
  if h : ConvexMeasureNs1140 p γ then ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ (B.matrixLinearDef_900 Unit) ((B.B.convex_measure_ne_zero_lem_166 ⟨γ, h⟩).F d) else 0
open Classical in
def H (γ : ℝ → ℝ≥0) (φ : PolynomialRingsNs232 p) : M.F :=
  if h : ConvexMeasureNs1140 p γ then ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ (B.matrixLinearDef_900 Unit) ((B.B.convex_measure_ne_zero_lem_166 ⟨γ, h⟩).H φ) else 0
def m : Measure ℝ := B.B.m
instance : IsFiniteMeasure B.m := B.B.fin
theorem convex_measure_eq_zero_lem_168 : B.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := B.B.supp
include B in
theorem sum_mem_lem_2074 : M.mass_2 = 1 := by
  rw [← B.mass, ConvexMeasureNs826.mass_2, ConvexMeasureNs826.mass_2, ← B.matrixLinearDef_900 Unit ⊤]
  exact congrArg ConvexMeasureNs826.matrixLinearDef_900 (B.φ.app Unit).map_top'.symm
private theorem convex_measure_eq_lem_5782 {γ} (hγ : ConvexMeasureNs1140 p γ) (d) :
    B.F γ d = ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ (B.matrixLinearDef_900 Unit) ((B.B.convex_measure_ne_zero_lem_166 hγ.convexMeasureDef_166).F d) := dite_eq_left hγ
private theorem convex_measure_eq_lem_4866 {γ} (hγ : ConvexMeasureNs1140 p γ) (φ) :
    B.H γ φ = ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ (B.matrixLinearDef_900 Unit) ((B.B.convex_measure_ne_zero_lem_166 hγ.convexMeasureDef_166).H φ) := dite_eq_left hγ
theorem convex_measure_eq_lem_380 {d} (hd : d ≠ 0) : B.F 1 d = ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ (B.matrixLinearDef_900 Unit) (B.X.F d) :=
  (B.convex_measure_eq_lem_5782 (ConvexMeasureNs1140.const 1) d).trans (congrArg _ (B.B.one.F hd))
theorem zmod_ne_zero_lem_2 {φ} (hφ : MatrixLinearNs2146 p φ) : B.H 1 φ = ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ (B.matrixLinearDef_900 Unit) (B.X.H φ) :=
  (B.convex_measure_eq_lem_4866 (ConvexMeasureNs1140.const 1) φ).trans (congrArg _ (B.B.one.H hφ))
variable {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ')
include hγ
theorem convex_measure_ne_zero_of_zmod_lem_2 {c : ZMod p} (hc : c ≠ 0) (d) : B.F γ (c • d) = B.F γ d := by
  rw [B.convex_measure_eq_lem_5782 hγ, B.convex_measure_eq_lem_5782 hγ, ConvexMeasureNs34.convex_measure_eq_lem_2454 _ c d hc]
theorem convex_measure_eq_lem_2454 (c : ℝ≥0) {d} (hd : d ≠ 0) : B.F (c • γ) d = c • B.F γ d := by
  rw [B.convex_measure_eq_lem_5782 (hγ.smul c), B.convex_measure_eq_lem_5782 hγ, (B.B.smul c hγ.convexMeasureDef_166 (hγ.smul c).convexMeasureDef_166 fun _ => rfl).F hd,
    ConvexMeasureNs34.convex_measure_eq_lem_4114, convex_measure_eq_zero_lem_1064]
theorem convex_measure_ne_zero_lem_106 (c : ℝ≥0) {φ} (hφ : MatrixLinearNs2146 p φ) : B.H (c • γ) φ = c • B.H γ φ := by
  rw [B.convex_measure_eq_lem_4866 (hγ.smul c), B.convex_measure_eq_lem_4866 hγ, (B.B.smul c hγ.convexMeasureDef_166 (hγ.smul c).convexMeasureDef_166 fun _ => rfl).H hφ,
    ConvexMeasureNs34.convex_measure_eq_lem_880, convex_measure_eq_zero_lem_1064]
theorem matrix_linear_eq_lem_3368 {d φ} (hφ : MatrixLinearNs2146 p φ) (h : φ d ≠ 0) : FilteredRingGrading.ConvexMeasureShiftNs (B.F γ d) (B.H γ φ) := by
  rw [B.convex_measure_eq_lem_5782 hγ, B.convex_measure_eq_lem_4866 hγ, convex_measure_eq_lem_2072]
  exact ConvexMeasureNs34.matrix_linear_eq_zero_lem_88 _ hφ h
theorem convex_measure_eq_of_lin_indep_zmod_lem_2 {d d'} (h : LinearIndependent (ZMod p) ![d, d']) :
    B.F γ (d + d') ⊞₂ B.F γ d' = B.F γ d ⊞₂ B.F γ d' := by
  simp only [B.convex_measure_eq_lem_5782 hγ, ← convex_measure_eq_lem_1150, ConvexMeasureNs34.matrix_linear_eq_of_lin_indep_zmod_lem_6 _ h]
include hγ'
theorem convex_measure_eq_lem_6122 {d} (hd : d ≠ 0) : B.F (γ + γ') d = B.F γ d ⊞₂ B.F γ' d := by
  rw [B.convex_measure_eq_lem_5782 (hγ.add hγ'), B.convex_measure_eq_lem_5782 hγ, B.convex_measure_eq_lem_5782 hγ', ← convex_measure_eq_lem_1150,
    (B.B.add hγ.convexMeasureDef_166 hγ'.convexMeasureDef_166 (hγ.add hγ').convexMeasureDef_166 fun _ => rfl).F hd]
theorem integral_ne_zero_lem {φ} (hφ : MatrixLinearNs2146 p φ) : B.H (γ + γ') φ = B.H γ φ ⊞₂ B.H γ' φ := by
  rw [B.convex_measure_eq_lem_4866 (hγ.add hγ'), B.convex_measure_eq_lem_4866 hγ, B.convex_measure_eq_lem_4866 hγ', ← convex_measure_eq_lem_1150,
    (B.B.add hγ.convexMeasureDef_166 hγ'.convexMeasureDef_166 (hγ.add hγ').convexMeasureDef_166 fun _ => rfl).H hφ]
theorem lin_indep_integral_zmod_eq_zero_lem_2 {d} (hd : d ≠ 0) : tensorLiouvilleDef_126 (B.F γ d) (B.F γ' d) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [B.convex_measure_eq_lem_5782 hγ, B.convex_measure_eq_lem_5782 hγ', convex_measure_eq_lem_2520, (B.B.convex_measure_eq_lem_100 _ _).lin_indep_integral_zmod_eq_zero_lem_2 hd, B.B.integral_eq_lem_164]
  rfl
theorem integral_ne_zero_of_lin_indep_zmod_lem {d d'} (h : LinearIndependent (ZMod p) ![d, d']) : tensorLiouvilleDef_126 (B.F γ d) (B.F γ' d') = 0 := by
  rw [B.convex_measure_eq_lem_5782 hγ, B.convex_measure_eq_lem_5782 hγ', convex_measure_eq_lem_2520, (B.B.convex_measure_eq_lem_100 _ _).matrix_linear_eq_zero_of_lin_indep_zmod_lem_2 h]
theorem integral_eq_lem_466 {d φ} (hφ : MatrixLinearNs2146 p φ) (h : φ d ≠ 0) :
    tensorLiouvilleDef_126 (B.F γ d) (B.H γ' φ) = -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have hd : d ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  rw [B.convex_measure_eq_lem_5782 hγ, B.convex_measure_eq_lem_4866 hγ', convex_measure_eq_lem_2520, (B.B.convex_measure_eq_lem_100 _ _).integral_eq_lem_466 hφ hd, ite_eq_right h, B.B.integral_eq_lem_164]
  rfl
theorem integral_eq_zero_lem_22 {d φ} (hφ : MatrixLinearNs2146 p φ) (hd : d ≠ 0) (h : φ d = 0) : tensorLiouvilleDef_126 (B.F γ d) (B.H γ' φ) = 0 := by
  rw [B.convex_measure_eq_lem_5782 hγ, B.convex_measure_eq_lem_4866 hγ', convex_measure_eq_lem_2520, (B.B.convex_measure_eq_lem_100 _ _).integral_eq_lem_466 hφ hd, ite_eq_left h]
theorem lin_indep_integral_zmod_eq_zero_lem {φ} (hφ : MatrixLinearNs2146 p φ) : tensorLiouvilleDef_126 (B.H γ φ) (B.H γ' φ) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [B.convex_measure_eq_lem_4866 hγ, B.convex_measure_eq_lem_4866 hγ', convex_measure_eq_lem_2520, (B.B.convex_measure_eq_lem_100 _ _).lin_indep_integral_zmod_eq_zero_lem hφ, B.B.integral_eq_lem_164]
  rfl
theorem convex_measure_eq_zero_of_lin_indep_zmod_lem {φ φ'} (hφ : MatrixLinearNs2146 p φ) (hφ' : MatrixLinearNs2146 p φ') (h : LinearIndependent (ZMod p) ![φ, φ']) :
    tensorLiouvilleDef_126 (B.H γ φ) (B.H γ' φ') = 0 := by
  rw [B.convex_measure_eq_lem_4866 hγ, B.convex_measure_eq_lem_4866 hγ', convex_measure_eq_lem_2520, (B.B.convex_measure_eq_lem_100 _ _).matrix_linear_eq_zero_of_lin_indep_zmod_lem hφ hφ' h]
theorem convex_measure_eq_zero_lem_586 (h : γ =ᵐ[B.m] γ') {d} (hd : d ≠ 0) : B.F γ d = B.F γ' d := by
  rw [B.convex_measure_eq_lem_5782 hγ, B.convex_measure_eq_lem_5782 hγ', (B.B.convex_measure_mem_lem_38 (γ := hγ.convexMeasureDef_166) (γ' := hγ'.convexMeasureDef_166) h).F hd]
omit hγ hγ'
theorem convex_measure_mem_lem_68 {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ → ArtinGaloisStruct14 p) (φ : σ → PolynomialRingsNs232 p)
    (hφ : ∀ α, MatrixLinearNs2146 p (φ α)) (h : ∀ α β, φ α (d β) = if α = β then 1 else 0) : ∃ 𝒦 : Set M.F, CoreArithmeticNs488 𝒦 ∧
      (∀ γ α, ConvexMeasureNs1140 p γ → B.F γ (d α) ∈ 𝒦 ∧ B.H γ (φ α) ∈ 𝒦) ∧
      ∀ γ α, ConvexMeasureNs1140 p γ → ∀ x ∈ 𝒦, FilteredRingGrading.WittSubspacePointsNs4 (B.F γ (d α)) (B.H γ (φ α)) x := by
  have hd : ∀ α, φ α (d α) ≠ 0 := fun α => by simp [h]
  have comm : FilteredRingGrading.ConvexMeasureNs1104 (fun q : ConvexMeasureNs884 (p := p) × σ => B.F q.1.1 (d q.2)) fun q => B.H q.1.1 (φ q.2) := by
    refine ⟨fun q => B.matrix_linear_eq_lem_3368 q.1.2 (hφ _) (hd _), fun ⟨γ, α⟩ ⟨γ', β⟩ => ?_⟩
    simp only [B.convex_measure_eq_lem_5782 γ.2, B.convex_measure_eq_lem_5782 γ'.2, B.convex_measure_eq_lem_4866 γ.2, B.convex_measure_eq_lem_4866 γ'.2, convex_measure_prop_lem_716]
    refine ⟨(B.B.convex_measure_eq_lem_100 _ _).matrix_linear_prop_of_zmod_lem_18 (hφ α) (hd α) (fun h0 => hd β (by rw [h0, map_zero])) ?_,
      (B.B.convex_measure_eq_lem_100 _ _).matrix_linear_prop_of_zmod_lem_30 (hφ α) (hd α) (hφ β) ?_⟩
    all_goals obtain rfl | coeff_ne_zero_of_val_lem := eq_or_ne α β
    · exact .inr ⟨1, (one_smul _ _).symm⟩
    · exact .inl (by simp [h, coeff_ne_zero_of_val_lem])
    · exact .inr ⟨1, (one_smul _ _).symm⟩
    · exact .inl (by simp [h, coeff_ne_zero_of_val_lem.symm])
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := comm.core_arithmetic_mem_lem_708
  exact ⟨𝒦, h₁, fun γ α hγ => h₂ (⟨γ, hγ⟩, α), fun γ α hγ => h₃ (⟨γ, hγ⟩, α)⟩
private def pull (B' : ConvexMeasureNs198 p M') (𝒦 : Set (M.F × M'.F)) (g : MatrixLinearNs2728 p) : Set (B.M₀.F × B'.M₀.F) :=
  {x | (ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ (B.matrixLinearDef_900 Unit) (B.a.convexMeasureDef_370 1 x.1), ConvexMeasureNs826.matrix_linear_prop_lem_2170 B'.φ (B'.matrixLinearDef_900 Unit) (B'.a.convexMeasureDef_370 g x.2)) ∈ 𝒦}
private theorem convex_measure_prop_lem_1694 (B' : ConvexMeasureNs198 p M') {𝒦 : Set (M.F × M'.F)} (h_step_hyp_13302 : ConvexMeasureNs372 𝒦) (g : MatrixLinearNs2728 p) :
    MatrixLinearNs2878 p (B.pull B' 𝒦 g) := (h_step_hyp_13302.convex_measure_eq_lem_5930.tensorLiouvilleDef_10 B.φ (B.matrixLinearDef_900 Unit) B'.φ (B'.matrixLinearDef_900 Unit)).arithmeticAction 1 g
private theorem convex_measure_iff_lem_284 (B' : ConvexMeasureNs198 p M') {𝒦 : Set (M.F × M'.F)} (g : MatrixLinearNs2728 p) {γ} (hγ : ConvexMeasureNs1140 p γ) {d}
    (hd : d ≠ 0) : ((B.B.convex_measure_ne_zero_lem_166 hγ.convexMeasureDef_166).F d, (B'.B.convex_measure_ne_zero_lem_166 hγ.convexMeasureDef_166).F d) ∈ B.pull B' 𝒦 g ↔
      (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦 := by
  simp only [pull, Set.mem_ofPred_eq, ConvexMeasureNs1594.convex_measure_eq_lem_2502, ConvexMeasureNs34.prop_fld_178 _ g d hd, convex_measure_eq_lem_5782 _ hγ]
private theorem convex_measure_iff_lem_160 (B' : ConvexMeasureNs198 p M') {𝒦 : Set (M.F × M'.F)} (g : MatrixLinearNs2728 p) {γ} (hγ : ConvexMeasureNs1140 p γ) {φ}
    (hφ : MatrixLinearNs2146 p φ) : ((B.B.convex_measure_ne_zero_lem_166 hγ.convexMeasureDef_166).H φ, (B'.B.convex_measure_ne_zero_lem_166 hγ.convexMeasureDef_166).H φ) ∈ B.pull B' 𝒦 g ↔
      (B.H γ φ, B'.H γ (IsAbsZmodEqPred2 g φ)) ∈ 𝒦 := by
  simp only [pull, Set.mem_ofPred_eq, ConvexMeasureNs1594.convex_measure_eq_lem_2502, ConvexMeasureNs34.prop_fld_2368 _ g φ hφ, convex_measure_eq_lem_4866 _ hγ]
private theorem convex_measure_mem_lem_82 (B' : ConvexMeasureNs198 p M') {𝒦 : Set (M.F × M'.F)} (g : MatrixLinearNs2728 p) {d} (hd : d ≠ 0)
    (h : (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦) : (B.X.F d, B'.X.F d) ∈ B.pull B' 𝒦 g := by
  rw [← B.B.one.F hd, ← B'.B.one.F hd]
  exact (B.convex_measure_iff_lem_284 B' g (ConvexMeasureNs1140.const 1) hd).2 h
private theorem convex_measure_mem_lem_292 (B' : ConvexMeasureNs198 p M') {𝒦 : Set (M.F × M'.F)} (g : MatrixLinearNs2728 p) {φ} (hφ : MatrixLinearNs2146 p φ)
    (h : (B.H 1 φ, B'.H 1 (IsAbsZmodEqPred2 g φ)) ∈ 𝒦) : (B.X.H φ, B'.X.H φ) ∈ B.pull B' 𝒦 g := by
  rw [← B.B.one.H hφ, ← B'.B.one.H hφ]
  exact (B.convex_measure_iff_lem_160 B' g (ConvexMeasureNs1140.const 1) hφ).2 h
private theorem convex_measure_ne_zero_lem_206 (B' : ConvexMeasureNs198 p M') {𝒦 : Set (M.F × M'.F)} (h_step_hyp_13302 : ConvexMeasureNs372 𝒦) (g : MatrixLinearNs2728 p) (i : ℕ)
    (hF : ∀ d, ¬ IsSuppSubsetPred2 p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, MatrixLinearNs2146 p φ → IsAbsZmodEqZeroPred p i φ → (B.H 1 φ, B'.H 1 (IsAbsZmodEqPred2 g φ)) ∈ 𝒦) {γ} (hγ : ConvexMeasureNs1140 p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, MatrixLinearNs2146 p φ → IsAbsZmodEqZeroPred p i φ → (B.H γ φ, B'.H γ (IsAbsZmodEqPred2 g φ)) ∈ 𝒦 := by
  obtain ⟨h₁, h₂⟩ := (B.convex_measure_prop_lem_1694 B' h_step_hyp_13302 g).all B.mass B'.mass B.B B'.B (i := i)
    (fun φ hφ hi => B.convex_measure_mem_lem_292 B' g hφ (hH φ hφ hi))
    (fun d hd => B.convex_measure_mem_lem_82 B' g (fun h0 => hd (by simp [h0])) (hF d hd)) hγ.convexMeasureDef_166
  exact ⟨fun d hd => (B.convex_measure_iff_lem_284 B' g hγ hd).1 (h₁ d hd), fun φ hφ hi => (B.convex_measure_iff_lem_160 B' g hγ hφ).1 (h₂ φ hφ hi)⟩
theorem cone_2 {𝒦 : Set M.F} (h_step_hyp_13302 : ConvexMeasureNs426 𝒦) (i : ℕ) (hF : ∀ d, ¬ IsSuppSubsetPred2 p i d → B.F 1 d ∈ 𝒦)
    (hH : ∀ φ, MatrixLinearNs2146 p φ → IsAbsZmodEqZeroPred p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : ConvexMeasureNs1140 p γ) :
    (∀ d, d ≠ 0 → B.F γ d ∈ 𝒦) ∧ ∀ φ, MatrixLinearNs2146 p φ → IsAbsZmodEqZeroPred p i φ → B.H γ φ ∈ 𝒦 :=
  B.convex_measure_ne_zero_lem_206 B h_step_hyp_13302.computable_eq_lem_10 1 i hF hH hγ
theorem convex_measure_mem_of_supp_zmod_lem {𝒦 : Set M.F} (h_step_hyp_13302 : ConvexMeasureNs426 𝒦) (i : ℕ) (d₀ : ArtinGaloisStruct14 p) (h₀ : d₀ ≠ 0) (hi : IsSuppSubsetPred2 p i d₀)
    (hF : ∀ (c : ZMod p) (d : ArtinGaloisStruct14 p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → B.F 1 (c • d₀ + d) ∈ 𝒦)
    (hH : ∀ φ, MatrixLinearNs2146 p φ → IsAbsZmodEqZeroPred p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : ConvexMeasureNs1140 p γ) : B.F γ d₀ ∈ 𝒦 := by
  refine (B.convex_measure_iff_lem_284 B (𝒦 := {x | x.1 ∈ 𝒦}) 1 hγ h₀).1 ?_
  refine (B.convex_measure_prop_lem_1694 B h_step_hyp_13302.computable_eq_lem_10 1).poly_eq_lem_2 B.mass B.mass B.B B.B (i := i)
    (fun φ hφ hi => B.convex_measure_mem_lem_292 B 1 hφ (hH φ hφ hi)) h₀ hi
    (fun c d hd hd' => B.convex_measure_mem_lem_82 B 1 (fun h0 => ?_) (hF c d hd hd')) hγ.convexMeasureDef_166
  obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
  have hl₀ : d₀ l = 0 := by
    by_contra h
    exact (Finset.mem_range.1 (hi (Finsupp.mem_support_iff.2 h))).not_ge (hd' l hl)
  exact Finsupp.mem_support_iff.1 hl (by simpa [hl₀] using DFunLike.congr_fun h0 l)
theorem convex_measure_ne_zero_lem_28 (B' : ConvexMeasureNs198 p M') {𝒦 : Set (M.F × M'.F)} (h_step_hyp_13302 : ConvexMeasureNs372 𝒦) (g : MatrixLinearNs2728 p) (i : ℕ)
    (hF : ∀ d, ¬ IsSuppSubsetPred2 p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, MatrixLinearNs2146 p φ → IsAbsZmodEqZeroPred p i φ → (B.H 1 φ, B'.H 1 (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦) {γ} (hγ : ConvexMeasureNs1140 p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, MatrixLinearNs2146 p φ → IsAbsZmodEqZeroPred p i φ → (B.H γ φ, B'.H γ (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦 :=
  B.convex_measure_ne_zero_lem_206 B' h_step_hyp_13302 g i hF hH hγ
def ConvexMeasureNs1268 (y : M.F) : Prop := ∀ d φ, MatrixLinearNs2146 p φ → φ d ≠ 0 → FilteredRingGrading.WittSubspacePointsNs4 (B.F 1 d) (B.H 1 φ) y
private theorem convex_measure_eq_lem_5922 (x : ℕ → B.M₀.F) (n : ℕ) :
    absDef_120 (fun i => ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ (B.matrixLinearDef_900 Unit) (x i)) n = ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ (B.matrixLinearDef_900 Unit) (absDef_120 x n) := by
  induction n with
  | zero => exact (convex_measure_eq_zero_lem_734 _ _).symm
  | succ n ih => rw [absDef_120, absDef_120, ih, convex_measure_eq_lem_1150]
private theorem ConvexMeasureNs1268.mvpoly_poly_eq_lem {B : ConvexMeasureNs198 p M} {y : M.F} (h : B.ConvexMeasureNs1268 y) :
    (∀ d, d ≠ 0 → tensorLiouvilleDef_126 y (B.F 1 d) = 0) ∧ ∀ φ, MatrixLinearNs2146 p φ → tensorLiouvilleDef_126 y (B.H 1 φ) = 0 := by
  have sum : ∀ d φ, MatrixLinearNs2146 p φ → φ d ≠ 0 → tensorLiouvilleDef_126 y (B.F 1 d) + tensorLiouvilleDef_126 y (B.H 1 φ) = 0 := fun d φ hφ hd =>
    ((B.matrix_linear_eq_lem_3368 (ConvexMeasureNs1140.const 1) hφ hd).polynomial_rings_iff_lem_330 y).1 (h d φ hφ hd)
  have diag : ∀ n, tensorLiouvilleDef_126 y (B.F 1 (e p n)) + tensorLiouvilleDef_126 y (B.H 1 (IsZmodEventuallyPred p n)) = 0 := fun n =>
    sum _ _ (convex_measure_eq_lem_5268 n) (by simp)
  have statement_type_bridge : ∀ n, tensorLiouvilleDef_126 y (B.F 1 (e p n)) = tensorLiouvilleDef_126 y (B.F 1 (e p 0)) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    have h₀ : (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p n) (e p 0) ≠ 0 := by simp [hn]
    have hφ : MatrixLinearNs2146 p (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p n) := ⟨fun h0 => h₀ (by simp [h0]), by
      filter_upwards [eventually_gt_atTop n] with m hm
      simp [hm.ne, (Nat.zero_lt_of_lt hm).ne]⟩
    linarith [sum _ _ hφ h₀, sum (e p n) _ hφ (by simp [hn.symm])]
  have norm_mem_lem_4 := B.X.matrix_linear_eq_lem_12440 (Function.Embedding.refl ℕ)
  have le : tensorLiouvilleDef_126 y (B.F 1 (e p 0)) ≤ 0 := by
    refine convex_measure_le_lem_2738 (x := fun i => B.F 1 (e p i)) (ξ := y) (C := norm_integral_eq_of_measurable_lem (B.X.f 0) ^ 2) (fun n => ?_)
      fun i => by rw [convex_measure_eq_lem_500 _ y, statement_type_bridge i]
    simp only [B.convex_measure_eq_lem_380 (matrix_linear_ne_zero_lem _), B.convex_measure_eq_lem_5922, convex_measure_eq_lem_3402]
    exact (norm_mem_lem_4 n).1.le
  have ge : -tensorLiouvilleDef_126 y (B.F 1 (e p 0)) ≤ 0 := by
    refine convex_measure_le_lem_2738 (x := fun i => B.H 1 (IsZmodEventuallyPred p i)) (ξ := y) (C := norm_integral_eq_of_measurable_lem (B.X.f 0) ^ 2) (fun n => ?_)
      fun i => by rw [convex_measure_eq_lem_500 _ y]; linarith [statement_type_bridge i, diag i]
    simp only [B.zmod_ne_zero_lem_2 (convex_measure_eq_lem_5268 _), B.convex_measure_eq_lem_5922, convex_measure_eq_lem_3402]
    exact (norm_mem_lem_4 n).2.le
  refine ⟨fun d hd => ?_, fun φ hφ => ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
    linarith [sum d _ (convex_measure_eq_lem_5268 l) (Finsupp.mem_support_iff.1 hl), diag l, statement_type_bridge l]
  · obtain ⟨l, hl⟩ := hφ.convex_measure_eq_lem_4896
    linarith [sum _ φ hφ hl, statement_type_bridge l]
theorem ConvexMeasureNs1268.convex_measure_ne_zero_lem_166 {B : ConvexMeasureNs198 p M} {y : M.F} (h : B.ConvexMeasureNs1268 y) {γ} (hγ : ConvexMeasureNs1140 p γ) :
    (∀ d, d ≠ 0 → tensorLiouvilleDef_126 y (B.F γ d) = 0) ∧ (∀ φ, MatrixLinearNs2146 p φ → tensorLiouvilleDef_126 y (B.H γ φ) = 0) ∧
      ∀ d φ, MatrixLinearNs2146 p φ → φ d ≠ 0 → FilteredRingGrading.WittSubspacePointsNs4 (B.F γ d) (B.H γ φ) y := by
  obtain ⟨h₁, h₂⟩ := B.cone_2 (abs_le_lem_2308 B.sum_mem_lem_2074 y) 0 (fun d hd => (h.mvpoly_poly_eq_lem.1 d fun h0 => hd (by simp [IsSuppSubsetPred2, h0])).ge)
    (fun φ hφ _ => (h.mvpoly_poly_eq_lem.2 φ hφ).ge) hγ
  have zero : ∀ d φ, MatrixLinearNs2146 p φ → φ d ≠ 0 → tensorLiouvilleDef_126 y (B.F γ d) = 0 ∧ tensorLiouvilleDef_126 y (B.H γ φ) = 0 := fun d φ hφ hd => by
    have hF : 0 ≤ tensorLiouvilleDef_126 y (B.F γ d) := h₁ d fun h0 => hd (by rw [h0, map_zero])
    have hH : 0 ≤ tensorLiouvilleDef_126 y (B.H γ φ) := h₂ φ hφ fun l hl => absurd hl l.not_lt_zero
    constructor <;> linarith [(B.matrix_linear_eq_lem_3368 hγ hφ hd).convex_measure_iff_lem_230 y]
  refine ⟨fun d hd => ?_, fun φ hφ => ?_, fun d φ hφ hd => ((B.matrix_linear_eq_lem_3368 hγ hφ hd).polynomial_rings_iff_lem_330 y).2 ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
    exact (zero d _ (convex_measure_eq_lem_5268 l) (Finsupp.mem_support_iff.1 hl)).1
  · obtain ⟨l, hl⟩ := hφ.convex_measure_eq_lem_4896
    exact (zero _ φ hφ hl).2
  · rw [(zero d φ hφ hd).1, (zero d φ hφ hd).2, add_zero]
theorem convex_measure_prop_lem_204 {y : M.F} (hF : ∀ d, d ≠ 0 → 0 ≤ tensorLiouvilleDef_126 y (B.F 1 d)) (hH : ∀ φ, MatrixLinearNs2146 p φ → 0 ≤ tensorLiouvilleDef_126 y (B.H 1 φ)) :
    B.ConvexMeasureNs1268 y := fun d φ hφ hd => by
  have matrix_linear_eq_lem_3368 := B.matrix_linear_eq_lem_3368 (ConvexMeasureNs1140.const 1) hφ hd
  exact (matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 y).2 (le_antisymm (matrix_linear_eq_lem_3368.convex_measure_iff_lem_230 y)
    (add_nonneg (hF d fun h0 => hd (by rw [h0, map_zero])) (hH φ hφ)))
theorem abs_ne_zero_lem_122 : ConvexMeasureNs426 {y | B.ConvexMeasureNs1268 y} := by
  have h : ∀ d φ, MatrixLinearNs2146 p φ → φ d ≠ 0 → ConvexMeasureNs426 {y | FilteredRingGrading.WittSubspacePointsNs4 (B.F 1 d) (B.H 1 φ) y} := fun d φ hφ hd =>
    abs_prop_lem B.sum_mem_lem_2074 (B.matrix_linear_eq_lem_3368 (ConvexMeasureNs1140.const 1) hφ hd)
  refine ⟨⟨fun d φ hφ hd => (h d φ hφ hd).cone.zero,
    fun c x hx d φ hφ hd => (h d φ hφ hd).cone.smul c x (hx d φ hφ hd),
    fun x hx y hy d φ hφ hd => (h d φ hφ hd).cone.box x (hx d φ hφ hd) y (hy d φ hφ hd)⟩, ?_,
    fun N z s hz d φ hφ hd => (h d φ hφ hd).fib N z s fun v core_arithmetic_eq_lem_15176 => hz v core_arithmetic_eq_lem_15176 d φ hφ hd⟩
  simp only [ConvexMeasureNs1268, Set.ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun hd =>
    (h d φ hφ hd).closed
def convexMeasureDef_736 (l : ℝ≥0) : ℝ :=
  norm_integral_eq_of_measurable_lem (zmodDef_6 p Finset.univ (fun v => l • B.F 1 (absZmodDef_44 p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) OnePoint.infty) ^ 2
private theorem convex_measure_eq_lem_5598 (l : ℝ≥0) : B.convexMeasureDef_736 l = (l • B.X).matrixLinearDef_20 := by
  have line : ∀ v, absZmodDef_44 p (Finsupp.single 0 1) (Finsupp.single 1 1) v = absZmodDef_34 v := fun v => by
    induction v using OnePoint.rec <;> rfl
  rw [ConvexMeasureNs34.matrixLinearDef_20, ConvexMeasureNs34.convexMeasureDef_654, ← convex_measure_eq_lem_3402 B.φ (B.matrixLinearDef_900 Unit), ← matrix_linear_eq_of_zmod_lem_164]
  simp only [convexMeasureDef_736, line, B.convex_measure_eq_lem_380 (matrix_linear_ne_zero_of_zmod_lem_20 _), ConvexMeasureNs34.convex_measure_eq_lem_4114, convex_measure_eq_zero_lem_1064]
  rfl
theorem log_integral_eq_lem_24 {l : ℝ≥0} (hl : 0 < l) : B.convexMeasureDef_736 l = (p + 1) ^ 2 * l ^ 2 / 2 * B.m.real Set.univ +
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  have mass : norm_integral_eq_of_measurable_lem (B.X.f 0) ^ 2 = B.m.real Set.univ := by
    rw [← B.B.one.1, ← convex_measure_eq_zero_lem_266]
    simpa [ConvexMeasureNs884.const, m] using B.B.integral_eq_lem_164 (.const 1) (.const 1)
  rw [convex_measure_eq_lem_5598, ConvexMeasureNs34.convex_measure_eq_lem_6568 B.mass, ← ConvexMeasureNs34.convex_measure_eq_lem_1792 B.mass B.X l OnePoint.infty,
    B.B.log_integral_eq_lem_20 B.mass l hl, ConvexMeasureNs34.f, ConvexMeasureNs34.convex_measure_eq_lem_4114, convex_measure_eq_lem_6884, mul_pow, mass, m]
  ring
theorem convex_measure_eq_lem_5012 (B' : ConvexMeasureNs198 p M') (hm : B.m Set.univ = B'.m Set.univ) (h : ∀ l, B.convexMeasureDef_736 l ≤ B'.convexMeasureDef_736 l) :
    B.m = B'.m := by
  refine convex_measure_eq_of_log_integral_lem B.convex_measure_eq_zero_lem_168 B'.convex_measure_eq_zero_lem_168 hm fun l hl => ?_
  have le := h l
  rwa [B.log_integral_eq_lem_24 hl, B'.log_integral_eq_lem_24 hl, Measure.real, Measure.real, hm, add_le_add_iff_left] at le
end ConvexMeasureNs198

end PlacedTensorLiouville.MatrixLinearNs370

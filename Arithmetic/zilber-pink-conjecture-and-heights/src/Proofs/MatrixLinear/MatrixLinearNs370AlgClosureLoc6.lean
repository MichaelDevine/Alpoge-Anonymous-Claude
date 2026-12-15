module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure746Part2
public import Proofs.MatrixLinear.MatrixLinearNs370DigitsZmodZmodPart2
import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinearNs2878Part2
import Proofs.ConvexMeasure.MatrixLinearNs370MvpolyPolySum
import Proofs.CoreArithmetic.PlacedTensorLiouvilleConeArtinGaloisNs1492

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

def zmodDef_38 : Measure ℝ := (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity fun μ =>
    ENNReal.ofReal μ⁻¹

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
theorem abs_le_lem_2308 (hM : M.mass_2 = 1) (u : M.F) : ConvexMeasureNs426 {x | 0 ≤ tensorLiouvilleDef_126 u x} := by
  refine ⟨(closed_abs_le_lem_2 u).1, (closed_abs_le_lem_2 u).2, fun N z s hz => ?_⟩
  show 0 ≤ tensorLiouvilleDef_126 u (convexMeasureDef_844 p _ _ _)
  rw [convex_measure_eq_lem_500]
  refine le_trans (Finset.sum_nonneg fun v core_arithmetic_eq_lem_15176 => ?_) (sum_le_lem_424 p _ _ _ u)
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
  rw [Function.leftInverse_invFun (linear_recurrence_le_lem p).injective w, convex_measure_eq_lem_500]
  exact hz w hw

set_option linter.unusedVariables false in
theorem abs_prop_lem (hM : M.mass_2 = 1) {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') :
    ConvexMeasureNs426 {x | FilteredRingGrading.WittSubspacePointsNs4 n n' x} := by
  refine ⟨⟨h.convex_measure_iff_lem_44.2 (convex_measure_eq_zero_lem_1000 n n'),
    fun c _ hx => h.convex_measure_iff_lem_44.2 ((h.convex_measure_iff_lem_44.1 hx).smul c),
    fun _ hx _ hy => h.convex_measure_iff_lem_44.2 (ConvexMeasureNs1122.box h (h.convex_measure_iff_lem_44.1 hx) (h.convex_measure_iff_lem_44.1 hy))⟩,
    h.abs_eq_lem_1020.closed, fun N z s hz => convex_measure_prop_lem_498 p _ _ _ h fun v core_arithmetic_eq_lem_15176 => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
  simpa only [Function.leftInverse_invFun (linear_recurrence_le_lem p).injective w, Set.mem_setOf_eq] using hz w hw

private theorem convex_measure_prop_of_measurable_lem_114 {γ δ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hδ : Measurable δ)
    (hle : ∀ x, δ x ≤ γ x) :
    ConvexMeasureNs1140 p δ := by
  obtain ⟨b, hb⟩ := hγ.2
  exact ⟨hδ, b, by rintro _ ⟨x, hx, rfl⟩; exact (hle x).trans (hb ⟨x, hx, rfl⟩)⟩

private theorem witt_subspace_exists_lem_6 {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) :
    ∃ b, ∀ x ∈ Set.Ico (1 : ℝ) p, γ x ≤ b :=
  hγ.2.imp fun _ hb x hx => hb ⟨x, hx, rfl⟩

section h_step_hyp_25340

set_option linter.unusedSectionVars false

theorem ConvexMeasureNs1140.const (c : ℝ≥0) : ConvexMeasureNs1140 p fun _ => c :=
  ⟨measurable_const, c, by rintro _ ⟨x, -, rfl⟩; exact le_rfl⟩

theorem ConvexMeasureNs1140.add {γ γ' : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) (h' : ConvexMeasureNs1140 p γ') : ConvexMeasureNs1140 p (γ + γ') := by
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := And.intro (witt_subspace_exists_lem_6 h) (witt_subspace_exists_lem_6 h')
  exact ⟨h.1.add h'.1, b + b', by rintro _ ⟨x, hx, rfl⟩; exact add_le_add (hb x hx) (hb' x hx)⟩

theorem ConvexMeasureNs1140.mul {γ γ' : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) (h' : ConvexMeasureNs1140 p γ') : ConvexMeasureNs1140 p (γ * γ') := by
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := And.intro (witt_subspace_exists_lem_6 h) (witt_subspace_exists_lem_6 h')
  exact ⟨h.1.mul h'.1, b * b', by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul' (hb x hx) (hb' x hx)⟩

theorem ConvexMeasureNs1140.smul {γ : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) (c : ℝ≥0) : ConvexMeasureNs1140 p (c • γ) := by
  obtain ⟨b, hb⟩ := witt_subspace_exists_lem_6 h
  exact ⟨h.1.const_smul c, c * b, by
    rintro _ ⟨x, hx, rfl⟩; simpa using mul_le_mul_of_nonneg_left (hb x hx) (zero_le (a := c))⟩

theorem ConvexMeasureNs1140.core_arithmetic_prop_lem_12 {γ γ' : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) (h' : Measurable γ') : ConvexMeasureNs1140 p (γ - γ') :=
  convex_measure_prop_of_measurable_lem_114 h (h.1.sub h') fun _ => tsub_le_self

theorem ConvexMeasureNs1140.min {γ γ' : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) (h' : Measurable γ') : ConvexMeasureNs1140 p (γ ⊓ γ') :=
  convex_measure_prop_of_measurable_lem_114 h (h.1.inf h') fun _ => inf_le_left

theorem ConvexMeasureNs1140.convex_measure_prop_of_measurable_lem_4 {γ : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) {I : Set ℝ} (hI : MeasurableSet I) :
    ConvexMeasureNs1140 p (I.indicator γ) :=
  convex_measure_prop_of_measurable_lem_114 h (h.1.indicator hI) fun x => Set.indicator_le_self _ _ x

theorem ConvexMeasureNs1140.polynomial_rings_eq_lem_6 : ConvexMeasureNs1140 p Real.toNNReal := by
  refine ⟨measurable_real_toNNReal, Real.toNNReal p, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact Real.toNNReal_le_toNNReal hx.2.le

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

private theorem matrix_linear_eq_lem_11778 (B : ConvexMeasureNs198 p M) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (d : ArtinGaloisStruct14 p) :
    B.F γ d = ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ (B.matrixLinearDef_900 Unit) ((B.B.convex_measure_ne_zero_lem_166 hγ.convexMeasureDef_166).F d) :=
  dif_pos hγ

private theorem matrix_linear_mem_lem_770 (B : ConvexMeasureNs198 p M) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (φ : PolynomialRingsNs232 p) :
    B.H γ φ = ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ (B.matrixLinearDef_900 Unit) ((B.B.convex_measure_ne_zero_lem_166 hγ.convexMeasureDef_166).H φ) :=
  dif_pos hγ

private theorem convex_measure_eq_lem_5646 : ConvexMeasureNs1140 p (1 : ℝ → ℝ≥0) := (ConvexMeasureNs884.const (p := p) 1).2

private theorem matrix_linear_prop_lem_2218 (B : ConvexMeasureNs198 p M) {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') :
    ConvexMeasureNs34.ConvexMeasureNs1172 (B.B.convex_measure_ne_zero_lem_166 hγ.convexMeasureDef_166) (B.B.convex_measure_ne_zero_lem_166 hγ'.convexMeasureDef_166) (B.B.convex_measure_ne_zero_lem_166 (hγ.add hγ').convexMeasureDef_166) :=
  B.B.add _ _ _ fun _ => rfl

private theorem convex_measure_eq_lem_2526 (B : ConvexMeasureNs198 p M) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (c : ℝ≥0) :
    ConvexMeasureNs34.Eqv (B.B.convex_measure_ne_zero_lem_166 (hγ.smul c).convexMeasureDef_166) (c • B.B.convex_measure_ne_zero_lem_166 ⟨γ, hγ⟩) :=
  B.B.smul c _ _ fun _ => rfl

private theorem submodule_zmod_eq_lem_26 (d d' : ArtinGaloisStruct14 p) :
    Submodule.span (ZMod p) {d + d', d'} = Submodule.span (ZMod p) {d, d'} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro x (rfl | rfl | _)
  · exact add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  · exact Submodule.subset_span (by simp)
  · simpa using sub_mem (Submodule.subset_span (by simp) : x + d' ∈ Submodule.span
      (ZMod p) {x + d', d'})
      (Submodule.subset_span (by simp) : d' ∈ Submodule.span (ZMod p) {x + d', d'})
  · exact Submodule.subset_span (by simp)

private theorem lin_indep_zmod_prop_lem_4 {d d' : ArtinGaloisStruct14 p}
    (h : LinearIndependent (ZMod p) ![d, d']) : LinearIndependent (ZMod p) ![d + d', d'] :=
  LinearIndependent.pair_iff.2 fun s t hst => by
    have := LinearIndependent.pair_iff.1 h s (s + t) (by rw [← hst]; module)
    exact ⟨this.1, by simpa [this.1] using this.2⟩

private theorem matrix_linear_prop_lem_1114 {M M' : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {𝒦 : Set (M.F × M'.F)}
    (h : ConvexMeasureNs372 𝒦) : MatrixLinearNs2878 p 𝒦 where
  closed := h.closed
  smul c x hx := h.smul c x.1 x.2 hx
  box x hx y hy := h.box x.1 x.2 y.1 y.2 hx hy
  fib z z' s hz := h.fib Finset.univ z z' s fun v _ => hz v

private theorem abs_mem_lem_144 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {𝒦 : Set M.F} (h : ConvexMeasureNs426 𝒦) :
    MatrixLinearNs2878 p {x : M.F × M.F | x.1 ∈ 𝒦} where
  closed := h.closed.preimage continuous_fst
  smul c x hx := h.cone.smul c x.1 hx
  box x hx y hy := h.cone.box x.1 hx y.1 hy
  fib z _ s hz := h.fib Finset.univ z s fun v _ => hz v

private abbrev matrixLinearDef_934 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {X : ConvexMeasureNs34 a}
    (B : ConvexMeasureNs1978 X) : ConvexMeasureNs1978 (B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const 1)) :=
  { B with one := ⟨rfl, rfl⟩ }

private theorem matrix_linear_prop_of_zmod_lem_32 (B : ConvexMeasureNs198 p M) {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ')
    {d v : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (hd : φ d ≠ 0) (core_arithmetic_eq_lem_15176 : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) :
    FilteredRingGrading.WittSubspacePointsNs4 (B.F γ d) (B.H γ φ) (B.F γ' v) := by
  simp only [ConvexMeasureNs198.F, ConvexMeasureNs198.H, hγ, hγ', dite_true]
  exact (convex_measure_prop_lem_716 B.φ (B.matrixLinearDef_900 Unit)).2 ((B.B.convex_measure_eq_lem_100 hγ'.convexMeasureDef_166 hγ.convexMeasureDef_166).matrix_linear_prop_of_zmod_lem_18 hφ hd core_arithmetic_eq_lem_15176 hf)

private theorem matrix_linear_prop_of_zmod_lem_26 (B : ConvexMeasureNs198 p M) {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ')
    {d : ArtinGaloisStruct14 p} {φ ψ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (hd : φ d ≠ 0) (hψ : MatrixLinearNs2146 p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) :
    FilteredRingGrading.WittSubspacePointsNs4 (B.F γ d) (B.H γ φ) (B.H γ' ψ) := by
  simp only [ConvexMeasureNs198.F, ConvexMeasureNs198.H, hγ, hγ', dite_true]
  exact (convex_measure_prop_lem_716 B.φ (B.matrixLinearDef_900 Unit)).2 ((B.B.convex_measure_eq_lem_100 hγ'.convexMeasureDef_166 hγ.convexMeasureDef_166).matrix_linear_prop_of_zmod_lem_30 hφ hd hψ hf)

theorem convex_measure_eq_zero_lem_168 : B.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := B.B.supp

include B in
theorem sum_mem_lem_2074 : M.mass_2 = 1 := by
  have h := B.matrixLinearDef_900 Unit ⊤
  rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_13016] at h
  exact h.trans B.mass

theorem convex_measure_eq_lem_380 {d} (hd : d ≠ 0) : B.F 1 d = ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ (B.matrixLinearDef_900 Unit) (B.X.F d) := by
  rw [ConvexMeasureNs198.F, dite_eq_left_of_eq_true (eq_true convex_measure_eq_lem_5646)]
  exact congrArg _ (B.B.one.F hd)

theorem zmod_ne_zero_lem_2 {φ} (hφ : MatrixLinearNs2146 p φ) : B.H 1 φ = ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ (B.matrixLinearDef_900 Unit) (B.X.H φ) := by
  rw [ConvexMeasureNs198.H, dite_eq_left_of_eq_true (eq_true convex_measure_eq_lem_5646)]
  exact congrArg _ (B.B.one.H hφ)

variable {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ')

include hγ

theorem convex_measure_ne_zero_of_zmod_lem_2 {c : ZMod p} (hc : c ≠ 0) (d) : B.F γ (c • d) = B.F γ d := by
  rw [matrix_linear_eq_lem_11778 B hγ, matrix_linear_eq_lem_11778 B hγ, (B.B.convex_measure_ne_zero_lem_166 _).convex_measure_eq_lem_2454 c d hc]

theorem convex_measure_eq_lem_2454 (c : ℝ≥0) {d} (hd : d ≠ 0) : B.F (c • γ) d = c • B.F γ d := by
  rw [matrix_linear_eq_lem_11778 B (hγ.smul c), matrix_linear_eq_lem_11778 B hγ, (convex_measure_eq_lem_2526 B hγ c).F hd, ← convex_measure_eq_zero_lem_1064]
  rfl

theorem convex_measure_ne_zero_lem_106 (c : ℝ≥0) {φ} (hφ : MatrixLinearNs2146 p φ) : B.H (c • γ) φ = c • B.H γ φ := by
  rw [matrix_linear_mem_lem_770 B (hγ.smul c), matrix_linear_mem_lem_770 B hγ, (convex_measure_eq_lem_2526 B hγ c).H hφ, ← convex_measure_eq_zero_lem_1064]
  rfl

theorem matrix_linear_eq_lem_3368 {d φ} (hφ : MatrixLinearNs2146 p φ) (h : φ d ≠ 0) : FilteredRingGrading.ConvexMeasureShiftNs (B.F γ d) (B.H γ φ) := by
  rw [matrix_linear_eq_lem_11778 B hγ, matrix_linear_mem_lem_770 B hγ, convex_measure_eq_lem_2072]
  exact (B.B.convex_measure_ne_zero_lem_166 _).matrix_linear_eq_zero_lem_88 hφ h

theorem convex_measure_eq_of_lin_indep_zmod_lem_2 {d d'} (h : LinearIndependent (ZMod p) ![d, d']) :
    B.F γ (d + d') ⊞₂ B.F γ d' = B.F γ d ⊞₂ B.F γ d' := by
  rw [matrix_linear_eq_lem_11778 B hγ, matrix_linear_eq_lem_11778 B hγ, matrix_linear_eq_lem_11778 B hγ, ← convex_measure_eq_lem_1150, ← convex_measure_eq_lem_1150,
    (B.B.convex_measure_ne_zero_lem_166 _).matrix_linear_eq_of_lin_indep_submodule_lem_18 (lin_indep_zmod_prop_lem_4 h) (submodule_zmod_eq_lem_26 d d')]

include hγ'

theorem convex_measure_eq_lem_6122 {d} (hd : d ≠ 0) : B.F (γ + γ') d = B.F γ d ⊞₂ B.F γ' d := by
  rw [matrix_linear_eq_lem_11778 B (hγ.add hγ'), matrix_linear_eq_lem_11778 B hγ, matrix_linear_eq_lem_11778 B hγ', (matrix_linear_prop_lem_2218 B hγ hγ').F hd, convex_measure_eq_lem_1150]

theorem integral_ne_zero_lem {φ} (hφ : MatrixLinearNs2146 p φ) : B.H (γ + γ') φ = B.H γ φ ⊞₂ B.H γ' φ := by
  rw [matrix_linear_mem_lem_770 B (hγ.add hγ'), matrix_linear_mem_lem_770 B hγ, matrix_linear_mem_lem_770 B hγ', (matrix_linear_prop_lem_2218 B hγ hγ').H hφ, convex_measure_eq_lem_1150]

theorem lin_indep_integral_zmod_eq_zero_lem_2 {d} (hd : d ≠ 0) : tensorLiouvilleDef_126 (B.F γ d) (B.F γ' d) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [matrix_linear_eq_lem_11778 B hγ, matrix_linear_eq_lem_11778 B hγ', convex_measure_eq_lem_2520, (B.B.convex_measure_eq_lem_100 _ _).lin_indep_integral_zmod_eq_zero_lem_2 hd, B.B.integral_eq_lem_164]; rfl

theorem integral_ne_zero_of_lin_indep_zmod_lem {d d'} (h : LinearIndependent (ZMod p) ![d, d']) : tensorLiouvilleDef_126 (B.F γ d) (B.F γ' d') = 0 := by
  rw [matrix_linear_eq_lem_11778 B hγ, matrix_linear_eq_lem_11778 B hγ', convex_measure_eq_lem_2520, (B.B.convex_measure_eq_lem_100 _ _).matrix_linear_eq_zero_of_lin_indep_zmod_lem_2 h]

theorem integral_eq_lem_466 {d φ} (hφ : MatrixLinearNs2146 p φ) (h : φ d ≠ 0) :
    tensorLiouvilleDef_126 (B.F γ d) (B.H γ' φ) = -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have hd : d ≠ 0 := by rintro rfl; exact h (map_zero φ)
  rw [matrix_linear_eq_lem_11778 B hγ, matrix_linear_mem_lem_770 B hγ', convex_measure_eq_lem_2520, (B.B.convex_measure_eq_lem_100 _ _).integral_eq_lem_466 hφ hd, ite_eq_right h, B.B.integral_eq_lem_164]; rfl

theorem integral_eq_zero_lem_22 {d φ} (hφ : MatrixLinearNs2146 p φ) (hd : d ≠ 0) (h : φ d = 0) :
    tensorLiouvilleDef_126 (B.F γ d) (B.H γ' φ) = 0 := by
  rw [matrix_linear_eq_lem_11778 B hγ, matrix_linear_mem_lem_770 B hγ', convex_measure_eq_lem_2520, (B.B.convex_measure_eq_lem_100 _ _).integral_eq_lem_466 hφ hd, ite_eq_left h]

theorem lin_indep_integral_zmod_eq_zero_lem {φ} (hφ : MatrixLinearNs2146 p φ) : tensorLiouvilleDef_126 (B.H γ φ) (B.H γ' φ) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [matrix_linear_mem_lem_770 B hγ, matrix_linear_mem_lem_770 B hγ', convex_measure_eq_lem_2520, (B.B.convex_measure_eq_lem_100 _ _).lin_indep_integral_zmod_eq_zero_lem hφ, B.B.integral_eq_lem_164]; rfl

theorem convex_measure_eq_zero_of_lin_indep_zmod_lem {φ φ'} (hφ : MatrixLinearNs2146 p φ) (hφ' : MatrixLinearNs2146 p φ')
    (h : LinearIndependent (ZMod p) ![φ, φ']) :
    tensorLiouvilleDef_126 (B.H γ φ) (B.H γ' φ') = 0 := by
  rw [matrix_linear_mem_lem_770 B hγ, matrix_linear_mem_lem_770 B hγ', convex_measure_eq_lem_2520, (B.B.convex_measure_eq_lem_100 _ _).matrix_linear_eq_zero_of_lin_indep_zmod_lem hφ hφ' h]

theorem convex_measure_eq_zero_lem_586 (h : γ =ᵐ[B.m] γ') {d} (hd : d ≠ 0) : B.F γ d = B.F γ' d := by
  rw [matrix_linear_eq_lem_11778 B hγ, matrix_linear_eq_lem_11778 B hγ', (B.B.convex_measure_mem_lem_38 (γ := ConvexMeasureNs1140.convexMeasureDef_166 hγ)
      (γ' := ConvexMeasureNs1140.convexMeasureDef_166 hγ') h).F hd]

omit hγ hγ'

theorem convex_measure_mem_lem_68 {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ → ArtinGaloisStruct14 p) (φ : σ → PolynomialRingsNs232 p)
    (hφ : ∀ α, MatrixLinearNs2146 p (φ α)) (h : ∀ α β, φ α (d β) = if α = β then 1 else 0) :
    ∃ 𝒦 : Set M.F, CoreArithmeticNs488 𝒦 ∧
      (∀ γ α, ConvexMeasureNs1140 p γ → B.F γ (d α) ∈ 𝒦 ∧ B.H γ (φ α) ∈ 𝒦) ∧
      ∀ γ α, ConvexMeasureNs1140 p γ → ∀ x ∈ 𝒦, FilteredRingGrading.WittSubspacePointsNs4 (B.F γ (d α)) (B.H γ (φ α)) x := by
  have one : ∀ α, φ α (d α) ≠ 0 := fun α => by simp [h]
  have comm : FilteredRingGrading.ConvexMeasureNs1104 (J := {γ : ℝ → ℝ≥0 // ConvexMeasureNs1140 p γ} × σ) (fun j => B.F j.1.1 (d j.2))
      (fun j => B.H j.1.1 (φ j.2)) := by
    refine ⟨fun j => B.matrix_linear_eq_lem_3368 j.1.2 (hφ j.2) (one j.2), fun i j => ?_⟩
    have core_arithmetic_eq_lem_15176 : d j.2 ≠ 0 := fun h0 => one j.2 (by simp [h0])
    rcases eq_or_ne i.2 j.2 with hij | hij
    · rw [hij]
      exact ⟨matrix_linear_prop_of_zmod_lem_32 B i.1.2 j.1.2 (hφ _) (one _) core_arithmetic_eq_lem_15176 (.inr ⟨1, (one_smul _ _).symm⟩),
        matrix_linear_prop_of_zmod_lem_26 B i.1.2 j.1.2 (hφ _) (one _) (hφ _) (.inr ⟨1, (one_smul _ _).symm⟩)⟩
    exact ⟨matrix_linear_prop_of_zmod_lem_32 B i.1.2 j.1.2 (hφ i.2) (one i.2) core_arithmetic_eq_lem_15176 (.inl (by simp [h, hij])),
      matrix_linear_prop_of_zmod_lem_26 B i.1.2 j.1.2 (hφ i.2) (one i.2) (hφ j.2) (.inl (by simp [h, Ne.symm hij]))⟩
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := comm.core_arithmetic_mem_lem_708
  exact ⟨𝒦, h₁, fun γ α hγ => h₂ (⟨γ, hγ⟩, α), fun γ α hγ => h₃ (⟨γ, hγ⟩, α)⟩

theorem cone_2 {𝒦 : Set M.F} (h_step_hyp_13302 : ConvexMeasureNs426 𝒦) (i : ℕ) (hF : ∀ d, ¬ IsSuppSubsetPred2 p i d → B.F 1 d ∈ 𝒦)
    (hH : ∀ φ, MatrixLinearNs2146 p φ → IsAbsZmodEqZeroPred p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : ConvexMeasureNs1140 p γ) :
    (∀ d, d ≠ 0 → B.F γ d ∈ 𝒦) ∧ ∀ φ, MatrixLinearNs2146 p φ → IsAbsZmodEqZeroPred p i φ → B.H γ φ ∈ 𝒦 := by
  have hS := MatrixLinearNs2878.tensorLiouvilleDef_10 (abs_mem_lem_144 h_step_hyp_13302) B.φ (B.matrixLinearDef_900 Unit) B.φ
    (B.matrixLinearDef_900 Unit)
  have key := MatrixLinearNs2878.all hS B.mass B.mass (matrixLinearDef_934 B.B) (matrixLinearDef_934 B.B) (i := i)
    (fun φ hφ h_eq_hyp_890 => by have := hH φ hφ h_eq_hyp_890; rwa [matrix_linear_mem_lem_770 B convex_measure_eq_lem_5646] at this)
    (fun d hd => by have := hF d hd; rwa [matrix_linear_eq_lem_11778 B convex_measure_eq_lem_5646] at this) hγ.convexMeasureDef_166
  exact ⟨fun d hd => matrix_linear_eq_lem_11778 B hγ d ▸ key.1 d hd, fun φ hφ h_eq_hyp_890 => matrix_linear_mem_lem_770 B hγ φ ▸ key.2 φ hφ h_eq_hyp_890⟩

theorem convex_measure_mem_of_supp_zmod_lem {𝒦 : Set M.F} (h_step_hyp_13302 : ConvexMeasureNs426 𝒦) (i : ℕ) (d₀ : ArtinGaloisStruct14 p) (h₀ : d₀ ≠ 0)
    (hi : IsSuppSubsetPred2 p i d₀)
    (hF : ∀ (c : ZMod p) (d : ArtinGaloisStruct14 p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → B.F 1 (c • d₀ + d) ∈ 𝒦)
    (hH : ∀ φ, MatrixLinearNs2146 p φ → IsAbsZmodEqZeroPred p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : ConvexMeasureNs1140 p γ) : B.F γ d₀ ∈ 𝒦 := by
  have hS := MatrixLinearNs2878.tensorLiouvilleDef_10 (abs_mem_lem_144 h_step_hyp_13302) B.φ (B.matrixLinearDef_900 Unit) B.φ
    (B.matrixLinearDef_900 Unit)
  rw [matrix_linear_eq_lem_11778 B hγ]
  exact MatrixLinearNs2878.poly_eq_lem_2 hS B.mass B.mass (matrixLinearDef_934 B.B) (matrixLinearDef_934 B.B) (i := i)
    (fun φ hφ h_eq_hyp_890 => by have := hH φ hφ h_eq_hyp_890; rwa [matrix_linear_mem_lem_770 B convex_measure_eq_lem_5646] at this) h₀ hi
    (fun c d hd hdi => by have := hF c d hd hdi; rwa [matrix_linear_eq_lem_11778 B convex_measure_eq_lem_5646] at this) hγ.convexMeasureDef_166

theorem convex_measure_ne_zero_lem_28 (B' : ConvexMeasureNs198 p M') {𝒦 : Set (M.F × M'.F)} (h_step_hyp_13302 : ConvexMeasureNs372 𝒦) (g : MatrixLinearNs2728 p) (i : ℕ)
    (hF : ∀ d, ¬ IsSuppSubsetPred2 p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, MatrixLinearNs2146 p φ → IsAbsZmodEqZeroPred p i φ → (B.H 1 φ, B'.H 1 (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦) {γ}
        (hγ : ConvexMeasureNs1140 p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, MatrixLinearNs2146 p φ → IsAbsZmodEqZeroPred p i φ → (B.H γ φ, B'.H γ (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦 := by
  have hS := MatrixLinearNs2878.arithmeticAction (a := B.a) (b := B'.a)
    (MatrixLinearNs2878.tensorLiouvilleDef_10 (matrix_linear_prop_lem_1114 h_step_hyp_13302) B.φ (B.matrixLinearDef_900 Unit) B'.φ
      (B'.matrixLinearDef_900 Unit)) 1 g
  have key := MatrixLinearNs2878.all hS B.mass B'.mass (matrixLinearDef_934 B.B) (matrixLinearDef_934 B'.B)
    (i := i) (fun φ hφ h_eq_hyp_890 => by
      have := hH φ hφ h_eq_hyp_890
      rw [matrix_linear_mem_lem_770 B convex_measure_eq_lem_5646, matrix_linear_mem_lem_770 B' convex_measure_eq_lem_5646] at this
      show (_, _) ∈ 𝒦
      rwa [ConvexMeasureNs1594.convex_measure_eq_lem_2502, ConvexMeasureNs34.prop_fld_2368 _ g φ hφ])
    (fun d hd => by
      have core_arithmetic_exists_lem_828 : d ≠ 0 := by rintro rfl; exact hd (by simp)
      have := hF d hd
      rw [matrix_linear_eq_lem_11778 B convex_measure_eq_lem_5646, matrix_linear_eq_lem_11778 B' convex_measure_eq_lem_5646] at this
      show (_, _) ∈ 𝒦
      rwa [ConvexMeasureNs1594.convex_measure_eq_lem_2502, ConvexMeasureNs34.prop_fld_178 _ g d core_arithmetic_exists_lem_828]) hγ.convexMeasureDef_166
  exact ⟨fun d hd => by
      rw [matrix_linear_eq_lem_11778 B hγ, matrix_linear_eq_lem_11778 B' hγ]; simpa only [Set.mem_setOf_eq, ConvexMeasureNs1594.convex_measure_eq_lem_2502, ConvexMeasureNs34.prop_fld_178 _ g d hd] using key.1 d hd,
    fun φ hφ h_eq_hyp_890 => by
      rw [matrix_linear_mem_lem_770 B hγ, matrix_linear_mem_lem_770 B' hγ]; simpa only [Set.mem_setOf_eq, ConvexMeasureNs1594.convex_measure_eq_lem_2502, ConvexMeasureNs34.prop_fld_2368 _ g φ hφ] using key.2 φ hφ h_eq_hyp_890⟩

def ConvexMeasureNs1268 (y : M.F) : Prop := ∀ d φ, MatrixLinearNs2146 p φ → φ d ≠ 0 → FilteredRingGrading.WittSubspacePointsNs4 (B.F 1 d) (B.H 1 φ) y

private theorem matrix_linear_eq_lem_12410 {n : ℕ} (hn : n ≠ 0) : MatrixLinearNs2146 p (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p n) := by
  refine ⟨fun h => ?_, Filter.eventually_atTop.2 ⟨n + 1, fun m hm => ?_⟩⟩
  · have := LinearMap.congr_fun h (e p 0)
    simp [matrix_linear_eq_lem_896, hn] at this
  · simp [matrix_linear_eq_lem_896, show (0 : ℕ) ≠ m by omega, show n ≠ m by omega]

private theorem matrix_linear_le_lem_158 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {x z : ℕ → X}
    {y : X} {t c : ℝ} (ht : ∀ i, tensorLiouvilleDef_126 y (x i) = t) (hc : ∀ k, norm_integral_eq_of_measurable_lem (x k) ^ 2 ≤ c)
    (complex_analytic_eq_lem_858 : ∀ k w, tensorLiouvilleDef_126 w (x k) + tensorLiouvilleDef_126 w (z k) ≤ 0) (ho : ∀ i k, i < k → tensorLiouvilleDef_126 (x i) (z k) = 0) :
    t ≤ 0 := by
  have hx : ∀ k, tensorLiouvilleDef_126 (CoreArithmeticNs3666.abs_eq_zero_lem_246 x k) (x k) ≤ 0 := fun k => by
    have := CoreArithmeticNs3666.sum_le_lem_286 (z k) x k
    rw [Finset.sum_eq_zero fun i hi => by rw [convex_measure_eq_lem_500, ho i k (Finset.mem_range.1 hi)], convex_measure_eq_lem_500] at this
    linarith [complex_analytic_eq_lem_858 k (CoreArithmeticNs3666.abs_eq_zero_lem_246 x k)]
  replace hc : ∀ n : ℕ, norm_integral_eq_of_measurable_lem (CoreArithmeticNs3666.abs_eq_zero_lem_246 x n) ^ 2 ≤ n * c := fun n => by
    induction n with
    | zero => simp [CoreArithmeticNs3666.abs_eq_zero_lem_246]
    | succ n ih => rw [CoreArithmeticNs3666.abs_eq_zero_lem_246, convex_measure_le_lem_3988]; push_cast; linarith [hc n, hx n]
  exact convex_measure_le_lem_2738 (C := c) (ξ := y) (fun n => by rw [abs_eq_lem_1392, mul_comm]; exact hc n)
    fun i => (ht i).ge.trans_eq (convex_measure_eq_lem_500 _ _)

private theorem matrix_linear_ne_zero_lem_570 (B : ConvexMeasureNs198 p M) {y : M.F} (hy : B.ConvexMeasureNs1268 y) :
    (∀ d : ArtinGaloisStruct14 p, d ≠ 0 → tensorLiouvilleDef_126 y (B.F 1 d) = 0) ∧
      (∀ φ : PolynomialRingsNs232 p, MatrixLinearNs2146 p φ → tensorLiouvilleDef_126 y (B.H 1 φ) = 0) := by
  have hsum : ∀ (d : ArtinGaloisStruct14 p) (φ : PolynomialRingsNs232 p), MatrixLinearNs2146 p φ → φ d ≠ 0 →
      tensorLiouvilleDef_126 y (B.F 1 d) + tensorLiouvilleDef_126 y (B.H 1 φ) = 0 := fun d φ hφ hd =>
    ((ConvexMeasureNs198.matrix_linear_eq_lem_3368 B convex_measure_eq_lem_5646 hφ hd).polynomial_rings_iff_lem_330 y).1 (hy d φ hφ hd)
  set t := tensorLiouvilleDef_126 y (B.F 1 (e p 0))
  have hF : ∀ n, tensorLiouvilleDef_126 y (B.F 1 (e p n)) = t := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    linarith [hsum (e p 0) _ (matrix_linear_eq_lem_12410 hn.ne') (by simp [matrix_linear_eq_lem_896, hn.ne']),
      hsum (e p n) _ (matrix_linear_eq_lem_12410 hn.ne') (by simp [matrix_linear_eq_lem_896, hn.ne])]
  have hH : ∀ n, tensorLiouvilleDef_126 y (B.H 1 (IsZmodEventuallyPred p n)) = -t := fun n => by
    linarith [hsum (e p n) _ (convex_measure_eq_lem_5268 n) (by simp [matrix_linear_eq_lem_896]), hF n]
  have hFH : ∀ i k, i ≠ k → tensorLiouvilleDef_126 (B.F 1 (e p i)) (B.H 1 (IsZmodEventuallyPred p k)) = 0 := fun i k hik =>
    ConvexMeasureNs198.integral_eq_zero_lem_22 B convex_measure_eq_lem_5646 convex_measure_eq_lem_5646 (convex_measure_eq_lem_5268 k) (matrix_linear_ne_zero_lem i)
      (by simp [matrix_linear_eq_lem_896, hik.symm])
  have h_ne_zero_hyp_980 : ∀ k, norm_integral_eq_of_measurable_lem (B.F 1 (e p k)) ^ 2 = norm_integral_eq_of_measurable_lem (B.F 1 (e p 0)) ^ 2 := fun k => by
    simp only [← convex_measure_eq_zero_lem_266, B.lin_indep_integral_zmod_eq_zero_lem_2 convex_measure_eq_lem_5646 convex_measure_eq_lem_5646 (matrix_linear_ne_zero_lem _)]
  have h_abs_le_hyp_90 : ∀ k, norm_integral_eq_of_measurable_lem (B.H 1 (IsZmodEventuallyPred p k)) ^ 2 = norm_integral_eq_of_measurable_lem (B.H 1 (IsZmodEventuallyPred p 0)) ^ 2 := fun k => by
    simp only [← convex_measure_eq_zero_lem_266, B.lin_indep_integral_zmod_eq_zero_lem convex_measure_eq_lem_5646 convex_measure_eq_lem_5646 (convex_measure_eq_lem_5268 _)]
  have h_eq_hyp_3362 : ∀ k, FilteredRingGrading.ConvexMeasureShiftNs (B.F 1 (e p k)) (B.H 1 (IsZmodEventuallyPred p k)) := fun k =>
    ConvexMeasureNs198.matrix_linear_eq_lem_3368 B convex_measure_eq_lem_5646 (convex_measure_eq_lem_5268 k) (by simp [matrix_linear_eq_lem_896])
  have htF := matrix_linear_le_lem_158 hF (fun k => (h_ne_zero_hyp_980 k).le) (fun k => (h_eq_hyp_3362 k).convex_measure_iff_lem_230)
    fun i k h => hFH i k h.ne
  have h_step_hyp_11214 := matrix_linear_le_lem_158 (z := fun k => B.F 1 (e p k)) hH (fun k => (h_abs_le_hyp_90 k).le)
    (fun k w => by linarith [(h_eq_hyp_3362 k).convex_measure_iff_lem_230 w])
    fun i k h => by rw [convex_measure_eq_lem_500]; exact hFH k i h.ne'
  have ht : t = 0 := le_antisymm htF (by linarith)
  refine ⟨fun d hd => ?_, fun φ hφ => ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
    have := hsum d _ (convex_measure_eq_lem_5268 l) (by simpa [IsZmodEventuallyPred] using hl)
    linarith [hH l]
  · obtain ⟨l, hl⟩ := MatrixLinearNs2146.convex_measure_eq_lem_4896 hφ
    linarith [hsum (e p l) φ hφ hl, hF l]

private theorem matrix_linear_eq_zero_lem_1448 {n n' y : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hn : 0 ≤ tensorLiouvilleDef_126 y n)
    (hn' : 0 ≤ tensorLiouvilleDef_126 y n') : tensorLiouvilleDef_126 y n = 0 ∧ tensorLiouvilleDef_126 y n' = 0 ∧ FilteredRingGrading.WittSubspacePointsNs4 n n' y := by
  have := h.convex_measure_iff_lem_230 y
  exact ⟨by linarith, by linarith, (h.polynomial_rings_iff_lem_330 y).2 (by linarith)⟩

theorem ConvexMeasureNs1268.convex_measure_ne_zero_lem_166 {B : ConvexMeasureNs198 p M} {y : M.F} (h : B.ConvexMeasureNs1268 y) {γ} (hγ : ConvexMeasureNs1140 p γ) :
    (∀ d, d ≠ 0 → tensorLiouvilleDef_126 y (B.F γ d) = 0) ∧ (∀ φ, MatrixLinearNs2146 p φ → tensorLiouvilleDef_126 y (B.H γ φ) = 0) ∧
      ∀ d φ, MatrixLinearNs2146 p φ → φ d ≠ 0 → FilteredRingGrading.WittSubspacePointsNs4 (B.F γ d) (B.H γ φ) y := by
  obtain ⟨h_mem_hyp_3122, h_mem_hyp_1742⟩ := matrix_linear_ne_zero_lem_570 B h
  obtain ⟨hF, hH⟩ := ConvexMeasureNs198.cone_2 B (abs_le_lem_2308 (ConvexMeasureNs198.sum_mem_lem_2074 B) y) 0
    (fun d hd => (h_mem_hyp_3122 d fun h0 => hd (by simp [h0, IsSuppSubsetPred2])).ge) (fun φ hφ _ => (h_mem_hyp_1742 φ hφ).ge) hγ
  have h_step_hyp_18170 : ∀ (d : ArtinGaloisStruct14 p) (φ : PolynomialRingsNs232 p), MatrixLinearNs2146 p φ → φ d ≠ 0 →
      tensorLiouvilleDef_126 y (B.F γ d) = 0 ∧ tensorLiouvilleDef_126 y (B.H γ φ) = 0 ∧ FilteredRingGrading.WittSubspacePointsNs4 (B.F γ d) (B.H γ φ) y :=
    fun d φ hφ hd => matrix_linear_eq_zero_lem_1448 (ConvexMeasureNs198.matrix_linear_eq_lem_3368 B hγ hφ hd)
      (hF d fun h0 => hd (by simp [h0])) (hH φ hφ fun l hl => absurd hl (Nat.not_lt_zero l))
  refine ⟨fun d hd => ?_, fun φ hφ => ?_, fun d φ hφ hd => (h_step_hyp_18170 d φ hφ hd).2.2⟩
  · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
    exact (h_step_hyp_18170 d _ (convex_measure_eq_lem_5268 l) (by simpa [IsZmodEventuallyPred] using hl)).1
  · obtain ⟨l, hl⟩ := MatrixLinearNs2146.convex_measure_eq_lem_4896 hφ
    exact (h_step_hyp_18170 _ φ hφ hl).2.1

theorem convex_measure_prop_lem_204 {y : M.F} (hF : ∀ d, d ≠ 0 → 0 ≤ tensorLiouvilleDef_126 y (B.F 1 d))
    (hH : ∀ φ, MatrixLinearNs2146 p φ → 0 ≤ tensorLiouvilleDef_126 y (B.H 1 φ)) :
    B.ConvexMeasureNs1268 y :=
  fun d φ hφ hd => (matrix_linear_eq_zero_lem_1448 (ConvexMeasureNs198.matrix_linear_eq_lem_3368 B convex_measure_eq_lem_5646 hφ hd)
    (hF d fun h => hd (by simp [h])) (hH φ hφ)).2.2

theorem abs_ne_zero_lem_122 : ConvexMeasureNs426 {y | B.ConvexMeasureNs1268 y} := by
  have hK : ∀ (d : ArtinGaloisStruct14 p) (φ : PolynomialRingsNs232 p) (hφ : MatrixLinearNs2146 p φ) (hd : φ d ≠ 0),
      ConvexMeasureNs426 {x | FilteredRingGrading.WittSubspacePointsNs4 (B.F 1 d) (B.H 1 φ) x} := fun d φ hφ hd =>
    abs_prop_lem (ConvexMeasureNs198.sum_mem_lem_2074 B) (ConvexMeasureNs198.matrix_linear_eq_lem_3368 B convex_measure_eq_lem_5646 hφ hd)
  refine ⟨⟨fun d φ hφ hd => (hK d φ hφ hd).cone.zero,
    fun c x hx d φ hφ hd => (hK d φ hφ hd).cone.smul c x (hx d φ hφ hd),
    fun x hx x' hx' d φ hφ hd => (hK d φ hφ hd).cone.box x (hx d φ hφ hd) x' (hx' d φ hφ hd)⟩,
    ?_, fun N z s hz d φ hφ hd => (hK d φ hφ hd).fib N z s fun v core_arithmetic_eq_lem_15176 => hz v core_arithmetic_eq_lem_15176 d φ hφ hd⟩
  simp only [ConvexMeasureNs198.ConvexMeasureNs1268, Set.ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun φ => isClosed_iInter fun hφ =>
    isClosed_iInter fun hd => (hK d φ hφ hd).closed

def convexMeasureDef_736 (l : ℝ≥0) : ℝ :=
  norm_integral_eq_of_measurable_lem (zmodDef_6 p Finset.univ (fun v => l • B.F 1 (absZmodDef_44 p (Finsupp.single 0 1) (Finsupp.single 1 1) v))
          OnePoint.infty) ^ 2

private theorem matrix_linear_eq_of_zmod_lem_198 (v : OnePoint (ZMod p)) :
    absZmodDef_44 p (Finsupp.single 0 1) (Finsupp.single 1 1) v = absZmodDef_34 v := by
  cases v <;> rfl

private theorem convex_measure_eq_lem_5598 (B : ConvexMeasureNs198 p M) (l : ℝ≥0) : B.convexMeasureDef_736 l = (l • B.X).matrixLinearDef_20 := by
  have h1 : ∀ v, l • B.F 1 (absZmodDef_44 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) =
      ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ (B.matrixLinearDef_900 Unit) ((l • B.X).F (absZmodDef_34 v)) := by
    intro v
    rw [matrix_linear_eq_of_zmod_lem_198, B.convex_measure_eq_lem_380 (matrix_linear_ne_zero_of_zmod_lem_20 v)]
    exact (FilteredRingGrading.convex_measure_eq_lem_1634 _ _ _ l _).symm
  rw [ConvexMeasureNs198.convexMeasureDef_736, funext h1, ConvexMeasureNs34.matrixLinearDef_20, ConvexMeasureNs34.convexMeasureDef_654, zmodZmodDef_176, zmodDef_6, convex_measure_prop_lem_1358, ConvexMeasureNs826.matrix_linear_prop_lem_2170,
    (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ _ 0).2]
  rfl

private theorem matrix_linear_eq_lem_3918 (B : ConvexMeasureNs198 p M) : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (B.X.f 0) ^ 2 = B.m.real Set.univ := by
  have h := B.B.integral_eq_lem_164 (ConvexMeasureNs884.const 1) (ConvexMeasureNs884.const 1)
  rw [ConvexMeasureNs34.convex_measure_eq_lem_828, B.B.one.1, CoreArithmeticNs3666.convex_measure_eq_zero_lem_266] at h
  rw [h]
  simp [ConvexMeasureNs884.const, ConvexMeasureNs198.m]

theorem log_integral_eq_lem_24 {l : ℝ≥0} (hl : 0 < l) : B.convexMeasureDef_736 l =
    (p + 1) ^ 2 * l ^ 2 / 2 * B.m.real Set.univ +
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [convex_measure_eq_lem_5598, ConvexMeasureNs34.convex_measure_eq_lem_6568 B.mass, ← ConvexMeasureNs34.convex_measure_eq_lem_1792 B.mass B.X l OnePoint.infty,
    B.B.log_integral_eq_lem_20 B.mass l hl]
  have hf : (l • B.X).f 0 = l • B.X.f 0 := rfl
  rw [hf, CoreArithmeticNs3666.convex_measure_eq_lem_6884, mul_pow, matrix_linear_eq_lem_3918]
  simp only [ConvexMeasureNs198.m]; ring

theorem convex_measure_eq_lem_5012 (B' : ConvexMeasureNs198 p M') (hm : B.m Set.univ = B'.m Set.univ)
    (h : ∀ l, B.convexMeasureDef_736 l ≤ B'.convexMeasureDef_736 l) :
    B.m = B'.m := by
  refine convex_measure_eq_of_log_integral_lem B.B.supp B'.B.supp hm fun l hl => ?_
  have h_eq_hyp_6764 : B.m.real Set.univ = B'.m.real Set.univ := by
    simp only [measureReal_def, hm]
  have := h l
  rw [log_integral_eq_lem_24 B hl, log_integral_eq_lem_24 B' hl, h_eq_hyp_6764] at this
  exact (add_le_add_iff_left _).1 this

end ConvexMeasureNs198

end PlacedTensorLiouville.MatrixLinearNs370

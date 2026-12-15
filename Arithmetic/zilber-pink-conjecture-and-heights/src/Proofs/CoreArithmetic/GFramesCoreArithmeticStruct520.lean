import Proofs.CoreArithmetic.GPrimeStruct62
import Proofs.CoreArithmetic.GAbs300
import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasure238Part2

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.G
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs WittSubspaceNs304 CoreArithmeticNs3364 CombinatoricsGraphNs34 convexMeasureDef_238)

namespace CoreArithmeticFramesNs
open PlacedTensorLiouville.MatrixLinearNs1650 hiding ConvexMeasureNs1540 CoreArithmeticModNs WittSubspaceNs122 MatrixLinearNs1586 matrix_linear_exists_lem wt tensor_liouville_le_lem_2 CoreArithmeticNs1734 Data2 convexMeasureDef_606 IsConvexMeasureLtPred card_prod_le_lem_38 primeZmodDef_38 absDef ConvexMeasureNs1494 ArtinGaloisNs1088 IsCoreArithmeticExistsPred170 IsPrimeZmodExistsPred18
open Heights.ConvexMeasureNs30 ConvexMeasureNs2062

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

variable {R : ConvexMeasureNs2052} {a b c : ℕ → ℕ}

structure CoreArithmeticStruct520 (R : ConvexMeasureNs2052) (τ : ι → ℝ≥0) (W : ConvexMeasureNs908 R a b c) (Z : MatrixLinearNs1586 dep → convexMeasureDef_416) : Prop where
  val_fld_160 : R.ConvexMeasureNs52 Z (absDef_300 dep R τ)
  convex_measure_eq_lem_1368 : ∀ y, MatrixLinearNs106 R τ y → R.ConvexMeasureNs52 (matrix_linear_exists_lem dep y Z) (absDef_300 dep R τ)
  convex_measure_eq_lem_3522 : ∀ y E, R.ConvexMeasureNs1482 Z E → R.ConvexMeasureNs1482 (matrix_linear_exists_lem dep y Z) fun p => matrix_linear_exists_lem dep (IsMvpolyPolyValLePred2 p.1 ((p.2 : ℕ) ^ R.n) y) (E p)
  convex_measure_eq_lem_5718 : ∀ y, MatrixLinearNs106 R τ y → ∀ s s' t t',
    coreArithmeticDef_2142 dep W Z y (s + s') (t + t') = coreArithmeticDef_2142 dep W Z y s t ⊞ coreArithmeticDef_2142 dep W Z y s' t'
  convex_measure_iff_lem_204 : ∀ y, MatrixLinearNs106 R τ y → ∀ (ξ : ℝ≥0) s t, coreArithmeticDef_2142 dep W Z y (ξ • s) (ξ • t) = ξ • coreArithmeticDef_2142 dep W Z y s t
  convex_measure_iff_lem_350 : ∀ y, MatrixLinearNs106 R τ y → ∀ s t, coreArithmeticDef_2142 dep W Z y s t = 0 ↔ s = 0 ∧ t = 0
  convex_measure_eq_lem_176 : ∀ y, MatrixLinearNs106 R τ y → ∀ s t, (∀ β, s β ≤ t β ∨ y (WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = 0) → coreArithmeticDef_2142 dep W Z y s t = coreArithmeticDef_2142 dep W Z 0 s t
  convex_measure_eq_zero_lem_448 : ∀ y, MatrixLinearNs106 R τ y → ∀ s t, W.D (coreArithmeticDef_2142 dep W Z y s t) = tensorLiouvilleDef_126 (coreArithmeticDef_2142 dep W Z y s t) (IsCoreArithmeticLePred286 dep W τ Z y)
  convex_measure_eq_zero_lem_662 : ∀ y, MatrixLinearNs106 R τ y → ∀ s t, tensorLiouvilleDef_126 (coreArithmeticDef_2142 dep W Z y s 0) (coreArithmeticDef_2142 dep W Z y 0 t) = 0
  convex_measure_eq_lem_1272 : ∀ y, MatrixLinearNs106 R τ y → ∀ 𝔭 : CoreArithmeticNs226, 𝔭.ConvexMeasureSitesNs2 R → 𝔭.depth R = 1 → W.toConvexMeasureNs1562.Top 𝔭 (IsCoreArithmeticLePred286 dep W τ Z y)
  convex_measure_prop_lem_1290 : ∀ y, MatrixLinearNs106 R τ y → ∀ 𝔭 : CoreArithmeticNs226, 𝔭.ConvexMeasureSitesNs2 R → 0 < 𝔭.depth R → ∀ s s' t t',
    W.toConvexMeasureNs1562.ConvexMeasureNs108 𝔭 (coreArithmeticDef_2142 dep W Z y s t) (coreArithmeticDef_2142 dep W Z y s' t')
  convex_measure_eq_lem_4772 : ∀ y, MatrixLinearNs106 R τ y → ∀ (u : ℕ → ℕ) (l : ι), dep l = 1 → (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R → 0 < (CoreArithmeticNs226.fin u).depth R →
    2 * (CoreArithmeticNs226.fin u).depth R < τ l → y l = IsAbelianHeightsLePred24 u → ∀ s : WittSubspaceNs122 dep → ℝ≥0, (∀ β, s β = if WittSubspaceNs122.core_arithmetic_mem_lem_6 β = l then 1 else 0) →
    W.ν (.fin u) (coreArithmeticDef_2142 dep W Z y s 0) = W.ν (.fin u) (coreArithmeticDef_2142 dep W Z 0 s 0)
  convex_measure_prop_lem_1784 : W.toConvexMeasureNs1562.CoreArithmeticNs3364 → ∀ u : ℕ → ℕ, (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R → (CoreArithmeticNs226.inf u).depth R = 1 → ∀ y, IsLogAbsZmodEqZeroPred R y →
    W.ν (.inf u) (IsCoreArithmeticLePred286 dep W τ Z y) = W.ν (.inf u) (IsCoreArithmeticLePred286 dep W τ Z 0)
end Frames

def WittSubspaceNs246 : Prop :=
  ∀ (R : ConvexMeasureNs2052) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0), 0 < R.n →
    (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) →
    ∃ Z : MatrixLinearNs1586 dep → convexMeasureDef_416, ∀ {a b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a b c), CoreArithmeticStruct520 dep R τ W Z

section CombinatoricsGraphNs232
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) {R : ConvexMeasureNs2052}

structure Data2 (X : WittSubspaceNs304) (R : ConvexMeasureNs2052) (τ : ι → ℝ≥0) where
  S : CombinatoricsGraphNs34 X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : MatrixLinearNs1586 dep → convexMeasureDef_416
  matrixLinearDef_1116 : CoreArithmeticStruct520 dep R τ (convexMeasureDef_238 S.toConvexMeasureNs30 hn) Z
  E : ∀ p : ℕ × Nat.Primes, MatrixLinearNs1586 dep → MatrixLinearNs370.towerBound → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.ConvexMeasureNs1482 Z E

namespace Data2
variable {dep} {X : WittSubspaceNs304} {τ : ι → ℝ≥0} (d : Data2 dep X R τ)

abbrev T : ConvexMeasureNs30 R := d.S.toConvexMeasureNs30
def s : ℝ := √d.T.κ
def IsConvexMeasureExistsPred2 (y : ι → convexMeasureDef_58) (s t : WittSubspaceNs122 dep → ℝ≥0) : d.T.X := coreArithmeticDef_2142 dep (convexMeasureDef_238 d.T d.hn) d.Z y s t
def convexMeasureDef_8 (y : ι → convexMeasureDef_58) : d.T.X := d.IsConvexMeasureExistsPred2 y (fun β => τ (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) 0
def val (x : CoreArithmeticModNs dep (ι → convexMeasureDef_58)) : d.T.ConvexMeasureStruct42 := (d.T.IsCoreArithmeticEqPred10 (d.IsConvexMeasureExistsPred2 x.y x.s x.t)).step (x.β * d.s)
def CoreArithmeticNs236 (z : ι → convexMeasureDef_58) : Set d.T.ConvexMeasureStruct42 := {U | ∃ V, d.T.IsSubmoduleIffPred V = U ∧ d.T.CoreArithmeticNs236 (d.convexMeasureDef_8 z) V}
def primeDef_258 (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.ConvexMeasureStruct42) : ℝ := d.T.mvpolyPolySuppDef u (g * d.s) (d.T.core_arithmetic_eq_zero_lem_8 U) (d.T.core_arithmetic_eq_zero_lem_8 U') / d.s
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.abs_ne_zero_lem_140 p.1)

theorem sqrt_lt_lem_12 : 0 < d.s := Real.sqrt_pos.2 d.T.val_fld_4552

include d in
theorem core_arithmetic_eq_lem_396 {y : ι → convexMeasureDef_58} (hy : IsLogAbsZmodEqZeroPred R y) : MatrixLinearNs106 R τ y :=
  fun l => ⟨(hy l).1, (hy l).2.trans_lt (by exact_mod_cast (d.hτ l).1)⟩

include d in
theorem convex_measure_eq_lem_5952 : MatrixLinearNs106 R τ 0 := by
  refine fun l => ⟨ConvexMeasureNs2052.abs_eq_lem_138 _, ?_⟩
  have := (ConvexMeasureNs2052.artin_galois_eventually_lem_6 (R := R) (PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureFramesNs.tendsto_log_abs_eq_lem_6 (R := R) (0 : ℤ))).trans_lt (d.hτ l).1
  exact this

variable {y z : ι → convexMeasureDef_58} {u : ℕ → ℕ} {g : ℝ}

theorem top (hy : MatrixLinearNs106 R τ y) : d.T.matrixLinearDef_14.Top (P₀ R) (d.convexMeasureDef_8 y) :=
  d.matrixLinearDef_1116.convex_measure_eq_lem_1272 y hy _ witt_subspace_eq_lem_2346.1 witt_subspace_eq_lem_2346.2

theorem convex_measure_eq_lem_1436 (hy : MatrixLinearNs106 R τ y) {s t : WittSubspaceNs122 dep → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y (WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = 0) :
    d.IsConvexMeasureExistsPred2 y s t = d.IsConvexMeasureExistsPred2 0 s t :=
  d.matrixLinearDef_1116.convex_measure_eq_lem_176 y hy s t h

theorem convex_measure_eq_lem_7214 (hy : MatrixLinearNs106 R τ y) (s s' t t' : WittSubspaceNs122 dep → ℝ≥0) :
    d.IsConvexMeasureExistsPred2 y (s + s') (t + t') = d.IsConvexMeasureExistsPred2 y s t ⊞ d.IsConvexMeasureExistsPred2 y s' t' :=
  d.matrixLinearDef_1116.convex_measure_eq_lem_5718 y hy s s' t t'

theorem convex_measure_eq_lem_1706 (hy : MatrixLinearNs106 R τ y) (ξ : ℝ≥0) (s t : WittSubspaceNs122 dep → ℝ≥0) : d.IsConvexMeasureExistsPred2 y (ξ • s) (ξ • t) = ξ • d.IsConvexMeasureExistsPred2 y s t :=
  d.matrixLinearDef_1116.convex_measure_iff_lem_204 y hy ξ s t

theorem convex_measure_eq_lem_2358 (hy : MatrixLinearNs106 R τ y) (s t : WittSubspaceNs122 dep → ℝ≥0) : d.T.D (d.IsConvexMeasureExistsPred2 y s t) = tensorLiouvilleDef_126 (d.IsConvexMeasureExistsPred2 y s t) (d.convexMeasureDef_8 y) :=
  d.matrixLinearDef_1116.convex_measure_eq_zero_lem_448 y hy s t

theorem convex_measure_eq_zero_lem_606 (hy : MatrixLinearNs106 R τ y) (s t : WittSubspaceNs122 dep → ℝ≥0) : tensorLiouvilleDef_126 (d.IsConvexMeasureExistsPred2 y s 0) (d.IsConvexMeasureExistsPred2 y 0 t) = 0 :=
  d.matrixLinearDef_1116.convex_measure_eq_zero_lem_662 y hy s t

theorem convex_measure_eq_lem_4730 (hy : MatrixLinearNs106 R τ y) (t : WittSubspaceNs122 dep → ℝ≥0) : d.T.matrixLinearDef_14.ConvexMeasureNs108 (P₀ R) (d.convexMeasureDef_8 y) (d.IsConvexMeasureExistsPred2 y 0 t) :=
  d.matrixLinearDef_1116.convex_measure_prop_lem_1290 y hy _ witt_subspace_eq_lem_2346.1 (witt_subspace_eq_lem_2346.2.symm ▸ one_pos) _ _ _ _

theorem convex_measure_eq_lem_6546 (hy : MatrixLinearNs106 R τ y) (s t : WittSubspaceNs122 dep → ℝ≥0) :
    d.T.PolynomialRingsNs6 (d.IsConvexMeasureExistsPred2 y s t) fun p => d.T.ζ p (matrix_linear_exists_lem dep (IsMvpolyPolyValLePred2 p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt dep s t) :=
  d.T.convex_measure_eq_lem_6842 (fun α => ⟨_, (d.matrixLinearDef_1116.convex_measure_eq_lem_1368 y hy).core_arithmetic_prop_lem_3572 α⟩) (d.matrixLinearDef_1116.convex_measure_eq_lem_3522 y _ d.hat) _

theorem cont_eq_lem {x : CoreArithmeticModNs dep (ι → convexMeasureDef_58)} (hy : MatrixLinearNs106 R τ x.y) (hx : x.MatrixLinearProductsNs) :
    Continuous fun c => PlacedTensorLiouville.val ((d.T.IsCoreArithmeticEqPred10 (d.IsConvexMeasureExistsPred2 x.y x.s x.t)).step c) := by
  refine (d.convex_measure_eq_lem_6546 hy _ _).cont_eq_lem_388 (fun e => ?_) ?_
  · have := (d.matrixLinearDef_1116.convex_measure_iff_lem_350 x.y hy x.s x.t).1 e
    exact hx.elim (· this.1) (· this.2)
  · filter_upwards [d.S.normal, (d.matrixLinearDef_1116.convex_measure_eq_lem_3522 x.y _ d.hat).1] with p hp hu using hp _ _ hu

theorem convex_measure_mem_lem_66 (x : CoreArithmeticModNs dep (ι → convexMeasureDef_58)) (hy : MatrixLinearNs106 R τ x.y) (hx : x.MatrixLinearProductsNs) : d.val x ∈ d.CoreArithmeticNs236 x.y := by
  have e : d.T.convexMeasureDef_440 (d.IsConvexMeasureExistsPred2 x.y x.s x.t) (d.convexMeasureDef_8 x.y) = d.T.D (d.IsConvexMeasureExistsPred2 x.y x.s x.t) :=
    le_antisymm (d.top hy _) ((d.convex_measure_eq_lem_2358 hy _ _).trans_le (d.T.matrixLinearDef_14.core_arithmetic_le_lem_6208 _ _ _ witt_subspace_eq_lem_2346.1))
  obtain ⟨V, hV, h⟩ := matrix_linear_exists_of_submodule_norm_lem _ (d.cont_eq_lem hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩

theorem core_arithmetic_mem_lem_1320 (x : CoreArithmeticModNs dep (ι → convexMeasureDef_58)) (hy : IsLogAbsZmodEqZeroPred R x.y) (hx : x.MatrixLinearProductsNs) : d.val x ∈ d.CoreArithmeticNs236 0 := by
  have e : d.T.matrixLinearDef_14.ν (P₀ R) (d.convexMeasureDef_8 x.y) = d.T.matrixLinearDef_14.ν (P₀ R) (d.convexMeasureDef_8 0) :=
    d.matrixLinearDef_1116.convex_measure_prop_lem_1784 d.T.tensorLiouvilleDef_6 _ witt_subspace_eq_lem_2346.1 witt_subspace_eq_lem_2346.2 x.y hy
  have h := d.convex_measure_mem_lem_66 x (d.core_arithmetic_eq_lem_396 hy) hx
  simpa only [CoreArithmeticNs236, convex_measure_iff_lem_238 e] using h

theorem IsMatrixCoeffMatrixEqZeroPred (t : WittSubspaceNs122 dep → ℝ≥0) (U : d.T.ConvexMeasureStruct42) (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  simp only [val, zero_mul] at h ⊢
  have zero : d.IsConvexMeasureExistsPred2 0 0 0 = 0 := (d.matrixLinearDef_1116.convex_measure_iff_lem_350 0 d.convex_measure_eq_lem_5952 0 0).2 ⟨rfl, rfl⟩
  induction t using Pi.single_induction with
  | zero => rw [zero, convex_measure_eq_lem_4810.mvpoly_poly_eq_lem_20, FilteredRingGrading.convex_measure_ne_zero_lem_168, ite_eq_left le_rfl]; exact le_top
  | add f g hf hg =>
    have := d.convex_measure_eq_lem_7214 d.convex_measure_eq_lem_5952 0 0 f g
    rw [add_zero] at this
    rw [this, convex_measure_eq_lem_4810.box]
    simpa using (le_inf hf hg).trans (FilteredRingGrading.convex_measure_le_lem_2156 _ _ 0 0)
  | single β ξ =>
    have := d.convex_measure_eq_lem_1706 d.convex_measure_eq_lem_5952 ξ 0 (Pi.single β 1)
    rw [smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
    rw [this, convex_measure_eq_lem_4810.smul]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [CoreArithmeticNs3666.zero_smul', FilteredRingGrading.convex_measure_ne_zero_lem_168, ite_eq_left le_rfl]
      exact le_top
    · rw [FilteredRingGrading.convex_measure_eq_lem_7182 hξ, zero_div]
      exact h β

theorem convex_measure_eq_lem_5740 (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hg : 0 ≤ g) (V V' : d.T.MatrixLinearNs1734) :
    d.primeDef_258 u g (d.T.IsSubmoduleIffPred V) (d.T.IsSubmoduleIffPred V') = d.T.mvpolyPolySuppDef u (g * d.s) V V' / d.s := by
  rw [primeDef_258, convex_measure_eq_lem_5342 hu (mul_nonneg hg d.sqrt_lt_lem_12.le) (d.T.convex_measure_eq_lem_5514 _) (d.T.convex_measure_eq_lem_5514 _)]

theorem convex_measure_le_lem_498 (U U' : d.T.ConvexMeasureStruct42) (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hg : 0 ≤ g) :
    d.primeDef_258 u g U U' ≤ (CoreArithmeticNs226.fin u).depth R * g * rel U U' := by
  have := witt_subspace_le_lem_564 hu (mul_nonneg hg d.sqrt_lt_lem_12.le) (d.T.core_arithmetic_eq_zero_lem_8 U) (d.T.core_arithmetic_eq_zero_lem_8 U')
  rw [convex_measure_eq_lem_5514, convex_measure_eq_lem_5514] at this
  rw [primeDef_258, div_le_iff₀ d.sqrt_lt_lem_12]
  linarith

theorem convex_measure_le_lem_3112 (U U' h_step_hyp_4496 : d.T.ConvexMeasureStruct42) (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hg : 0 ≤ g) :
    d.primeDef_258 u g U h_step_hyp_4496 ≤ d.primeDef_258 u g U U' + d.primeDef_258 u g U' h_step_hyp_4496 := by
  rw [primeDef_258, primeDef_258, primeDef_258, ← add_div]
  exact div_le_div_of_nonneg_right (convex_measure_le_lem_3394 hu (mul_nonneg hg d.sqrt_lt_lem_12.le) _ _ _) d.sqrt_lt_lem_12.le

theorem convex_measure_le_lem_1374 (U' : d.T.ConvexMeasureStruct42) (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hg : 0 ≤ g) (hz : MatrixLinearNs106 R τ z) :
    ∀ U₁ ∈ d.CoreArithmeticNs236 z, ∀ U₂ ∈ d.CoreArithmeticNs236 z, d.primeDef_258 u g (U₁ ⊔ U₂) U' ≤ d.primeDef_258 u g U₁ U' + d.primeDef_258 u g U₂ U' := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.IrredStruct2.surj U'
  have := h₁.1.convex_measure_le_lem_860 h₂.1 hu (mul_nonneg hg d.sqrt_lt_lem_12.le) V'
  rw [(h₁.convex_measure_eq_zero_lem_4 (d.top hz) h₂).2.2, add_zero] at this
  rw [← convex_measure_eq_lem_4752, d.convex_measure_eq_lem_5740 hu hg, d.convex_measure_eq_lem_5740 hu hg, d.convex_measure_eq_lem_5740 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.sqrt_lt_lem_12.le

theorem convex_measure_le_lem_662 (U' : d.T.ConvexMeasureStruct42) (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hg : 0 ≤ g) (hz : MatrixLinearNs106 R τ z) :
    ∀ U₁ ∈ d.CoreArithmeticNs236 z, ∀ U₂ ∈ d.CoreArithmeticNs236 z, d.primeDef_258 u g U' (U₁ ⊓ U₂) ≤ d.primeDef_258 u g U' U₁ + d.primeDef_258 u g U' U₂ := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.IrredStruct2.surj U'
  have := h₁.1.convex_measure_le_lem_2098 h₂.1 hu (mul_nonneg hg d.sqrt_lt_lem_12.le) V'
  rw [(h₁.convex_measure_eq_zero_lem_4 (d.top hz) h₂).2.2, add_zero] at this
  rw [← convex_measure_eq_lem_2728, d.convex_measure_eq_lem_5740 hu hg, d.convex_measure_eq_lem_5740 hu hg, d.convex_measure_eq_lem_5740 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.sqrt_lt_lem_12.le

theorem convex_measure_le_lem_46 (s : WittSubspaceNs122 dep → ℝ≥0) (β : ℝ) (l : ι) (hl : dep l = 1) (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R)
    (hd : 0 < (CoreArithmeticNs226.fin u).depth R) (h2 : 2 * (CoreArithmeticNs226.fin u).depth R < τ l) (hg : 0 ≤ g) (hz : MatrixLinearNs106 R τ z)
    (e : z l = IsAbelianHeightsLePred24 u) (hs : ∀ b, s b = if WittSubspaceNs122.core_arithmetic_mem_lem_6 b = l then 1 else 0) :
    d.primeDef_258 u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (convex_measure_le_lem_3198 (x := d.IsConvexMeasureExistsPred2 z s 0) (x' := d.IsConvexMeasureExistsPred2 0 s 0) (β := β * d.s) hu
    (mul_nonneg hg d.sqrt_lt_lem_12.le) (d.matrixLinearDef_1116.convex_measure_eq_lem_4772 z hz u l hl hu hd h2 e s hs)
    (d.T.convex_measure_eq_lem_5514 _).le ?_) d.sqrt_lt_lem_12.le
  rw [convex_measure_eq_lem_5514, ← sub_mul]
  rfl

theorem sum_le_lem_1176 {κ : Type} [Fintype κ] (u : κ → ℕ → ℕ) (g : κ → ℝ) (ω : ι → ℝ≥0) (γ : ℝ) (U K : d.T.ConvexMeasureStruct42)
    (hu : ∀ f, (CoreArithmeticNs226.fin (u f)).ConvexMeasureSitesNs2 R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (CoreArithmeticNs226.fin (u f)).ArtinGaloisNs2326 R (.fin (u f')))
    (hz : MatrixLinearNs106 R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (hU : U ∈ d.CoreArithmeticNs236 z) (hK : K ∈ d.CoreArithmeticNs236 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω (WittSubspaceNs122.core_arithmetic_mem_lem_6 β), 0⟩) (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω (WittSubspaceNs122.core_arithmetic_mem_lem_6 β), γ⟩ ≤ K) :
    (∑ f, (CoreArithmeticNs226.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.primeDef_258 (u f) (g f) U K := by
  obtain ⟨V, rfl, hV⟩ := hU
  obtain ⟨V', rfl, hV'⟩ := hK
  have inv : d.IsConvexMeasureExistsPred2 z 0 (fun β => ω (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) = d.IsConvexMeasureExistsPred2 0 0 fun β => ω (WittSubspaceNs122.core_arithmetic_mem_lem_6 β) := d.convex_measure_eq_lem_1436 hz fun _ => .inl zero_le
  have e : (d.convexMeasureDef_8 z ⊞ d.IsConvexMeasureExistsPred2 0 0 (fun β => ω (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) : d.T.X) = d.convexMeasureDef_8 0 ⊞ d.IsConvexMeasureExistsPred2 0 0 fun β => ω (WittSubspaceNs122.core_arithmetic_mem_lem_6 β) := by
    rw [convexMeasureDef_8, convexMeasureDef_8, ← d.convex_measure_eq_lem_7214 d.convex_measure_eq_lem_5952, ← inv, ← d.convex_measure_eq_lem_7214 hz]
    exact d.convex_measure_eq_lem_1436 hz fun β => (hω (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).imp (fun h => by simp [h]) And.right
  have hi₀ := d.convex_measure_eq_zero_lem_606 d.convex_measure_eq_lem_5952 (fun β => τ (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) fun β => ω (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)
  have h := ConvexMeasureNs30.sum_le_lem_1176 (d.top d.convex_measure_eq_lem_5952) ((d.convex_measure_eq_lem_2358 d.convex_measure_eq_lem_5952 _ _).trans ((ConvexMeasureNs1358.convex_measure_eq_lem_500 _ _).trans hi₀)) hi₀.ge
    (d.convex_measure_eq_lem_4730 d.convex_measure_eq_lem_5952 _) (inv ▸ d.convex_measure_eq_lem_4730 hz _) e hV hV' lo hi (u := u) (g := fun f => g f * d.s)
    (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 d.sqrt_lt_lem_12.le⟩) hd
  simp only [fun f => d.convex_measure_eq_lem_5740 (hu f).1 (hu f).2 V V']
  rw [← Finset.sum_div, le_div_iff₀ d.sqrt_lt_lem_12]
  simp only [← mul_assoc, ← Finset.sum_mul] at h
  linarith

theorem tendsto_sqrt_prime_exists_lem : Tendsto (fun p : ℕ × Nat.Primes => d.σ p / d.T.lam p.1) R.primeDef_32 (𝓝 d.s) := by
  refine (d.T.tendsto_eq_fld_2.sqrt.comp R.tendsto_eventually_lem_6).congr fun p => ?_
  simp [σ, Real.sqrt_div']

theorem convex_measure_exists_lem_330 {x : ArtinGaloisJoinNs (CoreArithmeticModNs dep (ι → convexMeasureDef_58))} (hx : x.CoreArithmeticNs186 fun a => MatrixLinearNs106 R τ a.y ∧ a.MatrixLinearProductsNs) :
    ∃ V, d.T.IsSubmoduleIffPred V = x.eval d.val ∧
      d.T.ConvexMeasureNs1036 V fun p => (x.map (CoreArithmeticModNs.map (IsMvpolyPolyValLePred2 p.1 _))).eval (primeZmodDef_38 (d.T.ζ p) (d.E p) (d.σ p)) := by
  induction x with
  | atom a =>
    obtain ⟨V, hV, h⟩ := d.convex_measure_mem_lem_66 a hx.1 hx.2
    refine ⟨V, hV, (d.convex_measure_eq_lem_6546 hx.1 a.s a.t).convex_measure_eq_of_cont_tendsto_lem_2 (d.cont_eq_lem hx.1 hx.2).continuousAt h.1 hV
      (b := fun p => a.β * d.σ p) ?_⟩
    simpa only [mul_div_assoc] using d.tendsto_sqrt_prime_exists_lem.const_mul a.β
  | sup x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊔ V', by rw [convex_measure_eq_lem_4752, hV, hV']; rfl, h.abs_eq_lem_14 h'⟩
  | inf x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊓ V', by rw [convex_measure_eq_lem_2728, hV, hV']; rfl, h.convex_measure_prop_lem_8 h'⟩

theorem tendsto_eventually_lem_16 : Tendsto (fun p : ℕ × Nat.Primes => (d.T.lam p.1 : ℝ)) R.primeDef_32 atTop :=
  d.T.tendsto_eventually_lem_16.comp R.tendsto_eventually_lem_6

theorem matrix_linear_mem_of_mvpoly_poly_lem_134 : Tendsto d.σ R.primeDef_32 atTop := by
  refine (d.tendsto_sqrt_prime_exists_lem.pos_mul_atTop d.sqrt_lt_lem_12 d.tendsto_eventually_lem_16).congr' ?_
  filter_upwards [d.tendsto_eventually_lem_16.eventually_gt_atTop 0] with p hp using div_mul_cancel₀ _ hp.ne'

theorem small (C : ℝ) : ∀ᶠ p in R.primeDef_32, (C * d.σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ) := by
  have coreArithmeticDef_804 : ∀ᶠ p in R.primeDef_32, (p.2 : ℕ) ∈ R.coreArithmeticDef_804 p.1 := R.prime_prop_lem_14.2 (R.prime_eventually_lem_12.mono fun _ h _ => h)
  filter_upwards [d.tendsto_sqrt_prime_exists_lem.eventually_le_const (lt_add_one _), coreArithmeticDef_804, d.tendsto_eventually_lem_16.eventually_ge_atTop 1,
    d.tendsto_eventually_lem_16.eventually_ge_atTop (|C| * (d.s + 1)), R.tendsto_eventually_lem_6.eventually d.T.convex_measure_eventually_lem_66,
    R.tendsto_eventually_lem_6.eventually (ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_ge_atTop 1)] with p h₁ h₂ h₃ h₄ h₅ h₆
  have h0 : 0 ≤ d.σ p := Real.sqrt_nonneg _
  rw [div_le_iff₀ (by linarith)] at h₁
  have h₇ : |C * d.σ p| ≤ R.J p.1 := by
    rw [abs_mul, abs_of_nonneg h0]
    calc |C| * d.σ p ≤ |C| * (d.s + 1) * d.T.lam p.1 := by rw [mul_assoc]; gcongr
      _ ≤ d.T.lam p.1 * d.T.lam p.1 := by gcongr
      _ ≤ R.J p.1 := by rw [← sq]; exact h₅.1.trans h₅.2
  calc (C * d.σ p) ^ 3 ≤ R.J p.1 ^ 3 := (pow_le_pow_left₀ (abs_nonneg _) h₇ 3).trans' (by
        rw [← abs_pow]; exact le_abs_self _)
    _ ≤ R.J p.1 ^ 10 := pow_le_pow_right₀ h₆ (by norm_num)
    _ ≤ _ := (R.matrix_linear_mem_lem_464 h₂ h₆).2.1

theorem ex : ∀ᶠ p in R.primeDef_32, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧
    MatrixLinearNs370.MatrixLinearNs1134 fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1, d.matrix_linear_mem_of_mvpoly_poly_lem_134.eventually_gt_atTop 0] with p h₁ h₂ h₃
  rw [σ, Real.sq_sqrt (Real.sqrt_pos.1 h₃).le]
  exact ⟨h₁, h₂⟩

def coreArithmeticDef_322 : CoreArithmeticModNs2 dep X R τ where
  𝔏 := d.T.ConvexMeasureStruct42
  val := d.val
  Tight := d.CoreArithmeticNs236
  primeDef_258 := d.primeDef_258
  val_inv _ _ _ _ hy h := by simp only [val, d.convex_measure_eq_lem_1436 hy fun β => .inl (h β)]
  corner := d.IsMatrixCoeffMatrixEqZeroPred
  convex_measure_mem_lem_66 := d.convex_measure_mem_lem_66
  core_arithmetic_mem_lem_1320 := d.core_arithmetic_mem_lem_1320
  prop_fld_1666 _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.convex_measure_eq_lem_4752 _ _, (h.convex_measure_eq_zero_lem_4 (d.top hz) h').1⟩
  prop_fld_892 _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.convex_measure_eq_lem_2728 _ _, (h.convex_measure_eq_zero_lem_4 (d.top hz) h').2.1⟩
  convex_measure_le_lem_498 _ _ := d.convex_measure_le_lem_498
  convex_measure_le_lem_3112 _ _ := d.convex_measure_le_lem_3112
  convex_measure_le_lem_1374 _ _ _ := d.convex_measure_le_lem_1374
  convex_measure_le_lem_662 _ _ _ := d.convex_measure_le_lem_662
  con _ _ _ s β l hl hu hd h2 hg hz e hs := d.convex_measure_le_lem_46 s β l hl hu hd h2 hg hz e hs
  sum_le_lem_1176 u g _ ω γ U K hu hd hz hω _ _ := d.sum_le_lem_1176 u g ω γ U K hu hd hz hω
  W := d.T.A.res
  ζ := d.T.ζ
  σ := d.σ
  E := d.E
  ex := d.ex
  matrix_linear_mem_of_mvpoly_poly_lem_134 := d.matrix_linear_mem_of_mvpoly_poly_lem_134
  small := d.small
  red _ _ hx hx' := by
    obtain ⟨V, hV, h⟩ := d.convex_measure_exists_lem_330 hx
    obtain ⟨V', hV', h'⟩ := d.convex_measure_exists_lem_330 hx'
    exact hV ▸ hV' ▸ h.tendsto_eq_lem_432 h'

end Data2
end CombinatoricsGraphNs232

theorem core_arithmetic_eq_lem_13382 (hF : WittSubspaceNs246) (X : WittSubspaceNs304) : IsCoreArithmeticLtPred18 X := by
  intro h R ι _ _ dep τ hι h_lin_indep_not_hyp hτ
  obtain ⟨l⟩ := hι
  have hn : 0 < R.n := (h_lin_indep_not_hyp l).1.trans_le (h_lin_indep_not_hyp l).2
  obtain ⟨S⟩ := h R hn
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := hF R dep τ hn h_lin_indep_not_hyp hτ
  have F := IsConvexMeasureExistsPred82 (convexMeasureDef_238 S.toConvexMeasureNs30 hn)
  obtain ⟨E, hE⟩ := ConvexMeasureNs2052.prime_exists_lem_16 F.val_fld_160.1 F.val_fld_160.convex_measure_eq_lem_3992
  exact ⟨Data2.coreArithmeticDef_322 ⟨S, hn, hτ, Z, F, E, hE⟩⟩

end CoreArithmeticFramesNs

theorem core_arithmetic_le_lem_3576 : CoreArithmeticFramesNs.WittSubspaceNs246 := by
  intro R ι _ _ dep τ hn h_lin_indep_not_hyp hτ
  have hd : ∀ l, dep l ≤ R.n := fun l => (h_lin_indep_not_hyp l).2
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := convex_measure_exists_lem_122 dep R hτ
  refine ⟨Z, fun {a b c} W => ?_⟩
  exact
    { val_fld_160 := IsConvexMeasureExistsPred82
      convex_measure_eq_lem_1368 := fun y hy => convex_measure_eq_lem_1368 IsConvexMeasureExistsPred82 hy
      convex_measure_eq_lem_3522 := fun y E hE => convex_measure_eq_lem_3522 hE
      convex_measure_eq_lem_5718 := fun y hy s s' t t' => convex_measure_eq_lem_5718 hn hd hτ IsConvexMeasureExistsPred82 hy s s' t t'
      convex_measure_iff_lem_204 := fun y hy ξ s t => convex_measure_iff_lem_204 hn hd hτ IsConvexMeasureExistsPred82 hy ξ s t
      convex_measure_iff_lem_350 := fun y hy s t => convex_measure_iff_lem_350 hn hd hτ IsConvexMeasureExistsPred82 hy
      convex_measure_eq_lem_176 := fun y hy s t h => convex_measure_eq_lem_176 hn hd hτ IsConvexMeasureExistsPred82 hy h
      convex_measure_eq_zero_lem_448 := fun y hy s t => convex_measure_eq_zero_lem_448 hn hd hτ IsConvexMeasureExistsPred82 hy s t
      convex_measure_eq_zero_lem_662 := fun y hy s t => convex_measure_eq_zero_lem_662 hn hd hτ IsConvexMeasureExistsPred82 hy s t
      convex_measure_eq_lem_1272 := fun y hy 𝔭 h_step_hyp_14842 core_arithmetic_prop_of_abs_lem_6 => convex_measure_eq_lem_1272 hn hd hτ IsConvexMeasureExistsPred82 hy h_step_hyp_14842 core_arithmetic_prop_of_abs_lem_6
      convex_measure_prop_lem_1290 := fun y hy 𝔭 h_step_hyp_14842 core_arithmetic_prop_of_abs_lem_6 s s' t t' => convex_measure_prop_lem_1290 hn hd IsConvexMeasureExistsPred82 hy h_step_hyp_14842 core_arithmetic_prop_of_abs_lem_6 s s' t t'
      convex_measure_eq_lem_4772 := fun y hy u l hl hu hdu h2 e s hs => convex_measure_eq_lem_4772 hn hd hτ IsConvexMeasureExistsPred82 hy hl hu hdu h2 e hs
      convex_measure_prop_lem_1784 := fun hs u hu hdu y hy => convex_measure_prop_lem_1784 hn hd hτ IsConvexMeasureExistsPred82 hs hu hdu hy }

theorem core_arithmetic_eq_lem_9252 (X : WittSubspaceNs304) : IsCoreArithmeticLtPred18 X := CoreArithmeticFramesNs.core_arithmetic_eq_lem_13382 core_arithmetic_le_lem_3576 X

end Arithmetic2.G

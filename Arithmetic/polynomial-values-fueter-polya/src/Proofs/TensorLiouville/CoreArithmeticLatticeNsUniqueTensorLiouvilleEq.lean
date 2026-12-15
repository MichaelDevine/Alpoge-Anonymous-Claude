module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic36
public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiTendsto8
import Proofs.CoreArithmetic.CoreArithmeticNs1520MatrixEq2176

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticLatticeNs

section unique
variable {F : Flat} {S C R : Type} {𝒰 : Filter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {s s' : ℝ}
  {u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} {t : R → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} {r r' : PolynomialRingsNs2058 C R}

theorem tensor_liouville_eq_of_matrix_lem_28 [𝒰.NeBot] (h : TensorLiouvilleNs54 F 𝒰 s u t r) (h' : TensorLiouvilleNs54 F 𝒰 s u t r') {ι κ : Type} [Fintype ι]
    [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) : (r.N b a m : ℝ) = r'.N b a m :=
  tendsto_nhds_unique (h b a m) (h' b a m)

theorem tensor_liouville_prop_lem_204 [𝒰.NeBot] (h : TensorLiouvilleNs54 F 𝒰 s u t r) (h' : TensorLiouvilleNs54 F 𝒰 s u t r') (h'' : TensorLiouvilleNs54 F 𝒰 s' u t r') :
    TensorLiouvilleNs54 F 𝒰 s' u t r := by
  intro ι κ _ _ b a m
  rw [tensor_liouville_eq_of_matrix_lem_28 h h']
  exact h'' b a m
end unique

attribute [local irreducible] TensorLiouvilleNs54

structure CombinatoricsGraphNs232 (F : Flat) {S C : Type} (𝒱 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)) (c₀ : C) (r : PolynomialRingsNs2058 C Unit) : Prop where
  nonempty : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)
  sum_mem_of_ideal_lem_10 : ConvexMeasureNs784 (𝒱 : Filter S) u
  absDef_100 : ConvexMeasureNs2014 F (𝒱 : Filter S) u fun (_ : Unit) σ => TensorLiouvilleTellNs.polynomialRingsDef_20 (𝒜 σ)
  plain : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).WittSubspaceSystemNs
  val_fld_1350 : TensorLiouvilleNs54 F (A := fun z : ℕ × S => 𝒜 z.2) (abs_le_lem_10 polynomial_rings_prop_lem_16 𝒱 : Filter (ℕ × S)) 1 (matrixDef_808 u)
    (fun _ z => TensorLiouvilleTellNs.polynomialRingsDef_20 (𝒜 z.2)) r

section coreArithmeticDef_324
variable {A B : Type} [Fintype A] [Fintype B]

theorem norm_eq_zero_lem_22 : (TensorLiouvilleTellNs.polynomialRingsDef_20 A).sum_mem_of_ideal_lem_10 = 0 := by simp [TensorLiouvilleTellNs.sum_mem_of_ideal_lem_10, TensorLiouvilleTellNs.polynomialRingsDef_20]

theorem tensor_liouville_eq_lem_936 {e : TensorLiouvilleTellNs A} (h : e.WittSubspaceSystemNs) {t : ℝ} (ht : 0 ≤ t) : (e.tensorLiouvilleDef_6 t).WittSubspaceSystemNs :=
  ⟨(h.1.tensorLiouvilleDef_6 ht).trans (TensorLiouvilleTellNs.tensor_liouville_eq_lem_936 t).1, (TensorLiouvilleTellNs.tensor_liouville_eq_lem_936 t).2.trans (h.2.tensorLiouvilleDef_6 ht)⟩

theorem abs_lt_lem_376 {e : TensorLiouvilleTellNs A} {e' : TensorLiouvilleTellNs B} (h : e.WittSubspaceSystemNs) (h' : e'.WittSubspaceSystemNs) : (e.mul e').WittSubspaceSystemNs :=
  ⟨(h.1.mul h'.1).trans TensorLiouvilleTellNs.abs_lt_lem_376.1, TensorLiouvilleTellNs.abs_lt_lem_376.2.trans (h.2.mul h'.2)⟩

theorem tensor_liouville_eq_lem_922 (F : Flat) [Nonempty A] {e : TensorLiouvilleTellNs A} (h : e.WittSubspaceSystemNs) :
    (mvpoly_poly_eq_lem_28 1 (TensorLiouvilleTellNs.polynomialRingsDef_20 A) e).ex F 1 = 1 :=
  (le_antisymm ((matrix_eq_lem_876 (.core_arithmetic_eq_lem_114 _) h.1).combinatorics_graph_le_lem_722 F one_pos) ((matrix_eq_lem_876 (.core_arithmetic_eq_lem_114 _) h.2).combinatorics_graph_le_lem_722 F one_pos)).trans
    (tensor_liouville_eq_lem_458 F zero_le_one 1)
end coreArithmeticDef_324

variable {F : Flat} {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} {c₀ : C} {r : PolynomialRingsNs2058 C Unit}

theorem core_arithmetic_prop_of_matrix_lem_104 (hF : F.WittSubspaceNs908) (hu : ConvexMeasureNs784 (𝒱 : Filter S) u)
    (hb : ConvexMeasureNs2014 F (𝒱 : Filter S) u fun (_ : Unit) σ => TensorLiouvilleTellNs.polynomialRingsDef_20 (𝒜 σ)) : ∃ r : PolynomialRingsNs2058 C Unit, r.HasHasseSchmidtDerivationKernel ∧
      ∀ s > (0 : ℝ), TensorLiouvilleNs54 F (A := fun z : ℕ × S => 𝒜 z.2) (abs_le_lem_10 polynomial_rings_prop_lem_16 𝒱 : Filter (ℕ × S)) s (matrixDef_808 u)
        (fun _ z => TensorLiouvilleTellNs.polynomialRingsDef_20 (𝒜 z.2)) r := by
  obtain ⟨r, hr, h⟩ := convex_measure_prop_lem_1320 hF hu (fun _ => ⟨0, Eventually.of_forall fun _ => norm_eq_zero_lem_22.le⟩) hb
  exact ⟨r, hr, fun s hs => TensorLiouvilleNs54.congr F hs (h s hs) (fun _ => Eventually.of_forall fun _ => ⟨.core_arithmetic_eq_lem_114 _, .core_arithmetic_eq_lem_114 _⟩)
    fun _ => Eventually.of_forall fun _ => TensorLiouvilleTellNs.tensor_liouville_eq_lem_936 _⟩

namespace CombinatoricsGraphNs232
variable (hF : F.WittSubspaceNs908) (W : CombinatoricsGraphNs232 F 𝒱 u c₀ r)
include W

include hF in
theorem tensor_liouville_eq_lem_856 {s : ℝ} (hs : 0 < s) : TensorLiouvilleNs54 F (A := fun z : ℕ × S => 𝒜 z.2) (abs_le_lem_10 polynomial_rings_prop_lem_16 𝒱 : Filter (ℕ × S)) s
    (matrixDef_808 u) (fun _ z => TensorLiouvilleTellNs.polynomialRingsDef_20 (𝒜 z.2)) r := by
  obtain ⟨r', -, h⟩ := core_arithmetic_prop_of_matrix_lem_104 hF W.sum_mem_of_ideal_lem_10 W.absDef_100
  exact tensor_liouville_prop_lem_204 W.val_fld_1350 (h 1 one_pos) (h s hs)

include hF in
theorem exp_eq_of_matrix_lem_14 {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag Unit) (a : ι → C) (m : Matrix κ ι ℚ) (c : ℝ) :
    (r.N b (fun i => ⟨a i, c⟩) m : ℝ) = Real.exp c * r.N b (fun i => ⟨a i, 0⟩) m := by
  obtain ⟨r', matrixDef_46, h⟩ := core_arithmetic_prop_of_matrix_lem_104 hF W.sum_mem_of_ideal_lem_10 W.absDef_100
  rw [tensor_liouville_eq_of_matrix_lem_28 W.val_fld_1350 (h 1 one_pos), tensor_liouville_eq_of_matrix_lem_28 W.val_fld_1350 (h 1 one_pos), ← matrixDef_46.col]
  simp only [Function.comp_def, Tag.up, zero_add]

theorem tensor_liouville_eventually_lem_8 : ∀ᶠ z in (abs_le_lem_10 polynomial_rings_prop_lem_16 𝒱 : Filter (ℕ × S)), Nonempty (𝒜 z.2) :=
  tensor_liouville_iff_lem_48.2 (Eventually.of_forall fun _ => W.nonempty)

theorem tensor_liouville_eventually_lem_40 : ∀ᶠ z in (abs_le_lem_10 polynomial_rings_prop_lem_16 𝒱 : Filter (ℕ × S)), (matrixDef_808 u c₀ z).WittSubspaceSystemNs :=
  tensor_liouville_iff_lem_48.2 (Eventually.of_forall fun _ => W.plain.mono fun _ h => tensor_liouville_eq_lem_936 h (by positivity))

theorem exp_norm_eq_lem : r.mvpoly_poly_eq_lem ⟨(), 0⟩ ⟨c₀, 0⟩ = 1 := by
  refine tendsto_nhds_unique (W.val_fld_1350.mvpoly_poly_eq_lem F c₀ ()) (tendsto_const_nhds.congr' ?_)
  filter_upwards [W.tensor_liouville_eventually_lem_40, W.tensor_liouville_eventually_lem_8] with z hz hA
  exact (tensor_liouville_eq_lem_922 F hz).symm

include hF in
theorem matrix_card_le_lem {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    l * (r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
      r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)) ≤
      r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  classical
  have frob := core_arithmetic_prop_lem_36 F W.tensor_liouville_eventually_lem_8 W.sum_mem_of_ideal_lem_10.convex_measure_prop_lem_1778 W.tensor_liouville_eventually_lem_40 h0 h1 (W.tensor_liouville_eq_lem_856 hF h0)
    W.val_fld_1350 a v
  have hD : (0 : ℝ) ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) -
      r.N (fun _ : ρ => ⟨(), 0⟩) a v := by
    have := r.col (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) a (Matrix.fromCols v 1)
      (Matrix.fromRows 1 0) (by
        rintro (i | r) i' hi
        · obtain rfl : i = i' := not_not.1 fun coeff_ne_zero_of_val_lem => hi (Matrix.one_apply_ne coeff_ne_zero_of_val_lem)
          exact le_rfl
        · exact absurd rfl hi)
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at this
    exact sub_nonneg.2 (NNReal.coe_le_coe.2 this)
  have mean := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 h1.le) h0.le
    (Nat.cast_nonneg (Fintype.card ρ)) hD (sub_add_cancel 1 l)
  rw [div_one] at frob
  linarith

include hF in
theorem matrix_linear_eq_lem_146 : ∃ r₂ : PolynomialRingsNs2058 (C × C) Unit,
    CombinatoricsGraphNs232 F 𝒱 (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ)) (c₀, c₀) r₂ ∧
    ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C) (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C) (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r.N (fun _ => ⟨(), 0⟩) a' v' := by
  have sum_mem_of_ideal_lem_10 : ConvexMeasureNs784 (𝒱 : Filter S) fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ) := fun c => by
    obtain ⟨B, hB⟩ := W.sum_mem_of_ideal_lem_10 c.1
    obtain ⟨B', hB'⟩ := W.sum_mem_of_ideal_lem_10 c.2
    exact ⟨max B B', (hB.and hB').mono fun σ h => (TensorLiouvilleTellNs.abs_eq_lem_838 ..).trans_le (max_le_max h.1 h.2)⟩
  have absDef_100 : ConvexMeasureNs2014 F (𝒱 : Filter S) (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ))
      fun (_ : Unit) σ => TensorLiouvilleTellNs.polynomialRingsDef_20 (𝒜 σ × 𝒜 σ) := fun c _ => by
    obtain ⟨B, hB⟩ := W.absDef_100 c.1 ()
    obtain ⟨B', hB'⟩ := W.absDef_100 c.2 ()
    refine ⟨B * B', fun η hη => ((hB η hη).and (hB' η hη)).mono fun σ h => ?_⟩
    refine le_trans ?_ (mul_le_mul h.1 h.2 (CoreArithmeticNs3752.exp_ne_zero_lem_4 ..) ((CoreArithmeticNs3752.exp_ne_zero_lem_4 ..).trans h.1))
    rw [← core_arithmetic_eq_lem_12244, CoreArithmeticNs1520.core_arithmetic_lt_lem_326]
    exact (matrix_eq_lem_876 ((TensorLiouvilleTellNs.tensor_liouville_eq_lem_936 η).1.trans (abs_lt_lem_376 (TensorLiouvilleTellNs.tensor_liouville_eq_lem_936 η) (TensorLiouvilleTellNs.tensor_liouville_eq_lem_936 η)).2)
      (.core_arithmetic_eq_lem_114 _)).combinatorics_graph_le_lem_722 F one_pos
  obtain ⟨r₂, -, h₂⟩ := core_arithmetic_prop_of_matrix_lem_104 hF sum_mem_of_ideal_lem_10 absDef_100
  refine ⟨r₂, ⟨W.nonempty.mono fun _ _ => inferInstance, sum_mem_of_ideal_lem_10, absDef_100, W.plain.mono fun _ h => abs_lt_lem_376 h h,
    h₂ 1 one_pos⟩, fun a v a' v' => ?_⟩
  have convex_measure_prop_lem_1778 : CombinatoricsGraphNs74 (A := fun z : ℕ × S => 𝒜 z.2) (abs_le_lem_10 polynomial_rings_prop_lem_16 𝒱 : Filter (ℕ × S))
      fun (_ : Unit) z => TensorLiouvilleTellNs.polynomialRingsDef_20 (𝒜 z.2) := fun _ => by simpa only [norm_eq_zero_lem_22] using tendsto_const_nhds
  have pulled : TensorLiouvilleNs54 F (A := fun z : ℕ × S => 𝒜 z.2 × 𝒜 z.2) (abs_le_lem_10 polynomial_rings_prop_lem_16 𝒱 : Filter (ℕ × S)) 1
      (fun (c : C × C) z => (matrixDef_808 u c.1 z).mul (matrixDef_808 u c.2 z))
      (fun (_ : Unit × Unit) z => (TensorLiouvilleTellNs.polynomialRingsDef_20 (𝒜 z.2)).mul (TensorLiouvilleTellNs.polynomialRingsDef_20 (𝒜 z.2)))
      (r₂.pull (Tag.IsTensorLiouvilleEqPred8 id) (Tag.IsTensorLiouvilleEqPred8 fun _ => ())) := by
    refine TensorLiouvilleNs54.congr F one_pos ((h₂ 1 one_pos).pull F id fun _ => ())
      (fun c => Eventually.of_forall fun z => ?_)
      fun _ => Eventually.of_forall fun _ => ⟨TensorLiouvilleTellNs.abs_lt_lem_376.2, TensorLiouvilleTellNs.abs_lt_lem_376.1⟩
    rw [matrixDef_808, matrixDef_808, ← CoreArithmeticNs1520.core_arithmetic_lt_lem_326]
    exact ⟨.core_arithmetic_eq_lem_114 _, .core_arithmetic_eq_lem_114 _⟩
  have product := TensorLiouvilleNs54.mul F one_pos W.val_fld_1350 W.val_fld_1350 pulled
    W.sum_mem_of_ideal_lem_10.convex_measure_prop_lem_1778 convex_measure_prop_lem_1778 W.sum_mem_of_ideal_lem_10.convex_measure_prop_lem_1778 convex_measure_prop_lem_1778 (W.tensor_liouville_eventually_lem_8.mono fun _ h => ⟨h, h⟩)
    (fun _ => ⟨(), 0⟩) a v (fun _ => ⟨(), 0⟩) a' v'
  exact (congrArg (fun h => r₂.N (fun _ => ⟨(), h⟩) _ _) (add_zero 0).symm).trans product
end CombinatoricsGraphNs232

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticLatticeNs

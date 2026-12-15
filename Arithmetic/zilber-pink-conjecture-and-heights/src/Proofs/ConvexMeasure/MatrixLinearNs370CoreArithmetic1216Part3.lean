module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureExistsPart5

import Proofs.ConvexMeasure.MatrixLinearNs370SurjZmodLe

import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart54

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_2622)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p}

def coreArithmeticDef_1216 {n : ℕ} (x y : ConvexMeasureNs1340 W n) (α : ℝ≥0) : ConvexMeasureNs1340 W n := fun E => (1 - α) • x E ⊞₂ α • y E

abbrev ConvexMeasureNs1340.mul {n : ℕ} (c : ℝ≥0) (x : ConvexMeasureNs1340 W n) : ConvexMeasureNs1340 W n := fun E => c • x E

structure CoreArithmeticNs106 (D : ConvexMeasureNs90 W) (n : ℕ) (η l : ℝ) where
  G : ℕ → ConvexMeasureNs1340 W n
  f : ℕ → ConvexMeasureNs1340 W n
  q : ℕ → ConvexMeasureNs1340 W n
  convex_measure_eq_zero_lem_32 : ∀ E, G 0 E = 0
  convex_measure_le_lem_3974 : ∀ j ≤ n, ConvexMeasureStruct116 (G j)
  zmod_le_fld : ∀ j ≤ n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) → G j E = G j E'
  convex_measure_eq_of_zmod_lem_152 : ∀ j ≤ n, ∀ (β : (ZMod (p ^ n))ˣ) E, MatrixLinearNs1134 E → G j (fun ω => β * E ω) = G j E
  convex_measure_prop_lem_922 : ∀ j j', j ≤ j' → j' ≤ n → Le (G j) (G j')
  convex_measure_eq_lem_6666 : ∀ j ≤ n, Le (G j) (IsMvpolyPolyIdealEqZeroPred12 W)
  convex_measure_eq_lem_2468 : ∀ j ≤ n, ∀ E, MatrixLinearNs1134 E → tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) (G j E) = j * absDef_16 η ∧ norm_integral_eq_of_measurable_lem (G j E) ^ 2 = j * absDef_16 η
  convex_measure_lt_lem_296 : ∀ j ≤ n, ∀ E, MatrixLinearNs1134 E →
    MatrixLinearExpansionNs (matrixDerivDef_4 W n E) (G j E) (convexMeasureDef_818 D n (fun i => if i < j then convexMeasureDef_566 η l else 0) E)
  prop_fld_660 : ∀ j < n, ∀ L L', MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L') →
    G (j + 1) (fun ω => L ω + p * L' ω) ⊞₂ G j L' = G (j + 1) L ⊞₂ G j L'
  convex_measure_eq_lem_4822 : ∀ j < n, ConvexMeasureStruct116 (f j)
  zmod_eq_lem_384 : ∀ j < n, Le (f j) (IsMvpolyPolyIdealEqZeroPred12 W)
  log_lt_fld : ∀ j < n, ∀ E, MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (f j E) ^ 2 = Real.log p + j * absDef_16 η
  zmod_lt_fld : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → f j E = f j E'
  convex_measure_eq_lem_6112 : ∀ j < n, Le (f j) (f j)
  convex_measure_eq_of_zmod_lem_124 : ∀ j < n, ∀ L L', MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L') → f j (fun ω => L ω + p * L' ω) ⊞₂ G j L' = f j L ⊞₂ G j L'
  prop_fld_1912 : ∀ j < n, Le (G (j + 1)) (f j)
  prop_fld_360 : ∀ j < n, ConvexMeasureStruct116 (q j)
  zmod_lt_fld_4 : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → q j E = q j E'
  ideal_eq_lem_464 : ∀ j < n, ∀ (β : (ZMod (p ^ n))ˣ) E, MatrixLinearNs1134 E → q j (fun ω => β * E ω) = q j E
  prop_fld_1098 : ∀ j < n, Le (q j) (q j)
  core_arithmetic_eq_lem_5852 : ∀ j < n, Le (q j) fun E => PolynomialRingsNs1156 η l • IsMvpolyPolyIdealEqZeroPred12 W E
  prop_fld_494 : ∀ j < n, ∀ E, MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (q j E) ≤ 2 * l * √(n + 1)
  prop_fld_2078 : ∀ j < n, ∀ L L', MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L') →
    q j (fun ω => L ω + p * L' ω) ⊞₂ PolynomialRingsNs1156 η l • G j L' = q j L ⊞₂ PolynomialRingsNs1156 η l • G j L'
  convex_measure_prop_lem_406 : ∀ j < n, ∀ α ≤ 1, ConvexMeasureStruct116 (coreArithmeticDef_1216 (G j) (G (j + 1)) α) ∧ Le (coreArithmeticDef_1216 (G j) (G (j + 1)) α) (IsMvpolyPolyIdealEqZeroPred12 W) ∧
    Le (G j) (coreArithmeticDef_1216 (G j) (G (j + 1)) α)
  convex_measure_eq_lem_6164 : ∀ j < n, ∀ α ≤ 1, ∀ α' ≤ 1, ∀ E, MatrixLinearNs1134 E →
    tensorLiouvilleDef_126 (coreArithmeticDef_1216 (G j) (G (j + 1)) α E) (coreArithmeticDef_1216 (G j) (G (j + 1)) α' E) = (j + α * α') * absDef_16 η
  convex_measure_eq_lem_5984 : ∀ j < n, ∀ α ≤ 1, ∀ L L', MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L') →
    coreArithmeticDef_1216 (G j) (G (j + 1)) α (fun ω => L ω + p * L' ω) ⊞₂ G j L' = coreArithmeticDef_1216 (G j) (G (j + 1)) α L ⊞₂ G j L'
  convex_measure_prop_lem_1822 : ∀ j < n, ∀ α ≤ 1, ∀ E E', MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') → ConvexMeasureExactNs2 (coreArithmeticDef_1216 (G j) (G (j + 1)) α E) ∧ ConvexMeasureExactNs2 (q j E) ∧
    ConvexMeasureExactNs2 (coreArithmeticDef_1216 (G j) (G (j + 1)) α E ⊞₂ G j E') ∧ ConvexMeasureExactNs2 (q j E ⊞₂ PolynomialRingsNs1156 η l • G j E')
  convex_measure_prop_lem_1452 : ∀ j < n, ∀ x, x = f j ∨ x = G (j + 1) → ∀ E₁ E₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) →
    let X := convexMeasureDef_462 (ConvexMeasureNs1340.mul l.toNNReal x) (ConvexMeasureNs1340.mul l.toNNReal (G j)) E₁ E₂
    (∀ {Δ : Type} (Z : towerBound → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z → (∀ v ∈ C, ConvexMeasureConeNs2 Z (y v)) →
      zmodDef_6 p C (fun v => X v ⊞₂ y v) s = zmodDef_6 p C X s ⊞₂ zmodDef_6 p C y s) ∧
    ConvexMeasureConeNs14 (zmodDef_6 p (zmodDef_28 p) X (6 : ZMod p)) ∧
    core_arithmetic_prop_lem_2 W (matrixLinearDef_20 η l) (zmodDef_6 p (zmodDef_28 p) X (6 : ZMod p)) = convexMeasureDef_462 (q j) (ConvexMeasureNs1340.mul (PolynomialRingsNs1156 η l) (G j)) E₁ E₂ (6 : ZMod p)
  convex_measure_le_lem_3728 : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → ConvexMeasureStruct116 (exp_le_of_measurable_lem W l.toNNReal (ConvexMeasureNs1340.mul ρ (q j))) ∧ ∀ E, MatrixLinearNs1134 E →
    dist (exp_le_of_measurable_lem W l.toNNReal (ConvexMeasureNs1340.mul ρ (q j)) E) (l.toNNReal • G (j + 1) E) ^ 2 ≤ l ^ 2 / ρ
  zmod_le_fld_4 : ∀ j < n, ∀ c ϱ : ℝ≥0, c ≤ ϱ → ∀ E E' : towerBound → ZMod (p ^ n), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') →
    absDef_484 E (c • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G j E') = c • f j E
  convex_measure_prop_of_exp_card_lem_6 : ∀ j < n, ∀ α : ℝ≥0, α ≤ 1 → ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) →
    2 * Real.exp (absDef_16 η) ≤ C.card * (α : ℝ) →
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • convexMeasureDef_462 (coreArithmeticDef_1216 (G j) (G (j + 1)) α) (G j) E₁ E₂ v
    norm_integral_eq_of_measurable_lem (zmodDef_6 p C x s) ^ 2 = C.card ^ 2 * norm_integral_eq_of_measurable_lem (x s) ^ 2 - 2 * C.card * α * lo η l * (polynomial_rings_prop_lem_12 η l - lo η l) +
      (polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) ∧
    dist (zmodDef_6 p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • zmodDef_6 p C x s)
      (convexMeasureDef_462 (coreArithmeticDef_1216 (G j) (G (j + 1)) (α - (C.card : ℝ≥0)⁻¹)) (coreArithmeticDef_1216 (G j) (G (j + 1)) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * absDef_16 η) / C.card
  convex_measure_prop_of_card_zmod_lem_12 : ∀ j < n, ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) → 3 ≤ C.card →
    let Φ := convexMeasureDef_462 (q j) (ConvexMeasureNs1340.mul (PolynomialRingsNs1156 η l) (G j)) E₁ E₂
    dist (zmodDef_6 p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(absDef_16 η)

open ConvexMeasureNs1282 in
private theorem WittSubspaceNs138.core_arithmetic_le_lem_6642 [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) (T : WittSubspaceNs138 D η l) {n j j' : ℕ}
    (hj : j ≤ j') (hn : j' ≤ n) : Le ((T.G j).up n) ((T.G j').up n) := by
  induction j', hj using Nat.le_induction with
  | base => exact ConvexMeasureNs1282.core_arithmetic_le_lem_6642 hn (T.good j).flat
  | succ i hji ih =>
    have core_arithmetic_prop_lem_2620 : i ≤ n := i.le_succ.trans hn
    obtain ⟨O, hG', -⟩ := T.step i
    have hle := ConvexMeasureNs1282.core_arithmetic_le_lem_6642 hn
      ((O.convex_measure_prop_lem_1486 h (T.good i)).mono h (T.good i) hG' le_rfl fun _ _ => zero_le)
    rw [core_arithmetic_eq_lem_5634 i.le_succ hn] at hle
    exact Le.trans (convex_measure_le_lem_4338 (hji.trans core_arithmetic_prop_lem_2620) (T.good j).convex_measure_eq_lem_1910).eqv (convex_measure_le_lem_4338 core_arithmetic_prop_lem_2620 (T.good i).convex_measure_eq_lem_1910)
      (convex_measure_le_lem_4338 hn (T.good (i + 1)).convex_measure_eq_lem_1910).eqv (ih core_arithmetic_prop_lem_2620) hle

namespace ConvexMeasureNs1282

variable {j n : ℕ}

private theorem convex_measure_eq_lem_3874 (x y : ConvexMeasureNs1340 W j) (α : ℝ≥0) : coreArithmeticDef_1216 (x.up n) (y.up n) α = (coreArithmeticDef_1216 x y α).up n := rfl

private theorem tensor_liouville_le_lem_250 (c : ℝ≥0) (x : ConvexMeasureNs1340 W j) : ConvexMeasureNs1340.mul c (x.up n) = (ConvexMeasureNs1340.mul c x).up n := rfl

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j} {O : ConvexMeasureNs1798 D η l G} (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
  (hj : j + 1 ≤ n) {G' q x : ConvexMeasureNs1340 W (j + 1)} {E₁ E₂ : towerBound → ZMod (p ^ n)}

include h hG hj

private theorem convex_measure_eq_lem_1906 {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) :
    x.up n (fun ω => E₁ ω + p * E₂ ω) ⊞₂ ϱ • G.up n E₂ = x.up n E₁ ⊞₂ ϱ • G.up n E₂ := by
  rw [← core_arithmetic_eq_lem_5634 j.le_succ hj G]
  exact convex_measure_eq_lem_2878 (y := ConvexMeasureNs1340.mul ϱ (G.up (j + 1))) hj (fun _ _ => hx.shift h hG le_rfl) hE

private theorem convex_measure_prop_lem_766 {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) :
    ConvexMeasureExactNs2 (x.up n E₁) ∧ ConvexMeasureExactNs2 (x.up n E₁ ⊞₂ ϱ • G.up n E₂) := by
  rw [← core_arithmetic_eq_lem_5634 j.le_succ hj G]
  exact hx.convex_measure_prop_lem_1822 h hG (O.matrix_linear_le_lem_282 h hG ϱ) (zmod_le_lem_34 hj hj hE)

private theorem convex_measure_exists_lem_50 (hG' : O.Lift 1 (convexMeasureDef_566 η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ x, O.Lift 1 (α • convexMeasureDef_566 η l) x ∧ coreArithmeticDef_1216 (G.up n) (G'.up n) α = x.up n := by
  refine ⟨_, convex_measure_eq_lem_1794 h hG hG' hα, ?_⟩
  rw [← core_arithmetic_eq_lem_5634 j.le_succ hj G, convex_measure_eq_lem_3874]
  rfl

variable (hG' : O.Lift 1 (convexMeasureDef_566 η l) G') (hq : O.Lift (PolynomialRingsNs1156 η l) (IsSuppAbsLePred η l) q)

section h_step_hyp_35376

variable {α α' : ℝ≥0} (hα : α ≤ 1)

private theorem zmod_eq_lem_648 : coreArithmeticDef_1216 (G.up n) (G'.up n) α =
    ConvexMeasureNs1340.up n (fun E : towerBound → ZMod (p ^ (j + 1)) => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E) := by
  rw [← core_arithmetic_eq_lem_5634 (Nat.le_succ j) hj G]
  rfl

include hG' hα

private theorem convex_measure_prop_lem_406 : ConvexMeasureStruct116 (coreArithmeticDef_1216 (G.up n) (G'.up n) α) ∧ Le (coreArithmeticDef_1216 (G.up n) (G'.up n) α) (IsMvpolyPolyIdealEqZeroPred12 W) ∧
    Le (G.up n) (coreArithmeticDef_1216 (G.up n) (G'.up n) α) := by
  have L := convex_measure_eq_lem_1794 h hG hG' hα
  have h_eq_hyp_7516 := ConvexMeasureNs1798.matrix_linear_le_lem_282 h hG O 1
  rw [zmod_eq_lem_648 h hG hj]
  refine ⟨convex_measure_le_lem_4338 hj L.convex_measure_eq_lem_1910, convex_measure_eq_lem_218 hj L.convex_measure_eq_lem_1910.eqv (by simpa only [one_smul] using L.le), ?_⟩
  rw [← core_arithmetic_eq_lem_5634 (Nat.le_succ j) hj G]
  refine core_arithmetic_le_lem_6642 hj ?_
  have := h_eq_hyp_7516.mono h hG L le_rfl (fun μ _ => by simp)
  simpa only [one_smul] using this

private theorem convex_measure_eq_lem_6164 (hα' : α' ≤ 1) (hE : MatrixLinearNs1134 E₁) :
    tensorLiouvilleDef_126 (coreArithmeticDef_1216 (G.up n) (G'.up n) α E₁) (coreArithmeticDef_1216 (G.up n) (G'.up n) α' E₁) = (j + α * α') * absDef_16 η := by
  rw [zmod_eq_lem_648 h hG hj, zmod_eq_lem_648 h hG hj]
  exact convex_measure_eq_lem_2882 h hG hG' hα hα' (convex_measure_le_lem_882 hj hE)

private theorem convex_measure_eq_lem_5984 (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) :
    coreArithmeticDef_1216 (G.up n) (G'.up n) α (fun ω => E₁ ω + p * E₂ ω) ⊞₂ G.up n E₂ = coreArithmeticDef_1216 (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂ := by
  have L := convex_measure_eq_lem_1794 h hG hG' hα
  have hx : ∀ L₁ L₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L₁ L₂) →
      (fun E : towerBound → ZMod (p ^ (j + 1)) => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E) (fun ω => L₁ ω + p * L₂ ω) ⊞₂
        G.up (j + 1) L₂ = (1 - α) • G.up (j + 1) L₁ ⊞₂ α • G' L₁ ⊞₂ G.up (j + 1) L₂ := fun L₁ L₂ hL => by
    simpa only [one_smul] using L.shift h hG (le_refl 1) hL
  rw [zmod_eq_lem_648 h hG hj, ← core_arithmetic_eq_lem_5634 (Nat.le_succ j) hj G]
  exact convex_measure_eq_lem_2878 hj hx hE

include hq in
private theorem convex_measure_prop_lem_1822 (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) : ConvexMeasureExactNs2 (coreArithmeticDef_1216 (G.up n) (G'.up n) α E₁) ∧ ConvexMeasureExactNs2 (q.up n E₁) ∧
    ConvexMeasureExactNs2 (coreArithmeticDef_1216 (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂) ∧ ConvexMeasureExactNs2 (q.up n E₁ ⊞₂ PolynomialRingsNs1156 η l • G.up n E₂) := by
  have h_exp_le_hyp_114 := zmod_le_lem_34 hj hj hE
  have A := (convex_measure_eq_lem_1794 h hG hG' hα).convex_measure_prop_lem_1822 h hG (ConvexMeasureNs1798.matrix_linear_le_lem_282 h hG O 1) h_exp_le_hyp_114
  have B := hq.convex_measure_prop_lem_1822 h hG (ConvexMeasureNs1798.matrix_linear_le_lem_282 h hG O (PolynomialRingsNs1156 η l)) h_exp_le_hyp_114
  simp only [one_smul] at A
  rw [zmod_eq_lem_648 h hG hj, ← core_arithmetic_eq_lem_5634 (Nat.le_succ j) hj G]
  exact ⟨A.1, B.1, A.2, B.2⟩

private theorem convex_measure_prop_of_exp_card_lem_6 (C : Finset (OnePoint (ZMod p))) (s) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (hC : 2 * Real.exp (absDef_16 η) ≤ C.card * (α : ℝ)) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • convexMeasureDef_462 (coreArithmeticDef_1216 (G.up n) (G'.up n) α) (G.up n) E₁ E₂ v
    norm_integral_eq_of_measurable_lem (zmodDef_6 p C x s) ^ 2 = C.card ^ 2 * norm_integral_eq_of_measurable_lem (x s) ^ 2 - 2 * C.card * α * lo η l * (polynomial_rings_prop_lem_12 η l - lo η l) +
      (polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) ∧
    dist (zmodDef_6 p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • zmodDef_6 p C x s) (convexMeasureDef_462 (coreArithmeticDef_1216 (G.up n) (G'.up n) (α - (C.card : ℝ≥0)⁻¹))
      (coreArithmeticDef_1216 (G.up n) (G'.up n) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤ η * √(2 * absDef_16 η) / C.card := by
  have h_exp_le_hyp_114 := zmod_le_lem_34 hj hj hE
  have key := hG'.convex_measure_prop_of_exp_card_lem_14 h hG h_exp_le_hyp_114 C hα hC s
  let PolynomialRingsNs2238 : ℝ≥0 → ConvexMeasureNs1340 W (j + 1) := fun β E => (1 - β) • G.up (j + 1) E ⊞₂ β • G' E
  have e1 : ∀ β, convexMeasureDef_462 (coreArithmeticDef_1216 (G.up n) (G'.up n) β) (G.up n) E₁ E₂ =
      convexMeasureDef_462 (PolynomialRingsNs2238 β) (G.up (j + 1)) (zmodZmodDef p (j + 1) ∘ E₁) (zmodZmodDef p (j + 1) ∘ E₂) := fun β => by
    rw [zmod_eq_lem_648 h hG hj, ← core_arithmetic_eq_lem_5634 (Nat.le_succ j) hj G]
    exact convex_measure_eq_of_zmod_lem_440 hj (PolynomialRingsNs2238 β) (G.up (j + 1)) E₁ E₂
  have e2 : ∀ β γ, convexMeasureDef_462 (coreArithmeticDef_1216 (G.up n) (G'.up n) β) (coreArithmeticDef_1216 (G.up n) (G'.up n) γ) E₁ E₂ =
      convexMeasureDef_462 (PolynomialRingsNs2238 β) (PolynomialRingsNs2238 γ) (zmodZmodDef p (j + 1) ∘ E₁) (zmodZmodDef p (j + 1) ∘ E₂) := fun β γ => by
    rw [zmod_eq_lem_648 h hG hj, zmod_eq_lem_648 h hG hj]
    exact convex_measure_eq_of_zmod_lem_440 hj (PolynomialRingsNs2238 β) (PolynomialRingsNs2238 γ) E₁ E₂
  simp only [e1, e2]
  simpa only using key

end h_step_hyp_35376

include hq

include hG' in
private theorem convex_measure_prop_lem_1452 {x : ConvexMeasureNs1340 W n} (hx : x = (convexMeasureDef_394 G).up n ∨ x = G'.up n) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) :
    let X := convexMeasureDef_462 (ConvexMeasureNs1340.mul l.toNNReal x) (ConvexMeasureNs1340.mul l.toNNReal (G.up n)) E₁ E₂
    (∀ {Δ : Type} (Z : towerBound → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z → (∀ v ∈ C, ConvexMeasureConeNs2 Z (y v)) →
      zmodDef_6 p C (fun v => X v ⊞₂ y v) s = zmodDef_6 p C X s ⊞₂ zmodDef_6 p C y s) ∧
    ConvexMeasureConeNs14 (zmodDef_6 p (zmodDef_28 p) X (6 : ZMod p)) ∧ core_arithmetic_prop_lem_2 W (matrixLinearDef_20 η l) (zmodDef_6 p (zmodDef_28 p) X (6 : ZMod p)) =
      convexMeasureDef_462 (q.up n) (ConvexMeasureNs1340.mul (PolynomialRingsNs1156 η l) (G.up n)) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨x', hx', rfl⟩ : ∃ x', (x' = convexMeasureDef_394 G ∨ x' = G') ∧ x = x'.up n := by
    rcases hx with rfl | rfl
    exacts [⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr rfl, rfl⟩]
  obtain ⟨S, hS, hA, hL⟩ := measurable_exists_lem_12 h hG hG' hx'
  have h_exp_le_hyp_114 := zmod_le_lem_34 hj hj hE
  have e : convexMeasureDef_462 (ConvexMeasureNs1340.mul l.toNNReal (x'.up n)) (ConvexMeasureNs1340.mul l.toNNReal (G.up n)) E₁ E₂ =
      convexMeasureDef_462 (fun E => l.toNNReal • x' E) (fun E => l.toNNReal • G.up (j + 1) E) (zmodZmodDef p (j + 1) ∘ E₁)
        (zmodZmodDef p (j + 1) ∘ E₂) := by
    rw [← core_arithmetic_eq_lem_5634 (Nat.le_succ j) hj G]
    exact convex_measure_eq_of_zmod_lem_440 hj (ConvexMeasureNs1340.mul l.toNNReal x') (ConvexMeasureNs1340.mul l.toNNReal (G.up (j + 1))) E₁ E₂
  have e2 : convexMeasureDef_462 (q.up n) (ConvexMeasureNs1340.mul (PolynomialRingsNs1156 η l) (G.up n)) E₁ E₂ =
      convexMeasureDef_462 q (fun E => PolynomialRingsNs1156 η l • G.up (j + 1) E) (zmodZmodDef p (j + 1) ∘ E₁) (zmodZmodDef p (j + 1) ∘ E₂) := by
    rw [← core_arithmetic_eq_lem_5634 (Nat.le_succ j) hj G]
    exact convex_measure_eq_of_zmod_lem_440 hj q (ConvexMeasureNs1340.mul (PolynomialRingsNs1156 η l) (G.up (j + 1))) E₁ E₂
  have complex_analytic_ne_zero_lem_6 := zmod_eq_of_measurable_lem_6 h hG hq hS hA hL h_exp_le_hyp_114
  dsimp only
  rw [e, e2]
  refine ⟨fun Z y C s IsConvexMeasureExistsPred82 hy => hL.convex_measure_eq_of_zmod_lem_328 h hG h_exp_le_hyp_114 C (IsConvexMeasureExistsPred82.mono ?_ fun _ _ e => e) y hy s, complex_analytic_ne_zero_lem_6.1, complex_analytic_ne_zero_lem_6.2⟩
  intro ω ω' e
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, Function.comp] at e ⊢
  exact ⟨by rw [e.1], by rw [e.2]⟩

private theorem convex_measure_le_lem_3728 {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (sum_ne_zero_of_abs_lem : ∀ L, MatrixLinearNs1134 L →
      dist (exp_le_of_measurable_lem W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ) :
    ConvexMeasureStruct116 (exp_le_of_measurable_lem W l.toNNReal (ConvexMeasureNs1340.mul ρ (q.up n))) ∧ ∀ E, MatrixLinearNs1134 E →
      dist (exp_le_of_measurable_lem W l.toNNReal (ConvexMeasureNs1340.mul ρ (q.up n)) E) (l.toNNReal • G'.up n E) ^ 2 ≤ l ^ 2 / ρ := by
  have M := O.convex_measure_eq_lem_3408 h hG hq hρ
  have hy : Eqv (ConvexMeasureNs1340.mul ρ (q.up n)) := (convex_measure_le_lem_4338 hj (hq.smul h hG ρ).convex_measure_eq_lem_1910).eqv
  have e : ∀ E, MatrixLinearNs1134 E → exp_le_of_measurable_lem W l.toNNReal (ConvexMeasureNs1340.mul ρ (q.up n)) E =
      exp_le_of_measurable_lem W l.toNNReal (fun E => ρ • q E) (zmodZmodDef p (j + 1) ∘ E) := fun E hE =>
    convex_measure_eq_lem_1142 hj (hq.smul h hG ρ).convex_measure_eq_lem_1910.eqv _ hE
  refine ⟨⟨convex_measure_eq_lem_2622 hy _, fun E hE => ?_⟩, fun E hE => ?_⟩
  · rw [e E hE]
    exact M.convex_measure_eq_lem_1910.coreArithmeticDef_824 _ (convex_measure_le_lem_882 hj hE)
  · rw [e E hE]
    exact sum_ne_zero_of_abs_lem _ (convex_measure_le_lem_882 hj hE)

private theorem convex_measure_prop_of_card_zmod_lem_12 (C : Finset (OnePoint (ZMod p))) (s) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (hC : 3 ≤ C.card) :
    let Φ := convexMeasureDef_462 (q.up n) (ConvexMeasureNs1340.mul (PolynomialRingsNs1156 η l) (G.up n)) E₁ E₂
    dist (zmodDef_6 p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(absDef_16 η) := by
  have h_exp_le_hyp_114 := zmod_le_lem_34 hj hj hE
  have e2 : convexMeasureDef_462 (q.up n) (ConvexMeasureNs1340.mul (PolynomialRingsNs1156 η l) (G.up n)) E₁ E₂ =
      convexMeasureDef_462 q (fun E => PolynomialRingsNs1156 η l • G.up (j + 1) E) (zmodZmodDef p (j + 1) ∘ E₁) (zmodZmodDef p (j + 1) ∘ E₂) := by
    rw [← core_arithmetic_eq_lem_5634 (Nat.le_succ j) hj G]
    exact convex_measure_eq_of_zmod_lem_440 hj q (ConvexMeasureNs1340.mul (PolynomialRingsNs1156 η l) (G.up (j + 1))) E₁ E₂
  have key := hq.convex_measure_prop_of_card_lem_26 h hG h_exp_le_hyp_114 C hC s
  intro Φ
  rw [show Φ = _ from e2]
  exact key

end ConvexMeasureNs1282

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370

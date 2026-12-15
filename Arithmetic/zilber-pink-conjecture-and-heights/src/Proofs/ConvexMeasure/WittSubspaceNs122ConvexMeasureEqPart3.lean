module

public import Proofs.MatrixLinear.CombinatoricsGraphNs104FramesAbsZmodNe
public import Proofs.CombinatoricsGraph.MatrixLinearNs370CardLeZmod
import Proofs.ConvexMeasure.WittSubspaceNs122ZmodZmodLe
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExistsPart2
import Proofs.ConvexMeasure.EqvModelMvpolyPolyEq
import Proofs.CoreArithmetic.ConvexMeasureShiftNsWittSubspaceEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370FlatConvexMeasureFlatPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
export _root_.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122 (Is ArtinGaloisNs2186 top)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122.Is
export _root_.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122.Is (top)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122.Is
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122.ArtinGaloisNs2186
export _root_.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122.ArtinGaloisNs2186 (convex_measure_eq_lem_4508)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122.ArtinGaloisNs2186
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 (convex_measure_exists_lem_434 inj_eq_lem_156)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 (on)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs (matrix_linear_eq_lem_10900)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1140
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1140 (smul core_arithmetic_prop_lem_12)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1140
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Loc
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Loc (comp)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Loc
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_zero_lem_154 zmod_eq_lem_1084 card_le_of_zmod_lem_24 convex_measure_eq_lem_7684 core_arithmetic_mem_lem_646 card_eq_lem_32)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (sum_mem_lem_1044)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036 (convex_measure_eq_lem_1656)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036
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

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {η l : ℝ}

theorem convex_measure_eq_zero_lem_1098 (η l μ : ℝ) : convexMeasureDef_566 η l μ = 0 ∨ convexMeasureDef_566 η l μ = 1 := by
  unfold convexMeasureDef_566
  by_cases h : μ ∈ coreArithmeticDef_804 η l <;> simp [h]

theorem prime_eq_lem_274 (η l : ℝ) : ConvexMeasureNs1140 p (1 - convexMeasureDef_566 η l) :=
  ConvexMeasureNs1140.core_arithmetic_prop_lem_12 (p := p) (ConvexMeasureNs1140.const (p := p) 1) (convex_measure_eq_lem_6614 (p := p) η l).1

omit [Fact p.Prime] in
theorem ConvexMeasureNs1140.computable_eq_lem_50 {γ : ℝ → ℝ≥0} [Fact p.Prime] (h : ConvexMeasureNs1140 p γ) (c : Prop) [Decidable c] :
    ConvexMeasureNs1140 p (if c then γ else 0) := by
  split_ifs
  · exact h
  · exact ConvexMeasureNs1140.const 0

variable [W.IsDense]

theorem convex_measure_eq_lem_2018 {n k : ℕ} (hk : k < n) {L : towerBound → ZMod (p ^ n)} (hL : MatrixLinearNs1134 L) (γ : ℝ → ℝ≥0) :
    convexMeasureDef_818 D n (fun i => if i = k then γ else 0) L = D.zmod_eq_of_measurable_lem_2 γ (zmodZmodDef_58 p k ∘ L) := by
  unfold convexMeasureDef_818
  have hz : ∀ i ∈ Finset.range n, D.zmod_eq_of_measurable_lem_2 (if i = k then γ else 0) (zmodZmodDef_58 p i ∘ L) =
      if i = k then D.zmod_eq_of_measurable_lem_2 γ (zmodZmodDef_58 p k ∘ L) else 0 := by
    intro i hi
    split_ifs with h
    · rw [h]
    · exact D.mvpoly_poly_eq_lem_20 (hL.comp (zmod_eq_lem_1084 (Finset.mem_range.1 hi)))
  rw [convex_measure_eq_lem_5068 hz]
  exact MatrixLinearNs2036.convex_measure_eq_lem_1656 (Finset.mem_range.2 hk) _

namespace ConvexMeasureNs1646
open PlacedTensorLiouville.CoreArithmeticNs3666
private noncomputable def zmodDef_232 (D : ConvexMeasureNs90 W) (η l : ℝ) (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0)
    (E₁ E₂ : towerBound → ZMod (p ^ (j + 1)))
    (v : OnePoint (ZMod p)) : W.M.F :=
  convexMeasureDef_818 D (j + 1) (IsConvexMeasureEqZeroPred18 η l j ϱ γ) (primeZmodZmodDef_4 E₁ E₂ v) ⊞₂ convexMeasureDef_818 D (j + 1) (IsConvexMeasureEqZeroPred18 η l j ϱ 0)
      (absZmodDef_26 E₁ E₂ v)

private noncomputable def zmodDef_92 (D : ConvexMeasureNs90 W) (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0)
    (E₁ E₂ : towerBound → ZMod (p ^ (j + 1)))
    (v : OnePoint (ZMod p)) : W.M.F :=
  D.zmod_eq_of_measurable_lem_2 (γ * (1 - convexMeasureDef_566 η l)) (absZmodDef_14 (zmodZmodDef_58 p 0 ∘ E₁) (zmodZmodDef_58 p 0 ∘ E₂) v) ⊞₂
    D.zmod_eq_of_measurable_lem_2 (γ * convexMeasureDef_566 η l) (absZmodDef_14 (zmodZmodDef_58 p j ∘ E₁) (zmodZmodDef_58 p j ∘ E₂) v)

variable {j : ℕ} {ϱ : ℝ≥0} {γ : ℝ → ℝ≥0} {E₁ E₂ : towerBound → ZMod (p ^ (j + 1))}

private theorem convex_measure_eq_lem_7622 (hγ : ConvexMeasureNs1140 p γ) : ConvexMeasureNs1140 p (γ * (1 - convexMeasureDef_566 η l)) :=
  hγ.mul (prime_eq_lem_274 η l)

private theorem zmod_eq_zero_lem_48 (hγ : ConvexMeasureNs1140 p γ) : ConvexMeasureNs1140 p (γ * convexMeasureDef_566 η l) :=
  hγ.mul (convex_measure_eq_lem_6614 η l)

private theorem convex_measure_eq_zero_of_zmod_lem_54 (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (hγ : ConvexMeasureNs1140 p γ)
    (v : OnePoint (ZMod p)) :
    zmodDef_92 D η l j γ E₁ E₂ v = convexMeasureDef_818 D (j + 1)
      ((fun i => if i = 0 then γ * (1 - convexMeasureDef_566 η l) else 0) + fun i => if i = j then γ *
          convexMeasureDef_566 η l else 0)
      (primeZmodZmodDef_4 E₁ E₂ v) := by
  have h_step_hyp_38258 : MatrixLinearNs1134 (primeZmodZmodDef_4 E₁ E₂ v) := (convex_measure_iff_lem_102.1 (matrix_linear_lt_lem_194 v hU)).1
  rw [(sum_integral_mem_of_zmod_lem_6 (fun i => (convex_measure_eq_lem_7622 hγ).computable_eq_lem_50 (i = 0))
      (fun i => (zmod_eq_zero_lem_48 hγ).computable_eq_lem_50 (i = j)) 1 h_step_hyp_38258).1, convex_measure_eq_lem_2018 (Nat.succ_pos j) h_step_hyp_38258,
      convex_measure_eq_lem_2018 (Nat.lt_succ_self j) h_step_hyp_38258,
    matrix_linear_eq_lem_1040 E₁ E₂ v (Nat.succ_pos j), matrix_linear_eq_lem_1040 E₁ E₂ v (Nat.lt_succ_self j)]
  rfl

private theorem convex_measure_eq_of_zmod_lem_482 (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (hγ : ConvexMeasureNs1140 p γ) (v : OnePoint (ZMod p)) :
    zmodDef_232 D η l j ϱ γ E₁ E₂ v = ϱ • zmodZmodDef_196 D η l j E₁ E₂ ⊞₂ zmodDef_92 D η l j γ E₁ E₂ v := by
  classical
  have h_ne_zero_hyp_1504 := matrix_linear_lt_lem_194 v hU
  obtain ⟨h_step_hyp_1496, h_step_hyp_1388, -⟩ := convex_measure_iff_lem_102.1 h_ne_zero_hyp_1504
  obtain ⟨h_step_hyp_3682, h_step_hyp_29676, -⟩ := convex_measure_iff_lem_102.1 hU
  obtain ⟨𝒦, h_step_hyp_13302⟩ := convex_measure_exists_lem_508 (E := ![primeZmodZmodDef_4 E₁ E₂ v, absZmodDef_26 E₁ E₂ v]) D (prime_integral_eq_lem.2 h_ne_zero_hyp_1504)
  have hA1 : ConvexMeasureNs1140 p (convexMeasureDef_566 η l) := convex_measure_eq_lem_6614 η l
  set A : ℕ → ℝ → ℝ≥0 := fun i => if i < j then convexMeasureDef_566 η l else 0 with h_step_hyp_60346
  set B : ℕ → ℝ → ℝ≥0 := fun i => if i = 0 then γ * (1 - convexMeasureDef_566 η l) else 0 with h_step_hyp_21066
  set B' : ℕ → ℝ → ℝ≥0 := fun i => if i = j then γ * convexMeasureDef_566 η l else 0 with h_step_hyp_10286
  have h_eq_hyp_6110 : ∀ i, ConvexMeasureNs1140 p (A i) := fun i => hA1.computable_eq_lem_50 _
  have h_eq_hyp_7758 : ∀ i, ConvexMeasureNs1140 p (B i) := fun i => (convex_measure_eq_lem_7622 hγ).computable_eq_lem_50 _
  have h_step_hyp_2682 : ∀ i, ConvexMeasureNs1140 p (B' i) := fun i => (zmod_eq_zero_lem_48 hγ).computable_eq_lem_50 _
  have hBB' : ∀ i, ConvexMeasureNs1140 p ((B + B') i) := fun i => ConvexMeasureNs1140.add (h_eq_hyp_7758 i) (h_step_hyp_2682 i)
  have hP : IsConvexMeasureEqZeroPred18 η l j ϱ γ = ϱ • A + (B + B') := by
    funext i μ
    simp only [IsConvexMeasureEqZeroPred18, h_step_hyp_60346, h_step_hyp_21066, h_step_hyp_10286, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp [add_assoc]
  have hP0 : IsConvexMeasureEqZeroPred18 η l j ϱ 0 = ϱ • A := by
    funext i μ
    simp only [IsConvexMeasureEqZeroPred18, h_step_hyp_60346, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp
  have h_step_hyp_13000 : ∀ i, ConvexMeasureNs1140 p ((ϱ • A) i) := fun i => ConvexMeasureNs1140.smul (h_eq_hyp_6110 i) ϱ
  have hsum := sum_integral_mem_of_zmod_lem_6 (D := D) h_step_hyp_13000 hBB' 0 h_step_hyp_1496
  have supp_deg_mem_lem : ∀ {E : towerBound → ZMod (p ^ (j + 1))}, MatrixLinearNs1134 E → convexMeasureDef_818 D (j + 1) (ϱ • A) E = ϱ • convexMeasureDef_818 D
      (j + 1) A E :=
    fun hE => (sum_integral_mem_of_zmod_lem_6 (D := D) h_eq_hyp_6110 h_eq_hyp_6110 ϱ hE).2.1
  have mvpoly_poly_ideal_exists_lem_42 : ∀ {E : towerBound → ZMod (p ^ (j + 1))}, MatrixLinearNs1134 E → convexMeasureDef_818 D (j + 1) A E =
      (convexMeasureDef_670 D η l j).up (j + 1) E :=
    fun hE => (convex_measure_lt_of_zmod_lem_18 (D := D) (Nat.le_succ j) (γ := fun _ => convexMeasureDef_566 η l) (fun _ => hA1) hE).symm
  have h_step_hyp_3440 : convexMeasureDef_818 D (j + 1) (B + B') (primeZmodZmodDef_4 E₁ E₂ v) = zmodDef_92 D η l j γ E₁ E₂ v :=
    (convex_measure_eq_zero_of_zmod_lem_54 hU hγ v).symm
  have coreArithmeticDef_2210 : convexMeasureDef_818 D (j + 1) (B + B') (primeZmodZmodDef_4 E₁ E₂ v) ∈ 𝒦 :=
      by simpa using ConvexMeasureNs612.convexMeasureDef_818 h_step_hyp_13302 hBB' 0
  have h_eq_hyp_1644 := h_step_hyp_13302.flat
  have h_eq_hyp_6088 := h_eq_hyp_1644.smul ϱ (convexMeasureDef_818 D (j + 1) A (primeZmodZmodDef_4 E₁ E₂ v))
      (by simpa using ConvexMeasureNs612.convexMeasureDef_818 h_step_hyp_13302 h_eq_hyp_6110 0)
  have h_eq_hyp_6770 := h_eq_hyp_1644.smul ϱ (convexMeasureDef_818 D (j + 1) A (absZmodDef_26 E₁ E₂ v))
      (by simpa using ConvexMeasureNs612.convexMeasureDef_818 h_step_hyp_13302 h_eq_hyp_6110 1)
  unfold zmodDef_232 zmodZmodDef_196
  rw [hP, hP0, hsum.1, supp_deg_mem_lem h_step_hyp_1496, supp_deg_mem_lem h_step_hyp_1388, h_eq_hyp_1644.convex_measure_eq_lem_18 h_eq_hyp_6088 coreArithmeticDef_2210 h_eq_hyp_6770, convex_measure_eq_lem_5090 _ (ϱ • _),
    ← h_eq_hyp_1644.convex_measure_eq_lem_18 h_eq_hyp_6088 h_eq_hyp_6770 coreArithmeticDef_2210, ← convex_measure_eq_lem_5054, matrix_linear_eq_lem_5434 v hU h_eq_hyp_6110 (D := D), mvpoly_poly_ideal_exists_lem_42 h_step_hyp_3682, mvpoly_poly_ideal_exists_lem_42 h_step_hyp_29676,
    h_step_hyp_3440]


private theorem convex_measure_exists_lem_390 (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (hγ : ConvexMeasureNs1140 p γ) :
    ∃ n', FilteredRingGrading.ConvexMeasureShiftNs (zmodZmodDef_196 D η l j E₁ E₂) n' ∧ ConvexMeasureConeNs14 (zmodZmodDef_196 D η l j E₁ E₂) ∧
      (∀ x, ConvexMeasureConeNs18 x → FilteredRingGrading.WittSubspacePointsNs4 (zmodZmodDef_196 D η l j E₁ E₂) n' x ∧ tensorLiouvilleDef_126 (zmodZmodDef_196 D η l j E₁ E₂) x = 0) ∧
      ∀ v, FilteredRingGrading.WittSubspacePointsNs4 (zmodZmodDef_196 D η l j E₁ E₂) n' (zmodDef_92 D η l j γ E₁ E₂ v) ∧
        tensorLiouvilleDef_126 (zmodDef_92 D η l j γ E₁ E₂ v) (zmodZmodDef_196 D η l j E₁ E₂) = 0 := by
  classical
  obtain ⟨h₁, h₂, h₁₂⟩ := convex_measure_iff_lem_102.1 hU
  have hA : ConvexMeasureNs1140 p (convexMeasureDef_566 η l) := convex_measure_eq_lem_6614 η l
  have h_mem_hyp_3830 : ∀ μ, convexMeasureDef_566 η l μ = 0 ∨ convexMeasureDef_566 η l μ = 1 := convex_measure_eq_zero_lem_1098 η l
  set a : ℕ → ℝ → ℝ≥0 := fun i => if i < j then convexMeasureDef_566 η l else 0 with h_step_hyp_7092
  set c : ℕ → ℝ → ℝ≥0 := fun i => if i < j then 1 - convexMeasureDef_566 η l else 1 with h_step_hyp_13634
  have ha : ∀ i, ConvexMeasureNs1140 p (a i) := fun i => hA.computable_eq_lem_50 _
  have hc : ∀ i, ConvexMeasureNs1140 p (c i) := fun i => by
    simp only [c]; split_ifs; exacts [prime_eq_lem_274 η l, ConvexMeasureNs1140.const 1]
  have hac : a + c = fun _ => 1 := by
    funext i μ
    by_cases h : i < j
    · rcases h_mem_hyp_3830 μ with e | e <;> simp [a, c, h, e]
    · simp [a, c, h]
  have hV : zmodZmodDef_196 D η l j E₁ E₂ = convexMeasureDef_818 D (j + 1) a E₁ ⊞₂ convexMeasureDef_818 D (j + 1) a E₂ :=
    congrArg₂ (· ⊞₂ ·) (convex_measure_lt_of_zmod_lem_18 (Nat.le_succ j) (fun _ => hA) h₁)
        (convex_measure_lt_of_zmod_lem_18 (Nat.le_succ j) (fun _ => hA) h₂)
  set wittSubspaceDef_1026 := convexMeasureDef_818 D (j + 1) c E₁ ⊞₂ convexMeasureDef_818 D (j + 1) c E₂ with h_step_hyp_59538
  obtain ⟨B, hB⟩ := CombinatoricsGraphVarNs.matrix_linear_eq_lem_10900 hU
  obtain ⟨𝒦, h_step_hyp_13302⟩ := convex_measure_exists_lem_508 (n := j + 1) D (prime_integral_eq_lem.2 hU)
  have hmem : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, ConvexMeasureNs1140 p (δ i)) →
      convexMeasureDef_818 D (j + 1) δ E₁ ⊞₂ convexMeasureDef_818 D (j + 1) δ E₂ ∈ 𝒦 := fun hδ =>
    h_step_hyp_13302.flat.box _ (h_step_hyp_13302.convexMeasureDef_818 hδ 0) _ (h_step_hyp_13302.convexMeasureDef_818 hδ 1)
  have h_step_hyp_20834 : B.IsConvexMeasureLePred136 (fun ω α => ![E₁, E₂] α ω) := fun {ω ω'} h => by
    rw [← hB] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (show (E₁ ω, E₂ ω) = (E₁ ω', E₂ ω') from h)
    funext α; fin_cases α <;> simp [h1, h2]
  have hon : ∀ x ∈ 𝒦, ConvexMeasureConeNs14 x ∧ B.ArtinGaloisNs2186 x := fun x hx =>
    ⟨h_step_hyp_13302.coreArithmeticDef_824 x hx, ConvexMeasureConeNs2.on (h_step_hyp_13302.fix x hx) h_step_hyp_20834⟩
  have m₁ : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, ConvexMeasureNs1140 p (δ i)) → convexMeasureDef_818 D (j + 1) δ E₁ ∈ 𝒦 :=
    fun hδ => h_step_hyp_13302.convexMeasureDef_818 hδ 0
  have m₂ : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, ConvexMeasureNs1140 p (δ i)) → convexMeasureDef_818 D (j + 1) δ E₂ ∈ 𝒦 :=
    fun hδ => h_step_hyp_13302.convexMeasureDef_818 hδ 1
  have hsum : zmodZmodDef_196 D η l j E₁ E₂ ⊞₂ wittSubspaceDef_1026 = WittSubspaceNs122.top W B := by
    rw [hV, h_step_hyp_59538, h_step_hyp_13302.flat.convex_measure_eq_lem_4540 (m₁ ha) (m₂ ha) (m₁ hc) (m₂ hc),
      ← (sum_integral_mem_of_zmod_lem_6 ha hc 1 h₁).1, ← (sum_integral_mem_of_zmod_lem_6 ha hc 1 h₂).1, hac,
      convex_measure_eq_of_zmod_lem_620 h₁, convex_measure_eq_of_zmod_lem_620 h₂, ← (convex_measure_eq_zero_lem_1022 h₁₂).1,
      WittSubspaceNs122.Is.top hB]
  have h_step_hyp_35314 : zmodZmodDef_196 D η l j E₁ E₂ ∈ 𝒦 := hV ▸ hmem ha
  obtain ⟨h_eq_hyp_3362, h_step_hyp_56464, h_step_hyp_26830, polynomialRingsDef_1086⟩ := val_mem_lem (hon _ h_step_hyp_35314) (hon _ (hmem hc)) hsum
  refine ⟨_, h_eq_hyp_3362, (hon _ h_step_hyp_35314).1, fun x hx => ?_, fun v => ?_⟩
  · obtain ⟨k, e, -⟩ := convex_measure_eq_zero_lem_154 h_eq_hyp_3362 ⟨(hon _ h_step_hyp_35314).1, WittSubspaceNs122.ArtinGaloisNs2186.convex_measure_eq_lem_4508 (hon _ h_step_hyp_35314).2⟩
      ⟨h_step_hyp_56464, WittSubspaceNs122.ArtinGaloisNs2186.convex_measure_eq_lem_4508 h_step_hyp_26830⟩ hx
    exact ⟨k, e⟩
  have hFG := matrix_linear_lt_lem_194 v hU
  obtain ⟨hF, hG, h_step_hyp_13352⟩ := convex_measure_iff_lem_102.1 hFG
  obtain ⟨h_step_hyp_4136, h_step_hyp_14902⟩ := convex_measure_exists_lem_508 (n := j + 1) D (prime_integral_eq_lem.2 hFG)
  have h_step_hyp_2370 : zmodZmodDef_196 D η l j E₁ E₂ = convexMeasureDef_818 D (j + 1) a (primeZmodZmodDef_4 E₁ E₂ v) ⊞₂ convexMeasureDef_818 D (j + 1) a
      (absZmodDef_26 E₁ E₂ v) :=
    hV.trans (matrix_linear_eq_lem_5434 v hU ha).symm
  have h_mem_hyp_500 : zmodZmodDef_196 D η l j E₁ E₂ ∈ h_step_hyp_4136 := h_step_hyp_2370 ▸ h_step_hyp_14902.flat.box _ (h_step_hyp_14902.convexMeasureDef_818 ha 0) _ (h_step_hyp_14902.convexMeasureDef_818 ha 1)
  have h_mem_hyp_3126 : wittSubspaceDef_1026 ∈ h_step_hyp_4136 := by
    rw [h_step_hyp_59538, ← matrix_linear_eq_lem_5434 v hU hc]; exact h_step_hyp_14902.flat.box _ (h_step_hyp_14902.convexMeasureDef_818 hc 0) _ (h_step_hyp_14902.convexMeasureDef_818 hc 1)
  set b : ℕ → ℝ → ℝ≥0 :=
    (fun i => if i = 0 then γ * (1 - convexMeasureDef_566 η l) else 0) + fun i => if i = j then γ * convexMeasureDef_566 η l
        else 0 with h_step_hyp_47810
  have hb : ∀ i, ConvexMeasureNs1140 p (b i) := fun i => ((convex_measure_eq_lem_7622 hγ).computable_eq_lem_50 _).add
      ((zmod_eq_zero_lem_48 hγ).computable_eq_lem_50 _)
  have hu : zmodDef_92 D η l j γ E₁ E₂ v = convexMeasureDef_818 D (j + 1) b (primeZmodZmodDef_4 E₁ E₂ v) :=
    convex_measure_eq_zero_of_zmod_lem_54 hU hγ v
  have hum : zmodDef_92 D η l j γ E₁ E₂ v ∈ h_step_hyp_4136 := hu ▸ h_step_hyp_14902.convexMeasureDef_818 hb 0
  have h_step_hyp_39862 : B.IsConvexMeasureLePred136 (fun ω α => ![primeZmodZmodDef_4 E₁ E₂ v, absZmodDef_26 E₁ E₂ v] α ω) := fun {ω ω'} h =>
    (ConvexMeasureFramesNs2.card_eq_lem_12 (matrix_linear_eq_lem_7986 E₁ E₂ v) ω ω').1 (h_step_hyp_20834 h)
  refine ⟨(polynomialRingsDef_1086 _ (ConvexMeasureConeNs2.on (h_step_hyp_14902.fix _ hum) h_step_hyp_39862)).2 (le_of_eq ?_), ?_⟩
  · rw [← hsum]
    exact h_step_hyp_14902.flat.add _ h_mem_hyp_500 _ h_mem_hyp_3126 _ hum
  have h_step_hyp_31044 : convexMeasureDef_818 D (j + 1) a (primeZmodZmodDef_4 E₁ E₂ v) ∈ h_step_hyp_4136 := h_step_hyp_14902.convexMeasureDef_818 ha 0
  have h_step_hyp_43108 : convexMeasureDef_818 D (j + 1) a (absZmodDef_26 E₁ E₂ v) ∈ h_step_hyp_4136 := h_step_hyp_14902.convexMeasureDef_818 ha 1
  rw [h_step_hyp_2370, h_step_hyp_14902.flat.add _ h_step_hyp_31044 _ h_step_hyp_43108 _ hum, hu]
  have hnb := convex_measure_eq_lem_2480 (D := D) (j := j + 1) hb
  rw [convex_measure_eq_zero_lem_192 h_step_hyp_13352 (hnb.coreArithmeticDef_824 _ hF) (Eqv.polynomial_rings_exists_lem hnb.eqv hF)
      (Eqv.polynomial_rings_exists_lem (convex_measure_eq_lem_2480 (D := D) (j := j + 1) ha).eqv hG),
    (sum_integral_mem_of_zmod_lem_6 hb ha 1 hF).2.2, add_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz : ∀ μ, b i μ * a i μ = 0 := fun μ => by
    by_cases h : i < j
    · have hij : i ≠ j := Nat.ne_of_lt h
      by_cases h0 : i = 0
      · subst h0
        rcases h_mem_hyp_3830 μ with e | e <;> simp [a, b, h, hij, e]
      · simp [a, b, h, hij, h0]
    · simp [a, h]
  simp [← NNReal.coe_mul, hz]

private theorem convex_measure_eq_lem_6100 (coreArithmeticDef_1500 : ConvexMeasureNs1122 p η l) (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) :
    norm_integral_eq_of_measurable_lem (zmodZmodDef_196 D η l j E₁ E₂) ^ 2 = 2 * (j * absDef_16 η) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := convex_measure_iff_lem_102.1 hU
  have hp3 : 3 ≤ p := le_trans (by norm_num) coreArithmeticDef_1500.val_fld_5902
  have hA : ConvexMeasureNs1140 p (convexMeasureDef_566 η l) := convex_measure_eq_lem_6614 η l
  have hr₁ : MatrixLinearNs1134 (zmodZmodDef p j ∘ E₁) := MatrixLinearNs1134.comp h₁ (inj_zmod_eq_lem_18 (Nat.le_succ j))
  have hr₂ : MatrixLinearNs1134 (zmodZmodDef p j ∘ E₂) := MatrixLinearNs1134.comp h₂ (inj_zmod_eq_lem_18 (Nat.le_succ j))
  have h_step_hyp_3440 : ∀ i : ℕ, ConvexMeasureNs1140 p ((fun _ : ℕ => convexMeasureDef_566 η l) i) := fun _ => hA
  have h_eq_hyp_8818 := convex_measure_eq_lem_2480 (D := D) (j := j) h_step_hyp_3440
  have hsq : ∀ {E : towerBound → ZMod (p ^ j)}, MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (convexMeasureDef_818 D j (fun _ => convexMeasureDef_566 η l) E) ^ 2 =
      j * absDef_16 η := by
    intro E hE
    rw [← convex_measure_eq_zero_lem_266, (sum_integral_mem_of_zmod_lem_6 h_step_hyp_3440 h_step_hyp_3440 1 hE).2.2, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ConvexMeasureNs90.convex_measure_eq_lem_2316 D hp3, ← (ConvexMeasureNs1122.integral_eq_lem_82 coreArithmeticDef_1500).1]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
    rcases convex_measure_eq_zero_lem_1098 η l μ with h | h <;> simp [h]
  have hip : tensorLiouvilleDef_126 (convexMeasureDef_818 D j (fun _ => convexMeasureDef_566 η l) (zmodZmodDef p j ∘ E₁))
      (convexMeasureDef_818 D j (fun _ => convexMeasureDef_566 η l) (zmodZmodDef p j ∘ E₂)) = 0 :=
    convex_measure_eq_zero_lem_192 (Indep.mono h₁₂ (CombinatoricsGraphNs104.convex_measure_exists_lem_434 E₁ (zmodZmodDef p j))
        (CombinatoricsGraphNs104.convex_measure_exists_lem_434 E₂ (zmodZmodDef p j)))
      (h_eq_hyp_8818.coreArithmeticDef_824 _ hr₁) (Eqv.polynomial_rings_exists_lem h_eq_hyp_8818.eqv hr₁) (Eqv.polynomial_rings_exists_lem h_eq_hyp_8818.eqv hr₂)
  show norm_integral_eq_of_measurable_lem (convexMeasureDef_818 D j (fun _ => convexMeasureDef_566 η l) (zmodZmodDef p j ∘ E₁) ⊞₂ convexMeasureDef_818 D j (fun _ => convexMeasureDef_566 η l)
      (zmodZmodDef p j ∘ E₂)) ^ 2 = _
  rw [convex_measure_le_lem_3988, hsq hr₁, hsq hr₂, hip]
  ring

private theorem convex_measure_prop_of_zmod_lem_314 (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {i : ℕ} (hi : i < j + 1)
    (v : OnePoint (ZMod p)) :
    MatrixLinearNs1134 (absZmodDef_14 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v) :=
  (convex_measure_iff_lem_102.1 (matrix_linear_prop_of_zmod_lem_22 (matrix_linear_eq_lem_556 hU hi) v).1).1

private theorem convex_measure_prop_of_zmod_lem_270 {e e' : towerBound → ZMod p} (v : OnePoint (ZMod p)) :
    IsConvexMeasureEqPred184 (absZmodDef_14 e e' v) (mvpoly_poly_eq_lem_28 e e') := by
  cases v with
  | infty => exact CombinatoricsGraphNs104.inj_eq_lem_156 e e'
  | coe s => exact CombinatoricsGraphNs104.convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 e e') fun x => x.1 + (s.val : ZMod p) * x.2

private theorem convex_measure_prop_lem_46 (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (hj : 0 < j) :
    Indep (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ E₁) (zmodZmodDef_58 p 0 ∘ E₂)) (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p j ∘ E₁) (zmodZmodDef_58 p j ∘ E₂)) := by
  have h := combinatorics_graph_lt_lem_636 (prime_integral_eq_lem.2 hU)
  exact core_arithmetic_eq_of_zmod_lem_44 h (fun a => (a.2 : ℕ) = 0)
      (fun _ _ hω => Prod.ext (hω (0, 0) rfl) (hω (1, 0) rfl))
    fun _ _ hω => Prod.ext (hω (0, ⟨j, by omega⟩) (by simp; omega))
      (hω (1, ⟨j, by omega⟩) (by simp; omega))

private theorem abs_eq_zero_lem_138 (μ : ℝ) : (γ * (1 - convexMeasureDef_566 η l)) μ * (γ * convexMeasureDef_566 η l) μ = 0 := by
  rcases convex_measure_eq_zero_lem_1098 η l μ with h | h <;> simp [h]

private theorem abs_lt_lem_298 : γ * (1 - convexMeasureDef_566 η l) + γ * convexMeasureDef_566 η l = γ := by
  funext μ
  rcases convex_measure_eq_zero_lem_1098 η l μ with h | h <;> simp [h]

omit [ConvexMeasureNs210.IsDense W] in
private theorem matrix_linear_prop_lem_314 {n n' : W.M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') {σ : Type} (t : Finset σ)
    (u : σ → W.M.F)
    (hu : ∀ i ∈ t, FilteredRingGrading.WittSubspacePointsNs4 n n' (u i)) : FilteredRingGrading.WittSubspacePointsNs4 n n' (core_arithmetic_prop_lem_1546 t u) := by
  simp only [← Finset.mem_toList] at hu; unfold core_arithmetic_prop_lem_1546; generalize t.toList = L at hu
  induction L with
  | nil => exact (h.polynomial_rings_iff_lem_330 0).2 (by simp)
  | cons a L ih => exact h.convex_measure_eq_lem_6714 (hu a (by simp)) (ih fun i hi => hu i (by simp [hi]))

private theorem convex_measure_eq_lem_6748 {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) : Indep Z fun _ : towerBound => () :=
  ⟨IsConvexMeasureExistsPred82, Loc.comp IsConvexMeasureExistsPred82 fun _ => (), fun c z => by
    rw [CombinatoricsGraphNs104.convex_measure_eq_lem_1278 (fun _ => Subsingleton.elim _ _ : ∀ _ : towerBound, () = z), mul_one]
    simp⟩

private theorem convex_measure_exists_lem_318 (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (hγ : ConvexMeasureNs1140 p γ) :
    ∃ h_step_hyp_16826, FilteredRingGrading.ConvexMeasureShiftNs (zmodDef_30 W (j + 1) ![E₁, E₂]) h_step_hyp_16826 ∧
      (∀ x, ConvexMeasureConeNs18 x → FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W (j + 1) ![E₁, E₂]) h_step_hyp_16826 x ∧ tensorLiouvilleDef_126
          (zmodDef_30 W (j + 1) ![E₁, E₂]) x = 0) ∧
      ∀ v, FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W (j + 1) ![E₁, E₂]) h_step_hyp_16826 (zmodDef_232 D η l j ϱ γ E₁ E₂ v) := by
  have polynomial_rings_le_lem_644 : MatrixLinearNs1134 fun ω α => ![E₁, E₂] α ω := prime_integral_eq_lem.2 hU
  obtain ⟨B, hB, -⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 polynomial_rings_le_lem_644 (convex_measure_eq_lem_6748 polynomial_rings_le_lem_644.1)
  obtain ⟨h_step_hyp_16826, h_eq_hyp_3362, ⟨h_step_hyp_39138, hXB⟩, ⟨h_step_hyp_3626, h_step_hyp_28192⟩, -, h_step_hyp_27402⟩ := convex_measure_exists_lem_414 (W := W) polynomial_rings_le_lem_644 hB
  refine ⟨h_step_hyp_16826, h_eq_hyp_3362, fun x hx => ?_, fun v => ?_⟩
  · obtain ⟨h1, h2, -⟩ := convex_measure_eq_zero_lem_154 h_eq_hyp_3362 ⟨h_step_hyp_39138, WittSubspaceNs122.ArtinGaloisNs2186.convex_measure_eq_lem_4508 hXB⟩ ⟨h_step_hyp_3626, WittSubspaceNs122.ArtinGaloisNs2186.convex_measure_eq_lem_4508 h_step_hyp_28192⟩ hx
    exact ⟨h1, h2⟩
  have coreArithmeticDef_2378 : ∀ i, IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂))
      (fun ω α => zmodZmodDef_58 p i (![E₁, E₂] α ω)) :=
    fun i _ _ e => Prod.ext (congrFun e 0) (congrFun e 1)
  have h_lt_hyp_384 : ∀ i < j + 1, ∀ x : W.M.F, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂)) x →
      FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W (j + 1) ![E₁, E₂]) h_step_hyp_16826 x := fun i hi x hx =>
    h_step_hyp_27402 i hi x (ConvexMeasureConeNs2.mono hx (coreArithmeticDef_2378 i))
  unfold zmodDef_232 convexMeasureDef_818
  refine h_eq_hyp_3362.convex_measure_eq_lem_6714 (matrix_linear_prop_lem_314 h_eq_hyp_3362 _ _ fun i hi => ?_) (matrix_linear_prop_lem_314 h_eq_hyp_3362 _ _ fun i hi => ?_)
  · have hi' := Finset.mem_range.1 hi
    rw [matrix_linear_eq_lem_1040 E₁ E₂ v hi']
    exact h_lt_hyp_384 i hi' _ (matrix_linear_eq_of_zmod_lem_78 D (matrix_linear_eq_lem_556 hU hi') (convex_measure_eq_lem_7244 hγ i) v)
  · have hi' := Finset.mem_range.1 hi
    obtain ⟨h1, h2, -⟩ := convex_measure_iff_lem_102.1 (matrix_linear_eq_lem_556 hU hi')
    have hP := convex_measure_eq_lem_7244 (p := p) (η := η) (l := l) (j := j) (ϱ := ϱ) (ConvexMeasureNs1140.const 0) i
    rw [matrix_linear_lt_lem_170 E₁ E₂ v i]
    rcases v with _ | v
    exacts [h_lt_hyp_384 i hi' _ (ConvexMeasureConeNs2.mono (Eqv.polynomial_rings_exists_lem (D.eqv _ hP) h1) fun _ _ e => congrArg Prod.fst e),
      h_lt_hyp_384 i hi' _ (ConvexMeasureConeNs2.mono (Eqv.polynomial_rings_exists_lem (D.eqv _ hP) h2) fun _ _ e => congrArg Prod.snd e)]

end ConvexMeasureNs1646

variable {j : ℕ} {E₁ E₂ : towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))

include hE

open ConvexMeasureNs1646 in
theorem card_integral_le_of_zmod_lem_2 (h : ConvexMeasureNs1122 p η l) {ϱ : ℝ≥0} {γ} (hγ : ConvexMeasureNs1140 p γ) {q y : ConvexMeasureNs1340 W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (euclid_norm_eq_lem_8 : ∀ L, MatrixLinearNs1134 L → MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) L) (q L) (matrix_linear_le_lem_12 D η l j ϱ γ L))
    (ny : ∀ L, MatrixLinearNs1134 L → MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) L) (y L) (matrix_linear_le_lem_12 D η l j ϱ 0 L))
        (C : Finset (OnePoint (ZMod p))) (s) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p C (convexMeasureDef_462 q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * absDef_16 η) + ∫ μ, (integrable_lin_indep_eq_zero_of_zmod_lem C).choose μ (γ μ) ∂zmodDef_38 p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * absDef_16 η) + ∫ μ, (integrable_lin_indep_eq_zero_of_zmod_lem C).choose μ (γ μ) ∂zmodDef_38 p ≤
        norm_integral_eq_of_measurable_lem (zmodDef_6 p C (convexMeasureDef_462 q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      MatrixLinearExpansionNs (zmodDef_30 W (j + 1) ![E₁, E₂]) (zmodDef_6 p C (convexMeasureDef_462 q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • zmodZmodDef_196 D η l j E₁ E₂ ⊞₂ zmodDef_230 D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, ConvexMeasureConeNs14 (zmodDef_6 p C (convexMeasureDef_462 q y E₁ E₂) s ⊞₂ t • zmodDef_30 W (j + 1) ![E₁, E₂])) := by
  have h1 := convex_measure_eq_lem_7622 (η := η) (l := l) hγ
  have h2 := zmod_eq_zero_lem_48 (η := η) (l := l) hγ
  obtain ⟨h_step_hyp_16826, h_eq_hyp_3362, hinv, h_witt_le_hyp⟩ := convex_measure_exists_lem_318 (D := D) (η := η) (l := l) (ϱ := ϱ) hE hγ
  have hc := card_le_of_zmod_lem_24 h_eq_hyp_3362 C (fun v _ => h_witt_le_hyp v) (fun v _ =>
    let ⟨val_fld_5668, hL2, _⟩ := convex_measure_iff_lem_102.1 (matrix_linear_prop_of_zmod_lem_22 hE v).1
    matrix_linear_prop_lem_2094 v hE (le_trans (by norm_num) h.val_fld_5902) (convex_measure_eq_lem_7244 hγ)
        (convex_measure_eq_lem_7244 (ConvexMeasureNs1140.const 0))
      (Eqv.polynomial_rings_exists_lem hq val_fld_5668) (Eqv.polynomial_rings_exists_lem hy hL2) (euclid_norm_eq_lem_8 _ val_fld_5668) (ny _ hL2)) s
  obtain ⟨n', h_step_hyp_36662, -, h_step_hyp_13784, hV⟩ := convex_measure_exists_lem_390 (D := D) (η := η) (l := l) (γ := γ) hE hγ
  have h_step_hyp_3440 : zmodDef_6 p C (zmodDef_92 D η l j γ E₁ E₂) s = zmodDef_230 D η l j γ C E₁ E₂ s := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have e : zmodDef_92 D η l 0 γ E₁ E₂ = fun v =>
          D.zmod_eq_of_measurable_lem_2 (γ * (1 - convexMeasureDef_566 η l) + γ * convexMeasureDef_566 η l) (absZmodDef_14 (zmodZmodDef_58 p 0 ∘ E₁) (zmodZmodDef_58 p 0 ∘ E₂) v) := by
        funext v
        rw [ConvexMeasureNs90.add D h1 h2 (convex_measure_prop_of_zmod_lem_314 hE (by omega) v)]
        rfl
      rw [e, zmodDef_230]
      exact matrix_linear_eq_lem_6548 D (matrix_linear_eq_lem_556 hE (by omega)) h1 C s h2 (abs_eq_zero_lem_138)
    · exact ConvexMeasureNs90.convex_measure_eq_of_zmod_lem_48 D (matrix_linear_eq_lem_556 hE (by omega))
        (convex_measure_prop_lem_46 hE hj) h1 C _ (fun v _ => ConvexMeasureConeNs2.mono
          (Eqv.polynomial_rings_exists_lem (D.eqv _ h2) (convex_measure_prop_of_zmod_lem_314 hE (by omega) v)) (convex_measure_prop_of_zmod_lem_270 v)) s
  have h_step_hyp_7706 : zmodDef_6 p C (zmodDef_232 D η l j ϱ γ E₁ E₂) s =
      zmodDef_230 D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • zmodZmodDef_196 D η l j E₁ E₂ := by
    rw [convex_measure_eq_lem_7684 (fun v _ => (convex_measure_eq_of_zmod_lem_482 hE hγ v).trans (convex_measure_eq_lem_5090 _ _)),
      core_arithmetic_mem_lem_646 h_step_hyp_36662 (fun v _ => (hV v).1) ϱ s, h_step_hyp_3440]
  have h_step_hyp_25548 : FilteredRingGrading.WittSubspacePointsNs4 (zmodZmodDef_196 D η l j E₁ E₂) n' (zmodDef_230 D η l j γ C E₁ E₂ s) :=
    h_step_hyp_3440 ▸ card_eq_lem_32 h_step_hyp_36662 (fun v _ => (hV v).1) s
  have h_step_hyp_14478 : tensorLiouvilleDef_126 (zmodZmodDef_196 D η l j E₁ E₂) (zmodDef_230 D η l j γ C E₁ E₂ s) = 0 := by
    rw [← h_step_hyp_3440, sum_mem_lem_1044 h_step_hyp_36662 (fun v _ => (hV v).1) s]
    exact Finset.sum_eq_zero fun v _ => by rw [convex_measure_eq_lem_500]; exact (hV v).2
  have h_norm_hyp_100 : norm_integral_eq_of_measurable_lem (zmodDef_230 D η l j γ C E₁ E₂ s) ^ 2 =
      ∫ μ, (integrable_lin_indep_eq_zero_of_zmod_lem C).choose μ (γ μ) ∂zmodDef_38 p := by
    have hm := ConvexMeasureNs90.convex_measure_eq_lem_2316 D (by have := h.val_fld_5902; omega)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [zmodDef_230, ← matrix_linear_eq_lem_6548 D (matrix_linear_eq_lem_556 hE (by omega)) h1 C s h2 (abs_eq_zero_lem_138),
        abs_lt_lem_298, integral_eq_lem_434 D (matrix_linear_eq_lem_556 hE (by omega)) hγ C s, hm]
    · rw [zmodDef_230, convex_measure_le_lem_3988, convex_measure_eq_zero_lem_192 (convex_measure_prop_lem_46 hE hj)
        (matrix_linear_eq_lem_8998 D (matrix_linear_eq_lem_556 hE (by omega)) h1 C s)
            (matrix_linear_eq_lem_13894 D (matrix_linear_eq_lem_556 hE (by omega)) h1 C s)
        (matrix_linear_eq_lem_13894 D (matrix_linear_eq_lem_556 hE (by omega)) h2 C s), integral_eq_lem_434 D
            (matrix_linear_eq_lem_556 hE (by omega)) h1 C s,
        integral_eq_lem_434 D (matrix_linear_eq_lem_556 hE (by omega)) h2 C s, hm]
      obtain ⟨h_ne_zero_hyp_604, hQi, -⟩ := (integrable_lin_indep_eq_zero_of_zmod_lem C).choose_spec
      have hfin : MeasureTheory.IsFiniteMeasure (zmodDef_38 p) := hm ▸ ConvexMeasureNs90.convex_measure_eq_zero_lem_1038 D
      have hsupp : zmodDef_38 p (Set.Ico 1 (p : ℝ))ᶜ = 0 := hm ▸ ConvexMeasureNs90.convex_measure_eq_zero_lem_168 D
      rw [mul_zero, add_zero, ← MeasureTheory.integral_add (hQi _ h1 _ hfin hsupp)
          (hQi _ h2 _ hfin hsupp)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
      rcases convex_measure_eq_zero_lem_1098 η l μ with h | h <;> simp [h, h_ne_zero_hyp_604]
  have hnorm : norm_integral_eq_of_measurable_lem (zmodDef_6 p C (zmodDef_232 D η l j ϱ γ E₁ E₂) s) ^ 2 =
      2 * ((C.card : ℝ) * ϱ) ^ 2 * (j * absDef_16 η) +
        ∫ μ, (integrable_lin_indep_eq_zero_of_zmod_lem C).choose μ (γ μ) ∂zmodDef_38 p := by
    rw [h_step_hyp_7706, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, h_norm_hyp_100,
      convex_measure_eq_lem_5064, convex_measure_eq_lem_500, h_step_hyp_14478, mul_pow, convex_measure_eq_lem_6100 h hE]
    push_cast; ring
  have h_step_hyp_26676 : ConvexMeasureConeNs14 (zmodDef_230 D η l j γ C E₁ E₂ s) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [zmodDef_230, ← matrix_linear_eq_lem_6548 D (matrix_linear_eq_lem_556 hE (by omega)) h1 C s h2 (abs_eq_zero_lem_138),
        abs_lt_lem_298]
      exact matrix_linear_eq_lem_8998 D (matrix_linear_eq_lem_556 hE (by omega)) hγ C s
    · exact (convex_measure_eq_lem_350 (convex_measure_prop_lem_46 hE hj) (matrix_linear_eq_lem_8998 D (matrix_linear_eq_lem_556 hE (by omega)) h1 C s)
        (matrix_linear_eq_lem_13894 D (matrix_linear_eq_lem_556 hE (by omega)) h1 C s)
            (matrix_linear_eq_lem_13894 D (matrix_linear_eq_lem_556 hE (by omega)) h2 C s)).2
        (matrix_linear_eq_lem_8998 D (matrix_linear_eq_lem_556 hE (by omega)) h2 C s)
  have h_step_hyp_27042 : ConvexMeasureConeNs14 (zmodDef_6 p C (zmodDef_232 D η l j ϱ γ E₁ E₂) s) := by
    intro x hx
    rw [h_step_hyp_7706, convex_measure_eq_lem_500, PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureShiftNs.core_arithmetic_eq_lem_10374 h_step_hyp_36662 h_step_hyp_25548 (h_step_hyp_13784 x hx).1, convex_measure_eq_lem_500 x
        (zmodZmodDef_196 D η l j E₁ E₂),
      (h_step_hyp_13784 x hx).2, mul_zero, add_zero, convex_measure_eq_lem_500]
    exact h_step_hyp_26676 x hx
  refine ⟨?_, fun heq h3 hs => ?_⟩
  · exact hnorm ▸ pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) hc.1 2
  · rw [← hnorm] at heq
    have hn := hc.2 (le_of_pow_le_pow_left₀ two_ne_zero (convex_measure_eq_zero_lem_728 _) heq) h3 hs
    exact ⟨by rw [h_step_hyp_7706, convex_measure_eq_lem_5090] at hn; exact hn, MatrixLinearExpansionNs.coreArithmeticDef_824 h_eq_hyp_3362
        (card_eq_lem_32 h_eq_hyp_3362 (fun v _ => h_witt_le_hyp v) s) hn h_step_hyp_27042 hinv⟩

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370

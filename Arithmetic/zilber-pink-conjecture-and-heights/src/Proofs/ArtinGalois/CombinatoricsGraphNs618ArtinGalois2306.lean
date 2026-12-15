module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois442
public import Proofs.ArtinGalois.CombinatoricsGraphNs618InjProdExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisDisjoint
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart64
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspaceLePart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart3
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {sumDef_204 : κ → ℕ} [∀ α, NeZero (sumDef_204 α)] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364]

namespace ArtinGaloisNs2172
variable (D : ArtinGaloisNs2172 w c c₁ k κ sumDef_204 matrix_linear_exists_lem_1364) {X : κ × Fin D.N → towerBound → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364}

open Classical in
theorem artin_galois_prop_lem_2306 (hX : MatrixLinearNs1134 fun o i => X i o) {mvpolyPolyDef_1426 core_arithmetic_lt_lem_170 ŷ MatrixLinearNs1282 : w.W.M.F} {witt_fld : Type} [Fintype witt_fld] {Z : towerBound → witt_fld}
    {R B B₁ B₂ δ κ' ρ E E₀ U₁ U₂ : ℝ}
    (hyA : w.IsRat mvpolyPolyDef_1426 R B) (h_mem_hyp_1420 : w.IsRat core_arithmetic_lt_lem_170 R B) (h_mem_hyp_3324 : w.logSumDef_14 (D.ν X) mvpolyPolyDef_1426 ≤ U₁) (h_step_hyp_6948 : w.logSumDef_14 (D.ν X) core_arithmetic_lt_lem_170 ≤ U₂)
    (h_sum_le_hyp_20 : dist mvpolyPolyDef_1426 (w.IsZmodEqPred2 (fun i : κ × Fin D.N => D.prop_fld_1008 i.1) (fun i o => IsZmodZmodLePred (sumDef_204 i.1) (X i o))) ≤ E)
    (h_step_hyp_38314 : dist core_arithmetic_lt_lem_170 (w.IsZmodEqPred2 (fun i : κ × Fin D.N => D.JB i.1) X) ≤ E)
    (hΦ₁ : w.ConvexMeasureNs14 (IsMvpolyPolyIdealEqZeroPred12 w.W fun o i => zmodDef_248 (sumDef_204 i.1) (D.v' i.1) (X i o)) R B₁ δ)
    (hΦ₂ : w.ConvexMeasureNs14 (IsMvpolyPolyIdealEqZeroPred12 w.W fun o i => zmodDef_24 w.m0 (D.M i.1) D.v₁ (sumDef_204 i.1) (X i o)) R B₁ δ)
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun o => ((fun i => X i o), Z o))
    (h_step_hyp_31314 : ConvexMeasureConeNs14 ŷ ∧ ŷ.integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 (fun o i => X i o) ŷ) (h_step_hyp_40588 : dist (D.artinGaloisDef_442 X) ŷ ≤ E₀)
    (hS : ConvexMeasureConeNs14 MatrixLinearNs1282 ∧ MatrixLinearNs1282.integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 Z MatrixLinearNs1282)
    (h_sum_hyp_320 : ∃ S₁ : w.W.M.F, w.IsRat S₁ (22 * R + 56) (2 * B + 2 * B₁ + 100 * w.artinGaloisDef_1328 * R * Real.log (100 * R / δ)) ∧
      IsConvexMeasureExistsPred128 S₁ ∧ dist S₁ MatrixLinearNs1282 ≤ κ')
    (hFa : ∃ f : w.W.M.F, w.IsRat f (22 * R + 56) B₂ ∧ IsConvexMeasureExistsPred128 f ∧ dist f (ρ.toNNReal • D.IsCoeffExistsPred14 X) ≤ κ')
    (hcap : ∀ p ∈ D.Ps, (w.norm_iff_lem p).b (ŷ ⊞₂ MatrixLinearNs1282) ((D.ν X).n p) ≤
      ∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + Real.log (Nat.card (D.CoreArithmeticNs706 i.1)) + 3 * D.g.η) +
        200 * D.sc.n * Real.log (D.g.β * D.val_fld_3164.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
      D.g.β / D.val_fld_3164.T)
    (hip : tensorLiouvilleDef_126 (ŷ ⊞₂ MatrixLinearNs1282) (D.IsCoeffExistsPred14 X) ≤ ∑ i : κ × Fin D.N, Real.log (Nat.card (D.CoreArithmeticNs706 i.1)) +
      Fintype.card κ * D.N / D.val_fld_3164.T)
    (h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (ŷ ⊞₂ MatrixLinearNs1282) ^ 2 ≤ D.val_fld_3164.T ^ 9)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκ : 0 < κ')
    (h_le_hyp_2576 : κ' ≤ 1) (hρ : 0 < ρ) (hE : 0 ≤ E) (h_le_hyp_2456 : 0 ≤ E₀) :
    let R' := 22 * R + 56
    let B' := 2 * B + 2 * B₁ + 100 * w.artinGaloisDef_1328 * R * Real.log (100 * R / δ)
    let absDef_436 := w.logSumDef_12 (D.ν X)
    0 ≤ U₁ + U₂ + 2 * B₁ + B₂ + 100 * w.artinGaloisDef_1328 * R * Real.log (100 * R / δ) + 30 * δ * absDef_436 +
      ∑ p ∈ D.Ps, w.galoisLogCardDef p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) +
        200 * D.sc.n * Real.log (D.g.β * D.val_fld_3164.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.val_fld_3164.T) +
      ∑ p ∈ D.P₂, w.galoisLogCardDef p * (D.a₂ * (Fintype.card κ * D.N / D.val_fld_3164.T + D.val_fld_3164.T ^ 9 / (2 * ρ))) +
      100 * w.artinGaloisDef_1328 ^ 3 * R' * Real.log (100 * w.artinGaloisDef_1328 * R' * (B' + B₂ + 3) / κ') ^ 2 +
      10 * w.artinGaloisDef_1328 * (2 * E + 30 * δ + E₀ + κ') * absDef_436 := by
  dsimp only
  have h_poly_hyp_12 : Loc (fun o (i : κ × Fin D.N) => X i o) := hX.1
  have val_fld_454 : Indep (fun o (i : κ × Fin D.N) => X i o) Z := MatrixLinearNs1134.mvpoly_poly_val_le_lem IsConvexMeasureExistsPred82
  have h_step_hyp_27830 : (IsMvpolyPolyIdealEqZeroPred12 w.W fun o (i : κ × Fin D.N) => zmodDef_248 (sumDef_204 i.1) (D.v' i.1) (X i o)).integrable_integral_eq_of_tendsto_lem = 0 :=
    (w.W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 (h_poly_hyp_12.comp fun x (i : κ × Fin D.N) => zmodDef_248 (sumDef_204 i.1) (D.v' i.1) (x i)))).1
  have h_step_hyp_33222 : (IsMvpolyPolyIdealEqZeroPred12 w.W fun o (i : κ × Fin D.N) => zmodDef_24 w.m0 (D.M i.1) D.v₁ (sumDef_204 i.1) (X i o)).integrable_integral_eq_of_tendsto_lem = 0 :=
    (w.W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 (h_poly_hyp_12.comp fun x (i : κ × Fin D.N) => zmodDef_24 w.m0 (D.M i.1) D.v₁ (sumDef_204 i.1) (x i)))).1
  obtain ⟨y, hyR, h_step_hyp_37684, hyU⟩ := MatrixLinearNs1402.IsInjProdExistsPred w (D.ν X) hyA h_mem_hyp_1420 h_mem_hyp_3324 h_step_hyp_6948 h_sum_le_hyp_20 h_step_hyp_38314 h_step_hyp_27830 h_step_hyp_33222 hΦ₁ hΦ₂ hR hδ hδ1
  have h_le_hyp_14102 : dist y ŷ ≤ 2 * E + 30 * δ + E₀ := by
    have h1 : dist y (D.artinGaloisDef_442 X) ≤ 2 * E + 30 * δ := h_step_hyp_37684
    linarith [dist_triangle y (D.artinGaloisDef_442 X) ŷ]
  have prop_fld_2202 : 0 ≤ w.artinGaloisDef_1328 := by linarith [w.val_fld_6436.hundred]
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (100 * R / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ]; nlinarith)
  have hB' : 0 ≤ 2 * B + 2 * B₁ + 100 * w.artinGaloisDef_1328 * R * Real.log (100 * R / δ) := by
    have : 0 ≤ 100 * w.artinGaloisDef_1328 * R * Real.log (100 * R / δ) := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 100) prop_fld_2202) (by linarith : (0:ℝ) ≤ R)) diff_on_diff_exists_lem_8
      exact this
    linarith
  have hwt : ∀ p : CoreArithmeticNs226 L, 0 ≤ w.galoisLogCardDef p := fun p =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.prop.one_lt.le)) (Nat.cast_nonneg _)
  have ha₂ : 0 ≤ D.a₂ :=
    le_trans (div_nonneg D.g.val_fld_5168.le (by linarith [D.sc.artin_galois_le_lem_1846])) D.prop_fld_528
  have hsupp : (D.ν X).supp = D.Ps ∪ D.P₂ := artin_galois_mem_lem_232 _ _
  have hn : ∀ p ∈ (D.ν X).supp, (D.ν X).n p = (w.norm_iff_lem p).nu_2 (D.artinGaloisDef_1078 X p) := fun p hp =>
    artin_galois_eq_lem_8168 _ (hsupp ▸ hp)
  have hP₂ : ∀ p ∈ D.P₂, D.artinGaloisDef_1078 X p = D.a₂.toNNReal • D.IsCoeffExistsPred14 X := fun p hp => by
    have hp' : p ∉ D.Ps := Finset.disjoint_right.mp D.log_disjoint_sum_mem_lem hp
    simp only [ArtinGaloisNs2172.artinGaloisDef_1078, if_neg hp']
  obtain ⟨hF0, h_eq_hyp_7876, h_le_hyp_1532⟩ := D.artin_galois_eq_zero_lem_630 hX
  have hyf : IsConvexMeasureExistsPred128 y := Ext.ConvexMeasureReductionNs2.convex_measure_eq_lem_4508 hyR.fin
  have key := MatrixLinearNs1402.artin_galois_prop_of_disjoint_lem_2 w.toConvexMeasureReductionNs w.val_fld_6436 h_poly_hyp_12 val_fld_454.2.1 val_fld_454 (D.ν X) D.log_disjoint_sum_mem_lem hsupp (D.artinGaloisDef_1078 X) hn
    (fun p _ => ⟨D.artin_galois_eq_lem_5268 hX p, D.artin_galois_eq_zero_lem_746 hX p, D.artin_galois_eq_lem_4274 hX p⟩) hP₂ hF0 h_eq_hyp_7876 h_le_hyp_1532 le_rfl hyR hyf h_le_hyp_14102
    h_step_hyp_31314.1 h_step_hyp_31314.2.1 h_step_hyp_31314.2.2 hyU hS.1 hS.2.1 hS.2.2 h_sum_hyp_320 hFa (by linarith) hB' hB₂ (by linarith) hκ h_le_hyp_2576
    (Real.toNNReal_pos.mpr hρ)
  rw [Real.coe_toNNReal _ ha₂, Real.coe_toNNReal _ hρ.le] at key
  have h1 : ∑ p ∈ D.Ps, w.galoisLogCardDef p * (w.norm_iff_lem p).b (ŷ ⊞₂ MatrixLinearNs1282) ((D.ν X).n p) ≤
      ∑ p ∈ D.Ps, w.galoisLogCardDef p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) +
        Real.log (Nat.card (D.CoreArithmeticNs706 i.1)) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.val_fld_3164.T) *
        (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.val_fld_3164.T) :=
    Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hcap p hp) (hwt p)
  have h2 : ∑ p ∈ D.P₂, w.galoisLogCardDef p * (D.a₂ * (tensorLiouvilleDef_126 (ŷ ⊞₂ MatrixLinearNs1282) (D.IsCoeffExistsPred14 X) + norm_integral_eq_of_measurable_lem (ŷ ⊞₂ MatrixLinearNs1282) ^ 2 / (2 * ρ))) ≤
      ∑ p ∈ D.P₂, w.galoisLogCardDef p * (D.a₂ * ((∑ i : κ × Fin D.N, Real.log (Nat.card (D.CoreArithmeticNs706 i.1)) +
        Fintype.card κ * D.N / D.val_fld_3164.T) + D.val_fld_3164.T ^ 9 / (2 * ρ))) := by
    refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ha₂) (hwt p)
    have := div_le_div_of_nonneg_right h_step_hyp_16176 (by positivity : (0:ℝ) ≤ 2 * ρ)
    linarith
  have h3 := D.log_card_le_of_sum_lem hX
  have h4 : ∑ p ∈ D.Ps ∪ D.P₂, w.galoisLogCardDef p * ∑ i : κ × Fin D.N, D.artinGaloisDef_678 i.1 p * Real.log (Nat.card (D.CoreArithmeticNs706 i.1)) =
      ∑ p ∈ D.Ps, w.galoisLogCardDef p * ∑ i : κ × Fin D.N, D.s i.1 p * Real.log (Nat.card (D.CoreArithmeticNs706 i.1)) +
      ∑ p ∈ D.P₂, w.galoisLogCardDef p * (D.a₂ * ∑ i : κ × Fin D.N, Real.log (Nat.card (D.CoreArithmeticNs706 i.1))) := by
    rw [Finset.sum_union D.log_disjoint_sum_mem_lem]
    congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      simp only [ArtinGaloisNs2172.artinGaloisDef_678, if_pos hp]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p ∉ D.Ps := Finset.disjoint_right.mp D.log_disjoint_sum_mem_lem hp
      simp only [ArtinGaloisNs2172.artinGaloisDef_678, if_neg hp', if_pos hp, Finset.mul_sum]
  have h5 : ∑ p ∈ D.Ps, w.galoisLogCardDef p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) +
        Real.log (Nat.card (D.CoreArithmeticNs706 i.1)) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.val_fld_3164.T) *
        (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.val_fld_3164.T) =
      ∑ p ∈ D.Ps, w.galoisLogCardDef p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) +
        200 * D.sc.n * Real.log (D.g.β * D.val_fld_3164.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.val_fld_3164.T) +
      ∑ p ∈ D.Ps, w.galoisLogCardDef p * ∑ i : κ × Fin D.N, D.s i.1 p * Real.log (Nat.card (D.CoreArithmeticNs706 i.1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_add]
    congr 1
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have core_arithmetic_eq_lem_23628 : ∑ p ∈ D.P₂, w.galoisLogCardDef p * (D.a₂ * ((∑ i : κ × Fin D.N, Real.log (Nat.card (D.CoreArithmeticNs706 i.1)) +
        Fintype.card κ * D.N / D.val_fld_3164.T) + D.val_fld_3164.T ^ 9 / (2 * ρ))) =
      ∑ p ∈ D.P₂, w.galoisLogCardDef p * (D.a₂ * (Fintype.card κ * D.N / D.val_fld_3164.T + D.val_fld_3164.T ^ 9 / (2 * ρ))) +
      ∑ p ∈ D.P₂, w.galoisLogCardDef p * (D.a₂ * ∑ i : κ × Fin D.N, Real.log (Nat.card (D.CoreArithmeticNs706 i.1))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  linarith [key, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628]

end ArtinGaloisNs2172
end AnalyticZeroFree.Field.Quantitative

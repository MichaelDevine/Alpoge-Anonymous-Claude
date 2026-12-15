module

public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.CoreArithmetic.ArtinGaloisNs38CoreArithmetic1914
public import Proofs.CoreArithmetic.ConvexMeasureNs416CoreArithmeticEq
public import Proofs.CombinatoricsGraph.ConvexMeasureNs416CombinatoricsGraphZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs416ConvexMeasureZmod

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188


variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

open Classical in
theorem core_arithmetic_prop_of_zmod_lem_70 (S : WittSubspaceNs1120 D) (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p) {𝔅 : Type}
    [Fintype 𝔅] [DecidableEq 𝔅] {Z : towerBound → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {a : ℝ≥0} (ha : 0 < a)
    (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, AnalyticZeroFree.ConvexMeasureNs1910 n (b β)) (hc : ∀ β, AnalyticZeroFree.ConvexMeasureNs1910 n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ matrix_linear_eq_lem_80 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (s : ℤ) :
    zmodDef_6 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
        (fun v => core_arithmetic_prop_lem_1546 Finset.univ fun β => zmodZmodDef_46 S n (a • coreArithmeticDef_1914 r (b β) (c β)) (fun ω => Z ω β) (zmodDef_388 v))
        (OnePoint.some (s : ZMod p)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun β => zmodZmodDef_46 S n ((3 * a) • zmodDef_240 r a (b β) (c β)) (fun ω => Z ω β) s := by
  haveI : Fact (1 < p) := ⟨by omega⟩
  have h1 : zmodDef_388 (OnePoint.some (1 : ZMod p)) = 1 := by
    show (((1 : ZMod p).val : ℕ) : ℤ) = 1
    rw [ZMod.val_one]
    rfl
  have h2 : zmodDef_388 (OnePoint.some (2 : ZMod p)) = 2 := by
    have : (2 : ZMod p).val = 2 := by
      rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    show (((2 : ZMod p).val : ℕ) : ℤ) = 2
    rw [this]
    rfl
  have h3 : zmodDef_388 (OnePoint.some (3 : ZMod p)) = 3 := by
    have : (3 : ZMod p).val = 3 := by
      rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    show (((3 : ZMod p).val : ℕ) : ℤ) = 3
    rw [this]
    rfl
  have hK : ∀ β i j μ, coreArithmeticDef_1914 r (b β) (c β) i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ :=
    fun _ _ _ _ => rfl
  have h_step_hyp_8816 : ∀ β i j μ, zmodDef_240 r a (b β) (c β) i j μ =
      c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho r i).toNNReal * b β j μ := fun _ _ _ _ => rfl
  have hN : norm_integral_eq_of_measurable_lem (zmodDef_6 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => core_arithmetic_prop_lem_1546 Finset.univ fun β => zmodZmodDef_46 S n (a • coreArithmeticDef_1914 r (b β) (c β)) (fun ω => Z ω β) (zmodDef_388 v))
      (OnePoint.some (s : ZMod p))) ^ 2 ≤ ∑ β, norm_integral_eq_of_measurable_lem (zmodZmodDef_46 S n ((3 * a) • zmodDef_240 r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 :=
    ConvexMeasureNs416.core_arithmetic_prop_of_zmod_lem_22 S hW hn hp hrp IsConvexMeasureExistsPred82 ha b c hb hc hb01 hbs hcb (fun β => coreArithmeticDef_1914 r (b β) (c β))
      (fun β => zmodDef_240 r a (b β) (c β)) hK h_step_hyp_8816 zmodDef_388 h1 h2 h3 s
  have hP : ∀ β, norm_integral_eq_of_measurable_lem (zmodZmodDef_46 S n ((3 * a) • zmodDef_240 r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ tensorLiouvilleDef_126 (zmodDef_6 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => core_arithmetic_prop_lem_1546 Finset.univ fun β => zmodZmodDef_46 S n (a • coreArithmeticDef_1914 r (b β) (c β)) (fun ω => Z ω β) (zmodDef_388 v))
      (OnePoint.some (s : ZMod p))) (zmodZmodDef_46 S n ((3 * a) • zmodDef_240 r a (b β) (c β)) (fun ω => Z ω β) s) := fun β =>
    ConvexMeasureNs416.combinatorics_graph_prop_of_zmod_lem_20 S hW hn hp hrp IsConvexMeasureExistsPred82 ha b c hb hc hb01 hbs hcb (fun β => coreArithmeticDef_1914 r (b β) (c β))
      (fun β => zmodDef_240 r a (b β) (c β)) hK h_step_hyp_8816 zmodDef_388 h1 h2 h3 s β
  have hB : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun β => zmodZmodDef_46 S n ((3 * a) • zmodDef_240 r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ ∑ β, norm_integral_eq_of_measurable_lem (zmodZmodDef_46 S n ((3 * a) • zmodDef_240 r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 :=
    ConvexMeasureNs416.convex_measure_prop_of_zmod_lem_116 S hW hn hp hrp IsConvexMeasureExistsPred82 ha b c hb hc hb01 hbs hcb (fun β => coreArithmeticDef_1914 r (b β) (c β))
      (fun β => zmodDef_240 r a (b β) (c β)) hK h_step_hyp_8816 s
  have hI : ∑ β, tensorLiouvilleDef_126 (zmodDef_6 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => core_arithmetic_prop_lem_1546 Finset.univ fun β => zmodZmodDef_46 S n (a • coreArithmeticDef_1914 r (b β) (c β)) (fun ω => Z ω β) (zmodDef_388 v))
      (OnePoint.some (s : ZMod p))) (zmodZmodDef_46 S n ((3 * a) • zmodDef_240 r a (b β) (c β)) (fun ω => Z ω β) s) ≤ tensorLiouvilleDef_126 (zmodDef_6 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => core_arithmetic_prop_lem_1546 Finset.univ fun β => zmodZmodDef_46 S n (a • coreArithmeticDef_1914 r (b β) (c β)) (fun ω => Z ω β) (zmodDef_388 v))
      (OnePoint.some (s : ZMod p))) (core_arithmetic_prop_lem_1546 Finset.univ fun β => zmodZmodDef_46 S n ((3 * a) • zmodDef_240 r a (b β) (c β)) (fun ω => Z ω β) s) :=
    PlacedTensorLiouville.MatrixLinearNs370.abs_sum_le_lem_160 _ Finset.univ _
  have hS : ∑ β, norm_integral_eq_of_measurable_lem (zmodZmodDef_46 S n ((3 * a) • zmodDef_240 r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ tensorLiouvilleDef_126 (zmodDef_6 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => core_arithmetic_prop_lem_1546 Finset.univ fun β => zmodZmodDef_46 S n (a • coreArithmeticDef_1914 r (b β) (c β)) (fun ω => Z ω β) (zmodDef_388 v))
      (OnePoint.some (s : ZMod p))) (core_arithmetic_prop_lem_1546 Finset.univ fun β => zmodZmodDef_46 S n ((3 * a) • zmodDef_240 r a (b β) (c β)) (fun ω => Z ω β) s) :=
    (Finset.sum_le_sum fun β _ => hP β).trans hI
  have hd : dist (zmodDef_6 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => core_arithmetic_prop_lem_1546 Finset.univ fun β => zmodZmodDef_46 S n (a • coreArithmeticDef_1914 r (b β) (c β)) (fun ω => Z ω β) (zmodDef_388 v))
      (OnePoint.some (s : ZMod p))) (core_arithmetic_prop_lem_1546 Finset.univ fun β => zmodZmodDef_46 S n ((3 * a) • zmodDef_240 r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ 0 := by
    rw [CoreArithmeticNs3666.abs_le_lem_16]
    linarith
  have h0 : dist (zmodDef_6 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => core_arithmetic_prop_lem_1546 Finset.univ fun β => zmodZmodDef_46 S n (a • coreArithmeticDef_1914 r (b β) (c β)) (fun ω => Z ω β) (zmodDef_388 v))
      (OnePoint.some (s : ZMod p))) (core_arithmetic_prop_lem_1546 Finset.univ fun β => zmodZmodDef_46 S n ((3 * a) • zmodDef_240 r a (b β) (c β)) (fun ω => Z ω β) s) = 0 :=
    le_antisymm (by nlinarith [dist_nonneg (x := zmodDef_6 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} (fun v => core_arithmetic_prop_lem_1546 Finset.univ fun β => zmodZmodDef_46 S n (a • coreArithmeticDef_1914 r (b β) (c β)) (fun ω => Z ω β) (zmodDef_388 v)) (OnePoint.some (s : ZMod p))) (y := core_arithmetic_prop_lem_1546 Finset.univ fun β => zmodZmodDef_46 S n ((3 * a) • zmodDef_240 r a (b β) (c β)) (fun ω => Z ω β) s)]) dist_nonneg
  exact dist_eq_zero.mp h0

end ArtinDedekindLSeries.ArtinGaloisNs38

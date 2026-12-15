import Proofs.CombinatoricsGraph.MatrixLinearNs110ProdMem338
import Proofs.CoreArithmetic.MatrixLinearNs110MvpolyPolyEq
import Proofs.CombinatoricsGraph.MatrixLinearNs110MvpolyPolyCoeff
import Proofs.ArtinGalois.MatrixLinearNs110PolynomialRingsIff
import Proofs.WittSubspace.MatrixLinearNs110CoreArithmeticLePart2
import Proofs.WittSubspace.MatrixLinearNs110CoreArithmeticLe
import Proofs.CombinatoricsGraph.MatrixLinearNs110CombinatoricsGraphLe
import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEq
import Proofs.PolynomialRings.MatrixLinearNs110InjProdExists
import Proofs.CombinatoricsGraph.MatrixLinearNs110InjProdExists
import Proofs.PolynomialRings.MatrixLinearNs110PolynomialRingsEqPart2
import Proofs.PolynomialRings.MatrixLinearNs110CoeffNatDeg
import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticLe
import Proofs.CoreArithmetic.MatrixLinearNs110DerivProdMem
import Proofs.ArtinGalois.MatrixLinearNs110IdealNormIdeal
import Proofs.WittSubspace.MatrixLinearNs110WittSubspaceIff
import Proofs.PolynomialRings.MatrixLinearNs110PolynomialRingsIff
import Proofs.WittSubspace.MatrixLinearNs110SumLeFin
import Proofs.ArtinGalois.MatrixLinearNs110LePrimeSpectrum
import Proofs.CoreArithmetic.CurvesWittSubspaceLe
import Proofs.PolynomialRings.CurvesMvpolyPolyCard
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart58
import Proofs.WittSubspace.PolynomialRingsNs966WittSubspaceNs38

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966

open NumberField Height Module Polynomial Arithmetic2.V.EffectiveForm
open MatrixLinearNs110

namespace CombinatoricsGraphNs240

theorem combinatorics_graph_le_lem_244 (d : ℕ) : (d : ℝ) + 1 ≤ convexMeasureDef_696 d := by
  unfold convexMeasureDef_696
  have h1 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  have h2 : 2 ^ d ≤ 2 ^ (d + 2) ^ 3 := Nat.pow_le_pow_right (by norm_num)
    ((Nat.le_add_right d 2).trans (Nat.le_self_pow (by norm_num) _))
  exact_mod_cast h1.trans h2

theorem core_arithmetic_ne_lem_180 (d : ℕ) : IsDiscrNormAbsNeZeroPred d ≤ (2 : ℝ) ^ (2 * d ^ 2) := by
  unfold IsDiscrNormAbsNeZeroPred
  have h : ∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ) ≤ ∏ _i : Fin d, (2 : ℝ) ^ d := by
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ (by norm_num) (by simp only [Fin.card_Ioi]; omega)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at h
  calc (∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (d * d)) ^ 2 := by
        gcongr
    _ = (2 : ℝ) ^ (2 * d ^ 2) := by rw [← pow_mul]; congr 1; ring

theorem combinatorics_graph_le_lem_2648 (d : ℕ) :
    IsDiscrNormAbsNeZeroPred d * ((d : ℝ) + 1) ^ (2 * d - 2) ≤ convexMeasureDef_696 d := by
  have hK := core_arithmetic_ne_lem_180 d
  have h1 : (d : ℝ) + 1 ≤ 2 ^ d := by
    have : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    exact_mod_cast this
  have hle : d * (2 * d - 2) ≤ 2 * d ^ 2 :=
    (Nat.mul_le_mul_left d (Nat.sub_le _ _)).trans (le_of_eq (by ring))
  have h2 : ((d : ℝ) + 1) ^ (2 * d - 2) ≤ (2 : ℝ) ^ (2 * d ^ 2) := by
    calc ((d : ℝ) + 1) ^ (2 * d - 2) ≤ ((2 : ℝ) ^ d) ^ (2 * d - 2) := by gcongr
      _ = (2 : ℝ) ^ (d * (2 * d - 2)) := by rw [pow_mul]
      _ ≤ (2 : ℝ) ^ (2 * d ^ 2) := pow_le_pow_right₀ (by norm_num) hle
  have h4 : 4 * d ^ 2 ≤ (d + 2) ^ 3 := by nlinarith [Nat.zero_le d, Nat.zero_le (d * d * d)]
  unfold convexMeasureDef_696
  calc IsDiscrNormAbsNeZeroPred d * ((d : ℝ) + 1) ^ (2 * d - 2)
      ≤ (2 : ℝ) ^ (2 * d ^ 2) * (2 : ℝ) ^ (2 * d ^ 2) :=
        mul_le_mul hK h2 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (4 * d ^ 2) := by rw [← pow_add]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (d + 2) ^ 3 := pow_le_pow_right₀ (by norm_num) h4

end CombinatoricsGraphNs240

theorem CombinatoricsGraphNs240 : IsCoreArithmeticLePred398 := by
  intro d f hf hd
  have hs1 := nat_deg_le_lem_2 f hf
  have hs0 : 0 ≤ size f := by linarith
  have hmm := combinatorics_graph_le_of_nat_deg_lem_2 f d hd
  have matrix_eq_lem_588 : (f.map (algebraMap ℤ ℂ)).mahlerMeasure ≤ convexMeasureDef_696 d * size f :=
    hmm.trans (mul_le_mul_of_nonneg_right (CombinatoricsGraphNs240.combinatorics_graph_le_lem_244 d) hs0)
  refine ⟨?_, fun z hz => (norm_le_lem_370 f hf z hz).trans matrix_eq_lem_588,
    fun α hα => ?_, fun x y => ?_⟩
  · obtain ⟨α, hα⟩ := nat_deg_prop_lem f
    have key := discr_norm_abs_le_lem CoreArithmeticNs1772 f hf α hα
    rw [← norm_abs_prod_eq_lem f α hα, hd] at key
    have hm0 : 0 ≤ (f.map (algebraMap ℤ ℂ)).mahlerMeasure := mahlerMeasure_nonneg _
    have hK : 0 ≤ IsDiscrNormAbsNeZeroPred d := by unfold IsDiscrNormAbsNeZeroPred; positivity
    have hp : (0 : ℝ) ≤ size f ^ (2 * d - 2) := by positivity
    calc |(f.discr : ℝ)| ≤ IsDiscrNormAbsNeZeroPred d *
          (f.map (algebraMap ℤ ℂ)).mahlerMeasure ^ (2 * d - 2) := key
      _ ≤ IsDiscrNormAbsNeZeroPred d * (((d : ℝ) + 1) * size f) ^ (2 * d - 2) := by gcongr
      _ = IsDiscrNormAbsNeZeroPred d * ((d : ℝ) + 1) ^ (2 * d - 2) * size f ^ (2 * d - 2) := by
          rw [mul_pow]; ring
      _ ≤ convexMeasureDef_696 d * size f ^ (2 * d - 2) :=
          mul_le_mul_of_nonneg_right (CombinatoricsGraphNs240.combinatorics_graph_le_lem_2648 d) hp
  · rw [← norm_abs_prod_eq_lem f α hα]
    exact matrix_eq_lem_588
  · refine (mvpoly_poly_abs_le_lem_24 f d x y).trans ?_
    have hm : 0 ≤ max |(x : ℝ)| |(y : ℝ)| ^ d := by positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (CombinatoricsGraphNs240.combinatorics_graph_le_lem_244 d) hs0) hm

end Arithmetic2.MilnorWood.PolynomialRingsNs966

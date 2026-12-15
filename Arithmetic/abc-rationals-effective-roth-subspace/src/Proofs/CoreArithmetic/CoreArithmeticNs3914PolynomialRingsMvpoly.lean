import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50Part3

open Filter
open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666
open Arithmetic2.ConvexMeasureBoxNs (ConvexMeasureSitesNs coeff_abs_eq_zero_lem coreArithmeticDef_1504)
open Arithmetic2.E.CoreArithmeticNs4020 (IsCoreArithmeticExistsPred474 MatrixLinearNs106 CoreArithmeticStruct144 IsCoreArithmeticExistsPred14)

namespace CoreArithmeticNs1286

variable [K : ConvexMeasureSitesNs] {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n : ℕ} {s : Sc} [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)]
  [ConvexMeasureBoxNs.AbelianHeightsNs314 ((10 : ℕ) : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 C]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_6 (num : CoreArithmeticNs4020.IsCoreArithmeticLePred426) (zero : CoreArithmeticNs4020.IsCoreArithmeticLePred92) (succ : CoreArithmeticNs4020.IsCoreArithmeticLePred458)
    (small : CoreArithmeticNs4020.IsAbsExistsPred244) (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n 10 s) (hA : d.IsLogLePred30 C) (adm : MatrixLinearNs106 n 6 s)
    (h_mem_hyp_212 : ∀ p, IsCoreArithmeticExistsPred474 (𝒮 p)) {j : ℕ} (hj : j ≤ n) (V : towerBound → ℤ) (hV : ArtinGaloisNs1154 s n 10 V)
    (sz : ∀ ω, |(V ω : ℝ)| ≤ s.matrix_linear_le_lem_4 n 10 (ex n j)) :
    ∃ y, IsRat d y (coeff_abs_eq_zero_lem s + 1) (s.lam ^ 256) ∧ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 (coreArithmeticDef_1504 s 6) (coreArithmeticDef_1504 s 6) y (fun p => (𝒮 p).T.G j) V := by
  have pos := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518 s adm.ok
  have e : ((s.idealNormIdealDiscrDef_2 : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have low : ∀ p, ∃ (D : ConvexMeasureNs90 (𝒮 p).W) (L : WittSubspaceNs138 D (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.idealNormIdealDiscrDef_2), ∀ j, (𝒮 p).T.G j = (L.G j).up n :=
    fun p => by rw [e]; exact h_mem_hyp_212 p
  choose D L link using low
  let T : CoreArithmeticStruct144 6 𝒮 := ⟨D, L, fun p => (tensor_liouville_exists_lem_56 (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → IsCoreArithmeticExistsPred14 d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  exact small T hA adm j hj (all j j le_rfl hj) V hV sz

end CoreArithmeticNs1286

theorem core_arithmetic_eq_lem_9506 : CoreArithmeticNs1286 := by
  intro num zero succ small K A d C n s _ _ _ 𝒮 hA adm h_mem_hyp_212 j hj z hz hz'
  have facts := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 ((Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_14 (n := n) hA (le_refl 10)).and
    ((Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3966 n (C₀ := 10) (by omega)).and ((Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2348 n (C₀ := 10) (by omega)).and
    ((Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2824 1 6 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (by have := adm.exponent; omega)).and
    (Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288.and (Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)))))))) s adm.ok
  obtain ⟨matrix_linear_mem_lem_1702, submoduleDef_50, ⟨hΔ, -, hbase⟩, hti, ⟨pos, -⟩, matrix_eq_zero_lem_168⟩ := facts
  have hL := exp_abs_le_lem_14 (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.ArtinGaloisStruct12 n 10 := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := 10) matrix_eq_zero_lem_168])) (one_le_pow₀ matrix_eq_zero_lem_168)) hbase
  have size : Real.exp z ≤ s.matrix_linear_le_lem_4 n 10 (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.CoreArithmeticNs2686 n 10) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.ArtinGaloisStruct12 n 10 : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.CoreArithmeticNs2686, Real.exp_log (by linarith)]
      _ ≤ (s.ArtinGaloisStruct12 n 10 : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := CoreArithmeticNs1286.polynomial_rings_prop_of_mvpoly_poly_lem_6 num zero succ small 𝒮 hA adm h_mem_hyp_212 hj _ (submoduleDef_50 z _ hz hL)
    fun ω => (exp_abs_le_lem_26 (by linarith) 0 ω).trans size
  exact matrix_linear_mem_lem_1702 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.convex_measure_le_lem_3974 j hj).eqv, (𝒮 p).T.convex_measure_prop_lem_922 j hj⟩) hz hL hy hl
    (by linarith [pos 6]) (by linarith)

end Arithmetic2.E.CoreArithmeticNs3914

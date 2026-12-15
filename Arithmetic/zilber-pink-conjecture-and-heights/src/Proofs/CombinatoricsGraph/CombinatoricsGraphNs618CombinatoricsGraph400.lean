module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticEqPart2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Matrix142

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

variable {A : MatrixLinearNs110} (P : Nat.Primes)

open Classical in
def combinatoricsGraphDef_400 (𝔟 : MatrixLinearNs1896 A.M) (y : A.M.F) (R : ℕ) (s : OnePoint (PrimeZmodPrimeStruct P)) : (A.res P).M.Sub (Fin (2 * R)) :=
  if s = OnePoint.infty then matrixDef_52 (A.primeDef_126 P y) R
  else ⨆ e, (coreArithmeticDef_2066 P 𝔟 e).map (matrixMatrixDef_86 (matrixDef_26 s) (2 * R) e)

theorem combinatorics_graph_le_lem_2690 (y : A.M.F) (R : ℕ) : A.red P (matrixDef_52 y R) = matrixDef_52 (A.primeDef_126 P y) R := by
  simp only [matrixDef_52, MatrixLinearNs110.witt_subspace_eq_lem_1636, MatrixLinearNs110.convex_measure_eq_lem_2754]

theorem combinatorics_graph_le_lem_1798 {𝔟 : MatrixLinearNs1896 A.M} (y : A.M.F) (R m : ℕ) (s : OnePoint (PrimeZmodPrimeStruct P)) :
    A.red P (𝔟.b m ⊓ (matrixDef_52 y R).tensorLiouvilleDef_10 (matrixMatrixDef_86 (matrixDef_26 (OnePoint.infty : OnePoint ℚ)) (2 * R) m)) ≤
      (combinatoricsGraphDef_400 P 𝔟 y R s).tensorLiouvilleDef_10 (matrixMatrixDef_86 (matrixDef_26 s) (2 * R) m) := by
  by_cases hs : s = OnePoint.infty
  · subst hs
    rw [core_arithmetic_eq_lem_8482, core_arithmetic_eq_lem_8482]
    unfold combinatoricsGraphDef_400
    rw [ite_eq_left rfl, ← combinatorics_graph_le_lem_2690]
    exact (MatrixLinearNs110.witt_subspace_le_of_matrix_lem_26 (P := P) (matrixDef_218 (2 * R) m) (𝔟.b m) (matrixDef_52 y R)).trans inf_le_right
  · unfold combinatoricsGraphDef_400
    rw [ite_eq_right hs]
    refine ((A.red P).monotone inf_le_left).trans ?_
    rw [← CoreArithmeticNs170.Sub.matrix_iff_lem_18]
    exact le_iSup (fun e => (coreArithmeticDef_2066 P 𝔟 e).map (matrixMatrixDef_86 (matrixDef_26 s) (2 * R) e)) m

theorem combinatorics_graph_prop_lem_122 {𝔟 : MatrixLinearNs1896 A.M} (h : 𝔟.ConvexMeasureNs128) (y : A.M.F) (R m : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (𝔟.b m ⊓ (matrixDef_52 y R).tensorLiouvilleDef_10 (matrixMatrixDef_86 (matrixDef_26 (OnePoint.infty : OnePoint ℚ)) (2 * R) m)) ≤
      ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((coreArithmeticDef_2102 P 𝔟).b m ⊓ ⨅ i : Fin (sumZmodDef_14 P).card,
        (combinatoricsGraphDef_400 P 𝔟 y R ((sumZmodDef_14 P).equivFin.symm i).1).tensorLiouvilleDef_10
          (matrixMatrixDef_86 (matrixDef_26 ((sumZmodDef_14 P).equivFin.symm i).1) (2 * R) m)) := by
  refine (A.convex_measure_eq_lem_6836 P _).symm.le.trans (ConvexMeasureNs826.core_arithmetic_le_lem_1328 ?_)
  exact le_inf (((A.red P).monotone inf_le_left).trans ((core_arithmetic_le_lem_3686 P h).2.2.2 m))
    (le_iInf fun i => combinatorics_graph_le_lem_1798 P y R m _)

theorem card_prop_of_sum_lem_4 {𝔟 : MatrixLinearNs1896 A.M} (h : 𝔟.ConvexMeasureNs128) (y : A.M.F) (R : ℕ) :
    ∑ i : Fin (sumZmodDef_14 P).card, ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((coreArithmeticDef_2102 P 𝔟).mvpoly_poly_ideal_eq_zero_lem_10
        (matrixDef_26 ((sumZmodDef_14 P).equivFin.symm i).1) (2 * R) ⊓ combinatoricsGraphDef_400 P 𝔟 y R ((sumZmodDef_14 P).equivFin.symm i).1) =
      (coreArithmeticDef_2102 P 𝔟).matrixDef_630 (matrixDef_26 OnePoint.infty) (A.primeDef_126 P y) R + R * 𝔟.artinGaloisDef_56 +
        ∑ v : ZMod P, (2 * R * 𝔟.artinGaloisDef_56 - nat_deg_exists_lem P 𝔟 v (2 * R)) := by
  rw [card_sum_mem_lem_10 (sumZmodDef_14 P) (fun s => ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M)
    ((coreArithmeticDef_2102 P 𝔟).mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 s) (2 * R) ⊓ combinatoricsGraphDef_400 P 𝔟 y R s)), zmod_prop_of_sum_lem_10]
  congr 1
  · unfold combinatoricsGraphDef_400
    rw [ite_eq_left rfl, MatrixLinearNs1896.matrixDef_630, (core_arithmetic_le_lem_3686 P h).2.1]
    ring
  · refine Finset.sum_congr rfl fun v _ => ?_
    unfold combinatoricsGraphDef_400
    rw [ite_eq_right (core_arithmetic_ne_of_zmod_lem P v)]
    change ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((coreArithmeticDef_2102 P 𝔟).mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 (zmodZmodDef_76 P v)) (2 * R) ⊓ zmodZmodDef_112 P 𝔟 v (2 * R)) = _
    rw [inf_eq_right.2 (convex_measure_le_of_zmod_lem_164 P h v (2 * R)), nat_deg_exists_lem]
    push_cast
    ring

theorem card_sum_zmod_le_lem_2 (R : ℕ) : ∑ _i : Fin (sumZmodDef_14 P).card, 2 * R = P * (2 * R) + 2 * R := by
  rw [card_sum_mem_lem_10 (sumZmodDef_14 P) (fun _ => 2 * R), zmod_prop_of_sum_lem_10, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul]
  ring

theorem zmod_le_of_sum_lem_6 {𝔟 : MatrixLinearNs1896 A.M} (h : 𝔟.ConvexMeasureNs128) (y : A.M.F) (R : ℕ) :
    𝔟.matrixDef_630 (matrixDef_26 OnePoint.infty) y R - 𝔟.matrix_linear_le_lem_12 + ∑ v : ZMod P, nat_deg_exists_lem P 𝔟 v (2 * R) ≤
      (coreArithmeticDef_2102 P 𝔟).matrixDef_630 (matrixDef_26 OnePoint.infty) (A.primeDef_126 P y) R - (coreArithmeticDef_2102 P 𝔟).matrix_linear_le_lem_12 := by
  obtain ⟨hfd, hrk, -, -⟩ := core_arithmetic_le_lem_3686 P h
  have h_det_ne_zero_hyp_14 : ∀ s : OnePoint ℚ, (matrixDef_26 s).det ≠ 0 := fun s => by rw [det_ne_zero_lem_108]; exact one_ne_zero
  have h_matrix_det_ne_zero_hyp_2 : ∀ s : OnePoint (PrimeZmodPrimeStruct P), (matrixDef_26 s).det ≠ 0 := fun s => by rw [det_ne_zero_lem_108]; exact one_ne_zero
  set PolynomialRingsNs1186 : ℕ → ℝ := fun m => ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (𝔟.b m ⊓ ⨅ _v : Fin 1,
    (matrixDef_52 y R).tensorLiouvilleDef_10 (matrixMatrixDef_86 (matrixDef_26 (OnePoint.infty : OnePoint ℚ)) (2 * R) m)) with val_fld_1424
  set MatrixLinearNs1124 : ℕ → ℝ := fun m => ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((coreArithmeticDef_2102 P 𝔟).b m ⊓ ⨅ i : Fin (sumZmodDef_14 P).card,
    (combinatoricsGraphDef_400 P 𝔟 y R ((sumZmodDef_14 P).equivFin.symm i).1).tensorLiouvilleDef_10
      (matrixMatrixDef_86 (matrixDef_26 ((sumZmodDef_14 P).equivFin.symm i).1) (2 * R) m)) with val_fld_2760
  have hQ := 𝔟.tendsto_eq_of_matrix_det_lem (k := 1) (fun _ => matrixDef_26 OnePoint.infty) (fun _ => h_det_ne_zero_hyp_14 _)
    (fun v w hvw => absurd (Subsingleton.elim v w) hvw) (fun _ => 2 * R) (fun _ => matrixDef_52 y R)
  have hK := (coreArithmeticDef_2102 P 𝔟).tendsto_eq_of_matrix_det_lem (fun i => matrixDef_26 ((sumZmodDef_14 P).equivFin.symm i).1) (fun _ => h_matrix_det_ne_zero_hyp_2 _)
    (PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_ne_lem_110 (sumZmodDef_14 P)) (fun _ => 2 * R)
    (fun i => combinatoricsGraphDef_400 P 𝔟 y R ((sumZmodDef_14 P).equivFin.symm i).1)
  have hS1 : ∑ _v : Fin 1, 2 * R = 2 * R := by simp
  have hQ' : Filter.Tendsto (fun e => PolynomialRingsNs1186 (e + 2 * R) - ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (𝔟.b e)) Filter.atTop
      (nhds (ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 OnePoint.infty) (2 * R) ⊓ matrixDef_52 y R))) := by
    have h1 : Filter.Tendsto (fun e => PolynomialRingsNs1186 (e + ∑ _v : Fin 1, 2 * R) - ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (𝔟.b e)) Filter.atTop
        (nhds (∑ _v : Fin 1, ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 OnePoint.infty) (2 * R) ⊓ matrixDef_52 y R))) := hQ
    rw [hS1, Fin.sum_univ_one] at h1
    exact h1
  set K' := P * (2 * R) with hK'
  have h_step_hyp_13734 : ∑ _i : Fin (sumZmodDef_14 P).card, 2 * R = K' + 2 * R := card_sum_zmod_le_lem_2 P R
  have hK2 : Filter.Tendsto (fun e => MatrixLinearNs1124 (e + (K' + 2 * R)) - ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((coreArithmeticDef_2102 P 𝔟).b e))
      Filter.atTop (nhds ((coreArithmeticDef_2102 P 𝔟).matrixDef_630 (matrixDef_26 OnePoint.infty) (A.primeDef_126 P y) R + R * 𝔟.artinGaloisDef_56 +
        ∑ v : ZMod P, (2 * R * 𝔟.artinGaloisDef_56 - nat_deg_exists_lem P 𝔟 v (2 * R)))) := by
    have h2 : Filter.Tendsto (fun e => MatrixLinearNs1124 (e + ∑ _i : Fin (sumZmodDef_14 P).card, 2 * R) -
        ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((coreArithmeticDef_2102 P 𝔟).b e)) Filter.atTop
        (nhds (∑ i : Fin (sumZmodDef_14 P).card, ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((coreArithmeticDef_2102 P 𝔟).mvpoly_poly_ideal_eq_zero_lem_10
          (matrixDef_26 ((sumZmodDef_14 P).equivFin.symm i).1) (2 * R) ⊓
            combinatoricsGraphDef_400 P 𝔟 y R ((sumZmodDef_14 P).equivFin.symm i).1))) := hK
    rw [h_step_hyp_13734, card_prop_of_sum_lem_4 P h y R] at h2
    exact h2
  have hA := hQ'.comp (Filter.tendsto_add_atTop_nat K')
  have hB := h.tendsto_prop_of_matrix_lem.comp (Filter.tendsto_add_atTop_nat K')
  have hD : Filter.Tendsto (fun e : ℕ => (e : ℝ) * 𝔟.artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((coreArithmeticDef_2102 P 𝔟).b e))
      Filter.atTop (nhds (coreArithmeticDef_2102 P 𝔟).matrix_linear_le_lem_12) := by
    have := hfd.tendsto_prop_of_matrix_lem
    rwa [hrk] at this
  have hle : ∀ e : ℕ, ((fun e => PolynomialRingsNs1186 (e + 2 * R) - ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (𝔟.b e)) ∘ (fun a => a + K')) e -
      ((fun e : ℕ => (e : ℝ) * 𝔟.artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (𝔟.b e)) ∘ (fun a => a + K')) e + K' * 𝔟.artinGaloisDef_56 ≤
      (MatrixLinearNs1124 (e + (K' + 2 * R)) - ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((coreArithmeticDef_2102 P 𝔟).b e)) -
        ((e : ℝ) * 𝔟.artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((coreArithmeticDef_2102 P 𝔟).b e)) := by
    intro e
    simp only [Function.comp]
    have hm : e + K' + 2 * R = e + (K' + 2 * R) := by omega
    have h12 : PolynomialRingsNs1186 (e + (K' + 2 * R)) ≤ MatrixLinearNs1124 (e + (K' + 2 * R)) := by
      simp only [val_fld_1424, val_fld_2760, iInf_const]
      exact combinatorics_graph_prop_lem_122 P h y R _
    rw [hm]
    push_cast
    linarith
  have hlim := le_of_tendsto_of_tendsto' ((hA.sub hB).add_const ((K' : ℝ) * 𝔟.artinGaloisDef_56)) (hK2.sub hD) hle
  have hc : ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 OnePoint.infty) (2 * R) ⊓ matrixDef_52 y R) =
      𝔟.matrixDef_630 (matrixDef_26 OnePoint.infty) y R + R * 𝔟.artinGaloisDef_56 := by
    rw [MatrixLinearNs1896.matrixDef_630]; ring
  rw [hc] at hlim
  have hsum : ∑ v : ZMod P, (2 * R * 𝔟.artinGaloisDef_56 - nat_deg_exists_lem P 𝔟 v (2 * R)) =
      (K' : ℝ) * 𝔟.artinGaloisDef_56 - ∑ v : ZMod P, nat_deg_exists_lem P 𝔟 v (2 * R) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hK']
    push_cast
    ring
  rw [hsum] at hlim
  linarith

theorem zmod_le_of_sum_lem_4 {𝔟 : MatrixLinearNs1896 A.M} (h : 𝔟.ConvexMeasureNs128) {y : A.M.F} {R : ℕ} (hy : ConvexMeasureNs836 y R) (q : ℕ)
    {p : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P} (hp : p ≠ 0) :
    𝔟.matrixDef_630 (matrixDef_26 OnePoint.infty) y R - 𝔟.matrix_linear_le_lem_12 + ∑ v : ZMod P, nat_deg_exists_lem P 𝔟 v q ≤
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((coreArithmeticDef_2102 P 𝔟).convex_measure_eq_lem_120 p)) (A.primeDef_126 P y) := by
  obtain ⟨hfd, -, -, -⟩ := core_arithmetic_le_lem_3686 P h
  set R' := max R q with hR'
  have hyR : ConvexMeasureNs836 y R' := hy.mono (le_max_left _ _)
  have h_step_hyp_17542 : ConvexMeasureNs836 (A.primeDef_126 P y) R' := MatrixLinearNs110.convex_measure_eq_lem_2164 P hyR
  have h_det_ne_zero_hyp_14 : (matrixDef_26 (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by rw [det_ne_zero_lem_108]; exact one_ne_zero
  have h_matrix_det_ne_zero_hyp_2 : (matrixDef_26 (OnePoint.infty : OnePoint (PrimeZmodPrimeStruct P))).det ≠ 0 := by
    rw [det_ne_zero_lem_108]; exact one_ne_zero
  have hc : 𝔟.matrixDef_630 (matrixDef_26 OnePoint.infty) y R = 𝔟.matrixDef_630 (matrixDef_26 OnePoint.infty) y R' := by
    rw [← MatrixLinearNs1896.matrix_linear_eq_lem_8522 h_det_ne_zero_hyp_14 𝔟 hy, MatrixLinearNs1896.matrix_linear_eq_lem_8522 h_det_ne_zero_hyp_14 𝔟 hyR]
  have h_step_hyp_30152 : ∑ v : ZMod P, nat_deg_exists_lem P 𝔟 v q ≤ ∑ v : ZMod P, nat_deg_exists_lem P 𝔟 v (2 * R') :=
    Finset.sum_le_sum fun v _ => det_mono_ne_zero_lem P h v (by omega)
  have key := zmod_le_of_sum_lem_6 P h y R'
  let D : Data2 (A.res P).M 1 :=
    { g := fun _ => matrixDef_26 OnePoint.infty
      det := fun _ => h_matrix_det_ne_zero_hyp_2
      IsMatrixLePred24 := fun v w hvw => absurd (Subsingleton.elim v w) hvw
      z := fun _ => A.primeDef_126 P y
      R := fun _ => R'
      int := fun _ => h_step_hyp_17542 }
  have hD := D.convex_measure_le_lem_2606 hfd hp
  rw [convex_measure_eq_lem_6014 D p hp] at hD
  have IsPolyCoeffNatDegLePred6 : D.IsInjSumEqPred2 (coreArithmeticDef_2102 P 𝔟) =
      (coreArithmeticDef_2102 P 𝔟).matrixDef_630 (matrixDef_26 OnePoint.infty) (A.primeDef_126 P y) R' - (coreArithmeticDef_2102 P 𝔟).matrix_linear_le_lem_12 := by
    simp [Data2.IsInjSumEqPred2, D]
  rw [IsPolyCoeffNatDegLePred6] at hD
  linarith

end AnalyticZeroFree

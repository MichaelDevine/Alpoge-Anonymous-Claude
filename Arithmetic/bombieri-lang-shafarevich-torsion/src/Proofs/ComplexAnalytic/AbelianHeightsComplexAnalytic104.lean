module
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLtPart2
import Proofs.CombinatoricsGraph.AbelianHeightsAnalyticMvpolyPoly760
import Proofs.ComplexAnalytic.AbelianHeightsAnalyticEqMvpoly
import Proofs.MatrixLinear.AbelianHeightsMatrixLinearAbsPart5
import Proofs.ConvexMeasure.AbelianHeightsAbsEqZero

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory Filter CombinatoricsGraphAnalyticNs4

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F}

private theorem complex_analytic_prop_lem_104 (hτ : Siegel τ) (hρ : IsMvpolyPolyPropPred40 L i τ M F ρ) :
    MatrixLinearNs708 i τ ρ where
  cone := hρ
  differentiable c := differentiableOn_univ.1 (matrix_linear_eq_lem_6734 g M τ hτ c).differentiableOn
  prop_fld_1718 Q hQ :=
    complex_analytic_eq_lem_360 matrix_linear_eq_lem_6734 convex_measure_eq_lem_4448 g M τ hτ L i Q hQ

private theorem analytic_prop_of_mvpoly_poly_lem_4 (hτ : Siegel τ) (P : MvPolynomial (CoreArithmeticNs3768 g M) L) :
    AnalyticOnNhd ℂ (mvpolyPolyDef_760 i τ P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : mvpolyPolyDef_760 i τ (C a : MvPolynomial (CoreArithmeticNs3768 g M) L) = fun _ => i a :=
      funext fun z => mvpoly_poly_eq_lem_772 a z
    rw [h]
    exact analyticOnNhd_const
  | add p q hp hq =>
    have h : mvpolyPolyDef_760 i τ (p + q) = fun z => mvpolyPolyDef_760 i τ p z + mvpolyPolyDef_760 i τ q z :=
      funext fun z => combinatorics_graph_eq_of_mvpoly_poly_lem_46 p q z
    rw [h]
    exact fun z hz => (hp z hz).add (hq z hz)
  | mul_X p c hp =>
    have h : mvpolyPolyDef_760 i τ (p * X c) = fun z => mvpolyPolyDef_760 i τ p z * matrixDef_362 M τ z c := by
      funext z
      rw [combinatorics_graph_eq_of_mvpoly_poly_lem_82]
      simp [mvpolyPolyDef_760, mvpolyPolyDef_88]
    rw [h]
    exact fun z hz => (hp z hz).mul (matrix_linear_eq_lem_6734 g M τ hτ c z hz)

private theorem poly_eventually_lem_6 {hM : 0 < M} (hS : MatrixLinearNs708 i τ ρ)
    (k : mvpolyPolyDef_804 hM ρ) (p : Polynomial L) (hp : Polynomial.aeval k p = 0) :
    ∀ᶠ z in combinatoricsGraphDef_524 g, Polynomial.eval (matrixDef_862 i τ k z) (p.map i) = 0 := by
  set n := p.natDegree + 1
  have h_abs_hyp_36 : ∀ᶠ z in combinatoricsGraphDef_524 g, ∀ j ∈ Finset.range n,
      matrixDef_862 i τ (p.coeff j • k ^ j) z = i (p.coeff j) * matrixDef_862 i τ k z ^ j := by
    refine (eventually_all_finset _).2 fun j _ => ?_
    filter_upwards [combinatorics_graph_eventually_lem_18 hS (algebraMap L (mvpolyPolyDef_804 hM ρ) (p.coeff j)) (k ^ j),
      combinatorics_graph_eventually_lem_32 hS (p.coeff j), combinatorics_graph_eventually_lem_6 hS k j] with z h1 h2 h3
    rw [Algebra.smul_def, h1, h2, h3]
  filter_upwards [h_abs_hyp_36, sum_eventually_lem_12 hS (Finset.range n) (fun j => p.coeff j • k ^ j),
    combinatorics_graph_eventually_lem_32 hS (0 : L)] with z hz hsum witt_subspace_eq_zero_lem_174
  have hk : ∑ j ∈ Finset.range n, p.coeff j • k ^ j = algebraMap L (mvpolyPolyDef_804 hM ρ) 0 := by
    rw [map_zero, ← hp, Polynomial.aeval_eq_sum_range]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le))]
  rw [hk, witt_subspace_eq_zero_lem_174, Finset.sum_congr rfl hz] at hsum
  rw [map_zero] at hsum
  simpa [Polynomial.coeff_map] using hsum.symm

theorem complex_analytic_eq_lem_588 : IsCoreArithmeticLtPred54 := by
  intro g M hM hC τ hτ L _ _ i y hy h_step_hyp_50860 hζ F _ _ ρ hρ k hk
  have hS : MatrixLinearNs708 i τ ρ := complex_analytic_prop_lem_104 hτ hρ
  have det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L i τ M (Equiv.refl _) (fun _ => 1) := by
    rw [show RingHom.ker ρ = mvpolyPolyIdealDef_176 L i τ M from hρ]
    simp [mvpolyPolyIdealDef_176, mvpolyPolyIdealDef_146]
  refine hC τ hτ L i y hy hζ h_step_hyp_50860 F ρ hρ i τ (Equiv.refl _) (fun _ => 1) hτ (fun _ => norm_one)
    det_exists_lem_30 k ?_
  obtain ⟨p, hp0, hpk⟩ := hk
  obtain ⟨P, Q, hQ, h_step_hyp_9056⟩ := mvpoly_poly_ne_zero_lem_52 k
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := poly_eventually_lem_6 hS k p hpk
  have log_height_le_lem_26 := combinatorics_graph_eventually_of_mvpoly_poly_lem hS hQ h_step_hyp_9056
  have hpi : p.map i ≠ 0 := (Polynomial.map_ne_zero_iff i.injective).2 hp0
  have h_eq_hyp_3702 := analytic_prop_of_mvpoly_poly_lem_4 (i := i) hτ P
  have h_mvpoly_poly_eq_hyp := analytic_prop_of_mvpoly_poly_lem_4 (i := i) hτ Q
  set S := (p.map i).roots.toFinset
  have hex : ∃ c ∈ S, ∀ z, mvpolyPolyDef_760 i τ P z = c * mvpolyPolyDef_760 i τ Q z := by
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    have h_step_hyp_34084 : ∀ c ∈ S,
        volume {z | mvpolyPolyDef_760 i τ P z - c * mvpolyPolyDef_760 i τ Q z = 0} = 0 := fun c hc =>
      convex_measure_eq_lem_4448 g _ (fun z hz => (h_eq_hyp_3702 z hz).sub (analyticAt_const.mul (h_mvpoly_poly_eq_hyp z hz)))
        (let ⟨z, hz⟩ := coeff_ne_zero_of_val_lem c hc; ⟨z, sub_ne_zero.2 hz⟩)
    set U := ⋃ c ∈ S, {z | mvpolyPolyDef_760 i τ P z - c * mvpolyPolyDef_760 i τ Q z = 0}
    have core_arithmetic_eq_lem_7230 : ∀ᵐ z, z ∈ U := by
      filter_upwards [combinatorics_graph_prop_lem_462 (witt_subspace_prop_of_mvpoly_poly_lem_138.and log_height_le_lem_26)] with z hz
      obtain ⟨matrix_linear_eq_lem_13028, hz2, hz3⟩ := hz
      refine Set.mem_biUnion (x := matrixDef_862 i τ k z) ?_ ?_
      · exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hpi).2 matrix_linear_eq_lem_13028)
      · change mvpolyPolyDef_760 i τ P z - mvpolyPolyDef_244 i τ ρ (k : F) z * mvpolyPolyDef_760 i τ Q z = 0
        rw [hz3, div_mul_cancel₀ _ hz2, sub_self]
    have hU : volume U = 0 := (measure_biUnion_null_iff S.countable_toSet).2 h_step_hyp_34084
    rw [ae_iff] at core_arithmetic_eq_lem_7230
    have h0 : volume (Set.univ : Set (Fin g → ℂ)) = 0 :=
      measure_mono_null (fun z _ => em (z ∈ U)) (measure_union_null hU core_arithmetic_eq_lem_7230)
    exact isOpen_univ.measure_ne_zero volume Set.univ_nonempty h0
  obtain ⟨c, -, hc⟩ := hex
  refine ⟨c, ?_⟩
  filter_upwards [combinatorics_graph_prop_lem_462 log_height_le_lem_26] with z hz
  obtain ⟨matrix_linear_eq_lem_13028, hz2⟩ := hz
  change mvpolyPolyDef_244 i τ ρ (k : F) z = c
  rw [hz2, hc z, mul_div_cancel_right₀ _ matrix_linear_eq_lem_13028]

end Arithmetic2.AbelianHeights

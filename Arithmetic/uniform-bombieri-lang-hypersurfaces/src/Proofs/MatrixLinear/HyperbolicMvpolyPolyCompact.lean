import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.ComplexAnalytic.ComplexAnalyticNs102MvpolyPolyCont
import Proofs.MatrixLinear.MatrixLinearNs40ArtinGaloisIff
import Proofs.MatrixLinear.MatrixLinearAlgebraNsAlgebraMatrix322
import Proofs.MatrixLinear.MatrixLinearNs1900MatrixLinearEventually
import Proofs.MatrixLinear.MatrixLinearNs32MatrixSurjLin

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic2.Hyperbolic

variable {N n : ℕ}

private lemma mvpoly_poly_compact_eq_zero_lem (C : Cone N n) : IsCompact {y ∈ C.matrix_linear_nonempty_lem_12 | matrixNormSumDef y = 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h_closed_hyp_32 : {y ∈ C.matrix_linear_nonempty_lem_12 | matrixNormSumDef y = 1} =
        {y | matrixNormSumDef y = 1} ∩ ⋂ j, {y | MvPolynomial.eval y (C.eqn j) = 0} := by
      ext y
      simp only [Cone.matrix_linear_nonempty_lem_12, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨⟨-, h⟩, h1⟩
        exact ⟨h1, h⟩
      · rintro ⟨h1, h⟩
        refine ⟨⟨?_, h⟩, h1⟩
        rintro rfl
        simp [matrixNormSumDef] at h1
    rw [h_closed_hyp_32]
    refine IsClosed.inter (isClosed_eq ?_ continuous_const)
      (isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const)
    unfold matrixNormSumDef
    fun_prop
  · refine (Metric.isBounded_closedBall (x := (0 : Space2 N)) (r := 1)).subset ?_
    rintro y ⟨-, h1⟩
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hi : ‖y i‖ ^ 2 ≤ matrixNormSumDef y :=
      Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (y i)]

private lemma matrix_iff_lem_100 (C : Cone N n) (y V : Space2 N) :
    C.ConvexMeasureConeNs6 y V ↔ V ∈ LinearMap.ker (Matrix.of fun j => deriv_sum_eq_lem_42 (C.eqn j) y).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  rfl

private lemma convex_measure_mem_lem_340 (C : Cone N n) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (c : ℂ) (hc : c ≠ 0) :
    c • y ∈ C.matrix_linear_nonempty_lem_12 ∧ ∀ V, C.ConvexMeasureConeNs6 y V → C.ConvexMeasureConeNs6 (c • y) V := by
  refine ⟨⟨smul_ne_zero hc hy.1, fun j => ?_⟩, fun V hV j => ?_⟩
  · obtain ⟨e, he⟩ := C.homogeneous j
    rw [ComplexAnalyticNs102.matrix_linear_eq_lem_136 he, hy.2 j, mul_zero]
  · obtain ⟨e, he⟩ := C.homogeneous j
    rw [ComplexAnalyticNs102.complex_analytic_eq_of_mvpoly_poly_lem_44 he, smul_dotProduct, hV j, smul_zero]

private lemma matrix_linear_eq_lem_12186 (C : Cone N n) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) : C.ConvexMeasureConeNs6 y y := fun j => by
  obtain ⟨e, he⟩ := C.homogeneous j
  rw [ComplexAnalyticNs102.mvpoly_poly_eq_lem_2518 he, hy.2 j, mul_zero]

private lemma zmod_eq_of_lin_indep_lem_2 (C : Cone N n) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) :
    ∃ V : Fin n → Space2 N, C.IsFrame y (Fin.cons y V) := by
  set T := LinearMap.ker (Matrix.of fun j => deriv_sum_eq_lem_42 (C.eqn j) y).mulVecLin with hT
  have hyT : y ∈ T := (matrix_iff_lem_100 C y y).1 (matrix_linear_eq_lem_12186 C hy)
  have hfin : Module.finrank ℂ T = n + 1 := MatrixLinearNs40.finrank_eq_lem_124 C hy
  have key : ∀ k ≤ n, ∃ v : Fin (k + 1) → T, LinearIndependent ℂ v ∧ v 0 = ⟨y, hyT⟩ := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ => ⟨y, hyT⟩, ?_, rfl⟩
      have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
      refine linearIndependent_unique_iff.2 fun h => hy.1 (congrArg Subtype.val h)
    | succ k ih =>
      obtain ⟨v, core_arithmetic_eq_lem_15176, h0⟩ := ih (by omega)
      obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank core_arithmetic_eq_lem_15176 (by rw [hfin]; omega)
      refine ⟨Fin.snoc v x, hx, ?_⟩
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc, h0]
  obtain ⟨v, core_arithmetic_eq_lem_15176, h0⟩ := key n le_rfl
  refine ⟨fun j => (v j.succ : Space2 N), hy, fun a => ?_, ?_⟩
  · refine (matrix_iff_lem_100 C y _).2 ?_
    refine Fin.cases ?_ (fun j => ?_) a
    · exact hyT
    · exact (v j.succ).2
  · have hcons : (Fin.cons y fun j => (v j.succ : Space2 N) : Fin (n + 1) → Space2 N) = T.subtype ∘ v := by
      ext1 a
      refine Fin.cases ?_ (fun j => ?_) a
      · simp [h0]
      · simp
    rw [hcons]
    exact core_arithmetic_eq_lem_15176.map' T.subtype T.ker_subtype

private lemma submodule_mem_lem_212 (C : Cone N n) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (B : Fin (n + 1) → Space2 N)
    (hB : C.IsFrame y B) (V : Space2 N) (hV : C.ConvexMeasureConeNs6 y V) : V ∈ Submodule.span ℂ (Set.range B) := by
  have hle : Submodule.span ℂ (Set.range B) ≤ LinearMap.ker (Matrix.of fun j => deriv_sum_eq_lem_42 (C.eqn j) y).mulVecLin :=
    Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact (matrix_iff_lem_100 C y _).1 (hB.2.1 a))
  have heq := Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_eq_card hB.2.2, Fintype.card_fin, MatrixLinearNs40.finrank_eq_lem_124 C hy])
  rw [heq]
  exact (matrix_iff_lem_100 C y V).1 hV

theorem matrix_linear_eq_lem_5170 : IsMvpolyPolyCompactIffPred := by
  intro N n C
  refine ⟨mvpoly_poly_compact_eq_zero_lem C, MatrixLinearAlgebraNs.mvpoly_poly_submodule_iff_lem_4 C, fun y hy =>
    ⟨convex_measure_mem_lem_340 C hy, zmod_eq_of_lin_indep_lem_2 C hy, fun B hB V hV => submodule_mem_lem_212 C hy B hB V hV,
      fun V hV => MatrixLinearNs1900.matrix_linear_eventually_lem_118 C V hV, ?_⟩⟩
  intro χ t₀ hχ h0 hF
  subst h0
  exact MatrixLinearNs32.matrix_linear_eq_lem_7608 C χ t₀ hχ hF

end Arithmetic2.Hyperbolic

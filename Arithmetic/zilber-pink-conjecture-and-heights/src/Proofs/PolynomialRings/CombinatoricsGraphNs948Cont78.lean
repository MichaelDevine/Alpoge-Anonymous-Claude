import Mathlib
import Proofs.MatrixLinear.CombinatoricsGraphNs948MvpolyPoly1138
import Proofs.MatrixLinear.CombinatoricsGraphNs948MatrixLinearEqPart2
import Proofs.PolynomialRings.CombinatoricsGraphNs948SumEq1648
import Proofs.MatrixLinear.CombinatoricsGraphNs948MatrixLinearEqPart3
import Proofs.ComplexAnalytic.LComplexAnalyticExists
import Proofs.CoreArithmetic.LCoreArithmeticEqPart4
import Proofs.CoreArithmetic.LPolyCoeffNat

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs948
open Matrix MvPolynomial Filter Topology Asymptotics

section h_step_hyp_46860
variable {D : PolynomialRingsNs280}

theorem cont_prop_lem_78 (ch : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (diff_det_deriv_eq_lem : OptimalSubvarieties.MatrixLinearNs1428.DiffOnDiffAnalyticStruct) {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : D.ComplexAnalyticNs154 f) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) :
    ContinuousWithinAt f D.X y := by
  have artinGaloisDef_1592 := (ComplexAnalyticNs6.MatrixLinearNs984.artin_galois_prop_lem_1672 ch diff_det_deriv_eq_lem f).1 hf
  refine ((artinGaloisDef_1592 _ (ch.bij.2 y hy).1).continuousAt.comp_continuousWithinAt (ch.matrix_linear_eq_lem_6810.2 y hy)).congr (fun z hz => ?_) ?_
  · simp [Function.comp, (ch.bij.2 z hz).2.1]
  · simp [Function.comp, (ch.bij.2 y hy).2.1]

theorem polynomial_rings_eq_lem_5658 {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : D.ComplexAnalyticNs154 f) (e : ∀ y ∈ D.X, g y = f y) : D.ComplexAnalyticNs154 g := by
  obtain ⟨φ, a, b⟩ := hf
  exact ⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩

theorem polynomial_rings_eq_of_cont_lem_8 {f c : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {j : ℕ} (h : PolynomialRingsNs1684.CoreArithmeticNs28 D f y j) (hc : ContinuousWithinAt c D.X y) :
    PolynomialRingsNs1684.CoreArithmeticNs28 D (fun z => c z * f z) y j := by
  unfold PolynomialRingsNs1684.CoreArithmeticNs28 at *
  exact ((hc.tendsto.isBigO_one ℝ).mul h).congr_right fun _ => one_mul _

theorem sum_eq_lem_748 {ι : Type} [Fintype ι] {f : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {j : ℕ} (h : ∀ i, PolynomialRingsNs1684.CoreArithmeticNs28 D (f i) y j) :
    PolynomialRingsNs1684.CoreArithmeticNs28 D (fun z => ∑ i, f i z) y j := by
  unfold PolynomialRingsNs1684.CoreArithmeticNs28 at *
  exact (IsBigO.sum fun i _ => h i).congr_left fun _ => Finset.sum_apply _ _ _

theorem polynomial_rings_iff_lem_406 {f f' : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {j : ℕ} (e : f =ᶠ[𝓝[D.X] y] f') :
    PolynomialRingsNs1684.CoreArithmeticNs28 D f y j ↔ PolynomialRingsNs1684.CoreArithmeticNs28 D f' y j := by
  unfold PolynomialRingsNs1684.CoreArithmeticNs28; exact isBigO_congr e EventuallyEq.rfl

theorem polynomial_rings_iff_lem_376 {f f' : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {j : ℕ} (e : ∀ z ∈ D.X, f z = f' z) :
    PolynomialRingsNs1684.CoreArithmeticNs28 D f y j ↔ PolynomialRingsNs1684.CoreArithmeticNs28 D f' y j :=
  polynomial_rings_iff_lem_406 (eventually_mem_nhdsWithin.mono fun z hz => e z hz)

theorem cont_norm_eq_zero_lem {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {j : ℕ} (h : PolynomialRingsNs1684.CoreArithmeticNs28 D f y (j + 1)) : PolynomialRingsNs1684.CoreArithmeticNs28 D f y j := by
  unfold PolynomialRingsNs1684.CoreArithmeticNs28 at *
  exact h.trans (((isBigO_refl (fun z => ‖z - y‖ ^ j) _).mul
    (((by fun_prop : Continuous fun z : IsPolynomialRingsEqPred490 D.n ℝ => ‖z - y‖).continuousAt.tendsto.isBigO_one ℝ).mono
      nhdsWithin_le_nhds)).congr (fun _ => (pow_succ _ _).symm) fun _ => mul_one _)

theorem cont_ne_zero_lem {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {j : ℕ} (h : PolynomialRingsNs1684.CoreArithmeticNs28 D f y (j + 1)) (hy : y ∈ D.X) : f y = 0 := by
  unfold PolynomialRingsNs1684.CoreArithmeticNs28 at h
  exact h.eq_zero_imp.self_of_nhdsWithin hy (by simp)

theorem polynomial_rings_prop_of_cont_lem_6 {f c : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {j : ℕ} (h : PolynomialRingsNs1684.CoreArithmeticNs28 D (fun z => c z * f z) y j)
    (hc : ContinuousWithinAt c D.X y) (h0 : c y ≠ 0) : PolynomialRingsNs1684.CoreArithmeticNs28 D f y j := by
  have := polynomial_rings_eq_of_cont_lem_8 h (hc.inv₀ h0)
  refine (polynomial_rings_iff_lem_406 ?_).1 this
  exact (hc.eventually_ne h0).mono fun z hz => inv_mul_cancel_left₀ hz _

theorem det_sum_eq_of_matrix_lem_54 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (i : Fin n) :
    (A.updateRow i v).det = ∑ l, (adjugate Aᵀ) i l * v l := by
  have : A.updateRow i v = ((Aᵀ).updateCol i v)ᵀ := by rw [← updateRow_transpose, transpose_transpose]
  rw [this, det_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec]
  rfl

theorem det_sum_eq_of_matrix_lem_16 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (hA : A.det ≠ 0) (l : Fin n) :
    v l = (A.det)⁻¹ * ∑ i, A i l * (A.updateRow i v).det := by
  have e : Aᵀ *ᵥ (fun i => (A.updateRow i v).det) = A.det • v := by
    have : (fun i => (A.updateRow i v).det) = adjugate Aᵀ *ᵥ v := funext fun i => by rw [det_sum_eq_of_matrix_lem_54]; rfl
    rw [this, mulVec_mulVec, mul_adjugate, det_transpose, smul_mulVec, one_mulVec]
  have := congrFun e l
  simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [this, inv_mul_cancel_left₀ hA]

theorem polynomial_rings_eq_lem_3842 {M w : ℕ} (r : PolynomialRingsNs1660 D M w) (y : D.X) : polynomial_rings_eq_lem_74 r y = r.1 (y, 1) := by
  simp [polynomial_rings_eq_lem_74, y.2]

end h_step_hyp_46860

theorem polynomial_rings_eq_lem_5446 (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (diff_det_deriv_eq_lem : OptimalSubvarieties.MatrixLinearNs1428.DiffOnDiffAnalyticStruct) (h_step_hyp_16790 : IsSumIffPred12) (artin_galois_mem_lem_392 : IsPolynomialRingsLtPred112) (h_step_hyp_57446 : IsMatrixLinearIffPred16) (S : WittSubspaceNs1120) : IsMatrixLinearIffPred144 S := by
  intro n
  refine ⟨0, fun D Γ M w Ξ Y s 𝔇 β hh x δ _ h_card_hyp_78 h_discr_eq_hyp_4 _ => ?_⟩
  obtain ⟨ch⟩ := ComplexAnalyticNs6.ComplexAnalyticNs144.ex hc ce diff_det_deriv_eq_lem D
  obtain ⟨_, _, h_step_hyp_21168, h_le_hyp_12074⟩ := h_card_hyp_78.core_arithmetic_eq_of_matrix_lem_476.1
  have R := h_step_hyp_16790 D M w
  have IsNormAbsExistsPred8 : ∀ r : PolynomialRingsNs1660 D M w, polynomial_rings_eq_lem_74 r ∈ D.IsNormAbsExistsPred8 := R.2.1
  have polynomial_rings_eq_of_inj_prod_lem : ∀ k r, r ∈ complexAnalyticDef_90 M w Γ k ↔ PolynomialRingsNs606.IsLinearRecurrenceMemPred2 D Γ (w * k) (polynomial_rings_eq_lem_74 r) ∧ r.1 = hat D k (polynomial_rings_eq_lem_74 r) := R.2.2.2.2 Γ h_le_hyp_12074
  have h_mem_hyp_2482 : ∀ k r, r ∈ complexAnalyticDef_90 M w (D.core_arithmetic_eq_of_matrix_lem_476 M) k ↔ PolynomialRingsNs606.IsLinearRecurrenceMemPred2 D (D.core_arithmetic_eq_of_matrix_lem_476 M) (w * k) (polynomial_rings_eq_lem_74 r) ∧ r.1 = hat D k (polynomial_rings_eq_lem_74 r) :=
    R.2.2.2.2 (D.core_arithmetic_eq_of_matrix_lem_476 M) (h_step_hyp_21168.trans h_le_hyp_12074)
  have h_step_hyp_39406 : ∀ r : PolynomialRingsNs1660 D M w, ∀ y ∈ D.X, ContinuousWithinAt (polynomial_rings_eq_lem_74 r) D.X y := fun r y hy => cont_prop_lem_78 ch diff_det_deriv_eq_lem (IsNormAbsExistsPred8 r).1 hy
  have convex_measure_eq_lem_2044 : ∀ a b : PolynomialRingsNs1660 D M w, polynomial_rings_eq_lem_74 (a + b) = fun z => polynomial_rings_eq_lem_74 a z + polynomial_rings_eq_lem_74 b z := fun a b => funext fun z => by
    unfold polynomial_rings_eq_lem_74; split_ifs <;> simp
  have convex_measure_eq_lem_974 : ∀ a b : PolynomialRingsNs1660 D M w, polynomial_rings_eq_lem_74 (a * b) = fun z => polynomial_rings_eq_lem_74 a z * polynomial_rings_eq_lem_74 b z := fun a b => funext fun z => by
    unfold polynomial_rings_eq_lem_74; split_ifs <;> simp
  have matrix_linear_eq_zero_lem_1708 : polynomial_rings_eq_lem_74 (0 : PolynomialRingsNs1660 D M w) = fun _ => 0 := funext fun z => by unfold polynomial_rings_eq_lem_74; split_ifs <;> simp
  have key : ∀ (y : D.X) j (r : PolynomialRingsNs1660 D M w), r ∈ CoreArithmeticNs1678 y j ↔ PolynomialRingsNs1684.CoreArithmeticNs28 D (polynomial_rings_eq_lem_74 r) y j := by
    intro y j
    let I : Ideal (PolynomialRingsNs1660 D M w) :=
      { carrier := {r | PolynomialRingsNs1684.CoreArithmeticNs28 D (polynomial_rings_eq_lem_74 r) y j}
        zero_mem' := by
          show PolynomialRingsNs1684.CoreArithmeticNs28 D (polynomial_rings_eq_lem_74 (0 : PolynomialRingsNs1660 D M w)) y j
          rw [matrix_linear_eq_zero_lem_1708]; unfold PolynomialRingsNs1684.CoreArithmeticNs28; exact isBigO_zero _ _
        add_mem' := fun {a b} ha hb => by
          show PolynomialRingsNs1684.CoreArithmeticNs28 D (polynomial_rings_eq_lem_74 (a + b)) y j
          rw [convex_measure_eq_lem_2044]; unfold PolynomialRingsNs1684.CoreArithmeticNs28 at *; exact ha.add hb
        smul_mem' := fun c r hr => by
          show PolynomialRingsNs1684.CoreArithmeticNs28 D (polynomial_rings_eq_lem_74 (c * r)) y j
          rw [convex_measure_eq_lem_974]; exact polynomial_rings_eq_of_cont_lem_8 hr (h_step_hyp_39406 c y y.2) }
    have : (CoreArithmeticNs1678 y j : Ideal (PolynomialRingsNs1660 D M w)) = I := Ideal.span_eq I
    intro r; rw [this]; rfl
  obtain ⟨hβ, ⟨m, h_eq_hyp_1120, -⟩, hwr⟩ := h_card_hyp_78.polynomial_rings_eq_lem_2490
  have h_step_hyp_59684 : D.ComplexAnalyticNs154 hh := h_eq_hyp_1120.1.1
  have hs : ∀ i, D.ComplexAnalyticNs154 (s · i) := fun i => polynomial_rings_eq_lem_5658 (IsNormAbsExistsPred8 (x i)).1 fun z hz => by
    rw [polynomial_rings_eq_lem_3842 (x i) ⟨z, hz⟩, (h_discr_eq_hyp_4 i).1]; simp [hat]
  let ArtinGaloisNs1126 : IsPolynomialRingsEqPred490 D.n ℝ → Matrix (Fin (W.deriv_eq_zero_lem D + 1)) (Fin (W.deriv_eq_zero_lem D + 1)) ℂ := fun z =>
    of fun j => Fin.cons (s z j) fun a => W.matrix_eq_lem_36 D (β a) (s · j) z
  have hW : ∀ y ∈ D.X, ContinuousWithinAt ArtinGaloisNs1126 D.X y := fun y hy => by
    refine continuousWithinAt_pi.2 fun j => continuousWithinAt_pi.2 fun l => ?_
    refine Fin.cases ?_ (fun a => ?_) l
    · simp only [ArtinGaloisNs1126, of_apply, Fin.cons_zero]; exact cont_prop_lem_78 ch diff_det_deriv_eq_lem (hs j) hy
    · simp only [ArtinGaloisNs1126, of_apply, Fin.cons_succ]; exact cont_prop_lem_78 ch diff_det_deriv_eq_lem ((artin_galois_mem_lem_392 D β hβ).1 a _ _ 0 (hs j) (hs j)).1 hy
  refine ⟨⟨fun y t k r hr => ?_, fun y => ?_, fun y j k r hr => ?_⟩, fun r y j => key y j r⟩
  · have e := ((polynomial_rings_eq_of_inj_prod_lem k r).1 hr).2
    show r.1 (y, t) = t ^ k * r.1 (y, 1)
    rw [e]; simp [hat]
  · refine ⟨eq_top_iff.2 fun r _ => (key y 0 r).2 ?_, fun j r hr => ⟨(key y j r).2 (cont_norm_eq_zero_lem ((key y (j + 1) r).1 hr)), ?_⟩⟩
    · unfold PolynomialRingsNs1684.CoreArithmeticNs28; exact ((h_step_hyp_39406 r y y.2).tendsto.isBigO_one ℝ).congr_right fun _ => (pow_zero _).symm
    · have := cont_ne_zero_lem ((key y (j + 1) r).1 hr) y.2
      rw [polynomial_rings_eq_lem_3842] at this
      exact this
  · have hrM : r ∈ complexAnalyticDef_90 M w (D.core_arithmetic_eq_of_matrix_lem_476 M) k := (h_mem_hyp_2482 k r).2
      ⟨⟨((polynomial_rings_eq_of_inj_prod_lem k r).1 hr).1.1, fun γ hγ => ((polynomial_rings_eq_of_inj_prod_lem k r).1 hr).1.2 γ (h_step_hyp_21168 hγ)⟩, ((polynomial_rings_eq_of_inj_prod_lem k r).1 hr).2⟩
    have hD : ∀ i, ∀ z ∈ D.X, polynomial_rings_eq_lem_74 (δ i r) z = hh z * ((ArtinGaloisNs1126 z).updateRow i
        (Fin.cons (k * polynomial_rings_eq_lem_74 r z) fun a => W.matrix_eq_lem_36 D (β a) (polynomial_rings_eq_lem_74 r) z)).det := fun i z hz => (h_discr_eq_hyp_4 i).2 k r hrM z hz
    have hg := (IsNormAbsExistsPred8 r).1
    have matrix_linear_le_lem_2040 := ((h_step_hyp_57446 D).1 β (polynomial_rings_eq_lem_74 r) hβ hg y y.2).2 j
    have hadj : ContinuousWithinAt (fun z => adjugate (ArtinGaloisNs1126 z)ᵀ) D.X y :=
      (continuous_id.matrix_transpose.matrix_adjugate).continuousAt.comp_continuousWithinAt (hW y y.2)
    refine ⟨fun hr1 i => ?_, fun hD0 hr0 hδ => ?_⟩
    · rw [key]
      obtain ⟨-, ga⟩ := matrix_linear_le_lem_2040.1 ((key y (j + 1) r).1 hr1)
      rw [polynomial_rings_iff_lem_376 (hD i)]
      refine polynomial_rings_eq_of_cont_lem_8 ?_ (cont_prop_lem_78 ch diff_det_deriv_eq_lem h_step_hyp_59684 y.2)
      rw [polynomial_rings_iff_lem_376 (fun z _ => det_sum_eq_of_matrix_lem_54 (ArtinGaloisNs1126 z) _ i)]
      refine sum_eq_lem_748 fun l => polynomial_rings_eq_of_cont_lem_8 ?_
        (((continuous_apply l).comp (continuous_apply i) :
          Continuous fun A : Matrix (Fin (W.deriv_eq_zero_lem D + 1)) (Fin (W.deriv_eq_zero_lem D + 1)) ℂ => A i l).continuousAt.comp_continuousWithinAt hadj)
      refine Fin.cases ?_ (fun a => ?_) l
      · simp only [Fin.cons_zero]
        exact polynomial_rings_eq_of_cont_lem_8 (cont_norm_eq_zero_lem ((key y (j + 1) r).1 hr1)) continuousWithinAt_const
      · simp only [Fin.cons_succ]; exact ga a
    · have e1 : matrixLinearDef_252 y 1 (aeval x 𝔇) = eval (s y) 𝔇 := by
        rw [show matrixLinearDef_252 y 1 (aeval x 𝔇) = ((matrixLinearDef_252 y 1).comp (aeval x)) 𝔇 from rfl, MvPolynomial.comp_aeval]
        have hx : (fun i => matrixLinearDef_252 y 1 (x i)) = s y := funext fun i => by
          show (x i).1 (y, 1) = s y i
          rw [(h_discr_eq_hyp_4 i).1]; simp [hat]
        rw [hx, MvPolynomial.aeval_def, Algebra.algebraMap_self]; rfl
      rw [e1, hwr y y.2] at hD0
      obtain ⟨infPlaceFinPlaceDiscrDef, hw0⟩ := mul_ne_zero_iff.1 hD0
      have matrixLinearDef_936 : polynomial_rings_eq_lem_74 r y = 0 := by rw [polynomial_rings_eq_lem_3842]; exact hr0
      have h_step_hyp_47926 : ∀ i, PolynomialRingsNs1684.CoreArithmeticNs28 D (fun z => ((ArtinGaloisNs1126 z).updateRow i
          (Fin.cons (k * polynomial_rings_eq_lem_74 r z) fun a => W.matrix_eq_lem_36 D (β a) (polynomial_rings_eq_lem_74 r) z)).det) y j := fun i => by
        have := (key y j _).1 (hδ i)
        rw [polynomial_rings_iff_lem_376 (hD i)] at this
        exact polynomial_rings_prop_of_cont_lem_6 this (cont_prop_lem_78 ch diff_det_deriv_eq_lem h_step_hyp_59684 y.2) infPlaceFinPlaceDiscrDef
      have diff_det_eq_of_matrix_lem_6 : ContinuousWithinAt (fun z => (ArtinGaloisNs1126 z).det) D.X y :=
        (continuous_id.matrix_det).continuousAt.comp_continuousWithinAt (hW y y.2)
      have h_weighted_homog_hyp_8 : (ArtinGaloisNs1126 y).det ≠ 0 := hw0
      rw [key]
      refine matrix_linear_le_lem_2040.2 ⟨matrixLinearDef_936, fun a => ?_⟩
      have ev : (fun z => W.matrix_eq_lem_36 D (β a) (polynomial_rings_eq_lem_74 r) z) =ᶠ[𝓝[D.X] (y : IsPolynomialRingsEqPred490 D.n ℝ)] fun z => ((ArtinGaloisNs1126 z).det)⁻¹ *
          ∑ i, ArtinGaloisNs1126 z i a.succ * ((ArtinGaloisNs1126 z).updateRow i (Fin.cons (k * polynomial_rings_eq_lem_74 r z) fun a => W.matrix_eq_lem_36 D (β a) (polynomial_rings_eq_lem_74 r) z)).det :=
        (diff_det_eq_of_matrix_lem_6.eventually_ne h_weighted_homog_hyp_8).mono fun z hz => by
          have := det_sum_eq_of_matrix_lem_16 (ArtinGaloisNs1126 z) (Fin.cons (k * polynomial_rings_eq_lem_74 r z) fun a => W.matrix_eq_lem_36 D (β a) (polynomial_rings_eq_lem_74 r) z) hz a.succ
          simpa using this
      rw [polynomial_rings_iff_lem_406 ev]
      refine polynomial_rings_eq_of_cont_lem_8 (sum_eq_lem_748 fun i => polynomial_rings_eq_of_cont_lem_8 (h_step_hyp_47926 i) ?_) (diff_det_eq_of_matrix_lem_6.inv₀ h_weighted_homog_hyp_8)
      exact ((continuous_apply a.succ).comp (continuous_apply i) :
        Continuous fun A : Matrix (Fin (W.deriv_eq_zero_lem D + 1)) (Fin (W.deriv_eq_zero_lem D + 1)) ℂ => A i a.succ).continuousAt.comp_continuousWithinAt (hW y y.2)

theorem polynomial_rings_eq_lem_6526 (S : WittSubspaceNs1120) : IsMatrixLinearIffPred144 S :=
  polynomial_rings_eq_lem_5446 PureShimura.L.matrix_linear_eq_lem_10916 PureShimura.L.submodule_eq_lem_448 OptimalSubvarieties.MatrixLinearNs1428.Q.diff_det_deriv_eq_lem
    (matrix_linear_eq_lem_5174 (PureShimura.L.complex_analytic_eq_lem_476 PureShimura.L.matrix_linear_eq_lem_10916 PureShimura.L.submodule_eq_lem_448 PureShimura.L.core_arithmetic_eq_lem_4782 PureShimura.L.core_arithmetic_mem_lem_478)) matrix_linear_eq_lem_10838 polynomial_rings_eq_lem_3716 S

end PureShimura.CombinatoricsGraphNs948

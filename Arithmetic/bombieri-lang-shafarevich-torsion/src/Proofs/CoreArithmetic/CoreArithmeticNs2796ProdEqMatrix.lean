import Proofs.SchemesCurves.SchemesCurvesGaloisNs4GaloisConvexMeasureCone
import Proofs.CombinatoricsGraph.CoreArithmeticNs3620CombinatoricsGraphExists
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182

open ArtinGaloisNs790 SchemesCurvesNs36 CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module
noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {K M : AlgClosureLoc10} {A B C : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g : ℕ} {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A}
variable {l : ℕ}

theorem prod_eq_of_matrix_lem_16 {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι]
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ} {φ : ι → PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n'} {N : ℕ} (h : MatrixLinearNs62 Ω Ω' φ N)
    (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (h_step_hyp_31450 : MatrixLinearNs1282 Ω') : ∃ T : ι → V n → V n', (∀ i a, T i (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem (φ i a)) ∧
      ∀ F, ComplexAnalyticNs154 Ω' 1 F → ComplexAnalyticNs154 Ω 1 (fun a => ∏ i, F (T i a)) ∧ ∀ w, (∀ i, mvpoly_poly_eq_lem_4 1 (linear_recurrence_eq_of_computable_lem (φ i w)) F = F) →
        mvpoly_poly_eq_lem_4 1 (linear_recurrence_eq_of_computable_lem w) (fun a => ∏ i, F (T i a)) = fun a => ∏ i, F (T i a) := by
  choose T hT using fun i => combinatorics_graph_eq_lem_60 (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, sym (T i x) (T i y) = sym x y := fun x y => core_arithmetic_exists_lem_1374.induction_on₂
    (p := fun x y => ∑ i, sym (T i x) (T i y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => by
      simp only [hT, core_arithmetic_eq_lem_3842]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨ComplexAnalyticNs154.sum_prod_mem_of_mvpoly_poly_lem h_step_hyp_61992 (l := fun _ => 1) (fun _ => h_step_hyp_31450)
    (fun _ => hu) (fun i => (T i).toLinearMap) A (fun i x => core_arithmetic_exists_lem_1374.induction_on
      (p := fun x => convex_measure_exists_lem_240 Ω' (T i x) = A i *ᵥ convex_measure_exists_lem_240 Ω x) x
      (isClosed_eq (by unfold CoreArithmeticNs1168.K.convex_measure_exists_lem_240 artinGaloisDef_132; fun_prop) (by unfold CoreArithmeticNs1168.K.convex_measure_exists_lem_240 artinGaloisDef_132; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun w hw => funext fun x => ?_⟩⟩
  rw [CoreArithmeticNs1168.K.mvpoly_poly_eq_lem_4, ← s, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, ex (∑ i, f i) = ∏ i, ex (f i) from fun f => by
      rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT]
  exact congrFun (hw i) _

end CoreArithmeticNs1650.CoreArithmeticNs2796

end

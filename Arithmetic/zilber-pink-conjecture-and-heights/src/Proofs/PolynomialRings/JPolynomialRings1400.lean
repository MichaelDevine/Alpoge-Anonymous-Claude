import Proofs.CombinatoricsGraph.JPolynomialRingsNs402
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearNs180
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.J
open Matrix Complex Filter Topology Metric MatrixLinearNs642.B PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs806.Ab PureShimura.ArtinGaloisNs2080.P
open PureShimura.W (matrix_eq_lem_36 deriv_eq_zero_lem Int CoreArithmeticNs146 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMvpolyPolyExistsPred54 ComplexAnalyticNs18 CoreArithmeticNs40 norm_integral_eq_of_measurable_lem MatrixLinearReductionNs ConvexMeasureGenNs SchemesCurvesNs450 IsMvpolyPolyIdealMemPred8 WittSubspaceNs386 coreArithmeticDef_224 artin_galois_iff_lem_86 IsMatrixMatrixExistsPred24)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.MatrixLinearNs806.ComplexAnalyticNs158 (idealSubmoduleDef matrix_linear_mem_of_coeff_lem)
open PureShimura.N.CoreArithmeticNs322 (coreArithmeticDef_1116)
open MvPolynomial (eval aeval IsHomogeneous)
open MatrixLinearNs2372.CurveReduction
variable {D : PolynomialRingsNs280} {w k c δ Y : ℕ} {s : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D + 1) → ℂ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {Γ : Subgroup (matrixLinearDef_768 D.n)}
section
variable {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra (PolynomialRingsNs402 D) B] [IsScalarTower ℂ (PolynomialRingsNs402 D) B] [Algebra.IsIntegral (PolynomialRingsNs402 D) B]
  [FaithfulSMul (PolynomialRingsNs402 D) B] {ev : D.X → ℂ → B →ₐ[ℂ] ℂ} (e1 : ∀ a b, (∀ x t, ev x t a = ev x t b) → a = b)
  (e2 : ∀ Q x t, ev x t (algebraMap (PolynomialRingsNs402 D) B Q) = eval (t ^ w • s x) Q) (polynomial_rings_lt_lem_158 : 0 < w)
  (matrix_linear_eq_lem_9940 : ∀ k f, CoreArithmeticStepNs2 D Γ 1 k f → ∃ b, ∀ x t, ev x t b = t ^ k * f x) (l : ConvexMeasureCellNs8 D Γ Y)
include e1 e2 polynomial_rings_lt_lem_158 matrix_linear_eq_lem_9940 l
end
theorem polynomial_rings_prop_lem_1400 (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (IsMatrixSumEqPred2 : ArtinGaloisNs2080.IsMvpolyPolyAbsExistsPred12) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (bp : MatrixLinearNs288) (fs : MatrixLinearNs1676.IsMatrixNormExistsPred) (matrix_linear_eq_lem_534 : MatrixLinearNs578)
    (d0 : MatrixLinearNs170) (h0 : E.CardStruct) : MatrixLinearNs2684 := by
  intro D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := matrix_linear_eq_lem_534 n
  obtain ⟨c₃, H₃⟩ := d0 D₀ s₀ n
  obtain ⟨e, he⟩ : PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs1260 fun W => W ^ c₃ * ((W + 3) ^ c₁ * (c₂ + n) + 1) ^ (2 * n + 1) := .convexMeasureDef_16 <| show PolynomialRingsNs1260 _ from by pb
  refine ⟨e, fun D ι X Γ Y k j f sum_eq_lem_636 hn complexAnalyticDef_134 l a li => ?_⟩
  obtain ⟨w, r, polynomial_rings_lt_lem_158, abelianHeightsDef_260, z, f₁, b₁⟩ := H₁ D X hn sum_eq_lem_636 complexAnalyticDef_134.2.2.2.2.1 3 three_pos dvd_rfl
  obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := matrix_linear_lt_of_norm_lem lv fs three_pos dvd_rfl polynomial_rings_lt_lem_158 f₁ b₁
  obtain ⟨B, _, _, _, _, _, _, _, ev, e1, e2, matrix_linear_eq_lem_9940⟩ := MatrixLinearStruct126 core_arithmetic_le_lem_6338 polynomial_rings_lt_lem_158 (fun i => (s1 i).1) s2
  replace matrix_linear_eq_lem_9940 := fun k f (q : CoreArithmeticStepNs2 D Γ 1 k f) => matrix_linear_eq_lem_9940 k f (core_arithmetic_iff_lem_556.1 q).1 (witt_subspace_eq_lem_2272 Γ Y k _ l (submodule_deg_abs_le_lem q w))
  have dg := fun f => @nat_deg_le_of_card_lem D w k _ Y s f Γ B _ _ _ _ _ _ _ ev e1 e2 polynomial_rings_lt_lem_158 matrix_linear_eq_lem_9940 l lv cn matrix_linear_le_lem_368 poly_prop_of_coeff_lem_4 IsMatrixSumEqPred2 s1 (convex_measure_eq_lem_120 e1 e2 polynomial_rings_lt_lem_158 matrix_linear_eq_lem_9940 l (c := c₂) (fun y m =>
    (H₂ D X hn sum_eq_lem_636 complexAnalyticDef_134.2.2.2.2.1 3 w s three_pos dvd_rfl polynomial_rings_lt_lem_158 s1 (fun k f => witt_subspace_eq_lem_3180 3 k f three_pos) _ (mul_comm _ _).le y m _
      ((CoreArithmeticNs3660 D).one_mem).1).imp fun _ q => ⟨q.1, q.2.2.1, q.2.2.2.2⟩) fun _ => combinatorics_graph_eq_zero_of_poly_lin_indep_lem s1 (fun k j f => H₃ D ι X k j f sum_eq_lem_636 hn complexAnalyticDef_134) rfl)
  have en : deriv_eq_zero_lem D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  rcases j.eq_zero_or_pos with rfl | ideal_zmod_eventually_lem
  · exact Nat.zero_le _
  have a' : ∀ i, CoreArithmeticStepNs2 D Γ 1 (w * k) fun x => f i x * f ⟨0, ideal_zmod_eventually_lem⟩ x ^ (w - 1) := fun i => by
    rw [polynomial_rings_le_lem_1506 polynomial_rings_lt_lem_158]; exact artin_galois_mem_lem_518 (a i) (submodule_deg_abs_le_lem (a _) _)
  choose b hb using fun i => matrix_linear_eq_lem_9940 _ _ (a' i)
  have artin_galois_le_lem_2990 : ∀ (u : Fin j → ℂ) x t, ev x t (∑ i, u i • b i) = t ^ (w * k) * ∑ i, u i * (f i x * f ⟨0, ideal_zmod_eventually_lem⟩ x ^ (w - 1)) := fun u x t => by
    simp only [map_sum, map_smul, hb, smul_eq_mul, Finset.mul_sum, mul_left_comm (u _)]
  refine (finrank_le_lem_280 h0 (x := b) (k := k) (Fintype.linearIndependent_iff.2 fun u q => Fintype.linearIndependent_iff.1 li u (funext fun x =>
    (Finset.sum_apply _ _ _).trans ((complex_analytic_eq_zero_of_mvpoly_poly_lem_12 core_arithmetic_le_lem_6338 _ (core_arithmetic_iff_lem_556.1 (sum_mem_lem_1572 a u)).1 _ (core_arithmetic_iff_lem_556.1 (submodule_deg_abs_le_lem (a ⟨0, ideal_zmod_eventually_lem⟩) (w - 1))).1 fun y m => by
      simpa [q, Finset.sum_mul, mul_assoc] using (artin_galois_le_lem_2990 u ⟨y, m⟩ 1).symm).resolve_right (fun z => li.ne_zero ⟨0, ideal_zmod_eventually_lem⟩
        (funext fun y => pow_eq_zero_iff'.1 (z _ y.2) |>.1)) _ x.2))) fun u => ⟨?_, dg _ (sum_mem_lem_1572 a' u) (artin_galois_le_lem_2990 u)⟩).trans
    (Nat.mul_le_mul_right _ ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul (abelianHeightsDef_260.trans_eq (by ring)) (by omega))) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))) (he (X + 2) (by omega))))))
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := witt_subspace_eq_lem_2272 Γ Y k _ l (sum_mem_lem_1572 a' u)
  have := e1 _ 0 fun x t => (sum_exists_of_mvpoly_poly_lem_4 (f := fun x => ∑ i, u i * (f i x * f ⟨0, ideal_zmod_eventually_lem⟩ x ^ (w - 1))) e2 (artin_galois_le_lem_2990 u) P x t).trans
    ((matrix_eq_lem_1402 (fun m => (p2 m).1) _ _ _).trans
    ((mul_eq_zero_of_right _ (core_arithmetic_ne_zero_lem_70 x x.2)).trans (map_zero _).symm))
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul, add_comm,
    Finset.sum_range] at this
  exact ⟨_, fun i => P.coeff i, fun i => mul_comm k _ ▸ (p2 i).1, this⟩
end PureShimura.CoreArithmeticNs3740.J

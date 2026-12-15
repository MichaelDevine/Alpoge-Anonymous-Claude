import Proofs.MatrixLinear.JLt18
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearPred4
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
variable {D : PolynomialRingsNs280} {M k w j : ℕ} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {Γ : Subgroup (matrixLinearDef_768 D.n)} {κ : Type}
theorem polynomial_rings_prop_lem_1804 (ch : N.PolynomialRingsMapsNs) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (bp : MatrixLinearNs288)
    (fs : MatrixLinearNs1676.IsMatrixNormExistsPred) (matrix_linear_eq_lem_534 : MatrixLinearNs578) (matrix_linear_eq_zero_lem_412 : IsMatrixLinearExistsPred346) (matrixDetMatrixDef_20 : MatrixLinearNs2684) (pr : IsCompactEventuallyPred) : MatrixLinearNs2600 := by
  intro w₀ p₀ D₀ y₀ t₀ matrix_linear_eq_lem_2250 n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := matrix_linear_eq_lem_534 n
  obtain ⟨c₃, H₃⟩ := matrixDetMatrixDef_20 D₀ matrix_linear_eq_lem_2250.matrix_linear_eq_lem_14106.1 n
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_pos p₀ c₂.succ_pos).ne'
  have h_eq_hyp_5898 := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.polynomial_rings_prop_lem_664 (j.le_succ.trans hj.ge)
  obtain ⟨e, he⟩ : PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs1260 fun W => W ^ c₁ * (j + 1) + W ^ c₃ * (W ^ n ^ 2 * (W ^ c₁ * (j + 1) + 1) ^ n) := .convexMeasureDef_16 <| show PolynomialRingsNs1260 _ from by pb
  refine ⟨e, (), trivial, fun D ι X t sum_eq_lem_636 hn complexAnalyticDef_134 _ M p d => ?_⟩
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  obtain ⟨w, r₁, polynomial_rings_lt_lem_158, abelianHeightsDef_260, z₁, f₁, b₁⟩ := H₁ D X hn sum_eq_lem_636 complexAnalyticDef_134.2.2.2.2.1 M p d
  obtain ⟨s, s1, -, -, s2⟩ := matrix_linear_lt_of_norm_lem lv fs p d polynomial_rings_lt_lem_158 f₁ b₁
  replace H₂ := H₂ D X hn sum_eq_lem_636 complexAnalyticDef_134.2.2.2.2.1 M w s p d polynomial_rings_lt_lem_158 s1 (fun k f => s2 M k f p) (w * (j + 1)) (by
    rw [← hj, mul_comm]; exact Nat.mul_le_mul_left _ (c₂.le_succ.trans (Nat.le_mul_of_pos_left _ p₀)))
  replace H₃ := fun M' k n f p (a : ∀ i, D.ArtinGaloisNs1316 M' k (f i)) => H₃ D ι X _ _ k n f sum_eq_lem_636 hn complexAnalyticDef_134 (polynomial_rings_prop_lem_952 lv p) fun i => matrix_linear_lt_lem_86 (a i)
  replace he := he (X + M + 2) (by omega)
  have core_arithmetic_le_lem_5916 : (X + 2) ^ c₃ ≤ (X + M + 2) ^ c₃ := Nat.pow_le_pow_left (by omega) _
  refine ⟨w * (j + 1), hj ▸ ⟨w * c₂.succ, by ring⟩, fun r z li ⟨f₂, sp⟩ => ?_⟩
  have complexAnalyticDef_38 : 0 < w * (j + 1) := by positivity
  have pr := fun β J b => pr D M _ r z β J p d f₂ b
  have combinatoricsGraphDef_40 : ∀ k f, D.ArtinGaloisNs1316 M (w * (j + 1) * k) f → ∃ C' : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C' * ‖z y‖ ^ k := fun k f a => by
    obtain ⟨C, hC⟩ := b₁ _ f (mul_assoc w _ k ▸ a)
    choose b hb using fun i => sp _ (mul_comm (j + 1) w ▸ polynomial_rings_eq_lem_1772 (f₁ i) (j + 1))
    refine ⟨|C| * (r * ‖b‖) ^ k, fun y m => (hC y m).trans ?_⟩
    rw [mul_assoc, ← mul_pow, pow_mul]
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg C)
    have e := Real.rpow_inv_natCast_pow (x := r * ‖b‖ * ‖z y‖) (by positivity) j.succ_ne_zero
    refine le_of_le_of_eq (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      le_of_pow_le_pow_left₀ j.succ_ne_zero (by positivity) ?_) _) e
    rw [e, ← norm_pow, show z₁ y i ^ j.succ = _ from hb i y m]
    exact (norm_sum_le_of_le _ fun l _ => norm_mul_le_of_le ((norm_le_pi_norm _ l).trans (norm_le_pi_norm b i))
      (norm_le_pi_norm _ l)).trans_eq (by simp [mul_assoc])
  have one : D.ComplexAnalyticNs154 fun _ => 1 := ((CoreArithmeticNs3660 D).one_mem).1
  refine ⟨⟨sum_eq_lem_636, p, d, complexAnalyticDef_38, le_trans (add_le_add (Nat.mul_le_mul_right _ abelianHeightsDef_260) ((H₃ M _ r _ p f₂ li).trans ?_)) he⟩, f₂,
    fun y m y' m' ⟨u, u0, hu⟩ => ?_, fun β b y m => IsCoreArithmeticExistsPred22 (fun i => Fin.cons (z y i) fun p => matrix_eq_lem_36 D (β p) (z · i) y) fun u q => ?_,
    fun M' k f p a => polynomial_rings_eq_lem_7418 (s2 M' _ f p (mul_assoc w _ k ▸ a)) fun Q q => sp _ (polynomial_rings_eq_of_mvpoly_poly_lem_42 s1 q), fun M' k n f p a l =>
      (H₃ M' k n f p a l).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (core_arithmetic_le_lem_5916.trans (le_trans (le_add_left
        (Nat.le_mul_of_pos_right _ (by positivity))) he)))), fun β J ε q b => compact_norm_exists_lem_4 cn (pr β J b).2.1 (mul_comm _ _) (Nat.succ_ne_zero _)
          (fun C => (pr β J b).2.2 C complexAnalyticDef_38 combinatoricsGraphDef_40) q, fun y m => ?_, fun k f g φ a b o q => or_iff_not_imp_left.2 fun n => ?_⟩
  · rw [mul_assoc]
    exact Nat.mul_le_mul core_arithmetic_le_lem_5916 (Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_left hn 2))) ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_right _ abelianHeightsDef_260)) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) ((Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)))))
  · have t : ∀ f, D.ArtinGaloisNs1316 M (w * (j + 1)) f → f y' = u * f y := fun f a => by
      obtain ⟨b, hb⟩ := sp f a
      rw [hb y m, hb y' m', hu, dotProduct_smul, smul_eq_mul]
    have n := artin_galois_ne_zero_lem_200 poly_prop_of_coeff_lem_4 p d (fun k f => s2 M k f p) m
    obtain ⟨i, hi⟩ := Function.ne_iff.1 n
    have e : s y = (s y' i ^ j / (u * s y i ^ j)) • s y' := funext fun l => by
      have := t _ (by rw [mul_add_one, mul_comm]; exact witt_subspace_eq_lem_688 (polynomial_rings_eq_lem_1772 (s1 i) j) (s1 l))
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero u0 (pow_ne_zero _ hi))]
      linear_combination -this
    obtain ⟨f, a, -, b, -, q⟩ := H₂ y m _ one
    exact (q y' m' ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩).resolve_left ((t f a).trans_ne (by rwa [b, mul_one]))
  · choose v core_arithmetic_eq_lem_15176 using fun p => ComplexAnalyticNs6.ComplexAnalyticNs104.submodule_abs_le_of_matrix_lem c hc ce (β p)
    replace core_arithmetic_eq_lem_15176 := fun p => (core_arithmetic_eq_lem_15176 p).trans (b.2 p)
    obtain ⟨m1, -⟩ := c.bij.2 y m
    have o := c.op.1.eventually_mem m1
    have k : ∀ g, D.ComplexAnalyticNs154 g → g y * u 0 + ∑ p, fderiv ℂ (fun v => g (c.pt v)) (c.cd y) (v p) * u p.succ = 0 := fun g matrix_linear_mem_lem_2394 => by
      obtain ⟨f, a, -, e1, e2, -⟩ := H₂ y m g matrix_linear_mem_lem_2394
      obtain ⟨l, hl⟩ := sp f a
      have matrix_linear_eq_lem_9940 : ∀ p, fderiv ℂ (fun v => g (c.pt v)) (c.cd y) (v p) = ∑ i, l i * matrix_eq_lem_36 D (β p) (z · i) y := fun p => by
        rw [← deriv_eq_lem_210 c matrix_linear_mem_lem_2394 m, core_arithmetic_eq_lem_15176, ← e2 _ (b.2 p), ← core_arithmetic_eq_lem_15176, deriv_eq_lem_210 c a.1.1 m, ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          (((polynomial_rings_iff_lem_422 c).1 (f₂ i).1.1).differentiableAt (c.op.1.mem_nhds m1)).hasFDerivAt.const_mul (l i)).congr_of_eventuallyEq
            (f₁ := fun v => f (c.pt v)) (o.mono fun x h => hl _ (c.bij.1 x h).1)).fderiv, ContinuousLinearMap.sum_apply]
        exact Finset.sum_congr rfl fun i _ => congrArg (l i * ·) (deriv_eq_lem_210 c (f₂ i).1.1 m _).symm
      simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at q
      simp only [← e1, hl y m, matrix_linear_eq_lem_9940, dotProduct, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, ← mul_add, q, mul_zero]
    have u0 : u 0 = 0 := by simpa using k _ one
    refine funext (Fin.cases u0 (Fintype.linearIndependent_iff.1 b.1 _ ?_))
    have : ∑ p : Fin (deriv_eq_zero_lem D), u p.succ • v p = 0 := funext fun i => by
      have e : ∀ x ∈ c.Ω, c.cd (c.pt x) i = x i := fun x h => congrFun (c.bij.1 x h).2 i
      have := k (c.cd · i) ((polynomial_rings_iff_lem_422 c).2 ((differentiable_apply i).differentiableOn.congr e))
      rw [((hasFDerivAt_apply i _).congr_of_eventuallyEq (f₁ := fun v => c.cd (c.pt v) i) (o.mono e)).fderiv] at this
      simpa [u0, mul_comm] using this
    simpa only [mulVec_sum, mulVec_smul, core_arithmetic_eq_lem_15176, mulVec_zero] using congrArg (c.B *ᵥ ·) this
  · obtain ⟨f, a, b, e, -⟩ := H₂ y m _ one
    obtain ⟨l, hl⟩ := sp f a
    have n := (hl y m).symm.trans_ne (e.trans_ne one_ne_zero)
    obtain ⟨i, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    refine ⟨l, n, fun ε q => (compact_norm_exists_lem_4 cn b (a := 1) (e := 1) rfl one_ne_zero (fun C => (pr (c.B.col ∘ Fin.cast (norm_exists_lem_156 ch core_arithmetic_le_lem_6338 c)) (fun _ => i)
      ⟨(mulVec_injective_iff.1 c.op.2.2.2.1).comp _ (Fin.cast_injective _), fun p => funext fun a =>
        congrFun₂ c.op.2.2.2.2 a _⟩).2.2 C complexAnalyticDef_38 combinatoricsGraphDef_40) q).imp fun K h => ⟨h.1, h.2.1, fun x m => ?_⟩⟩
    simpa only [pow_one, hl x m.1] using h.2.2 x m
  · obtain ⟨r, θ, 𝒯, b'⟩ := poly_prop_of_coeff_lem_4 D M p d
    obtain ⟨k', -, matrixLinearDef_580⟩ := b'.full
    have := core_arithmetic_iff_lem_556.1 (matrix_linear_eq_zero_lem_412 D _ _ 0 k f g φ sum_eq_lem_636 (matrix_linear_mem_of_mvpoly_poly_lem_134 matrix_linear_eq_lem_2250.matrix_linear_eq_lem_14106.2.1 complexAnalyticDef_134) (polynomial_rings_prop_lem_952 lv p) (matrix_linear_lt_lem_86 ((zero_add k).symm ▸ a)) (matrix_linear_lt_lem_86 b)
      (by simpa using n) o q)
    obtain ⟨P, p1, p2⟩ := (matrixLinearDef_580 0 φ).1 ⟨this.1, fun γ i => this.2 γ ⟨i, MatrixLinearNs806.core_arithmetic_le_lem_6248 d i⟩⟩
    have e : ∀ y ∈ D.X, φ y = eval 0 P := fun y m => by
      rw [p2 y m, ← zero_smul ℂ (θ y), MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 p1, pow_zero, one_mul]
    exact fun y m => (e y m).trans (e _ mvpoly_poly_coeff_le_lem_62).symm
end PureShimura.CoreArithmeticNs3740.J

import Proofs.CoreArithmetic.ConeWittSubspaceSystem
import Proofs.ArtinGalois.ConeSymm

noncomputable section

open Set Metric

namespace Arithmetic2.MilnorWood.Cone
open MatrixLinearNs110
open Hyperbolic (Space2 matrixNormSumDef Dominates)

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {R : Subalgebra k K}

private lemma polynomial_rings_eq_lem_4206 (φ : PolynomialRingsNs1702 R) {s : K} (h : s ∈ R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, h⟩ := by
  simp [PolynomialRingsNs1702.val, h]

private lemma artin_galois_mem_lem_24 (φ : PolynomialRingsNs1702 R) {s t : K} (hs : s ∈ R) (ht : t ∈ R) :
    φ.val (s * t) = φ.val s * φ.val t := by
  rw [polynomial_rings_eq_lem_4206 φ hs, polynomial_rings_eq_lem_4206 φ ht, polynomial_rings_eq_lem_4206 φ (mul_mem hs ht), ← map_mul]
  rfl

private lemma tensor_liouville_eq_zero_lem_2 (φ : PolynomialRingsNs1702 R) : φ.val (1 : K) = 1 := by
  rw [polynomial_rings_eq_lem_4206 φ (one_mem R), ← map_one (show R →ₐ[k] ℂ from φ)]
  rfl

private lemma artin_galois_eq_zero_lem_6 (φ : PolynomialRingsNs1702 R) : φ.val (0 : K) = 0 := by
  rw [polynomial_rings_eq_lem_4206 φ (zero_mem R), ← map_zero (show R →ₐ[k] ℂ from φ)]
  rfl

private lemma artin_galois_eq_zero_lem_8 (φ : PolynomialRingsNs1702 R) {s : K} (hs : s ∈ R) (e : ℕ) : φ.val (s ^ e) = φ.val s ^ e := by
  induction e with
  | zero => simp [tensor_liouville_eq_zero_lem_2]
  | succ e ih => rw [pow_succ, artin_galois_mem_lem_24 φ (pow_mem hs e) hs, ih, pow_succ]

private lemma prod_mem_lem_162 (φ : PolynomialRingsNs1702 R) {ι : Type} (t : Finset ι) (f : ι → K) (h : ∀ i, f i ∈ R) :
    φ.val (∏ i ∈ t, f i) = ∏ i ∈ t, φ.val (f i) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · simp [tensor_liouville_eq_zero_lem_2]
  · intro j t hj ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, artin_galois_mem_lem_24 φ (h j) (prod_mem fun i _ => h i), ih]

private lemma core_arithmetic_eq_lem_21898 (φ : PolynomialRingsNs1702 R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) :
    φ.val s * φ.val s⁻¹ = 1 := by
  rw [← artin_galois_mem_lem_24 φ hs hs', mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2]

private lemma polynomial_rings_ne_zero_lem_4 (φ : PolynomialRingsNs1702 R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) : φ.val s ≠ 0 :=
  left_ne_zero_of_mul_eq_one (core_arithmetic_eq_lem_21898 φ hs hs' h0)

private lemma abs_ne_zero_lem (φ : PolynomialRingsNs1702 R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) : φ.val s⁻¹ = (φ.val s)⁻¹ := by
  rcases eq_or_ne s 0 with rfl | h0
  · simp [artin_galois_eq_zero_lem_6]
  · exact (inv_eq_of_mul_eq_one_right (core_arithmetic_eq_lem_21898 φ hs hs' h0)).symm

private lemma convex_measure_eq_of_cont_lem_2 (s : K) : Continuous fun φ : PolynomialRingsNs1702 R => φ.val s :=
  show Continuous ((fun f : K → ℂ => f s) ∘ fun φ : PolynomialRingsNs1702 R => fun s => φ.val s) from
    (continuous_apply s).comp continuous_induced_dom

private lemma polynomial_rings_le_lem_1180 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma core_arithmetic_eq_of_cont_lem_6 {ι : Type} [Fintype ι] (w : ι → K) :
    Continuous fun φ : PolynomialRingsNs1702 R => matrixNormSumDef (φ.suppCoeffDef w) :=
  continuous_finsetSum _ fun i _ => ((convex_measure_eq_of_cont_lem_2 (w i)).norm.pow 2)

private lemma core_arithmetic_lt_lem_254 (φ : PolynomialRingsNs1702 R) {ι : Type} [Fintype ι] {w : ι → K}
    (hw : ∃ j, w j ∈ R ∧ (w j)⁻¹ ∈ R ∧ w j ≠ 0) : 0 < matrixNormSumDef (φ.suppCoeffDef w) := by
  obtain ⟨j, h1, h2, h3⟩ := hw
  have hj : 0 < ‖φ.val (w j)‖ ^ 2 := pow_pos (norm_pos_iff.2 (polynomial_rings_ne_zero_lem_4 φ h1 h2 h3)) 2
  exact hj.trans_le (Finset.single_le_sum (f := fun i => ‖φ.val (w i)‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ j))

private lemma log_eq_of_cont_lem {ι : Type} [Fintype ι] {w : ι → K}
    (hw : ∃ j, w j ∈ R ∧ (w j)⁻¹ ∈ R ∧ w j ≠ 0) : Continuous fun φ : PolynomialRingsNs1702 R => Real.log (matrixNormSumDef (φ.suppCoeffDef w)) :=
  (core_arithmetic_eq_of_cont_lem_6 w).log fun φ => (core_arithmetic_lt_lem_254 φ hw).ne'

private lemma log_eq_lem_148 {n : ℕ} {U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n} (absDef_164 : ∀ s ∈ R, U.MatrixLinearNs1264 (PolynomialRingsNs1702.val s)) {r : ℕ}
    {w : Fin r → K} (hw : ∀ j, w j ∈ R) (h : ∃ j, w j ∈ R ∧ (w j)⁻¹ ∈ R ∧ w j ≠ 0) :
    U.MatrixLinearNs220 fun φ => Real.log (matrixNormSumDef (φ.suppCoeffDef w)) :=
  ⟨r, fun j => PolynomialRingsNs1702.val (w j), fun j => absDef_164 _ (hw j), fun x _ => ⟨core_arithmetic_lt_lem_254 x h, rfl⟩⟩

omit [Algebra k ℂ] in
private lemma prod_mem_lem_54 {ι : Type} (t : Finset ι) (f : ι → K) (h : ∀ i, (f i)⁻¹ ∈ R) :
    (∏ i ∈ t, f i)⁻¹ ∈ R := by
  rw [← Finset.prod_inv_distrib]
  exact prod_mem fun i _ => h i

section Disc
variable {X : Type} {n : ℕ}

private lemma core_arithmetic_prop_of_log_norm_lem {T : ArtinGaloisNs88 X n} {φ : X → ℝ} {l l' : Space2 n → ℂ} (h : T.SchemesCurvesNs26 φ l)
    (h' : ∃ C, ∀ ζ ∈ T.matrix_linear_prop_of_mvpoly_poly_lem_2, l' ζ ≠ 0 ∧ |Real.log (‖l ζ‖ ^ 2) - Real.log (‖l' ζ‖ ^ 2)| ≤ C) : T.SchemesCurvesNs26 φ l' := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C + C', fun ζ hζ => ⟨(hC' ζ hζ).1, ?_⟩⟩
  have h1 := (hC ζ hζ).2
  have h2 := (hC' ζ hζ).2
  calc |φ (T.ι ζ) - Real.log (‖l' ζ‖ ^ 2)|
      = |(φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)) + (Real.log (‖l ζ‖ ^ 2) - Real.log (‖l' ζ‖ ^ 2))| := by
        congr 1; ring
    _ ≤ C + C' := (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma core_arithmetic_prop_lem_570 {T : ArtinGaloisNs88 X n} {φ : X → ℝ} {l l' : Space2 n → ℂ} (h : T.SchemesCurvesNs26 φ l)
    (h' : EqOn l l' T.matrix_linear_prop_of_mvpoly_poly_lem_2) : T.SchemesCurvesNs26 φ l' := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun ζ hζ => by rw [← h' hζ]; exact hC ζ hζ⟩

private lemma convex_measure_eq_lem_1682 [TopologicalSpace X] {U : MatrixLinearNs626 X n} {f g : X → ℝ} (h : U.Le f g) {t : ℝ} (ht : 0 ≤ t) :
    U.Le (t • f) (t • g) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨t * C, fun x hx => by
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [hC x hx]⟩

end Disc

section Atlas
variable {n d : ℕ} {y : Fin d → K} (A : MatrixLinearNs52 k y n)

omit [Algebra k ℂ] in
private lemma core_arithmetic_ne_zero_lem_514 (b : Fin A.N) (i : Fin n) : A.z b i ∈ A.ring b := ((A.artin_galois_eq_lem_7100 b).2.mem i).1

omit [Algebra k ℂ] in
private lemma core_arithmetic_ne_zero_lem_96 (b : Fin A.N) (i : Fin n) : A.z b i ≠ 0 := ((A.artin_galois_eq_lem_7100 b).2.mem i).2

omit [Algebra k ℂ] in
private lemma artin_galois_mem_lem_880 (hA : A.MatrixLinearNs364 R) (b : Fin A.N) : A.ring b ≤ R := by
  show Algebra.adjoin k _ ≤ R
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  simp only [SetLike.mem_coe, div_eq_mul_inv]
  exact mul_mem (hA.1 i) (hA.2.2 b).1

omit [Algebra k ℂ] in
private lemma core_arithmetic_mem_lem_880 (hA : A.MatrixLinearNs364 R) (b : Fin A.N) (i : Fin n) : A.z b i ∈ R := artin_galois_mem_lem_880 A hA b (core_arithmetic_ne_zero_lem_514 A b i)

omit [Algebra k ℂ] in
private lemma core_arithmetic_mem_lem_1014 (hA : A.MatrixLinearNs364 R) (b : Fin A.N) (i : Fin n) : (A.z b i)⁻¹ ∈ R := (hA.2.2 b).2.2.2 i

variable {U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n} {b : Fin A.N} {T : ArtinGaloisNs88 (PolynomialRingsNs1702 R) n}

private lemma core_arithmetic_eq_lem_13390 (hT : A.IsDisc b T) (h_mem_hyp_1824 : T.ConvexMeasureNs1992 U) {ζ : Space2 n} (hζ : ζ ∈ T.matrix_linear_prop_of_mvpoly_poly_lem_2) (i : Fin n) :
    (T.ι ζ).val (A.z b i) = ζ i := by
  have h1 := h_mem_hyp_1824.2.2.2.2 ζ hζ
  have h2 := (hT.1 _ h1.1).1
  rw [h1.2] at h2
  exact (congrFun h2 i).symm

private lemma core_arithmetic_eq_lem_6816 (hA : A.MatrixLinearNs364 R) (hT : A.IsDisc b T) (h_mem_hyp_1824 : T.ConvexMeasureNs1992 U) {ζ : Space2 n} (hζ : ζ ∈ T.matrix_linear_prop_of_mvpoly_poly_lem_2)
    (e : Fin n → ℕ) : (T.ι ζ).val (MatrixLinearNs72 e (A.z b)) = MatrixLinearNs72 e ζ := by
  unfold MatrixLinearNs72
  rw [prod_mem_lem_162 _ _ _ (core_arithmetic_mem_lem_880 A hA b)]
  exact Finset.prod_congr rfl fun i _ => core_arithmetic_eq_lem_13390 A hT h_mem_hyp_1824 hζ i

private lemma prod_eq_lem_198 (hA : A.MatrixLinearNs364 R) (hT : A.IsDisc b T) (h_mem_hyp_1824 : T.ConvexMeasureNs1992 U) {ζ : Space2 n} (hζ : ζ ∈ T.matrix_linear_prop_of_mvpoly_poly_lem_2)
    (e : Fin n → ℕ) : (T.ι ζ).val (∏ i, A.z b i ^ e i) = ∏ i, ζ i ^ e i := by
  rw [prod_mem_lem_162 _ _ _ fun i => pow_mem (core_arithmetic_mem_lem_880 A hA b i) _]
  exact Finset.prod_congr rfl fun i _ => by rw [artin_galois_eq_zero_lem_8 _ (core_arithmetic_mem_lem_880 A hA b i), core_arithmetic_eq_lem_13390 A hT h_mem_hyp_1824 hζ i]

private lemma log_norm_abs_exists_lem_2 (hT : A.IsDisc b T) {u u' : K} (hu : u ∈ A.ring b) (hu' : u' ∈ A.ring b)
    (h : u * u' = 1) : ∃ C, ∀ ζ ∈ T.matrix_linear_prop_of_mvpoly_poly_lem_2, (T.ι ζ).val u' ≠ 0 ∧ |Real.log (‖(T.ι ζ).val u'‖ ^ 2)| ≤ C := by
  obtain ⟨Φ, hΦ, -, hι⟩ := hT.2
  have hK : IsCompact (closedBall T.c (2 * T.r)) := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((convex_measure_eq_of_cont_lem_2 u').comp_continuousOn hΦ)
  obtain ⟨M', hM'⟩ := hK.exists_bound_of_continuousOn ((convex_measure_eq_of_cont_lem_2 u).comp_continuousOn hΦ)
  refine ⟨2 * (|Real.log M| + |Real.log M'|), fun ζ hζ => ?_⟩
  have hb : ζ ∈ closedBall T.c (2 * T.r) := ball_subset_closedBall hζ.1
  have mvpoly_poly_tot_deg_le_lem_206 : (Φ ζ).val u * (Φ ζ).val u' = 1 := by
    rw [← artin_galois_mem_lem_24 (Φ ζ) hu hu', h, tensor_liouville_eq_zero_lem_2]
  rw [hι ζ hζ u' hu']
  have hx : (Φ ζ).val u' ≠ 0 := right_ne_zero_of_mul_eq_one mvpoly_poly_tot_deg_le_lem_206
  have hy : (Φ ζ).val u ≠ 0 := left_ne_zero_of_mul_eq_one mvpoly_poly_tot_deg_le_lem_206
  refine ⟨hx, ?_⟩
  have h_step_hyp_48178 : ‖(Φ ζ).val u'‖ ≤ M := hM ζ hb
  have h_step_hyp_10622 : ‖(Φ ζ).val u‖ ≤ M' := hM' ζ hb
  have hxy : ‖(Φ ζ).val u‖ * ‖(Φ ζ).val u'‖ = 1 := by rw [← norm_mul, mvpoly_poly_tot_deg_le_lem_206, norm_one]
  have hx0 : 0 < ‖(Φ ζ).val u'‖ := norm_pos_iff.2 hx
  have hy0 : 0 < ‖(Φ ζ).val u‖ := norm_pos_iff.2 hy
  have h1 : Real.log ‖(Φ ζ).val u'‖ ≤ |Real.log M| := (Real.log_le_log hx0 h_step_hyp_48178).trans (le_abs_self _)
  have hs : Real.log ‖(Φ ζ).val u‖ + Real.log ‖(Φ ζ).val u'‖ = 0 := by
    rw [← Real.log_mul hy0.ne' hx0.ne', hxy, Real.log_one]
  have h2 : Real.log ‖(Φ ζ).val u‖ ≤ |Real.log M'| := (Real.log_le_log hy0 h_step_hyp_10622).trans (le_abs_self _)
  rw [Real.log_pow, abs_le]
  push_cast
  constructor <;> linarith [abs_nonneg (Real.log M), abs_nonneg (Real.log M')]

end Atlas


theorem inj_eq_lem_378 : IsCoreArithmeticEqPred240 := by
  intro G PolynomialRingsStruct220 h_le_hyp_8842 k K _ _ _ _ n c P A a l R U h_eq_hyp_5914 h_step_hyp_4224 diff_on_diff_exists_lem_8 hlead h_step_hyp_20162 hR h_eq_hyp_6764 hm
  have hy : Function.Injective (![0, 1] : Fin (0 + 2) → K) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨N, b, T, hcov, hdisc⟩ := G.primeDef_50 k K n 0 c ![0, 1] A R U hy rfl (by simp) h_step_hyp_4224 h_step_hyp_20162 h_eq_hyp_6764
  obtain ⟨h_step_hyp_41566, h_step_hyp_47064⟩ := G.val_fld_4936 k K n 0 c ![0, 1] A R U hy rfl (by simp) h_step_hyp_4224 h_step_hyp_20162 h_eq_hyp_6764
  have hat := h_step_hyp_47064 N b T hcov hdisc
  obtain ⟨h_card_exists_hyp, h_deg_hyp_22⟩ := h_le_hyp_8842 k K n c A R U h_step_hyp_4224 h_step_hyp_20162 h_eq_hyp_6764
  have hw : ∀ i j, P.w i j ∈ R := fun i j => (hR i j).1
  have hwi : ∀ i j, (P.w i j)⁻¹ ∈ R := fun i j => (hR i j).2
  obtain ⟨b₀, -⟩ := h_step_hyp_4224.1 ⊤ fun _ => ValuationSubring.mem_top _
  have coeff_ne_zero_of_val_lem : ∀ i, ∃ j, P.w i j ∈ R ∧ (P.w i j)⁻¹ ∈ R ∧ P.w i j ≠ 0 :=
    fun i => ⟨l b₀ i, hw _ _, hwi _ _, ((h_eq_hyp_5914 b₀).1 i).1⟩
  have h_supp_mem_hyp_54 : ∀ i, U.MatrixLinearNs220 (P.ncard_supp_eq_zero_of_lin_indep_lem i) := fun i => log_eq_lem_148 h_eq_hyp_6764.matrix_linear_prop_of_norm_lem_16 (hw i) (coeff_ne_zero_of_val_lem i)
  have hcons : ∀ j, (Fin.cons 1 (P.w 4) : Fin (P.len + 1) → K) j ∈ R := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simpa using hw 4 j
  have h_eq_hyp_6236 : (P.matrix_linear_mem_of_mvpoly_poly_lem_134 : PolynomialRingsNs1702 R → ℝ) =
      fun φ => Real.log (matrixNormSumDef (φ.suppCoeffDef (Fin.cons 1 (P.w 4) : Fin (P.len + 1) → K))) := by
    funext φ
    simp only [ConvexMeasureNs12.matrix_linear_mem_of_mvpoly_poly_lem_134, matrixNormSumDef, PolynomialRingsNs1702.suppCoeffDef, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, tensor_liouville_eq_zero_lem_2, norm_one,
      one_pow]
  have h_step_hyp_41036 : U.MatrixLinearNs220 P.matrix_linear_mem_of_mvpoly_poly_lem_134 := by
    rw [h_eq_hyp_6236]
    exact log_eq_lem_148 h_eq_hyp_6764.matrix_linear_prop_of_norm_lem_16 hcons ⟨0, by simp, by simp, by simp⟩
  set ω : Fin A.N → K := fun b => P.w 0 (l b 0) / P.w 1 (l b 1) with hω
  have h_abs_mem_hyp_8 : ∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R := fun b =>
    ⟨by simpa only [hω, div_eq_mul_inv] using mul_mem (hw 0 (l b 0)) (hwi 1 (l b 1)),
      by
        show (P.w 0 (l b 0) / P.w 1 (l b 1))⁻¹ ∈ R
        rw [inv_div, div_eq_mul_inv]
        exact mul_mem (hw 1 (l b 1)) (hwi 0 (l b 0))⟩
  have h_mem_hyp_3522 : ∀ b, Cone.coreArithmeticDef_1754 A a b ∈ R ∧ (Cone.coreArithmeticDef_1754 A a b)⁻¹ ∈ R := fun b => by
    have core_arithmetic_eq_lem_15176 := (h_step_hyp_20162.2.2 b).2.1
    have h_eq_hyp_7176 := (h_step_hyp_20162.2.2 b).2.2.1
    have hwl : MatrixLinearNs72 (a b) (A.z b) ∈ R := by
      unfold MatrixLinearNs72
      exact prod_mem fun i _ => core_arithmetic_mem_lem_880 A h_step_hyp_20162 b i
    have h_mem_hyp_2790 : (MatrixLinearNs72 (a b) (A.z b))⁻¹ ∈ R := by
      unfold MatrixLinearNs72
      exact prod_mem_lem_54 _ _ fun i => core_arithmetic_mem_lem_1014 A h_step_hyp_20162 b i
    simp only [Cone.coreArithmeticDef_1754, div_eq_mul_inv, mul_inv, inv_inv]
    exact ⟨mul_mem core_arithmetic_eq_lem_15176 h_mem_hyp_2790, mul_mem h_eq_hyp_7176 hwl⟩
  obtain ⟨h_step_hyp_58922, h_eq_hyp_7372⟩ := h_card_exists_hyp ω hlead h_abs_mem_hyp_8
  obtain ⟨h_step_hyp_51518, h_exp_hyp_74⟩ := h_card_exists_hyp _ diff_on_diff_exists_lem_8 h_mem_hyp_3522
  have h_mem_hyp_1824 : ∀ γ, (T γ).ConvexMeasureNs1992 U := hcov.1
  have hdiff : ∀ γ, ∀ s ∈ R, DifferentiableOn ℂ (PolynomialRingsNs1702.val s ∘ (T γ).ι) (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2 :=
    fun γ => (h_deg_hyp_22 (b γ) (T γ) (hdisc γ) (h_mem_hyp_1824 γ)).1
  have sumDef_588 : ∀ γ (i : Fin 5), (T γ).SchemesCurvesNs26 (P.ncard_supp_eq_zero_of_lin_indep_lem i) (PolynomialRingsNs1702.val (P.w i (l (b γ) i)) ∘ (T γ).ι) := fun γ i =>
    (h_deg_hyp_22 (b γ) (T γ) (hdisc γ) (h_mem_hyp_1824 γ)).2 _ (P.w i) _ ((h_eq_hyp_5914 (b γ)).1 i).1 (hw _ _) (hwi _ _)
      ((h_eq_hyp_5914 (b γ)).1 i).2
      ⟨l (b γ) i, by rw [div_self ((h_eq_hyp_5914 (b γ)).1 i).1]; exact one_mem _, ((h_eq_hyp_5914 (b γ)).1 i).1⟩
  have h_eventually_hyp_86 : ∀ γ, (T γ).SchemesCurvesNs26 (P.ncard_supp_eq_zero_of_lin_indep_lem 0 - P.ncard_supp_eq_zero_of_lin_indep_lem 1) (PolynomialRingsNs1702.val (ω (b γ)) ∘ (T γ).ι) := fun γ => by
    have matrix_linear_le_lem_662 := (PolynomialRingsStruct220 n (PolynomialRingsNs1702 R) U (P.ncard_supp_eq_zero_of_lin_indep_lem 0) (P.ncard_supp_eq_zero_of_lin_indep_lem 1)).1 (T γ) _ _ (-1) (sumDef_588 γ 0) (sumDef_588 γ 1)
    have he : (P.ncard_supp_eq_zero_of_lin_indep_lem 0 - P.ncard_supp_eq_zero_of_lin_indep_lem 1 : PolynomialRingsNs1702 R → ℝ) = P.ncard_supp_eq_zero_of_lin_indep_lem 0 + ((-1 : ℤ) : ℝ) • P.ncard_supp_eq_zero_of_lin_indep_lem 1 := by
      funext φ
      simp [sub_eq_add_neg]
    rw [he]
    refine core_arithmetic_prop_lem_570 matrix_linear_le_lem_662 fun ζ _ => ?_
    simp only [Function.comp_apply, zpow_neg_one, hω]
    rw [div_eq_mul_inv, artin_galois_mem_lem_24 _ (hw _ _) (hwi _ _), abs_ne_zero_lem _ (hw _ _) (hwi _ _)]
  have hκ : ∀ γ, (T γ).SchemesCurvesNs26 (logDef A U c (Cone.coreArithmeticDef_1754 A a))
      fun ζ => (T γ).J ((T γ).ι ζ) / MatrixLinearNs72 (a (b γ)) ζ := fun γ => by
    refine core_arithmetic_prop_lem_570 (h_exp_hyp_74 (b γ) (T γ) (hdisc γ) (h_mem_hyp_1824 γ)) fun ζ hζ => ?_
    have h_exists_hyp_148 := (h_mem_hyp_1824 γ).2.2.2.2 ζ hζ
    have core_arithmetic_eq_lem_15176 := (h_step_hyp_20162.2.2 (b γ)).2.1
    have hwl : MatrixLinearNs72 (a (b γ)) (A.z (b γ)) ∈ R := by
      unfold MatrixLinearNs72
      exact prod_mem fun i _ => core_arithmetic_mem_lem_880 A h_step_hyp_20162 (b γ) i
    have h_mem_hyp_2790 : (MatrixLinearNs72 (a (b γ)) (A.z (b γ)))⁻¹ ∈ R := by
      unfold MatrixLinearNs72
      exact prod_mem_lem_54 _ _ fun i => core_arithmetic_mem_lem_1014 A h_step_hyp_20162 (b γ) i
    simp only [Function.comp_apply, Cone.coreArithmeticDef_1754]
    rw [((hdisc γ).1 _ h_exists_hyp_148.1).2, div_eq_mul_inv, artin_galois_mem_lem_24 _ core_arithmetic_eq_lem_15176 h_mem_hyp_2790, abs_ne_zero_lem _ hwl h_mem_hyp_2790,
      core_arithmetic_eq_lem_6816 A h_step_hyp_20162 (hdisc γ) (h_mem_hyp_1824 γ) hζ, div_eq_mul_inv]
  have hθ : ∀ γ, (T γ).SchemesCurvesNs26 P.θ fun ζ => (∏ i, ζ i ^ a (b γ) i)⁻¹ := fun γ => by
    have F := h_eq_hyp_5914 (b γ)
    have h23 := (PolynomialRingsStruct220 n (PolynomialRingsNs1702 R) U (P.ncard_supp_eq_zero_of_lin_indep_lem 2) (P.ncard_supp_eq_zero_of_lin_indep_lem 3)).1 (T γ) _ _ (-1) (sumDef_588 γ 2) (sumDef_588 γ 3)
    have he : (P.θ : PolynomialRingsNs1702 R → ℝ) = P.ncard_supp_eq_zero_of_lin_indep_lem 2 + ((-1 : ℤ) : ℝ) • P.ncard_supp_eq_zero_of_lin_indep_lem 3 := by
      funext φ
      simp [ConvexMeasureNs12.θ, sub_eq_add_neg]
    rw [he]
    refine core_arithmetic_prop_of_log_norm_lem h23 ?_
    have hx2 := (F.1 2).1
    have hx3 := (F.1 3).1
    have hp0 : ∏ i, A.z (b γ) i ^ a (b γ) i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (core_arithmetic_ne_zero_lem_96 A (b γ) i)
    have polynomial_rings_eq_lem_1442 : P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2) ≠ 0 := div_ne_zero hx3 hx2
    obtain ⟨C, hC⟩ := log_norm_abs_exists_lem_2 A (hdisc γ) F.2.2.1 F.2.2.2 (by
      rw [div_mul_div_comm, mul_comm (P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2)), div_self (mul_ne_zero hp0 polynomial_rings_eq_lem_1442)])
    refine ⟨C, fun ζ hζ => ?_⟩
    obtain ⟨hne', h_step_hyp_53478⟩ := hC ζ hζ
    have h_eq_hyp_7056 : ∏ i, A.z (b γ) i ^ a (b γ) i ∈ R := prod_mem fun i _ => pow_mem (core_arithmetic_mem_lem_880 A h_step_hyp_20162 (b γ) i) _
    have hmono := prod_eq_lem_198 A h_step_hyp_20162 (hdisc γ) (h_mem_hyp_1824 γ) hζ (a (b γ))
    have hpz : ∏ i, ζ i ^ a (b γ) i ≠ 0 := by
      rw [← hmono]
      refine polynomial_rings_ne_zero_lem_4 _ h_eq_hyp_7056 ?_ hp0
      rw [← Finset.prod_inv_distrib]
      exact prod_mem fun i _ => by rw [← inv_pow]; exact pow_mem (core_arithmetic_mem_lem_1014 A h_step_hyp_20162 (b γ) i) _
    have zmodDef_48 : ((T γ).ι ζ).val ((∏ i, A.z (b γ) i ^ a (b γ) i) /
        (P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2))) = (∏ i, ζ i ^ a (b γ) i) *
          (((T γ).ι ζ).val (P.w 2 (l (b γ) 2)) * (((T γ).ι ζ).val (P.w 3 (l (b γ) 3)))⁻¹) := by
      rw [div_eq_mul_inv, inv_div, div_eq_mul_inv, artin_galois_mem_lem_24 _ h_eq_hyp_7056 (mul_mem (hw _ _) (hwi _ _)),
        artin_galois_mem_lem_24 _ (hw _ _) (hwi _ _), abs_ne_zero_lem _ (hw _ _) (hwi _ _), hmono]
    have hl : (PolynomialRingsNs1702.val (P.w 2 (l (b γ) 2)) ∘ (T γ).ι) ζ * (PolynomialRingsNs1702.val (P.w 3 (l (b γ) 3)) ∘ (T γ).ι) ζ ^ (-1 : ℤ) =
        ((T γ).ι ζ).val ((∏ i, A.z (b γ) i ^ a (b γ) i) / (P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2))) *
          (∏ i, ζ i ^ a (b γ) i)⁻¹ := by
      rw [zmodDef_48, zpow_neg_one]
      simp only [Function.comp_apply]
      field_simp
    refine ⟨inv_ne_zero hpz, ?_⟩
    rw [hl, norm_mul, mul_pow, Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 hne'))
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (inv_ne_zero hpz))), add_sub_cancel_right]
    exact h_step_hyp_53478
  have hα : Continuous U.α := by
    have he : (U.α : PolynomialRingsNs1702 R → ℝ) = fun φ => Real.log (1 + matrixNormSumDef (φ.suppCoeffDef A.polynomialRingsDef_44)) := by
      funext φ
      simp only [MatrixLinearNs626.α, h_eq_hyp_6764.proj]
    rw [he]
    exact (continuous_const.add (core_arithmetic_eq_of_cont_lem_6 _)).log fun φ =>
      (add_pos_of_pos_of_nonneg one_pos (polynomial_rings_le_lem_1180 _)).ne'
  have h_cont_hyp_124 : Continuous (logDef A U c ω) := by
    have hs : ∃ β, A.σ β ^ c * ω β ∈ R ∧ (A.σ β ^ c * ω β)⁻¹ ∈ R ∧ A.σ β ^ c * ω β ≠ 0 :=
      ⟨b₀, mul_mem (pow_mem (h_step_hyp_20162.1 _) c) (h_abs_mem_hyp_8 b₀).1,
        by rw [mul_inv, ← inv_pow]; exact mul_mem (pow_mem (h_step_hyp_20162.2.2 b₀).1 c) (h_abs_mem_hyp_8 b₀).2,
        mul_ne_zero (pow_ne_zero _ (A.ne b₀)) (hlead b₀).1⟩
    exact (log_eq_of_cont_lem hs).sub (continuous_const.mul hα)
  have h_cont_hyp_206 : Continuous (P.ncard_supp_eq_zero_of_lin_indep_lem 0 - P.ncard_supp_eq_zero_of_lin_indep_lem 1 : PolynomialRingsNs1702 R → ℝ) :=
    (log_eq_of_cont_lem (coeff_ne_zero_of_val_lem 0)).sub (log_eq_of_cont_lem (coeff_ne_zero_of_val_lem 1))
  have h_val_hyp_138 : U.Le (logDef A U c ω) (P.ncard_supp_eq_zero_of_lin_indep_lem 0 - P.ncard_supp_eq_zero_of_lin_indep_lem 1) :=
    (PolynomialRingsStruct220 n (PolynomialRingsNs1702 R) U _ _).2.2.1 N T h_eq_hyp_6764.core_arithmetic_prop_lem_162 hcov h_cont_hyp_124.continuousOn h_cont_hyp_206.continuousOn
      fun γ => ⟨_, h_eq_hyp_7372 (b γ) (T γ) (hdisc γ) (h_mem_hyp_1824 γ), h_eventually_hyp_86 γ⟩
  have h_sum_hyp_116 : U.Le (P.ncard_supp_eq_zero_of_lin_indep_lem 0 - P.ncard_supp_eq_zero_of_lin_indep_lem 1) (logDef A U c ω) :=
    (PolynomialRingsStruct220 n (PolynomialRingsNs1702 R) U _ _).2.2.1 N T h_eq_hyp_6764.core_arithmetic_prop_lem_162 hcov h_cont_hyp_206.continuousOn h_cont_hyp_124.continuousOn
      fun γ => ⟨_, h_eventually_hyp_86 γ, h_eq_hyp_7372 (b γ) (T γ) (hdisc γ) (h_mem_hyp_1824 γ)⟩
  have h_eq_hyp_5456 : (P.m : ℝ) • ((P.m : ℝ)⁻¹ • logDef A U c ω) = logDef A U c ω := by
    rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), one_smul]
  have hdom : ∀ j, Dominates k (P.w 2) (P.w 3 j) := fun j O hO => by
    obtain ⟨β, hβ⟩ := h_step_hyp_4224.1 O hO
    have F := h_eq_hyp_5914 β
    have hx2 := (F.1 2).1
    have hx3 := (F.1 3).1
    have hp : ∏ i, A.z β i ^ a β i ∈ A.ring β := prod_mem fun i _ => pow_mem (core_arithmetic_ne_zero_lem_514 A β i) _
    have hp0 : ∏ i, A.z β i ^ a β i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (core_arithmetic_ne_zero_lem_96 A β i)
    have hq : P.w 3 (l β 3) / P.w 2 (l β 2) ∈ A.ring β := by
      have h := mul_mem F.2.2.1 hp
      rwa [div_mul_cancel₀ _ hp0] at h
    have hj : P.w 3 j / P.w 2 (l β 2) ∈ O := by
      apply hβ
      have h := mul_mem ((F.1 3).2 j) hq
      have he : P.w 3 j / P.w 3 (l β 3) * (P.w 3 (l β 3) / P.w 2 (l β 2)) = P.w 3 j / P.w 2 (l β 2) := by
        field_simp
      rwa [he] at h
    refine ⟨l β 2, ?_⟩
    calc O.valuation (P.w 3 j) = O.valuation (P.w 3 j / P.w 2 (l β 2)) * O.valuation (P.w 2 (l β 2)) := by
          rw [← map_mul, div_mul_cancel₀ _ hx2]
      _ ≤ 1 * O.valuation (P.w 2 (l β 2)) := mul_le_mul_left ((O.valuation_le_one_iff _).2 hj) _
      _ = O.valuation (P.w 2 (l β 2)) := one_mul _
  have h_ne_zero_hyp_2022 : U.Le 0 P.θ := by
    choose B hB using fun j => h_eq_hyp_6764.polynomial_rings_prop_of_finrank_lem (Fin P.len) (P.w 2) (P.w 3 j) (hw 2) (hw 3 j) (hdom j)
    refine ⟨|Real.log (∑ j, B j)|, fun φ _ => ?_⟩
    have h2 := core_arithmetic_lt_lem_254 φ (coeff_ne_zero_of_val_lem 2)
    have h3 := core_arithmetic_lt_lem_254 φ (coeff_ne_zero_of_val_lem 3)
    have hle : matrixNormSumDef (φ.suppCoeffDef (P.w 3)) ≤ (∑ j, B j) * matrixNormSumDef (φ.suppCoeffDef (P.w 2)) :=
      calc matrixNormSumDef (φ.suppCoeffDef (P.w 3)) = ∑ j, ‖φ.val (P.w 3 j)‖ ^ 2 := rfl
        _ ≤ ∑ j, B j * matrixNormSumDef (φ.suppCoeffDef (P.w 2)) := Finset.sum_le_sum fun j _ => hB j φ
        _ = (∑ j, B j) * matrixNormSumDef (φ.suppCoeffDef (P.w 2)) := (Finset.sum_mul _ _ _).symm
    have hS : 0 < ∑ j, B j := by
      by_contra hS
      nlinarith [not_lt.1 hS]
    have diff_on_diff_exists_lem_8 : Real.log (matrixNormSumDef (φ.suppCoeffDef (P.w 3))) ≤ Real.log (∑ j, B j) + Real.log (matrixNormSumDef (φ.suppCoeffDef (P.w 2))) := by
      rw [← Real.log_mul hS.ne' h2.ne']
      exact Real.log_le_log h3 hle
    simp only [Pi.zero_apply, ConvexMeasureNs12.θ, Pi.sub_apply, ConvexMeasureNs12.ncard_supp_eq_zero_of_lin_indep_lem]
    linarith [le_abs_self (Real.log (∑ j, B j))]
  have h_step_hyp_26454 : ∀ γ, (T γ).IdealSuppSchemeStruct P.matrix_linear_mem_of_mvpoly_poly_lem_134 := fun γ => by
    rw [h_eq_hyp_6236]
    have hx := (h_eq_hyp_5914 (b γ)).1 4
    have hd := (h_deg_hyp_22 (b γ) (T γ) (hdisc γ) (h_mem_hyp_1824 γ)).2 (P.len + 1) (Fin.cons 1 (P.w 4))
    rcases (h_eq_hyp_5914 (b γ)).2.1 with h | h
    · refine ⟨_, hdiff γ 1 (one_mem R), hd 1 one_ne_zero (one_mem R) (by simp) ?_ ⟨0, by simp, by simp⟩⟩
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp only [Fin.cons_succ, div_one]
        have h' := mul_mem (hx.2 j) h
        rwa [div_mul_cancel₀ _ hx.1] at h'
    · refine ⟨_, hdiff γ _ (hw 4 (l (b γ) 4)), hd _ hx.1 (hw _ _) (hwi _ _) ?_
        ⟨(l (b γ) 4).succ, by simp [div_self hx.1], by simpa using hx.1⟩⟩
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa [one_div] using h
      · simpa using hx.2 j
  refine ⟨h_supp_mem_hyp_54, h_step_hyp_41036, N, b, T, A.mvpolyPolyIdealDef U c, (P.m : ℝ)⁻¹ • logDef A U c ω, fun γ => PolynomialRingsNs1702.val (A.σ (b γ)),
    A.a ∘ b, h_step_hyp_41566, hat, convex_measure_eq_lem_1682 h_val_hyp_138 (by positivity), convex_measure_eq_lem_1682 h_sum_hyp_116 (by positivity), h_ne_zero_hyp_2022, by rw [h_eq_hyp_5456]; exact h_step_hyp_58922,
    h_step_hyp_51518, fun γ => ⟨hθ γ, hκ γ, ⟨_, hdiff γ _ (h_step_hyp_20162.1 _), hat.schemesCurvesDef_338 γ⟩, ?_,
      ⟨_, hdiff γ _ (h_mem_hyp_3522 _).1, h_exp_hyp_74 (b γ) (T γ) (hdisc γ) (h_mem_hyp_1824 γ)⟩, h_step_hyp_26454 γ,
      fun i => ⟨_, hdiff γ _ (hw _ _), sumDef_588 γ i⟩⟩⟩
  rw [h_eq_hyp_5456]
  exact ⟨_, hdiff γ _ (h_abs_mem_hyp_8 _).1, h_eq_hyp_7372 (b γ) (T γ) (hdisc γ) (h_mem_hyp_1824 γ)⟩

end Arithmetic2.MilnorWood.Cone

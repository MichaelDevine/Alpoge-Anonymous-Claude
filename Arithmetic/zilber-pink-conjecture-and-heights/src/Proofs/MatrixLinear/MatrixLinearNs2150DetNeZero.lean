import Proofs.MatrixLinear.MatrixLinearNs2150Indicator

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.MatrixLinearNs2150
open Matrix Complex PureShimura PureShimura.L MixedShimura.S CoreArithmeticNs3622
open MatrixLinearNs2372 (artinGaloisDef_1040 AbelianHeightsNs14 ArtinGaloisNs1088 PolynomialRingsNs660 matrixDef_792 matrixDef_106)
open OptimalSubvarieties (linearRecurrenceDef matrixLinearDef_962 MatrixLinearNs2262 MatrixLinearNs1734 IsMatrixLinearIffPred110 IsMatrixLinearIffPred122 IsMatrixLinearIffPred138 IsDetIffPred6 matrix_linear_eq_lem_9940 matrixMatrixDef_14)
variable {n g r k : ℕ} {D : SchemesCurvesNs262 n} {μ₀ μ x y s s' : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲)

section
variable (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D)
include artinGaloisDef_260 h₀
theorem det_ne_zero_lem_44 {F F' : MatrixLinearNs718 D μ₀} (f : IsFrame D μ₀ μ F) (f' : IsFrame D μ₀ μ F') :
    ∃ u : CoreArithmeticNs1920 (matrixLinearDef_510 D μ₀) ℂ, u.det ≠ 0 ∧ of F' = of F * u := by
  have k : ∀ {F F' : MatrixLinearNs718 D μ₀}, IsFrame D μ₀ μ F → IsFrame D μ₀ μ F' → ∃ (R : Matrix (Fin n) (Fin (matrixLinearDef_510 D μ₀)) ℂ) (u : CoreArithmeticNs1920 (matrixLinearDef_510 D μ₀) ℂ),
      (of F)ᵀ * R = 1 ∧ of F' = of F * u := fun {F F'} f f' => by
    obtain ⟨R, a⟩ := artin_galois_eq_zero_lem_558 (((rank_transpose _).trans f.2.2).trans (Fintype.card_fin _).symm)
    refine ⟨R, ((of F')ᵀ * R)ᵀ, a, transpose_injective (matrix_eq_lem_776 fun x => ?_)⟩
    rw [transpose_mul, transpose_transpose, ← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, matrix_linear_iff_lem_736 artinGaloisDef_260 h₀ f',
      ← matrix_linear_iff_lem_736 artinGaloisDef_260 h₀ f, mulVec_sub, mulVec_mulVec ((of F)ᵀ *ᵥ x), a, one_mulVec, sub_self]
  obtain ⟨R, u, a, b⟩ := k f f'
  obtain ⟨-, u', -, b'⟩ := k f' f
  replace a := congrArg transpose a
  rw [transpose_mul, transpose_transpose, transpose_one] at a
  exact ⟨u, (isUnit_det_of_right_inverse (B := u') (by
    rw [← one_mul u, ← a, Matrix.mul_assoc Rᵀ, ← b, Matrix.mul_assoc, ← b'])).ne_zero, b⟩
theorem submodule_eq_lem_74 (h : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : ∃ F, IsFrame D μ₀ μ F := by
  have : Module.finrank ℂ (LinearMap.ker (ad D.L ℂ μ + 1)ᵀ.mulVecLin) = matrixLinearDef_510 D μ₀ := by
    have a := (ad D.L ℂ μ + 1)ᵀ.mulVecLin.finrank_range_add_finrank_ker
    have b := artinGaloisDef_56 artinGaloisDef_260 h₀ h
    rw [← rank_transpose] at b
    rw [Module.finrank_fin_fun] at a
    unfold rank at b
    omega
  let b := Module.finBasisOfFinrankEq ℂ _ this
  refine ⟨fun i j => (b j).1 i, h, Matrix.ext fun i j => eq_neg_of_add_eq_zero_left ?_, (rank_transpose _).symm.trans
    ((LinearIndependent.rank_matrix (b.linearIndependent.map' _ (Submodule.ker_subtype _))).trans (Fintype.card_fin _))⟩
  have : ∀ z, (ad D.L ℂ μ + 1)ᵀ *ᵥ z = 0 → (ad D.L ℂ μ)ᵀ *ᵥ z + z = 0 := fun z a => by
    rwa [transpose_add, transpose_one, add_mulVec, one_mulVec] at a
  exact congrFun (this _ (b j).2) i
theorem mvpoly_poly_matrix_mem_lem_10 (MatrixLinearNs2616 : IsDetIffPred6) (hc : Lie.IsFinrankClosedConvexExistsPred) (matrix_linear_prop_lem_1014 : AbelianHeightsNs16.IsMatrixLinearExistsPred404) (h : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) :
    ∃ L : Matrix (Fin n) (Fin (matrixLinearDef_510 D μ₀)) (MvPolynomial (OptimalSubvarieties.EuclideanPlaneR2 (g + r) ⊕ Fin B.D.n) ℂ),
      IsFrame D μ₀ μ (L.map (MvPolynomial.eval (diff_deriv_eq_lem (e.σ μ))) :) ∧ ∀ ν ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀,
        (ad D.L ℂ ν)ᵀ * L.map (MvPolynomial.eval (diff_deriv_eq_lem (e.σ ν))) = -L.map (MvPolynomial.eval (diff_deriv_eq_lem (e.σ ν))) := by
  obtain ⟨B₀, _, _, _, -, -, -, fr⟩ := matrix_linear_prop_lem_1014 B.D
  obtain ⟨F, f⟩ := submodule_eq_lem_74 artinGaloisDef_260 h₀ h
  let T := fun c : OptimalSubvarieties.EuclideanPlaneR2 (g + r) ⊕ Fin B.D.n → ℂ => (of fun i j => c (.inl (i, j)) : ArtinGaloisNs1088 (g + r))
  let N := fun c : OptimalSubvarieties.EuclideanPlaneR2 (g + r) ⊕ Fin B.D.n → ℂ => fromRows ((B.D.e2 (c ∘ .inr) * of B₀)ᵀ * matrix_linear_mem_lem_2370 B.D.L ℂ * mvpolyPolyMvpolyDef_106 ℂ e.α)
    (of fun (p : OptimalSubvarieties.EuclideanPlaneR2 (g + r)) a => Y e (T c) (Pi.single a 1) p.1 p.2)
  have ap : ∀ ν x, N (diff_deriv_eq_lem (e.σ ν)) *ᵥ x = Sum.elim (((AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ (e.σ ν).2)ᵀ * matrix_linear_mem_lem_2370 B.D.L ℂ * mvpolyPolyMvpolyDef_106 ℂ e.α) *ᵥ x)
      fun p => Y e (e.σ ν).1 x p.1 p.2 := fun ν x => (fromRows_mulVec _ _ _).trans (congrArg _ (funext fun p => by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp only [mulVec, dotProduct, of_apply, Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _))
  have n0 : ∀ ν ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, N (diff_deriv_eq_lem (e.σ ν)) * (ad D.L ℂ ν + 1) = 0 := fun ν m => matrix_eq_lem_776 fun z => by
    have : (AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ (e.σ ν).2)ᵀ * matrix_linear_mem_lem_2370 B.D.L ℂ * mvpolyPolyMvpolyDef_106 ℂ e.α * (ad D.L ℂ ν + 1) = 0 := matrix_linear_eq_zero_lem_776 e m (fr _ (matrix_linear_mem_lem_804 e m).2.1).1
    rw [← mulVec_mulVec, ap, mulVec_mulVec, this, matrix_linear_eq_zero_lem_1250 e MatrixLinearNs2616 m]
    ext (i | i) <;> simp
  obtain ⟨k, hk⟩ := computable_abs_exists_lem (toLin' (of F)ᵀ) (toLin' (N (diff_deriv_eq_lem (e.σ μ)))) fun x z => by
    obtain ⟨x', w, a, rfl⟩ := split e MatrixLinearNs2616 h x
    rw [toLin'_apply, mulVec_add, mulVec_mulVec, n0 μ h, zero_mulVec, add_zero, ap] at z
    rw [matrix_linear_eq_zero_lem_1580 e (matrix_linear_eq_zero_lem_1094 e MatrixLinearNs2616 h a (Matrix.ext fun i j => congrFun z (.inr (i, j))))
      (matrix_linear_eq_zero_lem_1346 e h (fr _ (matrix_linear_mem_lem_804 e h).2.1).1 hc a (funext fun i => congrFun z (.inl i))), zero_add]
    exact (matrix_linear_iff_lem_736 artinGaloisDef_260 h₀ f).2 ⟨w, rfl⟩
  have pa : PolynomialRingsRingNs fun c : OptimalSubvarieties.EuclideanPlaneR2 (g + r) ⊕ Fin B.D.n → ℂ => ad B.D.L ℂ (c ∘ .inr) :=
    (PolynomialRingsRingNs.matrix_linear_prop_of_mvpoly_poly_lem_16 (matrixDef_478 B.D.L ℂ ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr)).congr fun c => (matrix_linear_eq_lem_13338 _).symm
  have combinatorics_graph_eq_lem_5482 : PolynomialRingsRingNs fun c : OptimalSubvarieties.EuclideanPlaneR2 (g + r) ⊕ Fin B.D.n → ℂ => B.D.e2 (c ∘ .inr) :=
    (((PolynomialRingsRingNs.k 1).add pa).add ((PolynomialRingsRingNs.k ((2 : ℂ)⁻¹ • 1)).mul (pa.mul pa))).congr fun c => by rw [PolynomialRingsNs280.e2, smul_one_mul, pow_two]
  have contDef_4 : PolynomialRingsRingNs fun c => matrixDef_792 (T c) := .artinGaloisDef_934 (by
    rintro i (j | j)
    exacts [⟨.C ((1 : ArtinGaloisNs1088 _) i j), fun _ => MvPolynomial.eval_C _⟩, ⟨-.X (.inl (i, j)), fun _ => by simp [matrixDef_792, T]⟩])
  have core_arithmetic_exists_lem_564 : PolynomialRingsRingNs fun c => matrixDef_106 (T c) := .artinGaloisDef_934 (by
    rintro (i | i) j
    exacts [⟨.X (.inl (i, j)), fun _ => MvPolynomial.eval_X _⟩, ⟨.C ((1 : ArtinGaloisNs1088 _) i j), fun _ => MvPolynomial.eval_C _⟩])
  have matrix_linear_eq_lem_1198 : PolynomialRingsRingNs N := .artinGaloisDef_934 (by
    rintro (i | p) a
    exacts [(((combinatorics_graph_eq_lem_5482.mul (.k (of B₀))).mvpoly_poly_eq_lem_4.mul (.k (matrix_linear_mem_lem_2370 B.D.L ℂ))).mul (.k (mvpolyPolyMvpolyDef_106 ℂ e.α))).mvpoly_poly_matrix_exists_lem_10 i a,
      ((contDef_4.mul (.k (matrix_linear_eq_lem_5424 e (Pi.single a 1)))).mul core_arithmetic_exists_lem_564).mvpoly_poly_matrix_exists_lem_10 p.1 p.2])
  obtain ⟨L, hL⟩ := ((PolynomialRingsRingNs.k (LinearMap.toMatrix' k)).mul matrix_linear_eq_lem_1198).mvpoly_poly_eq_lem_4
  refine ⟨L, ?_, fun ν m => ?_⟩
  · have : (of F)ᵀ = LinearMap.toMatrix' k * N (diff_deriv_eq_lem (e.σ μ)) := matrix_eq_lem_776 fun x => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]; exact hk x
    rw [hL]; beta_reduce; rw [← this]; exact f
  · have := n0 ν m
    rw [Matrix.mul_add, Matrix.mul_one, add_eq_zero_iff_eq_neg] at this
    rw [hL, ← transpose_mul, Matrix.mul_assoc, this, Matrix.mul_neg, transpose_neg]
end
theorem core_arithmetic_lt_lem_330 {a b E : Type} [Fintype a] [Fintype b] [NormedAddCommGroup E] [NormedSpace ℂ E] (Λ : Matrix a b ℂ →ₗ[ℂ] E) :
    ∃ K, 0 ≤ K ∧ ∀ m : Matrix a b ℝ, ‖Λ (matrixMatrixDef_14 m)‖ ≤ K * ∑ i, ∑ j, |m i j| := by
  classical
  refine ⟨∑ p : a × b, ‖Λ (single p.1 p.2 1)‖, by positivity, fun m => ?_⟩
  rw [matrix_eq_sum_single (matrixMatrixDef_14 m), map_sum, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [map_sum, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [← mul_one (matrixMatrixDef_14 m i j), ← smul_eq_mul, ← smul_single, map_smul, norm_smul, mul_comm]
  exact mul_le_mul (Finset.single_le_sum (f := fun p : a × b => ‖Λ (single p.1 p.2 1)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ (i, j))) (norm_real _).le (norm_nonneg _) (by positivity)
theorem linear_recurrence_exists_lem_120 (h : s ∈ G D ℂ k) : re ∘ s ∈ G D ℝ k ∧ im ∘ s ∈ G D ℝ k := by
  rw [submodule_iff_lem_66, ← matrix_eq_lem_550 ofRealHom] at h
  refine ⟨submodule_iff_lem_66.2 (funext fun i => ?_), submodule_iff_lem_66.2 (funext fun i => ?_)⟩
  · simpa [mulVec, dotProduct] using congrArg re (congrFun h i)
  · simpa [mulVec, dotProduct] using congrArg im (congrFun h i)
theorem complex_analytic_mem_lem_166 {a : CoreArithmeticNs1920 n ℝ} (h : IsMatrixLinearEqPred634 D μ₀ a) (m : s ∈ G D ℂ 2) : a.map ofReal *ᵥ s = s := by
  rw [matrix_iff_lem_172 s, mulVec_add, mulVec_smul, ← matrix_linear_eq_of_matrix_lem_1158, ← matrix_linear_eq_of_matrix_lem_1158, h.2.2.1 _ (linear_recurrence_exists_lem_120 m).1, h.2.2.1 _ (linear_recurrence_exists_lem_120 m).2]
theorem norm_eq_lem_218 (t : IsPolynomialRingsEqPred490 n ℝ) : (1 + ad D.L ℝ t).map ofReal = 1 + ad D.L ℂ (mvpoly_poly_eq_lem_10 t) := by
  rw [Matrix.map_add _ ofReal_add, Matrix.map_one _ ofReal_zero ofReal_one, matrix_eq_lem_400]
theorem matrix_linear_eq_zero_lem_306 (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) {t : IsPolynomialRingsEqPred490 n ℝ} (m : t ∈ G D ℝ 2) : IsMatrixLinearEqPred634 D μ₀ (1 + ad D.L ℝ t) := by
  have c : mvpoly_poly_eq_lem_10 t ∈ G D ℂ 2 := matrix_linear_mem_lem_1398 ofRealHom m
  refine ⟨(isUnit_det_of_right_inverse (matrix_linear_eq_lem_1814 m).2).ne_zero, (matrix_linear_eq_lem_1814 m).1, fun s q => by
    rw [add_mulVec, one_mulVec, matrix_linear_eq_zero_lem_1064 m q, add_zero], ?_⟩
  rw [norm_eq_lem_218]
  exact (Set.image_subset_iff.2 fun μ q => ((artinGaloisDef_260 n D μ₀ h₀).2.1 μ q).1 _ c).antisymm fun μ q =>
    ⟨_, ((artinGaloisDef_260 n D μ₀ h₀).2.1 μ q).1 _ (neg_mem c), (mulVec_mulVec _ _ _).trans (by rw [(matrix_linear_eq_lem_1814 c).2, one_mulVec])⟩
theorem core_arithmetic_eq_lem_590 {m : ℕ} (t : IsPolynomialRingsEqPred490 m ℝ) : star (mvpoly_poly_eq_lem_10 t) = mvpoly_poly_eq_lem_10 t := funext fun _ => conj_ofReal _
section
variable (MatrixLinearNs328 : IsMatrixLinearIffPred110) (MatrixLinearNs2616 : IsDetIffPred6) (l1 : MatrixLinearNs2372.coefficientNorm)
include MatrixLinearNs328 MatrixLinearNs2616 l1
theorem submoduleDef_176 (h : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : matrix_linear_eq_lem_5424 e (ad D.L ℂ μ *ᵥ star μ) = linearRecurrenceDef 0 0 0 ((2 * I) • matrixMatrixDef_14 ((OptimalSubvarieties.matrixLinearDef_1370 (e.σ μ).1).map im)) ∧
    ad D.L ℂ μ *ᵥ star μ ∈ G D ℂ 2 := by
  have a : mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ ad D.L ℂ μ *ᵥ star μ = 0 := by
    rw [matrix_linear_eq_zero_lem_406, show mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ star μ = star (mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ μ) by ext; simp [mvpolyPolyMvpolyDef_106, mulVec, dotProduct], (matrix_linear_mem_lem_804 e h).2.2.1, star_smul,
      core_arithmetic_eq_lem_590, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, matrix_linear_eq_zero_lem_986, smul_zero, smul_zero]
  refine (and_iff_left_of_imp fun b => inj e ((convexMeasureDef_68 e MatrixLinearNs328 abs_prod_exists_lem_2 b).trans ?_) ?_).2 ?_
  · rw [map_smul, b, matrix_linear_eq_lem_9470 _ _ _ _ MatrixLinearNs328]; simp
  · rw [W, matrix_linear_eq_zero_lem_406, mulVec_smul, a, mulVec_zero, smul_zero]
  have c : -(2 * I) • matrix_linear_eq_lem_5424 e (star μ) = (OptimalSubvarieties.matrixLinearDef_1292 (e.σ μ).1).map (starRingEnd ℂ) := by
    rw [(matrix_linear_mem_lem_804 e h).2.2.2]; ext; simp [matrix_linear_eq_lem_5424, Fintype.linearCombination_apply, Matrix.sum_apply, OptimalSubvarieties.toC, map_ofNat]
  refine smul_right_injective _ polynomialRingsDef_1182 (smul_right_injective _ (neg_ne_zero.2 polynomialRingsDef_1182) ?_)
  have p := matrix_linear_ne_zero_lem_456 e l1 h
  have q := (MatrixLinearNs2616 g r _ (matrix_linear_mem_lem_804 e h).1).2.2.1
  beta_reduce
  rw [← core_arithmetic_mem_lem_848 e h, smul_sub, ← mul_smul_comm, ← smul_mul_assoc, c, matrix_linear_eq_lem_9470 _ _ _ _ MatrixLinearNs328, matrix_linear_eq_lem_9470 _ _ _ _ MatrixLinearNs328]
  generalize (e.σ μ).1 = T at *
  have q' : (OptimalSubvarieties.matrixLinearDef_1292 T).map (starRingEnd ℂ) = linearRecurrenceDef (-I) (matrixMatrixDef_14 (MatrixLinearNs2372.artinGaloisDef_132 (OptimalSubvarieties.tau_2 T))) (-I • matrixMatrixDef_14 (OptimalSubvarieties.polynomial_rings_eq_lem_2610 T) - matrixMatrixDef_14 (MatrixLinearNs2372.artinGaloisDef_132 (OptimalSubvarieties.tau_2 T) * OptimalSubvarieties.polynomial_rings_eq_lem_2610 T))
      (-(2 * I) • (OptimalSubvarieties.matrixLinearDef_1370 T - (2 * I) • matrixMatrixDef_14 ((OptimalSubvarieties.matrixLinearDef_1370 T).map im)) - (2 : ℂ)⁻¹ • matrixMatrixDef_14 (matrixLinearDef_962 (OptimalSubvarieties.polynomial_rings_eq_lem_2610 T) (MatrixLinearNs2372.artinGaloisDef_132 (OptimalSubvarieties.tau_2 T) * OptimalSubvarieties.polynomial_rings_eq_lem_2610 T))) := by
    rw [q, matrix_linear_eq_lem_10452, conj_I]
    congr 1 <;> ext i j <;> simp [matrixMatrixDef_14, map_ofNat]
    linear_combination (norm := (push_cast; ring1)) -sub_conj (OptimalSubvarieties.matrixLinearDef_1370 T i j)
  rw [q', q, ((MatrixLinearNs328 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 p p, show matrixMatrixDef_14 (matrixLinearDef_962 _ _) = matrixLinearDef_962 (matrixMatrixDef_14 _) (matrixMatrixDef_14 _) from matrix_linear_eq_lem_6560 ofRealHom _ _,
    show matrixMatrixDef_14 (MatrixLinearNs2372.artinGaloisDef_132 (OptimalSubvarieties.tau_2 T) * OptimalSubvarieties.polynomial_rings_eq_lem_2610 T) = matrixMatrixDef_14 _ * matrixMatrixDef_14 _ from matrix_eq_lem_2990 _ _]
  congr 1
  · simp
  · simp
  · simp only [Matrix.mul_sub, Matrix.mul_smul]; module
  · simp only [matrixLinearDef_962, transpose_sub, transpose_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]; module
theorem norm_abs_sum_exists_lem (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) : ∃ (l : AbelianHeightsNs14 (g + r) ℂ × IsPolynomialRingsEqPred490 B.D.n ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 n ℂ) (C : ℝ), ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀,
    μ = l (OptimalSubvarieties.matrixLinearDef_1292 (e.σ μ).1, mvpoly_poly_eq_lem_10 (e.σ μ).2) ∧ ∃ a t, IsMatrixLinearEqPred634 D μ₀ a ∧ t ∈ G D ℝ 2 ∧ μ = a.map ofReal *ᵥ μ₀ + I • mvpoly_poly_eq_lem_10 t ∧
      ‖t‖ ≤ C * (1 + ∑ i, ∑ j, |(OptimalSubvarieties.matrixLinearDef_1370 (e.σ μ).1 i j).im|) ∧ ∀ F, IsFrame D μ₀ μ₀ F → IsFrame D μ₀ (a.map ofReal *ᵥ μ₀)
        ((a⁻¹.map ofReal)ᵀ * of F :) ∧ IsFrame D μ₀ μ ((1 + ad D.L ℂ (-(I • mvpoly_poly_eq_lem_10 t)))ᵀ * ((a⁻¹.map ofReal)ᵀ * of F) :) := by
  obtain ⟨l, hl⟩ := (LinearMap.prod ((2 * I) • matrix_linear_eq_lem_5424 e) (I • (mvpolyPolyMvpolyDef_106 ℂ e.α).mulVecLin)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x z => matrix_linear_eq_zero_lem_1580 e ((smul_eq_zero.1 (congrArg Prod.fst z)).resolve_left polynomialRingsDef_1182)
      ((smul_eq_zero.1 (congrArg Prod.snd z)).resolve_left I_ne_zero))
  replace hl : ∀ x, l ((2 * I) • matrix_linear_eq_lem_5424 e x, I • mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ x) = x := LinearMap.congr_fun hl
  let E : MatrixLinearNs1734 r ℂ →ₗ[ℂ] AbelianHeightsNs14 (g + r) ℂ :=
    { toFun S := linearRecurrenceDef 0 0 0 ((2 * I) • S)
      map_add' _ _ := by simp [matrix_linear_eq_lem_13358 _ _ _ _ MatrixLinearNs328]
      map_smul' t _ := by simp [matrix_linear_eq_lem_9470 _ _ _ _ MatrixLinearNs328, smul_comm t] }
  let Λ := l ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ E
  obtain ⟨K, K0, hK⟩ := core_arithmetic_lt_lem_330 Λ
  have m₀ : μ₀ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := mem_connectedComponentIn h₀
  have nu : ∀ ν ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ s ∈ G D ℂ 2, (1 + ad D.L ℂ s) *ᵥ ν = ν + s := fun ν m s q => by
    rw [add_mulVec, one_mulVec, matrix_eq_lem_1910, polynomial_rings_le_lem_6 e MatrixLinearNs2616 m MatrixLinearNs328 l1 q, neg_neg]
  refine ⟨l, K + ‖Λ (matrixMatrixDef_14 ((OptimalSubvarieties.matrixLinearDef_1370 (e.σ μ₀).1).map im))‖, fun μ h => ⟨?_, ?_⟩⟩
  · rw [(matrix_linear_mem_lem_804 e h).2.2.2, ((e.pt μ _).1 ⟨h, rfl⟩).2.1]; exact (hl μ).symm
  obtain ⟨a, t, p, q, o⟩ : ∃ a t, IsMatrixLinearEqPred634 D μ₀ a ∧ t ∈ G D ℝ 2 ∧ μ = a.map ofReal *ᵥ μ₀ + I • mvpoly_poly_eq_lem_10 t := by
    obtain ⟨a, s, p, q, o⟩ := ((artinGaloisDef_260 n D μ₀ h₀).2.1 μ h).2.1
    refine ⟨_, _, ((artinGaloisDef_260 n D μ₀ h₀).1 _ _ (matrix_linear_eq_zero_lem_306 artinGaloisDef_260 h₀ (linear_recurrence_exists_lem_120 q).1) p).1, (linear_recurrence_exists_lem_120 q).2, ?_⟩
    rw [matrix_eq_lem_2990, norm_eq_lem_218, ← mulVec_mulVec, nu _ (p.2.2.2.subset ⟨_, m₀, rfl⟩) (mvpoly_poly_eq_lem_10 _) (matrix_linear_mem_lem_1398 ofRealHom (linear_recurrence_exists_lem_120 q).1), add_assoc, ← matrix_iff_lem_172, o,
      ← mulVec_mulVec, nu _ m₀ _ q, mulVec_add, complex_analytic_mem_lem_166 p q]
  have m : a.map ofReal *ᵥ μ₀ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := p.2.2.2.subset ⟨_, m₀, rfl⟩
  have c : mvpoly_poly_eq_lem_10 t ∈ G D ℂ 2 := matrix_linear_mem_lem_1398 ofRealHom q
  refine ⟨a, t, p, q, o, ?_, fun F f => ⟨matrix_linear_prop_lem_1790 (matrix_linear_eq_lem_3260 p) f m, ?_⟩⟩
  swap
  · rw [← nu _ m _ (Submodule.smul_mem _ I c)] at o
    subst o
    exact matrix_linear_prop_lem_1790 (matrix_linear_eq_lem_1814 (Submodule.smul_mem _ I c)) (matrix_linear_prop_lem_1790 (matrix_linear_eq_lem_3260 p) f m) h
  have z : (2 * I) • mvpoly_poly_eq_lem_10 t = ad D.L ℂ μ *ᵥ star μ - ad D.L ℂ μ₀ *ᵥ star μ₀ := by
    have b := polynomial_rings_le_lem_6 e MatrixLinearNs2616 m MatrixLinearNs328 l1 c
    rw [← complex_analytic_mem_lem_166 p (submoduleDef_176 e MatrixLinearNs328 MatrixLinearNs2616 l1 m₀).2, (matrix_linear_eq_lem_3260 p).1.matrix_linear_le_of_matrix_lem_2, show a.map ofReal *ᵥ star μ₀ = star (a.map ofReal *ᵥ μ₀) by
      ext; simp [mulVec, dotProduct], o]
    generalize a.map ofReal *ᵥ μ₀ = ν at b ⊢
    have b' : ad D.L ℂ (mvpoly_poly_eq_lem_10 t) *ᵥ star ν = mvpoly_poly_eq_lem_10 t := by
      rw [show ad D.L ℂ (mvpoly_poly_eq_lem_10 t) *ᵥ star ν = star (ad D.L ℂ (mvpoly_poly_eq_lem_10 t) *ᵥ ν) by rw [matrix_eq_lem_400]; ext; simp [mulVec, dotProduct], matrix_eq_lem_1910, b,
        neg_neg, core_arithmetic_eq_lem_590]
    simp only [star_add, star_smul, core_arithmetic_eq_lem_590, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, b, b', matrix_linear_eq_zero_lem_986,
      star_def, conj_I]
    module
  have w : mvpoly_poly_eq_lem_10 t = Λ (matrixMatrixDef_14 ((OptimalSubvarieties.matrixLinearDef_1370 (e.σ μ).1).map im)) - Λ (matrixMatrixDef_14 ((OptimalSubvarieties.matrixLinearDef_1370 (e.σ μ₀).1).map im)) := by
    rw [← hl (mvpoly_poly_eq_lem_10 t), matrix_linear_eq_zero_lem_890 e c, smul_zero, ← map_smul, z, map_sub, (submoduleDef_176 e MatrixLinearNs328 MatrixLinearNs2616 l1 h).1, (submoduleDef_176 e MatrixLinearNs328 MatrixLinearNs2616 l1 m₀).1, ← map_sub]
    exact congrArg (fun X => l (X, 0)) (map_sub E _ _).symm
  have b : ‖t‖ ≤ ‖mvpoly_poly_eq_lem_10 t‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (norm_real _).ge.trans (norm_le_pi_norm (mvpoly_poly_eq_lem_10 t) i)
  have mvpoly_poly_eq_lem_1986 := hK ((OptimalSubvarieties.matrixLinearDef_1370 (e.σ μ).1).map im)
  have polynomial_rings_eq_lem_4406 : 0 ≤ ∑ i, ∑ j, |(OptimalSubvarieties.matrixLinearDef_1370 (e.σ μ).1 i j).im| := by positivity
  simp only [map_apply] at mvpoly_poly_eq_lem_1986
  rw [w] at b
  nlinarith [b.trans (norm_sub_le _ _), mul_nonneg (norm_nonneg (Λ (matrixMatrixDef_14 ((OptimalSubvarieties.matrixLinearDef_1370 (e.σ μ₀).1).map im)))) polynomial_rings_eq_lem_4406]
end
end MixedShimura.MatrixLinearNs2150

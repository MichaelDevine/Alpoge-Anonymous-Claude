import Proofs.CoreArithmetic.MatrixLinearNs6MatrixExistsPred248
import Proofs.MatrixLinear.PolynomialRingsNs8TendstoSumEq
import Proofs.CoreArithmetic.SPolynomialRingsNs1260
import Proofs.MatrixLinear.PolynomialRingsNs58CoreArithmeticLe
import Proofs.ConvexMeasure.QContNormEq
import Proofs.MatrixLinear.MatrixLinearNs1428ArtinGaloisLt

set_option autoImplicit false
noncomputable section
namespace MixedShimura.MatrixLinearNs6.CoreArithmeticNs966
open Matrix Complex PureShimura MixedShimura.PolynomialRingsNs8
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 PolynomialRingsNs660 artinGaloisDef_132 matrix_linear_eq_zero_of_mvpoly_poly_lem_124)
open MatrixLinearNs2372.MatrixLinearNs1428 (sym mvpolyPolySuppDef_10)
open OptimalSubvarieties (absDef_574 linearRecurrenceDef MatrixLinearNs2262 MatrixLinearNs1734 matrix_linear_eq_lem_9940 matrixMatrixDef_14 tau_2 polynomial_rings_eq_lem_2610 matrixLinearDef_1370 IsMatrixCoeffMatrixEqZeroPred tensorLiouvilleDef_74 suppCoeffDef)
open OptimalSubvarieties.PolynomialRingsNs58 (SchemesCurvesNs410 CoreArithmeticNs3754 MatrixLinearNs1280 core_arithmetic_le_lem_90 matrix_linear_eventually_lem_106)
variable {n g r M k : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {D : SchemesCurvesNs262 n} {ρ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ} {T : ArtinGaloisNs1088 (g + r)} {μ₀ μ s : IsPolynomialRingsEqPred490 n ℂ}
  {m m' : MatrixLinearNs1734 r ℚ} {f : ArtinGaloisNs1088 (g + r) → ℂ}

def ComplexAnalyticNs62 (𝔲 : OptimalSubvarieties.Sub r) (m₀ : MatrixLinearNs1734 r ℚ) (d : ℕ) : Set (MatrixLinearNs1734 r ℚ) := {m | m.IsSymm ∧ ∀ S ∈ 𝔲, (m * S).trace = d * (m₀ * S).trace}
theorem matrix_eq_lem_1808 : MatrixLinearNs1280 (ComplexAnalyticNs62 𝔲 m) := ⟨⟨isSymm_zero, fun S _ => by simp⟩, fun i j a h b h' => ⟨h.1.add h'.1, fun S s => by
  rw [Matrix.add_mul, trace_add, h.2 S s, h'.2 S s, Nat.cast_add, add_mul]⟩⟩
def primeDef_258 (β : tensorLiouvilleDef_74 g r M →₀ ℕ) : MatrixLinearNs1734 r ℚ := ∑ k ∈ β.support, β k • core_arithmetic_le_lem_90 k.1
theorem core_arithmetic_eq_lem_17046 (β : tensorLiouvilleDef_74 g r M →₀ ℕ) (S : MatrixLinearNs1734 r ℚ) :
    (primeDef_258 β * S).trace = (β.sum fun k e => (e : ℚ) * (suppCoeffDef k.1 ⬝ᵥ S *ᵥ suppCoeffDef k.1)) / 2 := by
  rw [primeDef_258, Matrix.sum_mul, trace_sum, Finsupp.sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, trace_smul, nsmul_eq_mul, mul_div_assoc]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_div, core_arithmetic_le_lem_90, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem submoduleAbsDef (a : CoreArithmeticStruct268) {c 𝒯} (G : OptimalSubvarieties.CoreArithmeticNs3170 g M c 𝒯) (𝒟 : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) (h : f ∈ 𝒟.polynomial_rings_iff_lem_218) : ∃ k m d, f ∈ CoreArithmeticNs3754 g M k (ComplexAnalyticNs62 𝔲 m d) := by
  obtain ⟨d, P, hP, -, rfl⟩ := h
  obtain ⟨β, hβ⟩ : ∃ β, ∀ i, OptimalSubvarieties.IsDegMemPred 𝔲 (𝒟.α i) β :=
    (isEmpty_or_nonempty (Fin 𝒟.n)).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => 𝒟.hom i j⟩
  refine ⟨_, primeDef_258 β, _, OptimalSubvarieties.PolynomialRingsNs58.matrix_linear_mem_of_mvpoly_poly_lem_86 matrix_eq_lem_1808 (d := 1) (k := β.degree) (x := 𝒟.θ) (fun i => SchemesCurvesNs410.submoduleAbsDef (μ := primeDef_258 (𝒟.α i)) ?_
    ⟨Finset.sum_induction _ Matrix.IsSymm (fun _ _ a b => a.add b) isSymm_zero fun k _ =>
      (Matrix.IsSymm.ext fun i j => by simp [core_arithmetic_le_lem_90, mul_comm] : (core_arithmetic_le_lem_90 k.1).IsSymm).smul _,
      fun S s => by rw [core_arithmetic_eq_lem_17046, core_arithmetic_eq_lem_17046, (hβ i).2 S s, Nat.cast_one, one_mul]⟩) hP⟩
  have := SchemesCurvesNs410.sum_prod_mem_of_mvpoly_poly_lem (𝒟.α i).support fun k => (OptimalSubvarieties.PolynomialRingsNs58.matrix_linear_eq_lem_2390 ⟨a.G.f.val_fld_4024, a.G.f.val_fld_3636, a.l.val_fld_388, a.l.val_fld_346, a.l.val_fld_1226, a.l.val_fld_5166⟩ a.b.hB1 G
    (a.b.val_fld_5832 g r M c 𝒯 G) k).pow (𝒟.α i k)
  simp only [mul_one] at this
  rw [← (hβ i).1, show (fun T => 𝒟.θ T i) = ∏ k ∈ (𝒟.α i).support, (fun T => OptimalSubvarieties.co M T k) ^ 𝒟.α i k from
    funext fun T => by rw [Finset.prod_apply]; rfl]
  exact this

def artin_galois_le_lem_2234 {R : Type} (X : AbelianHeightsNs14 (g + r) R) : MatrixLinearNs1734 r R := X.submatrix (fun i => matrix_linear_eq_lem_9940 g r (.inr (.inl i))) fun j => matrix_linear_eq_lem_9940 g r (.inr (.inr j))
theorem core_arithmetic_eq_lem_17528 {R : Type} [Field R] {c : R} {a : AbelianHeightsNs14 g R} {v : MatrixLinearNs2262 g r R} {S : MatrixLinearNs1734 r R} : artin_galois_le_lem_2234 (linearRecurrenceDef c a v S) = S := by
  ext; simp [artin_galois_le_lem_2234, linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920]
def complex_analytic_eq_lem_4 (ρ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ) (m : MatrixLinearNs1734 r ℚ) : IsPolynomialRingsEqPred490 n ℚ := fun i => -(m * artin_galois_le_lem_2234 (ρ (Pi.single i 1))).trace
theorem sum_eq_lem_42 (K : Type) [Field K] [CharZero K] (s : IsPolynomialRingsEqPred490 n K) :
    matrix_det_eq_lem_2 K (complex_analytic_eq_lem_4 ρ m) ⬝ᵥ s = -(m.map (Rat.cast : ℚ → K) * artin_galois_le_lem_2234 (artinGaloisDef_56 ρ K s)).trace := by
  rw [artinGaloisDef_56, Fintype.linearCombination_apply, show artin_galois_le_lem_2234 (∑ i, s i • (ρ (Pi.single i 1)).map (Rat.cast : ℚ → K)) =
    ∑ i, s i • artin_galois_le_lem_2234 ((ρ (Pi.single i 1)).map (Rat.cast : ℚ → K)) by ext; simp [artin_galois_le_lem_2234, Matrix.sum_apply], Matrix.mul_sum, trace_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, ← mul_neg, mul_comm]
  congr 1
  simp [matrix_det_eq_lem_2, complex_analytic_eq_lem_4, Matrix.trace, Matrix.mul_apply, artin_galois_le_lem_2234]
theorem core_arithmetic_eq_lem_13540 (x : IsPolynomialRingsEqPred490 n ℚ) : complex_analytic_eq_lem_4 ρ m ⬝ᵥ x = -(m * artin_galois_le_lem_2234 (ρ x)).trace := by
  rw [show ρ x = artinGaloisDef_56 ρ ℚ x from ((congrArg ρ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).trans
    (Fintype.linearCombination_apply _ _ _).symm]
  exact sum_eq_lem_42 ℚ x
section
variable (a : CoreArithmeticStruct268) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (pb : PolynomialRingsNs1260 𝔲 D ρ)
include complexAnalyticDef_134 pb
theorem core_arithmetic_eq_lem_5360 (h : m.IsSymm) (h' : m'.IsSymm) (e : complex_analytic_eq_lem_4 ρ m = complex_analytic_eq_lem_4 ρ m') : m = m' :=
  OptimalSubvarieties.PolynomialRingsNs58.matrix_linear_eq_lem_3498 h h' (MonoidHom.ext fun S => by
    obtain ⟨s, u⟩ := ((complexAnalyticDef_134 n g r 𝔲 D ρ pb ℂ).2.1 _).2 ⟨0, 0, 0, _, by simp [PolynomialRingsNs660], isSymm_add_transpose_self S.toAdd, rfl⟩
    have := (sum_eq_lem_42 ℂ s).symm.trans ((congrArg (matrix_det_eq_lem_2 ℂ · ⬝ᵥ s) e).trans (sum_eq_lem_42 ℂ s))
    rw [u, core_arithmetic_eq_lem_17528, neg_inj] at this
    exact congrArg OptimalSubvarieties.complexAnalyticDef_42 this)
include a
theorem core_arithmetic_prop_lem_2974 (h : ArtinGaloisNs1958 ρ T μ) (u : s ∈ matrixLinearDef_1292 D.L D.w ℂ 2) :
    (artin_galois_le_lem_2234 (artinGaloisDef_56 ρ ℂ s)).IsSymm ∧ ArtinGaloisNs1958 ρ (T + IsMatrixCoeffMatrixEqZeroPred g (artin_galois_le_lem_2234 (artinGaloisDef_56 ρ ℂ s))) (nu_2 D s *ᵥ μ) := by
  obtain ⟨-, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -, -, val_fld_2500⟩ := complexAnalyticDef_134 n g r 𝔲 D ρ pb ℂ
  have m1 := (a.l.val_fld_388 g r).1 ℂ
  obtain ⟨S, e⟩ := (val_fld_2500 s).1 u
  obtain ⟨c, x, v, S', -, IsMatrixSumEqPred2, e'⟩ := (polynomial_rings_eq_lem_4406 _).1 ⟨s, e⟩
  obtain rfl : S = S' := ((m1 _ _ 0 _ _ _ _ _ _).2.1.1 e').2.2.2
  have matrix_linear_eq_lem_662 := (a.l.val_fld_5166 g r T h.1).2.2.1
  obtain ⟨c', x', v', S'', sp, -, e''⟩ := (polynomial_rings_eq_lem_4406 _).1 ⟨(2 * I) • μ, (map_smul _ _ _).trans (h.2.symm.trans matrix_linear_eq_lem_662)⟩
  rw [← ((m1 _ _ 0 _ _ _ _ _ _).2.1.1 e'').2.1] at sp
  obtain ⟨-, s1, -, s2⟩ := (a.l.val_fld_1226 g r).1 T h.1
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, -⟩ := (a.l.val_fld_1226 g r).2.1 (tau_2 T) h.1.2 (polynomial_rings_eq_lem_2610 T) _ (s1.add IsMatrixSumEqPred2)
  have q : (2 * I) • artinGaloisDef_56 ρ ℂ (nu_2 D s *ᵥ μ) = OptimalSubvarieties.matrixLinearDef_1292 T + (linearRecurrenceDef 0 0 0 S * OptimalSubvarieties.matrixLinearDef_1292 T - OptimalSubvarieties.matrixLinearDef_1292 T * linearRecurrenceDef 0 0 0 S) := by
    rw [nu_2, add_mulVec, one_mulVec, map_add, polynomial_rings_eq_lem_3516, e, h.2, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]
  rw [e, core_arithmetic_eq_lem_17528, s2]
  refine ⟨IsMatrixSumEqPred2, p1, ?_⟩
  rw [q, (a.l.val_fld_5166 g r _ p1).2.2.1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, matrix_linear_eq_lem_662, (m1 _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [PolynomialRingsNs660]) sp, ← one_smul ℂ (linearRecurrenceDef 0 _ _ _),
    (m1 _ _ _ _ _ _ _ _ _).1, show ∀ w : MatrixLinearNs2262 g r ℂ, OptimalSubvarieties.matrixLinearDef_962 0 w = 0 from fun w => by simp [OptimalSubvarieties.matrixLinearDef_962]]
  congr 1
  · simp
  · simp
  · simp
  · module
theorem core_arithmetic_prop_of_matrix_norm_lem (matrixLinearDef_216 : IsAbsNeZeroPred40) {t : MatrixLinearNs718 D μ₀ → Fin (g + r) → Fin (g + r) → ℂ} (IsMatrixSumEqPred2 : ∀ F, (Matrix.of (t F)).IsSymm)
    (pt : ∀ μ, μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ ↔ ∃ T, ArtinGaloisNs1958 ρ T μ) (ht : ∀ T μ, ArtinGaloisNs1958 ρ T μ → ∀ F, IsFrame D μ₀ μ F → Matrix.of (t F) = T ∧ AnalyticAt ℂ t F)
    (tr : ∀ a, IsMatrixLinearEqPred634 D μ₀ a → ∀ T μ T', ArtinGaloisNs1958 ρ T μ → ArtinGaloisNs1958 ρ T' (a.map ofReal *ᵥ μ) → (matrixLinearDef_1370 T').map im = (matrixLinearDef_1370 T).map im)
    (artinGaloisDef_260 : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∃ (C : ℝ) (N : ℕ), ∀ a, IsMatrixLinearEqPred634 D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖a.map ofReal *ᵥ μ‖) ^ N)
    (w : SchemesCurvesNs410 M k m f) : NormMatrixDetStruct D μ₀ 0 (complex_analytic_eq_lem_4 ρ m) fun F => f (Matrix.of (t F)) := by
  refine ⟨fun F ⟨μ, h⟩ => ?_, fun μ F h b d => ?_, fun s u μ F h => ?_, fun μ F h => ?_⟩ <;> obtain ⟨T, hT⟩ := (pt μ).1 h.1 <;>
    obtain ⟨e, matrix_linear_eq_lem_6810⟩ := ht T μ hT F h
  · have A : AnalyticAt ℂ (fun v => f (sym v)) (mvpolyPolySuppDef_10 T) := OptimalSubvarieties.MatrixLinearNs1428.Q.analytic_prop_of_diff_on_diff_lem_6 _ _ (a.IsMatrixLinearLePred76 g r).1 (w.artin_galois_prop_lem_1672.comp (f := fun v i j => sym v i j)
      (fun v _ => (AnalyticAt.pi fun i => AnalyticAt.pi fun j => MatrixLinearNs2372.MatrixLinearNs1428.cont_lt_lem_4 analyticAt_id i j).differentiableAt.differentiableWithinAt)
      fun v h => h) _ (show sym (mvpolyPolySuppDef_10 T) ∈ absDef_574 g r by rw [MatrixLinearNs2372.MatrixLinearNs1428.matrix_eq_lem_2478 hT.1.1]; exact hT.1)
    have := A.comp_of_eq' (f := fun F => mvpolyPolySuppDef_10 (Matrix.of (t F)))
      (AnalyticAt.pi fun p => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 matrix_linear_eq_lem_6810 p.1.1) p.1.2) (congrArg mvpolyPolySuppDef_10 e)
    simp only [fun F => MatrixLinearNs2372.MatrixLinearNs1428.matrix_eq_lem_2478 (IsMatrixSumEqPred2 F)] at this
    exact this.analyticWithinAt
  · rw [pow_zero, mul_one, e]
    exact congrArg f (ht T μ hT _ (matrix_det_exists_lem_30 d h)).1
  · obtain ⟨s1, v⟩ := core_arithmetic_prop_lem_2974 a complexAnalyticDef_134 pb hT (neg_mem (show s ∈ S.G D ℂ 2 from u))
    refine (congrArg f (ht _ _ v _ (matrix_det_ne_zero_lem_24 (matrix_linear_eq_lem_2722 u) (det_ne_zero_lem_62 u) ((pt _).2 ⟨_, v⟩)
      (by rwa [mulVec_mulVec, core_arithmetic_eq_lem_12408 u, one_mulVec]))).1).trans ?_
    rw [e, w.idx T hT.1 _ s1, matrix_linear_eventually_lem_106, ← neg_neg (Matrix.trace _), ← sum_eq_lem_42, dotProduct_neg, neg_neg]
  choose μ' e1 f1 using fun b : {b // IsMatrixLinearEqPred634 D μ₀ b} => matrix_linear_mem_lem_1144 b.2 h
  choose T' h' using fun b => (pt _).1 (f1 b).1
  let z := fun b : {b // IsMatrixLinearEqPred634 D μ₀ b} => b.1.map ofReal *ᵥ μ
  have core_arithmetic_le_lem_4728 : ∀ i j, (fun b => b.1⁻¹ i j) ∈ S.PolynomialRingsNs1260 z := fun i j => (artinGaloisDef_260 μ h.1).imp fun _ q => q.imp fun _ q b =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans (q b.1 b.2 i j)
  have core_arithmetic_le_lem_2850 : ∀ i j, (fun b => |artinGaloisDef_132 (tau_2 (T' b)) i j|) ∈ S.PolynomialRingsNs1260 z := fun i j => (S.sum_mem_lem_1228 z fun p => S.sum_mem_lem_1228 z fun q => mul_mem (core_arithmetic_le_lem_4728 p q)
      (S.sum_mem_lem_1906 z (2 * I * μ q * ρ (Pi.single p 1) (matrix_linear_eq_lem_9940 g r (.inl i)) (matrix_linear_eq_lem_9940 g r (.inl j))).re)).imp fun _ q => q.imp fun _ q b => by
    have e2 : μ' b = matrixMatrixDef_14 b.1⁻¹ *ᵥ μ := by
      conv_rhs => rw [e1 b, mulVec_mulVec, ← matrix_eq_lem_156, nonsing_inv_mul _ b.2.1.isUnit, PolynomialRingsNs8.matrix_eq_lem_608, one_mulVec]
    have h_sum_hyp_146 : (artinGaloisDef_132 (tau_2 (T' b)) i j : ℂ) = ∑ p, ∑ q, (b.1⁻¹ p q : ℝ) *
        (2 * I * μ q * ρ (Pi.single p 1) (matrix_linear_eq_lem_9940 g r (.inl i)) (matrix_linear_eq_lem_9940 g r (.inl j))) := by
      have := congrFun (congrFun ((a.l.val_fld_5166 g r _ (h' b).1).2.2.1.symm.trans (h' b).2) (matrix_linear_eq_lem_9940 g r (.inl i))) (matrix_linear_eq_lem_9940 g r (.inl j))
      rw [e2] at this
      refine Eq.trans (by simp [linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920, matrixMatrixDef_14]) (this.trans ?_)
      simp only [Matrix.smul_apply, artinGaloisDef_56, Fintype.linearCombination_apply, Matrix.sum_apply, mulVec, dotProduct, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum, matrixMatrixDef_14, Matrix.map_apply]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    replace h_sum_hyp_146 := congrArg re h_sum_hyp_146
    simp only [ofReal_re, re_sum, re_ofReal_mul] at h_sum_hyp_146
    rw [abs_abs, h_sum_hyp_146]
    exact q b
  obtain ⟨C₁, N₁, n1⟩ := matrixLinearDef_216 g M
  obtain ⟨C₂, -, polynomial_rings_not_lem_24⟩ := w.IsMvpolyPolyCardExistsPred10
  obtain ⟨C, N, q⟩ := mul_mem (mul_mem (S.sum_mem_lem_1906 z C₂) (pow_mem (S.core_arithmetic_mem_of_abs_lem_4 z (f := fun b => ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (T' b))‖) (mul_mem (S.sum_mem_lem_1906 z C₁)
    (pow_mem (add_mem (one_mem _) (S.sum_mem_lem_1228 z fun i => S.sum_mem_lem_1228 z (core_arithmetic_le_lem_2850 i))) N₁)) fun b => (abs_norm _).trans_le (n1 _ (h' b).1.2)) k))
    (S.sum_mem_lem_1906 z ‖matrix_linear_eventually_lem_106 m (matrixLinearDef_1370 T)‖)
  refine ⟨|C| * (1 + ‖μ‖) ^ N, N, fun b hb => ?_⟩
  have := polynomial_rings_not_lem_24 _ (h' ⟨b, hb⟩).1
  rw [OptimalSubvarieties.PolynomialRingsNs58.matrix_exp_norm_le_lem, ← tr b hb _ _ T (h' ⟨b, hb⟩) (by have := e1 ⟨b, hb⟩; rw [this] at hT; exact hT), ← OptimalSubvarieties.PolynomialRingsNs58.matrix_exp_norm_le_lem] at this
  refine (congrArg (‖f ·‖) (ht _ _ (h' ⟨b, hb⟩) _ (f1 _)).1).trans_le (this.trans ((le_abs_self _).trans ((q ⟨b, hb⟩).trans ?_)))
  rw [mul_assoc, ← mul_pow]
  have sumDef_200 : 0 ≤ ∑ i, ∑ j, |b i j| := by positivity
  have core_arithmetic_le_lem_1694 : ‖z ⟨b, hb⟩‖ ≤ (∑ i, ∑ j, |b i j|) * ‖μ‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (norm_sum_le_of_le _ fun j _ => (norm_mul _ _).trans_le (mul_le_mul (Complex.norm_real _).le (norm_le_pi_norm μ j)
      (norm_nonneg _) (abs_nonneg (b i j)))).trans ((Finset.sum_mul _ _ _).ge.trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ∑ j, |b i j|) (fun _ _ => by positivity) (Finset.mem_univ i)) (norm_nonneg _)))
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg μ]) N) (by positivity) (abs_nonneg C)
end

theorem IsCoreArithmeticLePred4 (a : CoreArithmeticStruct268) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (matrix_linear_nonempty_lem_12 : IsPolynomialRingsExistsPred100) (core_arithmetic_eq_lem_6820 : IsConvexMeasureEventuallyPred32) (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (matrixLinearDef_216 : IsAbsNeZeroPred40) (aut : IsArtinGaloisExistsPred448) : ArtinGaloisNs674 := by
  intro n g r 𝔲 D ρ T₀ μ₀ pb h₀ M c 𝒯 Γ G _ 𝒟 f hf
  classical
  obtain ⟨p0, pt⟩ := matrix_linear_nonempty_lem_12 n g r 𝔲 D ρ T₀ μ₀ pb h₀
  obtain ⟨-, B, t, -, IsMatrixSumEqPred2, ht⟩ := matrixLinearDef_1116 n g r 𝔲 D ρ T₀ μ₀ pb h₀
  obtain ⟨k, m, d, w⟩ := submoduleAbsDef a G 𝒟 hf
  obtain ⟨u, core_arithmetic_eq_lem_20546, q, rfl⟩ := OptimalSubvarieties.PolynomialRingsNs58.supp_sum_mem_lem_4 w
  have inj : Set.InjOn (complex_analytic_eq_lem_4 ρ) u.support := fun x b y b' => core_arithmetic_eq_lem_5360 complexAnalyticDef_134 pb (q x b).1 (q y b').1
  have li := inj.leftInvOn_invFunOn
  choose! P hP using fun μ => (pt μ).1
  have un : ∀ T μ, ArtinGaloisNs1958 ρ T μ → P μ = T := fun T μ h =>
    ((ht _ μ (hP μ ((pt μ).2 ⟨T, h⟩))).2.1 _ (ht T μ h).1).1.symm.trans ((ht T μ h).2.1 _ (ht T μ h).1).1
  refine ⟨fun μ => (∑ x ∈ u.support, u x) (P μ), ⟨0, u.support.image (complex_analytic_eq_lem_4 ρ),
    fun χ F => u (Function.invFunOn (complex_analytic_eq_lem_4 ρ) u.support χ) (Matrix.of (t F)), Finset.forall_mem_image.2 fun x b => ⟨?_,
      Finset.forall_mem_image.2 fun y b' v core_arithmetic_eq_lem_15176 => ?_⟩, fun μ F h => ?_⟩, fun T μ h => congrArg _ (un T μ h)⟩
  · beta_reduce
    rw [li b]
    exact core_arithmetic_prop_of_matrix_norm_lem a complexAnalyticDef_134 pb matrixLinearDef_216 IsMatrixSumEqPred2 pt (fun T μ h => (ht T μ h).2.1) (core_arithmetic_eq_lem_6820 n g r 𝔲 D ρ T₀ μ₀ pb h₀).2.2
      (fun μ h => ((aut n D μ₀ p0).2.1 μ h).2.2) (core_arithmetic_eq_lem_20546 x)
  · obtain ⟨S, hS, e⟩ := ((a.l.val_fld_388 g r).2.2.1 𝔲 _).1 ((pb.u.2 v).1 core_arithmetic_eq_lem_15176)
    rw [core_arithmetic_eq_lem_13540, core_arithmetic_eq_lem_13540, e, core_arithmetic_eq_lem_17528, (q x b).2 S hS, (q y b').2 S hS]
  · beta_reduce
    rw [Finset.sum_image inj, Finset.sum_apply, ((ht _ μ (hP μ h.1)).2.1 F h).1]
    exact Eq.congr_left (Finset.sum_congr rfl fun x b => by rw [li b])

end MixedShimura.MatrixLinearNs6.CoreArithmeticNs966

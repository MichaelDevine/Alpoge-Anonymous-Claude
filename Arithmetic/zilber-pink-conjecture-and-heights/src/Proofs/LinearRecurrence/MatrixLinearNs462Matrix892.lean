import Proofs.ArtinGalois.ArtinGaloisNs896LinearRecurrenceNs94
import Proofs.MatrixLinear.MatrixLinearNs160CardAbsLe
import Proofs.MatrixLinear.LMatrixLinearMemPart3
import Proofs.CoreArithmetic.LArtinGalois720

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.MatrixLinearNs462
open Matrix Polynomial PureShimura.L
open PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open CoreArithmeticNs2568 (Val MatrixLinearNs2280)
variable {n : ℕ}

def matrixDef_892 : CoreArithmeticNs1920 n ℚ →ₐ[ℚ] CoreArithmeticNs1920 n ℂ := (Algebra.ofId ℚ ℂ).mapMatrix
def matrixDef_460 : CoreArithmeticNs1920 n ℚ →ₐ[ℚ] CoreArithmeticNs1920 n ℝ := (Algebra.ofId ℚ ℝ).mapMatrix
def matrixDef_634 : CoreArithmeticNs1920 n ℤ →ₐ[ℤ] CoreArithmeticNs1920 n ℚ := (Algebra.ofId ℤ ℚ).mapMatrix
theorem matrix_eq_lem_2202 (A B : CoreArithmeticNs1920 n ℚ) : polynomial_rings_eq_of_matrix_lem_166 (A * B) = polynomial_rings_eq_of_matrix_lem_166 A * polynomial_rings_eq_of_matrix_lem_166 B := map_mul matrixDef_892 A B
theorem linear_recurrence_eq_lem_484 (c : ℕ) (A : CoreArithmeticNs1920 n ℚ) : polynomial_rings_eq_of_matrix_lem_166 ((c : ℚ) • A) = (c : ℂ) • polynomial_rings_eq_of_matrix_lem_166 A := by ext i j; simp [polynomial_rings_eq_of_matrix_lem_166]
theorem linear_recurrence_eq_lem_906 (c : ℕ) (A : CoreArithmeticNs1920 n ℚ) : submoduleMatrixMatrixDef_2 ((c : ℚ) • A) = (c : ℝ) • submoduleMatrixMatrixDef_2 A := by ext i j; simp [submoduleMatrixMatrixDef_2]
theorem matrixMatrixDef_250 {K : Type} [CommRing K] (M Q : CoreArithmeticNs1920 n K) (u w : IsPolynomialRingsEqPred490 n K) : (M *ᵥ u) ⬝ᵥ Q *ᵥ w = u ⬝ᵥ (Mᵀ * Q) *ᵥ w := by
  rw [← vecMul_transpose M u, ← dotProduct_mulVec, mulVec_mulVec]
theorem matrix_linear_eq_lem_7164 {Q M : CoreArithmeticNs1920 n ℝ} (hQ : Q.PosDef) (h : Mᵀ * Q * M = 0) : M = 0 := ext_iff_mulVec.2 fun u => by
  by_contra ne
  have p := hQ.dotProduct_mulVec_pos (x := M *ᵥ u) (by rwa [zero_mulVec] at ne)
  rw [star_trivial, matrixMatrixDef_250, mulVec_mulVec, h, zero_mulVec, dotProduct_zero] at p
  exact p.false
theorem matrix_linear_eventually_lem_2 {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {A A' Q : CoreArithmeticNs1920 n K} (h : Aᵀ * Q = Q * A') (p : R[X]) :
    (aeval A p)ᵀ * Q = Q * aeval A' p := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q a b => ?_) fun k a ih => ?_
  · simp [Algebra.algebraMap_eq_smul_one]
  · rw [map_add, map_add, transpose_add, add_mul, mul_add, a, b]
  · rw [pow_succ, ← mul_assoc, map_mul (aeval A'), mul_comm _ X, map_mul (aeval A), aeval_X, aeval_X, transpose_mul, mul_assoc, h,
      ← mul_assoc, ih, mul_assoc]
theorem ev {K : Type} [CommRing K] {M : CoreArithmeticNs1920 n K} {w : IsPolynomialRingsEqPred490 n K} {z : K} (h : M *ᵥ w = z • w) (p : K[X]) :
    aeval M p *ᵥ w = p.eval z • w := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q a b => ?_) fun k a ih => ?_
  · simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
  · rw [map_add, add_mulVec, a, b, eval_add, add_smul]
  · rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← mulVec_mulVec, h, mulVec_smul, ih, eval_mul_X, smul_smul, mul_comm z]
theorem sum_iff_lem {R 𝒜 : Type} [CommRing R] [Ring 𝒜] [Algebra R 𝒜] {y M : 𝒜} (c : Commute y M) (p : R[X]) : Commute y (aeval M p) :=
  Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton R M) c
theorem separable_prop_lem_24 {Q R' : CoreArithmeticNs1920 n ℝ} (hQ : Q.PosDef) {A : CoreArithmeticNs1920 n ℚ} (h : (submoduleMatrixMatrixDef_2 A)ᵀ * Q = Q * R') (c : Commute (submoduleMatrixMatrixDef_2 A) R') :
    (minpoly ℚ A).Separable := PerfectField.separable_iff_squarefree.2 fun p ⟨r, e⟩ => by
  have s : Qᵀ = Q := hQ.1
  have a := matrix_linear_eventually_lem_2 h (p * r)
  have c' := (sum_iff_lem (sum_iff_lem c (p * r)).symm (p * r)).eq
  have e1 : ∀ p : ℚ[X], aeval (submoduleMatrixMatrixDef_2 A) p = submoduleMatrixMatrixDef_2 (aeval A p) := aeval_algHom_apply matrixDef_460 A
  have z : aeval (submoduleMatrixMatrixDef_2 A) (p * r) * aeval (submoduleMatrixMatrixDef_2 A) (p * r) = 0 := by
    rw [← map_mul, show p * r * (p * r) = minpoly ℚ A * r by rw [e]; ring, e1, map_mul, minpoly.aeval, zero_mul]
    exact map_zero matrixDef_460
  have d : aeval (submoduleMatrixMatrixDef_2 A) (p * r) = 0 := by
    generalize aeval (submoduleMatrixMatrixDef_2 A) (p * r) = B at *
    generalize aeval R' (p * r) = B' at *
    have a' : B'ᵀ * Q = Q * B := by rw [← s, ← transpose_mul, ← a, transpose_mul, transpose_transpose]
    have w : B' * B = 0 := matrix_linear_eq_lem_7164 hQ (by
      rw [transpose_mul, mul_assoc Bᵀ, a', mul_assoc, mul_assoc, ← mul_assoc B, ← c', mul_assoc B', z, mul_zero, mul_zero, mul_zero])
    exact matrix_linear_eq_lem_7164 hQ (by rw [a, mul_assoc, w, mul_zero])
  have d' : minpoly ℚ A ∣ p * r := minpoly.dvd ℚ A (Matrix.map_injective (Rat.cast_injective (α := ℝ))
    ((e1 _).symm.trans (d.trans (map_zero matrixDef_460).symm)))
  have m := minpoly.ne_zero (Matrix.isIntegral A)
  rw [e, mul_right_comm] at d' m
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left (left_ne_zero_of_mul m)).1 (by rwa [mul_one]))
theorem norm_integral_eq_of_measurable_lem {Q R : CoreArithmeticNs1920 n ℝ} (hQ : Q.PosDef) {c : ℝ} (h : Rᵀ * Q * R = c ^ 2 • Q) (p : 0 ≤ c) {u : IsPolynomialRingsEqPred490 n ℂ} {z : ℂ} (ne : u ≠ 0)
    (e : R.map Complex.ofReal *ᵥ u = z • u) : ‖z‖ ≤ c := by
  obtain ⟨a, b, matrix_linear_eq_lem_13958, artin_galois_le_lem_2990, o⟩ : ∃ a b : IsPolynomialRingsEqPred490 n ℝ, R *ᵥ a = z.re • a - z.im • b ∧ R *ᵥ b = z.re • b + z.im • a ∧ (a ≠ 0 ∨ b ≠ 0) := by
    refine ⟨fun i => (u i).re, fun i => (u i).im, funext fun i => ?_, funext fun i => ?_, by_contra fun o => ne (funext fun i => ?_)⟩
    · simpa [mulVec, dotProduct] using congrArg Complex.re (congrFun e i)
    · simpa [mulVec, dotProduct] using congrArg Complex.im (congrFun e i)
    · rw [not_or, not_not, not_not] at o
      exact Complex.ext (congrFun o.1 i) (congrFun o.2 i)
  have k : ∀ w, (R *ᵥ w) ⬝ᵥ Q *ᵥ R *ᵥ w = c ^ 2 * (w ⬝ᵥ Q *ᵥ w) := fun w => by
    rw [matrixMatrixDef_250, mulVec_mulVec, h, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have q : ∀ w, 0 ≤ w ⬝ᵥ Q *ᵥ w ∧ (w ≠ 0 → 0 < w ⬝ᵥ Q *ᵥ w) := fun w =>
    ⟨hQ.posSemidef.dotProduct_mulVec_nonneg w, hQ.dotProduct_mulVec_pos⟩
  have P : 0 < a ⬝ᵥ Q *ᵥ a + b ⬝ᵥ Q *ᵥ b := o.elim (fun o => by linarith [(q a).2 o, (q b).1]) fun o => by linarith [(q a).1, (q b).2 o]
  have matrixLinearDef_800 := k a
  have coreArithmeticDef_352 := k b
  rw [matrix_linear_eq_lem_13958] at matrixLinearDef_800
  rw [artin_galois_le_lem_2990] at coreArithmeticDef_352
  simp only [mulVec_sub, mulVec_add, mulVec_smul, sub_dotProduct, add_dotProduct, dotProduct_sub, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul] at matrixLinearDef_800 coreArithmeticDef_352
  refine (sq_le_sq₀ (norm_nonneg z) p).1 (le_of_eq (mul_right_cancel₀ P.ne' ?_))
  rw [Complex.sq_norm, Complex.normSq_apply]
  linear_combination matrixLinearDef_800 + coreArithmeticDef_352
theorem linear_recurrence_le_lem_74 {M : CoreArithmeticNs1920 n ℂ} {Y : ℝ} (p : 0 ≤ Y) (h : ∀ i j, ‖M i j‖ ≤ Y) {u : IsPolynomialRingsEqPred490 n ℂ} {z : ℂ} (ne : u ≠ 0) (e : M *ᵥ u = z • u) :
    ‖z‖ ≤ n * Y := by
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 ne)
  rw [← norm_smul, ← e]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Y * ‖u‖)
    fun j _ => (norm_mul_le _ _).trans (mul_le_mul (h i j) (norm_le_pi_norm u j) (norm_nonneg _) p)).trans_eq ?_)
  simp [mul_assoc]
theorem matrix_linear_le_lem_882 (A : CoreArithmeticNs1920 n ℚ) : (minpoly ℚ A).natDegree ≤ n :=
  (natDegree_le_of_dvd A.minpoly_dvd_charpoly A.charpoly_monic.ne_zero).trans_eq (A.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n))

theorem computable_abs_exists_lem {G : ℂ[X]} (m : G.Monic) (s : G.Separable) : ∃ S : Finset ℂ, S.card ≤ G.natDegree ∧ S.val = G.roots ∧
    G = ∏ z ∈ S, (X - C z) := ⟨⟨G.roots, nodup_roots s⟩, card_roots' G, rfl, (IsAlgClosed.splits G).eq_prod_roots_of_monic m⟩
theorem artin_galois_exists_lem_382 (S : Finset ℂ) (z : ℂ) : ∏ j ∈ S.erase z, (z - j) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ a => sub_ne_zero.2 (Finset.ne_of_mem_erase a).symm
theorem prod_le_lem {S : Finset ℂ} {f : ℂ → ℂ} {B : ℝ} {m : ℕ} (b : 1 ≤ B) (c : S.card ≤ m) (h : ∀ z ∈ S, ‖f z‖ ≤ B) :
    ‖∏ z ∈ S, f z‖ ≤ B ^ m := by
  rw [norm_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) h).trans ((Finset.prod_const B).trans_le (pow_le_pow_right₀ b c))
structure ArtinGaloisNs636 (g : ℤ[X]) (m R : ℕ) : Prop where
  mvpolyPolyDef_182 : g.Monic
  dg : g.natDegree ≤ m
  sp : (g.map (algebraMap ℤ ℂ)).Separable
  IsMvpolyPolyCoeffNeZeroPred : ∀ z : ℂ, aeval z g = 0 → ‖z‖ ≤ R
variable {g : ℤ[X]} {m R : ℕ}
theorem ArtinGaloisNs636.computable_abs_exists_lem (h : ArtinGaloisNs636 g m R) : ∃ S : Finset ℂ, S.card ≤ m ∧ S.val = (g.map (algebraMap ℤ ℂ)).roots ∧
    g.map (algebraMap ℤ ℂ) = ∏ z ∈ S, (X - C z) ∧ ∀ z ∈ S, aeval z g = 0 ∧ aeval z g.derivative = ∏ j ∈ S.erase z, (z - j) := by
  obtain ⟨S, c, v, e⟩ := MatrixLinearNs462.computable_abs_exists_lem (h.mvpolyPolyDef_182.map _) h.sp
  refine ⟨S, c.trans (natDegree_map_le.trans h.dg), v, e, fun z a => ?_⟩
  rw [← eval_map_algebraMap, ← eval_map_algebraMap, ← derivative_map, e, ← Finset.mul_prod_erase S _ a, derivative_mul]
  simp [eval_prod]
theorem ArtinGaloisNs636.matrix_linear_eq_lem_10600 (h : ArtinGaloisNs636 g m R) (p : 0 < R) : ∃ d : ℕ, 0 < d ∧ d ≤ (2 * R) ^ (m * m) ∧ ∃ u w, u * g + w * g.derivative = d := by
  obtain ⟨S, c, v, -, r⟩ := h.computable_abs_exists_lem
  have mvpoly_poly_det_exists_lem_2 : g.derivative.natDegree ≤ g.natDegree + 1 := (natDegree_derivative_le g).trans (by omega)
  obtain ⟨u, w, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant g g.derivative le_rfl mvpoly_poly_det_exists_lem_2 (.inr (by omega))
  have k := resultant_eq_prod_eval (g.map (algebraMap ℤ ℂ)) (g.derivative.map (algebraMap ℤ ℂ)) _ (natDegree_map_le.trans mvpoly_poly_det_exists_lem_2)
    (IsAlgClosed.splits _)
  rw [h.mvpolyPolyDef_182.natDegree_map, resultant_map_map, (h.mvpolyPolyDef_182.map _).leadingCoeff, one_pow, one_mul, ← v] at k
  generalize g.resultant _ _ _ = ρ at e k
  have k' : (ρ : ℂ) = ∏ z ∈ S, ∏ j ∈ S.erase z, (z - j) :=
    k.trans (Finset.prod_congr rfl fun z a => (eval_map_algebraMap _ _).trans (r z a).2)
  have b : (1 : ℝ) ≤ 2 * R := by exact_mod_cast (by omega : 1 ≤ 2 * R)
  refine ⟨ρ.natAbs, Int.natAbs_pos.2 fun z => ?_, ?_, ?_⟩
  · rw [z, Int.cast_zero] at k'
    exact Finset.prod_ne_zero_iff.2 (fun z _ => artin_galois_exists_lem_382 S z) k'.symm
  · have := prod_le_lem (one_le_pow₀ b) c fun z a => prod_le_lem (S := S.erase z) (f := fun j => z - j) b (Finset.card_erase_le.trans c)
      fun j a' => (norm_sub_le _ _).trans (by linarith [h.IsMvpolyPolyCoeffNeZeroPred z (r z a).1, h.IsMvpolyPolyCoeffNeZeroPred j (r j (Finset.mem_of_mem_erase a')).1])
    rw [← k', ← pow_mul, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs] at this
    exact_mod_cast this
  · rw [← map_natCast C]
    obtain a | a : (ρ.natAbs : ℤ) = ρ ∨ (ρ.natAbs : ℤ) = -ρ := by omega
    · exact ⟨u, w, by rw [a]; linear_combination e⟩
    · exact ⟨-u, -w, by rw [a, C_neg]; linear_combination -e⟩
theorem ArtinGaloisNs636.matrix_linear_exists_of_poly_lem (h : ArtinGaloisNs636 g m R) (r : ℤ) (b : ‖(r : ℂ)‖ ≤ R) : ∃ k, ArtinGaloisNs636 ((X - C r) * k) (m + 1) R ∧ g ∣ (X - C r) * k := by
  by_cases e : g.IsRoot r
  · obtain ⟨k, rfl⟩ := dvd_iff_isRoot.2 e
    exact ⟨k, ⟨h.mvpolyPolyDef_182, h.dg.trans m.le_succ, h.sp, h.IsMvpolyPolyCoeffNeZeroPred⟩, dvd_rfl⟩
  · refine ⟨g, ⟨(monic_X_sub_C r).mul h.mvpolyPolyDef_182, ?_, ?_, fun z a => ?_⟩, dvd_mul_left _ _⟩
    · exact natDegree_mul_le.trans (by rw [natDegree_X_sub_C]; have := h.dg; omega)
    · rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
      refine separable_X_sub_C.mul h.sp ((irreducible_X_sub_C _).coprime_iff_not_dvd.2 fun d => e ?_)
      exact (isRoot_map_iff (algebraMap ℤ ℂ).injective_int).1 (dvd_iff_isRoot.1 d)
    · rw [map_mul, mul_eq_zero, map_sub, aeval_X, aeval_C, sub_eq_zero] at a
      exact a.elim (fun a => a ▸ b) (h.IsMvpolyPolyCoeffNeZeroPred z)
theorem linear_recurrence_exists_of_separable_norm_lem {A : CoreArithmeticNs1920 n ℚ} (i : IsIntegral ℤ A) (s : (minpoly ℚ A).Separable) (b : ∀ (z : ℂ) u, u ≠ 0 → polynomial_rings_eq_of_matrix_lem_166 A *ᵥ u = z • u → ‖z‖ ≤ R) :
    ∃ g, ArtinGaloisNs636 g n R ∧ aeval A g = 0 := by
  obtain ⟨f, mvpolyPolyDef_182, e⟩ := i
  have mm := minpoly.monic (Matrix.isIntegral A)
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ mvpolyPolyDef_182 (minpoly.dvd ℚ A ((aeval_map_algebraMap ℚ A f).trans e))
  rw [mm.leadingCoeff, C_1, mul_one] at hg
  have j := (algebraMap ℤ ℚ).injective_int
  refine ⟨g, ⟨monic_of_injective j (hg ▸ mm), by rw [← natDegree_map_eq_of_injective j, hg]; exact matrix_linear_le_lem_882 A, ?_, fun z h => ?_⟩,
    by rw [← aeval_map_algebraMap ℚ, hg, minpoly.aeval]⟩
  · rw [IsScalarTower.algebraMap_eq ℤ ℚ ℂ, ← Polynomial.map_map, hg]; exact s.map
  · obtain ⟨r, e⟩ := A.minpoly_dvd_charpoly
    have : (A.map (algebraMap ℚ ℂ)).charpoly.eval z = 0 := by
      rw [charpoly_map, eval_map_algebraMap, e, map_mul, ← hg, aeval_map_algebraMap, h, zero_mul]
    rw [eval_charpoly] at this
    obtain ⟨u, ne, k⟩ := exists_mulVec_eq_zero_iff.2 this
    rw [sub_mulVec, sub_eq_zero] at k
    exact b z u ne (k.symm.trans (by ext i; simp [mulVec_diagonal]))
def MatrixLinearNs2828 (S : Finset ℂ) (M : CoreArithmeticNs1920 n ℂ) (z : ℂ) : CoreArithmeticNs1920 n ℂ := (∏ j ∈ S.erase z, (z - j))⁻¹ • aeval M (∏ j ∈ S.erase z, (X - C j))
theorem norm_le_lem_1096 {S : Finset ℂ} {M : CoreArithmeticNs1920 n ℂ} (h : aeval M (∏ z ∈ S, (X - C z)) = 0) : ∑ z ∈ S, MatrixLinearNs2828 S M z = 1 ∧
    ∀ z ∈ S, M * MatrixLinearNs2828 S M z = z • MatrixLinearNs2828 S M z ∧ ∀ y, Commute y M → y * MatrixLinearNs2828 S M z = MatrixLinearNs2828 S M z * y := by
  refine ⟨?_, fun z a => ⟨?_, fun y c => ((sum_iff_lem c _).smul_right _).eq⟩⟩
  · rcases S.eq_empty_or_nonempty with rfl | ne
    · rw [Finset.prod_empty, map_one] at h; exact h.symm
    · have := congrArg (aeval M) (Lagrange.sum_basis (Set.injOn_id (S : Set ℂ)) ne)
      rw [map_sum, map_one] at this
      refine (Finset.sum_congr rfl fun z _ => ?_).trans this
      simp only [Lagrange.basis, Lagrange.basisDivisor, id, Finset.prod_mul_distrib, MatrixLinearNs2828]
      rw [← map_prod C, map_mul, aeval_C, ← Algebra.smul_def, Finset.prod_inv_distrib]
  · rw [← Finset.mul_prod_erase S _ a, map_mul, map_sub, aeval_X, aeval_C, sub_mul, sub_eq_zero, ← Algebra.smul_def] at h
    rw [MatrixLinearNs2828, mul_smul_comm, h, smul_comm]
theorem prime_spectrum_ideal_norm_ideal_le_lem_2 {D : PolynomialRingsNs280} {x : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) {η : CoreArithmeticNs1920 D.n ℚ} (h : MatrixLinearNs2814 D.L η) (d : η.det ≠ 0)
    (c : submoduleMatrixMatrixDef_2 η * ad D.L ℝ x = ad D.L ℝ x * submoduleMatrixMatrixDef_2 η) (N : ℕ) : (minpoly ℚ ((N : ℚ) • η)).Separable ∧
      ∀ (z : ℂ) u, u ≠ 0 → polynomial_rings_eq_of_matrix_lem_166 ((N : ℚ) • η) *ᵥ u = z • u → ‖z‖ ≤ N := by
  have i := mul_nonsing_inv η d.isUnit
  have i' : submoduleMatrixMatrixDef_2 η * submoduleMatrixMatrixDef_2 η⁻¹ = 1 := by rw [← matrix_eq_lem_2850, i, matrix_eq_lem_870]
  have k : (submoduleMatrixMatrixDef_2 η)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ * submoduleMatrixMatrixDef_2 η = matrix_linear_mem_lem_2370 D.L ℝ := by
    have := congrArg submoduleMatrixMatrixDef_2 (h.matrix_linear_mem_lem_2370 i)
    rwa [matrix_eq_lem_2850, matrix_eq_lem_2850, show submoduleMatrixMatrixDef_2 (matrix_linear_mem_lem_2370 D.L ℚ) = matrix_linear_mem_lem_2370 D.L ℝ by ext i j; simp [submoduleMatrixMatrixDef_2, matrix_linear_mem_lem_2370]] at this
  have e : (submoduleMatrixMatrixDef_2 η)ᵀ * D.exp_norm_exists_lem_6 x * submoduleMatrixMatrixDef_2 η = D.exp_norm_exists_lem_6 x := by
    have := ((Commute.one_right _).add_right (((Commute.pow_right c 2)).smul_right (2 : ℝ))).eq
    rw [PolynomialRingsNs280.exp_norm_exists_lem_6, mul_neg, neg_mul, mul_assoc, mul_assoc, ← this, ← mul_assoc, ← mul_assoc, k]
  refine ⟨separable_prop_lem_24 (R' := (N : ℝ) • submoduleMatrixMatrixDef_2 η⁻¹) (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 hx) ?_ ?_, fun z u ne a => norm_integral_eq_of_measurable_lem (R := submoduleMatrixMatrixDef_2 ((N : ℚ) • η)) (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 hx) ?_
    N.cast_nonneg ne (Eq.trans (by congr 1) a)⟩ <;> rw [linear_recurrence_eq_lem_906]
  · rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← mul_one (_ * D.exp_norm_exists_lem_6 x), ← i', ← mul_assoc, e]
  · exact (Commute.smul_left (i'.trans (mul_eq_one_comm.1 i').symm) _).smul_right _
  · rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, e, smul_smul, pow_two]
end PureShimura.ArtinGaloisNs896.MatrixLinearNs462

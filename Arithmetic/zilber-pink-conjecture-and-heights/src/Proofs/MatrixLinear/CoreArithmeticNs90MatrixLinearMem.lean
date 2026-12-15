import Proofs.MatrixLinear.MatrixLinearNs1270CoreArithmeticNs1070
import Proofs.ArtinGalois.ArtinGaloisNs2478ArtinGaloisEq

set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
namespace PureShimura.BinaryPolynomial.CoreArithmeticNs90
open Matrix Complex PureShimura.L PureShimura.MatrixLinearNs1270 Polynomial Submodule
open Lie (matrix_linear_le_of_matrix_lem_2)
open scoped ComplexOrder
variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} {T U V A B : MatrixLinearNs1520 D.n} {v : IsPolynomialRingsEqPred490 D.n ℚ}

theorem matrix_linear_mem_lem_958 (u v : IsPolynomialRingsEqPred490 D.n ℚ) : matrix_linear_prop_of_prime_lem_26 u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_linear_prop_of_prime_lem_26 v = ((u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ v : ℚ) : ℝ) := by
  simp [matrix_linear_prop_of_prime_lem_26, matrix_linear_mem_lem_2370, dotProduct, mulVec]
theorem matrix_linear_eq_zero_lem_1440 {u : IsPolynomialRingsEqPred490 D.n ℝ} (o : ∀ v ∈ V, u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_linear_prop_of_prime_lem_26 v = 0) : ∀ w ∈ matrixLinearDef_666 V, u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ w = 0 :=
  (submodule_iff_lem_198 (W := LinearMap.ker (dotProductBilin ℝ ℝ u ∘ₗ (matrix_linear_mem_lem_2370 D.L ℝ).mulVecLin))).2 o
theorem polynomial_rings_dvd_of_mvpoly_poly_lem (h : D.ArtinGaloisNs1668 V y) {u : IsPolynomialRingsEqPred490 D.n ℝ} (m : u ∈ matrixLinearDef_666 V) (o : ∀ v ∈ V, u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_linear_prop_of_prime_lem_26 v = 0) : u = 0 :=
  by_contra fun n => (matrix_linear_lt_lem_334 h.1 n).ne (matrix_linear_eq_zero_lem_1440 o _ (submodule_ne_zero_lem_10 h u m))
theorem matrix_linear_eq_zero_lem_1492 (h : D.ArtinGaloisNs1668 V y) (m : v ∈ V) (o : ∀ w ∈ V, v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ w = 0) : v = 0 :=
  funext fun i => (Rat.cast_eq_zero (α := ℝ)).1 (congrFun (polynomial_rings_dvd_of_mvpoly_poly_lem h (submodule_iff_lem_144 m) fun w b => by rw [matrix_linear_mem_lem_958, o w b, Rat.cast_zero]) i)
theorem matrix_linear_eq_zero_lem_1342 (l : A ≤ V) (h : ∀ v ∈ V, (∀ a ∈ A, v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ a = 0) → v = 0) : A = V :=
  eq_of_le_of_finrank_le l ((LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.domRestrict₁₂ (Matrix.toBilin' (matrix_linear_mem_lem_2370 D.L ℚ)) V A) ((injective_iff_map_eq_zero _).2 fun v e =>
      Subtype.ext (h v v.2 fun a m => (Matrix.toBilin'_apply' _ _ _).symm.trans (LinearMap.congr_fun e ⟨a, m⟩)))).trans
    Subspace.dual_finrank_eq.le)
theorem artin_galois_exists_of_submodule_lem (l : A ≤ V) (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, ∀ v ∈ V, ad D.L ℚ (φ ∘ y) *ᵥ v ∈ A) :
    ∀ x ∈ D.submoduleDef_14 y, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ A := by
  obtain ⟨N, n⟩ : ∃ N : MatrixLinearNs1520 D.n, ∀ x, x ∈ N ↔ ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ A :=
    ⟨⨅ v ∈ V, A.comap (ad D.L ℚ v).mulVecLin, fun x => by
      simp only [mem_iInf, mem_comap, mulVecLin_apply, matrix_eq_lem_1910 x, neg_mem_iff]⟩
  refine fun x m => (n x).1 (sInf_le (s := {U | D.Sub U ∧ y ∈ matrixLinearDef_666 U}) (a := N)
    ⟨fun a p b q => (n _).2 fun v c => ?_, matrix_linear_iff_lem_1258.2 fun φ => (n _).2 (h φ)⟩ m)
  rw [matrix_linear_eq_lem_4996, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_mem ((n a).1 p _ (l ((n b).1 q v c))) ((n b).1 q _ (l ((n a).1 p v c)))
theorem polynomial_rings_exists_lem (h : ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 v = 0) : v ∈ D.cen (D.submoduleDef_14 y) := matrix_linear_iff_lem_1120.2 fun x m =>
  artin_galois_exists_of_submodule_lem (A := ⊥) (V := ⨅ φ : ℝ →ₗ[ℚ] ℚ, LinearMap.ker (ad D.L ℚ (φ ∘ y)).mulVecLin) bot_le
    (fun φ _ c => (mem_iInf _).1 c φ) x m v
    ((mem_iInf _).2 fun φ => (submodule_mem_lem_92 φ y v).symm.trans (by rw [h]; exact funext fun _ => map_zero φ))
theorem polyIdealPrimeDef (h : D.ArtinGaloisNs1668 V y) : ∀ x ∈ D.submoduleDef_14 y, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V :=
  artin_galois_exists_of_submodule_lem le_rfl fun φ v c => submodule_mem_lem_92 φ y v ▸ matrix_linear_iff_lem_1258.1 (h.2.2 v c) φ
theorem matrix_linear_le_lem_1670 (h : D.ArtinGaloisNs1668 V y) : ∀ x ∈ D.submoduleDef_14 y, ∀ v ∈ V, ad D.L ℚ v *ᵥ x ∈ V := fun x a v c => by
  rw [matrix_eq_lem_1910]; exact neg_mem (polyIdealPrimeDef h x a v c)
theorem matrix_linear_prop_lem_2132 (hy : y ∈ D.X) (l : V ≤ D.submoduleDef_14 y) (h : ∀ x ∈ D.submoduleDef_14 y, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V) : D.ArtinGaloisNs1668 V y :=
  ⟨hy, fun x a => h x (l a), fun v c => matrix_linear_iff_lem_1258.2 fun φ => by
    rw [submodule_mem_lem_92]; exact h _ (matrix_linear_iff_lem_1258.1 (matrix_linear_eq_lem_13516 hy).2.2 φ) v c⟩
theorem submodule_mem_lem_176 {x : IsPolynomialRingsEqPred490 D.n ℚ} (a : x ∈ V) (b : v ∈ V) : ad D.L ℚ x *ᵥ v ∈ D.deriv_sum_eq_of_coeff_lem V := subset_span ⟨x, a, v, b, rfl⟩
theorem matrix_linear_le_lem_794 (s : ∀ x ∈ V, ∀ z ∈ V, ad D.L ℚ x *ᵥ z ∈ A) : D.deriv_sum_eq_of_coeff_lem V ≤ A :=
  span_le.2 (by rintro _ ⟨x, a, z, b, rfl⟩; exact s x a z b)
theorem matrixLinearDef_510 (hy : y ∈ D.X) : D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y) ≤ D.submoduleDef_14 y := matrix_linear_le_lem_794 (matrix_linear_eq_lem_13516 hy).2.1
theorem matrix_linear_eq_zero_lem_344 (hy : y ∈ D.X) : D.ArtinGaloisNs1668 (D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y)) y := matrix_linear_prop_lem_2132 hy (matrixLinearDef_510 hy) fun _ a _ c => submodule_mem_lem_176 a (matrixLinearDef_510 hy c)
theorem matrix_linear_eq_zero_lem_494 (hy : y ∈ D.X) (a : v ∈ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y)) (c : v ∈ D.cen (D.submoduleDef_14 y)) : v = 0 :=
  matrix_linear_eq_zero_lem_1492 (matrix_linear_eq_zero_lem_344 hy) a (matrix_linear_le_lem_794 (A := LinearMap.ker (dotProductBilin ℚ ℚ v ∘ₗ (matrix_linear_mem_lem_2370 D.L ℚ).mulVecLin)) fun x m z _ => by
    change v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ ad D.L ℚ x *ᵥ z = 0
    rw [← neg_eq_zero, ← matrix_eq_lem_1636, matrix_linear_iff_lem_1120.1 c x m, zero_dotProduct])
theorem matrix_linear_le_lem_2226 (t : D.ArtinGaloisNs1668 T y) (l : T ≤ D.submoduleDef_14 y) (h : D.ArtinGaloisNs1668 V y) : D.ArtinGaloisNs1668 (T ⊓ D.cen V) y :=
  matrix_linear_prop_lem_2132 h.1 (inf_le_left.trans l) fun x a v c => ⟨polyIdealPrimeDef t x a v c.1, matrix_linear_iff_lem_1120.2 fun u b => by
    rw [matrix_linear_eq_lem_128, matrix_linear_iff_lem_1120.1 c.2 u b, matrix_linear_iff_lem_1120.1 c.2 _ (matrix_linear_le_lem_1670 h x a u b), mulVec_zero, add_zero]⟩
theorem split (t : D.ArtinGaloisNs1668 T y) (l : T ≤ D.submoduleDef_14 y) (h : D.ArtinGaloisNs1668 V y) (w : D.deriv_sum_eq_of_coeff_lem V ≤ A) (w' : A ≤ T) : T ⊓ D.cen V ⊔ A = T :=
  matrix_linear_eq_zero_lem_1342 (sup_le inf_le_left w') fun v m o => matrix_linear_eq_zero_lem_1492 (matrix_linear_le_lem_2226 t l h) ⟨m, matrix_linear_iff_lem_1120.2 fun u a => matrix_linear_eq_zero_lem_1492 h (matrix_linear_le_lem_1670 h v (l m) u a) fun z b => by
    rw [matrix_eq_lem_1636, o _ (mem_sup_right (w (submodule_mem_lem_176 a b))), neg_zero]⟩ fun w c => o w (mem_sup_left c)
theorem zmodZmodDef (hy : y ∈ D.X) : submoduleDef_176 y ⊔ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y) = D.submoduleDef_14 y :=
  split (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 hy)) le_rfl (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 hy)) le_rfl (matrixLinearDef_510 hy)
theorem matrix_linear_eq_zero_lem_1696 (h : D.ArtinGaloisNs1668 V y) (l : V ≤ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y)) : D.CoreArithmeticNs236 V y :=
  ⟨h, fun U' _ p => inf_eq_left.1 (matrix_linear_eq_zero_lem_1342 inf_le_left fun v m o => matrix_linear_eq_zero_lem_494 h.1 (l m) (polynomial_rings_exists_lem (polynomial_rings_dvd_of_mvpoly_poly_lem h (h.2.2 v m) fun w b => by
    rw [matrix_eq_lem_1636, matrix_linear_eq_zero_lem_1440 (V := V ⊓ U') (fun z c => by rw [matrix_linear_mem_lem_958, o z c, Rat.cast_zero]) _
      (submodule_eq_lem_226.ge ⟨h.2.2 w b, p ⟨h.2.2 w b, _, rfl⟩⟩), neg_zero])))⟩
theorem norm_exists_of_closed_lem (h : D.ArtinGaloisNs1668 V y) (l : V ≤ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y)) (a : v ∈ V) (c : v ∈ D.cen V) : v = 0 :=
  matrix_linear_eq_zero_lem_494 h.1 (l a) (matrix_linear_iff_lem_1120.2 fun x m => matrix_linear_eq_zero_lem_1492 h (polyIdealPrimeDef h x m v a) fun u b => by
    rw [matrix_eq_lem_1910, neg_dotProduct, matrix_eq_lem_1636, matrix_eq_lem_1910 v, matrix_linear_iff_lem_1120.1 c u b]; simp)

theorem matrix_linear_eq_lem_10708 {M : Type} [AddCommGroup M] [Module ℂ M] (Φ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] M)
    (h : ∀ x ∈ A, ∀ z ∈ B, Φ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x)) (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 z)) = 0) : ∀ x ∈ core_arithmetic_le_lem A, ∀ z ∈ core_arithmetic_le_lem B, Φ x z = 0 := fun _ a z b =>
  submodule_le_lem_38 (W := LinearMap.ker (Φ.flip z)) (fun x a => submodule_le_lem_38 (W := LinearMap.ker (Φ _)) (h x a) b) a
theorem matrix_linear_eq_zero_lem_916 (x z : IsPolynomialRingsEqPred490 D.n ℚ) : ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x)) *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 z) = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (ad D.L ℚ x *ᵥ z)) := by
  rw [← matrix_linear_eq_lem_6016, matrix_eq_lem_2468]; rfl
theorem coeff_eq_lem_2 {n : ℕ} : mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (0 : IsPolynomialRingsEqPred490 n ℚ)) = 0 := funext fun _ => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26]
theorem polynomialRingsDef_124 (h : B ≤ D.cen A) : ∀ x ∈ core_arithmetic_le_lem A, ∀ z ∈ core_arithmetic_le_lem B, ad D.L ℂ x *ᵥ z = 0 :=
  matrix_linear_eq_lem_10708 (toLin'.toLinearMap ∘ₗ matrixDef_478 D.L ℂ) fun x a z b => (matrix_linear_eq_zero_lem_916 x z).trans (by rw [matrix_linear_iff_lem_1120.1 (h b) x a, coeff_eq_lem_2])
theorem linear_recurrence_le_lem (W : CoreArithmeticNs3798 D.n ℂ) : ∃ U : MatrixLinearNs1520 D.n, ∀ x, x ∈ U ↔ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x) ∈ W :=
  ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), fun x => by rw [matrix_eq_lem_1794]; rfl⟩
theorem sum_iff_lem (m : v ∈ U) : mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 v) ∈ core_arithmetic_le_lem U := matrix_linear_iff_lem_426.2 (submodule_iff_lem_144 m)
theorem matrix_linear_le_lem_1822 {x : IsPolynomialRingsEqPred490 D.n ℂ} (h : ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ x = 0) : x = 0 :=
  submodule_le_lem_38 (U := ⊥) (W := ⊥) (fun x a => by rw [(mem_bot ℚ).1 a, coeff_eq_lem_2]; rfl) (convex_measure_iff_lem_52.2 h)

theorem core_arithmetic_eq_lem_19180 {ι : Type} [Fintype ι] [DecidableEq ι] {H X : Matrix ι ι ℂ} (p : H.PosDef) (e : Xᴴ * H = H * X) {c : ℕ}
    (h : ∀ (t : ℂ) v, v ≠ 0 → X *ᵥ v = t • v → ‖t‖ ≤ c ∧ ∃ k : ℤ, t = k) : MatrixLinearNs2588 c X := by
  unfold MatrixLinearNs2588
  generalize hq : (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - C i : ℤ[X])) = q
  have k := card_eq_zero_lem_26 (X := X) (p := q.map (algebraMap ℤ ℂ)) fun t v n a => by
    obtain ⟨linear_recurrence_eq_lem_486, k, rfl⟩ := h t v n a
    rw [← hq, Polynomial.map_prod, eval_prod]
    rw [Complex.norm_intCast] at linear_recurrence_eq_lem_486
    exact Finset.prod_eq_zero (i := k) (Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast linear_recurrence_eq_lem_486))) (by simp)
  rw [map_pow, aeval_map_algebraMap] at k
  have e' : (aeval X q)ᴴ * H = H * aeval X q := by
    clear hq k
    induction q using Polynomial.induction_on with
    | C a => rw [aeval_C, eq_intCast, conjTranspose_intCast, Int.cast_comm]
    | add p q a b => rw [map_add, conjTranspose_add, add_mul, mul_add, a, b]
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc]
      generalize C a * Polynomial.X ^ n = r at h
      conv_rhs => rw [mul_comm r]
      rw [map_mul, map_mul, aeval_X, conjTranspose_mul, mul_assoc, h, ← mul_assoc, e, mul_assoc]
  generalize aeval X q = N at k e'
  have z : ∀ j u, N ^ j *ᵥ N *ᵥ u = 0 → N *ᵥ u = 0 := fun j => by
    induction j with
    | zero => simp
    | succ j ih => exact fun u h => by_contra fun n => (p.dotProduct_mulVec_pos n).ne' (by
        rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, e', ← mulVec_mulVec,
          ih _ (by rwa [pow_succ, ← mulVec_mulVec] at h)]; simp)
  exact toLin'.map_eq_zero_iff.1 (LinearMap.ext fun u => z _ u (by rw [k, zero_mulVec]))
theorem matrix_linear_prop_lem_1768 (hy : y ∈ D.X) {a b : IsPolynomialRingsEqPred490 D.n ℝ} (matrix_eq_lem_2602 : a ∈ matrixLinearDef_666 (submoduleDef_176 y)) (coreArithmeticDef_2492 : b ∈ matrixLinearDef_666 (D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y))) (e : a + b = y) :
    MatrixLinearNs2588 (D.n.factorial * (1 + D.n ^ 2)) (ad D.L ℂ ((D.n.factorial : ℂ) • I • mvpoly_poly_eq_lem_10 a)) := by
  have prodDef_40 := (matrix_linear_eq_lem_13516 hy).2.2
  refine core_arithmetic_eq_lem_19180 (H := matrixInjDef (D.exp_norm_exists_lem_6 y)) (matrix_linear_eq_of_matrix_lem_72 (complex_analytic_mem_lem_156 hy).2) ?_ fun t v n h => ?_
  · have := matrix_linear_eq_lem_6966 hy a
    rw [matrix_linear_mem_lem_246, matrix_linear_iff_lem_1038.1 (matrix_linear_iff_lem_238.2 inf_le_right matrix_eq_lem_2602) y prodDef_40, mulVec_zero, smul_zero, add_zero] at this
    have := congrArg matrixInjDef this
    rw [map_mul, map_neg, map_mul, ← matrix_eq_lem_2772, show matrixInjDef (ad D.L ℝ a) = ad D.L ℂ (mvpoly_poly_eq_lem_10 a) from (matrix_eq_lem_400 a).symm] at this
    generalize matrixInjDef (D.exp_norm_exists_lem_6 y) = H at this
    simp [matrix_linear_eq_zero_lem_1314, this]
  have c : ∀ x ∈ core_arithmetic_le_lem (D.submoduleDef_14 y), ad D.L ℂ x *ᵥ (I • mvpoly_poly_eq_lem_10 a) = 0 := fun x m =>
    polynomialRingsDef_124 (B := submoduleDef_176 y) inf_le_right x m _ (smul_mem _ _ (matrix_linear_iff_lem_426.2 matrix_eq_lem_2602))
  have m : I • mvpoly_poly_eq_lem_10 y ∈ core_arithmetic_le_lem (D.submoduleDef_14 y) := smul_mem _ _ (matrix_linear_iff_lem_426.2 prodDef_40)
  have h_val_hyp_172 : ∀ x, ad D.L ℂ (I • mvpoly_poly_eq_lem_10 y) *ᵥ ad D.L ℂ (I • mvpoly_poly_eq_lem_10 y) *ᵥ ad D.L ℂ (I • mvpoly_poly_eq_lem_10 y) *ᵥ x = ad D.L ℂ (I • mvpoly_poly_eq_lem_10 y) *ᵥ x := fun x => by
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', matrix_linear_eq_zero_lem_1314, _root_.smul_pow, matrix_linear_eq_lem_2648 (complex_analytic_mem_lem_156 hy), I_pow_three, neg_smul_neg]
  have e' : I • mvpoly_poly_eq_lem_10 b = I • mvpoly_poly_eq_lem_10 y - I • mvpoly_poly_eq_lem_10 a := by rw [← e]; ext i; simp [mvpoly_poly_eq_lem_10, mul_add]
  have st : ∀ x ∈ core_arithmetic_le_lem (D.submoduleDef_14 y), ad D.L ℂ (I • mvpoly_poly_eq_lem_10 y) *ᵥ x ∈ core_arithmetic_le_lem (D.submoduleDef_14 y) := submodule_eq_lem_98 (matrix_linear_eq_lem_13516 hy).2.1 _ m
  have k : ∀ x ∈ core_arithmetic_le_lem (D.submoduleDef_14 y), ad D.L ℂ (I • mvpoly_poly_eq_lem_10 b) * ad D.L ℂ x - ad D.L ℂ x * ad D.L ℂ (I • mvpoly_poly_eq_lem_10 b) =
      ad D.L ℂ (ad D.L ℂ (I • mvpoly_poly_eq_lem_10 y) *ᵥ x) := fun x m => by
    rw [← matrix_linear_eq_lem_4996, e', matrix_linear_eq_lem_7996, sub_mulVec, matrix_eq_lem_1910 (I • mvpoly_poly_eq_lem_10 a), c x m, neg_zero, sub_zero]
  obtain ⟨Q, q⟩ := linear_recurrence_le_lem ((span ℂ {Z | ∃ Y ∈ ad D.L ℂ '' core_arithmetic_le_lem (D.submoduleDef_14 y), ∃ Y' ∈ ad D.L ℂ '' core_arithmetic_le_lem (D.submoduleDef_14 y),
    Y * Y' - Y' * Y = Z}).comap (matrixDef_478 D.L ℂ))
  have g := fun (l : ℂ) w => card_eq_of_norm_lem (X := ad D.L ℂ (I • mvpoly_poly_eq_lem_10 b)) (submodule_le_lem_38 (fun x a => (q x).1 (matrix_linear_le_lem_794 (fun x a z b => (q _).2
    (subset_span ⟨_, ⟨_, sum_iff_lem a, rfl⟩, _, ⟨_, sum_iff_lem b, rfl⟩, by rw [← matrix_linear_eq_lem_4996, matrix_linear_eq_zero_lem_916]; rfl⟩)) a)) (smul_mem _ I (matrix_linear_iff_lem_426.2 coreArithmeticDef_2492)))
    (by
      rintro _ ⟨x, m, rfl⟩ _ _ rfl rfl
      rw [k x m, k _ (st x m), k _ (st _ (st x m)), h_val_hyp_172]) (l := l) (v := w)
  have ideal_norm_ideal_iff_lem := matrix_linear_eq_lem_4996 (L := D.L) (I • mvpoly_poly_eq_lem_10 y) (I • mvpoly_poly_eq_lem_10 a)
  rw [c _ m, sum_eq_zero_lem_176, eq_comm, sub_eq_zero] at ideal_norm_ideal_iff_lem
  rw [e', matrix_linear_eq_lem_7996, Fintype.card_fin] at g
  rw [matrix_linear_eq_zero_lem_1314, smul_mulVec] at h
  have linear_recurrence_eq_lem_96 : (D.n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 D.n.factorial_ne_zero
  obtain ⟨l, rfl⟩ : ∃ l, t = D.n.factorial * l := ⟨_, (mul_div_cancel₀ t linear_recurrence_eq_lem_96).symm⟩
  rw [mul_smul] at h
  replace h := smul_right_injective _ linear_recurrence_eq_lem_96 h
  generalize ad D.L ℂ (I • mvpoly_poly_eq_lem_10 y) = Y at g ideal_norm_ideal_iff_lem h_val_hyp_172
  generalize ad D.L ℂ (I • mvpoly_poly_eq_lem_10 a) = A at g ideal_norm_ideal_iff_lem h
  have u : ∀ w, A *ᵥ w = l • w → A *ᵥ Y *ᵥ w = l • Y *ᵥ w := fun w h => by
    rw [mulVec_mulVec, ← ideal_norm_ideal_iff_lem, ← mulVec_mulVec, h, mulVec_smul]
  obtain ⟨s, s1, w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38⟩ : ∃ s : ℤ, ‖(s : ℂ)‖ ≤ 1 ∧ ∃ w ≠ 0, Y *ᵥ w = (s : ℂ) • w ∧ A *ᵥ w = l • w := by
    by_cases h1 : Y *ᵥ v = 0
    · exact ⟨0, by simp, v, n, by simpa, h⟩
    by_cases h2 : Y *ᵥ Y *ᵥ v = Y *ᵥ v
    · exact ⟨1, by simp, _, h1, by rw [h2, Int.cast_one, one_smul], u _ h⟩
    exact ⟨-1, by simp, _, sub_ne_zero.2 h2, by rw [mulVec_sub, h_val_hyp_172, Int.cast_neg, Int.cast_one, neg_one_smul, neg_sub],
      by rw [mulVec_sub, u _ h, u _ (u _ h), smul_sub]⟩
  obtain ⟨g1, j, g2⟩ := g (s - l) w polynomial_rings_lt_lem_158 (by rw [sub_mulVec, abelianHeightsDef_260, complexAnalyticDef_38, sub_smul])
  refine ⟨?_, D.n.factorial * s - j, by push_cast; linear_combination -g2⟩
  rw [norm_mul, Complex.norm_natCast]; push_cast
  exact mul_le_mul_of_nonneg_left ((norm_le_norm_add_norm_sub _ _).trans (add_le_add s1 g1)) (Nat.cast_nonneg _)
theorem sum_prop_of_coeff_lem (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (D : PolynomialRingsNs280) : ∃ c : ℕ, ∀ y ∈ D.X, core_arithmetic_le_lem (submoduleDef_176 y) ≤ span ℂ {z ∈ core_arithmetic_le_lem (submoduleDef_176 y) | MatrixLinearNs2588 c (ad D.L ℂ z)} := by
  refine ⟨D.n.factorial * (1 + D.n ^ 2), fun y hy => ?_⟩
  obtain ⟨a, matrix_eq_lem_2602, b, coreArithmeticDef_2492, e⟩ := mem_sup.1 (matrix_linear_eq_lem_5590.le (matrix_linear_iff_lem_238.2 (zmodZmodDef hy).ge (matrix_linear_eq_lem_13516 hy).2.2))
  have k := matrix_linear_prop_lem_1768 hy matrix_eq_lem_2602 coreArithmeticDef_2492 e
  generalize D.n.factorial * (1 + D.n ^ 2) = c at k
  obtain ⟨Q, q⟩ := linear_recurrence_le_lem (span ℂ {z ∈ core_arithmetic_le_lem (submoduleDef_176 y) | MatrixLinearNs2588 c (ad D.L ℂ z)})
  have l : Q ≤ submoduleDef_176 y := fun x m => matrix_linear_iff_lem_854.1 (matrix_linear_iff_lem_426.1 (span_le.2 (fun _ => And.left) ((q x).1 m)))
  have d : _ ≤ core_arithmetic_le_lem Q := finrank_exists_of_card_abs_lem (fun _ => PureShimura.MatrixLinearNs826.ArtinGaloisNs2478.artin_galois_eq_lem_2448 a2) (W := span ℂ {z ∈ core_arithmetic_le_lem (submoduleDef_176 y) | MatrixLinearNs2588 c (ad D.L ℂ z)}) (fun τ w m => by
    induction m using span_induction with
    | mem z m =>
      refine subset_span ⟨matrix_linear_mem_lem_378 τ m.1, ?_⟩
      rw [show ad D.L ℂ (τ ∘ z) = τ.toRingHom.mapMatrix.toIntAlgHom (ad D.L ℂ z) by ext; simp [ad, Matrix.sum_apply], MatrixLinearNs2588,
        aeval_algHom_apply, m.2, map_zero]
    | zero => rw [show τ ∘ (0 : IsPolynomialRingsEqPred490 D.n ℂ) = 0 from funext fun _ => map_zero τ]; exact zero_mem _
    | add x z _ _ p r => rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _]; exact add_mem p r
    | smul s x _ p => rw [show τ ∘ (s • x) = τ s • τ ∘ x from funext fun _ => map_mul τ _ _]; exact smul_mem _ _ p)
    fun x m => by rw [← matrix_eq_lem_1794] at m ⊢; exact sum_iff_lem ((q x).2 m)
  have l' : Q ⊔ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y) ≤ D.submoduleDef_14 y := sup_le (l.trans inf_le_left) (matrixLinearDef_510 hy)
  have s : D.submoduleDef_14 y ≤ Q ⊔ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y) := sInf_le ⟨fun _ a _ b => mem_sup_right (submodule_mem_lem_176 (l' a) (l' b)),
    matrix_linear_eq_lem_5590.ge (mem_sup.2 ⟨a, matrix_linear_iff_lem_426.1 ((smul_mem_iff _ I_ne_zero).1 ((smul_mem_iff _ (Nat.cast_ne_zero.2 D.n.factorial_ne_zero)).1
      (d (subset_span ⟨smul_mem _ _ (smul_mem _ _ (matrix_linear_iff_lem_426.2 matrix_eq_lem_2602)), k⟩)))), b, coreArithmeticDef_2492, e⟩)⟩
  refine submodule_le_lem_38 fun z m => (q z).1 ?_
  obtain ⟨u, u1, w, abelianHeightsDef_260, rfl⟩ := mem_sup.1 (s m.1)
  rwa [matrix_linear_eq_zero_lem_494 hy abelianHeightsDef_260 ((Submodule.add_mem_iff_right _ (l u1)).1 m).2, add_zero]

theorem matrix_linear_eq_lem_2798 {g : ℕ} {τ : MatrixLinearNs2372.ArtinGaloisNs1088 g} (h : τ ∈ MatrixLinearNs2372.absDef_314 g) : MatrixLinearNs2372.artinGaloisDef_132 τ * MatrixLinearNs2372.artinGaloisDef_132 τ = -1 := by
  have u := (isUnit_iff_isUnit_det _).1 h.2.isUnit
  have a := mul_nonsing_inv _ u
  have b := nonsing_inv_mul _ u
  unfold MatrixLinearNs2372.artinGaloisDef_132
  generalize (τ.map im)⁻¹ = R at a b
  generalize τ.map im = Q at a b
  generalize τ.map re = P
  have c : Q * (R * P) = P := by rw [← mul_assoc, a, one_mul]
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj]
  simp only [mul_neg, neg_mul, mul_add, add_mul, mul_assoc, a, b, c, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> abel
section
variable {E : Type} [Ring E] [Algebra ℂ E] {σ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] E}
variable (y U σ) in
def IsMultiplicativeSpectrumPoint : Prop := ∀ x ∈ core_arithmetic_le_lem U, (∀ x' ∈ core_arithmetic_le_lem U, σ (matrix_linear_le_of_matrix_lem_2 D.L ℂ x x') = σ x * σ x' - σ x' * σ x) ∧
  (D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x = x ∨ D.pm y *ᵥ x = x → ∀ τ : ℂ ≃+* ℂ, σ (τ ∘ x) ^ 2 = 0)
theorem IsMultiplicativeSpectrumPoint.matrixDef [FiniteDimensional ℂ E] (s : IsMultiplicativeSpectrumPoint y U σ) (i : ∀ x ∈ core_arithmetic_le_lem U, σ x = 0 → x = 0) :
    ∃ (m : ℕ) (σ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CoreArithmeticNs1920 m ℂ), PolynomialRingsNs272 y U σ ∧ Set.InjOn σ (core_arithmetic_le_lem U) :=
  ⟨_, (Algebra.leftMulMatrix (Module.finBasis ℂ E)).toLinearMap ∘ₗ σ, fun x a =>
    ⟨fun z b => by simp [(s x a).1 z b], fun p τ => (map_pow (Algebra.leftMulMatrix (Module.finBasis ℂ E)) _ _).symm.trans
      (by rw [(s x a).2 p τ, map_zero])⟩,
    fun x a z b e => sub_eq_zero.1 (i _ (sub_mem a b) ((map_sub σ x z).trans
      (sub_eq_zero.2 (Algebra.leftMulMatrix_injective (Module.finBasis ℂ E) e))))⟩
theorem witt_subspace_eq_lem_3280 : core_arithmetic_le_lem (A ⊔ B) ≤ core_arithmetic_le_lem A ⊔ core_arithmetic_le_lem B := by
  obtain ⟨Q, q⟩ := linear_recurrence_le_lem (core_arithmetic_le_lem A ⊔ core_arithmetic_le_lem B)
  exact submodule_le_lem_38 fun x a => (q x).1 (sup_le (c := Q) (fun x a => (q x).2 (mem_sup_left (sum_iff_lem a)))
    (fun x a => (q x).2 (mem_sup_right (sum_iff_lem a))) a)
theorem core_arithmetic_eventually_lem_14 (h : D.ArtinGaloisNs1668 A y) {x : IsPolynomialRingsEqPred490 D.n ℂ} (a : x ∈ core_arithmetic_le_lem A) : D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x ∈ core_arithmetic_le_lem A ∧ D.pm y *ᵥ x ∈ core_arithmetic_le_lem A := by
  have k : ∀ x ∈ core_arithmetic_le_lem A, D.artinGaloisDef_152 y *ᵥ x ∈ core_arithmetic_le_lem A := submodule_le_lem_38 (W := (core_arithmetic_le_lem A).comap (D.artinGaloisDef_152 y).mulVecLin) fun x a =>
    (congrArg (· ∈ core_arithmetic_le_lem A) (matrix_eq_lem_2468 y (matrix_linear_prop_of_prime_lem_26 x))).mp (matrix_linear_iff_lem_426.2 (h.2.2 x a))
  simp only [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.pm, neg_mulVec, smul_mulVec, add_mulVec, sub_mulVec, pow_two, ← mulVec_mulVec]
  exact ⟨neg_mem (smul_mem _ _ (add_mem (smul_mem _ _ (k x a)) (k _ (k x a)))),
    smul_mem _ _ (sub_mem (smul_mem _ _ (k x a)) (k _ (k x a)))⟩
theorem IsMultiplicativeSpectrumPoint.ext (s : IsMultiplicativeSpectrumPoint y A σ) (h : D.ArtinGaloisNs1668 A y) (h' : D.ArtinGaloisNs1668 B y) (c : B ≤ D.cen A) {π : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 D.n ℂ}
    (p : ∀ a ∈ core_arithmetic_le_lem A, ∀ b ∈ core_arithmetic_le_lem B, π (a + b) = a) : IsMultiplicativeSpectrumPoint y (A ⊔ B) (σ ∘ₗ π) := fun x m => by
  obtain ⟨a, matrix_eq_lem_2602, b, coreArithmeticDef_2492, rfl⟩ := mem_sup.1 (witt_subspace_eq_lem_3280 m)
  refine ⟨fun z m => ?_, fun e τ => ?_⟩
  · obtain ⟨a', ma', b', mb', rfl⟩ := mem_sup.1 (witt_subspace_eq_lem_3280 m)
    simp only [LinearMap.comp_apply]
    rw [p a matrix_eq_lem_2602 b coreArithmeticDef_2492, p a' ma' b' mb', ← (s a matrix_eq_lem_2602).1 a' ma', ← p _ (submodule_eq_lem_98 h.2.1 a matrix_eq_lem_2602 a' ma') _ (submodule_eq_lem_98 h'.2.1 b coreArithmeticDef_2492 b' mb')]
    simp only [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, polynomialRingsDef_124 c a matrix_eq_lem_2602 b' mb', matrix_eq_lem_1910 b a', polynomialRingsDef_124 c a' ma' b coreArithmeticDef_2492, neg_zero, add_zero,
      zero_add]
  rw [LinearMap.comp_apply, show τ ∘ (a + b) = τ ∘ a + τ ∘ b from funext fun _ => map_add τ _ _,
    p _ (matrix_linear_mem_lem_378 τ matrix_eq_lem_2602) _ (matrix_linear_mem_lem_378 τ coreArithmeticDef_2492)]
  exact (s a matrix_eq_lem_2602).2 (e.imp (fun e => by rw [← p _ (core_arithmetic_eventually_lem_14 h matrix_eq_lem_2602).1 _ (core_arithmetic_eventually_lem_14 h' coreArithmeticDef_2492).1, ← mulVec_add, e, p a matrix_eq_lem_2602 b coreArithmeticDef_2492])
    fun e => by rw [← p _ (core_arithmetic_eventually_lem_14 h matrix_eq_lem_2602).2 _ (core_arithmetic_eventually_lem_14 h' coreArithmeticDef_2492).2, ← mulVec_add, e, p a matrix_eq_lem_2602 b coreArithmeticDef_2492]) τ
theorem tendsto_norm_eq_lem_4 {J X : E} {s : ℂ} (j : J * J = -1) (s0 : s ≠ 0) (h : J * X - X * J = s • X) : X ^ 2 = 0 := by
  have a : J * X = -(X * J) := smul_right_injective _ s0 (by
    change s • _ = s • _
    rw [smul_neg, ← mul_smul_comm, ← smul_mul_assoc, ← h, mul_sub, sub_mul, ← mul_assoc, mul_assoc X, j]; noncomm_ring)
  refine (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero s0)).1 ?_
  have b : J * X * X = X * X * J := by rw [a, neg_mul, mul_assoc, a, mul_neg, neg_neg, mul_assoc]
  rw [mul_smul, two_smul, pow_two]
  nth_rewrite 1 [← smul_mul_assoc]
  rw [← mul_smul_comm, ← h, sub_mul, b]; noncomm_ring
end
theorem log_le_lem {g : ℕ} {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] MatrixLinearNs2372.AbelianHeightsNs14 g ℚ} {τ : MatrixLinearNs2372.ArtinGaloisNs1088 g} (h : Real D U ρ y τ) :
    IsMultiplicativeSpectrumPoint y U (coreArithmeticDef_1672 ρ ℂ) ∧ ∀ x ∈ core_arithmetic_le_lem U, coreArithmeticDef_1672 ρ ℂ x = 0 → x = 0 := by
  obtain ⟨t, s, i, b, r, r1, r2⟩ := h
  have q : ∀ x, coreArithmeticDef_1672 ρ ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x)) = (Rat.castHom ℂ).mapMatrix (ρ x) := fun x => by rw [matrix_eq_lem_1794, matrix_eq_lem_1150]; rfl
  refine ⟨fun x m => ⟨fun z m' => sub_eq_zero.1 (matrix_linear_eq_lem_10708 ((toLin'.toLinearMap ∘ₗ matrixDef_478 D.L ℂ).compr₂ (coreArithmeticDef_1672 ρ ℂ) -
    ((LinearMap.mul ℂ _).compl₁₂ (coreArithmeticDef_1672 ρ ℂ) (coreArithmeticDef_1672 ρ ℂ) - ((LinearMap.mul ℂ _).compl₁₂ (coreArithmeticDef_1672 ρ ℂ) (coreArithmeticDef_1672 ρ ℂ)).flip))
    (fun x a z c => ?_) x m z m'), fun e τ' => ?_⟩, fun x m e => matrix_linear_le_lem_1822 fun φ => i (convex_measure_iff_lem_52.1 m φ) (zero_mem U) ?_⟩
  · change coreArithmeticDef_1672 ρ ℂ (ad D.L ℂ _ *ᵥ _) - (coreArithmeticDef_1672 ρ ℂ _ * coreArithmeticDef_1672 ρ ℂ _ - coreArithmeticDef_1672 ρ ℂ _ * coreArithmeticDef_1672 ρ ℂ _) = 0
    rw [matrix_linear_eq_zero_lem_916, q, q, q, (b x a).2 z c, map_sub, map_mul, map_mul, sub_self]
  · have matrix_linear_le_lem_238 : ∀ x, matrixInjDef (r x) = coreArithmeticDef_1672 ρ ℂ (mvpoly_poly_eq_lem_10 x) := fun x => (congrArg matrixInjDef ((submodule_iff_lem_198 (U := ⊤) (W := LinearMap.eqLocus r (coreArithmeticDef_1672 ρ ℝ))).2
      (fun x _ => (r1 x).trans (matrix_linear_eq_lem_9902 ρ x).symm) matrix_linear_mem_lem_2534)).trans (matrix_eq_lem_1606 ρ x).symm
    have k : matrixInjDef (MatrixLinearNs2372.artinGaloisDef_132 τ) * coreArithmeticDef_1672 ρ ℂ x - coreArithmeticDef_1672 ρ ℂ x * matrixInjDef (MatrixLinearNs2372.artinGaloisDef_132 τ) = (2 : ℂ) • coreArithmeticDef_1672 ρ ℂ (D.artinGaloisDef_152 y *ᵥ x) :=
      submodule_le_lem_38 (W := LinearMap.eqLocus ((LinearMap.mulLeft ℂ (matrixInjDef (MatrixLinearNs2372.artinGaloisDef_132 τ)) - LinearMap.mulRight ℂ (matrixInjDef (MatrixLinearNs2372.artinGaloisDef_132 τ))) ∘ₗ coreArithmeticDef_1672 ρ ℂ)
        ((2 : ℂ) • coreArithmeticDef_1672 ρ ℂ ∘ₗ (D.artinGaloisDef_152 y).mulVecLin)) (fun x a => by
          have := congrArg matrixInjDef (r2 _ (submodule_iff_lem_144 a))
          rw [two_smul, map_sub, map_mul, map_mul, map_add, matrix_linear_le_lem_238, matrix_linear_le_lem_238, matrix_eq_lem_2468, ← two_smul ℂ] at this
          exact this) m
    have h_val_hyp_172 : D.artinGaloisDef_152 y * D.artinGaloisDef_152 y ^ 2 = -D.artinGaloisDef_152 y := (pow_succ' _ 2).symm.trans (matrix_linear_eq_lem_2648 (complex_analytic_mem_lem_156 t.1.1))
    obtain ⟨c, c0, c1⟩ : ∃ c : ℂ, c ≠ 0 ∧ D.artinGaloisDef_152 y *ᵥ x = c • x := by
      refine e.elim (fun e => ⟨I, I_ne_zero, ?_⟩) fun e => ⟨-I, neg_ne_zero.2 I_ne_zero, ?_⟩ <;>
        rw [← e, mulVec_mulVec, ← smul_mulVec] <;> congr 1 <;>
        simp only [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.pm, mul_neg, mul_smul_comm, mul_add, mul_sub, h_val_hyp_172, ← pow_two] <;>
        match_scalars <;> ring_nf <;> norm_num
    rw [c1, map_smul, smul_smul] at k
    rw [show coreArithmeticDef_1672 ρ ℂ (τ' ∘ x) = τ'.toRingHom.mapMatrix (coreArithmeticDef_1672 ρ ℂ x) by
      ext; simp [coreArithmeticDef_1672, Fintype.linearCombination_apply, Matrix.sum_apply], ← map_pow,
      tendsto_norm_eq_lem_4 (by rw [← map_mul, matrix_linear_eq_lem_2798 s, map_neg, map_one]) (mul_ne_zero two_ne_zero c0) k, map_zero]
  rw [map_zero, pi_eq_sum_univ' (φ ∘ x), map_sum]
  ext i j
  have := congrArg φ (congrFun (congrFun e i) j)
  simp only [coreArithmeticDef_1672, Fintype.linearCombination_apply, Matrix.sum_apply, map_sum, Matrix.smul_apply, map_apply, smul_eq_mul,
    mul_comm (x _), ← Rat.smul_def, map_smul, Matrix.zero_apply, map_zero] at this
  simpa [Matrix.sum_apply, mul_comm] using this
theorem ex (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) (hy : y ∈ D.X) : ∃ 𝔢 U, CoreArithmeticNs518 (D := D) y U 𝔢 := by
  obtain ⟨U, ⟨n, l, m, σ, s, i⟩, IsMatrixLinearLePred76⟩ := wellFounded_gt.has_min {U : MatrixLinearNs1520 D.n | D.ArtinGaloisNs1668 U y ∧ U ≤ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y) ∧
    ∃ (m : ℕ) (σ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CoreArithmeticNs1920 m ℂ), PolynomialRingsNs272 y U σ ∧ Set.InjOn σ (core_arithmetic_le_lem U)} ⟨⊥, matrix_linear_prop_lem_2132 hy bot_le (by simp), bot_le,
      IsMultiplicativeSpectrumPoint.matrixDef (E := ℂ) (σ := 0) (fun _ _ => by simp) fun _ a _ => matrix_linear_le_lem_1822 (convex_measure_iff_lem_52.1 a)⟩
  refine ⟨_, U, ⟨matrix_linear_eq_zero_lem_1696 (matrix_linear_le_lem_2226 (matrix_linear_eq_zero_lem_344 hy) (matrixLinearDef_510 hy) n) inf_le_left, inf_le_left.trans (matrixLinearDef_510 hy), fun V l' n0 g ρ τ r => ?_⟩,
    matrix_linear_eq_zero_lem_1696 n l, split (matrix_linear_eq_zero_lem_344 hy) (matrixLinearDef_510 hy) n (matrix_linear_le_lem_794 n.2.1) l, inf_le_right, m, σ, s, i⟩
  have d : ∀ v ∈ U, v ∈ V → v = 0 := fun v a b => norm_exists_of_closed_lem n l a (l' b).2
  have sqrtNormIntegralDef := sup_le l (l'.trans inf_le_left)
  obtain ⟨f, f1⟩ := LinearMap.exists_leftInverse_of_injective ((core_arithmetic_le_lem V).mkQ ∘ₗ (core_arithmetic_le_lem U).subtype) (LinearMap.ker_eq_bot'.2
    fun x e => Subtype.ext (matrix_linear_le_lem_1822 fun φ => d _ (convex_measure_iff_lem_52.1 x.2 φ) (convex_measure_iff_lem_52.1 ((Quotient.mk_eq_zero _).1 e) φ)))
  obtain ⟨π, p⟩ : ∃ π : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 D.n ℂ, ∀ a ∈ core_arithmetic_le_lem U, ∀ b ∈ core_arithmetic_le_lem V, π (a + b) = a :=
    ⟨(core_arithmetic_le_lem U).subtype ∘ₗ f ∘ₗ (core_arithmetic_le_lem V).mkQ, fun a c b e => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, map_add, mkQ_apply _ b, (Quotient.mk_eq_zero _).2 e, add_zero]
      exact congrArg Subtype.val (LinearMap.congr_fun f1 ⟨a, c⟩)⟩
  have p' : ∀ b ∈ core_arithmetic_le_lem V, ∀ a ∈ core_arithmetic_le_lem U, (1 - π) (b + a) = b := fun b e a c => by
    rw [add_comm, LinearMap.sub_apply, p a c b e]; exact add_sub_cancel_left a b
  have s1 := IsMultiplicativeSpectrumPoint.ext (σ := σ) s n r.1.1 (l'.trans inf_le_right) p
  have s2 := (log_le_lem r).1.ext r.1.1 n (fun u a => matrix_linear_iff_lem_1120.2 fun v b => by rw [matrix_eq_lem_1910, matrix_linear_iff_lem_1120.1 (l' b).2 u a, neg_zero]) p'
  rw [sup_comm] at s2
  refine IsMatrixLinearLePred76 (U ⊔ V) ⟨matrix_linear_prop_lem_2132 hy (sqrtNormIntegralDef.trans (matrixLinearDef_510 hy)) fun x a => sup_le (c := (U ⊔ V).comap (ad D.L ℚ x).mulVecLin)
    (fun v c => mem_sup_left (polyIdealPrimeDef n x a v c)) fun v c => mem_sup_right (polyIdealPrimeDef r.1.1 x a v c), sqrtNormIntegralDef,
    IsMultiplicativeSpectrumPoint.matrixDef (σ := (σ ∘ₗ π).prod (coreArithmeticDef_1672 ρ ℂ ∘ₗ (1 - π))) (fun x a => ⟨fun z b => Prod.ext ((s1 x a).1 z b) ((s2 x a).1 z b),
      fun e τ => Prod.ext ((s1 x a).2 e τ) ((s2 x a).2 e τ)⟩) fun x c e => ?_⟩
    (left_lt_sup.2 fun c => n0 (eq_bot_iff.2 fun v a => d v (c a) a))
  obtain ⟨a, matrix_eq_lem_2602, b, coreArithmeticDef_2492, rfl⟩ := mem_sup.1 (witt_subspace_eq_lem_3280 c)
  have e1 : σ (π (a + b)) = σ 0 := (congrArg Prod.fst e).trans σ.map_zero.symm
  have e2 : coreArithmeticDef_1672 ρ ℂ ((1 - π) (a + b)) = 0 := congrArg Prod.snd e
  rw [p a matrix_eq_lem_2602 b coreArithmeticDef_2492] at e1
  rw [add_comm, p' b coreArithmeticDef_2492 a matrix_eq_lem_2602] at e2
  rw [i matrix_eq_lem_2602 (zero_mem _) e1, (log_le_lem r).2 b coreArithmeticDef_2492 e2, add_zero]

end PureShimura.BinaryPolynomial.CoreArithmeticNs90

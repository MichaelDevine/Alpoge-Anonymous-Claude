module

public import Proofs.PolynomialRings.MatrixLinearNs370CombinatoricsGraphNs4

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
namespace PolynomialRingsNs662
open ConvexMeasureNs2026 MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

theorem mvpoly_poly_eq_lem_348 (m : CombinatoricsGraphNs4 n) : ∑ i, m.1 i = n := (Finset.mem_piAntidiag.1 m.2).1

def mk (a : Fin 3 → ℕ) (h : ∑ i, a i = n) : CombinatoricsGraphNs4 n := ⟨a, Finset.mem_piAntidiag.2 ⟨h, fun _ _ => Finset.mem_univ _⟩⟩

def polynomialRingsDef_1234 (m : CombinatoricsGraphNs4 n) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm m.1

@[simp] theorem inj_eq_lem_278 (m : CombinatoricsGraphNs4 n) (i : Fin 3) : polynomialRingsDef_1234 m i = m.1 i := rfl

theorem mvpoly_poly_inj_eq_lem_8 : Function.Injective (polynomialRingsDef_1234 : CombinatoricsGraphNs4 n → _) := fun _ _ h =>
  Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)

theorem deg_eq_lem_30 (m : CombinatoricsGraphNs4 n) : (polynomialRingsDef_1234 m).degree = n := by
  rw [Finsupp.degree_eq_sum]; exact mvpoly_poly_eq_lem_348 m

theorem polynomial_rings_eq_lem_5778 (σ : Equiv.Perm (Fin 3)) (m : CombinatoricsGraphNs4 n) : m.1 (σ 0) + m.1 (σ 1) + m.1 (σ 2) = n := by
  have := mvpoly_poly_eq_lem_348 m
  rwa [← Equiv.sum_comp σ, Fin.sum_univ_three] at this

theorem coeff_finite_of_sum_lem {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) :
    f = ∑ m : CombinatoricsGraphNs4 n, monomial (polynomialRingsDef_1234 m) (f.coeff (polynomialRingsDef_1234 m)) := by
  ext a
  rw [coeff_sum]
  by_cases ha : a.degree = n
  · let m : CombinatoricsGraphNs4 n := mk a (by rw [← ha, Finsupp.degree_eq_sum])
    have hm : polynomialRingsDef_1234 m = a := Finsupp.ext fun _ => rfl
    rw [Finset.sum_eq_single m (fun m' _ h => ?_) (by simp), hm, coeff_monomial, ite_eq_left rfl]
    rw [coeff_monomial, ite_eq_right fun e => h (mvpoly_poly_inj_eq_lem_8 (e.trans hm.symm))]
  · rw [hf.coeff_eq_zero ha]
    refine (Finset.sum_eq_zero fun m _ => ?_).symm
    rw [coeff_monomial, ite_eq_right fun e => ha (by rw [← e, deg_eq_lem_30])]

def matrix_linear_prop_of_mvpoly_poly_lem_16 (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : MvPolynomial (Fin 3) K := ∑ i, C (g r i) * X i
def suppSumDef (g : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) : MvPolynomial (Fin 3) K := ∏ r, matrix_linear_prop_of_mvpoly_poly_lem_16 g r ^ a r

theorem coeff_eq_of_matrix_lem (g : Matrix (Fin 3) (Fin 3) K) (m m' : CombinatoricsGraphNs4 n) :
    mvpolyPolyMatrixDef_74 g n m m' = (suppSumDef g m'.1).coeff (polynomialRingsDef_1234 m) := rfl

theorem mvpoly_poly_eq_lem_660 (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : (matrix_linear_prop_of_mvpoly_poly_lem_16 g r).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X K i).C_mul _

theorem polynomial_rings_eq_of_matrix_lem_146 (g : Matrix (Fin 3) (Fin 3) K) (m : CombinatoricsGraphNs4 n) : (suppSumDef g m.1).IsHomogeneous n := by
  have := IsHomogeneous.prod Finset.univ (fun r => matrix_linear_prop_of_mvpoly_poly_lem_16 g r ^ m.1 r) m.1 fun r _ => by
    simpa using (mvpoly_poly_eq_lem_660 g r).pow (m.1 r)
  rwa [mvpoly_poly_eq_lem_348] at this

theorem mvpoly_poly_eq_of_matrix_lem_22 {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) : matrix_linear_prop_of_mvpoly_poly_lem_16 g r = X i := by
  rw [matrix_linear_prop_of_mvpoly_poly_lem_16, Finset.sum_eq_single i (fun k _ hk => by simp [h, hk]) (by simp)]
  simp [h]

theorem mvpoly_poly_matrix_eq_lem (m : CombinatoricsGraphNs4 n) : (∏ r, X r ^ m.1 r : MvPolynomial (Fin 3) K) = monomial (polynomialRingsDef_1234 m) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  rfl

theorem matrix_eq_lem_2904 : mvpolyPolyMatrixDef_74 (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  have : ∀ r, matrix_linear_prop_of_mvpoly_poly_lem_16 (1 : Matrix (Fin 3) (Fin 3) K) r = X r := fun r =>
    mvpoly_poly_eq_of_matrix_lem_22 (funext fun i => by simp [Matrix.one_apply, Pi.single_apply, eq_comm])
  simp [coeff_eq_of_matrix_lem, suppSumDef, this, mvpoly_poly_matrix_eq_lem, coeff_monomial, Matrix.one_apply, mvpoly_poly_inj_eq_lem_8.eq_iff, eq_comm]

theorem sum_eq_lem_186 (g γ : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : aeval (matrix_linear_prop_of_mvpoly_poly_lem_16 γ) (matrix_linear_prop_of_mvpoly_poly_lem_16 g r) = matrix_linear_prop_of_mvpoly_poly_lem_16 (g * γ) r := by
  simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    algebraMap_eq, mul_assoc]
  exact Finset.sum_comm

theorem polynomial_rings_eq_of_matrix_lem_10 (g γ : Matrix (Fin 3) (Fin 3) K) : mvpolyPolyMatrixDef_74 (g * γ) n = mvpolyPolyMatrixDef_74 γ n * mvpolyPolyMatrixDef_74 g n := by
  ext m m'
  have e : suppSumDef (g * γ) m'.1 = aeval (matrix_linear_prop_of_mvpoly_poly_lem_16 γ) (suppSumDef g m'.1) := by simp only [suppSumDef, map_prod, map_pow, sum_eq_lem_186]
  rw [coeff_eq_of_matrix_lem, e, coeff_finite_of_sum_lem (polynomial_rings_eq_of_matrix_lem_146 g m'), map_sum, coeff_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul, Finsupp.prod_fintype _ _ (by simp), mul_comm]
  rfl

def up (i : Fin 3) (m : CombinatoricsGraphNs4 n) : CombinatoricsGraphNs4 (n + 1) :=
  mk (m.1 + Pi.single i 1) (by simp [Finset.sum_add_distrib, mvpoly_poly_eq_lem_348])

theorem inj_eq_lem_236 (i : Fin 3) (m : CombinatoricsGraphNs4 n) (k : Fin 3) : (up i m).1 k = m.1 k + if k = i then 1 else 0 := by
  simp [up, mk, Pi.single_apply]

theorem inj_eq_lem_320 (i : Fin 3) : Function.Injective (up i : CombinatoricsGraphNs4 n → _) := fun _ _ h =>
  Subtype.ext (add_right_cancel (congrArg Subtype.val h))

theorem polynomial_rings_exists_of_inj_lem {i : Fin 3} {m : CombinatoricsGraphNs4 (n + 1)} (h : m.1 i ≠ 0) : ∃ m', up i m' = m := by
  have hs := mvpoly_poly_eq_lem_348 m
  rw [Fin.sum_univ_three] at hs
  refine ⟨mk (fun k => m.1 k - if k = i then 1 else 0) ?_, Subtype.ext (funext fun k => ?_)⟩
  · rw [Fin.sum_univ_three]
    fin_cases i <;> simp at h ⊢ <;> omega
  · rw [inj_eq_lem_236]
    by_cases hk : k = i
    · subst hk
      simp only [mk, ite_true]
      omega
    · simp [mk, hk]

theorem polynomial_rings_eq_of_matrix_lem_186 {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) (m m' : CombinatoricsGraphNs4 n) :
    mvpolyPolyMatrixDef_74 g (n + 1) (up i m) (up r m') = mvpolyPolyMatrixDef_74 g n m m' := by
  have e₁ : suppSumDef g (up r m').1 = X i * suppSumDef g m'.1 := by
    simp only [suppSumDef, inj_eq_lem_236, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true, mvpoly_poly_eq_of_matrix_lem_22 h, mul_comm]
  have e₂ : polynomialRingsDef_1234 (up i m) = Finsupp.single i 1 + polynomialRingsDef_1234 m := Finsupp.ext fun k => by
    simp [inj_eq_lem_236, Finsupp.single_apply, eq_comm, add_comm]
  rw [coeff_eq_of_matrix_lem, coeff_eq_of_matrix_lem, e₁, e₂, coeff_X_mul]

variable {W : Type} [AddCommGroup W] [Module K W]

theorem polynomial_rings_eq_of_matrix_lem_64 {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) {y : CombinatoricsGraphNs4 (n + 1) → W}
    (hy : ∀ m, m.1 r = 0 → y m = 0) : arithmeticAction W (mvpolyPolyMatrixDef_74 g (n + 1)) y ∘ up i = arithmeticAction W (mvpolyPolyMatrixDef_74 g n) (y ∘ up r) := by
  funext m
  rw [Function.comp_apply, matrix_sum_iff_lem_12, matrix_sum_iff_lem_12]
  refine (Fintype.sum_of_injective (up r) (inj_eq_lem_320 r) _ _ (fun m' hm' => ?_) fun m' => ?_).symm
  · rw [hy m' (by_contra fun h => hm' (polynomial_rings_exists_of_inj_lem h)), smul_zero]
  · rw [polynomial_rings_eq_of_matrix_lem_186 h]; rfl

def slice (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1)) : CombinatoricsGraphNs4 n :=
  mk (fun i => ![(r : ℕ), d - r, n - d] (σ.symm i)) (by
    rw [← Equiv.sum_comp σ, Fin.sum_univ_three]
    have := r.2
    simp
    omega)

section
variable (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1))
theorem polynomial_rings_eq_lem_3930 : (slice σ hd r).1 (σ 0) = r := by simp [slice, mk]
theorem polynomial_rings_eq_lem_3036 : (slice σ hd r).1 (σ 1) = d - r := by simp [slice, mk]
theorem polynomial_rings_eq_lem_712 : (slice σ hd r).1 (σ 2) = n - d := by simp [slice, mk]
end

theorem polynomial_rings_eq_lem_2656 (σ : Equiv.Perm (Fin 3)) {m m' : CombinatoricsGraphNs4 n} (h₀ : m.1 (σ 0) = m'.1 (σ 0))
    (h₂ : m.1 (σ 2) = m'.1 (σ 2)) : m = m' := by
  have := polynomial_rings_eq_lem_5778 σ m
  have := polynomial_rings_eq_lem_5778 σ m'
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨k, rfl⟩ := σ.surjective i
  fin_cases k
  exacts [h₀, by simp only [Fin.mk_one]; omega, h₂]

theorem inj_exists_lem_34 (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) : Function.Injective (slice σ hd) :=
  fun r r' h => Fin.ext (by rw [← polynomial_rings_eq_lem_3930 σ hd r, h, polynomial_rings_eq_lem_3930])

theorem polynomial_rings_exists_lem_798 (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) {m : CombinatoricsGraphNs4 n} (h : m.1 (σ 2) = n - d) :
    ∃ r, slice σ hd r = m := by
  have := polynomial_rings_eq_lem_5778 σ m
  exact ⟨⟨m.1 (σ 0), by omega⟩, polynomial_rings_eq_lem_2656 σ (polynomial_rings_eq_lem_3930 ..) (by rw [polynomial_rings_eq_lem_712, h])⟩

open Polynomial in
def mvpolyPolyCoeffDef_20 (K : Type) [Field K] (τ : Equiv.Perm (Fin 3)) : MvPolynomial (Fin 3) K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun i => ![Polynomial.C Polynomial.X, 1, Polynomial.X] (τ.symm i)

theorem coeff_eq_of_mvpoly_poly_lem_172 (τ : Equiv.Perm (Fin 3)) {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) (m : CombinatoricsGraphNs4 n) :
    ((mvpolyPolyCoeffDef_20 K τ f).coeff (m.1 (τ 2))).coeff (m.1 (τ 0)) = f.coeff (polynomialRingsDef_1234 m) := by
  have e : ∀ (a : CombinatoricsGraphNs4 n) (c : K), mvpolyPolyCoeffDef_20 K τ (monomial (polynomialRingsDef_1234 a) c) =
      Polynomial.monomial (a.1 (τ 2)) (Polynomial.monomial (a.1 (τ 0)) c) := fun a c => by
    rw [mvpolyPolyCoeffDef_20, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), ← Equiv.prod_comp τ, Fin.prod_univ_three]
    simp [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]
  conv_lhs => rw [coeff_finite_of_sum_lem hf]
  simp only [map_sum, e, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single m (fun a _ h => ?_) (by simp)]
  · simp
  · split_ifs with h₂
    · rw [Polynomial.coeff_monomial, ite_eq_right fun h₀ => h (polynomial_rings_eq_lem_2656 τ h₀ h₂)]
    · rfl

def PolynomialRingsNs156 (g : Matrix (Fin 3) (Fin 3) K) (σ τ : Equiv.Perm (Fin 3)) (h : Matrix (Fin 2) (Fin 2) K) : Prop :=
  g.submatrix σ τ = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1]

variable {g : Matrix (Fin 3) (Fin 3) K} {σ τ : Equiv.Perm (Fin 3)} {h : Matrix (Fin 2) (Fin 2) K}

theorem PolynomialRingsNs156.poly_eq_lem_368 (hg : PolynomialRingsNs156 g σ τ h) (a : Fin 3 → ℕ) : mvpolyPolyCoeffDef_20 K τ (suppSumDef g a) =
    Polynomial.monomial (a (σ 2)) (matrixMatrixDef_274 h 0 ^ a (σ 0) * matrixMatrixDef_274 h 1 ^ a (σ 1)) := by
  have e : ∀ r, mvpolyPolyCoeffDef_20 K τ (matrix_linear_prop_of_mvpoly_poly_lem_16 g (σ r)) = ![Polynomial.C (matrixMatrixDef_274 h 0), Polynomial.C (matrixMatrixDef_274 h 1), Polynomial.X] r := by
    intro r
    have hr : ∀ i, g (σ r) (τ i) = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1] r i := fun i =>
      congrFun (congrFun hg r) i
    rw [matrix_linear_prop_of_mvpoly_poly_lem_16, ← Equiv.sum_comp τ, Fin.sum_univ_three, hr, hr, hr]
    fin_cases r <;> simp [mvpolyPolyCoeffDef_20, matrixMatrixDef_274]
  rw [suppSumDef, ← Equiv.prod_comp σ, Fin.prod_univ_three]
  simp [e, ← Polynomial.C_mul_X_pow_eq_monomial]

theorem PolynomialRingsNs156.polynomial_rings_eq_lem_3934 (hg : PolynomialRingsNs156 g σ τ h) {d : ℕ} (hd : d ≤ n) (y : CombinatoricsGraphNs4 n → W) :
    arithmeticAction W (mvpolyPolyMatrixDef_74 g n) y ∘ slice τ hd = arithmeticAction W (matrixDef_736 h (d + 1)) (y ∘ slice σ hd) := by
  funext r
  have e : ∀ m', mvpolyPolyMatrixDef_74 g n (slice τ hd r) m' =
      if m'.1 (σ 2) = n - d then (matrixMatrixDef_274 h 0 ^ m'.1 (σ 0) * matrixMatrixDef_274 h 1 ^ m'.1 (σ 1)).coeff r else 0 := fun m' => by
    rw [coeff_eq_of_matrix_lem, ← coeff_eq_of_mvpoly_poly_lem_172 τ (polynomial_rings_eq_of_matrix_lem_146 g m'), hg.poly_eq_lem_368, polynomial_rings_eq_lem_3930, polynomial_rings_eq_lem_712,
      Polynomial.coeff_monomial]
    split_ifs <;> rfl
  rw [Function.comp_apply, matrix_sum_iff_lem_12, matrix_sum_iff_lem_12]
  refine (Fintype.sum_of_injective (slice σ hd) (inj_exists_lem_34 σ hd) _ _ (fun m' hm' => ?_) fun r' => ?_).symm
  · rw [e, ite_eq_right fun h => hm' (polynomial_rings_exists_lem_798 σ hd h), zero_smul]
  · rw [e, ite_eq_left (polynomial_rings_eq_lem_712 ..), polynomial_rings_eq_lem_3930, polynomial_rings_eq_lem_3036]
    rfl

end PolynomialRingsNs662
end PlacedTensorLiouville.MatrixLinearNs370

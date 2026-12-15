module

public import Proofs.PolynomialRings.MatrixLinearNs370CombinatoricsGraphNs4Part2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
namespace PolynomialRingsNs662
open ConvexMeasureNs2026 MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

theorem mvpoly_poly_eq_lem_348 (m : CombinatoricsGraphNs4 n) : ∑ i, m.1 i = n := (Finset.mem_piAntidiag.1 m.2).1

def mk (a : Fin 3 → ℕ) (h : ∑ i, a i = n) : CombinatoricsGraphNs4 n :=
  ⟨a, Finset.mem_piAntidiag.2 ⟨h, fun _ _ => Finset.mem_univ _⟩⟩

def polynomialRingsDef_1234 (m : CombinatoricsGraphNs4 n) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm m.1

@[simp] theorem inj_eq_lem_278 (m : CombinatoricsGraphNs4 n) (i : Fin 3) : polynomialRingsDef_1234 m i = m.1 i := rfl

theorem mvpoly_poly_inj_eq_lem_8 : Function.Injective (polynomialRingsDef_1234 : CombinatoricsGraphNs4 n → _) := fun m m' h =>
  Subtype.ext <| funext fun i => by simpa using DFunLike.congr_fun h i

theorem deg_eq_lem_30 (m : CombinatoricsGraphNs4 n) : (polynomialRingsDef_1234 m).degree = n := by
  simp [Finsupp.degree_eq_sum, mvpoly_poly_eq_lem_348]

theorem polynomial_rings_eq_lem_5778 (σ : Equiv.Perm (Fin 3)) (m : CombinatoricsGraphNs4 n) : m.1 (σ 0) + m.1 (σ 1) + m.1 (σ 2) = n := by
  simpa [Fin.sum_univ_three] using (Equiv.sum_comp σ m.1).trans (mvpoly_poly_eq_lem_348 m)

theorem coeff_finite_of_sum_lem {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) :
    f = ∑ m : CombinatoricsGraphNs4 n, monomial (polynomialRingsDef_1234 m) (f.coeff (polynomialRingsDef_1234 m)) := by
  ext d
  simp only [coeff_sum, coeff_monomial]
  by_cases hd : d.degree = n
  · have he : polynomialRingsDef_1234 (mk d (by rw [← Finsupp.degree_eq_sum, hd])) = d := by ext; rfl
    rw [← he]
    simp [mvpoly_poly_inj_eq_lem_8.eq_iff]
  · rw [hf.coeff_eq_zero hd]
    exact (Finset.sum_eq_zero fun m _ =>
      ite_eq_right_iff.2 fun hm => absurd (hm ▸ deg_eq_lem_30 m) hd).symm

def matrix_linear_prop_of_mvpoly_poly_lem_16 (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : MvPolynomial (Fin 3) K := ∑ i, C (g r i) * X i
def suppSumDef (g : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) : MvPolynomial (Fin 3) K :=
  ∏ r, matrix_linear_prop_of_mvpoly_poly_lem_16 g r ^ a r

theorem coeff_eq_of_matrix_lem (g : Matrix (Fin 3) (Fin 3) K) (m m' : CombinatoricsGraphNs4 n) :
    mvpolyPolyMatrixDef_74 g n m m' = (suppSumDef g m'.1).coeff (polynomialRingsDef_1234 m) := rfl

theorem mvpoly_poly_eq_lem_660 (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) :
    (matrix_linear_prop_of_mvpoly_poly_lem_16 g r).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

theorem polynomial_rings_eq_of_matrix_lem_146 (g : Matrix (Fin 3) (Fin 3) K) (m : CombinatoricsGraphNs4 n) :
    (suppSumDef g m.1).IsHomogeneous n := by
  simpa [mvpoly_poly_eq_lem_348, suppSumDef] using IsHomogeneous.prod Finset.univ (fun r => matrix_linear_prop_of_mvpoly_poly_lem_16 g r ^ m.1 r) _
    fun r _ => (mvpoly_poly_eq_lem_660 g r).pow (m.1 r)

theorem mvpoly_poly_eq_of_matrix_lem_22 {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 g r = X i := by
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16, h, Pi.single_apply]

theorem mvpoly_poly_matrix_eq_lem (m : CombinatoricsGraphNs4 n) :
    (∏ r, X r ^ m.1 r : MvPolynomial (Fin 3) K) = monomial (polynomialRingsDef_1234 m) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl

private theorem mvpoly_poly_prod_eq_lem_2 (k : CombinatoricsGraphNs4 n) (c : K) :
    monomial (polynomialRingsDef_1234 k) c = C c * ∏ r, (X r : MvPolynomial (Fin 3) K) ^ k.1 r := by
  rw [mvpoly_poly_matrix_eq_lem, C_mul_monomial, mul_one]

theorem matrix_eq_lem_2904 : mvpolyPolyMatrixDef_74 (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  simp [coeff_eq_of_matrix_lem, suppSumDef, matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.one_apply, mvpoly_poly_matrix_eq_lem, coeff_monomial,
    mvpoly_poly_inj_eq_lem_8.eq_iff, eq_comm]

theorem sum_eq_lem_186 (g γ : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) :
    aeval (matrix_linear_prop_of_mvpoly_poly_lem_16 γ) (matrix_linear_prop_of_mvpoly_poly_lem_16 g r) = matrix_linear_prop_of_mvpoly_poly_lem_16 (g * γ) r := by
  simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem polynomial_rings_eq_of_matrix_lem_10 (g γ : Matrix (Fin 3) (Fin 3) K) :
    mvpolyPolyMatrixDef_74 (g * γ) n = mvpolyPolyMatrixDef_74 γ n * mvpolyPolyMatrixDef_74 g n := by
  ext m m'
  have hc : suppSumDef (g * γ) m'.1 = ∑ k : CombinatoricsGraphNs4 n, C ((suppSumDef g m'.1).coeff (polynomialRingsDef_1234 k)) * suppSumDef γ k.1 := by
    simpa only [map_sum, mvpoly_poly_prod_eq_lem_2, map_mul, aeval_C, algebraMap_eq, map_prod, map_pow,
      aeval_X, sum_eq_lem_186, suppSumDef] using congrArg (aeval (matrix_linear_prop_of_mvpoly_poly_lem_16 γ)) (coeff_finite_of_sum_lem (polynomial_rings_eq_of_matrix_lem_146 g m'))
  simp only [coeff_eq_of_matrix_lem, hc, coeff_sum, coeff_C_mul, Matrix.mul_apply]
  simp [mul_comm]

def up (i : Fin 3) (m : CombinatoricsGraphNs4 n) : CombinatoricsGraphNs4 (n + 1) :=
  mk (m.1 + Pi.single i 1) (by simp [Finset.sum_add_distrib, mvpoly_poly_eq_lem_348])

theorem inj_eq_lem_236 (i : Fin 3) (m : CombinatoricsGraphNs4 n) (k : Fin 3) :
    (up i m).1 k = m.1 k + if k = i then 1 else 0 := by
  simp [up, mk, Pi.single_apply]

theorem inj_eq_lem_320 (i : Fin 3) : Function.Injective (up i : CombinatoricsGraphNs4 n → _) := fun m m' h =>
  Subtype.ext <| funext fun k => by simpa [inj_eq_lem_236] using congrFun (congrArg Subtype.val h) k

theorem polynomial_rings_exists_of_inj_lem {i : Fin 3} {m : CombinatoricsGraphNs4 (n + 1)} (h : m.1 i ≠ 0) : ∃ m', up i m' = m := by
  have hle : Pi.single i 1 ≤ m.1 := fun k => by
    rcases eq_or_ne k i with rfl | hk <;> simp [*, Nat.one_le_iff_ne_zero]
  have hs : ∑ k, (m.1 - Pi.single i 1 : Fin 3 → ℕ) k = n := by
    simp [Finset.sum_tsub_distrib _ fun k _ => hle k, mvpoly_poly_eq_lem_348]
  exact ⟨mk _ hs, Subtype.ext (funext fun k => Nat.sub_add_cancel (hle k))⟩

theorem polynomial_rings_eq_of_matrix_lem_186 {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1)
    (m m' : CombinatoricsGraphNs4 n) : mvpolyPolyMatrixDef_74 g (n + 1) (up i m) (up r m') = mvpolyPolyMatrixDef_74 g n m m' := by
  have hcol : suppSumDef g (up r m').1 = suppSumDef g m'.1 * X i := by
    simp only [suppSumDef, inj_eq_lem_236, pow_add, Finset.prod_mul_distrib]
    simp [← mvpoly_poly_eq_of_matrix_lem_22 h, pow_ite]
  have he : polynomialRingsDef_1234 (up i m) = polynomialRingsDef_1234 m + Finsupp.single i 1 := by
    ext k
    simp [inj_eq_lem_236, Finsupp.single_apply, eq_comm]
  rw [coeff_eq_of_matrix_lem, coeff_eq_of_matrix_lem, hcol, he, coeff_mul_X]

variable {W : Type} [AddCommGroup W] [Module K W]

theorem polynomial_rings_eq_of_matrix_lem_64 {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1)
    {y : CombinatoricsGraphNs4 (n + 1) → W} (hy : ∀ m, m.1 r = 0 → y m = 0) :
    arithmeticAction W (mvpolyPolyMatrixDef_74 g (n + 1)) y ∘ up i = arithmeticAction W (mvpolyPolyMatrixDef_74 g n) (y ∘ up r) := by
  funext m
  simp only [Function.comp_apply, matrix_sum_iff_lem_12]
  refine (Fintype.sum_of_injective (up r) (inj_eq_lem_320 r) _ _ (fun x hx => ?_) fun x => ?_).symm
  · rw [hy x (not_ne_iff.1 fun h0 => hx (polynomial_rings_exists_of_inj_lem h0)), smul_zero]
  · rw [polynomial_rings_eq_of_matrix_lem_186 h]

def slice (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1)) : CombinatoricsGraphNs4 n :=
  mk (fun i => ![(r : ℕ), d - r, n - d] (σ.symm i)) (by
    have := r.isLt
    rw [Equiv.sum_comp σ.symm ![(r : ℕ), d - r, n - d], Fin.sum_univ_three]
    change (r : ℕ) + (d - r) + (n - d) = n
    omega)

section
variable (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1))
theorem polynomial_rings_eq_lem_3930 : (slice σ hd r).1 (σ 0) = r := by simp [slice, mk]
theorem polynomial_rings_eq_lem_3036 : (slice σ hd r).1 (σ 1) = d - r := by simp [slice, mk]
theorem polynomial_rings_eq_lem_712 : (slice σ hd r).1 (σ 2) = n - d := by simp [slice, mk]
end

theorem polynomial_rings_eq_lem_2656 (σ : Equiv.Perm (Fin 3)) {m m' : CombinatoricsGraphNs4 n} (h₀ : m.1 (σ 0) = m'.1 (σ 0))
    (h₂ : m.1 (σ 2) = m'.1 (σ 2)) : m = m' := by
  have h₁ : m.1 (σ 1) = m'.1 (σ 1) := by
    have := polynomial_rings_eq_lem_5778 σ m
    have := polynomial_rings_eq_lem_5778 σ m'
    omega
  refine Subtype.ext (funext fun k => ?_)
  obtain ⟨j, rfl⟩ := σ.surjective k
  fin_cases j <;> assumption

theorem inj_exists_lem_34 (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) :
    Function.Injective (slice σ hd) := fun r r' h =>
  Fin.ext (by rw [← polynomial_rings_eq_lem_3930 σ hd r, ← polynomial_rings_eq_lem_3930 σ hd r', h])

theorem polynomial_rings_exists_lem_798 (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) {m : CombinatoricsGraphNs4 n}
    (h : m.1 (σ 2) = n - d) : ∃ r, slice σ hd r = m := by
  have hs := polynomial_rings_eq_lem_5778 σ m
  refine ⟨⟨m.1 (σ 0), by omega⟩, polynomial_rings_eq_lem_2656 σ ?_ ?_⟩
  · rw [polynomial_rings_eq_lem_3930]
  · rw [polynomial_rings_eq_lem_712, h]

open Polynomial in
def mvpolyPolyCoeffDef_20 (K : Type) [Field K] (τ : Equiv.Perm (Fin 3)) : MvPolynomial (Fin 3) K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun i => ![Polynomial.C Polynomial.X, 1, Polynomial.X] (τ.symm i)

private theorem poly_eq_lem_60 (τ : Equiv.Perm (Fin 3)) (k : CombinatoricsGraphNs4 n) (c : K) :
    mvpolyPolyCoeffDef_20 K τ (monomial (polynomialRingsDef_1234 k) c) =
      Polynomial.monomial (k.1 (τ 2)) (Polynomial.monomial (k.1 (τ 0)) c) := by
  rw [mvpoly_poly_prod_eq_lem_2, map_mul, map_prod, ← Equiv.prod_comp τ, Fin.prod_univ_three]
  simp [mvpolyPolyCoeffDef_20, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.algebraMap_apply]
  ring

theorem coeff_eq_of_mvpoly_poly_lem_172 (τ : Equiv.Perm (Fin 3)) {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n)
    (m : CombinatoricsGraphNs4 n) : ((mvpolyPolyCoeffDef_20 K τ f).coeff (m.1 (τ 2))).coeff (m.1 (τ 0)) = f.coeff (polynomialRingsDef_1234 m) := by
  conv_lhs => rw [coeff_finite_of_sum_lem hf]
  simp only [map_sum, poly_eq_lem_60, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
  · simp
  · intro k _ hk
    by_cases h2 : k.1 (τ 2) = m.1 (τ 2) <;> simp [Polynomial.coeff_monomial, h2]
    exact fun h0 => absurd (polynomial_rings_eq_lem_2656 τ h0 h2) hk

def PolynomialRingsNs156 (g : Matrix (Fin 3) (Fin 3) K) (σ τ : Equiv.Perm (Fin 3))
    (h : Matrix (Fin 2) (Fin 2) K) : Prop :=
  g.submatrix σ τ = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1]

variable {g : Matrix (Fin 3) (Fin 3) K} {σ τ : Equiv.Perm (Fin 3)} {h : Matrix (Fin 2) (Fin 2) K}

theorem PolynomialRingsNs156.poly_eq_lem_368 (hg : PolynomialRingsNs156 g σ τ h) (a : Fin 3 → ℕ) : mvpolyPolyCoeffDef_20 K τ (suppSumDef g a) =
    Polynomial.monomial (a (σ 2)) (matrixMatrixDef_274 h 0 ^ a (σ 0) * matrixMatrixDef_274 h 1 ^ a (σ 1)) := by
  have e : ∀ j k, g (σ j) (τ k) = _ := fun j k => congrFun (congrFun hg j) k
  have hl : ∀ j, mvpolyPolyCoeffDef_20 K τ (matrix_linear_prop_of_mvpoly_poly_lem_16 g (σ j)) =
      ![Polynomial.C (matrixMatrixDef_274 h 0), Polynomial.C (matrixMatrixDef_274 h 1), Polynomial.X] j := by
    intro j
    rw [matrix_linear_prop_of_mvpoly_poly_lem_16, ← Equiv.sum_comp τ, Fin.sum_univ_three]
    fin_cases j <;> simp [e, mvpolyPolyCoeffDef_20, matrixMatrixDef_274, Polynomial.algebraMap_apply]
  rw [suppSumDef, map_prod, ← Equiv.prod_comp σ, Fin.prod_univ_three]
  simp only [map_pow, hl]
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  simp

theorem PolynomialRingsNs156.polynomial_rings_eq_lem_3934 (hg : PolynomialRingsNs156 g σ τ h) {d : ℕ} (hd : d ≤ n) (y : CombinatoricsGraphNs4 n → W) :
    arithmeticAction W (mvpolyPolyMatrixDef_74 g n) y ∘ slice τ hd = arithmeticAction W (matrixDef_736 h (d + 1)) (y ∘ slice σ hd) := by
  have hT : ∀ (r : Fin (d + 1)) (m' : CombinatoricsGraphNs4 n), mvpolyPolyMatrixDef_74 g n (slice τ hd r) m' =
      if m'.1 (σ 2) = n - d then (matrixMatrixDef_274 h 0 ^ m'.1 (σ 0) * matrixMatrixDef_274 h 1 ^ m'.1 (σ 1)).coeff (r : ℕ)
      else 0 := by
    intro r m'
    rw [coeff_eq_of_matrix_lem, ← coeff_eq_of_mvpoly_poly_lem_172 τ (polynomial_rings_eq_of_matrix_lem_146 g m') (slice τ hd r), hg.poly_eq_lem_368,
      polynomial_rings_eq_lem_712, polynomial_rings_eq_lem_3930, Polynomial.coeff_monomial]
    split_ifs <;> simp
  funext r
  simp only [Function.comp_apply, matrix_sum_iff_lem_12, hT, ite_smul, zero_smul]
  refine (Fintype.sum_of_injective (slice σ hd) (inj_exists_lem_34 σ hd) _ _
    (fun x hx => ite_eq_right_iff.2 fun h2 => absurd (polynomial_rings_exists_lem_798 σ hd h2) hx) fun x => ?_).symm
  simp [polynomial_rings_eq_lem_3930, polynomial_rings_eq_lem_3036, polynomial_rings_eq_lem_712, matrixDef_736]

end PolynomialRingsNs662
end PlacedTensorLiouville.MatrixLinearNs370

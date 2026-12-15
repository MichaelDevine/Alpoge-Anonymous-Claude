import Proofs.CoreArithmetic.CoreArithmeticNs46CoreArithmeticEq
import Proofs.MatrixLinear.BaseChangeMatrixLinear54

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.PolynomialRingsNs1432
open HahnSeries (single)

variable {R : Type} [CommRing R]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_684 {R₁ : Type} [CommRing R₁] {a b : ℕ} {y z : R₁⸨X⸩}
    {F : MvPolynomial (Fin 2) R₁} (h : IsMvpolyPolySuppEqZeroPred a b y z F) : IsCoeffMvpolyPolyEqZeroPred a b y z F :=
  ⟨h.2, fun i j => by rw [h.1]; rfl⟩


theorem polynomial_rings_prop_lem_1792 {R' : Type} [CommRing R'] (ρ : R →+* R') {k : ℕ} {y : R⸨X⸩} (hy : CoreArithmeticEchelonNs2 k y) :
    CoreArithmeticEchelonNs2 k (y.map ρ) :=
  ⟨by simp [hy.1], fun n hn => by simp [hy.2 n hn]⟩

theorem polynomial_rings_eq_of_mvpoly_poly_lem_754 {R' : Type} [CommRing R'] (ρ : R →+* R') (y z : R⸨X⸩)
    (F : MvPolynomial (Fin 2) R) :
    aeval ![y.map ρ, z.map ρ] (MvPolynomial.map ρ F) = (aeval ![y, z] F).map ρ := by
  have h1 : (BaseChange.matrixLinearDef_54 ρ).comp (algebraMap R R⸨X⸩) = (algebraMap R' R'⸨X⸩).comp ρ := by
    refine RingHom.ext fun c => ?_
    simp [BaseChange.matrix_linear_eq_lem_210, matrix_linear_le_lem_1900, BaseChange.deriv_coeff_lt_lem_10]
  have h2 : (fun i => BaseChange.matrixLinearDef_54 ρ (![y, z] i)) = ![y.map ρ, z.map ρ] := by
    funext i; fin_cases i <;> rfl
  rw [show (aeval ![y, z] F).map ρ = BaseChange.matrixLinearDef_54 ρ (aeval ![y, z] F) from rfl, aeval_def, aeval_def,
    MvPolynomial.hom_eval₂, h1, h2, MvPolynomial.eval₂_map]

theorem mvpoly_poly_prop_lem_234 {R' : Type} [CommRing R'] (ρ : R →+* R') {a b : ℕ} {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (h : IsMvpolyPolySuppEqZeroPred a b y z F) :
    IsMvpolyPolySuppEqZeroPred a b (y.map ρ) (z.map ρ) (MvPolynomial.map ρ F) := by
  refine ⟨?_, fun m hm => h.2 m ?_⟩
  · rw [polynomial_rings_eq_of_mvpoly_poly_lem_754, h.1, ← BaseChange.matrix_linear_eq_lem_210, map_zero]
  · have e : MvPolynomial.map ρ F - X 1 ^ a + X 0 ^ b = MvPolynomial.map ρ (F - X 1 ^ a + X 0 ^ b) := by
      simp
    rw [e] at hm
    exact MvPolynomial.support_map_subset _ _ hm

def PolynomialRingsNs1378 (a b N : ℕ) (P : MvPolynomial (Fin 2) R) : Prop :=
  ∀ m ∈ P.support, m 0 * a + m 1 * b ≤ N

theorem PolynomialRingsNs1378.mono {a b N N' : ℕ} {P : MvPolynomial (Fin 2) R} (h : PolynomialRingsNs1378 a b N P) (hN : N ≤ N') :
    PolynomialRingsNs1378 a b N' P :=
  fun m hm => (h m hm).trans hN

theorem mvpoly_poly_supp_eq_lem_2 (a b : ℕ) (c : R) : PolynomialRingsNs1378 a b 0 (C c : MvPolynomial (Fin 2) R) := by
  classical
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with h
  · subst h; simp
  · exact absurd rfl hm

theorem mvpoly_poly_eq_lem_768 (a b : ℕ) (i : Fin 2) :
    PolynomialRingsNs1378 a b (if i = 0 then a else b) (X i : MvPolynomial (Fin 2) R) := by
  classical
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
  split_ifs at hm with h
  · subst h; fin_cases i <;> simp
  · exact absurd rfl hm

theorem PolynomialRingsNs1378.add {a b N : ℕ} {P Q : MvPolynomial (Fin 2) R} (hP : PolynomialRingsNs1378 a b N P)
    (hQ : PolynomialRingsNs1378 a b N Q) : PolynomialRingsNs1378 a b N (P + Q) := by
  classical
  intro m hm
  rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h | h
  exacts [hP m h, hQ m h]

theorem PolynomialRingsNs1378.mvpoly_poly_eq_lem_14 {a b N : ℕ} {P : MvPolynomial (Fin 2) R} (hP : PolynomialRingsNs1378 a b N P) :
    PolynomialRingsNs1378 a b N (-P) :=
  fun m hm => hP m (by rwa [MvPolynomial.support_neg] at hm)

theorem PolynomialRingsNs1378.core_arithmetic_prop_lem_12 {a b N : ℕ} {P Q : MvPolynomial (Fin 2) R} (hP : PolynomialRingsNs1378 a b N P)
    (hQ : PolynomialRingsNs1378 a b N Q) : PolynomialRingsNs1378 a b N (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.mvpoly_poly_eq_lem_14

theorem PolynomialRingsNs1378.mul {a b N M : ℕ} {P Q : MvPolynomial (Fin 2) R} (hP : PolynomialRingsNs1378 a b N P)
    (hQ : PolynomialRingsNs1378 a b M Q) : PolynomialRingsNs1378 a b (N + M) (P * Q) := by
  classical
  intro m hm
  obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P Q hm)
  have e₁ := hP m₁ h₁
  have e₂ := hQ m₂ h₂
  simp only [Finsupp.add_apply, add_mul]
  linarith

theorem PolynomialRingsNs1378.pow {a b N : ℕ} {P : MvPolynomial (Fin 2) R} (hP : PolynomialRingsNs1378 a b N P) (n : ℕ) :
    PolynomialRingsNs1378 a b (n * N) (P ^ n) := by
  induction n with
  | zero => simpa using mvpoly_poly_supp_eq_lem_2 a b (1 : R)
  | succ n ih => rw [pow_succ]; exact (ih.mul hP).mono (by rw [add_mul, one_mul])

theorem PolynomialRingsNs1378.core_arithmetic_prop_lem_8 {a b N : ℕ} {ι : Type} (s : Finset ι) (P : ι → MvPolynomial (Fin 2) R)
    (h : ∀ i ∈ s, PolynomialRingsNs1378 a b N (P i)) : PolynomialRingsNs1378 a b N (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m hm; simp at hm
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem PolynomialRingsNs1378.polynomial_rings_eq_lem_4 {a b N : ℕ} {P : MvPolynomial (Fin 2) R} (hP : PolynomialRingsNs1378 a b N P) :
    PolynomialRingsNs1378 a b N (bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] P) := by
  classical
  rw [P.as_sum, map_sum]
  refine PolynomialRingsNs1378.core_arithmetic_prop_lem_8 _ _ fun m hm => ?_
  have e : bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] (monomial m (P.coeff m)) =
      C (P.coeff m) * ((X 0) ^ m 0 * (X 1 - 1) ^ m 1) := by
    rw [show bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] (monomial m (P.coeff m)) =
      aeval ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] (monomial m (P.coeff m)) from rfl,
      aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [MvPolynomial.algebraMap_eq]
  rw [e]
  have h1 : PolynomialRingsNs1378 a b b (X 1 - 1 : MvPolynomial (Fin 2) R) :=
    (by simpa using mvpoly_poly_eq_lem_768 (R := R) a b 1 : PolynomialRingsNs1378 a b b _).core_arithmetic_prop_lem_12
      ((by simpa using mvpoly_poly_supp_eq_lem_2 (R := R) a b 1 : PolynomialRingsNs1378 a b 0 _).mono (Nat.zero_le _))
  have h0 : PolynomialRingsNs1378 a b a (X 0 : MvPolynomial (Fin 2) R) := by simpa using mvpoly_poly_eq_lem_768 (R := R) a b 0
  refine ((mvpoly_poly_supp_eq_lem_2 a b _).mul ((h0.pow (m 0)).mul (h1.pow (m 1)))).mono ?_
  have := hP m hm
  rw [zero_add]
  exact this

theorem mvpoly_poly_prop_lem_278 (a b n : ℕ) :
    PolynomialRingsNs1378 a b (n * b) ((X 1 - 1 : MvPolynomial (Fin 2) R) ^ (n + 1) - X 1 ^ (n + 1)) := by
  have h1 : PolynomialRingsNs1378 a b b (X 1 : MvPolynomial (Fin 2) R) := by simpa using mvpoly_poly_eq_lem_768 (R := R) a b 1
  have hc : PolynomialRingsNs1378 a b b (X 1 - 1 : MvPolynomial (Fin 2) R) :=
    h1.core_arithmetic_prop_lem_12 ((by simpa using mvpoly_poly_supp_eq_lem_2 (R := R) a b 1 : PolynomialRingsNs1378 a b 0 _).mono (Nat.zero_le _))
  induction n with
  | zero =>
    have e : (X 1 - 1 : MvPolynomial (Fin 2) R) ^ (0 + 1) - X 1 ^ (0 + 1) = C (-1) := by simp
    rw [e]; exact (mvpoly_poly_supp_eq_lem_2 a b _).mono (Nat.zero_le _)
  | succ n ih =>
    have e : (X 1 - 1 : MvPolynomial (Fin 2) R) ^ (n + 1 + 1) - X 1 ^ (n + 1 + 1) =
        (X 1 - 1) * ((X 1 - 1) ^ (n + 1) - X 1 ^ (n + 1)) - X 1 ^ (n + 1) := by ring
    rw [e]
    refine (hc.mul ih).mono (le_of_eq (by ring)) |>.core_arithmetic_prop_lem_12 ?_
    exact (h1.pow (n + 1)).mono (le_of_eq (by ring))

theorem mvpoly_poly_supp_lt_lem_4 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {F : MvPolynomial (Fin 2) R}
    (hF : ∀ m ∈ (F - X 1 ^ a + X 0 ^ b).support, m 0 * a + m 1 * b < a * b) :
    ∀ m ∈ (bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] F - X 1 ^ a + X 0 ^ b).support, m 0 * a + m 1 * b < a * b := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  have e : bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] F - X 1 ^ (n + 1) + X 0 ^ b =
      bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] (F - X 1 ^ (n + 1) + X 0 ^ b) + ((X 1 - 1) ^ (n + 1) - X 1 ^ (n + 1)) := by
    simp only [map_add, map_sub, map_pow, bind₁_X_right]
    simp
    ring
  have hw : PolynomialRingsNs1378 (n + 1) b ((n + 1) * b - 1) (F - X 1 ^ (n + 1) + X 0 ^ b) :=
    fun m hm => by have := hF m hm; omega
  have hw' := (hw.polynomial_rings_eq_lem_4).add ((mvpoly_poly_prop_lem_278 (R := R) (n + 1) b n).mono
    (show n * b ≤ (n + 1) * b - 1 by rw [add_mul, one_mul]; omega))
  intro m hm
  rw [e] at hm
  have := hw' m hm
  have : 0 < (n + 1) * b := Nat.mul_pos ha hb
  omega

theorem coprime_coeff_ne_zero_lem {k : ℕ} {y : R⸨X⸩} (hk : 0 < k) (hy : CoreArithmeticEchelonNs2 k y) : CoreArithmeticEchelonNs2 k (y + 1) := by
  refine ⟨?_, fun n hn => ?_⟩
  · simp [HahnSeries.coeff_one, hy.1, show (-(k : ℤ)) ≠ 0 by omega]
  · simp [HahnSeries.coeff_one, hy.2 n hn, show n ≠ 0 by omega]

theorem coprime_lt_lem_12 (n : ℕ) : n.Coprime (n + 1) :=
  Nat.coprime_self_add_right.2 (Nat.coprime_one_right n)


end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.PolynomialRingsNs1432

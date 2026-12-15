import Proofs.PolynomialRings.PolynomialRingsNs222CoeffNormSum
import Proofs.PolynomialRings.PolynomialRingsNs274PolynomialRingsLe
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds.M.PolynomialRingsNs222
open MvPolynomial Set Function PureShimura.PolynomialRingsNs2190
variable {k R κ : Type} [Field k] [CommRing R] [Algebra k R] {O : Subring k}

section
open PolynomialRingsNs274 ArtinGaloisNs2270
open Fintype (card)
variable {B b : ℕ} (o : ContainsSpecialLinear B)
variable (O b) in
def CoreArithmeticNs1118 : Prop := ∀ (σ ν : Type) [Fintype σ] [Fintype ν] (M : ν → MvPolynomial σ O), card σ ≤ b → card ν ≤ b →
  (∀ l, PolynomialRingsNs8 b (map O.subtype (M l))) → ∀ (x : ν → MvPolynomial σ k) (c : MvPolynomial σ O),
    ∑ l, map O.subtype (M l) * x l = map O.subtype c → ∃ y : ν → _, ∑ l, M l * y l = c
include o
theorem abs_sum_eq_lem_10 (j : ℕ) {i : ℕ} (h : i ≤ 16384 := by omega) : tensorPower^[i] (A j B) ≤ A (j + 1) B :=
  (mvpoly_poly_le_lem_174 (matrix_linear_mem_of_mvpoly_poly_lem_134 o) h).trans (core_arithmetic_le_lem_2860.trans (by rw [add_comm])).le
theorem polynomial_rings_prop_of_mvpoly_poly_lem_952 {q : Polynomial (MvPolynomial κ k)} (d : q.natDegree ≤ B) (p : ∀ i, PolynomialRingsNs8 B (q.coeff i)) :
    PolynomialRingsNs8 (A 1 B) ((optionEquivLeft k κ).symm q) := by
  have c := fun a => optionEquivLeft_coeff_some_coeff_none k κ a ((optionEquivLeft k κ).symm q)
  simp only [AlgEquiv.apply_symm_apply] at c
  refine ⟨Finset.sup_le fun a u => ?_, fun a => c a ▸ polynomial_rings_le_lem_1476 ((p _).2 _) (IsIdealAbsExistsPred le_rfl)⟩
  have n := (c a).trans_ne (mem_support_iff.1 u)
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) fun _ _ _ => rfl]
  exact ad (j := 0) o ((Polynomial.le_natDegree_of_ne_zero fun z => n (by rw [z, coeff_eq_of_mvpoly_poly_lem_16])).trans d)
    ((le_totalDegree (mem_support_iff.2 n)).trans (p _).1)
variable [Fintype κ] (n : card κ ≤ B)
include n
theorem deriv_supp_mem_of_mvpoly_poly_lem_2 {q : Polynomial (MvPolynomial κ k)} (d : q.natDegree ≤ B) (p : ∀ i, PolynomialRingsNs8 B (q.coeff i)) (i : ℕ) :
    PolynomialRingsNs8 (A 1 B) (q.derivative.coeff i) := by
  rw [Polynomial.coeff_derivative]
  by_cases l : i + 1 ≤ B
  · rw [show (i + 1 : MvPolynomial κ k) = C (((i + 1 : ℕ) : ℤ) : k) by simp]
    exact polynomial_rings_eq_lem_1320 (polynomial_rings_eq_lem_1784 n (p _) (mvpoly_poly_le_lem_6 (polynomial_rings_le_of_abs_lem_8 (by rw [Nat.abs_cast]; exact Int.ofNat_le.2 l) (by omega)))
      (IsAbelianHeightsLePred24 (j := 0) o (by omega))) (abs_sum_eq_lem_10 o 0)
  · have z := Polynomial.coeff_eq_zero_of_natDegree_lt (d.trans_lt (not_le.1 l))
    rw [z, zero_mul, ← z]
    exact polynomial_rings_eq_lem_1320 (p _) (IsIdealAbsExistsPred le_rfl)
theorem mvpoly_poly_prop_lem_42 (z : κ → R) {c : κ → ℤ} (h : ∀ i, |c i| ≤ B) : ∃ P : MvPolynomial κ k, PolynomialRingsNs8 (A 1 B) P ∧ ∑ i, c i • z i = aeval z P :=
  have l : 1 ≤ B := IsAbelianHeightsLePred24 (j := 0) o (by omega)
  ⟨∑ i, monomial (Finsupp.single i 1) (c i : k), polynomial_rings_eq_lem_1320 (mvpoly_poly_card_le_lem_42 n fun i _ => ⟨(totalDegree_monomial_le _ _).trans (by simpa using l),
    mvpoly_poly_coeff_eq_lem_172 (polynomial_rings_le_of_abs_lem_8 (h i) l) _⟩) (abs_sum_eq_lem_10 o 0), by simp [aeval_monomial]⟩
theorem mvpoly_poly_irred_dvd_lem [IsAlgClosed k] {μ : MvPolynomial κ k} (p : PolynomialRingsNs8 B μ) (h : Irreducible μ) (al : ∀ c, PolynomialRingsNs410 B c → c ∈ O)
    (l : A 8 B ≤ b) (row : CoreArithmeticNs1118 O b) : ∃ ν : MvPolynomial κ O, map O.subtype ν = μ ∧
      (∀ (F : Type) [Field F] (φ : O →+* F), Irreducible (map φ ν)) ∧ ∀ f, μ ∣ map O.subtype f → ν ∣ f := by
  classical
  obtain ⟨ν, e⟩ := lift fun d => al _ (p.2 d)
  have polynomial_rings_le_lem_1078 : ∀ j, 2 ≤ A j B := fun j => IsAbelianHeightsLePred24 o (by omega)
  have matrix_linear_le_lem_2040 : 1 ≤ B := one_le_two.trans (polynomial_rings_le_lem_1078 0)
  refine ⟨ν, e, fun F _ φ => ?_, fun f ⟨c, u⟩ => ?_⟩
  · obtain ⟨T, hT⟩ : ∃ T : Finset (κ →₀ ℕ), ∀ d, d ∈ T ↔ d.degree < μ.totalDegree :=
      ⟨_, fun _ => (Finsupp.finite_of_degree_lt _).mem_toFinset⟩
    obtain ⟨U, hU⟩ : ∃ U : Finset (κ →₀ ℕ), ∀ d, d ∈ U ↔ d.degree ≤ 2 * μ.totalDegree :=
      ⟨_, fun _ => (Finsupp.finite_of_degree_le _).mem_toFinset⟩
    obtain ⟨c, u⟩ := mvpoly_poly_eq_of_deg_tot_deg_lem T h hT U fun d => (hU d).2
    have t : card T ≤ A 2 B := (Fintype.card_coe T).trans_le ((card_le_of_deg_lem T fun d m => ((hT d).1 m).le.trans p.1).trans
      (ArtinGaloisNs2270.tensorPower o (ad (j := 0) o le_rfl (IsAbelianHeightsLePred24 o (by omega))) (IsIdealAbsExistsPred n)))
    have t' : card (T ⊕ T) ≤ A 3 B := Fintype.card_sum.trans_le (ad o t t)
    obtain ⟨c', u'⟩ := row _ U (fun d => matrixDef_724 T ν d.1) ((up t').trans l) ((up ((Fintype.card_coe U).trans_le
      ((card_le_of_deg_lem U fun d => (hU d).1).trans (ArtinGaloisNs2270.tensorPower o (ad o (core_arithmetic_le_lem_90 (j := 0) o (polynomial_rings_le_lem_1078 0) p.1) (IsAbelianHeightsLePred24 o (by omega))) (IsIdealAbsExistsPred n))))).trans l)
      (fun d => by
        have a : PolynomialRingsNs8 (A 5 B) (∑ p : T × T with p.1.1 + p.2.1 = d.1, X (.inl p.1) * X (.inr p.2) : MvPolynomial (T ⊕ T) k) :=
          polynomial_rings_eq_lem_1320 (mvpoly_poly_card_le_lem_42 (R := A 4 B) (up ((Finset.card_le_univ _).trans ((Fintype.card_prod _ _).trans_le (core_arithmetic_le_lem_90 o t t))))
            fun _ _ => polynomial_rings_eq_lem_1320 (polynomial_rings_eq_lem_1784 t' (mvpoly_poly_eq_lem_2430 (IsAbelianHeightsLePred24 o (by omega)) _) (mvpoly_poly_eq_lem_2430 (IsAbelianHeightsLePred24 o (by omega)) _) (polynomial_rings_le_lem_1078 3)) (abs_sum_eq_lem_10 o 3)) (abs_sum_eq_lem_10 o 4)
        have a' : PolynomialRingsNs8 (A 5 B) (C (-1 * μ.coeff d.1) : MvPolynomial (T ⊕ T) k) := mvpoly_poly_le_lem_6 (polynomial_rings_le_lem_1476 (card_sum_le_lem_134 (by
          simpa using polynomial_rings_le_of_abs_lem_8 (K := k) (R := B) (c := -1) (by simpa using matrix_linear_le_lem_2040) matrix_linear_le_lem_2040) (p.2 _) (polynomial_rings_le_lem_1078 0))
          (up (abs_sum_eq_lem_10 o 0)))
        rw [coeff_mem_of_mvpoly_poly_lem_20, e, matrixDef_724]
        exact ⟨(totalDegree_add _ _).trans ((up (max_le a.1 a'.1)).trans l), fun m => by
          rw [coeff_norm_sum_eq_zero_lem]; exact polynomial_rings_le_lem_1476 (polynomial_rings_le_lem_932 (a.2 m) (a'.2 m) (polynomial_rings_le_lem_1078 5)) ((up (abs_sum_eq_lem_10 o 5)).trans l)⟩) c 1
      (by simpa only [coeff_mem_of_mvpoly_poly_lem_20, e, map_one, mul_comm] using u)
    exact irred_prop_of_mvpoly_poly_lem T h hT U e (fun d => al _ (poly_coeff_nat_deg_ne_zero_lem (p.2 d))) u' φ
  · obtain ⟨y, v⟩ := row κ Unit (fun _ => ν) ((IsIdealAbsExistsPred n).trans l) ((IsAbelianHeightsLePred24 o (by simp)).trans l)
      (fun _ => e ▸ polynomial_rings_eq_lem_1320 p ((IsIdealAbsExistsPred le_rfl).trans l)) (fun _ => c) f (by simpa [e] using u.symm)
    exact ⟨y (), by simpa using v.symm⟩
end
end PureShimuraBounds.M.PolynomialRingsNs222

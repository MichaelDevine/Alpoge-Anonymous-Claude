module
public import Proofs.PolynomialRings.DivisorialModelsRing
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart4
public import Proofs.PolynomialRings.PolynomialRingsNs1948CombinatoricsGraphLe

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace MatrixLinearNs122

section Size
variable {σ : Type}

theorem polynomial_rings_prop_of_mvpoly_poly_lem_870 {h : ℕ} (i : σ) {c : MvPolynomial σ ℤ} (hc : Bounded2 h (X i * c)) :
    Bounded2 h c :=
  CombinatoricsGraphNs518.combinatorics_graph_prop_of_mvpoly_poly_lem_6 (fun b => b + Finsupp.single i 1) (add_left_injective _)
    (fun b => by rw [mul_comm, coeff_mul_X]) (fun b => by rw [map_add]; exact Nat.le_add_right _ _) hc

theorem polynomial_rings_le_of_mvpoly_poly_lem_92 {h : ℕ} (i : σ) :
    ∀ (a : ℕ) {c : MvPolynomial σ ℤ}, Bounded2 h (X i ^ a * c) → Bounded2 h c
  | 0, c, hc => by simpa using hc
  | a + 1, c, hc => polynomial_rings_le_of_mvpoly_poly_lem_92 i a (polynomial_rings_prop_of_mvpoly_poly_lem_870 i (by rwa [pow_succ', mul_assoc] at hc))

theorem polynomial_rings_le_of_mvpoly_poly_lem_52 {h a : ℕ} {i : σ} {c : MvPolynomial σ ℤ} (hc0 : c ≠ 0) (hc : Bounded2 h c)
    (hd : X i ^ a ∣ c) : a ≤ h := by
  obtain ⟨d, rfl⟩ := hd
  have core_arithmetic_exists_lem_828 : d ≠ 0 := by rintro rfl; exact hc0 (mul_zero _)
  have := hc.1
  rw [totalDegree_mul_of_isDomain (pow_ne_zero _ (X_ne_zero i)) core_arithmetic_exists_lem_828, totalDegree_X_pow] at this
  omega

theorem poly_coeff_nat_deg_ne_zero_lem_8 {h : ℕ} (i : σ) {c : MvPolynomial σ ℤ} (hc0 : c ≠ 0) (hc : Bounded2 h c) :
    ∃ a c', a ≤ h ∧ c = X i ^ a * c' ∧ Bounded2 h c' ∧ ¬ X i ∣ c' := by
  classical
  have hex : ∃ a, ¬ X i ^ (a + 1) ∣ c := ⟨h, fun hd => by have := polynomial_rings_le_of_mvpoly_poly_lem_52 hc0 hc hd; omega⟩
  set a := Nat.find hex with ha
  have hdvd : X i ^ a ∣ c := by
    rcases Nat.eq_zero_or_eq_succ_pred a with h0 | h1
    · rw [h0, pow_zero]; exact one_dvd _
    · rw [h1]; exact not_not.mp (Nat.find_min hex (by omega))
  obtain ⟨c', hc'⟩ := hdvd
  refine ⟨a, c', polynomial_rings_le_of_mvpoly_poly_lem_52 hc0 hc ⟨c', hc'⟩, hc', polynomial_rings_le_of_mvpoly_poly_lem_92 i a (hc' ▸ hc), ?_⟩
  rintro ⟨e, rfl⟩
  exact Nat.find_spec hex ⟨e, by rw [pow_succ, mul_assoc]; exact hc'⟩

end Size

section Field
variable {K : Type} [Field K] {n : ℕ}

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {S : Subring K} {z : Fin n → K} (hz : ∀ j, z j ∈ S) (c : MvPolynomial (Fin n) ℤ) :
    aeval z c ∈ S := by
  induction c using MvPolynomial.induction_on with
  | C m => simpa using S.intCast_mem m
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact S.mul_mem hp (hz j)

theorem mvpoly_poly_sum_exists_lem_48 [CharZero K] {h : ℕ} {z : Fin n → K} (i : Fin n) {a : K}
    (hz : AlgebraicIndependent ℚ z) (ha : AlgOfSize h z a) :
    ∃ p : Polynomial (MvPolynomial (Fin n) ℤ), (p.map (aeval z).toRingHom).eval a = 0 ∧
      (∀ l, Bounded2 h (p.coeff l)) ∧ ∃ l, ¬ X i ∣ p.coeff l := by
  classical
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_analytic_hyp_18⟩ := ha
  set q := optionEquivLeft ℤ (Fin n) H with hq
  have hqb := (CombinatoricsGraphNs518.combinatorics_graph_prop_of_mvpoly_poly_lem_118 h_step_hyp_60686).2
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
    rw [hq]; exact fun h0 => h_ne_zero_hyp_280 ((optionEquivLeft ℤ (Fin n)).injective (h0.trans (map_zero _).symm))
  obtain ⟨l₀, hl₀⟩ : ∃ l, q.coeff l ≠ 0 := by
    by_contra core_arithmetic_eq_lem_7230; push_neg at core_arithmetic_eq_lem_7230; exact polynomial_rings_eq_lem_1442 (Polynomial.ext fun l => by simp [core_arithmetic_eq_lem_7230 l])
  have hex : ∃ a, ¬ ∀ l, X i ^ (a + 1) ∣ q.coeff l :=
    ⟨h, fun hd => by have := polynomial_rings_le_of_mvpoly_poly_lem_52 hl₀ (hqb l₀) (hd l₀); omega⟩
  set e := Nat.find hex with he
  have hdvd : ∀ l, X i ^ e ∣ q.coeff l := by
    rcases Nat.eq_zero_or_eq_succ_pred e with h0 | h1
    · intro l; rw [h0, pow_zero]; exact one_dvd _
    · rw [h1]; exact not_not.mp (Nat.find_min hex (by omega))
  obtain ⟨p, hp⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ _).2 hdvd
  have hcoeff : ∀ l, q.coeff l = X i ^ e * p.coeff l := fun l => by
    rw [hp, Polynomial.coeff_C_mul]
  refine ⟨p, ?_, fun l => polynomial_rings_le_of_mvpoly_poly_lem_92 i e ((hcoeff l) ▸ hqb l), ?_⟩
  · have h1 := Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs.PolynomialRingsNs1948.polynomial_rings_eq_of_mvpoly_poly_lem_1214 z a H
    rw [h_analytic_hyp_18, ← hq, hp, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at h1
    refine (mul_eq_zero.mp h1).resolve_left ?_
    simpa using pow_ne_zero e (hz.ne_zero i)
  · obtain ⟨l, hl⟩ := not_forall.mp (Nat.find_spec hex)
    refine ⟨l, fun ⟨d, hd⟩ => hl ⟨d, ?_⟩⟩
    rw [pow_succ, mul_assoc, ← hd]; exact hcoeff l

end Field

end MatrixLinearNs122

end Arithmetic2.DivisorialModels

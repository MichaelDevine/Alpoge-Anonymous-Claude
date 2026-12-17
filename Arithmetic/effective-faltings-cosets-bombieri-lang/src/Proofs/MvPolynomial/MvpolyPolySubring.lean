module
public import Proofs.Derivation.DerivationMvpolyPoly35
public import Proofs.MvPolynomial.MvpolyPolyMatrix117
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe17

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

namespace AuxNs401

section Size
variable {σ : Type}

theorem of_mvpoly_lem_351 {h : ℕ} (i : σ) {c : MvPolynomial σ ℤ} (hc : aux_sym_388 h (X i * c)) :
    aux_sym_388 h c :=
  AuxNs3435.of_mvpoly_coeff_lem_2 (fun b => b + Finsupp.single i 1) (add_left_injective _)
    (fun b => by rw [mul_comm, coeff_mul_X]) (fun b => by rw [map_add]; exact Nat.le_add_right _ _) hc

theorem mvpoly_lem_169 {h : ℕ} (i : σ) :
    ∀ (a : ℕ) {c : MvPolynomial σ ℤ}, aux_sym_388 h (X i ^ a * c) → aux_sym_388 h c
  | 0, c, hc => by simpa using hc
  | a + 1, c, hc => mvpoly_lem_169 i a (of_mvpoly_lem_351 i (by rwa [pow_succ', mul_assoc] at hc))

theorem aux_le_lem_3584 {h a : ℕ} {i : σ} {c : MvPolynomial σ ℤ} (hc0 : c ≠ 0) (hc : aux_sym_388 h c)
    (hd : X i ^ a ∣ c) : a ≤ h := by
  obtain ⟨d, rfl⟩ := hd
  have aux_sym_6653 : d ≠ 0 := by rintro rfl; exact hc0 (mul_zero _)
  have := hc.1
  rw [totalDegree_mul_of_isDomain (pow_ne_zero _ (X_ne_zero i)) aux_sym_6653, totalDegree_X_pow] at this
  omega

theorem aux_lem_29165 {h : ℕ} (i : σ) {c : MvPolynomial σ ℤ} (hc0 : c ≠ 0) (hc : aux_sym_388 h c) :
    ∃ a c', a ≤ h ∧ c = X i ^ a * c' ∧ aux_sym_388 h c' ∧ ¬ X i ∣ c' := by
  classical
  have hex : ∃ a, ¬ X i ^ (a + 1) ∣ c := ⟨h, fun hd => by have := aux_le_lem_3584 hc0 hc hd; omega⟩
  set a := Nat.find hex with ha
  have hdvd : X i ^ a ∣ c := by
    rcases Nat.eq_zero_or_eq_succ_pred a with h0 | h1
    · rw [h0, pow_zero]; exact one_dvd _
    · rw [h1]; exact not_not.mp (Nat.find_min hex (by omega))
  obtain ⟨c', hc'⟩ := hdvd
  refine ⟨a, c', aux_le_lem_3584 hc0 hc ⟨c', hc'⟩, hc', mvpoly_lem_169 i a (hc' ▸ hc), ?_⟩
  rintro ⟨e, rfl⟩
  exact Nat.find_spec hex ⟨e, by rw [pow_succ, mul_assoc]; exact hc'⟩

end Size

section Field
variable {K : Type} [Field K] {n : ℕ}

theorem aux_sym_8037 {S : Subring K} {z : Fin n → K} (hz : ∀ j, z j ∈ S) (c : MvPolynomial (Fin n) ℤ) :
    aeval z c ∈ S := by
  induction c using MvPolynomial.induction_on with
  | C m => simpa using S.intCast_mem m
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact S.mul_mem hp (hz j)

theorem aux_lem_28684 [CharZero K] {h : ℕ} {z : Fin n → K} (i : Fin n) {a : K}
    (hz : AlgebraicIndependent ℚ z) (ha : aux_sym_9536 h z a) :
    ∃ p : Polynomial (MvPolynomial (Fin n) ℤ), (p.map (aeval z).toRingHom).eval a = 0 ∧
      (∀ l, aux_sym_388 h (p.coeff l)) ∧ ∃ l, ¬ X i ∣ p.coeff l := by
  classical
  obtain ⟨H, h_step_8519, h_step_53716, h_step_35348⟩ := ha
  set q := optionEquivLeft ℤ (Fin n) H with hq
  have hqb := (AuxNs3435.of_mvpoly_option_lem_19 h_step_53716).2
  have aux_sym_2439 : q ≠ 0 := by
    rw [hq]; exact fun h0 => h_step_8519 ((optionEquivLeft ℤ (Fin n)).injective (h0.trans (map_zero _).symm))
  obtain ⟨l₀, hl₀⟩ : ∃ l, q.coeff l ≠ 0 := by
    by_contra aux_sym_3246; push_neg at aux_sym_3246; exact aux_sym_2439 (Polynomial.ext fun l => by simp [aux_sym_3246 l])
  have hex : ∃ a, ¬ ∀ l, X i ^ (a + 1) ∣ q.coeff l :=
    ⟨h, fun hd => by have := aux_le_lem_3584 hl₀ (hqb l₀) (hd l₀); omega⟩
  set e := Nat.find hex with he
  have hdvd : ∀ l, X i ^ e ∣ q.coeff l := by
    rcases Nat.eq_zero_or_eq_succ_pred e with h0 | h1
    · intro l; rw [h0, pow_zero]; exact one_dvd _
    · rw [h1]; exact not_not.mp (Nat.find_min hex (by omega))
  obtain ⟨p, hp⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ _).2 hdvd
  have hcoeff : ∀ l, q.coeff l = X i ^ e * p.coeff l := fun l => by
    rw [hp, Polynomial.coeff_C_mul]
  refine ⟨p, ?_, fun l => mvpoly_lem_169 i e ((hcoeff l) ▸ hqb l), ?_⟩
  · have h1 := aux_sym_5167.V.AuxNs1934.aux_sym_340.AuxNs5811.aeval_eval_of_mvpoly_lem_17 z a H
    rw [h_step_35348, ← hq, hp, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at h1
    refine (mul_eq_zero.mp h1).resolve_left ?_
    simpa using pow_ne_zero e (hz.ne_zero i)
  · obtain ⟨l, hl⟩ := not_forall.mp (Nat.find_spec hex)
    refine ⟨l, fun ⟨d, hd⟩ => hl ⟨d, ?_⟩⟩
    rw [pow_succ, mul_assoc, ← hd]; exact hcoeff l

end Field

end AuxNs401

end aux_sym_5167.aux_sym_6159

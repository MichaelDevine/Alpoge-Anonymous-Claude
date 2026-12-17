import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation77
import Proofs.MvPolynomial.MvpolyComputableFinset4

noncomputable section

namespace aux_sym_5167.AuxNs5782.AuxNs5005

open MvPolynomial V.aux_sym_956 V.aux_sym_7037 AuxNs6314

section Bounds

variable (hB : AuxNs3435)
include hB

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  (hB σ σ g g' P P).1 h hP

theorem aux_sym_10023 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (f : σ → τ) :
    aux_sym_388 g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := hB σ τ g g P P
  exact h hP f

theorem mvpoly_lem_307 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (i : σ) :
    aux_sym_388 (2 * g) (pderiv i P) := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hB σ σ g g P P
  exact h hP i

theorem of_mvpoly_option_lem_13 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ} (hR : aux_sym_388 g R) :
    AuxNs4315 g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hB σ σ g g 0 0
  exact h R hR

theorem mvpoly_lem_109 {σ : Type} (i : σ) (k : ℕ) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) :
    aux_sym_388 (2 ^ k * g) ((pderiv i)^[k] P) := by
  induction k with
  | zero => simpa using hP
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_comm (2 ^ k) 2, mul_assoc]
    exact mvpoly_lem_307 hB ih i

end Bounds

theorem aeval_eval_of_mvpoly_lem_12 {n : ℕ} (a : ℂ) (t : Fin n → ℂ) (G : MvPolynomial (Option (Fin n)) ℤ) :
    aeval (fun o => o.elim a t) G = ((optionEquivLeft ℤ (Fin n) G).map (aeval t).toRingHom).eval a := by
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem mvpoly_poly_eq_of_option_lem_4 {n : ℕ} (G : MvPolynomial (Option (Fin n)) ℤ) :
    optionEquivLeft ℤ (Fin n) (pderiv none G) = Polynomial.derivative (optionEquivLeft ℤ (Fin n) G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i <;> simp [hp, Derivation.leibniz, pderiv_X, Polynomial.derivative_mul, optionEquivLeft_X_none,
      optionEquivLeft_X_some, mul_comm]

theorem mvpoly_poly_eq_of_option_lem_2 {n : ℕ} (k : ℕ) (G : MvPolynomial (Option (Fin n)) ℤ) :
    optionEquivLeft ℤ (Fin n) ((pderiv none)^[k] G) = Polynomial.derivative^[k] (optionEquivLeft ℤ (Fin n) G) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mvpoly_poly_eq_of_option_lem_4, ih]

theorem aux_lem_22775 (x : ℕ → ℂ) (i : ℕ) (T : List ℕ) :
    (fun l : Fin (T.length + 1) => x ((i :: T).get l)) =
      (fun o => o.elim (x i) fun l => x (T.get l)) ∘ _root_.finSuccEquiv T.length := by
  funext l
  cases l using Fin.cases <;> simp

theorem of_complex_list_lem_2 (x : ℕ → ℂ) (i : ℕ) (T : List ℕ) :
    (aux_decl_83 (x i) (aux_sym_357 T x) ∘ Fin.val) ∘ (_root_.finSuccEquiv T.length).symm =
      fun o => o.elim (x i) fun l => x (T.get l) := by
  funext o
  cases o with
  | none => simp [aux_decl_83]
  | some j =>
    simp only [Function.comp_apply, finSuccEquiv_symm_some, Fin.val_succ, Option.elim_some]
    show aux_sym_357 T x j = _
    simp [aux_sym_357]

theorem poly_eval_ne_zero_of_complex_lem {p : Polynomial ℂ} {a : ℂ} (hp : p ≠ 0) (ha : p.eval a = 0) :
    ∃ k, k + 1 ≤ p.natDegree ∧ (Polynomial.derivative^[k] p).eval a = 0 ∧
      (Polynomial.derivative^[k + 1] p).eval a ≠ 0 := by
  open Polynomial in
  have hm0 : 0 < p.rootMultiplicity a := (rootMultiplicity_pos hp).2 ha
  refine ⟨p.rootMultiplicity a - 1, ?_, isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega), ?_⟩
  · rw [Nat.sub_add_cancel hm0, ← count_roots]
    exact (Multiset.count_le_card _ _).trans (card_roots' p)
  · rw [Nat.sub_add_cancel hm0, eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
      (eval_divByMonic_pow_rootMultiplicity_ne_zero a hp)

theorem of_complex_list_lem_6 (s : ℕ) {T : List ℕ} (x : ℕ → ℂ) (h : ¬ T.Nodup) : AuxNs2918 (s * s + s + 1) T x := by
  rw [List.nodup_iff_injective_get] at h
  simp only [Function.Injective, not_forall] at h
  obtain ⟨a, b, hab, aux_sym_8036⟩ := h
  simp only [List.get_eq_getElem] at hab
  refine ⟨X a - X b, fun h0 => aux_sym_8036 (X_injective (sub_eq_zero.1 h0)), ⟨?_, ?_⟩, by simp [hab]⟩
  · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  · show coeffSumDef_11 (X a - X b) ≤ _
    have h1 := le_of_mvpoly_lem_113 (X a : MvPolynomial (Fin T.length) ℤ) (-X b)
    rw [eq_of_mvpoly_lem_291, ← sub_eq_add_neg, X, X, aux_lem_20747, aux_lem_20747] at h1
    exact h1.trans ((Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.le_add_left 1 (s * s + s))).trans' le_rfl)

end aux_sym_5167.AuxNs5782.AuxNs5005

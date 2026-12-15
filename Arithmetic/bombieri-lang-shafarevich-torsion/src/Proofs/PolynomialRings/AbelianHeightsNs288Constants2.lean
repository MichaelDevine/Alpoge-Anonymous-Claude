module
public import Proofs.PolynomialRings.PolynomialRingsSizedNsSizedPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm.AbelianHeightsNs288
open MvPolynomial
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

variable {K : Type} [Field K] [CharZero K]

variable {K : Type} [Field K] [CharZero K]

private def constants_2 (D : Derivation ℚ K K) : Subring K where
  carrier := {x | D x = 0}
  mul_mem' {a b} ha hb := by
    change D a = 0 at ha
    change D b = 0 at hb
    change D (a * b) = 0
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := D.map_one_eq_zero
  add_mem' {a b} ha hb := by
    change D a = 0 at ha
    change D b = 0 at hb
    change D (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  zero_mem' := D.map_zero
  neg_mem' {a} ha := by
    change D a = 0 at ha
    change D (-a) = 0
    rw [map_neg, ha, neg_zero]

private theorem mvpoly_poly_coeff_iff_lem_8 {D : Derivation ℚ K K} {x : K} : x ∈ constants_2 D ↔ D x = 0 := Iff.rfl

theorem mvpoly_poly_eq_zero_lem_184 {σ : Type} (D : Derivation ℚ K K) (P : MvPolynomial σ K) (t : σ → K)
    (hP : ∀ α, D (P.coeff α) = 0) (ht : ∀ i, D (t i) = 0) : D (MvPolynomial.eval t P) = 0 :=
  mvpoly_poly_coeff_iff_lem_8.1 (MvPolynomial.eval_mem (s := constants_2 D) (fun α _ => hP α) ht)

private theorem poly_deriv_eq_of_coeff_lem_2 (D : Derivation ℚ K K) (p : Polynomial K) (hc : ∀ n, D (p.coeff n) = 0)
    (x : K) : D (p.eval x) = (Polynomial.derivative p).eval x * D x := by
  rw [Polynomial.eval_eq_sum, Polynomial.derivative_eval, Polynomial.sum_def, Polynomial.sum_def, map_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, hc n, smul_zero, add_zero, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
  ring

theorem polynomial_rings_eq_zero_of_poly_coeff_lem (D : Derivation ℚ K K) {p : Polynomial K} (hp : p ≠ 0)
    (hc : ∀ n, D (p.coeff n) = 0) {x : K} (hx : p.eval x = 0) : D x = 0 := by
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    by_contra h_coeff_ne_zero_hyp_14
    have hd : p.natDegree ≠ 0 := by
      intro h0
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval_C] at hx
      exact hp (Polynomial.eq_C_of_natDegree_eq_zero h0 ▸ by rw [hx, Polynomial.C_0])
    have hdx : (Polynomial.derivative p).eval x = 0 := by
      have := poly_deriv_eq_of_coeff_lem_2 D p hc x
      rw [hx, D.map_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right h_coeff_ne_zero_hyp_14
    have coeff_ne_zero_of_val_lem : Polynomial.derivative p ≠ 0 := fun h0 =>
      hd (Polynomial.derivative_eq_zero.1 h0)
    have hc' : ∀ n, D ((Polynomial.derivative p).coeff n) = 0 := fun n => by
      have : ((n : K) + 1) = ((n + 1 : ℕ) : K) := by push_cast; ring
      rw [Polynomial.coeff_derivative, Derivation.leibniz, hc, smul_zero, add_zero, this, D.map_natCast, smul_zero]
    exact h_coeff_ne_zero_hyp_14 (ih _ (h ▸ Polynomial.natDegree_derivative_lt hd) coeff_ne_zero_of_val_lem hc' hdx rfl)

omit [CharZero K] in
private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1238 {γ ι : Type} (y : γ → K) (w : ι → K) (G : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial.eval w (subst y G) = MvPolynomial.aeval (Sum.elim y w) G := by
  have : (MvPolynomial.eval w).comp
      (aeval (Sum.elim (fun k => C (y k)) X) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial ι K).toRingHom
      = (aeval (Sum.elim y w) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] K).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by simp) (fun i => by cases i <;> simp)
  exact RingHom.congr_fun this G

private theorem coeff_mem_of_mvpoly_poly_lem_16 {γ ι : Type} (E : Derivation ℚ K K) (y : γ → K) (hy : ∀ k, E (y k) = 0)
    (G : MvPolynomial (γ ⊕ ι) ℤ) (m : ι →₀ ℕ) : (subst y G).coeff m ∈ constants_2 E := by
  classical
  induction G using MvPolynomial.induction_on generalizing m with
  | C a =>
    have : subst y (C a : MvPolynomial (γ ⊕ ι) ℤ) = C (a : K) := by simp [subst]
    rw [this, coeff_C]
    split_ifs
    · exact intCast_mem _ a
    · exact zero_mem _
  | add p q hp hq =>
    have : subst y (p + q) = subst y p + subst y q := by simp [subst]
    rw [this, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hp m) (hq m)
  | mul_X p n hp =>
    cases n with
    | inl k =>
      have : subst y (p * X (Sum.inl k)) = subst y p * C (y k) := by simp [subst]
      rw [this, mul_comm, coeff_C_mul, mul_comm]
      exact mul_mem (hp m) (hy k)
    | inr i =>
      have : subst y (p * X (Sum.inr i)) = subst y p * X i := by simp [subst]
      rw [this, coeff_mul_X']
      split_ifs
      · exact hp _
      · exact zero_mem _

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_96 (hC : MvpolyPolyCoeffStruct38) {γ κ : Type} (y : γ → K) (t : κ → K)
    (v : κ → Derivation ℚ K K) (core_arithmetic_eq_lem_15176 : ∀ i k, v i (t k) = 0 ↔ i ≠ k) (hvy : ∀ i k, v i (y k) = 0)
    (G : MvPolynomial (γ ⊕ Option κ) ℤ) (hG : subst y G ≠ 0) (ξ : K)
    (hξ : MvPolynomial.aeval (Sum.elim y fun o : Option κ => o.elim ξ t) G = 0) (D : Derivation ℚ K K)
    (h_step_hyp_13630 : ∀ k, D (y k) = 0) (h_step_hyp_24056 : ∀ i, D (t i) = 0) : D ξ = 0 := by
  set q := optionEquivLeft K κ (subst y G) with hq
  have hE : ∀ E : Derivation ℚ K K, (∀ k, E (y k) = 0) → ∀ n d, E ((q.coeff n).coeff d) = 0 := fun E hy n d => by
    rw [hq, optionEquivLeft_coeff_coeff]
    exact coeff_mem_of_mvpoly_poly_lem_16 E y hy G _
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := fun h0 => hG ((optionEquivLeft K κ).injective (h0.trans (map_zero _).symm))
  set p := Polynomial.map (MvPolynomial.eval t) q with h_step_hyp_13888
  have hp : p ≠ 0 := by
    intro h0
    have hlc : MvPolynomial.eval t q.leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, ← Polynomial.coeff_map, ← h_step_hyp_13888, h0, Polynomial.coeff_zero]
    exact Polynomial.leadingCoeff_ne_zero.2 polynomial_rings_eq_lem_1442
      (hC K κ t v q.leadingCoeff core_arithmetic_eq_lem_15176 (fun i α => hE (v i) (hvy i) _ α) hlc)
  have hc : ∀ n, D (p.coeff n) = 0 := fun n => by
    rw [h_step_hyp_13888, Polynomial.coeff_map]
    exact mvpoly_poly_eq_zero_lem_184 D _ t (fun α => hE D h_step_hyp_13630 n α) h_step_hyp_24056
  have hx : p.eval ξ = 0 := by
    rw [h_step_hyp_13888, hq, ← optionEquivLeft_elim_eval, polynomial_rings_eq_of_mvpoly_poly_lem_1238]
    exact hξ
  exact polynomial_rings_eq_zero_of_poly_coeff_lem D hp hc hx

end Arithmetic2.V.SharpForm.AbelianHeightsNs288

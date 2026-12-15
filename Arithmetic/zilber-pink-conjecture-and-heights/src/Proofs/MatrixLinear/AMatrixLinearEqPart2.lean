import Proofs.ArtinGalois.CombinatoricsGraphNs948MvpolyPolyStruct30

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs948.A
open MvPolynomial

theorem matrix_linear_eq_of_mvpoly_poly_lem_8 {S A R : Type} [CommRing S] [CommRing A] [CommRing R] [IsDomain R] [CharZero R] [Algebra S R] (j : A →+* R)
    (inj : Function.Injective j) (D : Derivation S R R) (h : ∀ a, D (j a) = 0) {r : R} (P : Polynomial A) (P0 : P ≠ 0)
    (e : P.eval₂ j r = 0) : D r = 0 := by
  have ch : ∀ Q : Polynomial A, D (Q.eval₂ j r) = Q.derivative.eval₂ j r * D r := fun Q => by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => simp only [Polynomial.eval₂_add, map_add, hp, hq, add_mul]
    | monomial n a => simp [Polynomial.derivative_monomial, h, Derivation.leibniz_pow, mul_assoc]
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    subst hn
    obtain z | ⟨m, hm⟩ := P.natDegree.eq_zero_or_eq_succ_pred.imp_right fun c => (⟨_, c⟩ : ∃ m, P.natDegree = m + 1)
    · rw [Polynomial.eq_C_of_natDegree_eq_zero z] at e P0
      exact absurd (by rw [(map_eq_zero_iff j inj).1 ((Polynomial.eval₂_C _ _).symm.trans e), map_zero]) P0
    refine (mul_eq_zero.1 ((ch P).symm.trans (by rw [e, map_zero]))).elim
      (fun c => ih _ (Polynomial.natDegree_derivative_lt (by omega)) _ (fun z => ?_) c rfl) id
    have := congrArg (fun Q => j (Q.coeff m)) z
    simp only [Polynomial.coeff_derivative, map_mul, map_add, map_natCast, map_one, Polynomial.coeff_zero, map_zero] at this
    exact mul_ne_zero ((map_ne_zero_iff j inj).2 (hm ▸ Polynomial.leadingCoeff_ne_zero.2 P0)) (Nat.cast_add_one_ne_zero m) this

variable {σ R : Type} [CommRing R] [Algebra ℂ R] {V : ℕ → Submodule ℂ R} {x : σ → R} {δ : σ → Derivation ℂ R R}
  {𝔇 : MvPolynomial σ ℂ} {d k : ℕ} {r : R}
theorem mvpoly_poly_eq_lem_1838 (x : σ → R) (K : Subring ℂ) : matrixDetDef_42 x K = (aeval x : MvPolynomial σ ℂ →ₐ[ℂ] R).toRingHom.comp (map K.subtype) :=
  ringHom_ext (fun a => by simp [matrixDetDef_42]) fun i => by simp [matrixDetDef_42]
theorem mvpoly_poly_eq_lem_1352 (K : Subring ℂ) (p : MvPolynomial σ K) : matrixDetDef_42 x K p = aeval x (map K.subtype p) := by rw [mvpoly_poly_eq_lem_1838]; rfl
theorem _root_.PureShimura.CombinatoricsGraphNs948.MatrixLinearNs2282.up {K : Subring ℂ} (h : MatrixLinearNs2282 x K r) : (aeval x : MvPolynomial σ ℂ →ₐ[ℂ] R).toRingHom.IsIntegralElem r :=
  h.elim fun p e => ⟨p.map (map K.subtype), e.1.map _, by rw [Polynomial.eval₂_map, ← mvpoly_poly_eq_lem_1838]; exact e.2⟩
theorem deriv_eq_lem_408 (i : σ) (l : List σ) : CombinatoricsGraphNs300 x δ 𝔇 (i :: l) r =
    δ i (CombinatoricsGraphNs300 x δ 𝔇 l r) - l.length * aeval x (pderiv i 𝔇) * CombinatoricsGraphNs300 x δ 𝔇 l r := rfl
variable (h : PolynomialRingsNs748 V x δ 𝔇 d)
include h
theorem deriv_eq_lem_508 (i : σ) (P : MvPolynomial σ ℂ) : δ i (aeval x P) = aeval x 𝔇 * aeval x (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | mul_X p l hp =>
    obtain rfl | n := eq_or_ne l i
    · simp only [map_mul, aeval_X, Derivation.leibniz, hp, (h.deriv_sum_eq_of_coeff_lem l).2.1, smul_eq_mul, pderiv_X_self, map_add, map_one]; ring
    · simp only [map_mul, aeval_X, Derivation.leibniz, hp, (h.deriv_sum_eq_of_coeff_lem i).2.2 l n, smul_eq_mul, pderiv_X_of_ne n, map_add, map_zero]; ring
theorem mvpoly_poly_val_le_lem : AlgebraicIndependent ℂ x := by
  have := h.dom.1
  have k : ∀ n (P : MvPolynomial σ ℂ), (∀ μ : σ →₀ ℕ, n ≤ μ.degree → P.coeff μ = 0) → aeval x P = 0 → P = 0 := fun n => by
    induction n with
    | zero => exact fun P a _ => MvPolynomial.ext _ _ fun μ => a μ (Nat.zero_le _)
    | succ n ih =>
      intro P a e
      have z : ∀ i, pderiv i P = 0 := fun i => ih _ (fun μ b => by rw [coeff_pderiv, a _ (by simpa using b), zero_mul])
        ((mul_eq_zero.1 ((deriv_eq_lem_508 h i P).symm.trans (by rw [e, map_zero]))).resolve_left h.mvpoly_poly_det_exists_lem_2.2.1)
      have c : P = C (P.coeff 0) := MvPolynomial.ext _ _ fun μ => by
        classical
        obtain rfl | n := eq_or_ne 0 μ
        · simp
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 n.symm
        have := congrArg (·.coeff (μ - Finsupp.single i 1)) (z i)
        simp only [coeff_pderiv, Finsupp.sub_add_single_one_cancel hi] at this
        rw [coeff_C, if_neg n, (mul_eq_zero.1 this).resolve_right (Nat.cast_add_one_ne_zero _)]
      rw [c, aeval_C, map_eq_zero] at e
      rw [c, e, map_zero]
  exact algebraicIndependent_iff.2 fun P => k (P.totalDegree + 1) P fun μ b => coeff_eq_zero_of_totalDegree_lt b
theorem matrix_linear_mem_lem_14 (i j : σ) (u : R) : δ i (δ j u) - aeval x (pderiv i 𝔇) * δ j u = δ j (δ i u) - aeval x (pderiv j 𝔇) * δ i u := by
  have := h.dom.1
  have := algebraRat.charZero ℂ
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  have k : ∀ i j l, δ i (δ j (x l)) = aeval x (pderiv i 𝔇) * δ j (x l) := fun i j l => by
    obtain rfl | n := eq_or_ne l j
    · rw [(h.deriv_sum_eq_of_coeff_lem l).2.1, deriv_eq_lem_508 h, mul_comm]
    · rw [(h.deriv_sum_eq_of_coeff_lem j).2.2 l n, map_zero, mul_zero]
  obtain ⟨D, hD⟩ : ∃ D : Derivation ℂ R R, ∀ u, D u = δ i (δ j u) - aeval x (pderiv i 𝔇) * δ j u -
      (δ j (δ i u) - aeval x (pderiv j 𝔇) * δ i u) := ⟨⁅δ i, δ j⁆ - aeval x (pderiv i 𝔇) • δ j + aeval x (pderiv j 𝔇) • δ i,
    fun u => by simp [Derivation.commutator_apply]; ring⟩
  obtain ⟨P, p1, p2⟩ := (h.dom.2 u).up
  refine sub_eq_zero.1 ((hD u).symm.trans (matrix_linear_eq_of_mvpoly_poly_lem_8 _ (mvpoly_poly_val_le_lem h) D (fun a => ?_) P p1.ne_zero p2))
  change D (aeval x a) = 0
  induction a using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p l hp => rw [map_mul, Derivation.leibniz, hp, aeval_X, hD, k, k]; simp
theorem combinatoricsGraphDef_24 {l l' : List σ} (p : l.Perm l') : CombinatoricsGraphNs300 x δ 𝔇 l = CombinatoricsGraphNs300 x δ 𝔇 l' := by
  have := h.dom.1
  induction p with
  | nil => rfl
  | cons i p ih => rw [CombinatoricsGraphNs300, CombinatoricsGraphNs300, ih, p.length_eq]
  | trans _ _ a b => exact a.trans b
  | swap i j l =>
    refine LinearMap.ext fun r => ?_
    have a := matrix_linear_mem_lem_14 h i j (CombinatoricsGraphNs300 x δ 𝔇 l r)
    have b := matrix_linear_mem_lem_14 h i j (aeval x 𝔇)
    rw [deriv_eq_lem_508 h j 𝔇, deriv_eq_lem_508 h i 𝔇, Derivation.leibniz, Derivation.leibniz, deriv_eq_lem_508 h j 𝔇, deriv_eq_lem_508 h i 𝔇] at b
    have c : δ i (aeval x (pderiv j 𝔇)) = δ j (aeval x (pderiv i 𝔇)) := mul_left_cancel₀ h.mvpoly_poly_det_exists_lem_2.2.1 (by
      simp only [smul_eq_mul] at b; linear_combination b)
    simp only [deriv_eq_lem_408, map_sub, Derivation.leibniz, Derivation.map_natCast, smul_eq_mul, List.length_cons, Nat.cast_succ, c]
    linear_combination -a
theorem matrix_linear_mem_lem_1684 (μ : σ →₀ ℕ) : aeval x (monomial μ (1 : ℂ)) ∈ V μ.degree := by
  induction μ using Finsupp.induction_linear with
  | zero => simpa using h.matrixLinearDef_1292.1
  | add a b ha hb => rw [map_add, ← one_mul (1 : ℂ), ← monomial_mul, map_mul]; exact h.matrixLinearDef_1292.2.2 _ _ _ ha _ hb
  | single i n =>
    rw [← X_pow_eq_monomial, map_pow, aeval_X, Finsupp.degree_single]
    induction n with
    | zero => simpa using h.matrixLinearDef_1292.1
    | succ n ih => exact pow_succ (x i) n ▸ h.matrixLinearDef_1292.2.2 _ _ _ ih _ (h.matrixLinearDef_1292.2.1 i)
theorem matrix_linear_mem_lem_1930 {P : MvPolynomial σ ℂ} (p : P.IsHomogeneous k) : aeval x P ∈ V k := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun μ m => ?_
  rw [← mul_one (P.coeff μ), ← smul_eq_mul, ← smul_monomial, map_smul, ← show μ.degree = k from
    by_contra fun c => mem_support_iff.1 m (p.coeff_eq_zero c)]
  exact (V _).smul_mem _ (matrix_linear_mem_lem_1684 h μ)
theorem deriv_abs_mem_lem (l : List σ) (m : r ∈ V k) : CombinatoricsGraphNs300 x δ 𝔇 l r ∈ V (k + l.length * d) := by
  induction l with
  | nil => simpa [CombinatoricsGraphNs300] using m
  | cons i l ih =>
    rw [deriv_eq_lem_408, List.length_cons, add_mul, one_mul, ← add_assoc, mul_assoc, ← nsmul_eq_mul, mul_comm (aeval x _)]
    exact sub_mem ((h.deriv_sum_eq_of_coeff_lem i).1 _ _ ih) (nsmul_mem (h.matrixLinearDef_1292.2.2 _ _ _ ih _ (matrix_linear_mem_lem_1930 h h.mvpoly_poly_det_exists_lem_2.1.pderiv)) _)

omit h in
theorem matrix_linear_eq_lem_7804 : IsSubmoduleIffPred48 := fun _ => ⟨0, fun R _ _ V x δ 𝔇 d h => ⟨mvpoly_poly_val_le_lem h, fun _ _ => combinatoricsGraphDef_24 h, fun _ l _ => deriv_abs_mem_lem h l,
  fun A ev O t y k j r m => ⟨fun l => by
    induction l generalizing j with
    | nil => exact id
    | cons i l ih =>
      intro e
      have u := ih (j + 1) (by rwa [add_assoc, add_comm 1])
      exact sub_mem ((t.deriv_sum_eq_of_coeff_lem y j _ _ (deriv_abs_mem_lem h l m)).1 u i) (Ideal.mul_mem_left _ _ ((t.ord y).2 j _ u).1), fun n z => by
    have k : ∀ i (l : List _), l.length + i ≤ j → CombinatoricsGraphNs300 x δ 𝔇 l r ∈ O y i := fun i => by
      induction i with
      | zero => exact fun _ _ => (t.ord y).1.ge trivial
      | succ i ih =>
        refine fun l e => (t.deriv_sum_eq_of_coeff_lem y i _ _ (deriv_abs_mem_lem h l m)).2 n (z l (by omega)) fun a => ?_
        rw [← sub_add_cancel (δ a _) _, ← deriv_eq_lem_408]
        exact add_mem (ih _ (by rw [List.length_cons]; omega)) (Ideal.mul_mem_left _ _ (ih l (by omega)))
    exact k j [] (by simp)⟩⟩⟩

end PureShimura.CombinatoricsGraphNs948.A

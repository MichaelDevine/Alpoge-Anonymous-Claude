import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation77

noncomputable section

namespace aux_sym_5167.AuxNs5782.AuxNs2384

open MvPolynomial V.aux_sym_956

@[simp] theorem aux_eq_lem_49 {R : Type} (a : R) (x : ℕ → R) : aux_decl_83 a x 0 = a := rfl

@[simp] theorem aux_eq_lem_70 {R : Type} (a : R) (x : ℕ → R) (i : ℕ) : aux_decl_83 a x (i + 1) = x i := rfl

theorem aux_eq_lem_13763 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : ℕ → R) (p : AuxNs44) :
    f (p.val x) = p.val (f ∘ x) := by
  simp only [AuxNs44.val, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  simp [map_list_prod, List.map_map, apply_ite f]

theorem aeval_eq_of_mvpoly_lem_232 {σ τ A : Type} [CommRing A] (g : τ → A) (h : σ → MvPolynomial τ ℤ) (P : MvPolynomial σ ℤ) :
    aeval g (aeval h P) = aeval (fun i => aeval g (h i)) P := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem aeval_eq_of_derivation_lem_3 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A)
    (x : ℕ → A) (s : Finset ℕ) (hs : ∀ i ∉ s, D (x i) = 0) (P : MvPolynomial ℕ ℤ) :
    D (aeval x P) = ∑ i ∈ s, aeval x (pderiv i P) * D (x i) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have h1 : ∀ i, aeval x (pderiv i (p * X n)) =
        aeval x (pderiv i p) * x n + if n = i then aeval x p else 0 := by
      intro i
      rw [pderiv_mul, pderiv_X]
      by_cases h : n = i <;> simp [h]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    simp only [h1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mul_sum]
    by_cases hn : n ∈ s
    · simp only [hn, ↓reduceIte]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp only [hn, ↓reduceIte, hs n hn, mul_zero, add_zero, zero_add]
      exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_eq_of_derivation_finset_lem_14 (hL : mvpolyCoeffMultisetDef) {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (x : ℕ → A) (s : Finset ℕ) (hs : ∀ i ∉ s, D (x i) = 0) (p : AuxNs44) :
    D (p.val x) = ∑ i ∈ s, (p.aux_decl_81 i).val x * D (x i) := by
  obtain ⟨-, -, -, hd, -, aux_sym_6589, -⟩ := hL p p
  rw [aux_sym_6589 A x, aeval_eq_of_derivation_lem_3 D x s hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨-, -, -, -, -, hv', -⟩ := hL (p.aux_decl_81 i) p
  rw [hv' A x, hd i]

theorem of_subalgebra_lem_43 (hL : mvpolyCoeffMultisetDef) {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (Q : AuxNs44) (a : K)
    (y : ℕ → K) (hy : ∀ i, y i ∈ S) (h0 : Q.val (aux_decl_83 a y) = 0) (h1 : (Q.aux_decl_81 0).val (aux_decl_83 a y) ≠ 0) :
    IsAlgebraic S a := by
  let w : ℕ → Polynomial S := aux_decl_83 Polynomial.X fun i => Polynomial.C ⟨y i, hy i⟩
  have hw : ((Polynomial.aeval a : Polynomial S →ₐ[S] K) : Polynomial S →+* K) ∘ w = aux_decl_83 a y := by
    funext i; cases i <;> simp [w]
  refine ⟨Q.val w, fun hq => h1 ?_, ?_⟩
  · have hd := sum_eq_of_derivation_finset_lem_14 hL (Polynomial.derivative' (R := S)) w {0} ?_ Q
    · rw [hq, map_zero, Finset.sum_singleton] at hd
      have h2 : (Q.aux_decl_81 0).val w = 0 := by simpa [w] using hd.symm
      have h3 := aux_eq_lem_13763 ((Polynomial.aeval a : Polynomial S →ₐ[S] K) : Polynomial S →+* K) w (Q.aux_decl_81 0)
      rw [h2, hw, map_zero] at h3
      exact h3.symm
    · intro i hi
      cases i with
      | zero => simp at hi
      | succ i => simp [w]
  · have h3 := aux_eq_lem_13763 ((Polynomial.aeval a : Polynomial S →ₐ[S] K) : Polynomial S →+* K) w Q
    rw [hw, h0] at h3
    exact h3

theorem mvpoly_aeval_ne_zero_lem_39 (D Φ : MvPolynomial ℕ ℤ) : ∃ (k : ℕ) (Ψ : MvPolynomial ℕ ℤ),
    ∀ (E : Type) [Field E] (w : ℕ → E), aeval w D ≠ 0 →
      aeval (aux_decl_83 (aeval w D)⁻¹ w) Φ * aeval w D ^ k = aeval w Ψ := by
  let Φ' : Polynomial (MvPolynomial ℕ ℤ) := aeval (aux_decl_83 Polynomial.X fun i => Polynomial.C (X i)) Φ
  refine ⟨Φ'.natDegree, Φ'.reverse.eval D, fun E _ w hd => ?_⟩
  let f : MvPolynomial ℕ ℤ →+* E := (aeval w : MvPolynomial ℕ ℤ →ₐ[ℤ] E)
  have hΦ : ∀ z : E, aeval (aux_decl_83 z w) Φ = Φ'.eval₂ f z := by
    intro z
    induction Φ using MvPolynomial.induction_on with
    | C a =>
      simp only [Φ', algHom_C, eq_intCast, ← Polynomial.C_eq_intCast, Polynomial.eval₂_C]
      simp [f]
    | add p q hp hq => simp_all [Φ']
    | mul_X p n hp =>
      simp only [Φ', map_mul, aeval_X, Polynomial.eval₂_mul] at hp ⊢
      rw [hp]
      congr 1
      cases n <;> simp [f]
  have := invertibleOfNonzero (inv_ne_zero hd)
  have hr := Polynomial.eval₂_reverse_mul_pow f (aeval w D)⁻¹ Φ'
  rw [invOf_eq_inv, inv_inv] at hr
  rw [hΦ, ← hr, mul_assoc, ← mul_pow, inv_mul_cancel₀ hd, one_pow, mul_one]
  exact Polynomial.eval₂_at_apply f D

end aux_sym_5167.AuxNs5782.AuxNs2384

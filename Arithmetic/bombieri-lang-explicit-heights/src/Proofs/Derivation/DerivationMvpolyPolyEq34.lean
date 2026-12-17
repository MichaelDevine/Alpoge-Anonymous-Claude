import Proofs.MvPolynomial.MvpolyIdealLocalizationEq7
import Proofs.Polynomial.PolySubmoduleIdealMem3

noncomputable section

namespace aux_sym_5167.AuxNs5782.AuxNs1926

open MvPolynomial V.aux_sym_956

theorem aeval_eq_of_mvpoly_ring_hom_lem_31 {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Subsingleton (R →+* B)] (k : A →+* B) (v : σ → A)
    (p : MvPolynomial σ R) : k (aeval v p) = aeval (k ∘ v) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left,
    Subsingleton.elim (k.comp (algebraMap R A)) (algebraMap R B)]

@[simp] theorem aux_eq_lem_49 {R : Type} (a : R) (v : ℕ → R) : aux_decl_83 a v 0 = a := rfl

@[simp] theorem aux_eq_lem_70 {R : Type} (a : R) (v : ℕ → R) (l : ℕ) : aux_decl_83 a v (l + 1) = v l := rfl

theorem aux_eq_lem_199 {R S : Type} (k : R → S) (a : R) (v : ℕ → R) :
    k ∘ aux_decl_83 a v = aux_decl_83 (k a) (k ∘ v) := by
  funext l
  cases l <;> rfl

theorem eq_of_list_lem_76 {R S : Type} [Zero R] [Zero S] (k : R → S) (hk : k 0 = 0) (T : List ℕ)
    (v : ℕ → R) : k ∘ aux_sym_357 T v = aux_sym_357 T (k ∘ v) := by
  funext l
  simp only [Function.comp_apply, aux_sym_357, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases T[l]? <;> simp [hk]

theorem poly_aeval_eq_of_mvpoly_lem_25 {R : Type} [CommRing R] [i₁ : Algebra ℤ R] [i₂ : Algebra ℤ (Polynomial R)]
    (a : R) (v : ℕ → R) (p : MvPolynomial ℕ ℤ) :
    (aeval (aux_decl_83 Polynomial.X fun l => Polynomial.C (v l)) p).eval a = aeval (aux_decl_83 a v) p := by
  obtain rfl : i₁ = Ring.toIntAlgebra R := Subsingleton.elim _ _
  obtain rfl : i₂ = Polynomial.algebraOfAlgebra := Subsingleton.elim _ _
  rw [← Polynomial.coe_evalRingHom, aeval_eq_of_mvpoly_ring_hom_lem_31, aux_eq_lem_199]
  have : (Polynomial.eval a ∘ fun l => Polynomial.C (v l)) = v := by
    funext l
    simp
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, this]

theorem mvpoly_poly_lem_52 {R : Type} [CommRing R] [i₂ : Algebra ℤ (Polynomial R)] (v : ℕ → R)
    (p : MvPolynomial ℕ ℤ) :
    Polynomial.derivative (aeval (aux_decl_83 Polynomial.X fun l => Polynomial.C (v l)) p) =
      aeval (aux_decl_83 Polynomial.X fun l => Polynomial.C (v l)) (pderiv 0 p) := by
  obtain rfl : i₂ = Polynomial.algebraOfAlgebra := Subsingleton.elim _ _
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    cases j with
    | zero => simp [hp, Polynomial.derivative_mul, Derivation.leibniz, pderiv_X]; ring
    | succ k => simp [hp, Polynomial.derivative_mul, Derivation.leibniz, pderiv_X]; ring

theorem aux_lem_611 (hC : mvpolyCoeffMultisetDef) {R : Type} [CommRing R] [i : Algebra ℤ R] (x : ℕ → R) (p : AuxNs44) :
    p.val x = aeval x (AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) p) := by
  obtain rfl : i = Ring.toIntAlgebra R := Subsingleton.elim _ _
  exact (hC p p).2.2.2.2.2.1 R x

theorem mvpoly_eq_lem_141 (hC : mvpolyCoeffMultisetDef) (p : AuxNs44) (l : ℕ) :
    AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) (p.aux_decl_81 l) = pderiv l (AuxNs44.val X p) :=
  (hC p p).2.2.2.1 l

theorem aeval_eq_of_mvpoly_list_lem_2 {R : Type} [CommRing R] [i₁ : Algebra ℤ R] (z : ℕ → R) (i : ℕ)
    (T : List ℕ) (p : MvPolynomial ℕ ℤ) :
    aeval (aux_decl_83 (z i) (aux_sym_357 T z)) p = aeval z (bind₁ (aux_decl_83 (X i) (aux_sym_357 T X)) p) := by
  obtain rfl : i₁ = Ring.toIntAlgebra R := Subsingleton.elim _ _
  rw [aeval_bind₁]
  have h : (fun l => aeval z (aux_decl_83 (X i) (aux_sym_357 T (X : ℕ → MvPolynomial ℕ ℤ)) l)) =
      aux_decl_83 (z i) (aux_sym_357 T z) := by
    funext l
    cases l with
    | zero => simp
    | succ l =>
      have := congrFun (eq_of_list_lem_76 (aeval z : MvPolynomial ℕ ℤ →ₐ[ℤ] R) (map_zero _) T X) l
      simp only [Function.comp_apply] at this
      have hz : (⇑(aeval z : MvPolynomial ℕ ℤ →ₐ[ℤ] R) ∘ X) = z := by
        funext j
        simp
      rw [aux_eq_lem_70, aux_eq_lem_70, this, hz]
  rw [h]

theorem mvpoly_aeval_eq_lem_31 {n : ℕ} (g : MvPolynomial (Fin n) ℚ) :
    aeval (X : Fin n → MvPolynomial (Fin n) ℂ) g = map (algebraMap ℚ ℂ) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

theorem complex_lem_75 {n : ℕ} (y : Fin n → ℂ) :
    AlgebraicIndependent ℚ fun l => (MvPowerSeries.C (y l) + MvPowerSeries.X l :
      MvPowerSeries (Fin n) ℂ) := by
  rw [algebraicIndependent_iff]
  intro g hg
  let t' : Fin n → MvPolynomial (Fin n) ℂ := fun l => MvPolynomial.C (y l) + X l
  let s : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ :=
    (aeval fun l => X l - MvPolynomial.C (y l)).toRingHom
  have h₁ : ((↑) : MvPolynomial (Fin n) ℂ → MvPowerSeries (Fin n) ℂ) (aeval t' g) = 0 := by
    have h : (⇑MvPolynomial.coeToMvPowerSeries.ringHom ∘ t') =
        fun l => (MvPowerSeries.C (y l) + MvPowerSeries.X l : MvPowerSeries (Fin n) ℂ) := by
      funext l
      simp [t']
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, aeval_eq_of_mvpoly_ring_hom_lem_31, h, hg]
  have h₂ : aeval t' g = 0 := MvPolynomial.coe_injective (Fin n) ℂ
    (by rw [h₁, MvPolynomial.coe_zero])
  have h₃ : aeval (X : Fin n → MvPolynomial (Fin n) ℂ) g = 0 := by
    have := congrArg s h₂
    have h : (⇑s ∘ t') = X := by
      funext l
      simp [s, t']
    rwa [aeval_eq_of_mvpoly_ring_hom_lem_31, map_zero, h] at this
  rw [mvpoly_aeval_eq_lem_31] at h₃
  exact map_injective _ (algebraMap ℚ ℂ).injective (by simpa using h₃)

end aux_sym_5167.AuxNs5782.AuxNs1926

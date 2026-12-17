module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom42

@[expose] public section

noncomputable section

namespace AuxNs3019

open MvPolynomial

namespace AuxNs477

section AuxNs5246

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem aeval_eq_of_mvpoly_lem_114 {n : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous n) (c : S) (x : Fin 2 → S) : aeval (c • x) G = c ^ n * aeval x G := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← hG.degree_eq_sum_deg_support hm]
  ring

theorem mvpoly_aeval_eq_lem_133 {n : ℕ} {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous n)
    (x : Fin 2 → S) :
    x 0 * aeval x (pderiv 0 G) + x 1 * aeval x (pderiv 1 G) = n * aeval x G := by
  have := congrArg (aeval x) hG.sum_X_mul_pderiv
  simpa [Fin.sum_univ_two] using this

theorem mvpoly_sum_eq_lem_8 (Ψ : Fin 2 → MvPolynomial (Fin 2) R) (G : MvPolynomial (Fin 2) R)
    (i : Fin 2) : pderiv i (bind₁ Ψ G) = ∑ j, bind₁ Ψ (pderiv j G) * pderiv i (Ψ j) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    fin_cases j <;> simp [Fin.sum_univ_two, hp, pderiv_X, Pi.single_apply] <;> ring

theorem mvpoly_aeval_eq_lem_12 {Ψ : Fin 2 → MvPolynomial (Fin 2) R} {n : ℕ}
    {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous n) {x y : Fin 2 → S}
    (hy : ∀ j, aeval x (Ψ j) = y j) (h_step_41509 : aeval y G = 0) :
    y 1 * aeval x (pderiv 0 (bind₁ Ψ G)) = aeval y (pderiv 0 G) *
        (y 1 * aeval x (pderiv 0 (Ψ 0)) - y 0 * aeval x (pderiv 0 (Ψ 1))) ∧
      y 0 * aeval x (pderiv 0 (bind₁ Ψ G)) = -(aeval y (pderiv 1 G) *
        (y 1 * aeval x (pderiv 0 (Ψ 0)) - y 0 * aeval x (pderiv 0 (Ψ 1)))) := by
  have hxy : (fun j => aeval x (Ψ j)) = y := funext hy
  have e := mvpoly_aeval_eq_lem_133 hG y
  rw [h_step_41509, mul_zero] at e
  simp only [mvpoly_sum_eq_lem_8, Fin.sum_univ_two, map_add, map_mul, aeval_bind₁, hxy]
  constructor
  · linear_combination aeval x (pderiv 0 (Ψ 1)) * e
  · linear_combination aeval x (pderiv 0 (Ψ 0)) * e

end AuxNs5246

section AuxStruct121

variable {F : Type} [Field F] {K : Type*} [Field K] [Algebra F K]

theorem poly_aeval_eq_of_mvpoly_lem (G : MvPolynomial (Fin 2) F) (a : K) :
    Polynomial.aeval a (AuxNs5658.aux_sym_8476 G) = aeval ![a, 1] G := by
  have : (Polynomial.aeval a).comp (aeval ![Polynomial.X, 1] : MvPolynomial (Fin 2) F →ₐ[F] _) =
      aeval ![a, 1] := by
    ext e; fin_cases e <;> simp
  exact DFunLike.congr_fun this G

theorem mvpoly_poly_eq_lem (G : MvPolynomial (Fin 2) F) :
    Polynomial.derivative (AuxNs5658.aux_sym_8476 G) = AuxNs5658.aux_sym_8476 (pderiv 0 G) := by
  simp only [AuxNs5658.aux_sym_8476]
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    fin_cases j
    · simp [hp, pderiv_X]; ring
    · simp [hp, pderiv_X]

theorem poly_coeff_mem_of_mvpoly_lem_2 (G : MvPolynomial (Fin 2) F) :
    AuxNs5658.aux_sym_8476 G =
      ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 0) := by
  conv_lhs => rw [G.as_sum]
  simp only [AuxNs5658.aux_sym_8476, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [Polynomial.C_eq_algebraMap]

theorem poly_le_of_mvpoly_lem_8 {n : ℕ} {G : MvPolynomial (Fin 2) F} (hG : G.IsHomogeneous n) :
    (AuxNs5658.aux_sym_8476 G).natDegree ≤ n := by
  rw [poly_coeff_mem_of_mvpoly_lem_2]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have := hG (mem_support_iff.mp hm)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at this
  omega

theorem coeff_eval_eq_of_mvpoly_lem_5 {n : ℕ} {G : MvPolynomial (Fin 2) F}
    (hG : G.IsHomogeneous n) : (AuxNs5658.aux_sym_8476 G).coeff n = eval ![1, 0] G := by
  rw [poly_coeff_mem_of_mvpoly_lem_2, Polynomial.finsetSum_coeff, eval_eq']
  refine Finset.sum_congr rfl fun m hm => ?_
  have := hG (mem_support_iff.mp hm)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at this
  rw [Polynomial.coeff_C_mul_X_pow, Fin.prod_univ_two]
  by_cases h : m 1 = 0
  · have h0 : n = m 0 := by omega
    simp [h, h0]
  · have h0 : n ≠ m 0 := by omega
    simp [h, h0]

end AuxStruct121

end AuxNs477

open AuxNs477

namespace AuxNs5658

variable {F : Type} [Field F] {d : ℕ} (f : AuxNs5658 F d)

theorem aux_eq_lem_10156 : f.mvpolyDef_14 1 = f.form := by
  funext e; simp [mvpolyDef_14]

theorem aux_eq_lem_7080 (a b : ℕ) (e : Fin 2) :
    f.mvpolyDef_14 (a + b) e = bind₁ (f.mvpolyDef_14 b) (f.mvpolyDef_14 a e) := by
  induction a generalizing e with
  | zero => simp [mvpolyDef_14]
  | succ a ih =>
    rw [Nat.succ_add]
    change bind₁ (f.mvpolyDef_14 (a + b)) (f.form e) =
      bind₁ (f.mvpolyDef_14 b) (bind₁ (f.mvpolyDef_14 a) (f.form e))
    rw [bind₁_bind₁, show f.mvpolyDef_14 (a + b) = _ from funext ih]

theorem aux_eq_lem_7918 (β : F) (a b : ℕ) :
    f.mvpolyDef_230 β (a + b) = bind₁ (f.mvpolyDef_14 b) (f.mvpolyDef_230 β a) := by
  simp [mvpolyDef_230, aux_eq_lem_7080]

theorem aux_lem_25367 (β : F) (i : ℕ) :
    (f.mvpolyDef_230 β i).IsHomogeneous (d ^ i) :=
  (aux_lem_5505 f i 0).sub ((aux_lem_5505 f i 1).C_mul β)

end AuxNs5658

end AuxNs3019

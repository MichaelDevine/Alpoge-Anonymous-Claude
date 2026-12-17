import Proofs.WittVector.WittDerivationMvpoly10
import Proofs.WittVector.WittDerivationMvpoly11

noncomputable section
namespace aux_sym_4781.AuxNs6255
open MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] {a : ℕ}

private theorem eval_of_mvpoly_lem_10 (c : MvPolynomial (Fin 2) ℤ) (g h : MvPolynomial (Fin 3) K) :
    aux_decl_236 K (eval₂Hom (Int.castRingHom _) ![g, h] c) =
      eval₂Hom (Int.castRingHom _) ![aux_decl_236 K g, aux_decl_236 K h] c :=
  eval_eq_of_mvpoly_ring_hom_lem_21 (aux_decl_236 K).toRingHom c g h

private def AuxNs967 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a e : ℕ)
    (f : MvPolynomial (Fin 3) (WittVector p K)) : Prop :=
  (map wittRingHomPrimeDef f).IsWeightedHomogeneous (aux_sym_9140 a) e ∧
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (aux_sym_9140 a) (p * e) ∧
    (eval₂ (WittVector.map C) (wittMvpolyDef_11 p K) f).coeff 0 =
      aux_decl_236 K (map wittRingHomPrimeDef f) ∧
    (eval₂ (WittVector.map C) (wittMvpolyDef_11 p K) f).coeff 1 =
      ∑ j, aux_decl_236 K (pderiv j (map wittRingHomPrimeDef f) ^ p) * X (j, 1) + aux_decl_236 K C0 ∧
    ∀ j, pderiv j C0 = pderiv j (map wittRingHomPrimeDef f) ^ p * X j ^ (p - 1) -
      map wittRingHomPrimeDef f ^ (p - 1) * pderiv j (map wittRingHomPrimeDef f)

private theorem aux_lem_20334 (e : ℕ) : AuxNs967 p K a e 0 := by
  refine ⟨by rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _, 0,
    isWeightedHomogeneous_zero _ _ _, by simp, by simp [hp.out.ne_zero],
    fun j => by simp [hp.out.ne_zero]⟩

private theorem of_witt_lem_31 (c : WittVector p K) : AuxNs967 p K a 0 (C c) := by
  refine ⟨by rw [map_C]; exact isWeightedHomogeneous_C _ _, C (c.coeff 1),
    by rw [mul_zero]; exact isWeightedHomogeneous_C _ _, ?_, by simp [aux_decl_236, hp.out.ne_zero],
    fun j => by simp [hp.out.ne_zero]⟩
  simp only [eval₂_C, WittVector.map_coeff, map_C, aux_decl_236, rename_C]
  rfl

private theorem aux_lem_784 (i : Fin 3) : AuxNs967 p K a (aux_sym_9140 a i) (X i) := by
  refine ⟨by rw [map_X]; exact isWeightedHomogeneous_X _ _ _, 0, isWeightedHomogeneous_zero _ _ _,
    by simp [wittMvpolyDef_11, aux_decl_236], ?_, fun j => ?_⟩
  · fin_cases i <;>
      simp [wittMvpolyDef_11, aux_decl_236, pderiv_X, Pi.single_apply, hp.out.ne_zero]
  · fin_cases i <;> fin_cases j <;> simp [pderiv_X, hp.out.ne_zero]

variable [CharP K p]

private theorem AuxNs967.add {e : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : AuxNs967 p K a e g) (hh : AuxNs967 p K a e h) :
    AuxNs967 p K a e (g + h) := by
  obtain ⟨hg0, C1, aux_sym_9197, hg1, hg2, hg3⟩ := hg
  obtain ⟨aux_sym_8602, aux_sym_2246, aux_sym_2752, h_step_23650, h_step_269, h_step_18574⟩ := hh
  refine ⟨by rw [map_add]; exact hg0.add aux_sym_8602,
    C1 + aux_sym_2246 + eval₂Hom (Int.castRingHom _) ![map wittRingHomPrimeDef g, map wittRingHomPrimeDef h]
      (wittMvpolyAevalDef p), ?_, ?_, ?_, fun j => ?_⟩
  · exact (aux_sym_9197.add aux_sym_2752).add
      (eval_of_mvpoly_lem_3 (aux_lem_10737 p) hg0 aux_sym_8602)
  · rw [eval₂_add, WittVector.add_coeff_zero, hg1, h_step_23650, map_add, map_add]
  · rw [eval₂_add, coeff_eq_of_witt_lem_5, hg1, h_step_23650, hg2, h_step_269, map_add (map wittRingHomPrimeDef),
      ← eval_of_mvpoly_lem_10]
    simp only [map_add, add_pow_char, add_mul, Finset.sum_add_distrib]
    ring
  · rw [map_add (map wittRingHomPrimeDef), map_add, map_add, hg3, h_step_18574, mvpoly_eval_lem_16,
      mvpoly_eq_lem_159, mvpoly_eq_lem_13]
    simp only [map_sub, map_pow, map_add, coe_eval₂Hom, eval₂_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_pow_char]
    ring

private theorem AuxNs967.mul {e₁ e₂ : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : AuxNs967 p K a e₁ g) (hh : AuxNs967 p K a e₂ h) :
    AuxNs967 p K a (e₁ + e₂) (g * h) := by
  obtain ⟨hg0, C1, aux_sym_9197, hg1, hg2, hg3⟩ := hg
  obtain ⟨aux_sym_8602, aux_sym_2246, aux_sym_2752, h_step_23650, h_step_269, h_step_18574⟩ := hh
  refine ⟨by rw [map_mul]; exact hg0.mul aux_sym_8602,
    map wittRingHomPrimeDef g ^ p * aux_sym_2246 + map wittRingHomPrimeDef h ^ p * C1, ?_, ?_, ?_, fun j => ?_⟩
  · have aux_sym_5336 := (hg0.pow p).mul aux_sym_2752
    have aux_sym_5555 := (aux_sym_8602.pow p).mul aux_sym_9197
    rw [smul_eq_mul, ← mul_add] at aux_sym_5336
    rw [smul_eq_mul, ← mul_add, add_comm e₂] at aux_sym_5555
    exact aux_sym_5336.add aux_sym_5555
  · rw [eval₂_mul, WittVector.mul_coeff_zero, hg1, h_step_23650, map_mul, map_mul]
  · rw [eval₂_mul, coeff_lem_2, hg1, h_step_23650, hg2, h_step_269]
    simp only [map_mul, map_add, map_pow, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow,
      Fin.sum_univ_three]
    ring
  · have hz (q : MvPolynomial (Fin 3) K) : pderiv j (q ^ p) = 0 := by
      simp [Derivation.leibniz_pow]
    have aux_sym_5406 (x : MvPolynomial (Fin 3) K) : x ^ p = x ^ (p - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    rw [map_mul (map wittRingHomPrimeDef)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hz, hg3, h_step_18574, mul_zero, add_zero,
      add_pow_char]
    simp only [aux_sym_5406]
    ring

private theorem AuxNs967.pow {e : ℕ} {g : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : AuxNs967 p K a e g) (n : ℕ) : AuxNs967 p K a (n * e) (g ^ n) := by
  induction n with
  | zero => simpa using of_witt_lem_31 (p := p) (K := K) (a := a) 1
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hg

private theorem finsupp_of_witt_lem (m : Fin 3 →₀ ℕ) (c : WittVector p K) :
    AuxNs967 p K a (Finsupp.weight (aux_sym_9140 a) m) (monomial m c) := by
  have h : (monomial m c : MvPolynomial (Fin 3) (WittVector p K)) =
      C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  have hw : Finsupp.weight (aux_sym_9140 a) m =
      0 + (m 0 * aux_sym_9140 a 0 + m 1 * aux_sym_9140 a 1 + m 2 * aux_sym_9140 a 2) := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three]
  rw [h, hw]
  exact (of_witt_lem_31 c).mul ((((aux_lem_784 0).pow _).mul ((aux_lem_784 1).pow _)).mul
    ((aux_lem_784 2).pow _))

theorem witt_mvpoly_exists_of_prime_lem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    {a e : ℕ} {f : MvPolynomial (Fin 3) (WittVector p K)}
    (hf : f.IsWeightedHomogeneous (aux_sym_9140 a) e) :
    ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (aux_sym_9140 a) (p * e) ∧
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyDef_11 p K) f).coeff 0 =
        aux_decl_236 K (MvPolynomial.map wittRingHomPrimeDef f) ∧
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyDef_11 p K) f).coeff 1 =
        ∑ j, aux_decl_236 K (MvPolynomial.pderiv j (MvPolynomial.map wittRingHomPrimeDef f) ^ p) *
          MvPolynomial.X (j, 1) + aux_decl_236 K C0 ∧
      ∀ j, MvPolynomial.pderiv j C0 =
        MvPolynomial.pderiv j (MvPolynomial.map wittRingHomPrimeDef f) ^ p * MvPolynomial.X j ^ (p - 1) -
          MvPolynomial.map wittRingHomPrimeDef f ^ (p - 1) *
            MvPolynomial.pderiv j (MvPolynomial.map wittRingHomPrimeDef f) := by
  have key : AuxNs967 p K a e f := by
    rw [f.as_sum]
    refine Finset.sum_induction _ _ (fun _ _ => AuxNs967.add) (aux_lem_20334 e) ?_
    intro m hm
    simpa [hf (mem_support_iff.mp hm)] using finsupp_of_witt_lem (a := a) m (f.coeff m)
  obtain ⟨-, C0, h0, h1, h2, h3⟩ := key
  exact ⟨C0, h0, h1, h2, h3⟩

end aux_sym_4781.AuxNs6255

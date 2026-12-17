module
public import Proofs.MvPolynomial.MvpolyPolyFinrankEq
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs523

section Bounded
variable {σ : Type}

theorem aux_lem_27466 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 h hP

theorem mvpoly_lem_83 (g : ℕ) : aux_sym_388 g (0 : MvPolynomial σ ℤ) := (aux_lem_31905 σ σ g g 0 0).2.1

theorem mvpoly_lem_226 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) := (aux_lem_31905 σ σ 0 0 0 0).2.2.1 i

theorem mvpoly_lem_66 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : aux_sym_388 g (C m : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ g g 0 0).2.2.2.1 m hm

theorem aux_lem_8754 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) :
    aux_sym_388 (g + g') (P * Q) := (aux_lem_31905 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem aux_lem_9332 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (k : ℕ) : aux_sym_388 (k * g) (P ^ k) :=
  (aux_lem_31905 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem det_of_mvpoly_matrix_lem_9 {τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ} (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, aux_sym_388 g (M i j)) : aux_sym_388 (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (aux_lem_31905 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem of_mvpoly_option_lem_9 {g : ℕ} (R : MvPolynomial (Option σ) ℤ)
    (h : AuxNs4315 g (optionEquivLeft ℤ σ R)) : aux_sym_388 (2 * g + 1) R :=
  (aux_lem_31905 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 R h

theorem aeval_eval_eq_of_mvpoly_lem_73 {K : Type} [CommRing K] (y : σ → K) (x : K) (R : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim x y) R = (optionEquivLeft ℤ σ R).eval₂ (aeval (R := ℤ) y).toRingHom x := by
  induction R using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem of_mvpoly_poly_lem_77 {K : Type} [CommRing K] {g : ℕ} (y : σ → K)
    (q : Polynomial (MvPolynomial σ ℤ)) (hq : q.Monic) (hb : AuxNs4315 g q) {x : K}
    (hx : q.eval₂ (aeval (R := ℤ) y).toRingHom x = 0) : aux_sym_9536 (2 * g + 1) y x :=
  ⟨(optionEquivLeft ℤ σ).symm q, by simpa using hq.ne_zero,
    of_mvpoly_option_lem_9 _ (by simpa using hb), by rw [aeval_eval_eq_of_mvpoly_lem_73, AlgEquiv.apply_symm_apply]; exact hx⟩

theorem aux_lem_3156 {K : Type} [CommRing K] {y : σ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : aux_sym_9536 a y x) : aux_sym_9536 b y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, aux_lem_27466 h hb, he⟩

end Bounded

theorem aux_sym_5979 {R : Type} [Semiring R] (f h : Polynomial R) (m n : ℕ) (i j : Fin (m + n)) :
    Polynomial.sylvester f h m n i j = 0 ∨ (∃ k, Polynomial.sylvester f h m n i j = f.coeff k) ∨
      ∃ k, Polynomial.sylvester f h m n i j = h.coeff k := by
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inl rfl
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inl rfl

end AuxNs523

open AuxNs523

variable {E : AuxNs1828} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace AuxNs400
variable (M : AuxNs400 g w)

theorem aux_lem_8658 : aux_sym_388 (8 * g ^ 2) M.aux_sym_8326 := by
  classical
  have hn : M.minimal.natDegree ≤ g := M.size.2.2.2.2.2.1.1
  have hc : ∀ k, aux_sym_388 g (M.minimal.coeff k) := M.size.2.2.2.2.2.1.2
  have hentry : ∀ i j, aux_sym_388 (2 * g) (Polynomial.sylvester M.minimal (Polynomial.derivative M.minimal)
      M.minimal.natDegree (M.minimal.natDegree - 1) i j) := by
    intro i j
    rcases aux_sym_5979 M.minimal (Polynomial.derivative M.minimal) _ _ i j with h | ⟨k, h⟩ | ⟨k, h⟩ <;> rw [h]
    · exact mvpoly_lem_83 _
    · exact aux_lem_27466 (by omega) (hc k)
    · rw [Polynomial.coeff_derivative]
      by_cases hk : k + 1 ≤ M.minimal.natDegree
      · have hcast : ((k : MvPolynomial (Fin M.dim) ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by
          rw [map_natCast, Nat.cast_succ]
        rw [hcast, two_mul]
        refine aux_lem_8754 (hc _) (mvpoly_lem_66 _ ?_)
        rw [Int.natAbs_natCast]
        exact (hk.trans hn).trans Nat.lt_two_pow_self.le
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        exact mvpoly_lem_83 _
  have aux_sym_6395 := det_of_mvpoly_matrix_lem_9 _ hentry
  rw [Fintype.card_fin] at aux_sym_6395
  refine aux_lem_27466 ?_ aux_sym_6395
  calc (M.minimal.natDegree + (M.minimal.natDegree - 1)) * (2 * g + (M.minimal.natDegree + (M.minimal.natDegree - 1)))
      ≤ (2 * g) * (2 * g + 2 * g) := Nat.mul_le_mul (by omega) (by omega)
    _ = 8 * g ^ 2 := by ring

theorem aux_lem_17783 : aux_sym_9536 (2 * g + 1) M.auxDef_4476 M.aevalDef_3 :=
  of_mvpoly_poly_lem_77 _ M.minimal M.poly_fld_13 M.size.2.2.2.2.2.1
    ((M.aeval_eval_iff_of_mvpoly_lem_3 M.minimal M.prim).mp ((M.mvpoly_poly_fld _).mpr dvd_rfl))

theorem aux_lem_17988 (l : ι) : aux_sym_9536 (2 * g + 1) M.auxDef_4476 ((M.lead : E.K) * w l) := by
  refine of_mvpoly_poly_lem_77 _ (M.eqn l) (M.poly_fld_4 l) (M.size.2.2.2.2.1 l).1 ?_
  have := (M.aeval_eval_iff_of_mvpoly_lem_3 (M.eqn l) _).mp (M.aeval_eval_fld_3 l)
  simpa [nsmul_eq_mul] using this

variable (G : ℕ → ℕ)

theorem aux_lem_18507 (hR : AuxNs32.aux_sym_309 G) {i : ℕ} (hi : i ≤ 2 * g + 1) :
    aux_sym_9536 (G (2 * g + 1)) M.auxDef_4476 (M.aevalDef_3 ^ i) := by
  have hq : AuxNs6360 (2 * g + 1) (fun _ : Unit => M.aevalDef_3) (M.aevalDef_3 ^ i) := by
    refine ⟨X () ^ i, 1, aux_lem_27466 (by simpa using hi) (aux_lem_9332 (mvpoly_lem_226 ()) i), ?_, by simp,
      by simp only [map_one, one_mul, map_pow, aeval_X]⟩
    rw [← C_1]
    exact mvpoly_lem_66 1 Nat.one_le_two_pow
  exact (hR M.auxDef_8051 (2 * g + 1) Unit).1 (fun _ => M.aevalDef_3) _ (fun _ => M.aux_lem_17783) hq

theorem aux_lem_5830 (hA : AuxNs32.AuxNs2804 G) (hG : aux_sym_8606 G) (l : ι) :
    aux_sym_9536 (G (G (G (2 * g + 1)))) M.auxDef_4476 (w l) := by
  have h1 := M.aux_lem_17988 l
  have hlead : aux_sym_9536 (G (2 * g + 1)) M.auxDef_4476 ((M.lead : ℤ) : E.K) :=
    (hA M.auxDef_8051 (2 * g + 1) _ _ h1 h1).2.2.2.2.2 M.lead (by
      rw [Int.natAbs_natCast]; exact (M.size.2.1.trans (by omega)).trans Nat.lt_two_pow_self.le)
  have hinv := (hA M.auxDef_8051 (G (2 * g + 1)) _ _ hlead hlead).2.2.2.1
  have h_step_48525 := aux_lem_3156 ((hG.aux_sym_117 _).le.trans (hG.aux_sym_117 _).le) h1
  have aux_sym_8200 := (hA M.auxDef_8051 (G (G (2 * g + 1))) _ _ hinv h_step_48525).2.1
  have aux_sym_8036 : ((M.lead : ℤ) : E.K) ≠ 0 := by exact_mod_cast M.fld_1134.ne'
  have heq : ((M.lead : ℤ) : E.K)⁻¹ * ((M.lead : E.K) * w l) = w l := by
    rw [Int.cast_natCast] at aux_sym_8036 ⊢; rw [← mul_assoc, inv_mul_cancel₀ aux_sym_8036, one_mul]
  have h2 : aux_sym_9536 (G (G (G (2 * g + 1)))) M.auxDef_4476 (((M.lead : ℤ) : E.K)⁻¹ * ((M.lead : E.K) * w l)) :=
    aux_sym_8200
  rwa [heq] at h2

end AuxNs400
end aux_sym_5167.AuxNs2876

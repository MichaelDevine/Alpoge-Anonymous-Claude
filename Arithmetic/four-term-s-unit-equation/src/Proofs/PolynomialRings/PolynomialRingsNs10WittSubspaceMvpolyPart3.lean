module
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

@[expose] public section

namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
open MvPolynomial

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {e e' : ℕ} (hee : e ≤ e') {P : MvPolynomial σ ℤ} (hP : Bounded2 e P) :
    Bounded2 e' P :=
  ⟨hP.1.trans hee, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hee)⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (hee : e ≤ e')
    (hx : AlgOfSize e y x) : AlgOfSize e' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hee hb, hz⟩

private theorem mvpoly_poly_supp_le_lem_150 {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  classical
  rw [support_X, Finset.sum_singleton, coeff_X]
  norm_num

private theorem abs_le_lem_1902 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : G b ≤ G^[99] b := by
  have hlt : ∀ c, c ≤ G c := fun c => by
    have deriv_coeff_nat_deg_le_lem_6 : c + 2 < (c + 2) ^ (c + 2) := Nat.lt_pow_self (by omega)
    have h_step_hyp_58940 := hG.2 c
    omega
  have hn : ∀ n, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hlt _)
  rw [Function.iterate_succ_apply']
  exact hG.1 (hn 98)

theorem polynomial_rings_le_lem_156 : IsArtinGaloisEqPred990 := by
  classical
  intro G G' hL h_le_hyp_4390 core_arithmetic_eq_lem_21646 g ι F _ _ _ T ρ x hcard hρ hx l
  have hg : 1 ≤ g := (Fintype.card_pos_iff.mpr ⟨l⟩).trans_le hcard
  have hb : ∀ o : Option ι, Bounded2 g
      (o.elim (X l) fun i => if i ∈ T then X i else ρ i : MvPolynomial ι ℤ) := by
    rintro (_ | i)
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 hg (mvpoly_poly_supp_le_lem_150 l)
    · by_cases hi : i ∈ T
      · simpa [hi] using witt_subspace_prop_of_mvpoly_poly_lem_190 hg (mvpoly_poly_supp_le_lem_150 i)
      · simpa [hi] using hρ i hi
  have key := h_le_hyp_4390 ι F T ρ x (X l) (G g) hx (core_arithmetic_eq_lem_21646 g ι _ hcard hb)
  rw [aeval_X] at key
  exact artin_galois_prop_lem_3028 ((abs_le_lem_1902 hL.1 g).trans (hL.2 g)) key

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10

module
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

@[expose] public section

namespace Arithmetic2.V.EffectiveForm
open MvPolynomial

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem mvpoly_poly_inj_le_lem_8 {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    Bounded2 g (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le.trans hg, ?_⟩
  classical
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

namespace PolynomialRingsNs10

private theorem polynomial_rings_le_lem_1000 {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G b ≤ G' b := by
  have hle : ∀ c, c ≤ G c := fun c =>
    (Nat.le_add_right c 2).trans ((Nat.le_self_pow (by omega) _).trans (h.1.2 c))
  exact (h.1.1.monotone_iterate_of_le_map (hle b) (by norm_num : 1 ≤ 99)).trans (h.2 b)

theorem polynomial_rings_le_lem_156 : IsArtinGaloisEqPred990 := by
  classical
  intro G G' hG h_le_hyp_4390 core_arithmetic_eq_lem_21646 g ι F _ _ _ T ρ x hcard hρ hx l
  have hg : 1 ≤ g := (Fintype.card_pos_iff.2 ⟨l⟩).trans_le hcard
  have hf : ∀ o : Option ι,
      Bounded2 g ((fun o : Option ι => o.elim (X l) fun i => if i ∈ T then X i else ρ i) o) := by
    rintro (_ | i)
    · exact mvpoly_poly_inj_le_lem_8 hg l
    · dsimp only [Option.elim]
      split_ifs with hi
      · exact mvpoly_poly_inj_le_lem_8 hg i
      · exact hρ i hi
  have h := h_le_hyp_4390 ι F T ρ x (X l) (G g) hx (core_arithmetic_eq_lem_21646 g ι _ hcard hf)
  rw [aeval_X] at h
  exact artin_galois_prop_lem_3028 (polynomial_rings_le_lem_1000 hG g) h

end PolynomialRingsNs10
end Arithmetic2.V.EffectiveForm

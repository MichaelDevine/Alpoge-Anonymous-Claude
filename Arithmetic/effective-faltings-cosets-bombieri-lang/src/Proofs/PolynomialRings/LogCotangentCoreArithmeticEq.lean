module
public import Proofs.PolynomialRings.PolynomialRingsNs1744PolynomialRings992
public import Proofs.SchemesCurves.PolynomialRingsNs1744ThickeningSchemesCurves130

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial TrivSqZeroExt

theorem core_arithmetic_eq_lem_5376 : PolynomialRingsNs1744 := by
  intro k _ r ι ρ T o e h0
  refine ⟨PolynomialRingsNs1744.polynomial_rings_eq_lem_1612 T h0, ?_⟩
  have hex : ∀ b, ∃ c : Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k, T.IsChart b →
      ∀ (R : Type) [CommRing R] [Algebra k R] (x y : Fin (r + 1) → R) (P Q : T.ArtinGaloisNs1088 (DualNumber R)),
        T.ArtinGaloisNs1958 P b (fun l => inl (x l) + inr (y l)) → T.ArtinGaloisNs1958 Q b (fun l => inl (x l)) →
        T.ArtinGaloisNs1958 (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (∑ l, aeval x (c a l) * y l) := by
    intro b
    by_cases hb : T.IsChart b
    · obtain ⟨c, hc⟩ := PolynomialRingsNs1744.polynomial_rings_exists_lem_268 T h0 hb
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose c₀ hc₀ using hex
  let N : ℕ := Finset.univ.sup fun t : Fin (r + 1) × Fin (r + 1) × Fin (r + 1) => (c₀ t.1 t.2.1 t.2.2).totalDegree
  have hN : ∀ b a l, (c₀ b a l).totalDegree ≤ N := fun b a l =>
    Finset.le_sup (f := fun t : Fin (r + 1) × Fin (r + 1) × Fin (r + 1) => (c₀ t.1 t.2.1 t.2.2).totalDegree)
      (Finset.mem_univ (b, a, l))
  choose C h_step_hyp_63366 h_step_hyp_23280 using fun a b l : Fin (r + 1) => mvpoly_poly_eq_lem_2184 (c₀ b a l) b N (hN b a l)
  refine ⟨N + 1, fun a b l => X b * C a b l - if l = b then ∑ j, X j * C a b j else 0, ?_, ?_, ?_⟩
  · intro a b l
    refine IsHomogeneous.sub ?_ ?_
    · simpa [add_comm] using (isHomogeneous_X k b).mul (h_step_hyp_63366 a b l)
    · split_ifs
      · exact IsHomogeneous.sum _ _ _ fun j _ => by simpa [add_comm] using (isHomogeneous_X k j).mul (h_step_hyp_63366 a b j)
      · exact isHomogeneous_zero _ _ _
  · intro a b
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      sub_eq_zero, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro R _ _ b x y P Q hP hQ
    by_cases hb : T.IsChart b
    swap
    · exact PolynomialRingsNs1744.matrix_linear_prop_lem_592 T hP hb _ _ _
    have hxb : x b = 1 := by simpa using congrArg TrivSqZeroExt.fst (T.matrix_linear_iff_lem_538 hQ).1
    have hyb : y b = 0 := by simpa using congrArg TrivSqZeroExt.snd (T.matrix_linear_iff_lem_538 hP).1
    refine PolynomialRingsNs1744.tensor_liouville_eq_lem_584 T (hc₀ b hb R x y P Q hP hQ) (funext fun a => ?_)
    have h : ∀ l, aeval x (X b * C a b l - if l = b then ∑ j, X j * C a b j else 0) * y l =
        aeval x (c₀ b a l) * y l := by
      intro l
      by_cases hl : l = b
      · subst hl; simp [hyb]
      · simp [hl, hxb, h_step_hyp_23280 a b l R x hxb]
    simp only [h]

end Corollaries.LogCotangent

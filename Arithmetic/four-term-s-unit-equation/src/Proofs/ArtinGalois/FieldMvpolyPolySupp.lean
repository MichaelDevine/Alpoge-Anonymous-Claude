import Proofs.AbelianHeights.FieldFinPlaceLog

noncomputable section

namespace Arithmetic2.LevelSeven.Field

open Classical MvPolynomial Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven.ExplicitInequalities IntermediateField NumberField Height Module
open IsDedekindDomain ArtinGaloisNs780

namespace ArtinGaloisNs676

variable {E M : Type} [Field E] [Field M] (i : E →+* M)

theorem mvpoly_poly_supp_mem_lem_66 (P : MvPolynomial (Fin 2) E) : (map i P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset i P)

theorem matrix_eq_lem_1210 (f : Polynomial ℤ) : map i (up f E) = up f M := by
  unfold up
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp [Polynomial.aeval_monomial]

theorem artin_galois_eq_lem_5788 (r : Polynomial E) :
    map i (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) E) r) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) M) (r.map i) := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, Polynomial.map_add]
  | monomial k a => simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]

theorem polynomial_rings_eq_lem_5162 (c : Fin 4 → Fin 3 → ℤ) (j : Fin 4) :
    map i (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 (X 0) (X 1) j : MvPolynomial (Fin 2) E) = matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 (X 0) (X 1) j := by
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16]

theorem convex_measure_exists_lem_294 (n : ℕ) (Q : E → Prop) (Q' : M → Prop) (hQ : ∀ q, Q q → Q' (i q))
    {P : MvPolynomial (Fin 2) E} (h : ConvexMeasureSitesNs2 n E Q P) : ConvexMeasureSitesNs2 n M Q' (map i P) :=
  ⟨(mvpoly_poly_supp_mem_lem_66 i P).trans h.1, fun m => by rw [coeff_map]; exact hQ _ (h.2 m)⟩

theorem artin_galois_prop_of_mvpoly_poly_lem_358 (n : ℕ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) E) (Q : E → Prop)
    (Q' : M → Prop) (hQ : ∀ q, Q q → Q' (i q)) (P : MvPolynomial (Fin 2) E)
    (h : Arithmetic2.LevelSeven.Field.absDef_86 n f Φ Q P) :
    Arithmetic2.LevelSeven.Field.absDef_86 n f (map i Φ) Q' (map i P) := by
  obtain ⟨h0, r, hr, hd⟩ := h
  refine ⟨convex_measure_exists_lem_294 i n Q Q' hQ h0, fun j => (r j).map i, fun j => ?_, ?_⟩
  · rw [← artin_galois_eq_lem_5788]; exact convex_measure_exists_lem_294 i n Q Q' hQ (hr j)
  · have := map_dvd (MvPolynomial.map i) hd
    simpa only [map_add, map_sum, map_mul, map_pow, artin_galois_eq_lem_5788, matrix_eq_lem_1210] using this

end ArtinGaloisNs676

theorem ArtinGaloisNs676 : CombinatoricsGraphNs26 := by
  intro n c f E M _ _ i Φ Q Q' hQ hc
  obtain ⟨π, g, h, A, U, r, schemesCurvesDef_258, hW, hE, hA, hU, IsPolyCoeffNatDegLePred6, h_step_hyp_18768, hr, h1, h2, h3, h4⟩ := hc
  refine ⟨map i π, map i g, map i h, map i A, map i U, r.map i,
    fun a b d => map i (schemesCurvesDef_258 a b d), ?_⟩
  have submodule_eq_lem_196 := ArtinGaloisNs676.artin_galois_prop_of_mvpoly_poly_lem_358 i n f Φ Q Q' hQ
  refine ⟨?_, fun a b d => submodule_eq_lem_196 _ (hE a b d), ArtinGaloisNs676.convex_measure_exists_lem_294 i n Q Q' hQ hA,
    ArtinGaloisNs676.convex_measure_exists_lem_294 i n Q Q' hQ hU,
    lt_of_le_of_lt (Nat.add_le_add_right (ArtinGaloisNs676.mvpoly_poly_supp_mem_lem_66 i A) _) IsPolyCoeffNatDegLePred6, h_step_hyp_18768.map i, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> exact submodule_eq_lem_196 _ (hW _ (by simp))
  · rw [← ArtinGaloisNs676.artin_galois_eq_lem_5788]; exact ArtinGaloisNs676.convex_measure_exists_lem_294 i n Q Q' hQ hr
  · simpa only [map_sub, map_mul, ArtinGaloisNs676.artin_galois_eq_lem_5788] using map_dvd (map i) h1
  · simpa only [map_sub, map_mul, map_pow, ArtinGaloisNs676.matrix_eq_lem_1210] using map_dvd (map i) h2
  · simpa only [map_sub, map_mul, map_pow, map_sum, ArtinGaloisNs676.matrix_eq_lem_1210] using map_dvd (map i) h3
  · intro j a
    obtain ⟨h_step_hyp_50878, h_step_hyp_2602⟩ := h4 j a
    refine ⟨fun ha => ⟨?_, ?_⟩, ?_⟩
    · simpa only [map_sub, map_mul, map_pow, ArtinGaloisNs676.matrix_eq_lem_1210, ArtinGaloisNs676.polynomial_rings_eq_lem_5162]
        using map_dvd (map i) (h_step_hyp_50878 ha).1
    · simpa only [map_sub, map_mul, map_pow, map_add, ArtinGaloisNs676.matrix_eq_lem_1210, ArtinGaloisNs676.polynomial_rings_eq_lem_5162]
        using map_dvd (map i) (h_step_hyp_50878 ha).2
    · simpa only [map_sub, map_mul, map_pow, ArtinGaloisNs676.matrix_eq_lem_1210] using map_dvd (map i) h_step_hyp_2602

end Arithmetic2.LevelSeven.Field

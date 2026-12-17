import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace100

noncomputable section

namespace aux_sym_5167.aux_sym_6426.Field

open Classical MvPolynomial aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426.AuxNs3439 IntermediateField NumberField Height Module
open IsDedekindDomain AuxNs1900

namespace AuxNs1656

variable {E M : Type} [Field E] [Field M] (i : E →+* M)

theorem aux_lem_17285 (P : MvPolynomial (Fin 2) E) : (map i P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset i P)

theorem aux_eq_lem_6579 (f : Polynomial ℤ) : map i (up f E) = up f M := by
  unfold up
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp [Polynomial.aeval_monomial]

theorem aeval_lem_43 (r : Polynomial E) :
    map i (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) E) r) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) M) (r.map i) := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, Polynomial.map_add]
  | monomial k a => simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]

theorem aux_eq_lem_11487 (c : Fin 4 → Fin 3 → ℤ) (j : Fin 4) :
    map i (aux_sym_378 c 1 (X 0) (X 1) j : MvPolynomial (Fin 2) E) = aux_sym_378 c 1 (X 0) (X 1) j := by
  simp [aux_sym_378]

theorem aux_lem_17604 (n : ℕ) (Q : E → Prop) (Q' : M → Prop) (hQ : ∀ q, Q q → Q' (i q))
    {P : MvPolynomial (Fin 2) E} (h : AuxNs149 n E Q P) : AuxNs149 n M Q' (map i P) :=
  ⟨(aux_lem_17285 i P).trans h.1, fun m => by rw [coeff_map]; exact hQ _ (h.2 m)⟩

theorem of_mvpoly_poly_lem_94 (n : ℕ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) E) (Q : E → Prop)
    (Q' : M → Prop) (hQ : ∀ q, Q q → Q' (i q)) (P : MvPolynomial (Fin 2) E)
    (h : aux_sym_5167.aux_sym_6426.Field.auxDef_1902 n f Φ Q P) :
    aux_sym_5167.aux_sym_6426.Field.auxDef_1902 n f (map i Φ) Q' (map i P) := by
  obtain ⟨h0, r, hr, hd⟩ := h
  refine ⟨aux_lem_17604 i n Q Q' hQ h0, fun j => (r j).map i, fun j => ?_, ?_⟩
  · rw [← aeval_lem_43]; exact aux_lem_17604 i n Q Q' hQ (hr j)
  · have := map_dvd (MvPolynomial.map i) hd
    simpa only [map_add, map_sum, map_mul, map_pow, aeval_lem_43, aux_eq_lem_6579] using this

end AuxNs1656

theorem AuxNs1656 : AuxNs339 := by
  intro n c f E M _ _ i Φ Q Q' hQ hc
  obtain ⟨π, g, h, A, U, r, aux_sym_3363, hW, hE, hA, hU, aux_sym_8921, h_step_16576, hr, h1, h2, h3, h4⟩ := hc
  refine ⟨map i π, map i g, map i h, map i A, map i U, r.map i,
    fun a b d => map i (aux_sym_3363 a b d), ?_⟩
  have aux_sym_4542 := AuxNs1656.of_mvpoly_poly_lem_94 i n f Φ Q Q' hQ
  refine ⟨?_, fun a b d => aux_sym_4542 _ (hE a b d), AuxNs1656.aux_lem_17604 i n Q Q' hQ hA,
    AuxNs1656.aux_lem_17604 i n Q Q' hQ hU,
    lt_of_le_of_lt (Nat.add_le_add_right (AuxNs1656.aux_lem_17285 i A) _) aux_sym_8921, h_step_16576.map i, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> exact aux_sym_4542 _ (hW _ (by simp))
  · rw [← AuxNs1656.aeval_lem_43]; exact AuxNs1656.aux_lem_17604 i n Q Q' hQ hr
  · simpa only [map_sub, map_mul, AuxNs1656.aeval_lem_43] using map_dvd (map i) h1
  · simpa only [map_sub, map_mul, map_pow, AuxNs1656.aux_eq_lem_6579] using map_dvd (map i) h2
  · simpa only [map_sub, map_mul, map_pow, map_sum, AuxNs1656.aux_eq_lem_6579] using map_dvd (map i) h3
  · intro j a
    obtain ⟨h_step_45048, h_step_2250⟩ := h4 j a
    refine ⟨fun ha => ⟨?_, ?_⟩, ?_⟩
    · simpa only [map_sub, map_mul, map_pow, AuxNs1656.aux_eq_lem_6579, AuxNs1656.aux_eq_lem_11487]
        using map_dvd (map i) (h_step_45048 ha).1
    · simpa only [map_sub, map_mul, map_pow, map_add, AuxNs1656.aux_eq_lem_6579, AuxNs1656.aux_eq_lem_11487]
        using map_dvd (map i) (h_step_45048 ha).2
    · simpa only [map_sub, map_mul, map_pow, AuxNs1656.aux_eq_lem_6579] using map_dvd (map i) h_step_2250

end aux_sym_5167.aux_sym_6426.Field

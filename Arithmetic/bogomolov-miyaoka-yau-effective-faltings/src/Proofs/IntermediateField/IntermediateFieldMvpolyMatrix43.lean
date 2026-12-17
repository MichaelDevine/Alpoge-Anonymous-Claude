import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation21
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation4

namespace aux_sym_5167.AuxNs2369
open aux_sym_7962 AuxNs5932 MvPolynomial IntermediateField

def auxDef_12600 : Prop := ∀ G : MvPolynomial (Fin 2) aux_sym_4014, auxDef_9401 G ↔ Irreducible G ∧
  ∃ (C : AuxNs2369 aux_sym_4014) (x y : C.field), Transcendental aux_sym_4014 x ∧ aux_sym_4014⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.aux_sym_2928

theorem aux_iff_lem_345 {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] (g : ℕ) : AuxNs5932.AuxNs3968 Ω g ↔ aux_sym_6463.V.AuxNs3968 aux_sym_4014 Ω g :=
  exists_congr fun _ => forall₂_congr fun D _ => by
    rw [show Submodule.span aux_sym_4014 {f : Ω | ∀ v : aux_sym_9762 Ω, v.1 f ≤ WithZero.exp (D v)} = aux_sym_6463.V.aux_sym_2217 (k := aux_sym_4014) D from
      (aux_sym_6463.V.aux_sym_2217 (k := aux_sym_4014) D).span_eq]
    rfl

theorem of_mvpoly_aeval_lem {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] {G : MvPolynomial (Fin 2) aux_sym_4014} {x y : Ω} (ne : G ≠ 0)
    (tr : Transcendental aux_sym_4014 x) (top : aux_sym_4014⟮x, y⟯ = ⊤) (zero : aeval ![x, y] G = 0) : auxDef_145 aux_sym_4014 Ω := by
  have alg : IsAlgebraic aux_sym_4014⟮x⟯ y := by
    by_contra h
    have one : AlgebraicIndependent aux_sym_4014 ![x] := algebraicIndependent_iff_transcendental.2 tr
    have h' : Transcendental (Algebra.adjoin aux_sym_4014 (Set.range ![x])) y := by
      rw [← transcendental_adjoin_iff, Matrix.range_cons_empty]
      exact h
    have two := (one.option_iff_transcendental y).2 h'
    have three : AlgebraicIndependent aux_sym_4014 ![x, y] := by
      convert two.comp ![some 0, none] (by decide) using 1
      ext i
      fin_cases i <;> rfl
    exact ne (algebraicIndependent_iff.1 three G zero)
  have := adjoin.finiteDimensional alg.isIntegral
  have e : aux_sym_4014⟮x⟯⟮y⟯ = ⊤ := restrictScalars_injective aux_sym_4014 (by rw [adjoin_simple_adjoin_simple, top]; rfl)
  exact ⟨x, tr, ((equivOfEq e).trans topEquiv).toLinearEquiv.finiteDimensional⟩

theorem aux_lem_8699 (T : aux_sym_8946) : auxDef_12600 := fun G => and_congr_right fun aux_sym_4779 => by
  constructor
  · rintro ⟨Ω, _, _, x, y, g, tr, top, zero, two, gen⟩
    have fn : auxDef_3164 aux_sym_4014 Ω := ⟨of_mvpoly_aeval_lem aux_sym_4779.ne_zero tr top zero, fun a ha =>
      minpoly.mem_range_of_degree_eq_one aux_sym_4014 a
        (IsAlgClosed.degree_eq_one_of_irreducible aux_sym_4014 (minpoly.irreducible ha.isIntegral))⟩
    obtain ⟨C, ⟨e⟩⟩ := T.aux_sym_1451 aux_sym_4014 Ω fn
    have h := (T.transport aux_sym_4014 _ _ e.symm _).1 (T.aux_sym_4681 aux_sym_4014 C).2.2.1
    have := aux_lem_4663 h
    refine ⟨C, e.symm x, e.symm y, fun a => tr (by simpa using a.algHom (e : _ →ₐ[aux_sym_4014] Ω)), ?_, e.injective ?_,
      two.trans (((aux_iff_lem_345 g).1 gen).eq.trans (aux_eq_lem_16449 T.standard h)).le⟩
    · have := congrArg (IntermediateField.map (e.symm : Ω →ₐ[aux_sym_4014] C.field)) top
      rw [adjoin_map, Set.image_pair, ← AlgHom.fieldRange_eq_map] at this
      exact this.trans (AlgHom.fieldRange_eq_top.2 e.symm.surjective)
    · have : (e : _ →ₐ[aux_sym_4014] Ω).comp (aeval ![e.symm x, e.symm y]) = aeval ![x, y] := by
        ext i
        fin_cases i <;> simp
      exact ((AlgHom.congr_fun this G).trans zero).trans (map_zero e).symm
  · rintro ⟨C, x, y, tr, top, zero, two⟩
    have h := (T.aux_sym_4681 aux_sym_4014 C).2.2.1
    have := aux_lem_4663 h
    exact ⟨_, _, _, x, y, _, tr, top, zero, two, (aux_iff_lem_345 _).2 (aux_eq_lem_16449 T.standard h ▸ aux_sym_6463.V.aux_lem_13607)⟩

end aux_sym_5167.AuxNs2369

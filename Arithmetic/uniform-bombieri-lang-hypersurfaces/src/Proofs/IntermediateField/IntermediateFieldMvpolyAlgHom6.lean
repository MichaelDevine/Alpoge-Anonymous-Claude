import Proofs.IntermediateField.IntermediateFieldMvpolyComplex
import Proofs.MvPolynomial.MvpolyAlgHomComplex2

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459

namespace IntermediateFieldMvpolyNs4

theorem intermediate_field_lem_17 (k F : Type) [Field k] [CharZero k] [Field F] [CharZero F]
    [Algebra k F] [FiniteDimensional k F] (hk : (⊤ : IntermediateField ℚ k).FG) :
    (⊤ : IntermediateField ℚ F).FG := by
  rw [IntermediateField.fg_top_iff] at hk ⊢
  exact Algebra.EssFiniteType.comp ℚ k F

theorem AuxNs423.mono {N : ℕ} {S T : Set (AuxStruct22 N)} (hST : S ⊆ T) {L : ℝ} {p q : AuxStruct22 N}
    (h : AuxNs423 S L p q) : AuxNs423 T L p q := by
  induction h with
  | refl p c hc => exact AuxNs423.refl p c hc
  | step L p X a c hX h_step_20085 ha hc _ ih =>
    exact AuxNs423.step L p X a c hX (fun z hz => hST (h_step_20085 z hz)) ha hc ih

end IntermediateFieldMvpolyNs4

open MvpolyAlgHomNs IntermediateFieldMvpolyNs4

theorem aux_lem_1530 : auxDef_4196 := by
  intro h_step_27164 hC hHG k _ _ _ N G hk h_step_52989 hG F _ _ _
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨V, hM, n, Q, hn, aux_sym_6778, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ V.ideal) := by
    intro g e hg
    have h := (hQ g e hg).1
    rwa [eq_of_mvpoly_lem_112] at h
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have h_step_8321 : ∀ g ∈ G, map (algebraMap k F) g ∈ V.ideal := by
    intro g hg
    obtain ⟨e, he⟩ := h_step_52989 g hg
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact hQP hx g hg
  have h_step_55487 : NoEntireCurve2 {y : AuxStruct22 (V.M + 1) | V.aux_decl_954 y} := by
    intro f hf h_step_6581
    refine hG f hf fun z => ⟨(h_step_6581 z).1, fun g hg => ?_⟩
    have h := (h_step_6581 z).2 _ (h_step_8321 g hg)
    rwa [aeval_map_algebraMap] at h
  have h_step_13020 := hHG F V n hn aux_sym_6778 h_step_55487
  have hF : (⊤ : IntermediateField ℚ F).FG := intermediate_field_lem_17 k F hk
  obtain ⟨G', e, h_step_8612, h_step_24982, hfin⟩ := h_step_27164 F V n hn hF h_step_13020
  have h_step_30417 := hfin F (IntermediateField.fg_top F F)
  have aux_sym_6647 : {x ∈ Q | aeval x.rep G' = 0}.Infinite := by
    intro hfz
    refine (hQ G' e h_step_8612).2.2 ((hfz.union h_step_30417).subset fun x hx => ?_)
    by_cases h : aeval x.rep G' = 0
    · exact Or.inl ⟨hx, h⟩
    · refine Or.inr ⟨of_mvpoly_aeval_lem_2 V x.rep_nonzero fun g e' hg hgV => ?_, h⟩
      exact (key g e' hg).2 hgV x hx
  exact h_step_24982 ((key G' e h_step_8612).1 ((hQ G' e h_step_8612).2.1 aux_sym_6647))

theorem aux_lem_12567 : auxDef_10975 := by
  intro h_step_27164 hC h_step_11737 k _ _ _ N G H hk h_step_52989 hG F _ _ _
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨V, hM, n, Q, hn, aux_sym_6778, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ V.ideal) := by
    intro g e hg
    have h := (hQ g e hg).1
    rwa [eq_of_mvpoly_lem_112] at h
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have h_step_8321 : ∀ g ∈ G, map (algebraMap k F) g ∈ V.ideal := by
    intro g hg
    obtain ⟨e, he⟩ := h_step_52989 g (Or.inl hg)
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact (hQP hx).1 g hg
  obtain ⟨x₀, hx₀⟩ := (hQ 0 0 (isHomogeneous_zero _ _ _)).2.2.nonempty
  obtain ⟨h, hH, h_step_42956⟩ := (hQP hx₀).2
  obtain ⟨e, he⟩ := h_step_52989 h (Or.inr hH)
  have h_step_12512 : map (algebraMap k F) h ∉ V.ideal := fun hm => h_step_42956 (by
    rw [← aeval_map_algebraMap F]
    exact (key _ e (he.map _)).2 hm x₀ hx₀)
  have hsub : {y : AuxStruct22 (V.M + 1) | V.aux_decl_954 y} ⊆ {y | y ≠ 0 ∧ ∀ g ∈ G, aeval y g = 0} := by
    intro y hy
    refine ⟨hy.1, fun g hg => ?_⟩
    have h := hy.2 _ (h_step_8321 g hg)
    rwa [aeval_map_algebraMap] at h
  have aux_sym_3024 : HyperbolicModuloInternal {y : AuxStruct22 (V.M + 1) | V.aux_decl_954 y}
      {y | aeval y (map (algebraMap k F) h) = 0} := by
    intro p hp q hq hch
    rcases hG p (hsub hp) q (hsub hq) fun ε hε => (hch ε hε).imp fun L hL =>
        ⟨hL.1, IntermediateFieldMvpolyNs4.AuxNs423.mono hsub hL.2⟩ with hc | ⟨h_step_3224, h_step_48705⟩
    · exact Or.inl hc
    · refine Or.inr ⟨?_, ?_⟩
      · change aeval p (map (algebraMap k F) h) = 0
        rw [aeval_map_algebraMap]
        exact h_step_3224 h hH
      · change aeval q (map (algebraMap k F) h) = 0
        rw [aeval_map_algebraMap]
        exact h_step_48705 h hH
  have h_step_13020 := h_step_11737 F V n e _ hn aux_sym_6778 (he.map _) h_step_12512 aux_sym_3024
  have hF : (⊤ : IntermediateField ℚ F).FG := intermediate_field_lem_17 k F hk
  obtain ⟨G', e, h_step_8612, h_step_24982, hfin⟩ := h_step_27164 F V n hn hF h_step_13020
  have h_step_30417 := hfin F (IntermediateField.fg_top F F)
  have aux_sym_6647 : {x ∈ Q | aeval x.rep G' = 0}.Infinite := by
    intro hfz
    refine (hQ G' e h_step_8612).2.2 ((hfz.union h_step_30417).subset fun x hx => ?_)
    by_cases h : aeval x.rep G' = 0
    · exact Or.inl ⟨hx, h⟩
    · refine Or.inr ⟨of_mvpoly_aeval_lem_2 V x.rep_nonzero fun g e' hg hgV => ?_, h⟩
      exact (key g e' hg).2 hgV x hx
  exact h_step_24982 ((key G' e h_step_8612).1 ((hQ G' e h_step_8612).2.1 aux_sym_6647))

end aux_sym_5167.AuxNs5459

import Statements.BombieriLangHeights
import Proofs.General.AuxModule140

namespace BombieriLangHeightsProofD

theorem aux_eq_lem_11606 :
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.SearchProcedure = @_root_.aux_sym_5167.V.aux_sym_956.AuxNs44 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.SearchProcedure.val = @_root_.aux_sym_5167.V.aux_sym_956.AuxNs44.val ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Space = @_root_.aux_sym_5167.AuxNs5459.AuxStruct22 ∧
    @BombieriLangHeights.Arithmetic.SearchHeights.zerosOf = @_root_.aux_sym_5167.AuxNs5782.zerosOf_2 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem iff_of_complex_lem_114 {N : ℕ} (S : Set (Fin N → ℂ)) (L : ℝ) (p q : Fin N → ℂ) :
    BombieriLangHeights.Arithmetic.Hyperbolic.Chain S L p q ↔ _root_.aux_sym_5167.AuxNs5459.AuxNs423 S L p q := by
  constructor
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih

theorem iff_of_complex_lem_12 {N : ℕ} (S Δ : Set (Fin N → ℂ)) :
    BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo S Δ ↔ _root_.aux_sym_5167.AuxNs5459.HyperbolicModuloInternal S Δ :=
  ⟨fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (iff_of_complex_lem_114 S L p q).2 hL.2⟩,
    fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (iff_of_complex_lem_114 S L p q).1 hL.2⟩⟩

theorem iff : BombieriLangHeights.ExplicitlyComputed ↔ (type_of% @aux_sym_5167.AuxNs5782.explicitHeightSearch) := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun N w G H θ h1 h2 h3 h4 hm => h N w G H θ h1 h2 h3 h4 ((iff_of_complex_lem_12 _ _).2 hm)⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun N w G H θ h1 h2 h3 h4 hm => h N w G H θ h1 h2 h3 h4 ((iff_of_complex_lem_12 _ _).1 hm)⟩

theorem aux_sym_8590 : BombieriLangHeights.ExplicitlyComputed :=
  iff.2 aux_sym_5167.AuxNs5782.explicitHeightSearch

end BombieriLangHeightsProofD

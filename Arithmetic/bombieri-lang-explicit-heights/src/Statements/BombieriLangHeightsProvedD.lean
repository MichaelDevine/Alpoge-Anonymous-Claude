import Statements.BombieriLangHeights
import Proofs.CoreArithmetic.CoreArithmeticUnitPart102

namespace SchemesCurvesNs396

theorem definitions_rfl_bridge :
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.SearchProcedure = @_root_.Arithmetic2.V.SchemeSetting.SearchProcedure ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.SearchProcedure.val = @_root_.Arithmetic2.V.SchemeSetting.SearchProcedure.val ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Space = @_root_.Arithmetic2.Hyperbolic.Space2 ∧
    @BombieriLangHeights.Arithmetic.SearchHeights.zerosOf = @_root_.Arithmetic2.SearchHeights.zerosOf :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem schemes_curves_iff_lem_220 {N : ℕ} (S : Set (Fin N → ℂ)) (L : ℝ) (p q : Fin N → ℂ) :
    BombieriLangHeights.Arithmetic.Hyperbolic.Chain S L p q ↔ _root_.Arithmetic2.Hyperbolic.Chain2 S L p q := by
  constructor
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih

theorem schemes_curves_iff_lem_32 {N : ℕ} (S Δ : Set (Fin N → ℂ)) :
    BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo S Δ ↔ _root_.Arithmetic2.Hyperbolic.IsPolynomialRingsExistsPred476 S Δ :=
  ⟨fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (schemes_curves_iff_lem_220 S L p q).2 hL.2⟩,
    fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (schemes_curves_iff_lem_220 S L p q).1 hL.2⟩⟩

theorem iff : BombieriLangHeights.ExplicitlyComputed ↔ (type_of% @Arithmetic2.SearchHeights.core_arithmetic_eq_lem_5592) := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun N w G H θ h1 h2 h3 h4 hm => h N w G H θ h1 h2 h3 h4 ((schemes_curves_iff_lem_32 _ _).2 hm)⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun N w G H θ h1 h2 h3 h4 hm => h N w G H θ h1 h2 h3 h4 ((schemes_curves_iff_lem_32 _ _).1 hm)⟩

theorem conjecture_proved_entry : BombieriLangHeights.ExplicitlyComputed :=
  iff.2 Arithmetic2.SearchHeights.core_arithmetic_eq_lem_5592

end SchemesCurvesNs396

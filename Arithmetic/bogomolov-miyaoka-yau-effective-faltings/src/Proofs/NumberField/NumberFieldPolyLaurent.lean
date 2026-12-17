import Proofs.NumberField.NumberFieldPlaceLaurent2
import Proofs.NumberField.NumberFieldLaurentFinrank
import Proofs.Scheme.SchemeIntermediateFieldNumberField21

noncomputable section
namespace aux_sym_5167.AuxNs2369
open aux_sym_7962 Module NumberField IsDedekindDomain Polynomial
open scoped LaurentSeries

section
variable {F : Type} [Field F] [NumberField F]

def Pair.finsetDef_191 (P : Pair F) (S : Finset (HeightOneSpectrum (𝓞 F))) : Prop :=
  ∀ l ∉ S, P.auxDef_2097 (l.valuation F).valuationSubring

def bound (S : Finset (HeightOneSpectrum (𝓞 F))) (a b B : ℝ) : ℝ :=
  a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B

end

def numberFieldFinrankDef_30 (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) (x : C.AuxStruct13)
  j S, finrank ℚ F ≤ r → C.aux_sym_2928 = g → laurentAlgHomDef_15 x j → C.finsetDef_191 S →
    auxDef_7252 g (regularOff_2 j) (bound S (1 + ε) (1 + ε) B)

def numberFieldFinrankDef_27 (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) j I S,
  finrank ℚ F ≤ r → P.C.aux_sym_2928 = g → P.aux_sym_327 = n → laurentAlgHomDef_15 P.x j → P.laurentIdealAlgHomDef j I → P.finsetDef_191 S →
    DivisorHeightLe2 g I (bound S (1 + ε) (1 + ε) B)

def numberFieldFinrankAlgHomDef_2 (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (P : Pair F) j (y : Fin n → P.C.AuxStruct13) (χ : Fin n → regularOff_2 j →ₐ[F] F) S, finrank ℚ F ≤ r →
  P.C.aux_sym_2928 = g → laurentAlgHomDef_15 P.x j → Function.Injective y → (P.Δ : Set P.C.X) = .range (fun i => (y i).aux_decl_415) →
  (∀ i, AuxNs1041 j (y i) (χ i)) → P.finsetDef_191 S → ∃ χ' : Fin n → aux_sym_383 (regularOff_2 j) E →ₐ[E] E, SamePoints2 χ χ' ∧
    ∀ m : ℕ, 0 < m → PolarFormsLe2 m χ' (m * finrank F E * bound S (1 + ε) (1 + ε) B)

def numberFieldPolyFinrankDef_21 (n r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (P : Pair F) u f (α : Fin n → E) S, finrank ℚ F ≤ r → P.polyAevalDef_25 u f →
  f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i)) → P.finsetDef_191 S → diffHeight_2 α / finrank F E ≤ bound S a b B

def auxDef_11699 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ c < (1 : ℝ), ∀ c' B, ¬ numberFieldPolyFinrankDef_21 n 1 c c' B ∧ ¬ numberFieldPolyFinrankDef_21 n n c' c B

def numberFieldDef_12 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ g : ℕ, 0 < g → ∃ P : Pair F, P.C.aux_sym_2928 = g ∧ P.aux_sym_327 = 2) ∧ ∀ P : Pair F, 0 < P.C.aux_sym_2928 → ∃ S, P.finsetDef_191 S

end aux_sym_5167.AuxNs2369

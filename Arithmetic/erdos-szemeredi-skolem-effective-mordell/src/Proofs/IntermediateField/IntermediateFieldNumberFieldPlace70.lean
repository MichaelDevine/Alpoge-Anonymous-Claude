import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace48
import Proofs.Scheme.SchemeNumberFieldKaehler9

noncomputable section
namespace aux_sym_5167.AuxNs2369
open aux_sym_7962 Module IntermediateField NumberField
open scoped LaurentSeries

section
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def auxDef_145 : Prop := ∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K

def auxDef_3164 : Prop := auxDef_145 k K ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x

def aux_decl_512 : Submodule k Ω[K⁄k] := ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O), submoduleDef_49 k O

def aux_sym_7738 : Set (ValuationSubring K) :=
  {O | (∀ c : k, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y - algebraMap k K c) < 1}

end

def laurentAlgHomDef_15 {F : Type} [Field F] {C : AuxNs2369 F} (x : C.AuxStruct13) (j : C.field →ₐ[F] F⸨X⸩) : Prop :=
  (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ aux_sym_5398 x.aux_decl_415

def aux_sym_8238 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : AuxNs2369 F), auxDef_3164 F C.field ∧
  C.aux_sym_4531 = aux_decl_512 F C.field ∧ auxDef_11259 F C.field C.aux_sym_2928 ∧
    ∃ e : C.AuxStruct13 ≃ aux_sym_7738 F C.field, ∀ x, (e x).1.toSubring = aux_sym_5398 x.aux_decl_415

def AuxNs2653 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : AuxNs2369 F),
  (∀ x : C.AuxStruct13, ∃ j, laurentAlgHomDef_15 x j) ∧ (∀ j : C.field →ₐ[F] F⸨X⸩, (∃ t, (j t).order = 1) → ∃ x, laurentAlgHomDef_15 x j) ∧
    ∀ x : C.AuxStruct13, ∃ U : C.X.Opens, (U : Set C.X) = {x.aux_decl_415}ᶜ ∧
      ∀ j, laurentAlgHomDef_15 x j → (regularOff_2 j : Set F⸨X⸩) = j '' aux_decl_58 U

def aux_decl_799 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) (w : FinitePlace F)
  (O : ValuationSubring F), (∀ a, a ∈ O ↔ w a ≤ 1) → (C.schemeDef_3 O ↔ finrankRingHomAlgHomDef C.field C.aux_sym_2928 w.1)

def AuxNs6508 : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K], auxDef_3164 F K →
  ∃ C : AuxNs2369 F, Nonempty (C.field ≃ₐ[F] K)

def numberFieldLaurentFinrankDef_2 (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (C : AuxNs2369 F) (x : C.AuxStruct13) (j : C.field →ₐ[F] F⸨X⸩)
  (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))), finrank ℚ F ≤ r → C.aux_sym_2928 = g → laurentAlgHomDef_15 x j →
  C.finsetDef_191 S → ∀ m : ℕ, 0 < m → numberFieldPlaceLaurentDef_12 m (aux_sym_383 (regularOff_2 j) E) (m * finrank F E *
    ((1 + ε) * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) + B))

end aux_sym_5167.AuxNs2369

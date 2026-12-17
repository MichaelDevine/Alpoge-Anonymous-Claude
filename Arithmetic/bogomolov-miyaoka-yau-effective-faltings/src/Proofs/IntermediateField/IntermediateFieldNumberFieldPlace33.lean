import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace48
import Proofs.Measure.MeasurableMeasureIntegral42
import Proofs.Galois.GaloisIntermediateFieldNumberField19

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.Field
open AuxNs3968 AuxNs3968.AuxNs204
open AuxNs5246 (AuxNs923)
open aux_sym_279 (numberFieldPlaceAlgHomDef_4)

def laurentAlgHomDef_5 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (f : K) : Prop :=
  ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∃ y ∈ P, (j y).order < 0) → f ∈ P

def auxDef_10119 (P : ∀ {k K : Type} [Field k] [Field K] [Algebra k K], ℕ → (K →ₐ[k] k⸨X⸩) → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (g : ℕ) (j : K →ₐ[k] k⸨X⸩), auxDef_11259 k K g →
    (∃ t, (j t).order = 1) → P g j

def AuxNs101 : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (φ : K), Transcendental k φ →
  FiniteDimensional k⟮φ⟯ K → Module.Finite (Algebra.adjoin k {φ}) (integralClosure (Algebra.adjoin k {φ}) K) ∧
    IsDedekindDomain (integralClosure (Algebra.adjoin k {φ}) K) ∧
    (∀ f : K, ∃ c ∈ Algebra.adjoin k {φ}, c ≠ 0 ∧ IsIntegral (Algebra.adjoin k {φ}) (c * f)) ∧
    (∀ m f, f ∈ aux_sym_1962 k φ m ↔ IsIntegral (Algebra.adjoin k {φ}) f ∧ IsIntegral (Algebra.adjoin k {φ⁻¹}) (f / φ ^ m)) ∧
    ∀ f : K, IsIntegral (Algebra.adjoin k {φ}) f → ∀ᶠ m in atTop, f ∈ aux_sym_1962 k φ m

def AuxNs1230 : Prop := auxDef_10119 fun {k K} _ _ _ _ j => (∀ y, y ∈ regularOff_2 j ↔ ∃ f, laurentAlgHomDef_5 j f ∧ j f = y) ∧
  ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∀ y ∈ P, 0 ≤ (j y).order) → ∀ y, 0 ≤ (j y).order → y ∈ P

def auxDef_4268 : Prop := auxDef_10119 fun _ j => ∃ y, laurentAlgHomDef_5 j y ∧ (j y).order < 0

def auxDef_88 : Prop := auxDef_10119 fun g j => AuxNs923 g (regularOff_2 j) ∧ IsIntegrallyClosed (regularOff_2 j) ∧
  ∀ f, ∃ c ≠ 0, laurentAlgHomDef_5 j c ∧ laurentAlgHomDef_5 j (c * f)

def AuxNs360 : Prop := ∀ (k : Type) [Field k] [PerfectField k] (g : ℕ) (C : AuxStruct209 k g), C.AuxNs91 →
  IsIntegrallyClosed C.ring → C.AuxNs1743 fun _ : Unit => 1

structure AuxNs353 (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) : Type 1 where
  w : FinitePlace F
  O : Subring F
  V : ValuationSubring K
  κ : Type
  L : Type
  [small : Field κ]
  [aux_sym_9646 : Field L]
  [algebra : Algebra κ L]
  ρ : V →+* L
  φ : V
  mem : ∀ a, (a ∈ O ↔ w a ≤ 1) ∧ (algebraMap F K a ∈ V ↔ w a ≤ 1)
  aux_sym_1139 : Function.Surjective ρ
  constants : ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap κ L).range
  aux_sym_2928 : auxDef_11259 F K g ∧ auxDef_11259 κ L g
  regular : ρ φ ∉ (algebraMap κ L).range ∧ finrank κ⟮ρ φ⟯ L = finrank F⟮φ.1⟯ K

attribute [instance] AuxNs353.small AuxNs353.aux_sym_9646 AuxNs353.algebra

def numberFieldDef_53 (P : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}, AuxNs353 F K g → Prop) :
    Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (D : AuxNs353 F K g), P D

def AuxNs315 : Prop := numberFieldDef_53 fun {F K} _ _ _ _ _ D => Finite D.κ ∧ (∀ f, D.ρ f = 0 ↔ D.V.valuation f.1 < 1) ∧
  (∀ f : K, ∃ a, D.V.valuation f = D.V.valuation (algebraMap F K a)) ∧ ∀ ψ ∈ ({D.φ.1, D.φ.1⁻¹} : Set K),
    Module.Finite (Algebra.adjoin D.O {ψ}) (integralClosure (Algebra.adjoin D.O {ψ}) K) ∧
      ∀ f : K, IsIntegral (Algebra.adjoin D.O {ψ}) f ↔ f ∈ D.V ∧ IsIntegral (Algebra.adjoin F {ψ}) f

def AuxNs82 : Prop := numberFieldDef_53 fun {F K} _ _ _ _ _ D => ∀ W : Submodule F K, FiniteDimensional F W →
  ∃ W' : Submodule D.κ D.L, (W' : Set D.L) = D.ρ '' {f | f.1 ∈ W} ∧ finrank D.κ W' = finrank F W

def AuxNs3403 : Prop := numberFieldDef_53 fun D => ∀ y : D.L, IsIntegral (Algebra.adjoin D.κ {D.ρ D.φ}) y ↔
  ∃ f : D.V, IsIntegral (Algebra.adjoin D.O {D.φ.1}) f.1 ∧ D.ρ f = y

def AuxNs353.auxDef_68 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : AuxNs353 F K g)
    (j : K →ₐ[F] F⸨X⸩) : Prop := (∃ t, (j t).order = 1) ∧ 0 ≤ (j D.φ.1).order ∧ (j D.φ.1).coeff 0 ∈ D.O

def AuxNs158 : Prop := numberFieldDef_53 fun {_ K} _ _ _ _ _ D => ∀ j, D.auxDef_68 j → ∃ s u : K,
  IsIntegral (Algebra.adjoin D.O {D.φ.1}) s ∧ IsIntegral (Algebra.adjoin D.O {D.φ.1}) u ∧ (j s).order = 1 ∧
    D.V.valuation s = 1 ∧ D.w ((j u).coeff 0) = 1 ∧ ∀ f : K, IsIntegral (Algebra.adjoin D.O {D.φ.1}) f →
      0 ≤ (j f).order ∧ (j f).coeff 0 ∈ D.O ∧ ((j f).coeff 0 = 0 → IsIntegral (Algebra.adjoin D.O {D.φ.1}) (u * f / s))

def AuxNs174 : Prop := numberFieldDef_53 fun {F _} _ _ _ _ _ D => ∀ j, D.auxDef_68 j → ∃ (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩)
  (τ : D.O →+* D.κ) (j' : D.L →ₐ[D.κ] D.κ⸨X⸩), auxDef_8378 μ Φ ∧ Function.Surjective τ ∧ (∃ t, (j' t).order = 1) ∧
    ∀ f : D.V, laurentAlgHomDef_5 j f.1 → laurentAlgHomDef_5 j' (D.ρ f) ∧ ∃ y : D.O⸨X⸩, y.map D.O.subtype = Φ (j f.1) ∧ y.map τ = j' (D.ρ f)

def AuxNs400 : Prop := numberFieldDef_53 fun {F _} _ _ _ _ {g} D => ∀ j, 0 < g → D.auxDef_68 j → ∃ (C : AuxStruct209 D.O g) (μ : Fˣ)
  (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), C.AuxNs91 ∧ (C.AuxNs1743 fun _ : Unit => 1) ∧ auxDef_8378 μ Φ ∧
    (regularOff_2 j).map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (C.map D.O.subtype).ring

def auxDef_2724 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (j : K →ₐ[F] F⸨X⸩), 0 < g →
  auxDef_11259 F K g → (∃ t, (j t).order = 1) → AuxNs923 g (regularOff_2 j) ∧
    (∃ C : AuxStruct209 F g, C.AuxNs91 ∧ (C.AuxNs1743 fun _ : Unit => 1) ∧ C.ring = regularOff_2 j) ∧
    ∀ w : FinitePlace F, finrankRingHomAlgHomDef K g w.1 → ∃ (O : Subring F) (C : AuxStruct209 O g) (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩),
      (∀ a, a ∈ O ↔ w a ≤ 1) ∧ C.AuxNs91 ∧ (C.AuxNs1743 fun _ : Unit => 1) ∧ auxDef_8378 μ Φ ∧
        (regularOff_2 j).map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (C.map O.subtype).ring

def aux_sym_956 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (j : K →ₐ[F] F⸨X⸩), 0 < g →
  auxDef_11259 F K g → (∃ t, (j t).order = 1) → IsPointedCurve2 g (regularOff_2 j) ∧
    ∀ w : FinitePlace F, w (small g) = 1 → finrankRingHomAlgHomDef K g w.1 → AuxNs919 g (regularOff_2 j) w.1

def numberFieldLaurentSubalgebraDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ),
  FormsLe2 m A h → numberFieldPlaceLaurentDef_12 m A h

def auxDef_9429 : Prop := ∀ (g r : ℕ) (ε B : ℝ), 0 < g → 0 ≤ ε → ε ≤ 1 → numberFieldPlaceLaurentDef_5 g r ε B →
  numberFieldPlaceLaurentDef_14 g r ε (B + 2 * r * small g)

def auxDef_687 : Prop := aux_sym_956 → auxDef_9429

def auxDef_10634 : Prop := AuxNs101 → AuxNs1230

def auxDef_7408 : Prop := AuxNs101 → AuxNs1230 → auxDef_4268

def auxDef_422 : Prop := AuxNs66 → AuxNs101 → AuxNs1230 → auxDef_4268 → auxDef_88

def auxDef_12281 : Prop := AuxNs66 → AuxNs360

def auxDef_10839 : Prop := AuxNs101 → AuxNs315 → AuxNs82

def auxDef_9759 : Prop := AuxNs101 → AuxNs315 → AuxNs82 → AuxNs3403

def AuxNs2851 : Prop := AuxNs101 → AuxNs315 → AuxNs3403 → AuxNs158

def auxDef_2861 : Prop := AuxNs66 → AuxNs101 → AuxNs1230 → AuxNs315 → AuxNs3403 → AuxNs158 → AuxNs174

def auxDef_5646 : Prop := AuxNs66 → AuxNs1230 → auxDef_88 → AuxNs360 → AuxNs315 → AuxNs82 → AuxNs174 → AuxNs400

def auxDef_4481 : Prop := AuxNs66 → auxDef_88 → AuxNs360 → AuxNs400 → auxDef_2724

def auxDef_10313 : Prop := numberFieldPlaceAlgHomDef_4 → numberFieldLaurentSubalgebraDef → auxDef_687

structure AuxNs5867 : Prop where
  closure : AuxNs101
  regular : AuxNs315
  fld_230 : numberFieldLaurentSubalgebraDef
  aux_sym_2113 : auxDef_10634
  aux_sym_4383 : auxDef_7408
  aux_sym_7455 : auxDef_422
  aux_sym_4581 : auxDef_12281
  dimension : auxDef_10839
  aux_sym_1139 : auxDef_9759
  parameter : AuxNs2851
  expansion : auxDef_2861
  model : auxDef_5646
  aux_sym_10093 : auxDef_4481
  aux_sym_3435 : auxDef_10313

theorem AuxNs5867.top (s : AuxNs5867) (c : AuxNs66) (p : numberFieldPlaceAlgHomDef_4) :
    auxDef_2724 ∧ auxDef_687 := by
  have aux_sym_2113 := s.aux_sym_2113 s.closure
  have aux_sym_4383 := s.aux_sym_4383 s.closure aux_sym_2113
  have aux_sym_7455 := s.aux_sym_7455 c s.closure aux_sym_2113 aux_sym_4383
  have aux_sym_4581 := s.aux_sym_4581 c
  have dimension := s.dimension s.closure s.regular
  have aux_sym_1139 := s.aux_sym_1139 s.closure s.regular dimension
  have parameter := s.parameter s.closure s.regular aux_sym_1139
  have expansion := s.expansion c s.closure aux_sym_2113 s.regular aux_sym_1139 parameter
  have model := s.model c aux_sym_2113 aux_sym_7455 aux_sym_4581 s.regular dimension expansion
  have aux_sym_10093 := s.aux_sym_10093 c aux_sym_7455 aux_sym_4581 model
  have aux_sym_3435 := s.aux_sym_3435 p s.fld_230
  exact ⟨aux_sym_10093, aux_sym_3435⟩

end aux_sym_5167.aux_sym_7962.Field

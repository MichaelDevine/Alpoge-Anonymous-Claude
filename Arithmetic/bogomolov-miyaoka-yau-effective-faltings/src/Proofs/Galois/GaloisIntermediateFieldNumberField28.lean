import Proofs.General.AuxLemmas778

noncomputable section

open scoped LaurentSeries
open IsLocalRing NumberField

namespace aux_sym_5167.aux_sym_7962.AuxNs3968
open Cone

def intermediateFieldPolyAlgHomDef : Prop := ∀ (K₁ K : Type) [Field K₁] [Field K] [Algebra K₁ K] (V : ValuationSubring K) (y : K)
  (F : Polynomial K₁), IntermediateField.adjoin K₁ {y} = ⊤ → F.Monic → (∀ i, algebraMap K₁ K (F.coeff i) ∈ V) →
  Polynomial.aeval y F = 0 → V.valuation (Polynomial.aeval y F.derivative) = 1 → V.valuation (y - 1) < 1 →
    ∀ h ∈ V, ∃ a : K₁, V.valuation (h - algebraMap K₁ K a) < 1

def AuxNs417 : Prop := ∀ (L K : Type) [Field L] [Field K] (O : ValuationSubring L) (g : ℕ) (D : AuxStruct209 O g)
  [Algebra (D.map O.subtype).ring K] [IsFractionRing (D.map O.subtype).ring K], D.AuxNs91 →
  ∃ (V : ValuationSubring K) (red : V →+* (ResidueField O)⸨X⸩), (∀ h, red h = 0 ↔ V.valuation (h : K) < 1) ∧
    ∀ y : (D.map O.subtype).ring, (algebraMap _ K y ∈ V ↔ AuxNs381 O y.1) ∧
      (∀ y₀ ∈ D.ring, y₀.map O.subtype = y.1 → ∃ h : V, (h : K) = algebraMap _ K y ∧ red h = y₀.map (residue O)) ∧
      (y ≠ 0 → ∃ (a : L) (y₀ : O⸨X⸩), y₀ ∈ D.ring ∧ y₀.map (residue O) ≠ 0 ∧ y.1 = a • y₀.map O.subtype)

def auxDef_50 : Prop := ∀ (L : Type) [Field L] (O : ValuationSubring L) (g : ℕ) (D : AuxStruct209 O g) (D' : AuxStruct209 L g)
  (Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩), 0 < g → IsUnit (small g : O) → D.AuxNs91 → D'.AuxNs91 → D'.AuxNs285 → (D.map O.subtype).AuxNs199 D' 1 Φ →
    (∀ p ∈ finsetDef_352 g, O.valuation (D'.c p.1 p.2) < 1) → (D.map (residue O)).aux_sym_9380

def AuxNs5507 : Prop := ∀ g S₀ Q co cell, 0 < g → AuxNs566 g S₀ Q co cell → ∀ (L : Type) [Field L] [CharZero L],
  (∀ C : AuxStruct209 L g, C.AuxNs2025 S₀ → (Q.aux_decl_954 (C.aux_sym_313 co) ↔ C.AuxNs1743 fun _ : Unit => 1) ∧
    (∀ S : Subring L, IsUnit (small g : S) → (∀ p, C.aux_sym_313 co p ∈ S) → ∃ C₀ : AuxStruct209 S g, C₀.AuxNs2025 S₀ ∧ C₀.map S.subtype = C) ∧
    (Q.AuxNs55 (C.aux_sym_313 co) → ∃ (r : ℕ) (C' : Fin r → AuxStruct209 L g), C.ringHomDef_38 C')) ∧
  (∀ C C' : AuxStruct209 L g, C.AuxNs91 → C'.AuxNs91 → C.AuxNs285 → C'.AuxNs285 → C.aux_sym_7455 = C'.aux_sym_7455 → C.aux_sym_313 co = C'.aux_sym_313 co → C = C') ∧
  ∀ (O : ValuationSubring L) (D : AuxStruct209 L g) S, IsUnit (small g : O) → D.AuxNs91 → D.AuxNs285 → D.aux_sym_7455 = cell S →
    (∀ p, D.aux_sym_313 co p ∈ O) → ∃ D₀ : AuxStruct209 O g, D₀.AuxNs91 ∧ D₀.map O.subtype = D ∧
      ((∃ l, O.valuation (MvPolynomial.aeval (D.aux_sym_313 co) (Q.δ S l)) = 1) ↔ D₀.AuxNs1743 fun _ : Unit => 1)

def auxDef_1866 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C D : AuxStruct209 R g), 0 < g → C.AuxNs91 →
  (∀ (μ : Rˣ) C' D' S b, C.AuxNs4645 μ C' → D.AuxNs4645 μ D' → C.AuxNs6072 S b D → ∃ b', C'.AuxNs6072 S b' D') ∧
  (∀ μ Φ, D.AuxNs91 → C.AuxNs199 D μ Φ → (C.AuxNs1743 fun _ : Unit => 1) → D.AuxNs1743 fun _ : Unit => 1) ∧
  ((C.AuxNs1743 fun _ : Unit => 1) → ∀ (L : Type) [Field L] (ρ : R →+* L), ¬ (C.map ρ).aux_sym_9380)

def auxDef_7441 : Prop := auxDef_10378 System.AuxNs263

def AuxNs354 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
  (w : FinitePlace F) (O : Subring F), (∀ a, a ∈ O ↔ w a ≤ 1) → ∀ v ∈ aux_sym_279.aux_sym_325 E {w},
  ∃ (O' K' L : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
    (_ : IsAdicComplete (maximalIdeal O') O') (_ : Field K') (_ : Algebra O' K') (_ : IsFractionRing O' K') (_ : Field L)
    (ρ : O →+* O') (ρ' : F →+* K') (τ : K' →+* L) (ι : E →+* L), (algebraMap O' K').comp ρ = ρ'.comp O.subtype ∧
      τ.comp ρ' = ι.comp (algebraMap F E) ∧ ∀ (a : E) (b : K'), ι a = τ b →
        (v a ≤ 1 ↔ b ∈ (algebraMap O' K').range) ∧ ∃ c : F, v a = v (algebraMap F E c)

def numberFieldPlaceLaurentDef_2 : Prop := ∀ g S₀ Q co cell, 0 < g → AuxNs566 g S₀ Q co cell → ∀ (F : Type) [Field F] [NumberField F]
  (C : AuxStruct209 F g) (S : Set (FinitePlace F)), C.AuxNs2025 S₀ → (∀ w ∉ S, ∃ (O : Subring F) (D : AuxStruct209 O g) (μ : Fˣ)
    (Ψ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) ∧ D.AuxNs91 ∧ D.AuxNs1743 (fun _ : Unit => 1) ∧ C.AuxNs199 (D.map O.subtype) μ Ψ) →
    Q.aux_decl_507 (C.aux_sym_313 co) S

def continuousDef_18 : Prop := ∀ (n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (U : aux_sym_2191 X n)
  (V : aux_sym_2191 Y 1) (ι : Y → X) (A : AuxStruct14 X) (ψ θ : X → ℝ), U.mvpolyEvalDef_9 → V.mvpolyEvalDef_9 → ContinuousOn ι V.Ω →
  Set.MapsTo ι V.Ω U.Ω → (∀ i, V.AuxNs3221 fun y => U.p (ι y) i) → U.AuxNs627 ψ → U.AuxNs627 θ → U.Le 0 θ → A.auxDef_70 U ψ →
  A.auxDef_11063 U θ → V.Le (θ ∘ ι) 0 → V.Le (ψ ∘ ι) 0 ∧ V.Le 0 (ψ ∘ ι)

def aux_decl_618 : Prop := auxDef_7441 ∧ auxDef_10736 ∧ auxDef_6084 ∧ auxDef_12446

end aux_sym_5167.aux_sym_7962.AuxNs3968

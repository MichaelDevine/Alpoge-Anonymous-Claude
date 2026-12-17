import Proofs.NumberField.NumberFieldPlaceLaurent7
import Proofs.General.AuxDefs43
import Proofs.Galois.GaloisIntermediateFieldNumberField19

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs84
open aux_sym_279
open AuxNs3968.AuxNs204 (AuxNs66)

section
variable {F L : Type} [Field F] [Field L] [Algebra F L] {A : Subalgebra F F⸨X⸩}

def AuxNs5990 {A' : Subalgebra L L⸨X⸩} (j : A →+* A') : Prop :=
  (∀ f, (j f).1 = f.1.map (algebraMap F L)) ∧ Submodule.span L (Set.range j) = ⊤

def laurentSubmoduleAlgHomDef_5 (g : ℕ) (w : AbsoluteValue F ℝ) (ι : A →ₐ[F] F⸨X⸩) (μ : F) {O : Subring F} (B : Subalgebra O A) : Prop :=
  AuxNs2932 g w ι μ ∧ (∀ a, a ∈ O ↔ w a ≤ 1) ∧ (∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) ∧
    Submodule.span F (B : Set A) = ⊤ ∧ Algebra.Smooth O B

def algHomDef_143 {R : Type} [CommRing R] [Algebra F R] {n : ℕ} (χ : Fin n → R →ₐ[F] L) (B : Set R) (v : L → ℝ) : Prop :=
  ∀ i, (∀ f ∈ B, v (χ i f) ≤ 1) ∧ ∀ j ≠ i, ∃ f ∈ B, v (χ i f - χ j f) = 1
end

def AuxNs447 : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] (A : Subalgebra F F⸨X⸩),
  (∃ (A' : Subalgebra L L⸨X⸩) (j : A →+* A'), AuxNs5990 j) ∧ ∀ (A' : Subalgebra L L⸨X⸩) (j : A →+* A'),
    AuxNs5990 j → (∀ (ι : Type) (b : ι → A), LinearIndependent F b → LinearIndependent L (j ∘ b)) ∧
      ∀ (T : Type) [CommRing T] [Algebra L T] (φ : A →+* T),
        (∀ c, φ (algebraMap F A c) = algebraMap L T (algebraMap F L c)) → ∃ φ' : A' →ₐ[L] T, ∀ f, φ' (j f) = φ f

def laurentRingHomSubalgebraDef : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] (g : ℕ) (A : Subalgebra F F⸨X⸩)
  (A' : Subalgebra L L⸨X⸩) (j : A →+* A'), AuxNs5990 j → IsPointedCurve2 g A → IsPointedCurve2 g A'

def numberFieldPlaceLaurentDef_7 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (g : ℕ)
  (A : Subalgebra F F⸨X⸩) (A' : Subalgebra L L⸨X⸩) (j : A →+* A') (w : FinitePlace F) (v : FinitePlace L) ι μ
  (O : Subring F) (B : Subalgebra O A), 0 < g → AuxNs5990 j → IsPointedCurve2 g A → v ∈ aux_sym_325 L {w} →
  laurentSubmoduleAlgHomDef_5 g w.1 ι μ B → ∃ (ι' : A' →ₐ[L] L⸨X⸩) (O' : Subring L) (B' : Subalgebra O' A'),
    laurentSubmoduleAlgHomDef_5 g v.1 ι' (algebraMap F L μ) B' ∧ (B' : Set A') = Submodule.span O' (j '' B)

def laurentSubalgebraDef_5 : Prop := ∀ (F : Type) [Field F] (g : ℕ) (A : Subalgebra F F⸨X⸩) (I : Ideal A), IsPointedCurve2 g A →
  I ≠ ⊥ → Module.Finite F (A ⧸ I)

def AuxNs429 : Prop := ∀ (F R : Type) [Field F] [NumberField F] [CommRing R] [Algebra F R] (I : Ideal R),
  I.IsRadical → Module.Finite F (R ⧸ I) → ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L)
    (χ : Fin (finrank F (R ⧸ I)) → R →ₐ[F] L), IsGalois F L ∧ finrank F L ≤ (finrank F (R ⧸ I)).factorial ∧
      Function.Injective χ ∧ (∀ i, ∀ f ∈ I, χ i f = 0) ∧ ∀ σ : L ≃ₐ[F] L, (∀ i, ∃ i', ∀ f, σ (χ i f) = χ i' f) ∧
        ((∀ i f, σ (χ i f) = χ i f) → σ = 1)

def numberFieldPlaceSubmoduleDef_2 : Prop := ∀ (F L R : Type) [Field F] [Field L] [NumberField L] [Algebra F L] [CommRing R]
  [Algebra F R] (n : ℕ) (I : Ideal R) (χ : Fin n → R →ₐ[F] L) (v : FinitePlace L) (O : Subring F) (B : Subalgebra O R),
  (∀ a ∈ O, v (algebraMap F L a) ≤ 1) → Submodule.span F (B : Set R) = ⊤ → Module.Finite O (B ⧸ I.comap B.val) →
  Algebra.FormallyUnramified O (B ⧸ I.comap B.val) → Function.Injective χ → (∀ i, ∀ f ∈ I, χ i f = 0) →
    algHomDef_143 χ B v

def galoisNumberFieldPlaceDef_5 : Prop := ∀ (F L R : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] [CommRing R] [Algebra F R] (n : ℕ) (χ : Fin n → R →ₐ[F] L) (B : Set R) (w : FinitePlace F),
  (∀ σ : L ≃ₐ[F] L, (∀ i, ∃ i', ∀ f, σ (χ i f) = χ i' f) ∧ ((∀ i f, σ (χ i f) = χ i f) → σ = 1)) →
  (∀ v ∈ aux_sym_325 L {w}, algHomDef_143 χ B v) → Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal

def laurentRingHomAlgHomDef_2 : Prop := ∀ (F L E : Type) [Field F] [Field L] [Field E] [Algebra F L] [Algebra L E] [Algebra F E]
  [IsScalarTower F L E] (g n : ℕ) (A : Subalgebra F F⸨X⸩) (A' : Subalgebra L L⸨X⸩) (j : A →+* A')
  (χ : Fin n → A →ₐ[F] E) (χ' : Fin n → A' →ₐ[L] L) (v : AbsoluteValue E ℝ) ι' μ, AuxNs5990 j →
  (∀ i f, χ i f = algebraMap L E (χ' i (j f))) → IsMarkedDisc2 g χ' v ι' μ → ∃ ι, IsDivisorDisc2 g χ v ι μ

def AuxNs6438 : Prop := ∀ (g n r : ℕ) (ε B : ℝ), 0 < g → 0 ≤ ε → ε ≤ 1 → 0 ≤ B →
  MarkedHeightAt2 g n (r * n.factorial) ε B → DivisorHeightAt2 g n r ε (B + 2 * r * n.factorial)

def auxDef_1751 : Prop := AuxNs66 → AuxNs447 → laurentRingHomSubalgebraDef
def auxDef_11091 : Prop := AuxNs66 → numberFieldPlaceAlgHomDef_4 → AuxNs447 → numberFieldPlaceLaurentDef_7
def auxDef_13904 : Prop := AuxNs66 → laurentSubalgebraDef_5
def auxDef_3519 : Prop := numberFieldPlaceAlgHomDef_4 → galoisNumberFieldPlaceDef_4 → AuxNs447 → laurentRingHomSubalgebraDef → numberFieldPlaceLaurentDef_7 → laurentSubalgebraDef_5 →
  AuxNs429 → numberFieldPlaceSubmoduleDef_2 → galoisNumberFieldPlaceDef_5 → laurentRingHomAlgHomDef_2 → AuxNs6438

theorem aux_lem_18258 (ext : AuxNs447) (aux_sym_5632 : auxDef_1751) (model : auxDef_11091) (aux_sym_5593 : auxDef_13904)
    (split : AuxNs429) (aux_sym_6434 : numberFieldPlaceSubmoduleDef_2) (aux_sym_6812 : galoisNumberFieldPlaceDef_5) (aux_sym_8326 : laurentRingHomAlgHomDef_2)
    (last : auxDef_3519) (c : AuxNs66) (aux_sym_10018 : numberFieldPlaceAlgHomDef_4) (aux_sym_654 : galoisNumberFieldPlaceDef_4) : AuxNs6438 :=
  last aux_sym_10018 aux_sym_654 ext (aux_sym_5632 c ext) (model c aux_sym_10018 ext) (aux_sym_5593 c) split aux_sym_6434 aux_sym_6812 aux_sym_8326

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs84

import Proofs.Galois.GaloisNumberFieldPlace3
import Proofs.Measure.MeasureIntegralNumberField7

noncomputable section

open NumberField Filter
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962

def numberFieldPlaceLaurentDef_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g →
  IsPointedCurve2 g A → (∀ (n : ℕ) (χ : Fin n → A →ₐ[F] F), Function.Injective χ →
    {w : FinitePlace F | ¬ MarkedReduction2 g χ w.1}.Finite) ∧
      ∀ I : Ideal A, I ≠ ⊥ → I.IsRadical → {w : FinitePlace F | ¬ DivisorReduction2 g I w.1}.Finite

namespace AuxNs3697.AuxNs1717
open AuxNs84

def numberFieldPlaceLaurentDef_11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g →
  IsPointedCurve2 g A → ∃ T : Finset A, Algebra.adjoin F (T : Set A) = ⊤ ∧ ∀ᶠ w : FinitePlace F in cofinite,
    ∃ (ι : A →ₐ[F] F⸨X⸩) (O : Subring F), laurentSubmoduleAlgHomDef_5 g w.1 ι 1 (Algebra.adjoin O (T : Set A))

def numberFieldPlaceAlgHomDef : Prop := ∀ (F R : Type) [Field F] [NumberField F] [CommRing R] [Algebra F R] (T : Finset R) (n : ℕ)
  (χ : Fin n → R →ₐ[F] F), Algebra.adjoin F (T : Set R) = ⊤ → Function.Injective χ →
    ∀ᶠ w : FinitePlace F in cofinite, ∀ O : Subring F, (∀ a, a ∈ O ↔ w a ≤ 1) →
      algHomDef_143 χ (Algebra.adjoin O (T : Set R)) w

def numberFieldPlaceIdealDef : Prop := ∀ (F R : Type) [Field F] [NumberField F] [CommRing R] [Algebra F R] (T : Finset R)
  (I : Ideal R), I.IsRadical → Module.Finite F (R ⧸ I) → ∀ᶠ w : FinitePlace F in cofinite, ∀ (O : Subring F)
    (B : Subalgebra O R), (∀ a, a ∈ O ↔ w a ≤ 1) → B = Algebra.adjoin O (T : Set R) →
      Module.Finite O (B ⧸ I.comap B.val) ∧ Algebra.FormallyUnramified O (B ⧸ I.comap B.val)

def auxDef_13291 : Prop := AuxNs3968.AuxNs204.AuxNs66 → AuxNs1513.AuxNs495 → numberFieldPlaceLaurentDef_11

theorem aux_lem_9098 (aux_sym_10093 : numberFieldPlaceLaurentDef_11) (points : numberFieldPlaceAlgHomDef) (divisor : numberFieldPlaceIdealDef) (aux_sym_5593 : laurentSubalgebraDef_5) :
    numberFieldPlaceLaurentDef_6 := by
  intro F _ _ g A pos hA
  obtain ⟨T, hT, h⟩ := aux_sym_10093 F g A pos hA
  refine ⟨fun n χ hχ => eventually_cofinite.1 ?_, fun I h₀ hI => eventually_cofinite.1 ?_⟩
  · filter_upwards [h, points F A T n χ hT hχ] with w ⟨ι, O, a, b, c, d, e⟩ h'
    exact ⟨ι, 1, O, _, a, b, c, d, e, h' O b⟩
  · filter_upwards [h, divisor F A T I hI (aux_sym_5593 F g A I hA h₀)] with w ⟨ι, O, a, b, c, d, e⟩ h'
    exact ⟨ι, 1, O, _, a, b, c, d, e, h' O _ b rfl⟩

end AuxNs3697.AuxNs1717
end aux_sym_5167.aux_sym_7962

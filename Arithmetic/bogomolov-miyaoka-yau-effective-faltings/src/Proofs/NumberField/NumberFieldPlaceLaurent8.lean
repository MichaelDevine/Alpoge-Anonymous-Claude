import Proofs.Measure.MeasurableMeasureIntegral42
import Proofs.NumberField.NumberFieldPlaceLaurent2

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs157
open AuxNs3968 (AuxNs2916 AuxNs381)
open AuxNs3968.AuxNs204 (AuxNs66)
open AuxNs5246 (AuxNs923 AuxNs1905 AuxNs6739 AuxNs1991 laurentComplexDistDef auxDef_5085 AuxNs2209)

def laurentSubringDef_2 : Prop := ∀ (E : Type) [Field E] (S : Subring E) (k : ℕ) (u : E⸨X⸩), AuxNs2916 k u → AuxNs381 S u →
  AuxNs381 S u⁻¹

def auxDef_132 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g n m : ℕ) (A : Subalgebra F F⸨X⸩)
  (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), IsMarkedDisc2 g χ v ι μ →
  IsPolarForm2 m χ η → AuxNs2932 g v ι μ ∧ ∃ (y : E⸨X⸩) (a : Fin n → E) (N : ℕ), AuxNs2916 (2 * g) y ∧
    AuxNs381 {b | v b ≤ 1} y ∧ (∀ i, v (a i) ≤ 1) ∧ ∀ Ψ : F⸨X⸩ →+* E⸨X⸩, (∀ b : A, Ψ b.1 = ι b) →
      (∏ i, (y - algebraMap E _ (a i))) ^ N * Ψ η ∈ Submodule.span (Algebra.adjoin E (Set.range ι))
        (Set.range fun b : Fin m → A => ∏ i, Ψ (LaurentSeries.derivative F (b i).1))

def numberFieldPlaceLaurentDef_8 : Prop := ∀ (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E] (g n m : ℕ)
  (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue F ℝ) (w : FinitePlace E) (ι : A →ₐ[F] E⸨X⸩) (μ : E)
  (η : F⸨X⸩), 0 < g → 0 < m → AuxNs923 g A → (∀ a, w (algebraMap F E a) ≤ 1 ↔ v a ≤ 1) → IsMarkedDisc2 g χ w.1 ι μ →
    IsPolarForm2 m χ η → auxDef_13581 m A η v → w (μ ^ m * algebraMap F E (η.coeff 0)) ≤ 1

def placeLaurentRingHomDef : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g n m : ℕ) (A : Subalgebra F F⸨X⸩)
  (χ : Fin n → A →ₐ[F] F) (σ : E →+* ℂ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), 0 < g → 0 < m → AuxNs923 g A →
  IsMarkedDisc2 g χ (InfinitePlace.mk σ).1 ι μ → IsPolarForm2 m χ η → HasUnitMass2 m A η (σ.comp (algebraMap F E)) →
    ‖σ (μ ^ m * algebraMap F E (η.coeff 0))‖ ≤ 50 ^ m

def numberFieldLaurentFinrankDef_3 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (g n : ℕ)
  (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F), AuxNs923 g A → AuxNs923 g (aux_sym_383 A E) ∧
    ∃ χ' : Fin n → aux_sym_383 A E →ₐ[E] E, SamePoints2 χ χ' ∧
      ∀ h : ℝ, MarkedHeightLe2 g χ h → MarkedHeightLe2 g χ' (finrank F E * h)

def numberFieldLaurentFinrankDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (g n m : ℕ) (A : Subalgebra F F⸨X⸩)
  (χ : Fin n → A →ₐ[F] F) (h : ℝ), 0 < g → 0 < m → AuxNs923 g A → MarkedHeightLe2 g χ h →
    PolarFormsLe2 m χ (m * (h + 4 * finrank ℚ F))

def auxDef_2051 : Prop := ∀ (g n r : ℕ) (ε B : ℝ), 0 < g → MarkedHeightAt2 g n r ε B → numberFieldPlaceLaurentDef_9 g n r ε (B + 4 * r)

def auxDef_5368 : Prop := ∀ (g r : ℕ) (ε B : ℝ), numberFieldPlaceLaurentDef_9 g 0 r ε B → numberFieldPlaceLaurentDef_5 g r ε B

def auxDef_3563 : Prop := AuxNs1905 → AuxNs6739 → laurentSubringDef_2 → auxDef_132 → numberFieldPlaceLaurentDef_8

def auxDef_10740 : Prop := AuxNs1905 → AuxNs1991 → laurentComplexDistDef → auxDef_5085 → auxDef_132 → placeLaurentRingHomDef

def auxDef_13062 : Prop := AuxNs66 → AuxNs2209 → numberFieldLaurentFinrankDef_3

def auxDef_11883 : Prop := AuxNs2209 → numberFieldPlaceLaurentDef_8 → placeLaurentRingHomDef → numberFieldLaurentFinrankDef

def auxDef_947 : Prop := numberFieldLaurentFinrankDef_3 → numberFieldLaurentFinrankDef → auxDef_2051

structure AuxNs5867 : Prop where
  aux_sym_10521 : laurentSubringDef_2
  clear : auxDef_132
  aux_sym_6264 : auxDef_3563
  aux_sym_6572 : auxDef_10740
  aux_sym_652 : auxDef_13062
  aux_sym_1487 : auxDef_11883
  aux_sym_1325 : auxDef_947
  aux_sym_7957 : auxDef_5368

theorem AuxNs5867.top (h : AuxNs5867) (cells : AuxNs66) (pull : AuxNs1905) (aux_sym_9277 : AuxNs6739) (convergent : AuxNs1991)
    (aux_sym_1484 : laurentComplexDistDef) (aux_sym_5298 : auxDef_5085) (aux_sym_7738 : AuxNs2209) : auxDef_2051 ∧ auxDef_5368 := by
  have aux_sym_10521 : laurentSubringDef_2 := h.aux_sym_10521
  have clear : auxDef_132 := h.clear
  have aux_sym_6264 : numberFieldPlaceLaurentDef_8 := h.aux_sym_6264 pull aux_sym_9277 aux_sym_10521 clear
  have aux_sym_6572 : placeLaurentRingHomDef := h.aux_sym_6572 pull convergent aux_sym_1484 aux_sym_5298 clear
  have aux_sym_652 : numberFieldLaurentFinrankDef_3 := h.aux_sym_652 cells aux_sym_7738
  have aux_sym_1487 : numberFieldLaurentFinrankDef := h.aux_sym_1487 aux_sym_7738 aux_sym_6264 aux_sym_6572
  have aux_sym_1325 : auxDef_2051 := h.aux_sym_1325 aux_sym_652 aux_sym_1487
  have aux_sym_7957 : auxDef_5368 := h.aux_sym_7957
  exact ⟨aux_sym_1325, aux_sym_7957⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs157

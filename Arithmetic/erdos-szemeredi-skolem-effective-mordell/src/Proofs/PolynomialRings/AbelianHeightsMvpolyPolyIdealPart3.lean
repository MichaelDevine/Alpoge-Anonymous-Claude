module
public import Proofs.PolynomialRings.AbelianHeightsMatrix220
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory

variable {ι : Type} {d : ℕ}

def mvpolyPolyIdealDef_82 [Fintype ι] (a : Fin d → ι → ℂ) : Fin d → MvPolynomial ι ℂ :=
  fun j => ∑ i, C (a j i) * X i

def mvpolyPolyDef_728 (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ)
    (s : Fin d → ℂ) : Set (ι → ℂ) :=
  {x | x ∈ zeroLocus ℂ P ∧ ∀ j, eval x (coord j) = s j}

def IsMvpolyPolyPropPred56 (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ)
    (x : ι → ℂ) : Prop :=
  ∃ O ∈ nhds x, Set.InjOn (fun y j => eval y (coord j)) (zeroLocus ℂ P ∩ O)

def IsMvpolyPolyMvpolyExistsPred16 (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ) : Prop :=
  (∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval coord R ∉ P) ∧
    ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, mvpolyPolyMvpolyDef_266 E (fun j => eval x (coord j)) (x i) = 0

def MvpolyPolyIdealStruct178 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)), P.IsPrime →
    ∀ (h : MvPolynomial ι ℂ) (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ) (sep : MvPolynomial ι ℂ)
      (p : ι → ℂ), IsMvpolyPolyMvpolyExistsPred16 P coord → p ∈ zeroLocus ℂ P →
      (∀ x ∈ mvpolyPolyDef_728 P coord (fun j => eval p (coord j)), eval x h ≠ 0) →
      Set.InjOn (fun x => eval x sep) (mvpolyPolyDef_728 P coord (fun j => eval p (coord j))) →
      (∀ᶠ s in nhds (fun j => eval p (coord j)), (mvpolyPolyDef_728 P coord s).ncard ≤
        (mvpolyPolyDef_728 P coord (fun j => eval p (coord j))).ncard) →
      ∃ 𝒢 : PolynomialRingsNs2284 ι d, 𝒢.coord = coord ∧ 𝒢.sep = sep ∧ 𝒢.IsPresentation P h ∧
        eval (𝒢.combinatorics_graph_eq_of_finrank_lem p) 𝒢.matrix_linear_eq_lem_10600 ≠ 0

def MvpolyPolyIdealStruct60 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ)
    (coord : Fin d → MvPolynomial ι ℂ) (p : ι → ℂ), IsMvpolyPolyMvpolyExistsPred16 P coord →
    p ∈ zeroLocus ℂ P →
    (∀ x ∈ mvpolyPolyDef_728 P coord (fun j => eval p (coord j)), IsMvpolyPolyPropPred56 P coord x) →
      ∀ᶠ s in nhds (fun j => eval p (coord j)), (mvpolyPolyDef_728 P coord s).ncard ≤
        (mvpolyPolyDef_728 P coord (fun j => eval p (coord j))).ncard

def MvpolyPolyIdealStruct52 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : PolynomialRingsNs2284 ι d), P.IsPrime → 𝒢.IsPresentation P h →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
        Module.finrank ℂ E ≤ d

def MvpolyPolyIdealStruct192 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : PolynomialRingsNs2284 ι d), P.IsPrime → 𝒢.IsPresentation P h →
      ∀ᵐ a : Fin d → ι → ℂ, IsMvpolyPolyMvpolyExistsPred16 P (mvpolyPolyIdealDef_82 a)

def MvpolyPolyIdealStruct46 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : PolynomialRingsNs2284 ι d), P.IsPrime → 𝒢.IsPresentation P h →
    ∀ (g : MvPolynomial ι ℂ) (p : ι → ℂ), g ∉ P → ∀ᵐ a : Fin d → ι → ℂ,
      ∀ x ∈ mvpolyPolyDef_728 P (mvpolyPolyIdealDef_82 a) (fun j => eval p (mvpolyPolyIdealDef_82 a j)), eval x g = 0 →
        x = p

def MvpolyPolyIdealStruct136 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : PolynomialRingsNs2284 ι d), P.IsPrime → 𝒢.IsPresentation P h → ∀ p : ι → ℂ,
      ∀ᵐ a : Fin d → ι → ℂ, ∀ q ∈ mvpolyPolyDef_728 P (mvpolyPolyIdealDef_82 a) (fun j => eval p (mvpolyPolyIdealDef_82 a j)),
        q ≠ p → eval (𝒢.combinatorics_graph_eq_of_finrank_lem q) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 → IsMvpolyPolyPropPred56 P (mvpolyPolyIdealDef_82 a) q

def MvpolyPolyIdealStruct128 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
      Module.finrank ℂ E ≤ d →
        ∀ᵐ a : Fin d → ι → ℂ, IsMvpolyPolyPropPred56 P (mvpolyPolyIdealDef_82 a) (Φ w₀)

def IsPolynomialRingsEqPred30 : Prop :=
  MvpolyPolyIdealStruct32 → MvpolyPolyIdealStruct178 → MvpolyPolyIdealStruct60 →
    MvpolyPolyIdealStruct52 → MvpolyPolyIdealStruct192 → MvpolyPolyIdealStruct46 → MvpolyPolyIdealStruct136 →
    MvpolyPolyIdealStruct128 → MvpolyPolyIdealStruct66

end Arithmetic2.AbelianHeights

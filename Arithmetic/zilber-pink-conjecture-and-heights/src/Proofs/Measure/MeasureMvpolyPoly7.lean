module
public import Proofs.MvPolynomial.MvpolyMatrixIdeal14
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory

variable {ι : Type} {d : ℕ}

def mvpolyComplexSumDef [Fintype ι] (a : Fin d → ι → ℂ) : Fin d → MvPolynomial ι ℂ :=
  fun j => ∑ i, C (a j i) * X i

def mvpolyIdealComplexDef_35 (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ)
    (s : Fin d → ℂ) : Set (ι → ℂ) :=
  {x | x ∈ zeroLocus ℂ P ∧ ∀ j, eval x (coord j) = s j}

def mvpolyIdealComplexDef_14 (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ)
    (x : ι → ℂ) : Prop :=
  ∃ O ∈ nhds x, Set.InjOn (fun y j => eval y (coord j)) (zeroLocus ℂ P ∩ O)

def mvpolyPolyIdealDef_22 (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ) : Prop :=
  (∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval coord R ∉ P) ∧
    ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, auxDef_8561 E (fun j => eval x (coord j)) (x i) = 0

def mvpolyIdealComplexDef_58 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)), P.IsPrime →
    ∀ (h : MvPolynomial ι ℂ) (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ) (sep : MvPolynomial ι ℂ)
      (p : ι → ℂ), mvpolyPolyIdealDef_22 P coord → p ∈ zeroLocus ℂ P →
      (∀ x ∈ mvpolyIdealComplexDef_35 P coord (fun j => eval p (coord j)), eval x h ≠ 0) →
      Set.InjOn (fun x => eval x sep) (mvpolyIdealComplexDef_35 P coord (fun j => eval p (coord j))) →
      (∀ᶠ s in nhds (fun j => eval p (coord j)), (mvpolyIdealComplexDef_35 P coord s).ncard ≤
        (mvpolyIdealComplexDef_35 P coord (fun j => eval p (coord j))).ncard) →
      ∃ 𝒢 : AuxNs6719 ι d, 𝒢.coord = coord ∧ 𝒢.sep = sep ∧ 𝒢.aux_decl_163 P h ∧
        eval (𝒢.aux_sym_313 p) 𝒢.aux_sym_8326 ≠ 0

def mvpolyIdealComplexDef_28 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ)
    (coord : Fin d → MvPolynomial ι ℂ) (p : ι → ℂ), mvpolyPolyIdealDef_22 P coord →
    p ∈ zeroLocus ℂ P →
    (∀ x ∈ mvpolyIdealComplexDef_35 P coord (fun j => eval p (coord j)), mvpolyIdealComplexDef_14 P coord x) →
      ∀ᶠ s in nhds (fun j => eval p (coord j)), (mvpolyIdealComplexDef_35 P coord s).ncard ≤
        (mvpolyIdealComplexDef_35 P coord (fun j => eval p (coord j))).ncard

def mvpolyFinrankIdealDef : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : AuxNs6719 ι d), P.IsPrime → 𝒢.aux_decl_163 P h →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
        Module.finrank ℂ E ≤ d

def mvpolyIdealComplexDef_61 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : AuxNs6719 ι d), P.IsPrime → 𝒢.aux_decl_163 P h →
      ∀ᵐ a : Fin d → ι → ℂ, mvpolyPolyIdealDef_22 P (mvpolyComplexSumDef a)

def mvpolyIdealComplexDef_23 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : AuxNs6719 ι d), P.IsPrime → 𝒢.aux_decl_163 P h →
    ∀ (g : MvPolynomial ι ℂ) (p : ι → ℂ), g ∉ P → ∀ᵐ a : Fin d → ι → ℂ,
      ∀ x ∈ mvpolyIdealComplexDef_35 P (mvpolyComplexSumDef a) (fun j => eval p (mvpolyComplexSumDef a j)), eval x g = 0 →
        x = p

def mvpolyIdealComplexDef_53 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : AuxNs6719 ι d), P.IsPrime → 𝒢.aux_decl_163 P h → ∀ p : ι → ℂ,
      ∀ᵐ a : Fin d → ι → ℂ, ∀ q ∈ mvpolyIdealComplexDef_35 P (mvpolyComplexSumDef a) (fun j => eval p (mvpolyComplexSumDef a j)),
        q ≠ p → eval (𝒢.aux_sym_313 q) 𝒢.aux_sym_8326 ≠ 0 → mvpolyIdealComplexDef_14 P (mvpolyComplexSumDef a) q

def mvpolyFinrankIdealDef_3 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
      Module.finrank ℂ E ≤ d →
        ∀ᵐ a : Fin d → ι → ℂ, mvpolyIdealComplexDef_14 P (mvpolyComplexSumDef a) (Φ w₀)

def auxDef_519 : Prop :=
  mvpolyIdealComplexDef_19 → mvpolyIdealComplexDef_58 → mvpolyIdealComplexDef_28 →
    mvpolyFinrankIdealDef → mvpolyIdealComplexDef_61 → mvpolyIdealComplexDef_23 → mvpolyIdealComplexDef_53 →
    mvpolyFinrankIdealDef_3 → mvpolyIdealComplexDef_30

end aux_sym_5167.aux_sym_6953

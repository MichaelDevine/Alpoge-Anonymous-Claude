module
public import Proofs.NumberField.NumberFieldPlaceMvpoly76
public import Proofs.MvPolynomial.MvpolyPolyMatrix48

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096
open MvPolynomial NumberField Module aux_sym_4157
open aux_sym_5167.aux_sym_349 (aux_sym_7133)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_8606 aux_sym_388)

def numberFieldPlaceMvpolyDef_21 (G : ℕ → ℕ) : Prop :=
  aux_sym_8606 G ∧ ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι)
    (β : φ → ι) (s : ℕ), 0 < s → Fintype.card ι ≤ s → Fintype.card ζ ≤ s → Fintype.card φ ≤ s →
    (∀ q ∈ S, aux_sym_388 s q) → mvpolyIdealPrimeDef_2 (Ideal.span S) z β s →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), aux_sym_7133 F ≤ J / G s →
        mvpolyIdealAevalDef_10 (Ideal.span S) t → (∀ f i, ht (t (z f i)) ≤ s * J) → (∀ f, ht (t (β f)) ≤ s * J) →
        (∀ f, t (β f) ≠ 0) →
        (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp (J / G s)) →
        numberFieldPlaceLogDef_2 (fun f => t (β f)) a b < J / s

end aux_sym_5167.aux_sym_3096

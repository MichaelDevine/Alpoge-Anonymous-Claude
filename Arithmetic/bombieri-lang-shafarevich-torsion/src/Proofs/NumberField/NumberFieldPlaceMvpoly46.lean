import Proofs.NumberField.NumberFieldPlaceMvpoly38

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.AuxNs108
open aux_sym_5167.One (matrixDef_112)
open aux_sym_4157 (ht)
open Fintype (card)

def numberFieldMatrixDef_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (x : Fin s ⊕ Fin 0 → F)
  (V : Matrix (Fin s) (Fin s ⊕ Fin 0) F) (X : ℝ), 0 < s → 0 ≤ X → (∀ l, x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) → numberFieldPlaceMatrixDef_11 x V X

def AuxNs6795 : Prop := auxDef_8382 → AuxNs866 → numberFieldSumDef_3 (aux_sym_217 0 1) →
  ∀ (F : Type) [Field F] [NumberField F] (k s r g : ℕ) (𝓛 : AuxNs455 (Fin s) r) (c : 𝓛.γ → F)
    (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → k ≤ g → s + r ≤ g → aux_sym_6738 𝓛 c x V A →
    (∀ a l, AuxNs6360 ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
    (aux_sym_217 0 2 g : ℝ) * (aux_decl_136 c + aux_sym_7889 F) ≤ J → ¬ numberFieldPlaceMatrixDef_11 x V (J / k) →
    ∃ l, J ≤ aux_sym_217 0 2 g * ht (x l)

def numberFieldPlaceFinrankDef_2 : Prop := ∀ (F ι φ : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (aux_sym_6518 : InfinitePlace F → AuxNs38 ι)
  (κ₁ : FinitePlace F → AuxNs38 ι) (S : Finset (FinitePlace F)) (sh : φ → AuxNs38 ι)
  (a : InfinitePlace F → φ) (b : FinitePlace F → φ) (l₁ : ι) (e t : ℕ), (∀ l, x l ≠ 0) →
  placeFinrankLogDef_5 K D W x J u aux_sym_6518 κ₁ S → (∀ w, sh (a w) = aux_sym_6518 w) → (∀ w, sh (b w) = κ₁ w) →
  finrank ℚ F * t * ht (x l₁) ≤
    numberFieldPlaceLogDef_2 (fun f => x l₁ ^ (if 0 ≤ (sh f).e l₁ then e + t else e)) a b

def AuxNs2850 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (aux_sym_6518 : InfinitePlace F → AuxNs38 ι)
  (κ₁ : FinitePlace F → AuxNs38 ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  placeFinrankLogDef_5 K D W x J u aux_sym_6518 κ₁ S →
  -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) ≤ 2 * finrank ℚ F * ∑ l, ht (x l)

def auxDef_1146 : Prop := auxDef_8382 → AuxNs3435 → AuxNs866 →
  numberFieldSumDef_3 (aux_sym_217 0 1) → matrixDef_112 → AuxNs277 → AuxNs5585 → numberFieldPlaceMatrixDef_18 (aux_sym_217 0 2)

end aux_sym_5167.AuxNs1036

import Proofs.NumberField.NumberFieldMvpolyDet2

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs952

open MvPolynomial Module Height AuxNs3151.AuxNs963

open Classical in
def AuxNs3999 : Prop :=
  ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (τ : Type) [Fintype τ] (Λ : Set τ) (z : τ → F) (q : ℕ)
    (y : Fin q → τ → F) (b : τ), (∀ l, v (z l) ≤ v (z b)) → (∀ l ∈ Λ, z l ≠ 0) → ∀ I : Fin (q + 1) → τ,
    v (AuxNs3151.matrixDetDef_6 z y I) / (∏ t, v (if I t ∈ Λ then z (I t) else z b)) * v (z b) ^ (q + 1) ≤
      ⨆ p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ), v (matrixDef_211 Λ z (Fin.cons z y) p.1 p.2)

def AuxNs3666 : Prop :=
  auxDef_4812 → AuxNs5860 → mvpolyMatrixSumDef_13 → AuxNs1910 → AuxNs4847 → AuxNs3999 →
    AuxNs5722 → matrixDetFinrankDef_5 → mvpolyDetProdDef → mvpolyFinsetProdDef_2 → AuxNs3456 → AuxNs4478 → mvpolyDetISupDef

end aux_sym_5167.AuxNs409.AuxNs952

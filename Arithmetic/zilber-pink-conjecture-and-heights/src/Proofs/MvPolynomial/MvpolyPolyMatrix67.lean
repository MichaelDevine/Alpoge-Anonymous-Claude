module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

def AuxNs2829 : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (a : K),
  (aux_sym_9536 g y a → aux_sym_9536 g y (-a) ∧ aux_sym_9536 (2 * g) y a⁻¹) ∧ (∀ i, aux_sym_9536 1 y (y i)) ∧
    ∀ m : ℤ, m.natAbs ≤ 2 ^ g → aux_sym_9536 (g + 1) y (m : K)

def mvpolyPolyAevalDef_19 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (a : E.K), aux_sym_9536 g E.y a →
  ∃ (c : MvPolynomial E.τ ℤ) (W : Polynomial (MvPolynomial E.τ ℤ)), aux_sym_388 g c ∧ aeval E.y c ≠ 0 ∧ W.Monic ∧
    AuxNs4315 (g * g) W ∧ W.eval₂ (aeval E.y).toRingHom (aeval E.y c * a) = 0

def mvpolyMatrixCardDef_7 : Prop := ∀ {τ ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (MvPolynomial τ ℤ)) (s : ℕ),
  (∀ i j, aux_sym_388 s (M i j)) → AuxNs4315 ((Fintype.card ι + s + 1) ^ 2) M.charpoly

def AuxNs3550 : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (n : ℕ) (V W : Polynomial (MvPolynomial τ ℤ))
  (α β : K), V.Monic → W.Monic → AuxNs4315 n V → AuxNs4315 n W → V.eval₂ (aeval y).toRingHom α = 0 →
    W.eval₂ (aeval y).toRingHom β = 0 → ∃ (N : ℕ) (S P : Matrix (Fin N) (Fin N) (MvPolynomial τ ℤ)), N ≤ n ^ 2 ∧
      (∀ i j, aux_sym_388 (2 * n) (S i j) ∧ aux_sym_388 (2 * n) (P i j)) ∧
      S.charpoly.eval₂ (aeval y).toRingHom (α + β) = 0 ∧ P.charpoly.eval₂ (aeval y).toRingHom (α * β) = 0

def AuxNs3825 : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (s : ℕ) (c : MvPolynomial τ ℤ)
  (W : Polynomial (MvPolynomial τ ℤ)) (x : K), aux_sym_388 s c → aeval y c ≠ 0 → W.Monic → AuxNs4315 s W →
    W.eval₂ (aeval y).toRingHom (aeval y c * x) = 0 → aux_sym_9536 ((s + 2) ^ 2) y x

def auxDef_6370 : Prop :=
  AuxNs2829 → mvpolyPolyAevalDef_19 → mvpolyMatrixCardDef_7 → AuxNs3550 → AuxNs3825 → auxDef_8281

end aux_sym_5167.V.aux_sym_7037.AuxNs32

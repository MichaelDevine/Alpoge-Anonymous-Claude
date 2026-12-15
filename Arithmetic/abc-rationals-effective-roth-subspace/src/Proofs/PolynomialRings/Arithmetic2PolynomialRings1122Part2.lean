import Proofs.WittSubspace.WittSubspaceNs70CoeffEq564Part2
import Proofs.CoreArithmetic.Arithmetic2CalculusMvpolyPolyDerivPart2

section

namespace Arithmetic2
open WittSubspaceNs70

def polynomialRingsDef_1122 (s : ℕ) (supp_coeff_eq_lem_2 kf : ℕ → ℕ) (d t : ℕ) : ℕ := polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) s (idealNormIdealDiscrDef_2 s d t) (supp_coeff_eq_lem_2 (idealNormIdealDiscrDef_2 s d t)) (kf (idealNormIdealDiscrDef_2 s d t))

def IsCardLePred14 (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → PolynomialRingsNs32 ι κ φ n s k (B k) (B k)
def IsMvpolyPolyCardExistsPred34 (s : ℕ) (supp_coeff_eq_lem_2 kf : ℕ → ℕ) : Prop := ∀ l, IsArtinGaloisPropPred28 s l (supp_coeff_eq_lem_2 l) (kf l)

theorem PolynomialRingsNs32.mono {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : PolynomialRingsNs32 ι κ φ n s k J₀ Q) (matrix_eq_zero_lem_168 : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : PolynomialRingsNs32 ι κ φ n s k J₁ Q₁ := by
  intro J z ρ u g τ γ M h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628
  have witt_subspace_prop_of_exp_tot_deg_lem : ∀ {f : MvPolynomial ι ℤ}, ArtinGaloisNs60 k Q₁ J f → ArtinGaloisNs60 k Q J f := fun hf =>
    ⟨hf.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (log_le_lem_1324 _)).trans (hf.2 a)⟩
  exact h J z ρ u g τ γ M ((Nat.cast_le.2 matrix_eq_zero_lem_168).trans h1) h2 (fun i => ⟨witt_subspace_prop_of_exp_tot_deg_lem (h3 i).1, (h3 i).2⟩)
    (fun j hj => ⟨fun f => ⟨witt_subspace_prop_of_exp_tot_deg_lem ((h4 j hj).1 f).1, ((h4 j hj).1 f).2⟩, (h4 j hj).2⟩) h5 core_arithmetic_eq_lem_23628

end Arithmetic2

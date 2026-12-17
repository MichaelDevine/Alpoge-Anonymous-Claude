import Proofs.General.AuxModule54
import Proofs.Matrix.MatrixComplexNorm
import Proofs.Matrix.MatrixDetComplex7

namespace AuxNs4304

open AuxNs2092.K aux_sym_5167.aux_sym_6953 MvPolynomial AuxNs2315

def complexDef_553 (g M : ℕ) : Set (aux_sym_10374 g M → ℂ) :=
  {p | ∃ τ, AuxNs1421 τ ∧ ∃ c : ℂ, c ≠ 0 ∧ p = c • matrixComplexDef_138 M τ}

def auxDef_1604 (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) + 2 * 12 ^ (4 * (g + 1).factorial * g) +
  M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) + (g + 2) ^ 2

noncomputable def finsetSumDef_41 {K : Type} [CommRing K] {g : ℕ} (M : ℕ) (ζ : K) (b : aux_sym_10374 g M) :
    MvPowerSeries (Sym2 (Fin g)) K := fun d =>
  ∑ v ∈ Fintype.piFinset fun _ : Fin g => Finset.Icc (-d.degree : ℤ) d.degree with
    (∀ i, (M : ℤ) ∣ v i - (b.1 i : ℕ)) ∧ ∀ i j, d s(i, j) = (v i + v j).natAbs ^ 2,
      ζ ^ ((∑ i, v i * (b.2 i : ℕ)) % M ^ 2).toNat

def mvpolyComplexEvalDef_15 : Prop := ∀ g M : ℕ, aux_sym_5756 g ≤ M → 4 ∣ M → ∀ p : aux_sym_10374 g M → ℂ, p ∈ complexDef_553 g M ↔
  (∃ χ, AuxNs1392 χ ∧ ∀ c, p (χ c) ≠ 0) ∧ ∀ G : MvPolynomial _ ℂ, G.IsHomogeneous (aux_decl_865 (auxDef_1604 g M)) →
    (∀ q ∈ complexDef_553 g M, eval q G = 0) → eval p G = 0

def mvpolyComplexCoeffDef_18 : Prop := ∀ g M : ℕ, aux_sym_5756 g ≤ M → 4 ∣ M → ∀ (k : ℕ) (G : MvPolynomial (aux_sym_10374 g M) ℂ),
  G.IsHomogeneous k → ((∀ q ∈ complexDef_553 g M, eval q G = 0) ↔ ∀ d : _ →₀ ℕ, d.degree ≤ auxDef_1604 g M ^ 3 * k →
    MvPowerSeries.coeff d (aeval (finsetSumDef_41 M (ex (2 / M ^ 2))) G) = 0)

def ringHomComplexDef_67 : Prop := ∀ g M : ℕ, aux_sym_5756 g ≤ M → 4 ∣ M → ∀ (K : Type) [Field K] (i s : K →+* ℂ),
  (∃ ζ : K, IsPrimitiveRoot ζ (M ^ 2)) → ∃ (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ),
    (∀ c, ε c ^ M = 1) ∧ ∀ y : aux_sym_10374 g M → K, i ∘ y ∈ complexDef_553 g M →
      ∃ q ∈ complexDef_553 g M, ∀ c, s (y c) = ε c * q (σ c)

def _root_.AuxNs2315.System.auxDef_210 {σ ι S γ : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ}
    (X : System σ ι S B) (χ : γ → ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ≠ 0) ∧ ∀ ξ ∈ X.reduced, (∀ c, δ * ‖X.value s ξ‖ ≤ ‖X.value s ξ (χ c)‖) → ξ ∈ K

end AuxNs4304

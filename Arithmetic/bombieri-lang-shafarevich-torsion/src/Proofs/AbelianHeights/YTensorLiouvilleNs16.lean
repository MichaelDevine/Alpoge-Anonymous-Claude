import Mathlib
set_option autoImplicit false

namespace MatrixLinearNs2160.Y
open MvPolynomial
noncomputable section
structure TensorLiouvilleNs16 (K : Type) [Field K] (M δ β r : ℕ) where
  G : Fin r → MvPolynomial (Fin (M + 1)) K
  F : Fin (M + 1) → MvPolynomial (Fin (M + 1)) K
  prop_fld_2126 : ∀ i, (G i).IsHomogeneous β
  artin_galois_eq_lem_1890 : ∀ j, (F j).IsHomogeneous δ
namespace TensorLiouvilleNs16
variable {K : Type} [Field K] {M δ β r r' : ℕ} (f : TensorLiouvilleNs16 K M δ β r)
def ArtinGaloisNs2186 {L : Type} [Field L] [Algebra K L] (x : Fin (M + 1) → L) : Prop := ∀ i, aeval x (f.G i) = 0
def arithmeticAction {L : Type} [Field L] [Algebra K L] (x : Fin (M + 1) → L) : Fin (M + 1) → L := fun j => aeval x (f.F j)
def PolynomialRingsNs2168 (P : MvPolynomial (Fin (M + 1)) (AlgebraicClosure K)) : Prop := ∀ x, f.ArtinGaloisNs2186 x → eval x P = 0
structure MatrixLinearNs2040 : Prop where
  complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : ∀ P Q, f.PolynomialRingsNs2168 (P * Q) → f.PolynomialRingsNs2168 P ∨ f.PolynomialRingsNs2168 Q
  lin : ∀ P, f.PolynomialRingsNs2168 P → P.IsHomogeneous 1 → P = 0
  matrix_linear_prop_lem_2132 : ∀ P Q n (c : Fin n → MvPolynomial (Fin (M + 1)) (AlgebraicClosure K)), ¬ f.PolynomialRingsNs2168 Q → (∀ i, (c i).IsHomogeneous (n - i)) →
    f.PolynomialRingsNs2168 (P ^ n + ∑ i, c i * P ^ i.1 * Q ^ (n - i)) → ∃ L, L.IsHomogeneous 1 ∧ f.PolynomialRingsNs2168 (P - L * Q)
  maps : ∀ x : Fin (M + 1) → AlgebraicClosure K, f.ArtinGaloisNs2186 x → f.ArtinGaloisNs2186 (f.arithmeticAction x) ∧ (f.arithmeticAction x = 0 → x = 0)
def ArtinGaloisNs4 (u : GL (Fin (M + 1)) K) (g : TensorLiouvilleNs16 K M δ β r') : Prop := ∃ c : AlgebraicClosure K, c ≠ 0 ∧ ∀ x : Fin (M + 1) → AlgebraicClosure K,
  (g.ArtinGaloisNs2186 ((u.1.map (algebraMap K _)).mulVec x) ↔ f.ArtinGaloisNs2186 x) ∧
    (f.ArtinGaloisNs2186 x → g.arithmeticAction ((u.1.map (algebraMap K _)).mulVec x) = c • (u.1.map (algebraMap K _)).mulVec (f.arithmeticAction x))
variable [NumberField K]
def abelianHeightsDef_12 (x : Fin (M + 1) → K) : ℝ := Filter.atTop.limUnder fun n => Height.logHeight (f.arithmeticAction^[n] x) / (δ : ℝ) ^ n
def size : ℝ := Height.logHeight fun o : Option ((Fin r ⊕ Fin (M + 1)) × (Fin (M + 1) → Fin (β + δ + 1))) =>
  o.elim 1 fun p => (Sum.elim f.G f.F p.1).coeff (Finsupp.equivFunOnFinite.symm fun j => p.2 j)
end TensorLiouvilleNs16
def IsMvpolyPolyFinrankExistsPred102 : Prop := ∀ M δ β r d, 1 ≤ M → 2 ≤ δ → ∃ (c : ℝ) (e : ℕ), 0 < c ∧ ∀ (K : Type) [Field K] [NumberField K] (f : TensorLiouvilleNs16 K M δ β r),
  f.MatrixLinearNs2040 → Module.finrank ℚ K ≤ d → ∃ (r' : ℕ) (u : GL (Fin (M + 1)) K) (g : TensorLiouvilleNs16 K M δ β r') (H : MvPolynomial (Fin (M + 1)) K), f.ArtinGaloisNs4 u g ∧
    H.IsHomogeneous e ∧ ¬ f.PolynomialRingsNs2168 (map (algebraMap K _) H) ∧
      ∀ x : Fin (M + 1) → K, x ≠ 0 → f.ArtinGaloisNs2186 x → eval x H ≠ 0 → c * (1 + g.size) ≤ f.abelianHeightsDef_12 x

end
end MatrixLinearNs2160.Y

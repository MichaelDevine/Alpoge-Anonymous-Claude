import Proofs.AbelianHeights.YTensorLiouvilleNs16
import Proofs.AbelianHeights.MatrixLinearNs2160ConvexMeasurePerm
set_option autoImplicit false

namespace PolynomialRingsNs1198
open MvPolynomial MatrixLinearNs2160.Y

def IsMvpolyPolyFinrankExistsPred102 : Prop := ∀ M δ β r, 1 ≤ M → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : TensorLiouvilleNs16 K M δ β r), f.MatrixLinearNs2040 →
  ∃ (r' : ℕ) (u : GL (Fin (M + 1)) K) (g : TensorLiouvilleNs16 K M δ β r') (H : MvPolynomial (Fin (M + 1)) K), f.ArtinGaloisNs4 u g ∧
    (∃ e ≤ ack 7 (M + δ + β + Module.finrank ℚ K), H.IsHomogeneous e) ∧ ¬ f.PolynomialRingsNs2168 (map (algebraMap K _) H) ∧ ∀ x : Fin (M + 1) → K, x ≠ 0 →
      f.ArtinGaloisNs2186 x → eval x H ≠ 0 → 1 + g.size ≤ (ack 7 (M + δ + β + Module.finrank ℚ K) : ℕ) * f.abelianHeightsDef_12 x
def Lang : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : PolynomialRingsNs2312.PolynomialRingsNs582 K N δ) (x : Fin (N + 1) → K),
  (∀ (G : MvPolynomial (Fin (N + 1)) K) e, G ≠ 0 → G.IsHomogeneous e → ∃ n, eval (f.arithmeticAction^[n] x) G ≠ 0) →
    ∃ (u : GL (Fin (N + 1)) K) (g : PolynomialRingsNs2312.PolynomialRingsNs582 K N δ), (∀ y, g.arithmeticAction (u.1.mulVec y) = u.1.mulVec (f.arithmeticAction y)) ∧
      1 + MatrixLinearNs2160.size g ≤ (ack 8 (N + δ + Module.finrank ℚ K) : ℕ) * f.abelianHeightsDef_12 x

end PolynomialRingsNs1198

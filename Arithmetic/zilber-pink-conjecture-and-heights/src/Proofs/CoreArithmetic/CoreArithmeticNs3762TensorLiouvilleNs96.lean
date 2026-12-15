import Proofs.CoreArithmetic.CoreArithmeticNs3762CoreArithmeticNs3258

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3762

variable {p : ℕ} [Fact p.Prime] {v : CoreArithmeticNs226 p} {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8}
def TensorLiouvilleNs96 (𝒜 : ∀ M, Set (ComplexAnalyticNs64 v C s M)) : Prop := ∀ L M, L ∣ 3 * M → M.Coprime p → ∀ b ∈ 𝒜 L, ∀ x' y E', b.ArtinGaloisNs2186 x' y E' →
  ∃ a ∈ 𝒜 (3 * M), ∃ x η c, (∃ E, a.ArtinGaloisNs2186 x y E) ∧ RingHom.comp x η = x' ∧ Over a b η c 1

end PureShimura.CoreArithmeticNs3762

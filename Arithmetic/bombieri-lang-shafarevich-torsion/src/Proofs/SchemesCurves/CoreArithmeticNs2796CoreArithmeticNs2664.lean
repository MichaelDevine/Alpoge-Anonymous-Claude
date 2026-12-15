import Proofs.ArtinGalois.TArtinGaloisEq
import Proofs.WittSubspace.TAbelianHeightsNs22
import Proofs.CoreArithmetic.CoreArithmeticNs1650CoreArithmeticLt

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix CategoryTheory AlgebraicGeometry
noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {K M : AlgClosureLoc10} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g : ℕ}

abbrev CoreArithmeticNs2664 (A : SchemesCurvesNs602 K) (e : AlgebraicNumbers →+* ℂ) := ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))

abbrev val_lt_lem_128 (A : SchemesCurvesNs602 K) {σ : RingAut ℂ} (h : ∀ z ∈ K, σ (e z) = e z) : CoreArithmeticNs2664 A e →+ CoreArithmeticNs2664 A e :=
  ArtinGaloisNs1088.map A (σ : ℂ →+* ℂ) (artin_galois_eq_lem_5448 h)

structure SchemesCurvesNs116 (A : SchemesCurvesNs602 K) (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ CoreArithmeticNs2664 A e) : Prop where
  dim : SchemesCurvesNs36.dim A = g
  sg : MatrixLinearNs1282 Ω
  ker : j.ker ≤ CoreArithmeticNs1946 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ CoreArithmeticNs1946 g, j (m • l) = 0
  exp : ∃ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : _) (N : Matrix (Fin g) (Fin g) ℂ),
    SchemesCurvesStruct78 t u ∧ N.det ≠ 0 ∧ ∀ a, j a = u (N *ᵥ convex_measure_exists_lem_240 Ω a)

structure CoreArithmeticNs1276 (A : SchemesCurvesNs602 K) (X : Ab M e ε (Fin g)) (π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A) : Prop where
  le : K ≤ M
  ker : π.ker ≤ MatrixLinearNs2444 _ ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ MatrixLinearNs2444 _, π (m • l) = 0
  combinatorics_graph_eq_lem_462 : ∀ P, IsOfFinAddOrder P → P ∈ π.range
  galois_mem_lem_4 : ∀ (γ : CoreArithmeticNs92 M) (σ : CoreArithmeticNs92 K), σ.1 = γ.1 → ∀ a a' : PolynomialRingsStruct384 (Fin g), σ • π a = π a' → X.Φ γ a = a'
  matrix_linear_eq_lem_6810 : ∃ j, SchemesCurvesNs116 A X.Ω j ∧ ∀ a, ArtinGaloisNs1088.map A e rfl (π a) = j (linear_recurrence_eq_of_computable_lem a)

end CoreArithmeticNs1650.CoreArithmeticNs2796

end

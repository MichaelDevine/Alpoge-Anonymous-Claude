module
public import Proofs.ArtinGalois.LogCotangentMatrixLinearNs708
public import Proofs.MatrixLinear.LogCotangentDeriv96
public import Proofs.ArtinGalois.ArtinGaloisNs2250MvpolyPolyEq
public import Proofs.MatrixLinear.MatrixLinearNs1302ArtinGaloisEq
public import Proofs.PolynomialRings.PolynomialRingsNs846PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs708
open NumberField MvPolynomial
variable (S : MatrixLinearNs708) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

instance : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
instance : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective

theorem convex_measure_eq_of_measurable_lem_46 {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K) (hi : Function.Injective i)
    (φ : A →ₐ[S.E] L) : ∃ J : AddSubgroup (S.G.CoreArithmeticNs62 K × S.G.CoreArithmeticNs62 L),
      (∀ P p, (P, p) ∈ J ↔ ∃ z : Fin (S.r + 1) → A, P.ConvexMeasureNs74 (fun l => i (z l)) ∧ p.ConvexMeasureNs74 fun l => φ (z l)) ∧
      ∀ c, (S.const K c, S.const L c) ∈ J := by
  exact ArtinGaloisNs1294.convex_measure_eq_of_measurable_lem_46 S i hi φ

theorem matrix_linear_prop_lem_1904 {P : S.G.CoreArithmeticNs62 K} {p : S.G.CoreArithmeticNs62 L} (h : P.Specialises S.E p) (n : ℤ) :
    (n • P).Specialises S.E (n • p) := by
  exact ArtinGaloisNs1294.matrix_linear_prop_lem_1904 S h n

theorem matrix_linear_iff_lem_322 (P : S.G.CoreArithmeticNs62 K) (δ : S.G.CoreArithmeticNs62 L) :
    S.IsMvpolyPolyEqZeroPred46 (S.abelianHeightsDef_224 P) δ ↔ P.Specialises S.E δ := by
  exact ArtinGaloisNs1294.matrix_linear_iff_lem_322 S P δ

theorem core_arithmetic_exists_lem_110 (P : S.G.CoreArithmeticNs62 K) : ∃ (K₀ : IntermediateField S.E K) (P₀ : S.G.CoreArithmeticNs62 K₀),
    S.CoreArithmeticNs18 P₀ ∧ S.G.map S.homogeneous (K₀.val.restrictScalars S.k) P₀ = P := by
  exact ArtinGaloisNs1294.core_arithmetic_exists_lem_110 S P

theorem CoreArithmeticNs18.artin_galois_eq_lem_5068 {P : S.G.CoreArithmeticNs62 K} (h : S.CoreArithmeticNs18 P) {ξ b} (hξ : P.ConvexMeasureNs74 ξ) (hb : ξ b = 1) :
    IntermediateField.adjoin S.E (Set.range ξ) = ⊤ := by
  exact ArtinGaloisNs1294.CoreArithmeticNs18.artin_galois_eq_lem_5068 S h hξ

theorem matrix_linear_eq_lem_944 (f : K →ₐ[S.E] L) (P : S.G.CoreArithmeticNs62 K) :
    S.abelianHeightsDef_224 (S.G.map S.homogeneous (f.restrictScalars S.k) P) = S.abelianHeightsDef_224 P := by
  exact ArtinGaloisNs1294.matrix_linear_eq_lem_944 S f P

theorem CoreArithmeticNs18.matrix_linear_eq_of_mvpoly_poly_lem_40 {P : S.G.CoreArithmeticNs62 K} (h : S.CoreArithmeticNs18 P) {Q : S.G.CoreArithmeticNs62 L} (hPQ : P.Specialises S.E Q)
    (hQP : Q.Specialises S.E P) : ∃ f : K →ₐ[S.E] L, S.G.map S.homogeneous (f.restrictScalars S.k) P = Q := by
  exact ArtinGaloisNs1294.CoreArithmeticNs18.matrix_linear_eq_of_mvpoly_poly_lem_40 S h hPQ hQP

theorem artin_galois_iff_lem_514 (P : S.G.CoreArithmeticNs62 K) (b : S.G.CoreArithmeticNs62 S.E) :
    b ∈ S.artinGaloisDef_1462 P ↔ ∀ p ∈ S.abelianHeightsDef_224 P, p + b ∈ S.abelianHeightsDef_224 P := by
  exact ArtinGaloisNs2250.artin_galois_iff_lem_514 S P b

theorem CoreArithmeticNs18.core_arithmetic_prop_lem_1742 {P : S.G.CoreArithmeticNs62 K} (h : S.CoreArithmeticNs18 P) :
    ∃ τ : Multiplicative (S.artinGaloisDef_1462 P) →* (K ≃ₐ[S.E] K), ∀ b : S.artinGaloisDef_1462 P,
      S.G.map S.homogeneous ((τ (.ofAdd b) : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b := by
  exact ArtinGaloisNs2250.CoreArithmeticNs18.core_arithmetic_prop_lem_1742 S h

theorem _root_.Corollaries.LogCotangent.MatrixLinearNs18.prime_eq_lem_4 {A M X : Type} [AddCommGroup A] [Group M] [MulAction M X]
    {H : AddSubgroup A} (hH : MatrixLinearNs18 H) (τ : Multiplicative H →* M) {x : X}
    (hx : (Set.range fun b => τ b • x).Finite) (b : Multiplicative H) : τ b • x = x := by
  exact PolynomialRingsNs846.polynomial_rings_eq_lem_1280 hH τ hx b

theorem submodule_iff_lem_166 (D : Derivation S.E K K) (c : S.G.CoreArithmeticNs62 S.E) : S.artinGaloisDef_1510 D (S.const K c) = 0 := by
  exact MatrixLinearNs1302.submodule_iff_lem_166 S D c

theorem submodule_iff_lem_58 (f : K →ₐ[S.E] L) {n : Type} [Finite n] (P : n → S.G.CoreArithmeticNs62 K) (v : n → Fin S.ω.g → L) :
    (∃ D : Derivation S.E L L, ∀ i, S.artinGaloisDef_1510 D (S.G.map S.homogeneous (f.restrictScalars S.k) (P i)) = v i) ↔
      v ∈ Submodule.span L (Set.range fun (D : Derivation S.E K K) i a => f (S.artinGaloisDef_1510 D (P i) a)) := by
  exact MatrixLinearNs1302.submodule_iff_lem_58 S f P v

theorem matrix_linear_eq_lem_11296 (f : K →ₐ[S.E] L) (P : S.G.CoreArithmeticNs62 K) (v : Fin S.ω.g → S.E) :
    (∃ D : Derivation S.E L L, S.artinGaloisDef_1510 D (S.G.map S.homogeneous (f.restrictScalars S.k) P) =
      fun a => algebraMap S.E L (v a)) ↔ ∃ D : Derivation S.E K K, S.artinGaloisDef_1510 D P = fun a => algebraMap S.E K (v a) := by
  exact MatrixLinearNs1302.matrix_linear_eq_lem_11296 S f P v

theorem lin_indep_submodule_sum_iff_lem (P : S.G.CoreArithmeticNs62 K) : ∃ (m p : ℕ) (e : Fin m → Fin S.ω.g → S.E)
    (lam : Fin p → Fin S.ω.g → S.E), LinearIndependent S.E e ∧
      (∀ v, (∃ D, S.artinGaloisDef_1510 D P = fun a => algebraMap S.E K (v a)) ↔ v ∈ Submodule.span S.E (Set.range e)) ∧
      ∀ (M : Type) [Field M] [Algebra S.E M] (v : Fin S.ω.g → M), (∀ i, ∑ a, lam i a • v a = 0) ↔
        v ∈ Submodule.span M (Set.range fun j a => algebraMap S.E M (e j a)) := by
  exact MatrixLinearNs1302.lin_indep_submodule_sum_iff_lem S P

theorem core_arithmetic_eq_lem_24950 (σ τ : S.E ≃ₐ[S.k] S.E) : S.arithmeticAction (σ * τ) = S.arithmeticAction σ * S.arithmeticAction τ := by
  exact PolynomialRingsNs846.core_arithmetic_eq_lem_24950 S σ τ

theorem core_arithmetic_eq_lem_248 : S.arithmeticAction 1 = 1 := by
  exact PolynomialRingsNs846.core_arithmetic_eq_lem_248 S

theorem polynomial_rings_ne_zero_lem_404 (σ : S.E ≃ₐ[S.k] S.E) (p : S.G.CoreArithmeticNs62 S.E) : ∃ j : ℕ, j ≠ 0 ∧ (S.arithmeticAction σ ^ j) p = p := by
  exact PolynomialRingsNs846.polynomial_rings_ne_zero_lem_404 S σ p

theorem artin_galois_mem_lem_652 (O : ValuationSubring S.E) {p : S.G.CoreArithmeticNs62 S.E} {x} (h : p.ConvexMeasureNs74 x) :
    S.Integral O p ↔ IntegralAt S.ω.Λ O x := by
  exact PolynomialRingsNs846.artin_galois_mem_lem_652 S O h

theorem PolynomialRingsNs1150.abs_ne_zero_of_finrank_lem {H₀ H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)} (h : S.PolynomialRingsNs1150 H₀ H) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ p ∈ H, n • p ∈ H₀ := by
  exact PolynomialRingsNs846.PolynomialRingsNs1150.abs_ne_zero_of_finrank_lem S h

end Corollaries.LogCotangent.MatrixLinearNs708

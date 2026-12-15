import Proofs.SchemesCurves.CoreArithmeticNs2522LocalRing
import Proofs.SchemesCurves.CoreArithmeticNs2522WittSubspaceNs1084
import Proofs.SchemesCurves.CoreArithmeticNs2522MatrixLinearNs726
import Proofs.MatrixLinear.CoreArithmeticNs2522Submodule188

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 NumberField CategoryTheory AlgebraicGeometry MvPolynomial CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix TensorProduct

def IsPolynomialRingsExistsPred96 {K : AlgClosureLoc10} [NumberField K] (A : SchemesCurvesNs602 K) (w : ArtinGaloisNs2550 K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (localRing w)))), IsProper G.X.hom ∧ Smooth G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (specMap (localRing w).subtype)).mapGrp.obj G)

def IsPolynomialRingsEqPred1554 (S : ℕ → Prop) : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K) (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w),
  S E.p → ArtinGaloisNs3078 A w → IsPolynomialRingsExistsPred96 A w

def CoreArithmeticNs18 {F ι : Type} [Field F] (R : Subring F) (x : ι → F) (ν : F) : Prop :=
  ν ≠ 0 ∧ (∀ i, x i / ν ∈ R) ∧ ∃ j, x j ≠ 0 ∧ ν / x j ∈ R

structure PolynomialRingsNs1814 {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {ι F : Type} [Field F] (c : WittSubspaceNs1084 A.X ι) (O : Subring K) (π : O)
    (i : K →+* F) (R : Subring F) : Prop where
  sub : ∀ (P Q : ArtinGaloisNs1088 A i) x y, c.SchemesCurvesNs414 P.artinGaloisDef_16 x → c.SchemesCurvesNs414 Q.artinGaloisDef_16 y → CoreArithmeticNs18 R x 1 →
    CoreArithmeticNs18 R y 1 → ∃ z, c.SchemesCurvesNs414 (P - Q).artinGaloisDef_16 z ∧ CoreArithmeticNs18 R z 1
  reduced : ∀ (Φ Ψ : MvPolynomial ι O) n m, Φ.IsHomogeneous n → Ψ.IsHomogeneous (n * m) →
    (∀ (P : CoreArithmeticNs1034 A) y, c.SchemesCurvesNs414 P.artinGaloisDef_16 y → aeval y (map O.subtype (Φ ^ m - C π * Ψ)) = 0) →
    ∀ (P : ArtinGaloisNs1088 A i) x, c.SchemesCurvesNs414 P.artinGaloisDef_16 x → CoreArithmeticNs18 R x 1 → eval₂ (i.comp O.subtype) x Φ / i π ∈ R

def PolynomialRingsStruct58 {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {ι : Type} (c : WittSubspaceNs1084 A.X ι) (O : Subring K) (π : O) : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] [Countable F] [IsDomain (F ⊗[K] AlgebraicNumbers)] (R : Subring F) [IsLocalRing R],
    R.comap (algebraMap K F) = O → PolynomialRingsNs1814 c O π (algebraMap K F) R

def IsIrredEqPred2 : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K) (w : ArtinGaloisNs2550 K) (ι : Type) [Fintype ι]
  (c : WittSubspaceNs1084 A.X ι) π, Irreducible π → PolynomialRingsStruct58 c (localRing w).toSubring π → IsPolynomialRingsExistsPred96 A w

def IsPolynomialRingsEqPred872 : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K) (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w) (e : AlgebraicNumbers →+* ℂ)
  (ι : Type) (c : WittSubspaceNs1084 A.X ι) π, (∀ (R : Subring ℂ) [IsLocalRing R], R.comap e = (valPrimeDef E.e).toSubring →
    PolynomialRingsNs1814 c (localRing w).toSubring π (e.comp (algebraMap K AlgebraicNumbers)) R) → PolynomialRingsStruct58 c (localRing w).toSubring π

def IsMatrixEqPred10 : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (A B : SchemesCurvesNs602 K) (w : ArtinGaloisNs2550 K), Isomorphic A B →
  IsPolynomialRingsExistsPred96 B w → IsPolynomialRingsExistsPred96 A w

section
variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

def IsMatrixPropPred10 (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (T : V (Fin g) →ₗ[ℝ] V (Fin h)) :
    Prop := (∃ M : Matrix _ _ ℂ, ∀ a, convex_measure_exists_lem_240 W (T a) = M *ᵥ convex_measure_exists_lem_240 Ω a) ∧ ∀ a, ∃ b, T (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem b

structure PolynomialRingsNs1366.CoreArithmeticNs1690 (X : PolynomialRingsNs1366 g k Γ) (W : Matrix (Fin h) (Fin h) ℂ)
    (N Q' : V (Fin g) →ₗ[ℝ] V (Fin h)) (Q : V (Fin h) →ₗ[ℝ] V (Fin g)) (q n : ℕ) : Prop where
  absDef_314 : MatrixLinearNs1282 W
  nat_deg_ne_zero_of_coeff_lem : IsMatrixPropPred10 X.Ω W N ∧ IsMatrixPropPred10 X.Ω W Q' ∧ IsMatrixPropPred10 W X.Ω Q
  retract : ∀ a, Q (N a) = a
  matrix_linear_mem_lem_2820 : ∀ l ∈ X.lattice, ∃ m, N (linear_recurrence_eq_of_computable_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem m
  combinatorics_graph_eq_lem_462 : ∀ m, ∃ l ∈ X.lattice, Q (polynomial_rings_ne_zero_of_matrix_abs_lem m) = linear_recurrence_eq_of_computable_lem l
  ne_zero : q ≠ 0
  pullback : ∀ a b, sym (N a) (N b) = q * sym a b
  adjoint : ∀ a b, sym (Q' a) b = q * sym a (Q b)
  square : ∀ a, Q (Q' a) = n • a

def CoreArithmeticNs76 (r : ℕ) (W : Matrix (Fin h) (Fin h) ℂ) (κ : ℂ) (R : Subring ℂ) : Prop :=
  (r : ℂ)⁻¹ ∈ R ∧ (∀ t : ℚ, ex t ∈ R) ∧ ∀ a : PolynomialRingsStruct384 (Fin h),
    CoreArithmeticNs18 R (fun b : MatrixLinearNs1568 (Fin h) r => κ * CoreArithmeticNs1748 W (linear_recurrence_eq_of_computable_lem (a + polynomialRingsDef_1072 b))) 1

def PolynomialRingsNs1366.IntegralAt (X : PolynomialRingsNs1366 g k Γ) (r : ℕ) (R : Subring ℂ) (F : V (Fin g) → ℂ) : Prop :=
  ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (linear_recurrence_eq_of_computable_lem a) ∈ R

structure PolynomialRingsNs1366.MatrixLinearNs1742 (X : PolynomialRingsNs1366 g k Γ) (r d : ℕ) (R : Subring ℂ) {ι : Type} [Fintype ι]
    (ψ : ι → V (Fin g) → ℂ) : Prop where
  form : ∀ i, MatrixLinearNs1424 X.Ω X.lattice d (ψ i)
  integral : ∀ i, X.IntegralAt r R (ψ i)
  matrix_linear_eq_zero_of_matrix_sum_lem : ∀ F, MatrixLinearNs1424 X.Ω X.lattice d F → ∃ c : ι → ℂ, F = ∑ i, c i • ψ i ∧ (X.IntegralAt r R F → ∀ i, c i ∈ R)

def PolynomialRingsNs1366.ArtinGaloisCoreNs2 (X : PolynomialRingsNs1366 g k Γ) (r : ℕ) (e : AlgebraicNumbers →+* ℂ) {p : ℕ} [Fact p.Prime]
    (ι : AlgebraicNumbers →+* PadicAlgCl p) : Prop := ∀ (σ : Γ) (s : RingAut AlgebraicNumbers), (∀ z, σ.1 (e z) = e (s z)) → IsNormAbsPrimeLePred ι 1 s →
      ∀ (j : ℕ) y, r ^ j • y = 0 → X.action σ y = y

def PolynomialRingsNs1366.IsPolynomialRingsExistsPred4 (X : PolynomialRingsNs1366 g k Γ) (e : AlgebraicNumbers →+* ℂ) : Prop := ∀ n : ℕ, n ≠ 0 → ∃ S : Finset AlgebraicNumbers, ∀ σ : Γ,
  (∀ z ∈ S, σ.1 (e z) = e z) → ∀ y, n • y = 0 → X.action σ y = y

end

def IsMatrixExistsPred108 (r : ℕ) : Prop := ∀ g h k Γ (X : PolynomialRingsNs1366 g k Γ) (W : Matrix (Fin h) (Fin h) ℂ) N Q' Q q n κ
  (R₀ R : Subring ℂ) [IsLocalRing R] (m : ℕ) (ψ : Fin m → V (Fin g) → ℂ), X.CoreArithmeticNs1690 W N Q' Q q n →
  CoreArithmeticNs76 r W κ R₀ → R₀ ≤ R → X.MatrixLinearNs1742 r ((16 * r ^ 2 * q) ^ 2) R₀ ψ → ∀ a μ, CoreArithmeticNs18 R (ψ · a) μ →
    (∀ b ν, CoreArithmeticNs18 R (ψ · b) ν → ∃ ξ, CoreArithmeticNs18 R (ψ · (a - b)) ξ) ∧ ∀ d F,
      MatrixLinearNs1424 X.Ω X.lattice (d * (16 * r ^ 2 * q) ^ 2) F → X.IntegralAt r R₀ F → F a / μ ^ d ∈ R

def IsMatrixPrimeExistsPred (r : ℕ) : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (e : AlgebraicNumbers →+* ℂ) g k
  (X : PolynomialRingsNs1366 g k (ConvexMeasureConeNs2 (e '' K))) (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p), ¬ p ∣ r →
  X.ArtinGaloisCoreNs2 r e ι → X.IsPolynomialRingsExistsPred4 e →
  ∃ (W : Matrix (Fin (8 * g)) _ ℂ) (N Q' Q q n κ : _), X.CoreArithmeticNs1690 W N Q' Q q n ∧
    CoreArithmeticNs76 r W κ ((valPrimeDef ι).toSubring.map e)

def IsIrredExistsPred2 : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (e : AlgebraicNumbers →+* ℂ) g k (X : PolynomialRingsNs1366 g k (ConvexMeasureConeNs2 (e '' K)))
  (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w) (r s : ℕ) (π : (localRing w).toSubring), 2 ≤ r → s ≠ 0 → Even s → Irreducible π →
  X.ArtinGaloisCoreNs2 r e E.e → X.IsPolynomialRingsExistsPred4 e →
  (∃ κ ≠ 0, ∀ a, κ * CoreArithmeticNs1748 X.Ω (linear_recurrence_eq_of_computable_lem a) ∈ (valPrimeDef E.e).toSubring.map e) →
  (∃ (m : ℕ) (ψ : Fin m → V (Fin g) → ℂ), X.MatrixLinearNs1742 r (s ^ 2) ((valPrimeDef E.e).toSubring.map e) ψ ∧
    ∀ σ i, CoreArithmeticNs1308 σ.1 (X.action σ) (ψ i) (ψ i)) ∧ ∀ d F, Even d → MatrixLinearNs1424 X.Ω X.lattice d F →
      (∀ σ, CoreArithmeticNs1308 σ.1 (X.action σ) F F) → ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → ∀ z, F (linear_recurrence_eq_of_computable_lem a) = e z →
        ‖E.e z‖ < 1 → F (linear_recurrence_eq_of_computable_lem a) / e (π : K) ∈ (valPrimeDef E.e).toSubring.map e

def IsPrimeExistsPred210 (r : ℕ) : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (e : AlgebraicNumbers →+* ℂ) g k
  (X : PolynomialRingsNs1366 g k (ConvexMeasureConeNs2 (e '' K))) (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p), ¬ p ∣ r →
  X.ArtinGaloisCoreNs2 r e ι → X.IsPolynomialRingsExistsPred4 e → ∃ κ, CoreArithmeticNs76 r X.Ω κ ((valPrimeDef ι).toSubring.map e)

def IsSubmodulePrimeExistsPred2 : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K) (e : AlgebraicNumbers →+* ℂ),
  ∃ (k : ℕ) (X : PolynomialRingsNs1366 (dim A) k (ConvexMeasureConeNs2 (e '' K))), X.IsPolynomialRingsExistsPred4 e ∧
    (∀ (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w) (r : ℕ), r.Prime → r ≠ E.p → ArtinGaloisNs3078 A w → X.ArtinGaloisCoreNs2 r e E.e) ∧
    ∀ (s m : ℕ) (ψ : Fin m → V (Fin (dim A)) → ℂ), s ≠ 0 → 16 ∣ s → (∀ i, MatrixLinearNs1424 X.Ω X.lattice (s ^ 2) (ψ i)) →
      (∀ F, MatrixLinearNs1424 X.Ω X.lattice (s ^ 2) F → F ∈ Submodule.span ℂ (Set.range ψ)) →
      (∀ σ i, CoreArithmeticNs1308 σ.1 (X.action σ) (ψ i) (ψ i)) →
      ∃ (B : SchemesCurvesNs602 K) (c : WittSubspaceNs1084 B.X (Fin m)) (u : V (Fin (dim A)) →+ ArtinGaloisNs1088 B (e.comp (algebraMap K AlgebraicNumbers))),
        Isomorphic A B ∧ Function.Surjective u ∧ ∀ a, c.SchemesCurvesNs414 (u a).artinGaloisDef_16 (ψ · a)

end CoreArithmeticNs2522

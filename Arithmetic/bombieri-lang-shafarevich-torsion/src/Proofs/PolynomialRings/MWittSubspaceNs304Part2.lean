import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
set_option autoImplicit false

namespace MatrixLinearNs2554.M
end MatrixLinearNs2554.M
namespace CoreArithmeticNs1970.M
open MatrixLinearNs2554 MatrixLinearNs2554.M
variable [MatrixLinearNs16]
open MvPolynomial IntermediateField ArtinGaloisNs3042 PolynomialRingsNs MatrixLinearNs2160 PolynomialRingsNs1172 Arithmetic2.V.EffectiveForm
open PolynomialRingsNs1172.C (matrixLinearDef_1116 IsArtinGaloisEqPred256 PolynomialRingsNs1004)
open Fintype (card)
noncomputable section
abbrev WittSubspaceNs304 (N d : ℕ) := Fin (N + 1) → Fin (d + 1)
section
variable {M κ δ : ℕ} {K : Type} [Field K]
def polynomialRingsDef_188 : ArtinGaloisNs1316 (κ + 1) K →ₐ[K] ArtinGaloisNs1316 κ K := bind₁ (Fin.cons 1 X)
def idealSumDef (e : Fin (κ + 1) ↪ Fin (M + 1)) (n : Fin (M + 1) → K) : ArtinGaloisNs1316 (κ + 1) K →ₐ[K] ArtinGaloisNs1316 M K :=
  bind₁ (Fin.cons (X (e 0)) (Fin.cons (∑ i, C (n i) * X i) fun j => X (e j.succ)))
structure ConvexMeasureNs1122 (I : Ideal (ArtinGaloisNs1316 M K)) (e : Fin (κ + 1) ↪ Fin (M + 1)) (n : Fin (M + 1) → K) (H : ArtinGaloisNs1316 (κ + 1) K)
    (A : Fin (M + 1) → ArtinGaloisNs1316 (κ + 1) K) : Prop where
  ind : ∀ P : ArtinGaloisNs1316 κ K, rename e P ∈ I → P = 0
  complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : Irreducible (polynomialRingsDef_188 H)
  key : ∀ R m, R.IsHomogeneous m → (idealSumDef e n R ∈ I ↔ polynomialRingsDef_188 H ∣ polynomialRingsDef_188 R)
  eq : ∀ i, idealSumDef e n (A i) * X (e 0) - idealSumDef e n (A (e 0)) * X i ∈ I
  off : idealSumDef e n (A (e 0)) ∉ I
end
structure PolynomialRingsNs1658 (M κ δ : ℕ) where
  (s d t : ℕ)
  e : Fin (κ + 1) ↪ Fin (M + 1)
  n : Fin (M + 1) → Fin s
  h : WittSubspaceNs304 (κ + 1) d → Fin s
  a : Fin (M + 1) → WittSubspaceNs304 (κ + 1) d → Fin s
  f : Fin (M + 1) → WittSubspaceNs304 M δ → Fin s
  c : Fin (M + 1) → Fin (M + 1) → WittSubspaceNs304 M t → Fin s
  μ : WittSubspaceNs304 (κ + 1) d
  deg : ∑ i, (μ i : ℕ) = d
  pos : (μ 1 : ℕ) ≠ 0
namespace PolynomialRingsNs1658
variable {M κ δ : ℕ} (σ : PolynomialRingsNs1658 M κ δ) {K : Type} [Field K] (b : Fin σ.s → K)
def Le (g : ℕ) : Prop := M + δ + σ.s + σ.d + σ.t ≤ g
abbrev H : ArtinGaloisNs1316 (κ + 1) K := matrixLinearDef_1116 (b ∘ σ.h)
abbrev A (i : Fin (M + 1)) : ArtinGaloisNs1316 (κ + 1) K := matrixLinearDef_1116 (b ∘ σ.a i)
abbrev F (i : Fin (M + 1)) : ArtinGaloisNs1316 M K := matrixLinearDef_1116 (b ∘ σ.f i)
abbrev π : ArtinGaloisNs1316 (κ + 1) K →ₐ[K] ArtinGaloisNs1316 M K := idealSumDef σ.e (b ∘ σ.n)
abbrev LinearRecurrenceNs142 (i : Fin (M + 1)) : ArtinGaloisNs1316 M K := X i ^ (σ.t + δ) - ∑ l, matrixLinearDef_1116 (b ∘ σ.c i l) * σ.F b l
def IsSumExistsPred2 (P : ArtinGaloisNs1316 M K) : Prop := polynomialRingsDef_188 (σ.H b) ∣ bind₁ (fun i => polynomialRingsDef_188 (σ.A b i)) P
structure PolynomialRingsNs2228 : Prop where
  one : b (σ.h σ.μ) = 1
  complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : Irreducible (polynomialRingsDef_188 (σ.H b))
  del : ¬ σ.IsSumExistsPred2 b (X (σ.e 0))
  mvpolyPolySuppDef_10 : ∀ j : Fin κ, polynomialRingsDef_188 (σ.H b) ∣ polynomialRingsDef_188 (σ.A b (σ.e j.succ)) - polynomialRingsDef_188 (σ.A b (σ.e 0)) * X j.succ
  on : σ.IsSumExistsPred2 b (bind₁ (σ.F b) (σ.π b (σ.H b)))
  eq : ∀ i, σ.IsSumExistsPred2 b (bind₁ (σ.F b) (σ.π b (σ.A b i) * X (σ.e 0) - σ.π b (σ.A b (σ.e 0)) * X i))
  off : ¬ σ.IsSumExistsPred2 b (bind₁ (σ.F b) (X (σ.e 0) * σ.π b (σ.A b (σ.e 0))))
  matrix_linear_eq_lem_3490 : ∀ i, σ.IsSumExistsPred2 b (σ.LinearRecurrenceNs142 b i)
def Ab : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L], σ.PolynomialRingsNs2228 (algebraMap K L ∘ b)
def CoreArithmeticNs90 (I : Ideal (ArtinGaloisNs1316 M K)) : Prop := Hom I ∧ ∀ P m, P.IsHomogeneous m → (P ∈ I ↔ σ.IsSumExistsPred2 b P)
def ArtinGaloisNs1958 (z : Fin (M + 1) → K) : Prop := ∃ w, eval w (polynomialRingsDef_188 (σ.H b)) = 0 ∧ eval w (polynomialRingsDef_188 (σ.A b (σ.e 0))) ≠ 0 ∧
  ∀ i, eval w (polynomialRingsDef_188 (σ.A b i)) = eval w (polynomialRingsDef_188 (σ.A b (σ.e 0))) * z i
end PolynomialRingsNs1658

def MvpolyPolyCoeffStruct60 : Prop := ∀ (K : Type) [Field K] N d, (∀ u : WittSubspaceNs304 N d → K, (matrixLinearDef_1116 u).IsHomogeneous d ∧ (∀ (L : Type) [Field L] (φ : K →+* L),
  MvPolynomial.map φ (matrixLinearDef_1116 u) = matrixLinearDef_1116 (φ ∘ u))) ∧ (∀ P : ArtinGaloisNs1316 N K, P.IsHomogeneous d → ∃ u : WittSubspaceNs304 N d → K, matrixLinearDef_1116 u = P) ∧
  (∀ P : ArtinGaloisNs1316 N K, P.totalDegree ≤ d → ∃ u : WittSubspaceNs304 (N + 1) d → K, polynomialRingsDef_188 (matrixLinearDef_1116 u) = P) ∧ ∀ u : WittSubspaceNs304 (N + 1) d → K, (polynomialRingsDef_188 (matrixLinearDef_1116 u)).totalDegree ≤ d ∧
    (∀ μ : WittSubspaceNs304 (N + 1) d, ∑ i, (μ i : ℕ) = d → (polynomialRingsDef_188 (matrixLinearDef_1116 u)).coeff (Finsupp.equivFunOnFinite.symm fun i => μ i.succ) = u μ) ∧
    ∀ α ∈ (polynomialRingsDef_188 (matrixLinearDef_1116 u)).support, ∃ μ : WittSubspaceNs304 (N + 1) d, ∑ i, (μ i : ℕ) = d ∧ ∀ i, α i = μ i.succ
def PolynomialRingsNs1888 : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] κ (χ : ArtinGaloisNs1316 κ K) (w : Fin (κ + 1) → L), Irreducible χ →
  (AlgebraicIndependent K fun j : Fin κ => w j.succ) → aeval w χ = 0 → ∀ P, aeval w P = 0 → χ ∣ P
def MvpolyPolyInjStruct4 : Prop := ∀ (R K : Type) [CommRing R] [CommRing K] (φ : R →+* K) κ (χ P : ArtinGaloisNs1316 κ R) α, Function.Injective φ → χ.coeff α = 1 →
  MvPolynomial.map φ χ ∣ MvPolynomial.map φ P → χ ∣ P

def IsPolynomialRingsIffPred : Prop := IsMatrixLinearEqPred320 fun {M κ _} D k _ => ∃ (L : Type) (_ : Field L) (_ : Algebra ArtinGaloisStruct462 L) (x : Fin (M + 1) → L) (e : Fin (κ + 1) ↪ Fin (M + 1)),
  (∀ P m, P.IsHomogeneous m → (aeval x P = 0 ↔ P ∈ D.I)) ∧ (∀ P : ArtinGaloisNs1316 κ ArtinGaloisStruct462, rename e P ∈ D.I → P = 0) ∧ x (e 0) = 1 ∧
    MatrixLinearNs2412 ArtinGaloisStruct462 (T 9 k) (fun j : Fin κ => x (e j.succ)) x
def MatrixLinearNs1244 : Prop := IsMatrixLinearEqPred320 fun {M κ _} D k _ => ∃ d ≤ T 20 k, ∃ (e : _) (n : Fin (M + 1) → ℕ) (u : WittSubspaceNs304 (κ + 1) d → ArtinGaloisStruct462)
  (a : Fin (M + 1) → WittSubspaceNs304 (κ + 1) d → ArtinGaloisStruct462) (μ : WittSubspaceNs304 (κ + 1) d), (∀ i, n i ≤ d) ∧ ConvexMeasureNs1122 D.I e (fun i => n i) (matrixLinearDef_1116 u) (fun i => matrixLinearDef_1116 (a i)) ∧
    ∑ i, (μ i : ℕ) = d ∧ (μ 1 : ℕ) ≠ 0 ∧ u μ ≠ 0
def CoreArithmeticNs3500 (U : ℝ) {ι : Type} (q : ι → PolynomialRingsStruct12) : Prop := ∀ i, ArtinGaloisNs2890.logHeightFinrankDef_2 ![1, q i] ≤ U
def MvpolyPolyStruct214 : Prop := (∀ (γ : Type) [Fintype γ] g (R : MvPolynomial γ ℤ) (c : γ → PolynomialRingsStruct12) (U : ℝ), card γ ≤ g → Bounded2 g R → 1 ≤ U → CoreArithmeticNs3500 U c →
  ArtinGaloisNs2890.logHeightFinrankDef_2 ![1, aeval c R] ≤ (T 6 g : ℕ) * U) ∧ (∀ a b : PolynomialRingsStruct12, ArtinGaloisNs2890.logHeightFinrankDef_2 ![1, a / b] ≤ ArtinGaloisNs2890.logHeightFinrankDef_2 ![1, a] + ArtinGaloisNs2890.logHeightFinrankDef_2 ![1, b]) ∧ ∀ n : ℕ, ArtinGaloisNs2890.logHeightFinrankDef_2 ![1, (n : PolynomialRingsStruct12)] ≤ n
def SumStruct4 : Prop := ∀ (α ι V : Type) [Fintype ι] [AddCommGroup V] [Module ArtinGaloisStruct462 V] (v : α → ι → PolynomialRingsStruct12) (φ : (ι → ArtinGaloisStruct462) →ₗ[ArtinGaloisStruct462] V) (u : ι → ArtinGaloisStruct462)
  (U : ℝ), 1 ≤ U → (∀ a, CoreArithmeticNs3500 U (v a)) → (∀ a, ∑ l, u l * v a l = 0) → φ u ≠ 0 → ∃ u' : ι → PolynomialRingsStruct12, CoreArithmeticNs3500 ((T 10 (card ι) : ℕ) * U) u' ∧
    (∀ a, ∑ l, u' l * v a l = 0) ∧ φ (fun l => u' l) ≠ 0 ∧ ∀ l, u l = 0 → u' l = 0
def ArtinGaloisNs26 : Prop := IsMatrixLinearEqPred320 fun {M _ _} D k G => k ≤ G → ∀ U : ℝ, D.AbelianHeightsNs112 1 U → D.CoreArithmeticNs3878 G {x | D.I ≤ polyIdealPrimeDef ArtinGaloisStruct462 x ∧ ∃ (p q : Fin (M + 1) → PolynomialRingsStruct12) (c : ArtinGaloisStruct462),
  CoreArithmeticNs3500 U p ∧ CoreArithmeticNs3500 U q ∧ c ≠ 0 ∧ (x = fun i => (p i : ArtinGaloisStruct462)) ∧ c • matrix_linear_exists_lem_20 D.F x = fun i => (q i : ArtinGaloisStruct462)}
structure PolynomialRingsNs1332 {M κ δ : ℕ} (D : PolynomialRingsNs2078 M κ δ) (σ : PolynomialRingsNs1658 M κ δ) (b : Fin σ.s → ArtinGaloisStruct462) : Prop where
  one : b (σ.h σ.μ) = 1
  par : ConvexMeasureNs1122 D.I σ.e (b ∘ σ.n) (σ.H b) (σ.A b)
  sp : ∃ a : ArtinGaloisStruct462, a ≠ 0 ∧ ∀ i, σ.F b i - C a * D.F i ∈ D.I ∧ σ.LinearRecurrenceNs142 b i ∈ D.I
def IsPolynomialRingsExistsPred314 : Prop := IsMatrixLinearEqPred320 fun {M κ δ} D k G => T 40 k ≤ G → ∀ U : ℝ, 1 ≤ U → D.AbelianHeightsNs112 1 U → ∃ (σ : PolynomialRingsNs1658 M κ δ) (b : Fin σ.s → PolynomialRingsStruct12),
  σ.Le (T 30 k) ∧ CoreArithmeticNs3500 ((T 40 k : ℕ) * U) b ∧ PolynomialRingsNs1332 D σ fun i => b i
def IsPolynomialRingsNeZeroPred44 : Prop := ∀ M κ δ (D : PolynomialRingsNs2078 M κ δ) σ b, PolynomialRingsNs1332 D σ b → σ.PolynomialRingsNs2228 b ∧ (σ.π b (σ.A b (σ.e 0))).IsHomogeneous σ.d ∧
  ∀ z, D.I ≤ polyIdealPrimeDef ArtinGaloisStruct462 z → z (σ.e 0) = 1 → eval z (σ.π b (σ.A b (σ.e 0))) ≠ 0 → σ.ArtinGaloisNs1958 b z

def PolynomialRingsNs104 {ι K F : Type} [Field K] [Field F] (g : ℕ) (β : ι → K) (b : ι → F) : Prop :=
  Specialises β b ∧ ∀ R : MvPolynomial ι ℤ, Bounded2 g R → aeval b R = 0 → aeval β R = 0
def CoreArithmeticNs2176 : Prop := ∀ (ι : Type) [Fintype ι] (b : ι → PolynomialRingsStruct12) (S : Finset ι) k G, 2 * card ι ≤ k → T 2 k ≤ G →
  (∀ i, AlgOfSize k (fun t : S => b t) (b i)) → ¬ Exceptional (T 10 G) (fun t : S => b t) → ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω)
    (β : ι → Ω), adjoin ℚ (Set.range β) = ⊤ ∧
      B.ConvexMeasureNs1988 (T 2 k) (fun t : S => β t) β ∧ PolynomialRingsNs104 G β b
def PolynomialRingsStruct412 : Prop := ∀ (ι K F : Type) [Field K] [Field F] [CharZero K] [CharZero F] [IsAlgClosed K] [IsAlgClosed F] g (β : ι → K) (b : ι → F)
  (P : PolynomialRingsNs1004 ι), PolynomialRingsNs104 (T 8 g) β b → IsArtinGaloisEqPred256 g P → (P K β ↔ P F b)
def IsPolynomialRingsEqPred780 : Prop := ∀ M κ δ (σ : PolynomialRingsNs1658 M κ δ) (K F : Type) [Field K] [Field F] [CharZero K] [CharZero F] [IsAlgClosed K] [IsAlgClosed F] g
  (β : Fin σ.s → K) (b : Fin σ.s → F), σ.Le g → PolynomialRingsNs104 (T 20 g) β b → σ.PolynomialRingsNs2228 b → σ.PolynomialRingsNs2228 β

def IsPolynomialRingsEqPred1216 (P : ∀ {M κ δ : ℕ} (σ : PolynomialRingsNs1658 M κ δ) (Ω : Type) [Field Ω] [CharZero Ω], (Fin σ.s → Ω) → Prop) : Prop :=
  ∀ M κ δ (σ : PolynomialRingsNs1658 M κ δ) (Ω : Type) [Field Ω] [CharZero Ω] β, σ.Ab β → P σ Ω β
def IsMvpolyPolyIdealExistsPred162 : Prop := IsPolynomialRingsEqPred1216 fun {M κ _} σ Ω _ _ β => ∃ I : Ideal (ArtinGaloisNs1316 M Ω), σ.CoreArithmeticNs90 β I ∧
  (∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime) ∧
  Algebra.trdeg Ω (ArtinGaloisNs1316 M Ω ⧸ I) = (κ + 1 : ℕ) ∧ (∀ P ∈ I, bind₁ (σ.F β) P ∈ I) ∧ ∀ i, σ.LinearRecurrenceNs142 β i ∈ I
def IsPolynomialRingsExistsPred100 : Prop := IsPolynomialRingsEqPred1216 fun {M κ _} σ Ω _ _ β => ∀ I, σ.CoreArithmeticNs90 β I → ∀ q (S : Fin q → Fin σ.s) j m, σ.Le j → B.ConvexMeasureNs1988 j (β ∘ S) β →
  ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharZero L) (_ : Algebra Ω L) (x : Fin m → Fin (M + 1) → L), CoreArithmeticNs146 I κ x ∧
    (∀ i, x i (σ.e 0) = 1) ∧ IsTranscendenceBasis Ω (fun p : Fin m × Fin κ => x p.1 (σ.e p.2.succ)) ∧
    (∀ i l, AlgOfSize (T 25 j) (Sum.elim (algebraMap Ω L ∘ β ∘ S) fun p : Fin κ => x i (σ.e p.succ)) (x i l)) ∧
    ∀ (b : Fin σ.s → ArtinGaloisStruct462) (z : Fin m → MatrixLinearStruct196 M), Specialises β b → (∀ i, σ.ArtinGaloisNs1958 b (z i)) →
      Specialises (Sum.elim (algebraMap Ω L ∘ β) x.uncurry) (Sum.elim b z.uncurry)
def IsPolynomialRingsEqPred680 : Prop := B.CurveReduction → IsPolynomialRingsExistsPred314 → IsPolynomialRingsNeZeroPred44 → CoreArithmeticNs2176 → IsPolynomialRingsEqPred780 → IsMvpolyPolyIdealExistsPred162 → IsPolynomialRingsExistsPred100 → IsArtinGaloisExistsPred554

end
end CoreArithmeticNs1970.M

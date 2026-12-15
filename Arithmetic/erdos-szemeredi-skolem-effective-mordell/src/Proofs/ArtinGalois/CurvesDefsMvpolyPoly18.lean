module
public import Proofs.MatrixLinear.CurvesDefsCombinatoricsGraphNs10

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Module IntermediateField Finset

def mvpolyPolyDef_18 {R : Type} [CommRing R] [Algebra ℚ R] (δ : R → R) (f : R) : PowerSeries R :=
  PowerSeries.mk fun m => ((m.factorial : ℚ)⁻¹) • (fun g => δ g + f * g)^[m] 1

def mvpolyPolySuppDef_60 {E M : Type} [CommRing E] [Fintype M] (D : M → E → E) (p : MvPolynomial M E) : MvPolynomial M E :=
  ∑ i, MvPolynomial.X i * ∑ β ∈ p.support, MvPolynomial.monomial β (D i (p.coeff β))

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι : Type} [DecidableEq ι]

structure ArtinGaloisDefsNs (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)) : Type 1 where
  E : Type
  [field : Field E]
  [charZero : CharZero E]
  [algebra : Algebra k E]
  [algebra' : Algebra P.L E]
  [tower : IsScalarTower k P.L E]
  y : K →ₐ[k] E
  independent : ∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent P.L (y ∘ f)
  adjoin_eq : adjoin P.L (Set.range y) = ⊤
  pd : 𝓑.WittSubspaceNs16 ⊕ ι → Derivation k E E
  prop_fld_2092 : ∀ j c, pd j (algebraMap P.L E c) = algebraMap P.L E (P.pd j c)
  prop_fld_666 : ∀ j f, pd j (y f) = 0

attribute [instance] ArtinGaloisDefsNs.field ArtinGaloisDefsNs.charZero ArtinGaloisDefsNs.algebra ArtinGaloisDefsNs.algebra' ArtinGaloisDefsNs.tower

variable {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} (Y : ArtinGaloisDefsNs P)

def ArtinGaloisDefsNs.polynomial_rings_exists_lem_18 (p : 𝓑.WittSubspaceNs16 ⊕ ι) : Y.E := Y.y 𝓑.t - algebraMap P.L Y.E (P.x p 𝓑.t)

def ArtinGaloisDefsNs.kernel (p : 𝓑.WittSubspaceNs16 ⊕ ι) : Y.E := (∑ l, P.x p (𝓑.dual l) • Y.y (𝓑.ω l)) / Y.polynomial_rings_exists_lem_18 p

def sumDef_20 (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)) (i : ι) (j : 𝓑.WittSubspaceNs16) : P.L :=
  ∑ a, suppCoeffDef P (.inr i) a * cont_has_deriv_mem_of_compact_lem P a (P.x (.inl j) 𝓑.t)

def ArtinGaloisDefsNs.artin_galois_exists_lem_16 (i : ι) (n : ℕ) : Y.E :=
  ((n.factorial : ℚ)⁻¹) • (Y.pd (.inr i))^[n] (Y.kernel (.inr i) - ∑ j, sumDef_20 P i j • Y.kernel (.inl j))

def ArtinGaloisDefsNs.mvpolyPolySumDef_88 {M : Type} [Fintype M] (p : M → ι) : PowerSeries (MvPolynomial M Y.E) :=
  mvpolyPolyDef_18 (mvpolyPolySuppDef_60 fun i g => ∑ j, sumDef_20 P (p i) j • Y.pd (.inl j) g)
    (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.artin_galois_exists_lem_16 (p i) 0))

structure WittSubspaceNs360 : Type 1 where
  Λ : Type
  O : Λ → Subalgebra P.L Y.E
  pt : 𝓑.WittSubspaceNs16 ⊕ ι ↪ Λ
  inf : Λ
  matrix_linear_ne_zero_lem_574 : ∀ p, pt p ≠ inf
  const : ∀ f, (∀ l, f ∈ O l) → ∃ c, algebraMap P.L Y.E c = f
  schemes_curves_eq_lem_248 : ∀ j l, ∀ f ∈ O l, Y.pd j f ∈ O l
  prop_fld_1478 : ∀ p l, l ≠ pt p → l ≠ inf → Y.kernel p ∈ O l
  prop_fld_2198 : ∀ p, Y.kernel p - (Y.polynomial_rings_exists_lem_18 p)⁻¹ ∈ O (pt p)
  prop_fld_1440 : ∀ r : 𝓑.WittSubspaceNs16 ⊕ ι →₀ P.L, (r.sum fun p c => c • Y.kernel p) ∈ O inf ↔ (r.sum fun p c => c • suppCoeffDef P p) = 0
  inf_split : ∀ (r : 𝓑.WittSubspaceNs16 ⊕ ι →₀ P.L) (h : Y.E), (∀ l, l ≠ inf → h ∈ O l) →
    (r.sum fun p c => c • Y.kernel p) + h ∈ O inf → ∃ c, algebraMap P.L Y.E c = h
  sumDef_340 : ∀ p, O (pt p) →ₐ[P.L] PowerSeries P.L
  prop_fld_988 : ∀ p, Y.polynomial_rings_exists_lem_18 p ≠ 0
  combinatorics_graph_mem_of_prime_lem_14 : ∀ p, Y.polynomial_rings_exists_lem_18 p ∈ O (pt p)
  inv_mem : ∀ p p', p ≠ p' → (Y.polynomial_rings_exists_lem_18 p')⁻¹ ∈ O (pt p)
  coeff_mem_lem_122 : ∀ p l, Y.y (𝓑.ω l) ∈ O (pt p)
  prop_fld_228 : ∀ p, sumDef_340 p ⟨_, combinatorics_graph_mem_of_prime_lem_14 p⟩ = PowerSeries.X
  coeff_eq_fld : ∀ p l n, PowerSeries.coeff n (sumDef_340 p ⟨_, coeff_mem_lem_122 p l⟩) =
    ((n.factorial : ℚ)⁻¹) • P.x p (𝓑.D^[n] (𝓑.ω l))
  div_mem : ∀ p f, PowerSeries.constantCoeff (sumDef_340 p f) = 0 → (f : Y.E) / Y.polynomial_rings_exists_lem_18 p ∈ O (pt p)

open Classical in
def WittSubspaceNs360.coeff {Y : ArtinGaloisDefsNs P} (𝒪 : WittSubspaceNs360 Y) (p : 𝓑.WittSubspaceNs16 ⊕ ι) (n : ℕ) (f : Y.E) : P.L :=
  if h : f ∈ 𝒪.O (𝒪.pt p) then PowerSeries.coeff n (𝒪.sumDef_340 p ⟨f, h⟩) else 0

def ArtinGaloisDefsNs.artinGaloisDef_366 (l : ι) (n : ℕ) (i : ι) : Y.E :=
  Y.artin_galois_exists_lem_16 l n - if l = i then (Y.polynomial_rings_exists_lem_18 (.inr i))⁻¹ ^ (n + 1) else 0

structure CoreArithmeticNs1128 (e : ℕ) where
  O : Subalgebra P.L Y.E
  mat : O →ₐ[P.L] Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L
  schemes_curves_eq_lem_248 : ∀ j, ∀ f ∈ O, Y.pd j f ∈ O
  prop_fld_1608 : ∀ j (f : O), mat ⟨_, schemes_curves_eq_lem_248 j f f.2⟩ = (mat f).map (P.pd j)
  prop_fld_1478 : ∀ p, Y.kernel p ∈ O
  prop_fld_436 : ∀ p a b, mat ⟨_, prop_fld_1478 p⟩ a b ∈ P.core_arithmetic_prop_lem_12 {p}
  prop_fld_1542 : ∀ p, (mat ⟨_, prop_fld_1478 p⟩).trace = ((e : P.L) - P.x p 𝓑.t)⁻¹

open Classical in
def CoreArithmeticNs1128.combinatorics_graph_ne_zero_of_fin_place_lem {Y : ArtinGaloisDefsNs P} {e : ℕ} (Φ : CoreArithmeticNs1128 Y e) (f : Y.E) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L :=
  if h : f ∈ Φ.O then Φ.mat ⟨f, h⟩ else 0

def ArtinGaloisDefsNs.ArtinGaloisNs134 {M : Type} [Fintype M] (p : M → ι) (κ : PowerSeries (MvPolynomial M P.L))
    (γ : M → ℕ → PowerSeries (MvPolynomial M P.L)) : Prop :=
  (∀ l n, PowerSeries.X ^ (n + 1) ∣ γ l n) ∧ ∀ m β, (PowerSeries.coeff m (Y.mvpolyPolySumDef_88 p)).coeff β =
    algebraMap P.L Y.E ((PowerSeries.coeff m κ).coeff β) +
      ∑ l, ∑ n ∈ range m, (PowerSeries.coeff m (γ l n)).coeff β • Y.artin_galois_exists_lem_16 (p l) n
end Defs

def LogPrimeAbsStruct : Prop := ∀ (R : Type) [CommRing R] [Algebra ℚ R] (δ : Derivation ℚ R R),
  (∀ f g, mvpolyPolyDef_18 δ (f + g) = mvpolyPolyDef_18 δ f * mvpolyPolyDef_18 δ g) ∧ (∀ f, δ f = 0 → mvpolyPolyDef_18 δ f = matrixLinearDef_1572 f) ∧
  (∀ f z m, δ z = f * z → z * PowerSeries.coeff m (mvpolyPolyDef_18 δ f) = ((m.factorial : ℚ)⁻¹) • δ^[m] z) ∧
  ∀ (R₀ ι : Type) [CommRing R₀] [Algebra ℚ R₀] [Fintype ι] [DecidableEq ι] (δ₀ : Derivation ℚ R₀ R₀)
    (Φ : R →+* Matrix ι ι R₀), (∀ g, Φ (δ g) = (Φ g).map δ₀) → ∀ f,
      (Matrix.of fun a b => PowerSeries.mk fun m => Φ (PowerSeries.coeff m (mvpolyPolyDef_18 δ f)) a b).det =
        mvpolyPolyDef_18 δ₀ (Φ f).trace

def PolynomialRingsNs2114 : Prop := ∀ (E M : Type) [CommRing E] [Algebra ℚ E] [Fintype M] (D : M → Derivation ℚ E E),
  (∃ δ : Derivation ℚ (MvPolynomial M E) (MvPolynomial M E), ∀ p, δ p = mvpolyPolySuppDef_60 (fun i => D i) p) ∧
  ∀ (E' : Type) [CommRing E'] [Algebra ℚ E'] (D' : M → Derivation ℚ E' E') (φ : E →+* E'),
    (∀ i g, D' i (φ g) = φ (D i g)) → ∀ f m,
      PowerSeries.coeff m (mvpolyPolyDef_18 (mvpolyPolySuppDef_60 fun i => D' i) (MvPolynomial.map φ f)) =
        MvPolynomial.map φ (PowerSeries.coeff m (mvpolyPolyDef_18 (mvpolyPolySuppDef_60 fun i => D i) f))

def CoreArithmeticNs3020 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K) (ι : Type)
  [DecidableEq ι] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)) (Y : ArtinGaloisDefsNs P), Nonempty (WittSubspaceNs360 Y)

def MatrixLinearNs2916 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K) (ι : Type)
  [DecidableEq ι] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)) (Y : ArtinGaloisDefsNs P) (e : ℕ), Nonempty (CoreArithmeticNs1128 Y e)

def ArtinGaloisStruct392 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K)
  (ι : Type) [DecidableEq ι] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)) (Y : ArtinGaloisDefsNs P) (𝒪 : WittSubspaceNs360 Y),
    (∀ l n i, Y.artinGaloisDef_366 l n i ∈ 𝒪.O (𝒪.pt (.inr i))) ∧
    (∀ l n v, v ∉ Set.range 𝒪.pt → Y.artin_galois_exists_lem_16 l n ∈ 𝒪.O v) ∧
    (∀ l j, Y.artin_galois_exists_lem_16 l 0 + sumDef_20 P l j • (Y.polynomial_rings_exists_lem_18 (.inl j))⁻¹ ∈ 𝒪.O (𝒪.pt (.inl j))) ∧
    ∀ (I : Finset ι) (m : ℕ) (f : Y.E), (∀ v, v ∉ Set.range 𝒪.pt → f ∈ 𝒪.O v) →
      (∀ j, Y.polynomial_rings_exists_lem_18 (.inl j) * f ∈ 𝒪.O (𝒪.pt (.inl j))) → (∀ i ∉ I, f ∈ 𝒪.O (𝒪.pt (.inr i))) →
      (∀ i ∈ I, Y.polynomial_rings_exists_lem_18 (.inr i) ^ m * f ∈ 𝒪.O (𝒪.pt (.inr i))) → ∃ c : P.L, f = algebraMap P.L Y.E c +
        ∑ i ∈ I, ∑ n ∈ range m, 𝒪.coeff (.inr i) (m - 1 - n) (Y.polynomial_rings_exists_lem_18 (.inr i) ^ m * f) • Y.artin_galois_exists_lem_16 i n

def MvpolyPolyCoeffStruct6 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)) (Y : ArtinGaloisDefsNs P) (𝒪 : WittSubspaceNs360 Y) (p : M ↪ ι),
    (∀ m β v, (∀ j, v ≠ 𝒪.pt (.inl j)) → (∀ i, v ≠ 𝒪.pt (.inr (p i))) →
      (PowerSeries.coeff m (Y.mvpolyPolySumDef_88 p)).coeff β ∈ 𝒪.O v) ∧
    (∀ m β j, Y.polynomial_rings_exists_lem_18 (.inl j) * (PowerSeries.coeff m (Y.mvpolyPolySumDef_88 p)).coeff β ∈ 𝒪.O (𝒪.pt (.inl j))) ∧
    ∀ i, ∃ χ : PowerSeries (MvPolynomial M Y.E), (∀ m β, (PowerSeries.coeff m χ).coeff β ∈ 𝒪.O (𝒪.pt (.inr (p i)))) ∧
      Y.mvpolyPolySumDef_88 p = matrixLinearDef_1572 (MvPolynomial.X i * MvPolynomial.C (Y.polynomial_rings_exists_lem_18 (.inr (p i)))⁻¹) * χ

def MvpolyPolyCoeffStruct24 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)) (Y : ArtinGaloisDefsNs P) (𝒪 : WittSubspaceNs360 Y) (p : M ↪ ι),
    ∃ κ γ χ, Y.ArtinGaloisNs134 p κ γ ∧ MatrixLinearStruct350 MvPolynomial.X
      (fun l n i j => MvPolynomial.C (𝒪.coeff (.inr (p i)) j (Y.artinGaloisDef_366 (p l) n (p i)))) κ γ χ

def MvpolyPolyMatrixStruct12 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)) (Y : ArtinGaloisDefsNs P) (e : ℕ) (Φ : CoreArithmeticNs1128 Y e)
  (p : M ↪ ι) (κ : PowerSeries (MvPolynomial M P.L)) (γ : M → ℕ → PowerSeries (MvPolynomial M P.L)),
    Y.ArtinGaloisNs134 p κ γ → ∀ n : ℕ, PowerSeries.X ^ n ∣ PowerSeries.C (MvPolynomial.C (deriv_eq_lem_12 P e)) *
        (κ • (1 : Matrix _ _ _) + ∑ l, ∑ j ∈ range n,
          γ l j • (Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.artin_galois_exists_lem_16 (p l) j)).map fun a => PowerSeries.C (MvPolynomial.C a)).det -
      matrixLinearDef_1572 (∑ i, MvPolynomial.C ((e : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ * MvPolynomial.X i) * mvpolyPolyDef_1348 P p (deriv_eq_lem_12 P e)

def CoeffStruct28 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)) (Y : ArtinGaloisDefsNs P)
  (p : M ↪ ι),
    (∀ 𝒪 : WittSubspaceNs360 Y, ∃ Γ, ∀ S, MatrixLinearStruct220 P p Γ S → ∀ (l : M) (n : ℕ) (i : M) (j : ℕ),
      𝒪.coeff (.inr (p i)) j (Y.artinGaloisDef_366 (p l) n (p i)) ∈ S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 3) ∧
    ∀ (e : ℕ) (Φ : CoreArithmeticNs1128 Y e), ∃ Γ, ∀ S, MatrixLinearStruct220 P p Γ S → ∀ (l : M) (n : ℕ) a b,
      Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.artin_galois_exists_lem_16 (p l) n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 3

def MatrixLinearDeterminantNs : Prop := MatrixLinearNs2888 → LogPrimeAbsStruct
def IsArtinGaloisEqPred882 : Prop := LinIndepSubmoduleBijStruct → LinIndepMatrixDetStruct6 → ArtinGaloisStruct392
def PolynomialRingsCoeffsNs : Prop := LogPrimeAbsStruct → PolynomialRingsNs2114 → ArtinGaloisStruct392 → MvpolyPolyCoeffStruct6
def IsArtinGaloisEqPred1022 : Prop := ArtinGaloisStruct392 → MvpolyPolyCoeffStruct6 → MvpolyPolyCoeffStruct24
def PolynomialRingsStepNs : Prop := LogPrimeAbsStruct → PolynomialRingsNs2114 → MvpolyPolyMatrixStruct12
def IsArtinGaloisEqPred254 : Prop :=
  LinIndepStruct14 → CoreArithmeticNs3020 → MatrixLinearNs2916 → MvpolyPolyCoeffStruct24 → MvpolyPolyMatrixStruct12 → CoeffStruct28 → MvpolyPolyMatrixStruct2

end Corollaries.Curves

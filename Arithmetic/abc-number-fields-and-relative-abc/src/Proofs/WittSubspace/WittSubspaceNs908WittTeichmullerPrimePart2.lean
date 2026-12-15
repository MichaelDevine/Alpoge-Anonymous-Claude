import Proofs.WittSubspace.WittSubspaceNs908FieldMvpolyPoly1040
import Proofs.ArtinGalois.WittSubspaceNs908BinomialAbs130

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 coreArithmeticDef_1746 ackermannBound absDef_130 absDef_346 wittDef wittSubspaceDef_96 IsSubmoduleAbsLtPred WittSubspaceHomNs PrimeStruct134)

def WittTeichmullerPrimeStruct : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (N : ℕ)
  (F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct44 ι Unit s => n)), F ∈ IsSubmoduleAbsLtPred p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ N →
  ∀ (x : PolynomialRingsStruct44 ι Unit s → WittSubspaceNs46 p) (c : MatrixLinearNs370.AlgClosureLoc6 p),
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => WittVector.teichmuller p (c ^ absDef_346 n k τ l) * x l) F =
        c ^ N * ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x F

def PrimeCoeffStruct : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ)
    [Fact p.Prime] (E : ℕ)
  (F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct44 ι Unit s => n)) (x : PolynomialRingsStruct44 ι Unit s → WittSubspaceNs46 p),
      (x coreArithmeticDef_1746).coeff 0 = 1 →
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (wittDef p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ E F) = ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x F

def PrimeCoeffStruct4 : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n)) (x : PolynomialRingsStruct44 ι Unit s → WittSubspaceNs46 p) (v : WittSubspaceNs46 p), 0 < n →
    (x coreArithmeticDef_1746).coeff 0 = 1 → v * x coreArithmeticDef_1746 = 1 →
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P) =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => v ^ ackermannBound n k τ l * x (Sum.inl l)) P

def PrimeStruct22 : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n)),
  wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_130 n k τ) E →
  ∀ (m : WittSubspaceNs46 p) (z' : PolynomialRingsStruct44 ι Unit s → WittSubspaceNs46 p), m * z' coreArithmeticDef_1746 = 1 →
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ z' (wittDef p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ E
        (wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P)) = 0 →
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => m ^ ackermannBound n k τ l * z' (Sum.inl l)) P = 0

def WittSubspaceNs1038 : Prop := WittSubspaceHomNs → PrimeStruct134 → WittTeichmullerPrimeStruct → PrimeCoeffStruct → PrimeCoeffStruct4 → PrimeStruct22

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 PolynomialRingsStruct392 coreArithmeticDef_1746 polynomialRingsDef_220 polynomialRingsDef_772 ackermannBound polynomialRingsDef_150 polynomialRingsDef_1130 absDef_50 mvpolyPolyDef_390 polynomialRingsDef_592 absDef_130 wittDef wittSubspaceDef_96 IsSubmoduleAbsLtPred WittSubspaceHomNs PrimeStruct134 PrimeStruct24
  IsWittPrimeSuppEqZeroPred MatrixLinearNs1910
  wittSubspaceDef_510 wittSumDef_2 absDef_464 polynomial_rings_eq_of_mvpoly_poly_lem_1040 absDef_500)

section
variable (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ)
def wittMvpolyPolyDef_66 (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n) :=
  fun i => eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ i)
def mvpolyPolyDef_288 (u : ℕ → ι) (g : ℕ → ℕ) : ℕ → Unit → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n :=
  fun j _ => IsPolynomialRingsExistsPred102 p _ _ (X (u j)) ^ g j
end

def IsSuppTotDegMvpolyLePred {ι κ : Type} (n k : ℕ) (τ : ι → ℝ) {R : Type} [CommSemiring R] (ρ : κ → MvPolynomial ι R)
    (E : κ → ℕ) : Prop :=
  ∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound n k τ) a ≤ E i) ∧ E i ≤
      (n + 1) * k ^ 3

def MvpolyPolyPrimeStruct30 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤
    k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
      (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
        (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    IsSuppTotDegMvpolyLePred n k τ ρ E →
  ∀ i < s, ∀ P ∈ ConstantTuple.submodulePrimeDef_4 p n k (wittMvpolyPolyDef_66 p n ρ) τ γ (mvpolyPolyDef_288 p n u g) i,
    wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_130 n k τ)
        (MatrixLinearNs1910 n k γ i) ∧
    wittDef p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ (MatrixLinearNs1910 n k γ i)
        (wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P) ∈
      null p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_150 k) (wittMvpolyPolyDef_66 p n (relativeLogHeight n k τ E ρ u)) (polynomialRingsDef_928 n k τ u) (polynomialRingsDef_592 k γ)
        (mvpolyPolyDef_288 p n (mvpolyPolyDef_1218 s) g) (i + 1)

def WittSubspaceNs1182 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (WittVector.map (wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ).toRingHom
      (wittMvpolyPolyDef_66 p n ρ i)).coeff j =
    (wittSumDef_2 (ι := ι) (φ := Unit) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n (E i) *
      eval₂ (WittVector.map C) (absDef_464 p (MatrixLinearNs370.AlgClosureLoc6 p) n)
          (mvpolyPolySuppDef_24 (s := s) (ackermannBound n k τ) (E i) (ρ i))).coeff j ∧
  polynomial_rings_eq_of_mvpoly_poly_lem_1040 (MatrixLinearNs370.AlgClosureLoc6 p) n hn ((wittMvpolyPolyDef_66 p n (relativeLogHeight (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
    (eval₂ (WittVector.map C) (absDef_464 p (MatrixLinearNs370.AlgClosureLoc6 p) n)
        (mvpolyPolySuppDef_24 (s := s) (ackermannBound n k τ) (E i) (ρ i))).coeff j

def WittSubspaceNs1192 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (wittMvpolyPolyDef_66 p n (relativeLogHeight (s := s) n k τ E ρ u) (Sum.inl i)).coeff j ∈ IsSubmoduleAbsLtPred p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ
      (E i * p ^ j)

def MvpolyPolyPrimeStruct28 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → IsSuppTotDegMvpolyLePred n k τ ρ E →
  ∀ c ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (wittMvpolyPolyDef_66 p n ρ), ∀ A ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 k,
    wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (c * A) ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p)
        (absDef_130 n k τ) (wittSubspaceDef_510 n k) ∧
    wittDef p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ (wittSubspaceDef_510 n k)
        (wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (c * A)) ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_150 k) (wittMvpolyPolyDef_66 p n (relativeLogHeight n k τ E ρ u)) * IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1
          (2 * (wittSubspaceDef_510 n k : ℝ))

def IsWittSubspaceEqPred974 : Prop := WittSubspaceHomNs → PrimeStruct134 → PrimeStruct24 → IsWittPrimeSuppEqZeroPred → WittSubspaceNs1182 → WittSubspaceNs1192 →
    MvpolyPolyPrimeStruct28

def MatrixLinearNs1528 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ)
    (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p))
      (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, g j ≤ k → ∀ A ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 k,
    wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (mvpolyPolyDef_288 p n u g j () * A) ∈
      IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_130 n k τ) (wittSubspaceDef_510 n k) ∧
    wittDef p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ (wittSubspaceDef_510 n k)
        (wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (mvpolyPolyDef_288 p n u g j () * A)) ∈
      (Submodule.span _ {mvpolyPolyDef_288 p n (mvpolyPolyDef_1218 (ι := ι) s) g j ()} ⊔
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_150 k) (wittMvpolyPolyDef_66 p n (relativeLogHeight n k τ E ρ u))) * IsSubmoduleAbsLePred p _
            (MatrixLinearNs370.AlgClosureLoc6 p) 1 (2 * (wittSubspaceDef_510 n k : ℝ))

def MvpolyPolyPrimeStruct38 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), 1 ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (E : κ → ℕ)
      (j : Fin s),
  ((wittMvpolyPolyDef_66 p n (relativeLogHeight n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_150 k) (wittMvpolyPolyDef_66 p n (relativeLogHeight n k τ E ρ u)) ∧
  ∀ a G : ℕ, ∃ α β γ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct44 ι Unit s => n),
    α ∈ IsSubmoduleAbsLePred p _ _ 1 (2 * (a + G)) ∧ β ∈ IsSubmoduleAbsLePred p _ _ 1 (2 * (a + G)) ∧ γ ∈ IsSubmoduleAbsLePred p _ _ 1 (2 * (a + G)) ∧
    1 = absDef_500 p _ n hn ^ a * α + IsPolynomialRingsExistsPred102 p _ _ (X (polynomialRingsDef_220 j () 0)) ^ G * β +
      ((wittMvpolyPolyDef_66 p n (relativeLogHeight n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) * γ

def WittSubspaceStruct250 : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ),
    0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
  (∀ l, (ackermannBound n k τ l : ℝ) ≤ polynomialRingsDef_772 n k * τ l + 1 ∧ ackermannBound n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, (polynomialRingsDef_772 n k : ℝ) * γ i + n * k ≤ MatrixLinearNs1910 n k γ i ∧ n * k + MatrixLinearNs1910 n k γ i ≤ wittSubspaceDef_510 n k ∧
      absDef_50 n k * MatrixLinearNs1910 n k γ i ≤ polynomialRingsDef_592 k γ i) ∧
  4 * wittSubspaceDef_510 n k + 2 * k ≤ polynomialRingsDef_150 k

def IsWittSubspaceEqPred368 : Prop := WittSubspaceHomNs → PrimeStruct134 → MvpolyPolyPrimeStruct28 → MatrixLinearNs1528 → MvpolyPolyPrimeStruct38 → WittSubspaceStruct250 → MvpolyPolyPrimeStruct30

def MatrixLinearNs2436 : Prop := MvpolyPolyPrimeStruct30 → PrimeStruct22 → MvpolyPolyPrimeStruct8

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open Arithmetic2.E.WittSubspaceNs908 (WittSubspaceHomNs PrimeStruct134 PrimeStruct24 IsWittPrimeSuppEqZeroPred)

theorem core_arithmetic_prop_lem_386 (hH : WittSubspaceHomNs) (hΦ : PrimeStruct134) (hB : PrimeStruct24) (hW : IsWittPrimeSuppEqZeroPred) (h_step_hyp_37434 : WittSubspaceNs1182)
    (h_step_hyp_3308 : WittSubspaceNs1192)
    (hRT : IsWittSubspaceEqPred974) (h_step_hyp_50318 : MatrixLinearNs1528) (h_step_hyp_38600 : MvpolyPolyPrimeStruct38) (hN : WittSubspaceStruct250) (hC : IsWittSubspaceEqPred368)
    (hSc : WittTeichmullerPrimeStruct)
    (h_step_hyp_19804 : PrimeCoeffStruct) (h_le_hyp_4844 : PrimeCoeffStruct4) (hE : WittSubspaceNs1038) (h_step_hyp_29270 : MatrixLinearNs2436) : MvpolyPolyPrimeStruct8 :=
  h_step_hyp_29270 (hC hH hΦ (hRT hH hΦ hB hW h_step_hyp_37434 h_step_hyp_3308) h_step_hyp_50318 h_step_hyp_38600 hN) (hE hH hΦ hSc h_step_hyp_19804 h_le_hyp_4844)

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville

theorem witt_prime_coeff_eq_lem_2 : IsPrimeCoprimeEqPred := by
  intro p _ q hq
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  rw [CharP.cast_eq_zero_iff (MatrixLinearNs370.AlgClosureLoc6 p) p] at h
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hq.symm h

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 absDef_346 IsWittSubspaceLePred124 IsSubmoduleAbsLtPred)

variable {ι : Type} {s n : ℕ} {p : ℕ} [Fact p.Prime]

private theorem witt_teichmuller_coeff_eq_lem_18 (k : ℕ) (τ : ι → ℝ) (x : PolynomialRingsStruct44 ι Unit s → WittSubspaceNs46 p)
    (c : MatrixLinearNs370.AlgClosureLoc6 p) (l : PolynomialRingsStruct44 ι Unit s) (j : ℕ) :
    (WittVector.teichmuller p (c ^ absDef_346 n k τ l) * x l).coeff j =
        c ^ (absDef_346 n k τ l * p ^ j) * (x l).coeff j := by
  rw [WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30, ← pow_mul]

private theorem witt_teichmuller_eq_lem (k : ℕ) (τ : ι → ℝ) (x : PolynomialRingsStruct44 ι Unit s → WittSubspaceNs46 p)
    (c : MatrixLinearNs370.AlgClosureLoc6 p)
    (a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι Unit s => n)) (r : MatrixLinearNs370.AlgClosureLoc6 p) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct44 ι Unit s => n)
        (fun l => WittVector.teichmuller p (c ^ absDef_346 n k τ l) * x l) (monomial a r) =
      c ^ IsWittSubspaceLePred124 p n k τ a * ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct44 ι Unit s => n) x (monomial a r) := by
  simp only [ev, aeval_monomial, witt_teichmuller_coeff_eq_lem_18, mul_pow, Finsupp.prod_mul]
  have hw : (a.prod fun v e => (c ^ (absDef_346 n k τ v.1.1 * p ^ v.1.2)) ^ e) = c ^ IsWittSubspaceLePred124 p n k τ a := by
    simp only [Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124, Finsupp.prod, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by simp [mul_comm]
  rw [hw]
  ring

theorem supp_mem_lem_52 : WittTeichmullerPrimeStruct := by
  intro ι s n k τ p _ N F hF x c
  have hsupp : ∀ a ∈ F.support, IsWittSubspaceLePred124 p n k τ a = N := fun a ha =>
    ((mem_restrictSupport_iff _).mp hF) ha
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [witt_teichmuller_eq_lem, hsupp a ha]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 coreArithmeticDef_1746 absDef_12)

private theorem coeff_eq_of_prime_lem_32 {ι : Type} {s n : ℕ} (hn : 0 < n) {p : ℕ} [Fact p.Prime]
    (x : PolynomialRingsStruct44 ι Unit s → WittSubspaceNs46 p) (hx : (x coreArithmeticDef_1746).coeff 0 = 1) (b : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι Unit s => n))
    (e : ℕ) :
    ((b + Finsupp.single (absDef_12 n hn) e).prod fun (i : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι Unit s => n)) (k : ℕ) =>
        (x i.1.1).coeff i.1.2 ^ k) =
      b.prod fun (i : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k := by
  have hs := Finsupp.prod_single_index (a := absDef_12 n hn) (b := e) (pow_zero ((x coreArithmeticDef_1746).coeff 0))
    (h := fun (i : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k)
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  have h1 : (x (absDef_12 (ι := ι) (φ := Unit) (s := s) n hn).1.1).coeff
      (absDef_12 (ι := ι) (φ := Unit) (s := s) n hn).1.2 = 1 := hx
  erw [hs, h1, one_pow, mul_one]

theorem supp_coeff_sum_mem_lem_4 : PrimeCoeffStruct := by
  intro ι s n k hn τ p _ E F x hx
  show ev _ _ x (∑ a ∈ F.support, monomial (a + Finsupp.single (absDef_12 n hn) _) (F.coeff a)) = _
  conv_rhs => rw [F.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ev, aeval_monomial]
  congr 1
  exact coeff_eq_of_prime_lem_32 hn x hx a _

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 coreArithmeticDef_1746 ackermannBound wittSumDef_2 wittSubspaceDef_96 witt_subspace_eq_of_mvpoly_poly_lem_442 witt_subspace_eq_of_witt_lem_42 witt_exists_of_coeff_lem_4)

theorem witt_subspace_eq_lem_382 : PrimeCoeffStruct4 := by
  intro ι s n k τ p _ P x v _ hx core_arithmetic_eq_lem_15176
  rw [show wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n)
          (fun l => threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι Unit s => n) (MatrixLinearNs370.AlgClosureLoc6 p) (Sum.inl l) *
        wittSumDef_2 (ι := ι) (φ := Unit) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n (ackermannBound n k τ l)) P from rfl, witt_subspace_eq_of_mvpoly_poly_lem_442]
  refine witt_subspace_eq_of_witt_lem_42 (fun l => ?_) P
  obtain ⟨b, hb1, hb2⟩ := witt_exists_of_coeff_lem_4 (n := n) k τ x hx l
  have hinv : WittVector.truncate n v ^ ackermannBound n k τ l * WittVector.truncate n
      (x coreArithmeticDef_1746) ^ ackermannBound n k τ l = 1 := by
    rw [← mul_pow, ← map_mul, core_arithmetic_eq_lem_15176, map_one, one_pow]
  have hb : b = WittVector.truncate n v ^ ackermannBound n k τ l := by
    calc b = (WittVector.truncate n v ^ ackermannBound n k τ l * WittVector.truncate n
          (x coreArithmeticDef_1746) ^ ackermannBound n k τ l) * b := by
          rw [hinv, one_mul]
      _ = WittVector.truncate n v ^ ackermannBound n k τ l := by rw [mul_assoc, hb2, mul_one]
  change WittVector.truncate n (WittVector.map _ _) = _
  rw [hb1, hb, map_mul, map_pow, mul_comm]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 coreArithmeticDef_1746 ackermannBound absDef_130 absDef_346 wittDef ConvexMeasureNs2026 wittSubspaceDef_96 IsSubmoduleAbsLtPred absDef_12)

namespace WittSubspaceNs1038

variable {ι : Type} {s n k : ℕ} {p : ℕ} [Fact p.Prime]

theorem witt_subspace_le_lem_1254 (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι Unit s => n))
    (h : deg_ne_lem p (absDef_130 n k τ) a ≤ E) : Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : PolynomialRingsStruct44 ι Unit s, absDef_130 n k τ t = (absDef_346 n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [absDef_130, absDef_346]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * deg_ne_lem p (absDef_130 (m + 1) k τ) a := by
    simp only [Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124, deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, val_iff_lem_160]
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  have h' : (Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p (m + 1) k τ a ≤ p ^ m * E)

theorem witt_subspace_mem_of_supp_lem_4 (hn : 0 < n) (τ : ι → ℝ) (N : ℕ)
    (F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct44 ι Unit s => n))
    (hF : ∀ a ∈ F.support, Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p n k τ a ≤ N) :
    ConvexMeasureNs2026 p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ N F ∈ IsSubmoduleAbsLtPred p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ N := by
  refine Submodule.sum_mem _ fun a ha => ?_
  refine (MvPolynomial.mem_restrictSupport_iff _).2 fun b hb => ?_
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
  show Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p n k τ _ = N
  have h1 : Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p n k τ (Finsupp.single (absDef_12 (ι := ι) (φ := Unit) (s := s) n hn)
      (N - Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p n k τ a)) =
      N - Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p n k τ a := by
    show Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι Unit s => n) => absDef_346 n k τ v.1.1 * p ^ v.1.2)
      (Finsupp.single _ _) = _
    rw [Finsupp.weight_single, smul_eq_mul]
    show _ * (1 * p ^ 0) = _
    rw [pow_zero, mul_one, mul_one]
  have h2 := hF a ha
  rw [show Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p n k τ (a + _) =
      Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p n k τ a + Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124 p n k τ _ from map_add _ _ _, h1]
  omega

end WittSubspaceNs1038

open WittSubspaceNs1038 in
theorem witt_subspace_eq_lem_1396 : WittSubspaceNs1038 := by
  intro _ _ h_step_hyp_21286 h_step_hyp_38680 h_le_hyp_4844 ι s n k hn τ p _ E P hP m z' h_norm_le_hyp_160 witt_subspace_eq_zero_lem_174
  set c : MatrixLinearNs370.AlgClosureLoc6 p := (z' coreArithmeticDef_1746).coeff 0 with h_step_hyp_53444
  have matrix_eq_lem_588 : m.coeff 0 * c = 1 := by
    rw [h_step_hyp_53444, ← WittVector.mul_coeff_zero, h_norm_le_hyp_160, WittVector.one_coeff_zero]
  have hc : c ≠ 0 := by
    rintro h
    rw [h, mul_zero] at matrix_eq_lem_588
    exact zero_ne_one matrix_eq_lem_588
  have hcc : WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  set x : PolynomialRingsStruct44 ι Unit s → WittSubspaceNs46 p := fun l =>
      WittVector.teichmuller p (c⁻¹ ^ absDef_346 n k τ l) * z' l with hx
  have hxt : (x coreArithmeticDef_1746).coeff 0 = 1 := by
    simp only [hx, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    rw [show absDef_346 n k τ (coreArithmeticDef_1746 : PolynomialRingsStruct44 ι Unit s) = 1 from rfl, pow_one, ← h_step_hyp_53444, inv_mul_cancel₀ hc]
  have hW := witt_subspace_mem_of_supp_lem_4 (k := k) hn τ (p ^ (n - 1) * E)
    (wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P)
    fun a ha => witt_subspace_le_lem_1254 hn τ E a (((Finsupp.mem_supported (MatrixLinearNs370.AlgClosureLoc6 p) _).mp hP) ha)
  have h1 := h_step_hyp_21286 ι s n k τ p _ _ hW z' c⁻¹
  have h0 : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ z' (ConvexMeasureNs2026 p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ (p ^ (n - 1) * E)
      (wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P)) = 0 := witt_subspace_eq_zero_lem_174
  rw [h0, mul_zero] at h1
  have h2 : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (wittSubspaceDef_96 (s := s) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P) = 0 := by
    rw [← h_step_hyp_38680 ι s n k hn τ p E _ x hxt]
    exact h1
  have core_arithmetic_eq_lem_15176 : (WittVector.teichmuller p c * m) * x coreArithmeticDef_1746 = 1 := by
    simp only [hx]
    rw [show absDef_346 n k τ (coreArithmeticDef_1746 : PolynomialRingsStruct44 ι Unit s) = 1 from rfl, pow_one,
      show WittVector.teichmuller p c * m * (WittVector.teichmuller p c⁻¹ * z' coreArithmeticDef_1746) =
        (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) * (m * z' coreArithmeticDef_1746) by
          ring, hcc, h_norm_le_hyp_160, one_mul]
  rw [h_le_hyp_4844 ι s n k τ p P x _ hn hxt core_arithmetic_eq_lem_15176] at h2
  refine Eq.trans ?_ h2
  refine congrArg (fun y => ev (MatrixLinearNs370.AlgClosureLoc6 p) _ y P) (funext fun l => ?_)
  simp only [hx]
  rw [show absDef_346 n k τ (Sum.inl l : PolynomialRingsStruct44 ι Unit s) = ackermannBound n k τ l from rfl, map_pow,
    show (WittVector.teichmuller p c * m) ^ ackermannBound n k τ l *
        (WittVector.teichmuller p c⁻¹ ^ ackermannBound n k τ l * z' (Sum.inl l)) =
      (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) ^ ackermannBound n k τ l *
        (m ^ ackermannBound n k τ l * z' (Sum.inl l)) by ring, hcc, one_pow, one_mul]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908

end

end

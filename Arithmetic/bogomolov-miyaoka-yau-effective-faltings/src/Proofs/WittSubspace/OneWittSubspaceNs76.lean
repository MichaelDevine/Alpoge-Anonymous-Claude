import Proofs.WittSubspace.FlatMatrixLinearStruct290
import Proofs.WittSubspace.CoreArithmeticNs6DefsIdealPrimeSpectrum
import Proofs.WittSubspace.WittSubspaceNs82WittSubspace336
import Proofs.WittSubspace.CoreArithmeticNs156Matrix690

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat.One
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module IsDedekindDomain
open Arithmetic2.WittSubspaceNs82 Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

abbrev WittSubspaceNs76 (r : ℕ) : Type := Fin 3 × Option (Fin (r ^ 2))
abbrev CoreArithmeticNs2806 (r : ℕ) : Type := Fin 2 ⊕ WittSubspaceNs76 r × Fin 3
def matrix_linear_exists_of_poly_lem : Fin 3 → ℤ := ![0, 1, -1]
def poly_eq_lem_2 {R : Type} [CommRing R] (j : Fin 3) (a b : R) : R := b - matrix_linear_exists_of_poly_lem j * a
namespace WittSubspaceNs76
variable {r : ℕ} (f : WittSubspaceNs76 r)
def e : ℕ := f.2.elim r (· + 1)
def mvpolyPolyIdealDef : Fin 3 → ℕ := f.2.elim ![1, 2, r + 1] fun _ => ![4, 8 * f.e + 9, 12 * f.e + 8]
def mvpolyPolyAbsDef_2 : MvPolynomial (CoreArithmeticNs2806 r) ℤ :=
  X (.inr (f, 2)) * poly_eq_lem_2 f.1 (X (.inl 0)) (X (.inl 1)) - X (.inr (f, 0)) ^ f.e * X (.inr (f, 1))
def wittSubspaceDef_534 (s l m : ℕ) : ℕ := MatrixLinearNs1090 m * ((f.e - 1) * l - s * f.e) - (f.e + m + 1)
end WittSubspaceNs76
def mvpolyPolyIdealDef (r : ℕ) : CoreArithmeticNs2806 r → ℕ := Sum.elim (fun _ => 1) fun x => x.1.mvpolyPolyIdealDef x.2
structure CoreArithmeticValuesNs {F : Type} [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) : Prop where
  eq : 2 * x * b = (b - a : 𝓞 F) ∧ ∀ j, poly_eq_lem_2 j a b ≠ 0
  mem : Δ ∣ a ∧ Δ ∣ b ∧ Δ ≠ 0 ∧ 32 * (logHeightFinrankDef_2 Δ + Real.log (3 * finrankExpDef_4 F)) ≤ θ
  le : logHeightFinrankDef_2 a ≤ θ ∧ ∀ j, logHeightFinrankDef_2 (poly_eq_lem_2 j a b) ≤ θ
  ge : ∀ v : InfinitePlace F, Real.exp (θ - 5) ≤ max (v a) (v b)
def ArtinGaloisNs2626 {F : Type} [Field F] [NumberField F] {r : ℕ} (f : WittSubspaceNs76 r) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (t : Fin 3 → 𝓞 F) :
    Prop := (∀ i, t i ≠ 0 ∧ Δ ∣ t i ∧ logHeightFinrankDef_2 (t i) ≤ f.mvpolyPolyIdealDef i * θ) ∧ t 2 * poly_eq_lem_2 f.1 a b = t 0 ^ f.e * t 1

def WittSubspaceNs228 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (f : WittSubspaceNs76 r) (P : CoreArithmeticNs16 (AlgClosureLoc6 p) (primeDef_54 2 (m + 1))), 1 ≤ r →
  4 * (r ^ 2 + 2) * wittSubspaceDef_902 s l m + 1 ≤ k → P ∈ IsWittSubmoduleWittLePred2 p (AlgClosureLoc6 p) m (fun j => (matrix_linear_exists_of_poly_lem j : WittSubspaceNs46 p)) (r ^ 2) l (MatrixLinearNs1090 m) s →
  ArtinGaloisNs134 p (m + 1) k WittSubspaceNs76.mvpolyPolyAbsDef_2 (mvpolyPolyIdealDef r) (X (.inr (f, 2)) ^ wittSubspaceDef_902 s l m)
    (fun _ : Unit => X (.inr (f, 0)) ^ f.wittSubspaceDef_534 s l m) (fun _ => f.wittSubspaceDef_534 s l m * f.mvpolyPolyIdealDef 0) Finset.univ
    (IsCoeffNatDegTotDegLePred s l m + wittSubspaceDef_902 s l m * f.mvpolyPolyIdealDef 2)
    (ev (AlgClosureLoc6 p) (primeDef_54 2 (m + 1)) (fun i => threeSiteGhzOrWittVar p (fun _ : CoreArithmeticNs2806 r => m + 1) (AlgClosureLoc6 p) (.inl i)) P)
def WittSubspaceNs28 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (ν : ℝ), x ≠ 0 → x ≠ 1 → Δ ≠ 0 →
  4 * (logHeightFinrankDef_2 Δ + Real.log (3 * finrankExpDef_4 F)) ≤ ν → 8 * ν ≤ AbcStatement.ht x → ∃ a b, CoreArithmeticValuesNs x Δ (AbcStatement.ht x + ν) a b ∧
    Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * (ν + 1)
def PrimeSpectrumStruct14 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (f : WittSubspaceNs76 r)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (y : HeightOneSpectrum (𝓞 F) → ℕ), CoreArithmeticValuesNs x Δ θ a b → f.2.isSome →
  (∀ v ∈ S, 0 < y v ∧ nat_deg_exists_lem v Δ ≤ y v ∧ f.e * y v ≤ nat_deg_exists_lem v (poly_eq_lem_2 f.1 a b)) →
  ∃ t, ArtinGaloisNs2626 f Δ θ a b t ∧ ∀ v ∈ S, nat_deg_exists_lem v (t 0) = y v ∧ nat_deg_exists_lem v (t 2) = nat_deg_exists_lem v Δ
def WittSubspaceNs308 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (j : Fin 3),
  2 ≤ r → 4 * r ≤ θ → CoreArithmeticValuesNs x Δ θ a b → ∃ t, ArtinGaloisNs2626 ((j, none) : WittSubspaceNs76 r) Δ θ a b t ∧ ∀ v : InfinitePlace F,
    r * Real.log (v (t 0)) ≤ (r - 1) * θ + Real.log (v ((poly_eq_lem_2 j a b : 𝓞 F) : F)) ∧ (r + 1) * θ - 2 * r ≤ Real.log (v (t 2))
def WittSubspaceNs128 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F), CoreArithmeticValuesNs x Δ θ a b →
  ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (j : HeightOneSpectrum (𝓞 F) → Fin 3) (j' : InfinitePlace F → Fin 3),
    let G := ∑ v ∈ S, nat_deg_exists_lem v (poly_eq_lem_2 (j v) a b) * mass_2 v +
      ∑ v : InfinitePlace F, v.mult * (θ - Real.log (v ((poly_eq_lem_2 (j' v) a b : 𝓞 F) : F)))
    finrank ℚ F * (3 * AbcStatement.ht x - 20) ≤ G ∧ G ≤ finrank ℚ F * (3 * θ) ∧
    ∑ v ∈ S, mass_2 v ≤ finrank ℚ F * AbcStatement.logarithmicRadical x ∧ ∑ v ∈ S, nat_deg_exists_lem v Δ * mass_2 v ≤ finrank ℚ F * logHeightFinrankDef_2 Δ

def IsConvexMeasureLePred64 (t : ℕ) : ℕ := wittSubspaceDef_336 3 t
def computable_eq_lem_26 (t : ℕ) : ℕ := wittSubspaceDef_312 (wittSubspaceDef_768 3) 3 t
def order (t : ℕ) : ℕ := wittSubspaceDef_748 3 (computable_eq_lem_26 t) + 1
def count_2 (t : ℕ) : ℕ := max (10 * IsConvexMeasureLePred64 t ^ 2) (order t)
def degree_2 (t : ℕ) : ℕ :=
  20 * IsConvexMeasureLePred64 t ^ 2 * wittSubspaceDef_902 (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) + mvpolyPolyDef_960 3 (computable_eq_lem_26 t)
def artin_galois_eq_lem_56 (t : ℕ) : ℕ := IsConvexMeasureLePred64 t * (IsConvexMeasureLePred64 t ^ 2 + order t)
def IsTensorLiouvilleExistsPred : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (t : ℕ), x ≠ 0 → x ≠ 1 →
  artin_galois_eq_lem_56 t * idealFinrankLogDef_2 (order t) F ≤ AbcStatement.ht x → AbcStatement.logarithmicRadical x ≤ (1 - 1 / (t + 1)) * AbcStatement.ht x →
  ∃ c : CombinatoricsGraphNs30 F (order t) (degree_2 t) (CoreArithmeticNs2806 (IsConvexMeasureLePred64 t)) (WittSubspaceNs76 (IsConvexMeasureLePred64 t)) (WittSubspaceNs76 (IsConvexMeasureLePred64 t)) Unit,
    AbcStatement.ht x ≤ c.θ ∧ c.MatrixLinearStruct290 .inl ∧ ∀ (p : ℕ) [Fact p.Prime], degree_2 t < p →
      ∃ (h : MvPolynomial (Fin 2) (AlgClosureLoc6 p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ degree_2 t ∧
        IsPolynomialRingsExistsPred102 p (fun _ : CoreArithmeticNs2806 (IsConvexMeasureLePred64 t) => order t) (AlgClosureLoc6 p) (rename .inl h) ∈
          Submodule.span (AlgClosureLoc6 p) {P | c.IsArtinGaloisMemPred54 p P} * IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (degree_2 t)
def wittSubspaceDef_136 (t : ℕ) : ℕ := 40 * order (t + 1) ^ 3 * artin_galois_eq_lem_56 (t + 1)

def IsCoreArithmeticEqPred2348 : Prop := InfPlaceIdealNormIdealStruct18 → WittSubspaceNs28
def WittSubspaceNs1198 : Prop := CoreArithmeticNs6.WittSubspaceNs124 → PrimeSpectrumStruct14
def IsWittSubspaceEqPred1126 : Prop := InfPlaceIdealNormIdealStruct18 → WittSubspaceNs308
def WittSubspaceNs382 : Prop := LogStruct38 → WittSubspaceNs28 → PrimeSpectrumStruct14 → WittSubspaceNs308 → WittSubspaceNs128 → WittSubspaceNs228 →
  IsPrimeEqPred40 3 (wittSubspaceDef_768 3) (wittSubspaceDef_748 3) (mvpolyPolyDef_960 3) → IsTensorLiouvilleExistsPred
def CoreArithmeticNs2094 : Prop := IsTensorLiouvilleExistsPred → ∀ (E : ℕ → ℕ) (C : ℕ → ℕ → ℕ), (∀ t, 2 ≤ E t) →
  (∀ t, MvpolyPolyPrimeStruct60 (E t) (order (t + 1)) (count_2 (t + 1)) (C t)) →
  SlopeOneWith wittSubspaceDef_136 (fun t => C t (degree_2 (t + 1)) + wittSubspaceDef_136 t) E
def CoreArithmeticNs3560 : Prop := ∀ t, wittSubspaceDef_136 t ≤ 2 ^ (2 ^ 13 * (t + 2))

end Arithmetic2.Flat.One

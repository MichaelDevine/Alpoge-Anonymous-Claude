module
public import Proofs.ArtinGalois.CurvesSchemesCurvesNs258

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def CombinatoricsGraphNs10.artinGaloisDef_1298 (𝓑 : CombinatoricsGraphNs10 k K) (i : Option (Fin (𝓑.m + 1))) : K :=
  i.elim 1 fun l => 𝓑.D (𝓑.ω l)

def CombinatoricsGraphNs10.artinGaloisDef_300 (𝓑 : CombinatoricsGraphNs10 k K) (i : Option (Fin (𝓑.m + 1))) : K :=
  i.elim 1 fun l => 𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l)

def artinGaloisDef_1380 {ι : Type} (v : ι → K) (i : ι × ι × ι) : K := v i.1 * v i.2.1 * v i.2.2

def CombinatoricsGraphNs10.detMatrixDef (𝓑 : CombinatoricsGraphNs10 k K) (a b : 𝓑.WittSubspaceNs16) : K := 𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a)
end Defs

section h_step_hyp_62022
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def CombinatoricsGraphNs10.IsMvpolyPolyPrimeLePred4 (𝓑 : CombinatoricsGraphNs10 F K) (n : ℕ) (H : ℝ) {ι : Type} [Fintype ι] (v : ι → K) (f : K) : Prop :=
  ∃ c : Fin (𝓑.m + 1) → ι → F[X], (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, ht ((c l i).coeff j) ≤ H) ∧
    f = ∑ l, ∑ i, aeval 𝓑.t (c l i) * 𝓑.ω l * v i

def CombinatoricsGraphNs10.IsCoeffNatDegSumExistsPred (𝓑 : CombinatoricsGraphNs10 F K) (n : ℕ) (H : ℝ) {ι : Type} [Fintype ι] (v : ι → K) (f : K) : Prop :=
  ∃ c : Fin (𝓑.m + 1) → ι → F[X], (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, ht ((c l i).coeff j) ≤ H) ∧
    f = ∑ l, ∑ i, aeval 𝓑.t⁻¹ (c l i) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) * v i
end h_step_hyp_62022

def ArtinGaloisNs1252 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (m : ℕ)
  (ω : Fin (m + 1) → K) (D : Derivation k K K) (s : K), MatrixLinearNs232 k K → Transcendental k t → D t = 1 →
  (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f ↔ ∃ c : Fin (m + 1) → k[X], f = ∑ l, aeval t (c l) * ω l) →
  LinearRecurrenceNs k t s → ∃ c : Fin (m + 1) → Option (Fin (m + 1)) → k[X],
    s = ∑ l, ∑ i, aeval t (c l i) * ω l * i.elim 1 fun l' => D (ω l')

def SumStruct138 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (m : ℕ)
  (ω : Fin (m + 1) → K) (D : Derivation k K K) (s s' : K), MatrixLinearNs232 k K → Transcendental k t → D t = 1 →
  (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f ↔ ∃ c : Fin (m + 1) → k[X], f = ∑ l, aeval t (c l) * ω l) →
  LinearRecurrenceNs k t s → LinearRecurrenceNs k t s' →
    ∃ c : Fin (m + 1) → Option (Fin (m + 1)) × Option (Fin (m + 1)) × Option (Fin (m + 1)) → k[X],
      s * D s' - s' * D s = ∑ l, ∑ i, aeval t (c l i) * ω l *
        artinGaloisDef_1380 (fun j : Option (Fin (m + 1)) => j.elim 1 fun l' => D (ω l')) i

def ArtinGaloisStruct674 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K)
  (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), Sized2 𝓑 P y g H → ∀ a b,
    (∃ n H', 𝓑.IsMvpolyPolyPrimeLePred4 n H' 𝓑.artinGaloisDef_1298 (𝓑.s a)) ∧
    (∃ n H', 𝓑.IsCoeffNatDegSumExistsPred n H' 𝓑.artinGaloisDef_300 (𝓑.t ^ 2 * 𝓑.s a)) ∧
    (∃ n H', 𝓑.IsMvpolyPolyPrimeLePred4 n H' (artinGaloisDef_1380 𝓑.artinGaloisDef_1298) (𝓑.detMatrixDef a b)) ∧
    ∃ n H', 𝓑.IsCoeffNatDegSumExistsPred n H' (artinGaloisDef_1380 𝓑.artinGaloisDef_300) (𝓑.t ^ 6 * 𝓑.detMatrixDef a b)

def MatrixStruct74 : Prop := ∀ (F : Type) [Field F] [NumberField F] (p q : ℕ) (A : Matrix (Fin p) (Fin q) F)
  (b : Fin p → F) (H : ℝ), 0 ≤ H → (∀ i j, ht (A i j) ≤ H) → (∀ i, ht (b i) ≤ H) → (∃ x, A.mulVec x = b) →
    ∃ x, A.mulVec x = b ∧ ∀ j, ht (x j) ≤ (p + q + 2) ^ (p + q + 2) * (1 + H)

def CoeffNatDegStruct6 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), Sized2 𝓑 P y g H →
    ∃ q q' : F[X], q ≠ 0 ∧ q' ≠ 0 ∧ q.natDegree ≤ G g ∧ q'.natDegree ≤ G g ∧
      (∀ j, ht (q.coeff j) ≤ G g * (1 + H) ∧ ht (q'.coeff j) ≤ G g * (1 + H)) ∧
      (∀ i, 𝓑.IsMvpolyPolyPrimeLePred4 (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t q * 𝓑.artinGaloisDef_1298 i) ∧
        𝓑.IsCoeffNatDegSumExistsPred (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t⁻¹ q' * 𝓑.artinGaloisDef_300 i)) ∧
      ∀ a, 𝓑.IsMvpolyPolyPrimeLePred4 (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t q * 𝓑.s a) ∧
        𝓑.IsCoeffNatDegSumExistsPred (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t⁻¹ q' * (𝓑.t ^ 2 * 𝓑.s a))

def ArtinGaloisStruct338 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : CombinatoricsGraphNs10 F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), Sized2 𝓑 P y g H → ∀ a b,
    𝓑.IsMvpolyPolyPrimeLePred4 (G g) (G g * (1 + H)) 𝓑.artinGaloisDef_1298 (𝓑.s a) ∧
    𝓑.IsCoeffNatDegSumExistsPred (G g) (G g * (1 + H)) 𝓑.artinGaloisDef_300 (𝓑.t ^ 2 * 𝓑.s a) ∧
    𝓑.IsMvpolyPolyPrimeLePred4 (G g) (G g * (1 + H)) (artinGaloisDef_1380 𝓑.artinGaloisDef_1298) (𝓑.detMatrixDef a b) ∧
    𝓑.IsCoeffNatDegSumExistsPred (G g) (G g * (1 + H)) (artinGaloisDef_1380 𝓑.artinGaloisDef_300) (𝓑.t ^ 6 * 𝓑.detMatrixDef a b)

def CoeffStruct24 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : CombinatoricsGraphNs10 F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), Sized2 𝓑 P y g H → ∀ (O : points_2 F K)
  (w : AbsoluteValue F ℝ) (ν : ℝ), 1 ≤ ν → (∀ l l' a j, w ((𝓑.table l l' a).coeff j) ≤ ν) → 𝓑.t ∈ O.1 →
    (∀ l, 𝓑.ω l ∈ O.1) →
      (w (value_2 O 𝓑.t) ≤ 1 → ∀ l, IsInfPlaceFinPlaceLePred w (G g) (value_2 O (𝓑.ω l)) (ν ^ G g)) ∧
      (1 ≤ w (value_2 O 𝓑.t) → ∀ l, IsInfPlaceFinPlaceLePred w (G g) (value_2 O (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) (ν ^ G g))

def IsArtinGaloisEqPred1274 : Prop := ArtinGaloisNs1252 → SumStruct138 → ArtinGaloisStruct674

def IsArtinGaloisEqPred1236 : Prop := IsPolynomialRingsLePred138 → ∀ G, CoreArithmeticNs3170 G → CoeffNatDegStruct6 G^[3]

def IsArtinGaloisEqPred1868 : Prop := IsPolynomialRingsLePred138 → ArtinGaloisStruct674 → MatrixStruct74 → ∀ G, CoreArithmeticNs3170 G →
  CoeffNatDegStruct6 G → ArtinGaloisStruct338 G^[3]

def IsArtinGaloisEqPred1600 : Prop := IsPolynomialRingsLePred138 → SchemesCurvesNs258 → ∀ G, CoreArithmeticNs3170 G → CoeffStruct24 G^[3]

def IsArtinGaloisEqPred1770 : Prop := IsPolynomialRingsLePred138 → SchemesCurvesNs258 → LinIndepSubmoduleBijStruct → ∀ G G', Lift G G' → IsConvexMeasureExistsPred98 G →
  ArtinGaloisStruct338 G^[9] → CoeffStruct24 G^[3] → CardStruct60 G'

def IsArtinGaloisEqPred2180 : Prop := ArtinGaloisNs1252 → SumStruct138 → IsArtinGaloisEqPred1274 → MatrixStruct74 →
  IsArtinGaloisEqPred1236 → IsArtinGaloisEqPred1868 → IsArtinGaloisEqPred1600 → IsArtinGaloisEqPred1770 → IsPolynomialRingsLePred138 → PolynomialRingsNs1570

end Corollaries.Curves

import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart6

noncomputable section

open Arithmetic2.V.SchemeSetting Arithmetic2.ArtinGaloisNs2112

namespace Arithmetic2.PolynomialRingsNs1682

variable {L K : Type} [Field L] [Field K] [Algebra L K] {t p m : ℕ}

variable (L) in
def sum_eq_lem_32 (c : Fin t → K) (y : Fin t → Fin p → K) : ⋀[K]^p Ω[K⁄L] := ∑ a, c a • wedgeD L p (y a)

def IsSumProdExistsPred2 (O : ValuationSubring K) (ω : ⋀[K]^p Ω[K⁄L]) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K), (∀ a, c a ∈ O) ∧ ω = sum_eq_lem_32 L (fun a => c a / ∏ i, y a i) y

def IsSumProdExistsPred (O : ValuationSubring K) (η : PluriForm L K p m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧
    η = ∑ a, (c a / ∏ e, ∏ i, y a e i) • (PiTensorProduct.tprod K fun e => wedgeD L p (y a e) : PluriForm L K p m)

def poly_eq_lem_2 (m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : K) : PluriForm L K p m :=
  f • (PiTensorProduct.tprod K fun _ => ω : PluriForm L K p m)

def IsIdealPrimeExistsPred10 {X : ArtinGaloisNs80 L K} (Δ : PolynomialRingsNs1372 X) (n m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  IndependentRatios L p m (fun i => poly_eq_lem_2 m ω (f i)) ∧ ∀ i b (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (ι : _), PolynomialRingsNs1616 Δ b q z ι ∧ IsArtinGaloisPropPred32 Δ (X.localRing b q) z ι (poly_eq_lem_2 m ω (f i))

def SumStruct126 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (t p : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K), Nonempty (ArtinGaloisNs80 L K) →
  (∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → IsSumProdExistsPred2 O (sum_eq_lem_32 L c y)) →
    ∑ a, wedgeD L (p + 1) (Fin.cons (c a) (y a)) = 0

def CoreArithmeticStruct126 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L])
  (f : Fin (p + 2) → K), Nonempty (ArtinGaloisNs80 L K) → poly_eq_lem_2 m ω (f 0) ≠ 0 →
  (∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) → IsSumProdExistsPred O (poly_eq_lem_2 m ω (f i))) →
    ¬ AlgebraicIndependent L fun i : Fin (p + 1) => f i.succ / f 0

def PolynomialRingsNs368 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L])
  (f : Fin (p + 1) → K), Nonempty (ArtinGaloisNs80 L K) → IndependentRatios L p m (fun i => poly_eq_lem_2 m ω (f i)) →
  (∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) → IsSumProdExistsPred O (poly_eq_lem_2 m ω (f i))) →
    ∃ a : K, ω = a • wedgeD L p fun i => f i.succ / f 0

def CoreArithmeticStruct26 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K)
  (Δ : PolynomialRingsNs1372 X) (n : ℕ), IsIdealPrimeExistsPred22 Δ n →
    (IsArtinGaloisEqPred322 Δ ↔ ¬ ∃ (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : _), IsIdealPrimeExistsPred10 Δ n m ω f)

def CoreArithmeticStruct410 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K),
  IsArtinGaloisEqPred2 X → (IsArtinGaloisEqPred708 L K ↔ ¬ ∃ (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : Fin (p + 1) → K), 0 < p ∧
    IndependentRatios L p m (fun i => poly_eq_lem_2 m ω (f i)) ∧ ∀ i b q, IsRegularOn L p m (X.localRing b q) (poly_eq_lem_2 m ω (f i)))

end Arithmetic2.PolynomialRingsNs1682

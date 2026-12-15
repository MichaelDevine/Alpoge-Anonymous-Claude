module
public import Proofs.AbelianHeights.WittSubspaceNs66PolynomialRingsNs116
public import Proofs.PolynomialRings.WittSubspaceNs66PolynomialRingsNs1506
public import Proofs.PolynomialRings.MatrixLinearNs2526DefsPolynomialRingsMem
public import Proofs.MatrixLinear.PolynomialRingsNs86MatrixLinear144

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial NumberField AbcStatement Arithmetic2.V.EffectiveForm
open Arithmetic2.V.MatrixLinearNs1664 (padicNormAbsPrimeDef)
open Fintype (card)

structure MatrixLinearNs598 (γ : Type) (s : ℕ) (ι : Type) where
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  monic : W.Monic

namespace MatrixLinearNs598
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r r' : ℕ} (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S)

def PolynomialRingsNs10 (g : ℕ) : Prop := card γ ≤ g ∧ PolynomialRingsNs1488 g 𝒮.W ∧ PolynomialRingsNs1488 g 𝒮.B ∧ (∀ l, PolynomialRingsNs1488 g (𝒮.A l)) ∧
  ∀ i, Bounded2 g (ρ i)

def artinGaloisDef_50 (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) : S := mvpolyPolyDef_1352 c t ϑ (𝒮.A l) / mvpolyPolyDef_1352 c t ϑ 𝒮.B

def Regular2 (t : Fin s → S) (ϑ : S) : Prop := mvpolyPolyDef_1352 c t ϑ 𝒮.W = 0 ∧ mvpolyPolyDef_1352 c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 ∧
  ∀ l, 𝒮.artinGaloisDef_50 c t ϑ l ≠ 0

def MatrixLinearNs108 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  let d := fun h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) =>
    ∑ k, z k * mvpolyPolyDef_1352 c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))
  d f - mvpolyPolyDef_1352 c t ϑ (Polynomial.derivative f) * d 𝒮.W / mvpolyPolyDef_1352 c t ϑ (Polynomial.derivative 𝒮.W)

def polynomialRingsDef_630 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) : S :=
  𝒮.MatrixLinearNs108 c t ϑ z (𝒮.A l) / mvpolyPolyDef_1352 c t ϑ (𝒮.A l) - 𝒮.MatrixLinearNs108 c t ϑ z 𝒮.B / mvpolyPolyDef_1352 c t ϑ 𝒮.B

def mvpolyPolyMvpolyDef (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) : S :=
  (Matrix.of fun j i => 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det

def CoreArithmeticModelNs (e : Fin s ↪ σ) : Prop := ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
  𝒮.Regular2 (algebraMap S S' ∘ c) t ϑ → (∀ i, aeval (𝒮.artinGaloisDef_50 (algebraMap S S' ∘ c) t ϑ) (ρ i) = 0) ∧
    ∀ j, 𝒮.artinGaloisDef_50 (algebraMap S S' ∘ c) t ϑ (.inl (e j)) = t j

def IsDerivSumEqZeroPred2 (t : Fin s → S) (ϑ : S) (z : γ → S) : Prop := ∀ i, ∑ l, aeval (𝒮.artinGaloisDef_50 c t ϑ) (pderiv l (ρ i)) *
  (𝒮.artinGaloisDef_50 c t ϑ l * 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim z 0) l) = 0

def IsMvpolyPolySumExistsPred (t : Fin s → S) (ϑ : S) (z : Fin r' → γ → S) : Prop := ∀ v : σ → S, ∃ (y : Fin s → S) (y' : Fin r' → S),
  ∀ i, v i = 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (∑ b, y' b • z b) y) (.inl i)

def ConvexMeasureNs10 (n : ℕ) (z : Fin r' → γ → S)
    (q : Fin r' → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S) (t₀ : Fin s → S) (h_step_hyp_47282 : S) :
    Prop := (∀ b I l k, (q b I l k).totalDegree ≤ n) ∧ 𝒮.Regular2 c t₀ h_step_hyp_47282 ∧ 𝒮.IsMvpolyPolySumExistsPred c t₀ h_step_hyp_47282 z ∧
  ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), let c' := algebraMap S S' ∘ c
    𝒮.Regular2 c' t ϑ → ∀ b, 𝒮.IsDerivSumEqZeroPred2 ρ c' t ϑ (algebraMap S S' ∘ z b) ∧ ∀ I y, 𝒮.mvpolyPolyMvpolyDef c' t ϑ I ≠ 0 →
      let v := 𝒮.polynomialRingsDef_630 c' t ϑ (Sum.elim (algebraMap S S' ∘ z b) y)
      (∀ j, v (I j) = 0) → ∀ l, v l ^ n +
        ∑ k, aeval (fun I' => 𝒮.mvpolyPolyMvpolyDef c' t ϑ I' / 𝒮.mvpolyPolyMvpolyDef c' t ϑ I) (q b I l k) * v l ^ (k : ℕ) = 0
end MatrixLinearNs598

variable (a : ℕ) (G : ℕ → ℕ)

def MatrixLinearNs604 : Prop := ∀ (g s : ℕ) (κ K ι : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] [Finite ι]
  (t : Option (Fin s) → K) (W den : MvPolynomial (Option (Fin s)) κ) (num : Option ι → MvPolynomial (Option (Fin s)) κ)
  (f : Option ι → K), s ≤ a → W ≠ 0 → W.totalDegree ≤ g → aeval t W = 0 → den.totalDegree ≤ g → aeval t den ≠ 0 →
  (∀ o, (num o).totalDegree ≤ g ∧ aeval t den * f o = aeval t (num o)) → AlgebraicIndependent κ (t ∘ some) →
  IsIntegral (Algebra.adjoin κ (Set.range (f ∘ some))) (f none) → ∃ q : Polynomial (MvPolynomial ι κ), q.Monic ∧
    q.natDegree ≤ G g ∧ (∀ k, (q.coeff k).totalDegree ≤ G g) ∧ q.eval₂ (aeval (f ∘ some)).toRingHom (f none) = 0

def PolynomialRingsStruct180 : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
  (s r g : ℕ) (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) ρ (e : Fin s ↪ σ) (c : γ → Ω) (t : Fin s → Ω) (ϑ : Ω), card σ + r ≤ a →
  𝒮.PolynomialRingsNs10 ρ g → 𝒮.CoreArithmeticModelNs ρ c e → 𝒮.Regular2 c t ϑ → AlgebraicIndependent ℚ (𝒮.artinGaloisDef_50 c t ϑ ∘ .inl) →
    ∃ (z : Fin (card σ) → γ → Ω), ∃ q t₀ h_step_hyp_47282, 𝒮.ConvexMeasureNs10 ρ c (G g) z q t₀ h_step_hyp_47282

def MvpolyPolyStruct250 : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r n g : ℕ)
  (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) ρ, s ≤ card σ → (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.PolynomialRingsNs10 ρ g →
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ G g ∧ (∀ i, Bounded2 (G g) (Y i)) ∧
    ∀ (S : Type) [Field S] [CharZero S] (c : γ → S),
      (∀ (z : Fin (card σ) → γ → S) q t₀ h_step_hyp_47282, 𝒮.ConvexMeasureNs10 ρ c n z q t₀ h_step_hyp_47282 → PolynomialRingsNs86.IsMvpolyPolyExistsPred234 Y c) ∧
      ∀ y : ι → S, (∀ i, aeval (Sum.elim c y) (Y i) = 0) → ∃ (z : Fin (card σ) → γ → S), ∃ q t₀ h_step_hyp_47282,
        𝒮.ConvexMeasureNs10 ρ c n z q t₀ h_step_hyp_47282 ∧ (∀ b k, z b k ∈ Set.range y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (Set.range y)

def MvpolyPolyStruct70 : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r g : ℕ) (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) ρ
  (e : Fin s ↪ σ), card σ + r ≤ a → 𝒮.PolynomialRingsNs10 ρ g → ∃ (κ : Type) (_ : Fintype κ) (V : κ → MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ),
    (∀ i, Bounded2 (G g) (V i)) ∧ ∀ (S : Type) [Field S] [CharZero S] (x : σ → S) (c : γ → S) (ϑ : S),
      (∃ y, ∀ i, aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (V i) = 0) ↔
        𝒮.CoreArithmeticModelNs ρ c e ∧ 𝒮.Regular2 c (x ∘ e) ϑ ∧ 𝒮.artinGaloisDef_50 c (x ∘ e) ϑ ∘ .inl = x

def FinrankCardCoeffStruct2 : Prop := ∀ (γ σ E : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [NumberField E]
  (s r n N : ℕ) (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (h : ℝ) (y : Finset E) (z : Fin (card σ) → γ → E) q t₀ h_step_hyp_47282,
  𝒮.ConvexMeasureNs10 ρ (algebraMap ℚ E ∘ c) n z q t₀ h_step_hyp_47282 → Module.finrank ℚ E ≤ N → y.card ≤ N → (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N →
  1 ≤ h → (∀ x ∈ y, ht x ≤ h) → (∀ b k, z b k ∈ y) → (∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)) →
    ∃ (z' : Fin (card σ) → γ → ℤ) (m₀ m₁ : ℕ), 0 < m₀ ∧ 0 < m₁ ∧ Real.log (m₀ * m₁) ≤ (N + 2) ^ 6 * h ∧
      (∀ b k, ht (z' b k : ℚ) ≤ (N + 2) ^ 6 * h) ∧ 𝒮.IsMvpolyPolySumExistsPred (algebraMap ℚ E ∘ c) t₀ h_step_hyp_47282 (fun b k => (z' b k : E)) ∧
      ∀ (t : Fin s → ℚ) (ϑ : ℚ), 𝒮.Regular2 c t ϑ → ∀ b, 𝒮.IsDerivSumEqZeroPred2 ρ c t ϑ (fun k => z' b k) ∧ ∀ w I v,
        𝒮.mvpolyPolyMvpolyDef c t ϑ I ≠ 0 → (∀ I', padicNormAbsPrimeDef w (𝒮.mvpolyPolyMvpolyDef c t ϑ I') ≤ padicNormAbsPrimeDef w (𝒮.mvpolyPolyMvpolyDef c t ϑ I)) →
        (∀ j, 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (fun k => z' b k) v) (I j) = 0) → ∀ l,
          padicNormAbsPrimeDef w (m₀ * 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (fun k => z' b k) v) l) ≤ w.elim (m₀ * m₁ : ℝ) fun _ => 1

def MvpolyPolyStruct408 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : PolynomialRingsNs116 σ r) (g : ℕ) (x : σ ⊕ Fin r → ℚ) V A
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), card σ + r ≤ a → (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → 𝓛.PolynomialRingsNs10 g → 𝓛.ArtinGaloisNs1958 x V A →
  let t := fun i => x (.inl (𝓛.e i))
  IsMvpolyPolyExistsPred246 (G g) (G g * 𝓛.height_2) t ∨ ∃ (γ : Type) (_ : Fintype γ) (𝒮 : MatrixLinearNs598 γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : ℚ),
    𝒮.PolynomialRingsNs10 ρ (G g) ∧ (∀ k, ht (c k) ≤ G g * 𝓛.height_2) ∧ 𝒮.CoreArithmeticModelNs ρ c 𝓛.e ∧ 𝒮.Regular2 c t ϑ ∧ 𝒮.artinGaloisDef_50 c t ϑ = x ∧
    QuotOfSize (G g) (Sum.elim c x) ϑ ∧ (∀ j l, 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) ∧
    ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ) (t₀ : Fin 𝓛.s → E) (h_step_hyp_47282 : E) (h : ℝ),
      (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.Regular2 (algebraMap ℚ E ∘ c) t₀ h_step_hyp_47282 →
      𝒮.IsMvpolyPolySumExistsPred (algebraMap ℚ E ∘ c) t₀ h_step_hyp_47282 (fun b k => (z b k : E)) →
        IsMvpolyPolyExistsPred246 (G g) (G g * (𝓛.height_2 + |h|)) t ∨ 𝒮.IsMvpolyPolySumExistsPred c t ϑ fun b k => (z b k : ℚ)

def IsPolynomialRingsEqPred472 : Prop := PolynomialRingsNs86.MatrixLinearPolyNs → PolynomialRingsNs10.MvpolyPolyCoeffStruct20 →
  ∀ a G G', CoreArithmeticNs24 a G G' → MatrixLinearNs604 a G'
def IsPolynomialRingsEqPred894 : Prop := MatrixLinearNs2526.PolynomialRingsStruct376 → MatrixLinearNs2526.PolynomialRingsStruct130 → MatrixLinearNs2526.PolynomialRingsStruct226 →
  ∀ a G G', CoreArithmeticNs24 a G G' → MatrixLinearNs604 a G → PolynomialRingsStruct180 a G'
def IsPolynomialRingsEqPred1338 : Prop := ∀ a G G', CoreArithmeticNs24 a G G' → MvpolyPolyStruct250 a G' ∧ MvpolyPolyStruct70 a G'
def PolynomialRingsNs2264 : Prop := MatrixLinearNs768.PolynomialRingsNs14.IsMvpolyPolyExistsPred24 → ∀ a G G', CoreArithmeticNs24 a G G' → IsSumLePred28 G →
  PolynomialRingsNs1758 a G → AbelianHeightsNs20 a G → PolynomialRingsNs1234 G → MvpolyPolyStruct408 a G'
def PolynomialRingsNs1542 : Prop := PolynomialRingsNs86.HeightTransfer → PolynomialRingsNs86.IsSumExistsPred72 → FinrankCardCoeffStruct2 → ∀ a G G', CoreArithmeticNs24 a G G' →
  MvpolyPolyStruct408 a G → PolynomialRingsStruct180 a G → MvpolyPolyStruct250 a G → MvpolyPolyStruct70 a G →
  AbelianHeightsNs502 a G' fun g => 2 ^ G' g

end Arithmetic2.V.WittSubspaceNs66

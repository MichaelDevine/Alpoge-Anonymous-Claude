import Proofs.WittSubspace.PointBoundsMvpolyPolyInf
import Proofs.AbelianHeights.AbelianHeightsNs502AbelianHeightsLe

noncomputable section
namespace Arithmetic2.Variants.PointBounds.PolynomialRingsNs1542
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.RelativeForm (ArtinGaloisNs1958 height_2 MatrixMatrixStruct2 PolynomialRingsNs74)
open AbcStatement (ht)
open Fintype (card)

def IsWittSubspaceEqPred458 : Prop := ∀ (K γ σ τ : Type) [Field K] [CharZero K] [Fintype γ] [Fintype σ] [DecidableEq σ] (s r : ℕ)
  (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K) (ϑ : K) (z : γ → K) (l : σ ⊕ Fin r) (w : τ → K)
  (g₀ : ℕ) (φ : γ ⊕ Fin s → τ), w ∘ φ = Sum.elim c t → ∀ ζ : γ → τ, w ∘ ζ = z → ∀ i : τ,
  PolynomialRingsNs1488 g₀ 𝒮.W → PolynomialRingsNs1488 g₀ 𝒮.B → PolynomialRingsNs1488 g₀ (𝒮.A l) → QuotOfSize g₀ w ϑ → 𝒮.Regular2 c t ϑ →
  QuotOfSize (100 * (card γ + s + 1) * (2 * g₀ + 2) ^ 3) w (w i * 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim z 0) l)

def WittSubspaceNs554 : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ]
  (r : ℕ) (𝓛 : PolynomialRingsNs116 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), ArtinGaloisNs1958 𝓛 c₀ x V A → ∀ ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ,
  (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → ∀ (𝒮 : MatrixLinearNs598 γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (t : Fin 𝓛.s → F) (ϑ : F),
  t = (fun i => x (.inl (𝓛.e i))) → 𝒮.artinGaloisDef_50 c t ϑ = x →
  (∀ j l, 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) →
  ∀ (z' : Fin (card σ) → γ → F) (Λ : ℝ), 0 ≤ Λ → 𝒮.IsMvpolyPolySumExistsPred c t ϑ z' →
  (∀ b, 𝒮.IsDerivSumEqZeroPred2 ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.mvpolyPolyMvpolyDef c t ϑ I ≠ 0 →
    (∀ j, 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
      (∀ w : FinitePlace F, (∀ I', w (𝒮.mvpolyPolyMvpolyDef c t ϑ I') ≤ w (𝒮.mvpolyPolyMvpolyDef c t ϑ I)) →
        w (𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
      ∀ w : InfinitePlace F, (∀ I', w (𝒮.mvpolyPolyMvpolyDef c t ϑ I') ≤ w (𝒮.mvpolyPolyMvpolyDef c t ϑ I)) →
        w (𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp Λ) →
  PolynomialRingsNs74 𝓛 c₀ x A (fun b l => x l * 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (z' b) 0) l) Λ

def PolynomialRingsNs638 : Prop := PolynomialRingsNs86.HeightTransfer → ∀ (a : ℕ) (G G' : ℕ → ℕ), CoreArithmeticNs24 a G G' →
  PolynomialRingsStruct180 a G → MvpolyPolyStruct70 a G → ∀ (F γ σ ι κ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ]
  [DecidableEq σ] [Fintype ι] [Fintype κ] (s r g : ℕ) (e : Fin s ↪ σ) (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F) (ϑ : F) (x : σ ⊕ Fin r → F)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card σ + r ≤ a → 𝒮.PolynomialRingsNs10 ρ (G g) → 𝒮.CoreArithmeticModelNs ρ c e →
  𝒮.Regular2 c (fun i => x (.inl (e i))) ϑ → 𝒮.artinGaloisDef_50 c (fun i => x (.inl (e i))) ϑ = x →
  card ι ≤ G (G (G g)) → (∀ i, Bounded2 (G (G (G g))) (Y i)) →
  (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (z : Fin (card σ) → γ → S) q t₀ h_step_hyp_47282,
    𝒮.ConvexMeasureNs10 ρ c (G (G g)) z q t₀ h_step_hyp_47282 → PolynomialRingsNs86.IsMvpolyPolyExistsPred234 Y c) →
  Exceptional (2 ^ G' g) (x ∘ .inl) ∨ PolynomialRingsNs86.IsMvpolyPolyExistsPred234 Y (algebraMap F (AlgebraicClosure F) ∘ c)

def IsMvpolyPolyExistsPred202 : Prop := PolynomialRingsNs86.IsSumExistsPred72 → ∀ (F γ σ ι κ : Type) [Field F] [NumberField F] [Fintype γ]
  [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ] (s r n M : ℕ) (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ M →
  (∀ i, Bounded2 M (Y i)) →
  (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (y : ι → S), (∀ i, aeval (Sum.elim c y) (Y i) = 0) →
    ∃ (z : Fin (card σ) → γ → S) (q : _) (t₀ : _) (h_step_hyp_47282 : S), 𝒮.ConvexMeasureNs10 ρ c n z q t₀ h_step_hyp_47282 ∧
      (∀ b k, z b k ∈ Set.range y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (Set.range y)) →
  PolynomialRingsNs86.IsMvpolyPolyExistsPred234 Y (algebraMap F (AlgebraicClosure F) ∘ c) →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (y : Finset E) (z : Fin (card σ) → γ → E)
    (q : _) (t₀ : _) (h_step_hyp_47282 : E), 𝒮.ConvexMeasureNs10 ρ (algebraMap F E ∘ c) n z q t₀ h_step_hyp_47282 ∧
    finrank F E ≤ PolynomialRingsNs86.matrixLinearDef_702 M M ^ M ∧ y.card ≤ M ∧
    (∀ u ∈ y, ht u ≤ PolynomialRingsNs86.matrixLinearDef_702 M M ^ 3 * (1 + ∑ j, ht (c j))) ∧ (∀ b k, z b k ∈ y) ∧
    ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)

def wittSubspaceDef_134 (G : ℕ → ℕ) (g m r s : ℕ) : ℕ :=
  PolynomialRingsNs86.matrixLinearDef_702 (G (G (G g))) (G (G (G g))) ^ G (G (G g)) + G (G (G g)) +
    (G (G g) + 1) ^ ((m + r) ^ s + 1)

def wittSubspaceDef_118 (G : ℕ → ℕ) (g m r s : ℕ) (S e₀ : ℝ) : ℝ :=
  ((wittSubspaceDef_134 G g m r s : ℝ) + 2) ^ 6 *
    ((PolynomialRingsNs86.matrixLinearDef_702 (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 * (1 + S) + e₀)

def CoreArithmeticNs2888 : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), CoreArithmeticNs24 a G G' → ∀ (g m r s : ℕ) (H e₀ S : ℝ), s ≤ m →
  (m + r + 1) ^ (m + 1) ≤ a → 1 ≤ H → 0 ≤ e₀ → 0 ≤ S → S ≤ G g * (G g * H) →
  wittSubspaceDef_118 G g m r s S e₀ ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) ∧
  (G g : ℝ) * (H + |wittSubspaceDef_118 G g m r s S e₀|) ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) ∧
  (G g : ℝ) * H ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀)

def IsMvpolyPolyMatrixLePred4 : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), CoreArithmeticNs24 a G G' → ∀ (F γ σ : Type) [Field F] [NumberField F]
  [Fintype γ] [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : PolynomialRingsNs116 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), (card σ + r + 1) ^ (card σ + 1) ≤ a →
  ArtinGaloisNs1958 𝓛 c₀ x V A → ∀ ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ, (∀ i, 𝓛.ρ i = rename .inr (ρ i)) →
  ∀ (𝒮 : MatrixLinearNs598 γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (t : Fin 𝓛.s → F) (ϑ : F) (Λ₀ Λ : ℝ),
  t = (fun i => x (.inl (𝓛.e i))) → 𝒮.PolynomialRingsNs10 ρ (G g) → 0 ≤ Λ₀ → Λ₀ ≤ Λ → (∀ k, ht (c k) ≤ Λ) → 𝒮.Regular2 c t ϑ →
  𝒮.artinGaloisDef_50 c t ϑ = x → QuotOfSize (G g) (Sum.elim c x) ϑ →
  (∀ j l, 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) →
  ∀ z' : Fin (card σ) → γ → F, (∀ b k, ht (z' b k) ≤ Λ₀) → 𝒮.IsMvpolyPolySumExistsPred c t ϑ z' →
  (∀ b, 𝒮.IsDerivSumEqZeroPred2 ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.mvpolyPolyMvpolyDef c t ϑ I ≠ 0 →
    (∀ j, 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
      (∀ w : FinitePlace F, (∀ I', w (𝒮.mvpolyPolyMvpolyDef c t ϑ I') ≤ w (𝒮.mvpolyPolyMvpolyDef c t ϑ I)) →
        w (𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
      ∀ w : InfinitePlace F, (∀ I', w (𝒮.mvpolyPolyMvpolyDef c t ϑ I') ≤ w (𝒮.mvpolyPolyMvpolyDef c t ϑ I)) →
        w (𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp Λ₀) →
  MatrixMatrixStruct2 𝓛 c₀ x A (G' g) Λ

def CoreArithmeticNs2976 : Prop := IsMvpolyPolyMatrixLePred4 → PolynomialRingsNs638 → IsMvpolyPolyExistsPred202 → CoreArithmeticNs2888 →
  Arithmetic2.PointBounds.PolynomialRingsNs1542

end Arithmetic2.Variants.PointBounds.PolynomialRingsNs1542

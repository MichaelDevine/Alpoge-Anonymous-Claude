import Proofs.AbelianHeights.AbelianHeightsStateNsStateSubmoduleMem284

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs70
open NumberField Height MvPolynomial Module WittSubspaceNs424

def mvpolyPolyDef_92 {ι τ F : Type} [Field F] (ρ : ι → MvPolynomial τ F) : (Σ i, (ρ i).support) → F :=
  fun p => (ρ p.1).coeff p.2

def mvpolyPolyDef_1390 {ι τ F : Type} [Field F] (ρ : ι → MvPolynomial τ F) (i : ι) :
    MvPolynomial ((Σ i, (ρ i).support) ⊕ τ) ℤ :=
  ∑ α : (ρ i).support, X (.inl ⟨i, α⟩) * monomial (Finsupp.mapDomain Sum.inr α.1) 1

def IsMvpolyPolyCardExistsPred12 : Prop := ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] (ρ : ι → MvPolynomial τ F),
  Fintype.card ι ≤ n + 3 → Fintype.card τ ≤ n + 3 → (∀ i, ∃ δ ≤ n + 3, (ρ i).IsHomogeneous δ) →
    Fintype.card ((Σ i, (ρ i).support) ⊕ τ) ≤ abelianHeightsDef_302 n ∧ ∀ i, ConvexMeasurePermNs Sum.isLeft (abelianHeightsDef_302 n) (mvpolyPolyDef_1390 ρ i)

def MvpolyPolyDerivStruct52 : Prop := ∀ (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] (ρ : ι → MvPolynomial τ F) (z : τ → F)
  (w : (Σ i, (ρ i).support) ⊕ τ → F) (i : ι),
  aeval (Sum.elim (mvpolyPolyDef_92 ρ) z) (mvpolyPolyDef_1390 ρ i) = eval z (ρ i) ∧
    ((∀ k, w (.inl k) = 0) → ∑ l, w l * aeval (Sum.elim (mvpolyPolyDef_92 ρ) z) (pderiv l (mvpolyPolyDef_1390 ρ i)) =
      ∑ l, w (.inr l) * eval z (pderiv l (ρ i)))

def AbelianHeightsNs456 : Prop := ∀ (κ τ F : Type) [Fintype κ] [Fintype τ] [Field F] [NumberField F] (c : κ → F) (z : τ → F)
  (Λ : Set τ), logHeightDef Sum.isLeft (Sum.elim c z) true = logHeight c ∧
    logHeightDef Sum.isLeft (Sum.elim c z) false = logHeight z ∧
    IsMvpolyPolyFinPlaceExistsPred2 Sum.isLeft (Sum.inr '' Λ) (Sum.elim c z) = IsMvpolyPolyFinPlaceExistsPred2 (fun _ => ()) Λ z

def LogHeightCardSumStruct : Prop := ∀ (κ τ F : Type) [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ] [Field F]
  [NumberField F] (c : κ → F) (z : τ → F) (D : Finset (κ ⊕ τ)) (q : ℕ), (Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) →
    ∑ s : {s // s ∉ D}, logHeightDef Sum.isLeft (Sum.elim c z) (Sum.isLeft s.1) ≤
      Fintype.card κ * logHeight c + (q + 1) * logHeight z

def IsAbelianHeightsEqPred1092 : Prop := AbelianHeightsNs456 → LogHeightCardSumStruct

def CoreArithmeticNs2504 : Prop := (∀ e U j, U ≤ abelianHeightsDef_772 e U j) ∧ (∀ e U j j', j ≤ j' → abelianHeightsDef_772 e U j ≤ abelianHeightsDef_772 e U j') ∧
  (∀ a b, a ≤ b → abelianHeightsDef_638 a ≤ abelianHeightsDef_638 b) ∧
  (∀ e (B : ℕ → ℕ → ℕ) n d j, j ≤ abelianHeightsDef_302 n → B (abelianHeightsDef_772 e (abelianHeightsDef_302 n) j) d ≤ lift e B n d) ∧
  ∀ n, n + 3 ≤ abelianHeightsDef_302 n

def MatrixLinearNs2042 : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] (β : τ → Bool) (x : τ → F) (e : ℕ → ℕ)
  (U : ℕ), ∃ (j : ℕ) (S : MatrixLinearStateNs β x (abelianHeightsDef_772 e U j)), S.D.card = j ∧
    ∀ S' : MatrixLinearStateNs β x (abelianHeightsDef_772 e U (j + 1)), S'.D.card ≠ j + 1

def MvpolyPolyStruct358 : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] [CharZero F] (β : τ → Bool)
  (x : τ → F) (N E : ℕ) (S : MatrixLinearStateNs β x N) (v : τ → τ → F) (H : MvPolynomial τ ℤ), S.Dual v → H ≠ 0 → ConvexMeasurePermNs β E H →
    (∀ l ∈ H.vars, l ∉ S.D) → aeval x H = 0 → ∃ s, s ∉ S.D ∧ ∃ S' : MatrixLinearStateNs β x (N + (E + 1) ^ (E + 1)), S'.D = insert s S.D

def PolynomialRingsNs540 : Prop := PolynomialRingsNs2122 → MvpolyPolyDerivStruct6 → MvpolyPolyStruct358

def MvpolyPolyDerivStruct2 : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] [CharZero F] (β : τ → Bool)
  (x : τ → F) (e : ℕ → ℕ) (U j : ℕ) (S : MatrixLinearStateNs β x (abelianHeightsDef_772 e U j)) (v : τ → τ → F) (ι : Type)
  (ρ : ι → MvPolynomial τ ℤ), S.Dual v → S.D.card = j → (∀ S' : MatrixLinearStateNs β x (abelianHeightsDef_772 e U (j + 1)), S'.D.card ≠ j + 1) →
    (∀ i, ConvexMeasurePermNs β U (ρ i)) → (∀ i, aeval x (ρ i) = 0) →
    (∀ s ∉ S.D, β s = false → ∀ i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) ∧
      ¬ ∃ H : MvPolynomial τ ℤ, H ≠ 0 ∧ ConvexMeasurePermNs β (e (abelianHeightsDef_772 e U j)) H ∧ (∀ l ∈ H.vars, l ∉ S.D) ∧ aeval x H = 0

def PolynomialRingsNs2066 : Prop := PolynomialRingsNs2122 → MvpolyPolyStruct358 → MvpolyPolyDerivStruct2

def AbelianHeightsNs346 : Prop := AbelianHeightsStruct214 → WittSubspaceNs472 → IsMvpolyPolyLogHeightExistsPred16 → MatrixLinearNs2148 → AbelianHeightsNs284 → IsMvpolyPolyCardExistsPred12 →
  MvpolyPolyDerivStruct52 → AbelianHeightsNs456 → LogHeightCardSumStruct → CoreArithmeticNs2504 → MatrixLinearNs2042 → MvpolyPolyDerivStruct2 →
  ∀ combinatoricsGraphDef_72 𝒟 e B C, IsMvpolyPolyFinrankNeZeroPred2 combinatoricsGraphDef_72 𝒟 e B C → IsMvpolyPolyLogHeightExistsPred28 combinatoricsGraphDef_72 𝒟 e B C

end Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs70

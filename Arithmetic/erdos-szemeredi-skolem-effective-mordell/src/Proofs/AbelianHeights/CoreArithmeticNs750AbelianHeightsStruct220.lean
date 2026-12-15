import Proofs.WittSubspace.SharpFormWittSubspacePred8

noncomputable section
namespace Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
open MvPolynomial NumberField Module Matrix Height Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.V.SharpForm
open Fintype (card)

def AbelianHeightsStruct220 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (σ : Type) [Fintype σ] (d a : ℕ)
  (c : σ × Fin d → 𝒢.K), card σ + d ≤ a → (∀ k, 𝒢.T k ∈ Set.range c) → 𝒢.s ≤ a ^ 2 ∧ card σ * d ≤ a ^ 2

def CoreArithmeticNs3290 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (κ γ : Type) (e : κ → Fin 𝒢.s) (y : γ → 𝒢.K),
  Function.Injective e → (∀ k, 𝒢.T (e k) ∈ Set.range y) → LinearIndependent F (𝒢.polynomial_rings_eq_lem_4394 (𝒢.D ∘ e) y).row

def IsSurjLePred : Prop := MvpolyPolySumStruct8 → ∀ (F₀ F : Type) [Field F₀] [Field F] [CharZero F] [Algebra F₀ F] (𝒢 : Germ F₀) (𝒢' : Germ F)
  (ε : 𝒢.ArtinGaloisDefsNs 𝒢') (X L : ℕ), Function.Surjective ε.e → 2 ≤ X →
    𝒢'.CoreArithmeticNs36 X L (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢'.K 𝒢'.K) (𝒢'.D ∘ ε.e)

def CoreArithmeticNs566 : Prop := MvpolyPolySumStruct8 → ∀ (F₀ F : Type) [Field F₀] [Field F] [CharZero F₀] [Algebra F₀ F]
  (𝒢 : Germ F₀) (𝒢' : Germ F) (ε : 𝒢.ArtinGaloisDefsNs 𝒢') (a X L : ℕ) (ι : Type) (g : ι → 𝒢.K), 𝒢.SchemesCurvesNs180 a X L 2 →
  (∀ l, 𝒢.MatrixLinearNs2330 X L (g l)) → (∀ l, 𝒢'.z.val (ε.j (g l)) = algebraMap F₀ F (𝒢.z.val (g l))) ∧
    𝒢'.polynomial_rings_eq_lem_4394 (𝒢'.D ∘ ε.e) (ε.j ∘ g) = (𝒢.polynomial_rings_eq_lem_4394 𝒢.D g).map (algebraMap F₀ F)

def MvpolyPolyStruct404 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (γ : Type) (c : γ → 𝒢.K) (P : MvPolynomial γ ℤ),
  (∀ k, c k ∈ 𝒢.z.A) → aeval c P ∈ 𝒢.z.A ∧ 𝒢.z.val (aeval c P) = aeval (𝒢.z.val ∘ c) P ∧
    ∀ (K' : Type) [Field K'] (j : 𝒢.K →+* K'), j (aeval c P) = aeval (j ∘ c) P

def AbelianHeightsNs154 : Prop := AbelianHeightsNs444 → ∀ (γ : Type) [Fintype γ] (N g A : ℕ) (τ : Fin N → MvPolynomial γ ℤ)
  (y : γ → ℚ) (J : ℝ), (∀ l, Bounded2 g (τ l)) → (∀ k, logHeight₁ (y k) ≤ 2 * J) → 1 ≤ J → N ≤ 2 * g →
    2 * g * g * (1 + 2 * card γ) ≤ A → ∑ l, logHeight₁ (aeval y (τ l)) ≤ A * J

def CoreArithmeticNs1704 : Prop := MvpolyPolySumStruct8 → IsMatrixLinearLePred154 → ∀ (𝒢 : Germ ℚ) (a β X L : ℕ) (J : ℝ), 𝒢.s ≤ a ^ 2 →
  𝒢.IsMatrixLinearPropPred40 (absDef_278 a β) X L (depth a β * L) J →
    𝒢.SchemesCurvesNs180 (absDef_278 a β) X (L + sumDef_256 (absDef_278 a β) 1) 6 ∧ 𝒢.SchemesCurvesNs180 (absDef_278 a β) X (L + sumDef_256 (absDef_278 a β) 1) 2

def IsFinrankSurjLePred : Prop := LinIndepStruct12 → PolynomialRingsNs1578 → MvpolyPolySumStruct8 → MatrixLinearStruct268 → CoreArithmeticNs3290 → IsSurjLePred →
  ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (a β X L r : ℕ) (𝒢 : Germ ℚ) (𝒢' : Germ F)
  (ε : 𝒢.ArtinGaloisDefsNs 𝒢') (c : σ × Fin (finrank ℚ F) → 𝒢.K) (ξ : σ ⊕ Fin r → 𝒢'.K), 2 ≤ X →
  𝒢.s ≤ a ^ 2 → card σ * finrank ℚ F ≤ a ^ 2 → 𝒢.SchemesCurvesNs180 (absDef_278 a β) X (L + sumDef_256 (absDef_278 a β) 1) 6 →
  (∀ k, 𝒢.T k ∈ Set.range c) → (∀ k, 𝒢.MatrixLinearNs2330 X L (c k)) → Function.Surjective ε.e →
  𝒢'.WittSubspaceNs36 (wittSubspaceDef_326 a β) X (L + sumDef_256 (absDef_278 a β) 1) ξ →
  IsMvpolyPolyExistsPred264 (wittSubspaceDef_326 a β) (ε.j ∘ c) (Fin.elim0 : Fin 0 → 𝒢'.K) ξ →
    ∃ (N : ℕ) (τ : Fin N → MvPolynomial (σ × Fin (finrank ℚ F)) ℤ), let f := fun l => aeval (ε.j ∘ c) (τ l)
      (∀ l, Bounded2 (polynomialRingsDef_442 0 (wittSubspaceDef_326 a β)) (τ l)) ∧
      𝒢'.WittSubspaceNs36 (2 * polynomialRingsDef_442 0 (wittSubspaceDef_326 a β)) X (L + sumDef_256 (absDef_278 a β) 1 + sumDef_256 (absDef_278 a β) 1) f ∧
      LinearIndependent F (𝒢'.polynomial_rings_eq_lem_4394 (𝒢'.D ∘ ε.e) f).row ∧
      𝒢'.ConvexMeasureNs16 (absDef_278 a β) (X ^ size (L + sumDef_256 (absDef_278 a β) 1 + sumDef_256 (absDef_278 a β) 6)) ξ f
        (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢'.K 𝒢'.K) (𝒢'.D ∘ ε.e)

def IsMvpolyPolyLogHeightLePred2 : Prop := MvpolyPolySumStruct8 → AbelianHeightsNs154 → CoreArithmeticNs566 → MvpolyPolyStruct404 →
  ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (a β X L N : ℕ) (J : ℝ) (𝒢 : Germ ℚ) (𝒢' : Germ F)
  (ε : 𝒢.ArtinGaloisDefsNs 𝒢') (c : σ × Fin (finrank ℚ F) → 𝒢.K) (τ : Fin N → MvPolynomial (σ × Fin (finrank ℚ F)) ℤ),
  AbelianHeightsNs444 → 1 ≤ J → 𝒢.s ≤ a ^ 2 → card σ * finrank ℚ F ≤ a ^ 2 → absDef_278 a β ≤ L →
  𝒢.SchemesCurvesNs180 (absDef_278 a β) X (L + sumDef_256 (absDef_278 a β) 1) 2 →
  (∀ k, 𝒢.MatrixLinearNs2330 X L (c k) ∧ logHeight₁ (𝒢.z.val (c k)) ≤ 2 * J) →
  (∀ l, Bounded2 (polynomialRingsDef_442 0 (wittSubspaceDef_326 a β)) (τ l)) →
  𝒢'.WittSubspaceNs36 (2 * polynomialRingsDef_442 0 (wittSubspaceDef_326 a β)) X (L + sumDef_256 (absDef_278 a β) 1 + sumDef_256 (absDef_278 a β) 1)
    (fun l => aeval (ε.j ∘ c) (τ l)) →
  LinearIndependent F (𝒢'.polynomial_rings_eq_lem_4394 (𝒢'.D ∘ ε.e) (fun l => aeval (ε.j ∘ c) (τ l))).row →
    let f₀ := fun l => aeval c (τ l)
    𝒢.CoreArithmeticNs172 (absDef_278 a β) X (L + sumDef_256 (absDef_278 a β) 1 + sumDef_256 (absDef_278 a β) 1) J f₀ ∧
    LinearIndependent ℚ (𝒢.polynomial_rings_eq_lem_4394 𝒢.D f₀).row ∧
    (∀ l, 𝒢'.z.val (aeval (ε.j ∘ c) (τ l)) = ((𝒢.z.val (f₀ l) : ℚ) : F)) ∧
    𝒢'.polynomial_rings_eq_lem_4394 (𝒢'.D ∘ ε.e) (fun l => aeval (ε.j ∘ c) (τ l)) = (𝒢.polynomial_rings_eq_lem_4394 𝒢.D f₀).map Rat.cast

def IsLinIndepExpLePred : Prop := MvpolyPolySumStruct8 → IsLinIndepExpLePred2 → ∀ (𝒢 : Germ ℚ) (a β X L N : ℕ) (J : ℝ)
  (f₀ : Fin N → 𝒢.K), 1 ≤ a → 𝒢.s ≤ a ^ 2 → 𝒢.IsMatrixLinearPropPred40 (absDef_278 a β) X L (depth a β * L) J →
  𝒢.CoreArithmeticNs172 (absDef_278 a β) X (L + sumDef_256 (absDef_278 a β) 1 + sumDef_256 (absDef_278 a β) 1) J f₀ →
  LinearIndependent ℚ (𝒢.polynomial_rings_eq_lem_4394 𝒢.D f₀).row →
    MatrixLinearNs1890 (𝒢.z.val ∘ f₀) (𝒢.polynomial_rings_eq_lem_4394 𝒢.D f₀) (Real.exp (J / (2 ^ (β + 2) * a ^ 2)))

def IsMatrixLogExpExistsPred : Prop := FinrankMatrixLogStruct → ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (ι : Type) (m N n M : ℕ)
  (Λ : ℝ) (ξ : ι → 𝒢.K) (f : Fin N → 𝒢.K) (u : Fin m → Derivation ℚ 𝒢.K 𝒢.K) (y : Fin N → ℚ)
  (U : Matrix (Fin m) (Fin N) ℚ) (e₀ : Matrix (Fin m) (Fin m) ℚ), 2 ≤ M →
  𝒢.ConvexMeasureNs16 n M ξ f (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢.K 𝒢.K) u → (∀ l, y l ≠ 0 ∧ 𝒢.z.val (f l) = y l) →
  𝒢.polynomial_rings_eq_lem_4394 u f = U.map Rat.cast → (∀ w i, WittSubspaceNs514 w (Real.exp Λ) y ((e₀ * U) i)) →
    ∀ (s : ℕ) (I : Fin s → Fin m), ∃ N' : ℕ, 0 < N' ∧ Real.log N' ≤ 4 * n ^ 2 * (finrank ℚ F + 2) * Real.log M ∧
      IsInfPlaceFinPlaceMatrixExistsPred2 N' (Λ + Real.log M + 1) (𝒢.z.val ∘ ξ) ((e₀.submatrix I id).map Rat.cast * 𝒢.polynomial_rings_eq_lem_4394 u ξ)

def ConvexMeasureNs36 : Prop := ∀ (F : Type) [Field F] [CharZero F] (m n : ℕ) (ι : Type) (g : Fin m → Fin n)
  (Z : Matrix (Fin n) ι F) (e₀ : Matrix (Fin m) (Fin m) ℚ), Function.Bijective g → e₀.det ≠ 0 →
    ∃ e : Matrix (Fin n) (Fin n) F, e.det ≠ 0 ∧ ∀ (s : ℕ) (I : Fin s → Fin n), ∃ I₀ : Fin s → Fin m,
      e.submatrix I id * Z = (e₀.submatrix I₀ id).map Rat.cast * Z.submatrix g id

def MatrixStruct126 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (ι : Type) (N : ℕ) (Λ Λ' : ℝ) (x : ι → F)
  (Z : Matrix (Fin s) ι F), Λ ≤ Λ' → IsInfPlaceFinPlaceMatrixExistsPred2 N Λ x Z → IsInfPlaceFinPlaceMatrixExistsPred2 N Λ' x Z

def IsLogLePred74 : Prop := IsMatrixLinearLePred154 → ∀ (a β X L m d : ℕ) (J : ℝ), 1 ≤ a → d ≤ a → 2 ≤ X → absDef_278 a β ≤ L →
  ((m + 2) ^ size (depth a β * L) : ℕ) * Real.log X ≤ J →
    let M : ℕ := X ^ size (L + sumDef_256 (absDef_278 a β) 1 + sumDef_256 (absDef_278 a β) 6)
    1 ≤ J ∧ 4 * (absDef_278 a β : ℝ) ^ 2 * (d + 2) * Real.log M ≤ J / (2 ^ (β + 3) * a ^ 2) ∧
      J / (2 ^ (β + 2) * a ^ 2) + Real.log M + 1 ≤ J / (2 ^ (β + 1) * a ^ 2)

end Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750

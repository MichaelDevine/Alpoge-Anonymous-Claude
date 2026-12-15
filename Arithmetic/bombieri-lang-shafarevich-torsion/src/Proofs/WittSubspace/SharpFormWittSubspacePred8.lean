import Proofs.WittSubspace.OneMatrixLinearNs108
import Proofs.WittSubspace.TensorLiouvilleTellNsFinrankCoeffStruct
import Proofs.MatrixLinear.SharpFormLinIndepSubmodule
import Proofs.WittSubspace.SharpFormCombinatoricsGraphNs10
import Proofs.WittSubspace.SharpFormContradictionPlaquetteAnd

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial NumberField Module Matrix Height Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs)
open AbcStatement (tower)
open Fintype (card)

def IsWittSubspacePropPred8 {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (x : ι → F) (V : σ → ι → F) (c : ℝ) :
    Prop := ∀ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι), (∀ w, matrixDetDef_4 x V (a w) ≠ 0) →
  (∀ w, matrixDetDef_4 x V (b w) ≠ 0) → infPlaceFinPlaceDef_4 (matrixDetDef_4 x V) (fun I s => x (I s)) a b ≤ Real.log |(discr F : ℝ)| + c

def IsMvpolyPolyPropPred230 (a β : ℕ) {F σ : Type} [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] {r : ℕ}
    (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) (V : σ → σ ⊕ Fin r → F) : Prop :=
  card σ + finrank ℚ F ≤ a ∧ r ≤ 2 ^ β ∧ (∀ l, Bounded2 (2 ^ β) (R l)) ∧ (∀ l, x l ≠ 0) ∧ Tangent2 (contradiction_of_plaquette_and_expander_routing R) x V

def coeffFinrankDef {F σ ν : Type} [Field F] [NumberField F] (x : σ ⊕ ν → F) (k : σ × Fin (finrank ℚ F)) : ℚ :=
  (minpoly ℚ (x (.inl k.1))).coeff k.2

def wittSubspaceDef_326 (a β : ℕ) : ℕ := 2 ^ ((a + 11) ^ 163 * (β + 1))

def absDef_278 (a β : ℕ) : ℕ := polynomialRingsDef_442 0 (wittSubspaceDef_326 a β) ^ 4

def depth (a β : ℕ) : ℕ := sumDef_256 (absDef_278 a β) 9 * sumDef_10 (a ^ 2 + 1) (absDef_278 a β)

def wittSubspaceDef_460 (a β : ℕ) : ℕ := depth a β ^ (2 * a ^ 2 + 2) * absDef_278 a β

def AbelianHeightsNs444 : Prop := ∀ (γ : Type) [Fintype γ] (g : ℕ) (P : MvPolynomial γ ℤ) (y : γ → ℚ), Bounded2 g P →
  logHeight₁ (aeval y P) ≤ g * (1 + ∑ k, logHeight₁ (y k))

def PolynomialRingsNs1578 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ ℚ) (𝒢' : Germ F) (ε : 𝒢.ArtinGaloisDefsNs 𝒢') (a X L k : ℕ),
  Function.Surjective ε.e → 𝒢.SchemesCurvesNs180 a X L k → 𝒢'.SchemesCurvesNs180 a X L k

def MvpolyPolyFinrankStruct8 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β a' X L r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V (𝒢 : Germ ℚ) (c : σ × Fin (finrank ℚ F) → 𝒢.K),
  IsMvpolyPolyPropPred230 a β R x V → wittSubspaceDef_326 a β ≤ a' → 𝒢.s ≤ a' → a' ≤ L → 2 ≤ X →
  (∀ k, 𝒢.MatrixLinearNs2330 X L (c k) ∧ 𝒢.z.val (c k) = coeffFinrankDef x k) →
    ∃ (𝒢' : Germ F) (ε : 𝒢.ArtinGaloisDefsNs 𝒢') (ξ : σ ⊕ Fin r → 𝒢'.K), Function.Surjective ε.e ∧
      𝒢'.WittSubspaceNs36 (wittSubspaceDef_326 a β) X (L + sumDef_256 a' 1) ξ ∧ 𝒢'.z.val ∘ ξ = x ∧ (∀ l, aeval ξ (contradiction_of_plaquette_and_expander_routing R l) = 0) ∧
        IsMvpolyPolyExistsPred264 (wittSubspaceDef_326 a β) (ε.j ∘ c) (Fin.elim0 : Fin 0 → 𝒢'.K) ξ

def FinrankMatrixLogStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (ι μ β : Type) [Fintype μ] [Fintype β]
  (n M s : ℕ) (Λ : ℝ) (ξ : ι → 𝒢.K) (f : μ → 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (y : μ → ℚ) (U : Matrix β μ ℚ)
  (C : Matrix (Fin s) β ℚ), 2 ≤ M → 𝒢.ConvexMeasureNs16 n M ξ f (Fin.elim0 : Fin 0 → _) u → (∀ l, y l ≠ 0 ∧ 𝒢.z.val (f l) = y l) →
  𝒢.polynomial_rings_eq_lem_4394 u f = U.map Rat.cast → (∀ w i, WittSubspaceNs514 w (Real.exp Λ) y ((C * U) i)) →
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ 4 * n ^ 2 * (finrank ℚ F + 2) * Real.log M ∧
      IsInfPlaceFinPlaceMatrixExistsPred2 N (Λ + Real.log M + 1) (𝒢.z.val ∘ ξ) (C.map Rat.cast * 𝒢.polynomial_rings_eq_lem_4394 u ξ)

def MvpolyPolyMatrixStruct14 : Prop := ∀ (F σ ν : Type) [Field F] [CharZero F] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (𝒢 : Germ F) (a X L : ℕ) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (ξ : σ ⊕ ν → 𝒢.K) (V : Matrix σ (σ ⊕ ν) F), 𝒢.SchemesCurvesNs180 a X L 3 →
  card σ ≤ a → (∀ l, 𝒢.MatrixLinearNs2330 X L (ξ l)) → (∀ i, aeval ξ (ρ i) = 0) → Tangent2 ρ (𝒢.z.val ∘ ξ) V →
    ∃ (s : ℕ) (e : Fin s ↪ σ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (A : Matrix (Fin s) (σ ⊕ ν) F)
      (N : Matrix (Fin 𝒢.s) (Fin s) F), AlgebraicIndependent ℚ (ξ ∘ .inl ∘ e) ∧ 𝒢.polynomial_rings_eq_lem_4394 𝒢.D ξ = N * A ∧ N.rank = s ∧
      A = A.submatrix id .inl * V ∧ A.submatrix id (.inl ∘ e) = 1 ∧ ∀ i ∉ Set.range e,
        let c : Option (Fin s) → σ ⊕ ν := fun o => .inl (o.elim i e)
        let x := 𝒢.z.val ∘ ξ
        ConvexMeasurePermNs X (size (L + sumDef_256 a 2)) (P i) ∧ aeval (x ∘ c) (P i) = 0 ∧ aeval (x ∘ c) (pderiv none (P i)) ≠ 0 ∧
          ∀ k, ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o) = 0

def LogHeightFinrankSurjStruct : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (a β X L r : ℕ) (J : ℝ)
  (𝒢 : Germ ℚ) (𝒢' : Germ F) (ε : 𝒢.ArtinGaloisDefsNs 𝒢') (c : σ × Fin (finrank ℚ F) → 𝒢.K) (ξ : σ ⊕ Fin r → 𝒢'.K),
  card σ + finrank ℚ F ≤ a → 𝒢.IsMatrixLinearPropPred40 (absDef_278 a β) X L (depth a β * L) J → (∀ k, 𝒢.T k ∈ Set.range c) →
  (∀ k, 𝒢.MatrixLinearNs2330 X L (c k) ∧ logHeight₁ (𝒢.z.val (c k)) ≤ 2 * J) → Function.Surjective ε.e →
  𝒢'.WittSubspaceNs36 (wittSubspaceDef_326 a β) X (L + sumDef_256 (absDef_278 a β) 1) ξ →
  IsMvpolyPolyExistsPred264 (wittSubspaceDef_326 a β) (ε.j ∘ c) (Fin.elim0 : Fin 0 → 𝒢'.K) ξ →
    ∃ e : Matrix (Fin 𝒢'.s) (Fin 𝒢'.s) F, e.det ≠ 0 ∧ ∀ (s : ℕ) (I : Fin s → Fin 𝒢'.s), ∃ N : ℕ,
      0 < N ∧ Real.log N ≤ J / (2 ^ (β + 3) * a ^ 2) ∧
        IsInfPlaceFinPlaceMatrixExistsPred2 N (J / (2 ^ (β + 1) * a ^ 2)) (𝒢'.z.val ∘ ξ) (e.submatrix I id * 𝒢'.polynomial_rings_eq_lem_4394 𝒢'.D ξ)

def MvpolyPolyLogHeightStruct26 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β X L r : ℕ) (J : ℝ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V (𝒢 : Germ ℚ) (c : σ × Fin (finrank ℚ F) → 𝒢.K),
  IsMvpolyPolyPropPred230 a β R x V → 𝒢.IsMatrixLinearPropPred40 (absDef_278 a β) X L (depth a β * L) J → (∀ k, 𝒢.T k ∈ Set.range c) →
  (∀ k, 𝒢.MatrixLinearNs2330 X L (c k) ∧ 𝒢.z.val (c k) = coeffFinrankDef x k ∧ logHeight₁ (coeffFinrankDef x k) ≤ 2 * J) →
    Exceptional (2 ^ size (depth a β * L)) (x ∘ .inl) ∨ IsWittSubspacePropPred8 x V (J / 2 ^ β)

def MvpolyPolyLogHeightStruct : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V, IsMvpolyPolyPropPred230 a β R x V →
  (2 ^ size (wittSubspaceDef_460 a β) : ℕ) ≤ ∑ i, logHeight₁ (x (.inl i)) →
    Exceptional (2 ^ size (wittSubspaceDef_460 a β)) (x ∘ .inl) ∨ IsWittSubspacePropPred8 x V ((∑ i, logHeight₁ (x (.inl i))) / 2 ^ β)

def MvpolyPolyLogHeightStruct28 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V, IsMvpolyPolyPropPred230 a β R x V →
    IsWittSubspacePropPred8 x V (wittSubspaceDef_326 a β * (1 + ∑ i, logHeight₁ (x (.inl i))))

def IsWittSubspaceLePred202 : Prop := ∀ a β, wittSubspaceDef_326 a β * (1 + 2 ^ size (wittSubspaceDef_460 a β)) ≤ wittSubspaceDef_220 a β

def LinearRecurrenceNs36 : Prop := IsCoreArithmeticLePred296 → CombinatoricsGraphNs518 → (∀ a, PolynomialRingsNs1758 a (coreArithmeticDef_1626 a)^[81]) → MatrixLinearStruct268 → MvpolyPolyStruct328 →
  MvpolyPolyFinrankStruct8
def WittSubspaceNs248 : Prop := MatrixLinearNs1664.TensorLiouvilleTellNs.WittSubspaceNs912 → One.WittSubspaceNs782 → WittSubspaceNormsNs4 → FinrankMatrixLogStruct
def MatrixLinearNs2182 : Prop := MvpolyPolySumStruct8 → IsWittTeichmullerMvpolyEqPred → WittSubspaceStruct6 → MvpolyPolyMatrixStruct14
def IsWittSubspaceEqPred140 : Prop := MvpolyPolySumStruct8 → MatrixLinearStruct268 → IsMatrixLinearLePred154 → AbelianHeightsNs444 → PolynomialRingsNs1578 → LinIndepStruct12 → IsLinIndepExpLePred2 →
  FinrankMatrixLogStruct → LogHeightFinrankSurjStruct
def MatrixLinearNs1190 : Prop := CombinatoricsGraphNs518 → MvpolyPolySumStruct8 → IsMatrixLinearLePred154 → PolynomialRingsNs1578 → MvpolyPolyFinrankStruct8 → LogHeightFinrankSurjStruct → MvpolyPolyMatrixStruct14 → MvpolyPolyFinrankStruct →
  InfPlaceFinPlaceMatrixStruct4 → MvpolyPolyLogHeightStruct26
def AbelianHeightsNs96 : Prop := MatrixLinearNs768.TensorLiouvilleTellNs.FinrankCoeffStruct → MvpolyPolySumStruct8 → MatrixLinearStruct268 → IsMatrixLinearLePred154 → IsWittSubspaceLePred → MvpolyPolyLogHeightStruct26 →
  MvpolyPolyLogHeightStruct
def AbelianHeightsPointNs2 : Prop := IsCoreArithmeticLePred296 → CombinatoricsGraphNs518 → ArtinGaloisNs60.InfPlaceFinPlaceLogHeightStruct4 → MatrixLinearNs1300 IsSumLePred28 → MatrixLinearNs1300 IsMvpolyPolyCardLePred28 →
  MatrixLinearNs1300 Lang.AbelianHeightsNs158 → MvpolyPolyLogHeightStruct28
def CoreArithmeticNs3520 : Prop := IsMatrixLinearLePred154 → IsWittSubspaceLePred202
def AbelianHeightsNs570 : Prop := MvpolyPolyLogHeightStruct → MvpolyPolyLogHeightStruct28 → IsWittSubspaceLePred202 → IsWittSubspaceEqPred314

end Arithmetic2.V.SharpForm

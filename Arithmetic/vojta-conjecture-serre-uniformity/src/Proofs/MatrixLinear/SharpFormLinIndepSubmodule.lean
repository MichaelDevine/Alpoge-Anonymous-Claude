module
public import Proofs.PolynomialRings.SharpFormCoreArithmeticNs88

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix Height Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664
open Fintype (card)

namespace Germ
variable (𝒢 : Germ ℚ) (a X L : ℕ) (J : ℝ) {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β] {r : ℕ} (f : ι → 𝒢.K)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K)

def IsLinIndepSubmoduleEqPred : Prop := 𝒢.CoreArithmeticNs172 a X L J f ∧ LinearIndependent ℚ (𝒢.polynomial_rings_eq_lem_4394 𝒢.D f).row ∧ 𝒢.CoreArithmeticNs36 X L v u ∧
  IsSubmoduleMemPred (Submodule.span 𝒢.K (Set.range v))

def IsMatrixLinearEqPred1998 (G : ℝ) : Prop := MatrixLinearAlgebraNs2 (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 v f) (𝒢.polynomial_rings_eq_lem_4394 u f) G

def IsMatrixLinearLtPred18 : Prop := ∃ (I : Fin r → ι) (n : ℕ) (y : Fin n → 𝒢.K), abelianHeightsDef_608 v (f ∘ I) ≠ 0 ∧ n ≤ a ∧
  (∀ k, 𝒢.MatrixLinearNs2330 X L (y k) ∧ ∀ i, v i (y k) = 0) ∧ ∑ k, logHeight₁ (𝒢.z.val (y k)) ≤ a * J ∧ IsMvpolyPolyExistsPred264 a y (f ∘ I) f

def IsExpExistsPred6 (Λ : ℝ) : Prop := ∃ (n : ℕ) (f' : Fin n → 𝒢.K), 𝒢.CoreArithmeticNs172 a X L J (Sum.elim f f') ∧
  IsMatrixMatrixExistsPred (𝒢.z.val ∘ Sum.elim f f') (𝒢.polynomial_rings_eq_lem_4394 v (Sum.elim f f')) (Real.exp Λ)
end Germ

def up (r a : ℕ) : ℕ := (a + 3) ^ (40 * (r + 1) ^ 2)

def sumDef_10 : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r + 1, a => (sumDef_256 (polynomialRingsDef_442 r (up r (up r a)) ^ 4) 13 * sumDef_10 r (up r (up r a))) ^ (2 * r + 6)

def IsMatrixLinearLePred26 : Prop := ∀ (𝒢 : Germ ℚ) (a a' k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β] (f : ι → 𝒢.K)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a → up r a ≤ a' →
  𝒢.IsMatrixLinearPropPred40 a' X L (L + sumDef_256 a' 7) J → 𝒢.IsLinIndepSubmoduleEqPred a X L J f v u →
    𝒢.IsExpExistsPred6 a' X (L + sumDef_256 a' 7) J f v (J / k) ∨ 𝒢.IsMatrixLinearLtPred18 a' X (L + sumDef_256 a' 7) J f v

def ArtinGaloisNs1686 : Prop := ∀ (𝒢 : Germ ℚ) (a a' k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β] [DecidableEq β]
  (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a →
  polynomialRingsDef_442 r a ^ 4 ≤ a' → 𝒢.IsMatrixLinearPropPred40 a' X L (sumDef_256 a' 11 * L) J → 𝒢.IsLinIndepSubmoduleEqPred a X L J f v u →
  𝒢.IsMatrixLinearLtPred18 a X L J f v → ¬ 𝒢.IsMatrixLinearEqPred1998 f v u (2 * J / k)

def IsExpExistsPred10 : Prop := ∀ (𝒢 : Germ ℚ) (a a' k A X L r : ℕ) (J G Λ : ℝ) (ι β : Type) [Fintype ι] [Fintype β]
  [DecidableEq β] (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a →
  up r a ≤ a' → sumDef_256 a' 10 ≤ A → 𝒢.IsMatrixLinearPropPred40 a' X L (A ^ (2 * r + 3) * L) J → 𝒢.IsLinIndepSubmoduleEqPred a X L J f v u → 0 ≤ G →
  𝒢.IsMatrixLinearEqPred1998 f v u G → -J ≤ Λ → IsMatrixMatrixExistsPred (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 v f) (Real.exp (-Λ)) →
    ∃ (𝒢' : Germ ℚ) (X' L' n r' b : ℕ) (f' : Fin n → 𝒢'.K) (v' : Fin r' → Derivation ℚ 𝒢'.K 𝒢'.K)
      (u' : Fin b → Derivation ℚ 𝒢'.K 𝒢'.K), r' < r ∧ 𝒢'.IsMatrixLinearPropPred40 a' X' L' (A * L') J ∧ 𝒢'.IsLinIndepSubmoduleEqPred a' X' L' J f' v' u' ∧
        𝒢'.IsMatrixLinearEqPred1998 f' v' u' (G + min Λ (r * Λ) - 2 * J / k)

def IsMatrixLinearLePred54 : Prop := ∀ (n : ℕ) (𝒢 : Germ ℚ) (a k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β]
  [DecidableEq β] (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), r < n → 0 < k →
  k ≤ a → 𝒢.IsMatrixLinearPropPred40 a X L (sumDef_10 n a * L) J → 𝒢.IsLinIndepSubmoduleEqPred a X L J f v u → ¬ 𝒢.IsMatrixLinearEqPred1998 f v u ((n + 2) ^ 2 * J / k)

def IsLinIndepExpLePred2 : Prop := ∀ (𝒢 : Germ ℚ) (s a k X L : ℕ) (J : ℝ) (ι : Type) [Fintype ι] (f : ι → 𝒢.K), 𝒢.s ≤ s → 0 < k →
  k ≤ a → 𝒢.IsMatrixLinearPropPred40 a X L (sumDef_10 (s + 1) a * L) J → 𝒢.CoreArithmeticNs172 a X L J f → LinearIndependent ℚ (𝒢.polynomial_rings_eq_lem_4394 𝒢.D f).row →
    MatrixLinearNs1890 (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 𝒢.D f) (Real.exp ((s + 4) ^ 2 * J / k))

def IsMatrixLinearLePred154 : Prop := (∀ r r' a a', r ≤ r' → a ≤ a' → a ≤ up r a ∧ up r a ≤ up r' a' ∧ a ≤ polynomialRingsDef_442 r a ∧
    polynomialRingsDef_442 r a ≤ polynomialRingsDef_442 r' a' ∧ 0 < sumDef_10 r a ∧ sumDef_10 r a ≤ sumDef_10 r' a') ∧
  ∀ r a, sumDef_10 r a ≤ 2 ^ ((100 * (r + 1)) ^ (10 * (r + 1)) * (Nat.log 2 a + 3))

def AbelianHeightsNs288 : Prop := MatrixLinearNs12.WittSubspaceNs188 → WittSubspaceNormsNs4 → MvpolyPolySumStruct8 → IsWittTeichmullerMvpolyEqPred → MatrixStruct2 → MvpolyPolyCoeffStruct38 →
  IsMatrixLinearLePred154 → LinIndepStruct12 → PolynomialRingsNs52 → ArtinGaloisNs1686
def MatrixLinearNs690 : Prop := IsMatrixDetNeZeroPred6 → MvpolyPolySumStruct8 → IsMatrixLinearLePred154 → IsMatrixLinearLePred26 → ArtinGaloisNs1686 → IsExpExistsPred10 → IsMatrixLinearLePred54
def IsMatrixLinearEqPred1436 : Prop := IsMatrixDetNeZeroPred6 → TensorLiouvilleLocalNs → MvpolyPolySumStruct8 → IsMatrixLinearLePred154 → IsExpExistsPred10 → IsMatrixLinearLePred54 → IsLinIndepExpLePred2

end Arithmetic2.V.SharpForm

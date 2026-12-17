module
public import Proofs.Derivation.DerivationMvpolyPoly27

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial Matrix Height aux_sym_5167.V.aux_sym_6479
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270)
open Fintype (card)

def AuxNs3084 : Prop := derivationMvpolyLogDef → sumDef_148 → auxDef_230 → ∀ (𝒢 : Germ ℚ) (a X L : ℕ)
  (ι κ β : Type) [Fintype ι] [Fintype κ] [Fintype β] [DecidableEq β] (f : ι → 𝒢.K)
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.AuxNs1374 a X L 2 →
  𝒢.AuxNs220 a X L f → 𝒢.AuxNs74 X L v u → (∀ i l, v i (f l) = 0) →
  LinearIndependent ℚ (𝒢.aux_sym_6674 u f).row →
    ∃ (I : β → ι) (P : ι → MvPolynomial (Option β) ℤ), Function.Injective I ∧
      (Matrix.of fun b c => 𝒢.aux_sym_6674 u f b (I c)).det ≠ 0 ∧ AlgebraicIndependent ℚ (f ∘ I) ∧
      ∀ l, aux_sym_270 X (size (L + aux_sym_4185 a 2)) (P l) ∧
        aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I)) (P l) = 0 ∧
        aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I))
          (pderiv none (P l)) ≠ 0 ∧
        ∀ b, aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I))
            (pderiv none (P l)) * 𝒢.aux_sym_6674 u f b l +
          ∑ c, aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I))
            (pderiv (some c) (P l)) * 𝒢.aux_sym_6674 u f b (I c) = 0

def AuxNs3291 : Prop := ∀ K k g κ m T : ℕ, One.mvpolyMatrixLogDef K k g κ m T →
  ∀ (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (X : ℕ)
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → ℚ) (V : Matrix σ (σ ⊕ ν) ℚ) (J : ℝ),
  0 < card σ → 0 < card ν → card σ + card ν ≤ K → 2 ≤ X →
  (∀ i, aux_sym_270 X g (ρ i) ∧ aeval x (ρ i) = 0) → aeval x (aux_sym_5167.V.AuxNs391.aux_sym_343 ρ) ≠ 0 →
  (∀ l, x l ≠ 0) → (∀ a b, V a (.inl b) = if a = b then 1 else 0) →
  (∀ a i, ∑ l, aeval x (pderiv l (ρ i)) * V a l = 0) → (T : ℝ) * Real.log X ≤ J →
  ∑ l, logHeight₁ (x l) ≤ K * J → One.matrixDetLogDef x V (J / k) →
    aux_sym_5167.aux_sym_10678.Core.AuxNs297 κ m J (x ∘ Sum.inl)

def AuxNs6755 : Prop := One.auxDef_12697 → matrixDetDef_27 → AuxNs3291 → ∀ (a X L m : ℕ) (J : ℝ)
  (ι β : Type) [Fintype ι] [Fintype β] [DecidableEq β] (x : ι → ℚ) (U : Matrix β ι ℚ) (I : β → ι)
  (P : ι → MvPolynomial (Option β) ℤ), 0 < a → a ≤ 2 ^ L → card ι ≤ a → 2 ≤ X → 0 ≤ J →
  (∀ l, x l ≠ 0) → ∑ l, logHeight₁ (x l) ≤ a * J → Function.Injective I →
  (Matrix.of fun b c => U b (I c)).det ≠ 0 →
  (∀ l, aux_sym_270 X (size L) (P l) ∧ aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (P l) = 0 ∧
    aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv none (P l)) ≠ 0 ∧
    ∀ b, aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv none (P l)) * U b l +
      ∑ c, aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv (some c) (P l)) * U b (I c) =
        0) →
  (((m + 2) ^ 2 ^ 2 ^ One.auxDef_4408 (2 * a + 1) a L : ℕ) : ℝ) * Real.log X ≤ J →
  AuxNs6593 x (matrixDef_95 ι) U (J / a) → aux_sym_5167.aux_sym_10678.Core.AuxNs297 (size (One.auxDef_4408 (2 * a + 1) a L)) m J (x ∘ I)

def AuxNs1932 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L : ℕ) (g : 𝒢.K),
  g ∈ 𝒢.z.A → g ≠ 0 → 𝒢.z.val g = 0 → AuxNs302 X L 𝒢.T g →
    ∃ p : MvPolynomial (Fin 𝒢.s) ℤ, p ≠ 0 ∧ p.totalDegree ≤ size L ∧
      (∀ e, (p.coeff e).natAbs ≤ X ^ size L) ∧ aeval (𝒢.z.val ∘ 𝒢.T) p = 0

def AuxNs6097 : Prop := derivationMvpolyLogDef → AuxNs1932 → ∀ (𝒢 : Germ ℚ) (a X L n L' m : ℕ)
  (J : ℝ) (β : Type) [Fintype β] (y : β → 𝒢.K) (H : MvPolynomial β ℤ), 𝒢.s ≤ a → card β ≤ a →
  a ≤ L → L ≤ n → n + aux_sym_4185 a 1 ≤ L' → 2 ≤ X → (∀ b, 𝒢.aux_sym_8954 X L (y b)) →
  AlgebraicIndependent ℚ y → H ≠ 0 → aux_sym_5167.AuxNs296 (size n) (2 * (m + 1) * size (n + aux_sym_4185 a 1)) J H →
  aeval (𝒢.z.val ∘ y) H = 0 →
  ((m * size (n + aux_sym_4185 a 1) : ℕ) : ℝ) * (Real.log X + a * 2 ^ (n + 1)) ≤ J / 2 →
    ∃ p : MvPolynomial (Fin 𝒢.s) ℤ, p ≠ 0 ∧ aux_sym_5167.AuxNs296 (size L') m J p ∧
      aeval (𝒢.z.val ∘ 𝒢.T) p = 0

def logDef_75 : Prop := ∀ (a L m X : ℕ) (J : ℝ), 0 < a → a ≤ L → 2 ≤ X →
  (((m + 2) ^ size (aux_sym_4185 a 9 * L) : ℕ) : ℝ) * Real.log X ≤ J →
  One.auxDef_4408 (2 * a + 1) a (L + aux_sym_4185 a 2) + aux_sym_4185 a 1 ≤ aux_sym_4185 a 9 * L ∧
  L + aux_sym_4185 a 2 ≤ One.auxDef_4408 (2 * a + 1) a (L + aux_sym_4185 a 2) ∧ a ≤ 2 ^ (L + aux_sym_4185 a 2) ∧
  (((2 * (m + 1) * size (One.auxDef_4408 (2 * a + 1) a (L + aux_sym_4185 a 2) + aux_sym_4185 a 1) + 2) ^
    2 ^ 2 ^ One.auxDef_4408 (2 * a + 1) a (L + aux_sym_4185 a 2) : ℕ) : ℝ) * Real.log X ≤ J ∧
  ((m * size (One.auxDef_4408 (2 * a + 1) a (L + aux_sym_4185 a 2) + aux_sym_4185 a 1) : ℕ) : ℝ) *
    (Real.log X + a * 2 ^ (One.auxDef_4408 (2 * a + 1) a (L + aux_sym_4185 a 2) + 1)) ≤ J / 2

end aux_sym_5167.V.AuxNs1303

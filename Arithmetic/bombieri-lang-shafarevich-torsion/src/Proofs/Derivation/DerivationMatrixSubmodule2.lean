module
public import Proofs.Derivation.DerivationMvpolyPolyDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Matrix Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479
open Fintype (card)

namespace Germ
variable (𝒢 : Germ ℚ) (a X L : ℕ) (J : ℝ) {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β] {r : ℕ} (f : ι → 𝒢.K)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K)

def submoduleLinIndepDef_5 : Prop := 𝒢.AuxNs345 a X L J f ∧ LinearIndependent ℚ (𝒢.aux_sym_6674 𝒢.D f).row ∧ 𝒢.AuxNs74 X L v u ∧
  derivationSubmoduleDef (Submodule.span 𝒢.K (Set.range v))

def auxDef_13995 (G : ℝ) : Prop := AuxNs6593 (𝒢.z.val ∘ f) (𝒢.aux_sym_6674 v f) (𝒢.aux_sym_6674 u f) G

def auxDef_3850 : Prop := ∃ (I : Fin r → ι) (n : ℕ) (y : Fin n → 𝒢.K), aux_sym_7846 v (f ∘ I) ≠ 0 ∧ n ≤ a ∧
  (∀ k, 𝒢.aux_sym_8954 X L (y k) ∧ ∀ i, v i (y k) = 0) ∧ ∑ k, logHeight₁ (𝒢.z.val (y k)) ≤ a * J ∧ auxDef_11208 a y (f ∘ I) f

def expDef_43 (Λ : ℝ) : Prop := ∃ (n : ℕ) (f' : Fin n → 𝒢.K), 𝒢.AuxNs345 a X L J (Sum.elim f f') ∧
  matrixDef_6 (𝒢.z.val ∘ Sum.elim f f') (𝒢.aux_sym_6674 v (Sum.elim f f')) (Real.exp Λ)
end Germ

def up (r a : ℕ) : ℕ := (a + 3) ^ (40 * (r + 1) ^ 2)

def aux_sym_199 : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r + 1, a => (aux_sym_4185 (auxDef_4738 r (up r (up r a)) ^ 4) 13 * aux_sym_199 r (up r (up r a))) ^ (2 * r + 6)

def derivationDef_24 : Prop := ∀ (𝒢 : Germ ℚ) (a a' k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β] (f : ι → 𝒢.K)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a → up r a ≤ a' →
  𝒢.aux_decl_607 a' X L (L + aux_sym_4185 a' 7) J → 𝒢.submoduleLinIndepDef_5 a X L J f v u →
    𝒢.expDef_43 a' X (L + aux_sym_4185 a' 7) J f v (J / k) ∨ 𝒢.auxDef_3850 a' X (L + aux_sym_4185 a' 7) J f v

def AuxNs3730 : Prop := ∀ (𝒢 : Germ ℚ) (a a' k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β] [DecidableEq β]
  (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a →
  auxDef_4738 r a ^ 4 ≤ a' → 𝒢.aux_decl_607 a' X L (aux_sym_4185 a' 11 * L) J → 𝒢.submoduleLinIndepDef_5 a X L J f v u →
  𝒢.auxDef_3850 a X L J f v → ¬ 𝒢.auxDef_13995 f v u (2 * J / k)

def derivationExpDef : Prop := ∀ (𝒢 : Germ ℚ) (a a' k A X L r : ℕ) (J G Λ : ℝ) (ι β : Type) [Fintype ι] [Fintype β]
  [DecidableEq β] (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a →
  up r a ≤ a' → aux_sym_4185 a' 10 ≤ A → 𝒢.aux_decl_607 a' X L (A ^ (2 * r + 3) * L) J → 𝒢.submoduleLinIndepDef_5 a X L J f v u → 0 ≤ G →
  𝒢.auxDef_13995 f v u G → -J ≤ Λ → matrixDef_6 (𝒢.z.val ∘ f) (𝒢.aux_sym_6674 v f) (Real.exp (-Λ)) →
    ∃ (𝒢' : Germ ℚ) (X' L' n r' b : ℕ) (f' : Fin n → 𝒢'.K) (v' : Fin r' → Derivation ℚ 𝒢'.K 𝒢'.K)
      (u' : Fin b → Derivation ℚ 𝒢'.K 𝒢'.K), r' < r ∧ 𝒢'.aux_decl_607 a' X' L' (A * L') J ∧ 𝒢'.submoduleLinIndepDef_5 a' X' L' J f' v' u' ∧
        𝒢'.auxDef_13995 f' v' u' (G + min Λ (r * Λ) - 2 * J / k)

def derivationDef_42 : Prop := ∀ (n : ℕ) (𝒢 : Germ ℚ) (a k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β]
  [DecidableEq β] (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), r < n → 0 < k →
  k ≤ a → 𝒢.aux_decl_607 a X L (aux_sym_199 n a * L) J → 𝒢.submoduleLinIndepDef_5 a X L J f v u → ¬ 𝒢.auxDef_13995 f v u ((n + 2) ^ 2 * J / k)

def linIndepExpDef_2 : Prop := ∀ (𝒢 : Germ ℚ) (s a k X L : ℕ) (J : ℝ) (ι : Type) [Fintype ι] (f : ι → 𝒢.K), 𝒢.s ≤ s → 0 < k →
  k ≤ a → 𝒢.aux_decl_607 a X L (aux_sym_199 (s + 1) a * L) J → 𝒢.AuxNs345 a X L J f → LinearIndependent ℚ (𝒢.aux_sym_6674 𝒢.D f).row →
    AuxNs4713 (𝒢.z.val ∘ f) (𝒢.aux_sym_6674 𝒢.D f) (Real.exp ((s + 4) ^ 2 * J / k))

def logDef_148 : Prop := (∀ r r' a a', r ≤ r' → a ≤ a' → a ≤ up r a ∧ up r a ≤ up r' a' ∧ a ≤ auxDef_4738 r a ∧
    auxDef_4738 r a ≤ auxDef_4738 r' a' ∧ 0 < aux_sym_199 r a ∧ aux_sym_199 r a ≤ aux_sym_199 r' a') ∧
  ∀ r a, aux_sym_199 r a ≤ 2 ^ ((100 * (r + 1)) ^ (10 * (r + 1)) * (Nat.log 2 a + 3))

def AuxNs3379 : Prop := aux_sym_66.AuxNs1230 → AuxNs4600 → derivationMvpolyLogDef → sumDef_148 → derivationMatrixDetDef → derivationMvpolyCoeffDef_2 →
  logDef_148 → auxDef_12666 → AuxNs207 → AuxNs3730
def AuxNs1771 : Prop := matrixDetDef_27 → derivationMvpolyLogDef → logDef_148 → derivationDef_24 → AuxNs3730 → derivationExpDef → derivationDef_42
def auxDef_10324 : Prop := matrixDetDef_27 → AuxNs6074 → derivationMvpolyLogDef → logDef_148 → derivationExpDef → derivationDef_42 → linIndepExpDef_2

end aux_sym_5167.V.AuxNs1303

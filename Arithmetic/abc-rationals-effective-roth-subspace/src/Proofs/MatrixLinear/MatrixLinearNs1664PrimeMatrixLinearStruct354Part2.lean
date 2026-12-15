import Proofs.WittSubspace.WittSubspaceNs392DefsWittSubspace748
import Proofs.AbelianHeights.AbcStatementNaturalRadicalPart2
import Proofs.WittSubspace.Arithmetic2ArtinGaloisPart2
import Proofs.MatrixLinear.MatrixLinearNs1650SubmodulePrimeAbs
import Proofs.ConvexMeasure.ConvexMeasureNs1770Abs456
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646

open MvPolynomial
open scoped BigOperators
noncomputable section
namespace Arithmetic2.MatrixLinearNs1664
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

abbrev MatrixLinearStruct354 (r : ℕ) : Type := Fin 2 ⊕ Fin 3 ⊕ Fin 3 × Fin r
abbrev Place (r : ℕ) : Type := Fin 3 × Fin r ⊕ Fin 2

def sum_eq_lem_32 (r : ℕ) : Fin 3 → MvPolynomial (MatrixLinearStruct354 r) ℤ := ![X (.inl 0), X (.inl 1), X (.inl 0) + X (.inl 1)]
def mvpolyPolyAbsDef_2 (r : ℕ) (v : Fin 3) : MvPolynomial (MatrixLinearStruct354 r) ℤ :=
  sum_eq_lem_32 r v - X (.inr (.inl v)) * ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1)
def norm_iff_lem (r : ℕ) : ℕ → Place r → MvPolynomial (MatrixLinearStruct354 r) ℤ
  | 0, .inl x => X (.inr (.inr x))
  | _ + 1, .inr i => sum_eq_lem_32 r i.succ
  | _, _ => 1
def combinatoricsGraphDef_18 (r m D κ : ℕ) : ℕ → Place r → ℕ
  | 0, .inl x => (x.2 : ℕ) * D - 4 * (m + 1) ^ 2 * ((x.2 : ℕ) + 1)
  | _ + 1, .inr _ => 3 * κ + 2
  | _, _ => 0
def absDef_528 {r : ℕ} (D N κ : ℕ) (τ : MatrixLinearStruct354 r → ℝ) : ℕ → ℝ
  | 0 => (τ (.inl 0) + τ (.inl 1)) * D + ((N : ℝ) - 2 * D) / 4
  | _ + 1 => (2 * κ + 1) / 2
def submodulePrimeDef (r N κ : ℕ) : ℕ := (r + 2) ^ 3 * (N + 1) + 4 * κ + 2

section Prime
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def IsSubmoduleLePred (D N : ℕ) : Submodule K (CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) :=
  IsSubmoduleAbsLePred p _ K 1 N ⊓ (⨅ i : Fin 2, IsSubmoduleAbsLePred p _ K (wittSubspaceDef_564 {i}) ((N : ℝ) - D)) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), submoduleDef_190 p K m v e (((e : ℝ) - 1) * D - (e + m + 1) * (4 * m + 3))
def matrixLinearDef_654 : CoreArithmeticNs16 K (primeDef_54 2 (m + 1)) →ₐ[K] CoreArithmeticNs16 K fun _ : MatrixLinearStruct354 r => m + 1 :=
  ev K _ fun i => threeSiteGhzOrWittVar p (fun _ : MatrixLinearStruct354 r => m + 1) K (.inl i)
def submoduleDef_218 : ArtinGaloisNs1088 p (Fin 3) (CoreArithmeticNs16 K fun _ : MatrixLinearStruct354 r => m + 1) :=
  fun v => aeval (threeSiteGhzOrWittVar p (fun _ : MatrixLinearStruct354 r => m + 1) K) (mvpolyPolyAbsDef_2 r v)
def wittPrimeDef_2 (D N κ k : ℕ) (τ : MatrixLinearStruct354 r → ℝ) : ℕ → Submodule K (CoreArithmeticNs16 K fun _ : MatrixLinearStruct354 r => m + 1) :=
  null p K (m + 1) k (submoduleDef_218 p K r m) τ (absDef_528 D N κ τ)
    fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom K) (norm_iff_lem r j f)) ^ combinatoricsGraphDef_18 r m D κ j f
end Prime

def ArtinGaloisNs2698 (r m D N κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) (AlgClosureLoc6 p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
    δ ≤ κ ∧ IsPolynomialRingsExistsPred102 p _ (AlgClosureLoc6 p) h ∈ IsSubmoduleLePred p (AlgClosureLoc6 p) r m D N * IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 δ

def IsMatrixLinearLePred138 : Prop := ∀ (r m D i N : ℕ) (T : ℝ), 0 < T → 1 ≤ m → 1 ≤ i → 1 ≤ N →
  WittSubspaceNs392.ConvexMeasureNs326 3 m D i N T → ArtinGaloisNs2698 r m D N (PolynomialRingsNs1992.polynomialRingsDef_1092 2 m N)

def IsMvpolyPolyPrimeMemPred4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (τ : MatrixLinearStruct354 r → ℝ) (γ : ℝ) (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))), P ∈ IsSubmoduleAbsLePred p _ K (fun i => τ (.inl i)) γ →
    matrixLinearDef_654 p K r m P ∈ IsSubmoduleAbsLePred p _ K τ γ) ∧
  ∀ f : MvPolynomial (Fin 2) K, matrixLinearDef_654 p K r m (IsPolynomialRingsExistsPred102 p _ K f) = IsPolynomialRingsExistsPred102 p _ K (rename Sum.inl f)

def IsPrimeExistsPred142 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (v : Fin 3) (e : Fin r),
  ∃ ψ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →ₐ[K] CoreArithmeticNs16 K fun _ : MatrixLinearStruct354 r => m + 1,
    ψ (X (submoduleDef_8 m)) = X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ ∧
    (∀ (γ : ℝ) (Q : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))), 0 ≤ γ → Q ∈ IsSubmoduleAbsLePred p _ K 1 γ → ψ Q ∈ IsSubmoduleAbsLePred p _ K 1 ((r ^ 2 + 1) * γ)) ∧
    ∀ P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1)), matrixLinearDef_654 p K r m P =
      ev K _ (ArtinGaloisNs1088.map (ψ : _ →+* _) (wittSubspaceDef_382 p K m v (e + 1)) + Pi.single (![0, 1, 0] v) (submoduleDef_218 p K r m v)) P

def IsPrimeLePred20 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (v : Fin 3) (e : ℕ) (γ : ℝ) (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))), 0 ≤ γ → P ∈ IsSubmoduleAbsLePred p _ K 1 γ →
    ev K _ (wittSubspaceDef_382 p K m v e) P ∈ IsSubmoduleAbsLePred p _ K 1 ((e + 1) * γ)) ∧
  ∀ (γ : ℝ) (Q : CoreArithmeticNs16 K fun _ : Fin 3 => m + 1), 0 ≤ γ → Q ∈ IsSubmoduleAbsLePred p _ K 1 γ →
    ev K _ (submoduleDef_218 p K r m) Q ∈ IsSubmoduleAbsLePred p _ K 1 ((r ^ 2 + 1) * γ)

def IsSubmodulePrimeLePred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m N G k : ℕ) (v : Fin 3) (e : Fin r) (g : ℝ)
  (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))), (r + 2) ^ 3 * (N + 1) ≤ k → P ∈ IsSubmoduleAbsLePred p _ K 1 N → P ∈ submoduleDef_190 p K m v (e + 1) g →
  (G : ℝ) + (e + m + 2) ≤ g → matrixLinearDef_654 p K r m P ∈
    (Submodule.span K {IsPolynomialRingsExistsPred102 p _ K (X (.inr (.inr (v, e)))) ^ G} ⊔ submoduleAbsDef_20 p K (m + 1) k (submoduleDef_218 p K r m)) *
      IsSubmoduleAbsLePred p _ K 1 k

def IsMvpolyPolyPrimeLePred58 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m D N κ k : ℕ) (τ : MatrixLinearStruct354 r → ℝ), 1 ≤ m →
  2 * D ≤ N → submodulePrimeDef r N κ ≤ k → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → ∀ P ∈ IsSubmoduleLePred p K r m D N,
    matrixLinearDef_654 p K r m P ∈ wittPrimeDef_2 p K r m D N κ k τ 1

def IsPrimeLePred90 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m D N κ k : ℕ) (τ : MatrixLinearStruct354 r → ℝ), ArtinGaloisNs2698 r m D N κ →
  1 ≤ m → 2 * D ≤ N → submodulePrimeDef r N κ ≤ k → k < p → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  IsPolynomialRingsExistsPred102 p _ (AlgClosureLoc6 p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1)) ∈ wittPrimeDef_2 p (AlgClosureLoc6 p) r m D N κ k τ 2

def IsLogCoprimeSumExistsPred : Prop := ∀ x r : ℕ, 0 < x → 0 < r → ∃ (w : ℕ) (u : Fin r → ℕ), x = w * ∏ e, u e ^ ((e : ℕ) + 1) ∧
  Pairwise (fun e e' => (u e).Coprime (u e')) ∧
  (1 - 2 / r) * Real.log x - Real.log (AbcStatement.naturalRadical x) ≤ ∑ e : Fin r, (e : ℕ) * Real.log (u e)

def IsMatrixLinearLePred142 : Prop := ∀ (r k Q : ℕ) (J : ℝ), r ^ 2 + 1 ≤ k → 2 * Q ≤ J →
  (∀ v, ArtinGaloisNs60 k Q J (mvpolyPolyAbsDef_2 r v)) ∧ ∀ j f, ArtinGaloisNs60 k Q J (norm_iff_lem r j f)

def HeightGap (j r m D N : ℕ) : Prop := (N + 12 * (m + 1) ^ 2 + 1) * (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r)

def IsLogCoprimeExistsPred : Prop := ∀ (j r m D N κ k a b c : ℕ), 0 < j → 0 < r → 2 * D ≤ N → HeightGap j r m D N → submodulePrimeDef r N κ ≤ k →
  0 < a → a ≤ b → a.Coprime b → a + b = c → 4 ≤ c → Real.log (AbcStatement.naturalRadical (a * b * c)) ≤ (1 - 1 / j) * Real.log c →
  ∃ (z : MatrixLinearStruct354 r → ℤ) (τ : MatrixLinearStruct354 r → ℝ), z (.inl 0) = a ∧ z (.inl 1) = b ∧
    (∀ l, 0 ≤ τ l ∧ Arithmetic2.artinGaloisDef (z l) ≤ τ l * (4 * Real.log c) ∧ τ l ≤ 1 / 4) ∧ (∀ v, eval z (mvpolyPolyAbsDef_2 r v) = 0) ∧
    ∀ s < 2, (∀ f, combinatoricsGraphDef_18 r m D κ s f ≤ k ∧ 0 < eval z (norm_iff_lem r s f) ∧ Arithmetic2.artinGaloisDef (eval z (norm_iff_lem r s f)) ≤ Real.log c) ∧
      Pairwise (fun f f' => IsCoprime (eval z (norm_iff_lem r s f)) (eval z (norm_iff_lem r s f'))) ∧ 0 ≤ absDef_528 D N κ τ s ∧
      absDef_528 D N κ τ s + 1 / k ≤ ∑ f, combinatoricsGraphDef_18 r m D κ s f * (Arithmetic2.artinGaloisDef (eval z (norm_iff_lem r s f)) / (4 * Real.log c))

def IsLogCoprimeLePred2 (j B : ℕ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → B ≤ Real.log c →
  (1 - 1 / j) * Real.log c < Real.log (AbcStatement.naturalRadical (a * b * c))

def IsMatrixLinearLePred88 : Prop := ∀ j r m D N κ k B : ℕ, 0 < j → 0 < r → 1 ≤ m → 2 * D ≤ N → HeightGap j r m D N → submodulePrimeDef r N κ ≤ k →
  2 ≤ B → ArtinGaloisNs2698 r m D N κ → PolynomialRingsNs32 (MatrixLinearStruct354 r) (Fin 3) (Place r) (m + 1) 2 k B B → IsLogCoprimeLePred2 j B

def MatrixLinearNs882 : Prop := WittSubspaceNs392.WittSubspaceDegreeNs4 → PolynomialRingsNs1992.PolynomialRingsNs1714 → IsMatrixLinearLePred138
def IsMatrixLinearEqPred1308 : Prop := IsPrimeExistsPred142 → IsPrimeLePred20 → IsSubmodulePrimeLePred2
def WittSubspaceNs244 : Prop := IsMvpolyPolyPrimeMemPred4 → IsSubmodulePrimeLePred2 → IsMvpolyPolyPrimeLePred58
def IsMatrixLinearEqPred498 : Prop := IsMvpolyPolyPrimeMemPred4 → IsMvpolyPolyPrimeLePred58 → IsPrimeLePred90
def IsMatrixLinearEqPred436 : Prop := IsLogCoprimeSumExistsPred → IsLogCoprimeExistsPred
def IsMatrixLinearEqPred6 : Prop := IsMatrixLinearLePred142 → IsLogCoprimeExistsPred → IsPrimeLePred90 → IsMatrixLinearLePred88

end Arithmetic2.MatrixLinearNs1664

import Proofs.WittSubspace.OneLead
import Proofs.WittSubspace.RelativeFormWittSubspaceStruct94

noncomputable section
namespace Arithmetic2.RelativeForm
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.One WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Arithmetic2.V.WittSubspaceNs48 (IsWittSubspacePropPred52)
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open AbcStatement (ht)
open Fintype (card)

section Defs
variable {F : Type} [Field F] [NumberField F]

def order (w : FinitePlace F) (x : F) : ℤ := -WithZero.log (w.maximalIdeal.valuation F x)

def IsIdealNormIdealMatrixExistsPred {ι : Type} (w : FinitePlace F) (x v : ι → F) : Prop :=
  ∃ c : F, w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ ∀ l, w (v l / x l - c * order w (x l)) ≤ 1

def IsInfPlaceFinPlaceFinrankExistsPred4 {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → F) (V : Matrix σ ι F) (G : ℝ) : Prop :=
  ∃ (S : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ), (∀ w ∉ S, o w = 0) ∧
    finrank ℚ F * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w ∧ ∀ C : Matrix σ σ F, C.det ≠ 0 →
      (∀ w, (∀ a, IsIdealNormIdealMatrixExistsPred w x ((C * V) a)) → o w ≤ -Real.log (w C.det)) ∧
      ∀ w : InfinitePlace F, (∀ a l, w ((C * V) a l / x l) ≤ 1) → o' w ≤ -Real.log (w C.det)

def height_2 {γ : Type} [Fintype γ] (c : γ → F) : ℝ := 1 + ∑ k, ht (c k)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : PolynomialRingsNs116 σ r) (c : 𝓛.γ → F)

def IsMatrixDerivSumEqZeroPred (x v : σ ⊕ Fin r → F) : Prop := ∀ i, ∑ l, abelianHeightsDef_36 c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure ArtinGaloisNs1958 (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) : Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, abelianHeightsDef_36 c x (𝓛.ρ i) = 0
  prop_fld_1786 : aeval x (matrixDetDerivDef fun i => subst c (𝓛.ρ i)) ≠ 0
  etale : IsMvpolyPolyPropPred238 (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, IsMatrixDerivSumEqZeroPred 𝓛 c x (V i)
  submodule_exists_of_sum_prod_lem : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  prop_fld_1704 : ∀ k, IsMatrixDerivSumEqZeroPred 𝓛 c x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, abelianHeightsDef_36 c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0

def CombinatoricsGraphNs10 {s r' : ℕ} {ι : Type} (x : ι → F) (A : Matrix (Fin s) ι F) (ν : Matrix (Fin r') ι F) (q : F → Prop) : Prop :=
  ∃ B : Fin s → ι, (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
    ∀ l, q ((ν b + Matrix.vecMul y A) l / x l)

def PolynomialRingsNs74 {r' : ℕ} (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
    (Λ : ℝ) : Prop :=
  (∀ b, IsMatrixDerivSumEqZeroPred 𝓛 c x (ν b)) ∧ (∀ z : σ → F, ∃ y y', ∀ i, z i = (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m : 𝓞 F, m ≠ 0 ∧ logHeightFinrankDef_2 m ≤ Λ ∧ (∀ w : FinitePlace F, CombinatoricsGraphNs10 x A ν fun t => w (m * t) ≤ 1) ∧
      ∀ w : InfinitePlace F, CombinatoricsGraphNs10 x A ν fun t => w t ≤ Real.exp Λ

def MatrixMatrixStruct2 (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (g : ℕ) (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) F), card γ' ≤ g ∧
    (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧ (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) ∧ PolynomialRingsNs74 𝓛 c x A ν Λ

def matrixDef_466 {ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → F) (V : Matrix σ ι F) (A : Matrix (Fin s') ι F)
    (ν : Matrix (Fin r') ι F) : WittSubspaceNs788 ι s s' r' F :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩

def coreArithmeticDef_68 (u : Bool × Bool → Fˣ) (b : Bool) (y : F × F × ℤ × ℤ) : F :=
  y.1 / y.2.1 * (u (false, b) : F) ^ y.2.2.1 * (u (true, b) : F) ^ y.2.2.2
end Defs

def WittSubspaceNs546 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ]
  (r r' s K k D W l' : ℕ) (𝓛 : PolynomialRingsNs116 σ r) (c : 𝓛.γ → F) (ε : Fin s ≃ σ) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (J Λ : ℝ), 0 < r → s + r ≤ K → 0 < k → l' ≤ D →
  D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤ l' → ArtinGaloisNs1958 𝓛 c x V A → PolynomialRingsNs74 𝓛 c x A ν Λ →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * (finrankLogDef_14 F + Λ) ≤ J → ∑ l, ht (x l) ≤ K * J → IsInfPlaceFinPlaceFinrankExistsPred4 x V (J / k) →
  let z := matrixDef_466 ε x V A ν
  ∃ (u : Bool × Bool → Fˣ) (inf_place_fld_8 : InfinitePlace F → ComplexAnalyticNs64 σ s 𝓛.s r) (κ₁ : FinitePlace F → ComplexAnalyticNs64 σ s 𝓛.s r),
    (∀ b, ht (u b : F) ≤ (6 * K + 1) * J) ∧ (∀ κ ∈ Set.range inf_place_fld_8 ∪ Set.range κ₁, κ.Regular2 z W) ∧
    (∀ (w : InfinitePlace F) i, w (coreArithmeticDef_68 u (inf_place_fld_8 w).real ((inf_place_fld_8 w).wittSubspaceDef_20 z i)) ≤ 1) ∧
    (∀ (w : FinitePlace F) i, w (coreArithmeticDef_68 u (κ₁ w).real ((κ₁ w).wittSubspaceDef_20 z i)) ≤ 1) ∧
    finrank ℚ F * J ≤ infPlaceFinPlaceDef_2 (fun κ : ComplexAnalyticNs64 σ s 𝓛.s r => coreArithmeticDef_68 u κ.real (κ.wittSubspaceDef_534 z D W l')) inf_place_fld_8 κ₁

variable (a : ℕ) (G : ℕ → ℕ)

def MatrixTotDegStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ']
  (s r r' δ g D W l' : ℕ) (𝓛 : PolynomialRingsNs116 σ r) (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (c' : γ' → F) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (Λ : ℝ), 0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤ a ^ 3 → 𝓛.PolynomialRingsNs10 g →
  card γ' ≤ g → (∀ k, ht (c' k) ≤ Λ) → (∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → ArtinGaloisNs1958 𝓛 c₀ x V A →
  PolynomialRingsNs74 𝓛 c₀ x A ν Λ → (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) →
  (IsMvpolyPolyExistsPred246 (G g) (G g * (height_2 c₀ + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : ArtinGaloisNs80 γ 𝓛.s Φ Unit) (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → F) (j : 𝓛.γ → γ) (𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ) (ϑ : F) (v : Φ → F), CoreArithmeticModelNs (G g) 𝓜 I ∧ 𝒩.classes.PolynomialRingsNs10 (G g) ∧
    MatrixLinearNs402 I c ∧ (∀ k, ht (c k) ≤ G g * (height_2 c₀ + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), MatrixLinearNs402 I c'' → IsWittSubspacePropPred52 𝓜 c'' T Θ v' →
      𝒩.ArtinGaloisNs1154 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    IsWittSubspacePropPred52 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧ (∀ f, ht (v f) ≤ G g * (height_2 c₀ + Λ + ∑ l, ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = matrixDef_466 ε x V A ν ∧
    ∀ κ : ComplexAnalyticNs64 σ s 𝓛.s r, κ.Regular2 (matrixDef_466 ε x V A ν) W → κ ∈ Set.range 𝒩.artin_galois_eq_lem_7100

def TotDegSumStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : PolynomialRingsNs116 σ r)
  (c : 𝓛.γ → F) (K k δ l y g Q : ℕ) (x : σ ⊕ Fin r → F) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.PolynomialRingsNs10 g → ArtinGaloisNs1958 𝓛 c x V A → MatrixMatrixStruct2 𝓛 c x A g Λ →
  (Q + 2) ^ G g * (height_2 c + Λ + mvpolyPolyIdealDef_30 (G g) F) ≤ J → ∑ l, ht (x l) ≤ K * J → IsInfPlaceFinPlaceFinrankExistsPred4 x V (J / k) →
    IsMvpolyPolyExistsPred246 (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

def SumStruct158 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L Q s r : ℕ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K → 𝓛.s = s → 𝓛.PolynomialRingsNs10 (2 ^ 2 ^ L) →
  ArtinGaloisNs1958 𝓛 c x V A → ((Q + 2) ^ 2 ^ 2 ^ wittSubspaceDef_372 K k L : ℕ) * (height_2 c + mvpolyPolyIdealDef_30 (2 ^ 2 ^ wittSubspaceDef_372 K k L) F) ≤ J →
  ∑ l, ht (x l) ≤ K * J → IsInfPlaceFinPlaceFinrankExistsPred4 x V (J / k) → IsMvpolyPolyExistsPred246 (2 ^ 2 ^ wittSubspaceDef_372 K k L) (J / (Q + 1)) (x ∘ .inl)

def IsWittSubspaceEqPred436 : Prop := ArtinGaloisNs3092 → InfPlaceFinrankLogStruct2 → WittSubspaceNs546
def IsWittSubspaceEqPred100 : Prop := CombinatoricsGraphNs518 → IsCoreArithmeticLePred296 → ∀ a G G', WittSubspaceNs66.CoreArithmeticNs24 a G G' → IsMvpolyPolySumNeZeroPred8 a G → MatrixTotDegStruct a G'
def IsWittSubspaceEqPred904 : Prop := WittSubspaceStruct50 → IsCoreArithmeticLePred296 → WittSubspaceNs546 → IsMvpolyPolyIdealEqPred28 → ∀ a G G', WittSubspaceNs66.CoreArithmeticNs24 a G G' →
  MatrixTotDegStruct a G → IsInfPlaceFinPlaceFinrankLePred12 a G → TotDegSumStruct a G'
def AbelianHeightsAlgebraNs : Prop := WittSubspaceStruct50 → IsCoreArithmeticLePred296 → (∀ a, TotDegSumStruct a (artinGaloisDef_40 a 8)) → SumStruct158

end Arithmetic2.RelativeForm

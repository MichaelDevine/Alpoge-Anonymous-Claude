module
public import Proofs.MatrixLinear.SharpFormLinIndepSubmodule

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix Height Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664
open Fintype (card)

def logHeightSubmoduleDetDef {ν : Type} [Fintype ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ) : ℝ :=
  logHeight fun I : Fin m → ν => (B.submatrix id I).det

def IsLinIndepSubmoduleMatrixExistsPred2 {ν : Type} [Fintype ν] (W : Submodule ℚ (ν → ℚ)) (h : ℝ) : Prop :=
  ∃ (m : ℕ) (B : Matrix (Fin m) ν ℚ), LinearIndependent ℚ B.row ∧ Submodule.span ℚ (Set.range B.row) = W ∧
    logHeightSubmoduleDetDef B ≤ h

def submoduleDef_156 {K κ : Type} [Field K] [CharZero K] (v : κ → Derivation ℚ K K) (ℓ : List κ) (g : K) : K :=
  ℓ.foldr (fun i x => v i x) g

def IsSubmoduleAbsExistsPred20 {K κ ν : Type} [Field K] [CharZero K] (v : κ → Derivation ℚ K K) (Ψ : ν → K) (j : ℕ) : Submodule K (ν → K) :=
  Submodule.span K {x | ∃ ℓ : List κ, ℓ.length < j ∧ x = submoduleDef_156 v ℓ ∘ Ψ}

namespace Germ
variable (𝒢 : Germ ℚ) {ι κ ν : Type} [Fintype ν] (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) (j : ℕ)

def IsSubmoduleAbsExistsPred70 : Submodule ℚ (ν → ℚ) := Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length < j ∧ x = 𝒢.z.val ∘ submoduleDef_156 v ℓ ∘ Ψ}

def IsMatrixAbsSumExistsPred2 : Prop := ∀ w, ∃ (m : ℕ) (b : Matrix (Fin m) ν 𝒢.K) (Q : Matrix ν (Fin m) ℤ), m ≤ card ν ∧
  (∀ x ∈ IsSubmoduleAbsExistsPred20 v Ψ j, x = (x ᵥ* Q.map ((↑) : ℤ → 𝒢.K)) ᵥ* b) ∧ (∀ i, 𝒢.z.val ∘ b i ∈ 𝒢.IsSubmoduleAbsExistsPred70 v Ψ j) ∧
  (∀ i l, ∃ (k : ι) (c : ℤ), b i l + c = f k ∧ padicNormAbsPrimeDef w (𝒢.z.val (f k)) ≤ 1) ∧ (w = none → ∀ i, ∑ l, |Q l i| ≤ 1)
end Germ

def LinIndepMatrixDetStruct2 : Prop := ∀ (k : Type) [Field k] (m n : ℕ) (B : Matrix (Fin m) (Fin n) k), LinearIndependent k B.row →
  (∀ c : ℕ, 0 < c → c ≤ n ^ 2 → (c : k) ≠ 0) →
    ∃ i : ℕ, i ≤ n ^ 2 ∧ (B * Matrix.of fun (l : Fin n) (j : Fin m) => ((l : ℕ) : k) ^ (j : ℕ) * (i : k) ^ (l : ℕ)).det ≠ 0

def WittSubspaceNs1084 : Prop := ∀ (ν : Type) [Fintype ν] (m : ℕ) (B : Matrix (Fin m) ν ℚ), LinearIndependent ℚ B.row →
  ∃ 𝒬 : Finset (Matrix ν (Fin m) ℤ), 𝒬.card ≤ 2 * card ν ^ 2 + 2 ∧
    (∀ Q ∈ 𝒬, (∀ l i, |Q l i| ≤ 2 ^ (3 * card ν ^ 2)) ∧ (B * Q.map ((↑) : ℤ → ℚ)).det ≠ 0 ∧
      ∀ i l,
      logHeight₁ (((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l) ≤ logHeightSubmoduleDetDef B + 5 * card ν ^ 3) ∧
    ∀ w, ∃ Q ∈ 𝒬, (∀ i l, padicNormAbsPrimeDef w (((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l) ≤ 1) ∧ (w = none → ∀ i, ∑ l, |Q l i| ≤ 1)

def IsLinIndepSubmoduleExistsPred : Prop := ∀ (𝒢 : Germ ℚ) (a X L j : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 𝒢.SchemesCurvesNs180 a X L 4 → card ν ≤ a → j ≤ a → 𝒢.WittSubspaceNs64 X L v →
  (∀ l, 𝒢.MatrixLinearNs2330 X L (Ψ l)) → (∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 3) (submoduleDef_156 v ℓ (Ψ l))) ∧
    ∃ (m : ℕ) (ℓ : Fin m → List κ), (∀ i, (ℓ i).length < j) ∧
      Submodule.span 𝒢.K (Set.range fun i => submoduleDef_156 v (ℓ i) ∘ Ψ) = IsSubmoduleAbsExistsPred20 v Ψ j ∧
      (LinearIndependent ℚ fun i => 𝒢.z.val ∘ submoduleDef_156 v (ℓ i) ∘ Ψ) ∧
      Submodule.span ℚ (Set.range fun i => 𝒢.z.val ∘ submoduleDef_156 v (ℓ i) ∘ Ψ) = 𝒢.IsSubmoduleAbsExistsPred70 v Ψ j

def IsLogHeightExistsPred2 : Prop := ∀ (𝒢 : Germ ℚ) (a X L j : ℕ) (h : ℝ) (κ ν : Type) [Fintype κ] [Fintype ν]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 𝒢.SchemesCurvesNs180 a X L 5 → 4 * card ν ^ 4 ≤ a → j ≤ a → 𝒢.WittSubspaceNs64 X L v →
  (∀ l, 𝒢.MatrixLinearNs2330 X L (Ψ l)) → IsLinIndepSubmoduleMatrixExistsPred2 (𝒢.IsSubmoduleAbsExistsPred70 v Ψ j) h → ∃ (n : ℕ) (f : Fin n → 𝒢.K),
    𝒢.WittSubspaceNs36 (4 * card ν ^ 4) X (L + sumDef_256 a 5) f ∧ (∀ k, logHeight₁ (𝒢.z.val (f k)) ≤ h + 5 * card ν ^ 3) ∧
      𝒢.IsMatrixAbsSumExistsPred2 f v Ψ j

def IsMatrixPrimeNeZeroPred : Prop := ∀ (𝒢 : Germ ℚ) (j : ℕ) (ι κ ν : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) (E : Matrix κ κ ℚ) (w : Option Nat.Primes) (ε M : ℝ),
  (∀ k, f k ∈ 𝒢.z.A ∧ 𝒢.z.val (f k) ≠ 0 ∧ ∀ i, v i (f k) ∈ 𝒢.z.A) →
  (∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, submoduleDef_156 v ℓ (Ψ l) ∈ 𝒢.z.A) → (∀ i ≤ j, 𝒢.IsMatrixAbsSumExistsPred2 f v Ψ i) → 0 ≤ ε →
  (∀ i, WittSubspaceNs514 w ε (𝒢.z.val ∘ f) ((E * 𝒢.polynomial_rings_eq_lem_4394 v f) i)) → (∀ l, padicNormAbsPrimeDef w (𝒢.z.val (Ψ l)) ≤ M) →
  ∀ ℓ : List κ, ℓ.length ≤ j → ∃ x : ν → ℚ,
    x - 𝒢.z.val ∘ submoduleDef_156 (fun i => ∑ b, (E i b : 𝒢.K) • v b) ℓ ∘ Ψ ∈ 𝒢.IsSubmoduleAbsExistsPred70 v Ψ ℓ.length ∧
      ∀ l, padicNormAbsPrimeDef w (x l) ≤ M * (w.elim (card ν * ε) fun _ => 1) ^ ℓ.length

def LogHeightLinIndepSubmoduleStruct : Prop := ∀ (ν τ : Type) [Fintype ν] (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) (ψ : ν → ℚ) (δ : ℝ), ψ ≠ 0 →
  0 < δ → (∀ w M, (∀ l, padicNormAbsPrimeDef w (ψ l) ≤ M) → ∀ t, n t < j → ∃ y : ν → ℚ,
    y - x t ∈ Submodule.span ℚ (x '' {t' | n t' < n t}) ∧ ∀ l, padicNormAbsPrimeDef w (y l) ≤ M * (w.elim δ fun _ => 1) ^ n t) →
  ∃ (m : ℕ) (t : Fin m → τ), (∀ i, n (t i) < j) ∧ LinearIndependent ℚ (x ∘ t) ∧
    Submodule.span ℚ (Set.range (x ∘ t)) = Submodule.span ℚ (x '' {t' | n t' < j}) ∧
      logHeightSubmoduleDetDef (Matrix.of (x ∘ t)) ≤ m * logHeight ψ + (∑ i, n (t i) : ℕ) * Real.log δ + card ν ^ 2

def IsMatrixLinearNeZeroPred62 : Prop := ∀ (𝒢 : Germ ℚ) (j : ℕ) (ι κ ν : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) (ε : ℝ),
  (∀ k, f k ∈ 𝒢.z.A ∧ 𝒢.z.val (f k) ≠ 0 ∧ ∀ i, v i (f k) ∈ 𝒢.z.A) →
  (∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, submoduleDef_156 v ℓ (Ψ l) ∈ 𝒢.z.A) → (∀ i ≤ j, 𝒢.IsMatrixAbsSumExistsPred2 f v Ψ i) → 0 < ε →
  (∀ i k, ⁅v i, v k⁆ = 0) → 𝒢.z.val ∘ Ψ ≠ 0 → MatrixLinearNs1890 (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 v f) ε →
    let m := Module.finrank ℚ (𝒢.IsSubmoduleAbsExistsPred70 v Ψ (j + 1))
    ∃ p : ℕ, (∀ j₀, (m - j₀ ^ card κ) * j₀ ≤ p) ∧
      IsLinIndepSubmoduleMatrixExistsPred2 (𝒢.IsSubmoduleAbsExistsPred70 v Ψ (j + 1)) (m * logHeight (𝒢.z.val ∘ Ψ) + p * Real.log (card ν * ε) + card ν ^ 2)

def IsLogHeightSumExistsPred : Prop := ∀ (𝒢 : Germ ℚ) (a X L j : ℕ) (h : ℝ) (κ ν : Type) [Fintype κ] [Fintype ν]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 𝒢.SchemesCurvesNs180 a X L 5 → card ν ≤ a → 0 < j → j < a → 𝒢.WittSubspaceNs64 X L v →
  (∀ l, 𝒢.MatrixLinearNs2330 X L (Ψ l)) → IsLinIndepSubmoduleMatrixExistsPred2 (𝒢.IsSubmoduleAbsExistsPred70 v Ψ j) h → 𝒢.IsSubmoduleAbsExistsPred70 v Ψ j = 𝒢.IsSubmoduleAbsExistsPred70 v Ψ (j + 1) → 𝒢.IsSubmoduleAbsExistsPred70 v Ψ j ≠ ⊤ →
    ∃ y : ν → 𝒢.K, y ≠ 0 ∧ ∑ l, y l * Ψ l = 0 ∧
      ∀ l, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 5) (y l) ∧ logHeight₁ (𝒢.z.val (y l)) ≤ h ∧ ∀ i, v i (y l) = 0

def IsLogHeightLinIndepExistsPred : Prop := ∀ (𝒢 : Germ ℚ) (a a' k h j₀ X L r : ℕ) (J : ℝ) (ι ν : Type) [Fintype ι] [Fintype ν] (f : ι → 𝒢.K)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 0 < k → k ≤ a → a + 16 * card ν ^ 6 * (h + 1) ≤ a' →
  2 * j₀ ^ r ≤ card ν → 2 * h * k < j₀ → 𝒢.IsMatrixLinearPropPred40 a' X L (L + sumDef_256 a' 6) J → 𝒢.CoreArithmeticNs172 a X L J f → 𝒢.WittSubspaceNs64 X L v →
  LinearIndependent ℚ (𝒢.polynomial_rings_eq_lem_4394 v f).row → (∀ i k, ⁅v i, v k⁆ = 0) → 𝒢.WittSubspaceNs36 a' X L Ψ →
  logHeight (𝒢.z.val ∘ Ψ) ≤ h * J → 𝒢.IsExpExistsPred6 a' X (L + sumDef_256 a' 6) J f v (J / k) ∨
    ∃ y : ν → 𝒢.K, y ≠ 0 ∧ ∑ l, y l * Ψ l = 0 ∧ ∀ l, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a' 6) (y l) ∧
      logHeight₁ (𝒢.z.val (y l)) ≤ (card ν * h + 1 : ℕ) * J ∧ ∀ i, v i (y l) = 0

def IsMatrixLinearEqPred1614 : Prop := MatrixLinearNs12.WittSubspaceNs188 → ValStruct28 → LinIndepMatrixDetStruct2 → WittSubspaceNs1084
def IsMatrixLinearEqPred1880 : Prop := MvpolyPolySumStruct8 → IsWittTeichmullerMvpolyEqPred → IsLinIndepSubmoduleExistsPred
def IsMatrixLinearEqPred764 : Prop := MvpolyPolySumStruct8 → IsWittTeichmullerMvpolyEqPred → WittSubspaceNs1084 → IsLinIndepSubmoduleExistsPred → IsLogHeightExistsPred2
def IsMatrixLinearEqPred16 : Prop := MatrixLinearNs12.WittSubspaceNs188 → WittSubspaceNormsNs4 → IsMatrixPrimeNeZeroPred
def IsMatrixLinearEqPred1362 : Prop := MatrixLinearNs12.WittSubspaceNs188 → LogHeightLinIndepSubmoduleStruct
def IsMatrixLinearEqPred1610 : Prop := IsMatrixPrimeNeZeroPred → LogHeightLinIndepSubmoduleStruct → IsMatrixLinearNeZeroPred62
def IsMatrixLinearEqPred1384 : Prop := MvpolyPolySumStruct8 → IsWittTeichmullerMvpolyEqPred → IsLinIndepSubmoduleExistsPred → IsLogHeightSumExistsPred
def IsMatrixLinearEqPred1376 : Prop := TensorLiouvilleLocalNs → MvpolyPolySumStruct8 → IsLinIndepSubmoduleExistsPred → IsLogHeightExistsPred2 → IsMatrixLinearNeZeroPred62 → IsLogHeightSumExistsPred → IsLogHeightLinIndepExistsPred
def ArtinGaloisNs1386 : Prop := ValStruct28 → MvpolyPolySumStruct8 → IsWittTeichmullerMvpolyEqPred → MatrixStruct2 → IsLogHeightLinIndepExistsPred → IsMatrixLinearLePred26

end Arithmetic2.V.SharpForm

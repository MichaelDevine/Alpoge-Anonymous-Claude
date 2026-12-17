module
public import Proofs.Derivation.DerivationMatrixSubmodule2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Matrix Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479
open Fintype (card)

def auxDef_7287 {ν : Type} [Fintype ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ) : ℝ :=
  logHeight fun I : Fin m → ν => (B.submatrix id I).det

def matrixSubmoduleLinIndepDef_3 {ν : Type} [Fintype ν] (W : Submodule ℚ (ν → ℚ)) (h : ℝ) : Prop :=
  ∃ (m : ℕ) (B : Matrix (Fin m) ν ℚ), LinearIndependent ℚ B.row ∧ Submodule.span ℚ (Set.range B.row) = W ∧
    auxDef_7287 B ≤ h

def derivationListDef_3 {K κ : Type} [Field K] [CharZero K] (v : κ → Derivation ℚ K K) (ℓ : List κ) (g : K) : K :=
  ℓ.foldr (fun i x => v i x) g

def aux_decl_581 {K κ ν : Type} [Field K] [CharZero K] (v : κ → Derivation ℚ K K) (Ψ : ν → K) (j : ℕ) : Submodule K (ν → K) :=
  Submodule.span K {x | ∃ ℓ : List κ, ℓ.length < j ∧ x = derivationListDef_3 v ℓ ∘ Ψ}

namespace Germ
variable (𝒢 : Germ ℚ) {ι κ ν : Type} [Fintype ν] (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) (j : ℕ)

def submoduleListDef_2 : Submodule ℚ (ν → ℚ) := Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length < j ∧ x = 𝒢.z.val ∘ derivationListDef_3 v ℓ ∘ Ψ}

def matrixCardSumDef : Prop := ∀ w, ∃ (m : ℕ) (b : Matrix (Fin m) ν 𝒢.K) (Q : Matrix ν (Fin m) ℤ), m ≤ card ν ∧
  (∀ x ∈ aux_decl_581 v Ψ j, x = (x ᵥ* Q.map ((↑) : ℤ → 𝒢.K)) ᵥ* b) ∧ (∀ i, 𝒢.z.val ∘ b i ∈ 𝒢.submoduleListDef_2 v Ψ j) ∧
  (∀ i l, ∃ (k : ι) (c : ℤ), b i l + c = f k ∧ aux_sym_5179 w (𝒢.z.val (f k)) ≤ 1) ∧ (w = none → ∀ i, ∑ l, |Q l i| ≤ 1)
end Germ

def auxDef_2951 : Prop := ∀ (k : Type) [Field k] (m n : ℕ) (B : Matrix (Fin m) (Fin n) k), LinearIndependent k B.row →
  (∀ c : ℕ, 0 < c → c ≤ n ^ 2 → (c : k) ≠ 0) →
    ∃ i : ℕ, i ≤ n ^ 2 ∧ (B * Matrix.of fun (l : Fin n) (j : Fin m) => ((l : ℕ) : k) ^ (j : ℕ) * (i : k) ^ (l : ℕ)).det ≠ 0

def AuxNs6103 : Prop := ∀ (ν : Type) [Fintype ν] (m : ℕ) (B : Matrix (Fin m) ν ℚ), LinearIndependent ℚ B.row →
  ∃ 𝒬 : Finset (Matrix ν (Fin m) ℤ), 𝒬.card ≤ 2 * card ν ^ 2 + 2 ∧
    (∀ Q ∈ 𝒬, (∀ l i, |Q l i| ≤ 2 ^ (3 * card ν ^ 2)) ∧ (B * Q.map ((↑) : ℤ → ℚ)).det ≠ 0 ∧
      ∀ i l,
      logHeight₁ (((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l) ≤ auxDef_7287 B + 5 * card ν ^ 3) ∧
    ∀ w, ∃ Q ∈ 𝒬, (∀ i l, aux_sym_5179 w (((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l) ≤ 1) ∧ (w = none → ∀ i, ∑ l, |Q l i| ≤ 1)

def derivationSubmoduleLinIndepDef : Prop := ∀ (𝒢 : Germ ℚ) (a X L j : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 𝒢.AuxNs1374 a X L 4 → card ν ≤ a → j ≤ a → 𝒢.aux_sym_311 X L v →
  (∀ l, 𝒢.aux_sym_8954 X L (Ψ l)) → (∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 3) (derivationListDef_3 v ℓ (Ψ l))) ∧
    ∃ (m : ℕ) (ℓ : Fin m → List κ), (∀ i, (ℓ i).length < j) ∧
      Submodule.span 𝒢.K (Set.range fun i => derivationListDef_3 v (ℓ i) ∘ Ψ) = aux_decl_581 v Ψ j ∧
      (LinearIndependent ℚ fun i => 𝒢.z.val ∘ derivationListDef_3 v (ℓ i) ∘ Ψ) ∧
      Submodule.span ℚ (Set.range fun i => 𝒢.z.val ∘ derivationListDef_3 v (ℓ i) ∘ Ψ) = 𝒢.submoduleListDef_2 v Ψ j

def derivationCardDef : Prop := ∀ (𝒢 : Germ ℚ) (a X L j : ℕ) (h : ℝ) (κ ν : Type) [Fintype κ] [Fintype ν]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 𝒢.AuxNs1374 a X L 5 → 4 * card ν ^ 4 ≤ a → j ≤ a → 𝒢.aux_sym_311 X L v →
  (∀ l, 𝒢.aux_sym_8954 X L (Ψ l)) → matrixSubmoduleLinIndepDef_3 (𝒢.submoduleListDef_2 v Ψ j) h → ∃ (n : ℕ) (f : Fin n → 𝒢.K),
    𝒢.AuxNs220 (4 * card ν ^ 4) X (L + aux_sym_4185 a 5) f ∧ (∀ k, logHeight₁ (𝒢.z.val (f k)) ≤ h + 5 * card ν ^ 3) ∧
      𝒢.matrixCardSumDef f v Ψ j

def derivationMatrixCardDef : Prop := ∀ (𝒢 : Germ ℚ) (j : ℕ) (ι κ ν : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) (E : Matrix κ κ ℚ) (w : Option Nat.Primes) (ε M : ℝ),
  (∀ k, f k ∈ 𝒢.z.A ∧ 𝒢.z.val (f k) ≠ 0 ∧ ∀ i, v i (f k) ∈ 𝒢.z.A) →
  (∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, derivationListDef_3 v ℓ (Ψ l) ∈ 𝒢.z.A) → (∀ i ≤ j, 𝒢.matrixCardSumDef f v Ψ i) → 0 ≤ ε →
  (∀ i, AuxNs3116 w ε (𝒢.z.val ∘ f) ((E * 𝒢.aux_sym_6674 v f) i)) → (∀ l, aux_sym_5179 w (𝒢.z.val (Ψ l)) ≤ M) →
  ∀ ℓ : List κ, ℓ.length ≤ j → ∃ x : ν → ℚ,
    x - 𝒢.z.val ∘ derivationListDef_3 (fun i => ∑ b, (E i b : 𝒢.K) • v b) ℓ ∘ Ψ ∈ 𝒢.submoduleListDef_2 v Ψ ℓ.length ∧
      ∀ l, aux_sym_5179 w (x l) ≤ M * (w.elim (card ν * ε) fun _ => 1) ^ ℓ.length

def matrixSubmoduleLinIndepDef : Prop := ∀ (ν τ : Type) [Fintype ν] (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) (ψ : ν → ℚ) (δ : ℝ), ψ ≠ 0 →
  0 < δ → (∀ w M, (∀ l, aux_sym_5179 w (ψ l) ≤ M) → ∀ t, n t < j → ∃ y : ν → ℚ,
    y - x t ∈ Submodule.span ℚ (x '' {t' | n t' < n t}) ∧ ∀ l, aux_sym_5179 w (y l) ≤ M * (w.elim δ fun _ => 1) ^ n t) →
  ∃ (m : ℕ) (t : Fin m → τ), (∀ i, n (t i) < j) ∧ LinearIndependent ℚ (x ∘ t) ∧
    Submodule.span ℚ (Set.range (x ∘ t)) = Submodule.span ℚ (x '' {t' | n t' < j}) ∧
      auxDef_7287 (Matrix.of (x ∘ t)) ≤ m * logHeight ψ + (∑ i, n (t i) : ℕ) * Real.log δ + card ν ^ 2

def derivationFinrankLogDef : Prop := ∀ (𝒢 : Germ ℚ) (j : ℕ) (ι κ ν : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) (ε : ℝ),
  (∀ k, f k ∈ 𝒢.z.A ∧ 𝒢.z.val (f k) ≠ 0 ∧ ∀ i, v i (f k) ∈ 𝒢.z.A) →
  (∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, derivationListDef_3 v ℓ (Ψ l) ∈ 𝒢.z.A) → (∀ i ≤ j, 𝒢.matrixCardSumDef f v Ψ i) → 0 < ε →
  (∀ i k, ⁅v i, v k⁆ = 0) → 𝒢.z.val ∘ Ψ ≠ 0 → AuxNs4713 (𝒢.z.val ∘ f) (𝒢.aux_sym_6674 v f) ε →
    let m := Module.finrank ℚ (𝒢.submoduleListDef_2 v Ψ (j + 1))
    ∃ p : ℕ, (∀ j₀, (m - j₀ ^ card κ) * j₀ ≤ p) ∧
      matrixSubmoduleLinIndepDef_3 (𝒢.submoduleListDef_2 v Ψ (j + 1)) (m * logHeight (𝒢.z.val ∘ Ψ) + p * Real.log (card ν * ε) + card ν ^ 2)

def derivationCardSumDef : Prop := ∀ (𝒢 : Germ ℚ) (a X L j : ℕ) (h : ℝ) (κ ν : Type) [Fintype κ] [Fintype ν]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 𝒢.AuxNs1374 a X L 5 → card ν ≤ a → 0 < j → j < a → 𝒢.aux_sym_311 X L v →
  (∀ l, 𝒢.aux_sym_8954 X L (Ψ l)) → matrixSubmoduleLinIndepDef_3 (𝒢.submoduleListDef_2 v Ψ j) h → 𝒢.submoduleListDef_2 v Ψ j = 𝒢.submoduleListDef_2 v Ψ (j + 1) → 𝒢.submoduleListDef_2 v Ψ j ≠ ⊤ →
    ∃ y : ν → 𝒢.K, y ≠ 0 ∧ ∑ l, y l * Ψ l = 0 ∧
      ∀ l, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 5) (y l) ∧ logHeight₁ (𝒢.z.val (y l)) ≤ h ∧ ∀ i, v i (y l) = 0

def derivationLinIndepCardDef : Prop := ∀ (𝒢 : Germ ℚ) (a a' k h j₀ X L r : ℕ) (J : ℝ) (ι ν : Type) [Fintype ι] [Fintype ν] (f : ι → 𝒢.K)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 0 < k → k ≤ a → a + 16 * card ν ^ 6 * (h + 1) ≤ a' →
  2 * j₀ ^ r ≤ card ν → 2 * h * k < j₀ → 𝒢.aux_decl_607 a' X L (L + aux_sym_4185 a' 6) J → 𝒢.AuxNs345 a X L J f → 𝒢.aux_sym_311 X L v →
  LinearIndependent ℚ (𝒢.aux_sym_6674 v f).row → (∀ i k, ⁅v i, v k⁆ = 0) → 𝒢.AuxNs220 a' X L Ψ →
  logHeight (𝒢.z.val ∘ Ψ) ≤ h * J → 𝒢.expDef_43 a' X (L + aux_sym_4185 a' 6) J f v (J / k) ∨
    ∃ y : ν → 𝒢.K, y ≠ 0 ∧ ∑ l, y l * Ψ l = 0 ∧ ∀ l, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a' 6) (y l) ∧
      logHeight₁ (𝒢.z.val (y l)) ≤ (card ν * h + 1 : ℕ) * J ∧ ∀ i, v i (y l) = 0

def auxDef_11532 : Prop := aux_sym_66.AuxNs1230 → auxDef_5383 → auxDef_2951 → AuxNs6103
def auxDef_13331 : Prop := derivationMvpolyLogDef → sumDef_148 → derivationSubmoduleLinIndepDef
def auxDef_5709 : Prop := derivationMvpolyLogDef → sumDef_148 → AuxNs6103 → derivationSubmoduleLinIndepDef → derivationCardDef
def auxDef_342 : Prop := aux_sym_66.AuxNs1230 → AuxNs4600 → derivationMatrixCardDef
def auxDef_9864 : Prop := aux_sym_66.AuxNs1230 → matrixSubmoduleLinIndepDef
def auxDef_11472 : Prop := derivationMatrixCardDef → matrixSubmoduleLinIndepDef → derivationFinrankLogDef
def auxDef_10061 : Prop := derivationMvpolyLogDef → sumDef_148 → derivationSubmoduleLinIndepDef → derivationCardSumDef
def auxDef_9989 : Prop := AuxNs6074 → derivationMvpolyLogDef → derivationSubmoduleLinIndepDef → derivationCardDef → derivationFinrankLogDef → derivationCardSumDef → derivationLinIndepCardDef
def AuxNs3150 : Prop := auxDef_5383 → derivationMvpolyLogDef → sumDef_148 → derivationMatrixDetDef → derivationLinIndepCardDef → derivationDef_24

end aux_sym_5167.V.AuxNs1303

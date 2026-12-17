module
public import Proofs.Derivation.DerivationMatrixDet20

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.AuxNs5464
open Module aux_sym_4157 Filter aux_sym_5167.V.aux_sym_6479.AuxNs370 aux_sym_5167.V.aux_sym_6479.aux_sym_66

section
variable {K : Type} [Field K] [CharZero K]
def aux_sym_133 {m : ℕ} (u : Fin m → Derivation ℚ K K) : Module.End ℚ K := (List.ofFn fun j => (u j : K →ₗ[ℚ] K)).prod
def derivationSubmoduleLinearMapDef {r : ℕ} (v : Fin r → Derivation ℚ K K) (m : ℕ) : Submodule K (K →ₗ[ℚ] K) :=
  Submodule.span K {φ | ∃ j < m, ∃ a : Fin j → Fin r, φ = aux_sym_133 (v ∘ a)}
def aux_decl_196 {n k : ℕ} (t : Fin n → K) (a : Fin n → Fin k) : K := ∏ j, t j ^ (a j : ℕ)
def derivationSumDef_11 {r : ℕ} {τ : Type} [Fintype τ] (v : Fin r → Derivation ℚ K K) (x : τ → K) : Prop :=
  ∀ c : τ → K, (∀ l a, v a (c l) = 0) → ∑ l, c l * x l = 0 → c = 0
end

def derivationSubmoduleDef_4 : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.derivationSubmoduleDef_10 v → ∃ v' : Fin r → Derivation ℚ X.K X.K, X.AuxNs670 v' ∧
    Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) ∧ ∀ a b, ⁅v' a, v' b⁆ = 0

def derivationSubmoduleFinsetDef_3 : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮) (Φ : Finset X.K) (r : ℕ)
  (v v' : Fin r → Derivation ℚ X.K X.K) (μ : ℝ), X.AuxNs670 v →
  Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) → X.derivationMatrixDetDef_15 Φ v μ → X.derivationMatrixDetDef_15 Φ v' μ

def auxDef_14247 : Prop := ∀ (K : Type) [Field K] [CharZero K] (r m : ℕ) (v : Fin r → Derivation ℚ K K)
  (c : Fin m → Fin r → K) (g : K), (aux_sym_133 fun j => ∑ a, c j a • v a) ∘ₗ LinearMap.mulLeft ℚ g -
    g • ∑ a : Fin m → Fin r, (∏ j, c j (a j)) • (aux_sym_133 (v ∘ a) : K →ₗ[ℚ] K) ∈ derivationSubmoduleLinearMapDef v m

def AuxNs192 : Prop := ∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
  (v : Fin r → Derivation ℚ K K) (x : τ → K), derivationSumDef_11 v x →
    ∃ (m : τ → ℕ) (a : ∀ b, Fin (m b) → Fin r), (Matrix.of fun b l => aux_sym_133 (v ∘ a b) (x l)).det ≠ 0

def derivationDef_33 : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.AuxNs670 v → ¬ X.derivationDef_68 v →
    ∃ t : Fin (r + 1) → X.K, (∀ j, t j ≠ 0) ∧ ∀ k, derivationSumDef_11 v (aux_decl_196 (k := k) t)

def derivationMvpolyAevalDef_9 : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮) (r n : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (t : Fin n → X.K),
  X.AuxNs670 v → ∃ (N C : ℕ) (G : Fin N → X.K), ∀ (k m : ℕ) (a : Fin m → Fin r) (b : Fin n → Fin k),
    ∃ P : MvPolynomial (Fin N) X.κ, P.totalDegree ≤ C * (k + m) ∧ MvPolynomial.aeval G P = aux_sym_133 (v ∘ a) (aux_decl_196 t b)

def sumDef_136 : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (t : Fin (r + 1) → X.K) (A : ℕ), X.AuxNs670 v → (∀ a b, ⁅v a, v b⁆ = 0) →
    ∃ (k : ℕ) (y : (Fin (r + 1) → Fin k) → 𝒮.𝔸.L), y ≠ 0 ∧
      (∀ᶠ i in 𝒮.U, ∀ w b, aux_sym_5179 w (𝒮.𝔸.val i (y b)) ≤ bound 𝒮 (-k) i w) ∧
      ∀ m < A * k, ∀ a : Fin m → Fin r, ∑ b, y b * X.ι (aux_sym_133 (v ∘ a) (aux_decl_196 t b)) = 0

def AuxNs2099 : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.AuxNs2493 Φ → X.AuxNs670 v → (∀ Φ', X.AuxNs2493 Φ' → Φ ⊆ Φ' → X.derivationMatrixDetDef_15 Φ' v μ) → ∀ η > (0 : ℝ),
    ∃ Φ₁, X.AuxNs2493 Φ₁ ∧ Φ ⊆ Φ₁ ∧ ∀ Φ', X.AuxNs2493 Φ' → Φ₁ ⊆ Φ' → X.aux_sym_10069 Φ' (X.aux_sym_7139 v) ≤ X.aux_sym_10069 Φ₁ (X.aux_sym_7139 v) + η

def derivationMatrixFinsetDef : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮) (Φ S : Finset X.K) (r m : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.AuxNs2493 Φ → X.AuxNs670 v → ∃ (Φ' : Finset X.K) (c : (Fin r → X.K) → Matrix (Fin r) (Fin r) X.K),
    X.AuxNs2493 Φ' ∧ Φ ⊆ Φ' ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.aux_sym_9047 i w (f k)) ∧
      c f * (Matrix.of fun a k => v a (f k) / f k) = 1 ∧ ∀ x ∈ S, aux_sym_5179 w (𝒮.𝔸.val i (X.ι x)) ≤ 1 →
        ∀ a : Fin m → Fin r, aux_sym_5179 w (𝒮.𝔸.val i (X.ι (aux_sym_133 (fun j => ∑ b, c f (a j) b • v b) x))) *
          aux_sym_219 (aux_sym_195 w) (aux_sym_6674 X Φ (derivationDef_54 X v) i w) ^ 2 ^ m ≤ aux_sym_219 (aux_sym_195 w) (aux_sym_6674 X Φ' (derivationDef_54 X v) i w) ^ 2 ^ m

def auxDef_2045 : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮) (n : ℕ) (t : Fin n → X.K), (∀ j, t j ≠ 0) → ∃ H : ℝ,
  ∀ (Φ : Finset X.K) (r k m : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (lam : ℝ) (y : (Fin n → Fin k) → 𝒮.𝔸.L),
    X.AuxNs2493 Φ → X.AuxNs670 v → (∀ Φ', X.AuxNs2493 Φ' → Φ ⊆ Φ' → X.derivationMatrixDetDef_15 Φ' v (-lam)) →
    (∀ᶠ i in 𝒮.U, ∀ w b, aux_sym_5179 w (𝒮.𝔸.val i (y b)) ≤ bound 𝒮 (-k) i w) →
    (∀ j < m, ∀ a : Fin j → Fin r, ∑ b, y b * X.ι (aux_sym_133 (v ∘ a) (aux_decl_196 t b)) = 0) →
    (∃ a : Fin m → Fin r, ∑ b, y b * X.ι (aux_sym_133 (v ∘ a) (aux_decl_196 t b)) ≠ 0) → m * lam ≤ k * H

def auxDef_2877 : Prop := intermediateFieldDerivationSumDef_2 → derivationSubmoduleDef_4
def auxDef_6779 : Prop := intermediateFieldDerivationSumDef_2 → derivationDef_33
def auxDef_4901 : Prop := AuxNs1781 → aux_decl_646 → derivationMvpolyAevalDef_9 → sumDef_136
def auxDef_12893 : Prop := AuxNs1781 → AuxNs1230 → derivationSubmoduleTendstoDef → AuxNs4503 → AuxNs2099
def auxDef_12645 : Prop := AuxNs1781 → AuxNs1230 → derivationSubmoduleTendstoDef → derivationMatrixFinsetDef
def auxDef_5865 : Prop := AuxNs1781 → AuxNs1230 → derivationSubmoduleTendstoDef → AuxNs4503 → auxDef_14247 → AuxNs2099 → derivationMatrixFinsetDef →
  auxDef_2045
def auxDef_10507 : Prop := derivationSubmoduleDef_4 → derivationSubmoduleFinsetDef_3 → AuxNs192 → derivationDef_33 →
  sumDef_136 → auxDef_2045 → auxDef_3850

theorem of_sum_lem_45 (values : AuxNs1781) (aux_sym_6661 : aux_decl_646) (expansion : intermediateFieldDerivationSumDef_2)
    (aux_sym_7738 : AuxNs1230) (aux_sym_4871 : derivationSubmoduleTendstoDef) (sum : AuxNs4503) (span : derivationSubmoduleFinsetDef_3) (leading : auxDef_14247)
    (wronskian : AuxNs192) (degree : derivationMvpolyAevalDef_9) (commuting : auxDef_2877)
    (independent : auxDef_6779) (small : auxDef_4901) (stationary : auxDef_12893)
    (aux_sym_889 : auxDef_12645) (order : auxDef_5865) (aux_sym_10276 : auxDef_10507) : auxDef_3850 :=
  aux_sym_10276 (commuting expansion) span wronskian (independent expansion) (small values aux_sym_6661 degree)
    (order values aux_sym_7738 aux_sym_4871 sum leading (stationary values aux_sym_7738 aux_sym_4871 sum) (aux_sym_889 values aux_sym_7738 aux_sym_4871))

end aux_sym_5167.V.aux_sym_6479.AuxNs5464

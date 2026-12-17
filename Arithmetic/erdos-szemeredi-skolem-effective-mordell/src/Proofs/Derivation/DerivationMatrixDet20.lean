module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace24
public import Proofs.Derivation.DerivationMatrixDet9

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.aux_sym_66
open Module aux_sym_4157 Filter aux_sym_5167.V.aux_sym_6479.AuxNs370

def aux_sym_6674 {𝒮 : AuxNs1802} (X : AuxNs1544 𝒮) {κ : Type} (Φ : Finset X.K) (m : X.K → κ → 𝒮.𝔸.L) (i : ℕ) (w : Option Nat.Primes) :
    Φ → κ → ℚ := fun f a => by classical exact if X.aux_sym_9047 i w f then 𝒮.𝔸.val i (m f a) else 0

def aux_sym_195 (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime := ⟨q.2⟩; Rat.AbsoluteValue.padic q

def derivationDef_54 {𝒮 : AuxNs1802} (X : AuxNs1544 𝒮) {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → 𝒮.𝔸.L :=
  fun a => X.ι (v a f / f)

def aux_sym_311 {𝒮 : AuxNs1802} (X : AuxNs1544 𝒮) {κ : Type} (v : κ → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v

def auxDef_13294 {𝒮 : AuxNs1802} (X : AuxNs1544 𝒮) {κ : Type} [Fintype κ] [DecidableEq κ] (Φ : Finset X.K)
    (v : κ → Derivation ℚ X.K X.K) (i : ℕ) : ℝ := ∑ᶠ w, Real.log (aux_sym_219 (aux_sym_195 w) (aux_sym_6674 X Φ (derivationDef_54 X v) i w))

def bound (𝒮 : AuxNs1802) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : ℝ := w.elim (Real.exp (-μ * 𝒮.J i)) fun _ => 1

def derivationFinsetSumDef_2 {𝒮 : AuxNs1802} (X : AuxNs1544 𝒮) {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) :
    Prop := ∃ θ : Fin r → 𝒮.𝔸.L, θ ≠ 0 ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ (f : Fin r → X.K) (c : Fin r → ℚ),
  (∀ k, f k ∈ Φ ∧ X.aux_sym_9047 i w (f k) ∧ aux_sym_5179 w (c k) ≤ bound 𝒮 μ i w) ∧ aux_sym_7846 v f ≠ 0 ∧
    ∀ a, 𝒮.𝔸.val i (θ a) = ∑ k, c k * 𝒮.𝔸.val i (X.aux_sym_7139 v (f k) a)

def AuxNs6074 : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.AuxNs2493 Φ → X.AuxNs670 v → ∀ ε > (0 : ℝ), derivationFinsetSumDef_2 X Φ v μ ∨ X.derivationMatrixDetDef_15 Φ v (μ + ε)

def derivationFinsetDef_4 : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.AuxNs2493 Φ → X.derivationSubmoduleDef_10 v → derivationFinsetSumDef_2 X Φ v μ →
    ∃ (X' : AuxNs1544 𝒮) (Φ' : Finset X'.K) (r' : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K),
      r' < r ∧ X'.AuxNs2493 Φ' ∧ X'.derivationSubmoduleDef_10 v' ∧ X.aux_sym_5624 Φ v + min μ (r * μ) ≤ X'.aux_sym_5624 Φ' v'

def AuxNs1230 : Prop := (∀ w x, aux_sym_195 w x = aux_sym_5179 w x) ∧ (∀ q, IsNonarchimedean (aux_sym_195 (some q))) ∧
  ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (aux_sym_5179 w x)).Finite ∧ ∑ᶠ w, Real.log (aux_sym_5179 w x) = 0 ∧
    ∑ᶠ w, |Real.log (aux_sym_5179 w x)| ≤ 2 * ht x

def derivationSubmoduleTendstoDef : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮) (Φ : Finset X.K) (κ : Type) [Fintype κ] [DecidableEq κ]
  (u : κ → Derivation ℚ X.K X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.AuxNs2493 Φ → aux_sym_311 X u → X.AuxNs670 v →
  Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range v) →
    (∀ᶠ i in 𝒮.U, (∀ w, 0 < aux_sym_219 (aux_sym_195 w) (aux_sym_6674 X Φ (derivationDef_54 X u) i w)) ∧
      (Function.support fun w => Real.log (aux_sym_219 (aux_sym_195 w) (aux_sym_6674 X Φ (derivationDef_54 X u) i w))).Finite) ∧
    Tendsto (fun i => auxDef_13294 X Φ u i / 𝒮.J i) 𝒮.U (nhds (X.aux_sym_10069 Φ (X.aux_sym_7139 v)))

def AuxNs4503 : Prop := ∀ (𝒮 : AuxNs1802) (a a' : ℕ → Option Nat.Primes → ℝ) (x x' μ N : ℝ) (n : ℕ) (y : 𝒮.𝔸.L), y ≠ 0 →
  (∀ᶠ i in 𝒮.U, (Function.support fun w => Real.log (a i w)).Finite ∧
    (Function.support fun w => Real.log (a' i w)).Finite ∧ ∀ w, 0 < a i w ∧ 0 < a' i w ∧
      aux_sym_5179 w (𝒮.𝔸.val i y) * a i w ≤ aux_decl_754 (aux_sym_195 w) N * bound 𝒮 μ i w ^ n * a' i w) →
  Tendsto (fun i => (∑ᶠ w, Real.log (a i w)) / 𝒮.J i) 𝒮.U (nhds x) →
  Tendsto (fun i => (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i) 𝒮.U (nhds x') → x + n * μ ≤ x'

structure derivation_submodule_aux {𝒮 : AuxNs1802} (X X' : AuxNs1544 𝒮) (j : X.K →+* X'.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (W : Submodule X'.K (Derivation ℚ X'.K X'.K)) : Prop where
  comp : ∀ x, X'.ι (j x) = X.ι x
  mem_iff : ∀ u, u ∈ W ↔ (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (j x) = ∑ a, c a * j (v a x)

def auxDef_78 : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮) (τ : Type) [Fintype τ] (y : τ → 𝒮.𝔸.L),
  ∃ (X' : AuxNs1544 𝒮) (j : X.K →+* X'.K) (g : τ → X'.K), (∀ x, X'.ι (j x) = X.ι x) ∧ (∀ t, X'.ι (g t) = y t) ∧
    ∀ u : Derivation ℚ X'.K X'.K, (∀ x, u (j x) = 0) → (∀ t, u (g t) = 0) → u = 0

def AuxNs1158 : Prop := ∀ (𝒮 : AuxNs1802) (X X' : AuxNs1544 𝒮) (j : X.K →+* X'.K) (r : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K), (∀ x, X'.ι (j x) = X.ι x) → X.AuxNs670 v → ∃ W, derivation_submodule_aux X X' j v W ∧
    (∀ c : Fin r → X'.K, ∃ u ∈ W, ∀ x, u (j x) = ∑ a, c a * j (v a x)) ∧ (X.derivationSubmoduleDef_10 v → derivationSubmoduleDef W)

def derivationFinsetDef_9 : Prop := ∀ (𝒮 : AuxNs1802) (X X' : AuxNs1544 𝒮) (j : X.K →+* X'.K) (Φ : Finset X.K) (Φ' : Finset X'.K)
  (r r' : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (v' : Fin r' → Derivation ℚ X'.K X'.K), X.AuxNs2493 Φ → X'.AuxNs2493 Φ' →
  (∀ f ∈ Φ, j f ∈ Φ') → X.AuxNs670 v → X'.AuxNs670 v' → derivation_submodule_aux X X' j v (Submodule.span X'.K (Set.range v')) →
    X.aux_sym_5624 Φ v ≤ X'.aux_sym_5624 Φ' v'

def derivationFinsetDef_10 : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮) (Φ : Finset X.K) (n r c r' : ℕ) (f₀ g₀ : Fin n → X.K)
  (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K) (v : Fin r' → Derivation ℚ X.K X.K) (t : 𝒮.𝔸.L) (μ : ℝ)
  (𝒯 : Finset ((Fin n → X.K) × (Fin n → X.K))), X.AuxNs2493 Φ → aux_sym_311 X b → X.AuxNs670 v → t ≠ 0 →
  Submodule.span X.K (Set.range b) = Submodule.span X.K (Set.range v) → derivationSubmoduleDef (Submodule.span X.K (Set.range b)) →
  (∀ x, aux_sym_6468 f₀ g₀ (b (.inl x)) = 0) → aux_sym_6468 f₀ g₀ (b (.inr ())) ≠ 0 →
  (∀ a x, aux_sym_6468 f₀ g₀ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) →
  (Matrix.of fun a a' => aux_sym_6468 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0 →
  (∀ p ∈ 𝒯, (∀ x, aux_sym_6468 p.1 p.2 (b x) = aux_sym_6468 f₀ g₀ (b x)) ∧ ∀ k l,
    (p.2 k / p.2 l = 0 ∨ p.2 k / p.2 l ∈ Φ) ∧ (1 + p.2 k / p.2 l = 0 ∨ 1 + p.2 k / p.2 l ∈ Φ)) →
  (∀ᶠ i in 𝒮.U, ∀ w, ∃ p ∈ 𝒯, ∀ k, p.1 k ∈ Φ ∧ X.aux_sym_9047 i w (p.1 k) ∧
    aux_sym_5179 w (𝒮.𝔸.val i (t * X.ι (p.2 k))) ≤ bound 𝒮 μ i w) →
  2 * X.aux_sym_10069 Φ (X.aux_sym_7139 fun a => b (.inl (.inl a))) + (c + 2) * μ ≤ 2 * X.aux_sym_10069 Φ (X.aux_sym_7139 v)

def auxDef_4206 : Prop := AuxNs1781 → AuxNs1230 → intermediateFieldDerivationSumDef_2 → derivationSubmoduleTendstoDef
def auxDef_13678 : Prop := AuxNs1781 → AuxNs1230 → AuxNs4503
def auxDef_2532 : Prop := auxDef_8798 → auxDef_78
def AuxNs1494 : Prop := auxDef_12438 → intermediateFieldDerivationSumDef_2 → AuxNs1158
def auxDef_14076 : Prop := AuxNs1781 → auxDef_8798 → intermediateFieldDerivationSumDef_2 → AuxNs1158 → derivationSubmoduleTendstoDef → AuxNs4503 →
  sumDef_106 → derivationFinsetDef_9
def AuxNs6041 : Prop := AuxNs1781 → AuxNs1230 → derivationSubmoduleTendstoDef → AuxNs4503 → matrixDetSumDef_2 → matrixDetSumDef_5 →
  derivationDef_72 → derivationFinsetDef_10
def auxDef_7139 : Prop := derivationFinsetDef_9 → derivationFinsetDef_5
def AuxNs6576 : Prop := AuxNs1781 → aux_decl_646 → AuxNs1230 → derivationSubmoduleTendstoDef → matrixDetCardDef_4 → AuxNs6074
def auxDef_12328 : Prop := AuxNs1781 → auxDef_78 → AuxNs1158 → derivationMatrixDetDef_6 → derivationFinsetDef_9 →
  derivationFinsetDef_10 → derivationFinsetDef_4
def auxDef_7134 : Prop :=
  auxDef_8798 → AuxNs6074 → derivationFinsetDef_5 → derivationFinsetDef_4 → auxDef_3850 → AuxNs3730 → finsetDef_74

theorem aux_lem_10813 (values : AuxNs1781) (aux_sym_6661 : aux_decl_646) (expansion : intermediateFieldDerivationSumDef_2) (dual : auxDef_12438)
    (aux_sym_8886 : auxDef_8798) (aux_sym_10276 : auxDef_3850) (space : AuxNs3730) (aux_sym_7738 : AuxNs1230) (pivot : matrixDetDef_7)
    (aux_sym_5639 : AuxNs3951) (transfer : AuxNs1533) (lattice : matrixDetDef_34) (short : auxDef_7444)
    (bracket : derivationDef_72) (aux_sym_2690 : auxDef_5653) (limit : auxDef_4206) (sum : auxDef_13678)
    (adjoin : auxDef_2532) (aux_sym_8957 : AuxNs1494) (aux_sym_5624 : auxDef_14076) (aux_sym_5421 : AuxNs6041)
    (mono : auxDef_7139) (dichotomy : AuxNs6576) (step : auxDef_12328) (free : auxDef_7134) : finsetDef_74 :=
  let aux_sym_4871 := limit values aux_sym_7738 expansion
  let aux_sym_6938 := aux_sym_5624 values aux_sym_8886 expansion (aux_sym_8957 dual expansion) aux_sym_4871 (sum values aux_sym_7738) (aux_sym_5639 pivot).2.2
  free aux_sym_8886 (dichotomy values aux_sym_6661 aux_sym_7738 aux_sym_4871 (short transfer lattice)) (mono aux_sym_6938)
    (step values (adjoin aux_sym_8886) (aux_sym_8957 dual expansion) (aux_sym_2690 bracket) aux_sym_6938
      (aux_sym_5421 values aux_sym_7738 aux_sym_4871 (sum values aux_sym_7738) (aux_sym_5639 pivot).1 (aux_sym_5639 pivot).2.1 bracket)) aux_sym_10276 space

end aux_sym_5167.V.aux_sym_6479.aux_sym_66

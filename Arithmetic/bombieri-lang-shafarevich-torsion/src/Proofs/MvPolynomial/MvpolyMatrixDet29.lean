module
public import Proofs.MvPolynomial.MvpolyMatrixDetDefs6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.One aux_sym_5167.V.AuxNs272
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open Fintype (card)

def auxDef_12751 (N s' W : ℕ) : ℕ := 8 * (N + 1) ^ 2 * (auxDef_6097 N s' W + 1)

def auxDef_1545 (N g W D l' : ℕ) : ℕ :=
  100 * (auxDef_14122 N W D l' + auxDef_621 N g + 3) * (N + 1) ^ 2 * (auxDef_621 N g + g + 2)

def auxDef_8137 (a g : ℕ) : ℕ := (a + g + 2) ^ (5 * a + 50)

def aux_sym_2469 {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : AuxNs455 σ r) (ε : Fin s ≃ σ) (W D l' : ℕ)
    (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set ℚ :=
  let z := aux_sym_5042 ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = aux_sym_2944 z k) ∨ y = aeval x (aux_sym_343 fun i => subst 𝓛.c (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else aux_sym_636 𝓛.c (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : AuxStruct121 σ s 𝓛.s r, κ.AuxNs315 z W ∧ (y = κ.aux_sym_363 z ∨ (∃ i, y = κ.auxDef_116 z i) ∨
      y = (κ.aux_sym_5421 z D W l').1 / (κ.aux_sym_5421 z D W l').2.1 ∨ ∃ i, y = (κ.aux_sym_201 z i).1 / (κ.aux_sym_201 z i).2.1))}

def mvpolyDef_219 {σ : Type} {r : ℕ} (𝓛 : AuxNs455 σ r) (γ' : Type) :
    σ ⊕ Fin r → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ
  | .inl l => rename (Sum.map Sum.inl Sum.inl) (𝓛.R l)
  | .inr i => rename (Sum.map Sum.inl id) (𝓛.ρ i)

def AuxNs3499 : Prop := AuxNs3435 → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' g D W l' : ℕ)
  (𝓛 : AuxNs455 σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ) (x : σ ⊕ Fin r → ℚ) V A (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.AuxNs32 g → 𝓛.aux_sym_6738 x V A → r' ≤ card σ →
  (∀ b l, AuxNs6360 g (Sum.elim c' x) (ν b l)) →
  let P := aux_sym_2469 𝓛 ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ auxDef_12751 (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, AuxNs6360 (auxDef_1545 (card σ + r) g W D l') (Sum.elim (Sum.elim 𝓛.c c') x) y

def finsetDef_250 : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : AuxNs455 σ r) (c' : γ' → ℚ)
  (x : σ ⊕ Fin r → ℚ) V A, 𝓛.AuxNs32 g → 𝓛.aux_sym_6738 x V A → (∀ i, aux_sym_388 g (mvpolyDef_219 𝓛 γ' i)) ∧
    mvpolyFinsetAevalDef_14 (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => subst (Sum.elim 𝓛.c c') (mvpolyDef_219 𝓛 γ' i)) x

def mvpolyMatrixIdealDef_13 : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : AuxNs455 σ r) (𝒩 : AuxNs5963 σ s 𝓛.s r r' Φ ψ) (𝓜 : AuxNs400 γ 𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → ℚ) (aux_sym_9735 : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), mvpolyPolyIdealDef_4 𝓜 I → q ∘ co = x →
  MvpolyMatrixDetStruct 𝓛 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, aux_sym_388 e (num f) ∧ aux_sym_388 e (den f) ∧ aux_sym_636 (Sum.elim 𝓛.c c') x (den f) ≠ 0 ∧
    aux_sym_636 (Sum.elim 𝓛.c c') x (den f) * q (sym f) = aux_sym_636 (Sum.elim 𝓛.c c') x (num f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), AuxNs1139 I c → aux_decl_954 𝓜 c T Θ v →
    (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (aux_sym_636 (c ∘ aux_sym_9735) (v ∘ co) (den f)) ∧
      v (sym f) * aux_sym_636 (c ∘ aux_sym_9735) (v ∘ co) (den f) = aux_sym_636 (c ∘ aux_sym_9735) (v ∘ co) (num f)) →
    (∀ h, aux_sym_388 (2 * (auxDef_4920 (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      aux_sym_636 (Sum.elim 𝓛.c c') x h = 0 → aux_sym_636 (c ∘ aux_sym_9735) (v ∘ co) h = 0) →
    𝒩.AuxNs2627 𝓛 δ D W l' (c ∘ aux_sym_9735 ∘ Sum.inl) T v

def auxDef_5425 : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + auxDef_12751 N s' W ≤ auxDef_8137 a g ∧ auxDef_1545 N g W D l' ≤ auxDef_8137 a g ∧
    2 * (auxDef_4920 N g W D l' + 1) * (auxDef_12751 N s' W * auxDef_1545 N g W D l' + 1) ≤ auxDef_8137 a g ∧
    auxDef_6097 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ auxDef_8137 a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤ auxDef_8137 a g ∧
    auxDef_8137 a g ≤ aux_sym_6031 a g

def AuxNs4448 : Prop := AuxNs2603 → AuxNs2748 → AuxNs4422 → AuxNs4064 → AuxNs1189 →
  AuxNs3499
def AuxNs6539 : Prop := AuxNs3435 → AuxNs5663 → AuxNs4281 → AuxNs6038 → AuxNs658 → AuxNs4422 →
  mvpolyMatrixIdealDef_13
def auxDef_13915 : Prop := finsetDef_250 → AuxNs3499 → AuxNs5567 → AuxNs1189 → mvpolyMatrixIdealDef_13 → auxDef_5425 →
  auxDef_1115

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207

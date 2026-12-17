import Proofs.General.AuxLemmas149
import Proofs.NumberField.NumberFieldPlaceMvpoly11

noncomputable section
namespace aux_sym_5167.AuxNs108.AuxNs400
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.One aux_sym_5167.V.AuxNs272
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open Fintype (card)
open aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207

def AuxNs2603 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : AuxNs455 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F}
  (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.AuxNs32 g → aux_sym_6738 𝓛 c₀ x V A →
  ∀ l, (∀ i, AuxNs6360 (auxDef_621 (card σ + r) g) (Sum.elim c₀ x) (V i l)) ∧
    ∀ k, AuxNs6360 (auxDef_621 (card σ + r) g) (Sum.elim c₀ x) (A k l)

def AuxNs5567 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ) {F : Type} [Field F]
  (A : Matrix (Fin s') σ F)
  (ν : Matrix (Fin r') σ F), (∀ z : σ → F, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def AuxNs3376 : Prop := AuxNs3435 → AuxNs1834 → AuxNs2603

structure MvpolyMatrixDetStruct {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : AuxNs455 σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F)
    (𝒩 : AuxNs5963 σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) : Prop where
  size : 𝓛.AuxNs32 g
  degree : ∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : aux_sym_6738 𝓛 c₀ x V A
  normal : ∀ b, auxDef_10386 𝓛 c₀ x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = aux_sym_5042 𝒩.ε x V A ν
  named : ∀ k φ, aux_sym_2944 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (aux_sym_343 fun i => subst c₀ (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
    else aux_sym_636 c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det
  span : ∃ p, q (nm p) = (Matrix.of fun i j => Sum.elim ((aux_sym_5042 𝒩.ε x V A ν).A (.inl i))
    ((aux_sym_5042 𝒩.ε x V A ν).ν (.inl i)) (𝒩.span j)).det
  fld_2520 : ∀ f, (𝒩.aux_sym_7565 f).auxDef_3529 W
  aux_sym_4365 : ∀ f, (∃ p, q (nm p) = (𝒩.aux_sym_7565 f).aux_sym_363 (aux_sym_5042 𝒩.ε x V A ν)) ∧
    ∀ i, ∃ p, q (nm p) = (𝒩.aux_sym_7565 f).auxDef_116 (aux_sym_5042 𝒩.ε x V A ν) i
  classes : ∀ f, (𝒩.classes.β f).1 ∈ Set.range nm ∧ ∀ i μ, 𝒩.classes.z f i = some μ → μ.1 ∈ Set.range nm
  aux_sym_8965 : ∀ f, AuxNs352 q (𝒩.aux_sym_7565 f).real (some (𝒩.classes.β f))
      ((𝒩.aux_sym_7565 f).aux_sym_5421 (aux_sym_5042 𝒩.ε x V A ν) D W l') ∧
    ∀ i, AuxNs352 q (𝒩.aux_sym_7565 f).real (𝒩.classes.z f i) ((𝒩.aux_sym_7565 f).aux_sym_201 (aux_sym_5042 𝒩.ε x V A ν) i)

def AuxNs4281 : Prop := AuxNs3435 → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : AuxNs455 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : AuxNs5963 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S) (v : Φ → S),
  MvpolyMatrixDetStruct 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  mvpolyAevalDef_59 (auxDef_4920 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  (∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  (∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, aux_sym_636 c z.x (𝓛.ρ i) = 0 ∧ (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) ∧
    IsUnit (eval z.x (aux_sym_343 fun i => subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, aux_sym_636 c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else aux_sym_636 c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det

def AuxNs6038 : Prop := AuxNs3435 → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : AuxNs455 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : AuxNs5963 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  MvpolyMatrixDetStruct 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  mvpolyAevalDef_59 (auxDef_4920 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l, aux_sym_636 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧ (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, aux_sym_636 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det

def AuxNs658 : Prop := AuxNs3435 → AuxNs4422 → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : AuxNs455 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : AuxNs5963 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  MvpolyMatrixDetStruct 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  mvpolyAevalDef_59 (auxDef_4920 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.aux_sym_7565 f).AuxNs315 z W ∧ AuxNs352 v (𝒩.aux_sym_7565 f).real (some (𝒩.classes.β f)) ((𝒩.aux_sym_7565 f).aux_sym_5421 z D W l') ∧
    ∀ i, AuxNs352 v (𝒩.aux_sym_7565 f).real (𝒩.classes.z f i) ((𝒩.aux_sym_7565 f).aux_sym_201 z i)

def aux_sym_2469 {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : AuxNs455 σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (W D l' : ℕ)
    (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set F :=
  let z := aux_sym_5042 ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = aux_sym_2944 z k) ∨ y = aeval x (aux_sym_343 fun i => subst c₀ (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else aux_sym_636 c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : AuxStruct121 σ s 𝓛.s r, κ.AuxNs315 z W ∧ (y = κ.aux_sym_363 z ∨ (∃ i, y = κ.auxDef_116 z i) ∨
      y = (κ.aux_sym_5421 z D W l').1 / (κ.aux_sym_5421 z D W l').2.1 ∨ ∃ i, y = (κ.aux_sym_201 z i).1 / (κ.aux_sym_201 z i).2.1))}

def AuxNs3499 : Prop := AuxNs3435 → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' g D W l' : ℕ)
  (𝓛 : AuxNs455 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (ε : Fin s ≃ σ) (c' : γ' → F) (x : σ ⊕ Fin r → F) V A (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.AuxNs32 g → aux_sym_6738 𝓛 c₀ x V A → r' ≤ card σ →
  (∀ b l, AuxNs6360 g (Sum.elim c' x) (ν b l)) →
  let P := aux_sym_2469 𝓛 c₀ ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ auxDef_12751 (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, AuxNs6360 (auxDef_1545 (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y

def finsetDef_250 : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : AuxNs455 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (c' : γ' → F)
  (x : σ ⊕ Fin r → F) V A, 𝓛.AuxNs32 g → aux_sym_6738 𝓛 c₀ x V A → (∀ i, aux_sym_388 g (mvpolyDef_219 𝓛 γ' i)) ∧
    mvpolyFinsetAevalDef_14 (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => subst (Sum.elim c₀ c') (mvpolyDef_219 𝓛 γ' i)) x

def mvpolyMatrixIdealDef_13 : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : AuxNs455 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : AuxNs5963 σ s 𝓛.s r r' Φ ψ) (𝓜 : AuxNs400 γ 𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → F) (aux_sym_9735 : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), mvpolyPolyIdealDef_4 𝓜 I → q ∘ co = x →
  MvpolyMatrixDetStruct 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, aux_sym_388 e (num f) ∧ aux_sym_388 e (den f) ∧ aux_sym_636 (Sum.elim c₀ c') x (den f) ≠ 0 ∧
    aux_sym_636 (Sum.elim c₀ c') x (den f) * q (sym f) = aux_sym_636 (Sum.elim c₀ c') x (num f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), AuxNs1139 I c → aux_decl_954 𝓜 c T Θ v →
    (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (aux_sym_636 (c ∘ aux_sym_9735) (v ∘ co) (den f)) ∧
      v (sym f) * aux_sym_636 (c ∘ aux_sym_9735) (v ∘ co) (den f) = aux_sym_636 (c ∘ aux_sym_9735) (v ∘ co) (num f)) →
    (∀ h, aux_sym_388 (2 * (auxDef_4920 (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      aux_sym_636 (Sum.elim c₀ c') x h = 0 → aux_sym_636 (c ∘ aux_sym_9735) (v ∘ co) h = 0) →
    𝒩.AuxNs2627 𝓛 δ D W l' (c ∘ aux_sym_9735 ∘ Sum.inl) T v

def AuxNs4448 : Prop := AuxNs2603 → AuxNs2748 → AuxNs4422 → AuxNs4064 → AuxNs1189 →
  AuxNs3499

def AuxNs6539 : Prop := AuxNs3435 → AuxNs5663 → AuxNs4281 → AuxNs6038 → AuxNs658 → AuxNs4422 →
  mvpolyMatrixIdealDef_13

def AuxNs5461 : Prop := finsetDef_250 → AuxNs3499 → AuxNs5567 → AuxNs1189 → mvpolyMatrixIdealDef_13 → AuxNs6678 →
  auxDef_1115

end aux_sym_5167.AuxNs108.AuxNs400

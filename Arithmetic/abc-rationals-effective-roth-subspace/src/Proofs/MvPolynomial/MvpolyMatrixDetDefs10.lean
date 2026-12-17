import Proofs.MvPolynomial.MvpolyMatrixDet176

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs207
open aux_sym_5167 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_9190.AuxNs896 aux_sym_9190.AuxNs4048
open Fintype (card)

structure MvpolyMatrixDetStruct {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : AuxNs455 σ r)
    (𝒩 : AuxNs5963 σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ)
    (nm : Ξ → Φ) : Prop where
  size : 𝓛.AuxNs32 g
  degree : ∀ i, (AuxNs3157.AuxNs47.subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : 𝓛.aux_sym_6738 x V A
  normal : ∀ b, 𝓛.auxDef_10386 x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = aux_sym_5042 𝒩.ε x V A ν
  named : ∀ k φ, aux_sym_2944 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (aux_sym_343 fun i => AuxNs3157.AuxNs47.subst 𝓛.c (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j =>
    if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0) else aux_sym_416 𝓛.c (x ∘ .inl)
    (pderiv (.inr j) (𝓛.R i))).det
  span : ∃ p, q (nm p) = (Matrix.of fun i j => Sum.elim ((aux_sym_5042 𝒩.ε x V A ν).A (.inl i))
    ((aux_sym_5042 𝒩.ε x V A ν).ν (.inl i)) (𝒩.span j)).det
  fld_2520 : ∀ f, (𝒩.aux_sym_7565 f).auxDef_3529 W
  aux_sym_4365 : ∀ f, (∃ p, q (nm p) = (𝒩.aux_sym_7565 f).aux_sym_363 (aux_sym_5042 𝒩.ε x V A ν)) ∧
    ∀ i, ∃ p, q (nm p) = (𝒩.aux_sym_7565 f).auxDef_116 (aux_sym_5042 𝒩.ε x V A ν) i
  classes : ∀ f, (𝒩.classes.β f).1 ∈ Set.range nm ∧ ∀ i μ, 𝒩.classes.z f i = some μ →
      μ.1 ∈ Set.range nm
  aux_sym_8965 : ∀ f, AuxNs352 q (𝒩.aux_sym_7565 f).real (some (𝒩.classes.β f))
      ((𝒩.aux_sym_7565 f).aux_sym_5421 (aux_sym_5042 𝒩.ε x V A ν) D W l') ∧
    ∀ i, AuxNs352 q (𝒩.aux_sym_7565 f).real (𝒩.classes.z f i)
        ((𝒩.aux_sym_7565 f).aux_sym_201 (aux_sym_5042 𝒩.ε x V A ν) i)

def AuxNs4281 : Prop := AuxNs3435 →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : AuxNs455 σ r) (𝒩 : AuxNs5963 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
  (v : Φ → S),
  MvpolyMatrixDetStruct 𝓛 𝒩 δ g W D l' x V A ν q nm →
  mvpolyAevalDef_59 (auxDef_4920 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  (∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  (∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, aux_sym_416 c z.x (𝓛.ρ i) = 0 ∧ (AuxNs3157.AuxNs47.subst c (𝓛.ρ i)).totalDegree ≤
        2 ^ δ) ∧
    IsUnit (eval z.x (aux_sym_343 fun i => AuxNs3157.AuxNs47.subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, aux_sym_416 c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else aux_sym_416 c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det

def AuxNs6038 : Prop := AuxNs3435 → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : AuxNs455 σ r) (𝒩 : AuxNs5963 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  MvpolyMatrixDetStruct 𝓛 𝒩 δ g W D l' x V A ν q nm →
  mvpolyAevalDef_59 (auxDef_4920 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      aux_sym_416 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
    (∀ a, tangent (z.V · a)) ∧ (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧
      (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l,
          aux_sym_416 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a)
              = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det

def AuxNs658 : Prop := AuxNs3435 → AuxNs4422 →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : AuxNs455 σ r) (𝒩 : AuxNs5963 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  MvpolyMatrixDetStruct 𝓛 𝒩 δ g W D l' x V A ν q nm →
  mvpolyAevalDef_59 (auxDef_4920 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.aux_sym_7565 f).AuxNs315 z W ∧ AuxNs352 v (𝒩.aux_sym_7565 f).real (some (𝒩.classes.β f))
    ((𝒩.aux_sym_7565 f).aux_sym_5421 z D W l') ∧ ∀ i, AuxNs352 v (𝒩.aux_sym_7565 f).real (𝒩.classes.z f i)
        ((𝒩.aux_sym_7565 f).aux_sym_201 z i)

end aux_sym_4781.aux_sym_9190.AuxNs207

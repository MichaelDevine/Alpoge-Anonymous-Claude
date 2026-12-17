module
public import Proofs.MvPolynomial.MvpolyAeval

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.One
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open Fintype (card)

def AuxNs2748 : Prop := AuxNs3435 → ∀ (g e : ℕ) (τ Ψ K : Type) [Fintype Ψ] [Field K] (w : τ → K)
  (q : Ψ → K) (P Q : MvPolynomial (τ ⊕ Ψ) ℤ), (∀ f, AuxNs6360 e w (q f)) → aux_sym_388 g P → aux_sym_388 g Q →
  aeval (Sum.elim w q) Q ≠ 0 →
    AuxNs6360 (2 * (g + 1) * (card Ψ * e + 1)) w (aeval (Sum.elim w q) P / aeval (Sum.elim w q) Q)

def AuxNs5663 : Prop := AuxNs3435 → ∀ (g e : ℕ) (τ Ψ K S : Type) [Fintype Ψ] [Field K] [CommRing S]
  (y : τ → K) (w : τ → S) (num den : Ψ → MvPolynomial τ ℤ) (q : Ψ → K) (q' : Ψ → S),
  (∀ f, aux_sym_388 e (num f) ∧ aux_sym_388 e (den f)) → (∀ f, aeval y (den f) ≠ 0 ∧ aeval y (den f) * q f = aeval y (num f)) →
  (∀ f, IsUnit (aeval w (den f)) ∧ aeval w (den f) * q' f = aeval w (num f)) →
  mvpolyAevalDef_59 (2 * (g + 1) * (card Ψ * e + 1)) y w → mvpolyAevalDef_59 g (Sum.elim y q) (Sum.elim w q')

def AuxNs1834 : Prop := AuxNs3435 → ∀ (g : ℕ) (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Field K] (w : τ → K)
  (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (y : ι → K), (∀ i j, aux_sym_388 g (M i j)) →
  (∀ i, aux_sym_388 g (b i)) → (∀ u : ι → K, (∀ i, ∑ j, aeval w (M i j) * u j = 0) → u = 0) →
  (∀ i, ∑ j, aeval w (M i j) * y j = aeval w (b i)) → ∀ j, AuxNs6360 ((card ι + 1) * (g + card ι + 1)) w (y j)

def AuxNs2603 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : AuxNs455 σ r)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ), 𝓛.AuxNs32 g → 𝓛.aux_sym_6738 x V A →
  ∀ l, (∀ i, AuxNs6360 (auxDef_621 (card σ + r) g) (Sum.elim 𝓛.c x) (V i l)) ∧
    ∀ k, AuxNs6360 (auxDef_621 (card σ + r) g) (Sum.elim 𝓛.c x) (A k l)

def AuxNs4422 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ) (κ : AuxStruct121 σ s s' r)
  (S S' : Type) [CommRing S] [CommRing S'] (f : S →+* S') (z : AuxNs4590 (σ ⊕ Fin r) s s' r' S),
  (∀ i, κ.auxDef_116 (z.map f) i = f (κ.auxDef_116 z i)) ∧ κ.aux_sym_363 (z.map f) = f (κ.aux_sym_363 z) ∧
    (∀ i, κ.aux_sym_201 (z.map f) i = Prod.map f (Prod.map f id) (κ.aux_sym_201 z i)) ∧
    κ.aux_sym_5421 (z.map f) D W l' = Prod.map f (Prod.map f id) (κ.aux_sym_5421 z D W l')

def AuxNs4064 : Prop := AuxNs3435 → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ)
  (κ : AuxStruct121 σ s s' r), s' ≤ card σ → κ.auxDef_3529 W →
  let z := mvpolyDef_43 (σ ⊕ Fin r) s s' r'
  let b := auxDef_14122 (card σ + r) W D l'
  (∀ i, aux_sym_388 b (κ.auxDef_116 z i)) ∧ aux_sym_388 b (κ.aux_sym_363 z) ∧
    (∀ i, aux_sym_388 b (κ.aux_sym_201 z i).1 ∧ aux_sym_388 b (κ.aux_sym_201 z i).2.1) ∧
    aux_sym_388 b (κ.aux_sym_5421 z D W l').1 ∧ aux_sym_388 b (κ.aux_sym_5421 z D W l').2.1

def AuxNs1189 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ),
  {κ : AuxStruct121 σ s s' r | κ.auxDef_3529 W}.Finite ∧
    Set.ncard {κ : AuxStruct121 σ s s' r | κ.auxDef_3529 W} ≤ auxDef_6097 (card σ + r) s' W

def AuxNs5567 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ) (A : Matrix (Fin s') σ ℚ)
  (ν : Matrix (Fin r') σ ℚ), (∀ z : σ → ℚ, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def AuxNs3376 : Prop := AuxNs3435 → AuxNs1834 → AuxNs2603

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207

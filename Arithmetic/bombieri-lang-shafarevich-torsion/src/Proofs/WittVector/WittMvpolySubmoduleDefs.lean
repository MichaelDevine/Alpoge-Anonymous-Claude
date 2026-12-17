import Proofs.WittVector.WittNumberFieldPlace3
import Proofs.WittVector.WittMvpolySubmodule31
import Proofs.MvPolynomial.MvpolySubmodulePrimeLe6
import Proofs.WittVector.WittMvpolySubmoduleMem10

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs793
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10058
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

structure AuxStruct29 (p : ℕ) [Fact p.Prime] (α β κ : Type) [Fintype α] [Fintype β] [Fintype κ] where
  n : ℕ
  N : ℕ
  k : ℕ
  H : ℕ
  len : ℕ
  t : ℕ
  c : ℕ
  k' : ℕ
  den : MvPolynomial α (AuxNs265 p)
  num : β → MvPolynomial α (AuxNs265 p)
  ρ : κ → MvPolynomial α (AuxNs265 p)
  u : ℕ → α
  τ : (α ⊕ β) ⊕ Bool → ℝ
  γ : ℕ → ℝ
  aux_sym_974 : 0 < n
  aux_sym_7896 : c = ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10
  fld_2196 : c ^ 3 ≤ k'
  mvpoly_fld_7 : den.totalDegree ≤ N
  num_le : ∀ l, (num l).totalDegree ≤ N
  fld_1432 : ∀ i, (ρ i).totalDegree ≤ N
  fld_854 : ∀ l, 0 ≤ τ l ∧ τ l ≤ t
  fld_988 : aux_sym_5221 p (aux_sym_7932 p) n (β := β) den ≠ 0
  T : AuxNs536 (aux_sym_7932 p) n (α ⊕ β) →ₗ[aux_sym_7932 p] AuxNs536 (aux_sym_7932 p) n (α ⊕ β)
  aux_sym_2474 : ∀ F A, T (pull p (aux_sym_7932 p) n .inl F * A) = pull p (aux_sym_7932 p) n .inl F * T A
  T_one : T 1 = aux_sym_5221 p (aux_sym_7932 p) n (β := β) den ^ n
  aux_sym_1176 : ∀ (ω : α ⊕ β → ℝ) (t₀ δ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ ω l ∧ ω l ≤ t₀) → A ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω δ →
    T A ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω (δ + t₀ * (n * N + N + 1 : ℕ))
  fld_2498 : ∀ (b : ℕ) A, 1 ≤ b → A ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 b → auxDef_2247 p (aux_sym_7932 p) n den num A →
    aux_sym_5221 p (aux_sym_7932 p) n (β := β) den ^ (n * (b - 1)) * T A ∈
      aux_sym_8787 p (aux_sym_7932 p) n b (rel p (aux_sym_7932 p) n den num) * submoduleDef_45 p _ (aux_sym_7932 p) 1 (b + n * N * b : ℕ)
  aux_sym_6574 : wittDef_12 p (aux_sym_7932 p) n
  aux_sym_10562 : aux_sym_5167.V.aux_sym_280.wittPrimeDef_11
  aux_sym_7162 : AuxNs4162

namespace AuxStruct29
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : AuxStruct29 p α β κ)

def coeffDef_34 : AuxNs536 (aux_sym_7932 p) D.n α := (wittMvpolyRingHomDef p (aux_sym_7932 p) (aux_sym_3790 p _ (aux_sym_7932 p)) D.den).coeff 0 ^ p ^ (D.n - 1)

abbrev Field : Type := FractionRing (AuxNs536 (aux_sym_7932 p) D.n α)

def aux_sym_10398 : aux_sym_3628 p α D.Field := fun a =>
  WittVector.map (algebraMap (AuxNs536 (aux_sym_7932 p) D.n α) D.Field) (aux_sym_3790 p (fun _ : α => D.n) (aux_sym_7932 p) a)

def wittDef_26 : WittVector p D.Field := Ring.inverse (wittMvpolyRingHomDef p (aux_sym_7932 p) D.aux_sym_10398 D.den)

def aux_sym_296 : aux_sym_3628 p (α ⊕ β) D.Field := Sum.elim D.aux_sym_10398 fun l => D.wittDef_26 * wittMvpolyRingHomDef p (aux_sym_7932 p) D.aux_sym_10398 (D.num l)

def algHomDef_22 : AuxNs536 (aux_sym_7932 p) D.n (α ⊕ β) →ₐ[aux_sym_7932 p] D.Field := ev (aux_sym_7932 p) _ D.aux_sym_296

def aux_decl_369 (b : ℝ) : Submodule (aux_sym_7932 p) D.Field := submoduleDef_114 p (aux_sym_7932 p) D.n (fun o : Option α => o.elim D.wittDef_26 D.aux_sym_10398) b

def aux_decl_31 : Submodule (aux_sym_7932 p) D.Field := submoduleDef_112 p (aux_sym_7932 p) D.n D.k fun i => wittMvpolyRingHomDef p (aux_sym_7932 p) D.aux_sym_10398 (D.ρ i)

def submodule_aux_3 (𝒞 : ℕ → Submodule (aux_sym_7932 p) D.Field) : Prop :=
  𝒞 0 = ⊥ ∧ (∀ a < D.len, 𝒞 (a + 1) ≤ D.aux_decl_369 D.k ∧ ∀ q ∈ 𝒞 (a + 1),
    ∃ P R : AuxNs536 (aux_sym_7932 p) D.n (α ⊕ β), P ∈ submoduleDef_45 p _ _ (D.τ ∘ .inl) (D.γ a) ∧ P ∈ submoduleDef_45 p _ _ 1 D.k ∧ R ∈ submoduleDef_45 p _ _ 1 D.k ∧
      q ∈ Submodule.span (aux_sym_7932 p) {D.algHomDef_22 P} * D.aux_decl_369 D.k ⊔ (𝒞 a ⊔ D.aux_decl_31) * D.aux_decl_369 D.k ∧
      D.algHomDef_22 (P - coeffDef_24 p (aux_sym_7932 p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.aux_decl_31) * D.aux_decl_369 D.k) ∧
  (1 : D.Field) ∈ (𝒞 D.len ⊔ D.aux_decl_31) * D.aux_decl_369 D.k

def aux_sym_359 : aux_sym_3628 p (Option (β ⊕ κ)) (AuxNs536 (aux_sym_7932 p) D.n ((α ⊕ β) ⊕ Bool)) := fun i =>
  eval₂ (WittVector.map C) (aux_sym_3790 p _ (aux_sym_7932 p)) (mvpolyOptionDef_24 D.den D.num D.ρ i)

def aux_sym_195 (j : ℕ) : (α ⊕ β) ⊕ Bool := if j % 3 = 1 then .inl (.inl (D.u (j / 3))) else .inr true

def aux_sym_10904 (j : ℕ) : ℕ := if j % 3 = 1 then D.H * (D.H + 2) ^ (j / 3) else D.c + 1

def bound (j : ℕ) : ℝ :=
  if j % 3 = 1 then ((D.H + 1) * (D.H + 2) ^ (j / 3) : ℕ) * D.γ (j / 3) + (D.t * (D.n * D.N + D.N + 1) : ℕ) else D.c

def aux_sym_8607 (j : ℕ) : Submodule (aux_sym_7932 p) (AuxNs536 (aux_sym_7932 p) D.n ((α ⊕ β) ⊕ Bool)) :=
  wittMvpolySubmoduleDef_24 p D.n D.k' (mvpolyOptionDef_24 D.den D.num D.ρ) D.aux_sym_195 D.aux_sym_10904 D.τ D.bound j

def submoduleDef_32 : Submodule (aux_sym_7932 p) (AuxNs536 (aux_sym_7932 p) D.n ((α ⊕ β) ⊕ Bool)) := aux_sym_8787 p (aux_sym_7932 p) D.n D.k' D.aux_sym_359

def aux_sym_8958 : AuxNs536 (aux_sym_7932 p) D.n α →ₐ[aux_sym_7932 p] AuxNs536 (aux_sym_7932 p) D.n ((α ⊕ β) ⊕ Bool) := pull p (aux_sym_7932 p) D.n fun a => .inl (.inl a)

def algHomDef_34 : AuxNs536 (aux_sym_7932 p) D.n (α ⊕ β) →ₐ[aux_sym_7932 p] AuxNs536 (aux_sym_7932 p) D.n ((α ⊕ β) ⊕ Bool) := pull p (aux_sym_7932 p) D.n .inl

def aux_decl_97 : ℕ := (D.N + 2) * (D.k + 1)

def aux_sym_9082 (a : ℕ) : ℕ := D.aux_decl_97 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.aux_decl_97 * (D.H + 2) ^ D.len

def auxDef_2926 : ℕ := 2 * D.aux_decl_97 * (D.H + 2) ^ (2 * D.len)

def auxDef_9520 : ℕ := D.n * D.auxDef_2926

def AuxNs4199 (𝒞 : ℕ → Submodule (aux_sym_7932 p) D.Field) (a : ℕ) : Prop :=
  ∀ y ∈ (𝒞 a ⊔ D.aux_decl_31) ^ ((D.H + 2) ^ a) * D.aux_decl_369 (D.aux_sym_9082 a), ∀ Q : AuxNs536 (aux_sym_7932 p) D.n α,
    algebraMap _ D.Field Q = algebraMap _ D.Field D.coeffDef_34 ^ D.auxDef_9520 * y →
    D.aux_sym_8958 Q ∈ (D.aux_sym_8607 (3 * a) ⊔ D.submoduleDef_32) * submoduleDef_45 p _ (aux_sym_7932 p) 1 (D.c ^ 2 : ℕ)

end AuxStruct29
end aux_sym_5167.AuxNs1036.AuxNs793

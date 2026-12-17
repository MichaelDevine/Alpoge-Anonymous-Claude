import Proofs.NumberField.NumberFieldMvpolyMatrix128
import Proofs.MvPolynomial.MvpolyMatrixSubfield5

set_option autoImplicit false
noncomputable section
namespace AuxNs5875
open Matrix aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218 MvPolynomial
open aux_sym_4729 (aux_sym_6058 A AuxStruct114 aux_sym_8270)
open AuxNs893 (AuxNs6861)
open aux_sym_3620 (AuxNs6792 AuxNs781)
open aux_sym_9078.F (aux_sym_4243)

section
variable {g r j : ℕ} {B : AuxNs6218 g} {B' : AuxNs6218 (g * j)} (e : Fin j × Fin B.D.n ≃ Fin B'.D.n) (M : ℕ)
def aux_sym_3452 (p : Fin j → B.P r) : B'.P (r * j) := (aux_sym_2832.aux_sym_604.aux_sym_3452 j fun i => (p i).1, aux_sym_4729.U.aux_sym_3452 e fun i => (p i).2)
def aux_sym_9054 (W : Set (B'.P (r * j))) : Set (Fin j → B.P r) := {q | ∃ p, (∀ i, p i ∈ B.X r ∧ q i ∈ aux_sym_1032 M {p i}) ∧ aux_sym_3452 e p ∈ W}
def auxDef_11560 (Z : Set (Fin j → B.P r)) : Prop := ∃ l p, aux_sym_7570 l (aux_sym_3452 e p) ∧ aux_sym_179 l (aux_sym_3452 e p) ⊆ Set.range (aux_sym_3452 e) ∧ Z = aux_sym_9054 e M (aux_sym_179 l (aux_sym_3452 e p))
def aux_decl_565 (p : Fin j → B.P r) : Set (Fin j → B.P r) := aux_sym_9054 e M (aux_sym_179 (aux_sym_2974 ⊥ (aux_sym_3452 e p)) (aux_sym_3452 e p))
end
def auxDef_2714 (Q : ∀ (g r j : ℕ) (B : AuxNs6218 g) (B' : AuxNs6218 (g * j)), (Fin j × Fin B.D.n ≃ Fin B'.D.n) → Prop) : Prop :=
  ∀ g r j B B' e, aux_sym_4729.U.aux_sym_4191 e → Q g r j B B' e
structure aux_sym_8736 {g : ℕ} (B : AuxNs6218 g) (r M : ℕ) {κ : Type} [Fintype κ] (θ : aux_sym_3583 B.D.n ℝ → κ → ℂ) : Prop where
  aux_sym_5807 : 0 < M ∧ 3 ∣ M ∧ (∃ c 𝒯, aux_sym_2832.aux_sym_8606 g M c 𝒯) ∧ ∃ 𝒯, B.D.Base M θ 𝒯
  mod : ∃ 𝒯, aux_sym_9078.F.AuxNs400 (B.X r) (aux_sym_2838 (aux_sym_2832.co M) θ) 𝒯
  sep : ∀ x ∈ B.X r, ∀ z ∈ B.X r, aux_sym_9078.aux_sym_5591 (aux_sym_2838 (aux_sym_2832.co M) θ x) (aux_sym_2838 (aux_sym_2832.co M) θ z) ↔ z ∈ aux_sym_1032 M {x}
  alg : ∀ (l : B.L r) x, aux_sym_5787 l x → aux_sym_9078.F.auxDef_14139 (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) (aux_sym_1032 M (aux_sym_179 l x)) ∧
    aux_sym_9078.F.dim (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) (aux_sym_1032 M (aux_sym_179 l x)) = aux_sym_5355 l x
def complexDef_656 : Prop := ∀ g, aux_sym_9078.AuxNs1460 fun M => 3 ∣ M → ∀ r (B : AuxNs6218 g) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → aux_sym_8736 B r M θ
def complexDef_563 : Prop := ∀ g M, AuxNs893.AuxNs34 7 g M → ∀ r (B : AuxNs6218 g) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → aux_sym_8736 B r M θ
def AuxNs4059 : Prop := auxDef_2714 fun g r j B B' e => Function.Injective (aux_sym_3452 (r := r) e) ∧ (∀ p, aux_sym_3452 e p ∈ B'.X (r * j) ↔ ∀ i, p i ∈ B.X r) ∧
  (∃ k, ∀ z, aux_sym_7570 k z ↔ z ∈ B'.X (r * j) ∧ z ∈ Set.range (aux_sym_3452 (r := r) e)) ∧
  (∀ l (p : Fin j → B.P r) i, aux_sym_5787 l (aux_sym_3452 e p) → ∃ k, aux_sym_5787 k (p i) ∧ aux_sym_179 k (p i) = {z | aux_sym_3452 e (Function.update p i z) ∈ aux_sym_179 l (aux_sym_3452 e p)}) ∧
  ∀ (l : B.L r) x (p : Fin j → B.P r), aux_sym_5787 l x → (∀ i, p i ∈ aux_sym_179 l x) →
    aux_sym_5355 (aux_sym_2974 ⊥ (aux_sym_3452 e p)) (aux_sym_3452 e p) ≤ (g + r) ^ 2 + B.E.n + ∑ i, aux_sym_5355 (l ⊓ aux_sym_2974 ⊥ (p i)) (p i)
def complexProdDef_9 : Prop := auxDef_2714 fun _ r j B B' e => ∀ M M' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : _ → κ → ℂ) (θ' : _ → κ' → ℂ), M ∣ M' →
  aux_sym_8736 B r M θ → aux_sym_8736 B' (r * j) M' θ' → let X := Set.univ.pi fun _ : Fin j => B.X r
  let Θ := fun (p : Fin j → B.P r) (c : Fin j → _) => ∏ i, aux_sym_2838 (aux_sym_2832.co M) θ (p i) (c i)
  (∀ Z, aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 Θ) Z → aux_sym_9078.F.aux_sym_223 (B'.X _) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M') θ')) (aux_sym_1032 M' (aux_sym_3452 e '' Z))) ∧
  ∀ W ⊆ aux_sym_1032 M' (aux_sym_3452 e '' X), aux_sym_9078.F.auxDef_14139 (B'.X _) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M') θ')) W → aux_sym_9078.F.auxDef_14139 X (aux_sym_4243 Θ) (aux_sym_9054 e M W) ∧
    aux_sym_9078.F.dim X (aux_sym_4243 Θ) (aux_sym_9054 e M W) = aux_sym_9078.F.dim (B'.X _) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M') θ')) W
def complexProdDef_22 : Prop := auxDef_2714 fun g r j B B' e => ∀ M M' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : _ → κ → ℂ) (θ' : _ → κ' → ℂ), M ∣ M' →
  aux_sym_8736 B r M θ → aux_sym_8736 B' (r * j) M' θ' → aux_sym_4191 (B.X r) (aux_sym_2838 (aux_sym_2832.co M) θ) (aux_sym_1043 M ⊥) (aux_sym_10315 M ⊥) j ((g + r) ^ 2 + B.E.n) (auxDef_11560 e M) (aux_decl_565 e M) ∧
  ∀ Z W, aux_sym_9078.F.aux_sym_223 (Set.univ.pi fun _ => B.X r) (aux_sym_4243 fun p (c : Fin j → _) => ∏ i, aux_sym_2838 (aux_sym_2832.co M) θ (p i) (c i)) Z →
    aux_sym_9078.F.auxDef_1201 (Set.univ.pi fun _ => B.X r) (aux_sym_4243 fun p (c : Fin j → _) => ∏ i, aux_sym_2838 (aux_sym_2832.co M) θ (p i) (c i)) (auxDef_11560 e M) Z W →
      ∃ W', aux_sym_9078.F.auxDef_1201 (B'.X _) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M') θ')) (aux_sym_1043 M' ⊥) (aux_sym_1032 M' (aux_sym_3452 e '' Z)) W' ∧ W = aux_sym_9054 e M W'
def auxDef_11561 : Prop := auxDef_6380 → finrankDef_40 → AuxNs4059 → complexProdDef_9 → complexProdDef_22
def auxDef_8754 (S : aux_sym_10109) : Prop := ∀ g r M (B : AuxNs6218 g), aux_sym_8736 B r M ((S.C B.D).θ M) →
  ∃ c, Monotone c ∧ auxDef_3351 (B.X r) (aux_sym_2838 (aux_sym_2832.co M) ((S.C B.D).θ M)) (aux_sym_1043 M ⊥) c
def auxDef_9276 : Prop := complexDef_656 → complexProdDef_22 → aux_sym_4376 → AuxNs6788 → ∀ S, auxDef_3173 S → auxDef_8754 S

def auxDef_1665 (Q : ∀ (n : ℕ) (D : aux_sym_2482 n) (μ₀ : aux_sym_3583 n ℂ) (g r : ℕ) (B : AuxNs6218 g) (𝔲 : aux_sym_2832.Sub r) (_ : AuxNs79 D μ₀ r B 𝔲) (_M : ℕ) (κ : Type) [Fintype κ],
    (B.P r → κ → ℂ) → Subgroup (aux_sym_5527 n) → Prop) : Prop :=
  auxDef_9058 fun n D μ₀ g r B 𝔲 e => ∀ M (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) Γ, aux_sym_8736 B r M θ → e.subgroupDef_3 M Γ → Q n D μ₀ g r B 𝔲 e M _ (aux_sym_2838 (aux_sym_2832.co M) θ) Γ
def cardDef_100 : Prop := auxDef_1665 fun _ D μ₀ _ r B _ e M κ _ Θ Γ => ∀ b (c c' : ℕ → ℕ), aux_sym_6058 b → Fintype.card κ ≤ b → Monotone c → Monotone c' →
  (∀ x, x ≤ c x) → aux_sym_5792 e Θ M Γ c → auxDef_3351 (B.X r) Θ (aux_sym_1043 M ⊥) c' → AuxNs6479 D μ₀ Γ fun δ => c (A 1 (c' (c δ) + b))
def auxDef_1155 : Prop := auxDef_1665 fun _ _ _ _ _ _ _ e M _ _ Θ Γ => ∃ c, Monotone c ∧ aux_sym_5792 e Θ M Γ c
def auxDef_12923 : Prop := auxDef_369 → auxDef_6233 → auxDef_14198 → complexDef_656 → cardDef_100 → auxDef_13616 → auxDef_1155 → ∀ S, auxDef_8754 S → subgroupDef_27
def auxDef_4807 : Prop := complexDef_563 → cardDef_100 → auxDef_13616 → aux_sym_2832.aux_sym_604.auxDef_3406 → ∀ F, AuxStruct114 F → (∀ R, aux_sym_6058 R → F R ≤ ack 10 R) → auxDef_11541 F → auxDef_13947 F → auxDef_2573 F → subgroupComplexDef_6
end AuxNs5875

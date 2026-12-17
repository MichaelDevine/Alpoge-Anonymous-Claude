import Mathlib
set_option autoImplicit false

namespace AuxNs1903
variable {σ : Type} (aux_sym_10005 : σ → Type)
structure AuxNs3011 : Type 1 where
  T : σ → Type
  ap : ∀ {a b c : σ}, (aux_sym_10005 a → aux_sym_10005 b → aux_sym_10005 c) → T a → T b → T c
  aux_sym_1771 : ∀ {a : σ}, aux_sym_10005 a → T a
  aux_sym_1168 : ∀ {a b : σ}, (aux_sym_10005 a → aux_sym_10005 b → Prop) → T a → T b → Prop
def aux_sym_5737 : AuxNs3011 aux_sym_10005 := ⟨aux_sym_10005, fun f => f, fun c => c, fun r => r⟩
variable {aux_sym_10005}
def aux_sym_6649 (M : AuxNs3011 aux_sym_10005) : List σ → Type
  | [] => Unit
  | s :: Γ => M.T s × aux_sym_6649 M Γ
inductive aux_sym_2464 : (Γ : List σ) → (s : σ) → (∀ M : AuxNs3011 aux_sym_10005, aux_sym_6649 M Γ → M.T s) → Prop
  | hd (Γ s) : aux_sym_2464 (s :: Γ) s fun _ e => e.1
  | aux_sym_4070 {Γ s t} (s') : aux_sym_2464 Γ s t → aux_sym_2464 (s' :: Γ) s fun M e => t M e.2
  | aux_sym_1771 (Γ s) (c : aux_sym_10005 s) : aux_sym_2464 Γ s fun M _ => M.aux_sym_1771 c
  | ap {Γ a b c t u} (f : aux_sym_10005 a → aux_sym_10005 b → aux_sym_10005 c) : aux_sym_2464 Γ a t → aux_sym_2464 Γ b u → aux_sym_2464 Γ c fun M e => M.ap f (t M e) (u M e)
inductive aux_sym_4950 : (Γ : List σ) → (∀ M : AuxNs3011 aux_sym_10005, aux_sym_6649 M Γ → Prop) → Prop
  | eq {Γ s t u} : aux_sym_2464 Γ s t → aux_sym_2464 Γ s u → aux_sym_4950 Γ fun M e => t M e = u M e
  | aux_sym_1168 {Γ a b t u} (r : aux_sym_10005 a → aux_sym_10005 b → Prop) : aux_sym_2464 Γ a t → aux_sym_2464 Γ b u → aux_sym_4950 Γ fun M e => M.aux_sym_1168 r (t M e) (u M e)
  | not {Γ φ} : aux_sym_4950 Γ φ → aux_sym_4950 Γ fun M e => ¬ φ M e
  | and {Γ φ ψ} : aux_sym_4950 Γ φ → aux_sym_4950 Γ ψ → aux_sym_4950 Γ fun M e => φ M e ∧ ψ M e
  | all {Γ s φ} : aux_sym_4950 (s :: Γ) φ → aux_sym_4950 Γ fun M e => ∀ x : M.T s, φ M (x, e)
def aux_sym_9184 (P : AuxNs3011 aux_sym_10005 → Prop) : Prop := ∃ φ, aux_sym_4950 [] φ ∧ φ (aux_sym_5737 aux_sym_10005) () ∧ ∀ M, φ M () → P M
theorem aux_sym_9184.aux_decl_400 {P Q : AuxNs3011 aux_sym_10005 → Prop} : aux_sym_9184 P → aux_sym_9184 Q → aux_sym_9184 fun M => P M ∧ Q M
  | ⟨_, a, b, c⟩, ⟨_, a', b', c'⟩ => ⟨_, a.and a', ⟨b, b'⟩, fun M h => ⟨c M h.1, c' M h.2⟩⟩
theorem aux_sym_9184.mono {P Q : AuxNs3011 aux_sym_10005 → Prop} (h : aux_sym_9184 P) (i : ∀ M, P M → Q M) : aux_sym_9184 Q :=
  h.imp fun _ h => ⟨h.1, h.2.1, fun M m => i M (h.2.2 M m)⟩
def AuxNs3011.aux_sym_373 (M : AuxNs3011 aux_sym_10005) {n : σ} (z : aux_sym_10005 n) (sc : aux_sym_10005 n → aux_sym_10005 n → aux_sym_10005 n) (k : ℕ) : M.T n := (fun x => M.ap sc x x)^[k] (M.aux_sym_1771 z)
def computableDef_191 : Prop := ∀ (σ : Type) (aux_sym_10005 : σ → Type) [∀ s, Nonempty (aux_sym_10005 s)] (n : σ) (z : aux_sym_10005 n) (sc : aux_sym_10005 n → aux_sym_10005 n → aux_sym_10005 n)
  (lt aux_sym_8494 : aux_sym_10005 n → aux_sym_10005 n → Prop), (aux_sym_9184 fun M : AuxNs3011 aux_sym_10005 => ∀ k B, (∀ j, M.aux_sym_1168 lt (M.aux_sym_373 z sc j) B) → ¬ M.aux_sym_1168 aux_sym_8494 (M.aux_sym_373 z sc k) B) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k B, (∀ j ≤ G k, lt ((aux_sym_5737 aux_sym_10005).aux_sym_373 z sc j) B) → ¬ aux_sym_8494 ((aux_sym_5737 aux_sym_10005).aux_sym_373 z sc k) B

end AuxNs1903

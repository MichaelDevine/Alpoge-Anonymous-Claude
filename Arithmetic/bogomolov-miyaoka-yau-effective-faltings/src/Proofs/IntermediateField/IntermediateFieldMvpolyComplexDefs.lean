import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix40
import Proofs.Galois.GaloisIntermediateFieldDerivation3

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open MvPolynomial AuxNs6291

structure AuxNs3853 : Type 1 where
  K : Type
  [field : Field K]
  [alg : Algebra ℂ K]
  [aux_sym_5632 : AuxNs699 ℂ K]
  z : Fin 2 → K
  top : IntermediateField.adjoin ℂ (Set.range z) = ⊤

attribute [instance] AuxNs3853.field AuxNs3853.alg AuxNs3853.aux_sym_5632

def aux_sym_7568 (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (f : K) : ℕ := (aux_decl_448 k f).aux_sym_5160.toNat

def aux_sym_5331 (D : ℕ) (y : ℕ × ℕ → ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ m ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1), C (y m) * X 0 ^ m.1 * X 1 ^ m.2

namespace AuxNs3853
variable (C : AuxNs3853)

def AuxNs6552 (n : ℕ) : Prop := ∃ G : MvPolynomial (Fin 2) ℂ, G ≠ 0 ∧ G.totalDegree ≤ n ∧ aeval C.z G = 0

def aux_sym_7508 (a : Fin 2 → ℂ) : Prop := ∀ p : MvPolynomial (Fin 2) ℂ, aeval C.z p = 0 → eval a p = 0

def aux_sym_241 (D : ℕ) (y : Bool × ℕ × ℕ → ℂ) : C.K := aeval C.z (aux_sym_5331 D fun m => y (true, m)) / aeval C.z (aux_sym_5331 D fun m => y (false, m))

end AuxNs3853

variable (Γ : AuxStruct121) (C : ∀ π, Γ.X π → AuxNs3853)

def AuxNs4528 : Prop := (∃ n : Γ.P → ℕ, AuxNs5212 n ∧ ∀ π x, (C π x).AuxNs6552 (n π)) ∧
  AuxNs111 (Γ.aux_sym_373 fun _ => Fin 2) fun π x => (C π x.1).aux_sym_7508 x.2

def AuxNs3672 (φ : ∀ π x, (C π x).K) : Prop := (∃ e : Γ.P → ℕ, AuxNs5212 e ∧ ∀ π x, aux_sym_7568 ℂ (φ π x) ≤ e π) ∧
  AuxNs111 (Γ.aux_sym_121.aux_sym_373 fun _ => Bool × ℕ × ℕ) fun p x => φ p.1 x.1 = (C p.1 x.1).aux_sym_241 p.2 x.2

def AuxNs3765 (Q : ∀ π x, aux_sym_9762 ℂ (C π x).K) : Prop :=
  AuxNs111 (Γ.aux_sym_121.aux_sym_373 fun _ => Bool × ℕ × ℕ) fun p x => (Q p.1 x.1).aux_decl_218 1 ((C p.1 x.1).aux_sym_241 p.2 x.2)

def AuxNs5427 (W : Γ.P → Type) (φ : ∀ π x, W π → (C π x).K) : Prop :=
  AuxNs3672 (Γ.aux_sym_204 W) (fun p x => C p.1 x) fun p x => φ p.1 x p.2

def AuxNs6653 (W : Γ.P → Type) (Q : ∀ π x, W π → aux_sym_9762 ℂ (C π x).K) : Prop :=
  AuxNs3765 (Γ.aux_sym_204 W) (fun p x => C p.1 x) fun p x => Q p.1 x p.2

variable {Γ} {Γ' : AuxStruct121}

abbrev Hom.aux_decl_235 (ρ : Hom Γ' Γ) (C : ∀ π, Γ.X π → AuxNs3853) : ∀ π, Γ'.X π → AuxNs3853 := fun π x => C (ρ.par π) (ρ.pt x)

variable {C}

theorem AuxNs4528.pull (h : AuxNs4528 Γ C) (ρ : Hom Γ' Γ) : AuxNs4528 Γ' (ρ.aux_decl_235 C) :=
  let ⟨⟨_, t, d⟩, h⟩ := h; ⟨⟨_, t.comp ρ.aux_sym_939, fun _ _ => d _ _⟩, h.pull (ρ.aux_sym_373 _)⟩

theorem AuxNs3672.pull {φ} (h : AuxNs3672 Γ C φ) (ρ : Hom Γ' Γ) : AuxNs3672 Γ' (ρ.aux_decl_235 C) fun π x => φ (ρ.par π) (ρ.pt x) :=
  let ⟨⟨_, t, d⟩, h⟩ := h; ⟨⟨_, t.comp ρ.aux_sym_939, fun _ _ => d _ _⟩, h.pull (ρ.aux_sym_121.aux_sym_373 _)⟩

theorem AuxNs3765.pull {Q} (h : AuxNs3765 Γ C Q) (ρ : Hom Γ' Γ) : AuxNs3765 Γ' (ρ.aux_decl_235 C) fun π x => Q (ρ.par π) (ρ.pt x) :=
  AuxNs111.pull h (ρ.aux_sym_121.aux_sym_373 _)

theorem AuxNs3672.congr {φ ψ} (h : AuxNs3672 Γ C φ) (e : ∀ π x, ψ π x = φ π x) : AuxNs3672 Γ C ψ := by
  rwa [show ψ = φ from funext fun π => funext fun x => e π x]

theorem AuxNs5427.pull {W φ} (h : AuxNs5427 Γ C W φ) (ρ : Hom Γ' Γ) :
    AuxNs5427 Γ' (ρ.aux_decl_235 C) (fun π => W (ρ.par π)) fun π x => φ (ρ.par π) (ρ.pt x) := AuxNs3672.pull h (ρ.aux_sym_204 W)

theorem AuxNs6653.pull {W Q} (h : AuxNs6653 Γ C W Q) (ρ : Hom Γ' Γ) :
    AuxNs6653 Γ' (ρ.aux_decl_235 C) (fun π => W (ρ.par π)) fun π x => Q (ρ.par π) (ρ.pt x) := AuxNs3765.pull h (ρ.aux_sym_204 W)

theorem AuxNs5427.aux_lem_373 {W φ} (h : AuxNs5427 Γ C W φ) (ρ : Hom Γ' Γ) (j : ∀ π, W (ρ.par π)) :
    AuxNs3672 Γ' (ρ.aux_decl_235 C) fun π x => φ (ρ.par π) (ρ.pt x) (j π) := AuxNs3672.pull h (ρ.toAuxStruct7 j)

theorem AuxNs6653.aux_lem_373 {W Q} (h : AuxNs6653 Γ C W Q) (ρ : Hom Γ' Γ) (j : ∀ π, W (ρ.par π)) :
    AuxNs3765 Γ' (ρ.aux_decl_235 C) fun π x => Q (ρ.par π) (ρ.pt x) (j π) := AuxNs3765.pull h (ρ.toAuxStruct7 j)

theorem AuxNs5427.intro {W : Γ.P → Type} {φ : ∀ π x, W π → (C π x).K} (h : ∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ)
    (j : ∀ π, W (ρ.par π)), AuxNs3672 Γ' (ρ.aux_decl_235 C) fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : AuxNs5427 Γ C W φ :=
  h _ (.auxDef_240 Γ W) fun p => p.2

theorem AuxNs6653.intro {W : Γ.P → Type} {Q : ∀ π x, W π → aux_sym_9762 ℂ (C π x).K} (h : ∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ)
    (j : ∀ π, W (ρ.par π)), AuxNs3765 Γ' (ρ.aux_decl_235 C) fun π x => Q (ρ.par π) (ρ.pt x) (j π)) : AuxNs6653 Γ C W Q :=
  h _ (.auxDef_240 Γ W) fun p => p.2

end aux_sym_5167.aux_sym_7037

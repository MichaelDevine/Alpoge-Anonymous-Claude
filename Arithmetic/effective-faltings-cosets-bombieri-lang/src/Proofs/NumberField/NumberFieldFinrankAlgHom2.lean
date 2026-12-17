module
public import Proofs.NumberField.NumberFieldFinrankLog8
public import Proofs.Computability.ComputableDefs2

@[expose] public section

namespace aux_sym_5167.AuxNs416
def auxDef_10187 : ℕ → ℕ := V.aux_sym_7037.aux_sym_1727^[2] V.AuxNs1934.auxDef_12757
def auxDef_13708 : ℕ → ℕ := V.aux_sym_7037.aux_sym_1727^[2] V.AuxNs1934.auxDef_13708
def aux_decl_18 (g : ℕ) : ℕ+ := ⟨g.factorial, g.factorial_pos⟩
end aux_sym_5167.AuxNs416

noncomputable section
namespace aux_sym_5167.AuxNs416
open NumberField Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

namespace AuxNs4790
variable {k : Type} [Field k] [NumberField k] (V : AuxNs4790 k)

instance : CharZero V.K := charZero_of_injective_algebraMap (algebraMap k V.K).injective

structure AuxStruct20 (q s : ℕ) where
  U : Fin (q + 1) → V.X.affineOpens
  t : Fin (q + 1) → Fin s → V.K
  base : Fin V.dim → Fin s
  covers : ∀ x, ∃ i, x ∈ (U i).1
  aux_sym_9165 : ∀ i, aux_decl_704 (U i) (t i)
  ne_zero : ∀ i j, t i j ≠ 0
  aux_sym_9916 : gen (t 0) = ⊤
  independent : AlgebraicIndependent ℚ (t 0 ∘ base)

variable {V} {q s : ℕ}

def AuxStruct20.τ (𝒜 : V.AuxStruct20 q s) : Fin V.dim → V.K := 𝒜.t 0 ∘ 𝒜.base

def AuxStruct20.AuxNs32 (𝒜 : V.AuxStruct20 q s) (g : ℕ) : Prop := q + s ≤ g ∧ ∀ i j, aux_sym_9536 g 𝒜.τ (𝒜.t i j)

def AuxStruct20.aux_decl_540 (𝒜 : V.AuxStruct20 q s) (g : ℕ) (D : V.AuxNs84) (i : Fin (q + 1)) (f : V.K) : Prop :=
  D.auxDef_9563 (𝒜.U i) f ∧ aux_sym_9536 g 𝒜.τ f

def AuxStruct20.auxDef_13083 (𝒜 : V.AuxStruct20 q s) {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) (w : aux_sym_9762 F)
    (i : Fin (q + 1)) : Prop := P.pt ∈ (𝒜.U i).1 ∧ ∀ i', P.pt ∈ (𝒜.U i').1 → ∀ B ≥ 1,
      (∀ j, w.norm (P.aux_sym_42 (𝒜.t i' j)) ≤ B) → ∀ j, w.norm (P.aux_sym_42 (𝒜.t i j)) ≤ B

def AuxNs84.auxDef_3255 (A : V.AuxNs84) (m : ℕ) (σ : Fin (V.dim + 1) → V.K) : Prop :=
  0 < m ∧ σ 0 ≠ 0 ∧ (∀ l, A.AuxNs6166 m (σ l)) ∧ AlgebraicIndependent k fun l : Fin V.dim => σ l.succ / σ 0
end AuxNs4790

def numberFieldFinrankNormDef_4 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (q s : ℕ) (𝒜 : V.AuxStruct20 q s) (K A : V.AuxNs84)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.AuxNs32 g →
    K.auxDef_13528 (φ • AuxNs4790.aux_sym_245 𝒜.τ) → aux_sym_9536 g 𝒜.τ φ → (∀ i, 𝒜.aux_decl_540 g K i (κ i)) →
    A.auxDef_3255 m σ → m ≤ g → (∀ l, aux_sym_9536 g 𝒜.τ (σ l)) → (∀ i, 𝒜.aux_decl_540 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    aux_sym_6190 (e g (finrank ℚ F)) (P.aux_sym_42 ∘ 𝒜.τ) ∨
    ∀ (c : aux_sym_9762 F → Fin (q + 1)) (T : Finset (aux_sym_9762 F)) (D : T → V.AuxNs84) (h : T → V.K),
      (∀ w, 𝒜.auxDef_13083 P w (c w)) → (∀ w, (D w).algHomDef_115 ∧ 𝒜.aux_decl_540 g (D w) (c w) (h w)) →
      (∑ᶠ w : aux_sym_9762 F, -Real.log (w.norm (P.aux_sym_42 (κ (c w))))) +
          ∑ w : T, (-Real.log (w.1.norm (P.aux_sym_42 (h w))) - w.1.aux_sym_4393) ≤
        1 / (g + 1) * (∑ᶠ w : aux_sym_9762 F, -Real.log (w.norm (P.aux_sym_42 (a (c w))))) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def auxDef_6118 : Prop := numberFieldFinrankNormDef_4 (auxDef_4561 G) fun g d L => L + G (g + d)
def auxDef_13427 : Prop := numberFieldFinrankNormDef_4 (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def numberFieldNormDef : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (q s : ℕ) (𝒜 : V.AuxStruct20 q s), 𝒜.AuxNs32 g →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    aux_sym_6190 (G g) (P.aux_sym_42 ∘ 𝒜.τ) ∨
    ∀ w i, 𝒜.auxDef_13083 P w i → ∀ j, w.norm (P.aux_sym_42 (𝒜.t i j)) ≤ w.bound (aux_decl_18 (G g))

def AuxNs3439 : Prop := (Computable auxDef_10187 ∧ auxDef_6118 auxDef_10187) ∧
  Computable auxDef_13708 ∧ auxDef_13427 auxDef_13708 ∧ numberFieldNormDef auxDef_13708

end aux_sym_5167.AuxNs416

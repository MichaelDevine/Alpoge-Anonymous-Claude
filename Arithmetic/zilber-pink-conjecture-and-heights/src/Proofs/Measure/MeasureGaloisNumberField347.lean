module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasureGaloisNumberField309
public import Proofs.Measure.MeasureGaloisNumberField273
public import Proofs.Integration.IntegralZmodPrime3
public import Proofs.Matrix.MatrixIdealAlgHom

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs1686
variable (w : AuxNs1686 L)

def aux_sym_1065 {ν : Type} [Fintype ν] (ω : AuxNs26) (n : ℕ) (ε e τ : ℝ) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (V : ν → aux_sym_1797 → 𝓞 L) (x : w.W.M.F) : Prop :=
  ω.AuxNs6603 ε fun P => ∀ E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.algHomZmodDef_5 P n τ E V →
    dist (w.aux_sym_27 P x) (w.aux_sym_345.aux_decl_413 P n a E) ≤ e

end AuxNs1686

structure AuxNs4655 (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (c : ℕ) (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] (h_step_41925 h_step_39495 : Type) [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
    (N : ℕ) [NeZero N] (aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)] where
  j : σ₁
  τ : L ≃ₐ[ℚ] L
  card : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T
  a : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0
  aux_sym_3831 : ∀ i, AuxNs5949 sc.n (a i)
  fld_2634 : ∀ i, g.AuxNs4445 (a i)
  le_one : ∀ i m μ, a i m μ ≤ 1
  aux_sym_998 : ℝ
  fld_529 : g.β ≤ aux_sym_998
  fld_901 : aux_sym_998 ≤ g.β * sc.T ^ 2
  int : ∀ m μ, a (some (.inr j), τ) m μ ≤ a (none, τ) m μ ∧ a (none, τ) (m + 1) μ ≤ a (some (.inr j), τ) m μ
  aux_sym_10411 : ∀ m μ, (a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ ≠ 0 →
    g.β / sc.T ^ 2 ≤ aux_sym_998 * ((a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ) ∧
    aux_sym_998 * ((a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ) ≤ μ
  eq : ∀ τ', τ' ≠ τ → a (none, τ') = a (some (.inr j), τ')
  X : aux_sym_1797 → aux_sym_8728 w.D N
  T₀ : aux_sym_1797 → h_step_41925
  T₁ : aux_sym_1797 → h_step_39495
  exp_card_fld : (Fintype.card h_step_41925 : ℝ) ≤ Real.exp sc.T
  aux_sym_6761 : (Fintype.card h_step_39495 : ℝ) ≤ Real.exp sc.T
  aux_sym_4795 : AuxNs2909 fun o => (X o, T₀ o, T₁ o)
  U : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)
  fld_499 : ∀ γ, AuxNs2909 (U γ)
  fld_1426 : ∀ a, auxDef_10189 (U (.inl a)) T₀
  fld_1194 : ∀ b, auxDef_10189 (U (.inr b)) T₁
  log_card_fld_3 : ∀ γ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ aux_sym_4014 γ ∧ (Fintype.card w.D : ℝ) * Real.log (aux_sym_4014 γ) ≤ sc.T
  aux_sym_3530 : ∀ P ∈ sc.ω.S, ∃ E : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
    w.algHomZmodDef_5 P sc.n (sc.τ / 4) E (fun γ => w.algHomDef_175 1 (U γ))
  log_card_fld_4 : (aux_sym_4014 (.inr j) : ℝ) * sc.T ^ c ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T

namespace AuxNs4655
variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
  {N : ℕ} [NeZero N] {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]
  (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014)

def V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → 𝓞 L := fun α => α.elim (w.algHomDef_175 1 aux_sym_7877.X) fun γ => w.algHomDef_175 1 (aux_sym_7877.U γ)

def b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i m μ => aux_sym_7877.aux_sym_998.toNNReal * aux_sym_7877.a i m μ

def AuxNs6111 (lo hi : ℝ) : Prop :=
  ∀ m μ, (aux_sym_7877.a (none, aux_sym_7877.τ) m μ : ℝ) - aux_sym_7877.a (some (.inr aux_sym_7877.j), aux_sym_7877.τ) m μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi

end AuxNs4655

def distLogDef_4 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503), w.AuxNs3444 c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (h_step_41925 h_step_39495 : Type) [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
      (N : ℕ) [NeZero N] (aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)] (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014)
      (p : aux_sym_360 L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → hi / lo ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      aux_sym_7877.AuxNs6111 lo hi →
    ∀ (u u' : 𝓞 L), p.1.ι (aux_sym_7877.τ • u) = 0 → p.1.ι (aux_sym_7877.τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : aux_sym_1797 → 𝓞 L), Loc V₀ → Loc V₀' →
      aux_sym_297 (fun o => V₀ o ≠ w.algHomDef_175 1 aux_sym_7877.X o + u * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o) ≤ sc.τ / 4 →
      aux_sym_297 (fun o => V₀' o ≠ w.algHomDef_175 1 aux_sym_7877.X o + u' * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.AuxNs6522 sc aux_sym_7877.a (fun α => α.elim V₀ fun γ => w.algHomDef_175 1 (aux_sym_7877.U γ)) x →
      w.AuxNs6522 sc aux_sym_7877.a (fun α => α.elim V₀' fun γ => w.algHomDef_175 1 (aux_sym_7877.U γ)) x' →
      dist ((w.aux_sym_195 p).aux_sym_344 (aux_sym_7877.aux_sym_998.toNNReal • x)) ((w.aux_sym_195 p).aux_sym_344 (aux_sym_7877.aux_sym_998.toNNReal • x')) ≤ g.β / sc.T

end aux_sym_9833.Field.AuxNs305

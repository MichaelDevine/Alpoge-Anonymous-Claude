module

public import Proofs.Measure.MeasurableMeasureZmod67
public import Proofs.Measure.MeasureZmodDist67
public import Proofs.Measure.MeasureZmodPrime172
public import Proofs.Measure.MeasurableMeasureIntegrable163

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

def distLogDef_4 : Prop :=
  ∃ c : ℕ, ∀ (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T →
    ∀ (a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0), (∀ α, AuxNs5949 sc.n (a α)) → (∀ α, g.AuxNs4445 (a α)) →
      (∀ α m μ, a α m μ ≤ 1) →
    ∀ (aux_sym_998 lo hi : ℝ), g.β ≤ aux_sym_998 → aux_sym_998 ≤ g.β * sc.T ^ 2 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 →
      hi / lo ≤ q₀ * (1 - 1 / sc.T) →
      (∀ m μ, a (some (.inr j)) m μ ≤ a none m μ ∧ a none (m + 1) μ ≤ a (some (.inr j)) m μ) →
      (∀ m μ, (a none m μ : ℝ) - a (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
        g.β / sc.T ^ 2 ≤ aux_sym_998 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ∧
        aux_sym_998 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ≤ μ) →
    ∀ (N : ℕ) [NeZero N] (h_step_41925 h_step_39495 : Type) [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
      (X : aux_sym_1797 → ZMod N) (T₀ : aux_sym_1797 → h_step_41925) (T₁ : aux_sym_1797 → h_step_39495),
      (Fintype.card h_step_41925 : ℝ) ≤ Real.exp sc.T → (Fintype.card h_step_39495 : ℝ) ≤ Real.exp sc.T →
      AuxNs2909 (fun ω => (X ω, T₀ ω, T₁ ω)) →
    ∀ (aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ) [∀ β, NeZero (aux_sym_4014 β)] (U : ∀ β, aux_sym_1797 → ZMod (aux_sym_4014 β)),
      (∀ β, AuxNs2909 (U β)) → (∀ a, auxDef_10189 (U (.inl a)) T₀) → (∀ b, auxDef_10189 (U (.inr b)) T₁) →
      (∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ aux_sym_4014 β ∧ (aux_sym_4014 β : ℝ) ≤ Real.exp sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 (fun ω β => E β ω) ∧
        ∀ β, aux_sym_297 (fun ω => E β ω ≠ aux_sym_4713 _ (aux_sym_1850 (U β)) ω) ≤ sc.τ / 4) →
      (aux_sym_4014 (.inr j) : ℝ) * sc.T ^ c ≤ N → (N : ℝ) ≤ Real.exp sc.T →
    ∀ (u u' : ℤ), u ≡ u' [ZMOD (q₀ : ℕ)] → Real.log (1 + |u|) ≤ sc.T → Real.log (1 + |u'|) ≤ sc.T →
    ∀ (V₀ V₀' : aux_sym_1797 → ℤ), Loc V₀ → Loc V₀' →
      aux_sym_297 (fun ω => V₀ ω ≠ aux_sym_1850 X ω + u * aux_sym_1850 (U (.inr j)) ω) ≤ sc.τ / 4 →
      aux_sym_297 (fun ω => V₀' ω ≠ aux_sym_1850 X ω + u' * aux_sym_1850 (U (.inr j)) ω) ≤ sc.τ / 4 →
    ∀ x x' : w.A.M.F,
      w.AuxNs6522 sc a (fun α => α.elim V₀ fun β => aux_sym_1850 (U β)) x →
      w.AuxNs6522 sc a (fun α => α.elim V₀' fun β => aux_sym_1850 (U β)) x' →
      dist ((w.A.pl q₀).aux_sym_344 (aux_sym_998.toNNReal • x)) ((w.A.pl q₀).aux_sym_344 (aux_sym_998.toNNReal • x')) ≤ g.β / sc.T

namespace AuxNs1686
variable (w : AuxNs1686) {σ : Type} [Fintype σ] [DecidableEq σ]

def aux_sym_1065 (ω : AuxNs26) (n : ℕ) (ε e τ : ℝ) (a : σ → ℕ → ℝ → ℝ≥0) (V : σ → aux_sym_1797 → ℤ) (x : w.A.M.F) : Prop :=
  ω.AuxNs6603 ε fun P => ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs2909 (fun ω α => E α ω) →
    (∀ α, aux_sym_297 (fun ω => E α ω ≠ aux_sym_4713 _ (V α) ω) ≤ τ) → dist (w.A.auxDef_6224 P x) (w.aux_decl_413 P n a E) ≤ e

end AuxNs1686

def zmodDef_11 {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → aux_sym_1797 → ZMod m) (i j : σ) (s : ZMod m) :
    σ → aux_sym_1797 → ZMod m :=
  Function.update E i fun ω => E i ω + s * E j ω

def sumDef_93 (p n : ℕ) [Fact p.Prime] {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ α, Cone.aux_decl_156 p n (b α) (b α)

def primeNnrealSumDef (p n : ℕ) [Fact p.Prime] {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ α, Cone.aux_sym_127 p n (b α)

def nnrealFinsetSumDef_4 (p n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in aux_sym_4249.AuxNs4096.aux_decl_165 p, ((a m μ : ℝ) - c m μ)

def nnrealSumDef_18 (n : ℕ) {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, integralNnrealFinsetDef n (b α) (b α)

def nnrealSumDef_11 (n : ℕ) {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, integralNnrealFinsetDef_3 n (b α)

def integralNnrealFinsetDef_2 (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), ((a m μ : ℝ) - c m μ)

end aux_sym_9833

module
public import Proofs.NumberField.NumberFieldFinrankFinset3
public import Proofs.MvPolynomial.MvpolyPolyMatrix48

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261
open Finset Real NumberField IsDedekindDomain Module
open scoped Pointwise Classical

structure aux_sym_4778 (Ω : Type) where
  supp : Finset Ω
  w : Ω → ℝ

namespace aux_sym_4778
variable {Ω Ω' α β γ : Type}

def sumDef_69 (μ : aux_sym_4778 Ω) : Prop := (∀ ω, 0 ≤ μ.w ω) ∧ ∑ ω ∈ μ.supp, μ.w ω = 1

def aux_sym_10912 (μ : aux_sym_4778 Ω) (E : Ω → Prop) : ℝ := ∑ ω ∈ μ.supp with E ω, μ.w ω

def sumDef_7 (μ : aux_sym_4778 Ω) (f : Ω → ℝ) : ℝ := ∑ ω ∈ μ.supp, μ.w ω * f ω

def aux_sym_6188 (μ : aux_sym_4778 Ω) (X : Ω → α) : ℝ := ∑ x ∈ μ.supp.image X, negMulLog (μ.aux_sym_10912 fun ω => X ω = x)

def auxDef_13926 (μ : aux_sym_4778 Ω) (X : Ω → α) (Y : Ω → β) : ℝ := μ.aux_sym_6188 (fun ω => (X ω, Y ω)) - μ.aux_sym_6188 Y

def aux_sym_250 (s : Finset Ω) : aux_sym_4778 Ω := ⟨s, fun _ => 1 / #s⟩

def aux_decl_100 (μ : aux_sym_4778 Ω) (ν : aux_sym_4778 Ω') : aux_sym_4778 (Ω × Ω') := ⟨μ.supp ×ˢ ν.supp, fun p => μ.w p.1 * ν.w p.2⟩

def aux_decl_2 (μ : aux_sym_4778 Ω) (W : Ω → γ) : aux_sym_4778 (Ω × Ω) :=
  ⟨(μ.supp ×ˢ μ.supp).filter fun p => W p.1 = W p.2,
    fun p => μ.w p.1 * μ.w p.2 / μ.aux_sym_10912 fun ω => W ω = W p.1⟩

def auxDef_4843 (μ : aux_sym_4778 Ω) (Y : Ω → β) (X : Ω → α) : Prop :=
  ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, Y ω = Y ω' → X ω = X ω'

end aux_sym_4778

section Field
variable {K : Type} [Field K] [NumberField K]

def aux_sym_61 (q : HeightOneSpectrum (𝓞 K)) (x : K) : ℤ := -WithZero.log (q.valuation K x)

def aux_sym_4393 (q : HeightOneSpectrum (𝓞 K)) : ℝ := Real.log (Ideal.absNorm q.asIdeal)

def aux_decl_372 (x : K) : ℝ := Height.logHeight₁ x / finrank ℚ K

def aux_sym_269 (P : Finset (HeightOneSpectrum (𝓞 K))) (n : HeightOneSpectrum (𝓞 K) → ℤ) (x : K) :
    HeightOneSpectrum (𝓞 K) → Set K :=
  fun q => if q ∈ P then {y | y = x ∨ n q ≤ aux_sym_61 q (y - x)} else ∅

variable (K) in
def aux_decl_198 : Setoid K := Setoid.ker fun c : K => fun w : InfinitePlace K => ⌊Real.logb 2 (w c)⌋

end Field

structure AuxNs343 (K : Type) [Field K] [NumberField K] where
  A' : Finset K
  n : HeightOneSpectrum (𝓞 K) → ℤ
  lam : Setoid K
  mu : Setoid K
  F : Setoid (K × K)

namespace AuxNs343
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)
  (σ τ₁ τ₂ : AuxNs343 K)

def aux_decl_3 : aux_sym_4778 (K × K × K) := aux_sym_4778.aux_sym_250 (σ.A' ×ˢ B ×ˢ C)

def aux_sym_7170 : ℝ :=
  (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)) +
    (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))

def aux_sym_3103 : ℝ :=
  (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1) (fun ω => aux_sym_269 P σ.n ω.1) +
    (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.2.1) (fun ω => aux_sym_269 P σ.n ω.2.1) +
    (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
    (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
    (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))

def AuxNs91 : Prop := σ.A' ⊆ A ∧ σ.A'.Nonempty ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, ∀ c' ∈ C, σ.F.r (a, c) (a', c') → σ.mu.r c c') ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, ∀ c' ∈ C, a * c = a' * c' → σ.mu.r c c' → σ.F.r (a, c) (a', c')) ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, aux_sym_269 P σ.n a = aux_sym_269 P σ.n a' → σ.F.r (a, c) (a', c))

def AuxNs57 : Prop := AuxNs91 P A C τ₁ ∧ (τ₂.A' = ∅ ∨ AuxNs91 P A C τ₂) ∧ Disjoint τ₁.A' τ₂.A' ∧ τ₁.A' ∪ τ₂.A' = σ.A' ∧
  ∀ τ ∈ [τ₁, τ₂], σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F

def aux_sym_181 (f : AuxNs343 K → ℝ) : ℝ := (#τ₁.A' / #σ.A' : ℝ) * f τ₁ + (#τ₂.A' / #σ.A' : ℝ) * f τ₂

def auxDef_2616 (ε : ℝ) : Prop := AuxNs57 P A C σ τ₁ τ₂ ∧
  σ.aux_sym_7170 P B C - aux_sym_181 σ τ₁ τ₂ (aux_sym_7170 P B C) ≤ ε * (σ.aux_sym_3103 P B C - aux_sym_181 σ τ₁ τ₂ (aux_sym_3103 P B C)) ∧
  (aux_sym_181 σ τ₁ τ₂ (aux_sym_3103 P B C) < σ.aux_sym_3103 P B C ∨ τ₂.A' = ∅ ∧ τ₁.A' = σ.A' ∧ τ₁.lam = σ.lam ∧ τ₁.mu = σ.mu ∧
    τ₁.F = σ.F ∧ ∃ q ∈ P, τ₁.n = Function.update σ.n q (σ.n q + 1))

def aux_sym_10513 (a c : K) : ℕ := #((σ.A' ×ˢ C).filter fun p => p.1 * p.2 = a * c ∧ σ.lam.r a p.1 ∧ σ.mu.r c p.2)

def aux_sym_8494 (R₀ : ℕ) : Finset K := σ.A'.filter fun a => #B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.aux_sym_10513 C a p.2 < R₀)

def auxDef_8551 (ε κ : ℝ) (R₀ : ℕ) : Prop := AuxNs91 P A C σ ∧
  (∃ a ∈ σ.A', ∃ a' ∈ σ.A', a ≠ a' ∧ aux_sym_269 P σ.n a = aux_sym_269 P σ.n a') ∧
  (#(σ.aux_sym_8494 B C R₀) : ℝ) < κ / 2 * #σ.A' ∧ ∀ τ₁ τ₂ : AuxNs343 K, ¬ auxDef_2616 P A B C σ τ₁ τ₂ ε

end AuxNs343

def AuxNs253 (K : Type) [Field K] [NumberField K] (κ K₁ : ℝ) (R₀ : ℕ) : Prop :=
  ∃ (T : Finset (Finset K)) (wt : Finset K → ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (m : HeightOneSpectrum (𝓞 K) → Finset K → ℤ),
    (∀ Γ ∈ T, Γ.Nonempty ∧ (0 : K) ∉ Γ) ∧ (∀ Γ, 0 ≤ wt Γ) ∧ ∑ Γ ∈ T, wt Γ = 1 ∧
    (∀ Γ ∈ T, ∀ c ∈ Γ, ∀ c' ∈ Γ, (∀ q ∉ S, aux_sym_61 q c = aux_sym_61 q c') ∧ ∀ w : InfinitePlace K, w c < 2 * w c') ∧
    (1 / 4 : ℝ) ≤ ∑ Γ ∈ T with R₀ ≤ #Γ, wt Γ ∧
    ∀ q ∈ S, 1 ≤ Δ q ∧
      ∑ Γ ∈ T, wt Γ * (∑ c ∈ Γ, |(aux_sym_61 q c : ℝ) - m q Γ|) / #Γ ≤ K₁ * Δ q ∧
      κ ≤ ∑ Γ ∈ T with R₀ ≤ #Γ, wt Γ *
        #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * aux_sym_61 q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2

end AuxNs3019.AuxNs6261

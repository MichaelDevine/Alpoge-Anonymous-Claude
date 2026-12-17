module

public import Proofs.Measure.MeasureZmodPrimeNonempty9
public import Proofs.General.AuxModule39
public import Proofs.Measure.MeasureIntegrableIntegralDefs14

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (auxDef_12226 aux_sym_10283)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory Polynomial

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020

section AuxNs1114

variable {p : ℕ} [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p)

def aux_sym_10166 {Γ : Type} (Z : aux_sym_1797 → Γ) (y : W.M.F) : Prop := auxDef_12226 W y ∧ aux_sym_34 Z y

structure AuxNs1114 (n : ℕ) (η : ℝ) (Λ : Finset ℝ) where
  comb : ∀ {σ : Type} [Fintype σ], (σ → aux_sym_1797 → ZMod (p ^ n)) → (σ × Λ × Fin n → ℝ≥0) →
    W.M.F
  aux_sym_10549 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a b,
    AuxNs2909 (fun ω α => E α ω) → comb E (a + b) = comb E a ⊞₂ comb E b
  aux_sym_9718 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) (t : ℝ≥0)
    a, AuxNs2909 (fun ω α => E α ω) → comb E (t • a) = t • comb E a
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a b,
    AuxNs2909 (fun ω α => E α ω) →
    aux_sym_6129 (comb E a) (comb E b) =
      ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * aux_sym_197 η
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → aux_sym_1797 → ZMod (p ^ n))
    (i : τ ↪ σ) a, AuxNs2909 (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    comb E a = comb (E ∘ i) fun q => a (i q.1, q.2)
  aux_sym_2144 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a (g : auxDef_4947),
    AuxNs2909 (fun ω α => E α ω) → g • comb E a = comb (fun α => E α ∘ g.1.symm) a
  aux_sym_606 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E E' : σ → aux_sym_1797 → ZMod (p ^ n)) a,
    AuxNs2909 (fun ω α => E α ω) → AuxNs2909 (fun ω α => E' α ω) →
    (∀ α l (j : Fin n), a (α, l, j) ≠ 0 →
      ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E α ω - E' α ω) →
    comb E a = comb E' a
  aux_sym_4519 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a (α γ : σ)
    (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) (i : Fin 2), α ≠ γ → AuxNs2909 (fun ω α => E α ω) →
    (∀ l (m : ℕ), ∑ j : Fin n, (if m + i ≤ (j : ℕ) then a (α, l, j) else 0) ≤
      ∑ j : Fin n, if m ≤ (j : ℕ) then a (γ, l, j) else 0) →
    comb (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω)
      a = comb E a
  zmod_fld_5 : ∀ {Δ : Type} (E : aux_sym_1797 → ZMod (p ^ n)) (Z : aux_sym_1797 → Δ) (κ : Δ → ZMod (p ^ n)) a
    (ϱ : ℝ≥0), AuxNs2909 E → Indep E Z → (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    comb (fun _ : Unit => fun ω => E ω + κ (Z ω)) a ⊞₂ ϱ • aux_sym_9505 W Z =
      comb (fun _ : Unit => E) a ⊞₂ ϱ • aux_sym_9505 W Z
  mass : ∀ (E : aux_sym_1797 → ZMod (p ^ n)) a, AuxNs2909 E →
    aux_sym_6129 (comb (fun _ : Unit => E) a) (aux_sym_9505 W E) = ∑ l, ∑ j, (a ((), l, j) : ℝ) * (j + 1) * aux_sym_197 η
  zmod_fld_6 : ∀ {Δ : Type} (E : aux_sym_1797 → ZMod (p ^ n)) (Z : aux_sym_1797 → Δ) a, AuxNs2909 E → Indep E Z →
    aux_sym_6129 (comb (fun _ : Unit => E) a) (aux_sym_9505 W fun ω => (E ω, Z ω)) =
      ∑ l, ∑ j, (a ((), l, j) : ℝ) * (j + 1) * aux_sym_197 η
  aux_sym_778 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a,
    AuxNs2909 (fun ω α => E α ω) → auxDef_12226 W (comb E a)
  prod : ∀ {σ Δ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) (Z : aux_sym_1797 → Δ)
    a b (y y' : W.M.F), AuxNs2909 (fun ω α => E α ω) → Indep (fun ω α => E α ω) Z →
    aux_sym_10166 W Z y → aux_sym_10166 W Z y' →
    dist (comb E a ⊞₂ y) (comb E b ⊞₂ y') ^ 2 = dist (comb E a) (comb E b) ^ 2 + dist y y' ^ 2
  pos : ∀ {Δ : Type} (E : aux_sym_1797 → ZMod (p ^ n)) (Z : aux_sym_1797 → Δ) a (y : W.M.F), AuxNs2909 E → Loc Z →
    aux_sym_10166 W Z y → 0 ≤ aux_sym_6129 (comb (fun _ : Unit => E) a) y
  moment : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a (k : ℕ),
    AuxNs2909 (fun ω α => E α ω) → Integrable (fun t : ℝ => t ^ (2 * k)) (comb E a).aux_decl_3 ∧
      ∫ t, t ^ (2 * k) ∂(comb E a).aux_decl_3 ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * aux_sym_2804 (comb E a) ^ (2 * k)
  aux_sym_2000 : ∀ (E E' : aux_sym_1797 → ZMod (p ^ n)) a (ϱ : ℝ≥0), AuxNs2909 E → AuxNs2909 E' →
    (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    dist (comb (fun _ : Unit => E) a) (comb (fun _ : Unit => E') a) ≤
      4 * ϱ * √(H fun ω => E ω - E' ω)
  mean : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a,
    AuxNs2909 (fun ω α => E α ω) → (comb E a).aux_sym_181 = 0
  unit : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a
    (β : σ → (ZMod (p ^ n))ˣ), AuxNs2909 (fun ω α => E α ω) → comb (fun α ω => β α * E α ω) a = comb E a

variable {W}

open Classical in
def AuxNs1114.AuxNs3026 {n η Λ} (𝒥 : AuxNs1114 W n η Λ) (l : Λ) (j : Fin n) (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n))
    (s : OnePoint (ZMod p)) : W.M.F :=
  𝒥.comb (match s with
      | OnePoint.infty => ![E₂, E₁]
      | (s : ZMod p) => ![fun ω => E₁ ω + s.val * E₂ ω, E₂])
    fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0

open Classical in
def AuxNs1114.zmodDistNnrealDef_4 {n η Λ} (𝒥 : AuxNs1114 W n η Λ) : Prop :=
  ∀ (l : Λ) (j : Fin n) (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (N : Finset (OnePoint (ZMod p)))
    (s : OnePoint (ZMod p)), AuxNs2909 (fun ω => (E₁ ω, E₂ ω)) → 3 ≤ N.card →
    let h := aux_sym_10283 p (N.map (aux_sym_138 p))
      (fun v => (lo η l).toNNReal • 𝒥.AuxNs3026 l j E₁ E₂ (Function.invFun (aux_sym_138 p) v)) (aux_sym_138 p s)
    aux_sym_2804 h ^ 2 = N.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * aux_sym_197 η -
            2 * N.card * lo η l * (aux_sym_231 η l - lo η l) + (aux_sym_231 η l ^ 2 - lo η l ^ 2) ∧
    dist h (((N.card : ℝ≥0) * (lo η l).toNNReal) • 𝒥.AuxNs3026 l j E₁ E₂ s) ^ 2 =
      aux_sym_231 η l ^ 2 - lo η l ^ 2

end AuxNs1114

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256

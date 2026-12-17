import Proofs.Topology.ZmodPrimeTendsto
import Proofs.Measure.MeasureZmodEventuallyDefs4

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.G
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_4249.AuxNs4096 (aux_sym_7815 aux_sym_2678 AuxStruct286)

def zmodPrimeListDef (X : aux_sym_2678) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) {V : Type}
    (𝒲 : List (aux_sym_7815 (AuxNs4792 ι V) × aux_sym_7815 (AuxNs4792 ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) → (∀ q ∈ 𝒲, q.1.AuxNs366 (AuxNs4792.AuxNs149 k) ∧ q.2.AuxNs366 (AuxNs4792.AuxNs149 k)) → 0 < η →
    ∃ (s : AuxStruct286) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p)
      (ζ : AuxNs1028.AuxNs5297 W n) (σ : ℝ) (E : AuxStruct196 dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ n)) (y : V → ι → ℤ),
      X p W n ζ (σ ^ 2) → aux_sym_1256.AuxNs2909 (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      v₀ ≤ zmodEvalDef s ζ E σ ∧ ∀ q ∈ 𝒲,
        |AuxStruct315.rel (aux_sym_7206 s ζ E σ y q.1) (aux_sym_7206 s ζ E σ y q.2) - zmodEvalDef s ζ E σ * aux_sym_8177 p dep (s.N * σ) y q.1 q.2|
          ≤ η * zmodEvalDef s ζ E σ

def nnrealDef_55 (X : aux_sym_2678) : Prop :=
  ∀ (R : AuxNs6363) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0), Nonempty ι →
    (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) → Nonempty (AuxNs4822 dep X R τ)
def auxDef_3267 (X : aux_sym_2678) : Prop := (∀ R : AuxNs6363, 0 < R.n → Nonempty (AuxNs4096.AuxNs392 X R)) → nnrealDef_55 X

def eventuallyNnrealListDef (X : aux_sym_2678) : Prop :=
  ∀ (R : AuxNs6363) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0) (W : AuxNs4822 dep X R τ) (k : ℕ)
    {V : Type} (Y : V → ι → auxDef_283) (𝒲 : List (aux_sym_7815 (AuxNs4792 ι V) × aux_sym_7815 (AuxNs4792 ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l) → (∀ v, AuxNs331 R τ (Y v)) →
    (∀ q ∈ 𝒲, q.1.AuxNs366 (AuxNs4792.AuxNs149 k) ∧ q.2.AuxNs366 (AuxNs4792.AuxNs149 k)) → 0 < η →
    ∃ s : AuxStruct286, ∀ᶠ p in R.filterComapDef, ∃ ℓ > 0, ∀ q ∈ 𝒲,
      |AuxStruct315.rel (W.eval s Y q.1) (W.eval s Y q.2) - ℓ * aux_sym_8177 (p.2 : ℕ) dep (s.N * W.σ p) (fun v l => Y v l p.1) q.1 q.2|
        ≤ η * ℓ
def auxDef_1698 (X : aux_sym_2678) : Prop := zmodPrimeListDef X → eventuallyNnrealListDef X

def auxDef_8869 {ι V : Type} (Y : V → ι → auxDef_283) (z : V) (ϖ : ι) : ℕ → ℕ := fun i => (Y z ϖ i).toNat

def AuxNs2484 (X : aux_sym_2678) : Prop :=
  ∀ (R : AuxNs6363) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0) (W : AuxNs4822 dep X R τ) (s : AuxStruct286)
    (k : ℕ) {V : Type} (Y : V → ι → auxDef_283) (o : V) (small : Set V) (r : AuxNs441 ι V),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) →
    (∀ v, AuxNs331 R τ (Y v)) → Y o = 0 → (∀ v ∈ small, logDef_61 R (Y v)) →
    r.S.AuxNs366 (AuxNs4792.AuxNs149 k) → (r.K o).AuxNs366 (fun a => a.AuxNs149 k ∧ a.AuxStruct101 small) →
    (∀ l, r.ω l = τ l ∨ r.ω l = 0 ∧ Y r.z l = 0) →
    (∀ f ∈ r.pl, dep f.ϖ = 1 ∧ 0 ≤ f.g ∧ (∀ i, 0 < Y r.z f.ϖ i) ∧ (aux_sym_360.fin (auxDef_8869 Y r.z f.ϖ)).AuxNs149 R ∧
      0 < (aux_sym_360.fin (auxDef_8869 Y r.z f.ϖ)).depth R ∧ 2 * (aux_sym_360.fin (auxDef_8869 Y r.z f.ϖ)).depth R < τ f.ϖ) →
    r.pl.Pairwise (fun f f' => (aux_sym_360.fin (auxDef_8869 Y r.z f.ϖ)).AuxNs5081 R (.fin (auxDef_8869 Y r.z f'.ϖ))) →
    ((r.pl.map fun f => (aux_sym_360.fin (auxDef_8869 Y r.z f.ϖ)).depth R * f.g).sum - r.γ) *
        AuxStruct315.rel (W.eval s Y r.S) (W.eval s Y (r.K o)) ≤
      (r.pl.map fun f => (aux_sym_360.fin (auxDef_8869 Y r.z f.ϖ)).depth R * f.g *
        (AuxStruct315.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          AuxStruct315.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))).sum

def AuxNs3792 (T : AuxNs4834) (J : ℝ) (y : T.V → T.ι → ℤ) (M : ℤ) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
    T.primeSumDef_5 p N y fun v l => aux_sym_17 (y v l) / J
def auxDef_4707 (T : AuxNs4834) : Prop :=
  ∀ (J : ℕ → ℝ) (y : ℕ → T.V → T.ι → ℤ) (M : ℕ → ℤ),
    (∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i) ∧ M i ≠ 0 ∧ aux_sym_17 (M i) ≤ T.k * J i) → ∃ i, AuxNs3792 T (J i) (y i) (M i)

def auxDef_13123 (X : aux_sym_2678) : Prop := nnrealDef_55 X → eventuallyNnrealListDef X → AuxNs2484 X → ∀ T : AuxNs4834, T.AuxNs406 → auxDef_4707 T

end aux_sym_5167.G

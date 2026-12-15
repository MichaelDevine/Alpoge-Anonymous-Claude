import Proofs.CoreArithmetic.GModWittSubspaceNs122
import Proofs.ConvexMeasure.MatrixLinearNs1650CombinatoricsGraphNs34

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.G
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs WittSubspaceNs304 CoreArithmeticNs3364)

def PrimeStruct62 (X : WittSubspaceNs304) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) {V : Type}
    (𝒲 : List (ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V) × ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) → (∀ q ∈ 𝒲, q.1.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k) ∧ q.2.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k)) → 0 < η →
    ∃ (s : CoreArithmeticNs3364) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p)
      (ζ : Heights.SchemesCurvesNs758 W n) (σ : ℝ) (E : MatrixLinearNs1586 dep → MatrixLinearNs370.towerBound → ZMod (p ^ n)) (y : V → ι → ℤ),
      X p W n ζ (σ ^ 2) → MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      v₀ ≤ zmodDef_352 s ζ E σ ∧ ∀ q ∈ 𝒲,
        |ConvexMeasureNs2062.rel (zmodDef_250 s ζ E σ y q.1) (zmodDef_250 s ζ E σ y q.2) - zmodDef_352 s ζ E σ * IsConvexMeasureLePred102 p dep (s.N * σ) y q.1 q.2|
          ≤ η * zmodDef_352 s ζ E σ

def IsCoreArithmeticLePred124 (X : WittSubspaceNs304) : Prop :=
  ∀ (R : ConvexMeasureNs2052) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0), Nonempty ι →
    (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) → Nonempty (CoreArithmeticModNs2 dep X R τ)
def IsCoreArithmeticLtPred18 (X : WittSubspaceNs304) : Prop := (∀ R : ConvexMeasureNs2052, 0 < R.n → Nonempty (MatrixLinearNs1650.CombinatoricsGraphNs34 X R)) → IsCoreArithmeticLePred124 X

def IsCoreArithmeticExistsPred386 (X : WittSubspaceNs304) : Prop :=
  ∀ (R : ConvexMeasureNs2052) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0) (W : CoreArithmeticModNs2 dep X R τ) (k : ℕ)
    {V : Type} (Y : V → ι → convexMeasureDef_58) (𝒲 : List (ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V) × ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l) → (∀ v, MatrixLinearNs106 R τ (Y v)) →
    (∀ q ∈ 𝒲, q.1.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k) ∧ q.2.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k)) → 0 < η →
    ∃ s : CoreArithmeticNs3364, ∀ᶠ p in R.primeDef_32, ∃ ℓ > 0, ∀ q ∈ 𝒲,
      |ConvexMeasureNs2062.rel (W.eval s Y q.1) (W.eval s Y q.2) - ℓ * IsConvexMeasureLePred102 (p.2 : ℕ) dep (s.N * W.σ p) (fun v l => Y v l p.1) q.1 q.2|
        ≤ η * ℓ
def IsCoreArithmeticEqPred340 (X : WittSubspaceNs304) : Prop := PrimeStruct62 X → IsCoreArithmeticExistsPred386 X

def coreArithmeticDef_1856 {ι V : Type} (Y : V → ι → convexMeasureDef_58) (z : V) (ϖ : ι) : ℕ → ℕ := fun i => (Y z ϖ i).toNat

def CoreArithmeticNs1428 (X : WittSubspaceNs304) : Prop :=
  ∀ (R : ConvexMeasureNs2052) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0) (W : CoreArithmeticModNs2 dep X R τ) (s : CoreArithmeticNs3364)
    (k : ℕ) {V : Type} (Y : V → ι → convexMeasureDef_58) (o : V) (small : Set V) (r : WittSubspaceNs74 ι V),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) →
    (∀ v, MatrixLinearNs106 R τ (Y v)) → Y o = 0 → (∀ v ∈ small, IsLogAbsZmodEqZeroPred R (Y v)) →
    r.S.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k) → (r.K o).CoreArithmeticNs186 (fun a => a.ConvexMeasureSitesNs2 k ∧ a.ArtinGaloisNs846 small) →
    (∀ l, r.ω l = τ l ∨ r.ω l = 0 ∧ Y r.z l = 0) →
    (∀ f ∈ r.pl, dep f.ϖ = 1 ∧ 0 ≤ f.g ∧ (∀ i, 0 < Y r.z f.ϖ i) ∧ (CoreArithmeticNs226.fin (coreArithmeticDef_1856 Y r.z f.ϖ)).ConvexMeasureSitesNs2 R ∧
      0 < (CoreArithmeticNs226.fin (coreArithmeticDef_1856 Y r.z f.ϖ)).depth R ∧ 2 * (CoreArithmeticNs226.fin (coreArithmeticDef_1856 Y r.z f.ϖ)).depth R < τ f.ϖ) →
    r.pl.Pairwise (fun f f' => (CoreArithmeticNs226.fin (coreArithmeticDef_1856 Y r.z f.ϖ)).ArtinGaloisNs2326 R (.fin (coreArithmeticDef_1856 Y r.z f'.ϖ))) →
    ((r.pl.map fun f => (CoreArithmeticNs226.fin (coreArithmeticDef_1856 Y r.z f.ϖ)).depth R * f.g).sum - r.γ) *
        ConvexMeasureNs2062.rel (W.eval s Y r.S) (W.eval s Y (r.K o)) ≤
      (r.pl.map fun f => (CoreArithmeticNs226.fin (coreArithmeticDef_1856 Y r.z f.ϖ)).depth R * f.g *
        (ConvexMeasureNs2062.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          ConvexMeasureNs2062.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))).sum

def SchemesCurvesNs540 (T : WittSubspaceNs848) (J : ℝ) (y : T.V → T.ι → ℤ) (M : ℤ) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
    T.IsPrimeLePred104 p N y fun v l => artinGaloisDef (y v l) / J
def IsCoreArithmeticExistsPred180 (T : WittSubspaceNs848) : Prop :=
  ∀ (J : ℕ → ℝ) (y : ℕ → T.V → T.ι → ℤ) (M : ℕ → ℤ),
    (∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i) ∧ M i ≠ 0 ∧ artinGaloisDef (M i) ≤ T.k * J i) → ∃ i, SchemesCurvesNs540 T (J i) (y i) (M i)

def IsCoreArithmeticEqPred2820 (X : WittSubspaceNs304) : Prop := IsCoreArithmeticLePred124 X → IsCoreArithmeticExistsPred386 X → CoreArithmeticNs1428 X → ∀ T : WittSubspaceNs848, T.MatrixLinearNs126 → IsCoreArithmeticExistsPred180 T

end Arithmetic2.G

import Proofs.CoreArithmetic.MatrixLinearNs1664CoreArithmetic2104
import Proofs.MatrixLinear.ConstantTupleConstantSizeC
import Proofs.CoreArithmetic.CoreArithmeticNs2322ArtinGaloisNs1088

namespace Arithmetic2.EffectiveAbcEngine
def coreArithmeticDef_2584 (b : ℕ) : ℕ := 2 * Nat.sqrt (Nat.log 2 (6 * b) + 1) + 3
def coreArithmeticDef_2604 (c n E : ℕ) : ℕ := 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * coreArithmeticDef_2584 (c * n) ^ 2) *
  (128 * n ^ 3 * coreArithmeticDef_2584 (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n)
def coreArithmeticDef_2104 (L : ℕ → ℕ → ℕ) (c n E k : ℕ) : ℕ := L n ((k + 1) * coreArithmeticDef_2604 c n E ^ 2)
def coreArithmeticDef_2032 (s k : ℕ) : ℕ := (2 * k + 2) ^ (4 * s + 12)
def coreArithmeticDef_868 (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a) n (coreArithmeticDef_2032 s k) (MatrixLinearNs1664.coreArithmeticDef_2322 a s n k) + 1) * MatrixLinearNs1664.coreArithmeticDef_2322 a s n k
def coreArithmeticDef_2280 (L : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ := MatrixLinearNs1664.coreArithmeticDef_2768 (coreArithmeticDef_868 (coreArithmeticDef_2104 L))
end Arithmetic2.EffectiveAbcEngine

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville PlacedTensorLiouville.Heights E
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 (CoreArithmeticNs16 submoduleDef_258 IsSubmoduleAbsLtPred2 submoduleDef_36 wittSubspaceDef_564 wittDef_82 ev)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section CMFieldProperties
variable {ι V : Type}
def convexMeasureDef_214 (w : V) (ws : List V) (T : Finset ι) (x : ℝ) : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V) :=
  .coreArithmeticDef_30 (.atom (.t w T x)) (ws.map fun v => .atom (.t v T x))
def absDef_202 (e : ℝ) : CoreArithmeticNs2806 ι V → CoreArithmeticNs2806 ι V
  | .t z T θ => .t z T ((1 - e) * θ - e)
  | .c ω γ => .c ω ((1 - e) * γ + e)
def absDef_424 (x : ℝ) : CoreArithmeticNs2806 ι V → Prop
  | .t _ _ θ => x ≤ θ
  | .c _ _ => True
def combinatorics_graph_lt_lem_2 (polynomial_rings_prop_lem_952 : V → ℝ) (r : WittSubspaceNs74 ι V) : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V) := .atom (.t r.z r.T (polynomial_rings_prop_lem_952 r.z))

structure PrimePrimeStruct8 [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N e : ℝ) (k : ℕ)
    (y : V → ι → ℤ) (len : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V) → ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V) → ℝ) : Prop where
  nonneg : ∀ x x', 0 ≤ len x x'
  triangle : ∀ x x' x'', len x x'' ≤ len x x' + len x' x''
  inf_le : ∀ x x' x'', len x (x' ⊓ x'') ≤ len x x' + len x x''
  upper : ∀ (z w : V) (ws : List V) (T T' : Finset ι) (a c : ℝ), T.Nonempty → T ⊆ T' →
    (∀ F ∈ IsSubmoduleAbsLtPred2 p dep (AlgClosureLoc6 p) 1 ((1 + 3 * e) * N),
      (∀ v ∈ w :: ws, F ∈ submoduleDef_36 dep (AlgClosureLoc6 p) (wittDef_82 p (AlgClosureLoc6 p) (y v)) (wittSubspaceDef_564 T) ((c - a - 2 * e) * N)) →
      ev (AlgClosureLoc6 p) dep (wittDef_82 p (AlgClosureLoc6 p) (y z)) F = 0) →
    len (.atom (.t z T' a)) (convexMeasureDef_214 w ws T c) ≤ 1 / k
  lower : ∀ (z : V) (T : Finset ι) (a : ℝ) (K : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) (F : CoreArithmeticNs16 (AlgClosureLoc6 p) dep), T.Nonempty → 3 * e ≤ a →
    K.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k) → absDef_456 K ≤ k → ev (AlgClosureLoc6 p) dep (wittDef_82 p (AlgClosureLoc6 p) (y z)) F ≠ 0 →
    (∀ G ∈ IsSubmoduleAbsLtPred2 p dep (AlgClosureLoc6 p) 1 (3 * e * N), ∃ h : F * G ∈ submoduleDef_258 p dep (AlgClosureLoc6 p) N,
      (⟨F * G, h⟩ : submoduleDef_258 p dep (AlgClosureLoc6 p) N) ∈ ConstantTuple.submoduleAbsDef_12 p dep N y K) →
    1 ≤ len (.atom (.t z T a)) K
end CMFieldProperties

def ConvexMeasureNs1770 (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n c E : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ c → 4 ≤ E → ∃ s : CoreArithmeticNs3364, s.A ≤ F c n E ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F c n E * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (ζ : SchemesCurvesNs758 W n) (σ : ℝ)
      (X : G.MatrixLinearNs1586 dep → MatrixLinearNs370.towerBound → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ) (k : ℕ), 0 < k →
      MatrixLinearNs1650.PolynomialRingsNs34 ζ (σ ^ 2) → MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => X α ω) → ((k + 1) * F c n E ^ 2 : ℕ) ≤ σ → σ ^ 3 ≤ p →
      PrimePrimeStruct8 p dep ((1 - 1 / E) * (s.N * σ)) (1 / E) k y fun x x' => F c n E *
        ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ X σ y (x.map (absDef_202 (1 / E)))) (G.zmodDef_250 s ζ X σ y (x'.map (absDef_202 (1 / E))))

section PolynomialRingsStruct454
variable (T : WittSubspaceNs848) (polynomial_rings_prop_lem_952 : T.V → ℝ)
def IsCoreArithmeticLePred464 (len : ArtinGaloisJoinNs (CoreArithmeticNs2806 T.ι T.V) → ArtinGaloisJoinNs (CoreArithmeticNs2806 T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (u η : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ - u) * len (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (len (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) f.P + len (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) (.atom (.t r.z {f.ϖ} r.θ)))).sum + η
def IsPrimeZmodExistsPred8 (s : CoreArithmeticNs3364) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → artinGaloisDef M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, CoprimeLogStruct T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : MatrixLinearNs370.primeZmodDef_40 p) (ζ : SchemesCurvesNs758 W T.n)
      (σ : ℝ) (X : G.MatrixLinearNs1586 T.dep → MatrixLinearNs370.towerBound → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ MatrixLinearNs1650.PolynomialRingsNs34 ζ (σ ^ 2) ∧
      MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => X α ω) ∧ m ≤ σ ∧ σ ^ 3 ≤ p ∧
      ∀ y', (∀ v, IsPolynomialRingsEqPred136 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
        IsCoreArithmeticLePred464 T polynomial_rings_prop_lem_952 (fun x x' => ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ X σ y' x) (G.zmodDef_250 s ζ X σ y' x'))
          (fun v l => artinGaloisDef (y v l) / J) 0 (1 / m)
def IsPrimeExistsPred30 (e : ℝ) (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ M : ℤ, M ≠ 0 → artinGaloisDef M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y a, CoprimeLogStruct T Q J q y a → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ T.k < p ∧ T.k ≤ N ∧
      N ^ 3 ≤ p ∧ ∀ y', (∀ v, IsPolynomialRingsEqPred136 q ((p : ℤ) ^ T.n) (y v) (a v) (y' v)) → ∃ len,
        PrimePrimeStruct8 p T.dep N e T.k y' len ∧ IsCoreArithmeticLePred464 T polynomial_rings_prop_lem_952 len (fun v l => artinGaloisDef (y v l) / J) (2 * e) (1 / T.k)
def IsCoreArithmeticLePred260 (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, 2 * e ≤ polynomial_rings_prop_lem_952 r.z ∧ polynomial_rings_prop_lem_952 r.z ≤ T.k ∧ 2 * e ≤ r.θ ∧ (r.K T.o).CoreArithmeticNs186 (absDef_424 (2 * e))
end PolynomialRingsStruct454

def IsCoreArithmeticLePred466 (L : ℕ → ℕ → ℕ) : Prop := ∀ (T : WittSubspaceNs848) (polynomial_rings_prop_lem_952 : T.V → ℝ) (s : CoreArithmeticNs3364) (m : ℕ) (J : ℝ),
  CoreArithmeticNs2322.MatrixLinearNs104 T s m → (∀ r ∈ T.rules, 0 ≤ polynomial_rings_prop_lem_952 r.z ∧ polynomial_rings_prop_lem_952 r.z ≤ T.k) → L T.n m ≤ J → IsPrimeZmodExistsPred8 T polynomial_rings_prop_lem_952 s m (L T.n m) J
def IsCardLePred94 (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (T : WittSubspaceNs848) (polynomial_rings_prop_lem_952 : T.V → ℝ) (c E : ℕ), T.MatrixLinearNs126 →
  (∀ l, T.τ l ≤ 1) → Fintype.card T.ι ≤ c → 4 ≤ E → IsCoreArithmeticLePred260 T polynomial_rings_prop_lem_952 (1 / E) →
  IsPrimeExistsPred30 T polynomial_rings_prop_lem_952 (1 / E) (F c T.n E T.k) (F c T.n E T.k)

def IsCoreArithmeticEqPred2692 : Prop := CoreArithmeticNs128.IsLogCardExistsPred6 → IsCoreArithmeticLePred466 CoreArithmeticNs128.coreArithmeticDef_1198
def IsCoreArithmeticEqPred2650 : Prop := ConvexMeasureNs1770 coreArithmeticDef_2604 → ∀ L, IsCoreArithmeticLePred466 L → IsCardLePred94 (coreArithmeticDef_2104 L)
def IsCoreArithmeticEqPred126 : Prop :=
  PolynomialRingsNs1992.IsMvpolyPolyPrimeLePred4 PolynomialRingsNs1992.abelianHeightsDef_770 → ∀ F, IsCardLePred94 F → MatrixLinearNs1664.IsCoreArithmeticPropPred82 IsPrimeCoprimeSumExistsPred (coreArithmeticDef_868 F)
def IsCoreArithmeticLePred156 : Prop := MatrixLinearNs1664.IsCoreArithmeticLePred398 → ∀ (L : ℕ → ℕ → ℕ) (K j : ℕ), 2 ≤ j → 1 ≤ K →
  (∀ m, 2 ^ (MatrixLinearNs1664.depth j + 1) ^ 2 ≤ m → L (MatrixLinearNs1664.depth j + 1) m ≤ m ^ K) →
  MatrixLinearNs1664.abelianHeightsDef_622 (coreArithmeticDef_2280 L) j ≤ 2 ^ (2 ^ 28 * j ^ 2 * (j + 300) * (MatrixLinearNs1664.depth j + 1) ^ 2 * K)

end Arithmetic2.EffectiveAbcEngine

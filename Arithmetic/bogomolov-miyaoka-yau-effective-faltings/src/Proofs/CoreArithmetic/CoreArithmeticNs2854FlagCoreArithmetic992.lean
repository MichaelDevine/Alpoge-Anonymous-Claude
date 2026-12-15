import Proofs.CoreArithmetic.CoreArithmeticNs2854GeneratorsCoreArithmeticGenerato
import Proofs.CoreArithmetic.Bounded2FinrankLog6
import Proofs.CoreArithmetic.AllDegreesFormZmodEqMeasurablePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Bounded2
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

def Bounded2.coreArithmeticDef_992 {σ : Type} {n : ℕ} (o : σ → ℕ) (q : σ × Fin n) : ℝ≥0 := if (q.2 : ℕ) + 1 = o q.1 then 1 else 0

namespace CoreArithmeticGeneratorsNs
variable {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n)
structure WittSubspaceNs36 : Prop where
  combinatorics_graph_le_lem_2790 : 100 ≤ L.U ∧ 0 < n ∧ 10 * n ≤ L.U
  lam : (L.U : ℝ) ^ 30 ≤ L.S.lam ∧ (L.S.lam : ℝ) ^ 2 / 3 ≤ L.S.κ ∧ L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2
  low : L.U ^ 15 * L.ρ ≤ L.S.CombinatoricsGraphNs470 ∧ (L.U : ℝ) ^ 16 * L.top ≤ L.S.AbelianHeightsNs490 ∧ L.S.mvpoly_poly_eq_lem_4 ≤ 1 ∧ 2 * L.U ^ 13 < L.S.pmin
  matrix_linear_le_lem_536 : (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.CombinatoricsGraphNs470 : ℝ) ^ 3) ≤ L.J
  coreArithmeticDef_1400 : (L.U : ℝ) ^ 15 * L.S.coreArithmeticDef_1400 ≤ L.μ₁ ∧ 40 * L.S.CombinatoricsGraphNs470 * ((L.U : ℝ) ^ 14 * L.top) / L.S.η ≤ L.μ₁ ∧
    (L.U : ℝ) ^ 15 * L.J ^ 2 ≤ L.μ₁ ∧ (L.U : ℝ) ^ 2 * L.μ₁ < L.S.card
  normDef_24 : 0 < L.π ∧ L.π ≤ 1 / 1000 ∧ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.artinGaloisDef_1300 - L.x) ≤ L.π ∧ 0 ≤ L.S.artinGaloisDef_1300 ∧ 1 ≤ L.N ∧
    ∀ p, 0 ≤ p → p ≤ 300 * L.π → L.U * L.N * L.S.coreArithmeticDef_620 p ≤ L.ε / 10
  size : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J ∧ finrankLogDef_16 A.F ≤ L.J ∧ 1 ≤ L.H ∧ L.U ≤ L.x
  core_arithmetic_eq_lem_20108 : PrimeCoprimeStruct A L.S.c₀ ∧ finrankLogDef_6 A.F ≤ L.H ∧ (L.U : ℝ) ^ 50 * L.top ≤ L.S.AbelianHeightsNs490 ∧ L.S.η ≤ 1
  aux : ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * L.U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ L.x) ∧ A.dim * L.μ₁ < 𝒬.card
def IsLogPrimeEqPred : ℝ := (L.S.lam : ℝ) ^ 2 * L.J / L.U
variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
def MatrixLinearNs1664 (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoreArithmeticNs16) (o : σ → ℕ) (D : ℝ) (c : ℕ) : Prop :=
  L.Lift z w (coreArithmeticDef_992 o) (L.S.κ * D + c * L.IsLogPrimeEqPred) c
structure ConvexMeasureNs326 (z : 𝒜 → ℝ) (o : σ → ℕ) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 + 1 ≤ L.N
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ α, L.x ≤ z α
  order : ∀ α, o α ≤ n
  sum : ∑ α, o α + n ≤ L.U
  ht : 4 * |D| ≤ L.U * L.J
  card_le_of_mvpoly_poly_lem_20 : c + 10 ≤ L.U
def CoreArithmeticNs3616 {B : Type} [Fintype B] (Z : 𝒜 → convexMeasureDef_52) (w : σ → 𝒜 → A.CoreArithmeticNs16) (top bot : B → σ) (Y : ℝ) (g : ℤ → SchemesCurvesNs400) : Prop :=
  ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∃ φ, MatrixLinearNs2764 (convexMeasureDef_90 (g N) Z) (matrix_linear_exists_lem_20 φ Z) L.π ∧ IsCoreArithmeticPropPred62 φ w (coreArithmeticDef_198 top bot (fun _ => N) w)
def ConvexMeasureNs1152 {B : Type} [Fintype B] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoreArithmeticNs16) (top bot : B → σ) (Y : ℝ) : Prop :=
  ∀ Z, ConvexMeasureNs2086 Z z 0 → ∃ g, L.CoreArithmeticNs3616 Z w top bot Y g
def IsCoreArithmeticLePred318 (z : ℝ) (c : ℕ) : Prop := ∀ j ≤ n, L.MatrixLinearNs1664 (fun _ : Unit => z) (fun _ _ : Unit => 1) (fun _ => j) (j * z) c
end CoreArithmeticGeneratorsNs

namespace Bounded2
def CombinatoricsGraphPairNs {σ B : Type} (top bot : B → σ) (o : σ → ℕ) : Prop :=
  Function.Injective (Sum.elim top bot) ∧ ∀ β, o (bot β) = o (top β) - 1
def cardDef_82 {σ B : Type} [Fintype B] (top : B → σ) (o : σ → ℕ) : ℕ := (Finset.univ.filter fun β => o (top β) ≠ 0).card
def coreArithmeticDef_556 {R 𝒜 σ : Type} [Mul R] (u : σ → R) (w : σ → 𝒜 → R) : σ → 𝒜 → R := fun α l => u α * w α l
def IsMatrixLinearIffPred80 {r : ℕ} (z ℓ : ℝ) (I : Finset (Fin r)) : ℝ := z - ℓ * I.card
structure IsMvpolyPolySumExistsPred (F : Type) [Field F] [NumberField F] (n : ℕ) where
  r : ℕ
  card : 2 ^ r ≤ 8 * Module.finrank ℚ F
  mon : Finset (Fin r) → 𝓞 F
  x : ℝ
  one : mon ∅ = 1
  flat : ∀ I, SumStruct134 n (mon I)
  le : (∀ I, logHeightFinrankDef_2 (mon I) ≤ x) ∧ 3 * x ≤ idealFinrankLogDef_2 n F
  val_fld_6678 : ∀ (y : 𝓞 F) (z : ℝ), SumStruct134 n y → logHeightFinrankDef_2 y ≤ z → 2 * x ≤ z → ∃ c : Finset (Fin r) → ℤ,
    y = ∑ I, (c I : 𝓞 F) * mon I ∧ (y = 0 → c = 0) ∧ ∀ I, |(c I : ℝ)| ≤ Real.exp (z + finrankLogDef_6 F - x)
def MatrixLinearNs1164 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n → Nonempty (IsMvpolyPolySumExistsPred F n)

def CoreArithmeticNs94 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.WittSubspaceNs36 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] (Z : 𝒜 → convexMeasureDef_52) (Z' : 𝒜' → convexMeasureDef_52) (φ : (𝒜 → ℤ) → 𝒜' → ℤ) (w : σ → 𝒜 → A.CoreArithmeticNs16) (w' : σ → 𝒜' → A.CoreArithmeticNs16)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F) (g : SchemesCurvesNs400) (k : ℝ≥0) (D e m : ℝ), 0 < k → A.ConvexMeasureReductionNs2 y → A.D y ≤ k * D →
  L.S.MatrixLinearCommNs Z w (k • a) y (k * e) (90 * L.π) m → L.S.ConvexMeasureNs1988 Z L.π → (∀ α, Loc (Z α)) → MatrixLinearNs2764 (convexMeasureDef_90 g (matrix_linear_exists_lem_20 φ Z)) Z' L.π →
  IsCoreArithmeticPropPred62 φ w' w → Fintype.card 𝒜' ≤ L.N → ∑ q, (a q : ℝ) ≤ L.U →
  ∃ y', A.ConvexMeasureNs4 L.ρ D y' ∧ L.S.MatrixLinearCommNs Z' w' a y' (e + L.ε / 2) (100 * L.π) m
def CoreArithmeticNs3218 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.WittSubspaceNs36 → (∀ z, L.x ≤ z → L.Base z → ∀ j, L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1)
    (Pi.single ((), j) 1) 0 1) ∧ ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoreArithmeticNs16),
  ((∀ P, ConvexMeasureNs2250 P w) → L.Lift z w 0 0 0) ∧ ∀ (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ), L.Lift z w a D c →
    (∀ D' c', D + c * L.h ≤ D' + (c' : ℕ) * L.h → c ≤ c' → L.Lift z w a D' c') ∧
    (∀ {τ : Type} [Fintype τ] (f : τ → σ), Function.Injective f → (∀ q, q.1 ∉ Set.range f → a q = 0) →
      L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c) ∧
    ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜') (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.CoreArithmeticNs16), Function.Injective f →
      z' ∘ f = z → (∀ α v, sum_eq_lem_32 w' α v = sum_eq_lem_32 w α (v ∘ f)) → L.Lift z' w' a D c
def CombinatoricsGraphNs786 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.WittSubspaceNs36 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.CoreArithmeticNs16) (w' : σ' → 𝒜' → A.CoreArithmeticNs16) a a'
  (D D' : ℝ) (c c' : ℕ), 0 ≤ D → 0 ≤ D' → L.ConvexMeasureSitesNs2 (Sum.elim z z') (absDef_178 a a') (D + D') (c + c') → L.Lift z w a D c →
  L.Lift z' w' a' D' c' → L.Lift (Sum.elim z z') (absDef_190 w w') (absDef_178 a a') (D + D') (c + c' + 1)
def CoreArithmeticNs2532 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.WittSubspaceNs36 → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z' : 𝒜 → ℝ) (w : 𝒜 → A.CoreArithmeticNs16) (j : Fin n)
  (u : ℕ) (D : ℝ) (c : ℕ), L.ConvexMeasureSitesNs2 (Sum.elim z z') (wittSubspaceDef_758 j) D c → (∀ α, z' α + 2 * L.x ≤ z α) → 0 < u →
  Real.log u ≤ L.J → L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (wittSubspaceDef_758 j) D c →
  L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => u * w l)) (wittSubspaceDef_758 j)
    (D + L.κ₁ * Real.log u) (c + 1)
def WittSubspaceNs608 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.WittSubspaceNs36 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {σ' : Type} [Fintype σ']
  [DecidableEq σ'] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoreArithmeticNs16) (w' : σ' → 𝒜 → A.CoreArithmeticNs16) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (k : σ' → 𝒜 → ℤ)
  (D : ℝ) (c : ℕ), L.ConvexMeasureSitesNs2 z a D c → Fintype.card σ' ≤ L.U → (∀ α β, sum_eq_lem_32 w α (k β) = 0) →
  (Matrix.of fun β β' => sum_eq_lem_32 w' β (k β')).det ≠ 0 → logNorm (Matrix.of fun β β' => sum_eq_lem_32 w' β (k β')).det ≤ L.J ^ 2 →
  (∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) → L.Lift z (Sum.elim w w') a D c →
  L.Lift z w (fun q => a (.inl q.1, q.2)) D (c + 1)
def CoreArithmeticNs1082 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.WittSubspaceNs36 → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z₁ : 𝒜 → ℝ) (w : 𝒜 → A.CoreArithmeticNs16)
  (a : Unit × Fin n → ℝ≥0) (u : ℕ) (D : ℝ) (c : ℕ), L.ConvexMeasureSitesNs2 (Sum.elim z₁ fun α => z α - Real.log u) a D c → 0 < u →
  (∀ α, Real.log u + L.x ≤ z₁ α ∧ z₁ α + L.x ≤ z α) →
  L.Lift (Sum.elim z₁ fun α => z α - Real.log u) (fun _ => Sum.elim w fun l => u * w l) a D c →
  L.Lift z (fun _ => w) a D (c + 1)

structure CoreArithmeticStruct388 {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) (P : A.CoreArithmeticInjNs2) {𝒜 σ B : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] [Fintype B] (w : σ → 𝒜 → A.CoreArithmeticNs16) (E : ConvexMeasureNs1482 A n P 𝒜) (top bot : B → σ) (o : σ → ℕ)
    (z : A.CoreArithmeticNs16 → (A.tensor_liouville_le_lem_2 P).M.F) : Prop where
  gram : ∀ s, IsUnit (P.2 s) → tensorLiouvilleDef_126 (z s) (z 0) = tac_step_4 S (coreArithmeticDef_992 o) 0 ^ 2 - cardDef_82 top o * S.κ
  polynomial_rings_mem_of_has_deriv_deriv_lem : ∀ (k Q : ℕ) (N : Fin k → ℤ) (u : Fin k → (A.tensor_liouville_le_lem_2 P).M.F) (s : A.CoreArithmeticNs16) (t : WittSubspaceNs46 P.1), IsUnit (Q : WittSubspaceNs46 P.1) →
    Q * t = P.2 s → Function.Injective (fun v => (N v : ZMod P.1)) → (∀ v, IsUnit (t - (N v : WittSubspaceNs46 P.1))) →
    ∑ v, tac_step_4 S (coreArithmeticDef_992 o) 0 * (tac_step_4 S (coreArithmeticDef_992 o) 0 - dist (u v) (z (N v * Q))) - cardDef_82 top o * S.κ ≤
      tensorLiouvilleDef_126 (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) u (coeffDef_52 t)) (z s)
  fibre : ∀ (k Q : ℕ) (N : Fin (k + 2) → ℤ) (c : Fin (k + 2) → ℝ≥0) (s : A.CoreArithmeticNs16) (t : WittSubspaceNs46 P.1), IsUnit (Q : WittSubspaceNs46 P.1) →
    Q * t = P.2 s → Function.Injective (fun v => (N v : ZMod P.1)) → (∀ v, IsUnit (t - (N v : WittSubspaceNs46 P.1))) → c 0 = 1 →
    c 1 = 1 → (∀ v, c v ≤ 1) → dist (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) (fun v => c v • z (N v * Q)) (coeffDef_52 t))
      ((∑ v, c v) • z s) ≤ √(2 * (cardDef_82 top o * S.κ))
def IsCoreArithmeticLePred190 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) (P : A.CoreArithmeticInjNs2) {𝒜 σ B : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype B] (w : σ → 𝒜 → A.CoreArithmeticNs16) (E : ConvexMeasureNs1482 A n P 𝒜) (top bot : B → σ) (o : σ → ℕ), P ∈ S.W →
  ConvexMeasureNs2250 P w → MatrixLinearNs1134 (fun ω α => E α ω) → CombinatoricsGraphPairNs top bot o → (∀ α, o α ≤ n) →
  CoreArithmeticStruct388 S P w E top bot o fun t => S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => t) w) (coreArithmeticDef_992 o) P E
def IsCardDegSumExistsPred : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) {σ : Type} [Fintype σ] [DecidableEq σ] (o : σ → ℕ),
  (∀ α, o α ≤ n) → tac_step_4 S (coreArithmeticDef_992 o) 0 ^ 2 = (∑ α, o α : ℕ) * S.κ ∧ ∑ q, (coreArithmeticDef_992 (n := n) o q : ℝ) ≤ (∑ α, o α : ℕ) ∧
  (∀ α l, core_arithmetic_eq_of_matrix_lem_476 (fun j : Fin n => coreArithmeticDef_992 o (α, j)) l = if l < o α then 1 else 0) ∧
  (∀ o' : σ → ℕ, (∀ α, o' α ≤ n) → polynomialRingsDef_1168 S (fun q => coreArithmeticDef_992 o q) (fun q => coreArithmeticDef_992 o' q) = (∑ α, min (o α) (o' α) : ℕ) * S.κ) ∧
  ∀ {B : Type} [Fintype B] (top bot : B → σ), CombinatoricsGraphPairNs top bot o →
    (∀ β, IsConvexMeasureLePred8 (fun j : Fin n => coreArithmeticDef_992 o (top β, j)) fun j => coreArithmeticDef_992 o (bot β, j)) ∧
    ∑ β, (mass_2 n S.κ (fun j => coreArithmeticDef_992 o (top β, j)) - mass_2 n S.κ fun j => coreArithmeticDef_992 o (bot β, j)) = cardDef_82 top o * S.κ
def IsMatrixDetNeZeroPred4 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) (P : A.CoreArithmeticInjNs2) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  [DecidableEq σ] (w : σ → 𝒜 → A.CoreArithmeticNs16) (E : ConvexMeasureNs1482 A n P 𝒜) (o : σ → ℕ) (g : Matrix σ σ A.CoreArithmeticNs16), P ∈ S.W → ConvexMeasureNs2250 P w →
  MatrixLinearNs1134 (fun ω α => E α ω) → (∀ α, o α ≤ n) → IsUnit (P.2 g.det) → (∀ α β, g α β ≠ 0 → o α ≤ o β) →
  ConvexMeasureNs2250 P (g * Matrix.of w) ∧ S.IsConvexMeasureExistsPred2 (g * Matrix.of w) (coreArithmeticDef_992 o) P E = S.IsConvexMeasureExistsPred2 w (coreArithmeticDef_992 o) P E
def IsCoreArithmeticIffPred104 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) (P : A.CoreArithmeticInjNs2) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  [DecidableEq σ] (Z : 𝒜 → convexMeasureDef_52) (w : σ → 𝒜 → A.CoreArithmeticNs16) (o : σ → ℕ) (y : A.M.F) (e p : ℝ), P ∈ S.W → (∀ α, o α ≤ n) →
  (∀ u : σ → A.CoreArithmeticNs16, (∀ α, IsUnit (P.2 (u α))) →
    (S.AbelianHeightsLogDerivNs P Z (coreArithmeticDef_556 u w) (coreArithmeticDef_992 o) y e p ↔ S.AbelianHeightsLogDerivNs P Z w (coreArithmeticDef_992 o) y e p)) ∧
  ∀ (α γ : σ) (N v M : ℤ), α ≠ γ → o γ ≤ o α → N * v = M → IsUnit (M : WittSubspaceNs46 P.1) →
    S.AbelianHeightsLogDerivNs P Z (coreArithmeticDef_198 (fun _ : Unit => α) (fun _ => γ) (fun _ => N) w) (coreArithmeticDef_992 o) y e p →
    S.AbelianHeightsLogDerivNs P Z (coreArithmeticDef_198 (fun _ : Unit => γ) (fun _ => α) (fun _ => v) (coreArithmeticDef_556 (Function.update 1 γ M) w))
      (coreArithmeticDef_992 (o ∘ Equiv.swap α γ)) y e p

def CombinatoricsGraphNs226 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.WittSubspaceNs36 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' B : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] [Fintype B] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.CoreArithmeticNs16) (w' : σ' → 𝒜' → A.CoreArithmeticNs16)
  (top : B → σ) (bot : B → σ') (Y : ℝ), Fintype.card 𝒜 + Fintype.card 𝒜' ≤ L.N →
  (∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∀ b, ∃ F : 𝒜 → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (z' b + 2 * L.x) ≤ Real.exp (z l)) ∧
    ∀ α, sum_eq_lem_32 w α F = ∑ β, if top β = α then N * w' (bot β) b else 0) →
  L.ConvexMeasureNs1152 (Sum.elim z z') (absDef_190 w w') (Sum.inl ∘ top) (Sum.inr ∘ bot) Y
def IsSumExistsPred148 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.WittSubspaceNs36 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → convexMeasureDef_52) (w : σ → 𝒜 → A.CoreArithmeticNs16) (o : σ → ℕ) (top bot : B → σ) (y : A.M.F) (g : Fin (L.U ^ 13) → SchemesCurvesNs400) (c : ℕ)
  (m : ℝ), (∀ α, o α ≤ n) → ∑ α, o α ≤ L.U → CombinatoricsGraphPairNs top bot o → A.ConvexMeasureNs4 L.ρ L.top y → L.S.ConvexMeasureNs2124 m (fun P => ConvexMeasureNs2250 P w ∧
    ∀ v : Fin (L.U ^ 13), L.S.AbelianHeightsLogDerivNs P Z (coreArithmeticDef_198 top bot (fun _ => (-((v : ℕ) + 1) : ℤ)) w) (coreArithmeticDef_992 o) (g v • y) (c * L.ε)
      (95 * L.π)) →
  ∃ C : A.CoreArithmeticNs2430 (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g v • y, ∀ s : A.CoreArithmeticNs16, logHeightFinrankDef_2 s ≤ 2 * L.J →
    (∀ v : ℕ, v < L.U ^ 13 → s ≠ (-(v + 1) : ℤ)) → A.ConvexMeasureNs4 (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.convex_measure_eq_lem_120 s) ∧
      L.S.MatrixLinearCommNs Z (coreArithmeticDef_198 top bot (fun _ => s) w) (((L.U ^ 13 : ℕ) : ℝ≥0) • coreArithmeticDef_992 o) (C.convex_measure_eq_lem_120 s)
        ((L.U : ℝ) ^ 13 * (c * L.ε + L.ε / 2)) (95 * L.π) (m + L.μ₁ / 2)
def WittSubspaceNs1018 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.WittSubspaceNs36 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B ι : Type} [Fintype B]
  [Fintype ι] (Z : 𝒜 → convexMeasureDef_52) (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoreArithmeticNs16) (o : σ → ℕ) (top bot : B → σ) (y y' : A.M.F) (g : ℤ → SchemesCurvesNs400)
  (t : ι → ℤ) (s : A.CoreArithmeticNs16) (Y : ℝ) (c : ℕ), ConvexMeasureNs2086 Z z 0 → L.ConvexMeasureNs326 z o 0 0 → c ≤ L.U → CombinatoricsGraphPairNs top bot o →
  A.ConvexMeasureNs4 L.ρ L.top y →
  L.S.MatrixLinearCommNs Z w (coreArithmeticDef_992 o) y (c * L.ε) (100 * L.π) (c * L.μ₁) → L.CoreArithmeticNs3616 Z w top bot Y g → Y ≤ 2 * L.J →
  Fintype.card ι ≤ L.U ^ 13 → (∀ i, t i ∣ ((L.U ^ 13).factorial : ℤ) ∧ |(t i : ℝ)| * (L.U : ℝ) ^ 13 ≤ Real.exp Y) →
  A.ConvexMeasureNs4 L.ρ ((L.U : ℝ) ^ 32 * L.top) y' → norm_integral_eq_of_measurable_lem y'.matrix_linear_eq_lem_3254 ≤ L.U * L.S.lam → s ≠ 0 → logHeightFinrankDef_2 s ≤ 2 * L.J →
  ∃ q : Nat.Primes, 2 * L.U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ L.x ∧ IsCoprime s ((q : ℕ) : A.CoreArithmeticNs16) ∧ ∀ m : ℕ, 0 < m →
    (A.mvpoly_poly_coeff_ne_zero_lem q).b y' ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) ≤ m * (tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 y'.matrix_linear_eq_lem_3254 + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3) ∧
    ∀ i, |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y →
      dist ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤ m * (5 * (L.U * L.ε))
def IsPrimeSumLePred : Prop := ∀ {A : ConvexMeasureReductionNs} (q : Nat.Primes) {ι : Type} [Fintype ι] (y y' h : A.M.F) (u : ι → A.M.F) (g : ι → SchemesCurvesNs400)
  (c : ι → ℝ≥0) (m : ℕ) (G r δ a b : ℝ), A.logPrimeDef_12 q ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) h ≤
    ∑ i, A.logPrimeDef_12 q ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) (u i) + G → norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 = r → (∀ i, dist (u i) (c i • g i • y) ≤ a) →
  (∀ i, dist ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • g i • y)) ≤ m * δ) →
  dist h ((∑ i, c i) • y') ≤ (∑ i, c i : ℝ≥0) * δ → (A.mvpoly_poly_coeff_ne_zero_lem q).b y' ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) ≤ m * b →
  A.D h ≤ ∑ i, A.D (u i) + G + m * Real.log (q : ℕ) * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r)
def CombinatoricsGraphNs724 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.WittSubspaceNs36 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoreArithmeticNs16) (o : σ → ℕ) (top bot : B → σ) (s : A.CoreArithmeticNs16) (Y D : ℝ) (c : ℕ), L.ConvexMeasureNs326 z o D c → CombinatoricsGraphPairNs top bot o →
  L.ConvexMeasureNs1152 z w top bot Y → logHeightFinrankDef_2 s + 2 * L.x ≤ Y → Y ≤ 2 * L.J → (∀ v : ℤ, |v| ≤ L.U ^ 13 → s ≠ v) → L.MatrixLinearNs1664 z w o D c →
  L.MatrixLinearNs1664 z (coreArithmeticDef_198 top bot (fun _ => s) w) o D (c + 1)
def CoreArithmeticNs2100 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.WittSubspaceNs36 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoreArithmeticNs16) (o : σ → ℕ) (α γ : σ) (Y D : ℝ) (c : ℕ), L.ConvexMeasureNs326 z o D (c - 5) → o γ + 1 = o α →
  L.ConvexMeasureNs1152 z w (fun _ : Unit => α) (fun _ => γ) Y → (L.U : ℝ) ^ 15 * L.x ≤ Y → Y ≤ 2 * L.J → L.MatrixLinearNs1664 z w o D c →
  L.MatrixLinearNs1664 z w (o ∘ Equiv.swap α γ) (D - Y) (c + 1)

def IsMatrixDetCardNeZeroPred : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.WittSubspaceNs36 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ)
  (w : σ → 𝒜 → A.CoreArithmeticNs16) (o : σ → ℕ) (D : ℝ) (c : ℕ), ((∀ P, ConvexMeasureNs2250 P w) → L.MatrixLinearNs1664 z w 0 0 0) ∧ (L.MatrixLinearNs1664 z w o D c →
    (∀ D' c', D ≤ D' → c ≤ c' → L.MatrixLinearNs1664 z w o D' c') ∧ L.MatrixLinearNs1664 z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) ∧
    (∀ g : Matrix σ σ A.CoreArithmeticNs16, (∀ α, o α ≤ n) → g.det ≠ 0 → logNorm g.det ≤ L.J → (∀ α β, g α β ≠ 0 → o α ≤ o β) →
      (∀ α, L.x ≤ z α) → Fintype.card 𝒜 ≤ L.N → L.MatrixLinearNs1664 z (g * Matrix.of w) o D (c + 1)) ∧
    (∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → σ), Function.Injective f → (∀ α, α ∉ Set.range f → o α = 0) →
      L.MatrixLinearNs1664 z (w ∘ f) (o ∘ f) D c) ∧
    (∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜) (w' : σ → 𝒜' → A.CoreArithmeticNs16), Function.Injective f →
      (∀ α v, sum_eq_lem_32 w α v = sum_eq_lem_32 w' α (v ∘ f)) → (∀ α, L.x ≤ z α) → Fintype.card 𝒜 ≤ L.N → (∀ α, o α ≤ n) →
      ∑ α, o α ≤ L.U → L.MatrixLinearNs1664 (z ∘ f) w' o D (c + 1)) ∧
    ∀ {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z' : 𝒜' → ℝ) (w' : σ' → 𝒜' → A.CoreArithmeticNs16) o' D' c',
      L.ConvexMeasureSitesNs2 (Sum.elim z z') (coreArithmeticDef_992 (Sum.elim o o')) (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.IsLogPrimeEqPred) (c + c') →
      L.MatrixLinearNs1664 z' w' o' D' c' → L.MatrixLinearNs1664 (Sum.elim z z') (absDef_190 w w') (Sum.elim o o') (D + D') (c + c' + 2))
def IsExpCardAbsExistsPred : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.WittSubspaceNs36 → L.Base (3 * L.x) → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoreArithmeticNs16) (o : σ → ℕ) (α : σ) (δ : A.CoreArithmeticNs16) (Y D : ℝ) (c : ℕ), L.ConvexMeasureNs326 z o D c → Fintype.card 𝒜 + 2 ≤ L.N →
  ∑ β, o β + 2 * n ≤ L.U → o α ≠ 0 → δ ≠ 0 → logHeightFinrankDef_2 δ ≤ L.J → (L.U : ℝ) ^ 15 * L.x ≤ Y → Y ≤ 2 * L.J →
  (∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∃ F : 𝒜 → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (z l)) ∧
    ∀ β, sum_eq_lem_32 w β F = if α = β then N * δ else 0) →
  L.MatrixLinearNs1664 z w o D c → L.MatrixLinearNs1664 z w (Function.update o α (o α - 1)) (D - Y) (c + 7)
def IsLogLePred68 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.WittSubspaceNs36 → ∀ (z : ℝ) (j : Fin n) (c c' : ℕ), 2 ≤ L.N → 10 * L.x ≤ z → z ≤ 2 * L.J →
  c + c' + 5 ≤ L.U → L.Lift (fun _ : Unit => z / 2 + 3 * L.x) (fun _ _ : Unit => 1) (Pi.single ((), j) 1)
    (((j : ℕ) + 1) * L.κ₁ * (z / 2 + 3 * L.x)) c →
  (∀ i : Fin n, (i : ℕ) + 1 = j → L.Lift (fun _ : Unit => z - Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z)) (fun _ _ : Unit => 1)
    (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z))) c') →
  L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
def IsCoreArithmeticLePred440 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.WittSubspaceNs36 → ∀ (p : ℕ) (z : ℝ), 2 ≤ L.N → 6 * n * (p + 1) ^ n ≤ L.U → 2 ^ p * (10 * L.x) ≤ z →
  z ≤ 2 * L.J → (∀ z' ∈ CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652 L.x p z, L.Base z') → L.IsCoreArithmeticLePred318 z (6 * n * (p + 1) ^ n)

structure MatrixLinearNs364 {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n) {H T : ℝ} (G : ExpAbsStruct6 A.F n (L.U ^ 13) H T) (c₀ : ℕ) : Prop where
  size : 4 * H ≤ L.J ∧ 0 ≤ T ∧ 8 * T ≤ L.J
  count : 2 * 2 ^ G.r + 2 ≤ L.N ∧ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n ≤ L.U
  base : L.Base (3 * L.x) ∧ ∀ i ≤ G.r, L.IsCoreArithmeticLePred318 (L.J - (G.ℓ + 4 * L.x) * i) c₀
def IsCardSumLePred10 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.WittSubspaceNs36 → ∀ {H T : ℝ} (G : ExpAbsStruct6 A.F n (L.U ^ 13) H T) (c₀ : ℕ), MatrixLinearNs364 L G c₀ →
  ∀ (S : Finset (Fin G.r)) (i j : ℕ), i + S.card ≤ G.r → j ≤ n →
  L.MatrixLinearNs1664 (fun I : {I // I ⊆ S} => IsMatrixLinearIffPred80 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
    (fun I I' : {I // I ⊆ S} => absProdMatrixDef G.s I.1 I'.1) (fun I => j - I.1.card)
    (∑ I : {I // I ⊆ S}, (j - I.1.card : ℕ) * IsMatrixLinearIffPred80 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
    ((c₀ + 3) * (S.card + 1) ^ j - 3)
section Flag
variable {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ H T : ℝ} (Φ : MatrixDetStruct22 s m ℓ H T)
abbrev IsLogHeightDiscrFinrankExistsPred14 : Type := {I : CardStruct74 m r // Φ.cut ≤ Φ.rank I}
def IsMatrixEqZeroPred2 (I : IsLogHeightDiscrFinrankExistsPred14 Φ) (J : Finset (Fin r)) : 𝓞 F := ∑ I', Φ.g I.1 I' * absProdMatrixDef s I'.1 J
def cardDef_76 (I : IsLogHeightDiscrFinrankExistsPred14 Φ) : ℕ := m - I.1.1.card
def sumDef_276 (z : Finset (Fin r) → ℝ) : ℝ := ∑ I : IsLogHeightDiscrFinrankExistsPred14 Φ, (cardDef_76 Φ I : ℝ) * z I.1.1
end Flag
def IsCoreArithmeticLePred408 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.WittSubspaceNs36 → ∀ {H T : ℝ} (G : ExpAbsStruct6 A.F n (L.U ^ 13) H T) (c₀ : ℕ), MatrixLinearNs364 L G c₀ →
  ∀ (j : ℕ) (hj : j < n), L.MatrixLinearNs1664 (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x))
    (Sum.elim (fun _ : Unit => absProdMatrixDef G.s ∅) (IsMatrixEqZeroPred2 (G.flag j hj))) (Sum.elim (fun _ => j + 1) (cardDef_76 (G.flag j hj)))
    ((j + 1) * L.J + sumDef_276 (G.flag j hj) (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x))) (12 * n * (c₀ + 1) * (G.r + 1) ^ n)
def IsCardAbsLePred12 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.WittSubspaceNs36 → ∀ {H T : ℝ} (G : ExpAbsStruct6 A.F n (L.U ^ 13) H T) (c₀ : ℕ), MatrixLinearNs364 L G c₀ →
  ∀ (j : ℕ) (hj : j < n) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.CoreArithmeticNs16) (z : C → ℝ) (o c : ℕ) (D : ℝ),
  2 ^ G.r + Fintype.card C + 2 ≤ L.N → (∀ b, L.x ≤ z b) → o ≤ n → |D| ≤ n * L.J → c ≤ 40 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n →
  L.MatrixLinearNs1664 (Sum.elim (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) z) (absDef_190 (IsMatrixEqZeroPred2 (G.flag j hj)) fun _ : Unit => ω)
    (Sum.elim (cardDef_76 (G.flag j hj)) fun _ => o) (D + sumDef_276 (G.flag j hj) (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x))) c →
  L.MatrixLinearNs1664 z (fun _ : Unit => ω) (fun _ => o) D (c + 10 * n * (G.r + 1) ^ n)
def IsCardExistsPred52 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.WittSubspaceNs36 → ∀ {H T : ℝ} (G : ExpAbsStruct6 A.F n (L.U ^ 13) H T) (c₀ : ℕ), MatrixLinearNs364 L G c₀ →
  ∀ {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.CoreArithmeticNs16) (z : C → ℝ) (z₀ : ℝ), (∃ b, ω b = 1) → (∀ b, SumStruct134 n (ω b)) →
  (∀ b, L.x ≤ z b ∧ z b + logHeightFinrankDef_2 (ω b) ≤ z₀) → 2 ^ G.r + Fintype.card C + 2 ≤ L.N → 4 * z₀ ≤ L.J → ∀ j ≤ n,
  L.MatrixLinearNs1664 z (fun _ : Unit => ω) (fun _ => j) (j * (z₀ + T)) (j * (35 * n * (c₀ + 1) * (G.r + 1) ^ n))

end Bounded2
end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

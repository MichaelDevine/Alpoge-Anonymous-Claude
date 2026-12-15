import Proofs.CoreArithmetic.CoreArithmeticNs2854CardStruct28

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 sumDef_428 CoreArithmeticNs82)

structure CoreArithmeticGeneratorsNs (A : ConvexMeasureReductionNs) (n : ℕ) where
  S : CoreArithmeticNs106 A n
  J : ℝ
  U : ℕ
  π : ℝ
  x : ℝ
  H : ℝ
  μ₁ : ℝ
  N : ℕ

namespace CoreArithmeticGeneratorsNs
variable {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n)
def ε : ℝ := L.S.lam / (L.U : ℝ) ^ 5
def ρ : ℕ := ⌈(L.U : ℝ) ^ 9 * L.S.lam⌉₊
def h : ℝ := (L.S.lam : ℝ) ^ 2 * L.J / (L.U : ℝ) ^ 3
def κ₁ : ℝ := L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U
def top : ℝ := L.U * (L.S.lam : ℝ) ^ 2 * L.J
structure CoreArithmeticNs1444 : Prop where
  combinatorics_graph_le_lem_2790 : 100 ≤ L.U ∧ 0 < n ∧ 10 * n ≤ L.U
  lam : (L.U : ℝ) ^ 30 ≤ L.S.lam ∧ (L.S.lam : ℝ) ^ 2 / 3 ≤ L.S.κ ∧ L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2
  low : L.U ^ 15 * L.ρ ≤ L.S.CombinatoricsGraphNs470 ∧ (L.U : ℝ) ^ 16 * L.top ≤ L.S.AbelianHeightsNs490 ∧ L.S.mvpoly_poly_eq_lem_4 ≤ 1 ∧ 2 * L.U ^ 13 < L.S.pmin
  matrix_linear_le_lem_536 : (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.CombinatoricsGraphNs470 : ℝ) ^ 3) ≤ L.J
  coreArithmeticDef_1400 : (L.U : ℝ) ^ 15 * L.S.coreArithmeticDef_1400 ≤ L.μ₁ ∧ 40 * L.S.CombinatoricsGraphNs470 * ((L.U : ℝ) ^ 14 * L.top) / L.S.η ≤ L.μ₁ ∧
    (L.U : ℝ) ^ 15 * L.J ^ 2 ≤ L.μ₁ ∧ (L.U : ℝ) ^ 2 * L.μ₁ < L.S.card
  normDef_24 : 0 < L.π ∧ L.π ≤ 1 / 1000 ∧ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.artinGaloisDef_1300 - L.x) ≤ L.π ∧ 0 ≤ L.S.artinGaloisDef_1300 ∧ 1 ≤ L.N ∧
    ∀ p, 0 ≤ p → p ≤ 300 * L.π → L.U * L.N * L.S.coreArithmeticDef_620 p ≤ L.ε / 10
  size : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J ∧ finrankLogDef_16 A.F ≤ L.H ∧ 1 ≤ L.H ∧ L.U ≤ L.x

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def Lift (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoreArithmeticNs16) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop :=
  ∀ Z, ConvexMeasureNs2086 Z z 0 → ∃ y, A.ConvexMeasureNs4 L.ρ (D + c * L.h) y ∧ L.S.MatrixLinearCommNs Z w a y (c * L.ε) (100 * L.π) (c * L.μ₁)
structure ConvexMeasureSitesNs2 (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 ≤ L.N
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ α, L.x ≤ z α
  sum : ∑ q, (a q : ℝ) ≤ L.U
  ht : 2 * D ≤ L.top
  card_le_of_mvpoly_poly_lem_20 : c ≤ L.U
def Base (z : ℝ) : Prop := ∀ (j : Fin n) (Z : Unit → convexMeasureDef_52), ConvexMeasureNs2086 Z (fun _ => z) 0 → ∃ (y : A.M.F) (R : ℕ),
  A.ConvexMeasureNs4 R (L.h / 2) y ∧ L.S.MatrixLinearCommNs Z (fun _ _ : Unit => 1) (Pi.single ((), j) 1) y (L.ε / 2) (100 * L.π) (L.μ₁ / 2)
def sumDef_10 (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
def core_arithmetic_prop_lem_3652 (x : ℝ) : ℕ → ℝ → Finset ℝ
  | 0, z => {z}
  | p + 1, z => open Classical in core_arithmetic_prop_lem_3652 x p (z / 2 + 3 * x) ∪ core_arithmetic_prop_lem_3652 x p (z - Real.log (sumDef_10 z))
end CoreArithmeticGeneratorsNs

def absDef_190 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) : σ ⊕ σ' → 𝒜 ⊕ 𝒜' → R
  | .inl α, .inl l => w α l
  | .inr α, .inr l => w' α l
  | _, _ => 0
def absDef_178 {σ σ' : Type} {n : ℕ} (a : σ × Fin n → ℝ≥0) (a' : σ' × Fin n → ℝ≥0) : (σ ⊕ σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (α, j)
  | (.inr α, j) => a' (α, j)
def cardDef_84 {r n : ℕ} (T : Finset (Fin r)) (j : ℕ) (q : {I : Finset (Fin r) // I ⊆ T} × Fin n) : ℝ≥0 :=
  if q.1.1.card + (q.2 : ℕ) = j then 1 else 0
def cardDef_2 {r : ℕ} (x : ℝ) (I : Finset (Fin r)) : ℝ := 2 * x * ((r : ℝ) - I.card)

def CoreArithmeticNs2028 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) (P : A.CoreArithmeticInjNs2) {𝒜 σ 𝒜' σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (Z : 𝒜 → convexMeasureDef_52) (Z' : 𝒜' → convexMeasureDef_52)
  (w : σ → 𝒜 → A.CoreArithmeticNs16) (w' : σ' → 𝒜' → A.CoreArithmeticNs16) a a' (y y' : A.M.F) (e e' p t : ℝ), P ∈ S.W → (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) →
  S.AbelianHeightsLogDerivNs P Z w a y e p → S.AbelianHeightsLogDerivNs P Z' w' a' y' e' p → dist (A.primeDef_126 P (y ⊞₂ y')) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P y') ≤ t →
  S.AbelianHeightsLogDerivNs P (Sum.elim Z Z') (absDef_190 w w') (absDef_178 a a') (y ⊞₂ y') (e + e' + t) p
def CoreArithmeticNs94 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.CoreArithmeticNs1444 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] (Z : 𝒜 → convexMeasureDef_52) (Z' : 𝒜' → convexMeasureDef_52) (φ : (𝒜 → ℤ) → 𝒜' → ℤ) (w : σ → 𝒜 → A.CoreArithmeticNs16) (w' : σ → 𝒜' → A.CoreArithmeticNs16)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F) (g : SchemesCurvesNs400) (k : ℝ≥0) (D e m : ℝ), 0 < k → A.ConvexMeasureReductionNs2 y → A.D y ≤ k * D →
  L.S.MatrixLinearCommNs Z w (k • a) y (k * e) (90 * L.π) m → L.S.ConvexMeasureNs1988 Z L.π → (∀ α, Loc (Z α)) → MatrixLinearNs2764 (convexMeasureDef_90 g (matrix_linear_exists_lem_20 φ Z)) Z' L.π →
  IsCoreArithmeticPropPred62 φ w' w → Fintype.card 𝒜' ≤ L.N → ∑ q, (a q : ℝ) ≤ L.U →
  ∃ y', A.ConvexMeasureNs4 L.ρ D y' ∧ L.S.MatrixLinearCommNs Z' w' a y' (e + L.ε / 2) (100 * L.π) m
def CoreArithmeticNs3218 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.CoreArithmeticNs1444 → (∀ z, L.x ≤ z → L.Base z → ∀ j, L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1)
    (Pi.single ((), j) 1) 0 1) ∧ ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoreArithmeticNs16),
  ((∀ P, ConvexMeasureNs2250 P w) → L.Lift z w 0 0 0) ∧ ∀ (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ), L.Lift z w a D c →
    (∀ D' c', D + c * L.h ≤ D' + (c' : ℕ) * L.h → c ≤ c' → L.Lift z w a D' c') ∧
    (∀ {τ : Type} [Fintype τ] (f : τ → σ), Function.Injective f → (∀ q, q.1 ∉ Set.range f → a q = 0) →
      L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c) ∧
    ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜') (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.CoreArithmeticNs16), Function.Injective f →
      z' ∘ f = z → (∀ α v, sum_eq_lem_32 w' α v = sum_eq_lem_32 w α (v ∘ f)) → L.Lift z' w' a D c
def CombinatoricsGraphNs786 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.CoreArithmeticNs1444 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.CoreArithmeticNs16) (w' : σ' → 𝒜' → A.CoreArithmeticNs16) a a'
  (D D' : ℝ) (c c' : ℕ), 0 ≤ D → 0 ≤ D' → L.ConvexMeasureSitesNs2 (Sum.elim z z') (absDef_178 a a') (D + D') (c + c') → L.Lift z w a D c →
  L.Lift z' w' a' D' c' → L.Lift (Sum.elim z z') (absDef_190 w w') (absDef_178 a a') (D + D') (c + c' + 1)
def IsAbsNePred10 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.CoreArithmeticNs1444 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z z' : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoreArithmeticNs16)
  (a : (σ ⊕ σ) × Fin n → ℝ≥0) (s : A.CoreArithmeticNs16) (D : ℝ) (c : ℕ), L.ConvexMeasureSitesNs2 (Sum.elim z z') a D c → (∀ α, z' α + 2 * L.x ≤ z α) →
  (∀ α, IsConvexMeasureLePred8 (fun j => a (.inl α, j)) fun j => a (.inr α, j)) → logHeightFinrankDef_2 s ≤ L.H → (∀ v : ℤ, |v| ≤ L.U ^ 13 → s ≠ v) →
  L.Lift (Sum.elim z z') (absDef_190 w w) a D c →
  L.Lift (Sum.elim z z') (coreArithmeticDef_198 Sum.inl Sum.inr (fun _ => s) (absDef_190 w w)) a D (c + 1)
def CoreArithmeticStruct148 : Prop := ∀ {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (y z : X) (r e : ℝ), norm_integral_eq_of_measurable_lem z = r → dist y z ≤ e →
  0 < r → 2 * e ≤ r → dist ((2 : ℝ≥0)⁻¹ • y) z ≤ r - norm_integral_eq_of_measurable_lem y / 2 + e ^ 2 / r
def CoreArithmeticNs2532 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.CoreArithmeticNs1444 → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z' : 𝒜 → ℝ) (w : 𝒜 → A.CoreArithmeticNs16) (j : Fin n)
  (u : ℕ) (D : ℝ) (c : ℕ), L.ConvexMeasureSitesNs2 (Sum.elim z z') (wittSubspaceDef_758 j) D c → (∀ α, z' α + 2 * L.x ≤ z α) → 0 < u →
  Real.log u ≤ L.J → L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (wittSubspaceDef_758 j) D c →
  L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => u * w l)) (wittSubspaceDef_758 j)
    (D + L.κ₁ * Real.log u) (c + 1)
def WittSubspaceNs608 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.CoreArithmeticNs1444 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {σ' : Type} [Fintype σ']
  [DecidableEq σ'] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.CoreArithmeticNs16) (w' : σ' → 𝒜 → A.CoreArithmeticNs16) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (k : σ' → 𝒜 → ℤ)
  (D : ℝ) (c : ℕ), L.ConvexMeasureSitesNs2 z a D c → Fintype.card σ' ≤ L.U → (∀ α β, sum_eq_lem_32 w α (k β) = 0) →
  (Matrix.of fun β β' => sum_eq_lem_32 w' β (k β')).det ≠ 0 → logNorm (Matrix.of fun β β' => sum_eq_lem_32 w' β (k β')).det ≤ L.J ^ 2 →
  (∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) → L.Lift z (Sum.elim w w') a D c →
  L.Lift z w (fun q => a (.inl q.1, q.2)) D (c + 1)
def CoreArithmeticNs1082 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.CoreArithmeticNs1444 → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z₁ : 𝒜 → ℝ) (w : 𝒜 → A.CoreArithmeticNs16)
  (a : Unit × Fin n → ℝ≥0) (u : ℕ) (D : ℝ) (c : ℕ), L.ConvexMeasureSitesNs2 (Sum.elim z₁ fun α => z α - Real.log u) a D c → 0 < u →
  (∀ α, Real.log u + L.x ≤ z₁ α ∧ z₁ α + L.x ≤ z α) →
  L.Lift (Sum.elim z₁ fun α => z α - Real.log u) (fun _ => Sum.elim w fun l => u * w l) a D c →
  L.Lift z (fun _ => w) a D (c + 1)

section Generators
variable {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n) (G : IsMatrixComputableCardExistsPred2 A.F n (L.U ^ 13) L.H)
def CoreArithmeticGeneratorsNs.IsCoreArithmeticEqPred2726 (z : ℝ) (j : Fin n) (D : ℝ) (c : ℕ) : Prop :=
  L.Lift (fun I => z + cardDef_2 L.x I) (fun _ : Unit => absProdMatrixDef G.s ∅) (Pi.single ((), j) 1) D c
def CoreArithmeticGeneratorsNs.CoreArithmeticNs2632 (p : ℕ) : Prop := 2 * 2 ^ G.r ≤ L.N ∧ 30 * (G.r + 1) ^ n * (p + 1) ^ n ≤ L.U
end Generators

def IsCardLePred132 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.CoreArithmeticNs1444 → ∀ (G : IsMatrixComputableCardExistsPred2 A.F n (L.U ^ 13) L.H), L.CoreArithmeticNs2632 G 0 →
  ∀ (T : Finset (Fin G.r)) (j : ℕ) (z : ℝ), j < n → L.x ≤ z → (∀ c : ℕ, c ≤ T.card → L.Base (z + 2 * L.x * c)) →
  L.Lift (fun I : {I // I ⊆ T} => z + 2 * L.x * ((T.card : ℝ) - I.1.card)) (fun I I' : {I // I ⊆ T} => absProdMatrixDef G.s I.1 I'.1)
    (cardDef_84 T j) 0 (3 * (T.card + 1) ^ (j + 1) - 2)
def IsCoreArithmeticLePred130 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.CoreArithmeticNs1444 → ∀ (G : IsMatrixComputableCardExistsPred2 A.F n (L.U ^ 13) L.H), L.CoreArithmeticNs2632 G 0 →
  ∀ (z : ℝ) (j : Fin n), L.H + 3 * L.x ≤ z → (∀ c : ℕ, c ≤ G.r → L.Base (z + 2 * L.x * c)) →
  L.IsCoreArithmeticEqPred2726 G z j 0 (3 * (G.r + 1) ^ n)
def IsLogLePred38 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.CoreArithmeticNs1444 → ∀ (G : IsMatrixComputableCardExistsPred2 A.F n (L.U ^ 13) L.H), L.CoreArithmeticNs2632 G 0 →
  ∀ (z : ℝ) (j : Fin n) (c c' : ℕ), 10 * L.x ≤ z → z ≤ 2 * L.J → c + c' + 5 ≤ L.U →
  L.IsCoreArithmeticEqPred2726 G (z / 2 + 3 * L.x) j (((j : ℕ) + 1) * L.κ₁ * (z / 2 + 3 * L.x)) c →
  (∀ i : Fin n, (i : ℕ) + 1 = j → L.IsCoreArithmeticEqPred2726 G (z - Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z)) i
    (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z))) c') →
  L.IsCoreArithmeticEqPred2726 G z j (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
def IsCoreArithmeticLePred242 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n), L.CoreArithmeticNs1444 → ∀ (G : IsMatrixComputableCardExistsPred2 A.F n (L.U ^ 13) L.H) (p : ℕ), L.CoreArithmeticNs2632 G p →
  ∀ (z : ℝ) (j : Fin n), 2 ^ p * (L.H + 10 * L.x) ≤ z → z ≤ 2 * L.J →
  (∀ z' ∈ CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652 L.x p z, ∀ c : ℕ, c ≤ G.r → L.Base (z' + 2 * L.x * c)) → L.IsCoreArithmeticEqPred2726 G z j (((j : ℕ) + 1) * L.κ₁ * z) L.U
def IsCardLePred136 : Prop := ∀ (x : ℝ) (p : ℕ) (z : ℝ), 1 ≤ x → 0 ≤ z → (CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652 x p z).card ≤ 2 ^ p ∧
  ∀ z' ∈ CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652 x p z, z / 2 ^ p ≤ z' ∧ z' ≤ z / 2 ^ p + 6 * x

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

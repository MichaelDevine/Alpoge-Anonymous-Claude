module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouvilleNs56Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

def IsCombinatoricsGraphLePred62 (x : ConvexMeasureNs406 matrixDef_658) (y : ℝ) : ConvexMeasureNs406 matrixDef_658 := if y ≤ 0 then ConvexMeasureNs406.mvpoly_poly_eq_lem_20 else x.tensorLiouvilleDef_6 y

def CombinatoricsGraphNs406 (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) : Prop := x.Chain2 ∧ x.ConvexMeasureNs1992 I

def combinatoricsGraphDef_620 (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) : ℝ := √(ConvexMeasureNs406.integralDef_18 I x x)

structure CombinatoricsGraphNs402 (r : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)) : Prop where
  matrixDef_46 : r.HasHasseSchmidtDerivationKernel
  move : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (ConvexMeasureNs406 matrixDef_658)) (a : ι → Tag (ConvexMeasureNs406 matrixDef_658))
    (m : Matrix κ ι ℚ) (g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)), (∀ k, (b k).c.Chain2) → (∀ i, (a i).c.Chain2) →
      ConvexMeasureNs1526 g →
    r.N (Tag.map (ConvexMeasureNs406.move g) ∘ b) (Tag.map (ConvexMeasureNs406.move g) ∘ a) m = r.N b a m
  chain : ∀ (I : Finset matrixDef_658) (x : Bool → ConvexMeasureNs406 matrixDef_658), (∀ j, (x j).Chain2) → ConvexMeasureNs406.CombinatoricsGraphNs962 I (x false)
    (x true) →
    TensorLiouvilleNs56 r (fun j => IsCombinatoricsGraphLePred62 (x j)) (fun j => IsCombinatoricsGraphLePred62 (x j)) fun j j' => ConvexMeasureNs406.integralDef_18 I (x j) (x j')
  add : ∀ (I I' : Finset matrixDef_658) (x x' : ConvexMeasureNs406 matrixDef_658), CombinatoricsGraphNs406 I x → CombinatoricsGraphNs406 I' x' → Disjoint I I' →
    TensorLiouvilleNs56 r (fun j => IsCombinatoricsGraphLePred62 (![x, x', x.add x'] j)) (fun j => IsCombinatoricsGraphLePred62 (![x, x', x.add x'] j))
      !![ConvexMeasureNs406.integralDef_18 I x x, 0, ConvexMeasureNs406.integralDef_18 I x x;
        0, ConvexMeasureNs406.integralDef_18 I' x' x', ConvexMeasureNs406.integralDef_18 I' x' x';
        ConvexMeasureNs406.integralDef_18 I x x, ConvexMeasureNs406.integralDef_18 I' x' x', ConvexMeasureNs406.integralDef_18 I x x + ConvexMeasureNs406.integralDef_18 I' x' x']

structure MatrixStruct58 (r₀ : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)) (I : Finset matrixDef_658) : Type 1 where
  C : Type
  R : Type
  r : PolynomialRingsNs2058 C R
  pc : ConvexMeasureNs406 matrixDef_658 → C
  pr : ConvexMeasureNs406 matrixDef_658 → R
  mvpoly_poly_ideal_mem_lem_34 : ConvexMeasureNs406 matrixDef_658 → ℝ → C
  sτ : ConvexMeasureNs406 matrixDef_658 → ℝ → R
  matrixDef_46 : r.HasHasseSchmidtDerivationKernel
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (ConvexMeasureNs406 matrixDef_658)) (a : ι → Tag (ConvexMeasureNs406 matrixDef_658))
    (m : Matrix κ ι ℚ), (∀ k, CombinatoricsGraphNs406 I (b k).c) → (∀ i, CombinatoricsGraphNs406 I (a i).c) →
    r.N (Tag.map pr ∘ b) (Tag.map pc ∘ a) m = r₀.N b a m
  source : ∀ x b, CombinatoricsGraphNs406 I x → 0 < combinatoricsGraphDef_620 I x →
    ExpStruct4 r (pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (fun y => pr (IsCombinatoricsGraphLePred62 x y)) (combinatoricsGraphDef_620 I x) b (mvpoly_poly_ideal_mem_lem_34 x b)
  target : ∀ x b, CombinatoricsGraphNs406 I x → 0 < combinatoricsGraphDef_620 I x →
    ExpStruct12 r (pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (fun y => pc (IsCombinatoricsGraphLePred62 x y)) (combinatoricsGraphDef_620 I x) b (sτ x b)
  core_arithmetic_prop_of_matrix_lem_18 : ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) (c
    : ℝ), 0 ≤ c →
    (∀ i, a i = pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20 ∨ ∃ x b, CombinatoricsGraphNs406 I x ∧ 0 < combinatoricsGraphDef_620 I x ∧ a i = mvpoly_poly_ideal_mem_lem_34 x b) →
    (r.N (fun _ : ρ => ⟨pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨pc
      ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card
        ρ
  core_arithmetic_prop_of_matrix_lem_22 : ∀ {κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] (b : κ → R) (v : Matrix κ ρ ℚ) (c
    : ℝ), 0 ≤ c →
    (∀ k, b k = pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20 ∨ ∃ x β, CombinatoricsGraphNs406 I x ∧ 0 < combinatoricsGraphDef_620 I x ∧ b k = sτ x β) →
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _ : ρ => ⟨pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩) (fun _ : ρ => ⟨pc
      ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩)
        (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun k => ⟨b k, 0⟩) (fun _ : ρ => ⟨pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩) v + Fintype.card
        ρ

structure MatrixStruct102 (r₀ : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)) (I I' : Finset matrixDef_658) : Type 1 where
  A : MatrixStruct58 r₀ I
  B : MatrixStruct58 r₀ I'
  r : PolynomialRingsNs2058 (A.C × B.C) (A.R × B.R)
  matrixDef_46 : r.HasHasseSchmidtDerivationKernel
  mul : ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag A.R) (a
    : ι → Tag A.C)
    (m : Matrix κ ι ℚ) (b' : κ' → Tag B.R) (a' : ι' → Tag B.C) (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = A.r.N b a m * B.r.N b' a' m'
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (ConvexMeasureNs406 matrixDef_658 × ConvexMeasureNs406 matrixDef_658))
    (a : ι → Tag (ConvexMeasureNs406 matrixDef_658 × ConvexMeasureNs406 matrixDef_658)) (m : Matrix κ ι ℚ), (∀ k, CombinatoricsGraphNs406 I (b k).c.1 ∧ CombinatoricsGraphNs406 I' (b
      k).c.2) →
    (∀ i, CombinatoricsGraphNs406 I (a i).c.1 ∧ CombinatoricsGraphNs406 I' (a i).c.2) →
    r.N (Tag.map (Prod.map A.pr B.pr) ∘ b) (Tag.map (Prod.map A.pc B.pc) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m
  abs_eq_lem_528 : ∀ x b u', CombinatoricsGraphNs406 I x → 0 < combinatoricsGraphDef_620 I x → r.MatrixStruct16 (A.mvpoly_poly_ideal_mem_lem_34 x b, u') (A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, u')
  abs_eq_lem_916 : ∀ x b u, CombinatoricsGraphNs406 I' x → 0 < combinatoricsGraphDef_620 I' x → r.MatrixStruct16 (u, B.mvpoly_poly_ideal_mem_lem_34 x b) (u, B.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20)
  core_arithmetic_prop_lem_2014 : ∀ x b τ', CombinatoricsGraphNs406 I x → 0 < combinatoricsGraphDef_620 I x → r.CoreArithmeticNs898 (A.sτ x b, τ') (A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, τ')
  core_arithmetic_prop_lem_3216 : ∀ x b τ, CombinatoricsGraphNs406 I' x → 0 < combinatoricsGraphDef_620 I' x → r.CoreArithmeticNs898 (τ, B.sτ x b) (τ, B.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20)

abbrev combinatoricsGraphDef_232 {r : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)} (ρ : CoreArithmeticNs1212 r) (x : ConvexMeasureNs406 matrixDef_658) (c b : ℝ) : ρ.Sub Unit
  :=
  ρ.core_arithmetic_prop_lem_2 ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩ (IsCombinatoricsGraphLePred62 x) c b

structure CombinatoricsGraphStruct40 {r : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)} (ρ : CoreArithmeticNs1212 r) where
  W : CoreArithmeticNs106 ρ.M (ρ.U ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩ ⊔ ρ.K ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩) (ρ.K ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩)
  F : ConvexMeasureNs406 matrixDef_658 → W.N.F
  step : ∀ x, x.Chain2 → ∀ b, (F x).step b = W.read Unit (combinatoricsGraphDef_232 ρ x 0 b)

def combinatoricsGraphDef_104 (r : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)) {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : WittSubspaceNs1120 matrixDef_658 ρ κ)
    (a : ℝ) : ℝ :=
  r.N (fun _ : ρ => ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩) (fun i => ⟨IsCombinatoricsGraphLePred62 (s.x i) a, a * s.β i⟩) (s.v.map (↑))

end PlacedTensorLiouville.LiouvilleMeasureExtraction

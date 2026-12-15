module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNs3752Part2
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiMatrixLinearStruct4Part2
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphLePart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

open Classical in
def matrix_linear_exists_lem_284 (x : ConvexMeasureNs406 matrixDef_658) : Finset ℝ :=
  if h : ∃ E, CombinatoricsGraphNs1042 x E then h.choose.filter fun e => ∀ E, CombinatoricsGraphNs1042 x E → e ∈ E else ∅

open Classical in
def tensorLiouvilleDef_180 (I : Finset matrixDef_658) (j : ℕ) (x : ConvexMeasureNs406 matrixDef_658) (E : Finset ℝ) : TensorLiouvilleTellNs (CMFieldProperties I j) where
  L := Option E
  X := Option.rec (CMFieldProperties I j) fun _ => ConvexMeasureNs544 I j
  prop_fld_1054 := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ e : E, z (some e) = ω.convexMeasureDef_462 (x e) then 1 else 0
  d o := o.elim 0 fun e => !₂[e * absDef_16 j, 0]
  wt _ _ := 0
  polynomial_rings_lt_lem_158 := -integralDef_22 x I j

def tensorLiouvilleDef_174 (I : Finset matrixDef_658) (j : ℕ) (x : ConvexMeasureNs406 matrixDef_658) : TensorLiouvilleTellNs (CMFieldProperties I j) := tensorLiouvilleDef_180 I j x (matrix_linear_exists_lem_284 x)

abbrev polynomial_rings_prop_lem_16 : Ultrafilter ℕ := hyperfilter ℕ

def CombinatoricsGraphNs448 (F : Flat) (r : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)) : Prop :=
  ∀ (I : Finset matrixDef_658) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (ConvexMeasureNs406 matrixDef_658))
    (a : ι → Tag (ConvexMeasureNs406 matrixDef_658)) (m : Matrix κ ι ℚ), (∀ k, CombinatoricsGraphNs406 I (b k).c) → (∀ i, CombinatoricsGraphNs406 I (a i).c) →
    Tendsto (fun j => (poly_exists_lem_16 1 (fun k => (tensorLiouvilleDef_174 I j (b k).c).up (-(b k).h))
      (fun i => (tensorLiouvilleDef_174 I j (a i).c).up (a i).h) m).ex F 1) polynomial_rings_prop_lem_16 (𝓝 (r.N b a m))

open Classical in
def IsTensorLiouvillePropPred10 {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) : TensorLiouvilleTellNs (∀ i, Fin (n i)) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i => Fin (n i)
  prop_fld_1054 := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim 0 fun i => !₂[ξ i * absDef_16 j, 0]
  wt _ _ := 0
  polynomial_rings_lt_lem_158 := -(absDef_16 j / 2 * ∑ i, ξ i * Real.log (n i))

open Classical in
def tensorLiouvilleDef_144 {A : Type} [Fintype A] (c : TensorLiouvilleTellNs A) (n : ℕ) (δ h : ℝ) : TensorLiouvilleTellNs A where
  L := Bool ⊕ Fin n × c.L
  X := Sum.rec (fun b => Bool.rec (Fin (n + 1)) (Fin (n + 1) → A) b) fun p => c.X p.2
  prop_fld_1054 := Sum.rec (fun b => Bool.rec inferInstance inferInstance b) fun _ => inferInstance
  T ω z :=
    let i : Fin (n + 1) := z (.inl false)
    let top : Fin (n + 1) → A := z (.inl true)
    if top i = ω then ∏ p : Fin n, c.T (top (i.succAbove p)) fun l => z (.inr (p, l)) else 0
  d := Sum.elim (fun b => if b then !₂[0, h] else 0) fun p => c.d p.2 - !₂[0, δ]
  wt := Sum.rec (fun _ _ => 0) fun p => c.wt p.2
  polynomial_rings_lt_lem_158 := n * c.polynomial_rings_lt_lem_158

def tensorLiouvilleDef_134 (F : Flat) (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) (b ε : ℝ) (Ξ j : ℕ) : TensorLiouvilleTellNs (CMFieldProperties I j) :=
  let τ := tensorLiouvilleDef_144 ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 (Ξ * (1 + ε)))
    ⌊Real.exp (Ξ ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2 - Ξ * b) / Ξ⌋₊ 1 ε
  τ.up (-τ.wittSubspaceDef_534 F)

structure TendstoTendstoExpStruct (F : Flat) (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) : Prop where
  one : ∀ y ≥ (0 : ℝ),
    Tendsto (fun j => (mvpoly_poly_eq_lem_28 1 (TensorLiouvilleTellNs.polynomialRingsDef_20 _) (tensorLiouvilleDef_174 I j (IsCombinatoricsGraphLePred62 x y))).ex F 1) polynomial_rings_prop_lem_16
      (𝓝 (Real.exp (y ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2)))
  two : ∀ y ≥ (0 : ℝ), ∀ β,
    Tendsto (fun j => (poly_exists_lem_16 1 (fun _ : Unit => TensorLiouvilleTellNs.polynomialRingsDef_20 _)
      (fun o : Bool => if o then (tensorLiouvilleDef_174 I j (IsCombinatoricsGraphLePred62 x y)).up β else TensorLiouvilleTellNs.polynomialRingsDef_20 _)
      fun _ _ => 1).ex F 1) polynomial_rings_prop_lem_16
    (𝓝 (expIntegralDef (y * combinatoricsGraphDef_620 I x) β 0))

def abs_le_lem_10 {D S : Type} (𝒟 : Ultrafilter D) (𝒱 : Ultrafilter S) : Ultrafilter (D × S) :=
  𝒟.bind fun m => 𝒱.map (Prod.mk m)

theorem tensor_liouville_iff_lem_48 {D S : Type} {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S}
    {p : D × S → Prop} :
    (∀ᶠ z in (abs_le_lem_10 𝒟 𝒱 : Filter (D × S)), p z) ↔
      ∀ᶠ m in (𝒟 : Filter D), ∀ᶠ σ in (𝒱 : Filter S), p (m, σ) :=
  Iff.rfl

end PlacedTensorLiouville.LiouvilleMeasureExtraction

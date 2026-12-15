module

public import Proofs.MatrixLinear.ConvexMeasureNs1770MatrixLinearNs1280Part2
public import Proofs.MatrixLinear.WittSubspaceNs1048ConvexMeasure112

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

abbrev CoreArithmeticNs2718 (p : ℕ) [Fact p.Prime] : Type := AlgebraicClosure (ZMod p)

section WittSubspaceNs138
variable {B : Type} [Fintype B]
abbrev ConvexMeasureSitesNs (B : Type) : Type := B → ℝ × ℝ
def convexMeasureDef_662 (j : B → ℕ) (κ : ℝ) : Measure (ConvexMeasureSitesNs B) := Measure.pi fun β =>
  (gaussianReal 0 ((j β + 1) * κ).toNNReal).prod (gaussianReal 0 ((j β + 1) * κ).toNNReal)
def matrix_linear_prop_of_mvpoly_poly_lem_16 (s t : B → ℝ≥0) (ω : ConvexMeasureSitesNs B) : ℝ := ∑ β, (s β * (ω β).1 + t β * (ω β).2)
def polynomial_rings_eq_lem_2610 (ω : ConvexMeasureSitesNs B) (β : B) : ℝ := (ω β).1 + (ω β).2
def polynomial_rings_prop_of_mvpoly_poly_lem_412 [DecidableEq B] (T : Finset B) : B → ℝ≥0 := fun β => if β ∈ T then 1 else 0

structure ConvexMeasureNs1122 where
  A : ℝ
  N : ℝ
  Δ : ℝ
  R : ℝ
  ε : ℝ
  r : ℝ
  s : ℝ

namespace ConvexMeasureNs1122
variable (P : ConvexMeasureNs1122)
def CoreArithmeticNs918 : Set (ConvexMeasureSitesNs B) := {ω | ∀ β, P.A ≤ polynomial_rings_eq_lem_2610 ω β ∧ 0 ≤ (ω β).2}
def IsAbsSumExistsPred4 : Set (ConvexMeasureSitesNs B) := P.CoreArithmeticNs918 ∩ ({ω | ∃ β, P.A + P.Δ ≤ polynomial_rings_eq_lem_2610 ω β} ∪ {ω | P.N ≤ ∑ β, (ω β).2})
def IsAbsLePred50 : Set (ConvexMeasureSitesNs B) := {ω | ∀ β, P.A ≤ polynomial_rings_eq_lem_2610 ω β ∧ polynomial_rings_eq_lem_2610 ω β < P.A + P.Δ}
def PolynomialRingsNs1660 : Set (ConvexMeasureSitesNs B) := P.IsAbsLePred50 ∩ {ω | ∀ β, 0 ≤ (ω β).2 ∧ (ω β).2 < P.R}
def y (ω : ConvexMeasureSitesNs B) (β : B) : ℝ := P.A + P.Δ - (ω β).1
def absDef_52 (G : Set (B → ℝ)) : Set (ConvexMeasureSitesNs B) := P.IsAbsLePred50 ∩ {ω | (fun β => (ω β).2) ∈ G}
def absDef_334 (G : Set (B → ℝ)) : Set (ConvexMeasureSitesNs B) := P.IsAbsLePred50 ∩ {ω | P.y ω ∈ G}
structure ConvexMeasureSitesNs2 (j : B → ℕ) (κ : ℝ) : Prop where
  ε_pos : 0 < P.ε
  card_le_lem_534 : 100 * (Fintype.card B + 1) * P.ε ≤ 1
  abelian_heights_eq_lem_1160 : P.Δ = P.ε * P.N
  matrix_linear_mem_of_mvpoly_poly_lem_134 : 8 ≤ P.ε * P.Δ
  combinatorics_graph_lt_lem_578 : 0 < P.A
  prop_fld_1190 : 5 * P.N ≤ P.R
  r_pos : 0 < P.r
  measurable_le_fld : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(convexMeasureDef_662 j κ).real (P.absDef_52 G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  measurable_le_fld_2 : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(convexMeasureDef_662 j κ).real (P.absDef_334 G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  tail : (convexMeasureDef_662 j κ).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  prop_fld_844 : 0 ≤ P.s
  abelian_heights_eq_lem_3072 : ∀ β, P.s ≤ (P.A + P.Δ) / (j β + 1) - 5 * P.N - 15
  small : Real.exp (-P.s ^ 2 / (4 * κ)) * (3 * P.N) ^ Fintype.card B ≤ P.ε ^ 2 * P.Δ ^ Fintype.card B
end ConvexMeasureNs1122

def MatrixLinearNs2330 (τ : B → ℝ) (c N : ℝ) : Set (B → ℝ) := {x | (∀ β, 0 ≤ x β) ∧ ∑ β, x β < N ∧ ∑ β, τ β * x β ≤ c}
def primeDef_218 (B : Type) [Fintype B] (N : ℝ) : Set (B → ℝ) := MatrixLinearNs2330 0 0 N
end WittSubspaceNs138

section Geometry
variable {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]

structure CoreArithmeticNs1034 (Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)) (j : B → ℕ) (κ : ℝ) where
  C : ConvexMeasureNs992 (ConvexMeasureSitesNs B) (Ω.Sub Unit)
  law : C.ν = convexMeasureDef_662 j κ
  Y : (B → ℤ) → (B → ℝ≥0) → (B → ℝ≥0) → ℝ → Ω.Sub Unit
  matrix_lt_lem_96 : ∀ s t c, Y 0 s t c = C.cell {ω | c ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 s t ω}
  fix : ∀ z s t c, s ≤ t → Y z s t c = Y 0 s t c
  move : ∀ z, ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, matrixLinearDef_900 (g S) = matrixLinearDef_900 S) ∧ ∀ s t c, g (Y 0 s t c) = Y z s t c
  convex_measure_eq_of_measurable_lem_64 : ∀ β c (F : Set (B → ℝ)), MeasurableSet F →
    Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c =
      Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c ⊓ C.cell (polynomial_rings_eq_lem_2610 ⁻¹' F) ⊔
        Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c ⊓ C.cell (polynomial_rings_eq_lem_2610 ⁻¹' F)ᶜ
  meet : ∀ β (E : Set (ConvexMeasureSitesNs B)) (a a' s : ℝ), MeasurableSet E → 0 ≤ s →
    (∀ ω ∈ E, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') →
    matrixLinearDef_900 (C.cell E ⊓ Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 a') ≤ Real.exp (-s ^ 2 / (4 * κ)) * C.ν.real E

abbrev convexMeasureDef_112 (j : B → ℕ) : B → ℕ := fun β => j β + 1

variable {p} {j : B → ℕ}
abbrev coreArithmeticDef_584 {A : Type} [Ring A] [Algebra (CoreArithmeticNs2718 p) A] (T : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ A) (ε : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) : A :=
  WittSubspaceNs1048.val T ε

namespace CoreArithmeticNs1034
variable {Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {κ : ℝ} (X : CoreArithmeticNs1034 p Ω j κ)
def e : Set (ConvexMeasureSitesNs B) → Ω.toCoreArithmeticNs170.matrixLinearDef_1282 := (measurable_disjoint_iff_lem X.C).choose
def polynomial_rings_prop_lem_952 (D : ℕ) (k : B → ℤ) : Set (ConvexMeasureSitesNs B) := {ω | ∀ β, ⌊(ω β).1 * (p : ℝ) ^ D⌋ = k β}
def M (P : ConvexMeasureNs1122) : Ω.Sub Unit := X.C.cell P.CoreArithmeticNs918
def CoreArithmeticNs16 (P : ConvexMeasureNs1122) : Ω.Sub Unit := X.C.cell P.IsAbsSumExistsPred4
def CoreArithmeticNs98 (P : ConvexMeasureNs1122) : Ω.Sub Unit := X.C.cell (P.CoreArithmeticNs918 \ P.PolynomialRingsNs1660)
def convexMeasureDef_642 (P : ConvexMeasureNs1122) : ℝ := ConvexMeasureNs2062.rel (X.M P) (X.CoreArithmeticNs16 P)
def IsSuppExistsPred (D : ℕ) (F : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p) → Ω.toCoreArithmeticNs170.matrixLinearDef_1282) : Prop :=
  ∀ k k' : B → ℤ, ∃ co : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ Ω.toCoreArithmeticNs170.matrixLinearDef_1282,
    (∀ I ∈ co.support, ∀ β, (WittSubspaceNs1048.absDef_436 p I β : ℤ) = (k β - k' β) * p ^ j β) ∧
    ∀ ξ, X.e (polynomial_rings_prop_lem_952 (p := p) D k') * F ξ * X.e (polynomial_rings_prop_lem_952 (p := p) D k) = coreArithmeticDef_584 co ξ
end CoreArithmeticNs1034

structure ConvexMeasureModNs2 {Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {κ : ℝ} (X : CoreArithmeticNs1034 p Ω j κ) (D c : ℕ) where
  U : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p) → Ω.toCoreArithmeticNs170.matrixLinearDef_1282ˣ
  zero : U 0 = 1
  poly : X.IsSuppExistsPred D fun ξ => (U ξ).1
  prop_fld_1458 : X.IsSuppExistsPred D fun ξ => (U ξ)⁻¹.1
  measurable_fld_2 : ∀ ξ (F : Set (B → ℝ)), MeasurableSet F → Commute (U ξ).1 (X.e (polynomial_rings_eq_lem_2610 ⁻¹' F))
  abs_le_fld_8 : ∀ ξ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).matrixLinearDef_58 (U ξ).1 = X.C.cell {ω | a ≤ (ω β).2}
  IsAbsPropPred42 : ∀ ξ ε β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).1}).matrixLinearDef_58 ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)).1 ≤
    X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1}
  pt : ∀ (z : B → ℤ) (T : Finset B) (a : ℝ), (X.Y 0 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 a).matrixLinearDef_58 (U (WittSubspaceNs1048.wittDef_82 p (CoreArithmeticNs2718 p) z)).1 ≤
    X.Y z (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 (a - c / (p : ℝ) ^ D)

structure CoreArithmeticNs106 (M : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)) (j : B → ℕ) (c : ℕ) where
  G : MatrixLinearNs1280 M (B → ℕ)
  U : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p) → M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ
  zero : U 0 = 1
  co : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ M.toCoreArithmeticNs170.matrixLinearDef_1282
  artin_galois_eq_zero_lem_818 : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ M.toCoreArithmeticNs170.matrixLinearDef_1282
  U_eq : ∀ ξ, (U ξ).1 = coreArithmeticDef_584 co ξ
  inv_eq : ∀ ξ, (U ξ)⁻¹.1 = coreArithmeticDef_584 artin_galois_eq_zero_lem_818 ξ
  hom : ∀ I h h', G.π h' * co I * G.π h ≠ 0 ∨ G.π h' * artin_galois_eq_zero_lem_818 I * G.π h ≠ 0 →
    ∀ β, h' β * p ^ j β = h β * p ^ j β + WittSubspaceNs1048.absDef_436 p I β
  IsAbsPropPred42 : ∀ ξ ε h h' β, h β + c < h' β → G.π h' * ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)).1 * G.π h = 0

structure ConvexMeasureStruct138 (N : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)) (j : B → ℕ) where
  G : MatrixLinearNs1280 N (B → ℕ)
  T : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ N.toCoreArithmeticNs170.matrixLinearDef_1282
  rep : WittSubspaceNs1048.MatrixLinearCommNs p (CoreArithmeticNs2718 p) T
  prop_fld_918 : ∀ I d, T I * G.π d = G.π (d + WittSubspaceNs1048.absDef_436 p I) * T I

structure ConvexMeasureModNs {M : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {c : ℕ} (w : CoreArithmeticNs106 M j c) (s : ℕ) (η : ℝ) where
  N : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)
  a : ConvexMeasureStruct138 N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  prop_fld_1546 : ∀ S, matrixLinearDef_900 S ≤ matrixLinearDef_900 (lift S)
  log_le_lem_776 : ∀ S, matrixLinearDef_900 (lift S) ≤ (1 + η) * matrixLinearDef_900 S
  abs_le_lem_1434 : ∀ d, a.G.core_arithmetic_prop_lem_12 {d} ≤ lift (w.G.core_arithmetic_prop_lem_12 {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s})
  abs_exists_lem_216 : ∀ H : Set (B → ℕ),
    lift (w.G.core_arithmetic_prop_lem_12 H) ≤ a.G.core_arithmetic_prop_lem_12 {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.core_arithmetic_prop_lem_12 {d}).matrixLinearDef_58 (coreArithmeticDef_584 a.T ε) ≤
    lift ((w.G.core_arithmetic_prop_lem_12 {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).matrixLinearDef_58 (w.U ε).1)

def IsConvexMeasureLePred102 (p : ℕ) (j : B → ℕ) (D : ℕ) (d : B → ℕ) (β : B) : ℝ := d β / (p : ℝ) ^ (D + j β)

structure TensorLiouvilleNs16 {Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {κ : ℝ} (X : CoreArithmeticNs1034 p Ω j κ) (P : ConvexMeasureNs1122) (D : ℕ) where
  N : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)
  a : ConvexMeasureStruct138 N j
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.CoreArithmeticNs98 P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  prop_fld_2162 : ∀ S, lift (S ⊓ X.M P ⊔ X.CoreArithmeticNs98 P) = lift S
  lift_top : lift ⊤ = ⊤
  prop_fld_1546 : ∀ S, matrixLinearDef_900 (S ⊓ X.M P) - matrixLinearDef_900 (S ⊓ X.CoreArithmeticNs98 P) ≤ matrixLinearDef_900 (lift S)
  log_le_lem_776 : ∀ S, matrixLinearDef_900 (lift S) ≤ matrixLinearDef_900 (S ⊓ X.M P) - matrixLinearDef_900 (S ⊓ X.CoreArithmeticNs98 P) + P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  top : ∀ d, a.G.π d ≠ 0 → ∀ β, IsConvexMeasureLePred102 p j D d β ≤ P.R + P.Δ + 2
  abs_le_lem_954 : ∀ d, a.G.core_arithmetic_prop_lem_12 {d} ≤ lift (X.C.cell (P.PolynomialRingsNs1660 ∩ {ω | ∀ β, |P.y ω β - IsConvexMeasureLePred102 p j D d β| ≤ 2}))
  abs_exists_of_measurable_lem_4 : ∀ E, MeasurableSet E →
    lift (X.C.cell E) ≤ a.G.core_arithmetic_prop_lem_12 {d | ∃ ω ∈ E ∩ P.PolynomialRingsNs1660, ∀ β, |P.y ω β - IsConvexMeasureLePred102 p j D d β| ≤ 2}
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - IsConvexMeasureLePred102 p j D d β) →
    (a.G.core_arithmetic_prop_lem_12 {d}).matrixLinearDef_58 (coreArithmeticDef_584 a.T (WittSubspaceNs1048.wittDef_82 p (CoreArithmeticNs2718 p) z)) ≤ lift (X.Y z (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 c)
end Geometry

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770

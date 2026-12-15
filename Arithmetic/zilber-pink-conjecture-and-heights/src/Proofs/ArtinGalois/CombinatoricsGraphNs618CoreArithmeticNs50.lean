module
public import Proofs.CoreArithmetic.FieldToF
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

def CoreArithmeticNs50 {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] (b : Module.Basis D ℚ L) (A : MatrixLinearNs110)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) : Prop :=
  ∀ a : L, S.map (matrixDef_8 b (a • (1 : Matrix κ κ L))) ≤ S

abbrev CoreArithmeticNs226 (L : Type) [Field L] [NumberField L] : Type := {p : Pair (𝓞 L) // CoreArithmeticNs3170 L p.P}

structure Ext (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] where
  D : Type
  [mvpolyPolyDerivDef_68 : Fintype D]
  [core_arithmetic_lt_lem_528 : DecidableEq D]
  ω : Module.Basis D ℤ (𝓞 L)
  b : Module.Basis D ℚ L
  b_eq : ∀ j, b j = (ω j : L)
  A : MatrixLinearNs110
  deg : ConvexMeasureNs62 A
  witt_subspace_eq_of_mvpoly_poly_lem_350 : deg.IsLogLePred30 2000
  exact : IsPrimeMemPred4 A
  frob : IsMatrixPrimeEqPred4 A
  W : ConvexMeasureNs210 L
  dense : ∀ (κ : Type) [Fintype κ] (S : W.M.Sub κ), ∀ ε > 0, ∃ S', W.ConvexMeasureNs104 S' ∧ ConvexMeasureNs2062.convexMeasureDef_34 S S' < ε
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (W.M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  card_eq_fld : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), ConvexMeasureNs826.matrixLinearDef_900 (e κ S) = Fintype.card D * ConvexMeasureNs826.matrixLinearDef_900 S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ),
    e κ' (S.map t) = (e κ S).map (matrixDef_8 b t)
  matrix_fld_14 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ'),
    e κ (S.tensorLiouvilleDef_10 t) = (e κ' S).tensorLiouvilleDef_10 (matrixDef_8 b t)
  prop_fld_246 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), CoreArithmeticNs50 b A S → ∃ S', e κ S' = S
  complex_analytic_mem_lem_154 : ∀ (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    e κ ((W.act.hom g).app κ S) = (A.act.hom g).app (κ × D) (e κ S)
  ext : ∀ (κ : Type) [Fintype κ], A.M.Sub κ →o W.M.Sub κ
  matrix_linear_eq_lem_2918 : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), e κ (ext κ U) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : D => U
  prop_fld_1536 : ∀ (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (a : ℝ), x.CombinatoricsGraphNs34 → (W.F x).step a = ext Unit ((A.F x).step a)
  finrank_prop_lem_20 : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), W.ConvexMeasureNs104 S → A.ConvexMeasureNs104 (e κ S)
  combinatorics_graph_prop_lem_1656 : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), A.ConvexMeasureNs104 U → W.ConvexMeasureNs104 (ext κ U)
  galois_mem_lem_4 : (L ≃ₐ[ℚ] L) → ∀ (κ : Type) [Fintype κ], W.M.Sub κ → W.M.Sub κ
  prop_fld_336 : ∀ (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ),
    e κ (galois_mem_lem_4 σ κ S) = (e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ matrixDef_662 b σ)
  scalar : ∀ (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ) (a : 𝓞 L), a ≠ 0 →
    A.matrixMatrixPrimeDef ℓ (matrixDef_8 ω (a • (1 : Matrix κ κ (𝓞 L)))) (e κ S) =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (ConvexMeasureNs826.matrixLinearDef_900 S)
  convex_measure_eq_zero_lem_36 : ∀ (P : Nat.Primes), CoreArithmeticNs3170 L P → ∀ (ι : 𝓞 L →+* PrimeZmodPrimeStruct P) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S : W.M.Sub κ), (A.red P (e κ ((W.act.hom g).app κ S))).map (matrixDef_320 ω ι κ) =
      ((A.res P).act.hom g).app κ ((A.red P (e κ S)).map (matrixDef_320 ω ι κ))
  matrix_linear_eq_of_finrank_lem_2 : ∀ (P : Nat.Primes), CoreArithmeticNs3170 L P → ∀ (ι : 𝓞 L →+* PrimeZmodPrimeStruct P) {κ κ' : Type} [Fintype κ] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] (S : W.M.Sub κ) (S' : W.M.Sub κ'),
    (A.red P (e (κ ⊕ κ') (S.convex_measure_eq_lem_4092 S'))).map (matrixDef_320 ω ι (κ ⊕ κ')) =
      ((A.red P (e κ S)).map (matrixDef_320 ω ι κ)).convex_measure_eq_lem_4092 ((A.red P (e κ' S')).map (matrixDef_320 ω ι κ'))
  convex_measure_le_of_matrix_lem_34 : ∀ (P : Nat.Primes), CoreArithmeticNs3170 L P → ∀ (ι : 𝓞 L →+* PrimeZmodPrimeStruct P) {κ κ' : Type} [Fintype κ] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : W.M.Sub κ),
    ((A.red P (e κ S)).map (matrixDef_320 ω ι κ)).map (t.map ι) ≤ (A.red P (e κ' (S.map (toF t)))).map (matrixDef_320 ω ι κ')
  prop_fld_58 : ∀ (P : Nat.Primes), CoreArithmeticNs3170 L P → ∀ (ι : 𝓞 L →+* PrimeZmodPrimeStruct P) (U : A.M.Sub Unit),
    (A.red P (e Unit (ext Unit U))).map (matrixDef_320 ω ι Unit) = A.red P U

attribute [instance] Ext.mvpolyPolyDerivDef_68 Ext.core_arithmetic_lt_lem_528

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def sumDef_304 {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) : ℝ := h.deg.deg (h.e κ S) / Fintype.card h.D

def ConvexMeasureReductionNs2 (y : h.W.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, h.W.ConvexMeasureNs104 (y.step a)

def galoisLogCardDef (p : CoreArithmeticNs226 L) : ℝ := Real.log (p.1.P : ℕ) / Fintype.card h.D

end Ext

structure ConvexMeasureReductionNs (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] extends Ext L where
  core_arithmetic_eq_lem_17920 : ∀ p : CoreArithmeticNs226 L, TensorLiouvilleNs6 L (𝓞 L) W.M p.1.P p.1.prime_eventually_lem
  res : ∀ p : CoreArithmeticNs226 L, CoreArithmeticNs2216 (core_arithmetic_eq_lem_17920 p) p.1.ι (A.res p.1.P).M
  artin_galois_eq_lem_5446 : ∀ (p : CoreArithmeticNs226 L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ),
    (res p).red S = (A.red p.1.P (e κ S)).map (matrixDef_320 ω p.1.ι κ)
  polynomial_rings_eq_of_mvpoly_poly_lem_238 : ∀ p : CoreArithmeticNs226 L, (core_arithmetic_eq_lem_17920 p).T.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16)
  convex_measure_prop_lem_1384 : ∀ (p : CoreArithmeticNs226 L) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    (polynomial_rings_eq_of_mvpoly_poly_lem_238 p).app g ((core_arithmetic_eq_lem_17920 p).IsPolynomialRingsExistsPred102 S) = (core_arithmetic_eq_lem_17920 p).IsPolynomialRingsExistsPred102 ((W.act.hom g).app κ S)
  artin_galois_mem_of_matrix_lem_14 : ∀ (p : CoreArithmeticNs226 L) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)),
    ∀ S ∈ (core_arithmetic_eq_lem_17920 p).T.C κ, (polynomial_rings_eq_of_mvpoly_poly_lem_238 p).app g ((core_arithmetic_eq_lem_17920 p).polynomial_rings_le_of_nat_deg_lem t S) = (core_arithmetic_eq_lem_17920 p).polynomial_rings_le_of_nat_deg_lem t ((polynomial_rings_eq_of_mvpoly_poly_lem_238 p).app g S)
  prop_fld_1974 : ∀ (p : CoreArithmeticNs226 L), ∀ U ∈ W.IsAbsExistsPred4, ∀ U' ∈ W.IsAbsExistsPred4, (core_arithmetic_eq_lem_17920 p).IsPolynomialRingsExistsPred102 (U ⊔ U') = (core_arithmetic_eq_lem_17920 p).IsPolynomialRingsExistsPred102 U ⊔ (core_arithmetic_eq_lem_17920 p).IsPolynomialRingsExistsPred102 U'
  matrix_sum_eq_lem_206 : ∀ (P : Nat.Primes) (s : Finset (CoreArithmeticNs226 L)), (∀ p ∈ s, p.1.P = P) →
    ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : W.M.Sub κ),
      ∑ p ∈ s, (core_arithmetic_eq_lem_17920 p).tau_2 t S ≤ A.matrixMatrixPrimeDef P (matrixDef_8 ω t) (e κ S)

namespace ConvexMeasureReductionNs
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

def norm_iff_lem (p : CoreArithmeticNs226 L) : Place (h.W.M.Sub Unit) := (h.core_arithmetic_eq_lem_17920 p).norm_iff_lem

def primeDef_126 (p : CoreArithmeticNs226 L) (y : h.W.M.F) : (h.A.res p.1.P).M.F := (h.res p).primeDef_126 y

end ConvexMeasureReductionNs

end AnalyticZeroFree.Field

module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart65

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

structure WittSubspaceNs622 (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : MatrixLinearNs110) where
  W : ConvexMeasureNs210 L
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (W.M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  card_eq_fld : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), ConvexMeasureNs826.matrixLinearDef_900 (e κ S) = Fintype.card D * ConvexMeasureNs826.matrixLinearDef_900 S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ),
    e κ' (S.map t) = (e κ S).map (matrixDef_8 b t)
  matrix_fld_14 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ'),
    e κ (S.tensorLiouvilleDef_10 t) = (e κ' S).tensorLiouvilleDef_10 (matrixDef_8 b t)
  matrix_le_lem_252 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ), CoreArithmeticNs50 b A (e κ S)
  prop_fld_246 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), CoreArithmeticNs50 b A S → ∃ S', e κ S' = S
  complex_analytic_mem_lem_154 : ∀ (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    e κ ((W.act.hom g).app κ S) = (A.act.hom g).app (κ × D) (e κ S)
  ext : ∀ (κ : Type) [Fintype κ], A.M.Sub κ →o W.M.Sub κ
  matrix_linear_eq_lem_2918 : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), e κ (ext κ U) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : D => U
  prop_fld_1536 : ∀ (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (a : ℝ), x.CombinatoricsGraphNs34 → (W.F x).step a = ext Unit ((A.F x).step a)

def WittSubspaceNs622.primeDef_242 {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    {b : Module.Basis D ℚ L} {A : MatrixLinearNs110} (core_arithmetic_eq_lem_16174 : WittSubspaceNs622 L b A) (ω : Module.Basis D ℤ (𝓞 L)) {P : Nat.Primes}
    (ι : 𝓞 L →+* PrimeZmodPrimeStruct P) {κ : Type} [Fintype κ] [DecidableEq κ] (S : core_arithmetic_eq_lem_16174.W.M.Sub κ) : (A.res P).M.Sub κ :=
  (A.red P (core_arithmetic_eq_lem_16174.e κ S)).map (matrixDef_320 ω ι κ)

def GaloisFinrankStruct4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : MatrixLinearNs110)
    (ω : Module.Basis (Fin (Module.finrank ℚ L)) ℤ (𝓞 L)),
    ∃ b : Module.Basis (Fin (Module.finrank ℚ L)) ℚ L, (∀ j, b j = (ω j : L)) ∧ ∃ core_arithmetic_eq_lem_16174 : WittSubspaceNs622 L b A,
      (∀ {κ : Type} [Fintype κ] (S : core_arithmetic_eq_lem_16174.W.M.Sub κ), core_arithmetic_eq_lem_16174.W.ConvexMeasureNs104 S → A.ConvexMeasureNs104 (core_arithmetic_eq_lem_16174.e κ S)) ∧
      (∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), A.ConvexMeasureNs104 U → core_arithmetic_eq_lem_16174.W.ConvexMeasureNs104 (core_arithmetic_eq_lem_16174.ext κ U)) ∧
      (∀ {κ : Type} [Fintype κ] (S : core_arithmetic_eq_lem_16174.W.M.Sub κ), ∀ ε > 0, ∃ S', core_arithmetic_eq_lem_16174.W.ConvexMeasureNs104 S' ∧ ConvexMeasureNs2062.convexMeasureDef_34 S S' < ε) ∧
      (∀ (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : core_arithmetic_eq_lem_16174.W.M.Sub κ) (a : 𝓞 L), a ≠ 0 →
        A.matrixMatrixPrimeDef ℓ (matrixDef_8 ω (a • (1 : Matrix κ κ (𝓞 L)))) (core_arithmetic_eq_lem_16174.e κ S) =
          (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (ConvexMeasureNs826.matrixLinearDef_900 S)) ∧
      ∀ (P : Nat.Primes), CoreArithmeticNs3170 L P → ∀ ι : 𝓞 L →+* PrimeZmodPrimeStruct P,
        (∀ (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {κ : Type} [Fintype κ] [DecidableEq κ] (S : core_arithmetic_eq_lem_16174.W.M.Sub κ),
          core_arithmetic_eq_lem_16174.primeDef_242 ω ι ((core_arithmetic_eq_lem_16174.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (core_arithmetic_eq_lem_16174.primeDef_242 ω ι S)) ∧
        (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (S : core_arithmetic_eq_lem_16174.W.M.Sub κ)
          (S' : core_arithmetic_eq_lem_16174.W.M.Sub κ'), core_arithmetic_eq_lem_16174.primeDef_242 ω ι (S.convex_measure_eq_lem_4092 S') = (core_arithmetic_eq_lem_16174.primeDef_242 ω ι S).convex_measure_eq_lem_4092 (core_arithmetic_eq_lem_16174.primeDef_242 ω ι S')) ∧
        (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L))
          (S : core_arithmetic_eq_lem_16174.W.M.Sub κ), (core_arithmetic_eq_lem_16174.primeDef_242 ω ι S).map (t.map ι) ≤ core_arithmetic_eq_lem_16174.primeDef_242 ω ι (S.map (toF t))) ∧
        ∀ U : A.M.Sub Unit, core_arithmetic_eq_lem_16174.primeDef_242 ω ι (core_arithmetic_eq_lem_16174.ext Unit U) = A.red P U

end AnalyticZeroFree.Field

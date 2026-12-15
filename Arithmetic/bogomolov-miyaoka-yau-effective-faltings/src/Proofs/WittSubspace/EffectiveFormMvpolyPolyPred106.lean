module
public import Proofs.WittSubspace.EffectiveFormDefsWittMvpolyPoly
public import Proofs.WittSubspace.CurveReductionInfPlaceFinPart2
public import Proofs.WittSubspace.PolynomialRingsNs52PolynomialRingsNs1084

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction.EffectiveForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open Arithmetic2.V.WittSubspaceNs60 (InfPlaceFinrankLogStruct4 WittSubspaceNs124 FinrankLogSumStruct)
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 PolynomialRingsNs54)
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Fintype (card)

def IsMvpolyPolyPropPred106 {ι : Type} (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (u : ι) (k : ℕ) (τ : ι → ℝ)
    (γ : ℝ) : Prop := ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : ArtinGaloisNs1088 p ι (MatrixLinearNs370.AlgClosureLoc6 p), IsWittMvpolyPropPred S D x₀ →
  ∃ P R : MatrixLinearNs166 (MatrixLinearNs370.AlgClosureLoc6 p) 2 ι, P ∈ IsSubmoduleAbsLePred p _ _ τ γ ∧ P ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ R ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x₀ P ≠ 0 ∧ ∀ x : ArtinGaloisNs1088 p ι (MatrixLinearNs370.AlgClosureLoc6 p), IsWittMvpolyPropPred S D x →
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x P = (x u).coeff 0 ^ p * ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x R

variable (G : ℕ → ℕ)

def FinrankStruct128 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : PlaquetteModels ι) (u : ι) (g : ℕ), 𝒟.Sized2 g →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ (J γ : ℝ) (x : ι → 𝓞 F) (τ : ι → ℝ),
    G g * discrLogAbsDef_6 F ≤ J → IsWittMvpolyPolyEqZeroPred2 (Set.range 𝒟.rel) x → aeval x 𝒟.E ≠ 0 → (∀ l, logHeightFinrankDef_2 (x l) ≤ τ l * J ∧ τ l ≤ g) → 0 ≤ γ →
    IsMvpolyPolyPropPred106 (Set.range 𝒟.rel) 𝒟.E u g τ γ → artinGaloisDef (Algebra.norm ℤ (x u)) < (finrank ℚ F * γ + 1 / g) * J

def MvpolyPolyIdealStruct88 : Prop := ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (S : Set (MvPolynomial (ι ⊕ ι') ℤ))
  (u : ι) (g : ℕ), card ι + card ι' ≤ g → IsMvpolyPolyMvpolyMemPred g S →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ (J γ : ℝ) (x : ι → 𝓞 F) (t : ι' → F) (τ : ι → ℝ),
    G g * discrLogAbsDef_6 F ≤ J → IsWittMvpolyPolyEqZeroPred2 S (Sum.elim (fun l => (x l : F)) t) → (∀ l, logHeightFinrankDef_2 (x l) ≤ τ l * J ∧ τ l ≤ g) → 0 ≤ γ →
    IsPrimeMvpolyPolyExistsPred (Ideal.span S) u g τ γ → artinGaloisDef (Algebra.norm ℤ (x u)) < (finrank ℚ F * γ + 1 / g) * J

def IsMvpolyPolyInfPlaceLePred4 : Prop :=
  ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι)
    (g : ℕ), card ι + card ζ + card φ ≤ g → IsMvpolyPolyMvpolyMemPred g S → IsPrimeCoeffMvpolyExistsPred (Ideal.span S) z β g →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), G g * discrLogAbsDef_6 F ≤ J → IsWittMvpolyPolyEqZeroPred2 S t →
        (∀ f i, ht (t (z f i)) ≤ g * J) → (∀ f, t (β f) ≠ 0 ∧ ht (t (β f)) ≤ g * J) →
        (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, G g * Real.log (v (t (z (a v) i))) ≤ J) →
        g * infPlaceFinPlaceDef_2 (fun f => t (β f)) a b < J

def IsWittSubspaceEqPred336 : Prop := InfPlaceFinrankLogStruct4 → PolynomialRingsNs54 → IsMvpolyPolyPrimeLePred46 → ∀ G G', Lift G G' → IsMvpolyPolyFinrankExistsPred36 G →
  MvpolyPolyCoeffStruct52 G → WittSubspaceStruct54 G → ArtinGaloisNs2974 G → MvpolyPolyPrimeStruct56 G → FinrankStruct128 G'
def IsWittSubspaceEqPred1082 : Prop := InfPlaceFinrankLogStruct4 → ∀ G G', Lift G G' → PolynomialRingsNs82 G → IsArtinGaloisExistsPred468 G →
  FinrankStruct128 G → MvpolyPolyIdealStruct88 G'
def IsWittSubspaceEqPred202 : Prop := InfPlaceFinrankLogStruct4 → PolynomialRingsNs54 → ∀ G G', Lift G G' → InfPlaceFinPlaceStruct8 G → MvpolyPolyIdealStruct88 G →
  IsMvpolyPolyInfPlaceLePred4 G'
def IsWittSubspaceEqPred914 : Prop := InfPlaceFinrankLogStruct4 → ∀ G, CoreArithmeticNs3170 G → IsMvpolyPolyInfPlaceLePred4 G → IsMvpolyPolyInfPlaceExistsPred2

structure WittSubspaceNs1034 : Prop where
  witt_subspace_eq_of_mvpoly_poly_lem_350 : IsPolynomialRingsLePred138
  house : InfPlaceFinrankLogStruct4
  core_arithmetic_eq_lem_14920 : PolynomialRingsNs54
  finrank_lt_lem_48 : WittSubspaceNs124
  denominator : FinrankLogSumStruct
  dual : WittSubspaceWeightNs10.Core.MatrixDetCardStruct
  wide : IsWittSubspaceEqPred1278
  specialize : PolynomialRingsNs778
  val_fld_1182 : IsWittSubspaceEqPred916
  merge : WittSubspaceNs678
  power : MvpolyPolyCoeffStruct62
  extract : WittSubspaceStruct2
  root : IsWittPolyDerivExistsPred6
  val_fld_756 : IsWittSubspaceEqPred928
  determinant : IsPolynomialRingsEqPred358
  val_fld_6096 : IsCoreArithmeticEqPred1560
  transfer : IsCoreArithmeticEqPred906
  abs_sum_le_of_matrix_det_lem : IsWittSubspaceEqPred308
  step : WittSubspaceNs1042
  artin_galois_eq_lem_7100 : IsCoreArithmeticEqPred2824
  combinatorics_graph_eq_lem_238 : PolynomialRingsShiftNs2
  projection : IsWittSubspaceEqPred66
  components : IsMvpolyPolyPrimeLePred46
  simple : MvpolyPolyIdealStruct162
  reduced : MvpolyPolyIdealStruct10
  core_arithmetic_eq_lem_24118 : IsWittSubspaceEqPred1216
  retraction : IsWittSubspaceEqPred196
  one : IsWittSubspaceEqPred404
  zero : MatrixLinearNs2302
  normal : IsWittSubspaceEqPred1564
  kill : MatrixLinearNs2436
  algebra : IsWittSubspaceEqPred20
  diagonal : IsWittSubspaceEqPred336
  integral : IsWittSubspaceEqPred1082
  point : IsWittSubspaceEqPred202

theorem witt_subspace_prop_lem_260 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsPolynomialRingsLePred138) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (i j : ℕ) :
    CoreArithmeticNs78 1 (jump^[i] G) (jump^[1 + j + i] G) ∧ Lift (jump^[i] G) (jump^[1 + j + i] G) := by
  have good : ∀ i, CoreArithmeticNs3170 (jump^[i] G) := fun i => by
    induction i with
    | zero => exact hG
    | succ i ih => rw [Function.iterate_succ_apply']; exact (witt_subspace_eq_of_mvpoly_poly_lem_350 _ ih).2.2.1
  have h : CoreArithmeticNs78 1 (jump^[i] G) (jump^[1 + j + i] G) := by
    rw [Function.iterate_add_apply]
    exact (witt_subspace_eq_of_mvpoly_poly_lem_350 _ (good i)).2.2.2.2.2.2.2.2.2.1 1 j
  exact ⟨h, ((witt_subspace_eq_of_mvpoly_poly_lem_350 _ (good i)).2.2.2.2.2.2.2.2.2.2 0 _ h).1⟩

theorem witt_subspace_prop_lem_808 (s : WittSubspaceNs1034) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (abelian_heights_prop_lem_146 : IsCardLePred42 G) :
    IsMvpolyPolyInfPlaceLePred4 (jump^[7] G) := by
  have L := fun i j => (witt_subspace_prop_lem_260 s.witt_subspace_eq_of_mvpoly_poly_lem_350 hG i j).2
  have J := fun i j => (witt_subspace_prop_lem_260 s.witt_subspace_eq_of_mvpoly_poly_lem_350 hG i j).1
  have det := s.determinant s.power _ _ (L 0 0)
  have matrix_linear_prop_lem_2132 := s.val_fld_6096 _ _ (L 0 0)
  have abs_sum_le_of_matrix_det_lem := s.abs_sum_le_of_matrix_det_lem _ _ (L 0 0)
  have sumDef_340 := fun j => s.core_arithmetic_eq_lem_24118 _ _ (L 0 j)
  have form := s.normal s.components s.root s.simple s.reduced _ _ (L 2 0) (sumDef_340 1)
    (s.one s.components _ _ (L 1 0) (sumDef_340 0)) (s.zero s.components s.power _ _ (L 1 0) (sumDef_340 0))
  have kill := s.kill s.components (s.retraction s.components) _ _ (L 3 0) (sumDef_340 2) form
  have diag := s.diagonal s.house s.core_arithmetic_eq_lem_14920 s.components _ _ (L 4 0) (s.wide _ _ (L 0 3) abelian_heights_prop_lem_146)
    (s.specialize _ _ (L 0 3)) (sumDef_340 3) kill (s.algebra s.core_arithmetic_eq_lem_14920 s.components _ _ (L 0 3))
  have artin_galois_eq_lem_7100 := s.artin_galois_eq_lem_7100 s.extract _ _ (J 2 2) (s.transfer _ _ (L 1 0) det matrix_linear_prop_lem_2132) (s.step _ _ (L 1 0) det matrix_linear_prop_lem_2132 abs_sum_le_of_matrix_det_lem)
  have proj := s.projection _ _ (J 2 2)
    (s.combinatorics_graph_eq_lem_238 s.root _ _ (L 1 0) (s.val_fld_756 s.power _ _ (L 0 0)) det matrix_linear_prop_lem_2132 abs_sum_le_of_matrix_det_lem)
  exact s.point s.house s.core_arithmetic_eq_lem_14920 _ _ (L 6 0)
    (s.merge s.finrank_lt_lem_48 s.denominator _ _ (L 1 4) (s.val_fld_1182 s.dual _ _ (L 0 0)).1)
    (s.integral s.house _ _ (L 5 0) proj artin_galois_eq_lem_7100 diag)

end Arithmetic2.CurveReduction.EffectiveForm

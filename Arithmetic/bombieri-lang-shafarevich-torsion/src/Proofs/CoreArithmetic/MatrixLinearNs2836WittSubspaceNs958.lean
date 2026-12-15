module
public import Proofs.WittSubspace.MatrixLinearNs2836MatrixStruct28
public import Proofs.MatrixLinear.MatrixLinearNs2836MatrixLinearNe
public import Proofs.CoreArithmetic.MatrixLinearNs2836ModelArtinGaloisNs38

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open Arithmetic2.V.EffectiveForm PolynomialRingsNs1904

structure WittSubspaceNs958 (M₁ : ℕ → ℕ) (M₂ M₃ : ℕ → ℕ → ℕ) (G : ℕ → ℕ) : Prop where
  core_arithmetic_eq_lem_14920 : PolynomialRingsNs54 G
  polynomial_rings_le_lem_78 : IsWittSubspaceNeZeroPred8 G
  sections : IsMatrixLinearEqPred1438 G
  matrix_linear_dvd_of_ideal_prime_lem : V.MatrixLinearNs768.IsCoreArithmeticEqPred366 G
  cones : IsWittSubspaceExistsPred92 G M₁
  frames : IsAbelianHeightsLePred86 M₂ fun g n M d => G (g + n + M) * d
  separates : PolynomialRingsNs312 M₃
  harmonic : IsWittSubspaceExistsPred276 M₃ G
  IsMvpolyPolySubmoduleExistsPred18 : IsWittSubspaceEqPred186 M₃ G

structure WittSubspaceNs1034 : Prop where
  witt_subspace_eq_of_mvpoly_poly_lem_350 : IsPolynomialRingsLePred138
  diagonal : IsMatrixExistsPred28
  invertible : MatrixLinearNs2320
  volume : AbelianHeightsNs214
  form : MatrixLinearNs742
  val_fld_6368 : AbelianHeightsNs126
  point : WittSubspaceNs850
  chain : IsMvpolyPolyDerivExistsPred4
  minor : MatrixLinearNs2424
  mvpoly_poly_ideal_eq_zero_lem_10 : IsPolynomialRingsEqPred38
  artin_galois_eq_lem_9182 : CombinatoricsGraphNs854
  forms : PolynomialRingsNs1512
  projection : PolynomialRingsNs1946
  levelZero : MatrixLinearNs2302
  sections : IsMatrixLinearEqPred798
  kernel : PolynomialRingsNs2204
  matrix_linear_dvd_of_ideal_prime_lem : PolynomialRingsNs1836
  generic : PolynomialRingsNs2044
  step : AbelianHeightsNs546
  all : IsWittSubspaceEqPred478
  evaluation : IsPrimeEqPred30
  matrix_linear_eq_zero_lem_202 : IsMatrixPrimeExistsPred12
  core_arithmetic_eq_lem_18102 : CoreArithmeticNs3366
  shape : MatrixLinearNs964
  change : MatrixLinearSlotNs
  flat : IsCoreArithmeticEqPred2384
  rank : MatrixLinearNs1296
  val_fld_4826 : PolynomialRingsNs806
  roots : WittSubspaceNs1094
  positivity : PolynomialRingsNs1430
  schemes_curves_prop_lem_330 : IsWittSubspaceEqPred920
  sized : IsWittSubspaceEqPred182
  core_arithmetic_eq_lem_23528 : PolynomialRingsNs730
  deriv_mem_fld : PolynomialRingsNs424
  matrixDef_68 : IsWittSubspaceEqPred888
  complex : CombinatoricsGraphNs1104
  points : ArtinGaloisNs1178
  top : AbelianHeightsNs88

def coreArithmeticDef_2498 (M₁ : ℕ → ℕ) (M₂ M₃ : ℕ → ℕ → ℕ) (g n : ℕ) : ℕ :=
  let N := matrix_linear_le_lem_536 (max g 2) n
  M₁ (max g 2) * (M₂ (max g 2) N * M₃ (max g 2) N * M₃ (max g 2) (wittSubspaceDef_444 (max g 2) N))

theorem core_arithmetic_eq_lem_2374 (S : WittSubspaceNs1034) {M₁ : ℕ → ℕ} {M₂ M₃ : ℕ → ℕ → ℕ} {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G)
    (h : CoreArithmeticNs3494 G (WittSubspaceNs958 M₁ M₂ M₃)) :
    IsLogHeightDiscrFinrankLePred (coreArithmeticDef_2498 M₁ M₂ M₃) fun g n M d => jump^[6] G (g + n + M + d) := by
  have good : ∀ i, CoreArithmeticNs3170 (jump^[i] G) := fun i => by
    induction i with
    | zero => exact hG
    | succ i ih => rw [Function.iterate_succ_apply']; exact (S.witt_subspace_eq_of_mvpoly_poly_lem_350 _ ih).2.2.1
  have J : ∀ i j, CoreArithmeticNs78 1 (jump^[i] G) (jump^[1 + j + i] G) := fun i j => by
    rw [Function.iterate_add_apply]; exact (S.witt_subspace_eq_of_mvpoly_poly_lem_350 _ (good i)).2.2.2.2.2.2.2.2.2.1 1 j
  have L : ∀ i j, Lift (jump^[i] G) (jump^[1 + j + i] G) := fun i j =>
    ((S.witt_subspace_eq_of_mvpoly_poly_lem_350 _ (good i)).2.2.2.2.2.2.2.2.2.2 0 _ (J i j)).1
  have I : ∀ i, WittSubspaceNs958 M₁ M₂ M₃ (jump^[i] G) := fun i =>
    h _ (by simpa using ((S.witt_subspace_eq_of_mvpoly_poly_lem_350 _ hG).2.2.2.2.2.2.2.2.2.1 0 i).2)
  have A : ∀ i, IsWittSubspaceEqPred448 (jump^[i] G) := fun i => ⟨(I i).core_arithmetic_eq_lem_14920.1, (I i).core_arithmetic_eq_lem_14920.2.1, (I i).core_arithmetic_eq_lem_14920.2.2.1⟩
  have zero := S.levelZero (S.forms (S.mvpoly_poly_ideal_eq_zero_lem_10 S.chain) S.artin_galois_eq_lem_9182) _ _ (L 1 0) (I 1).core_arithmetic_eq_lem_14920 (I 1).sections
    (S.projection S.minor _ _ (J 0 0) (I 0).core_arithmetic_eq_lem_14920)
  have point := S.point _ _ (L 2 0) (S.volume _ _ (L 0 1)) (S.val_fld_6368 _ _ (L 1 0) (S.form S.invertible _ _ (L 0 0)))
  have step := S.step _ _ (L 3 0) (I 3).core_arithmetic_eq_lem_14920 point (S.kernel (S.sections S.chain) _ _ (L 2 0) (I 2).core_arithmetic_eq_lem_14920 zero)
    (S.matrix_linear_dvd_of_ideal_prime_lem _ _ (L 0 2) (I 0).core_arithmetic_eq_lem_14920 (I 0).matrix_linear_dvd_of_ideal_prime_lem) (S.generic _ _ (L 0 2) (I 0).core_arithmetic_eq_lem_14920)
  have matrixDef_68 := S.matrixDef_68 S.val_fld_4826 (core_arithmetic_prop_lem_2832 (S.core_arithmetic_eq_lem_18102 S.evaluation) (S.shape S.evaluation) S.change
    (S.flat S.matrix_linear_eq_zero_lem_202) S.rank) S.roots _ _ (L 1 3) (A 1) (S.deriv_mem_fld _ _ (L 0 0) (A 0) (I 0).polynomial_rings_le_lem_78)
  have points := S.points S.complex _ _ _ _ _ (L 1 3) (I 1).frames (I 1).IsMvpolyPolySubmoduleExistsPred18
    (S.positivity _ _ _ (L 0 0) (I 0).separates (I 0).harmonic (I 0).IsMvpolyPolySubmoduleExistsPred18)
  exact S.top S.diagonal S.core_arithmetic_eq_lem_23528 _ _ _ _ (L 5 0) (fun g n hg => Nat.mul_pos (Nat.mul_pos ((I 0).frames g hg n).1
    ((I 0).separates g n hg).1) ((I 0).separates g _ hg).1) (I 5).cones (S.schemes_curves_prop_lem_330 _ _ (L 0 4)) (S.sized _ _ (L 0 4))
    matrixDef_68 points (S.all _ _ (J 4 0) step)

end Arithmetic2.AbelianHeights.MatrixLinearNs2836

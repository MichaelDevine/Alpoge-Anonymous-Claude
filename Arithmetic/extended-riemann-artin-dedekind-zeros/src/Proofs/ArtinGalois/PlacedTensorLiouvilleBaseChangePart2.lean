module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleGenConvexMeasureGenPart2
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs12Part3
import Proofs.ArtinGalois.CoreArithmeticBlocksNs2CoeffEqZeroPart2
import Proofs.CoreArithmetic.CoreArithmeticBlocksNs2LatticeCoreArithmetic2556

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

structure ConvexMeasureNs826.BaseChange {K K' : Type} [Field K] [Field K'] [Algebra K K'] (M : ConvexMeasureNs826.{u} K)
    (N : ConvexMeasureNs826.{u} K') where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  prop_fld_1656 : ∀ ι [Fintype ι] A, ConvexMeasureNs826.matrixLinearDef_900 (app ι A) = ConvexMeasureNs826.matrixLinearDef_900 A
  core_arithmetic_eq_lem_4674 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap K K'))
  matrix_fld_26 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) B,
    app ι (B.tensorLiouvilleDef_10 t) = (app κ B).tensorLiouvilleDef_10 (t.map (algebraMap K K'))
  reg : ∀ (F : IntermediateField K K') {n : Type} [Fintype n] [DecidableEq n]
    (b : Module.Basis n K F) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι F) (A : M.Sub ι),
    Fintype.card n * ConvexMeasureNs826.matrixLinearDef_900 (M := N) ((app ι A).map (t.map F.val)) = ConvexMeasureNs826.matrixLinearDef_900 (M := M)
      ((CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : n => A).map
        (Matrix.of fun (k : κ × n) (i : ι × n) => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2))
  dense : ∀ ι [Fintype ι] (B : N.Sub ι), ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ)
    (t : Matrix ι κ K'), ConvexMeasureNs2062.convexMeasureDef_34 B ((app κ A).map t) < ε

private theorem artin_galois_lt_lem_508 {R : Type} [CommRing R] {N : ConvexMeasureNs826.{u} R} {ι : Type} [Fintype ι]
    {C X : N.Sub ι} {ε : ℝ} (h : N.rel X C + N.rel C X < ENNReal.ofReal ε) : ConvexMeasureNs2062.convexMeasureDef_34 C X < ε := by
  rw [ConvexMeasureNs2062.convex_measure_le_lem_906, ← ConvexMeasureNs826.core_arithmetic_eq_lem_10086, ← ConvexMeasureNs826.core_arithmetic_eq_lem_10086, add_comm,
    ← ENNReal.toReal_add (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _) (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _)]
  exact ENNReal.toReal_lt_of_lt_ofReal h

theorem ConvexMeasureNs826.artin_galois_nonempty_lem_12 {K K' : Type} [Field K] [Field K'] [Algebra K K']
    [Algebra.IsAlgebraic K K'] (M : ConvexMeasureNs826.{u} K) :
    ∃ N : ConvexMeasureNs826.{u} K', Nonempty (ConvexMeasureNs826.BaseChange M N) := by
  classical
  obtain ⟨N, φ, hd, hrel⟩ := CoreArithmeticNs3730.convex_measure_exists_lem_338 (CoreArithmeticBlocksNs2.artinGaloisDef_190 K' M)
  have hfin : N.rel (⊤ : N.toCoreArithmeticNs170.Sub Unit) ⊥ ≠ ∞ := by
    rw [← CoreArithmeticNs170.Hom.matrix_linear_eq_lem_13016 φ (ι := Unit), ← CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9968 φ (ι := Unit), hrel]
    exact CoreArithmeticBlocksNs2.core_arithmetic_ne_of_matrix_lem _ _
  refine ⟨⟨N, hfin⟩, ⟨⟨fun ι _ => (φ.app ι).comp (CoreArithmeticBlocksNs2.artinGaloisDef_1052 K' M ι), ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro ι _ A
    show (N.rel _ ⊥).toReal = _
    rw [BoundedLatticeHom.comp_apply, ← CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9968 φ (ι := ι), hrel]
    exact CoreArithmeticBlocksNs2.artin_galois_eq_lem_8164 A
  · intro ι κ _ _ t A
    simp [CoreArithmeticBlocksNs2.artin_galois_eq_of_matrix_lem_100, φ.core_arithmetic_eq_lem_4674]
  · intro ι κ _ _ t C
    simp [CoreArithmeticBlocksNs2.artin_galois_eq_of_matrix_lem_50, φ.matrix_fld_26]
  · intro F n _ _ b ι κ _ _ t A
    show (_ : ℝ) * (N.rel _ ⊥).toReal = _
    rw [BoundedLatticeHom.comp_apply, ← φ.core_arithmetic_eq_lem_4674, ← CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9968 φ (ι := κ), hrel]
    exact CoreArithmeticBlocksNs2.card_eq_of_matrix_lem_18 b t A
  · intro ι _ C ε hε
    obtain ⟨S, hS⟩ := hd ι C (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    obtain ⟨κ, _, A, t, rfl⟩ := CoreArithmeticBlocksNs2.MatrixStruct8 S
    refine ⟨κ, inferInstance, A, t, ?_⟩
    rw [BoundedLatticeHom.comp_apply, ← φ.core_arithmetic_eq_lem_4674]
    exact artin_galois_lt_lem_508 hS

namespace ConvexMeasureNs826.BaseChange
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {M M' : ConvexMeasureNs826.{u} K} {N N' : ConvexMeasureNs826.{u} K'}
  (B : BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_linear_eq_lem_1308 (A : M.Sub ι) (C : M.Sub κ) :
    B.app _ (A.convex_measure_eq_lem_4092 C) = (B.app ι A).convex_measure_eq_lem_4092 (B.app κ C) := by
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700, InfHomClass.map_inf, B.matrix_fld_26, B.matrix_fld_26, submodule_iff_lem_204, submodule_iff_lem_204,
    ← CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700]

theorem matrix_linear_eq_lem_9818 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    B.app _ (CoreArithmeticNs170.Sub.coreArithmeticDef_34 A) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => B.app ι (A j) := by
  simp only [CoreArithmeticNs170.Sub.submodule_eq_lem_2, map_finset_inf, Function.comp_def, B.matrix_fld_26, submodule_iff_lem_204]

variable [Algebra.IsAlgebraic K K']

private theorem artin_galois_prop_of_matrix_lem_12 (B' : BaseChange M' N') (A : M.Sub ι) (A' : M'.Sub ι)
    (t : Matrix κ ι K')
    (h : ∀ (F : IntermediateField K K') (n : ℕ) (b : Module.Basis (Fin n) K F) (s : Matrix κ ι F),
      matrixLinearDef_900 (M := M) ((CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : Fin n => A).map (CoreArithmeticBlocksNs2.matrixMatrixDef_180 b s)) =
        matrixLinearDef_900 (M := M') ((CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : Fin n => A').map (CoreArithmeticBlocksNs2.matrixMatrixDef_180 b s))) :
    matrixLinearDef_900 (M := N) ((B.app ι A).map t) = matrixLinearDef_900 (M := N') ((B'.app ι A').map t) := by
  classical
  obtain ⟨F, hF, s, -, rfl⟩ := CoreArithmeticBlocksNs2.coeff_eq_zero_of_mvpoly_poly_lem_50 t (⊥ : IntermediateField K K')
  let b := Module.finBasis K F
  refine mul_left_cancel₀ (CoreArithmeticBlocksNs2.card_lt_lem b).ne' ?_
  rw [B.reg F b s A, B'.reg F b s A']
  exact h F _ b s

theorem artin_galois_prop_of_matrix_lem_2 (B' : BaseChange M' N') {T : Type} (U : T → M.Sub Unit) (U' : T → M'.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      matrixLinearDef_900 (M := M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => t r i) (U (a i))) =
      matrixLinearDef_900 (M := M') (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    matrixLinearDef_900 (M := N) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => t r i) (B.app Unit (U (a i)))) =
      matrixLinearDef_900 (M := N') (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => t r i) (B'.app Unit (U' (a i)))) := by
  classical
  rw [ConvexMeasureNs826.matrix_eq_lem_654, ConvexMeasureNs826.matrix_eq_lem_654, ← B.matrix_linear_eq_lem_9818, ← B'.matrix_linear_eq_lem_9818]
  refine artin_galois_prop_of_matrix_lem_12 B B' _ _ _ fun F n b s => ?_
  obtain ⟨s', rfl⟩ : ∃ s' : Matrix ρ κ F, s = Matrix.of fun k (p : Unit × κ) => s' k p.2 :=
    ⟨fun k i => s k ((), i), by ext k ⟨⟨⟩, i⟩; rfl⟩
  rw [CoreArithmeticBlocksNs2.matrix_eq_lem_2972, CoreArithmeticBlocksNs2.matrix_eq_lem_2972]
  exact h (CoreArithmeticBlocksNs2.matrixMatrixDef_180 b s') fun p => a p.1

theorem congr {T : Type} (U U' : T → M.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      matrixLinearDef_900 (M := M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => t r i) (U (a i))) =
      matrixLinearDef_900 (M := M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    matrixLinearDef_900 (M := N) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => t r i) (B.app Unit (U (a i)))) =
      matrixLinearDef_900 (M := N) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => t r i) (B.app Unit (U' (a i)))) :=
  B.artin_galois_prop_of_matrix_lem_2 B U U' h t a

theorem artin_galois_eq_lem_3414 (B' : BaseChange M' N') (ψ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170) (hψ : ConvexMeasureNs748 ψ) :
    ∃! χ : N.toCoreArithmeticNs170.Hom N'.toCoreArithmeticNs170, ConvexMeasureNs748 χ ∧
      ∀ ι [Fintype ι] A, χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) := by
  classical
  let P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop := fun ι _ C C' =>
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
      C = (B.app κ A).map t ∧ C' = (B'.app κ (ψ.app κ A)).map t
  have matrix_linear_le_lem_796 (ι : Type) [Fintype ι] (A : M.Sub ι) : P ι (B.app ι A) (B'.app ι (ψ.app ι A)) :=
    ⟨ι, inferInstance, A, 1, by simp, by simp⟩
  have hlg {ι : Type} [Fintype ι] {C C'} : P ι C C' → matrixLinearDef_900 C' = matrixLinearDef_900 C := by
    rintro ⟨κ, _, A, t, rfl, rfl⟩
    refine (artin_galois_prop_of_matrix_lem_12 B B' A (ψ.app κ A) t fun F n b s => ?_).symm
    rw [← ψ.matrix_linear_eq_lem_9818, ← ψ.core_arithmetic_eq_lem_4674]
    exact (hψ _ _).symm
  have hsup {ι : Type} [Fintype ι] {C C' D D'} : P ι C C' → P ι D D' → P ι (C ⊔ D) (C' ⊔ D') := by
    rintro ⟨κ₁, _, A₁, t₁, rfl, rfl⟩ ⟨κ₂, _, A₂, t₂, rfl, rfl⟩
    exact ⟨κ₁ ⊕ κ₂, inferInstance, A₁.convex_measure_eq_lem_4092 A₂, Matrix.fromCols t₁ t₂,
      by rw [B.matrix_linear_eq_lem_1308, CoreArithmeticNs170.Sub.matrix_eq_lem_624],
      by rw [ψ.matrix_linear_eq_lem_1308, B'.matrix_linear_eq_lem_1308, CoreArithmeticNs170.Sub.matrix_eq_lem_624]⟩
  have mvpoly_poly_coeff_eq_lem_106 {ι κ' : Type} [Fintype ι] [Fintype κ'] (s : Matrix κ' ι K') {C C'} :
      P ι C C' → P κ' (C.map s) (C'.map s) := by
    rintro ⟨κ, _, A, t, rfl, rfl⟩
    exact ⟨κ, inferInstance, A, s * t, CoreArithmeticNs170.Sub.matrix_eq_lem_46 _ _ _, CoreArithmeticNs170.Sub.matrix_eq_lem_46 _ _ _⟩
  have h_cont_eq_hyp (ι : Type) [Fintype ι] (C : N.Sub ι) : C ∈ ConvexMeasureNs2062.core_arithmetic_eq_lem_154 {D | ∃ D', P ι D D'} := by
    intro ε hε
    obtain ⟨κ, _, A, t, hd⟩ := B.dense ι C ε hε
    exact ⟨(B.app κ A).map t, ⟨_, κ, inferInstance, A, t, rfl, rfl⟩, hd⟩
  obtain ⟨χ, hχ, h_step_hyp_20598⟩ := CoreArithmeticBlocksNs2.core_arithmetic_prop_of_matrix_abs_lem_2 hlg
    (fun ι _ => by simpa using matrix_linear_le_lem_796 ι ⊤) hsup mvpoly_poly_coeff_eq_lem_106 h_cont_eq_hyp
  have h_eq_hyp_750 (ι : Type) [Fintype ι] (A : M.Sub ι) : χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) :=
    h_step_hyp_20598 ι _ _ (matrix_linear_le_lem_796 ι A)
  refine ⟨χ, ⟨hχ, h_eq_hyp_750⟩, fun χ' ⟨hχ', h_step_hyp_52154⟩ => CoreArithmeticNs170.Hom.ext fun ι _ C => ConvexMeasureNs2062.convex_measure_eq_lem_270 ?_⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _)
  obtain ⟨κ, _, A, t, hd⟩ := B.dense ι C (ε / 2) (half_pos hε)
  have h₁ := ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (χ'.app ι C) (χ'.app ι ((B.app κ A).map t)) (χ.app ι C)
  rw [hχ'.convexMeasureDef_34, χ'.core_arithmetic_eq_lem_4674, h_step_hyp_52154, ← h_eq_hyp_750, ← χ.core_arithmetic_eq_lem_4674, hχ.convexMeasureDef_34, ConvexMeasureNs2062.convex_measure_le_lem_2826 _ C] at h₁
  linarith

theorem convex_measure_eq_lem_5202 {G : Type} [Group G] (a : ConvexMeasureNs1594 G M) :
    ∃ b : ConvexMeasureNs1594 G N, ∀ g ι [Fintype ι] A,
      (b.hom g).app ι (B.app ι A) = B.app ι ((a.hom g).app ι A) := by
  have hE (g : G) := B.artin_galois_eq_lem_3414 B (a.hom g) (a.convex_measure_eq_lem_6806 g)
  choose χ hχ using fun g => (hE g).exists
  have coreArithmeticDef_2274 : χ 1 = CoreArithmeticNs170.Hom.polynomial_rings_eq_lem_6 N.toCoreArithmeticNs170 :=
    (hE 1).unique (hχ 1) ⟨ConvexMeasureNs748.polynomial_rings_eq_lem_6 N, fun ι _ A => by rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_188, a.one]⟩
  have hmul (g h : G) : χ (g * h) = (χ g).comp (χ h) :=
    (hE (g * h)).unique (hχ (g * h)) ⟨(hχ h).1.comp (hχ g).1, fun ι _ A => by
      rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_36, (hχ h).2 ι A, (hχ g).2 ι _, a.mul]⟩
  exact ⟨⟨⟨χ, fun ι _ A => by rw [coreArithmeticDef_2274, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_188], fun g h ι _ A => by
    rw [hmul, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_36]⟩, fun g => (hχ g).1⟩, fun g ι _ A => (hχ g).2 ι A⟩
end ConvexMeasureNs826.BaseChange

end PlacedTensorLiouville

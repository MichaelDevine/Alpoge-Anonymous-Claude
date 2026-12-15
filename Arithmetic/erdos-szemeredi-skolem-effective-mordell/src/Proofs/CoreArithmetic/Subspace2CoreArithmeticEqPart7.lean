module
public import Proofs.CoreArithmetic.Subspace2SumEq1572
public import Proofs.CombinatoricsGraph.Subspace2CombinatoricsGraph136
public import Proofs.CoreArithmetic.Subspace2CoreArithmetic302
public import Proofs.CombinatoricsGraph.Subspace2CombinatoricsGraph1094
public import Proofs.CombinatoricsGraph.Subspace2ExpLePred28
public import Proofs.CombinatoricsGraph.Subspace2CombinatoricsGraph1276
public import Proofs.CoreArithmetic.Subspace2ComputableEqPred96
public import Proofs.CoreArithmetic.Subspace2CoreArithmetic3848
public import Proofs.WittSubspace.Subspace2WittSubspaceEqPart6
public import Proofs.WittSubspace.Subspace2NormAbsSum
public import Proofs.CombinatoricsGraph.Subspace2AbsLe2418
public import Proofs.WittSubspace.Subspace2WittSubspaceLePart2
public import Proofs.WittSubspace.Subspace2WittSubspaceLePart5
public import Proofs.WittSubspace.Subspace2FinPlaceEqPart2
public import Proofs.WittSubspace.Subspace2FinrankExpEq
public import Proofs.MatrixLinear.Subspace2MatrixLinearNe
public import Proofs.CombinatoricsGraph.Subspace2CombinatoricsGraphLe
public import Proofs.WittSubspace.Subspace2WittSubspaceEqPart3
public import Proofs.CoreArithmetic.Subspace2PolyCoeffEq
public import Proofs.WittSubspace.Subspace2WittSubspaceEqPart5
public import Proofs.WittSubspace.Subspace2WittSubspaceLePart4
public import Proofs.WittSubspace.Subspace2LogSum4
public import Proofs.WittSubspace.Subspace2WittSubspaceLt
public import Proofs.WittSubspace.Subspace2WittSubspace116
public import Proofs.CombinatoricsGraph.Subspace2CombinatoricsGraphEqPart4
public import Proofs.CoreArithmetic.Subspace2CoreArithmeticStruct420
public import Proofs.CombinatoricsGraph.Subspace2CoeffAbsLe
public import Proofs.CoreArithmetic.Subspace2NatDegNorm
public import Proofs.PolynomialRings.Subspace2NormLe774
public import Proofs.CoreArithmetic.Subspace2CoreArithmeticEqPart11
public import Proofs.CombinatoricsGraph.Subspace2ChooseComputableEq1052
public import Proofs.CoreArithmetic.Subspace2CoreArithmeticEqPart4
public import Proofs.CombinatoricsGraph.Subspace2CombinatoricsGraphExists
public import Proofs.WittSubspace.Subspace2WittSubspaceEqPart2
public import Proofs.CombinatoricsGraph.Subspace2CombinatoricsGraph48
public import Proofs.CoreArithmetic.Subspace2CoreArithmeticEqPart13
public import Proofs.CoreArithmetic.Subspace2CoreArithmetic1812
public import Proofs.CoreArithmetic.Subspace2LogSqrtLe
public import Proofs.AbelianHeights.Subspace2LogHeightFinrankPart2
public import Proofs.CoreArithmetic.Subspace2CoreArithmeticLePart2

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

theorem core_arithmetic_eq_lem_7650 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : IsWittSubspaceLePred64 A) : IsWittSubspaceEqPred998 (absDef_328 A) :=
  core_arithmetic_prop_lem_642 hQ witt_subspace_eq_lem_2784 finrank_lt_lem_30 combinatorics_graph_eq_lem_4984
    witt_subspace_eq_lem_1012 witt_subspace_eq_lem_3308

theorem core_arithmetic_eq_lem_5418 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : IsWittSubspaceLePred64 A) : IsWittSubspaceExistsPred258 :=
  fun n d t => ⟨_, core_arithmetic_eq_lem_7650 hQ n d t⟩

theorem core_arithmetic_eq_lem_21018 (h : IsComputableExistsPred176) : IsComputableExistsPred := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, computable_eq_lem_390 A hA, core_arithmetic_eq_lem_7650 hW⟩

theorem core_arithmetic_prop_lem_3532 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : IsWittSubspaceLePred64 A) :
    IsWittSubspaceEqPred742 (matrixLinearDef_884 A) :=
  combinatorics_graph_prop_lem_136 hQ witt_subspace_eq_lem_2024 finrank_exp_eq_lem_2 matrix_linear_eq_lem_4512
    combinatorics_graph_eq_lem_234 witt_subspace_eq_lem_3308

theorem core_arithmetic_eq_lem_22638 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : IsWittSubspaceLePred64 A) : IsWittSubspaceExistsPred270 :=
  fun n d t => ⟨_, core_arithmetic_prop_lem_3532 hQ n d t⟩

theorem core_arithmetic_eq_lem_16534 (h : IsComputableExistsPred176) : IsComputableExistsPred46 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, computable_eq_lem_928 A hA, core_arithmetic_prop_lem_3532 hW⟩

theorem core_arithmetic_prop_lem_3114 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : IsWittSubspaceLePred64 A) :
    IsWittSubspaceEqPred806 (coreArithmeticDef_1740 (absDef_328 A)) :=
  core_arithmetic_prop_lem_302 (core_arithmetic_eq_lem_7650 hQ) witt_subspace_eq_lem_2820 poly_coeff_eq_lem_14
    combinatorics_graph_eq_lem_4142 poly_eq_lem_220 witt_subspace_eq_lem_264
    polynomial_rings_eq_lem_5036 witt_subspace_eq_lem_3308

theorem core_arithmetic_eq_lem_2792 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : IsWittSubspaceLePred64 A) : IsWittSubspaceExistsPred174 :=
  fun k d t => ⟨_, core_arithmetic_prop_lem_3114 hQ k d t⟩

theorem core_arithmetic_eq_lem_22266 (h : IsComputableExistsPred176) : IsFinPlaceComputableExistsPred := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, computable_eq_lem_208 _ (computable_eq_lem_390 A hA), core_arithmetic_prop_lem_3114 hW⟩

theorem core_arithmetic_prop_lem_3248 {A : ℕ → ℕ → ℕ → ℕ} (hS : IsWittSubspaceLePred142 A) :
    IsWittSubspaceLePred118 (kappa40 A) :=
  core_arithmetic_prop_lem_3848 hS witt_subspace_ne_zero_lem_250 witt_subspace_eq_lem_112 witt_subspace_eq_lem_2378
    discr_log_eq_lem

theorem core_arithmetic_prop_lem_650 {A : ℕ → ℕ → ℕ → ℕ} (hS : IsWittSubspaceLePred142 A)
    (hU : FinPlaceFinrankLogStruct) (h1 : WittSubspaceStruct302) : IsWittSubspaceEqPred934 (wittSubspaceDef_566 (kappa40 A)) :=
  combinatorics_graph_prop_lem_1094 (core_arithmetic_prop_lem_3248 hS) hU h1 witt_subspace_eq_lem_3308
    discr_log_eq_lem

theorem core_arithmetic_prop_lem_2828 {A : ℕ → ℕ → ℕ → ℕ} (hS : IsWittSubspaceLePred142 A)
    (hU : FinPlaceFinrankLogStruct) (h1 : WittSubspaceStruct302) : IsWittSubspaceExistsPred108 :=
  fun n d => ⟨_, core_arithmetic_prop_lem_650 hS hU h1 n d⟩

theorem core_arithmetic_prop_lem_1530 (h : IsComputableExistsPred38) (hU : FinPlaceFinrankLogStruct) (h1 : WittSubspaceStruct302) :
    IsComputableExistsPred214 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, (computable_eq_lem_886 _ (computable_eq_lem_748 A hA)).1, core_arithmetic_prop_lem_650 hW hU h1⟩

theorem core_arithmetic_prop_lem_3666 {A : ℕ → ℕ → ℕ → ℕ} (hS : IsWittSubspaceLePred142 A)
    (IsConvexMeasureExistsPred82 : IsLogAbsProdNeZeroPred) (h2 : IsDiscrLogAbsEqZeroPred) : IsWittSubspaceEqPred1262 (wittSubspaceDef_700 (kappa40 A)) :=
  combinatorics_graph_prop_lem_888 (core_arithmetic_prop_lem_3248 hS) IsConvexMeasureExistsPred82 h2

theorem core_arithmetic_prop_lem_1932 {A : ℕ → ℕ → ℕ → ℕ} (hS : IsWittSubspaceLePred142 A)
    (IsConvexMeasureExistsPred82 : IsLogAbsProdNeZeroPred) (h2 : IsDiscrLogAbsEqZeroPred) : IsWittSubspaceExistsPred56 :=
  fun n => ⟨_, core_arithmetic_prop_lem_3666 hS IsConvexMeasureExistsPred82 h2 n⟩

theorem core_arithmetic_prop_lem_184 (h : IsComputableExistsPred38) (IsConvexMeasureExistsPred82 : IsLogAbsProdNeZeroPred) (h2 : IsDiscrLogAbsEqZeroPred) :
    IsComputableExistsPred180 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, (computable_eq_lem_886 _ (computable_eq_lem_748 A hA)).2, core_arithmetic_prop_lem_3666 hW IsConvexMeasureExistsPred82 h2⟩

theorem exp_prop_lem_4 {A : ℕ → ℕ → ℕ → ℕ} (hS : IsWittSubspaceLePred142 A)
    (IsConvexMeasureExistsPred82 : IsLogAbsProdNeZeroPred) (h2 : IsDiscrLogAbsEqZeroPred) (n t : ℕ) (hn : 2 ≤ n) :
    Corollaries.IsAbsSumProdEqZeroPred (n + 1) ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) (Real.exp (kappa40 A n 1 t)) :=
  exp_prop_lem_18 (core_arithmetic_prop_lem_3248 hS) IsConvexMeasureExistsPred82 h2 n t hn

theorem core_arithmetic_eq_lem_14022 : IsExpLePred28 := core_arithmetic_eq_lem_3278

theorem core_arithmetic_prop_lem_3758 {A : ℕ → ℕ → ℕ → ℕ} (hS : IsWittSubspaceLePred142 A) :
    IsWittSubspaceEqPred1536 (coreArithmeticDef_2168 (kappa40 A) IsFinPlaceLePred2) :=
  combinatorics_graph_prop_lem_1276 (combinatorics_graph_prop_lem_1080 (core_arithmetic_prop_lem_3248 hS)
      combinatorics_graph_exists_lem_484 witt_subspace_eq_lem_386) finrank_lt_lem_6
    core_arithmetic_eq_lem_19554 core_arithmetic_eq_lem_11962 sqrt_le_lem_116 witt_subspace_eq_lem_3308

theorem core_arithmetic_eq_lem_19678 {A : ℕ → ℕ → ℕ → ℕ} (hS : IsWittSubspaceLePred142 A) : IsWittSubspaceExistsPred180 :=
  fun n e d => ⟨_, core_arithmetic_prop_lem_3758 hS n e d⟩

private theorem core_arithmetic_eq_lem_10238 (x m : ℕ) :
    x ^ m = Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => acc * x) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih]

private theorem computable_eq_lem_1184 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a ^ g a := by
  have core_arithmetic_exists_lem_630 : Computable fun x : α × ℕ × ℕ => x.2.2 * f x.1 :=
    Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.snd) (hf.comp Computable.fst)
  exact (Computable.nat_rec hg (Computable.const 1) core_arithmetic_exists_lem_630.to₂).of_eq fun a => (core_arithmetic_eq_lem_10238 (f a) (g a)).symm

theorem computable_eq_lem_558 : Computable IsFinPlaceLePred2 := by
  have core_arithmetic_eq_lem_23628 : Computable fun d : ℕ => 6 ^ d := computable_eq_lem_1184 (Computable.const 6) Computable.id
  have hb : Computable fun d : ℕ => 2 * 6 ^ d + 1 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) core_arithmetic_eq_lem_23628) (Computable.const 1)
  have hp : Computable fun d : ℕ => (2 * 6 ^ d + 1) ^ (d + 1) := computable_eq_lem_1184 hb Primrec.succ.to_comp
  have hc : Computable combinatoricsGraphDef_48 :=
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.id hp) (Computable.const 1)).of_eq
      fun d => rfl
  exact (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id) hc).of_eq
    fun d => rfl

theorem core_arithmetic_eq_lem_2298 (h : IsComputableExistsPred38) : IsComputableExistsPred78 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, computable_eq_lem_144 _ IsFinPlaceLePred2 (computable_eq_lem_748 A hA) computable_eq_lem_558,
    core_arithmetic_prop_lem_3758 hW⟩

theorem core_arithmetic_prop_lem_2470 {A : ℕ → ℕ → ℕ → ℕ} (hS : IsWittSubspaceLePred142 A) :
    IsWittSubspaceLePred214 (coreArithmeticDef_148 (kappa40 A)) :=
  core_arithmetic_prop_lem_558 (core_arithmetic_prop_lem_3248 hS) finrank_lt_lem_36 witt_subspace_eq_lem_3308

theorem core_arithmetic_eq_lem_11482 {A : ℕ → ℕ → ℕ → ℕ} (hS : IsWittSubspaceLePred142 A) : IsWittSubspaceExistsPred126 :=
  fun n d t hn => ⟨_, core_arithmetic_prop_lem_2470 hS n d t hn⟩

theorem core_arithmetic_eq_lem_7646 (h : IsComputableExistsPred38) : IsComputableExistsPred104 := by
  obtain ⟨A, hA, hW⟩ := h
  exact core_arithmetic_eq_lem_16348 ⟨_, computable_eq_lem_748 A hA, core_arithmetic_prop_lem_3248 hW⟩
    finrank_lt_lem_36 witt_subspace_eq_lem_3308

end Arithmetic2.Roth.Subspace2

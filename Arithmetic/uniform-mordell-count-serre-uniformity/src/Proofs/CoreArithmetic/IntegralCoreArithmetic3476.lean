module
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.AbelianHeights.IntegralLogHeightLog
public import Proofs.AbelianHeights.IntegralAbelianHeightsLe
public import Proofs.WittSubspace.IntegralDiscrLogAbs
public import Proofs.ArtinGalois.IntegralFinrankCardLe
public import Proofs.CoreArithmetic.IntegralAbelianHeightsLe
public import Proofs.CoreArithmetic.IntegralCoreArithmeticLePart2
public import Proofs.CombinatoricsGraph.IntegralCoprimeNcardLe
public import Proofs.CombinatoricsGraph.IntegralNcardAbsEqPart2
public import Proofs.CoreArithmetic.IntegralCoreArithmetic2712
public import Proofs.AbelianHeights.IntegralDiscrFinrankLog
public import Proofs.CoreArithmetic.IntegralCoreArithmeticNe
public import Proofs.CoreArithmetic.IntegralCoreArithmeticEq
public import Proofs.SchemesCurves.IntegralIrredNatDeg
public import Proofs.MatrixLinear.IntegralLocalArtinGaloisMem

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128 Corollaries.Curves

theorem core_arithmetic_prop_lem_3476 (facts : CombinatoricsGraphNs374) (smooth : MatrixLinearStruct164) (forms : LinIndepSubmoduleBijStruct)
    (trace : WittSubspaceNs276) (G G' : ℕ → ℕ) (hG : CoreArithmeticNs3170 G) (hG' : ∀ b, G^[99 ^ 3] b ≤ G' b) :
    (IsWittSubspaceEqPred96 G → IsPrimeNcardAbsNeZeroPred (G' 0) ∧ DiscrFinrankLogStruct10 G' ∧ IsCoprimeNcardCoeffLePred G') ∧
      (IsWittSubspaceLePred134 G → FinrankNcardStruct G') ∧ (IsFinrankNcardAbsEqZeroPred G → IsFinrankNcardAbsNeZeroPred G') := by
  obtain ⟨-, -, -, h_step_hyp_28920, -, -, -, hlift, -, -, -⟩ := core_arithmetic_eq_lem_4820 G hG
  have hGG' : ∀ i ≤ 3, ∀ b, G^[99 ^ i] b ≤ G' b := fun i hi b =>
    (h_step_hyp_28920 _ _ b b (Nat.pow_le_pow_right (by norm_num) hi) le_rfl).trans (hG' b)
  have lift : ∀ i, i + 1 ≤ 3 → Lift G^[99 ^ i] G' := fun i hi =>
    ⟨(hlift i (i + 1) (by omega)).1, fun b => ((hlift i (i + 1) (by omega)).2 b).trans (hGG' (i + 1) hi b)⟩
  have lift₀ : Lift G G' := by have h := lift 0 (by norm_num); rwa [pow_zero, Function.iterate_one] at h
  have core_arithmetic_eq_lem_3856 : Lift G^[99] G' := by have h := lift 1 (by norm_num); rwa [pow_one] at h
  have h_step_hyp_56548 : Lift G^[99] G^[99 ^ 2] := by have h := hlift 1 2 (by norm_num); rwa [pow_one] at h
  have le₁ : ∀ b, G b ≤ G^[99] b := fun b => by
    have h := h_step_hyp_28920 1 99 b b (by norm_num) le_rfl; rwa [Function.iterate_one] at h
  have h_step_hyp_45166 : DiscrFinrankLogStruct6 G^[99] := facts G G^[99] ⟨hG, fun b => le_rfl⟩
  have sum := abelian_heights_exists_lem_98 core_arithmetic_ne_zero_lem_364 core_arithmetic_eq_lem_9930 finrank_lt_lem_82
  refine ⟨fun hF => ?_, fun hS => artin_galois_eq_lem_450 core_arithmetic_eq_lem_9930 finrank_lt_lem_82 sum G^[99] G' core_arithmetic_eq_lem_3856 h_step_hyp_45166
    (artin_galois_prop_lem_2608 hS le₁), fun hP => combinatorics_graph_ne_zero_lem_516 schemes_curves_eq_lem_818 (matrix_linear_eq_lem_5954 smooth forms trace) G G'
    lift₀ hP⟩
  have weak := witt_subspace_eq_lem_3272 core_arithmetic_eq_lem_9930 finrank_lt_lem_82 sum G^[99] G' core_arithmetic_eq_lem_3856 h_step_hyp_45166 (artin_galois_le_lem_1822 hF le₁)
  exact ⟨weak.1, weak.2, combinatorics_graph_eq_lem_5176 _ G' (lift 2 (by norm_num)) (core_arithmetic_le_lem_4620 G^[99] _ h_step_hyp_56548
    (core_arithmetic_exists_lem_326 G G^[99] ⟨hG, fun b => le_rfl⟩) (artin_galois_le_lem_1822 hF le₁))⟩

private theorem core_arithmetic_le_lem_312 {G G' : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hG' : ∀ b, G^[99 ^ 3] b ≤ G' b) :
    Lift G^[99] G' ∧ ∀ b, G b ≤ G^[99] b := by
  obtain ⟨-, -, -, h_step_hyp_28920, -, -, -, hlift, -, -, -⟩ := core_arithmetic_eq_lem_4820 G hG
  have h := hlift 1 2 (by norm_num)
  rw [pow_one] at h
  refine ⟨⟨h.1, fun b => (h.2 b).trans ((h_step_hyp_28920 _ _ b b (by norm_num) le_rfl).trans (hG' b))⟩, fun b => ?_⟩
  have h' := h_step_hyp_28920 1 99 b b (by norm_num) le_rfl
  rwa [Function.iterate_one] at h'

theorem core_arithmetic_prop_lem_1182 (facts : CombinatoricsGraphNs374) (G G' : ℕ → ℕ) (hG : CoreArithmeticNs3170 G)
    (hG' : ∀ b, G^[99 ^ 3] b ≤ G' b) (hF : IsWittSubspaceEqPred96 G) : DiscrFinrankLogStruct4 G' :=
  abelian_heights_prop_lem_258 core_arithmetic_eq_lem_9930 finrank_lt_lem_82
    (abelian_heights_exists_lem_98 core_arithmetic_ne_zero_lem_364 core_arithmetic_eq_lem_9930 finrank_lt_lem_82) G^[99] G' (core_arithmetic_le_lem_312 hG hG').1
    (facts G G^[99] ⟨hG, fun b => le_rfl⟩) (artin_galois_le_lem_1822 hF (core_arithmetic_le_lem_312 hG hG').2)

theorem core_arithmetic_prop_lem_822 (facts : CombinatoricsGraphNs374) (smooth : MatrixLinearStruct164) (forms : LinIndepSubmoduleBijStruct)
    (trace : WittSubspaceNs276) : IsWittSubspaceEqPred988 := by
  intro G G' matrix_eq_zero_lem_168
  obtain ⟨-, -, -, -, -, -, -, -, hle, -, -⟩ := core_arithmetic_eq_lem_4820 G matrix_eq_zero_lem_168.1
  exact core_arithmetic_prop_lem_3476 facts smooth forms trace G G' matrix_eq_zero_lem_168.1 fun b =>
    (hle 3 (by norm_num) b).trans (by have h := matrix_eq_zero_lem_168.2 b; rwa [Function.iterate_one] at h)

theorem computable_prop_lem_24 (facts : CombinatoricsGraphNs374) (smooth : MatrixLinearStruct164) (forms : LinIndepSubmoduleBijStruct)
    (trace : WittSubspaceNs276) (G : ℕ → ℕ) (hG : CoreArithmeticNs3170 G) (hc : Computable G) :
    ∃ G' : ℕ → ℕ, Computable G' ∧
      (IsWittSubspaceEqPred96 G → IsPrimeNcardAbsNeZeroPred (G' 0) ∧ DiscrFinrankLogStruct10 G' ∧ IsCoprimeNcardCoeffLePred G' ∧ DiscrFinrankLogStruct4 G') ∧
        (IsWittSubspaceLePred134 G → FinrankNcardStruct G') ∧ (IsFinrankNcardAbsEqZeroPred G → IsFinrankNcardAbsNeZeroPred G') := by
  obtain ⟨h₁, h₂, h₃⟩ := core_arithmetic_prop_lem_3476 facts smooth forms trace G G^[99 ^ 3] hG fun b => le_rfl
  refine ⟨G^[99 ^ 3], ?_, fun hF => ⟨(h₁ hF).1, (h₁ hF).2.1, (h₁ hF).2.2,
    core_arithmetic_prop_lem_1182 facts G _ hG (fun _ => le_rfl) hF⟩, h₂, h₃⟩
  induction 99 ^ 3 with
  | zero => exact Computable.id
  | succ n ih => exact (hc.comp ih).of_eq fun b => (Function.iterate_succ_apply' G n b).symm

end Corollaries.Integral

import Proofs.CombinatoricsGraph.CoreArithmeticNs3364CoreArithmetic1916
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart15
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart16
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart22
import Proofs.WittSubspace.PlacedTensorLiouvilleMvpolyPolyEq

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CombinatoricsGraphNs514 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] in
private theorem core_arithmetic_eq_lem_16402 (hs : CardStruct94 K dep τ) :
    IsPrimeInjNePred (fun β : WittSubspaceNs122 dep => absAbsDef_20 K dep τ (β, false))
      fun β => (.inr (β, true) : CoreArithmeticStruct32 K dep) :=
  ⟨fun _ _ e => congrArg Prod.fst (inj_eq_lem_442 hs e),
    fun β β' => core_arithmetic_ne_lem_102 (K := K) β β' (absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β))⟩

omit [DecidableEq ι] in
private theorem core_arithmetic_eq_lem_18212 (hs : CardStruct94 K dep τ) (ω : ι → ℝ≥0) (β : WittSubspaceNs122 dep)
    (hω : ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) :
    (fun j => (absDef_320 K dep τ + absSumDef_16 K dep τ ω) (absAbsDef_20 K dep τ (β, false), j)) =
      fun j => (absDef_320 K dep τ + absSumDef_16 K dep τ ω) (.inr (β, true), j) := by
  funext j
  simp only [Pi.add_apply, core_arithmetic_eq_lem_9858 hs, (core_arithmetic_eq_zero_lem_412 ω).1]
  simp [absDef_320, absSumDef_16, IsAbsAbsLePred6, hω]

namespace CoreArithmeticNs1506
variable {R : CoreArithmeticLawsNs4 K dep τ} {q : Nat.Primes} {m : ℕ}

theorem log_le_lem_816 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ)
    (hg : CoreArithmeticNs1506 R q m) (ω : ι → ℝ≥0) (z : ι → ℤ) (g : SchemesCurvesNs400) (hz : ∀ l, ω l ≠ τ l → z l = 0)
    (hoff : IsConvexMeasureExistsPred96 (convexMeasureDef_894 g R.Z) (coreArithmeticDef_2882 (coreArithmeticDef_1618 K dep τ z) R.Z) K.π) :
    Real.log (q : ℕ) * dist (g • R.primeDef_110 q m ω) (R.primeDef_110 q m ω) ≤
      K.mvpolyPolyFinrankDef 10 * K.J := by
  have h_eq_hyp_4608 := h.core_arithmetic_le_lem_5662 (i := 60) (by norm_num)
  have hQ (j : ℕ) : 100 ≤ K.Q ^ (j + 1) := by
    simpa using h.core_arithmetic_le_lem_5590 (i := 0) (j := j + 1) j.succ_pos
  have hw := R.val_fld_4074.abs_eq_zero_lem_246 h (R.prop_fld_1918 ω) (le_trans (by norm_num) (hQ 59))
  have h_step_hyp_46626 := (hw.smul h g R.val_fld_160.1).matrix_linear_eq_lem_8810 (i := 99) h hoff
  have h_eq_hyp_7224 := (CombinatoricsGraphNs514.combinatorics_graph_iff_lem_218 _ _ _ _ _ _ _
    (core_arithmetic_eq_lem_16402 hs) fun β => ?_).1 h_step_hyp_46626
  · have sumDef_588 := (CombinatoricsGraphNs514.core_arithmetic_prop_of_card_lem_42 h (Z' := R.Z) g R.val_fld_160 (fun x => (core_arithmetic_le_lem_182 h x).2)
      (card_le_lem_654 h hs).1).2.1
    have hd := h_eq_hyp_7224.abs_le_lem_2208 h sumDef_588 hw (by norm_num) (by norm_num)
      (le_trans (by norm_num) (hQ 58))
    have hdist : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.mvpolyPolyFinrankDef 60 := by
      have := (abs_le.1 hd.1).2
      rw [hd.2.2.2.2, sub_zero] at this
      linarith
    have h_step_hyp_2592 : dist (g • R.primeDef_110 q m ω) (R.primeDef_110 q m ω) ≤ m * (7 * K.mvpolyPolyFinrankDef 60) := by
      unfold CoreArithmeticLawsNs4.primeDef_110
      rw [← (A.convex_measure_eq_lem_3856 q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 Chain2.o).1]
      refine ((A.pl q).core_arithmetic_le_lem_6818 _ _).trans ?_
      rw [ConvexMeasureNs210.convex_measure_eq_lem_4068, ← ConvexMeasureNs210.convex_measure_eq_lem_14, CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_natCast]
      exact mul_le_mul_of_nonneg_left hdist m.cast_nonneg
    have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hm : m * Real.log (q : ℕ) ≤ K.coreArithmeticDef_2540 := hg.hi.trans (sub_le_self _ h.abelian_heights_le_lem_248.1)
    have h_eq_hyp_7632 := h.core_arithmetic_le_lem_548 (i := 10) (j := 73) (by norm_num)
    calc Real.log (q : ℕ) * dist (g • R.primeDef_110 q m ω) (R.primeDef_110 q m ω)
        ≤ (m * Real.log (q : ℕ)) * (7 * K.mvpolyPolyFinrankDef 60) := by
          nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_2592 diff_on_diff_exists_lem_8]
      _ ≤ K.coreArithmeticDef_2540 * (7 * K.mvpolyPolyFinrankDef 60) := by gcongr
      _ = 7 * (K.mvpolyPolyFinrankDef 73 * K.J) := by rw [mul_left_comm, K.core_arithmetic_eq_lem_19818]
      _ ≤ K.mvpolyPolyFinrankDef 10 * K.J := by nlinarith [h.core_arithmetic_le_lem_4924, h.core_arithmetic_le_lem_6698 73]
  · by_cases hω : ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)
    · exact .inr fun l => (congrArg (core_arithmetic_eq_of_matrix_lem_476 · l) (core_arithmetic_eq_lem_18212 hs ω β hω)).le
    · exact .inl (hz _ hω)

end CoreArithmeticNs1506

theorem CombinatoricsGraphNs514.CombinatoricsGraphNs192.core_arithmetic_eq_zero_of_exp_abs_lem_2 (h : K.CombinatoricsGraphNs192) (hs : CardStruct94 K dep τ)
    (abs_ne_zero_lem_284 : List (ι → ℝ≥0)) (M : ℤ) (h_le_hyp_14950 : abs_ne_zero_lem_284.length ≤ K.Q) (hM : M ≠ 0)
    (h_step_hyp_39898 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ a : CoreArithmeticLawsNs2 K dep τ, ¬ ((a.q : ℕ) : ℤ) ∣ M ∧
      ∀ ω ∈ abs_ne_zero_lem_284, (∀ l, ω l = τ l ∨ ω l = 0) → a.IsLogExistsPred40 ω := by
  have hu := h.core_arithmetic_eq_lem_8706
  obtain ⟨R⟩ := h.combinatorics_graph_nonempty_lem_14 hs
  obtain ⟨q, m, hg, hdvd, h_step_hyp_38128⟩ := h.prime_exists_of_exp_abs_lem hs R abs_ne_zero_lem_284 M h_le_hyp_14950 hM h_step_hyp_39898
  obtain ⟨matrix_linear_eq_lem_5150, move, matrix_linear_mem_of_ideal_lem_42, hoff⟩ := hg.polynomial_rings_exists_lem_268 hu hs
  have abelian_heights_eq_lem_3072 (β : WittSubspaceNs122 dep) : absDef_426 K dep (absAbsDef_20 K dep τ (β, true)) + K.val_fld_3760 ≤
      absDef_426 K dep (absAbsDef_20 K dep τ (β, false)) := by
    have htop := (core_arithmetic_le_lem_4324 hs (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).2.1
    have : 0 ≤ (absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℝ) * K.coreArithmeticDef_2540 := by
      have := hu.core_arithmetic_lt_lem_26; positivity
    have : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := by have := hu.core_arithmetic_le_lem_4924; positivity
    change K.val_fld_3760 + K.val_fld_3760 ≤ absDef_426 K dep (IsConvexMeasureEqZeroPred14 K dep β (absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)))
    rw [core_arithmetic_eq_lem_5420 β htop]
    linarith [hu.abelian_heights_le_lem_248.2.2.2.1]
  refine ⟨⟨q, R.submodule_eq_lem_8 q m, R.matrixDef_10, absDef_426 K dep ∘ absAbsDef_20 K dep τ,
    fun l => m * absDef_128 K τ l, move, hg.mem, ((A.pl q).abs_eq_zero_lem_218 _ 0).2.1, R.val_fld_3420,
    fun _ => core_arithmetic_le_lem_182 hu _, abelian_heights_eq_lem_3072, matrix_linear_eq_lem_5150, matrix_linear_mem_of_ideal_lem_42, fun z hz => (hoff z hz).2, hg.core_arithmetic_prop_lem_2662 hu hs,
    hg.core_arithmetic_prop_lem_940 hu hs, hg.core_arithmetic_prop_lem_670 hu hs, hg.core_arithmetic_eq_lem_25358 hu hs⟩, hdvd, fun ω hω hτ =>
    ⟨R.primeDef_110 q m ω, ((A.pl q).abs_eq_zero_lem_218 _ 0).2.1, hg.core_arithmetic_prop_lem_3206 hu hs ω hτ (h_step_hyp_38128 ω hω),
      fun z hz h_step_hyp_29726 => hg.log_le_lem_816 hu hs ω z _ h_step_hyp_29726 (hoff z hz).1⟩⟩

end ExplicitBounds.CoreArithmeticNs3364

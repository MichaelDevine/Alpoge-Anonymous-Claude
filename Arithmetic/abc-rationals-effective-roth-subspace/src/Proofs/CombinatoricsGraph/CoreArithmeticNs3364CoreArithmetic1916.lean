import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart20
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart18
import Proofs.ConvexMeasure.HeightsMeasurableEq70

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2
open Arithmetic2.G (WittSubspaceNs122)

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CombinatoricsGraphNs514 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem core_arithmetic_prop_lem_1916 {β : Type} [Fintype β] {V : β → convexMeasureDef_228} {w : β → ℝ}
    {I : Finset CombinatoricsGraphNs16} (h : IsZmodEqPred36 V w I) : IsConvexMeasureLePred44 V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, abs_eq_zero_lem_432])⟩

private theorem CombinatoricsGraphNs514.CombinatoricsGraphNs1010.combinatorics_graph_le_lem_1684 (hK : K.CombinatoricsGraphNs1010) :
    K.val_fld_3760 + K.level.val_fld_5290 ≤ K.coreArithmeticDef_2540 := by
  have h1 := hK.abelian_heights_le_lem_248.2.2.1
  have h2 := hK.core_arithmetic_le_lem_2876 hK.core_arithmetic_le_lem_4924.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.core_arithmetic_le_lem_4924.le (hK.core_arithmetic_le_lem_914 60).le
  unfold CombinatoricsGraphNs514.coreArithmeticDef_2540
  linarith

theorem CombinatoricsGraphNs514.CombinatoricsGraphNs192.combinatorics_graph_nonempty_lem_14 (h : K.CombinatoricsGraphNs192)
    (hs : CardStruct94 K dep τ) : Nonempty (CoreArithmeticLawsNs4 K dep τ) := by
  have hN := h.core_arithmetic_eq_lem_8706
  obtain ⟨h_step_hyp_31716, I₁, -, h_le_hyp_1582⟩ := convex_measure_eq_lem_6106 (∅ : Finset CombinatoricsGraphNs16) (absDef_426 K dep ∘ Sum.inl)
  obtain ⟨h_step_hyp_44274, I₂, hdisj, h_finrank_le_hyp_134⟩ := convex_measure_eq_lem_6106 I₁ (absDef_426 K dep ∘ Sum.inr)
  have h_eq_hyp_1408 := convex_measure_eq_lem_4884 h_step_hyp_31716 (absDef_426 K dep ∘ Sum.inl) 0 0 h_step_hyp_44274
      (fun _ _ => 0)
    (absDef_426 K dep ∘ Sum.inr) (fun _ => 0) I₁ I₂ h_finrank_le_hyp_134 hdisj (by intro b x y h; rfl) h_le_hyp_1582.1
    (core_arithmetic_prop_lem_1916 h_le_hyp_1582) (fun _ => le_rfl) (by simp [card_abs_prod_le_lem])
  have h_step_hyp_41566 : IsConvexMeasureLePred44 (Sum.elim h_step_hyp_31716 h_step_hyp_44274) (absDef_426 K dep) 0 := by
    convert h_eq_hyp_1408 using 1
    all_goals first
      | (funext x ω; cases x <;> simp)
      | (funext x; cases x <;> rfl)
      | simp
  have h_step_hyp_2582 := convex_measure_eq_lem_3044 _ _ _ h_step_hyp_41566 ⟨_, inj_eq_lem_442 hs⟩
  obtain ⟨y₀, -, hy₀, -⟩ := h.core_arithmetic_prop_lem_2318 (Sum.elim h_step_hyp_31716 h_step_hyp_44274 ∘ Sum.inl)
    (absDef_426 K dep ∘ Sum.inl) (IsAbsLePred112 K dep τ)
    (fun x => ⟨(core_arithmetic_le_lem_182 hN _).1,
      convex_measure_eq_lem_4876 _ _ _ (convex_measure_eq_lem_3044 _ _ _ h_step_hyp_41566 ⟨Sum.inl,
          Sum.inl_injective⟩) x⟩)
    (card_le_lem_654 hN hs).2.1 (sum_le_lem_644 hN hs).1
  obtain ⟨yp, h_tendsto_hyp_20, hyp, -⟩ := h.core_arithmetic_prop_lem_2318 (Sum.elim h_step_hyp_31716 h_step_hyp_44274) (absDef_426 K dep)
    (absAbsDef_18 K dep τ)
        (fun x => ⟨(core_arithmetic_le_lem_182 hN x).1, convex_measure_eq_lem_4876 _ _ _ h_step_hyp_41566 x⟩)
    (card_le_lem_654 hN hs).1 (sum_le_lem_644 hN hs).2.1
  choose Θ hΘ using fun ω => h.core_arithmetic_prop_lem_2318 (Sum.elim h_step_hyp_31716 h_step_hyp_44274 ∘ absAbsDef_20 K dep τ)
    (absDef_426 K dep ∘ absAbsDef_20 K dep τ) (IsAbsAbsLePred6 K dep τ ω)
    (fun x => ⟨(core_arithmetic_le_lem_182 hN _).1, convex_measure_eq_lem_4876 _ _ _ h_step_hyp_2582 x⟩)
    (card_le_lem_654 hN hs).2.2 ((sum_le_lem_644 hN hs).2.2 ω)
  have hw : ∀ x : CoreArithmeticStruct32 K dep × Fin n, x.1 ∉ Set.range Sum.inl →
      absDef_320 K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ hx
    · exact absurd ⟨x, rfl⟩ hx
    · rfl
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Sum.elim h_step_hyp_31716 h_step_hyp_44274
    y₀ := y₀
    yp := yp
    Θ := Θ
    lin_indep_submodule_disjoint_exists_lem := hdisj
    prop_fld_648 := fun x => h_le_hyp_1582.1 x
    prop_fld_2392 := fun x => h_finrank_le_hyp_134.1 x
    val_fld_160 := h_step_hyp_41566
    val_fld_3420 := h_step_hyp_2582
    val_fld_2600 := hy₀
    val_fld_4074 := hy₀.polynomial_rings_prop_of_inj_lem hN Sum.inl_injective (fun _ _ => rfl) hw
    detDef_6 := ⟨h_tendsto_hyp_20, hyp⟩
    prop_fld := fun ω => (hΘ ω).2.1
    prop_fld_1918 := fun ω => (hΘ ω).2.1.polynomial_rings_prop_of_inj_lem hN (inj_eq_lem_442 hs)
      (core_arithmetic_eq_zero_lem_412 ω).1 (core_arithmetic_eq_zero_lem_412 ω).2 }⟩

private theorem CoreArithmeticLawsNs4.combinatorics_graph_prop_lem_470 (hK : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ)
    (R : CoreArithmeticLawsNs4 K dep τ) (β : WittSubspaceNs122 dep) (i : ℕ) (hi : i + 1 ≤ absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) :
    K.CoreArithmeticStruct166 R.Z (absDef_426 K dep) (IsConvexMeasureEqZeroPred14 K dep β (i + 1)) (IsConvexMeasureEqZeroPred14 K dep β i)
      (absAbsDef_18 K dep τ) R.yp := by
  have hi1 : i + 1 ≤ K.Q ^ 13 + 1 := hi.trans (core_arithmetic_le_lem_4324 hs _).2.1
  have matrix_linear_eq_zero_lem_1390 : i ≤ K.Q ^ 13 + 1 := i.le_succ.trans hi1
  refine ⟨R.val_fld_160, fun δ => (core_arithmetic_le_lem_182 hK δ).2, (card_le_lem_654 hK hs).1, ?_, ?_,
    R.detDef_6.1, R.detDef_6.2, ?_, (sum_le_lem_644 hK hs).2.1⟩
  · intro he
    have := (core_arithmetic_eq_lem_23774 hi1 matrix_linear_eq_zero_lem_1390 he).2
    omega
  · rw [core_arithmetic_eq_lem_5420 β matrix_linear_eq_zero_lem_1390, core_arithmetic_eq_lem_5420 β hi1]
    have h1 := hK.combinatorics_graph_le_lem_1684
    have h2 := hK.abelian_heights_le_lem_248.2.1
    push_cast
    linarith
  · have e1 : (fun j => absAbsDef_18 K dep τ (IsConvexMeasureEqZeroPred14 K dep β (i + 1), j)) =
        coreArithmeticDef_1952 (G.WittSubspaceNs122.coreArithmeticDef_96 β) (i + 1) := funext (core_arithmetic_eq_lem_23522 hs β hi)
    have e0 : (fun j => absAbsDef_18 K dep τ (IsConvexMeasureEqZeroPred14 K dep β i, j)) =
        coreArithmeticDef_1952 (G.WittSubspaceNs122.coreArithmeticDef_96 β) i := funext (core_arithmetic_eq_lem_23522 hs β (i.le_succ.trans hi))
    rw [e1, e0]
    exact core_arithmetic_prop_lem_220 hs β i

theorem CombinatoricsGraphNs514.CombinatoricsGraphNs192.prime_exists_of_exp_abs_lem (h : K.CombinatoricsGraphNs192) (hs : CardStruct94 K dep τ)
    (R : CoreArithmeticLawsNs4 K dep τ) (abs_ne_zero_lem_284 : List (ι → ℝ≥0)) (M : ℤ) (h_le_hyp_14950 : abs_ne_zero_lem_284.length ≤ K.Q)
    (hM : M ≠ 0) (h_step_hyp_39898 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ (q : Nat.Primes) (m : ℕ), CoreArithmeticNs1506 R q m ∧ ¬ ((q : ℕ) : ℤ) ∣ M ∧
      ∀ ω ∈ abs_ne_zero_lem_284, R.IsPrimePrimeLePred2 q ω := by
  obtain ⟨-, -, -, transfer, -⟩ := CoreArithmeticNs3958.core_arithmetic_eq_lem_12862
  have hN := h.core_arithmetic_eq_lem_8706
  have hμ := hN.core_arithmetic_le_lem_5734
  have h_step_hyp_55878 := card_sum_le_lem_12 K.level (Finset.univ : Finset (CoreArithmeticStruct266 K dep)) K.μ
    (fun x P => (x.2 : ℕ) + 1 ≤ absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 x.1) → ∀ m : ℕ,
      m * Real.log (P : ℕ) + absDef_426 K dep (IsConvexMeasureEqZeroPred14 K dep x.1 x.2) + K.val_fld_3760 ≤
        absDef_426 K dep (IsConvexMeasureEqZeroPred14 K dep x.1 ((x.2 : ℕ) + 1)) →
      m * Real.log (P : ℕ) ≤ K.J → CoreArithmeticNs650 (A := A) (q := P) R.Z
        ((A.pl P).nu_2 ((m : ℝ≥0) • R.yp))
        (fun v => Function.update v (IsConvexMeasureEqZeroPred14 K dep x.1 ((x.2 : ℕ) + 1))
          (v (IsConvexMeasureEqZeroPred14 K dep x.1 ((x.2 : ℕ) + 1)) + ((P : ℕ) : ℤ) ^ m * v (IsConvexMeasureEqZeroPred14 K dep x.1 x.2)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.mvpolyPolyFinrankDef 59))
    fun x _ => by
      by_cases hx : (x.2 : ℕ) + 1 ≤ absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 x.1)
      · exact combinatorics_graph_eq_lem_5418 K.level _ _ _ _
          (h.log_le_lem_1264 (R.combinatorics_graph_prop_lem_470 hN hs x.1 x.2 hx)) le_rfl
          fun P _ hP _ => hP
      · exact combinatorics_graph_eq_lem_5418 K.level 0 _ _ _
          (log_prime_card_le_lem_2 K.level _ fun P _ hP => absurd hP hx) hμ fun P _ hP => hP
  have hy₀ : K.level.ArtinGaloisNs2078 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) :=
    (R.val_fld_4074.1.polynomial_rings_eq_zero_lem_4 hN (K.Q ^ 24)).low hN
      (by rw [mul_one]; exact Nat.pow_le_pow_right (by have := hN.prop_fld_278; omega) (by norm_num))
  have h_step_hyp_5954 := card_sum_le_lem_12 K.level abs_ne_zero_lem_284.toFinset K.level.coreArithmeticDef_304
    (fun ω P => A.suppSumDef P (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.level.η)
    fun ω _ => combinatorics_graph_eq_lem_5418 K.level _ _ _ _
      (transfer K.level _ _ hy₀ ((R.prop_fld ω).1.low hN (hN.core_arithmetic_le_lem_418 60))) le_rfl
      fun P _ hP => hP.1
  have h_eq_hyp_8244 := prime_card_le_lem_4 K.level M (K.Q * K.J) hM (by simpa [Int.cast_abs] using h_step_hyp_39898)
  have zmodZmodDef_176 := card_le_lem_216 K.level _ _ _ _ (card_le_lem_216 K.level _ _ _ _ h_step_hyp_55878 h_step_hyp_5954) h_eq_hyp_8244
  have hU : ((Finset.univ : Finset (CoreArithmeticStruct266 K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast (card_le_lem_654 hN hs).2.1
  have h_le_hyp_1164 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.core_arithmetic_le_lem_2596 (show 1 ≤ 15 by norm_num)
  have hC : (abs_ne_zero_lem_284.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le abs_ne_zero_lem_284).trans h_le_hyp_14950) h_le_hyp_1164
  have h_le_hyp_10838 : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.core_arithmetic_le_lem_2596 (show 1 ≤ 20 by norm_num))
      hN.core_arithmetic_le_lem_4924.le).trans hN.core_arithmetic_le_lem_1928
  have h2 : (2 : ℝ) * K.μ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    mul_le_mul_of_nonneg_right (by linarith [hN.core_arithmetic_le_lem_5358]) hμ
  have h_eq_hyp_5566 := mul_le_mul_of_nonneg_right hU hμ
  have h_step_hyp_9172 := mul_le_mul hC hN.coreArithmeticDef_1400.2.1 hN.coreArithmeticDef_1400.1 (hN.core_arithmetic_le_lem_914 15).le
  have h_le_hyp_11280 := mul_le_mul_of_nonneg_right (hN.core_arithmetic_le_lem_3370 (show 15 < 60 by norm_num)) hμ
  have h_step_hyp_13568 : 0 ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_nonneg (hN.core_arithmetic_le_lem_914 15).le hμ
  obtain ⟨q, hq, ⟨h_mem_hyp_2486, h_ne_zero_hyp_136⟩, h_dvd_hyp_212, -⟩ :=
    card_lt_lem_40 K.level _ _ zmodZmodDef_176 (hN.card_le_lem_716 (by linarith))
  have hlq : Real.log (q : ℕ) ≤ K.level.val_fld_5290 := (K.level.log_le_fld_32 q hq).2
  have h_log_lt_hyp_62 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have h_mem_hyp_3538 := hN.combinatorics_graph_le_lem_1684
  have h_eq_hyp_3706 := hN.abelian_heights_le_lem_248.2.1
  have hzJ := hN.abelian_heights_le_lem_248.2.2.1
  have h_coeff_eq_hyp_4 : K.coreArithmeticDef_2540 ≤ K.J := div_le_self hN.core_arithmetic_le_lem_4924.le (hN.core_arithmetic_le_lem_3050 13)
  set m := ⌊(K.coreArithmeticDef_2540 - K.val_fld_3760) / Real.log (q : ℕ)⌋₊
  have hpos : 0 ≤ (K.coreArithmeticDef_2540 - K.val_fld_3760) / Real.log (q : ℕ) :=
    div_nonneg (by linarith) h_log_lt_hyp_62.le
  have hhi : (m : ℝ) * Real.log (q : ℕ) ≤ K.coreArithmeticDef_2540 - K.val_fld_3760 :=
    (le_div_iff₀ h_log_lt_hyp_62).1 (Nat.floor_le hpos)
  have hlo : K.coreArithmeticDef_2540 - K.val_fld_3760 < ((m : ℝ) + 1) * Real.log (q : ℕ) :=
    (div_lt_iff₀ h_log_lt_hyp_62).1 (Nat.lt_floor_add_one _)
  have h_lt_hyp_344 : 0 < m := Nat.floor_pos.2 ((one_le_div h_log_lt_hyp_62).2 (by linarith))
  refine ⟨q, m, ⟨hq, h_lt_hyp_344, by linarith, hhi, fun β i hi => ?_⟩, h_dvd_hyp_212,
    fun ω hω => h_ne_zero_hyp_136 ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (core_arithmetic_le_lem_4324 hs _).2.1)
  have val_fld_2332 : (m : ℝ) * Real.log (q : ℕ) + absDef_426 K dep (IsConvexMeasureEqZeroPred14 K dep β i) + K.val_fld_3760 ≤
      absDef_426 K dep (IsConvexMeasureEqZeroPred14 K dep β (i + 1)) := by
    rw [core_arithmetic_eq_lem_5420 β hi1.le, core_arithmetic_eq_lem_5420 β hi1]
    push_cast
    linarith
  exact h_mem_hyp_2486 ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ val_fld_2332 (by linarith [hN.abelian_heights_le_lem_248.1])

end ExplicitBounds.CoreArithmeticNs3364

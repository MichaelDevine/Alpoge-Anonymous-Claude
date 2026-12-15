import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open Arithmetic2.E.CoreArithmeticNs3364 (IsWittSubspaceLePred124 matrix_linear_exists_lem_20)
open Arithmetic2.E (convexMeasureDef_52 MatrixLinearNs2764 convexMeasureDef_90)
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

namespace CombinatoricsGraphNs294

variable {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem combinatorics_graph_le_lem_1996 {l : ι} (hτ : τ l ≤ 1) : core_arithmetic_le_lem_14 K τ l ≤ K.Q ^ 13 + 1 := by
  have h1 : (τ l : ℝ) * (K.Q : ℝ) ^ 13 ≤ ((K.Q ^ 13 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hτ)
  exact Nat.succ_le_succ (Nat.ceil_le.2 h1)

theorem combinatorics_graph_le_lem_156 {l : ι} (hτ : τ l ≤ 1) :
    1 ≤ core_arithmetic_le_lem_14 K τ l ∧ core_arithmetic_le_lem_14 K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ core_arithmetic_le_lem_14 K τ l ∧
      core_arithmetic_le_lem_14 K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2 := by
  have hx : 0 ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 := by positivity
  refine ⟨Nat.succ_pos _, combinatorics_graph_le_lem_1996 hτ, ?_, ?_⟩
  · show (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 1 ≤ ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ)
    push_cast
    linarith [Nat.le_ceil ((τ l : ℝ) * (K.Q : ℝ) ^ 13)]
  · show ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ) ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 2
    push_cast
    linarith [Nat.ceil_lt_add_one hx]

theorem combinatorics_graph_exists_lem_360 (l : ι) : ∃ c, core_arithmetic_le_lem_14 K τ l = c + 1 := ⟨_, rfl⟩

theorem combinatorics_graph_eq_lem_1006 (β : WittSubspaceNs122 dep) {i : ℕ} (hi : i ≤ K.Q ^ 13) :
    IsConvexMeasureEqZeroPred14 K dep β (i + 1) = .inl (β, ⟨i, Nat.lt_succ_of_le hi⟩) := by
  show Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)])

theorem abs_le_lem_1496 {β β' : WittSubspaceNs122 dep} : ∀ {i i' : ℕ}, i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 →
    IsConvexMeasureEqZeroPred14 K dep β i = IsConvexMeasureEqZeroPred14 K dep β' i' → β = β' ∧ i = i'
  | 0, 0, _, _, h => by
    simp only [IsConvexMeasureEqZeroPred14, Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨h.1, rfl⟩
  | 0, _ + 1, _, _, h => by simp [IsConvexMeasureEqZeroPred14] at h
  | _ + 1, 0, _, _, h => by simp [IsConvexMeasureEqZeroPred14] at h
  | i + 1, i' + 1, hi, hi', h => by
    rw [combinatorics_graph_eq_lem_1006 β (Nat.le_of_succ_le_succ hi),
        combinatorics_graph_eq_lem_1006 β' (Nat.le_of_succ_le_succ hi')] at h
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    exact ⟨h.1, by rw [h.2]⟩

theorem combinatorics_graph_le_of_abs_lem_24 (β β' : WittSubspaceNs122 dep) : ∀ i, IsConvexMeasureEqZeroPred14 K dep β i ≠ .inr (β', true)
  | 0 => by simp [IsConvexMeasureEqZeroPred14]
  | _ + 1 => by simp [IsConvexMeasureEqZeroPred14]

theorem abs_le_lem_1854 (β : WittSubspaceNs122 dep) : ∀ i, i ≤ K.Q ^ 13 + 1 → matrix_linear_le_lem_4 K dep (IsConvexMeasureEqZeroPred14 K dep β i) =
    K.val_fld_610 + i * K.L
  | 0, _ => by simp [IsConvexMeasureEqZeroPred14, matrix_linear_le_lem_4]
  | i + 1, hi => by
    rw [combinatorics_graph_eq_lem_1006 β (Nat.le_of_succ_le_succ hi)]
    rfl

theorem combinatorics_graph_eq_of_abs_lem_4 (hτ : ∀ l, τ l ≤ 1) (β : WittSubspaceNs122 dep) :
    ∀ (i : ℕ) (j : Fin n), i ≤ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) → absAbsDef_14 K dep τ (IsConvexMeasureEqZeroPred14 K dep β i, j) =
        IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 β) i j
  | 0, _, _ => rfl
  | i + 1, j, hi => by
    rw [combinatorics_graph_eq_lem_1006 β (Nat.le_of_succ_le_succ (hi.trans (combinatorics_graph_le_lem_1996 (hτ _))))]
    exact if_pos hi

theorem combinatorics_graph_eq_lem_5420 (hτ : ∀ l, τ l ≤ 1) (β : WittSubspaceNs122 dep) (j : Fin n) :
    absDef_20 K dep τ (ArtinGaloisStruct12 K dep τ (β, false), j) = IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 β) (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) j := by
  obtain ⟨c, hc⟩ := combinatorics_graph_exists_lem_360 (K := K) (τ := τ) (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)
  have h_eq_hyp_6320 : c ≤ K.Q ^ 13 := by
    have := combinatorics_graph_le_lem_1996 (K := K) (hτ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β))
    rw [hc] at this
    exact Nat.le_of_succ_le_succ this
  show absDef_20 K dep τ (IsConvexMeasureEqZeroPred14 K dep β (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)), j) = _
  rw [hc, combinatorics_graph_eq_lem_1006 β h_eq_hyp_6320]
  exact if_pos hc.ge

theorem core_arithmetic_prop_lem_3356 {o : ℕ} (ho : o < n) (i : ℕ) : (IsWittSubspaceLePred124 (n := n) o i : Fin n → ℝ≥0) =
    IsConvexMeasureLtPred16 ⟨o, ho⟩ i := by
  funext j
  unfold IsWittSubspaceLePred124 IsConvexMeasureLtPred16
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

theorem combinatorics_graph_prop_lem_1162 (hS : WittSubspaceNs8 K dep τ) (β : WittSubspaceNs122 dep) (i : ℕ) :
    IsConvexMeasureLePred8 (IsWittSubspaceLePred124 (n := n) (G.WittSubspaceNs122.coreArithmeticDef_96 β) (i + 1)) (IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 β) i) := by
  have ho : G.WittSubspaceNs122.coreArithmeticDef_96 β < n := lt_of_lt_of_le β.2 (hS.prop_fld_1332 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).2
  rw [core_arithmetic_prop_lem_3356 ho, core_arithmetic_prop_lem_3356 ho]
  exact convex_measure_le_lem_3828 _ i

theorem inj_abs_eq_lem_10 (hτ : ∀ l, τ l ≤ 1) : Function.Injective (ArtinGaloisStruct12 K dep τ) := by
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · change IsConvexMeasureEqZeroPred14 K dep β (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) = IsConvexMeasureEqZeroPred14 K dep β' (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β')) at h
    rw [(abs_le_lem_1496 (combinatorics_graph_le_lem_1996 (hτ _)) (combinatorics_graph_le_lem_1996 (hτ _)) h).1]
  · exact absurd h (combinatorics_graph_le_of_abs_lem_24 (K := K) β β' (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)))
  · exact absurd h.symm (combinatorics_graph_le_of_abs_lem_24 (K := K) β' β (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β')))
  · change (Sum.inr (β, true) : MatrixLinearNs1568 K dep) = .inr (β', true) at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.1]

theorem combinatorics_graph_eq_zero_lem_224 (ω : ι → ℝ≥0) :
    (∀ α j, absSumDef_18 K dep τ ω (ArtinGaloisStruct12 K dep τ α, j) = mvpolyPolyDef_720 K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (ArtinGaloisStruct12 K dep τ) → absSumDef_18 K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j
    · obtain ⟨c, hc⟩ := combinatorics_graph_exists_lem_360 (K := K) (τ := τ) (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)
      show absSumDef_18 K dep τ ω (IsConvexMeasureEqZeroPred14 K dep β (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)), j) = mvpolyPolyDef_720 K dep τ ω ((β, false), j)
      rw [hc]
      rfl
    · rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx (Set.mem_range_self (f := ArtinGaloisStruct12 K dep τ) (β, true))).elim

theorem card_le_lem_172 (hN : K.CoreArithmeticNs1444) (hS : WittSubspaceNs8 K dep τ) :
    Fintype.card (MatrixLinearNs1568 K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (CoreArithmeticStruct12 K dep) ≤ 2 * K.Q ^ 14 ∧
      Fintype.card (MatrixLinearNs1586 dep) ≤ 2 * K.Q ^ 14 := by
  have hc := hS.card
  have hP : 100 ≤ K.Q ^ 13 := by simpa using hN.core_arithmetic_le_lem_4868 (i := 0) (j := 13) (by norm_num)
  have key : Fintype.card (WittSubspaceNs122 dep) * (K.Q ^ 13 + 3) ≤ 2 * K.Q ^ 14 :=
    calc Fintype.card (WittSubspaceNs122 dep) * (K.Q ^ 13 + 3) ≤ K.Q * (K.Q ^ 13 + 3) := Nat.mul_le_mul_right _ hc
      _ ≤ K.Q * (2 * K.Q ^ 13) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * K.Q ^ 14 := by ring
  have h1 : Fintype.card (WittSubspaceNs122 dep) * (K.Q ^ 13 + 1) ≤ Fintype.card (WittSubspaceNs122 dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : Fintype.card (WittSubspaceNs122 dep) * 2 ≤ Fintype.card (WittSubspaceNs122 dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : Fintype.card (WittSubspaceNs122 dep) * (K.Q ^ 13 + 1) + Fintype.card (WittSubspaceNs122 dep) * 2 =
      Fintype.card (WittSubspaceNs122 dep) * (K.Q ^ 13 + 3) := by ring
  simp only [MatrixLinearNs1568, CoreArithmeticStruct12, MatrixLinearNs1586, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact ⟨e ▸ key, h1.trans key, h2.trans key⟩

theorem sum_le_lem_262 (o i : ℕ) (j : Fin n) : (IsWittSubspaceLePred124 o i j : ℝ) ≤
    (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold IsWittSubspaceLePred124
  split_ifs <;> simp

theorem sum_le_lem_1252 (o i : ℕ) : ∑ j : Fin n, (IsWittSubspaceLePred124 o i j : ℝ) ≤ i + n := by
  have hr : ∑ j : Fin n, (if (j : ℕ) = o then (i : ℝ) else 0) =
      ∑ k ∈ Finset.range n, (if k = o then (i : ℝ) else 0) :=
    Fin.sum_univ_eq_sum_range (fun k => if k = o then (i : ℝ) else 0) n
  calc ∑ j : Fin n, (IsWittSubspaceLePred124 o i j : ℝ) ≤ ∑ j : Fin n, ((if (j : ℕ) = o then (i : ℝ) else 0) + 1) :=
        Finset.sum_le_sum fun j _ => sum_le_lem_262 o i j
    _ = (if o ∈ Finset.range n then (i : ℝ) else 0) + n := by
        rw [Finset.sum_add_distrib, hr, Finset.sum_ite_eq']
        simp
    _ ≤ i + n := by split_ifs <;> simp

theorem combinatorics_graph_le_of_sum_lem_20 (hN : K.CoreArithmeticNs1444) {o i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    ∑ j : Fin n, (IsWittSubspaceLePred124 o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  have h1 := sum_le_lem_1252 (n := n) o i
  have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
  have h3 := hN.core_arithmetic_le_lem_5030
  have h4 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using hN.core_arithmetic_le_lem_48 (i := 1) (j := 13) (by norm_num)
  have h5 := hN.convex_measure_le_lem_26 13
  linarith

theorem card_sum_le_lem_64 {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  calc ∑ y, ∑ j, (f (y, j) : ℝ) ≤ ∑ _y : σ, M := Finset.sum_le_sum fun y _ => h y
    _ = Fintype.card σ * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem abs_sum_le_lem_226 (hN : K.CoreArithmeticNs1444) (y : CoreArithmeticStruct12 K dep) : ∑ j, (IsAbsLePred194 K dep τ (y, j) : ℝ) ≤
    3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) + 1 ≤ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 y.1)
  · simp only [IsAbsLePred194, if_pos hc]
    exact combinatorics_graph_le_of_sum_lem_20 hN (Nat.succ_le_of_lt y.2.2)
  · simp only [IsAbsLePred194, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem combinatorics_graph_prop_of_abs_sum_lem_2 (hN : K.CoreArithmeticNs1444) : ∀ x : MatrixLinearNs1568 K dep, ∑ j, (absAbsDef_14 K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | .inl y => abs_sum_le_lem_226 hN y
  | .inr (β, false) => combinatorics_graph_le_of_sum_lem_20 hN (Nat.zero_le _)
  | .inr (_, true) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem combinatorics_graph_le_of_abs_sum_lem_2 (hN : K.CoreArithmeticNs1444) (hτ : ∀ l, τ l ≤ 1) (ω : ι → ℝ≥0) :
    ∀ x : MatrixLinearNs1586 dep, ∑ j, (mvpolyPolyDef_720 K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | (β, true) => by
    by_cases hc : ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)
    · simp only [mvpolyPolyDef_720, if_pos hc]
      exact combinatorics_graph_le_of_sum_lem_20 hN (combinatorics_graph_le_lem_1996 (hτ _))
    · simp only [mvpolyPolyDef_720, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
      positivity
  | (_, false) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem combinatorics_graph_le_lem_22 (hN : K.CoreArithmeticNs1444) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) : (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤
    (K.Q : ℝ) ^ 28 :=
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := mul_le_mul_of_nonneg_right (by linarith [hN.core_arithmetic_le_lem_2252]) (by positivity)
    _ = (K.Q : ℝ) ^ 28 := by ring

theorem combinatorics_graph_prop_lem_1118 (hN : K.CoreArithmeticNs1444) (hS : WittSubspaceNs8 K dep τ) : CombinatoricsGraphNs294 K dep τ where
  combinatorics_graph_mem_of_ideal_lem_6 _ := combinatorics_graph_le_lem_156 (hS.tau _)
  core_arithmetic_eq_lem_23774 _ _ _ _ hi hi' h := abs_le_lem_1496 hi hi' h
  prop_fld_1906 β β' i := combinatorics_graph_le_of_abs_lem_24 β β' i
  prop_fld_210 x := combinatorics_graph_eq_lem_1006 x.1 (Nat.le_of_lt_succ x.2.2)
  prop_fld_2016 β i hi := abs_le_lem_1854 β i hi
  prop_fld_1684 β i j hi := combinatorics_graph_eq_of_abs_lem_4 hS.tau β i j hi
  prop_fld_16 β j := combinatorics_graph_eq_lem_5420 hS.tau β j
  abs_lt_lem_508 β i := combinatorics_graph_prop_lem_1162 hS β i
  kind := ⟨fun _ i => by cases i <;> rfl, fun
    | (β, false) => by
      change WittSubspaceNs18.int (IsConvexMeasureEqZeroPred14 K dep β (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β))) = false
      cases core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) <;> rfl
    | (_, true) => rfl⟩
  inj_eq_lem_582 := inj_abs_eq_lem_10 hS.tau
  prop_fld_1930 ω := combinatorics_graph_eq_zero_lem_224 ω
  card := by
    obtain ⟨h1, h2, h3⟩ := card_le_lem_172 hN hS
    have h_norm_lt_hyp_10 : 2 * K.Q ^ 14 ≤ K.Q ^ 15 := by
      calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [hN.prop_fld_278])
        _ = K.Q ^ 15 := by ring
    exact ⟨h1.trans h_norm_lt_hyp_10, h2.trans h_norm_lt_hyp_10, h3.trans h_norm_lt_hyp_10⟩
  size x := by
    have hzs := hN.IsSchemesCurvesNeZeroPred10
    have matrix_eq_zero_lem_168 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hN.core_arithmetic_le_lem_4924.le (hN.core_arithmetic_le_lem_4584 12).le
    have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hN.IsSchemesCurvesNeZeroPred10.2.2.2.2.2)
        (Nat.cast_nonneg _)
    have hW : K.val_fld_6270 ≤ K.val_fld_610 := by linarith [hzs.1, hzs.2.2.2.1]
    match x with
    | .inl y =>
      have hy : (y.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := Nat.succ_le_of_lt y.2.2
      refine ⟨⟨_, hy, rfl⟩, ?_⟩
      show K.val_fld_6270 ≤ K.val_fld_610 + (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
      have : 0 ≤ (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L := mul_nonneg (Nat.cast_nonneg _) hN.core_arithmetic_lt_lem_774.le
      linarith
    | .inr (_, false) =>
      exact ⟨⟨0, Nat.zero_le _, (by simp : K.val_fld_610 = K.val_fld_610 + (0 : ℕ) * K.L)⟩, hW⟩
    | .inr (_, true) => exact ⟨rfl, le_refl _⟩
  sum := by
    obtain ⟨hI, hY, h_eq_hyp_1912⟩ := card_le_lem_172 hN hS
    refine ⟨?_, ?_, fun ω => ?_⟩
    · exact (card_sum_le_lem_64 _ _ (abs_sum_le_lem_226 hN)).trans (combinatorics_graph_le_lem_22 hN hY)
    · exact (card_sum_le_lem_64 _ _ (combinatorics_graph_prop_of_abs_sum_lem_2 hN)).trans (combinatorics_graph_le_lem_22 hN hI)
    · exact (card_sum_le_lem_64 _ _ (combinatorics_graph_le_of_abs_sum_lem_2 hN hS.tau ω)).trans (combinatorics_graph_le_lem_22 hN h_eq_hyp_1912)

end CombinatoricsGraphNs294

theorem combinatorics_graph_eq_lem_3688 : IsCoreArithmeticEqPred424 := by
  intro _ _ _ _ _ _ _ _ hN hS
  exact CombinatoricsGraphNs294.combinatorics_graph_prop_lem_1118 hN hS

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

private theorem combinatorics_graph_le_lem_3042 {L : Type*} [CoreArithmeticExtendNs4 L] (c : ℝ≥0) (x : FilteredRingGrading L) {S : L}
    (h : S ≤ x.step 0) :
    S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, FilteredRingGrading.convex_measure_ne_zero_lem_168]
    simp
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 hc, zero_div]
    exact h

private theorem combinatorics_graph_le_lem_812 {L : Type*} [CoreArithmeticExtendNs4 L] (x y : FilteredRingGrading L) {S : L} (hx : S ≤ x.step 0)
    (hy : S ≤ y.step 0) : S ≤ (x ⊞₂ y).step 0 := by
  have h := FilteredRingGrading.convex_measure_le_lem_2156 x y 0 0
  rw [add_zero] at h
  exact (le_inf hx hy).trans h

private theorem combinatorics_graph_le_of_sum_lem_12 (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h

private theorem combinatorics_graph_prop_lem_1442 {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}
    (r : WittSubspaceNs122 dep → ℝ≥0) (c : WittSubspaceNs122 dep) (s : Finset (WittSubspaceNs122 dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext q
  obtain ⟨⟨β, core_arithmetic_eq_lem_13698⟩, j⟩ := q
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp

private theorem combinatorics_graph_prop_of_card_lem_8 {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Finite ι] [DecidableEq ι]
    {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {F : 𝒜 → convexMeasureDef_52}
    {w : MatrixLinearNs1586 dep → 𝒜 → A.CoreArithmeticNs16} (hR : CoreArithmeticStruct292 K F w) (hfr : ∀ P, ConvexMeasureNs2250 P w) (x : WittSubspaceNs122 dep → A.M.F)
    (r : WittSubspaceNs122 dep → ℕ) (N : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hx : ∀ b, K.CoreArithmeticNs3162 F w (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1) (hr : ∀ b, r b ≤ N)
    (s : Finset (WittSubspaceNs122 dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.CoreArithmeticNs3162 F w (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => ?_⟩
    · have hw : (G.wt (n := n) dep 0 fun b =>
          if b ∈ (∅ : Finset (WittSubspaceNs122 dep)) then (r b : ℝ≥0) else 0) = 0 := by
        funext q
        simp [G.wt]
      rw [hw, Finset.card_empty]
      simpa using hR.zero 100 hfr
    · rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
      simp
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.CoreArithmeticNs3162 F w ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c) (N * e) 100
        (N + 1) :=
      hR.mono _ _ _ _ _ _ _ _ (hR.smul _ _ _ _ _ (r c) (hx c))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr c) he) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    have h₂ := hR.box _ _ _ _ _ _ 100 _ _ h₁ hy hle
    refine ⟨(r c : ℝ≥0) • x c ⊞₂ y, ?_, fun S hS' => ?_⟩
    · rw [combinatorics_graph_prop_lem_1442 (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine hR.mono _ _ _ _ _ _ _ _ h₂ (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact combinatorics_graph_le_lem_812 _ _ (combinatorics_graph_le_lem_3042 _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))

private theorem abs_le_of_sum_lem_8 {ι : Type} {dep : ι → ℕ} {n : ℕ} (N : ℕ)
    (t : WittSubspaceNs122 dep → ℝ≥0) (α : MatrixLinearNs1586 dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
  classical
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (combinatorics_graph_le_of_sum_lem_12 n (G.WittSubspaceNs122.coreArithmeticDef_96 α.1))
  obtain ⟨β, core_arithmetic_eq_lem_13698⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs with hj hb
  · have h₀ : 0 ≤ (N : ℝ) * t β := by positivity
    have h₁ := Nat.floor_le h₀
    have h₂ := Nat.lt_floor_add_one ((N : ℝ) * t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · simp
  · simp

theorem combinatorics_graph_eq_lem_4276 : IsCoreArithmeticEqPred1662 := by
  intro val_fld_3620 val_fld_5784 val_fld_5506 val_fld_6054 val_fld_4644 val_fld_2834 A n ι _ _ K dep τ a hN hS V t ht
  have h_step_hyp_21180 := val_fld_5784 K dep τ hN hS
  have hR : CoreArithmeticStruct292 K a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) := val_fld_5506 K hN a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep))
  have hw : ∀ P, ConvexMeasureNs2250 P (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) := ((val_fld_6054 K).1 (MatrixLinearNs1586 dep)).frame
  have h_eq_hyp_1912 : Fintype.card (MatrixLinearNs1586 dep) ≤ K.Q ^ 15 := h_step_hyp_21180.card.2.2
  have h_card_hyp_12 : Fintype.card (WittSubspaceNs122 dep) ≤ K.Q ^ 15 := by
    have h := h_eq_hyp_1912
    rw [Fintype.card_prod, Fintype.card_bool] at h
    omega
  set N : ℕ := K.Q ^ 20 with h_step_hyp_57466
  have hN1 : 1 ≤ N := hN.core_arithmetic_le_lem_702 20
  have h_le_hyp_1950 : (0 : ℝ) < N := by exact_mod_cast hN1
  have h_le_hyp_10308 : N + 2 ≤ K.Q ^ 21 := by
    have h₁ := hN.core_arithmetic_le_lem_4868 (i := 20) (j := 21) (by norm_num)
    omega
  have h_card_le_hyp_272 : (Fintype.card (WittSubspaceNs122 dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have h₁ : Fintype.card (WittSubspaceNs122 dep) + 1 ≤ K.Q ^ 16 := by
      have := hN.core_arithmetic_le_lem_4868 (i := 15) (j := 16) (by norm_num)
      have := hN.core_arithmetic_le_lem_702 15
      omega
    calc (Fintype.card (WittSubspaceNs122 dep) + 1) * (N + 2) ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul h₁ h_le_hyp_10308
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by have := hN.prop_fld_278; omega) (by norm_num)
  have h_le_hyp_11872 : Fintype.card (WittSubspaceNs122 dep) * (N + 2) ≤ K.Q ^ 60 :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans
      (h_card_le_hyp_272.trans (Nat.pow_le_pow_right (by have := hN.prop_fld_278; omega) (by norm_num)))
  let r : WittSubspaceNs122 dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b => by
    have h : ((r b : ℕ) : ℝ) ≤ N :=
      (Nat.floor_le (by positivity)).trans
        (mul_le_of_le_one_right h_le_hyp_1950.le (by exact_mod_cast ht b))
    exact_mod_cast h
  have hx : ∀ b, K.CoreArithmeticNs3162 a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) (G.wt dep 0 (Pi.single b 1)) (V.x 0 (Pi.single b 1))
      (K.coreArithmeticDef_1504 60) 100 1 := fun b =>
    (V.rep 0 (Pi.single b 1) fun β => ⟨by simp, by by_cases h : β = b <;> simp [h]⟩).2.1
  obtain ⟨y, hy, core_arithmetic_exists_lem_630⟩ := combinatorics_graph_prop_of_card_lem_8 hR hw (fun b => V.x 0 (Pi.single b 1)) r N
    (K.coreArithmeticDef_1504 60) (hN.convex_measure_lt_lem_126 60).le hx hr Finset.univ (by rw [Finset.card_univ]; exact h_le_hyp_11872)
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS' => ?_⟩
  ·
    have hxt : K.CoreArithmeticNs3162 a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) (G.wt dep 0 t) (V.x 0 t) (K.coreArithmeticDef_1504 60) 100 1 :=
      (V.rep 0 t fun β => ⟨by simp, ht β⟩).2.1
    have h_abs_le_hyp_118 := hR.smul _ _ _ _ _ N hxt
    have lin_indep_exists_lem : K.S.ConvexMeasureNs1988 a.F ((10 : ℕ) * K.π) :=
      ((val_fld_4644 K hN).2 a.F a.IsMatrixLinearExistsPred640 a.val_fld_160 h_eq_hyp_1912).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hd := (val_fld_2834 K hN a.F _ _ _ _ _ _ _ _ _ _ _ lin_indep_exists_lem h_abs_le_hyp_118 hy (by norm_num) (by norm_num)
      (by rw [Finset.card_univ]; nlinarith)).1
    have hdist := (abs_sub_le_iff.1 hd).1
    have hgd := (val_fld_3620 K.S ((N : ℝ≥0) • G.wt dep 0 t)
      (G.wt dep 0 fun b => if b ∈ Finset.univ then (r b : ℝ≥0) else 0)).1
    simp only [Finset.mem_univ, ite_true] at hgd
    have hsum : ∑ α : MatrixLinearNs1586 dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ K.Q ^ 15 := by
      refine le_trans (Finset.sum_le_sum fun α _ =>
        pow_le_one₀ (Finset.sum_nonneg fun j _ => abs_nonneg _)
        (abs_le_of_sum_lem_8 N t α)) ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast h_eq_hyp_1912
    set u := K.coreArithmeticDef_1504 10 with hu
    have hu1 : 1 ≤ u := hN.core_arithmetic_le_lem_5704 (by norm_num)
    have val_fld_4140 : K.lam = (K.Q : ℝ) ^ 10 * u := by
      rw [hN.core_arithmetic_eq_lem_15244 (a := 10) (i := 0) (j := 10) rfl, CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878]
    have h_step_hyp_18534 : tac_step_4 K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ≤
        (K.Q : ℝ) ^ 18 * u := by
      have hM : 0 ≤ (K.Q : ℝ) ^ 18 * u := by positivity
      have hsq : tac_step_4 K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ^ 2 ≤
          ((K.Q : ℝ) ^ 18 * u) ^ 2 := by
        refine hgd.trans ?_
        have hk := hN.core_arithmetic_le_lem_758
        have h₁ : (n : ℝ) * K.S.κ * ∑ α : MatrixLinearNs1586 dep,
            (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
            (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤
            2 / 5 * K.Q * K.lam ^ 2 * (K.Q : ℝ) ^ 15 :=
          mul_le_mul hk hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        refine h₁.trans ?_
        rw [val_fld_4140]
        have hQ := hN.core_arithmetic_le_lem_6550
        have : 2 / 5 * (K.Q : ℝ) * ((K.Q : ℝ) ^ 10 * u) ^ 2 * (K.Q : ℝ) ^ 15 =
            2 / 5 * ((K.Q : ℝ) ^ 36 * u ^ 2) := by ring
        rw [this]
        have : ((K.Q : ℝ) ^ 18 * u) ^ 2 = (K.Q : ℝ) ^ 36 * u ^ 2 := by ring
        rw [this]
        have : 0 ≤ (K.Q : ℝ) ^ 36 * u ^ 2 := by positivity
        linarith
      exact (le_abs_self _).trans ((sq_le_sq.1 hsq).trans_eq (abs_of_nonneg hM))
    have h_eq_hyp_7556 : (N : ℝ) * K.coreArithmeticDef_1504 60 = K.coreArithmeticDef_1504 40 := by
      rw [h_step_hyp_57466, Nat.cast_pow]
      exact hN.core_arithmetic_eq_lem_15244 (a := 20) rfl
    have h_eq_hyp_2440 : (K.Q : ℝ) ^ 15 * K.coreArithmeticDef_1504 40 = K.coreArithmeticDef_1504 25 := hN.core_arithmetic_eq_lem_15244 (a := 15) rfl
    have h_card_le_hyp_260 : (Fintype.card (WittSubspaceNs122 dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast h_card_hyp_12
    have hE : ((Finset.univ : Finset (WittSubspaceNs122 dep)).card : ℝ) * (N * K.coreArithmeticDef_1504 60 + 1) ≤
        K.coreArithmeticDef_1504 25 + (K.Q : ℝ) ^ 15 := by
      rw [Finset.card_univ, h_eq_hyp_7556, ← h_eq_hyp_2440]
      have := mul_le_mul_of_nonneg_right h_card_le_hyp_260 (by linarith [hN.convex_measure_lt_lem_126 40] : (0 : ℝ) ≤ K.coreArithmeticDef_1504 40 + 1)
      linarith
    have h_eq_hyp_5498 : K.coreArithmeticDef_1504 40 ≤ u := hN.convex_measure_le_lem_3740 (by norm_num)
    have h_le_hyp_6742 : K.coreArithmeticDef_1504 25 ≤ u := hN.convex_measure_le_lem_3740 (by norm_num)
    have h_le_hyp_9480 : 1 ≤ (K.Q : ℝ) ^ 15 := hN.convex_measure_le_lem_26 15
    have hA : 100 * ((K.Q : ℝ) ^ 18 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.witt_subspace_le_of_submodule_lem_4 (i := 18) (j := 20) (by norm_num)
      nlinarith
    have hB : 100 * ((K.Q : ℝ) ^ 15 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.witt_subspace_le_of_submodule_lem_4 (i := 15) (j := 20) (by norm_num)
      nlinarith
    have hC : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_right (by linarith) hu1
    have h_prod_le_hyp_10 : dist ((N : ℝ≥0) • V.x 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      have hD : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) h_le_hyp_9480
      have h_log_le_hyp_648 : dist ((N : ℝ≥0) • V.x 0 t) y ≤
          tac_step_4 K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) +
          ((N : ℝ) * K.coreArithmeticDef_1504 60 + ((Finset.univ : Finset (WittSubspaceNs122 dep)).card : ℝ) * (N * K.coreArithmeticDef_1504 60 + 1) +
            1) := by
        simp only [Finset.mem_univ, ite_true] at hdist
        linarith
      rw [h_eq_hyp_7556] at h_log_le_hyp_648
      rw [h_eq_hyp_7556] at hE
      linarith
    have hx0 : V.x 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.x 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega) : (N : ℝ≥0) ≠ 0), one_smul]
    rw [hx0, CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ h_le_hyp_1950]
    have h_le_hyp_11796 : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [h_step_hyp_57466, Nat.cast_pow]
    rw [h_le_hyp_11796]
    exact h_prod_le_hyp_10
  ·
    refine combinatorics_graph_le_lem_3042 _ _ (core_arithmetic_exists_lem_630 S fun b _ => ?_)
    have h := hS' b
    have zmodDef_48 : V.val ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.x 0 (Pi.single b 1)).step (V.core_arithmetic_eq_of_matrix_lem_476 0 (Pi.single b 1) 0) := by
      change A.convexMeasureDef_344 (a.mv 0) _ = _
      rw [a.convex_measure_eq_zero_lem_490]
      exact A.arithmeticAction.one Unit _
    rw [zmodDef_48] at h
    have hl : (0 : ℝ) ≤ (V.core_arithmetic_eq_of_matrix_lem_476 0 (Pi.single b 1) 0 : ℝ) := by
      have := (V.coreArithmeticDef_804 0 (Pi.single b 1) 0).1
      simpa using this
    exact h.trans ((V.x 0 (Pi.single b 1)).anti hl)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

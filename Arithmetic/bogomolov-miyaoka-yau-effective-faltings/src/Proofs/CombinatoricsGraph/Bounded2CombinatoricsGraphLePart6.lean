import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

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

theorem combinatorics_graph_le_lem_1358 (hN : K.CoreArithmeticNs1444) {i : ℕ} (h : 2 * K.x ≤ i * K.L) : K.r₀ ≤ i :=
  Nat.ceil_le.2 ((div_le_iff₀ hN.core_arithmetic_lt_lem_774).2 h)

theorem combinatorics_graph_exists_lem_6 (hN : K.CoreArithmeticNs1444) (hτ : ∀ l, τ l ≤ 1) (l : ι) : top K τ l ≤ K.Q ^ 13 + 1 := by
  refine max_le (combinatorics_graph_le_lem_1996 (hτ l)) ((combinatorics_graph_le_lem_1358 hN ?_).trans (Nat.le_succ _))
  rw [CoreArithmeticNs104.L, Nat.cast_pow, mul_div_cancel₀ _ (hN.core_arithmetic_le_lem_4584 13).ne']
  linarith [hN.flat.2, hN.IsSchemesCurvesNeZeroPred10.2.2.2.2.2]

theorem combinatorics_graph_exists_lem_474 (l : ι) : ∃ c, top K τ l = c + 1 :=
  Nat.exists_eq_succ_of_ne_zero ((Nat.succ_pos _).trans_le (le_max_left _ _)).ne'

theorem convex_measure_mem_lem_62 (β : WittSubspaceNs122 dep) : ArtinGaloisStruct12 K dep τ (β, false) = .inl (β, 0) := by
  obtain ⟨c, hc⟩ := combinatorics_graph_exists_lem_474 (K := K) (τ := τ) (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)
  show IsConvexMeasureEqZeroPred14 K dep τ β (top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) = _
  rw [hc, IsConvexMeasureEqZeroPred14, hc, Nat.sub_self]
  rfl

theorem combinatorics_graph_le_of_abs_lem_24 (β β' : WittSubspaceNs122 dep) : ∀ i, IsConvexMeasureEqZeroPred14 K dep τ β i ≠ .inr (β', true)
  | 0 => by simp [IsConvexMeasureEqZeroPred14]
  | _ + 1 => by simp [IsConvexMeasureEqZeroPred14]

section
variable (hT : ∀ l, top K τ l ≤ K.Q ^ 13 + 1)
include hT

theorem combinatorics_graph_eq_lem_1006 (β : WittSubspaceNs122 dep) (i : ℕ) :
    IsConvexMeasureEqZeroPred14 K dep τ β (i + 1) = .inl (β, ⟨top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) - (i + 1), by have := hT (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β); omega⟩) :=
  congrArg (fun k => Sum.inl (β, k)) (Fin.ext (Nat.mod_eq_of_lt (by have := hT (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β); omega)))

theorem abs_le_lem_388 {β : WittSubspaceNs122 dep} {x : CoreArithmeticStruct12 K dep} : ∀ {i : ℕ}, i ≤ top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) → IsConvexMeasureEqZeroPred14 K dep τ β i = .inl x →
    x.1 = β ∧ 0 < i ∧ i + x.2 = top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)
  | 0, _, h => by simp [IsConvexMeasureEqZeroPred14] at h
  | i + 1, hi, h => by
    obtain rfl := Sum.inl_injective ((combinatorics_graph_eq_lem_1006 hT β i).symm.trans h)
    exact ⟨rfl, Nat.succ_pos _, Nat.add_sub_cancel' hi⟩

theorem abs_le_lem_1496 {β β' : WittSubspaceNs122 dep} : ∀ {i i' : ℕ}, i ≤ top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) → i' ≤ top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β') →
    IsConvexMeasureEqZeroPred14 K dep τ β i = IsConvexMeasureEqZeroPred14 K dep τ β' i' → β = β' ∧ i = i'
  | 0, 0, _, _, h => by
    simp only [IsConvexMeasureEqZeroPred14, Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨h.1, rfl⟩
  | _ + 1, 0, _, _, h => by simp [IsConvexMeasureEqZeroPred14] at h
  | i, i' + 1, hi, hi', h => by
    obtain ⟨rfl, -, e⟩ := abs_le_lem_388 hT hi (h.trans (combinatorics_graph_eq_lem_1006 hT β' i'))
    exact ⟨rfl, by dsimp only at e; omega⟩

theorem abs_le_lem_1854 (β : WittSubspaceNs122 dep) : ∀ i, i ≤ top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) → matrix_linear_le_lem_4 K dep τ (IsConvexMeasureEqZeroPred14 K dep τ β i) = K.val_fld_610 + i * K.L
  | 0, _ => by simp [IsConvexMeasureEqZeroPred14, matrix_linear_le_lem_4]
  | i + 1, hi => by
    rw [combinatorics_graph_eq_lem_1006 hT β i]
    simp only [matrix_linear_le_lem_4, Nat.sub_sub_self hi]

theorem combinatorics_graph_eq_of_abs_lem_4 (β : WittSubspaceNs122 dep) :
    ∀ (i : ℕ) (j : Fin n), i ≤ top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) → absAbsDef_14 K dep τ (IsConvexMeasureEqZeroPred14 K dep τ β i, j) = IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 β) i j
  | 0, _, _ => rfl
  | i + 1, j, hi => by
    rw [combinatorics_graph_eq_lem_1006 hT β i]
    simp only [absAbsDef_14, IsAbsLePred194, Nat.sub_sub_self hi]
    exact if_pos (by omega)

end

theorem combinatorics_graph_eq_lem_5420 (β : WittSubspaceNs122 dep) (j : Fin n) :
    absDef_20 K dep τ (ArtinGaloisStruct12 K dep τ (β, false), j) = IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 β) (top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) j := by
  rw [convex_measure_mem_lem_62]
  exact if_pos ((Nat.succ_pos _).trans_le (le_max_left _ _))

theorem core_arithmetic_prop_lem_3356 {o : ℕ} (ho : o < n) (i : ℕ) : (IsWittSubspaceLePred124 (n := n) o i : Fin n → ℝ≥0) = IsConvexMeasureLtPred16 ⟨o, ho⟩ i := by
  funext j
  unfold IsWittSubspaceLePred124 IsConvexMeasureLtPred16
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

theorem combinatorics_graph_prop_lem_1162 (hS : WittSubspaceNs8 K dep τ) (β : WittSubspaceNs122 dep) (i : ℕ) :
    IsConvexMeasureLePred8 (IsWittSubspaceLePred124 (n := n) (G.WittSubspaceNs122.coreArithmeticDef_96 β) (i + 1)) (IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 β) i) := by
  have ho : G.WittSubspaceNs122.coreArithmeticDef_96 β < n := lt_of_lt_of_le β.2 (hS.prop_fld_1332 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).2
  rw [core_arithmetic_prop_lem_3356 ho, core_arithmetic_prop_lem_3356 ho]
  exact convex_measure_le_lem_3828 _ i

theorem inj_abs_eq_lem_10 : Function.Injective (ArtinGaloisStruct12 K dep τ) := by
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · rw [convex_measure_mem_lem_62, convex_measure_mem_lem_62] at h
    exact congrArg (·, false) (congrArg Prod.fst (Sum.inl_injective h))
  · exact absurd h (combinatorics_graph_le_of_abs_lem_24 (K := K) β β' _)
  · exact absurd h.symm (combinatorics_graph_le_of_abs_lem_24 (K := K) β' β _)
  · change (Sum.inr (β, true) : MatrixLinearNs1568 K dep) = .inr (β', true) at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.1]

theorem combinatorics_graph_eq_zero_lem_224 (ω : ι → ℝ≥0) :
    (∀ α j, absSumDef_18 K dep τ ω (ArtinGaloisStruct12 K dep τ α, j) = mvpolyPolyDef_720 K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (ArtinGaloisStruct12 K dep τ) → absSumDef_18 K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j
    · rw [convex_measure_mem_lem_62]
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

theorem sum_le_lem_262 (o i : ℕ) (j : Fin n) : (IsWittSubspaceLePred124 o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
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
  have h4 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by simpa using hN.core_arithmetic_le_lem_48 (i := 1) (j := 13) (by norm_num)
  have h5 := hN.convex_measure_le_lem_26 13
  linarith

theorem card_sum_le_lem_64 {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  calc ∑ y, ∑ j, (f (y, j) : ℝ) ≤ ∑ _y : σ, M := Finset.sum_le_sum fun y _ => h y
    _ = Fintype.card σ * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem abs_sum_le_lem_226 (hN : K.CoreArithmeticNs1444) (hτ : ∀ l, τ l ≤ 1) (y : CoreArithmeticStruct12 K dep) :
    ∑ j, (IsAbsLePred194 K dep τ (y, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) < top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 y.1)
  · simp only [IsAbsLePred194, if_pos hc]
    exact combinatorics_graph_le_of_sum_lem_20 hN ((Nat.sub_le _ _).trans (combinatorics_graph_exists_lem_6 hN hτ _))
  · simp only [IsAbsLePred194, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem combinatorics_graph_prop_of_abs_sum_lem_2 (hN : K.CoreArithmeticNs1444) (hτ : ∀ l, τ l ≤ 1) :
    ∀ x : MatrixLinearNs1568 K dep, ∑ j, (absAbsDef_14 K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | .inl y => abs_sum_le_lem_226 hN hτ y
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

theorem combinatorics_graph_le_lem_22 (hN : K.CoreArithmeticNs1444) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) : (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ (K.Q : ℝ) ^ 28 :=
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := mul_le_mul_of_nonneg_right (by linarith [hN.core_arithmetic_le_lem_2252]) (by positivity)
    _ = (K.Q : ℝ) ^ 28 := by ring

theorem combinatorics_graph_prop_lem_1118 (hN : K.CoreArithmeticNs1444) (hS : WittSubspaceNs8 K dep τ) : CombinatoricsGraphNs294 K dep τ where
  combinatorics_graph_mem_of_ideal_lem_6 _ := combinatorics_graph_le_lem_156 (hS.tau _)
  top_mem l := ⟨le_max_left _ _, le_max_right _ _, combinatorics_graph_exists_lem_6 hN hS.tau l, fun h =>
    max_eq_left (combinatorics_graph_le_lem_1358 hN (by linarith [hN.IsSchemesCurvesNeZeroPred10.2.2.2.2.2]))⟩
  core_arithmetic_eq_lem_23774 _ _ _ _ hi hi' h := abs_le_lem_1496 (combinatorics_graph_exists_lem_6 hN hS.tau) hi hi' h
  prop_fld_1906 β β' i := combinatorics_graph_le_of_abs_lem_24 β β' i
  prop_fld_210 x hx := by
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hx)
    rw [hc, combinatorics_graph_eq_lem_1006 (combinatorics_graph_exists_lem_6 hN hS.tau)]
    exact congrArg (fun k => Sum.inl (x.1, k)) (Fin.ext (by dsimp only; omega))
  prop_fld_354 _ _ _ hi h := abs_le_lem_388 (combinatorics_graph_exists_lem_6 hN hS.tau) hi h
  prop_fld_2016 β i hi := abs_le_lem_1854 (combinatorics_graph_exists_lem_6 hN hS.tau) β i hi
  prop_fld_1684 β i j hi := combinatorics_graph_eq_of_abs_lem_4 (combinatorics_graph_exists_lem_6 hN hS.tau) β i j hi
  prop_fld_16 β j := combinatorics_graph_eq_lem_5420 β j
  abs_lt_lem_508 β i := combinatorics_graph_prop_lem_1162 hS β i
  kind := ⟨fun
    | _, 0, _ => rfl
    | β, i + 1, hi => by
      rw [combinatorics_graph_eq_lem_1006 (combinatorics_graph_exists_lem_6 hN hS.tau)]
      exact decide_eq_true (Nat.sub_ne_zero_of_lt hi), fun
    | (β, false) => by
      rw [convex_measure_mem_lem_62]
      rfl
    | (_, true) => rfl⟩
  inj_eq_lem_582 := inj_abs_eq_lem_10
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
    have hW : K.val_fld_6270 ≤ K.val_fld_610 := by linarith [hzs.1, hzs.2.2.2.1]
    match x with
    | .inl y =>
      refine ⟨.inr ⟨_, (Nat.sub_le _ _).trans (combinatorics_graph_exists_lem_6 hN hS.tau _), fun h => ?_, rfl⟩,
        hW.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hN.core_arithmetic_lt_lem_774.le))⟩
      rw [not_not.1 (of_decide_eq_false h)]
      exact le_max_right _ _
    | .inr (_, false) => exact ⟨.inr ⟨0, Nat.zero_le _, nofun, (by simp : K.val_fld_610 = K.val_fld_610 + (0 : ℕ) * K.L)⟩, hW⟩
    | .inr (_, true) => exact ⟨.inl ⟨rfl, rfl⟩, le_refl _⟩
  sum := by
    obtain ⟨hI, hY, h_eq_hyp_1912⟩ := card_le_lem_172 hN hS
    refine ⟨?_, ?_, fun ω => ?_⟩
    · exact (card_sum_le_lem_64 _ _ (abs_sum_le_lem_226 hN hS.tau)).trans (combinatorics_graph_le_lem_22 hN hY)
    · exact (card_sum_le_lem_64 _ _ (combinatorics_graph_prop_of_abs_sum_lem_2 hN hS.tau)).trans (combinatorics_graph_le_lem_22 hN hI)
    · exact (card_sum_le_lem_64 _ _ (combinatorics_graph_le_of_abs_sum_lem_2 hN hS.tau ω)).trans (combinatorics_graph_le_lem_22 hN h_eq_hyp_1912)

end CombinatoricsGraphNs294

theorem combinatorics_graph_eq_lem_3688 : IsCoreArithmeticEqPred424 := by
  intro _ _ _ _ _ _ _ _ hN hS
  exact CombinatoricsGraphNs294.combinatorics_graph_prop_lem_1118 hN hS

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

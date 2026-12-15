module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1826

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem convex_measure_le_lem_3416 {A B : towerBound → Prop} (h : ∀ o, A o → B o) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  exact measureReal_mono (fun o ho => h o ho)

theorem convex_measure_ne_lem_36 (A B : towerBound → Prop) : card_abs_prod_le_lem (fun o => A o ∨ B o) ≤ card_abs_prod_le_lem A + card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  rw [show {o | A o ∨ B o} = {o | A o} ∪ {o | B o} from Set.ofPred_or]
  exact measureReal_union_le _ _

theorem sum_exists_lem_184 {ι : Type} [Fintype ι] (A : ι → towerBound → Prop) :
    card_abs_prod_le_lem (fun o => ∃ i, A i o) ≤ ∑ i, card_abs_prod_le_lem (A i) := by
  unfold card_abs_prod_le_lem
  rw [show {o | ∃ i, A i o} = ⋃ i, {o | A i o} by ext; simp]
  exact measureReal_iUnion_fintype_le _

theorem card_le_of_zmod_lem_36 {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : ComplexAnalyticNs196.card_abs_prod_le_lem P ≤ (s.card : ℝ) / n := by
  classical
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

theorem convex_measure_le_of_zmod_lem_150 {q : ℕ} [NeZero q] {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) {D : ℝ} (hD : 0 ≤ D) :
    card_abs_prod_le_lem (fun o => ((X o).val : ℝ) < D ∨ (q : ℝ) - D ≤ (X o).val) ≤ 2 * (D + 1) / q := by
  classical
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set c : ℕ := ⌈D⌉₊ with hc
  have h_step_hyp_41072 : (c : ℝ) < D + 1 := Nat.ceil_lt_add_one hD
  have h_step_hyp_3686 : D ≤ c := Nat.le_ceil D
  rw [CombinatoricsGraphNs104.convex_measure_eq_lem_1192 hX (fun y => (y.val : ℝ) < D ∨ (q : ℝ) - D ≤ y.val)]
  refine le_trans (card_le_of_zmod_lem_36 (Finset.range c ∪ Finset.Ico (q - c) q) ?_) ?_
  · intro y hy
    rcases hy with hy | hy
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by exact_mod_cast hy.trans_le h_step_hyp_3686))
    · refine Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt y⟩)
      have : (q : ℝ) ≤ y.val + c := by linarith
      have : q ≤ y.val + c := by exact_mod_cast this
      omega
  · have hcard : ((Finset.range c ∪ Finset.Ico (q - c) q).card : ℝ) ≤ 2 * c := by
      have h1 := Finset.card_union_le (Finset.range c) (Finset.Ico (q - c) q)
      rw [Finset.card_range, Nat.card_Ico] at h1
      have h2 : c + (q - (q - c)) ≤ 2 * c := by omega
      exact_mod_cast h1.trans h2
    calc ((Finset.range c ∪ Finset.Ico (q - c) q).card : ℝ) / q ≤ 2 * c / q :=
          div_le_div_of_nonneg_right hcard hq.le
      _ ≤ 2 * (D + 1) / q := by gcongr

def IsAbsSumLePred24 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (b : ℤ) (X : MatrixLinearNs796 (κ := κ) Q) (k : Fin κ) (i : Fin (m + 1)) : ℤ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l), ((l : ℕ).choose i : ℤ) * b ^ ((l : ℕ) - i) *
    ((X (k, l)).val : ℤ)

theorem convex_measure_prop_of_abs_lem_4 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {K : ℝ} (hK : 0 ≤ K)
    (hF : ConvexMeasureNs1216 K Q) {b : ℤ} (hb : |b| ≤ 2) (X : MatrixLinearNs796 (κ := κ) Q) (k : Fin κ) (i : Fin (m + 1)) :
    K * |((IsAbsSumLePred24 b X k i : ℤ) : ℝ)| ≤ Q i := by
  have hb' : |(b : ℝ)| ≤ 3 := by
    have : ((|b| : ℤ) : ℝ) ≤ 2 := by exact_mod_cast hb
    rw [← Int.cast_abs]; linarith
  have habs : |((IsAbsSumLePred24 b X k i : ℤ) : ℝ)| ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
      ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l := by
    unfold IsAbsSumLePred24
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
    have core_arithmetic_eq_lem_15176 : (((X (k, l)).val : ℕ) : ℝ) ≤ Q l := by exact_mod_cast (ZMod.val_lt (X (k, l))).le
    have hp : |(b : ℝ)| ^ ((l : ℕ) - i) ≤ 3 ^ ((l : ℕ) - i) := pow_le_pow_left₀ (abs_nonneg _) hb' _
    gcongr
  calc K * |((IsAbsSumLePred24 b X k i : ℤ) : ℝ)|
      ≤ K * ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
          ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l := mul_le_mul_of_nonneg_left habs hK
    _ = ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
          ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l * K := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ ≤ Q i := hF i

theorem zmod_eq_lem_824 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] (b : ℤ) (X : MatrixLinearNs796 (κ := κ) Q)
    (k : Fin κ) (i : Fin (m + 1)) :
    combinatorics_graph_eq_lem_26 b X (k, i) = ((((X (k, i)).val : ℤ) + IsAbsSumLePred24 b X k i : ℤ) : ZMod (Q i)) := by
  simp only [combinatorics_graph_eq_lem_26, IsAbsSumLePred24]
  push_cast
  simp

theorem convex_measure_eq_lem_3444 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] (b : ℤ) (X : MatrixLinearNs796 (κ := κ) Q)
    (k : Fin κ) (i : Fin (m + 1)) (h0 : 0 ≤ ((X (k, i)).val : ℤ) + IsAbsSumLePred24 b X k i)
    (h1 : ((X (k, i)).val : ℤ) + IsAbsSumLePred24 b X k i < Q i) :
    ((combinatorics_graph_eq_lem_26 b X (k, i)).val : ℤ) = ((X (k, i)).val : ℤ) + IsAbsSumLePred24 b X k i := by
  rw [zmod_eq_lem_824, ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]

theorem convex_measure_prop_of_abs_lem_2 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {K : ℝ} (hK : 0 < K)
    (hF : ConvexMeasureNs1216 K Q) {b : ℤ} (hb : |b| ≤ 2) {B : towerBound → MatrixLinearNs796 (κ := κ) Q} (hB : MatrixLinearNs1134 B) (k : Fin κ)
    (i : Fin (m + 1)) :
    card_abs_prod_le_lem (fun o => ¬ (0 ≤ ((B o (k, i)).val : ℤ) + IsAbsSumLePred24 b (B o) k i ∧
      ((B o (k, i)).val : ℤ) + IsAbsSumLePred24 b (B o) k i < Q i)) ≤ 2 / K + 2 / Q i := by
  have hQ : (0 : ℝ) < Q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q i))
  have hBc : MatrixLinearNs1134 fun o => B o (k, i) := (convex_measure_iff_lem_316.1 hB).1 (k, i)
  have hD : 0 ≤ (Q i : ℝ) / K := div_nonneg hQ.le hK.le
  calc _ ≤ card_abs_prod_le_lem (fun o => (((B o (k, i)).val : ℕ) : ℝ) < (Q i : ℝ) / K ∨
        (Q i : ℝ) - (Q i : ℝ) / K ≤ (((B o (k, i)).val : ℕ) : ℝ)) := by
        refine convex_measure_le_lem_3416 fun o ho => ?_
        have hs := convex_measure_prop_of_abs_lem_4 hK.le hF hb (B o) k i
        have hs' : |((IsAbsSumLePred24 b (B o) k i : ℤ) : ℝ)| ≤ (Q i : ℝ) / K := by
          rw [le_div_iff₀ hK]; linarith
        have hab := abs_le.mp hs'
        by_contra hc
        push Not at hc
        apply ho
        constructor
        · have : (0 : ℝ) ≤ (((B o (k, i)).val : ℕ) : ℝ) + ((IsAbsSumLePred24 b (B o) k i : ℤ) : ℝ) := by linarith
          exact_mod_cast this
        · have : (((B o (k, i)).val : ℕ) : ℝ) + ((IsAbsSumLePred24 b (B o) k i : ℤ) : ℝ) < Q i := by linarith
          exact_mod_cast this
    _ ≤ 2 * ((Q i : ℝ) / K + 1) / Q i := convex_measure_le_of_zmod_lem_150 hBc hD
    _ = 2 / K + 2 / Q i := by field_simp

theorem convex_measure_prop_of_abs_lem_30 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {K : ℝ} (hK : 0 < K)
    (hF : ConvexMeasureNs1216 K Q) {b : ℤ} (hb : |b| ≤ 2) {B : towerBound → MatrixLinearNs796 (κ := κ) Q} (hB : MatrixLinearNs1134 B) {M : ℕ} [NeZero M]
    {τ : ℝ} {E : MatrixLinearNs1586 κ m → towerBound → ZMod M} (hE : CombinatoricsGraphNs150 τ E (fun α o => ((B o α).val : ℤ))) (k : Fin κ)
    (i : Fin (m + 1)) :
    card_abs_prod_le_lem (fun o => combinatorics_graph_eq_lem_26 (κ := κ) (Q := fun _ : Fin (m + 1) => M) b (fun β => E β o) (k, i) ≠
             matrixLinearDef_666 M (core_arithmetic_iff_lem_206 fun o => combinatorics_graph_eq_lem_26 b (B o) (k, i)) o) ≤ (m + 1) * τ + (2 / K + 2 / Q i) := by
  classical
  calc _ ≤ card_abs_prod_le_lem (fun o => (∃ l : Fin (m + 1), E (k, l) o ≠ matrixLinearDef_666 M (fun o => ((B o (k, l)).val : ℤ)) o) ∨
        ¬ (0 ≤ ((B o (k, i)).val : ℤ) + IsAbsSumLePred24 b (B o) k i ∧
          ((B o (k, i)).val : ℤ) + IsAbsSumLePred24 b (B o) k i < Q i)) := by
        refine convex_measure_le_lem_3416 fun o ho => ?_
        by_contra hc
        push Not at hc
        obtain ⟨hl, h0, h1⟩ := hc
        apply ho
        simp only [matrixLinearDef_666] at hl
        simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206]
        rw [convex_measure_eq_lem_3444 b (B o) k i h0 h1, zmod_eq_lem_824 (κ := κ) (Q := fun _ : Fin (m + 1) => M) b (fun β => E β o) k i]
        simp only [IsAbsSumLePred24]
        push_cast
        simp [hl]
    _ ≤ card_abs_prod_le_lem (fun o => ∃ l : Fin (m + 1), E (k, l) o ≠ matrixLinearDef_666 M (fun o => ((B o (k, l)).val : ℤ)) o) +
        card_abs_prod_le_lem (fun o => ¬ (0 ≤ ((B o (k, i)).val : ℤ) + IsAbsSumLePred24 b (B o) k i ∧
          ((B o (k, i)).val : ℤ) + IsAbsSumLePred24 b (B o) k i < Q i)) := convex_measure_ne_lem_36 _ _
    _ ≤ (m + 1) * τ + (2 / K + 2 / Q i) := by
        gcongr
        · refine (sum_exists_lem_184 _).trans ?_
          calc ∑ l : Fin (m + 1), card_abs_prod_le_lem (fun o => E (k, l) o ≠ matrixLinearDef_666 M (fun o => ((B o (k, l)).val : ℤ)) o)
              ≤ ∑ _l : Fin (m + 1), τ := Finset.sum_le_sum fun l _ => hE.2 (k, l)
            _ = (m + 1) * τ := by simp
        · exact convex_measure_prop_of_abs_lem_2 hK hF hb hB k i

end ArtinDedekindLSeries.ConvexMeasureNs1826

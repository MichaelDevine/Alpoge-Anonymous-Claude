module
public import Proofs.CoreArithmetic.FieldZmod370
public import Proofs.CombinatoricsGraph.FieldSumExists184

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field.CombinatoricsGraphNs976
open PlacedTensorLiouville MatrixLinearNs370 AnalyticZeroFree.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace CombinatoricsGraphNs236

theorem sum_eq_lem_1298 (b : Module.Basis D ℤ O) {q M : ℕ} (s : ℕ) (y : convexMeasureDef_696 D q) (z : convexMeasureDef_696 D M) :
    core_arithmetic_iff_lem_206 b y + (s : O) * core_arithmetic_iff_lem_206 b z = ∑ c, (((y c).val : ℤ) + s * (z c).val) • b c := by
  simp only [core_arithmetic_iff_lem_206, Finset.mul_sum, add_smul, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem sum_eq_lem_1864 (b : Module.Basis D ℤ O) {N : ℕ} [NeZero N] (n : D → ℤ)
    (h0 : ∀ c, 0 ≤ n c) (hN : ∀ c, n c < N) :
    core_arithmetic_iff_lem_206 b (zmodDef_370 b N (∑ c, n c • b c)) = ∑ c, n c • b c := by
  simp only [core_arithmetic_iff_lem_206, zmodDef_370, b.repr_sum_self]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (h0 c) (hN c)]

theorem card_abs_zmod_ne_lem {s M N₁ : ℕ} [NeZero M] (h_dvd_hyp_234 : s ∣ N₁) (hs : 0 < s) {a : ℕ} (ha : a < N₁)
    {_ : DecidablePred fun c : ZMod M => s * M ≤ a + s * c.val} :
    ((Finset.univ.filter fun c : ZMod M => s * M ≤ a + s * c.val).card : ℝ) ≤ (N₁ / s : ℕ) := by
  obtain ⟨k, rfl⟩ := h_dvd_hyp_234
  rw [Nat.mul_div_cancel_left k hs]
  have hle : (Finset.univ.filter fun c : ZMod M => s * M ≤ a + s * c.val).card ≤
      (Finset.Ico (M - k) M).card := by
    refine Finset.card_le_card_of_injOn (fun c => c.val) ?_ ?_
    · intro c hc
      have hc' : s * M ≤ a + s * c.val := (Finset.mem_filter.1 hc).2
      have hlt : c.val < M := ZMod.val_lt c
      have hMk : M < k + c.val + 1 := by
        by_contra hh
        push_neg at hh
        have h1 : s * (k + c.val + 1) ≤ s * M := Nat.mul_le_mul_left s hh
        nlinarith
      simp only [Finset.coe_Ico, Set.mem_Ico]
      omega
    · intro c _ c' _ h
      exact ZMod.val_injective M h
  rw [Nat.card_Ico] at hle
  exact_mod_cast hle.trans (by omega)

end CombinatoricsGraphNs236

open CombinatoricsGraphNs236 AnalyticZeroFree.Field.CombinatoricsGraphNs674 in
theorem card_ne_lem_44 (b : Module.Basis D ℤ O) {s N N₁ M : ℕ} [NeZero N] [NeZero N₁] [NeZero M]
    (hNM : N = s * M) (h_dvd_hyp_234 : s ∣ N₁) {X₁ : towerBound → convexMeasureDef_696 D N₁} {T : towerBound → O} {Z' : towerBound → convexMeasureDef_696 D M}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z') (hi : Indep Z' fun ω => (X₁ ω, T ω)) :
    card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 b (zmodDef_370 b N (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X₁ ω) (T ω)) + (s : O) * core_arithmetic_iff_lem_206 b (Z' ω))) ≠
      core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X₁ ω) (T ω)) + (s : O) * core_arithmetic_iff_lem_206 b (Z' ω)) ≤ Fintype.card D * (N₁ : ℝ) / N := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exact absurd (by rw [hNM, h, zero_mul]) (NeZero.ne N)
    · exact h
  have h_eq_hyp_636 : ∀ j, card_abs_prod_le_lem (fun ω => s * M ≤ (coreArithmeticDef_818 b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) ≤
      (N₁ : ℝ) / N := by
    intro j
    have hij : Indep (fun ω => Z' ω j) (fun ω => (X₁ ω, T ω)) :=
      hi.mono (fun ω ω' h => by rw [h]) (fun ω ω' h => h)
    refine (ConvexMeasureNs72.card_le_lem_1186 (convex_measure_eq_lem_5760 IsConvexMeasureExistsPred82 j) hij
      (fun coreArithmeticDef_1672 c => s * M ≤ (coreArithmeticDef_818 b coreArithmeticDef_1672.1 coreArithmeticDef_1672.2 j).val + s * c.val) (m := ((N₁ / s : ℕ) : ℝ))
      fun ω => card_abs_zmod_ne_lem h_dvd_hyp_234 hs (ZMod.val_lt (coreArithmeticDef_818 b (X₁ ω) (T ω) j))).trans
      (le_of_eq ?_)
    rw [ZMod.card, Nat.cast_div h_dvd_hyp_234 (by exact_mod_cast hs.ne'), hNM, Nat.cast_mul]
    field_simp
  calc card_abs_prod_le_lem _ ≤ card_abs_prod_le_lem (fun ω => ∃ j ∈ (Finset.univ : Finset D),
        s * M ≤ (coreArithmeticDef_818 b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) := by
        refine ConvexMeasureNs72.convex_measure_iff_lem_124 fun ω hω => ?_
        by_contra hc
        push_neg at hc
        apply hω
        rw [sum_eq_lem_1298]
        refine sum_eq_lem_1864 b _ (fun c => by positivity) fun c => ?_
        have := hc c (Finset.mem_univ c)
        rw [hNM]
        exact_mod_cast this
    _ ≤ ∑ j ∈ (Finset.univ : Finset D),
        card_abs_prod_le_lem (fun ω => s * M ≤ (coreArithmeticDef_818 b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) := sum_exists_lem_184 _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset D), ((N₁ : ℝ) / N) := Finset.sum_le_sum fun j _ => h_eq_hyp_636 j
    _ = Fintype.card D * (N₁ : ℝ) / N := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end AnalyticZeroFree.Field.CombinatoricsGraphNs976

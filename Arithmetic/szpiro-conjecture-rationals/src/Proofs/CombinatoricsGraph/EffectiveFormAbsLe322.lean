import Proofs.CoreArithmetic.EffectiveFormNext
import Proofs.CoreArithmetic.EAbsLe2044

namespace Arithmetic2.V.EffectiveForm
open Arithmetic2.E Arithmetic2.E.CoreArithmeticNs3956 AbcStatement

theorem abs_le_lem_322 (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (n + b) := by
  induction n with
  | zero => simpa using (lt_ack_right _ _).le
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right m ih

theorem combinatorics_graph_le_lem_2290 {m : ℕ} (hm : 3 ≤ m) (x : ℕ) : 8 * 2 ^ x ≤ ack m x + 3 := by
  have h := ack_mono_left x hm
  have h₀ : 0 < 2 ^ x := Nat.two_pow_pos x
  simp only [ack_three, pow_add] at h
  omega

theorem combinatorics_graph_le_lem_828 {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (b : ℕ) :
    jump G b ≤ (ack (m + 1))^[5] b := by
  have iter : ∀ n, G^[n] b ≤ ack (m + 1) (5 * n + b) := fun n => by
    refine le_trans (((ack_mono_right m).iterate 5).le_iterate_of_le hG n b) ?_
    rw [← Function.iterate_mul]
    exact abs_le_lem_322 m _ b
  have mono := ack_mono_right (m + 1)
  have h₁ : b + 6 ≤ ack (m + 1) b := by have := add_add_one_le_ack (m + 1) b; omega
  have h₂ : 5 * 99 + b ≤ ack (m + 1) (ack (m + 1) b) := by
    have h₃ := combinatorics_graph_le_lem_2290 (m := m + 1) (by omega) (b + 6)
    have h₄ : b < 2 ^ b := Nat.lt_two_pow_self
    have h₅ := mono h₁
    rw [pow_add] at h₃
    omega
  have h₆ := (iter 99).trans (mono h₂)
  have h₇ : b ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) b)) :=
    le_trans (by omega) (lt_ack_right (m + 1) (ack (m + 1) (ack (m + 1) b))).le
  refine (iter _).trans (mono ?_)
  change _ ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) (ack (m + 1) b)))
  generalize ack (m + 1) (ack (m + 1) (ack (m + 1) b)) = M at h₆ h₇ ⊢
  have h₈ := combinatorics_graph_le_lem_2290 (m := m + 1) (by omega) M
  have h₉ : M < 2 ^ M := Nat.lt_two_pow_self
  omega

theorem abs_le_lem_224 {G : ℕ → ℕ} (hG : ∀ b, G b ≤ (ack 4)^[5] b) (i b : ℕ) : jump^[i] G b ≤ (ack (4 + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact combinatorics_graph_le_lem_828 (by omega) ih b

theorem abs_le_lem_2360 (h y : ℕ) : tower h y ≤ ack 4 (h + y) := by
  refine le_trans ?_ (abs_le_lem_322 3 h y)
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply', tower]
    have h₁ := combinatorics_graph_le_lem_2290 le_rfl (tower h y)
    have h₂ := ack_mono_right 3 ih
    have h₃ := Nat.two_pow_pos (tower h y)
    omega

theorem combinatorics_graph_le_lem_800 (k : ℕ) : Below 6 (k + 20) 170 (baseBound constantZero blockSize k) := by
  have hy : 20 ≤ k + 20 := by omega
  have small : ∀ {h j : ℕ}, j ≤ k + 2 → Below h (k + 20) 0 j := fun hj =>
    core_arithmetic_le_lem_2822 (le_trans (by omega) (Nat.lt_two_pow_self (n := k + 20 + 0)).le)
  have term : ∀ j ∈ Finset.range (k + 1), (constantZero (blockSize j) + 1) * (blockSize j + 1) ≤ 2 ^ 2 ^ tower 6 (k + 20 + 164) := by
    intro j hj
    have hs : Below 0 (k + 20) 30 (blockSize j) := core_arithmetic_eq_lem_10482 hy (small (by have := Finset.mem_range.1 hj; omega))
    have hB := (core_arithmetic_eq_lem_11924 (le_add_right hy) hs.core_arithmetic_prop_lem_1400).core_arithmetic_le_lem_3624
    exact ((hB.add (small (by omega))).mul (hs.up.up.up.up.up.up.add (small (by omega)))).mono (by decide)
  have hsum := Finset.sum_le_card_nsmul _ _ _ term
  rw [Finset.card_range, smul_eq_mul] at hsum
  have mvpoly_poly_tot_deg_le_lem_206 : Below 6 (k + 20) _ _ := ((small (by omega : k + 1 ≤ k + 2)).mul
    (show Below 6 (k + 20) 164 (2 ^ 2 ^ tower 6 (k + 20 + 164)) from le_rfl)).core_arithmetic_le_lem_78 hsum
  exact ((((small le_rfl).core_arithmetic_eq_lem_310 (small (h := 5) le_rfl))).add mvpoly_poly_tot_deg_le_lem_206).mono (by decide)

theorem combinatorics_graph_le_lem_394 (k : ℕ) : baseBound constantZero blockSize k ≤ (ack 4)^[5] k := by
  refine le_trans (combinatorics_graph_le_lem_800 k) (le_trans (abs_le_lem_2360 8 (k + 20 + 170)) ?_)
  rw [Function.iterate_succ_apply']
  refine ack_mono_right 4 ?_
  have h₁ : k + 5 ≤ ack 4 k := by have := add_add_one_le_ack 4 k; omega
  have h₂ := combinatorics_graph_le_lem_2290 (m := 4) (by omega) (k + 5)
  have h₃ : k < 2 ^ k := Nat.lt_two_pow_self
  have h₄ := ack_mono_right 4 h₁
  have h₅ := lt_ack_right 4 (ack 4 (ack 4 k))
  have h₆ := lt_ack_right 4 (ack 4 (ack 4 (ack 4 k)))
  rw [pow_add] at h₂
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  omega

theorem combinatorics_graph_le_lem_2446 (g : ℕ) : vojtaBound constantZero blockSize g ≤ ack 12 (g + 5) := by
  rw [Nat.add_comm]
  exact (abs_le_lem_224 combinatorics_graph_le_lem_394 7 g).trans (abs_le_lem_322 11 5 g)

theorem combinatorics_graph_prop_lem_578 (base : CoreArithmeticNs2410) (next : IsWittSubspaceEqPred1272) (size : IsWittSubspaceEqPred966) (gate : IsWittSubspaceEqPred24) (step : IsWittSubspaceEqPred1566)
    (core_arithmetic_eq_lem_18102 : IsWittSubspaceEqPred1380) (core_arithmetic_eq_lem_2052 : IsWittSubspaceEqPred592) {B blockSize : ℕ → ℕ} (abelian_heights_prop_lem_146 : IsCardLePred14 B) (pass : IsCardLePred122 blockSize) :
    CoreArithmeticNs3494 (vojtaBound B blockSize) PolynomialRingsNs2120 := by
  obtain ⟨h₀, hc⟩ := base B blockSize abelian_heights_prop_lem_146 pass
  unfold vojtaBound
  generalize baseBound B blockSize = G at h₀ hc
  have mid : ∀ i j, CoreArithmeticNs78 j (jump^[i] G) (jump^[j + i] G) := fun i j =>
    ⟨h₀.abs_le_lem_2052 i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : IsMvpolyPolyCardLePred14 (jump^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : IsCardExistsPred100 (jump^[4] G) := next _ _ (CoreArithmeticNs78.lift (i := 0) ⟨h₀, h₀.core_arithmetic_le_lem_2706 1 3⟩)
  exact fun _ hG => core_arithmetic_eq_lem_2052 _ _ ⟨h₀.abs_le_lem_2052 6, fun b => ((mid 6 1).2 b).trans (hG b)⟩
    (fun _ h => size _ _ ⟨h₀, fun b => (h₀.core_arithmetic_le_lem_2706 3 3 b).trans (h b)⟩)
    fun _ h => core_arithmetic_eq_lem_18102 _ _ ⟨h₀.abs_le_lem_2052 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

end Arithmetic2.V.EffectiveForm

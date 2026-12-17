import Proofs.Calculus.TracePrimeDeriv
import Proofs.General.ExpLe

namespace aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.E aux_sym_5167.E.AuxNs6786 aux_sym_4157

theorem aux_le_lem_1409 (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (n + b) := by
  induction n with
  | zero => simpa using (lt_ack_right _ _).le
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right m ih

theorem aux_le_lem_7772 {m : ℕ} (hm : 3 ≤ m) (x : ℕ) : 8 * 2 ^ x ≤ ack m x + 3 := by
  have h := ack_mono_left x hm
  have h₀ : 0 < 2 ^ x := Nat.two_pow_pos x
  simp only [ack_three, pow_add] at h
  omega

theorem aux_le_lem_2857 {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (b : ℕ) :
    aux_sym_1727 G b ≤ (ack (m + 1))^[5] b := by
  have iter : ∀ n, G^[n] b ≤ ack (m + 1) (5 * n + b) := fun n => by
    refine le_trans (((ack_mono_right m).iterate 5).le_iterate_of_le hG n b) ?_
    rw [← Function.iterate_mul]
    exact aux_le_lem_1409 m _ b
  have mono := ack_mono_right (m + 1)
  have h₁ : b + 6 ≤ ack (m + 1) b := by have := add_add_one_le_ack (m + 1) b; omega
  have h₂ : 5 * 99 + b ≤ ack (m + 1) (ack (m + 1) b) := by
    have h₃ := aux_le_lem_7772 (m := m + 1) (by omega) (b + 6)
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
  have h₈ := aux_le_lem_7772 (m := m + 1) (by omega) M
  have h₉ : M < 2 ^ M := Nat.lt_two_pow_self
  omega

theorem aux_le_lem_872 {G : ℕ → ℕ} (hG : ∀ b, G b ≤ (ack 4)^[5] b) (i b : ℕ) : aux_sym_1727^[i] G b ≤ (ack (4 + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact aux_le_lem_2857 (by omega) ih b

theorem aux_le_lem_10278 (h y : ℕ) : aux_sym_8097 h y ≤ ack 4 (h + y) := by
  refine le_trans ?_ (aux_le_lem_1409 3 h y)
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply', aux_sym_8097]
    have h₁ := aux_le_lem_7772 le_rfl (aux_sym_8097 h y)
    have h₂ := ack_mono_right 3 ih
    have h₃ := Nat.two_pow_pos (aux_sym_8097 h y)
    omega

theorem aux_lem_8797 (k : ℕ) : AuxNs1162 6 (k + 20) 170 (finsetSumDef_54 aux_sym_9577 aux_sym_10515 k) := by
  have hy : 20 ≤ k + 20 := by omega
  have small : ∀ {h j : ℕ}, j ≤ k + 2 → AuxNs1162 h (k + 20) 0 j := fun hj =>
    aux_lem_13695 (le_trans (by omega) (Nat.lt_two_pow_self (n := k + 20 + 0)).le)
  have term : ∀ j ∈ Finset.range (k + 1), (aux_sym_9577 (aux_sym_10515 j) + 1) * (aux_sym_10515 j + 1) ≤ 2 ^ 2 ^ aux_sym_8097 6 (k + 20 + 164) := by
    intro j hj
    have hs : AuxNs1162 0 (k + 20) 30 (aux_sym_10515 j) := aux_lem_13562 hy (small (by have := Finset.mem_range.1 hj; omega))
    have hB := (aux_lem_15451 (le_add_right hy) hs.aux_sym_4025).aux_lem_17334
    exact ((hB.add (small (by omega))).mul (hs.up.up.up.up.up.up.add (small (by omega)))).mono (by decide)
  have hsum := Finset.sum_le_card_nsmul _ _ _ term
  rw [Finset.card_range, smul_eq_mul] at hsum
  have aux_sym_8200 : AuxNs1162 6 (k + 20) _ _ := ((small (by omega : k + 1 ≤ k + 2)).mul
    (show AuxNs1162 6 (k + 20) 164 (2 ^ 2 ^ aux_sym_8097 6 (k + 20 + 164)) from le_rfl)).aux_sym_224 hsum
  exact ((((small le_rfl).aux_lem_612 (small (h := 5) le_rfl))).add aux_sym_8200).mono (by decide)

theorem aux_le_lem_1323 (k : ℕ) : finsetSumDef_54 aux_sym_9577 aux_sym_10515 k ≤ (ack 4)^[5] k := by
  refine le_trans (aux_lem_8797 k) (le_trans (aux_le_lem_10278 8 (k + 20 + 170)) ?_)
  rw [Function.iterate_succ_apply']
  refine ack_mono_right 4 ?_
  have h₁ : k + 5 ≤ ack 4 k := by have := add_add_one_le_ack 4 k; omega
  have h₂ := aux_le_lem_7772 (m := 4) (by omega) (k + 5)
  have h₃ : k < 2 ^ k := Nat.lt_two_pow_self
  have h₄ := ack_mono_right 4 h₁
  have h₅ := lt_ack_right 4 (ack 4 (ack 4 k))
  have h₆ := lt_ack_right 4 (ack 4 (ack 4 (ack 4 k)))
  rw [pow_add] at h₂
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  omega

theorem aux_le_lem_8476 (g : ℕ) : auxDef_3659 aux_sym_9577 aux_sym_10515 g ≤ ack 12 (g + 5) := by
  rw [Nat.add_comm]
  exact (aux_le_lem_872 aux_le_lem_1323 7 g).trans (aux_le_lem_1409 11 5 g)

theorem aux_lem_12715 (base : AuxNs4113) (next : auxDef_11361) (size : auxDef_8560) (gate : auxDef_499) (step : auxDef_13895)
    (aux_sym_7831 : auxDef_12397) (aux_sym_1114 : auxDef_4969) {B aux_sym_10515 : ℕ → ℕ} (aux_sym_2185 : cardDef_25 B) (pass : cardDef_132 aux_sym_10515) :
    AuxNs5983 (auxDef_3659 B aux_sym_10515) AuxNs6293 := by
  obtain ⟨h₀, hc⟩ := base B aux_sym_10515 aux_sym_2185 pass
  unfold auxDef_3659
  generalize finsetSumDef_54 B aux_sym_10515 = G at h₀ hc
  have mid : ∀ i j, AuxNs156 j (aux_sym_1727^[i] G) (aux_sym_1727^[j + i] G) := fun i j =>
    ⟨h₀.aux_sym_9103 i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : numberFieldMvpolyCardDef_4 (aux_sym_1727^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : numberFieldDef_146 (aux_sym_1727^[4] G) := next _ _ (AuxNs156.lift (i := 0) ⟨h₀, h₀.aux_sym_4452 1 3⟩)
  exact fun _ hG => aux_sym_1114 _ _ ⟨h₀.aux_sym_9103 6, fun b => ((mid 6 1).2 b).trans (hG b)⟩
    (fun _ h => size _ _ ⟨h₀, fun b => (h₀.aux_sym_4452 3 3 b).trans (h b)⟩)
    fun _ h => aux_sym_7831 _ _ ⟨h₀.aux_sym_9103 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

end aux_sym_5167.V.aux_sym_7037

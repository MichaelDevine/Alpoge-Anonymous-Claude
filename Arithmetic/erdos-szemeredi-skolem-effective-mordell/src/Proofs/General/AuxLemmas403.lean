import Proofs.NumberField.NumberFieldFinset
import Proofs.Computability.ComputableFinsetSumLe2
import Proofs.General.AuxLemmas117
import Proofs.MvPolynomial.MvpolyMatrixFinset
import Proofs.NumberField.NumberFieldMvpolyFinrankLe16
import Proofs.NumberField.NumberFieldPlaceMatrixNeZero3
import Proofs.MvPolynomial.MvpolyFinsetCard12
import Proofs.NumberField.NumberFieldMvpolyMatrix5
import Proofs.General.AuxLemmas70
import Proofs.MvPolynomial.Mvpoly25

namespace aux_sym_5167.AuxNs2305.AuxNs2522
open aux_sym_5167.aux_sym_6953 aux_sym_5167.aux_sym_6953.AuxNs6656 aux_sym_5167.aux_sym_6953.AuxNs5683 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.AuxNs2305.AuxNs6858 aux_sym_5167.AuxNs2305.AuxNs3864 AuxNs4304

theorem aux_lem_30166 {e e' : ℕ → ℕ} (h : numberFieldPlaceMvpolyDef_14 e e) (le : ∀ g, e g ≤ e' g) : numberFieldPlaceMvpolyDef_14 e' e' :=
  fun g σ ν _ _ _ _ ρ h₁ h₂ F _ _ h₃ x v h₄ => (h g σ ν ρ h₁ h₂ F h₃ x v h₄).imp
    (fun ⟨H, h₀, hB, hH⟩ => ⟨H, h₀, ⟨hB.1.trans (le g), hB.2.trans (Nat.pow_le_pow_right two_pos (le g))⟩, hH⟩)
    fun k a b ha hb => (k a b ha hb).trans (add_le_add le_rfl (Nat.cast_le.2 (le g)))

theorem aux_le_lem_9721 {K : ℕ → ℕ} (h : aux_sym_8606 K) (g : ℕ) : V.AuxNs1303.auxDef_9291 g ≤ K^[99 ^ 1] g :=
  have a : 10 ^ 8 * (g + 1) ^ 3 ≤ K^[5] g := h.aux_sym_351 (h.up ((by norm_num : 10 ^ 8 ≤ 10 ^ 9).trans (h.aux_le_lem_152 g))
    (by omega)) (h.aux_sym_32 (h.aux_sym_266 (h.aux_sym_582 2 g) (aux_le_lem_6237 h (by omega) le_rfl))
      (aux_le_lem_6237 h (by omega) (by omega)))
  h.up (h.aux_sym_1341 (h.aux_sym_1341 (h.aux_sym_1341 (h.aux_sym_1341 (h.aux_sym_1341 a))))) (by omega)

theorem aux_lem_3217 {K : ℕ → ℕ} (h : aux_sym_8606 K) : AuxNs5983 (aux_sym_1727 K) auxDef_1798 := fun G hG =>
  have L : ∀ i, Lift K^[99 ^ i] K^[99 ^ (i + 1)] := fun i => h.aux_sym_1034 i fun _ => le_rfl
  AuxNs105.AuxNs2938.AuxNs3168.aux_lem_7040 AuxNs105.AuxNs2938.AuxNs3168.aux_lem_15769 V.AuxNs417.aux_lem_15452 _ _
    (h.aux_sym_1034 2 fun b => (h.aux_sym_1554 (by norm_num) b).trans (hG b))
    (aux_sym_340.aux_lem_23333 _ _ (L 1) (aux_lem_5177 _ _ (L 0)) (aux_lem_30166 V.AuxNs1303.aux_lem_10243.1 (aux_le_lem_9721 h)))
    (aux_sym_8946.aux_lem_15168 _ _ (L 1)) (aux_sym_8946.aux_lem_2020 _ _ (L 1))

theorem aux_le_lem_4464 {m : ℕ} (hm : 4 ≤ m) (t : ℕ) : ack m (t + 5) ≤ (ack (m + 1))^[5] t :=
  have h := aux_lem_22480 hm
  aux_le_lem_10349 hm (aux_lem_2614 h (fun t => Function.id_le_iterate_of_id_le (fun s => (lt_ack_right m s).le) 4 (ack m t))
    (h.aux_sym_266 (h.aux_sym_582 2 t) (aux_le_lem_6237 h (by omega) le_rfl))) (by omega)

theorem aux_lem_25671 : AuxNs4698 (ack 13)^[5] := by
  have h := aux_lem_22480 (show 4 ≤ 12 by omega)
  have aux_sym_4185 : ∀ {F : ℕ → ℕ} {m : ℕ} (b : ℕ), m ≤ 12 → (∀ t, F t ≤ (ack m)^[5] t) → auxDef_8520 (ack 12)^[5] b 4 F :=
    fun b hm hF _ _ hx => h.up (aux_lem_2614 h (fun t => (hF t).trans (aux_le_lem_8036 hm 5 t)) hx) (by omega)
  have le : ∀ {t b : ℕ}, t ≤ b → t ≤ ((ack 12)^[5])^[0] b := id
  refine ⟨aux_lem_22480 (by omega), fun G hG => aux_lem_3217 h G fun b =>
    (aux_le_lem_2857 (by omega) (fun _ => le_rfl) b).trans
      (hG b), fun b => (aux_le_lem_3453 b).trans (aux_le_lem_8036 (by omega) 5 b), fun i j k => ?_, fun g n M => ?_,
    fun i j k => ?_⟩
  · exact aux_le_lem_10349 (by omega) (aux_le_lem_1336 h (aux_sym_4185 _ (by omega) aux_le_lem_2231)
      (aux_sym_4185 _ (by omega) aux_le_lem_3453)
      (aux_sym_4185 _ (by omega) (aux_le_lem_2857 (m := 11) (by omega) (aux_le_lem_2857 (by omega) aux_le_lem_3453)))
      (aux_sym_4185 _ (by omega) aux_le_lem_3453) (le (by omega)) (le (by omega)) (le (by omega))) (by omega)
  · exact aux_le_lem_10349 (by omega) (aux_le_lem_3003 h (n := 2 + 1) (h.up (le (by omega)) (by omega))
      (h.up (le (by omega)) (by omega))
      (h.aux_sym_266 (h.up (le (by omega)) (by omega)) (aux_le_lem_6237 h (by omega) le_rfl))) (by omega)
  · exact aux_le_lem_10349 (by omega) (aux_le_lem_7482 h (fun _ _ _ hx hy => h.up (aux_le_lem_512 h hx hy) (by omega))
      (le (by omega))) (by omega)

theorem aux_le_lem_1343 {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (i b : ℕ) :
    aux_sym_1727^[i] G b ≤ (ack (m + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih => rw [Function.iterate_succ_apply']; exact aux_le_lem_2857 (m := m + i) (by omega) ih b

theorem aux_lem_8039 (S : AuxNs6656.AuxNs5867) {M₃ : ℕ → ℕ → ℕ}
    (hA : auxDef_125 M₃) : numberFieldMatrixFinrankDef_2 (auxDef_3827 M₃) fun g n M d => ack 23 (g + n + M + d + 5) := fun g n => by
  have h := aux_lem_2249 aux_lem_25671 S hA g n
  refine ⟨h.1, fun M hM hd τ hτ L _ _ i y hy => (h.2 M hM hd τ hτ L i y hy).trans (add_le_add le_rfl (Nat.cast_le.2 ?_))⟩
  beta_reduce
  rw [Nat.add_comm _ 5]
  exact (aux_le_lem_1343 (m := 16) (by omega) (aux_le_lem_1343 (m := 13) (by omega) (fun _ => le_rfl) 3) 6 _).trans
    (aux_le_lem_1409 22 5 _)

theorem aux_le_lem_2028 {H : ℕ → ℕ} (h : aux_sym_8606 H) {M₃ : ℕ → ℕ → ℕ} (hM : ∀ g n, M₃ g n ≤ H (g + n)) (g n : ℕ) :
    auxDef_3827 M₃ g n ≤ H^[2000] (g + n) := by
  have m : ∀ {k x y : ℕ}, x ≤ H^[k] (g + n) → y ≤ H^[k] (g + n) → M₃ x y ≤ H^[k + 1 + 1] (g + n) := fun hx hy =>
    (hM _ _).trans (h.aux_le_lem_6 (h.aux_sym_266 hx hy))
  have hg : max g 2 ≤ H^[2] (g + n) := max_le (h.up (i := 0) (Nat.le_add_right g n) (by omega))
    (aux_le_lem_6237 h (by omega) le_rfl)
  have hn : n ≤ H^[0] (g + n) := Nat.le_add_left n g
  unfold auxDef_3827 AuxNs6656.aux_decl_928 auxDef_5529 aux_sym_2476
  generalize max g 2 = k at hg
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply m
    | apply aux_le_lem_7755 h | apply aux_le_lem_2656 h | apply h.aux_sym_266 | apply h.aux_sym_351 | apply h.aux_sym_32

theorem aux_le_lem_274 {M₃ : ℕ → ℕ → ℕ} (hM : ∀ g n, M₃ g n ≤ ack 6 (g + n + 5)) (g n : ℕ) :
    auxDef_3827 M₃ g n ≤ ack 9 (g + n + 5) := by
  rw [Nat.add_comm _ 5]
  exact (aux_le_lem_10349 (m := 7) (by omega) (aux_le_lem_2028 (aux_lem_22480 (by omega))
    (fun g n => (hM g n).trans (aux_le_lem_4464 (m := 6) (by omega) _)) g n) (by omega)).trans (aux_le_lem_1409 8 5 _)

end aux_sym_5167.AuxNs2305.AuxNs2522

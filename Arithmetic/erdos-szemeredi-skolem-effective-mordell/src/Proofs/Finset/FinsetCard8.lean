module

public import Proofs.Finset.FinsetCardOption37
public import Proofs.Finset.FinsetCardProdLe
public import Proofs.Finset.FinsetCardSumLe7
import Proofs.Finset.FinsetCardOptionLe5
import Proofs.Finset.FinsetCardLe5

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def aux_sym_9877 (x C K v w : ℕ) : AuxNs6451 := ⟨3, C * K * v * aux_sym_6360 w, C * K * v * aux_sym_6360 w, 0, x * v⟩

def aux_sym_2901 (x c c₂ C : ℕ) : Prop := ∀ (V : Val) (aux_sym_2504 : Frame) (T h i₀ i₁ v₀ K n : ℕ), auxDef_835 V aux_sym_2504 x C T h i₀ i₁ v₀ K n →
  ∀ (i W W' N k τ w : ℕ) (p : AuxNs6451), i₀ ≤ i → i + 3 ≤ i₁ → N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + 1) ≤ w → n ∣ w →
    48 * n ≤ w → 2 ^ (T / 2 + C) ≤ W → C * (W * N) ≤ 2 ^ T → T ≤ N * w → v₀ ≤ W * N * w → c * W ≤ c₂ * W' →
    aux_sym_207 aux_sym_2504 T h (i + 3) p W' (c₂ * N) (τ + C) w → aux_sym_207 aux_sym_2504 T h i (aux_sym_9877 x C K (W * N * w) w + p) W N τ (x * w)

private lemma aux_eq_lem_3155 (a b c : ℕ) : a + (b + c) = a + c + b := by omega

theorem aux_sym_50 (e : ℕ) : ∃ x c c₂ C : ℕ, 2 ≤ c ∧ c ^ e ≤ x ∧ 2 ≤ c₂ ∧ c₂ ^ 2 ≤ 2 ^ C ∧ x ≤ C ∧ aux_sym_2901 x c c₂ C := by
  obtain ⟨l, aux_sym_7933, aux_sym_4525⟩ := AuxNs57.card_le_lem_287
  obtain ⟨x, j, hj, hx⟩ := AuxNs57.aux_le_lem_10567 e l
  obtain ⟨C₁, tr⟩ := @transfer Val.aux_sym_209 (x + 1) (2 * (x + 2)) (by omega)
  obtain ⟨C₂, ins⟩ := @aux_le_lem_1430 Val.aux_sym_209 x C₁
  obtain ⟨E, hE⟩ : ∃ E, C₂ + 1 = E := ⟨_, rfl⟩
  obtain ⟨C, c1, c2, aux_sym_10146⟩ : ∃ C, (l * (j + 1) * 2 ^ j * 64) ^ 2 ≤ C ∧ 8 * (x + 2) + j + E ≤ C ∧
      400000 * (E + 2) + E * (2 * (1000 * (x + 1 + 2) ^ 2) + 6) + 5 * (l * 8 ^ j * 64) ≤ C :=
    ⟨_, le_max_left _ _, by rw [← max_le_iff]; exact le_max_right _ _⟩
  have p1 : 0 < l ^ 2 * (j + 1) ^ 5 := by positivity
  have p2 : 0 < l * (j + 1) * 2 ^ j := by positivity
  refine ⟨x, _, l * (j + 1) * 2 ^ j * 64, C, by rw [mul_assoc]; omega, hx, by omega, c1.trans Nat.lt_two_pow_self.le,
    by omega, ?_⟩
  rintro V aux_sym_2504 T h i₀ i₁ v₀ K n ⟨hF, hΔ, hT, -, -, hK, C₀, C₀', β, φ, ⟨-, hφ⟩, aux_sym_10975, e1, e2, aux_sym_7858, aux_sym_755⟩ i W W' N k τ w p
    i0 aux_sym_7635 hN hk hw aux_sym_9502 h_step_41375 hW h_step_31419 h_step_33833 aux_sym_6589 hc pb Q J AuxStruct224 Kv _ _ _ _ hQ aux_sym_5952 h_step_12115 h_step_15930
  have h_step_20001 : E ≤ C := by omega
  have h_step_53491 : E * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ h_step_20001).trans hw
  have aux_sym_3055 : τ + C₂ + 1 ≤ w := by
    rw [← hE, add_mul, mul_add] at h_step_53491; omega
  have aux_sym_2416 : k + 6 ≤ w := le_trans (by omega) ((Nat.mul_le_mul_right _ (show 6 ≤ C by omega)).trans hw)
  have aux_sym_10678 : 1 ≤ N := Nat.pos_of_ne_zero fun o => by rw [o] at h_step_33833; omega
  have h_step_41414 : C ≤ W := (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))).trans hW
  have h_step_54597 : W ≤ 2 ^ T :=
    (Nat.le_mul_of_pos_right _ aux_sym_10678).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans h_step_31419)
  have h_step_20556 : T / 2 + C ≤ T := (Nat.pow_le_pow_iff_right one_lt_two).1 (hW.trans h_step_54597)
  have h_step_41961 : C ≤ 2 ^ T * W * N :=
    h_step_41414.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ aux_sym_10678))
  have hv' : v₀ * 2 ^ T ≤ 2 ^ T * W * N * w := (Nat.mul_le_mul_right _ aux_sym_6589).trans_eq (by ring)
  have ws : w ≤ K * w * aux_sym_6360 w :=
    (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ (by unfold aux_sym_6360; positivity))
  have aux_sym_1413 := fun i' x' a b c => hφ V aux_sym_2504.D i' w x' (aux_sym_10975 i' a b) aux_sym_755 aux_sym_9502 h_step_41375 c
  have HI := ins V aux_sym_2504.D i _ w _ (AuxNs57.aux_lem_29913 (aux_lem_8234 (aux_sym_1413 i x i0 (by omega) (by omega)) ws)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))) fun x' a =>
      tr V aux_sym_2504.D (i + 1) _ x' w _ a (aux_lem_1345 (aux_sym_1413 (i + 1) x' (by omega) (by omega) a) a ws)
  have aux_sym_1605 := AuxNs57.aux_lem_12239 (K := K) (by omega) (show 1 ≤ w by omega) h_step_41961
    (e1.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hv')) e2 aux_sym_7858
  have step := AuxNs57.aux_decl_615 HI (hF.aux_sym_60 i0 (by omega) aux_sym_7635) Q J AuxStruct224 hQ aux_sym_5952 hN h_step_12115 hk (by omega) (by omega) h_step_53491
    (le_trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ h_step_20001) h_step_31419)
    (AuxNs57.aux_lem_10133 aux_sym_1605 (by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ h_step_20001)) (Nat.mul_div_le _ _)
    (hΔ.trans hv') le_rfl fun J' _ hJ' => aux_sym_4525 Q J' hQ (hJ'.trans (Nat.mul_le_mul_right _ hj)) hN
      ((Nat.pow_le_pow_right two_pos (by omega)).trans hW) h_step_54597 (by omega) h_step_33833 aux_sym_3055 aux_sym_2416 (by omega) hc pb
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := AuxNs57.aux_lem_13769 (U := C * K * (W * N * w) * aux_sym_6360 w) aux_sym_10146 (by omega) ws
    (AuxNs57.aux_le_lem_4 (by omega) hW (by omega) h_step_33833) (by ring)
  refine AuxNs57.aux_sym_2596 (AuxNs57.of_card_lem_79 (by simpa using h_step_15930) step) rfl ?_ ?_ le_rfl (Nat.add_le_add_right ?_ _)
  · exact le_trans (le_of_eq (aux_eq_lem_3155 ..)) (Nat.add_le_add_right aux_sym_8407 p.cm)
  · exact le_trans (le_of_eq (aux_eq_lem_3155 ..)) (Nat.add_le_add_right aux_sym_6691 p.s)
  · exact le_of_eq (show W * (N * (x * w)) = x * (W * N * w) by ring)

end
end aux_sym_4249.AuxNs385

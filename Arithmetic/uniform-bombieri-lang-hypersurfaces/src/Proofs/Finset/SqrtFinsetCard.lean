module

public import Proofs.Norm.NormFinsetCard4
public import Proofs.Finset.FinsetCardSumLe5
import Proofs.Norm.NormFinsetCardLe2
import Proofs.Finrank.FinrankZmodLogEq
import Proofs.Finrank.FinrankZmodFinsetEq
import Proofs.Finset.FinsetCardDefs

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D''] {hyp : AuxNs3363 → AuxNs841 → ℕ → Prop}

lemma aux_sym_8306.aux_sym_169 : aux_sym_8306 hyp D D 0 1 1 := aux_iff_lem_176.2 fun c => ⟨c + 1, 0, AuxNs2832.aux_sym_169 c⟩

lemma aux_sym_8306.trans {e e' l l' w w'} (h : aux_sym_8306 hyp D D' e l w) (h' : aux_sym_8306 hyp D' D'' e' l' w') (h_step_17229 : 0 ≤ l) (hl : 0 ≤ l')
    (hw0 : 0 < w) (hw : w ≤ 1) : aux_sym_8306 hyp D D'' (e + e') (l' * l) (w' * w) := by
  refine aux_iff_lem_176.2 fun c => ?_
  obtain ⟨a, f, first⟩ := aux_iff_lem_176.1 h c
  obtain ⟨b, g, second⟩ := aux_iff_lem_176.1 h' a
  obtain ⟨m, t, hc⟩ := aux_exists_lem_570 h_step_17229 hl hw0 a b
  exact ⟨t, g + f, first.trans second hc h_step_17229 hw0.le hw⟩

theorem aux_lem_21729 (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) : aux_sym_8306 hyp D (Σ _ : D, Fin r) 0 2 1 :=
  aux_iff_lem_176.2 fun c => (aux_exists_lem_360 D hr c).imp fun t h => ⟨0, h⟩

theorem aux_decl_657 (hh : ∀ 𝓕 p j, hyp 𝓕 p j → aux_sym_7695 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) :
    ∃ (D' : Type) (_ : Fintype D'), 0 < card D' ∧ 40960 * card D' ≤ (40960 * card D) ^ 5 ∧
    aux_sym_8306 hyp D D' 1 (1 - (40960 : ℝ)⁻¹) (1 / 2) := by
  obtain ⟨σ, pos, size, move⟩ := card_le_lem_172 hh D hD
  exact ⟨aux_sym_6401 D (Fin σ), inferInstance, pos, size, aux_iff_lem_176.2 move⟩

theorem aux_decl_975 (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁] [Nonempty G]
    {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ zmodDef k) {f₁ : G₁ → Equiv.Perm (zmodDef k)}
    {fl : G → Equiv.Perm (zmodDef k)} (hh : ∀ 𝓕 p j, hyp 𝓕 p j → aux_sym_7051 𝓕 p j fl β ld)
    (hR : aux_sym_995 f₁ (card G) β (ld + 1) lam) : aux_sym_8306 hyp D (aux_sym_6662 G₁ G) 1 (192 * lam + 24) 1 :=
  aux_iff_lem_176.2 (exists_of_card_lem_3 D hk port hh hR)

lemma aux_sym_9828 {e l w} (h : aux_sym_8306 hyp D D e l w) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2) : ∃ c f, AuxNs4126 hyp D c f e := by
  obtain ⟨c, f, move⟩ := aux_iff_lem_176.1 h 0
  obtain ⟨C, hC⟩ := move.aux_sym_9828 hl hw
  exact ⟨C, f, hC⟩

private lemma card_le_lem_370 (hh : ∀ 𝓕 p j, hyp 𝓕 p j → aux_sym_7695 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) (j : ℕ) :
    ∃ (D' : Type) (_ : Fintype D'), 0 < card D' ∧ 40960 * card D' ≤ (40960 * card D) ^ 5 ^ j ∧
      aux_sym_8306 hyp D D' j ((1 - (40960 : ℝ)⁻¹) ^ j) ((1 / 2) ^ j) := by
  induction j with
  | zero => exact ⟨D, inferInstance, hD, (pow_one _).ge, by simpa only [pow_zero] using aux_sym_8306.aux_sym_169⟩
  | succ j ih =>
    obtain ⟨D', _, pos, size, move⟩ := ih
    obtain ⟨D'', _, pos', aux_sym_6024, aux_sym_7184⟩ := aux_decl_657 hh D' pos
    refine ⟨D'', inferInstance, pos', aux_sym_6024.trans ?_, ?_⟩
    · rw [pow_succ 5 j, pow_mul]
      exact Nat.pow_le_pow_left size 5
    · rw [pow_succ' (1 - _), pow_succ' (1 / 2)]
      exact move.trans aux_sym_7184 (by positivity) (by norm_num) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

private lemma aux_le_lem_7458 {e p k g d : ℕ} (he : 2 ≤ e) (hk : (2 + 2 * (6 * e + 2) * p + 4 * p) ^ 2 ≤ k)
    (hg : g ^ (2 * p) ≤ 2 ^ k) (hd : e * d ≤ (e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) : 2 * d ≤ 2 ^ k := by
  have root := Nat.le_sqrt'.2 hk
  have exponent : (e * 6 + 2 * (k.sqrt + 1)) * (2 * p) ≤ k := by
    refine le_trans ?_ (Nat.sqrt_le k)
    nlinarith [Nat.mul_le_mul_right k.sqrt root, Nat.mul_le_mul_left (2 * (6 * e + 2) * p) (by omega : 1 ≤ k.sqrt)]
  have base : e * 6 * 4 ^ (k.sqrt + 1) ≤ 2 ^ (e * 6 + 2 * (k.sqrt + 1)) := by
    rw [pow_add 2, pow_mul 2 2]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have aux_sym_10026 : (e * 6 * 4 ^ (k.sqrt + 1)) ^ (2 * p) ≤ 2 ^ k :=
    (Nat.pow_le_pow_left base _).trans (by rw [← pow_mul]; exact aux_decl_287 exponent)
  refine (Nat.mul_le_mul_right _ he).trans (hd.trans ((Nat.pow_le_pow_iff_left two_ne_zero).1 ?_))
  calc ((e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) ^ 2 = (e * 6 * 4 ^ (k.sqrt + 1)) ^ (2 * p) * g ^ (2 * p) := by
        rw [← pow_mul, mul_comm p, ← mul_pow, mul_assoc, mul_assoc]
    _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul aux_sym_10026 hg
    _ = (2 ^ k) ^ 2 := (sq _).symm

private lemma of_card_lem_102 {k : ℕ} (hD : 0 < card D) (hk : 2 * card D ≤ 2 ^ k) :
    ∃ r, 0 < r ∧ 2 ^ k ≤ 4 * card (Σ _ : D, Fin r) ∧ Nonempty ((Σ _ : D, Fin r) × Bool ↪ zmodDef k) := by
  have pos := Nat.div_pos hk (by omega)
  have low := Nat.mul_div_le (2 ^ k) (2 * card D)
  have high := Nat.lt_mul_div_succ (2 ^ k) (by omega : 0 < 2 * card D)
  generalize 2 ^ k / (2 * card D) = r at pos low high
  have h_step_23665 : card (Σ _ : D, Fin r) = card D * r := by simp
  have h_step_56070 : card (zmodDef k) = 2 ^ k := by simp
  refine ⟨r, pos, ?_, Function.Embedding.nonempty_of_card_le ?_⟩
  · rw [h_step_23665]
    nlinarith
  · rw [Fintype.card_prod, h_step_23665, h_step_56070, Fintype.card_bool]
    linarith

theorem aux_sym_5742 (hC : AuxNs1576) : auxDef_1158 := by
  intro C
  obtain ⟨lam, hC⟩ := hC C
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (16 * (192 * lam + 24)))
    (by norm_num : 1 - (40960 : ℝ)⁻¹ < 1)
  rw [lt_div_iff₀ (by positivity)] at hj
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hj
    linarith [lam.cast_nonneg (α := ℝ)]
  have aux_sym_8482 : (1 / 2 : ℝ) ^ j ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) hj0
  refine ⟨2 * 5 ^ j, (2 + 2 * (6 * 40960 + 2) * 5 ^ j + 4 * 5 ^ j) ^ 2, fun k hk G _ fl β ld hG h_step_36882 hβ h_step_42921 => ?_⟩
  obtain ⟨f₁, aux_sym_10026⟩ := hC k (k.sqrt + 1) (card G) β (ld + 1) (Nat.lt_succ_sqrt k).le hβ h_step_42921
  have : Nonempty (Fin (2 * 4 ^ (k.sqrt + 1))) := ⟨⟨0, by positivity⟩⟩
  have : Nonempty G := Fintype.card_pos_iff.1 hG
  have h_step_38185 : card (aux_sym_6662 (Fin (2 * 4 ^ (k.sqrt + 1))) G) = 6 * (4 ^ (k.sqrt + 1) * card G) := by
    rw [card_eq_lem_203, Fintype.card_fin]
    ring
  have h_step_33144 : 0 < 4 ^ (k.sqrt + 1) * card G := by positivity
  obtain ⟨D, _, pos, size, stars⟩ := card_le_lem_370 (hyp := fun 𝓕 p j => aux_sym_7695 𝓕 p j ∧ aux_sym_7051 𝓕 p j fl β ld)
    (fun _ _ _ => And.left) (aux_sym_6662 (Fin (2 * 4 ^ (k.sqrt + 1))) G) (by omega) j
  obtain ⟨r, hr, fill, ⟨port⟩⟩ := of_card_lem_102 pos (aux_le_lem_7458 (by norm_num) hk h_step_36882 (h_step_38185 ▸ size))
  have round := (stars.trans (aux_lem_21729 D hr) (by positivity) two_pos.le (by positivity) (by linarith)).trans
    (aux_decl_975 _ fill port (fun _ _ _ => And.right) aux_sym_10026) (by positivity) (by positivity) (by positivity) (by linarith)
  obtain ⟨c, f, h⟩ := aux_sym_9828 round (by linarith) (by linarith)
  exact ⟨_, inferInstance, c, f, _, by omega, h⟩

end
end aux_sym_4249.AuxNs385.AuxNs429

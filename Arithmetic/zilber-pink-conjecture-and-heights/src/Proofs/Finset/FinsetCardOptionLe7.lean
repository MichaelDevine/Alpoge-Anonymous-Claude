module
public import Proofs.Matrix.MatrixExpFinsetEq
public import Proofs.ZMod.ZmodFinsetCardLe13
public import Proofs.Finset.FinsetCardOption72
import Proofs.ZMod.ZmodFinsetCard13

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
attribute [local instance] Val.aux_sym_209

private lemma aux_sym_182 {W i : ℕ} (h : 2 ^ i ≤ W) : W ≤ 2 ^ i * (W / 2 ^ i + 1) ∧ 2 ^ i * (W / 2 ^ i + 1) ≤ 2 * W := by
  refine ⟨(Nat.lt_mul_div_succ W (by positivity)).le, ?_⟩
  have := Nat.mul_div_le W (2 ^ i)
  rw [mul_add, mul_one]
  omega

private lemma size {c c' C j κ W T n k a a' q₁ q₂ p p' : ℕ} (hκ : κ ≤ j) (hp : p * a ≤ 2 * W)
    (hp' : p' * a' ≤ 2 * W) (aux_sym_6589 : n + 1 + k + j + 1 ≤ (C + 4) * (n + T + 1)) (hq₁ : q₁ ≤ c * (j + 1) * (p * a))
    (hq₂ : q₂ ≤ c * (j + 1) * (p * (c * (j + 1) * a))) :
    q₁ * (n + 1) + (c * (j + 1) ^ 2 * (p * a) * (n + 1 + k + j + 1) + (q₂ * (n + 1) +
      (c * (j + 1) ^ 2 * (p * (c * (j + 1) * a)) * (n + 1 + k + j + 1) +
        c' * (κ + 1) * (p' * (C * (j + 1) ^ 2 * a')) * (n + k + κ + 1)))) ≤
      (2 * c + 2 * c * (C + 4) + 2 * c ^ 2 + 2 * c ^ 2 * (C + 4) + 2 * c' * C * (C + 4)) * (j + 1) ^ 4 * W *
        (n + T + 1) := by
  have hU : n + 1 ≤ n + T + 1 := by omega
  have hv' : n + k + κ + 1 ≤ (C + 4) * (n + T + 1) := le_trans (by omega) aux_sym_6589
  have e : ∀ i ≤ 4, (j + 1) ^ i ≤ (j + 1) ^ 4 := fun i hi => Nat.pow_le_pow_right (by omega) hi
  have hK : (κ + 1) * (j + 1) ^ 2 ≤ (j + 1) ^ 4 :=
    calc (κ + 1) * (j + 1) ^ 2 ≤ (j + 1) * (j + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (j + 1) ^ 3 := by ring
      _ ≤ _ := e 3 (by norm_num)
  have h₁ : q₁ * (n + 1) ≤ 2 * c * ((j + 1) ^ 4 * W * (n + T + 1)) :=
    calc _ ≤ c * (j + 1) ^ 1 * (2 * W) * (n + T + 1) := by
          rw [pow_one]; exact Nat.mul_le_mul (hq₁.trans (Nat.mul_le_mul_left _ hp)) hU
      _ ≤ c * (j + 1) ^ 4 * (2 * W) * (n + T + 1) := by gcongr; norm_num
      _ = _ := by ring
  have h₂ : c * (j + 1) ^ 2 * (p * a) * (n + 1 + k + j + 1) ≤ 2 * c * (C + 4) * ((j + 1) ^ 4 * W * (n + T + 1)) :=
    calc _ ≤ c * (j + 1) ^ 4 * (2 * W) * ((C + 4) * (n + T + 1)) := by
          gcongr; norm_num
      _ = _ := by ring
  have h₃ : q₂ * (n + 1) ≤ 2 * c ^ 2 * ((j + 1) ^ 4 * W * (n + T + 1)) :=
    calc _ ≤ c ^ 2 * (j + 1) ^ 2 * (2 * W) * (n + T + 1) := by
          refine Nat.mul_le_mul (hq₂.trans ?_) hU
          calc c * (j + 1) * (p * (c * (j + 1) * a)) = c ^ 2 * (j + 1) ^ 2 * (p * a) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ hp
      _ ≤ c ^ 2 * (j + 1) ^ 4 * (2 * W) * (n + T + 1) := by gcongr; norm_num
      _ = _ := by ring
  have h₄ : c * (j + 1) ^ 2 * (p * (c * (j + 1) * a)) * (n + 1 + k + j + 1) ≤
      2 * c ^ 2 * (C + 4) * ((j + 1) ^ 4 * W * (n + T + 1)) :=
    calc _ = c ^ 2 * (j + 1) ^ 3 * (p * a) * (n + 1 + k + j + 1) := by ring
      _ ≤ c ^ 2 * (j + 1) ^ 4 * (2 * W) * ((C + 4) * (n + T + 1)) := by
          gcongr; norm_num
      _ = _ := by ring
  have h₅ : c' * (κ + 1) * (p' * (C * (j + 1) ^ 2 * a')) * (n + k + κ + 1) ≤
      2 * c' * C * (C + 4) * ((j + 1) ^ 4 * W * (n + T + 1)) :=
    calc _ = c' * C * ((κ + 1) * (j + 1) ^ 2) * (p' * a') * (n + k + κ + 1) := by ring
      _ ≤ c' * C * (j + 1) ^ 4 * (2 * W) * ((C + 4) * (n + T + 1)) := by gcongr
      _ = _ := by ring
  exact (add_le_add h₁ (add_le_add h₂ (add_le_add h₃ (add_le_add h₄ h₅)))).trans (le_of_eq (by ring))

private lemma aux_sym_69 {c c' C j κ W q₃ p' a' : ℕ} (hκ : κ ≤ j) (hp' : p' * a' ≤ 2 * W)
    (hq : q₃ ≤ c' * (κ + 1) * (C * (j + 1) ^ 2 * a')) :
    p' * q₃ ≤ (2 * c + 2 * c * (C + 4) + 2 * c ^ 2 + 2 * c ^ 2 * (C + 4) + 2 * c' * C * (C + 4)) * (j + 1) ^ 3 * W := by
  have hK : (κ + 1) * (j + 1) ^ 2 ≤ (j + 1) ^ 3 :=
    calc (κ + 1) * (j + 1) ^ 2 ≤ (j + 1) * (j + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (j + 1) ^ 3 := by ring
  calc p' * q₃ ≤ p' * (c' * (κ + 1) * (C * (j + 1) ^ 2 * a')) := Nat.mul_le_mul_left _ hq
    _ = c' * C * ((κ + 1) * (j + 1) ^ 2) * (p' * a') := by ring
    _ ≤ c' * C * (j + 1) ^ 3 * (2 * W) := by gcongr
    _ = 2 * c' * C * 1 * ((j + 1) ^ 3 * W) := by ring
    _ ≤ 2 * c' * C * (C + 4) * ((j + 1) ^ 3 * W) := by gcongr; omega
    _ ≤ (2 * c + 2 * c * (C + 4) + 2 * c ^ 2 + 2 * c ^ 2 * (C + 4) + 2 * c' * C * (C + 4)) * ((j + 1) ^ 3 * W) :=
      Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    _ = _ := by ring

theorem aux_decl_912 : ∃ c, ∀ (T W j κ : ℕ) (Q Kv : Type) [Fintype Q] [Fintype Kv], card Q ≤ W → κ ≤ j →
    2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T →
    ∃ (Q' : Type) (_ : Fintype Q') (aux_sym_8606 : (zmodDef T × Q → F) → Prop) (ν : (zmodDef T × Q → F) → zmodDef T × Q → zmodDef T × Q'),
      2 ^ κ * card Q' ≤ c * (j + 1) ^ 3 * W ∧ (∀ S, 2 ^ κ * wt S ≤ 2 * W * 2 ^ T → aux_sym_8606 S) ∧
      (∀ S, aux_sym_8606 S → Set.InjOn (ν S) {p | S p = 1}) ∧
      AuxNs5964 (c * (j + 1) ^ 4 * W * (card Kv + T + 1)) fun x : zmodDef T → Q ⊕ (Q ⊕ Q') × Kv → F =>
        aux_sym_294 (aux_sym_8606 (fun p => x p.1 (.inl p.2)) ∧ ∀ g q k, x g (.inr (.inr q, k)) =
          aux_sym_864 (fun p => x p.1 (.inl p.2)) (ν fun p => x p.1 (.inl p.2))
            (fun p => x p.1 (.inr (.inl p.2, k))) (g, q)) := by
  obtain ⟨c, c0, hst⟩ := AuxNs1185.aux_sym_8607
  obtain ⟨c', hcon⟩ := aux_sym_281
  refine ⟨2 * c + 2 * c * (11 * c ^ 2 + 4) + 2 * c ^ 2 + 2 * c ^ 2 * (11 * c ^ 2 + 4) +
    2 * c' * (11 * c ^ 2) * (11 * c ^ 2 + 4), ?_⟩
  intro T W j κ Q Kv _ _ hQ hκ hW h_step_54597
  have h_step_23378 : T / 2 + 1 + j ≤ T := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hW.trans h_step_54597)
  have h_step_43179 : 2 ^ j ≤ W := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW
  have h_step_22917 : 2 ^ κ ≤ W := (Nat.pow_le_pow_right (by norm_num) hκ).trans h_step_43179
  have aux_sym_7163 : ∀ t, t ≤ T / 2 + 1 → 2 ^ t ≤ W / 2 ^ j + 1 := fun t ht =>
    ((Nat.le_div_iff_mul_le (by positivity)).2 (by
      rw [← pow_add]; exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW)).trans (Nat.le_succ _)
  have h_step_55599 : W / 2 ^ j + 1 ≤ W / 2 ^ κ + 1 :=
    Nat.succ_le_succ (Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) hκ) (by positivity))
  obtain ⟨hj1, hj2⟩ := aux_sym_182 h_step_43179
  obtain ⟨aux_sym_6640, aux_sym_969⟩ := aux_sym_182 h_step_22917
  generalize W / 2 ^ j + 1 = a at aux_sym_7163 h_step_55599 hj1 hj2
  generalize W / 2 ^ κ + 1 = a' at h_step_55599 aux_sym_6640 aux_sym_969
  generalize hC : 11 * c ^ 2 = C
  have hb1 : 1 ≤ c * (j + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have aux_sym_4104 : 11 * (c * (j + 1)) ^ 2 = C * (j + 1) ^ 2 := by rw [← hC]; ring
  have hB : c * (j + 1) ≤ C * (j + 1) ^ 2 := by rw [← aux_sym_4104]; nlinarith
  have aux_sym_5406 : C * (j + 1) ^ 2 * (2 * W) ≤ 2 ^ (C + 2 * j + T + 1) := by
    have e1 : C ≤ 2 ^ C := Nat.lt_two_pow_self.le
    have e2 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    have aux_sym_7858 : 2 * W ≤ 2 ^ (T + 1) := by rw [pow_succ]; omega
    calc C * (j + 1) ^ 2 * (2 * W) ≤ 2 ^ C * (2 ^ j) ^ 2 * 2 ^ (T + 1) := by gcongr
      _ = 2 ^ (C + 2 * j + T + 1) := by ring
  have aux_sym_6589 : card Kv + 1 + (C + 2 * j + T + 1) + j + 1 ≤ (C + 4) * (card Kv + T + 1) := by
    have : 2 * j ≤ T := by omega
    nlinarith [Nat.zero_le (C * card Kv), Nat.zero_le (C * T)]
  generalize C + 2 * j + T + 1 = k at aux_sym_5406 aux_sym_6589
  have hX : 2 ^ j * (c * (j + 1) * a) ≤ c * (j + 1) * (2 * W) := by nlinarith
  obtain ⟨T₁, T₂, ι₁, ι₂, hT₁, hT₂, h_step_12536, hsum⟩ := AuxNs1185.aux_sym_1709 T
  obtain ⟨Q₁, _, G₁, ν₁, hQ₁, hG₁, m₁, hl₁⟩ := hst T Q (Option Kv) T₁ ι₁ j a k (hQ.trans hj1)
    (by nlinarith) (aux_sym_7163 T₁ hT₁)
  obtain ⟨Q₂, _, G₂, ν₂, hQ₂, hG₂, m₂, hl₂⟩ := hst T Q₁ (Option Kv) T₂ ι₂ j (c * (j + 1) * a) k
    (hQ₁.trans (le_of_eq (by ring))) (by nlinarith) ((aux_sym_7163 T₂ hT₂).trans (Nat.le_mul_of_pos_left _ hb1))
  have h_step_38541 : card Q₂ ≤ c * (j + 1) * (c * (j + 1) * (2 * W)) := hQ₂.trans (by gcongr)
  have g₁ : card Q₂ ≤ 2 ^ κ * (11 * (c * (j + 1)) ^ 2 * a') :=
    calc card Q₂ ≤ c * (j + 1) * (c * (j + 1) * (2 * (2 ^ κ * a'))) := h_step_38541.trans (by gcongr)
      _ = 2 * ((c * (j + 1)) ^ 2 * (2 ^ κ * a')) := by ring
      _ ≤ 11 * ((c * (j + 1)) ^ 2 * (2 ^ κ * a')) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ κ * (11 * (c * (j + 1)) ^ 2 * a') := by ring
  have g₂ : 11 * (c * (j + 1)) ^ 2 * a' ≤ 2 ^ k :=
    calc 11 * (c * (j + 1)) ^ 2 * a' ≤ 11 * (c * (j + 1)) ^ 2 * (2 * W) :=
          Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (by positivity)).trans aux_sym_969)
      _ ≤ 2 ^ k := aux_sym_4104 ▸ aux_sym_5406
  obtain ⟨Q₃, _, h_step_32975, h_step_43372, h_step_10837, h_step_51064⟩ := hcon Q₂ Kv κ (11 * (c * (j + 1)) ^ 2 * a') k g₁ g₂
  have m₃ : AuxNs1185.AuxNs3215 (c' * (κ + 1) * (2 ^ κ * (11 * (c * (j + 1)) ^ 2 * a')) * (card Kv + k + κ + 1)) Kv
      (fun S => wt S ≤ 11 * (c * (j + 1)) ^ 2 * a') h_step_32975 := ⟨h_step_10837, h_step_51064⟩
  have m := m₁.comp (m₂.comp (m₃.shift fun _ => 0))
  have hs : card Q₁ * (card Kv + 1) + (c * (j + 1) ^ 2 * (2 ^ j * a) * (card (Option Kv) + k + j + 1) +
      (card Q₂ * (card Kv + 1) + (c * (j + 1) ^ 2 * (2 ^ j * (c * (j + 1) * a)) * (card (Option Kv) + k + j + 1) +
        c' * (κ + 1) * (2 ^ κ * (11 * (c * (j + 1)) ^ 2 * a')) * (card Kv + k + κ + 1)))) ≤
      (2 * c + 2 * c * (C + 4) + 2 * c ^ 2 + 2 * c ^ 2 * (C + 4) + 2 * c' * C * (C + 4)) * (j + 1) ^ 4 * W *
        (card Kv + T + 1) := by
    rw [Fintype.card_option, aux_sym_4104]
    exact size hκ hj2 aux_sym_969 aux_sym_6589 hQ₁ hQ₂
  have m' := m.mono hs
  refine ⟨Q₃, inferInstance, _, _, ?_, fun S hS => ⟨hG₁ S, hG₂ _, fun g => ?_⟩, m'.1, m'.2⟩
  · exact aux_sym_69 hκ aux_sym_969 (aux_sym_4104 ▸ h_step_43372)
  · have hw : wt S ≤ 2 * a' * 2 ^ T := by
      refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 ^ κ)
      calc 2 ^ κ * wt S ≤ 2 * W * 2 ^ T := hS
        _ ≤ 2 * (2 ^ κ * a') * 2 ^ T := by gcongr
        _ = 2 ^ κ * (2 * a' * 2 ^ T) := by ring
    exact AuxNs1185.le_of_sum_lem_37 h_step_12536 g ((hsum _ g).trans (AuxNs1185.sum_eq_lem_447 S)) hw h_step_55599 (fun g => hl₁ S g) (hl₂ _ g)

end
end aux_sym_4249.AuxNs385

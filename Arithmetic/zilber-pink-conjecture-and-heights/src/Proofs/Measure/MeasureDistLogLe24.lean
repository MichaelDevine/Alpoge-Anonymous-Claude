module
public import Proofs.Measure.MeasurableMeasureZmod55
public import Proofs.Prime.PrimeLogNnrealEq2
public import Proofs.Measure.MeasureDistNnreal21
import Proofs.Measure.MeasureIntegralFilterMem

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A}

namespace AuxNs3641

theorem aux_le_lem_7918 {L : Type} [aux_sym_7861 L] {x : aux_sym_6440 L} {R : ℝ} (h : aux_sym_740 x R) : x ≤ aux_sym_6440.const R := by
  intro a
  rw [aux_sym_6440.aux_sym_7735]
  split_ifs with ha
  · exact le_top
  · exact le_of_eq (h.2 a (not_le.mp ha))

theorem aux_le_lem_9698 {L : Type} [aux_sym_7861 L] {x : aux_sym_6440 L} {R : ℝ} (h : aux_sym_740 x R) : aux_sym_6440.const (-R) ≤ x := by
  intro a
  rw [aux_sym_6440.aux_sym_7735]
  split_ifs with ha
  · calc (⊤ : L) = x.step (-R) := h.1.symm
      _ ≤ x.step a := x.anti ha
  · exact bot_le

theorem aux_eq_lem_9841 (y : A.M.F) (c : ℝ) : d.D (y.aux_sym_366 c) = d.D y := by
  simp only [AuxNs273.D, aux_sym_6440.aux_sym_3903]
  rw [MeasureTheory.integral_sub_right_eq_self (fun a => d.deg (y.step a)) c]

theorem dist_le_lem_353 (hA : d.aux_decl_646 2000) {y : A.M.F} {R B δ : ℝ} (hy : IsRat d y R B) (hδ : 0 < δ) :
    ∃ y', A.AuxNs1526 y' ∧ AuxNs3783 y' δ (R + 2 * δ) ∧ d.D y' ≤ B ∧ dist y' y ≤ 2 * δ ∧ |y'.aux_sym_181| ≤ 2 * δ ∧
      y.aux_sym_366 (-(2 * δ)) ≤ y' ∧ y' ≤ y := by
  have hm : aux_sym_127 (A.M.Sub Unit) = 1 := aux_eq_lem_4943 A
  obtain ⟨θ, hθ, hD⟩ := d.aux_lem_9704 hy.fin hδ
  have hdist : dist ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)) y ≤ 2 * δ := by
    have h1 := aux_sym_6440.dist_eq_lem_42 hm (y.aux_decl_82 δ θ hδ) (-θ)
    have h2 := aux_sym_6440.dist_le_lem_299 (θ := θ) hδ y
    rw [hm, Real.sqrt_one, mul_one] at h2
    have h3 := dist_triangle ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)) (y.aux_decl_82 δ θ hδ) y
    rw [dist_comm (y.aux_decl_82 δ θ hδ) y] at h3
    rw [h1, abs_neg, abs_of_nonneg hθ.1] at h3
    linarith [hθ.2]
  refine ⟨(y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ), (hy.fin.aux_decl_82 θ hδ).aux_sym_366 _,
    ?_, ?_, hdist, ?_, ?_, ?_⟩
  · refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
    · simp only [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_eq_lem_12189, sub_neg_eq_add, add_sub_cancel_right]
      rw [mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
    · simp only [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_eq_lem_12189, sub_neg_eq_add, add_sub_cancel_right]
      refine top_le_iff.1 ?_
      calc (⊤ : A.M.Sub Unit) = y.step (-R) := hy.range.1.symm
        _ ≤ _ := y.anti ?_
      have h := Int.ceil_lt_add_one (-(R + 2 * δ) / δ)
      have h' : δ * ⌈-(R + 2 * δ) / δ⌉ < δ * (-(R + 2 * δ) / δ + 1) := mul_lt_mul_of_pos_left h hδ
      rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at h'
      linarith [hθ.2]
    · simp only [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_eq_lem_12189, sub_neg_eq_add, add_sub_cancel_right]
      apply hy.range.2
      have h := Int.le_ceil (a / δ)
      have h' : δ * (a / δ) ≤ δ * ⌈a / δ⌉ := mul_le_mul_of_nonneg_left h hδ.le
      rw [mul_div_cancel₀ _ hδ.ne'] at h'
      linarith [hθ.1]
  · rw [aux_eq_lem_9841]; exact hD.trans hy.ht
  · exact ((aux_sym_1256.dist_le_lem_184 hm _ hy.mean).2).trans hdist
  · intro a
    simp only [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_eq_lem_12189, sub_neg_eq_add, add_sub_cancel_right]
    apply y.anti
    have h := Int.ceil_lt_add_one (a / δ)
    have h' : δ * ⌈a / δ⌉ < δ * (a / δ + 1) := mul_lt_mul_of_pos_left h hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at h'
    linarith [hθ.2]
  · intro a
    simp only [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_eq_lem_12189, sub_neg_eq_add, add_sub_cancel_right]
    apply y.anti
    have h := Int.le_ceil (a / δ)
    have h' : δ * (a / δ) ≤ δ * ⌈a / δ⌉ := mul_le_mul_of_nonneg_left h hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at h'
    linarith [hθ.1]

theorem log_le_lem_779 {S δ R R' : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (h_step_12408 : 0 ≤ R) (h_step_50001 : 0 ≤ R')
    (hR : R ≤ S) (hR' : R' ≤ S) :
    max R R' + 2 * (δ / 40) ≤ R + R' + 1 ∧ max R R' + 2 * (δ / 40) ≤ 2 * S ∧
      Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ 3 * Real.log S := by
  have hS0 : 0 < S := by linarith
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hmax : max R R' ≤ R + R' := max_le (by linarith) (by linarith)
  have h_step_17282 : max R R' ≤ S := max_le hR hR'
  have hm0 : 0 ≤ max R R' := le_trans h_step_12408 (le_max_left R R')
  refine ⟨by linarith, by linarith, ?_⟩
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have h2 : 2 * (max R R' + 2 * (δ / 40)) / (δ / 40) ≤ S ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : 80 * S * 1 ≤ 80 * S * (S * δ) := mul_le_mul_of_nonneg_left hSd (by positivity)
    have h4 : S ^ 3 * (δ / 40) = S * (S * δ) * (S / 40) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hSd (by positivity : (0 : ℝ) ≤ S * (S / 40))]
  calc Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ Real.log (S ^ 3) :=
        Real.log_le_log (by positivity) h2
    _ = 3 * Real.log S := by rw [Real.log_pow]; norm_num


theorem le_of_log_lem_18 {S δ ρ B B' L Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (h_step_22640 : 0 < ρ) (h_step_42511 : ρ ≤ 2 * S)
    (hB0 : 0 ≤ B) (h_step_35633 : 0 ≤ B') (hB : B ≤ S) (hB' : B' ≤ S) (h_step_14704 : 0 ≤ L) (hL : L ≤ 3 * Real.log S)
    (hΛ : S ^ 10 ≤ Λ) : (B + B' + 2000 * ρ * L) / (δ ^ 2 / (32 * ρ) * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_step_34078 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have aux_sym_10106 : ρ * L ≤ 2 * S * (3 * S) := mul_le_mul h_step_42511 (hL.trans (by linarith)) h_step_14704 (by positivity)
  have aux_sym_10652 : S ≤ S ^ 2 := by nlinarith
  have hN : B + B' + 2000 * ρ * L ≤ 13000 * S ^ 2 := by nlinarith
  have h3 : 1 ≤ (S * δ) ^ 3 := one_le_pow₀ hSd
  have h4 : (100 : ℝ) ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) hS 4
  have a1 : 32 * ρ * (B + B' + 2000 * ρ * L) ≤ 32 * (2 * S) * (13000 * S ^ 2) :=
    mul_le_mul (by linarith) hN (by positivity) (by positivity)
  have a3 : 832000 * S ^ 3 ≤ S ^ 7 := by
    calc 832000 * S ^ 3 ≤ S ^ 4 * S ^ 3 := mul_le_mul_of_nonneg_right (by norm_num at h4; linarith) (by positivity)
      _ = S ^ 7 := by ring
  have aux_sym_6438 : S ^ 7 ≤ δ ^ 3 * Λ := by
    calc S ^ 7 = S ^ 7 * 1 := by ring
      _ ≤ S ^ 7 * (S * δ) ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = S ^ 10 * δ ^ 3 := by ring
      _ ≤ Λ * δ ^ 3 := mul_le_mul_of_nonneg_right hΛ (by positivity)
      _ = δ ^ 3 * Λ := by ring
  rw [div_le_iff₀ (by positivity)]
  rw [show δ * (δ ^ 2 / (32 * ρ) * Λ) = δ ^ 3 * Λ / (32 * ρ) by field_simp, le_div_iff₀ (by positivity)]
  nlinarith

end AuxNs3641

open AuxNs3641 in
set_option maxHeartbeats 400000 in
theorem dist_log_le_lem_27 (hA : d.aux_decl_646 2000) (ω : AuxNs26) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ}
    (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) {y z : A.M.F}
    (hy : IsRat d y R B) (hz : IsRat d z R' B') :
    ∃ w, IsRat d w (R + R' + δ) (B + B' + 10 ^ 4 * (R + R' + 1) * Real.log S) ∧ dist w (y ⊞₂ z) ≤ δ ∧
      AuxNs751 (R' + δ) w y ∧
      ω.AuxNs6603 δ fun P => dist (A.auxDef_6224 P w) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P z) ≤ δ ∧
        dist y z ≤ dist (A.auxDef_6224 P y) (A.auxDef_6224 P z) + δ := by
  classical
  have hS0 : 0 < S := by linarith
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hm : aux_sym_127 (A.M.Sub Unit) = 1 := aux_eq_lem_4943 A
  have h_step_12408 : 0 ≤ R := hy.range.aux_le_lem_111 hm
  have h_step_50001 : 0 ≤ R' := hz.range.aux_le_lem_111 hm
  have hB0 : 0 ≤ B := (d.aux_sym_3481 hy.fin).trans hy.ht
  have h_step_35633 : 0 ≤ B' := (d.aux_sym_3481 hz.fin).trans hz.ht
  obtain ⟨h_step_36804, h_step_42511, aux_sym_5417⟩ := log_le_lem_779 hS hδ hδ₁ h_step_12408 h_step_50001 hR hR'
  have aux_sym_6653 : 0 < δ / 40 := by positivity
  obtain ⟨y', aux_sym_10730, my, aux_sym_2073, aux_sym_8322, aux_sym_5223, ly, uy⟩ := dist_le_lem_353 hA hy aux_sym_6653
  obtain ⟨z', aux_sym_403, aux_sym_7331, aux_sym_1382, aux_sym_9322, aux_sym_3994, aux_sym_7392, aux_sym_10895⟩ := dist_le_lem_353 hA hz aux_sym_6653
  have h_step_53201 := le_max_left R R'
  have h_step_37262 := le_max_right R R'
  generalize h_step_44124 : max R R' + 2 * (δ / 40) = ρ at h_step_36804 h_step_42511 aux_sym_5417
  have h_step_45288 : AuxNs3783 y' (δ / 40) ρ := ⟨my.1, top_le_iff.1 (my.2.1.symm.trans_le (y'.anti (by linarith))),
    fun a ha => my.2.2 a (by linarith)⟩
  have h_step_7052 : AuxNs3783 z' (δ / 40) ρ := ⟨aux_sym_7331.1, top_le_iff.1 (aux_sym_7331.2.1.symm.trans_le (z'.anti (by linarith))),
    fun a ha => aux_sym_7331.2.2 a (by linarith)⟩
  have hyr : aux_sym_740 y' (R + 2 * (δ / 40)) := ⟨my.2.1, my.2.2⟩
  have hzr : aux_sym_740 z' (R' + 2 * (δ / 40)) := ⟨aux_sym_7331.2.1, aux_sym_7331.2.2⟩
  have h_step_37884 : δ / 40 ≤ ρ := by linarith
  have h_step_4685 : 0 < ρ := lt_of_lt_of_le aux_sym_6653 h_step_37884
  have aux_sym_903 := hA.box y' z' (δ / 40) ρ aux_sym_6653 h_step_37884 aux_sym_10730 aux_sym_403 h_step_45288 h_step_7052
  have hsum := d.log_lem_53 aux_sym_6653 aux_sym_10730 aux_sym_403 h_step_45288 h_step_7052
  have h_step_548 : ∀ P : Nat.Primes, 0 ≤ A.aux_sym_139 P y' z' := fun P => aux_sym_279.aux_le_lem_7000 P y' z'
  have h_step_660 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have h_step_19799 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.aux_sym_139 ℓ y' z' :=
    tsum_nonneg fun ℓ => mul_nonneg (h_step_660 ℓ) (h_step_548 ℓ)
  have hD0 := d.aux_sym_3481 (aux_sym_10730.box aux_sym_403)
  have key : d.D (y' ⊞₂ z') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.aux_sym_139 ℓ y' z' ≤
      B + B' + 2000 * ρ * Real.log (2 * ρ / (δ / 40)) := by
    unfold AuxNs273.logSumDef_11 at aux_sym_903; linarith
  have h_step_39578 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_step_14704 : 0 ≤ Real.log (2 * ρ / (δ / 40)) := Real.log_nonneg (by rw [le_div_iff₀ aux_sym_6653]; linarith)
  have h_step_15450 : ρ * Real.log (2 * ρ / (δ / 40)) ≤ (R + R' + 1) * (3 * Real.log S) :=
    (mul_le_mul_of_nonneg_left aux_sym_5417 h_step_4685.le).trans (mul_le_mul_of_nonneg_right h_step_36804 (by positivity))
  have h_step_47938 : (y ⊞₂ z).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_eq_lem_2289, hy.mean, hz.mean]; ring
  have h_step_51704 : dist (y' ⊞₂ z') (y ⊞₂ z) ≤ 4 * (δ / 40) := by
    have := aux_sym_10020.dist_lem_19 y' z' y z; linarith
  have hwq : dist (y' ⊞₂ z').aux_sym_2728 (y ⊞₂ z) ≤ 4 * (δ / 40) :=
    ((aux_sym_1256.dist_le_lem_184 hm (y' ⊞₂ z') h_step_47938).1).trans h_step_51704
  have h_step_21426 : |(y' ⊞₂ z').aux_sym_181| ≤ 4 * (δ / 40) := by
    rw [aux_sym_6440.aux_eq_lem_2289]; have := abs_add_le y'.aux_sym_181 z'.aux_sym_181; linarith
  have aux_sym_9883 : z' ≤ aux_sym_6440.const (R' + 2 * (δ / 40)) := aux_le_lem_7918 hzr
  have h_step_43511 : aux_sym_6440.const (-(R' + 2 * (δ / 40))) ≤ z' := aux_le_lem_9698 hzr
  have h_step_46732 : (y' ⊞₂ z').aux_sym_2728 = (y' ⊞₂ z').aux_sym_366 (-(y' ⊞₂ z').aux_sym_181) := rfl
  have aux_sym_10627 := abs_le.1 h_step_21426
  have hlo : y.aux_sym_366 (-(R' + δ)) ≤ (y' ⊞₂ z').aux_sym_2728 := by
    rw [h_step_46732]; intro a
    have h1 : y'.aux_sym_366 (-(R' + 2 * (δ / 40))) ≤ y' ⊞₂ z' := by
      rw [← aux_sym_6440.aux_eq_lem_10516]; exact aux_sym_6440.aux_lem_19508 le_rfl h_step_43511
    have e1 := h1 (a + (y' ⊞₂ z').aux_sym_181)
    have e2 := ly (a + (y' ⊞₂ z').aux_sym_181 + (R' + 2 * (δ / 40)))
    simp only [aux_sym_6440.aux_sym_3903, sub_neg_eq_add] at e1 e2 ⊢
    calc y.step (a + (R' + δ))
        ≤ y.step (a + (y' ⊞₂ z').aux_sym_181 + (R' + 2 * (δ / 40)) + 2 * (δ / 40)) := y.anti (by linarith)
      _ ≤ y'.step (a + (y' ⊞₂ z').aux_sym_181 + (R' + 2 * (δ / 40))) := e2
      _ ≤ (y' ⊞₂ z').step (a + (y' ⊞₂ z').aux_sym_181) := e1
  have hhi : (y' ⊞₂ z').aux_sym_2728 ≤ y.aux_sym_366 (R' + δ) := by
    rw [h_step_46732]; intro a
    have h1 : y' ⊞₂ z' ≤ y'.aux_sym_366 (R' + 2 * (δ / 40)) := by
      rw [← aux_sym_6440.aux_eq_lem_10516]; exact aux_sym_6440.aux_lem_19508 le_rfl aux_sym_9883
    have e1 := h1 (a + (y' ⊞₂ z').aux_sym_181)
    have e2 := uy (a + (y' ⊞₂ z').aux_sym_181 - (R' + 2 * (δ / 40)))
    simp only [aux_sym_6440.aux_sym_3903, sub_neg_eq_add] at e1 e2 ⊢
    calc (y' ⊞₂ z').step (a + (y' ⊞₂ z').aux_sym_181)
        ≤ y'.step (a + (y' ⊞₂ z').aux_sym_181 - (R' + 2 * (δ / 40))) := e1
      _ ≤ y.step (a + (y' ⊞₂ z').aux_sym_181 - (R' + 2 * (δ / 40))) := e2
      _ ≤ y.step (a - (R' + δ)) := y.anti (by linarith)
  refine ⟨(y' ⊞₂ z').aux_sym_2728, ?_, by linarith, fun a => ⟨?_, ?_⟩, ?_⟩
  · refine (IsRat.aux_sym_2728 hA (aux_sym_10730.box aux_sym_403) (hyr.box hzr)).mono ?_ ?_
    · linarith
    · nlinarith
  · have h := hlo a
    simp only [aux_sym_6440.aux_sym_3903, sub_neg_eq_add] at h
    exact h
  · have h := hhi a
    simp only [aux_sym_6440.aux_sym_3903] at h
    exact h
  have h_step_30515 : 0 < δ ^ 2 / (32 * ρ) := by positivity
  have h_step_11705 : ∑ P ∈ ω.S, A.aux_sym_139 P y' z' * Real.log P ≤ B + B' + 2000 * ρ * Real.log (2 * ρ / (δ / 40)) := by
    have hs : Summable fun P : Nat.Primes => A.aux_sym_139 P y' z' * Real.log P :=
      hsum.congr fun P => mul_comm _ _
    calc ∑ P ∈ ω.S, A.aux_sym_139 P y' z' * Real.log P ≤ ∑' P : Nat.Primes, A.aux_sym_139 P y' z' * Real.log P :=
          hs.sum_le_tsum ω.S fun P _ => mul_nonneg (h_step_548 P) (h_step_660 P)
      _ = ∑' ℓ : Nat.Primes, Real.log ℓ * A.aux_sym_139 ℓ y' z' := tsum_congr fun P => mul_comm _ _
      _ ≤ _ := by linarith
  have aux_sym_1068 := ω.lt_of_log_sum_lem (fun P => A.aux_sym_139 P y' z') h_step_548 h_step_30515 h_step_11705
  have hε := le_of_log_lem_18 hS hδ h_step_4685 h_step_42511 hB0 h_step_35633 hB hB' h_step_14704 aux_sym_5417 hΛ
  refine AuxNs26.AuxNs6603.mono ω aux_sym_1068 hε fun P _ hP => ?_
  have hP' : A.aux_sym_139 P y' z' < δ ^ 2 / (32 * ρ) := hP
  have hb := d.dist_le_lem_179 aux_sym_6653 aux_sym_10730 aux_sym_403 h_step_45288 h_step_7052 P
  have hfK : 8 * ρ * A.aux_sym_139 P y' z' < δ ^ 2 / 4 := by
    have h1 := mul_lt_mul_of_pos_left hP' (by positivity : (0 : ℝ) < 8 * ρ)
    have h2 : 8 * ρ * (δ ^ 2 / (32 * ρ)) = δ ^ 2 / 4 := by field_simp; ring
    linarith
  have h_step_52497 : dist (A.auxDef_6224 P y') (A.auxDef_6224 P y) ≤ 2 * (δ / 40) := (aux_lem_20003 P y' y).trans aux_sym_8322
  have h_step_28515 : dist (A.auxDef_6224 P z') (A.auxDef_6224 P z) ≤ 2 * (δ / 40) := (aux_lem_20003 P z' z).trans aux_sym_9322
  constructor
  · have h1 : dist (A.auxDef_6224 P (y' ⊞₂ z').aux_sym_2728) (A.auxDef_6224 P (y' ⊞₂ z')) ≤ 8 * (δ / 40) := by
      refine (aux_lem_20003 P _ _).trans ?_
      have := dist_triangle (y' ⊞₂ z').aux_sym_2728 (y ⊞₂ z) (y' ⊞₂ z')
      have := dist_comm (y ⊞₂ z) (y' ⊞₂ z')
      linarith
    have h2 : dist (A.auxDef_6224 P (y' ⊞₂ z')) (A.auxDef_6224 P y' ⊞₂ A.auxDef_6224 P z') < δ / 2 := by
      have hsq : dist (A.auxDef_6224 P (y' ⊞₂ z')) (A.auxDef_6224 P y' ⊞₂ A.auxDef_6224 P z') ^ 2 < (δ / 2) ^ 2 := by
        nlinarith [hb.1]
      exact (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have h3 := aux_sym_10020.dist_lem_19 (A.auxDef_6224 P y') (A.auxDef_6224 P z') (A.auxDef_6224 P y) (A.auxDef_6224 P z)
    have := dist_triangle4 (A.auxDef_6224 P (y' ⊞₂ z').aux_sym_2728) (A.auxDef_6224 P (y' ⊞₂ z')) (A.auxDef_6224 P y' ⊞₂ A.auxDef_6224 P z')
      (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P z)
    linarith
  · have e1 := aux_sym_10020.dist_lem y' z'
    have e2 := aux_sym_10020.dist_lem (A.auxDef_6224 P y') (A.auxDef_6224 P z')
    rw [aux_sym_279.aux_eq_lem_7953, aux_sym_279.aux_eq_lem_7953] at e2
    have hD := dist_nonneg (x := A.auxDef_6224 P y') (y := A.auxDef_6224 P z')
    have hsq : dist y' z' ^ 2 < (dist (A.auxDef_6224 P y') (A.auxDef_6224 P z') + δ / 2) ^ 2 := by
      nlinarith [hb.2]
    have hle : dist y' z' < dist (A.auxDef_6224 P y') (A.auxDef_6224 P z') + δ / 2 :=
      (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have t1 := dist_triangle4 y y' z' z
    have t2 := dist_triangle4 (A.auxDef_6224 P y') (A.auxDef_6224 P y) (A.auxDef_6224 P z) (A.auxDef_6224 P z')
    have c1 := dist_comm y y'
    have c2 := dist_comm z' z
    have aux_sym_10146 := dist_comm (A.auxDef_6224 P z) (A.auxDef_6224 P z')
    linarith

end aux_sym_9833

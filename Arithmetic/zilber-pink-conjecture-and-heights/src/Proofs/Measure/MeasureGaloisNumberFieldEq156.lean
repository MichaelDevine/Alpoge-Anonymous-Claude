module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs13
public import Proofs.Prime.PrimeLogNnrealEq2
public import Proofs.Measure.MeasureDistNnreal21
public import Proofs.Measure.MeasureGaloisNumberFieldLe340
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasureIntegralFilterMem

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305.MeasureGaloisNs130

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs3641

theorem aux_eq_lem_9841 (w : AuxNs1686 L) (y : w.W.M.F) (c : ℝ) : w.aux_decl_136 (y.aux_sym_366 c) = w.aux_decl_136 y := by
  simp only [Ext.aux_decl_136, aux_sym_6440.aux_sym_3903]
  rw [MeasureTheory.integral_sub_right_eq_self (fun a => w.auxDef_6549 (y.step a)) c]

theorem dist_le_lem_353 (w : AuxNs1686 L) {y : w.W.M.F} {R B δ : ℝ} (hy : w.IsRat y R B) (hδ : 0 < δ) :
    ∃ y', w.AuxNs1526 y' ∧ AuxNs3783 y' δ (R + 2 * δ) ∧ w.aux_decl_136 y' ≤ B ∧ dist y' y ≤ 2 * δ ∧ |y'.aux_sym_181| ≤ 2 * δ ∧
      y.aux_sym_366 (-(2 * δ)) ≤ y' ∧ y' ≤ y := by
  have hm : aux_sym_127 (w.W.M.Sub Unit) = 1 := aux_eq_lem_10165 w
  obtain ⟨θ, hθ, hD⟩ := Ext.aux_lem_9704 (h := w.toExt) hy.fin hδ
  have hdist : dist ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)) y ≤ 2 * δ := by
    have h1 := aux_sym_6440.dist_eq_lem_42 hm (y.aux_decl_82 δ θ hδ) (-θ)
    have h2 := aux_sym_6440.dist_le_lem_299 (θ := θ) hδ y
    rw [hm, Real.sqrt_one, mul_one] at h2
    have h3 := dist_triangle ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)) (y.aux_decl_82 δ θ hδ) y
    rw [dist_comm (y.aux_decl_82 δ θ hδ) y] at h3
    rw [h1, abs_neg, abs_of_nonneg hθ.1] at h3
    linarith [hθ.2]
  refine ⟨(y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ), aux_lem_8872 w (Ext.aux_lem_24330 (h := w.toExt) hδ hy.fin) _,
    ?_, ?_, hdist, ?_, ?_, ?_⟩
  · refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
    · simp only [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_eq_lem_12189, sub_neg_eq_add, add_sub_cancel_right]
      rw [mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
    · simp only [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_eq_lem_12189, sub_neg_eq_add, add_sub_cancel_right]
      refine top_le_iff.1 ?_
      calc (⊤ : w.W.M.Sub Unit) = y.step (-R) := hy.range.1.symm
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

theorem le_of_log_lem_30 {S δ ρ B B' L c d Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (h_step_22640 : 0 < ρ)
    (h_step_42511 : ρ ≤ 2 * S) (hB0 : 0 ≤ B) (h_step_35633 : 0 ≤ B') (hB : B ≤ S) (hB' : B' ≤ S) (h_step_14704 : 0 ≤ L)
    (hL : L ≤ 3 * Real.log S) (hc0 : 0 ≤ c) (hc : c ≤ S) (aux_sym_6653 : 0 ≤ d) (hd : d ≤ S) (hΛ : S ^ 10 ≤ Λ) :
    d * (B + B' + c * ρ * L) / (δ ^ 2 / (32 * ρ) * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_step_34078 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have h_step_30987 : c * ρ ≤ S * (2 * S) := mul_le_mul hc h_step_42511 h_step_22640.le hS0.le
  have h_step_15906 : c * ρ * L ≤ S * (2 * S) * (3 * S) :=
    mul_le_mul h_step_30987 (hL.trans (by linarith)) h_step_14704 (by positivity)
  have aux_sym_10652 : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have aux_sym_8197 : S * (2 * S) * (3 * S) = 6 * S ^ 3 := by ring
  have hN : B + B' + c * ρ * L ≤ 8 * S ^ 3 := by linarith
  have aux_sym_6804 : 0 ≤ B + B' + c * ρ * L := by positivity
  have h_step_27621 : d * (B + B' + c * ρ * L) ≤ S * (8 * S ^ 3) := mul_le_mul hd hN aux_sym_6804 hS0.le
  have h_step_17457 : 0 ≤ d * (B + B' + c * ρ * L) := mul_nonneg aux_sym_6653 aux_sym_6804
  have a1 : 32 * ρ * (d * (B + B' + c * ρ * L)) ≤ 32 * (2 * S) * (S * (8 * S ^ 3)) :=
    mul_le_mul (by linarith) h_step_27621 h_step_17457 (by positivity)
  have h2 : (100 : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by norm_num) hS 2
  have h3 : 1 ≤ (S * δ) ^ 3 := one_le_pow₀ hSd
  have a3 : 512 * S ^ 5 ≤ S ^ 7 := by
    calc 512 * S ^ 5 ≤ S ^ 2 * S ^ 5 := mul_le_mul_of_nonneg_right (by norm_num at h2; linarith) (by positivity)
      _ = S ^ 7 := by ring
  have aux_sym_6438 : S ^ 7 ≤ δ ^ 3 * Λ := by
    calc S ^ 7 = S ^ 7 * 1 := by ring
      _ ≤ S ^ 7 * (S * δ) ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = S ^ 10 * δ ^ 3 := by ring
      _ ≤ Λ * δ ^ 3 := mul_le_mul_of_nonneg_right hΛ (by positivity)
      _ = δ ^ 3 * Λ := by ring
  have aux_sym_6135 : 32 * (2 * S) * (S * (8 * S ^ 3)) = 512 * S ^ 5 := by ring
  have aux_sym_1912 : d * (B + B' + c * ρ * L) * (32 * ρ) = 32 * ρ * (d * (B + B' + c * ρ * L)) := by ring
  rw [div_le_iff₀ (by positivity)]
  rw [show δ * (δ ^ 2 / (32 * ρ) * Λ) = δ ^ 3 * Λ / (32 * ρ) by field_simp, le_div_iff₀ (by positivity)]
  linarith

end AuxNs3641

open AuxNs3641 in
set_option maxHeartbeats 400000 in
theorem dist_log_le_lem_27 (w : AuxNs1686 L) (ω : AuxNs26) (hω : w.AuxStruct101 ω) {S δ : ℝ} (hS : 100 ≤ S)
    (hc : w.aux_sym_9065 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ} (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S)
    (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) {y z : w.W.M.F} (hy : w.IsRat y R B) (hz : w.IsRat z R' B') :
    ∃ v, w.IsRat v (R + R' + δ) (B + B' + 10 * w.aux_sym_9065 * (R + R' + 1) * Real.log S) ∧ dist v (y ⊞₂ z) ≤ δ ∧
      AuxNs751 (R' + δ) v y ∧
      ω.AuxNs6603 δ fun P => dist (w.aux_sym_27 P v) (w.aux_sym_27 P y ⊞₂ w.aux_sym_27 P z) ≤ δ ∧
        dist y z ≤ dist (w.aux_sym_27 P y) (w.aux_sym_27 P z) + δ := by
  classical
  have hS0 : 0 < S := by linarith
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hm : aux_sym_127 (w.W.M.Sub Unit) = 1 := aux_eq_lem_10165 w
  have h_step_12408 : 0 ≤ R := hy.range.aux_le_lem_111 hm
  have h_step_50001 : 0 ≤ R' := hz.range.aux_le_lem_111 hm
  have hB0 : 0 ≤ B := (Ext.aux_sym_5700 (h := w.toExt) hy.fin).trans hy.ht
  have h_step_35633 : 0 ≤ B' := (Ext.aux_sym_5700 (h := w.toExt) hz.fin).trans hz.ht
  have hc0 : 0 ≤ w.aux_sym_9065 := le_trans (by norm_num) w.fld_2853.hundred
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.fld_2853.aux_sym_2988
  obtain ⟨h_step_36804, h_step_42511, aux_sym_5417⟩ := log_le_lem_779 hS hδ hδ₁ h_step_12408 h_step_50001 hR hR'
  have aux_sym_6653 : 0 < δ / 40 := by positivity
  obtain ⟨y', aux_sym_10730, my, aux_sym_2073, aux_sym_8322, aux_sym_5223, ly, uy⟩ := dist_le_lem_353 w hy aux_sym_6653
  obtain ⟨z', aux_sym_403, aux_sym_7331, aux_sym_1382, aux_sym_9322, aux_sym_3994, aux_sym_7392, aux_sym_10895⟩ := dist_le_lem_353 w hz aux_sym_6653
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
  have fb : w.AuxNs1526 (y' ⊞₂ z') := Ext.aux_lem_31526 (h := w.toExt) aux_sym_10730 aux_sym_403
  have key : ∀ s : Finset (aux_sym_360 L), w.aux_decl_136 (y' ⊞₂ z') + ∑ q ∈ s, w.logCardDef_9 q * w.auxDef_958 q y' z' ρ ≤
      B + B' + w.aux_sym_9065 * ρ * Real.log (2 * ρ / (δ / 40)) := by
    intro s
    have k := w.fld_2853.box y' z' (δ / 40) ρ aux_sym_6653 h_step_37884 aux_sym_10730 aux_sym_403 h_step_45288 h_step_7052 (aux_sym_1249 w) s
      (by intro _ _ _ hq; simp [aux_sym_1249] at hq)
    simp only [aux_eq_lem_942] at k
    linarith
  have hD0 := Ext.aux_sym_5700 (h := w.toExt) fb
  have h_step_39578 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_step_14704 : 0 ≤ Real.log (2 * ρ / (δ / 40)) := Real.log_nonneg (by rw [le_div_iff₀ aux_sym_6653]; linarith)
  have h_step_15450 : ρ * Real.log (2 * ρ / (δ / 40)) ≤ (R + R' + 1) * (3 * Real.log S) :=
    (mul_le_mul_of_nonneg_left aux_sym_5417 h_step_4685.le).trans (mul_le_mul_of_nonneg_right h_step_36804 (by positivity))
  have h_step_38600 : w.aux_sym_9065 * ρ * Real.log (2 * ρ / (δ / 40)) ≤ w.aux_sym_9065 * ((R + R' + 1) * (3 * Real.log S)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h_step_15450 hc0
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
  · have k := key ∅
    rw [Finset.sum_empty, add_zero] at k
    refine (Ext.IsRat.aux_sym_2728 (h := w.toExt) fb (hyr.box hzr)).mono ?_ ?_
    · linarith
    · have aux_sym_8200 : 0 ≤ w.aux_sym_9065 * ((R + R' + 1) * Real.log S) := by positivity
      linarith
  · have h := hlo a
    simp only [aux_sym_6440.aux_sym_3903, sub_neg_eq_add] at h
    exact h
  · have h := hhi a
    simp only [aux_sym_6440.aux_sym_3903] at h
    exact h
  have h_step_30515 : 0 < δ ^ 2 / (32 * ρ) := by positivity
  set f : Nat.Primes → ℝ := fun P => if hP : P ∈ w.aux_sym_5458 then w.auxDef_958 (w.auxDef_7721 P hP) y' z' ρ else 0 with hf
  have aux_sym_706 : ∀ P, 0 ≤ f P := by
    intro P
    simp only [hf]
    split_ifs with hP
    · exact (dist_le_lem_271 w _ aux_sym_10730 aux_sym_403 h_step_4685).1
    · exact le_rfl
  have hSp : ∀ P ∈ ω.S, P ∈ w.aux_sym_5458 := fun P hP => hω (Finset.mem_coe.2 hP)
  have hfP : ∀ P (hP : P ∈ w.aux_sym_5458), f P = w.auxDef_958 (w.auxDef_7721 P hP) y' z' ρ := by
    intro P hP; simp only [hf, dif_pos hP]
  have hcard0 : (0 : ℝ) < Fintype.card w.D := by
    have : 0 < Fintype.card w.D := Fintype.card_pos_iff.2 w.b.index_nonempty
    exact_mod_cast this
  let s : Finset (aux_sym_360 L) := ω.S.attach.image fun P => w.auxDef_7721 P.1 (hSp P.1 P.2)
  have hinj : ∀ a ∈ ω.S.attach, ∀ b ∈ ω.S.attach,
      w.auxDef_7721 a.1 (hSp a.1 a.2) = w.auxDef_7721 b.1 (hSp b.1 b.2) → a = b :=
    fun a _ b _ hab => Subtype.ext (congrArg (fun q : aux_sym_360 L => q.1.P) hab)
  have h_step_29117 : ∑ P ∈ ω.S, f P * Real.log P =
      (Fintype.card w.D : ℝ) * ∑ q ∈ s, w.logCardDef_9 q * w.auxDef_958 q y' z' ρ := by
    calc ∑ P ∈ ω.S, f P * Real.log P = ∑ P ∈ ω.S.attach, f P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P => f P * Real.log P)).symm
      _ = ∑ P ∈ ω.S.attach, (Fintype.card w.D : ℝ) *
            (w.logCardDef_9 (w.auxDef_7721 P.1 (hSp P.1 P.2)) * w.auxDef_958 (w.auxDef_7721 P.1 (hSp P.1 P.2)) y' z' ρ) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [hfP P.1 (hSp P.1 P.2)]
          have hw : w.logCardDef_9 (w.auxDef_7721 P.1 (hSp P.1 P.2)) = Real.log ((P.1 : ℕ) : ℝ) / Fintype.card w.D := rfl
          rw [hw]
          field_simp
      _ = (Fintype.card w.D : ℝ) * ∑ q ∈ s, w.logCardDef_9 q * w.auxDef_958 q y' z' ρ := by
          rw [Finset.sum_image hinj, Finset.mul_sum]
  have h_step_11705 : ∑ P ∈ ω.S, f P * Real.log P ≤
      (Fintype.card w.D : ℝ) * (B + B' + w.aux_sym_9065 * ρ * Real.log (2 * ρ / (δ / 40))) := by
    rw [h_step_29117]
    have k := key s
    exact mul_le_mul_of_nonneg_left (by linarith) hcard0.le
  have aux_sym_1068 := ω.lt_of_log_sum_lem f aux_sym_706 h_step_30515 h_step_11705
  have hε := le_of_log_lem_30 hS hδ h_step_4685 h_step_42511 hB0 h_step_35633 hB hB' h_step_14704 aux_sym_5417 hc0 hc hcard0.le (hdc.trans hc) hΛ
  refine AuxNs26.AuxNs6603.mono ω aux_sym_1068 hε fun P h_step_32314 hP => ?_
  have h_step_26596 := hSp P h_step_32314
  have hP' : f P < δ ^ 2 / (32 * ρ) := hP
  rw [hfP P h_step_26596] at hP'
  obtain ⟨-, hb1, hb2⟩ := dist_le_lem_271 w (w.auxDef_7721 P h_step_26596) aux_sym_10730 aux_sym_403 h_step_4685
  simp only [aux_sym_4429 w h_step_26596]
  have hfK : 8 * ρ * w.auxDef_958 (w.auxDef_7721 P h_step_26596) y' z' ρ < δ ^ 2 / 4 := by
    have h1 := mul_lt_mul_of_pos_left hP' (by positivity : (0 : ℝ) < 8 * ρ)
    have h2 : 8 * ρ * (δ ^ 2 / (32 * ρ)) = δ ^ 2 / 4 := by field_simp; ring
    linarith
  have h_step_52497 : dist (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) y') (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) y) ≤ 2 * (δ / 40) :=
    (AuxStruct6.aux_lem_20003 (h := w.toAuxStruct6) (p := w.auxDef_7721 P h_step_26596) y' y).trans aux_sym_8322
  have h_step_28515 : dist (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) z') (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) z) ≤ 2 * (δ / 40) :=
    (AuxStruct6.aux_lem_20003 (h := w.toAuxStruct6) (p := w.auxDef_7721 P h_step_26596) z' z).trans aux_sym_9322
  constructor
  · have h1 : dist (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) (y' ⊞₂ z').aux_sym_2728) (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) (y' ⊞₂ z')) ≤
        8 * (δ / 40) := by
      refine (AuxStruct6.aux_lem_20003 (h := w.toAuxStruct6) (p := w.auxDef_7721 P h_step_26596) _ _).trans ?_
      have := dist_triangle (y' ⊞₂ z').aux_sym_2728 (y ⊞₂ z) (y' ⊞₂ z')
      have := dist_comm (y ⊞₂ z) (y' ⊞₂ z')
      linarith
    have h2 : dist (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) (y' ⊞₂ z'))
        (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) y' ⊞₂ w.auxDef_6224 (w.auxDef_7721 P h_step_26596) z') < δ / 2 := by
      have hsq : dist (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) (y' ⊞₂ z'))
          (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) y' ⊞₂ w.auxDef_6224 (w.auxDef_7721 P h_step_26596) z') ^ 2 < (δ / 2) ^ 2 := by
        nlinarith [hb1]
      exact (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have h3 := aux_sym_10020.dist_lem_19 (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) y') (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) z')
      (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) y) (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) z)
    have := dist_triangle4 (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) (y' ⊞₂ z').aux_sym_2728) (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) (y' ⊞₂ z'))
      (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) y' ⊞₂ w.auxDef_6224 (w.auxDef_7721 P h_step_26596) z')
      (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) y ⊞₂ w.auxDef_6224 (w.auxDef_7721 P h_step_26596) z)
    have h_step_54981 : dist (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) y' ⊞₂ w.auxDef_6224 (w.auxDef_7721 P h_step_26596) z')
        (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) y ⊞₂ w.auxDef_6224 (w.auxDef_7721 P h_step_26596) z) ≤
        dist (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) y') (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) y) +
          dist (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) z') (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) z) := h3
    show dist (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) (y' ⊞₂ z').aux_sym_2728)
      (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) y ⊞₂ w.auxDef_6224 (w.auxDef_7721 P h_step_26596) z) ≤ δ
    linarith
  · have hD := dist_nonneg (x := w.auxDef_6224 (w.auxDef_7721 P h_step_26596) y') (y := w.auxDef_6224 (w.auxDef_7721 P h_step_26596) z')
    have hsq : dist y' z' ^ 2 < (dist (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) y') (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) z') + δ / 2) ^ 2 := by
      nlinarith [hb2]
    have hle : dist y' z' < dist (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) y') (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) z') + δ / 2 :=
      (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have t1 := dist_triangle4 y y' z' z
    have t2 := dist_triangle4 (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) y') (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) y)
      (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) z) (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) z')
    have c1 := dist_comm y y'
    have c2 := dist_comm z' z
    have aux_sym_10146 := dist_comm (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) z) (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) z')
    show dist y z ≤ dist (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) y) (w.auxDef_6224 (w.auxDef_7721 P h_step_26596) z) + δ
    linarith

end aux_sym_9833.Field.AuxNs305

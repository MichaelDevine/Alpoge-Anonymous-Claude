module
public import Proofs.Measure.MeasureZmodFilter22
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
import Proofs.Measure.MeasureSubgroupTendstoDefs2
import Proofs.Topology.SubgroupFilterDistLe
import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs1884

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

theorem zmod_lem_110 (q q' : ℕ) [NeZero q] [NeZero q'] :
    AuxNs234 (fun a : ZMod q × ZMod q' => a.1 - ((a.2.val : ℕ) : ZMod q)) := by
  intro c
  let e : {a : ZMod q × ZMod q' // a.1 - ((a.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun a => a.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod q), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, hp⟩
        subst hp
        exact Subtype.ext (Prod.ext (by simp) rfl)
      right_inv := fun x => rfl }
  rw [(Nat.card_congr e).trans Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem aux_le_lem_2457 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {dA d D' : ℝ} (h_step_8017 : dA ≤ 2 * aux_sym_7357.aux_decl_302 sc 2) (aux_sym_6653 : 0 ≤ d)
    (h_step_485 : 0 ≤ D') (hD' : D' ≤ sc.T ^ (1 / 100 : ℝ))
    (hd : d ^ 2 ≤ sc.T ^ (1 / 100 : ℝ) * aux_sym_7357.aux_decl_302 sc 2 +
      4 * aux_sym_7357.aux_decl_302 sc 3 * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * aux_sym_7357.aux_decl_302 sc 2) + 4 * aux_sym_7357.aux_decl_302 sc 3 ^ 2) :
    dA + d ≤ aux_sym_7357.aux_decl_302 sc 4 := by
  have aux_sym_4786 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_step_41466 : 0 < sc.T := lt_of_lt_of_le (by positivity) aux_sym_4786
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_4786
  set u : ℝ := sc.T ^ (1 / 8100 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have hu0 : 0 < u := by linarith
  have aux_sym_5406 : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 8100) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_step_41466.le]
    congr 1
    ring
  have h2 : aux_sym_7357.aux_decl_302 sc 2 = (u ^ 900)⁻¹ := by
    rw [← aux_sym_5406, ← Real.rpow_neg h_step_41466.le]
    unfold aux_sym_7357.aux_decl_302
    norm_num
  have h3 : aux_sym_7357.aux_decl_302 sc 3 = (u ^ 300)⁻¹ := by
    rw [← aux_sym_5406, ← Real.rpow_neg h_step_41466.le]
    unfold aux_sym_7357.aux_decl_302
    norm_num
  have h4 : aux_sym_7357.aux_decl_302 sc 4 = (u ^ 100)⁻¹ := by
    rw [← aux_sym_5406, ← Real.rpow_neg h_step_41466.le]
    unfold aux_sym_7357.aux_decl_302
    norm_num
  have h_step_40367 : sc.T ^ (1 / 100 : ℝ) = u ^ 81 := by
    rw [← aux_sym_5406]
    norm_num
  have h_step_73 : sc.T = u ^ 8100 := by
    rw [← aux_sym_5406]
    norm_num
  have aux_sym_10106 : (6 : ℝ) ≤ u ^ 9 := by
    by_contra hlt
    push_neg at hlt
    have e1 : (u ^ 9) ^ 900 ≤ 6 ^ 900 := pow_le_pow_left₀ (by positivity) hlt.le 900
    have aux_sym_7858 : (6 : ℝ) ^ 900 < 10 ^ 5000 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h_step_23329 : sc.T < sc.T :=
      calc sc.T = u ^ 8100 := h_step_73
        _ = (u ^ 9) ^ 900 := by rw [← pow_mul]
        _ ≤ 6 ^ 900 := e1
        _ < 10 ^ 5000 := aux_sym_7858
        _ ≤ sc.T := aux_sym_4786
    exact lt_irrefl _ h_step_23329
  set a : ℝ := (u ^ 109)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have aux_sym_2090 : a ^ 2 = (u ^ 218)⁻¹ := by rw [ha, inv_pow, ← pow_mul]
  have hinv : ∀ m n : ℕ, n ≤ m → (u ^ m)⁻¹ ≤ (u ^ n)⁻¹ := fun m n hnm =>
    inv_anti₀ (pow_pos hu0 n) (pow_le_pow_right₀ hu1 hnm)
  have hsq : √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * aux_sym_7357.aux_decl_302 sc 2) ≤ 2 * u ^ 81 := by
    have aux_sym_8433 : D' ^ 2 ≤ (u ^ 81) ^ 2 := pow_le_pow_left₀ h_step_485 (by rwa [h_step_40367] at hD') 2
    have hs1 : sc.T ^ (1 / 100 : ℝ) * aux_sym_7357.aux_decl_302 sc 2 ≤ 1 := by
      rw [h_step_40367, h2, show u ^ 900 = u ^ 81 * u ^ 819 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity),
        one_mul]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
    have h_step_546 : 1 ≤ u ^ 81 := one_le_pow₀ hu1
    calc √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * aux_sym_7357.aux_decl_302 sc 2) ≤ √((2 * u ^ 81) ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith
      _ = 2 * u ^ 81 := Real.sqrt_sq (by positivity)
  have t1 : sc.T ^ (1 / 100 : ℝ) * aux_sym_7357.aux_decl_302 sc 2 ≤ a ^ 2 := by
    rw [h_step_40367, h2, aux_sym_2090, show u ^ 900 = u ^ 81 * u ^ 819 by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
    exact hinv 819 218 (by norm_num)
  have t2 : 4 * aux_sym_7357.aux_decl_302 sc 3 * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * aux_sym_7357.aux_decl_302 sc 2) ≤ 8 * a ^ 2 := by
    have e1 : aux_sym_7357.aux_decl_302 sc 3 * (2 * u ^ 81) = 2 * (u ^ 219)⁻¹ := by
      rw [h3, show u ^ 300 = u ^ 219 * u ^ 81 by ring, mul_inv]
      field_simp
    have e2 : (u ^ 219)⁻¹ ≤ a ^ 2 := by
      rw [aux_sym_2090]
      exact hinv 219 218 (by norm_num)
    have aux_sym_7858 : 0 ≤ aux_sym_7357.aux_decl_302 sc 3 := by rw [h3]; positivity
    have := mul_le_mul_of_nonneg_left hsq aux_sym_7858
    nlinarith
  have aux_sym_9222 : 4 * aux_sym_7357.aux_decl_302 sc 3 ^ 2 ≤ 4 * a ^ 2 := by
    have e2 : aux_sym_7357.aux_decl_302 sc 3 ≤ a := by rw [h3, ha]; exact hinv 300 109 (by norm_num)
    have aux_sym_7858 : 0 ≤ aux_sym_7357.aux_decl_302 sc 3 := by rw [h3]; positivity
    nlinarith
  have h_step_44035 : d ≤ 4 * a := by
    have : d ^ 2 ≤ (4 * a) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ aux_sym_6653 (by positivity) two_ne_zero).mp this
  have h_step_19871 : dA ≤ 2 * a := by
    have : aux_sym_7357.aux_decl_302 sc 2 ≤ a := by rw [h2, ha]; exact hinv 900 109 (by norm_num)
    linarith
  have h_step_19117 : 6 * a ≤ aux_sym_7357.aux_decl_302 sc 4 := by
    rw [h4, ha, show u ^ 109 = u ^ 100 * u ^ 9 by ring, mul_inv]
    have aux_sym_989 : 0 < (u ^ 9)⁻¹ := by positivity
    have hb : 6 * (u ^ 9)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact aux_sym_10106
    have hc0 : 0 < (u ^ 100)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hb hc0.le]
  linarith

theorem aux_le_lem_10371 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {D N : ℝ} (hD0 : 0 ≤ D)
    (hN : N ≤ 10 * sc.T ^ (1 / 2000 : ℝ) + D)
    (hD : D ^ 2 ≤ (2 * aux_sym_7357.aux_decl_302 sc 4 + aux_sym_7357.aux_decl_302 sc 2) * N + aux_sym_7357.aux_decl_302 sc 3) :
    D ≤ aux_sym_7357.aux_decl_302 sc 5 := by
  have aux_sym_4786 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_step_41466 : 0 < sc.T := lt_of_lt_of_le (by positivity) aux_sym_4786
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_4786
  set u : ℝ := sc.T ^ (1 / 486000 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have hu0 : 0 < u := by linarith
  have aux_sym_5406 : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 486000) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_step_41466.le]
    congr 1
    ring
  have h2 : aux_sym_7357.aux_decl_302 sc 2 = (u ^ 54000)⁻¹ := by
    rw [← aux_sym_5406, ← Real.rpow_neg h_step_41466.le]
    unfold aux_sym_7357.aux_decl_302
    norm_num
  have h3 : aux_sym_7357.aux_decl_302 sc 3 = (u ^ 18000)⁻¹ := by
    rw [← aux_sym_5406, ← Real.rpow_neg h_step_41466.le]
    unfold aux_sym_7357.aux_decl_302
    norm_num
  have h4 : aux_sym_7357.aux_decl_302 sc 4 = (u ^ 6000)⁻¹ := by
    rw [← aux_sym_5406, ← Real.rpow_neg h_step_41466.le]
    unfold aux_sym_7357.aux_decl_302
    norm_num
  have h5 : aux_sym_7357.aux_decl_302 sc 5 = (u ^ 2000)⁻¹ := by
    rw [← aux_sym_5406, ← Real.rpow_neg h_step_41466.le]
    unfold aux_sym_7357.aux_decl_302
    norm_num
  have h_step_51444 : sc.T ^ (1 / 2000 : ℝ) = u ^ 243 := by
    rw [← aux_sym_5406]
    norm_num
  have h_step_73 : sc.T = u ^ 486000 := by
    rw [← aux_sym_5406]
    norm_num
  have h_step_34886 : (62 : ℝ) ≤ u ^ 1757 := by
    by_contra hlt
    push_neg at hlt
    have e1 : (u ^ 1757) ^ 277 ≤ 62 ^ 277 := pow_le_pow_left₀ (by positivity) hlt.le 277
    have e2 : u ^ 486000 ≤ (u ^ 1757) ^ 277 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hu1 (by norm_num)
    have aux_sym_7858 : (62 : ℝ) ^ 277 < 10 ^ 5000 :=
      calc (62 : ℝ) ^ 277 < 100 ^ 277 := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num)
        _ = 10 ^ 554 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h_step_23329 : sc.T < sc.T :=
      calc sc.T = u ^ 486000 := h_step_73
        _ ≤ (u ^ 1757) ^ 277 := e2
        _ ≤ 62 ^ 277 := e1
        _ < 10 ^ 5000 := aux_sym_7858
        _ ≤ sc.T := aux_sym_4786
    exact lt_irrefl _ h_step_23329
  have hinv : ∀ m n : ℕ, n ≤ m → (u ^ m)⁻¹ ≤ (u ^ n)⁻¹ := fun m n hnm =>
    inv_anti₀ (pow_pos hu0 n) (pow_le_pow_right₀ hu1 hnm)
  set e : ℝ := (u ^ 2000)⁻¹ with he
  set f : ℝ := (u ^ 5757)⁻¹ with hf
  have he0 : 0 < e := by positivity
  have aux_sym_706 : 0 < f := by positivity
  have hef : e ^ 2 = u ^ 1757 * f := by
    rw [he, hf, inv_pow, ← pow_mul]
    field_simp
  have h_step_14989 : 62 * f ≤ e ^ 2 := by rw [hef]; nlinarith
  have aux_sym_4153 : 2 * aux_sym_7357.aux_decl_302 sc 4 + aux_sym_7357.aux_decl_302 sc 2 ≤ 3 * (u ^ 6000)⁻¹ := by
    rw [h4, h2]
    linarith [hinv 54000 6000 (by norm_num)]
  have h_step_43220 : 6 * (u ^ 6000)⁻¹ ≤ e := by
    rw [he, show u ^ 6000 = u ^ 2000 * u ^ 4000 by ring, mul_inv]
    have h_step_32445 : (6 : ℝ) ≤ u ^ 4000 := le_trans (by norm_num) (le_trans h_step_34886 (pow_le_pow_right₀ hu1 (by norm_num)))
    have hb : 6 * (u ^ 4000)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact h_step_32445
    have hc0 : 0 < (u ^ 2000)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hb hc0.le]
  have h_step_488 : (u ^ 6000)⁻¹ * u ^ 243 = f := by
    rw [hf, show u ^ 6000 = u ^ 5757 * u ^ 243 by ring, mul_inv]
    field_simp
  have h3f : aux_sym_7357.aux_decl_302 sc 3 ≤ f := by rw [h3, hf]; exact hinv 18000 5757 (by norm_num)
  have ha0 : 0 ≤ 2 * aux_sym_7357.aux_decl_302 sc 4 + aux_sym_7357.aux_decl_302 sc 2 := by
    rw [h4, h2]; positivity
  have h_step_32204 : 0 ≤ u ^ 243 := by positivity
  by_contra hlt
  push_neg at hlt
  have hN' : (2 * aux_sym_7357.aux_decl_302 sc 4 + aux_sym_7357.aux_decl_302 sc 2) * N ≤ e / 2 * D + 30 * f := by
    have aux_sym_5336 : (2 * aux_sym_7357.aux_decl_302 sc 4 + aux_sym_7357.aux_decl_302 sc 2) * N ≤
        (2 * aux_sym_7357.aux_decl_302 sc 4 + aux_sym_7357.aux_decl_302 sc 2) * (10 * u ^ 243) + (2 * aux_sym_7357.aux_decl_302 sc 4 + aux_sym_7357.aux_decl_302 sc 2) * D := by
      rw [← h_step_51444, ← mul_add]
      exact mul_le_mul_of_nonneg_left hN ha0
    have aux_sym_5555 : (2 * aux_sym_7357.aux_decl_302 sc 4 + aux_sym_7357.aux_decl_302 sc 2) * (10 * u ^ 243) ≤ 30 * f := by
      rw [← h_step_488]
      nlinarith [mul_le_mul_of_nonneg_right aux_sym_4153 h_step_32204]
    have aux_sym_3657 : (2 * aux_sym_7357.aux_decl_302 sc 4 + aux_sym_7357.aux_decl_302 sc 2) * D ≤ e / 2 * D := by
      apply mul_le_mul_of_nonneg_right _ hD0
      linarith
    linarith
  have key : D * (D - e / 2) ≤ 31 * f := by nlinarith
  have low : e * (e / 2) < D * (D - e / 2) := by
    have : e / 2 < D - e / 2 := by linarith
    calc e * (e / 2) < D * (e / 2) := by nlinarith
      _ ≤ D * (D - e / 2) := by nlinarith
  nlinarith

theorem eq_of_nnreal_lem_85 {w : aux_sym_9833.AuxNs1686} {Γ : Type} (X : aux_sym_1797 → Γ) (K : ℝ≥0) (z : w.A.M.F) :
    aux_decl_921 X (K • z) = K • aux_decl_921 X z := by
  have hc := aux_lem_5172 (X := w.A.M.F) X
  have hp := dist_le_lem_121 hc.1 hc.2 z
  refine AuxNs6234.aux_eq_lem_5884 hc.1 hc.2 (hc.1.smul K _ hp.1) (fun y hy => ?_) ?_
  · rw [aux_sym_1725, aux_sym_1725]
    exact mul_le_mul_of_nonneg_left (hp.2.2.1 y hy) K.2
  · rw [aux_eq_lem_14871, aux_sym_3973, show aux_decl_921 X z = AuxNs355.proj {y | aux_sym_34 X y} z from rfl, hp.2.1]
    apply le_of_eq
    ring

theorem le_of_nnreal_lem_91 {w : aux_sym_9833.AuxNs1686} (c : ℝ≥0) (A B L v : w.A.M.F) (e : ℝ)
    (h : aux_sym_6129 (A ⊞₂ B) v ≤ aux_sym_6129 L v + e * aux_sym_2804 v) : aux_sym_6129 (c • A ⊞₂ c • B) v ≤ aux_sym_6129 (c • L) v + (c : ℝ) * e * aux_sym_2804 v := by
  rw [← aux_sym_10020.aux_sym_7451, aux_sym_10020.aux_sym_1725, aux_sym_10020.aux_sym_1725]
  have := mul_le_mul_of_nonneg_left h c.2
  calc (c : ℝ) * aux_sym_6129 (A ⊞₂ B) v ≤ (c : ℝ) * (aux_sym_6129 L v + e * aux_sym_2804 v) := this
    _ = (c : ℝ) * aux_sym_6129 L v + (c : ℝ) * e * aux_sym_2804 v := by ring

theorem le_of_nnreal_lem_8 {w : aux_sym_9833.AuxNs1686} (c : ℝ≥0) (Q L : w.A.M.F) (d : ℝ)
    (h : aux_sym_2804 L ^ 2 - d ≤ aux_sym_6129 Q L) : aux_sym_2804 (c • L) ^ 2 - (c : ℝ) ^ 2 * d ≤ aux_sym_6129 (c • Q) (c • L) := by
  rw [aux_sym_10020.aux_eq_lem_14871, aux_sym_10020.aux_sym_3973]
  have := mul_le_mul_of_nonneg_left h (sq_nonneg (c : ℝ))
  calc ((c : ℝ) * aux_sym_2804 L) ^ 2 - (c : ℝ) ^ 2 * d = (c : ℝ) ^ 2 * (aux_sym_2804 L ^ 2 - d) := by ring
    _ ≤ (c : ℝ) ^ 2 * aux_sym_6129 Q L := this
    _ = (c : ℝ) * (c : ℝ) * aux_sym_6129 Q L := by ring

end aux_sym_10207.AuxNs77.AuxNs1884

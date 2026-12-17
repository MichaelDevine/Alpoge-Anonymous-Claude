module

public import Proofs.Measure.MeasureZmodExp8
import Proofs.Measure.MeasureZmodFinsetLe
import Proofs.Finset.ExpLogFinsetLe25
import Proofs.ZMod.ZmodFinsetCardEq11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838.aux_sym_6449

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : aux_sym_6449 Pl h_step_43816 σ)

section aux_sym_9908

variable {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem aux_sym_1663 {v : ℤ} (aux_sym_6589 : 0 ≤ v) (X : Box q) (π : Pl) (h : v * q (e.lo π) ≤ q (e.up π)) :
    e.aux_sym_30 v X π = 0 ∨ e.aux_sym_30 v X π = 1 := by
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 : ((X (e.up π)).val : ℤ) < q (e.up π) := by exact_mod_cast ZMod.val_lt _
  have h2 : ((X (e.lo π)).val : ℤ) < q (e.lo π) := by exact_mod_cast ZMod.val_lt _
  have h3 : v * ((X (e.lo π)).val : ℤ) ≤ q (e.up π) := le_trans (mul_le_mul_of_nonneg_left h2.le aux_sym_6589) h
  have aux_sym_1930 : 0 ≤ ((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ) :=
    add_nonneg (by positivity) (mul_nonneg aux_sym_6589 (by positivity))
  have aux_sym_6653 := Int.ediv_nonneg aux_sym_1930 hU.le
  have aux_sym_5488 : (((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ)) / (q (e.up π) : ℤ) < 2 :=
    Int.ediv_lt_of_lt_mul hU (by linarith)
  unfold aux_sym_30
  omega

theorem aux_eq_lem_5079 {v : ℤ} (aux_sym_6589 : 0 ≤ v) (X : Box q) (π : Pl) (h : v * q (e.lo π) ≤ q (e.up π)) :
    ((e.aux_sym_6877 v X π : ℕ) : ℤ) = e.aux_sym_30 v X π := by
  rcases e.aux_sym_1663 aux_sym_6589 X π h with h' | h' <;> simp [aux_sym_6877, h']

theorem aux_bijective_lem_29 {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] (ha : e.AuxNs1035 a q) (wi : ℤ) :
    Function.Bijective (e.ex (q := q) a wi) :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨ZmodFinsetNs7.aux_injective_lem_206 e ha wi, ZmodFinsetNs7.card_eq_lem_131 e ha⟩

private theorem aux_sym_8636 (a : ℕ) (π : Pl) : e.aux_sym_4055 a q (e.up π) = a * q (e.up π) := by
  simp [aux_sym_4055, aux_sym_6449.up]

private theorem aux_sym_1770 (a : ℕ) (π : Pl) : e.aux_sym_4055 a q (e.lo π) = q (e.lo π) / a := by
  simp [aux_sym_4055, aux_sym_6449.lo]

private theorem aux_eq_lem_1656 (a : ℕ) (wi : ℤ) (X' : Box (e.aux_sym_4055 a q)) (π : Pl) :
    e.ex a wi X' (e.up π) = ((e.auxDef_11200 a wi X' π : ℤ) : ZMod (q (e.up π))) := by
  simp [ex, aux_sym_6449.up]

private theorem aux_lem_1198 (a : ℕ) (wi : ℤ) (X' : Box (e.aux_sym_4055 a q)) (π : Pl) :
    e.ex a wi X' (e.lo π) = ((e.auxDef_2378 a X' π : ℕ) : ZMod (q (e.lo π))) := by
  simp [ex, aux_sym_6449.lo]

private theorem aux_lt_lem_692 {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] (ha : e.AuxNs1035 a q) (X' : Box (e.aux_sym_4055 a q)) (π : Pl) :
    e.auxDef_2378 a X' π < q (e.lo π) := by
  have h_step_48525 : (X' (e.lo π)).val < q (e.lo π) / a := lt_of_lt_of_eq (ZMod.val_lt _) (e.aux_sym_1770 a π)
  unfold auxDef_2378
  have h2 : (X' (e.up π)).val % a < a := Nat.mod_lt _ (by have := ha.1; omega)
  have h3 : a * ((X' (e.lo π)).val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left _ h_step_48525
  have h4 : a * (q (e.lo π) / a) ≤ q (e.lo π) := Nat.mul_div_le _ _
  rw [Nat.mul_add, mul_one] at h3
  omega

private theorem aux_lt_lem_850 {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] {wi : ℤ} (hw : 0 ≤ wi) (X' : Box (e.aux_sym_4055 a q))
    (π : Pl) : e.auxDef_11200 a wi X' π < q (e.up π) := by
  have hL : (X' (e.up π)).val < a * q (e.up π) := lt_of_lt_of_eq (ZMod.val_lt _) (e.aux_sym_8636 a π)
  have h_step_20551 : (X' (e.up π)).val / a < q (e.up π) := Nat.div_lt_of_lt_mul hL
  have h_step_54711 : (((X' (e.up π)).val / a : ℕ) : ℤ) < q (e.up π) := by exact_mod_cast h_step_20551
  have h0 : (0 : ℤ) ≤ wi * (e.auxDef_2378 a X' π : ℤ) := mul_nonneg hw (by positivity)
  unfold auxDef_11200
  have : (0 : ℤ) ≤ ((X' (e.lo π)).val : ℤ) := by positivity
  linarith

private theorem aux_eq_lem_6450 {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] (ha : e.AuxNs1035 a q) (wi : ℤ) (X' : Box (e.aux_sym_4055 a q))
    (π : Pl) : e.auxDef_13210 a wi X' π = -(e.auxDef_11200 a wi X' π / q (e.up π)) := by
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have aux_sym_4153 : (0 : ℤ) < a := by exact_mod_cast ha.1
  have hlo : ((e.ex a wi X' (e.lo π)).val : ℤ) = e.auxDef_2378 a X' π := by
    rw [e.aux_lem_1198, ZMod.val_natCast_of_lt (e.aux_lt_lem_692 ha X' π)]
  have aux_sym_10764 : ((e.ex a wi X' (e.up π)).val : ℤ) = e.auxDef_11200 a wi X' π % q (e.up π) := by
    rw [e.aux_eq_lem_1656, ZMod.val_intCast]
  have hL : ((X' (e.up π)).val : ℤ) =
      a * (((X' (e.up π)).val / a : ℕ) : ℤ) + (((X' (e.up π)).val % a : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod _ _).symm
  unfold auxDef_13210
  rw [hlo, aux_sym_10764]
  have hnum : (a : ℤ) * (e.auxDef_11200 a wi X' π % q (e.up π) + wi * e.auxDef_2378 a X' π) + e.auxDef_2378 a X' π -
      ((X' (e.up π)).val : ℤ) = ((a : ℤ) * q (e.up π)) * (-(e.auxDef_11200 a wi X' π / q (e.up π))) := by
    rw [Int.emod_def, hL]
    simp only [auxDef_11200, auxDef_2378]
    push_cast
    ring
  rw [hnum, Int.mul_ediv_cancel_left _ (mul_pos aux_sym_4153 hU).ne']

theorem aux_le_lem_7080 {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] (ha : e.AuxNs1035 a q) {wi : ℤ} (hw : 0 ≤ wi)
    (X' : Box (e.aux_sym_4055 a q)) (π : Pl) (hwq : wi * q (e.lo π) ≤ q (e.up π)) (hq : q (e.lo π) ≤ q (e.up π)) :
    0 ≤ e.auxDef_13210 a wi X' π ∧ e.auxDef_13210 a wi X' π ≤ 2 := by
  rw [e.aux_eq_lem_6450 ha wi X' π]
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hy1 := e.aux_lt_lem_850 hw X' π
  have hx : (X' (e.lo π)).val < q (e.lo π) :=
    lt_of_lt_of_le (lt_of_lt_of_eq (ZMod.val_lt _) (e.aux_sym_1770 a π)) (Nat.div_le_self _ _)
  have aux_sym_8976 := e.aux_lt_lem_692 ha X' π
  have hx' : ((X' (e.lo π)).val : ℤ) < q (e.up π) := by
    have h0 := lt_of_lt_of_le hx hq
    exact_mod_cast h0
  have hwl : wi * (e.auxDef_2378 a X' π : ℤ) ≤ q (e.up π) :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast aux_sym_8976.le) hw) hwq
  have hy2 : -(2 * (q (e.up π) : ℤ)) < e.auxDef_11200 a wi X' π := by
    unfold auxDef_11200
    have : (0 : ℤ) ≤ (((X' (e.up π)).val / a : ℕ) : ℤ) := by positivity
    linarith
  set y := e.auxDef_11200 a wi X' π
  have hr0 : 0 ≤ y % (q (e.up π) : ℤ) := Int.emod_nonneg _ hU.ne'
  have hr1 : y % (q (e.up π) : ℤ) < q (e.up π) := Int.emod_lt_of_pos _ hU
  rw [Int.emod_def] at hr0 hr1
  set d := y / (q (e.up π) : ℤ)
  constructor
  · by_contra h
    have h1 : 1 ≤ d := by omega
    nlinarith
  · by_contra h
    have h1 : d ≤ -3 := by omega
    nlinarith

theorem aux_eq_lem_7389 {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] (ha : e.AuxNs1035 a q) {wi : ℤ} (hw : 0 ≤ wi)
    (X' : Box (e.aux_sym_4055 a q)) (π : Pl) (hwq : wi * q (e.lo π) ≤ q (e.up π)) (hq : q (e.lo π) ≤ q (e.up π)) :
    ((e.aux_sym_9978 a wi X' π : ℕ) : ℤ) = e.auxDef_13210 a wi X' π := by
  have h := e.aux_le_lem_7080 ha hw X' π hwq hq
  have : e.auxDef_13210 a wi X' π = 0 ∨ e.auxDef_13210 a wi X' π = 1 ∨ e.auxDef_13210 a wi X' π = 2 := by omega
  rcases this with h' | h' | h' <;> simp [aux_sym_9978, h']

private theorem aux_eq_lem_4678 {A B : aux_sym_1797 → Prop} (h : ∀ o, A o ↔ B o) : aux_sym_297 A = aux_sym_297 B := by
  rw [show A = B from funext fun o => propext (h o)]

theorem aux_ne_zero_lem_988 {v : ℤ} {Hn J : ℝ} (aux_sym_6589 : 0 ≤ v) (h_step_738 : (v : ℝ) ≤ Hn) (aux_sym_5952 : 1 ≤ J) (X : aux_sym_1797 → Box q)
    (hX : AuxNs2909 X) (π : Pl) (hq : Hn * J * q (e.lo π) ≤ q (e.up π)) :
    aux_sym_297 (fun o => e.aux_sym_30 v (X o) π ≠ 0) ≤ 2 / J := by
  have aux_sym_8036 : e.up π ≠ e.lo π := by simp [aux_sym_6449.up, aux_sym_6449.lo]
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h_step_48820 : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg aux_sym_6589
  have hiff : ∀ o, e.aux_sym_30 v (X o) π ≠ 0 ↔ q (e.up π) ≤ (X o (e.up π)).val + v.toNat * (X o (e.lo π)).val := by
    intro o
    have hnum : ((X o (e.up π)).val : ℤ) + v * ((X o (e.lo π)).val : ℤ) =
        (((X o (e.up π)).val + v.toNat * (X o (e.lo π)).val : ℕ) : ℤ) := by push_cast; rw [h_step_48820]
    unfold aux_sym_30
    rw [hnum]
    constructor
    · intro h_step_10306
      by_contra hlt
      rw [not_le] at hlt
      exact h_step_10306 (Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hlt))
    · intro aux_sym_1561 h0
      have h1 := Int.ediv_le_ediv hU (show ((q (e.up π) : ℕ) : ℤ) ≤
        (((X o (e.up π)).val + v.toNat * (X o (e.lo π)).val : ℕ) : ℤ) by exact_mod_cast aux_sym_1561)
      rw [Int.ediv_self hU.ne', h0] at h1
      omega
  have hcg : (fun o => e.aux_sym_30 v (X o) π ≠ 0) =
      (fun o => q (e.up π) ≤ (X o (e.up π)).val + v.toNat * (X o (e.lo π)).val) :=
    funext fun o => propext (hiff o)
  rw [hcg]
  refine (MeasureZmodNs122.le_of_zmod_lem_70 (fun o => X o (e.up π)) (fun o => X o (e.lo π))
    (MeasureZmodNs122.aux_lem_20835 X hX aux_sym_8036) (fun b => v.toNat * b.val) (G := v.toNat * q (e.lo π))
    (fun b => Nat.mul_le_mul_left _ (ZMod.val_lt b).le)).trans ?_
  have h_step_714 : ((v.toNat : ℕ) : ℝ) = (v : ℝ) := by exact_mod_cast h_step_48820
  have h_step_35628 : (0 : ℝ) < J := by linarith
  have hU' : (0 : ℝ) < q (e.up π) := by exact_mod_cast hU
  rw [div_le_div_iff₀ hU' h_step_35628]
  push_cast
  rw [h_step_714]
  have hlo : (0 : ℝ) ≤ q (e.lo π) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h_step_738 (mul_nonneg hlo h_step_35628.le)]

theorem aux_ne_zero_lem_207 {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] (ha : e.AuxNs1035 a q) (aux_sym_2090 : a ≤ 2) {wi : ℤ}
    {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (h_step_6656 : 1 ≤ Hn) (aux_sym_5952 : 1 ≤ J) (X' : aux_sym_1797 → Box (e.aux_sym_4055 a q))
    (hX : AuxNs2909 X') (π : Pl) (hq : Hn * J * q (e.lo π) ≤ q (e.up π)) :
    aux_sym_297 (fun o => e.auxDef_13210 a wi (X' o) π ≠ 0) ≤ 2 / J := by
  have aux_sym_8036 : e.up π ≠ e.lo π := by simp [aux_sym_6449.up, aux_sym_6449.lo]
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have ha0 : 0 < a := ha.1
  have hwn : ((wi.toNat : ℕ) : ℤ) = wi := Int.toNat_of_nonneg hw
  set w' := wi.toNat
  have hP : ∀ o, e.auxDef_13210 a wi (X' o) π ≠ 0 →
      (X' o (e.up π)).val < ((X' o (e.lo π)).val + w' * (a * (X' o (e.lo π)).val + a)) * a := by
    intro o h
    rw [e.aux_eq_lem_6450 ha wi (X' o) π] at h
    have hy1 := e.aux_lt_lem_850 hw (X' o) π
    have hneg : e.auxDef_11200 a wi (X' o) π < 0 := by
      by_contra aux_sym_1561
      rw [not_lt] at aux_sym_1561
      exact h (by rw [Int.ediv_eq_zero_of_lt aux_sym_1561 hy1, neg_zero])
    have aux_sym_8976 : e.auxDef_2378 a (X' o) π ≤ a * (X' o (e.lo π)).val + a := by
      unfold auxDef_2378
      have := Nat.mod_lt (X' o (e.up π)).val ha0
      omega
    have h_step_7295 : wi * (e.auxDef_2378 a (X' o) π : ℤ) ≤ wi * ((a * (X' o (e.lo π)).val + a : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast aux_sym_8976) hw
    unfold auxDef_11200 at hneg
    have aux_sym_2075 : (X' o (e.up π)).val / a < (X' o (e.lo π)).val + w' * (a * (X' o (e.lo π)).val + a) := by
      have : ((((X' o (e.up π)).val / a : ℕ) : ℤ)) <
          (((X' o (e.lo π)).val + w' * (a * (X' o (e.lo π)).val + a) : ℕ) : ℤ) := by
        push_cast
        rw [hwn]
        push_cast at h_step_7295 hneg ⊢
        linarith
      exact_mod_cast this
    exact (Nat.div_lt_iff_lt_mul ha0).1 aux_sym_2075
  have hg : ∀ x : ZMod (e.aux_sym_4055 a q (e.lo π)),
      (x.val + w' * (a * x.val + a)) * a ≤ (q (e.lo π) + w' * q (e.lo π)) * a := by
    intro x
    have h1 : x.val < q (e.lo π) / a := lt_of_lt_of_eq (ZMod.val_lt _) (e.aux_sym_1770 a π)
    have h2 : a * (x.val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left _ h1
    have h3 : a * (q (e.lo π) / a) ≤ q (e.lo π) := Nat.mul_div_le _ _
    have h4 : x.val ≤ q (e.lo π) := le_trans h1.le (Nat.div_le_self _ _)
    rw [Nat.mul_add, mul_one] at h2
    apply Nat.mul_le_mul_right
    exact Nat.add_le_add h4 (Nat.mul_le_mul_left _ (by omega))
  refine (MeasureZmodNs122.le_of_zmod_lem_17 (fun o => X' o (e.up π)) (fun o => X' o (e.lo π))
    (MeasureZmodNs122.aux_lem_20835 X' hX aux_sym_8036) _ hg hP).trans ?_
  rw [e.aux_sym_8636 a π]
  have hwr : ((w' : ℕ) : ℝ) = (wi : ℝ) := by exact_mod_cast hwn
  have h_step_35628 : (0 : ℝ) < J := by linarith
  have hU' : (0 : ℝ) < q (e.up π) := by exact_mod_cast hU
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha0
  have haU : (0 : ℝ) < ((a * q (e.up π) : ℕ) : ℝ) := by
    have h0 : (0 : ℝ) < (a : ℝ) * q (e.up π) := mul_pos (by linarith) hU'
    exact_mod_cast h0
  rw [div_le_div_iff₀ haU h_step_35628]
  push_cast
  rw [hwr]
  have hlo : (0 : ℝ) ≤ q (e.lo π) := Nat.cast_nonneg _
  have h1 : (1 + (wi : ℝ)) * ((q (e.lo π) : ℝ) * J) ≤ 2 * Hn * ((q (e.lo π) : ℝ) * J) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hlo h_step_35628.le)
  have h2 : (1 + (wi : ℝ)) * ((q (e.lo π) : ℝ) * J) ≤ 2 * (q (e.up π) : ℝ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ a)]

theorem log_card_le_lem_58 {v : ℤ} {Hn J : ℝ} (aux_sym_6589 : 0 ≤ v) (h_step_738 : (v : ℝ) ≤ Hn) (aux_sym_5952 : 4 ≤ J) (X : aux_sym_1797 → Box q)
    (hX : AuxNs2909 X) (hq : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) :
    H (fun o => e.aux_sym_6877 v (X o)) ≤ Fintype.card Pl * (10 * Real.log J / J) := by
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  refine ExpLogNs18.aux_le_lem_6989 (c := 1) (by norm_num) (fun o => e.aux_sym_6877 v (X o)) (hX.1.comp (e.aux_sym_6877 v)) aux_sym_5952
    fun π => ?_
  rw [aux_eq_lem_4678 (fun o => show e.aux_sym_6877 v (X o) π ≠ 0 ↔ e.aux_sym_30 v (X o) π ≠ 0 by
    unfold aux_sym_6877; split_ifs with h <;> simp [h])]
  exact e.aux_ne_zero_lem_988 aux_sym_6589 h_step_738 hJ1 X hX π (hq π)

theorem log_card_le_lem_40 {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] (ha : e.AuxNs1035 a q) (aux_sym_2090 : a ≤ 2) {wi : ℤ}
    {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (h_step_6656 : 1 ≤ Hn) (aux_sym_5952 : 4 ≤ J) (X' : aux_sym_1797 → Box (e.aux_sym_4055 a q))
    (hX : AuxNs2909 X') (hq : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) :
    H (fun o => e.aux_sym_9978 a wi (X' o)) ≤ Fintype.card Pl * (10 * Real.log J / J) := by
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  refine ExpLogNs18.aux_le_lem_6989 (c := 2) le_rfl (fun o => e.aux_sym_9978 a wi (X' o)) (hX.1.comp (e.aux_sym_9978 a wi)) aux_sym_5952
    fun π => ?_
  rw [aux_eq_lem_4678 (fun o => show e.aux_sym_9978 a wi (X' o) π ≠ 0 ↔ e.auxDef_13210 a wi (X' o) π ≠ 0 by
    unfold aux_sym_9978; split_ifs <;> simp_all)]
  exact e.aux_ne_zero_lem_207 ha aux_sym_2090 hw hwH h_step_6656 hJ1 X' hX π (hq π)

end aux_sym_9908

section Action

variable {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

theorem aux_eq_lem_12520 (v : ℤ) (B : Box Q) (D : Box q) (α : σ) (hα : ¬ e.auxDef_12998 α) :
    e.aux_sym_4519 v (zmodDef_292 B D) α = zmodDef_292 (e.aux_sym_4519 v B) (e.aux_sym_4519 v D) α := by
  simp only [e.aux_eq_lem_869 v _ α hα, zmodDef_292]

theorem zmod_lem_60 (v : ℤ) (B : Box Q) (D : Box q) (π : Pl)
    (hlo : (B (e.lo π)).val + (D (e.lo π)).val < Q (e.lo π)) :
    e.aux_sym_4519 v (zmodDef_292 B D) (e.up π) =
      e.aux_sym_4519 v B (e.up π) + (((e.aux_sym_4519 v D (e.up π)).val : ℕ) : ZMod (Q (e.up π))) +
        ((((q (e.up π) : ℤ) * e.aux_sym_30 v D π : ℤ)) : ZMod (Q (e.up π))) := by
  rw [e.zmod_eq_lem_116, e.zmod_eq_lem_116, e.zmod_eq_lem_116]
  simp only [zmodDef_292]
  have h_step_44928 : (D (e.lo π)).val < Q (e.lo π) := by omega
  have aux_sym_1515 : (B (e.lo π) + (((D (e.lo π)).val : ℕ) : ZMod (Q (e.lo π)))).val =
      (B (e.lo π)).val + (D (e.lo π)).val := by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast_of_lt h_step_44928]
    omega
  rw [aux_sym_1515]
  set z : ℤ := ((D (e.up π)).val : ℤ) + v * ((D (e.lo π)).val : ℤ) with hz
  have h_step_45126 : D (e.up π) + (((v * ((D (e.lo π)).val : ℤ) : ℤ)) : ZMod (q (e.up π))) = ((z : ℤ) : ZMod (q (e.up π))) := by
    rw [hz]; push_cast; rw [ZMod.natCast_zmod_val]
  have h_step_26685 : e.aux_sym_30 v D π = z / (q (e.up π) : ℤ) := rfl
  rw [h_step_45126, h_step_26685]
  have hv' : (((((z : ℤ) : ZMod (q (e.up π))).val : ℕ)) : ZMod (Q (e.up π))) = ((z % (q (e.up π) : ℤ) : ℤ) : ZMod (Q (e.up π))) := by
    rw [← ZMod.val_intCast]; push_cast; rfl
  rw [hv']
  have key : ((z % (q (e.up π) : ℤ) + (q (e.up π) : ℤ) * (z / (q (e.up π) : ℤ)) : ℤ) : ZMod (Q (e.up π))) = ((z : ℤ) : ZMod (Q (e.up π))) := by
    rw [Int.emod_def]; ring_nf
  rw [hz] at key
  push_cast at key ⊢
  linear_combination -key

def auxDef_9496 (a : ℕ) (X' : Box (e.aux_sym_4055 a Q)) (D : Box (e.aux_sym_4055 a q)) (π : Pl) : ℤ :=
  ((((X' (e.up π)).val % a + (D (e.up π)).val % a) / a : ℕ) : ℤ)

theorem zmod_lem_22 {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a Q α)] [∀ α, NeZero (e.aux_sym_4055 a q α)] (h_step_26397 : e.AuxNs1035 a Q)
    (haq : e.AuxNs1035 a q) (wi : ℤ) (X' : Box (e.aux_sym_4055 a Q)) (D : Box (e.aux_sym_4055 a q)) (π : Pl)
    (aux_sym_10764 : (X' (e.up π)).val + (D (e.up π)).val < e.aux_sym_4055 a Q (e.up π))
    (hlo : (X' (e.lo π)).val + (D (e.lo π)).val < e.aux_sym_4055 a Q (e.lo π)) :
    e.ex a wi (zmodDef_292 X' D) (e.lo π) =
      e.ex a wi X' (e.lo π) + ((((e.auxDef_2378 a D π : ℕ) : ℤ) - a * e.auxDef_9496 a X' D π : ℤ) : ZMod (Q (e.lo π))) := by
  rw [ZmodFinsetNs7.aux_lem_1198, ZmodFinsetNs7.aux_lem_1198, ← Int.cast_natCast (e.auxDef_2378 a (zmodDef_292 X' D) π),
    ZmodFinsetNs7.aux_eq_lem_374 e X' D π aux_sym_10764 hlo]
  unfold auxDef_9496
  push_cast
  ring

theorem zmod_lem_14 {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a Q α)] [∀ α, NeZero (e.aux_sym_4055 a q α)] (h_step_26397 : e.AuxNs1035 a Q)
    (haq : e.AuxNs1035 a q) (wi : ℤ) (X' : Box (e.aux_sym_4055 a Q)) (D : Box (e.aux_sym_4055 a q)) (π : Pl)
    (aux_sym_10764 : (X' (e.up π)).val + (D (e.up π)).val < e.aux_sym_4055 a Q (e.up π))
    (hlo : (X' (e.lo π)).val + (D (e.lo π)).val < e.aux_sym_4055 a Q (e.lo π)) :
    e.ex a wi (zmodDef_292 X' D) (e.up π) =
      e.ex a wi X' (e.up π) + ((e.auxDef_11200 a wi D π + e.auxDef_9496 a X' D π * (1 + wi * a) : ℤ) : ZMod (Q (e.up π))) := by
  have ha0 : 0 < a := h_step_26397.1
  have hd := congrArg (Nat.cast : ℕ → ℤ) (ZmodFinsetNs7.aux_eq_lem_1754 (X' (e.up π)).val (D (e.up π)).val a ha0)
  push_cast at hd
  rw [ZmodFinsetNs7.aux_eq_lem_1656, ZmodFinsetNs7.aux_eq_lem_1656]
  have hU : e.auxDef_11200 a wi (zmodDef_292 X' D) π =
      e.auxDef_11200 a wi X' π + (e.auxDef_11200 a wi D π + e.auxDef_9496 a X' D π * (1 + wi * a)) := by
    simp only [auxDef_11200, ZmodFinsetNs7.aux_eq_lem_374 e X' D π aux_sym_10764 hlo, ZmodFinsetNs7.aux_eq_lem_9657 X' D _ aux_sym_10764,
      ZmodFinsetNs7.aux_eq_lem_9657 X' D _ hlo]
    unfold auxDef_9496
    push_cast at hd ⊢
    linear_combination hd
  rw [hU]
  push_cast
  ring

theorem zmod_lem_149 {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a Q α)] [∀ α, NeZero (e.aux_sym_4055 a q α)] (wi : ℤ)
    (X' : Box (e.aux_sym_4055 a Q)) (D : Box (e.aux_sym_4055 a q)) (i : h_step_43816)
    (h : (X' (e (Sum.inr i))).val + (D (e (Sum.inr i))).val < e.aux_sym_4055 a Q (e (Sum.inr i))) :
    e.ex a wi (zmodDef_292 X' D) (e (Sum.inr i)) =
      e.ex a wi X' (e (Sum.inr i)) + (((D (e (Sum.inr i))).val : ℕ) : ZMod (Q (e (Sum.inr i)))) := by
  have hD : (D (e (Sum.inr i))).val < e.aux_sym_4055 a Q (e (Sum.inr i)) := by omega
  simp only [ex, Equiv.symm_apply_apply, zmodDef_292]
  rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast_of_lt hD]
  · push_cast; rfl
  · exact h

end Action

theorem le_of_zmod_lem_51 {Q q : ℕ} [NeZero Q] [NeZero q] (B : aux_sym_1797 → ZMod Q) (D : aux_sym_1797 → ZMod q)
    (h : AuxNs2909 fun o => (B o, D o)) : aux_sym_297 (fun o => Q ≤ (B o).val + (D o).val) ≤ (q : ℝ) / Q := by
  exact MeasureZmodNs122.le_of_zmod_lem_70 B D h (fun d => d.val) (G := q) (fun d => (ZMod.val_lt d).le)

end aux_sym_10207.aux_sym_5838.aux_sym_6449

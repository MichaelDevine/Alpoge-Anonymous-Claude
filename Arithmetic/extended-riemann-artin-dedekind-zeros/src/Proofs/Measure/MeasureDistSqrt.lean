module

public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureFilterDist28
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureLogFinsetEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355

variable {K : Type} [Field K] (W : AuxStruct53 K) [W.IsDense] {Γ Δ Θ : Type}

namespace Bracket

theorem of_nnreal_lem_124 {c : aux_sym_1797 → Δ} (hc : Loc c) (ρ : ℝ≥0) : aux_sym_34 c (ρ • aux_sym_9505 W c) :=
  (aux_lem_5172 c).1.smul ρ _ (aux_sym_9660 hc)

theorem aux_sym_610 : AuxNs3846 (0 : W.M.F) := fun p _ => by simp

theorem of_nnreal_lem_286 {c : aux_sym_1797 → Δ} (hc : Loc c) (ρ : ℝ≥0) : AuxNs3846 (ρ • aux_sym_9505 W c) :=
  (aux_lem_13361 hc).smul ρ

theorem eq_of_nnreal_lem_416 (y : W.M.F) (m : ℝ≥0) : y ⊞₂ m • y = (1 + m) • y := by
  rw [← aux_sym_2792, one_smul]

theorem eq_of_nnreal_lem_109 {Z : aux_sym_1797 → Θ} {c : aux_sym_1797 → Δ} (hc : Loc c) (hZc : Indep Z c) {x : W.M.F} (h_step_14239 : AuxNs3846 x)
    (hx : aux_sym_34 Z x) (m : ℝ≥0) : (x ⊞₂ aux_sym_9505 W c) ⊞₂ m • aux_sym_9505 W c = x ⊞₂ (1 + m) • aux_sym_9505 W c := by
  have h := (dist_eq_lem_155 hZc h_step_14239 (aux_sym_610 W) (by rwa [aux_sym_4274]) hx (aux_lem_5172 Z).1.zero (aux_sym_9660 (W := W) hc)
    (of_nnreal_lem_124 W hc m)).2.2
  rw [aux_sym_3680, aux_sym_4274] at h
  rw [h, eq_of_nnreal_lem_416]

theorem aux_eq_lem_14292 {Z : aux_sym_1797 → Θ} {c : aux_sym_1797 → Δ} (hc : Loc c) (hZc : Indep Z c) {x : W.M.F} (h_step_14239 : AuxNs3846 x)
    (hx : aux_sym_34 Z x) : aux_sym_6129 (aux_sym_9505 W c) (x ⊞₂ aux_sym_9505 W c) = H c := by
  have h := (dist_eq_lem_155 hZc (aux_sym_610 W) h_step_14239 (by rwa [aux_sym_3680]) (aux_lem_5172 Z).1.zero hx (aux_sym_9660 (W := W) hc)
    (aux_sym_9660 (W := W) hc)).2.1
  rw [aux_sym_3680, aux_eq_zero_lem_1076, zero_add, aux_sym_2604, aux_eq_lem_12804 hc] at h
  exact h

theorem aux_le_lem_6676 {c : aux_sym_1797 → Δ} (hc : Loc c) {T : ℝ} (hT : H c ≤ T) : aux_sym_2804 (aux_sym_9505 W c) ≤ Real.sqrt T := by
  rw [← Real.sqrt_sq (aux_sym_6881 (aux_sym_9505 W c)), aux_eq_lem_12804 hc]
  exact Real.sqrt_le_sqrt hT

end Bracket

open Bracket

theorem sqrt_le_of_dist_lem_2 {U : aux_sym_1797 → Γ} {V : aux_sym_1797 → Δ} {Z : aux_sym_1797 → Θ} (hU : Loc U) (hV : Loc V) (aux_sym_5944 : Loc Z)
    (hUV : Indep U V) (h_step_45647 : Indep (aux_sym_352 Z U) V) {a x : W.M.F} (ha : a.aux_sym_181 = 0) (h_step_14239 : AuxNs3846 x) (hx : aux_sym_34 Z x)
    {Λ e e' T : ℝ} (hΛ : 1 ≤ Λ) (aux_sym_7719 : 0 ≤ e') (h_step_5967 : H U ≤ T) (aux_sym_8532 : H V ≤ T)
    (hd : dist (a ⊞₂ aux_sym_9505 W V) (x ⊞₂ aux_sym_9505 W V) ≤ e) (h_step_16059 : aux_sym_6129 a (aux_sym_9505 W (aux_sym_352 U V)) ≤ e')
    (aux_sym_8976 : 0 ≤ aux_sym_6129 a (aux_sym_9505 W U) + e') :
    aux_sym_6129 x (aux_sym_9505 W U) ≤ 2 * Λ * e' + T / (2 * Λ) + e * (1 + Λ) * Real.sqrt T := by
  obtain ⟨l, h_step_35672⟩ : ∃ l : ℝ≥0, (l : ℝ) = Λ := ⟨⟨Λ, by linarith⟩, rfl⟩
  have aux_sym_2961 : (1 : ℝ≥0) ≤ l := by rw [← NNReal.coe_le_coe, h_step_35672, NNReal.coe_one]; exact hΛ
  obtain ⟨m, hlm, h_step_53201⟩ : ∃ m : ℝ≥0, 1 + m = l ∧ (m : ℝ) = Λ - 1 :=
    ⟨l - 1, add_tsub_cancel_of_le aux_sym_2961, by rw [NNReal.coe_sub aux_sym_2961, NNReal.coe_one, h_step_35672]⟩
  have hm0 : (0 : ℝ) ≤ m := m.2
  have h_step_42093 := aux_sym_9780 (W := W) hUV
  have h_step_38400 : AuxNs3846 (aux_sym_9505 W U) := aux_lem_13361 hU
  have h_step_45425 : AuxNs3846 (aux_sym_9505 W V) := aux_lem_13361 hV
  have hfU : aux_sym_34 U (aux_sym_9505 W U) := aux_sym_9660 hU
  have h_step_6581 : aux_sym_34 V (aux_sym_9505 W V) := aux_sym_9660 hV
  have h_step_4447 : 0 ≤ H U := aux_le_lem_8290 U
  have h_step_24147 : 0 ≤ H V := aux_le_lem_8290 V
  have aux_sym_4786 : 0 ≤ T := h_step_4447.trans h_step_5967
  have hsplit : (aux_sym_9505 W U ⊞₂ l • aux_sym_9505 W V) ⊞₂ m • (aux_sym_9505 W U) = l • aux_sym_9505 W (aux_sym_352 U V) := by
    have h := (dist_eq_lem_155 hUV h_step_38400 (h_step_38400.smul m) (by rw [eq_of_nnreal_lem_416]; exact h_step_38400.smul _) hfU
      ((aux_lem_5172 U).1.smul m _ hfU) ((aux_lem_5172 V).1.smul l _ h_step_6581) (aux_lem_5172 V).1.zero).2.2
    rw [aux_sym_4274, aux_sym_4274, eq_of_nnreal_lem_416, hlm] at h
    rw [h, h_step_42093.1, aux_sym_7451]
  have h_step_30175 : aux_sym_6129 a (aux_sym_9505 W U ⊞₂ l • aux_sym_9505 W V) ≤ (2 * Λ - 1) * e' := by
    have h1 := aux_lem_27896 a (aux_sym_9505 W U ⊞₂ l • aux_sym_9505 W V) (m • (aux_sym_9505 W U))
    rw [hsplit, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, h_step_35672, h_step_53201] at h1
    have h2 : (Λ - 1) * (-e') ≤ (Λ - 1) * aux_sym_6129 a (aux_sym_9505 W U) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : Λ * aux_sym_6129 a (aux_sym_9505 W (aux_sym_352 U V)) ≤ Λ * e' := mul_le_mul_of_nonneg_left h_step_16059 (by linarith)
    nlinarith
  have hng : aux_sym_2804 (aux_sym_9505 W U ⊞₂ l • aux_sym_9505 W V) ^ 2 = H U + Λ ^ 2 * H V := by
    rw [aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, h_step_42093.2, aux_eq_lem_12804 hU, mul_pow, aux_eq_lem_12804 hV, h_step_35672]
    ring
  have h_step_49045 : aux_sym_2804 (aux_sym_9505 W V) ^ 2 = H V := aux_eq_lem_12804 hV
  have h_step_27925 : 2 * Λ * (aux_sym_2804 (aux_sym_9505 W U ⊞₂ l • aux_sym_9505 W V) * aux_sym_2804 (aux_sym_9505 W V) - Λ * H V) ≤ H U := by
    have hG := aux_sym_6881 (aux_sym_9505 W U ⊞₂ l • aux_sym_9505 W V)
    have hN := aux_sym_6881 (aux_sym_9505 W V)
    have hsq : (2 * Λ * (aux_sym_2804 (aux_sym_9505 W U ⊞₂ l • aux_sym_9505 W V) * aux_sym_2804 (aux_sym_9505 W V))) ^ 2 ≤ (2 * Λ ^ 2 * H V + H U) ^ 2 := by
      have : (2 * Λ * (aux_sym_2804 (aux_sym_9505 W U ⊞₂ l • aux_sym_9505 W V) * aux_sym_2804 (aux_sym_9505 W V))) ^ 2 = 4 * Λ ^ 2 * ((H U + Λ ^ 2 * H V) * H V) := by
        rw [← hng, ← h_step_49045]; ring
      rw [this]; nlinarith [sq_nonneg (H U)]
    have hR : 0 ≤ 2 * Λ ^ 2 * H V + H U := add_nonneg (mul_nonneg (by positivity) h_step_24147) h_step_4447
    have hL : 0 ≤ 2 * Λ * (aux_sym_2804 (aux_sym_9505 W U ⊞₂ l • aux_sym_9505 W V) * aux_sym_2804 (aux_sym_9505 W V)) := mul_nonneg (by linarith) (mul_nonneg hG hN)
    have h_step_36402 : 2 * Λ * (aux_sym_2804 (aux_sym_9505 W U ⊞₂ l • aux_sym_9505 W V) * aux_sym_2804 (aux_sym_9505 W V)) ≤ 2 * Λ ^ 2 * H V + H U := by nlinarith
    nlinarith [h_step_36402]
  have h1 : aux_sym_6129 (a ⊞₂ (aux_sym_9505 W V)) (aux_sym_9505 W U) + Λ * aux_sym_6129 (a ⊞₂ (aux_sym_9505 W V)) (aux_sym_9505 W V) ≤ aux_sym_6129 (a ⊞₂ (aux_sym_9505 W V)) (aux_sym_9505 W U ⊞₂ l • aux_sym_9505 W V) := by
    have := aux_lem_27896 (a ⊞₂ (aux_sym_9505 W V)) (aux_sym_9505 W U) (l • (aux_sym_9505 W V))
    rwa [eq_of_nnreal_lem_359, h_step_35672] at this
  have h2 : aux_sym_6129 (a ⊞₂ (aux_sym_9505 W V)) (aux_sym_9505 W U ⊞₂ l • aux_sym_9505 W V) ≤ aux_sym_6129 a (aux_sym_9505 W U ⊞₂ l • aux_sym_9505 W V) + aux_sym_2804 (aux_sym_9505 W U ⊞₂ l • aux_sym_9505 W V) * aux_sym_2804 (aux_sym_9505 W V) := by
    have := dist_le_lem_5 (aux_sym_9505 W U ⊞₂ l • aux_sym_9505 W V) (a ⊞₂ (aux_sym_9505 W V)) a
    rw [dist_comm, dist_eq_lem_127, aux_sym_876 (aux_sym_9505 W U ⊞₂ l • aux_sym_9505 W V), aux_sym_876 (aux_sym_9505 W U ⊞₂ l • aux_sym_9505 W V)] at this
    linarith
  have h_step_53539 : aux_sym_34 (aux_sym_352 Z U) x := hx.mono (aux_sym_1069.aux_sym_10186 Z U)
  have h_step_7745 : aux_sym_34 (aux_sym_352 Z U) (aux_sym_9505 W U) := hfU.mono (aux_sym_1069.aux_sym_2975 Z U)
  have h_step_18417 := h_step_45647.symm
  have h5 : aux_sym_6129 (x ⊞₂ (aux_sym_9505 W V)) (aux_sym_9505 W U) = aux_sym_6129 x (aux_sym_9505 W U) := by
    have h := (dist_eq_lem_155 h_step_18417 h_step_45425 (aux_sym_610 W) (by rwa [aux_sym_4274]) h_step_6581 (aux_lem_5172 V).1.zero h_step_53539 h_step_7745).2.1
    rwa [aux_sym_3680, aux_eq_zero_lem_235, zero_add, aux_sym_7494] at h
  have aux_sym_10106 : aux_sym_6129 (x ⊞₂ (aux_sym_9505 W V)) (aux_sym_9505 W V) = H V := by
    have h := (dist_eq_lem_155 h_step_18417 h_step_45425 h_step_45425 (by rw [show (aux_sym_9505 W V) ⊞₂ (aux_sym_9505 W V) = (1 + 1 : ℝ≥0) • (aux_sym_9505 W V) by rw [← aux_sym_2792, one_smul]]; exact h_step_45425.smul _) h_step_6581 h_step_6581 h_step_53539
      (aux_lem_5172 (aux_sym_352 Z U)).1.zero).2.1
    rwa [aux_sym_4274, aux_eq_zero_lem_235, add_zero, aux_sym_2604, h_step_49045, aux_sym_7494] at h
  have h_step_53037 : aux_sym_2804 (aux_sym_9505 W U) ≤ Real.sqrt T := aux_le_lem_6676 W hU h_step_5967
  have h_step_16443 : aux_sym_2804 (aux_sym_9505 W V) ≤ Real.sqrt T := aux_le_lem_6676 W hV aux_sym_8532
  have he : 0 ≤ e := dist_nonneg.trans hd
  have hdU : aux_sym_6129 (x ⊞₂ (aux_sym_9505 W V)) (aux_sym_9505 W U) ≤ aux_sym_6129 (a ⊞₂ (aux_sym_9505 W V)) (aux_sym_9505 W U) + Real.sqrt T * e := by
    have h := aux_le_lem_3977 (aux_sym_9505 W U) (a ⊞₂ (aux_sym_9505 W V)) (x ⊞₂ (aux_sym_9505 W V))
    have h' : aux_sym_2804 (aux_sym_9505 W U) * dist (a ⊞₂ (aux_sym_9505 W V)) (x ⊞₂ (aux_sym_9505 W V)) ≤ Real.sqrt T * e :=
      mul_le_mul h_step_53037 hd dist_nonneg (Real.sqrt_nonneg T)
    rw [aux_sym_876 (aux_sym_9505 W U), aux_sym_876 (aux_sym_9505 W U)] at h
    linarith [(abs_le.mp h).1]
  have h_step_31238 : aux_sym_6129 (x ⊞₂ (aux_sym_9505 W V)) (aux_sym_9505 W V) ≤ aux_sym_6129 (a ⊞₂ (aux_sym_9505 W V)) (aux_sym_9505 W V) + Real.sqrt T * e := by
    have h := aux_le_lem_3977 (aux_sym_9505 W V) (a ⊞₂ (aux_sym_9505 W V)) (x ⊞₂ (aux_sym_9505 W V))
    have h' : aux_sym_2804 (aux_sym_9505 W V) * dist (a ⊞₂ (aux_sym_9505 W V)) (x ⊞₂ (aux_sym_9505 W V)) ≤ Real.sqrt T * e :=
      mul_le_mul h_step_16443 hd dist_nonneg (Real.sqrt_nonneg T)
    rw [aux_sym_876 (aux_sym_9505 W V), aux_sym_876 (aux_sym_9505 W V)] at h
    linarith [(abs_le.mp h).1]
  rw [h5] at hdU
  rw [aux_sym_10106] at h_step_31238
  have h_step_21659 : Λ * H V ≤ Λ * aux_sym_6129 (a ⊞₂ (aux_sym_9505 W V)) (aux_sym_9505 W V) + Λ * (Real.sqrt T * e) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h_step_31238 (by linarith)
  have h_step_24673 : 0 < 2 * Λ := by linarith
  have hq : aux_sym_2804 (aux_sym_9505 W U ⊞₂ l • aux_sym_9505 W V) * aux_sym_2804 (aux_sym_9505 W V) - Λ * H V ≤ T / (2 * Λ) := by
    rw [le_div_iff₀ h_step_24673]; nlinarith
  nlinarith

theorem sqrt_le_of_dist_lem {c : aux_sym_1797 → Δ} {Z : aux_sym_1797 → Θ} (hc : Loc c) (aux_sym_5944 : Loc Z) (hZc : Indep Z c)
    {a x' : W.M.F} (ha : a.aux_sym_181 = 0) (hx' : x'.aux_sym_181 = 0) (h_step_14239 : AuxNs3846 x') (hfix : aux_sym_34 Z x') {e e' T : ℝ}
    (h_step_3871 : H c ≤ T) (hna : aux_sym_2804 a ≤ 2 * Real.sqrt T) (hnx : aux_sym_2804 x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ aux_sym_9505 W c) (x' ⊞₂ aux_sym_9505 W c) ≤ e) (hn : |aux_sym_2804 a ^ 2 - aux_sym_2804 x' ^ 2| ≤ e') :
    |aux_sym_6129 a (aux_sym_9505 W c)| ≤ (e' + e * (6 * Real.sqrt T + e)) / 2 := by
  have hH : aux_sym_2804 (aux_sym_9505 W c) ^ 2 = H c := aux_eq_lem_12804 hc
  have aux_sym_4786 : 0 ≤ T := (aux_le_lem_8290 c).trans h_step_3871
  have hs : Real.sqrt T ^ 2 = T := Real.sq_sqrt aux_sym_4786
  have hs0 : 0 ≤ Real.sqrt T := Real.sqrt_nonneg T
  have hx0 : aux_sym_6129 x' (aux_sym_9505 W c) = 0 := aux_eq_zero_lem_338 hZc h_step_14239 hfix (aux_sym_9660 hc)
  have hA := aux_eq_lem_15214 a (aux_sym_9505 W c)
  have hB := aux_eq_lem_15214 x' (aux_sym_9505 W c)
  have he : 0 ≤ e := dist_nonneg.trans hd
  have hAB : |aux_sym_2804 (a ⊞₂ aux_sym_9505 W c) - aux_sym_2804 (x' ⊞₂ aux_sym_9505 W c)| ≤ e :=
    (abs_dist_sub_le (a ⊞₂ aux_sym_9505 W c) (x' ⊞₂ aux_sym_9505 W c) 0).trans hd
  have hB0 := aux_sym_6881 (x' ⊞₂ aux_sym_9505 W c)
  have h_step_37854 := aux_sym_6881 (a ⊞₂ aux_sym_9505 W c)
  have aux_sym_8842 : aux_sym_2804 (x' ⊞₂ aux_sym_9505 W c) ≤ 3 * Real.sqrt T := by
    have hx2 : aux_sym_2804 x' ^ 2 ≤ 4 * T := by
      have := mul_le_mul hnx hnx (aux_sym_6881 x') (by positivity)
      nlinarith
    have aux_sym_4104 : aux_sym_2804 (x' ⊞₂ aux_sym_9505 W c) ^ 2 ≤ (3 * Real.sqrt T) ^ 2 := by
      rw [hB, hx0, hH]; nlinarith
    nlinarith
  have hsum : aux_sym_2804 (a ⊞₂ aux_sym_9505 W c) + aux_sym_2804 (x' ⊞₂ aux_sym_9505 W c) ≤ 6 * Real.sqrt T + e := by
    linarith [(abs_le.mp hAB).2]
  have h_step_2030 : |aux_sym_2804 (a ⊞₂ aux_sym_9505 W c) ^ 2 - aux_sym_2804 (x' ⊞₂ aux_sym_9505 W c) ^ 2| ≤ e * (6 * Real.sqrt T + e) := by
    rw [show aux_sym_2804 (a ⊞₂ aux_sym_9505 W c) ^ 2 - aux_sym_2804 (x' ⊞₂ aux_sym_9505 W c) ^ 2 =
        (aux_sym_2804 (a ⊞₂ aux_sym_9505 W c) - aux_sym_2804 (x' ⊞₂ aux_sym_9505 W c)) * (aux_sym_2804 (a ⊞₂ aux_sym_9505 W c) + aux_sym_2804 (x' ⊞₂ aux_sym_9505 W c)) by ring,
      abs_mul, abs_of_nonneg (add_nonneg h_step_37854 hB0)]
    exact mul_le_mul hAB hsum (add_nonneg h_step_37854 hB0) he
  have h2 : 2 * aux_sym_6129 a (aux_sym_9505 W c) =
      (aux_sym_2804 (a ⊞₂ aux_sym_9505 W c) ^ 2 - aux_sym_2804 (x' ⊞₂ aux_sym_9505 W c) ^ 2) - (aux_sym_2804 a ^ 2 - aux_sym_2804 x' ^ 2) := by
    rw [hA, hB, hx0]; ring
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := abs_le.mp h_step_2030
  obtain ⟨n1, aux_sym_6544⟩ := abs_le.mp hn
  rw [abs_le]
  constructor <;> linarith

theorem dist_sqrt_le_of_nnreal_lem {c : aux_sym_1797 → Δ} {Z : aux_sym_1797 → Θ} (hc : Loc c) (aux_sym_5944 : Loc Z) (hZc : Indep Z c)
    {a x' : W.M.F} (ha : a.aux_sym_181 = 0) (hx' : x'.aux_sym_181 = 0) (h_step_14239 : AuxNs3846 x') (hfix : aux_sym_34 Z x') {e e' T : ℝ}
    (h_step_3871 : H c ≤ T) (hna : aux_sym_2804 a ≤ 2 * Real.sqrt T) (hnx : aux_sym_2804 x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ aux_sym_9505 W c) (x' ⊞₂ aux_sym_9505 W c) ≤ e) (hn : |aux_sym_2804 a ^ 2 - aux_sym_2804 x' ^ 2| ≤ e')
    {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    dist (a ⊞₂ ρ • aux_sym_9505 W c) (x' ⊞₂ ρ • aux_sym_9505 W c) ^ 2 ≤ e' + 4 * e * Real.sqrt T := by
  have hH : aux_sym_2804 (aux_sym_9505 W c) ^ 2 = H c := aux_eq_lem_12804 hc
  have h_step_36822 : aux_sym_6129 (aux_sym_9505 W c) (aux_sym_9505 W c) = H c := by rw [aux_sym_2604, hH]
  have hx0 : aux_sym_6129 x' (aux_sym_9505 W c) = 0 := aux_eq_zero_lem_338 hZc h_step_14239 hfix (aux_sym_9660 hc)
  have h_step_33031 : 1 + (ρ - 1) = ρ := add_tsub_cancel_of_le hρ
  have h_step_53201 : ((ρ - 1 : ℝ≥0) : ℝ) = (ρ : ℝ) - 1 := by rw [NNReal.coe_sub hρ, NNReal.coe_one]
  have h_step_36804 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h_step_31253 := eq_of_nnreal_lem_109 W hc hZc h_step_14239 hfix (ρ - 1)
  rw [h_step_33031] at h_step_31253
  have hP : aux_sym_6129 (a ⊞₂ ρ • aux_sym_9505 W c) (x' ⊞₂ aux_sym_9505 W c) + ((ρ : ℝ) - 1) * aux_sym_6129 (a ⊞₂ ρ • aux_sym_9505 W c) (aux_sym_9505 W c) ≤
      aux_sym_6129 (a ⊞₂ ρ • aux_sym_9505 W c) (x' ⊞₂ ρ • aux_sym_9505 W c) := by
    have := aux_lem_27896 (a ⊞₂ ρ • aux_sym_9505 W c) (x' ⊞₂ aux_sym_9505 W c) ((ρ - 1) • aux_sym_9505 W c)
    rwa [h_step_31253, eq_of_nnreal_lem_359, h_step_53201] at this
  have hQ : aux_sym_6129 a (x' ⊞₂ aux_sym_9505 W c) + ρ * H c ≤ aux_sym_6129 (a ⊞₂ ρ • aux_sym_9505 W c) (x' ⊞₂ aux_sym_9505 W c) := by
    have := aux_lem_27896 (x' ⊞₂ aux_sym_9505 W c) a (ρ • aux_sym_9505 W c)
    rw [eq_of_nnreal_lem_359, aux_sym_876 _ (aux_sym_9505 W c), aux_eq_lem_14292 W hc hZc h_step_14239 hfix] at this
    rw [aux_sym_876 a, aux_sym_876 (a ⊞₂ ρ • aux_sym_9505 W c)]
    exact this
  have hR : aux_sym_6129 a (aux_sym_9505 W c) + ρ * H c ≤ aux_sym_6129 (a ⊞₂ ρ • aux_sym_9505 W c) (aux_sym_9505 W c) := by
    have := aux_lem_27896 (aux_sym_9505 W c) a (ρ • aux_sym_9505 W c)
    rw [eq_of_nnreal_lem_359, h_step_36822] at this
    rw [aux_sym_876 a, aux_sym_876 (a ⊞₂ ρ • aux_sym_9505 W c)]
    exact this
  have hR' : ((ρ : ℝ) - 1) * (aux_sym_6129 a (aux_sym_9505 W c) + ρ * H c) ≤ ((ρ : ℝ) - 1) * aux_sym_6129 (a ⊞₂ ρ • aux_sym_9505 W c) (aux_sym_9505 W c) :=
    mul_le_mul_of_nonneg_left hR (by linarith)
  have hS : aux_sym_2804 a ^ 2 + aux_sym_6129 a (aux_sym_9505 W c) - 2 * Real.sqrt T * e ≤ aux_sym_6129 a (x' ⊞₂ aux_sym_9505 W c) := by
    have h1 := aux_lem_27896 a a (aux_sym_9505 W c)
    rw [aux_sym_2604] at h1
    have h2 := dist_le_lem_5 a (a ⊞₂ aux_sym_9505 W c) (x' ⊞₂ aux_sym_9505 W c)
    have h3 : aux_sym_2804 a * dist (a ⊞₂ aux_sym_9505 W c) (x' ⊞₂ aux_sym_9505 W c) ≤ 2 * Real.sqrt T * e :=
      mul_le_mul hna hd dist_nonneg (by positivity)
    linarith
  have h_step_55367 : aux_sym_2804 (a ⊞₂ ρ • aux_sym_9505 W c) ^ 2 = aux_sym_2804 a ^ 2 + (ρ : ℝ) ^ 2 * H c + 2 * (ρ * aux_sym_6129 a (aux_sym_9505 W c)) := by
    rw [aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, mul_pow, hH]
  have h_step_21100 : aux_sym_2804 (x' ⊞₂ ρ • aux_sym_9505 W c) ^ 2 = aux_sym_2804 x' ^ 2 + (ρ : ℝ) ^ 2 * H c := by
    rw [aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, mul_pow, hH, hx0]; ring
  rw [dist_lem, h_step_55367, h_step_21100]
  obtain ⟨n1, aux_sym_6544⟩ := abs_le.mp hn
  nlinarith

theorem dist_eq_of_nnreal_lem_9 {X : aux_sym_1797 → Γ} {c : aux_sym_1797 → Δ} (hX : Loc X) (hc : Loc c) (h_step_18364 : Indep X c)
    {x x' : W.M.F} (h_step_14239 : AuxNs3846 x) (h_step_15462 : AuxNs3846 x') (h_step_6585 : AuxNs3846 (x ⊞₂ x')) (hx : aux_sym_34 X x) (hx' : aux_sym_34 X x')
    (ρ : ℝ≥0) :
    dist (x ⊞₂ ρ • aux_sym_9505 W c) (x' ⊞₂ ρ • aux_sym_9505 W c) = dist x x' := by
  have h := (dist_eq_lem_155 h_step_18364 h_step_14239 h_step_15462 h_step_6585 hx hx' (of_nnreal_lem_124 W hc ρ) (of_nnreal_lem_124 W hc ρ)).1
  rw [dist_self] at h
  have h' : dist (x ⊞₂ ρ • aux_sym_9505 W c) (x' ⊞₂ ρ • aux_sym_9505 W c) ^ 2 = dist x x' ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp h'

theorem eq_of_nnreal_lem_279 {X : aux_sym_1797 → Γ} {c : aux_sym_1797 → Δ} (hX : Loc X) (hc : Loc c) (h_step_18364 : Indep X c)
    {x : W.M.F} (h_step_14239 : AuxNs3846 x) (hx : aux_sym_34 X x) (ρ : ℝ≥0) :
    aux_decl_921 X (x ⊞₂ ρ • aux_sym_9505 W c) = x := by
  have hk : auxDef_10189 (fun _ : aux_sym_1797 => ()) c := fun _ _ _ => rfl
  have h1 : auxDef_10189 (aux_sym_352 X fun _ : aux_sym_1797 => ()) X := fun _ _ h => by simp [aux_sym_352, h]
  rw [aux_eq_lem_9214 (aux_sym_1069.aux_sym_10186 X (fun _ : aux_sym_1797 => ())) h1, aux_eq_lem_11515 h_step_18364 hk h_step_14239 hx (of_nnreal_lem_124 W hc ρ),
    aux_eq_lem_8332, (aux_iff_lem_2107 _).mp (of_nnreal_lem_286 W hc ρ), aux_sym_4274]

end aux_sym_10207.AuxNs204

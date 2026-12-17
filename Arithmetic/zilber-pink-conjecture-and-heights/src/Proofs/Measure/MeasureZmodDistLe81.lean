module
public import Proofs.ZMod.ZmodFinsetCardLe15
public import Proofs.Measure.MeasureIntegralZmodEq7
public import Proofs.Measure.MeasureLogFinsetEq2
public import Proofs.Measure.MeasureZmodFilterLe30

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

theorem le_of_zmod_log_lem_4 {m : ℕ} [NeZero m] {D : aux_sym_1797 → ZMod m} (hD : Loc D) {τ₀ τ T : ℝ}
    (hpr : aux_sym_297 (fun ω => D ω ≠ 0) ≤ τ₀ + 2 * τ) (h_step_36499 : 0 ≤ τ₀) (h_step_13602 : τ₀ ≤ 1 / 4) (h_step_31128 : 0 ≤ τ)
    (hτ : τ ≤ 1 / 100) (hm : Real.log m ≤ T) : √(H D) ≤ aux_sym_2300 (2 * τ₀ + 2 * τ) T := by
  unfold aux_sym_2300
  apply Real.sqrt_le_sqrt
  have hF := log_card_le_lem_33 hD (0 : ZMod m)
  rw [ZMod.card] at hF
  set t := aux_sym_297 fun ω => D ω ≠ 0 with ht
  have aux_sym_9449 : 0 ≤ t := AuxNs325.aux_sym_9130 _
  have hm0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m))
  have h_step_24100 : Real.binEntropy t ≤ Real.binEntropy (2 * τ₀ + 2 * τ) := by
    by_cases h : 2 * τ₀ + 2 * τ ≤ 1 / 2
    · exact Real.binEntropy_strictMonoOn.monotoneOn ⟨aux_sym_9449, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩
        (by linarith)
    · rw [← Real.binEntropy_one_sub (2 * τ₀ + 2 * τ)]
      exact Real.binEntropy_strictMonoOn.monotoneOn ⟨aux_sym_9449, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩
        (by linarith)
  have aux_sym_5417 : t * Real.log m ≤ (2 * τ₀ + 2 * τ) * T := by
    have h1 : t * Real.log m ≤ (2 * τ₀ + 2 * τ) * Real.log m := mul_le_mul_of_nonneg_right (by linarith) hm0
    have h2 : (2 * τ₀ + 2 * τ) * Real.log m ≤ (2 * τ₀ + 2 * τ) * T := mul_le_mul_of_nonneg_left hm (by linarith)
    linarith
  linarith

theorem dist_le_lem_5 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (x x' y : X) :
    aux_sym_6129 x y - aux_sym_6129 x' y ≤ dist x x' * aux_sym_2804 y := by
  have h := AuxNs3948.dist_le_lem_38 x x' y 0
  rw [AuxNs3948.aux_eq_zero_lem_235, AuxNs3948.aux_eq_zero_lem_235] at h
  unfold aux_sym_2804
  linarith

variable (w : AuxNs1686) {sc : AuxStruct286}

theorem AuxNs1686.dist_le_of_zmod_nnreal_lem_24 {q aux_sym_2186 : ℕ} [NeZero q] [NeZero aux_sym_2186] {b a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q b)
    (aux_sym_2264 : w.AuxNs3805 sc aux_sym_2186 a) {Z X : aux_sym_1797 → ZMod q} {U₀ : aux_sym_1797 → ZMod aux_sym_2186} (hZU : AuxNs2909 (aux_sym_352 Z U₀)) (hX : AuxNs2909 X)
    {τ₀ : ℝ} (h_step_36499 : 0 ≤ τ₀) (h_step_13602 : τ₀ ≤ 1 / 4) (h_step_9461 : aux_sym_297 (fun ω => aux_sym_1850 X ω ≠ aux_sym_1850 Z ω + aux_sym_1850 U₀ ω) ≤ τ₀)
    {aux_sym_7712 aux_sym_886 wz : w.A.M.F} (hda : dist aux_sym_7712 (aux_sym_2264.Y U₀) ≤ sc.e)
    (h_step_36806 : dist wz (aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) ≤ 3 * sc.e) {P : Nat.Primes} (hP : P ∈ sc.ω.S)
    (h1 : ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2068 sc.τ E (aux_sym_1850 X) →
      dist (w.A.auxDef_6224 P (J.Y X)) (w.aux_decl_194 P sc.n b E) ≤ sc.e)
    (h2 : ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2068 sc.τ E (aux_sym_1850 U₀) →
      dist (w.A.auxDef_6224 P (aux_sym_2264.Y U₀)) (w.aux_decl_194 P sc.n a E) ≤ sc.e)
    (h3 : dist (w.A.auxDef_6224 P wz) (w.A.auxDef_6224 P aux_sym_7712 ⊞₂ w.A.auxDef_6224 P aux_sym_886) ≤ sc.e)
    (h4 : dist (w.A.auxDef_6224 P aux_sym_886) (aux_sym_9505 (w.A.res P) Z) ≤ sc.e) :
    dist (w.A.auxDef_6224 P (J.Y X)) (w.A.auxDef_6224 P (aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z)) ^ 2 ≤
      aux_sym_2804 (J.Y X) ^ 2 + aux_sym_2804 (aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) ^ 2 - 2 * integralNnrealFinsetDef sc.n b a +
        2 * (sc.e * aux_sym_2804 (aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) +
          (7 * sc.e + 4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T) * (aux_sym_2804 (J.Y X) + sc.e)) := by
  obtain ⟨h_step_18853, h_step_4437, h_step_4519⟩ := aux_sym_3104.1 hZU
  have aux_sym_5944 : Loc Z := h_step_18853.1
  have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h7 := sc.ω.aux_sym_9979 P hP
  have hlo : sc.lo ≤ (P : ℝ) := (sc.aux_sym_7862 P hP).1
  have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_step_43576 : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 h_step_43370 _
  have hτ := sc.aux_sym_3445
  have h_step_33655 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_step_43576
  obtain ⟨aux_sym_9697, h_step_37732⟩ := aux_lem_4050 (m := (P : ℕ) ^ sc.n) hX
  have h_step_42119 : AuxNs2068 sc.τ aux_sym_9697 (aux_sym_1850 X) := h_step_37732.mono (by
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [div_le_iff₀ hq]
    have := J.hat
    nlinarith)
  obtain ⟨aux_sym_1547, h_step_2323, h_step_19284⟩ := aux_lem_16378 (m := (P : ℕ) ^ sc.n) hZU
  have h_step_23922 : AuxNs2068 sc.τ aux_sym_1547 (aux_sym_1850 U₀) := h_step_2323.mono (by
    have hq : (0 : ℝ) < aux_sym_2186 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne aux_sym_2186)
    rw [div_le_iff₀ hq]
    have := aux_sym_2264.hat
    nlinarith)
  set κ : ZMod q → ZMod ((P : ℕ) ^ sc.n) := fun c => ((c.val : ℤ) : ZMod ((P : ℕ) ^ sc.n)) with hκ
  have h_step_55675 : auxDef_10189 (fun ω => κ (Z ω)) Z := fun ω ω' h => by simp only [h]
  have h_step_13631 : AuxNs2909 fun ω => aux_sym_1547 ω + κ (Z ω) := (AuxNs1721.shift h_step_23922.1 h_step_19284 h_step_55675).1
  have h_step_45126 := w.dist_le_of_zmod_nnreal_lem P h7 aux_sym_2264.aux_sym_3831 aux_sym_2264.le_one aux_sym_5944 κ h_step_23922.1 h_step_19284 h_step_42119.1 h_step_13631
  have h_step_17366 : Loc fun ω => aux_sym_1547 ω + κ (Z ω) - aux_sym_9697 ω :=
    AuxNs325.aux_sym_9630 (AuxNs325.aux_sym_9630 h_step_23922.1.1 aux_sym_5944 fun u z => u + κ z) h_step_42119.1.1 fun u v => u - v
  have hpr : aux_sym_297 (fun ω => aux_sym_1547 ω + κ (Z ω) - aux_sym_9697 ω ≠ 0) ≤ τ₀ + 2 * sc.τ := by
    have hA : aux_sym_297 (fun ω => aux_sym_1547 ω + κ (Z ω) - aux_sym_9697 ω ≠ 0) ≤ aux_sym_297 (fun ω => aux_sym_1547 ω ≠ aux_sym_4713 _ (aux_sym_1850 U₀) ω) +
        aux_sym_297 (fun ω => aux_sym_9697 ω ≠ aux_sym_4713 _ (aux_sym_1850 X) ω ∨ aux_sym_1850 X ω ≠ aux_sym_1850 Z ω + aux_sym_1850 U₀ ω) := by
      apply AuxNs325.aux_le_lem_2945
      intro ω hB hC
      push Not at hB hC ⊢
      rw [hB, hC.1]
      simp only [aux_sym_4713, hκ, aux_sym_1850] at hC ⊢
      rw [hC.2]
      push_cast
      ring
    have hC : aux_sym_297 (fun ω => aux_sym_9697 ω ≠ aux_sym_4713 _ (aux_sym_1850 X) ω ∨ aux_sym_1850 X ω ≠ aux_sym_1850 Z ω + aux_sym_1850 U₀ ω) ≤
        aux_sym_297 (fun ω => aux_sym_9697 ω ≠ aux_sym_4713 _ (aux_sym_1850 X) ω) + aux_sym_297 (fun ω => aux_sym_1850 X ω ≠ aux_sym_1850 Z ω + aux_sym_1850 U₀ ω) := by
      apply AuxNs325.aux_le_lem_2945
      intro ω hB hC' h
      rcases h with h | h
      · exact hB h
      · exact hC' h
    linarith [h_step_23922.2, h_step_42119.2]
  have h_step_27957 : Real.log (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.T := by
    push_cast
    rw [Real.log_pow]
    have h_step_5984 : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by exact_mod_cast P.2.pos) h_step_43370
    have := sc.log_fld_46
    have aux_sym_1930 : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have he1 : sc.e ≤ 1 / 100 := sc.aux_sym_2272.trans (one_div_le_one_div_of_le (by norm_num) sc.aux_sym_5686)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.fld_2523
    have he0 := sc.aux_sym_1729
    have hT := sc.aux_sym_5686
    have h_step_48525 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h_step_48525 (by norm_num)
    have h_step_54981 : sc.e / sc.T ≤ sc.e := div_le_self he0.le (by linarith)
    linarith
  have h_step_26612 := le_of_zmod_log_lem_4 h_step_17366 hpr h_step_36499 h_step_13602 hτ.le hτ1 h_step_27957
  set aux_sym_3044 := w.aux_decl_194 P sc.n b aux_sym_9697
  set aux_sym_8391 := w.aux_decl_194 P sc.n a aux_sym_9697 ⊞₂ aux_sym_9505 (w.A.res P) Z
  have hG : integralNnrealFinsetDef sc.n b a ≤ aux_sym_6129 aux_sym_3044 aux_sym_8391 :=
    w.le_of_zmod_nnreal_lem_29 P h7 (by exact_mod_cast hlo) aux_sym_2264.aux_sym_3831 J.aux_sym_3831 aux_sym_2264.supp J.supp h_step_42119.1 aux_sym_5944
  set u := w.A.auxDef_6224 P (J.Y X)
  set v := w.A.auxDef_6224 P (aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z)
  have hu : dist u aux_sym_3044 ≤ sc.e := h1 aux_sym_9697 h_step_42119
  have aux_sym_6589 : dist v aux_sym_8391 ≤ 7 * sc.e + 4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by
    have d1 : dist v (w.A.auxDef_6224 P wz) ≤ 3 * sc.e := (w.dist_le_lem_162 P _ _).trans (by rw [dist_comm]; exact h_step_36806)
    have d2 : dist (w.A.auxDef_6224 P aux_sym_7712) (w.aux_decl_194 P sc.n a aux_sym_1547) ≤ 2 * sc.e := by
      have := (w.dist_le_lem_162 P aux_sym_7712 (aux_sym_2264.Y U₀)).trans hda
      have := h2 aux_sym_1547 h_step_23922
      linarith [dist_triangle (w.A.auxDef_6224 P aux_sym_7712) (w.A.auxDef_6224 P (aux_sym_2264.Y U₀)) (w.aux_decl_194 P sc.n a aux_sym_1547)]
    have d3 : dist (w.A.auxDef_6224 P aux_sym_7712 ⊞₂ w.A.auxDef_6224 P aux_sym_886) (w.aux_decl_194 P sc.n a aux_sym_1547 ⊞₂ aux_sym_9505 (w.A.res P) Z) ≤ 3 * sc.e := by
      have := AuxNs3948.dist_lem_19 (w.A.auxDef_6224 P aux_sym_7712) (w.A.auxDef_6224 P aux_sym_886) (w.aux_decl_194 P sc.n a aux_sym_1547) (aux_sym_9505 (w.A.res P) Z)
      linarith
    have aux_sym_5663 : dist (w.aux_decl_194 P sc.n a aux_sym_1547 ⊞₂ aux_sym_9505 (w.A.res P) Z) aux_sym_8391 ≤ 4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by
      linarith
    linarith [dist_triangle v (w.A.auxDef_6224 P wz) (w.A.auxDef_6224 P aux_sym_7712 ⊞₂ w.A.auxDef_6224 P aux_sym_886),
      dist_triangle v (w.A.auxDef_6224 P aux_sym_7712 ⊞₂ w.A.auxDef_6224 P aux_sym_886) (w.aux_decl_194 P sc.n a aux_sym_1547 ⊞₂ aux_sym_9505 (w.A.res P) Z),
      dist_triangle v (w.aux_decl_194 P sc.n a aux_sym_1547 ⊞₂ aux_sym_9505 (w.A.res P) Z) aux_sym_8391]
  have h_step_13830 : aux_sym_2804 u = aux_sym_2804 (J.Y X) := aux_sym_279.aux_eq_lem_7953 P _
  have h_step_48919 : aux_sym_2804 v = aux_sym_2804 (aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) := aux_sym_279.aux_eq_lem_7953 P _
  have h_step_27041 : aux_sym_2804 aux_sym_3044 ≤ aux_sym_2804 (J.Y X) + sc.e := by
    have := dist_triangle aux_sym_3044 u 0
    unfold aux_sym_2804 at h_step_13830 ⊢
    rw [dist_comm] at hu
    linarith
  have aux_sym_7635 : aux_sym_6129 aux_sym_3044 v - aux_sym_6129 u v ≤ dist aux_sym_3044 u * aux_sym_2804 v := dist_le_lem_5 aux_sym_3044 u v
  have aux_sym_4725 : aux_sym_6129 aux_sym_8391 aux_sym_3044 - aux_sym_6129 v aux_sym_3044 ≤ dist aux_sym_8391 v * aux_sym_2804 aux_sym_3044 := dist_le_lem_5 aux_sym_8391 v aux_sym_3044
  rw [AuxNs3948.aux_sym_876 aux_sym_8391 aux_sym_3044, AuxNs3948.aux_sym_876 v aux_sym_3044] at aux_sym_4725
  have p1 : dist aux_sym_3044 u * aux_sym_2804 v ≤ sc.e * aux_sym_2804 (aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) := by
    rw [h_step_48919, dist_comm]
    exact mul_le_mul_of_nonneg_right hu (by unfold aux_sym_2804; exact dist_nonneg)
  have p2 : dist aux_sym_8391 v * aux_sym_2804 aux_sym_3044 ≤ (7 * sc.e + 4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T) * (aux_sym_2804 (J.Y X) + sc.e) := by
    rw [dist_comm]
    exact mul_le_mul aux_sym_6589 h_step_27041 (by unfold aux_sym_2804; exact dist_nonneg) (by linarith [dist_nonneg (x := v) (y := aux_sym_8391)])
  have hd : dist u v ^ 2 = aux_sym_2804 u ^ 2 + aux_sym_2804 v ^ 2 - 2 * aux_sym_6129 u v := by unfold aux_sym_6129; ring
  rw [hd, h_step_13830, h_step_48919]
  linarith

end aux_sym_9833

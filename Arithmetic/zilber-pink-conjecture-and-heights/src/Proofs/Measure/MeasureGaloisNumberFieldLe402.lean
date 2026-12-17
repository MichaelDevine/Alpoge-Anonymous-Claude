module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureGaloisNumberFieldLe405
public import Proofs.Measure.MeasurableMeasureGaloisNe2
public import Proofs.ZMod.RingHomZmodPrimeExists2
public import Proofs.Measure.MeasureZmodDistLe81

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L) {sc : AuxStruct286}

theorem dist_le_of_zmod_nnreal_lem_24 {β : L ≃ₐ[ℚ] L} {q aux_sym_2186 : ℕ} [NeZero q] [NeZero aux_sym_2186] {b a : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc β q b) (aux_sym_2264 : w.AuxNs3805 sc β aux_sym_2186 a) {Z X : aux_sym_1797 → aux_sym_8728 w.D q} {U₀ : aux_sym_1797 → aux_sym_8728 w.D aux_sym_2186}
    (hZU : AuxNs2909 (aux_sym_352 Z U₀)) (hX : AuxNs2909 X) {τ₀ : ℝ} (h_step_36499 : 0 ≤ τ₀) (h_step_13602 : τ₀ ≤ 1 / 4)
    (h_step_9461 : aux_sym_297 (fun ω => w.algHomDef_175 β X ω ≠ w.algHomDef_175 β Z ω + w.algHomDef_175 β U₀ ω) ≤ τ₀)
    {aux_sym_7712 aux_sym_886 wz : w.W.M.F} (hda : dist aux_sym_7712 (aux_sym_2264.Y U₀) ≤ sc.e)
    (h_step_36806 : dist wz (aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.W Z) ≤ 3 * sc.e) {P : Nat.Primes} (hP : P ∈ sc.ω.S)
    (h1 : ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), w.AuxNs4512 P sc.n sc.τ E (w.algHomDef_175 β X) →
      dist (w.aux_sym_27 P (J.Y X)) (w.aux_sym_345.aux_decl_194 P sc.n b E) ≤ sc.e)
    (h2 : ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), w.AuxNs4512 P sc.n sc.τ E (w.algHomDef_175 β U₀) →
      dist (w.aux_sym_27 P (aux_sym_2264.Y U₀)) (w.aux_sym_345.aux_decl_194 P sc.n a E) ≤ sc.e)
    (h3 : dist (w.aux_sym_27 P wz) (w.aux_sym_27 P aux_sym_7712 ⊞₂ w.aux_sym_27 P aux_sym_886) ≤ sc.e)
    (h4 : dist (w.aux_sym_27 P aux_sym_886) (aux_sym_9505 (w.A.res P) Z) ≤ sc.e) :
    dist (w.aux_sym_27 P (J.Y X)) (w.aux_sym_27 P (aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.W Z)) ^ 2 ≤
      aux_sym_2804 (J.Y X) ^ 2 + aux_sym_2804 (aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.W Z) ^ 2 - 2 * integralNnrealFinsetDef sc.n b a +
        2 * (sc.e * aux_sym_2804 (aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.W Z) +
          (7 * sc.e + 4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T) * (aux_sym_2804 (J.Y X) + sc.e)) := by
  obtain ⟨h_step_18853, h_step_4437, h_step_4519⟩ := aux_sym_3104.1 hZU
  have aux_sym_5944 : Loc Z := h_step_18853.1
  have hSp : P ∈ w.aux_sym_5458 := J.aux_sym_1790 hP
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
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hrd : ∀ a, w.aux_sym_3555 P sc.n a = w.ring_hom_zmod_fld P hSp sc.n a := fun a => w.aux_lem_6856 hSp sc.n a
  obtain ⟨aux_sym_9697, h_step_37732⟩ := w.aux_lem_4050 hSp (n := sc.n) (β := β) hX
  have h_step_42119 : w.AuxNs4512 P sc.n sc.τ aux_sym_9697 (w.algHomDef_175 β X) := h_step_37732.mono (by
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [div_le_iff₀ hq]
    have := J.hat
    nlinarith)
  have hρ : ∃ j, IsUnit (w.ring_hom_zmod_fld P hSp sc.n (w.aux_decl_33 β j)) := by
    obtain ⟨j, hj⟩ := w.aux_exists_lem_62 hSp β sc.n
    exact ⟨j, by rwa [hrd] at hj⟩
  have he1 : sc.e ≤ 1 / 100 := sc.aux_sym_2272.trans (one_div_le_one_div_of_le (by norm_num) sc.aux_sym_5686)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.fld_2523
    have he0 := sc.aux_sym_1729
    have hT := sc.aux_sym_5686
    have h_step_48525 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h_step_48525 (by norm_num)
    have h_step_54981 : sc.e / sc.T ≤ sc.e := div_le_self he0.le (by linarith)
    linarith
  have h_step_51167 : (0 : ℝ) < aux_sym_2186 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne aux_sym_2186)
  have h_step_30605 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * aux_sym_2186 := by
    have := aux_sym_2264.hat
    nlinarith
  have aux_sym_1714 : (P : ℕ) ^ sc.n ≤ aux_sym_2186 := by
    have h_step_39663 : sc.τ ≤ 1 := by linarith
    have : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ aux_sym_2186 := by nlinarith
    exact_mod_cast this
  obtain ⟨aux_sym_1547, h_step_16962, h_step_19284, h_step_7807⟩ :=
    aux_sym_9833.Field.zmod_le_of_ring_hom_lem_4 (w.aux_decl_33 β) (w.ring_hom_zmod_fld P hSp sc.n) hρ h_step_4437 aux_sym_5944 h_step_4519.symm aux_sym_1714
  have h_step_23922 : w.AuxNs4512 P sc.n sc.τ aux_sym_1547 (w.algHomDef_175 β U₀) := by
    refine ⟨h_step_16962, ?_⟩
    simp only [hrd]
    refine h_step_7807.trans ?_
    rw [div_le_iff₀ h_step_51167]
    exact h_step_30605
  set κ : aux_sym_8728 w.D q → ZMod ((P : ℕ) ^ sc.n) := fun c => w.aux_sym_3555 P sc.n (aux_sym_1850 (w.aux_decl_33 β) c) with hκ
  have h_step_55675 : auxDef_10189 (fun ω => κ (Z ω)) Z := fun ω ω' h => by simp only [h]
  have h_step_13631 : AuxNs2909 fun ω => aux_sym_1547 ω + κ (Z ω) := (AuxNs1721.shift h_step_23922.1 h_step_19284 h_step_55675).1
  have h_step_45126 := w.aux_sym_345.dist_le_of_zmod_nnreal_lem P h7 aux_sym_2264.aux_sym_3831 aux_sym_2264.le_one aux_sym_5944 κ h_step_23922.1 h_step_19284 h_step_42119.1 h_step_13631
  have h_step_17366 : Loc fun ω => aux_sym_1547 ω + κ (Z ω) - aux_sym_9697 ω :=
    AuxNs325.aux_sym_9630 (AuxNs325.aux_sym_9630 h_step_23922.1.1 aux_sym_5944 fun u z => u + κ z) h_step_42119.1.1 fun u v => u - v
  have hpr : aux_sym_297 (fun ω => aux_sym_1547 ω + κ (Z ω) - aux_sym_9697 ω ≠ 0) ≤ τ₀ + 2 * sc.τ := by
    have hA : aux_sym_297 (fun ω => aux_sym_1547 ω + κ (Z ω) - aux_sym_9697 ω ≠ 0) ≤ aux_sym_297 (fun ω => aux_sym_1547 ω ≠ w.aux_sym_3555 P sc.n (w.algHomDef_175 β U₀ ω)) +
        aux_sym_297 (fun ω => aux_sym_9697 ω ≠ w.aux_sym_3555 P sc.n (w.algHomDef_175 β X ω) ∨ w.algHomDef_175 β X ω ≠ w.algHomDef_175 β Z ω + w.algHomDef_175 β U₀ ω) := by
      apply AuxNs325.aux_le_lem_2945
      intro ω hB hC
      push Not at hB hC ⊢
      rw [hB, hC.1, hC.2, map_add]
      simp only [hκ, AuxNs1686.algHomDef_175]
      abel
    have hC : aux_sym_297 (fun ω => aux_sym_9697 ω ≠ w.aux_sym_3555 P sc.n (w.algHomDef_175 β X ω) ∨ w.algHomDef_175 β X ω ≠ w.algHomDef_175 β Z ω + w.algHomDef_175 β U₀ ω) ≤
        aux_sym_297 (fun ω => aux_sym_9697 ω ≠ w.aux_sym_3555 P sc.n (w.algHomDef_175 β X ω)) + aux_sym_297 (fun ω => w.algHomDef_175 β X ω ≠ w.algHomDef_175 β Z ω + w.algHomDef_175 β U₀ ω) := by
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
  have h_step_26612 := le_of_zmod_log_lem_4 h_step_17366 hpr h_step_36499 h_step_13602 hτ.le hτ1 h_step_27957
  set aux_sym_3044 : (w.A.res P).M.F := w.aux_sym_345.aux_decl_194 P sc.n b aux_sym_9697
  set aux_sym_8391 : (w.A.res P).M.F := w.aux_sym_345.aux_decl_194 P sc.n a aux_sym_9697 ⊞₂ aux_sym_9505 (w.A.res P) Z
  set h_step_24890 : (w.A.res P).M.F := w.aux_sym_345.aux_decl_194 P sc.n a aux_sym_1547
  have hG : integralNnrealFinsetDef sc.n b a ≤ aux_sym_6129 aux_sym_3044 aux_sym_8391 :=
    w.aux_sym_345.le_of_zmod_nnreal_lem_29 P h7 (by exact_mod_cast hlo) aux_sym_2264.aux_sym_3831 J.aux_sym_3831 aux_sym_2264.supp J.supp h_step_42119.1 aux_sym_5944
  set u := w.aux_sym_27 P (J.Y X)
  set v := w.aux_sym_27 P (aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.W Z)
  have hu : dist u aux_sym_3044 ≤ sc.e := h1 aux_sym_9697 h_step_42119
  have aux_sym_6589 : dist v aux_sym_8391 ≤ 7 * sc.e + 4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by
    have d1 : dist v (w.aux_sym_27 P wz) ≤ 3 * sc.e := (w.dist_le_lem_245 P _ _).trans (by rw [dist_comm]; exact h_step_36806)
    have d2 : dist (w.aux_sym_27 P aux_sym_7712) (h_step_24890) ≤ 2 * sc.e := by
      have := (w.dist_le_lem_245 P aux_sym_7712 (aux_sym_2264.Y U₀)).trans hda
      have := h2 aux_sym_1547 h_step_23922
      linarith [dist_triangle (w.aux_sym_27 P aux_sym_7712) (w.aux_sym_27 P (aux_sym_2264.Y U₀)) (h_step_24890)]
    have d3 : dist (w.aux_sym_27 P aux_sym_7712 ⊞₂ w.aux_sym_27 P aux_sym_886) (h_step_24890 ⊞₂ aux_sym_9505 (w.A.res P) Z) ≤ 3 * sc.e := by
      have := AuxNs3948.dist_lem_19 (w.aux_sym_27 P aux_sym_7712) (w.aux_sym_27 P aux_sym_886) (h_step_24890) (aux_sym_9505 (w.A.res P) Z)
      linarith
    have aux_sym_5663 : dist (h_step_24890 ⊞₂ aux_sym_9505 (w.A.res P) Z) aux_sym_8391 ≤ 4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T :=
      h_step_45126.trans (by linarith [h_step_26612])
    have t1 := dist_triangle v (w.aux_sym_27 P wz) (w.aux_sym_27 P aux_sym_7712 ⊞₂ w.aux_sym_27 P aux_sym_886)
    have t2 := dist_triangle v (w.aux_sym_27 P aux_sym_7712 ⊞₂ w.aux_sym_27 P aux_sym_886) (h_step_24890 ⊞₂ aux_sym_9505 (w.A.res P) Z)
    have aux_sym_9222 : dist v aux_sym_8391 ≤ dist v (h_step_24890 ⊞₂ aux_sym_9505 (w.A.res P) Z) +
        dist (h_step_24890 ⊞₂ aux_sym_9505 (w.A.res P) Z) aux_sym_8391 := dist_triangle _ _ _
    linarith
  have h_step_13830 : aux_sym_2804 u = aux_sym_2804 (J.Y X) := (w.aux_eq_lem_16468 hSp _).2
  have h_step_48919 : aux_sym_2804 v = aux_sym_2804 (aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.W Z) := (w.aux_eq_lem_16468 hSp _).2
  have h_step_27041 : aux_sym_2804 aux_sym_3044 ≤ aux_sym_2804 (J.Y X) + sc.e := by
    have := dist_triangle aux_sym_3044 u 0
    unfold aux_sym_2804 at h_step_13830 ⊢
    rw [dist_comm] at hu
    linarith
  have aux_sym_7635 : aux_sym_6129 aux_sym_3044 v - aux_sym_6129 u v ≤ dist aux_sym_3044 u * aux_sym_2804 v := dist_le_lem_5 aux_sym_3044 u v
  have aux_sym_4725 : aux_sym_6129 aux_sym_8391 aux_sym_3044 - aux_sym_6129 v aux_sym_3044 ≤ dist aux_sym_8391 v * aux_sym_2804 aux_sym_3044 := dist_le_lem_5 aux_sym_8391 v aux_sym_3044
  rw [AuxNs3948.aux_sym_876 aux_sym_8391 aux_sym_3044, AuxNs3948.aux_sym_876 v aux_sym_3044] at aux_sym_4725
  have p1 : dist aux_sym_3044 u * aux_sym_2804 v ≤ sc.e * aux_sym_2804 (aux_sym_2264.Y U₀ ⊞₂ aux_sym_9505 w.W Z) := by
    rw [h_step_48919, dist_comm]
    exact mul_le_mul_of_nonneg_right hu (by unfold aux_sym_2804; exact dist_nonneg)
  have p2 : dist aux_sym_8391 v * aux_sym_2804 aux_sym_3044 ≤ (7 * sc.e + 4 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T) * (aux_sym_2804 (J.Y X) + sc.e) := by
    rw [dist_comm]
    exact mul_le_mul aux_sym_6589 h_step_27041 (by unfold aux_sym_2804; exact dist_nonneg) (by linarith [dist_nonneg (x := v) (y := aux_sym_8391)])
  have hd : dist u v ^ 2 = aux_sym_2804 u ^ 2 + aux_sym_2804 v ^ 2 - 2 * aux_sym_6129 u v := by unfold aux_sym_6129; ring
  rw [hd, h_step_13830, h_step_48919]
  linarith

end AuxNs1686

end aux_sym_9833.Field.AuxNs305

module
public import Proofs.Measure.MeasureGaloisNumberField298
public import Proofs.General.ExpLe9
public import Proofs.Metric.PrimeDistNnrealLe3
public import Proofs.Metric.PrimeDistNnreal
public import Proofs.Prime.PrimeEnnrealNnrealEq4
public import Proofs.Measure.MeasureGaloisNumberField286
public import Proofs.Measure.MeasureGaloisNumberFieldEq137
public import Proofs.Measure.MeasureGaloisNumberFieldLe335
public import Proofs.Prime.PrimeNnreal2
public import Proofs.General.AuxLeLemmas181
public import Proofs.General.LogLe51
public import Proofs.Galois.GaloisNumberFieldNnreal18

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs3891

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : aux_sym_360 L}
  (S : AuxNs3891 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p)

def auxDef_1458 : AuxNs4528 (primeDef_6 p.1.P) (w.A.res p.1.P).M :=
  (AuxNs4528.aux_decl_111 (Λ := primeDef_6 p.1.P) (M := (w.A.res p.1.P).M))^[ringHomDef_152 p - 1] S.D.auxDef_261

namespace AuxNs2142

include S in
theorem aux_sym_5686 : 100 ≤ sc.T := by
  rw [S.T_eq]
  exact S.fld_1559.trans (le_self_pow₀ (by linarith [S.fld_1559]) (by norm_num))

include S in
theorem aux_le_lem_5374 : 1 ≤ g.β := by
  obtain ⟨-, hW⟩ := S.D.aux_sym_7415
  obtain ⟨⟨-, -, h3, -⟩, -⟩ := hW
  exact (one_le_pow₀ (by linarith [aux_sym_5686 S])).trans h3

include S in
theorem aux_le_lem_3809 : aux_sym_11017 p ≤ sc.T := by
  obtain ⟨h1, h2⟩ := MeasureGaloisNs21.ring_hom_log_le_lem p
  rw [S.D.card_eq] at h2
  have hC : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨S.D.c₀⟩
  have hP : 0 ≤ Real.log (aux_sym_1974 p : ℝ) := Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)
  have : Real.log (aux_sym_11017 p) ≤ Real.log (Fintype.card C) := by linarith
  exact ((Real.log_le_log_iff (by linarith) hC).mp this).trans S.D.card_le

theorem aux_lem_31313 (s : OnePoint (aux_sym_7243 p.1.P)) (z : (w.A.res p.1.P).M.F) (r : ℝ≥0) :
    AuxNs4528.aux_sym_281 s (r • z) S.auxDef_1458 =
      aux_sym_11017 p * AuxNs4528.aux_sym_281 ((primeDef_6 p.1.P).up (ringHomDef_152 p - 1) s) ((r / aux_sym_521 p) • z) S.D.auxDef_261 :=
  PrimeNnrealNs.aux_sym_9200 _ _ _ _ _

theorem aux_eq_lem_13926 (hτ : S.D.aux_sym_7877.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.aux_sym_7877.τ • a) ^ ((p.1.P : ℕ) ^ (ringHomDef_152 p - 1)) = p.1.ι a) (v : C) :
    (primeDef_6 p.1.P).up (ringHomDef_152 p - 1) (S.E.aux_sym_283 v) = S.D.aux_sym_283 v := by
  unfold aux_sym_2505.aux_sym_283
  rw [PrimeNnrealNs.aux_eq_lem_13926, hQ, hτ, one_smul, S.aux_sym_7830]

theorem aux_sym_1995 : S.D.aux_sym_283 S.D.c₀ = ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) := by
  unfold aux_sym_2505.aux_sym_283
  rw [S.D.fld_1501, _root_.smul_zero, map_zero]

end AuxNs2142

theorem of_nnreal_lem_417 (hτ : S.D.aux_sym_7877.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.aux_sym_7877.τ • a) ^ ((p.1.P : ℕ) ^ (ringHomDef_152 p - 1)) = p.1.ι a) (aux_sym_2277 : ℝ≥0)
    (h_step_46242 : (aux_sym_2277 : ℝ) ≤ S.D.lo) (h_step_36193 : (aux_sym_2277 : ℝ) ≤ g.β * S.aux_sym_5427 ^ 2) (hhi : 1 ≤ S.D.hi) :
    S.nnrealDef_102 S.auxDef_1458 aux_sym_2277 (aux_sym_11017 p * S.D.hi).toNNReal S.D.aux_sym_1718 S.D.aux_sym_1612 := by
  have hT := AuxNs2142.aux_sym_5686 S
  have hβ := AuxNs2142.aux_le_lem_5374 S
  have h_step_8187 := AuxNs2142.aux_sym_1787 p
  have h_step_49029 := AuxNs2142.aux_le_lem_3809 S
  have h_step_17208 : 0 < aux_sym_11017 p := by linarith
  have h_step_42869 : aux_sym_11017 p ≠ 0 := h_step_17208.ne'
  have h_step_7433 := S.fld_1559
  have h_step_23329 := S.T_eq
  have h_step_3913 : aux_sym_11017 p * S.D.o ≤ S.aux_sym_2487 := LogNs18.aux_le_lem_703 h_step_7433 h_step_23329 g.fld_2271 h_step_17208.le h_step_49029
  have hx0 := aux_sym_6881 (w.auxDef_6224 p (S.xs S.D.c₀))
  have hxs : aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀)) ^ 2 ≤ S.aux_sym_5427 ^ 6 := S.aux_sym_663
  have hh : ∀ v, Real.log (1 + NumberField.house (S.D.ul v : L)) ≤ sc.T ^ 2 := fun v =>
    LogNs18.log_le_lem_355 hT (NumberField.house_nonneg _) (S.D.aux_sym_7599 v)
  have h_step_5248 : 0 < S.D.hi := lt_of_lt_of_le g.fld_2271 (S.D.aux_sym_4805.trans S.D.lo_le)
  have h_step_43712 : 0 ≤ aux_sym_11017 p * S.D.hi := mul_nonneg h_step_17208.le h_step_5248.le
  have h_step_17295 : (((aux_sym_11017 p * S.D.hi).toNNReal : ℝ≥0) : ℝ) = aux_sym_11017 p * S.D.hi := Real.coe_toNNReal _ h_step_43712
  have ho : 0 ≤ S.D.o := mul_nonneg (mul_nonneg (by norm_num) g.fld_2271.le) (zpow_nonneg (by linarith) _)
  refine ⟨PrimeNnrealNs.aux_sym_4288 _ S.D.aux_sym_4288, ?_, ?_, ?_, ?_, ?_⟩
  · have aux_sym_2971 : aux_sym_2804 S.auxDef_1458 = aux_sym_2804 S.D.auxDef_261 := PrimeNnrealNs.aux_sym_4301 _ _
    obtain ⟨V₀, h_step_47763, hpr, hx⟩ := S.fld_833 S.D.c₀
    have h1 := S.D.le_of_number_field_log_lem_2 (S.D.ul S.D.c₀) (S.D.off S.D.c₀) (hh _) V₀ h_step_47763 hpr _ hx
    have h2 := LogNs18.aux_le_lem_1993 h_step_7433 h_step_23329 hx0 hxs
    rw [aux_sym_2971]
    show aux_sym_2804 S.D.auxDef_261 ^ 2 ≤ aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀)) ^ 2 + S.aux_sym_5427 ^ (-200 : ℤ)
    linarith
  · have aux_sym_1682 : S.auxDef_1458.aux_sym_92 = aux_sym_11017 p * S.D.auxDef_261.aux_sym_92 := PrimeNnrealNs.aux_sym_7060 _ S.D.aux_sym_4288
    have h_step_40983 : S.E.aux_sym_7528 S.E.Y = S.D.aux_sym_7528 S.D.Y := congrArg (aux_sym_9505 (w.A.res p.1.P)) S.aux_sym_8968
    rw [h_step_40983, AuxNs2142.aux_lem_31313, aux_sym_1682, PrimeNnrealNs.aux_eq_lem_219, h_step_17295]
    set r : ℝ≥0 := (aux_sym_11017 p * S.D.hi).toNNReal / AuxNs2142.aux_sym_521 p with hr'
    have hr : (r : ℝ) = S.D.hi := by
      rw [hr', NNReal.coe_div, AuxNs2142.aux_eq_lem_7003, h_step_17295]
      field_simp
    have h := S.D.le_of_nnreal_lem_193 r (by rw [← NNReal.coe_le_coe, NNReal.coe_one, hr]; exact hhi) (by rw [hr])
      (by rw [hr]; exact S.D.aux_sym_6003)
    rw [hr] at h
    have h' := mul_le_mul_of_nonneg_left h h_step_17208.le
    linarith
  · intro v
    have h_step_12402 : S.E.aux_sym_3073 v = S.D.aux_sym_3073 v := by simp only [aux_sym_2505.aux_sym_3073, S.X_eq, S.aux_sym_7830, S.aux_sym_8968]
    have hF : S.E.aux_sym_7528 (fun o => (S.E.aux_sym_3073 v o, S.E.aux_sym_7877.T₀ o)) = S.D.aux_sym_7528 (fun o => (S.D.aux_sym_3073 v o, S.D.aux_sym_7877.T₀ o)) := by
      rw [h_step_12402, S.fld_2483]
    rw [hF, AuxNs2142.aux_lem_31313, AuxNs2142.aux_eq_lem_13926 S hτ hQ]
    set r : ℝ≥0 := aux_sym_2277 / AuxNs2142.aux_sym_521 p with hr'
    have hr : (r : ℝ) = aux_sym_2277 / aux_sym_11017 p := by rw [hr', NNReal.coe_div, AuxNs2142.aux_eq_lem_7003]
    have h := S.D.le_of_nnreal_lem_50 v r (by rw [hr]; exact (div_le_self (NNReal.coe_nonneg aux_sym_2277) h_step_8187).trans h_step_46242)
    have h' := mul_le_mul_of_nonneg_left h h_step_17208.le
    have e : aux_sym_11017 p * ((r : ℝ) * S.D.aux_sym_1718) = aux_sym_2277 * S.D.aux_sym_1718 := by rw [hr]; field_simp
    linarith
  · intro v
    obtain ⟨V, hV, hp, hxv⟩ := S.fld_833 v
    rw [AuxNs2142.aux_lem_31313, AuxNs2142.aux_eq_lem_13926 S hτ hQ]
    have hδ : (S.δ : ℝ) = S.aux_sym_5427 ^ (-40 : ℤ) := Real.coe_toNNReal _ (zpow_nonneg (by linarith) _)
    set r : ℝ≥0 := S.δ * aux_sym_2277 / AuxNs2142.aux_sym_521 p with hr'
    have hr : (r : ℝ) = S.aux_sym_5427 ^ (-40 : ℤ) * aux_sym_2277 / aux_sym_11017 p := by
      rw [hr', NNReal.coe_div, AuxNs2142.aux_eq_lem_7003, NNReal.coe_mul, hδ]
    have h_step_31637 : S.aux_sym_5427 ^ (-40 : ℤ) * aux_sym_2277 ≤ g.β := by
      have e : S.aux_sym_5427 ^ (-40 : ℤ) * S.aux_sym_5427 ^ 2 = S.aux_sym_5427 ^ (-38 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt (by linarith))]
        norm_num
      have h_step_53984 : S.aux_sym_5427 ^ (-38 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
      calc S.aux_sym_5427 ^ (-40 : ℤ) * aux_sym_2277 ≤ S.aux_sym_5427 ^ (-40 : ℤ) * (g.β * S.aux_sym_5427 ^ 2) :=
            mul_le_mul_of_nonneg_left h_step_36193 (zpow_nonneg (by linarith) _)
        _ = g.β * (S.aux_sym_5427 ^ (-40 : ℤ) * S.aux_sym_5427 ^ 2) := by ring
        _ ≤ g.β * 1 := by rw [e]; exact mul_le_mul_of_nonneg_left h_step_53984 g.fld_2271.le
        _ = g.β := mul_one _
    have h_step_55624 : (r : ℝ) ≤ S.D.aux_sym_7877.aux_sym_998 := by
      rw [hr, S.fld_974]
      exact (div_le_self (mul_nonneg (zpow_nonneg (by linarith) _) (NNReal.coe_nonneg aux_sym_2277)) h_step_8187).trans h_step_31637
    have h := S.D.le_of_number_field_log_lem_3 (S.D.ul v) (S.D.off v) (hh v) v rfl V hV hp (S.xs v) hxv r h_step_55624
    rw [S.aux_sym_7192 v] at h
    have h_step_1806 := LogNs18.aux_le_lem_544 h_step_7433 h_step_23329 g.fld_2271 (NNReal.coe_nonneg aux_sym_2277) h_step_36193 hx0 hxs
    have h' := mul_le_mul_of_nonneg_left h h_step_17208.le
    have key : aux_sym_11017 p * ((r : ℝ) * aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀)) ^ 2 -
        r * (aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) =
        S.aux_sym_5427 ^ (-40 : ℤ) * aux_sym_2277 * aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀)) ^ 2 -
        S.aux_sym_5427 ^ (-40 : ℤ) * aux_sym_2277 * ((aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) := by
      rw [hr]
      field_simp
    show ((S.δ * aux_sym_2277 : ℝ≥0) : ℝ) * aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀)) ^ 2 - g.β * S.aux_sym_5427 ^ (-140 : ℤ) ≤
      aux_sym_11017 p * AuxNs4528.aux_sym_281 (S.D.aux_sym_283 v) (r • w.auxDef_6224 p (S.xs v)) S.D.auxDef_261
    rw [NNReal.coe_mul, hδ]
    linarith
  · have aux_sym_8859 : aux_sym_6129 S.auxDef_1458 (AuxNs4528.aux_sym_2745 (primeDef_6 p.1.P) (w.auxDef_6224 p (S.B.aux_sym_191 w.W))) =
        aux_sym_6129 S.D.auxDef_261 (AuxNs4528.aux_sym_2745 (primeDef_6 p.1.P) (w.auxDef_6224 p (S.B.aux_sym_191 w.W))) := PrimeNnrealNs.aux_eq_lem_7964 _ _ _
    rw [aux_sym_8859, h_step_17295]
    have h := S.D.aux_le_lem_6281 S.B S.hB
    have h' := mul_le_mul_of_nonneg_left h h_step_43712
    have h_step_45884 : 0 < g.β * sc.T ^ 2 := mul_pos g.fld_2271 (pow_pos (by linarith) 2)
    have h_step_28942 : S.D.hi / (g.β * sc.T ^ 2) ≤ 1 := div_le_one_of_le₀ S.D.aux_sym_6003 h_step_45884.le
    have key : aux_sym_11017 p * S.D.hi * (S.D.o / (g.β * sc.T ^ 2)) ≤ aux_sym_11017 p * S.D.o := by
      calc aux_sym_11017 p * S.D.hi * (S.D.o / (g.β * sc.T ^ 2)) = aux_sym_11017 p * S.D.o * (S.D.hi / (g.β * sc.T ^ 2)) := by ring
        _ ≤ aux_sym_11017 p * S.D.o * 1 := mul_le_mul_of_nonneg_left h_step_28942 (mul_nonneg h_step_17208.le ho)
        _ = aux_sym_11017 p * S.D.o := mul_one _
    linarith

theorem le_of_exp_lem_19 (hτ : S.D.aux_sym_7877.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.aux_sym_7877.τ • a) ^ ((p.1.P : ℕ) ^ (ringHomDef_152 p - 1)) = p.1.ι a)
    (hη : S.aux_sym_5427⁻¹ ≤ g.η) (h_step_21851 : g.η ≤ 1) (hθ : S.E.hi ≤ Real.exp (-g.η) * S.D.lo * aux_sym_11017 p)
    (h_step_37396 : 1 ≤ Real.exp (-g.η) * S.D.lo * aux_sym_11017 p) (h_step_24697 : Real.exp (-g.η) * S.D.lo * aux_sym_11017 p ≤ g.β * S.aux_sym_5427 ^ 3) :
    aux_sym_6129 S.auxDef_1458 S.E.auxDef_261 ≤ aux_sym_6129 (w.auxDef_6224 p S.u') (S.Φ S.D.c₀) + S.aux_sym_5427 ^ (-31 : ℤ) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hT := AuxNs2142.aux_sym_5686 S
  have hβ := AuxNs2142.aux_le_lem_5374 S
  have h_step_8187 := AuxNs2142.aux_sym_1787 p
  have h_step_17208 : 0 < aux_sym_11017 p := by linarith
  have h_step_42869 : aux_sym_11017 p ≠ 0 := h_step_17208.ne'
  have h_step_7433 := S.fld_1559
  have h_step_23329 := S.T_eq
  have hlo : g.β ≤ S.D.lo := S.D.aux_sym_4805
  have h_step_25833 := g.fld_2681
  obtain ⟨h_step_277, h_step_14683⟩ : ∃ t : ℝ, t = Real.exp (-g.η) := ⟨_, rfl⟩
  rw [← h_step_14683] at hθ h_step_37396 h_step_24697
  have h_step_14910 : 0 < h_step_277 := h_step_14683 ▸ Real.exp_pos _
  have h_step_33380 : h_step_277 ≠ 0 := h_step_14910.ne'
  have h_step_8915 : h_step_277 < 1 := by
    have := Real.exp_lt_exp.mpr (show -g.η < 0 by linarith)
    rwa [Real.exp_zero, ← h_step_14683] at this
  have h_step_8858 : 1 / 3 ≤ h_step_277 := by
    have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 : Real.exp (-1) ≤ h_step_277 := h_step_14683 ▸ Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) h3.le
    linarith
  have h_step_15028 : 0 ≤ S.D.lo * aux_sym_11017 p := mul_nonneg (g.fld_2271.le.trans hlo) h_step_17208.le
  have h_step_46474 : S.D.lo * aux_sym_11017 p ≤ 3 * g.β * S.aux_sym_5427 ^ 3 := by
    have := mul_le_mul_of_nonneg_right h_step_8858 h_step_15028
    linarith
  have h_step_48140 : aux_sym_11017 p ≤ 3 * S.aux_sym_5427 ^ 3 := by
    have : g.β * aux_sym_11017 p ≤ g.β * (3 * S.aux_sym_5427 ^ 3) := by
      have := mul_le_mul_of_nonneg_right hlo h_step_17208.le
      linarith
    exact le_of_mul_le_mul_left this g.fld_2271
  obtain ⟨θ, h_step_5732⟩ : ∃ t : ℝ≥0, (t : ℝ) = h_step_277 := ⟨⟨h_step_277, h_step_14910.le⟩, rfl⟩
  obtain ⟨b, hbc⟩ : ∃ t : ℝ≥0, (t : ℝ) = g.β := ⟨⟨g.β, g.fld_2271.le⟩, rfl⟩
  obtain ⟨aux_sym_10779, h_step_10498⟩ : ∃ t : ℝ≥0, (t : ℝ) = h_step_277 * S.D.lo * aux_sym_11017 p :=
    ⟨⟨h_step_277 * S.D.lo * aux_sym_11017 p, by have := mul_nonneg h_step_14910.le h_step_15028; linarith⟩, rfl⟩
  rw [← h_step_10498] at hθ h_step_37396 h_step_24697
  have h_step_54337 : 0 < θ := NNReal.coe_pos.mp (h_step_5732 ▸ h_step_14910)
  have h_step_19380 : θ < 1 := NNReal.coe_lt_coe.mp (by rw [h_step_5732, NNReal.coe_one]; exact h_step_8915)
  obtain ⟨ε, h_step_56105⟩ : ∃ e : ℝ≥0, e = (1 - θ) * b := ⟨_, rfl⟩
  have h_step_9407 : (ε : ℝ) = (1 - h_step_277) * g.β := by
    rw [h_step_56105, NNReal.coe_mul, NNReal.coe_sub h_step_19380.le, NNReal.coe_one, h_step_5732, hbc]
  have h_step_51897 : g.β / (2 * S.aux_sym_5427) ≤ (ε : ℝ) := by
    rw [h_step_9407, h_step_14683]
    exact exp_le_lem_10 (by linarith) hη h_step_21851 g.fld_2271.le
  have h_step_28058 : (0 : ℝ) < ε := lt_of_lt_of_le (div_pos g.fld_2271 (by linarith)) h_step_51897
  have hε0 : 0 < ε := NNReal.coe_pos.mp h_step_28058
  have aux_sym_5187 : ε / (1 - θ) = b := by
    rw [h_step_56105]
    exact mul_div_cancel_left₀ b (tsub_pos_of_lt h_step_19380).ne'
  obtain ⟨V₀, h_step_47763, hpr, hx⟩ := S.fld_833 S.D.c₀
  have hh := LogNs18.log_le_lem_355 hT (NumberField.house_nonneg _) (S.D.aux_sym_7599 S.D.c₀)
  have h_step_37209 := AuxNs2142.aux_sym_1995 S
  have h_step_44805 := PrimeNnrealNs.aux_lem_32589 (P := p.1.P) (ringHomDef_152 p - 1)
  have hbx : w.auxDef_6224 p (S.aux_sym_6369.top w.W) = S.D.aux_sym_7528 S.D.aux_sym_7877.X := (aux_eq_lem_7841 w.toAuxStruct6 p S.aux_sym_6369).trans S.hBX.top
  have h_step_44191 : S.E.aux_sym_7528 S.E.aux_sym_7877.X = S.D.aux_sym_7528 S.D.aux_sym_7877.X := congrArg (aux_sym_9505 (w.A.res p.1.P)) S.X_eq
  have hx0 := aux_sym_6881 (w.auxDef_6224 p (S.xs S.D.c₀))
  have hxs : aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀)) ^ 2 ≤ S.aux_sym_5427 ^ 6 := S.aux_sym_663
  have h_step_2134 : (0 : ℝ) ≤ S.aux_sym_5427 := by linarith
  have h_step_14262 : aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀)) ≤ S.aux_sym_5427 ^ 3 :=
    AuxNs2142.aux_le_lem_10585 hx0 (pow_nonneg h_step_2134 3) (hxs.trans_eq (by ring))
  have hF0 := aux_sym_6881 (S.D.aux_sym_7528 S.D.aux_sym_7877.X)
  have h_step_33908 : aux_sym_2804 (S.D.aux_sym_7528 S.D.aux_sym_7877.X) ≤ S.aux_sym_5427 :=
    AuxNs2142.aux_le_lem_10585 hF0 h_step_2134 (S.aux_sym_2004.trans (by nlinarith))
  have ho : 0 ≤ S.D.o := mul_nonneg (mul_nonneg (by norm_num) g.fld_2271.le) (zpow_nonneg (by linarith) _)
  have h_step_44833 : (0 : ℝ) ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
  obtain ⟨aux_sym_9350, h_step_41157⟩ : ∃ o : ℝ, o = S.D.lo * aux_sym_11017 p * S.aux_sym_3172 + aux_sym_11017 p * S.D.o +
      g.β * (aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ o : ℝ, o = (aux_sym_10779 : ℝ) * (S.D.sumDef_92 + S.aux_sym_3172) := ⟨_, rfl⟩
  have h_step_36925 : 0 ≤ g.β * (aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) :=
    mul_nonneg (mul_nonneg g.fld_2271.le (by linarith)) h_step_44833
  have h_step_47550 : 0 ≤ S.D.lo * aux_sym_11017 p * S.aux_sym_3172 := mul_nonneg h_step_15028 S.fld_2038
  have h_step_15574 := mul_nonneg h_step_17208.le ho
  have h1 : m / θ - aux_sym_9350 ≤ AuxNs4528.aux_sym_281 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) (θ⁻¹ • (aux_sym_10779 • S.D.aux_sym_7528 S.D.aux_sym_7877.X)) S.auxDef_1458 := by
    rw [_root_.smul_smul, AuxNs2142.aux_lem_31313, h_step_44805]
    have hr : ((θ⁻¹ * aux_sym_10779 / AuxNs2142.aux_sym_521 p : ℝ≥0) : ℝ) = S.D.lo := by
      rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_inv, AuxNs2142.aux_eq_lem_7003, h_step_5732, h_step_10498, div_eq_iff h_step_42869,
        ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h_step_33380, one_mul]
    have hc := S.D.aux_lem_6402 _ hr.le
    rw [hr] at hc
    have hc' := mul_le_mul_of_nonneg_left hc h_step_17208.le
    have em : m / (θ : ℝ) = S.D.lo * aux_sym_11017 p * (S.D.sumDef_92 + S.aux_sym_3172) := by
      rw [hm, h_step_10498, h_step_5732, div_eq_iff h_step_33380]
      ring
    rw [em, h_step_41157]
    linarith
  have h2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀)) ^ 2 - aux_sym_9350 ≤
      AuxNs4528.aux_sym_281 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) ((ε / (1 - θ)) • w.auxDef_6224 p (S.xs S.D.c₀)) S.auxDef_1458 := by
    rw [aux_sym_5187, AuxNs2142.aux_lem_31313, h_step_44805, ← h_step_37209, hbc]
    have hr : ((b / AuxNs2142.aux_sym_521 p : ℝ≥0) : ℝ) = g.β / aux_sym_11017 p := by
      rw [NNReal.coe_div, AuxNs2142.aux_eq_lem_7003, hbc]
    have h_step_55624 : ((b / AuxNs2142.aux_sym_521 p : ℝ≥0) : ℝ) ≤ S.D.aux_sym_7877.aux_sym_998 := by
      rw [hr, S.fld_974]
      exact div_le_self g.fld_2271.le h_step_8187
    have hc := S.D.le_of_number_field_log_lem_3 (S.D.ul S.D.c₀) (S.D.off S.D.c₀) hh S.D.c₀ rfl V₀ h_step_47763 hpr (S.xs S.D.c₀) hx _ h_step_55624
    rw [hr] at hc
    have hc' := mul_le_mul_of_nonneg_left hc h_step_17208.le
    have key : aux_sym_11017 p * (g.β / aux_sym_11017 p * aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀)) ^ 2 - g.β / aux_sym_11017 p * (aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) =
        g.β * aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀)) ^ 2 - g.β * (aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) := by
      field_simp
    rw [h_step_41157]
    linarith
  have h3 : aux_sym_6129 (aux_sym_10779 • S.D.aux_sym_7528 S.D.aux_sym_7877.X) (w.auxDef_6224 p (S.xs S.D.c₀)) ≤ m := by
    rw [aux_sym_1725, aux_sym_876, hm]
    exact mul_le_mul_of_nonneg_left S.aux_sym_10747 (NNReal.coe_nonneg aux_sym_10779)
  have h4 : dist (S.auxDef_1458.aux_sym_347 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P))) (w.auxDef_6224 p (S.xs S.D.c₀)) ≤ S.D.aux_sym_2174 := by
    have e : S.auxDef_1458.aux_sym_347 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) = S.D.auxDef_261.aux_sym_347 ((primeDef_6 p.1.P).up (ringHomDef_152 p - 1) ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P))) := PrimeNnrealNs.aux_sym_347 _ _ _
    rw [e, h_step_44805, ← h_step_37209]
    exact S.D.dist_le_of_number_field_log_lem (S.D.ul S.D.c₀) (S.D.off S.D.c₀) hh S.D.c₀ rfl V₀ h_step_47763 hpr _ hx
  have G : (ε : ℝ) * aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀)) ^ 2 - aux_sym_9350 - aux_sym_2804 (aux_sym_10779 • S.D.aux_sym_7528 S.D.aux_sym_7877.X) * S.D.aux_sym_2174 ≤
      AuxNs4528.aux_sym_281 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) (aux_sym_10779 • S.D.aux_sym_7528 S.D.aux_sym_7877.X ⊞₂ ε • w.auxDef_6224 p (S.xs S.D.c₀)) S.auxDef_1458 - AuxNs4528.aux_sym_281 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) (aux_sym_10779 • S.D.aux_sym_7528 S.D.aux_sym_7877.X) S.auxDef_1458 :=
    aux_sym_5421 (p.1.P : ℕ) ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) θ ε h_step_54337 h_step_19380 hε0 h1 h2 h3 h4
  have h_step_19063 : aux_sym_6440.aux_sym_9799 (aux_sym_10779 • S.D.aux_sym_7528 S.D.aux_sym_7877.X) (aux_sym_10779 • w.auxDef_6224 p (S.aux_sym_6369.aux_sym_191 w.W)) := by
    rw [← hbx]
    exact AuxNs2142.aux_lem_20007 S.aux_sym_7448 aux_sym_10779
  have hk : aux_sym_6440.AuxNs5301 (aux_sym_10779 • S.D.aux_sym_7528 S.D.aux_sym_7877.X) (aux_sym_10779 • w.auxDef_6224 p (S.aux_sym_6369.aux_sym_191 w.W)) (w.auxDef_6224 p (S.xs S.D.c₀)) := by
    rw [← hbx]
    exact AuxNs2142.aux_sym_5039 S.aux_sym_4535 aux_sym_10779
  have h_step_9445 : (ε : ℝ) * aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀)) ^ 2 - (aux_sym_9350 + aux_sym_2804 (aux_sym_10779 • S.D.aux_sym_7528 S.D.aux_sym_7877.X) * S.D.aux_sym_2174) ≤
      AuxNs4528.aux_sym_281 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) (aux_sym_10779 • S.D.aux_sym_7528 S.D.aux_sym_7877.X ⊞₂ ε • w.auxDef_6224 p (S.xs S.D.c₀)) S.auxDef_1458 - AuxNs4528.aux_sym_281 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) (aux_sym_10779 • S.D.aux_sym_7528 S.D.aux_sym_7877.X) S.auxDef_1458 := by
    linarith [G]
  have aux_sym_2971 : aux_sym_2804 S.auxDef_1458 = aux_sym_2804 S.D.auxDef_261 := PrimeNnrealNs.aux_sym_4301 _ _
  have hζ : aux_sym_2804 S.auxDef_1458 ^ 2 ≤ aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀)) ^ 2 + (aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) := by
    rw [aux_sym_2971]
    exact S.D.le_of_number_field_log_lem_2 (S.D.ul S.D.c₀) (S.D.off S.D.c₀) hh V₀ h_step_47763 hpr _ hx
  have htT : (aux_sym_10779 : ℝ) ≤ g.β * sc.T ^ 2 := by
    refine h_step_24697.trans (mul_le_mul_of_nonneg_left ?_ g.fld_2271.le)
    rw [h_step_23329, ← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_8540 : -S.E.o ≤ AuxNs4528.aux_sym_281 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) (aux_sym_10779 • S.D.aux_sym_7528 S.D.aux_sym_7877.X) S.E.auxDef_261 - S.E.auxDef_261.aux_sym_92 := by
    have := S.E.le_of_nnreal_lem_99 aux_sym_10779 (by rw [← NNReal.coe_le_coe, NNReal.coe_one]; exact h_step_37396) hθ htT
    rwa [h_step_44191] at this
  have h_step_23817 := S.E.dist_le_lem_318 S.aux_sym_667 S.u' S.fld_2762
  have hβ' : -((aux_sym_10779 : ℝ) * S.aux_sym_3172) ≤ aux_sym_6129 (w.auxDef_6224 p S.u') (aux_sym_10779 • w.auxDef_6224 p (S.aux_sym_6369.aux_sym_191 w.W)) := by
    rw [eq_of_nnreal_lem_359]
    have := mul_le_mul_of_nonneg_left S.aux_sym_938 (NNReal.coe_nonneg aux_sym_10779)
    linarith
  have aux_sym_10233 : (ε : ℝ) * aux_sym_6129 S.auxDef_1458 S.E.auxDef_261 ≤ (ε : ℝ) * aux_sym_6129 (w.auxDef_6224 p S.u') (w.auxDef_6224 p (S.xs S.D.c₀)) + (aux_sym_10779 : ℝ) * S.aux_sym_3172 - -S.E.o +
      (S.E.aux_sym_2174 + √(2 * S.E.aux_sym_7097 (6 * S.E.aux_sym_2174 * √sc.T) / S.E.cur.k) / S.E.aux_sym_7877.aux_sym_998) *
        (aux_sym_2804 (aux_sym_10779 • S.D.aux_sym_7528 S.D.aux_sym_7877.X) + (ε : ℝ) * aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀))) +
      aux_sym_2804 S.E.auxDef_261 * √((ε : ℝ) ^ 2 *
        ((aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) + 2 * (ε : ℝ) * (aux_sym_9350 + aux_sym_2804 (aux_sym_10779 • S.D.aux_sym_7528 S.D.aux_sym_7877.X) * S.D.aux_sym_2174)) :=
    swap (p.1.P : ℕ) ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) OnePoint.infty ε h_step_19063 hk h_step_9445 hζ S.E.aux_sym_4288 h_step_8540 h_step_23817 hβ'
  have h_step_18726 := aux_sym_6881 (aux_sym_10779 • S.D.aux_sym_7528 S.D.aux_sym_7877.X)
  have hz : aux_sym_2804 (aux_sym_10779 • S.D.aux_sym_7528 S.D.aux_sym_7877.X) ≤ g.β * S.aux_sym_5427 ^ 4 := by
    rw [aux_eq_lem_14871]
    calc (aux_sym_10779 : ℝ) * aux_sym_2804 (S.D.aux_sym_7528 S.D.aux_sym_7877.X) ≤ (g.β * S.aux_sym_5427 ^ 3) * S.aux_sym_5427 :=
          mul_le_mul h_step_24697 h_step_33908 hF0 (mul_nonneg g.fld_2271.le (pow_nonneg h_step_2134 3))
      _ = g.β * S.aux_sym_5427 ^ 4 := by ring
  have h_step_2164 := aux_sym_6881 S.E.auxDef_261
  have h_step_49724 : aux_sym_2804 S.E.auxDef_261 ≤ 2 * S.aux_sym_5427 ^ 3 := by
    have h1 := S.E.aux_le_lem_236 S.u' S.fld_2762
    have h2 := LogNs18.aux_le_lem_1993 h_step_7433 h_step_23329 (aux_sym_6881 (w.auxDef_6224 p S.u')) S.aux_sym_7832
    have h3 : S.aux_sym_5427 ^ (-200 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    have h4 : (1 : ℝ) ≤ S.aux_sym_5427 ^ 6 := one_le_pow₀ (by linarith)
    refine AuxNs2142.aux_le_lem_10585 h_step_2164 (by have := pow_nonneg h_step_2134 3; linarith) ?_
    have e : (2 * S.aux_sym_5427 ^ 3) ^ 2 = 4 * S.aux_sym_5427 ^ 6 := by ring
    rw [e]
    linarith [S.aux_sym_7832]
  have aux_sym_6142 : (0 : ℝ) < S.E.cur.k := by
    rw [S.E.cur.hk]
    exact_mod_cast Nat.ceil_pos.mpr (pow_pos (by linarith) 60)
  have ho₂ : S.E.aux_sym_2174 + √(2 * S.E.aux_sym_7097 (6 * S.E.aux_sym_2174 * √sc.T) / S.E.cur.k) / S.E.aux_sym_7877.aux_sym_998 ≤
      9 * sc.T ^ (-3 : ℤ) :=
    AuxNs3841.aux_le_lem_4146 hT hβ S.E.aux_sym_7877.fld_529 aux_sym_6142
  have h_step_55078 : 0 ≤ S.E.aux_sym_2174 + √(2 * S.E.aux_sym_7097 (6 * S.E.aux_sym_2174 * √sc.T) / S.E.cur.k) / S.E.aux_sym_7877.aux_sym_998 :=
    add_nonneg (mul_nonneg (by norm_num) (zpow_nonneg (by linarith) _))
      (div_nonneg (Real.sqrt_nonneg _) (g.fld_2271.le.trans S.E.aux_sym_7877.fld_529))
  have hE := AuxNs3841.aux_le_lem_6246 (aux_sym_7788 := S.aux_sym_5427) (T := sc.T) (β := g.β) (ε := (ε : ℝ)) (t := (aux_sym_10779 : ℝ))
    (nz := aux_sym_2804 (aux_sym_10779 • S.D.aux_sym_7528 S.D.aux_sym_7877.X)) (aux_sym_6063 := aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀))) (h_step_9067 := aux_sym_2804 S.E.auxDef_261)
    (o₂ := S.E.aux_sym_2174 + √(2 * S.E.aux_sym_7097 (6 * S.E.aux_sym_2174 * √sc.T) / S.E.cur.k) / S.E.aux_sym_7877.aux_sym_998) (aux_sym_3172 := S.aux_sym_3172)
    (h_step_33120 := S.D.lo * aux_sym_11017 p) (Q := aux_sym_11017 p) (h_step_13047 := S.E.o) (o₁ := (aux_sym_2804 (w.auxDef_6224 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ))
    (g := aux_sym_9350 + aux_sym_2804 (aux_sym_10779 • S.D.aux_sym_7528 S.D.aux_sym_7877.X) * S.D.aux_sym_2174) h_step_7433 h_step_23329 hβ h_step_51897 (NNReal.coe_nonneg aux_sym_10779) h_step_24697 h_step_18726 hz hx0 h_step_14262 h_step_2164 h_step_49724
    h_step_55078 ho₂ S.fld_2038 S.fld_2660 h_step_17208.le h_step_48140 h_step_15028 h_step_46474 rfl (mul_nonneg (by linarith) h_step_44833) le_rfl
    (add_nonneg (by rw [h_step_41157]; linarith) (mul_nonneg h_step_18726 (mul_nonneg (by norm_num) (zpow_nonneg (by linarith) _))))
    (le_of_eq (by subst h_step_41157; rfl))
  have hfin : (ε : ℝ) * aux_sym_6129 S.auxDef_1458 S.E.auxDef_261 ≤ (ε : ℝ) * (aux_sym_6129 (w.auxDef_6224 p S.u') (w.auxDef_6224 p (S.xs S.D.c₀)) + S.aux_sym_5427 ^ (-31 : ℤ)) := by
    rw [mul_add]
    linarith [aux_sym_10233, hE]
  exact le_of_mul_le_mul_left hfin h_step_28058

end AuxNs3891

end aux_sym_9833.Field.AuxNs305.AuxNs6869

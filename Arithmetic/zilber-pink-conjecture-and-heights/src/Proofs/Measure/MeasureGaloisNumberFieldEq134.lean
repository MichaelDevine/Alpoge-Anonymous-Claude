module
public import Proofs.Measure.MeasureGaloisNumberField298
public import Proofs.General.ExpLe9
public import Proofs.Metric.PrimeDistNnrealEq5
public import Proofs.Measure.MeasureGaloisNumberFieldEq144

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs102

theorem aux_eq_lem_15804 (t : ℝ) (k : ℤ) : (t ^ 30) ^ k = t ^ (30 * k) := by
  rw [← zpow_natCast, ← zpow_mul]
  norm_num

theorem aux_lem_1546 {t : ℝ} (ht : 0 < t) (a b : ℤ) : t ^ a * t ^ b = t ^ (a + b) :=
  (zpow_add₀ ht.ne' a b).symm

theorem aux_sym_2007 {t : ℝ} (ht : 1 ≤ t) {a b : ℤ} (h : a ≤ b) : t ^ a ≤ t ^ b :=
  zpow_le_zpow_right₀ ht h

theorem aux_sym_216 {t : ℝ} (ht : 100 ≤ t) : 20 * t ^ (-600 : ℤ) + t ^ (-142 : ℤ) ≤ t ^ (-140 : ℤ) := by
  have aux_sym_9449 : 0 < t := by linarith
  have h1 : t ^ (-600 : ℤ) ≤ t ^ (-142 : ℤ) := aux_sym_2007 (by linarith) (by norm_num)
  have h2 : t ^ (2 : ℤ) * t ^ (-142 : ℤ) = t ^ (-140 : ℤ) := by rw [aux_lem_1546 aux_sym_9449]; norm_num
  have h3 : (21 : ℝ) ≤ t ^ (2 : ℤ) := by
    have : t ^ (2 : ℤ) = t ^ 2 := by exact_mod_cast zpow_natCast t 2
    rw [this]; nlinarith
  have h4 : 0 ≤ t ^ (-142 : ℤ) := by positivity
  nlinarith

theorem aux_le_lem_9465 {t x : ℝ} (ht : 100 ≤ t) (hx : 0 ≤ x) (hx2 : x ^ 2 ≤ t ^ 6) :
    (x + 1) * (t ^ 30) ^ (-8 : ℤ) ≤ t ^ (-200 : ℤ) := by
  have aux_sym_9449 : 0 < t := by linarith
  rw [aux_eq_lem_15804]
  have aux_sym_7858 : t ^ (3 : ℤ) = t ^ 3 := by exact_mod_cast zpow_natCast t 3
  have hx3 : x ≤ t ^ 3 := by
    have hp : 0 < x + t ^ 3 := by positivity
    nlinarith
  have h1 : 1 ≤ t ^ 3 := one_le_pow₀ (by linarith)
  have h3 : x + 1 ≤ 2 * t ^ (3 : ℤ) := by rw [aux_sym_7858]; linarith
  have h4 : (2 : ℝ) ≤ t ^ (37 : ℤ) := by
    have : t ^ (37 : ℤ) = t ^ 37 := by exact_mod_cast zpow_natCast t 37
    rw [this]; nlinarith [le_self_pow₀ (show (1 : ℝ) ≤ t by linarith) (show (37 : ℕ) ≠ 0 by norm_num)]
  have ha : 0 ≤ t ^ ((30 : ℤ) * (-8 : ℤ)) := by positivity
  calc (x + 1) * t ^ ((30 : ℤ) * (-8 : ℤ)) ≤ (2 * t ^ (3 : ℤ)) * t ^ ((30 : ℤ) * (-8 : ℤ)) :=
        mul_le_mul_of_nonneg_right h3 ha
    _ = 2 * (t ^ (3 : ℤ) * t ^ ((30 : ℤ) * (-8 : ℤ))) := by ring
    _ ≤ t ^ (37 : ℤ) * (t ^ (3 : ℤ) * t ^ ((30 : ℤ) * (-8 : ℤ))) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = t ^ (-200 : ℤ) := by rw [aux_lem_1546 aux_sym_9449, aux_lem_1546 aux_sym_9449]; norm_num

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs102

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs3891

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : aux_sym_360 L}
  (S : AuxNs3891 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p)

set_option maxHeartbeats 800000 in
theorem aux_sym_1727 (ζ : AuxNs4528 (primeDef_6 p.1.P) (w.A.res p.1.P).M) (aux_sym_2277 HI : ℝ≥0) (aux_sym_1718 aux_sym_1612 : ℝ)
    (aux_sym_5952 : S.nnrealDef_102 ζ aux_sym_2277 HI aux_sym_1718 aux_sym_1612) (h_step_25693 : g.β ≤ aux_sym_2277) (h_step_36193 : (aux_sym_2277 : ℝ) ≤ g.β * S.aux_sym_5427 ^ 2)
    (h_step_11381 : (aux_sym_2277 : ℝ) = S.E.aux_sym_7877.aux_sym_998) (h_step_52319 : (aux_sym_2277 : ℝ) ≤ S.E.lo) (h_step_17712 : 1 ≤ HI) (h_step_8480 : S.E.hi ≤ HI)
    (h_step_278 : (HI : ℝ) ≤ g.β * sc.T ^ 2) (h_step_33013 : (HI : ℝ) ≤ g.β * S.aux_sym_5427 ^ 3) (h_step_35839 : (HI : ℝ) ≤ Fintype.card C * aux_sym_2277 / 2) :
    aux_sym_6129 (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ aux_sym_6129 ζ S.E.auxDef_261 + S.aux_sym_5427 ^ (-31 : ℤ) := by
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  haveI : Nonempty C := ⟨S.D.c₀⟩
  obtain ⟨h_step_35628, h_step_6023, hJ1, hJ2, aux_sym_9446, aux_sym_10873⟩ := aux_sym_5952
  have h_step_49552 : (100 : ℝ) ≤ S.aux_sym_5427 := S.fld_1559
  have aux_sym_4786 : 0 < S.aux_sym_5427 := by linarith
  have h_step_45916 : 0 < g.β := g.fld_2271
  have h_step_25079 : (1 : ℝ) ≤ sc.T := by rw [S.T_eq]; exact one_le_pow₀ (by linarith)
  have h_step_10953 : 1 ≤ g.β := by
    obtain ⟨-, ⟨⟨-, -, h3, -⟩, -⟩⟩ := S.E.aux_sym_7415
    exact (one_le_pow₀ h_step_25079).trans h3
  have h_step_45186 : (0 : ℝ) ≤ aux_sym_2277 := aux_sym_2277.2
  have h_step_43712 : (0 : ℝ) ≤ HI := HI.2
  have h_step_5865 : 0 < aux_sym_2277 := by
    have : (0 : ℝ) < aux_sym_2277 := lt_of_lt_of_le h_step_45916 h_step_25693
    exact_mod_cast this
  have h_step_19725 : 0 < HI := lt_of_lt_of_le one_pos h_step_17712
  have h_step_50717 : ((S.δ : ℝ≥0) : ℝ) = S.aux_sym_5427 ^ (-40 : ℤ) := Real.coe_toNNReal _ (by positivity)
  have hδ : 0 < S.δ := Real.toNNReal_pos.2 (by positivity)
  have hδ1 : S.δ ≤ 1 := by
    have : S.aux_sym_5427 ^ (-40 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    exact Real.toNNReal_le_one.2 this
  have h_step_16654 : 0 ≤ S.aux_sym_2487 := by unfold aux_sym_2487; positivity
  have ho₁ : (0 : ℝ) ≤ S.aux_sym_5427 ^ (-200 : ℤ) := by positivity
  have h_step_50586 : S.E.o = 20 * g.β * S.aux_sym_5427 ^ (-600 : ℤ) := by
    unfold aux_sym_2505.o; rw [S.T_eq, MeasureGaloisNs102.aux_eq_lem_15804]; norm_num
  have h_step_20283 := MeasureGaloisNs102.aux_sym_216 h_step_49552
  have h_step_10348 : S.aux_sym_5427 ^ (-143 : ℤ) ≤ S.aux_sym_5427 ^ (-142 : ℤ) := MeasureGaloisNs102.aux_sym_2007 (by linarith) (by norm_num)
  have h_step_53330 : S.aux_sym_5427 ^ (-198 : ℤ) ≤ S.aux_sym_5427 ^ (-142 : ℤ) := MeasureGaloisNs102.aux_sym_2007 (by linarith) (by norm_num)
  have e2 : S.aux_sym_5427 ^ 2 * S.aux_sym_5427 ^ (-145 : ℤ) = S.aux_sym_5427 ^ (-143 : ℤ) := by
    rw [← zpow_natCast, MeasureGaloisNs102.aux_lem_1546 aux_sym_4786]; norm_num
  have aux_sym_7858 : S.aux_sym_5427 ^ 3 * S.aux_sym_5427 ^ (-145 : ℤ) = S.aux_sym_5427 ^ (-142 : ℤ) := by
    rw [← zpow_natCast, MeasureGaloisNs102.aux_lem_1546 aux_sym_4786]; norm_num
  have h_step_21217 : S.aux_sym_5427 ^ 2 * S.aux_sym_5427 ^ (-200 : ℤ) = S.aux_sym_5427 ^ (-198 : ℤ) := by
    rw [← zpow_natCast, MeasureGaloisNs102.aux_lem_1546 aux_sym_4786]; norm_num
  have h_step_27504 : S.aux_sym_2487 = g.β * S.aux_sym_5427 ^ (-140 : ℤ) := rfl
  have hinj : Function.Injective S.E.aux_sym_283 := fun a b h => S.E.inj (OnePoint.coe_injective h)
  obtain ⟨aux_sym_6713, hleft⟩ : ∃ aux_sym_6713 : OnePoint (aux_sym_7243 p.1.P) → C, ∀ v, aux_sym_6713 (S.E.aux_sym_283 v) = v :=
    ⟨Function.invFun S.E.aux_sym_283, Function.leftInverse_invFun hinj⟩
  set V : Finset (OnePoint (aux_sym_7243 p.1.P)) := Finset.univ.image S.E.aux_sym_283 with h_step_49860
  have h_step_35401 : (OnePoint.infty : OnePoint (aux_sym_7243 p.1.P)) ∉ V := by
    simp [h_step_49860, aux_sym_2505.aux_sym_283]
  have hcard : V.card = Fintype.card C := by
    rw [h_step_49860, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hq : 1 ≤ V.card := by rw [hcard]; exact Fintype.card_pos
  have h_step_54419 : (HI : ℝ) ≤ V.card * aux_sym_2277 / 2 := by rw [hcard]; exact h_step_35839
  have hoff : ∀ v v', S.E.aux_sym_7877.τ • S.D.ul v ≠ (S.E.cur.cN v' : 𝓞 L) := by
    intro v v'; have := S.E.off v v'; rwa [S.aux_sym_7830] at this
  have hh : ∀ v, Real.log (1 + NumberField.house (S.D.ul v : L)) ≤ sc.T ^ 2 := by
    intro v
    have hH := S.E.aux_sym_7599 v
    rw [S.aux_sym_7830] at hH
    have h_step_8519 : 0 ≤ NumberField.house (S.D.ul v : L) := NumberField.house_nonneg _
    have h_step_38444 : (100 : ℝ) ≤ sc.T := by
      rw [S.T_eq]; exact h_step_49552.trans (le_self_pow₀ (by linarith) (by norm_num))
    have h_step_34886 : 1 ≤ sc.T ^ 62 := one_le_pow₀ h_step_25079
    have h1 : 1 + NumberField.house (S.D.ul v : L) ≤ sc.T ^ 63 := by
      have : sc.T ^ 63 = sc.T * sc.T ^ 62 := by ring
      rw [this]; nlinarith
    have h2 : Real.log (1 + NumberField.house (S.D.ul v : L)) ≤ 63 * Real.log sc.T := by
      have e : Real.log (sc.T ^ 63) = 63 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      rw [← e]; exact Real.log_le_log (by linarith) h1
    have h3 : Real.log sc.T ≤ sc.T := by
      have := Real.log_le_sub_one_of_pos (show 0 < sc.T by linarith); linarith
    nlinarith
  have h_step_20059 : 20 * (g.β * S.aux_sym_5427 ^ (-600 : ℤ)) + g.β * S.aux_sym_5427 ^ (-142 : ℤ) ≤ g.β * S.aux_sym_5427 ^ (-140 : ℤ) := by
    have := mul_le_mul_of_nonneg_left h_step_20283 h_step_45916.le
    linarith
  have h_step_19968 : g.β * S.aux_sym_5427 ^ (-143 : ℤ) ≤ g.β * S.aux_sym_5427 ^ (-142 : ℤ) := mul_le_mul_of_nonneg_left h_step_10348 h_step_45916.le
  have h_step_27103 : g.β * S.aux_sym_5427 ^ (-198 : ℤ) ≤ g.β * S.aux_sym_5427 ^ (-142 : ℤ) := mul_le_mul_of_nonneg_left h_step_53330 h_step_45916.le
  have h_step_38250 : 0 ≤ g.β * S.aux_sym_5427 ^ (-600 : ℤ) := by positivity
  have h_step_28730 : 0 ≤ g.β * S.aux_sym_5427 ^ (-142 : ℤ) := by positivity
  have hx0 : 0 ≤ aux_sym_2804 (w.auxDef_6224 p (S.us S.D.c₀)) := dist_nonneg
  have hs := MeasureGaloisNs102.aux_le_lem_9465 h_step_49552 hx0 S.aux_sym_6410
  have h_step_24164 : aux_sym_2804 S.E.auxDef_261 ^ 2 ≤ S.aux_sym_6170 + S.aux_sym_5427 ^ (-200 : ℤ) := by
    obtain ⟨V₀, h_step_47763, hpr, aux_sym_6778⟩ := S.fld_2148 S.D.c₀
    have h := S.E.le_of_number_field_log_lem_2 (S.D.ul S.D.c₀) (hoff S.D.c₀) (hh S.D.c₀) V₀ h_step_47763 hpr _ aux_sym_6778
    rw [S.T_eq] at h
    unfold AuxNs3891.aux_sym_6170 AuxNs3891.u
    linarith
  have h_step_50965 : 0 ≤ S.E.aux_sym_1612 := by
    unfold aux_sym_2505.aux_sym_1612 integralNnrealFinsetDef_3
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      setIntegral_nonneg measurableSet_Ioi fun _ hμ => div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have hFs : ∀ z ∈ V, S.E.aux_sym_7528 S.E.Y ⊞₂ (fun z => S.E.aux_sym_7528 fun o => (S.E.aux_sym_3073 (aux_sym_6713 z) o, S.E.aux_sym_7877.T₀ o)) z =
      w.auxDef_6224 p (S.B.top w.W) := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    exact MeasureGaloisNs189.aux_eq_lem_10695 S v
  have hΦ : ∀ z ∈ V, aux_sym_2804 ((fun z => S.Φ (aux_sym_6713 z)) z) ^ 2 = S.aux_sym_6063 := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft, AuxNs3891.Φ, AuxNs3891.aux_sym_6063, S.aux_sym_7192 v]
  have hu : ∀ z ∈ V, aux_sym_2804 ((fun z => S.u (aux_sym_6713 z)) z) ^ 2 = S.aux_sym_6170 := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft, AuxNs3891.u, AuxNs3891.aux_sym_6170, S.aux_sym_10794 v]
  have he : ∀ z ∈ V, aux_sym_6129 (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ aux_sym_6129 ((fun z => S.Φ (aux_sym_6713 z)) z) ((fun z => S.u (aux_sym_6713 z)) z) := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft, AuxNs3891.Φ, AuxNs3891.u]
    exact le_of_eq (S.aux_sym_4277 v).symm
  have h_step_14870 : -S.aux_sym_2487 ≤ AuxNs4528.aux_sym_281 OnePoint.infty (HI • S.E.aux_sym_7528 S.E.Y) S.E.auxDef_261 - S.E.auxDef_261.aux_sym_92 := by
    have h := S.E.le_of_nnreal_lem_193 HI h_step_17712 h_step_8480 h_step_278
    have : (0 : ℝ) ≤ HI * S.E.aux_sym_1612 := mul_nonneg h_step_43712 h_step_50965
    rw [h_step_27504]
    linarith
  have h_step_55036 : ∀ z ∈ V, (aux_sym_2277 : ℝ) * aux_sym_1718 - S.aux_sym_2487 ≤
      AuxNs4528.aux_sym_281 z (aux_sym_2277 • (fun z => S.E.aux_sym_7528 fun o => (S.E.aux_sym_3073 (aux_sym_6713 z) o, S.E.aux_sym_7877.T₀ o)) z) ζ := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    exact hJ2 v
  have h_step_56184 : ∀ z ∈ V, (aux_sym_2277 : ℝ) * S.aux_sym_6170 - S.aux_sym_2487 ≤
      AuxNs4528.aux_sym_281 z (aux_sym_2277 • (fun z => S.E.aux_sym_7528 fun o => (S.E.aux_sym_3073 (aux_sym_6713 z) o, S.E.aux_sym_7877.T₀ o)) z) S.E.auxDef_261 := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    have h := S.E.le_of_nnreal_lem_50 v aux_sym_2277 h_step_52319
    have h1 : (aux_sym_2277 : ℝ) * S.aux_sym_6170 ≤ aux_sym_2277 * (S.E.aux_sym_1718 + S.aux_sym_3172) := mul_le_mul_of_nonneg_left S.aux_sym_1658 h_step_45186
    have h2 : (aux_sym_2277 : ℝ) * S.aux_sym_3172 ≤ g.β * S.aux_sym_5427 ^ 2 * S.aux_sym_5427 ^ (-145 : ℤ) :=
      mul_le_mul h_step_36193 S.fld_2660 S.fld_2038 (by positivity)
    rw [mul_assoc, e2] at h2
    rw [h_step_27504]
    linarith
  have h_step_48055 : ∀ z ∈ V, ((S.δ * aux_sym_2277 : ℝ≥0) : ℝ) * S.aux_sym_6063 - S.aux_sym_2487 ≤
      AuxNs4528.aux_sym_281 z ((S.δ * aux_sym_2277) • (fun z => S.Φ (aux_sym_6713 z)) z) ζ := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    exact aux_sym_9446 v
  have h_step_10903 : ∀ z ∈ V, (aux_sym_2277 : ℝ) * S.aux_sym_6170 - S.aux_sym_2487 ≤ AuxNs4528.aux_sym_281 z (aux_sym_2277 • (fun z => S.u (aux_sym_6713 z)) z) S.E.auxDef_261 := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    obtain ⟨V₁, hV₁, h_step_37665, h_step_49698⟩ := S.fld_2148 v
    have h := S.E.le_of_number_field_log_lem_3 (S.D.ul v) (hoff v) (hh v) v (by rw [S.aux_sym_7830]) V₁ hV₁ h_step_37665 (S.us v) h_step_49698 aux_sym_2277 h_step_11381.le
    rw [S.aux_sym_10794 v, S.T_eq] at h
    have h3 : (aux_sym_2277 : ℝ) * ((aux_sym_2804 (w.auxDef_6224 p (S.us S.D.c₀)) + 1) * (S.aux_sym_5427 ^ 30) ^ (-8 : ℤ)) ≤
        g.β * S.aux_sym_5427 ^ 2 * S.aux_sym_5427 ^ (-200 : ℤ) := mul_le_mul h_step_36193 hs (by positivity) (by positivity)
    rw [mul_assoc, h_step_21217] at h3
    unfold AuxNs3891.aux_sym_6170 AuxNs3891.u
    rw [h_step_27504]
    linarith
  have h_step_43579 : -(HI : ℝ) * S.aux_sym_6170 - S.aux_sym_2487 ≤ HI * aux_sym_6129 S.E.auxDef_261 (AuxNs4528.aux_sym_2745 (primeDef_6 p.1.P) (w.auxDef_6224 p (S.B.aux_sym_191 w.W))) := by
    have hB' : S.B.Is fun o => (S.E.aux_sym_7877.X o, S.E.aux_sym_7877.T₀ o, S.E.Y o) := by
      rw [S.X_eq, S.fld_2483, S.aux_sym_8968]; exact S.hB
    have h := S.E.aux_le_lem_6281 S.B hB'
    have h1 := mul_le_mul_of_nonneg_left h h_step_43712
    have hm := mul_le_mul_of_nonneg_left S.aux_sym_4994 h_step_43712
    have h_step_16611 : 0 ≤ S.E.o := by rw [h_step_50586]; positivity
    have hr : (HI : ℝ) / (g.β * sc.T ^ 2) ≤ 1 := div_le_one_of_le₀ h_step_278 (by positivity)
    have h2 : (HI : ℝ) * (S.E.o / (g.β * sc.T ^ 2)) ≤ S.E.o := by
      rw [← mul_div_assoc, mul_comm, mul_div_assoc]
      exact mul_le_of_le_one_right h_step_16611 hr
    have h3 : (HI : ℝ) * S.aux_sym_3172 ≤ g.β * S.aux_sym_5427 ^ 3 * S.aux_sym_5427 ^ (-145 : ℤ) :=
      mul_le_mul h_step_33013 S.fld_2660 S.fld_2038 (by positivity)
    rw [mul_assoc, aux_sym_7858] at h3
    unfold AuxNs3891.aux_sym_6170 AuxNs3891.u
    rw [h_step_27504]
    linarith
  have key := aux_sym_9833.Field.AuxNs6869.le_of_nnreal_finset_lem_4 (K := aux_sym_7243 p.1.P) (M := (w.A.res p.1.P).M) (p.1.P : ℕ) V h_step_35401 hq aux_sym_2277 HI S.δ
    h_step_5865 h_step_19725 h_step_54419 hδ hδ1 h_step_16654 ho₁ (T := w.auxDef_6224 p (S.B.top w.W)) (T' := w.auxDef_6224 p (S.B.aux_sym_191 w.W))
    (aux_sym_8763 := S.E.aux_sym_7528 S.E.Y) S.aux_sym_1129 (fun z => S.E.aux_sym_7528 fun o => (S.E.aux_sym_3073 (aux_sym_6713 z) o, S.E.aux_sym_7877.T₀ o))
    (fun z => S.Φ (aux_sym_6713 z)) (fun z => S.u (aux_sym_6713 z)) hFs aux_sym_1718 aux_sym_1612 S.aux_sym_6063 S.aux_sym_6170 (aux_sym_6129 (S.Φ S.D.c₀) (S.u S.D.c₀)) hΦ hu he
    (ξ := ζ) (η := S.E.auxDef_261) h_step_35628 S.E.aux_sym_4288 h_step_6023 h_step_24164 hJ1 h_step_14870 h_step_55036 h_step_56184 h_step_48055 h_step_10903 aux_sym_10873 h_step_43579
  rw [h_step_50717, h_step_27504] at key
  have hnum := aux_le_lem_9600 (nN := S.aux_sym_6063) (aux_sym_6170 := S.aux_sym_6170) h_step_49552 h_step_10953 h_step_25693 (sq_nonneg _) S.aux_sym_663 (sq_nonneg _) S.aux_sym_6410
  refine key.trans ?_
  show aux_sym_6129 ζ S.E.auxDef_261 + S.aux_sym_5427 ^ (-40 : ℤ) * (S.aux_sym_6063 + S.aux_sym_6170) / 2 + 12 * (g.β * S.aux_sym_5427 ^ (-140 : ℤ)) / ((S.aux_sym_5427 ^ (-40 : ℤ)) ^ 2 * aux_sym_2277) +
    2 * S.aux_sym_5427 ^ (-200 : ℤ) / S.aux_sym_5427 ^ (-40 : ℤ) ≤ aux_sym_6129 ζ S.E.auxDef_261 + S.aux_sym_5427 ^ (-31 : ℤ)
  linarith

end AuxNs3891

end aux_sym_9833.Field.AuxNs305.AuxNs6869

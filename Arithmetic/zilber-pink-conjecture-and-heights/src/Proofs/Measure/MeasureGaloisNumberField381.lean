module
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.Measure.MeasureGaloisNumberField364
public import Proofs.Measure.MeasurableMeasureIntegrable80
import Proofs.Measure.MeasureGaloisNumberFieldEq146
import Proofs.Measure.MeasureGaloisNumberField313
import Proofs.Measure.MeasurableMeasureIntegrableLe75
import Proofs.Measure.MeasureGaloisNumberFieldLe373
import Proofs.Measure.MeasureGaloisNumberField327
import Proofs.Measure.MeasureGaloisNumberFieldLe390
import Proofs.Measure.MeasureNnreal18
import Proofs.Measure.MeasurableMeasureLog7

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.AuxNs786

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs166

theorem aux_lem_4221 (w : AuxNs1686 L) {ω : AuxNs26} {S : ℝ} {n q₀ q q₁ : ℕ} (h₀ : w.AuxNs2627 ω S n (fun _ : Unit => q₀))
    (h₁ : w.AuxNs2627 ω S n (fun _ : Unit => q₁)) (hq₀ : q₀ ≤ q) (hq₁ : q ≤ q₁) (hq : 0 < q) :
    w.AuxNs2627 ω S n (fun _ : Unit => q) := by
  intro α
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hq₁))
    (by positivity)) (h₁ α).1, fun P hP => le_trans ((h₀ α).2 P hP) (by exact_mod_cast hq₀)⟩

theorem aux_lem_21459 (w : AuxNs1686 L) {ω : AuxNs26} {S : ℝ} {j n q : ℕ} (hjn : j ≤ n)
    (hq : w.AuxNs2627 ω S n (fun _ : Unit => q)) : w.AuxNs2627 ω S j (fun _ : Unit => q) := by
  intro α
  obtain ⟨aux_sym_5417, aux_sym_8976⟩ := hq α
  refine ⟨aux_sym_5417, fun P hP => le_trans ?_ (aux_sym_8976 P hP)⟩
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 hjn) (by norm_num)) (by positivity)

end MeasureGaloisNs166

set_option maxHeartbeats 800000 in
theorem AuxNs1686.sqrt_lem_4 (w : AuxNs1686 L) {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n n' j : ℕ}
    (hj : 1 ≤ j) (hjn : j ≤ n) (h_step_54661 : j ≤ n') {lo hi de e : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de)
    (h_step_35206 : de ≤ 1 / 10) (h_step_27993 : 20 / de * ((((4 * j + 2) ^ 3) : ℕ) : ℝ) / 4 ≤ S) (he : 0 ≤ e)
    (aux_sym_7719 : e ≤ de / (50 * ((((4 * j + 2) ^ 3) : ℕ) : ℝ))) {aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL : ℝ}
    (hH : 0 < aux_sym_826 ∧ aux_sym_826 ≤ lo ∧ 8 * ((((4 * j + 2) ^ 3) : ℕ) : ℝ) * hi ≤ aux_sym_9436) (hU : 0 < h_step_23122 ∧ h_step_23122 ≤ lo ∧ h_step_731 = 2 * hi)
    (hL : 0 < h_step_53533 ∧ h_step_53533 < lL ∧ 2 * lo * (1 / h_step_53533 - 1 / lL) = 1 ∧ 8 * hi ≤ lL)
    (hz : ∀ i, n' ≤ i → ∀ μ, aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ = 0 ∧ aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ = 0 ∧
      aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ = 0)
    {β : L ≃ₐ[ℚ] L} {q₁ q₀ q : ℕ} [NeZero q₁] [NeZero q₀] [NeZero q] (hq₁ : w.AuxNs2627 ω S n' (fun _ : Unit => q₁))
    (hq₀ : w.AuxNs2627 ω S n' (fun _ : Unit => q₀)) (hq : w.AuxNs2627 ω S n (fun _ : Unit => q)) (h_step_32838 : (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 40 ≤ q₁)
    (h_step_33720 : (q : ℝ) * S ^ 20 ≤ q₀) (h_step_40633 : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * S ^ 20 ≤ q₀)
    {B e₀ : ℝ} (hB : 0 ≤ B) (h_step_27561 : (4 + 40 / de) * B + 40 * S ^ 30 ≤ G) (he₀ : 0 ≤ e₀)
    (h_step_48278 : (4 + 40 / de) * e₀ + 40 / S ≤ 1)
    (h_step_5067 : w.AuxNs346 ω S n' (fun _ (_ : Unit) => aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3)) β (fun _ : Unit => q₁) B e₀)
    (h_step_7080 : w.AuxNs346 ω S n' (fun _ (_ : Unit) => aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3)) β (fun _ : Unit => q₁) B e₀)
    (hLr : w.AuxNs346 ω S n' (fun _ (_ : Unit) => aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3)) β (fun _ : Unit => q₁) B e₀) :
    w.AuxNs346 ω S n (fun _ (_ : Unit) => aux_sym_55 j (Set.Ioc lo hi)) β (fun _ : Unit => q)
      ((4 + 40 / de) * B + 40 * S ^ 30) ((4 + 40 / de) * e₀ + 40 / S + Real.sqrt (3 * j * de)) := by
  have h_step_4953 : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_step_7190 : (0 : ℝ) < (((4 * j + 2) ^ 3 : ℕ) : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlH : aux_sym_826 ≤ aux_sym_9436 := by nlinarith [hH.2.1, hH.2.2, hN1]
  have h_step_50655 : h_step_23122 ≤ h_step_731 := by linarith [hU.2.1, hU.2.2]
  have aux_sym_8122 := fun μ => aux_sym_7357.aux_le_lem_1594 hH.1 hlH μ
  have h_step_22266 := fun μ => aux_sym_7357.aux_le_lem_1594 hU.1 h_step_50655 μ
  have aux_sym_8722 := fun μ => aux_sym_7357.aux_le_lem_1594 hL.1 hL.2.1.le μ
  have h_step_30369 := log_le_lem_501 hS1 (AuxNs1686.AuxNs2627.aux_sym_345 w hq₁)
  have h_step_1792 : (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 ≤ S := by
    have : (1 : ℝ) ≤ 20 / de := by rw [le_div_iff₀ hde]; linarith
    nlinarith
  have aux_sym_4181 := of_measurable_lem_13 (aux_sym_7357.measurable_lem_102 aux_sym_826 aux_sym_9436) aux_sym_8122 he (fun i hi μ => (hz i hi μ).1)
  have sU := of_measurable_lem_13 (aux_sym_7357.measurable_lem_102 h_step_23122 h_step_731) h_step_22266 he (fun i hi μ => (hz i hi μ).2.1)
  have aux_sym_829 := of_measurable_lem_13 (aux_sym_7357.measurable_lem_102 h_step_53533 lL) aux_sym_8722 he (fun i hi μ => (hz i hi μ).2.2)
  have h_step_26679 : AuxNs2219 ω S n' (fun _ (_ : Unit) => aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3)) :=
    of_log_nnreal_lem_7 aux_sym_4181 (fun i μ => (aux_le_lem_10187 aux_sym_8122 he _ i μ).trans h_step_1792) hS1 h_step_30369
  have hceil : S ≤ (⌈S⌉₊ : ℝ) := Nat.le_ceil S
  have h_step_52582 : (1 : ℝ) ≤ (⌈S⌉₊ : ℝ) := hS1.trans hceil
  have h_step_14798 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
  have h_step_31928 : (0 : ℝ) < q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₀)
  have h_step_13127 : S ^ 20 ≤ (⌈S⌉₊ : ℝ) ^ 20 := pow_le_pow_left₀ hS0.le hceil 20
  have h_step_14829 : ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) * S ^ 20 ≤ q₁ := by
    push_cast
    calc (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 20 * S ^ 20 ≤ (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 20 * (⌈S⌉₊ : ℝ) ^ 20 := by gcongr
      _ = (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 40 := by ring
      _ ≤ q₁ := h_step_32838
  have h_step_10638 : (q₀ : ℝ) * S ^ 20 ≤ ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) := by push_cast; gcongr
  have h_step_23292 : 0 < q₀ * ⌈S⌉₊ ^ 20 := by
    have : 0 < ⌈S⌉₊ := Nat.ceil_pos.mpr hS0
    exact Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q₀)) (pow_pos this 20)
  haveI : NeZero (q₀ * ⌈S⌉₊ ^ 20) := ⟨h_step_23292.ne'⟩
  have h_step_14370 : w.AuxNs2627 ω S n' (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) := by
    refine MeasureGaloisNs166.aux_lem_4221 w hq₀ hq₁ ?_ ?_ h_step_23292
    · exact_mod_cast (le_mul_of_one_le_right h_step_31928.le h_step_14798).trans h_step_10638
    · have := (le_mul_of_one_le_right (by positivity) h_step_14798).trans h_step_14829
      exact_mod_cast this
  have hB1 : B ≤ G := by
    have : (0 : ℝ) ≤ 40 / de := by positivity
    nlinarith [pow_pos hS0 30]
  have he1 : e₀ ≤ 1 := by
    have : (0 : ℝ) ≤ 40 / de := by positivity
    nlinarith [div_pos (by norm_num : (0:ℝ) < 40) hS0]
  have hσ : 2 * (Fintype.card Unit : ℝ) ≤ S := by simp; linarith
  have h_step_10780 : ((AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal : ℝ) ≤ S := by
    rw [Real.coe_toNNReal _ (AuxNs5789.aux_le_lem_5804 _ _ _ _)]
    exact (AuxNs5789.aux_le_lem_10187 le_rfl le_rfl _ _).trans h_step_1792
  have h1 := AuxNs1686.AuxNs346.aux_sym_23 hreg h_step_26679 hσ hq₁ h_step_14370 (fun _ => h_step_14829) h_step_10780 hB1 he1 h_step_5067
  have h_step_34070 : (400 : ℝ) ≤ 40 / de := by rw [le_div_iff₀ hde]; linarith
  have h_step_44574 : (((4 * j + 2) ^ 3 : ℕ) : ℝ) ≤ S := by
    have h_step_41701 : (4 : ℝ) ≤ 20 / de := by rw [le_div_iff₀ hde]; linarith
    have h := mul_le_mul_of_nonneg_right h_step_41701 (by positivity : (0 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4)
    have e1 : 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
    linarith
  have h_step_36904 : (0 : ℝ) < 1 / S := by positivity
  have h_step_52864 : (0 : ℝ) < S ^ 30 := by positivity
  have h_step_18687 : AuxNs5949 n' (fun i μ => aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal) :=
    of_measurable_nnreal_lem_26 (a := aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3)) (F := fun x => x - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal) aux_sym_4181
      (fun _ _ h => tsub_le_tsub_right h _) (zero_tsub _) (measurable_id.sub_const _)
  have aux_sym_949 : ∀ i μ, ((aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal : ℝ≥0) : ℝ) ≤
      aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ := fun i μ => by exact_mod_cast tsub_le_self
  have h_step_46247 : AuxNs2219 ω S n' (fun _ (_ : Unit) i μ => aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal) :=
    of_log_nnreal_lem_7 h_step_18687 (fun i μ => (aux_sym_949 i μ).trans ((aux_le_lem_10187 aux_sym_8122 he _ i μ).trans h_step_1792)) hS1 h_step_30369
  have h_step_48525 : w.AuxNs346 ω S n' (fun _ (_ : Unit) i μ => aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)
      β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) (B + 2 * S ^ 30) (e₀ + 2 / S) := h1
  have h_step_7473 : 4 * B + 40 / de * B + 40 * S ^ 30 ≤ G := by
    have e1 : (4 + 40 / de) * B = 4 * B + 40 / de * B := by ring
    linarith
  have h_step_19988 : 4 * e₀ + 40 / de * e₀ + 40 / S ≤ 1 := by
    have e1 : (4 + 40 / de) * e₀ = 4 * e₀ + 40 / de * e₀ := by ring
    linarith
  have h_step_17942 : 0 ≤ 40 / de * B := by positivity
  have h_step_4257 : 0 ≤ 40 / de * e₀ := by positivity
  have h_step_56075 : 40 / S = 40 * (1 / S) := by ring
  have h_step_6083 : 2 / S = 2 * (1 / S) := by ring
  have h_step_32419 : ∀ _ : Unit, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * S ^ 40 ≤ ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) := by
    intro _ P hP
    push_cast
    have h := h_step_40633 P hP
    calc 8 * (P : ℝ) ^ n' * S ^ 40 = 8 * (P : ℝ) ^ n' * S ^ 20 * S ^ 20 := by ring
      _ ≤ (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 20 := mul_le_mul h h_step_13127 (by positivity) h_step_31928.le
  have h_step_12253 : AuxNs5949 n' (fun i μ => 4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) :=
    of_measurable_nnreal_lem_26 (a := fun i μ => aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal) (F := fun x => 4 * x) h_step_18687
      (fun _ _ h => mul_le_mul_of_nonneg_left h zero_le) (mul_zero 4) (measurable_id.const_mul 4)
  have h_step_14574 : AuxNs2219 ω S n' (fun _ (_ : Unit) i μ => 4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) :=
    of_log_nnreal_lem_7 h_step_12253 (fun i μ => by
      have := (aux_sym_949 i μ).trans (aux_le_lem_10187 aux_sym_8122 he _ i μ)
      push_cast
      linarith) hS1 h_step_30369
  have h2 : w.AuxNs346 ω S n' (fun _ (_ : Unit) i μ => 4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      (4 * (B + 2 * S ^ 30)) (4 * (e₀ + 2 / S) + 1 / S) :=
    AuxNs1686.AuxNs346.smul hreg h_step_46247 (c := 4) (by norm_num; linarith) h_step_14574 h_step_14370 (by linarith) (by linarith)
      (by push_cast; linarith) h_step_48525
  have h_step_10975 : AuxNs5949 n' (fun i μ => min (4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1) :=
    of_measurable_nnreal_lem_26 (a := fun i μ => 4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) (F := fun x => min x 1) h_step_12253
      (fun _ _ h => min_le_min h le_rfl) (by simp) (measurable_id.min measurable_const)
  have h_step_4824 : AuxNs2219 ω S n' (fun _ (_ : Unit) i μ => min (4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1) :=
    of_log_nnreal_lem_7 h_step_10975 (fun i μ => by
      have h : ((min (4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
      linarith) hS1 h_step_30369
  have h3 : w.AuxNs346 ω S n' (fun _ (_ : Unit) i μ => min (4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      (4 * (B + 2 * S ^ 30) + 2 * S ^ 30) (4 * (e₀ + 2 / S) + 1 / S + 2 / S) :=
    AuxNs1686.AuxNs346.aux_decl_243 hreg h_step_14574 hσ h_step_14370 h_step_32419 (θ := 1) (by norm_num; linarith) (by linarith) (by linarith) h2
  have hρ : ((((20 / de).toNNReal : ℝ≥0)) : ℝ) = 20 / de := Real.coe_toNNReal _ (by positivity)
  have h_step_42511 : 20 / de ≤ S := by
    have h_step_23923 : (1 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by
      have : (4 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) := by
        have : 4 ≤ (4 * j + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ 4 * j + 2) 3)
        exact_mod_cast this
      linarith
    have h := mul_le_mul_of_nonneg_left h_step_23923 (by positivity : (0 : ℝ) ≤ 20 / de)
    have e1 : 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
    linarith
  have h_step_29965 : 20 / de * e₀ = 40 / de * e₀ / 2 := by ring
  have h_step_43726 : 20 / de * B = 40 / de * B / 2 := by ring
  have h_step_10253 : ∀ _ : Unit, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * S ^ 40 ≤ (q₁ : ℝ) := by
    intro u P hP
    have h := h_step_32419 u P hP
    have h' : ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) ≤ ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) * S ^ 20 :=
      le_mul_of_one_le_right (by positivity) h_step_14798
    linarith
  have h_step_40171 : AuxNs2219 ω S n' (fun _ (_ : Unit) => aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3)) :=
    of_log_nnreal_lem_7 sU (fun i μ => (aux_le_lem_10187 h_step_22266 he _ i μ).trans h_step_1792) hS1 h_step_30369
  have h_step_3888 : AuxNs5949 n' (fun i μ => (20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) :=
    of_measurable_nnreal_lem_26 (a := aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3)) (F := fun x => (20 / de).toNNReal * x) sU
      (fun _ _ h => mul_le_mul_of_nonneg_left h zero_le) (mul_zero _) (measurable_id.const_mul _)
  have h_step_22309 : AuxNs2219 ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) :=
    of_log_nnreal_lem_7 h_step_3888 (fun i μ => by
      push_cast
      rw [hρ]
      have h := aux_le_lem_10187 h_step_22266 he ((4 * j + 2) ^ 3) i μ
      calc 20 / de * ((aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ : ℝ≥0) : ℝ) ≤ 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) := by gcongr
        _ = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
        _ ≤ S := h_step_27993) hS1 h_step_30369
  have h_step_29993 : w.AuxNs346 ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S) :=
    AuxNs1686.AuxNs346.smul hreg h_step_40171 (c := (20 / de).toNNReal) (by rw [hρ]; exact h_step_42511) h_step_22309 hq₁ hB1 he1 (by rw [hρ]; linarith) h_step_7080
  have h_step_22341 : AuxNs5949 n' (fun i μ => min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) 1) :=
    of_measurable_nnreal_lem_26 (a := fun i μ => (20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) (F := fun x => min x 1) h_step_3888
      (fun _ _ h => min_le_min h le_rfl) (by simp) (measurable_id.min measurable_const)
  have h_step_16292 : AuxNs2219 ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) 1) :=
    of_log_nnreal_lem_7 h_step_22341 (fun i μ => by
      have h : ((min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
      linarith) hS1 h_step_30369
  have h_step_4066 : w.AuxNs346 ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S) :=
    AuxNs1686.AuxNs346.aux_decl_243 hreg h_step_22309 hσ hq₁ h_step_10253 (θ := 1) (by norm_num; linarith) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) h_step_29993
  have h_step_55757 : w.AuxNs346 ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30 + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S + 2 / S) :=
    AuxNs1686.AuxNs346.aux_sym_50 hreg h_step_16292 hσ hq₁ h_step_14370 (fun _ => h_step_14829) (by rw [hρ]; linarith) (by rw [hρ]; linarith) h_step_4066
  have h_step_36537 : AuxNs2219 ω S n' (fun _ (_ : Unit) => aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3)) :=
    of_log_nnreal_lem_7 aux_sym_829 (fun i μ => (aux_le_lem_10187 aux_sym_8722 he _ i μ).trans h_step_1792) hS1 h_step_30369
  have h_step_17722 : AuxNs5949 n' (fun i μ => (20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) :=
    of_measurable_nnreal_lem_26 (a := aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3)) (F := fun x => (20 / de).toNNReal * x) aux_sym_829
      (fun _ _ h => mul_le_mul_of_nonneg_left h zero_le) (mul_zero _) (measurable_id.const_mul _)
  have h_step_47501 : AuxNs2219 ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) :=
    of_log_nnreal_lem_7 h_step_17722 (fun i μ => by
      push_cast
      rw [hρ]
      have h := aux_le_lem_10187 aux_sym_8722 he ((4 * j + 2) ^ 3) i μ
      calc 20 / de * ((aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ : ℝ≥0) : ℝ) ≤ 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) := by gcongr
        _ = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
        _ ≤ S := h_step_27993) hS1 h_step_30369
  have aux_sym_2854 : w.AuxNs346 ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S) :=
    AuxNs1686.AuxNs346.smul hreg h_step_36537 (c := (20 / de).toNNReal) (by rw [hρ]; exact h_step_42511) h_step_47501 hq₁ hB1 he1 (by rw [hρ]; linarith) hLr
  have h_step_43625 : AuxNs5949 n' (fun i μ => min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) 1) :=
    of_measurable_nnreal_lem_26 (a := fun i μ => (20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) (F := fun x => min x 1) h_step_17722
      (fun _ _ h => min_le_min h le_rfl) (by simp) (measurable_id.min measurable_const)
  have h_step_29450 : AuxNs2219 ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) 1) :=
    of_log_nnreal_lem_7 h_step_43625 (fun i μ => by
      have h : ((min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
      linarith) hS1 h_step_30369
  have aux_sym_3885 : w.AuxNs346 ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S) :=
    AuxNs1686.AuxNs346.aux_decl_243 hreg h_step_47501 hσ hq₁ h_step_10253 (θ := 1) (by norm_num; linarith) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) aux_sym_2854
  have aux_sym_4302 : w.AuxNs346 ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30 + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S + 2 / S) :=
    AuxNs1686.AuxNs346.aux_sym_50 hreg h_step_29450 hσ hq₁ h_step_14370 (fun _ => h_step_14829) (by rw [hρ]; linarith) (by rw [hρ]; linarith) aux_sym_3885
  have h_step_13909 : ∀ i μ, ((min (4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by exact_mod_cast min_le_right _ _
  have h_step_11784 : ∀ i μ, ((min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by exact_mod_cast min_le_right _ _
  have h_step_30810 : ∀ i μ, ((min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by exact_mod_cast min_le_right _ _
  have h_step_6332 : AuxNs5949 n' (fun i μ => min (4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) 1) := of_nnreal_lem_191 h_step_10975 h_step_22341
  have h_step_38436 : AuxNs2219 ω S n' (fun _ (_ : Unit) i μ => min (4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) 1) :=
    of_log_nnreal_lem_7 h_step_6332 (fun i μ => by rw [NNReal.coe_add]; linarith [h_step_13909 i μ, h_step_11784 i μ]) hS1 h_step_30369
  have h_step_5967 : w.AuxNs346 ω S n' (fun _ (_ : Unit) i μ => min (4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) _ _ :=
    AuxNs1686.AuxNs346.add hreg h_step_4824 h_step_16292 h_step_38436 h_step_14370 (by linarith) (by rw [hρ]; linarith) (by linarith)
      (by rw [hρ]; linarith) h3 h_step_55757
  have h_step_39057 : AuxNs5949 n' (fun i μ => min (4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) 1) := of_nnreal_lem_191 h_step_6332 h_step_43625
  have h_step_13782 : AuxNs2219 ω S n' (fun _ (_ : Unit) i μ => min (4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) 1) :=
    of_log_nnreal_lem_7 h_step_39057 (fun i μ => by rw [NNReal.coe_add, NNReal.coe_add]; linarith [h_step_13909 i μ, h_step_11784 i μ, h_step_30810 i μ])
      hS1 h_step_30369
  have h_step_3623 : w.AuxNs346 ω S n' (fun _ (_ : Unit) i μ => min (4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) _ _ :=
    AuxNs1686.AuxNs346.add hreg h_step_38436 h_step_29450 h_step_13782 h_step_14370 (by rw [hρ]; linarith) (by rw [hρ]; linarith) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) h_step_5967 aux_sym_4302
  have h_step_26491 : w.AuxNs346 ω S n' (fun _ (_ : Unit) i μ => min (4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) β (fun _ : Unit => q₀) _ _ :=
    AuxNs1686.AuxNs346.aux_sym_23 hreg h_step_13782 hσ h_step_14370 hq₀ (fun _ => h_step_10638) (θ := 2) (by norm_num; linarith)
      (by rw [hρ]; linarith) (by rw [hρ]; linarith) h_step_3623
  have hr : ∀ (γ : ℝ → ℝ) (i : ℕ) (μ : ℝ), ((aux_sym_338 γ e ((4 * j + 2) ^ 3) i μ : ℝ≥0) : ℝ) = AuxNs5789.aux_sym_338 (γ μ) e ((4 * j + 2) ^ 3) i :=
    fun γ i μ => Real.coe_toNNReal _ (AuxNs5789.aux_le_lem_5804 _ _ _ _)
  have hw : (((AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal : ℝ≥0) : ℝ) = AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j := Real.coe_toNNReal _ (AuxNs5789.aux_le_lem_5804 _ _ _ _)
  have hb_eq : ∀ i μ, (((min (4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) : ℝ≥0) : ℝ) = aux_sym_7357.auxDef_1801 j de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL i μ := by
    intro i μ
    rw [aux_sym_7357.aux_lem_11136 j hde he]
    simp only [NNReal.coe_sub_def, NNReal.coe_add, NNReal.coe_min, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_ofNat,
      hρ, hr, hw]
  obtain ⟨hp1, -, -, h_step_27465⟩ := aux_sym_7357.integrable_integral_le_lem_2 j hlo hlh hde h_step_35206 he aux_sym_7719 hH hU hL
  have hbz : ∀ i μ, ¬ (i < j ∧ μ ∈ Set.Ioo lo hi) → (min (4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) = 0 := by
    intro i μ h
    have h1 := (hp1 i μ).2
    rw [← hb_eq] at h1
    simp only [aux_sym_7357.aux_sym_7739, if_neg h] at h1
    exact NNReal.coe_eq_zero.mp (le_antisymm h1 (NNReal.coe_nonneg _))
  have aux_sym_1749 : ∀ i μ, (((min (4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by
    rw [hb_eq]
    have h := (hp1 i μ).2
    simp only [aux_sym_7357.aux_sym_7739] at h
    split_ifs at h <;> linarith
  have aux_sym_6682 := of_measurable_nnreal_lem_26 (a := fun i μ => min (4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) 1) (F := fun x => x - 2) h_step_39057
    (fun _ _ h => tsub_le_tsub_right h _) (zero_tsub _) (measurable_id.sub_const _)
  have h_step_26680 : AuxNs5949 j (fun i μ => (min (4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) := by
    obtain ⟨hm, aux_sym_7917, hd, -⟩ := aux_sym_6682
    exact ⟨hm, aux_sym_7917, hd, fun i hi => funext fun μ => hbz i μ (fun h => absurd h.1 (by omega))⟩
  have h_step_2478 : ∀ P ∈ ω.S, (j : ℝ) * Real.log P ≤ S := fun P hP =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_54661) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)))
      (h_step_30369 P hP)
  have aux_sym_5353 : AuxNs2219 ω S n' (fun _ (_ : Unit) i μ => (min (4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) :=
    of_log_nnreal_lem_7 aux_sym_6682 (fun i μ => (aux_sym_1749 i μ).trans hS1) hS1 h_step_30369
  have h_step_23082 : AuxNs2219 ω S j (fun _ (_ : Unit) i μ => (min (4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) :=
    of_log_nnreal_lem_7 h_step_26680 (fun i μ => (aux_sym_1749 i μ).trans hS1) hS1 h_step_2478
  have aux_sym_8976 : w.AuxNs346 ω S j (fun _ (_ : Unit) i μ => (min (4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) β (fun _ : Unit => q₀) _ _ := fun X hX =>
    AuxNs1686.AuxNs3528.aux_decl_171 hreg h_step_54661 (aux_lem_33213 w (β := β) hS1 hreg.2.1 aux_sym_5353 hq₀ hX) h_step_23082 (h_step_26491 X hX)
  have h_step_45126 : w.AuxNs346 ω S j (fun _ (_ : Unit) i μ => (min (4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) β (fun _ : Unit => q) _ _ :=
    AuxNs1686.AuxNs346.aux_sym_50 hreg h_step_23082 hσ (MeasureGaloisNs166.aux_lem_21459 w h_step_54661 hq₀) (MeasureGaloisNs166.aux_lem_21459 w hjn hq) (fun _ => h_step_33720) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) aux_sym_8976
  have h_step_35706 : AuxNs5949 j (aux_sym_55 j (Set.Ioc lo hi)) := aux_lem_30064 j lo hi
  have h_step_34009 : ∀ i μ, ((aux_sym_55 j (Set.Ioc lo hi) i μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro i μ
    unfold aux_sym_55
    split_ifs
    · by_cases hμ : μ ∈ Set.Ioc lo hi <;> simp [Set.indicator_apply, hμ]
    · simp
  have h_step_37230 : AuxNs2219 ω S j (fun _ (_ : Unit) => aux_sym_55 j (Set.Ioc lo hi)) :=
    of_log_nnreal_lem_7 h_step_35706 (fun i μ => (h_step_34009 i μ).trans hS1) hS1 h_step_2478
  have h_step_28296 : ∀ P ∈ ω.S, ∑ _α : Unit, Cone.aux_sym_6029 (P : ℕ) j (fun i μ => (min (4 * (aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436) e ((4 * j + 2) ^ 3) i μ - (AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) (aux_sym_55 j (Set.Ioc lo hi)) ≤
      Real.sqrt (3 * j * de) ^ 2 := by
    intro P _
    rw [Real.sq_sqrt (by positivity), Fintype.sum_unique]
    refine (integral_finset_le_of_measurable_lem_2 (P : ℕ) j hlo (hi := hi) (C := 1) (fun i => h_step_26680.1 i) (fun i => h_step_35706.1 i)
      (fun i μ => ⟨aux_sym_1749 i μ, h_step_34009 i μ⟩) (fun i μ h => ?_)).trans (le_trans (le_of_eq ?_) h_step_27465)
    · rcases h with h | h
      · by_contra hμ
        exact h (hbz i μ (fun h' => hμ (Set.Ioo_subset_Icc_self h'.2)))
      · by_contra hμ
        apply h
        unfold aux_sym_55
        split_ifs
        · have : μ ∉ Set.Ioc lo hi := fun h' => hμ (Set.Ioc_subset_Icc_self h')
          simp [Set.indicator_apply, this]
        · rfl
    · refine Finset.sum_congr rfl fun i hi' => ?_
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(Set.countable_singleton hi).ae_notMem volume] with μ hμ _
      have hμ' : μ ≠ hi := hμ
      have hij : i < j := Finset.mem_range.mp hi'
      have h_step_26231 : ((aux_sym_55 j (Set.Ioc lo hi) i μ : ℝ≥0) : ℝ) = aux_sym_7357.aux_sym_7739 j lo hi i μ := by
        unfold aux_sym_55 aux_sym_7357.aux_sym_7739
        rw [if_pos hij]
        by_cases h : μ ∈ Set.Ioo lo hi
        · simp [Set.indicator_apply, Set.Ioo_subset_Ioc_self h, hij, h]
        · have : μ ∉ Set.Ioc lo hi := fun h2 => h ⟨h2.1, lt_of_le_of_ne h2.2 hμ'⟩
          simp [Set.indicator_apply, this, h]
      simp only [hb_eq, h_step_26231]
  intro X hX
  have h_step_256 := AuxNs1686.AuxNs3528.of_nnreal_sum_lem_2 h_step_23082 h_step_37230 (Real.sqrt_nonneg _) h_step_28296 (h_step_45126 X hX)
  have h_step_42554 := AuxNs1686.AuxNs3528.aux_decl_132 hjn h_step_37230 h_step_256
  refine AuxNs1686.AuxNs3528.mono h_step_42554 ?_ ?_
  · rw [hρ]
    linarith [show (4 + 40 / de) * B = 4 * B + 40 / de * B by ring]
  · rw [hρ]
    linarith [show (4 + 40 / de) * e₀ = 4 * e₀ + 40 / de * e₀ by ring]

end aux_sym_9833.Field.AuxNs305

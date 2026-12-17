module
public import Proofs.Measure.MeasureGaloisNumberFieldLe339
public import Proofs.Measure.MeasureIntegrableIntegralEq78
public import Proofs.Measure.MeasureIntegralLogMem
public import Proofs.Measure.MeasureGaloisNumberField363
public import Proofs.Galois.GaloisNumberFieldMatrix42
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasurableMeasureIntegrableEq41
public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.Measure.MeasurableMeasureIntegralEq48
public import Proofs.Measure.MeasurableMeasureIntegralIff3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs5846
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

namespace MeasureGaloisNs64

theorem eq_zero_of_finset_lem_17 (ν : h.AuxNs3) (s : Finset (aux_sym_360 L)) (u : ∀ p : aux_sym_360 L, (h.A.res p.1.P).M.F) :
    aux_sym_4076 h ν s u ⊥ = 0 := by
  have hr : ∀ p : aux_sym_360 L, (h.res p).red (⊥ : h.W.M.Sub Unit) = ⊥ := fun p =>
    aux_sym_7861.aux_eq_lem_16269 (by
      rw [aux_sym_3844.aux_eq_lem_4150, (h.res p).aux_sym_9838, aux_sym_3844.aux_eq_zero_lem_1398])
  simp [aux_sym_4076, h.aux_eq_zero_lem_1971, aux_sym_9762.aux_eq_lem_7196, hr, aux_sym_6440.aux_eq_zero_lem_892, aux_sym_223.aux_eq_zero_lem_1671 (ν.n _).pt.2]

theorem eq_zero_of_finset_lem_52 (ν : h.AuxNs3) (s : Finset (aux_sym_360 L)) (u : ∀ p : aux_sym_360 L, (h.A.res p.1.P).M.F)
    (h_step_47938 : ∀ p, (u p).aux_sym_181 = 0) : aux_sym_4076 h ν s u ⊤ = 0 := by
  have hb : ∀ p : aux_sym_360 L, (h.aux_sym_195 p).T.aux_sym_6907 ((h.aux_sym_195 p).aux_sym_2528 ⊤) (ν.n p).pt.1 = 0 := fun p => by
    have h1 := aux_sym_223.card_eq_lem_13 (ι := Unit) (ν.n p).pt.2
    have h2 := ν.aux_sym_10069 p
    simp only [aux_sym_9762.aux_sym_10069] at h2
    have aux_sym_5406 : AuxStruct26.Sub.pow Unit (h.aux_sym_195 p).T.o = (h.aux_sym_195 p).T.o := AuxStruct26.Sub.ext fun x => by
      rw [AuxStruct26.Sub.aux_lem_614]
      exact ⟨fun hx => hx (), fun hx _ => hx⟩
    rw [aux_sym_9762.aux_eq_lem_9487]
    rw [aux_sym_5406] at h1
    simpa [h2] using h1
  simp [aux_sym_4076, h.aux_eq_zero_lem_958, hb, (h.res _).aux_sym_8649, aux_sym_6440.aux_eq_lem_4087, aux_sym_6440.aux_eq_lem_2372, h_step_47938]

theorem aux_eq_lem_14301 (p : aux_sym_360 L) : aux_sym_127 ((h.A.res p.1.P).M.Sub Unit) = 1 := by
  rw [aux_sym_3844.aux_sym_10508]; exact (h.A.res p.1.P).mass

theorem aux_eq_lem_14458 {𝔏 : Type} [aux_sym_7861 𝔏] (hm : aux_sym_127 𝔏 = 1) (x B : aux_sym_6440 𝔏) :
    aux_sym_6129 x B.aux_sym_2728 = aux_sym_6129 x B - x.aux_sym_181 * B.aux_sym_181 := by
  have h1 := aux_sym_6440.aux_eq_lem_6867 hm x B.aux_sym_2728
  have h2 := aux_sym_6440.aux_eq_lem_6867 hm x B
  rw [aux_sym_6440.aux_eq_lem_9342 hm, aux_sym_6440.aux_eq_zero_lem_991 hm, mul_zero, sub_zero] at h1
  linarith

theorem aux_eq_lem_15565 {𝔏 : Type} [aux_sym_7861 𝔏] (hm : aux_sym_127 𝔏 = 1) (x B : aux_sym_6440 𝔏) :
    aux_sym_6129 x.aux_sym_2728 B.aux_sym_2728 = aux_sym_6129 x B.aux_sym_2728 := by
  have h1 := aux_sym_6440.aux_eq_lem_6867 hm x B.aux_sym_2728
  rw [aux_sym_6440.aux_eq_lem_9342 hm, aux_sym_6440.aux_eq_zero_lem_991 hm, mul_zero, sub_zero] at h1
  exact h1

theorem aux_eq_lem_15828 {𝔏 : Type} [aux_sym_7861 𝔏] (hm : aux_sym_127 𝔏 = 1) (x y : aux_sym_6440 𝔏) :
    aux_sym_2804 (x ⊞₂ y).aux_sym_2728 ^ 2 = aux_sym_6129 x (x ⊞₂ y).aux_sym_2728 + aux_sym_6129 y (x ⊞₂ y).aux_sym_2728 := by
  rw [aux_eq_lem_14458 hm, aux_eq_lem_14458 hm, aux_sym_6440.aux_eq_lem_10909 hm, AuxNs6010.aux_eq_lem_933, aux_sym_6440.aux_eq_lem_2289,
    aux_sym_876 x, aux_sym_876 y]
  ring

def aux_sym_43 (R : ℝ) : ℝ≥0 := Real.toNNReal (4 * R)⁻¹

theorem aux_eq_lem_9343 {R : ℝ} (hR : 0 < R) : (aux_sym_43 R : ℝ) = (4 * R)⁻¹ :=
  Real.coe_toNNReal _ (by positivity)

theorem aux_lt_lem_142 {𝔏 : Type} [aux_sym_7861 𝔏] {B : aux_sym_6440 𝔏} {R : ℝ} (hR : 0 < R) (hB : aux_sym_740 B (R + R)) :
    (aux_sym_43 R • B.aux_sym_2728).step ((-(2 * R) - B.aux_sym_181) / (4 * R)) = ⊤ ∧
      ∀ a, (-(2 * R) - B.aux_sym_181) / (4 * R) + 1 < a → (aux_sym_43 R • B.aux_sym_2728).step a = ⊥ := by
  unfold aux_sym_740 at hB
  obtain ⟨hB1, aux_sym_4104⟩ := hB
  have aux_sym_8036 : aux_sym_43 R ≠ 0 := by
    intro h0
    have h1 := aux_eq_lem_9343 hR
    rw [h0, NNReal.coe_zero] at h1
    have h2 : (0 : ℝ) < (4 * R)⁻¹ := by positivity
    linarith
  have aux_sym_5024 : ∀ a, (aux_sym_43 R • B.aux_sym_2728).step a = B.step (a * (4 * R) + B.aux_sym_181) := fun a => by
    rw [aux_sym_6440.aux_sym_10291 aux_sym_8036, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_3903, aux_eq_lem_9343 hR, div_inv_eq_mul, sub_neg_eq_add]
  have h4 : (0 : ℝ) < 4 * R := by positivity
  refine ⟨?_, fun a ha => ?_⟩
  · rw [aux_sym_5024]
    have he : (-(2 * R) - B.aux_sym_181) / (4 * R) * (4 * R) + B.aux_sym_181 = -(R + R) := by
      rw [div_mul_cancel₀ _ h4.ne']; ring
    rw [he]; exact hB1
  · rw [aux_sym_5024]
    apply aux_sym_4104
    have hm := mul_lt_mul_of_pos_right ha h4
    rw [add_mul, div_mul_cancel₀ _ h4.ne'] at hm
    linarith

def auxDef_11942 (y z : h.W.M.F) (R : ℝ) (p : aux_sym_360 L) : (h.A.res p.1.P).M.F :=
  aux_sym_43 R • (h.auxDef_6224 p y ⊞₂ h.auxDef_6224 p z).aux_sym_2728

theorem aux_eq_lem_10998 (p : aux_sym_360 L) (y z : h.W.M.F) {R : ℝ} (hR : 0 < R) :
    h.auxDef_958 p y z R = aux_sym_6129 (h.auxDef_6224 p y) (auxDef_11942 h y z R p) + aux_sym_6129 (h.auxDef_6224 p z) (auxDef_11942 h y z R p) -
      aux_sym_6129 (h.auxDef_6224 p (y ⊞₂ z)) (auxDef_11942 h y z R p) := by
  have hm := aux_eq_lem_14301 h p
  unfold AuxStruct6.auxDef_958 auxDef_11942
  rw [eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, aux_eq_lem_9343 hR, aux_eq_lem_15565 hm, aux_eq_lem_15828 hm]
  rw [div_eq_mul_inv]; ring

end MeasureGaloisNs64

theorem aux_decl_805 : ∃ c : ℝ, ∀ aux_sym_9065 ≥ c, h.logDef_47 aux_sym_9065 := by
  refine ⟨96, fun aux_sym_9065 aux_sym_10160 => ?_⟩
  intro y z δ R hδ h_step_50717 aux_sym_10730 aux_sym_403 my aux_sym_7331 ν s hs
  have hR : 0 < R := lt_of_lt_of_le hδ h_step_50717
  have h_step_47938 : ∀ p, (MeasureGaloisNs64.auxDef_11942 h y z R p).aux_sym_181 = 0 := fun p => by
    unfold MeasureGaloisNs64.auxDef_11942
    rw [aux_sym_6440.aux_sym_1080, aux_sym_6440.aux_eq_zero_lem_991 (MeasureGaloisNs64.aux_eq_lem_14301 h p), mul_zero]
  have h_step_42991 : aux_sym_740 y R := by unfold aux_sym_740; exact ⟨my.2.1, my.2.2⟩
  have aux_sym_7502 : aux_sym_740 z R := by unfold aux_sym_740; exact ⟨aux_sym_7331.2.1, aux_sym_7331.2.2⟩
  have h_step_35147 := fun p : aux_sym_360 L => MeasureGaloisNs64.aux_lt_lem_142 hR
    (aux_sym_740.box ((AuxStruct6.aux_lem_19495 h p (y := y) (δ := δ) (R := R)).1 h_step_42991)
      ((AuxStruct6.aux_lem_19495 h p (y := z) (δ := δ) (R := R)).1 aux_sym_7502))
  have hsup : ∀ S ∈ {S | h.W.AuxNs457 S}, ∀ S' ∈ {S | h.W.AuxNs457 S},
      aux_sym_4076 h ν s (MeasureGaloisNs64.auxDef_11942 h y z R) S + aux_sym_4076 h ν s (MeasureGaloisNs64.auxDef_11942 h y z R) S' - 4 ≤
        aux_sym_4076 h ν s (MeasureGaloisNs64.auxDef_11942 h y z R) (S ⊔ S') + aux_sym_4076 h ν s (MeasureGaloisNs64.auxDef_11942 h y z R) (S ⊓ S') :=
    fun S hS S' hS' => le_of_finset_lem_8 h ν s (MeasureGaloisNs64.auxDef_11942 h y z R) hs
      (fun p => (-(2 * R) - (h.auxDef_6224 p y ⊞₂ h.auxDef_6224 p z).aux_sym_181) / (4 * R)) (fun p => (h_step_35147 p).1)
      (fun p a ha => (h_step_35147 p).2 a ha) h_step_47938 hS hS'
  have h_step_17317 := aux_sym_9833.Field.integral_log_le_lem_3 (aux_sym_4076 h ν s (MeasureGaloisNs64.auxDef_11942 h y z R)) {S | h.W.AuxNs457 S}
    (fun a ha b hb => AuxStruct26.AuxNs457.sup ha hb) (fun a ha b hb => AuxStruct26.AuxNs457.inf ha hb)
    (MeasureGaloisNs64.eq_zero_of_finset_lem_17 h ν s _) (MeasureGaloisNs64.eq_zero_of_finset_lem_52 h ν s _ h_step_47938) (by norm_num : (0 : ℝ) ≤ 4)
    hsup (fun a => aux_sym_10730.2 a) (fun a => aux_sym_403.2 a) hδ h_step_50717 my aux_sym_7331
  rw [integral_sum_eq_of_finset_lem h ν s _ h_step_47938 aux_sym_10730, integral_sum_eq_of_finset_lem h ν s _ h_step_47938 aux_sym_403,
    integral_sum_eq_of_finset_lem h ν s _ h_step_47938 (h.aux_lem_31526 aux_sym_10730 aux_sym_403)] at h_step_17317
  have hsum : ∑ p ∈ s, h.logCardDef_9 p * h.auxDef_958 p y z R =
      ∑ p ∈ s, h.logCardDef_9 p * aux_sym_6129 (h.auxDef_6224 p y) (MeasureGaloisNs64.auxDef_11942 h y z R p) +
        ∑ p ∈ s, h.logCardDef_9 p * aux_sym_6129 (h.auxDef_6224 p z) (MeasureGaloisNs64.auxDef_11942 h y z R p) -
        ∑ p ∈ s, h.logCardDef_9 p * aux_sym_6129 (h.auxDef_6224 p (y ⊞₂ z)) (MeasureGaloisNs64.auxDef_11942 h y z R p) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [MeasureGaloisNs64.aux_eq_lem_10998 h p y z hR]; ring
  have hl : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg hR.le (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have key : 96 * (R * Real.log (2 * R / δ)) ≤ aux_sym_9065 * (R * Real.log (2 * R / δ)) :=
    mul_le_mul_of_nonneg_right aux_sym_10160 hl
  rw [hsum]
  nlinarith

end aux_sym_9833.Field.AuxNs5846

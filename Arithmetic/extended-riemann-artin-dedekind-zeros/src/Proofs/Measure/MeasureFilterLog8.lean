module

public import Proofs.Measure.MeasureFilterExp7
public import Proofs.Measure.MeasureFilterLogLe4
public import Proofs.Measure.MeasureZmodFilterEq4
public import Proofs.Measure.MeasureFilterLogLe12
public import Proofs.Measure.MeasureFilterLogLe13
public import Proofs.Measure.MeasureFilterNnreal13
public import Proofs.Measure.MeasureFilterNnrealLe11
public import Proofs.Measure.MeasureZmodFilterLe16
public import Proofs.Measure.MeasureFilterExpLe12
public import Proofs.Measure.MeasureFilterDistEq12
public import Proofs.Topology.FilterExpLogLe10
public import Proofs.Measure.MeasurableExpNnrealLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

theorem aux_lem_469 (hH : expNnrealDef_4) (hR : zmodDistExpDef) : expLogNnrealDef_2 := by
  obtain ⟨h_step_39135, h_step_45126⟩ := zmod_exp_le_lem_4
  obtain ⟨C1, c1, h1⟩ := log_nnreal_le_lem_14
  obtain ⟨aux_sym_8862, aux_sym_10046, h4⟩ := zmod_exp_le_lem_3 hH hR
  obtain ⟨aux_sym_11020, aux_sym_4544, h5⟩ := log_nnreal_le_lem_3 hH
  obtain ⟨aux_sym_6541, aux_sym_6317, h7⟩ := log_nnreal_le_lem_37 hH
  obtain ⟨aux_sym_10149, cn, hn⟩ := log_nnreal_le_lem_38
  obtain ⟨Cb, hb⟩ := log_le_lem_363
  obtain ⟨aux_sym_2031, aux_sym_8218, hq⟩ := log_nnreal_le_lem_40 hH (aux_sym_4544 + aux_sym_6317)
  refine ⟨h_step_39135 + C1 + aux_sym_8862 + aux_sym_11020 + aux_sym_6541 + aux_sym_10149 + Cb + aux_sym_2031 + 1, c1 + aux_sym_10046 + aux_sym_4544 + aux_sym_6317 + cn + aux_sym_8218, ?_⟩
  generalize h_step_29206 : h_step_39135 + C1 + aux_sym_8862 + aux_sym_11020 + aux_sym_6541 + aux_sym_10149 + Cb + aux_sym_2031 + 1 = C
  generalize h_step_47321 : c1 + aux_sym_10046 + aux_sym_4544 + aux_sym_6317 + cn + aux_sym_8218 = c
  intro w sc g h_step_4520 h_step_34892 hΛ h_step_15874 ε Θ r κ hε h_step_13647 hη hκ hrn h_step_8765 h_step_14765 h_step_49939 h_step_34514 h_step_16016 h_step_36125 h_step_41210 ϖ i₀ kl aux_sym_2565
    aux_sym_8910 h_step_44527 hϖ h_step_22961 h_step_9585 N aux_sym_6804 hN h_step_5841 m hm1 h_step_37784
  have hE : aux_sym_6649 c sc g := ⟨h_step_4520, h_step_34892, hΛ, h_step_15874⟩
  have hS : AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 :=
    ⟨hε, h_step_13647, hη, hκ, hrn, hm1, h_step_37784, h_step_8765, h_step_14765, h_step_49939, h_step_34514, h_step_16016, h_step_36125, h_step_41210, aux_sym_8910, h_step_44527, hϖ, h_step_22961, h_step_9585, hN,
      h_step_5841⟩
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_9480 : 1 ≤ κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have h_step_22233 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_step_37784) h_step_8765
  obtain ⟨E, h_step_39519, hinj, h_step_8288, h_step_29691, h_step_38010, h_step_33487, hreg⟩ :=
    h_step_45126 C (by omega) Θ κ m N h_step_9480 hm1 h_step_16016 h_step_36125 h_step_14765 h_step_22233 h_step_5841
  refine ⟨finsetDef_78 E, h_step_39519, hinj, h_step_29691, fun R hR1 h_step_2433 => ?_⟩
  have h_step_21673 : ∀ {a : ℕ}, a ≤ C → (ϖ : ℝ) * Θ ^ a ≤ R := fun ha => le_trans (le_of_nnreal_lem_144 ϖ h_step_36657 ha) hR1
  have aux_sym_6595 : ((5 * m : ℕ) : ℝ≥0) = 5 * (m : ℝ≥0) := by simp
  have h_step_6837 := h4 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega)) E hreg
    h_step_8288 hinj _ h_step_29691 h_step_33487 R (h_step_21673 (by omega)) h_step_2433
  rw [aux_sym_6595] at h_step_6837
  refine ⟨h_step_6837.1, ?_⟩
  intro N₁ h_step_46961 hN₁ hN₁' h_step_51983 ζ hζ
  obtain ⟨Q, h_step_17208, h_step_8187, h_step_21208, ⟨J⟩⟩ := hq w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565
    (hS.mono (by omega) (by omega)) h_step_51983 _ h_step_38010 h_step_33487
  have h_step_21995 : (0 : ℝ) ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by linarith
  have h_step_51633 : ∀ i : Fin (m + 1), (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ aux_sym_4544 ≤
      ((fun _ : Fin (m + 1) => Q) i : ℕ) := fun _ => le_trans (aux_le_lem_10080 sc h_step_21995 (by omega)) h_step_8187
  have h_step_44807 : ∀ i : Fin (m + 1), (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ aux_sym_6317 ≤
      ((fun _ : Fin (m + 1) => Q) i : ℕ) := fun _ => le_trans (aux_le_lem_10080 sc h_step_21995 (by omega)) h_step_8187
  have hQl : ∀ i : Fin (m + 1), Real.log ((fun _ : Fin (m + 1) => Q) i : ℕ) ≤ sc.T ^ (1 / 1000 : ℝ) / 2 :=
    fun _ => h_step_21208
  have d1 := h1 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega))
    (finsetDef_78 E) hinj _ h_step_29691 h_step_33487 R (h_step_21673 (by omega)) h_step_2433 N₁ hN₁
  obtain ⟨-, d3, d2⟩ := h5 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565
    (hS.mono (by omega) (by omega)) (finsetDef_78 E) hinj _ h_step_29691 h_step_33487 (fun _ => Q) h_step_51633 hQl J
  have h_step_21240 := d2 N₁ hN₁ (le_trans (aux_le_lem_1255 sc hε (by omega) (by omega)) hN₁') h_step_51983 ζ hζ
  have aux_sym_3940 := h7 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega))
    (finsetDef_78 E) hinj _ h_step_29691 h_step_33487 h_step_21995 (fun _ => Q) h_step_44807 hQl J h_step_51983 R (h_step_21673 (by omega)) h_step_2433
  obtain ⟨h_step_53406, h_step_13830⟩ := hn w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565
    (hS.mono (by omega) (by omega)) (finsetDef_78 E) hinj _ h_step_29691 h_step_33487 R (h_step_21673 (by omega)) h_step_2433
  have h_step_52129 := aux_le_lem_3757 sc 5
  have h_step_15848 := d1
  have h_step_17936 := Le.aux_sym_224 h_step_21240 h_step_52129
  have h_step_27276 := d3.trans h_step_52129
  have hsup := of_nnreal_lem_474 (zmodFinsetDef_5 (𝓔 := finsetDef_78 E) (N₁ := N₁)) (aux_sym_2578 (w := w) (finsetDef_78 E) N ϖ R)
    (aux_sym_5996 (N := N) (Q := fun _ => Q) (finsetDef_78 E) fun α => (J α).toAuxStruct96.toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)
    (5 * m : ℝ≥0)
    (h_step_565 := 5 * κ * (aux_sym_7106 m : ℝ) * ε + 15 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) +
      2 * aux_sym_7357.aux_decl_302 sc 6) h_step_15848 h_step_17936 h_step_27276 (fun X hX => by
      have a := h_step_6837.2 X hX
      have b := aux_sym_3940 X hX
      ring_nf at a b h_step_52129 ⊢
      linarith)
  have h_step_27145 := hb C (by omega) ε r κ m ((5 * m : ℝ≥0) : ℝ) (aux_sym_7357.aux_decl_302 sc 6)
    (AuxNs207.aux_sym_1607 (aux_sym_2578 (w := w) (finsetDef_78 E) N ϖ R)) hε h_step_13647 hκ hm1 h_step_37784 (by norm_num) (aux_sym_4207 sc 6)
    (aux_le_lem_9782 sc 6) h_step_53406 (by rw [mul_comm]; exact h_step_13830)
  exact ⟨hsup.1, fun A X h_step_34477 => (hsup.2 A X h_step_34477).trans h_step_27145⟩

theorem filter' (hH : expNnrealDef_4) : expLogNnrealDef_2 :=
  aux_lem_469 hH (aux_lem_5388 hH)

end aux_sym_10207.Filter

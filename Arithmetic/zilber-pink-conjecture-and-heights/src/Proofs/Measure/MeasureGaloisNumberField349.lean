module
public import Proofs.Measure.MeasureGaloisNumberField360
public import Proofs.Galois.GaloisNumberFieldAlgHomEq19
public import Proofs.General.AuxLemmas1408
public import Proofs.Measure.MeasurableMeasureExp18
public import Proofs.Measure.MeasureFilterDist22
public import Proofs.Measure.MeasureGaloisNumberFieldEq137
public import Proofs.Measure.MeasureGaloisNumberField289
public import Proofs.Galois.GaloisNumberFieldDistEqZero6
public import Proofs.Measure.MeasureGaloisNumberFieldLe314
public import Proofs.Measure.MeasureIntegralGaloisEq7
public import Proofs.Measure.MeasureGaloisNumberField255

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1103
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1511

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_26004 {Γ Δ : Type} {B : aux_sym_788} {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : B.auxDef_7216 Z) (h' : auxDef_10189 Z' Z) :
    B.auxDef_7216 Z' :=
  ⟨h.1.aux_decl_1006 h', fun a b hab => h' a b (h.2 hab)⟩

theorem aux_lem_25211 {Γ Δ : Type} (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : auxDef_10189 (aux_sym_352 Z' Z) (aux_sym_352 Z Z') := fun a b h => by
  have h1 : Z a = Z b := congrArg Prod.fst h
  have h2 : Z' a = Z' b := congrArg Prod.snd h
  simp only [aux_sym_352, h1, h2]

theorem alg_hom_le_lem_5 (hH : expNnrealDef_4 L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.aux_sym_7570 N), (∀ α, K.AuxNs421 (N α)) →
    ∀ aux_sym_899 : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N α), AuxNs2909 (fun o α => aux_sym_899 α o) → ∀ α : κ,
      integralNnrealFinsetDef_3 1 (nnrealDef_131 g (K.iA α) (aux_sym_11017 p)) - sc.T ^ (-4 : ℤ) ≤
        aux_sym_6129 (w.auxDef_6224 p (K.U.aux_sym_10815 N hN aux_sym_899)) (aux_sym_9505 (w.A.res p.1.P) (auxDef_7175 p (aux_sym_899 α))) := by
  obtain ⟨c₀, hc₀⟩ := alg_hom_dist_le_lem_4 hH
  refine ⟨max c₀ 1, fun c hc cF w sc g aux_sym_5427 σ p κ _ _ K N _ hN h_step_51285 aux_sym_899 hL α => ?_⟩
  classical
  haveI : w.W.IsDense := w.toAuxStruct6.aux_lem_6289
  obtain ⟨_, _, _, _, _, hΓ, -⟩ := AuxNs6814.number_field_log_le_of_alg_hom_lem K (le_trans (le_max_right _ _) hc) (h_step_51285 α)
    (by linarith [sc.aux_le_lem_7825.1])
  obtain ⟨h_step_45997, hOu, h_step_7735⟩ := aux_sym_3104.mp (AuxNs6814.aux_lem_9246 α hL)
  obtain ⟨m, R, h_step_16104, h_step_6700, aux_sym_5181, hm⟩ := card_le_of_alg_hom_lem_5 K hΓ (h_step_51285 α) h_step_45997
  have h_step_43411 : auxDef_10189 (aux_sym_352 (auxDef_7175 p (aux_sym_899 α)) R) (aux_sym_899 α) := fun a b h => by
    have h' : Setoid.ker (aux_sym_899 α) a b := h
    rw [← aux_sym_5181] at h'
    exact h'
  have h_step_37732 : auxDef_10189 (auxDef_7175 p (aux_sym_899 α)) (aux_sym_899 α) := fun a b h => congrArg Prod.fst (h_step_43411 a b h)
  have h_step_20630 : auxDef_10189 R (aux_sym_899 α) := fun a b h => congrArg Prod.snd (h_step_43411 a b h)
  have h_step_25143 : Indep (aux_sym_352 (auxDef_7175 p (aux_sym_899 α)) R) (fun o (β : {β // β ≠ α}) => aux_sym_899 β o) :=
    h_step_7735.mono h_step_43411 (fun _ _ h => h)
  have h2 := (Indep.aux_lem_58 (h_step_25143.symm.mono (fun _ _ h => h) (aux_lem_25211 _ _)) h_step_6700.symm).1
  have h_step_31911 : Indep (auxDef_7175 p (aux_sym_899 α)) (fun o => (R o, fun β : {β // β ≠ α} => aux_sym_899 β o)) :=
    h2.symm.mono (fun _ _ h => h) (aux_lem_25211 _ _)
  obtain ⟨L₀, h_step_30307, h_step_8218, h_step_6643, hdist⟩ :=
    hc₀ c (le_trans (le_max_left _ _) hc) cF w sc g aux_sym_5427 σ p κ K α N hN h_step_51285 aux_sym_899 hL R h_step_16104.1 h_step_31911
  have h_step_16706 : Indep R (fun o (β : {β // β ≠ α}) => aux_sym_899 β o) := h_step_7735.mono h_step_20630 (fun _ _ h => h)
  have h_step_2433 := (Indep.aux_lem_58 h_step_6643 h_step_16706).2
  obtain ⟨aux_sym_5368, h_step_36933, h_step_4258⟩ := AuxNs2909.aux_lem_17258 h_step_16104 h_step_2433
  have h_step_52038 : Indep L₀ (fun o (β : {β // β ≠ α}) => aux_sym_899 β o) :=
    h_step_6643.mono (fun _ _ h => h) (fun a b h => congrArg Prod.snd h)
  have hU' : AuxNs2909 (fun o β => Function.update aux_sym_899 α L₀ β o) :=
    AuxNs6814.aux_lem_19530 aux_sym_899 α (aux_sym_3104.mpr ⟨h_step_30307, hOu, h_step_52038⟩)
  have h_step_18213 : aux_sym_5368.auxDef_7216 (fun o β => Function.update aux_sym_899 α L₀ β o) := aux_lem_26004 h_step_4258 (fun a b h => by
    have h1 : L₀ a = L₀ b := congrArg Prod.fst h
    have h2 : ∀ β (hβ : β ≠ α), aux_sym_899 β a = aux_sym_899 β b := fun β hβ => congrFun (congrArg Prod.snd h) ⟨β, hβ⟩
    funext β
    by_cases hβ : β = α
    · subst hβ
      simp only [Function.update_self]
      exact h1
    · simp only [Function.update_of_ne hβ]
      exact h2 β hβ)
  obtain ⟨h_step_38126, h_step_45571⟩ := eq_zero_of_alg_hom_lem_40 K N hN (Function.update aux_sym_899 α L₀) hU' aux_sym_5368 h_step_18213
  obtain ⟨aux_sym_4553, h_step_18764, h_step_6237⟩ := AuxNs2909.aux_lem_17258 h_step_45997 h_step_7735
  have h_step_47341 := of_alg_hom_lem_143 K N hN aux_sym_899 hL α aux_sym_4553 h_step_18764 h_step_6237
  have h_step_41314 : aux_sym_5368.top w.W = aux_sym_9505 w.W R := by unfold aux_sym_788.top aux_sym_9505; rw [h_step_36933]
  have h_step_14728 : aux_sym_4553.top w.W = aux_sym_9505 w.W (aux_sym_899 α) := by unfold aux_sym_788.top aux_sym_9505; rw [h_step_18764]
  have h_step_3414 : Loc (auxDef_7175 p (aux_sym_899 α)) := h_step_45997.1.aux_decl_1006 h_step_37732
  have h_step_12299 : aux_sym_9505 w.W (aux_sym_899 α) = aux_sym_9505 w.W (auxDef_7175 p (aux_sym_899 α)) ⊞₂ aux_sym_5368.top w.W := by
    rw [h_step_41314, ← (aux_sym_9780 (W := w.W) h_step_6700).1]
    unfold aux_sym_9505
    rw [aux_sym_5181]
  have h_step_4308 : auxDef_10189 (auxDef_7175 p (aux_sym_899 α)) (fun o => (L₀ o, fun β : {β // β ≠ α} => aux_sym_899 β o)) := by
    rw [← h_step_8218]
    intro a b h
    have h1 : L₀ a = L₀ b := congrArg Prod.fst h
    simp only [auxDef_7175, AuxNs1686.algHomDef_175, h1]
  have h_step_13716 : aux_sym_5368.auxDef_7216 (auxDef_7175 p (aux_sym_899 α)) := aux_lem_26004 h_step_4258 h_step_4308
  have h_step_1651 : aux_sym_6440.AuxNs5301 (aux_sym_5368.top w.W) (aux_sym_5368.aux_sym_191 w.W) (aux_sym_9505 w.W (auxDef_7175 p (aux_sym_899 α))) :=
    (aux_lem_24048 w.toAuxStruct6 aux_sym_5368 (AuxNs6591.aux_sym_3123 (aux_lem_23461 h_step_3414)) (aux_sym_34.aux_sym_90 (aux_sym_9660 h_step_3414) h_step_13716)).1
  have h_step_53081 : aux_sym_6440.AuxNs5301 (aux_sym_5368.top w.W) (aux_sym_5368.aux_sym_191 w.W) (aux_sym_5368.top w.W) := by
    have hon := AuxNs2796.aux_lem_19688 (W := w.W) h_step_36933 (aux_sym_9660 h_step_16104.1)
    rw [← h_step_41314] at hon
    exact aux_lem_13546 w.toAuxStruct6 aux_sym_5368 hon
  have h_step_723 : aux_sym_6440.AuxNs5301 (aux_sym_5368.top w.W) (aux_sym_5368.aux_sym_191 w.W) (aux_sym_9505 w.W (aux_sym_899 α)) := by
    rw [h_step_12299]
    exact aux_lem_11938 w.toAuxStruct6 aux_sym_5368 h_step_1651 h_step_53081
  have h_step_19063 := aux_lem_32829 w.toAuxStruct6 aux_sym_5368
  have h_step_36715 : aux_sym_9505 w.W (aux_sym_899 α) ⊞₂ aux_sym_5368.aux_sym_191 w.W = aux_sym_9505 w.W (auxDef_7175 p (aux_sym_899 α)) := by
    rw [h_step_12299]
    exact h_step_19063.aux_eq_lem_8972 h_step_1651
  have hrR : aux_sym_6440.aux_sym_9799 (w.auxDef_6224 p (aux_sym_5368.aux_sym_191 w.W)) (w.auxDef_6224 p (aux_sym_5368.top w.W)) := by
    have h := of_nnreal_lem_53 w.toAuxStruct6 p aux_sym_5368 1
    simp only [one_smul] at h
    exact h.symm
  have h_step_22244 : AuxNs6591 w.toAuxStruct6 (aux_sym_5368.aux_sym_191 w.W) := aux_lem_8548 aux_sym_5368
  have h_step_3391 : AuxNs6591 w.toAuxStruct6 (aux_sym_5368.top w.W) := by rw [h_step_41314]; exact aux_lem_23461 h_step_16104.1
  have h_step_52248 : aux_sym_5368.aux_sym_191 w.W ⊞₂ aux_sym_5368.top w.W = 0 := AuxNs2796.aux_eq_zero_lem_9 aux_sym_5368
  obtain ⟨-, -, h_step_43590⟩ := aux_eq_lem_16120 w.toAuxStruct6 p h_step_22244 h_step_3391 h_step_19063.symm h_step_52248 h_step_723.symm hrR
  have h_step_54968 : aux_sym_9505 (w.A.res p.1.P) (auxDef_7175 p (aux_sym_899 α)) =
      w.auxDef_6224 p (aux_sym_9505 w.W (aux_sym_899 α)) ⊞₂ w.auxDef_6224 p (aux_sym_5368.aux_sym_191 w.W) := by
    rw [← aux_eq_lem_6944 w.toAuxStruct6 p h_step_3414, ← h_step_36715, h_step_43590]
  have h_step_43243 : aux_sym_4553.top w.W ⊞₂ aux_sym_4553.aux_sym_191 w.W = 0 := by rw [aux_sym_7494]; exact AuxNs2796.aux_eq_zero_lem_9 aux_sym_4553
  have h_step_11253 : AuxNs6591 w.toAuxStruct6 (aux_sym_4553.top w.W) := by rw [h_step_14728]; exact aux_lem_23461 h_step_45997.1
  have h_step_54832 : aux_sym_6440.aux_sym_9799 (w.auxDef_6224 p (aux_sym_4553.top w.W)) (w.auxDef_6224 p (aux_sym_4553.aux_sym_191 w.W)) := by
    have h := of_nnreal_lem_53 w.toAuxStruct6 p aux_sym_4553 1
    simp only [one_smul] at h
    exact h
  obtain ⟨-, h_step_15651, -⟩ := aux_eq_lem_16120 w.toAuxStruct6 p h_step_11253 (aux_lem_8548 aux_sym_4553) (aux_lem_32829 w.toAuxStruct6 aux_sym_4553) h_step_43243 h_step_47341 h_step_54832
  have aux_sym_9572 : integralNnrealFinsetDef_3 1 (nnrealDef_131 g (K.iA α) (aux_sym_11017 p)) - (sc.T ^ 5)⁻¹ ≤
      aux_sym_6129 (w.auxDef_6224 p (K.U.aux_sym_10815 N hN aux_sym_899)) (w.auxDef_6224 p (aux_sym_9505 w.W (aux_sym_899 α))) := by
    rw [← h_step_14728, h_step_15651, h_step_14728]
    exact le_of_alg_hom_lem_92 K N hN aux_sym_899 hL α
  obtain ⟨-, h_step_43524, -⟩ := aux_eq_lem_16120 w.toAuxStruct6 p h_step_22244 h_step_3391 h_step_19063.symm h_step_52248 h_step_38126.symm hrR
  have h_step_29059 : aux_sym_6129 (w.auxDef_6224 p (K.U.aux_sym_10815 N hN (Function.update aux_sym_899 α L₀))) (w.auxDef_6224 p (aux_sym_5368.aux_sym_191 w.W)) = 0 := by
    rw [h_step_43524, aux_sym_876]
    exact h_step_45571
  have h_step_49552 : 100 ≤ sc.T := by
    rw [K.T_eq]
    exact le_trans K.fld_1559 (le_self_pow₀ (by linarith [K.fld_1559]) (by norm_num))
  have h_step_30095 : aux_sym_5427 ≤ sc.T := by
    rw [K.T_eq]
    exact le_self_pow₀ (by linarith [K.fld_1559]) (by norm_num)
  have h_step_27957 : Real.log m ≤ sc.T := by
    have hN1 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (N α))
    have hd : (Fintype.card w.D : ℝ) * Real.log (N α) ≤ aux_sym_5427 := (h_step_51285 α).2.2.2
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp only [Nat.cast_zero, Real.log_zero]
      linarith
    · have h1 : Real.log m ≤ Real.log ((N α : ℝ) ^ Fintype.card w.D) :=
        Real.log_le_log (by exact_mod_cast hpos) hm
      rw [Real.log_pow] at h1
      linarith
  have h_step_14260 : aux_sym_2804 (w.auxDef_6224 p (aux_sym_5368.aux_sym_191 w.W)) ≤ sc.T := by
    rw [aux_eq_lem_8801 w.toAuxStruct6 p aux_sym_5368, (dist_eq_lem_16 (aux_sym_788.aux_sym_2786 (W := w.A.res p.1.P) aux_sym_5368)).1]
    have htop : aux_sym_5368.top (w.A.res p.1.P) = aux_sym_9505 (w.A.res p.1.P) R := by unfold aux_sym_788.top aux_sym_9505; rw [h_step_36933]
    have hsq : aux_sym_2804 (aux_sym_5368.top (w.A.res p.1.P)) ^ 2 ≤ sc.T := by
      rw [htop, aux_eq_lem_12804 h_step_16104.1, h_step_16104.H, Fintype.card_fin]
      exact h_step_27957
    have h0 := aux_sym_6881 (aux_sym_5368.top (w.A.res p.1.P))
    nlinarith
  have hlip := dist_le_lem_5 (w.auxDef_6224 p (aux_sym_5368.aux_sym_191 w.W)) (w.auxDef_6224 p (K.U.aux_sym_10815 N hN (Function.update aux_sym_899 α L₀)))
    (w.auxDef_6224 p (K.U.aux_sym_10815 N hN aux_sym_899))
  rw [aux_sym_876 (w.auxDef_6224 p (aux_sym_5368.aux_sym_191 w.W)) (w.auxDef_6224 p (K.U.aux_sym_10815 N hN (Function.update aux_sym_899 α L₀))), h_step_29059] at hlip
  have aux_sym_8200 : aux_sym_2804 (w.auxDef_6224 p (aux_sym_5368.aux_sym_191 w.W)) *
      dist (w.auxDef_6224 p (K.U.aux_sym_10815 N hN (Function.update aux_sym_899 α L₀))) (w.auxDef_6224 p (K.U.aux_sym_10815 N hN aux_sym_899)) ≤
      sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) :=
    mul_le_mul h_step_14260 hdist dist_nonneg (by linarith)
  have hb : -(sc.T * (6 * (4 * sc.T ^ (-9 : ℤ)))) ≤
      aux_sym_6129 (w.auxDef_6224 p (K.U.aux_sym_10815 N hN aux_sym_899)) (w.auxDef_6224 p (aux_sym_5368.aux_sym_191 w.W)) := by
    rw [aux_sym_876]
    linarith
  have h_step_41466 : 0 < sc.T := by linarith
  have aux_sym_6603 : sc.T ^ (-4 : ℤ) = (sc.T ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have h_step_28937 : sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) = 24 * (sc.T ^ 8)⁻¹ := by
    rw [zpow_neg]
    norm_cast
    field_simp
    ring
  have key : (sc.T ^ 5)⁻¹ + 24 * (sc.T ^ 8)⁻¹ ≤ (sc.T ^ 4)⁻¹ := by
    have aux_sym_6595 : (sc.T ^ 5)⁻¹ = sc.T ^ 3 * (sc.T ^ 8)⁻¹ := by field_simp
    have aux_sym_755 : (sc.T ^ 4)⁻¹ = sc.T ^ 4 * (sc.T ^ 8)⁻¹ := by field_simp
    rw [aux_sym_6595, aux_sym_755]
    have hi : 0 < (sc.T ^ 8)⁻¹ := by positivity
    have h3 : 1 ≤ sc.T ^ 3 := one_le_pow₀ (by linarith)
    have h4 : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
    have hle : sc.T ^ 3 + 24 ≤ sc.T ^ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hle hi.le]
  rw [h_step_54968]
  calc integralNnrealFinsetDef_3 1 (nnrealDef_131 g (K.iA α) (aux_sym_11017 p)) - sc.T ^ (-4 : ℤ)
      ≤ (integralNnrealFinsetDef_3 1 (nnrealDef_131 g (K.iA α) (aux_sym_11017 p)) - (sc.T ^ 5)⁻¹) +
          -(sc.T * (6 * (4 * sc.T ^ (-9 : ℤ)))) := by rw [aux_sym_6603, h_step_28937]; linarith
    _ ≤ aux_sym_6129 (w.auxDef_6224 p (K.U.aux_sym_10815 N hN aux_sym_899)) (w.auxDef_6224 p (aux_sym_9505 w.W (aux_sym_899 α))) +
          aux_sym_6129 (w.auxDef_6224 p (K.U.aux_sym_10815 N hN aux_sym_899)) (w.auxDef_6224 p (aux_sym_5368.aux_sym_191 w.W)) := add_le_add aux_sym_9572 hb
    _ ≤ _ := aux_lem_27896 _ _ _

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1103

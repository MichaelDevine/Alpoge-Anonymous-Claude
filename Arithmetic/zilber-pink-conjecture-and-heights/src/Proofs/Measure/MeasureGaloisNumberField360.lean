module
public import Proofs.Measure.MeasureGaloisNumberField324
public import Proofs.Galois.GaloisNumberFieldPolyLe4
public import Proofs.Galois.GaloisNumberFieldAlgHomEq19
public import Proofs.ZMod.ZmodFinsetCardLe9
public import Proofs.General.AuxLemmas1408
public import Proofs.Measure.MeasureZmodFinset6
public import Proofs.Ideal.IdealRingHomZmodEq2
public import Proofs.Measure.MeasureGaloisNumberFieldEq135
public import Proofs.Finset.LogFinsetCardNonempty2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs221
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

theorem aux_lem_22673 {Γ Δ : Type} {Y : aux_sym_1797 → Δ} {Z : aux_sym_1797 → Γ} (f : Γ → Δ) (h : ∀ ω, Y ω = f (Z ω)) :
    auxDef_10189 Y Z := by
  intro ω ω' hz
  rw [h, h, hz]

theorem aux_lem_5798 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {X : aux_sym_1797 → A} {Y : aux_sym_1797 → B} {Z : aux_sym_1797 → C}
    (h : AuxNs2909 (aux_sym_352 (aux_sym_352 X Y) Z)) : AuxNs2909 (aux_sym_352 (aux_sym_352 X Z) Y) :=
  aux_sym_1069.aux_lem_17925 h
    ((Equiv.prodAssoc A B C).trans
      ((Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm B C)).trans (Equiv.prodAssoc A C B).symm))

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs221

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field
open aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs6814 aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs221

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_dist_le_lem_4 (hH : expNnrealDef_4 L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.aux_sym_7570 N), (∀ α, K.AuxNs421 (N α)) →
    ∀ aux_sym_899 : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N α), AuxNs2909 (fun o α => aux_sym_899 α o) →
    ∀ {Δ : Type} (W : aux_sym_1797 → Δ), Loc W →
      Indep (auxDef_7175 p (aux_sym_899 α₀)) (fun o => (W o, fun α : {α // α ≠ α₀} => aux_sym_899 α o)) →
    ∃ L₀ : aux_sym_1797 → aux_sym_8728 w.D (N α₀), AuxNs2909 L₀ ∧ auxDef_7175 p L₀ = auxDef_7175 p (aux_sym_899 α₀) ∧
      Indep L₀ (fun o => (W o, fun α : {α // α ≠ α₀} => aux_sym_899 α o)) ∧
      dist (w.auxDef_6224 p (K.U.aux_sym_10815 N hN (Function.update aux_sym_899 α₀ L₀))) (w.auxDef_6224 p (K.U.aux_sym_10815 N hN aux_sym_899)) ≤
        6 * (4 * sc.T ^ (-9 : ℤ)) := by
  obtain ⟨cm, aux_sym_7610⟩ := number_field_alg_hom_eq_zero_lem_2 hH
  refine ⟨max cm 1, fun c hc cF w sc g aux_sym_5427 σ p κ _ _ K α₀ N _ hN h_step_51285 aux_sym_899 h_step_3799 Δ W hW hE => ?_⟩
  have mv := aux_sym_7610 c (le_trans (le_max_left _ _) hc) cF w sc g aux_sym_5427 σ p κ K α₀
  have hY : 1 ≤ sc.Y := by linarith [sc.aux_le_lem_6323]
  obtain ⟨N₁, ρ, hsN, h_step_49718, h_step_3054, h_step_1785, aux_sym_7333, h_step_10404, h_step_26125, h_step_22274, h_step_13684, h_step_17177, h_step_18724, h_step_14251, h_step_26096, h_step_35460, hls, h_step_32009⟩ :=
    number_field_log_le_of_alg_hom_lem K (le_trans (le_max_right _ _) hc) (h_step_51285 α₀) hY
  haveI : NeZero N₁ := ⟨h_step_22274.1⟩
  haveI : NeZero ρ := ⟨h_step_13684.1⟩
  haveI : NeZero (N α₀ / K.Γ ^ 2) := ⟨h_step_17177.1⟩
  haveI : NeZero (N₁ / K.Γ ^ 2) := ⟨Nat.pos_iff_ne_zero.1 h_step_10404⟩
  haveI h_step_55697 : ∀ α, NeZero (Function.update N α₀ N₁ α) := aux_lem_3138 N α₀ N₁
  have hS0 : ∀ α, K.logCardDef_6 (N α) := fun α => K.aux_lem_10108 (h_step_51285 α)
  have hS1 : ∀ α, K.logCardDef_6 (Function.update N α₀ N₁ α) := by
    intro α
    by_cases h : α = α₀
    · subst h; rw [Function.update_self]; exact h_step_22274
    · rw [Function.update_of_ne h]; exact hS0 α
  have hA1 : K.U.aux_sym_7570 (Function.update N α₀ N₁) := K.aux_lem_28808 hS1
  have hoff : ∀ α, α ≠ α₀ → N α = Function.update N α₀ N₁ α := fun α h => (Function.update_of_ne h _ _).symm
  have hsplit := aux_lem_9246 α₀ h_step_3799
  obtain ⟨h_step_8996, hOu, h_step_46242⟩ := aux_sym_3104.1 hsplit
  obtain ⟨R₁, h_step_8238, h_step_16202⟩ := aux_lem_9289 (aux_sym_8728 w.D (N₁ / K.Γ ^ 2)) h_step_3799.1
  have h_step_14712 : Indep R₁ (aux_sym_352 (aux_sym_899 α₀) (auxDef_259 aux_sym_899 α₀)) :=
    h_step_16202.mono (aux_sym_1069.aux_lem_22342 _) (aux_lem_22673 (fun t => (t α₀, fun α : {α // α ≠ α₀} => t α))
      fun _ => rfl)
  have hasc := h_step_14712.aux_lem_58 h_step_46242
  have h_step_41351 : Indep (aux_sym_899 α₀) R₁ :=
    (h_step_14712.mono (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_10186 _ _)).symm
  have h_step_11603 : Indep (aux_sym_352 (aux_sym_899 α₀) R₁) (auxDef_259 aux_sym_899 α₀) :=
    hasc.1.mono (aux_lem_22673 (fun t => (t.2, t.1)) fun _ => rfl) (aux_sym_1069.aux_lem_22342 _)
  set X₁ : aux_sym_1797 → aux_sym_8728 w.D N₁ := fun ω => zmodDef_264 (K.Γ ^ 2) (N₁ := N₁) (aux_sym_899 α₀ ω) (R₁ ω) with hX₁
  set aux_sym_5085 : aux_sym_1797 → aux_sym_8728 w.D (N α₀ / K.Γ ^ 2) := fun ω => zmodDef_254 (K.Γ ^ 2) (N₁ := N₁) (aux_sym_899 α₀ ω) (R₁ ω) with h_step_28710
  obtain ⟨h_step_31576, h_step_45891⟩ := aux_lem_12009 hsN h_step_49718 h_step_8996 h_step_8238 h_step_41351 h_step_11603
  set T1 := auxDef_5878 aux_sym_899 α₀ X₁ with aux_sym_9572
  have h_step_52472 : AuxNs2909 fun o => ((fun α => T1 α o), aux_sym_5085 o) :=
    aux_lem_1337 aux_sym_899 α₀ (aux_sym_3104.2 ⟨h_step_31576, hOu, h_step_45891⟩)
  have h_step_48926 : p.1.ι (σ • (((K.Γ ^ 2 : ℕ) : 𝓞 L))) = 0 := by
    obtain ⟨k, hk⟩ := K.fld_1039
    have aux_sym_6640 : k ≠ 0 := by
      rintro rfl
      simp at hk
      omega
    have h0 : p.1.ι (((p.1.P : ℕ) : 𝓞 L)) = 0 := RingHom.mem_ker.1 (ring_hom_mem_lem_6 p.1.ι)
    have hP0 : (p.1.P : ℕ) ≠ 0 := p.1.P.2.ne_zero
    rw [K.frob, hk]
    simp only [aux_sym_1974]
    rw [← pow_mul, Nat.cast_pow, map_pow, h0]
    simp [aux_sym_6640, hP0]
  have h_step_54838 : aux_sym_297 (fun o => w.algHomDef_175 1 (aux_sym_899 α₀) o ≠ w.algHomDef_175 1 (T1 α₀) o + ((K.Γ ^ 2 : ℕ) : 𝓞 L) * w.algHomDef_175 1 aux_sym_5085 o) ≤
      sc.τ / 4 := by
    have e := aux_eq_lem_9839 (w.aux_decl_33 1) aux_sym_899 α₀ X₁
    have hp := card_le_lem_234 (w.aux_decl_33 1) hsN h_step_49718 h_step_8996 h_step_8238 h_step_41351
    refine le_trans (le_of_eq ?_) (hp.trans h_step_26096)
    congr 1
    funext o
    rw [show w.algHomDef_175 1 (T1 α₀) o = aux_sym_1850 (w.aux_decl_33 1) (X₁ o) from congrFun e o]
  have dA := mv (Function.update N α₀ N₁) N hA1 hN hS1 hS0 hoff T1 aux_sym_899
    (fun α h => (aux_lem_27023 aux_sym_899 α₀ X₁ h).symm) (N α₀ / K.Γ ^ 2) aux_sym_5085 h_step_17177 (by rw [Function.update_self]; exact h_step_18724)
    h_step_52472 h_step_3799 _ h_step_48926 hls h_step_54838
  obtain ⟨π, h_step_6277, h_step_16899, h_step_53894⟩ := aux_lem_9604 w.toAuxStruct6 w.fld_2853.short w.fld_2853.fld_2322 w.fld_2853.fld_754 p
    (by simpa [aux_sym_1974] using K.fld_2791)
  have hπ' : Ideal.span {π, ((K.Γ ^ 2 : ℕ) : 𝓞 L)} = RingHom.ker p.1.ι := by
    obtain ⟨k, hk⟩ := K.fld_1039
    have aux_sym_6640 : k ≠ 0 := by
      rintro rfl
      simp at hk
      omega
    have := h_step_53894 (k * 2) (by omega)
    rw [hk, ← pow_mul, Nat.cast_pow]
    exact this
  have h_step_24892 : Loc (aux_sym_352 W (aux_sym_352 (fun o α => aux_sym_899 α o) R₁)) := hW.aux_sym_352 (h_step_3799.1.aux_sym_352 h_step_8238.1)
  obtain ⟨aux_sym_2533, h_step_13750, h_step_46385⟩ := aux_lem_9289 (aux_sym_8728 w.D ρ × aux_sym_8728 w.D (N α₀ / K.Γ ^ 2)) h_step_24892
  set R : aux_sym_1797 → aux_sym_8728 w.D ρ := fun ω => (aux_sym_2533 ω).1 with hR
  set Z' : aux_sym_1797 → aux_sym_8728 w.D (N α₀ / K.Γ ^ 2) := fun ω => (aux_sym_2533 ω).2 with hZ'
  have h_step_19064 : AuxNs2909 (aux_sym_352 R Z') := h_step_13750
  obtain ⟨h_step_16104, h_step_31756, h_step_39237⟩ := aux_sym_3104.1 h_step_19064
  have h_step_1686 : Indep R (aux_sym_352 W (aux_sym_352 (fun o α => aux_sym_899 α o) R₁)) :=
    h_step_46385.mono (aux_lem_22673 (fun t => t.1) fun _ => rfl) (aux_sym_1069.aux_lem_22342 _)
  have h_step_8463 : Indep (aux_sym_352 (aux_sym_352 W (aux_sym_352 (fun o α => aux_sym_899 α o) R₁)) R) Z' :=
    ((show Indep (aux_sym_352 W (aux_sym_352 (fun o α => aux_sym_899 α o) R₁)) (aux_sym_352 R Z') from h_step_46385.symm).aux_lem_58 h_step_39237).1
  set X₂ : aux_sym_1797 → aux_sym_8728 w.D N₁ := fun ω => auxDef_3892 (w.aux_decl_33 1) (X₁ ω) (π * aux_sym_1850 (w.aux_decl_33 1) (R ω)) with hX₂
  have h_step_18340 : Indep X₁ (auxDef_259 aux_sym_899 α₀) := h_step_45891.mono (aux_sym_1069.aux_sym_10186 _ _) (aux_sym_1069.aux_lem_22342 _)
  have h_step_37183 : AuxNs2909 (aux_sym_352 X₁ (auxDef_259 aux_sym_899 α₀)) := aux_sym_3104.2 ⟨aux_sym_1069.aux_sym_9113 h_step_31576, hOu, h_step_18340⟩
  have hQR : Indep (aux_sym_352 X₁ (auxDef_259 aux_sym_899 α₀)) R :=
    (h_step_1686.mono (aux_sym_1069.aux_lem_22342 _)
      (aux_lem_22673 (fun b => (zmodDef_264 (K.Γ ^ 2) (N₁ := N₁) (b.2.1 α₀) b.2.2,
        fun α : {α // α ≠ α₀} => b.2.1 α)) fun _ => rfl)).symm
  have h_step_47079 : AuxNs2909 (aux_sym_352 X₂ (auxDef_259 aux_sym_899 α₀)) :=
    (Indep.aux_sym_4519 h_step_37183 hQR fun r => Equiv.prodCongr
      (Equiv.addRight (zmodDef_268 (w.aux_decl_33 1) N₁ (π * aux_sym_1850 (w.aux_decl_33 1) r))) (Equiv.refl _)).1
  have h_step_36356 : AuxNs2909 fun o => ((fun α => T1 α o), R o) :=
    aux_lem_1337 aux_sym_899 α₀ (aux_lem_5798 (aux_sym_3104.2 ⟨h_step_37183, h_step_16104, hQR⟩))
  set aux_sym_1183 := auxDef_5878 aux_sym_899 α₀ X₂ with aux_sym_10464
  have h_step_28467 : AuxNs2909 fun o α => aux_sym_1183 α o := aux_lem_11779 aux_sym_899 α₀ h_step_47079
  have h_step_53680 : p.1.ι (σ • π) = 0 := by
    rw [K.frob, RingHom.mem_ker.1 h_step_6277]
    exact zero_pow p.1.P.2.ne_zero
  have h_step_15295 : Real.log (1 + NumberField.house (π : L)) ≤ sc.T ^ 2 := by
    refine le_trans (Real.log_le_log (by linarith [NumberField.house_nonneg (π : L)]) ?_) h_step_32009
    have : NumberField.house (π : L) ≤ w.aux_sym_9065 * (aux_sym_1974 p : ℕ) := by simpa [aux_sym_1974] using h_step_16899
    linarith
  have aux_sym_10160 : 0 ≤ w.aux_sym_9065 := by linarith [w.fld_2853.hundred]
  have hB : ∀ ω j, |(((w.aux_decl_33 1).repr (π * aux_sym_1850 (w.aux_decl_33 1) (R ω)) j : ℤ) : ℝ)| ≤
      w.aux_sym_9065 * ((w.aux_sym_9065 * (aux_sym_1974 p : ℕ)) * (w.aux_sym_9065 * Fintype.card w.D * ρ)) := by
    intro ω j
    have h1 := (w.fld_2853.house 1 (π * aux_sym_1850 (w.aux_decl_33 1) (R ω))).1 j
    have h2 : NumberField.house (((π * aux_sym_1850 (w.aux_decl_33 1) (R ω) : 𝓞 L)) : L) ≤
        NumberField.house (π : L) * NumberField.house ((aux_sym_1850 (w.aux_decl_33 1) (R ω) : 𝓞 L) : L) := by
      push_cast
      exact NumberField.house_mul_le _ _
    have h3 := AuxNs1686.number_field_card_le_lem w 1 (R ω)
    have h_step_35815 : NumberField.house (π : L) ≤ w.aux_sym_9065 * (aux_sym_1974 p : ℕ) := by simpa [aux_sym_1974] using h_step_16899
    have h4 : NumberField.house (π : L) * NumberField.house ((aux_sym_1850 (w.aux_decl_33 1) (R ω) : 𝓞 L) : L) ≤
        (w.aux_sym_9065 * (aux_sym_1974 p : ℕ)) * (w.aux_sym_9065 * Fintype.card w.D * ρ) :=
      mul_le_mul h_step_35815 h3 (NumberField.house_nonneg _) (by positivity)
    calc _ ≤ w.aux_sym_9065 * NumberField.house (((π * aux_sym_1850 (w.aux_decl_33 1) (R ω) : 𝓞 L)) : L) := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans h4) aux_sym_10160
  have h_step_48387 : Indep X₁ fun ω => π * aux_sym_1850 (w.aux_decl_33 1) (R ω) :=
    h_step_1686.symm.mono (aux_lem_22673 (fun b => zmodDef_264 (K.Γ ^ 2) (N₁ := N₁) (b.2.1 α₀) b.2.2) fun _ => rfl)
      (aux_lem_22673 (fun r => π * aux_sym_1850 (w.aux_decl_33 1) r) fun _ => rfl)
  have h_step_36702 : aux_sym_297 (fun o => w.algHomDef_175 1 (aux_sym_1183 α₀) o ≠ w.algHomDef_175 1 (T1 α₀) o + π * w.algHomDef_175 1 R o) ≤ sc.τ / 4 := by
    have e1 := aux_eq_lem_9839 (w.aux_decl_33 1) aux_sym_899 α₀ X₁
    have e2 := aux_eq_lem_9839 (w.aux_decl_33 1) aux_sym_899 α₀ X₂
    have hp := AuxNs6814.card_le_lem_85 (w.aux_decl_33 1) (aux_sym_1069.aux_sym_9113 h_step_31576) h_step_48387 hB
    refine le_trans (le_of_eq ?_) (hp.trans h_step_35460)
    congr 1
    funext o
    rw [show w.algHomDef_175 1 (T1 α₀) o = aux_sym_1850 (w.aux_decl_33 1) (X₁ o) from congrFun e1 o,
      show w.algHomDef_175 1 (aux_sym_1183 α₀) o = aux_sym_1850 (w.aux_decl_33 1) (X₂ o) from congrFun e2 o]
  have h_step_10505 := mv (Function.update N α₀ N₁) (Function.update N α₀ N₁) hA1 hA1 hS1 hS1 (fun α _ => rfl) T1 aux_sym_1183
    (fun α h => (aux_lem_27023 aux_sym_899 α₀ X₂ h).trans (aux_lem_27023 aux_sym_899 α₀ X₁ h).symm) ρ R h_step_13684
    (by rw [Function.update_self]; exact h_step_14251) h_step_36356 h_step_28467 π h_step_53680 h_step_15295 h_step_36702
  have hNM : N α₀ = K.Γ ^ 2 * (N α₀ / K.Γ ^ 2) := (Nat.mul_div_cancel' hsN).symm
  have hX : ∀ ω j, (((X₁ ω j).val : ℕ) : ZMod (K.Γ ^ 2)) = (((aux_sym_899 α₀ ω j).val : ℕ) : ZMod (K.Γ ^ 2)) :=
    fun ω j => (ZMod.natCast_eq_natCast_iff' _ _ _).2 (aux_eq_lem_11566 hsN h_step_49718 _ _ j)
  set L₀ : aux_sym_1797 → aux_sym_8728 w.D (N α₀) := fun ω => auxDef_8811 (w.aux_decl_33 1) π (K.Γ ^ 2) (N α₀) (X₁ ω) (R ω) (Z' ω) with h_step_39855
  have hi : Indep (fun ω => (R ω, Z' ω))
      (fun ω => ((W ω, fun α : {α // α ≠ α₀} => aux_sym_899 α ω), aux_sym_899 α₀ ω, X₁ ω)) :=
    h_step_46385.mono (aux_lem_22673 (fun t => (t.1, t.2)) fun _ => rfl)
      (aux_lem_22673 (fun b => ((b.1, fun α : {α // α ≠ α₀} => b.2.1 α), b.2.1 α₀,
        zmodDef_264 (K.Γ ^ 2) (N₁ := N₁) (b.2.1 α₀) b.2.2)) fun _ => rfl)
  obtain ⟨h_step_30307, h_step_6643⟩ := of_ideal_ring_hom_lem_8 p.1.ι (w.aux_decl_33 1) hπ' hNM h_step_49718 h_step_3054 h_step_8996 hX h_step_19064 hE.2.1 hi hE
  have h_step_52038 : AuxNs2909 (aux_sym_352 L₀ (auxDef_259 aux_sym_899 α₀)) :=
    aux_sym_3104.2 ⟨h_step_30307, hOu, h_step_6643.mono (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_2975 W _)⟩
  have h_step_832 := aux_lem_19530 aux_sym_899 α₀ h_step_52038
  have h_step_13008 : Indep (aux_sym_352 X₂ (auxDef_259 aux_sym_899 α₀)) Z' :=
    h_step_8463.mono (aux_lem_22673 (fun v => (auxDef_3892 (w.aux_decl_33 1) (zmodDef_264 (K.Γ ^ 2) (N₁ := N₁) (v.1.2.1 α₀) v.1.2.2)
      (π * aux_sym_1850 (w.aux_decl_33 1) v.2), fun α : {α // α ≠ α₀} => v.1.2.1 α)) fun _ => rfl) (aux_sym_1069.aux_lem_22342 _)
  have h_step_51820 : AuxNs2909 fun o => ((fun α => aux_sym_1183 α o), Z' o) :=
    aux_lem_1337 aux_sym_899 α₀ (aux_lem_5798 (aux_sym_3104.2 ⟨h_step_47079, h_step_31756, h_step_13008⟩))
  have h_step_6445 : Indep Z' fun ω => (X₁ ω, R ω) :=
    (h_step_8463.mono (aux_lem_22673 (fun v => (zmodDef_264 (K.Γ ^ 2) (N₁ := N₁) (v.1.2.1 α₀) v.1.2.2, v.2)) fun _ => rfl)
      (aux_sym_1069.aux_lem_22342 _)).symm
  have h_step_32669 : aux_sym_297 (fun o => w.algHomDef_175 1 (Function.update aux_sym_899 α₀ L₀ α₀) o ≠
      w.algHomDef_175 1 (aux_sym_1183 α₀) o + ((K.Γ ^ 2 : ℕ) : 𝓞 L) * w.algHomDef_175 1 Z' o) ≤ sc.τ / 4 := by
    have e2 := aux_eq_lem_9839 (w.aux_decl_33 1) aux_sym_899 α₀ X₂
    have hp := card_le_lem_122 (w.aux_decl_33 1) π hNM h_step_49718 h_step_31756 h_step_6445
    refine le_trans (le_of_eq ?_) (hp.trans h_step_26096)
    congr 1
    funext o
    rw [Function.update_self, show w.algHomDef_175 1 (aux_sym_1183 α₀) o = aux_sym_1850 (w.aux_decl_33 1) (X₂ o) from congrFun e2 o]
  have aux_sym_9486 := mv (Function.update N α₀ N₁) N hA1 hN hS1 hS0 hoff aux_sym_1183 (Function.update aux_sym_899 α₀ L₀)
    (fun α h => by rw [Function.update_of_ne h]; exact (aux_lem_27023 aux_sym_899 α₀ X₂ h).symm) (N α₀ / K.Γ ^ 2) Z' h_step_17177
    (by rw [Function.update_self]; exact h_step_18724) h_step_51820 h_step_832 _ h_step_48926 hls h_step_32669
  refine ⟨L₀, h_step_30307, ?_, h_step_6643, ?_⟩
  · funext o
    exact eq_of_ideal_ring_hom_lem_5 p.1.ι (w.aux_decl_33 1) hπ' hNM h_step_49718 (hX o) (R o) (Z' o)
  · have t1 := dist_triangle (w.auxDef_6224 p (K.U.aux_sym_10815 N hN (Function.update aux_sym_899 α₀ L₀)))
      (w.auxDef_6224 p (K.U.aux_sym_10815 (Function.update N α₀ N₁) hA1 aux_sym_1183)) (w.auxDef_6224 p (K.U.aux_sym_10815 N hN aux_sym_899))
    have t2 := dist_triangle (w.auxDef_6224 p (K.U.aux_sym_10815 (Function.update N α₀ N₁) hA1 aux_sym_1183))
      (w.auxDef_6224 p (K.U.aux_sym_10815 (Function.update N α₀ N₁) hA1 T1)) (w.auxDef_6224 p (K.U.aux_sym_10815 N hN aux_sym_899))
    rw [dist_comm] at dA
    linarith

end aux_sym_9833.Field.AuxNs305.AuxNs6869

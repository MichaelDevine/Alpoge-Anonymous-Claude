module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldEq76
public import Proofs.Measure.MeasureGaloisNumberFieldLe47
public import Proofs.Galois.GaloisNumberFieldDistEqZero2
public import Proofs.Measure.MeasureGaloisNumberField197
public import Proofs.Measure.MeasureGaloisNumberField82
public import Proofs.Galois.GaloisNumberFieldDistEqZero4
public import Proofs.Measure.MeasureLinIndepZmodEq2
public import Proofs.LinearMap.LinearMapZmodFilterIff
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureIntegralFilterLe4
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs5390
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_lem_324 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : aux_sym_4209 L) (b : ι → aux_sym_4209 L)
      (X : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
      (H : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.AuxNs2627 m s₀ (E.P ^ e) → E.AuxNs2627 m s₀ (E.P ^ e * E.Υ ^ 2) → E.AuxNs2627 m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.AuxNs2627 m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.AuxNs2627 m (b z) (E.P ^ e)) →
      E.AuxNs2658 m r (E.Z ^ k')⁻¹ s₀ → E.AuxNs2658 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (b z)) →
      E.AuxNs421 m r (E.P ^ e) → E.AuxNs421 m r (E.P ^ e * E.Υ ^ 4) →
      AuxNs2909 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      |aux_sym_6129 (E.S.aux_sym_7528 X) (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.aux_sym_3555 s₀ _ X ⊞₂
        E.finsetDef_88 b (fun _ => E.P ^ e) T)) - sumDef_210 m s₀| ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨0, k + 2, ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H T _hι _hr aux_sym_8919 _hs h_step_8322 hf₀ _hf₁ hf₁ hfb _hr₀ h_step_14807 h_step_29936 h_step_42317 h_step_41645 hU
  classical
  have aux_sym_3777 := MeasureGaloisNs151.aux_lem_24174 E r e X Y H T aux_sym_8919 hU
  set W := E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X with hW
  set A₁ := E.ℛ.aux_sym_3555 s₁ _ W with hA₁
  set A₀ := E.ℛ.aux_sym_3555 s₀ _ X with hA₀
  set A₂ := E.finsetDef_88 b (fun _ => E.P ^ e) T with hA₂
  set F := aux_sym_9505 E.w.W X with hF
  have h_step_36681 : AuxNs2909 X := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113 aux_sym_3777
  have hVU := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_10511 aux_sym_3777
  have hWU : AuxNs2909 W := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113 (E' := fun ω z => T z ω) hVU
  have hTU : AuxNs2909 (fun ω z => T z ω) := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_10511 (E := W) hVU
  have hTi : ∀ z, AuxNs2909 (T z) := fun z => ((aux_sym_4249.aux_sym_1256.aux_iff_lem_1763 (E := T)).1 hTU).1 z
  have h_step_32598 : ∀ {a : aux_sym_4209 L} {qq : ℕ}, E.AuxNs2627 m a qq → AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.aux_sym_7415, E.fld_2971, hf.2.2.2.1⟩
  have h_step_24615 : aux_sym_4249.aux_sym_1256.aux_sym_34 X A₀ := E.ℛ.fix X (h_step_32598 hf₀) hf₀.2.2.2.2 h_step_36681
  have hN₀ : AuxNs3846 A₀ := E.ℛ.aux_sym_3123 X (h_step_32598 hf₀) hf₀.2.2.2.2 h_step_36681
  have h_step_23875 : aux_sym_4249.aux_sym_1256.aux_sym_34 (fun ω => (W ω, fun z => T z ω)) A₁ :=
    (E.ℛ.fix W (h_step_32598 hf₁) hf₁.2.2.2.2 hWU).mono (fun o o' h => congrArg Prod.fst h)
  have hN₁ : AuxNs3846 A₁ := E.ℛ.aux_sym_3123 W (h_step_32598 hf₁) hf₁.2.2.2.2 hWU
  have h_step_3714 : aux_sym_4249.aux_sym_1256.aux_sym_34 (fun ω => (W ω, fun z => T z ω)) A₂ :=
    aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1103.aux_lem_6628 E.w _ fun i _ =>
      (E.ℛ.fix (T i) (h_step_32598 (hfb i)) (hfb i).2.2.2.2 (hTi i)).mono
        (fun o o' h => congrFun (congrArg Prod.snd h) i)
  have hN₂ : AuxNs3846 A₂ := aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1103.aux_lem_13750 E.w _ fun i _ =>
    E.ℛ.aux_sym_3123 (T i) (h_step_32598 (hfb i)) (hfb i).2.2.2.2 (hTi i)
  have h_step_7013 : aux_sym_4249.aux_sym_1256.Loc X := h_step_36681.1
  have h_step_10659 : aux_sym_4249.aux_sym_1256.aux_sym_34 X F := aux_sym_4249.aux_sym_1256.aux_sym_9660 h_step_7013
  have h_step_14899 : aux_sym_9833.Field.AuxNs305.AuxNs6591 E.w.toAuxStruct6 F := aux_sym_9833.Field.AuxNs305.aux_lem_23461 h_step_7013
  have h_step_45346 : AuxNs3846 F := h_step_14899.aux_sym_3123
  obtain ⟨u₁, hu₁, ho₁, h_step_723, h_step_24308⟩ := aux_sym_10207.AuxNs2966.aux_lem_25785 (h := E.w.toAuxStruct6) aux_sym_3777 (1 : ℝ≥0)
  simp only [one_smul] at ho₁ h_step_723 h_step_24308
  have hK₀ : aux_sym_6440.AuxNs5301 F u₁ A₀ := h_step_723 A₀ h_step_24615
  have hK₁ : aux_sym_6440.AuxNs5301 F u₁ A₁ := h_step_24308 A₁ hN₁ h_step_23875
  have hK₂ : aux_sym_6440.AuxNs5301 F u₁ A₂ := h_step_24308 A₂ hN₂ h_step_3714
  have h_step_16349 : aux_sym_6440.AuxNs5301 F u₁ (A₁ ⊞₂ A₀) := ho₁.aux_lem_29127 hK₁ hK₀
  have h_step_6261 : aux_sym_6440.AuxNs5301 F u₁ (A₁ ⊞₂ A₀ ⊞₂ A₂) := ho₁.aux_lem_29127 h_step_16349 hK₂
  have R := aux_sym_10207.AuxNs2966.aux_eq_lem_16120 E.S h_step_14899 hu₁ ho₁ h_step_6261
  have h_step_23585 := (aux_sym_4249.aux_sym_1256.AuxNs2909.aux_lem_150 aux_sym_3777).symm
  have hz : ∀ {y : E.w.W.M.F}, aux_sym_4249.aux_sym_1256.aux_sym_34 (fun ω => (W ω, fun z => T z ω)) y → AuxNs3846 y → aux_sym_6129 y F = 0 := by
    intro y hy h_step_18367
    have h2 := aux_sym_9833.Field.AuxNs305.MeasureGaloisNs14.aux_eq_lem_13979 E.w.toAuxStruct6 h_step_23585 (a := y) (a' := 0) (b := 0) (b' := F)
      ⟨hy, h_step_18367⟩ (aux_sym_9833.Field.AuxNs305.MeasureGaloisNs14.aux_lem_403 E.w.toAuxStruct6 _) (aux_sym_9833.Field.AuxNs305.MeasureGaloisNs14.aux_lem_403 E.w.toAuxStruct6 X)
      ⟨h_step_10659, h_step_45346⟩
    simpa using h2
  have key : aux_sym_6129 (E.S.aux_sym_7528 X) (E.S.aux_sym_27 (A₁ ⊞₂ A₀ ⊞₂ A₂)) = aux_sym_6129 A₀ F := by
    change aux_sym_6129 (E.S.aux_sym_27 F) (E.S.aux_sym_27 (A₁ ⊞₂ A₀ ⊞₂ A₂)) = _
    rw [aux_sym_10020.aux_sym_876 (E.S.aux_sym_27 F), R.2.1, aux_sym_10020.aux_sym_876 _ F, ho₁.aux_eq_lem_12972 h_step_16349 hK₂,
      ho₁.aux_eq_lem_12972 hK₁ hK₀, aux_sym_10020.aux_sym_876 F A₁, hz h_step_23875 hN₁, aux_sym_10020.aux_sym_876 F A₂, hz h_step_3714 hN₂,
      aux_sym_10020.aux_sym_876 F A₀]
    ring
  have hm := aux_sym_10207.AuxNs205.MeasureGaloisNs56.aux_le_lem_7872 E.ℛ (by have := hE.1; omega)
    (by have := hE.1; omega) (h_step_32598 hf₀) hf₀.2.2.2.2 h_step_36681
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ aux_sym_1266 (by omega : k + 2 ≠ 0)) hE.2.1
  have h_step_41466 : 0 < E.sc.T := by linarith
  have aux_sym_5406 : E.sc.T ^ (k + 2) ≤ E.sc.T ^ E.aux_sym_2847 := pow_le_pow_right₀ aux_sym_9572 hE.1
  have hbound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right E.aux_sym_7415.1.1.1 (by positivity)
      _ ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) aux_sym_5406) (by positivity)
      _ = (E.sc.T ^ k)⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) hZT k)
  rw [key]
  exact le_trans hm hbound

end aux_sym_10207.AuxNs3964.AuxNs5390

end

module
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberField224
public import Proofs.Finset.NnrealFinsetOptionEq
public import Proofs.Galois.GaloisNumberFieldRingHom3
public import Proofs.Measure.MeasureFilterDistEqZero3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs1842
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_card_le_lem_13 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : aux_sym_4209 L) (b : ι → aux_sym_4209 L)
      (X : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
      (H H' : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.AuxNs2627 m s₀ (E.P ^ e) → E.AuxNs2627 m s₀ (E.P ^ e * E.Υ ^ 2) → E.AuxNs2627 m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.AuxNs2627 m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.AuxNs2627 m (b z) (E.P ^ e)) →
      E.AuxNs2658 m r (E.Z ^ k')⁻¹ s₀ → E.AuxNs2658 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (b z)) →
      E.AuxNs421 m r (E.P ^ e) → E.AuxNs421 m r (E.P ^ e * E.Υ ^ 4) →
      AuxNs2909 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 X Y) ⊞₂ E.ℛ.aux_sym_3555 s₀ _ Y ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T))
          (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 X Y) ⊞₂ E.ℛ.aux_sym_3555 s₀ _ (E.aux_sym_10502 (E.zmodDef_105 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.aux_sym_10502 X Y)) ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c, hM⟩ := dist_card_le_lem_8 (L := L) (κ + 2) k
  refine ⟨k', c, fun E hE ι _ _ m r e s₀ s₁ b X Y H H' T hι hr aux_sym_8919 hs aux_sym_706 h_step_14599 hf1 h_step_5156 hfb h_step_12408 hR1 hRb hS0 aux_sym_2784 hU => ?_⟩
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have hS2 : E.AuxNs421 m r (E.P ^ e * E.Υ ^ 2) := AuxNs1393.aux_lem_20384 hS0 aux_sym_2784
  have h_step_50822 : E.AuxNs2627 m s₀ (E.P ^ e * E.Υ ^ 4) := AuxNs1393.aux_lem_8685 aux_sym_706 h_step_5156
  have hres : E.aux_sym_81 r (E.aux_sym_10502 (E.zmodDef_105 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.aux_sym_10502 X Y)) =
      E.aux_sym_81 r Y := AuxNs1393.aux_eq_lem_15371 E aux_sym_8919 (Dvd.intro _ rfl) (Dvd.intro _ rfl) X Y H'
  have hD : E.w.W.IsDense := E.w.toAuxStruct6.aux_lem_6289
  let a : Option (Option ι) → aux_sym_4209 L := fun i => match i with
    | none => s₁ | some none => s₀ | some (some z) => b z
  let q := AuxNs1393.optionDef_42 (ι := ι) (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (E.P ^ e)
  let q' := AuxNs1393.optionDef_42 (ι := ι) (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (E.P ^ e)
  let aux_sym_10491 : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i) := AuxNs1393.optionDef_43 (E.aux_sym_10502 X Y) Y T
  let h_step_17194 : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q' i) := AuxNs1393.optionDef_43 (E.aux_sym_10502 X Y)
    (E.aux_sym_10502 (E.zmodDef_105 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.aux_sym_10502 X Y)) T
  have aux_sym_5952 : E.auxDef_4480 aux_sym_10491 :=
    AuxNs1393.aux_lem_23623 _ _ _ (AuxNs1393.aux_lem_24083 E X Y H H' T hU)
  have hJ' : E.auxDef_4480 h_step_17194 :=
    AuxNs1393.aux_lem_23623 _ _ _ (AuxNs1393.aux_lem_12189 E r e aux_sym_8919 X Y H H' T hU)
  have h_step_34073 : ∀ i, E.AuxNs2627 m (a i) (q i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, aux_sym_706, hfb z]
  have h_step_9430 : ∀ i, E.AuxNs2627 m (a i) (q' i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, h_step_50822, hfb z]
  have reg : ∀ {qq : Option (Option ι) → ℕ} [∀ i, NeZero (qq i)] (aux_sym_7814 : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (qq i)),
      E.auxDef_4480 aux_sym_7814 → (∀ i, E.AuxNs2627 m (a i) (qq i)) →
      E.finsetDef_88 a qq aux_sym_7814 = E.ℛ.aux_sym_3555 (a none) (qq none) (aux_sym_7814 none) ⊞₂ E.ℛ.aux_sym_3555 (a (some none)) (qq (some none)) (aux_sym_7814 (some none)) ⊞₂
        aux_sym_4518 Finset.univ fun z => E.ℛ.aux_sym_3555 (a (some (some z))) (qq (some (some z))) (aux_sym_7814 (some (some z))) := by
    intro qq _ aux_sym_7814 hX hF
    have hX' := aux_iff_lem_1763.1 hX
    have hx : ∀ i, AuxNs3846 (E.ℛ.aux_sym_3555 (a i) (qq i) (aux_sym_7814 i)) ∧ aux_sym_34 (aux_sym_7814 i) (E.ℛ.aux_sym_3555 (a i) (qq i) (aux_sym_7814 i)) := by
      intro i
      have hT : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (a i) :=
        ⟨(hF i).1, (hF i).2.1, E.g, E.aux_sym_7415, E.fld_2971, (hF i).2.2.2.1⟩
      exact ⟨E.ℛ.aux_sym_3123 (aux_sym_7814 i) hT (hF i).2.2.2.2 (hX'.1 i), E.ℛ.fix (aux_sym_7814 i) hT (hF i).2.2.2.2 (hX'.1 i)⟩
    obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 hX'.2 hx
    exact AuxNs1393.finset_eq_of_option_lem_3 h_step_11735 _ hmem
  have e1 := reg aux_sym_10491 aux_sym_5952 h_step_34073
  have e2 := reg h_step_17194 hJ' h_step_9430
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have hcard : (Fintype.card (Option (Option ι)) : ℝ) ≤ E.Z ^ (κ + 2) := by
    simp only [Fintype.card_option]
    push_cast
    have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
    rw [pow_add]
    have h2 : (10000 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have h3 : (10000 : ℝ) * E.Z ^ κ ≤ E.Z ^ κ * E.Z ^ 2 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have hpr : ∀ i, aux_sym_297 (fun o => E.aux_sym_81 r (aux_sym_10491 i) o ≠ E.aux_sym_81 r (h_step_17194 i) o) ≤ E.sc.τ / 8 := by
    intro i
    have h0 : aux_sym_297 (fun o => E.aux_sym_81 r (aux_sym_10491 i) o ≠ E.aux_sym_81 r (h_step_17194 i) o) = 0 := by
      rcases i with _ | _ | z
      · show aux_sym_297 (fun o => E.aux_sym_81 r (E.aux_sym_10502 X Y) o ≠ E.aux_sym_81 r (E.aux_sym_10502 X Y) o) = 0
        simp [aux_sym_297]
      · show aux_sym_297 (fun o => E.aux_sym_81 r Y o ≠
          E.aux_sym_81 r (E.aux_sym_10502 (E.zmodDef_105 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.aux_sym_10502 X Y)) o) = 0
        rw [hres]
        simp [aux_sym_297]
      · show aux_sym_297 (fun o => E.aux_sym_81 r (T z) o ≠ E.aux_sym_81 r (T z) o) = 0
        simp [aux_sym_297]
    rw [h0]
    have := E.sc.aux_sym_3445
    linarith
  have h_step_51285 : ∀ i, E.AuxNs421 m r (q i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, hS0, hS0]
  have h_step_41836 : ∀ i, E.AuxNs421 m r (q' i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, aux_sym_2784, hS0]
  have h_step_31698 : ∀ i, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (a i) := by
    intro i; rcases i with _ | _ | z
    exacts [hR1, h_step_12408, hRb z]
  have key := hM E hE m r a q q' aux_sym_10491 h_step_17194 hcard h_step_34073 h_step_9430 h_step_31698 h_step_51285 h_step_41836 aux_sym_5952 hJ' hpr
  rw [e1, e2] at key
  exact key

end aux_sym_10207.AuxNs3964.AuxNs1842

end

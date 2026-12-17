module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.General.AuxModule153
public import Proofs.Measure.MeasureGaloisNumberField5
public import Proofs.Galois.GaloisNumberFieldSubmoduleEq
public import Proofs.NumberField.NumberFieldNnrealLe3
public import Proofs.Measure.MeasureGaloisNumberField217
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureIntegrableIntegralEq73

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs1539
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem aux_sym_3599 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → AuxNs2220 L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.AuxNs232 m r₁ F → E.AuxNs232 m r₂ F' → E.algHomDef_125 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.AuxNs421 m (r₁ + r₂) Q →
      E.AuxNs421 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.AuxNs421 m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, aux_sym_7570 E.w E.sc m (q z)) → E.auxDef_4480 X → j₁ < E.aux_sym_7328 → j₂ < E.aux_sym_7328 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
  intro κ
  obtain ⟨cN, hN⟩ := MeasureIntegrableNs13.card_le_lem_28 (L := L) κ
  refine ⟨cN, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 h_step_38147 hmn hr hF hF' h_step_8167 hxy htx h_step_40749 hle hQ
    hS0 hS2 aux_sym_2784 h_step_14307 hqz h_step_12497 h_step_36681 hj₁ hj₂ hFi h_step_28428 aux_sym_5181
  have h_step_54155 : ∀ n ≤ r₁, ∀ z, E.AuxNs2627 m (E.aux_sym_205 (F n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, h_step_38147, AuxNs3630.aux_sym_7704 E (hF.2.2 n hn), h_step_12497 z⟩
  have h_step_38274 : ∀ n ≤ r₂, ∀ z, E.AuxNs2627 m (E.aux_sym_205 (F' n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, h_step_38147, AuxNs3630.aux_sym_7704 E (hF'.2.2 n hn), h_step_12497 z⟩
  exact ⟨hN E hE m (fun z => E.aux_sym_205 (F (t z).1)) q X hcard (fun z => h_step_54155 _ (hle z).1 z) h_step_36681,
    hN E hE m (fun z => E.aux_sym_205 (F' (t z).2)) q X hcard (fun z => h_step_38274 _ (hle z).2 z) h_step_36681⟩

end aux_sym_10207.AuxNs3964.AuxNs1539

end

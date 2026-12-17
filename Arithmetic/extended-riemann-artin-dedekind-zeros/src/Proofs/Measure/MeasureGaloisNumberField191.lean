module

public import Proofs.Measure.MeasureGaloisNumberField26
public import Proofs.Measure.MeasureGaloisNumberFieldLe41
public import Proofs.Measure.MeasurableMeasureGalois6
public import Proofs.Galois.GaloisNumberFieldDistEq7

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6805
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs141

theorem aux_lem_11713 (E : AuxNs3964 L) {m r i : ℕ} {G : ℕ → AuxNs2220 L} (hG : E.AuxNs232 m r G) (hi : i ≤ r) :
    E.AuxNs423 m i (G i) :=
  ⟨G, ⟨hG.1, fun j hj => hG.2.1 j (by omega), fun j hj => hG.2.2 j (by omega)⟩, rfl⟩

theorem aux_lem_15096 (E : AuxNs3964 L) {m r i q : ℕ} {G : ℕ → AuxNs2220 L} (hm : 1 ≤ m) (hmn : m ≤ E.sc.n)
    (h_step_38147 : (m : ℝ) ≤ E.Z) (hG : E.AuxNs232 m r G) (hi : i ≤ r) (hq : aux_sym_7570 E.w E.sc m q) :
    E.AuxNs2627 m (E.aux_sym_205 (G i)) q :=
  ⟨hm, hmn, h_step_38147, AuxNs1137.aux_lem_30752 E (aux_lem_11713 E hG hi), hq⟩

end MeasureGaloisNs141

theorem bound (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r₁ r₂ : ℕ) (F F' : ℕ → AuxNs2220 L), AuxNs1802 E m r₁ r₂ F F' → ∃ C : ℝ,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℕ × ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)]
        (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → AuxNs2209 E m r₁ r₂ t q → E.auxDef_4480 X →
        E.auxDef_846 F F' t q X ≤ C := by
  intro κ
  obtain ⟨c, hc⟩ := AuxNs1747.card_le_lem_281 (L := L)
  refine ⟨c, fun E hE m r₁ r₂ F F' hS => ⟨(E.Z ^ κ * |E.Z * E.sc.T|) * (E.Z ^ κ * |E.Z * E.sc.T|), ?_⟩⟩
  intro ι _ _ t q _ X hcard hP hX
  have h_step_19518 : ∀ z, E.AuxNs2627 m (E.aux_sym_205 (F (t z).1)) (q z) := fun z =>
    MeasureGaloisNs141.aux_lem_15096 E hS.1 hS.2.2.1 hS.2.1 hS.2.2.2.2.1 (hP.1 z).1 (hP.2.2 z)
  have h_step_52123 : ∀ z, E.AuxNs2627 m (E.aux_sym_205 (F' (t z).2)) (q z) := fun z =>
    MeasureGaloisNs141.aux_lem_15096 E hS.1 hS.2.2.1 hS.2.1 hS.2.2.2.2.2.1 (hP.1 z).2 (hP.2.2 z)
  have h1 := hc E hE m (fun z => E.aux_sym_205 (F (t z).1)) q X h_step_19518 hX
  have h2 := hc E hE m (fun z => E.aux_sym_205 (F' (t z).2)) q X h_step_52123 hX
  have h_step_45489 : (0 : ℝ) ≤ E.Z ^ κ := (Nat.cast_nonneg _).trans hcard
  have hB : (Fintype.card ι : ℝ) * (E.Z * E.sc.T) ≤ E.Z ^ κ * |E.Z * E.sc.T| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hcard (abs_nonneg _))
  unfold AuxNs3964.auxDef_846
  calc aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X))
        (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q X))
      ≤ |aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X))
          (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q X))| := le_abs_self _
    _ ≤ aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X)) *
          aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q X)) := aux_le_lem_2748 _ _
    _ ≤ (E.Z ^ κ * |E.Z * E.sc.T|) * (E.Z ^ κ * |E.Z * E.sc.T|) :=
        mul_le_mul (h1.trans hB) (h2.trans hB) (by unfold aux_sym_2804; exact dist_nonneg) (mul_nonneg h_step_45489 (abs_nonneg _))

theorem aux_eq_zero_lem_208 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [IsEmpty ι] (F F' : ℕ → AuxNs2220 L)
    (t : ι → ℕ × ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z)) :
    E.auxDef_846 F F' t q X = 0 := by
  have hu : (Finset.univ : Finset ι) = ∅ := Finset.univ_eq_empty
  have h0 : ∀ a : ι → aux_sym_4209 L, aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 a q X)) = 0 := fun a => by
    rw [AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442]
    simp [AuxNs3964.finsetDef_88, hu, aux_sym_4518, aux_sym_2804]
  unfold AuxNs3964.auxDef_846
  have h := aux_le_lem_2748 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X))
    (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q X))
  rw [h0, h0, zero_mul] at h
  exact abs_nonpos_iff.mp h

end aux_sym_10207.AuxNs3964.AuxNs6805

end

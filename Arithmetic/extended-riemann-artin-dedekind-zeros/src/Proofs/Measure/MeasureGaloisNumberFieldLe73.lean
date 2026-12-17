module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberField26
public import Proofs.Measure.MeasureGaloisNumberFieldEq2
public import Proofs.Measure.MeasureGaloisNumberFieldEq
public import Proofs.Galois.GaloisNumberFieldDistEq7

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs214
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_option_le_lem_13 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : Option ι → aux_sym_4209 L) (q : Option ι → ℕ)
      [∀ i, NeZero (q i)] (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)), (Fintype.card (Option ι) : ℝ) ≤ E.Z ^ κ →
      (∀ i, E.AuxNs2627 m (a i) (q i)) → E.auxDef_4480 X →
      aux_sym_6129 (E.aux_sym_74 (a none) (q none) (X none))
               (E.S.aux_sym_27 (E.finsetDef_88 (fun i => a (some i)) (fun i => q (some i)) (fun i => X (some i)))) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h_step_13266⟩ := AuxNs3964.aux_sym_314 (L := L) k
  obtain ⟨c₂, h_step_55425⟩ := AuxNs3964.log_nnreal_le_lem_2 (L := L) κ
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m a q _ X hcard ha aux_sym_5952
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (le_max_left _ _)
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono (le_max_right _ _)
  have aux_sym_5944 : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg (le_trans (by norm_num) E.aux_sym_5516) κ
  let T' : aux_sym_1797 → ∀ i : ι, aux_sym_8728 E.w.D (q (some i)) := fun ω i => X (some i) ω
  have h_step_14264 : AuxNs2909 (fun ω => (X none ω, T' ω)) :=
    aux_sym_1069.aux_lem_17925 aux_sym_5952 (Equiv.piOptionEquivProd (β := fun o => aux_sym_8728 E.w.D (q o)))
  have hJs : E.auxDef_4480 (fun i : ι => X (some i)) := aux_sym_1069.aux_sym_10511 (E := X none) (E' := T') h_step_14264
  have hXs : ∀ i : ι, AuxNs2909 (X (some i)) :=
    fun i => ((aux_iff_lem_1763 (E := fun i : ι => X (some i))).1 hJs).1 i
  have hcs : (Fintype.card ι : ℝ) ≤ E.Z ^ κ := by
    have h := hcard
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one] at h
    linarith
  have h_step_6903 : ∀ i : ι, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (a (some i)) :=
    fun i => ⟨(ha (some i)).1, (ha (some i)).2.1, E.g, E.aux_sym_7415, E.fld_2971, (ha (some i)).2.2.2.1⟩
  set v := E.finsetDef_88 (fun i => a (some i)) (fun i => q (some i)) (fun i => X (some i))
  have h_step_11820 : aux_sym_34 T' v :=
    aux_sym_10207.AuxNs205.aux_lem_6628 hJs _ (fun i => E.ℛ.aux_sym_3123 (X (some i)) (h_step_6903 i) (ha (some i)).2.2.2.2 (hXs i))
      (fun i => E.ℛ.fix (X (some i)) (h_step_6903 i) (ha (some i)).2.2.2.2 (hXs i))
  have h_step_46827 : aux_sym_34 T' (0 : E.w.W.M.F) := fun g _ => by
    have h := eq_of_finset_lem_52 g (∅ : Finset Empty) (fun j : Empty => (j.elim : E.w.W.M.F))
    simpa [aux_sym_4518] using h
  have h0 : ∀ u : Empty → E.w.W.M.F, aux_sym_4518 Finset.univ u = 0 := fun u => by simp [aux_sym_4518]
  have htv : E.AuxNs458 v := by
    have ht := h_step_55425 E h_step_26162 (μ := Empty) m (fun i => a (some i)) (fun i => q (some i)) (fun i => X (some i))
      (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hcs (by simpa using aux_sym_5944) (fun i => ha (some i)) hXs
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    simp only [one_smul, h0, aux_sym_10020.aux_sym_4274] at ht
    exact ht
  have aux_sym_9449 : E.AuxNs458 0 := by
    have ht := h_step_55425 E h_step_26162 (ν := Empty) (μ := Empty) m (fun _ => 0) (fun _ => 1)
      (fun j => j.elim) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) (by simpa using aux_sym_5944)
      (by simpa using aux_sym_5944) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
      (fun j => j.elim) (fun j => j.elim)
    simpa only [h0, aux_sym_10020.aux_sym_4274] using ht
  have hs := h_step_13266 E h_step_20940 m (q none) (a none) (X none) T' 0 v (ha none) h_step_14264 h_step_46827 h_step_11820 aux_sym_9449 htv
  rw [aux_sym_10020.aux_sym_4274] at hs
  have h_step_15112 : E.S.aux_sym_27 (0 : E.w.W.M.F) = 0 := by
    have h := aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_sym_925 E.S 0 (0 : E.w.W.M.F)
    simpa [zero_smul] using h
  have h_step_43524 : aux_sym_6129 (0 : E.S.R.F) (E.S.aux_sym_27 v) = 0 := by simp [aux_sym_6129, aux_sym_2804, dist_comm]
  rw [h_step_15112, h_step_43524, zero_add] at hs
  exact hs

end aux_sym_10207.AuxNs3964.MeasureGaloisNs214

end

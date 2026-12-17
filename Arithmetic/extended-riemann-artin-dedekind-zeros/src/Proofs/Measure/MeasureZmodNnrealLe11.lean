module

public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasureZmodFinset4
public import Proofs.Measure.MeasureZmodDistLe32

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204.MeasureZmodNs120

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_4249.aux_sym_1256.aux_sym_1069

theorem aux_le_lem_2615 {Γ : Type} [Fintype Γ] {q d s : ℕ} [NeZero q] [NeZero d] [NeZero s] (h_step_49406 : d ≤ q)
    (hs : s = q / d) {B : aux_sym_1797 → Γ} {X : aux_sym_1797 → ZMod q} (hBX : AuxNs2909 (aux_sym_352 B X)) :
    ∃ X' : aux_sym_1797 → ZMod (d * s), AuxNs2909 (aux_sym_352 B X') ∧ aux_sym_297 (fun o => aux_sym_1850 X o ≠ aux_sym_1850 X' o) ≤ (d : ℝ) / q := by
  classical
  have h_step_28296 : d * s ≤ q := by rw [hs]; exact Nat.mul_div_le q d
  have h_step_1963 : q - d * s ≤ d := by
    rw [hs]
    have h1 := Nat.div_add_mod q d
    have h2 := Nat.mod_lt q (Nat.pos_of_ne_zero (NeZero.ne d))
    have h3 : d * (q / d) ≤ q := Nat.mul_div_le q d
    omega
  let φ : ZMod q × ZMod (d * s) → ZMod (d * s) × ZMod q := fun p =>
    if p.1.val < d * s then (((p.1.val : ℕ) : ZMod (d * s)), ((p.2.val : ℕ) : ZMod q)) else (p.2, p.1)
  have hinj : Function.Injective φ := by
    rintro ⟨x1, e1⟩ ⟨aux_sym_9368, e2⟩ h
    have he1 : e1.val < q := lt_of_lt_of_le (ZMod.val_lt e1) h_step_28296
    have aux_sym_5187 : e2.val < q := lt_of_lt_of_le (ZMod.val_lt e2) h_step_28296
    simp only [φ] at h
    split_ifs at h with h1 h2 h2
    · obtain ⟨ha, hb⟩ := Prod.mk.inj h
      have ha' := congrArg ZMod.val ha
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at ha'
      rw [ZMod.val_natCast_of_lt he1, ZMod.val_natCast_of_lt aux_sym_5187] at hb'
      exact Prod.ext (ZMod.val_injective q ha') (ZMod.val_injective _ hb')
    · obtain ⟨-, hb⟩ := Prod.mk.inj h
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt he1] at hb'
      have := ZMod.val_lt e1
      omega
    · obtain ⟨-, hb⟩ := Prod.mk.inj h
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt aux_sym_5187] at hb'
      have := ZMod.val_lt e2
      omega
    · obtain ⟨ha, hb⟩ := Prod.mk.inj h
      exact Prod.ext hb ha
  have hcard : Fintype.card (ZMod q × ZMod (d * s)) = Fintype.card (ZMod (d * s) × ZMod q) := by
    simp only [Fintype.card_prod, ZMod.card, mul_comm]
  let h_step_53655 := Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).2 ⟨hinj, hcard⟩)
  obtain ⟨E, hE, h_step_53596⟩ := aux_lem_9289 (ZMod (d * s)) (Z := aux_sym_352 B X) hBX.1
  have h_step_832 : AuxNs2909 (aux_sym_352 (aux_sym_352 B X) E) := aux_sym_3104.2 ⟨hBX, hE, h_step_53596.symm⟩
  let Ψ : (Γ × ZMod q) × ZMod (d * s) ≃ (Γ × ZMod (d * s)) × ZMod q :=
    ((Equiv.prodAssoc Γ (ZMod q) (ZMod (d * s))).trans (Equiv.prodCongr (Equiv.refl Γ) h_step_53655)).trans
      (Equiv.prodAssoc Γ (ZMod (d * s)) (ZMod q)).symm
  have hΨ := aux_lem_17925 h_step_832 Ψ
  refine ⟨fun o => (φ (X o, E o)).1, ?_, ?_⟩
  · have h2 : AuxNs2909 (aux_sym_352 (aux_sym_352 B fun o => (φ (X o, E o)).1) fun o => (φ (X o, E o)).2) := by
      have heq : (aux_sym_352 (aux_sym_352 B fun o => (φ (X o, E o)).1) fun o => (φ (X o, E o)).2) =
          fun ω => Ψ (aux_sym_352 (aux_sym_352 B X) E ω) := by
        funext ω
        first | rfl | simp [pair, Ψ, h_step_53655]
      rw [heq]; exact hΨ
    exact aux_sym_9113 h2
  · have himp : ∀ o, aux_sym_1850 X o ≠ aux_sym_1850 (fun o => (φ (X o, E o)).1) o → d * s ≤ (X o).val := by
      intro o h
      by_contra hlt
      push_neg at hlt
      apply h
      simp only [aux_sym_1850, φ, if_pos hlt]
      rw [ZMod.val_natCast_of_lt hlt]
    refine le_trans (aux_sym_9833.aux_le_lem_6681 himp) ?_
    have h_step_45997 := aux_sym_10511 hBX
    have hc := aux_sym_9833.AuxNs1826.card_le_of_finset_lem_41 h_step_45997 (fun x : ZMod q => d * s ≤ x.val) d (by
      intro _
      calc (Finset.univ.filter fun x : ZMod q => d * s ≤ x.val).card
          ≤ (Finset.Ico (d * s) q).card := by
            refine Finset.card_le_card_of_injOn ZMod.val (fun b hb => ?_)
              (fun b _ b' _ h => ZMod.val_injective q h)
            have hb' := (Finset.mem_filter.1 hb).2
            have hlt := ZMod.val_lt b
            simp only [Finset.coe_Ico, Set.mem_Ico]
            omega
        _ = q - d * s := Nat.card_Ico _ _
        _ ≤ d := h_step_1963)
    rwa [ZMod.card] at hc

end aux_sym_10207.AuxNs204.MeasureZmodNs120

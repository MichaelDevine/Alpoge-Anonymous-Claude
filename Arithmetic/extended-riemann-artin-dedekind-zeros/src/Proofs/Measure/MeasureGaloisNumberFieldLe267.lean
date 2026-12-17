module

public import Proofs.Measure.MeasureGaloisNumberField69

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs3638
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964.MeasureGaloisNs80

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_of_option_lem_5 (E : AuxNs3964 L) {μ : Type} [Fintype μ] [DecidableEq μ] (e : ℕ) {q : Option μ → ℕ}
    [∀ i, NeZero (q i)] (V : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (hnone : q none = E.P ^ e)
    (hsome : ∀ k, q (some k) = E.P ^ e * E.Υ ^ 2) (hV : E.auxDef_4480 V) (hc : 1 ≤ E.aux_sym_2847) (hZT : E.Z ≤ E.sc.T)
    (k : μ) :
    aux_sym_297 (fun o => E.w.algHomDef_175 1 (E.aux_sym_10502 (V (some k)) (V none)) o ≠ E.w.algHomDef_175 1 (V (some k)) o + E.w.algHomDef_175 1 (V none) o) ≤
      E.sc.τ / 8 := by
  classical
  have hsub : ∀ o, E.w.algHomDef_175 1 (E.aux_sym_10502 (V (some k)) (V none)) o ≠
      E.w.algHomDef_175 1 (V (some k)) o + E.w.algHomDef_175 1 (V none) o →
      ∃ j ∈ (Finset.univ : Finset E.w.D), q (some k) - E.P ^ e ≤ (V (some k) o j).val := by
    intro o h
    by_contra hn
    simp only [not_exists, not_and, not_le] at hn
    apply h
    simp only [AuxNs305.AuxNs1686.algHomDef_175, aux_sym_9833.Field.aux_sym_1850]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha := hn j (Finset.mem_univ _)
    have hb : (V none o j).val < E.P ^ e := by
      rw [← hnone]
      exact ZMod.val_lt _
    have h_step_53993 : (V none o j).val < q (some k) := by omega
    have aux_sym_6589 : (E.aux_sym_10502 (V (some k)) (V none) o j).val = (V (some k) o j).val + (V none o j).val := by
      show (V (some k) o j + (((V none o j).val : ℕ) : ZMod (q (some k)))).val = _
      rw [ZMod.val_add_of_lt, ZMod.val_natCast, Nat.mod_eq_of_lt h_step_53993]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt h_step_53993]
      omega
    rw [aux_sym_6589, Nat.cast_add, add_smul]
  have hunion : aux_sym_297 (fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q (some k) - E.P ^ e ≤ (V (some k) o j).val) ≤
      ∑ j, aux_sym_297 (fun o => q (some k) - E.P ^ e ≤ (V (some k) o j).val) := by
    unfold aux_sym_297
    have hs : {o | ∃ j ∈ (Finset.univ : Finset E.w.D), q (some k) - E.P ^ e ≤ (V (some k) o j).val} =
        ⋃ j ∈ (Finset.univ : Finset E.w.D), {o | q (some k) - E.P ^ e ≤ (V (some k) o j).val} := by
      ext o
      simp
    rw [hs]
    exact MeasureTheory.measureReal_biUnion_finset_le _ _
  have h_step_40667 : ∀ j, aux_sym_297 (fun o => q (some k) - E.P ^ e ≤ (V (some k) o j).val) ≤
      (E.P ^ e : ℕ) / (q (some k) : ℝ) := by
    intro j
    let f : (∀ i, aux_sym_8728 E.w.D (q i)) →+ ZMod (q (some k)) :=
      (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod (q (some k))) j).comp
        (Pi.evalAddMonoidHom (fun i => aux_sym_8728 E.w.D (q i)) (some k))
    have hf : Function.Surjective f := fun c => ⟨Pi.single (some k) (fun _ => c), by simp [f]⟩
    have hV' : AuxNs2909 (fun o i => V i o) := hV
    have hU : AuxNs2909 (f ∘ fun o i => V i o) := hV'.comp (aux_lem_30302 f hf)
    have hpr := aux_sym_1069.aux_eq_lem_2616 hU (fun a : ZMod (q (some k)) => q (some k) - E.P ^ e ≤ a.val)
    calc aux_sym_297 (fun o => q (some k) - E.P ^ e ≤ (V (some k) o j).val)
        = aux_sym_10343.aux_sym_297 (fun a : ZMod (q (some k)) => q (some k) - E.P ^ e ≤ a.val) := hpr
      _ ≤ (E.P ^ e : ℕ) / (q (some k) : ℝ) := by
        unfold aux_sym_10343.aux_sym_297
        rw [ZMod.card]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Nat.cast_le.mpr
        calc _ ≤ ((Finset.Ico (q (some k) - E.P ^ e) (q (some k))).image (fun n : ℕ => (n : ZMod (q (some k))))).card := by
              apply Finset.card_le_card
              intro a ha
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
              simp only [Finset.mem_image, Finset.mem_Ico]
              exact ⟨a.val, ⟨ha, ZMod.val_lt a⟩, ZMod.natCast_zmod_val a⟩
          _ ≤ (Finset.Ico (q (some k) - E.P ^ e) (q (some k))).card := Finset.card_image_le
          _ = q (some k) - (q (some k) - E.P ^ e) := Nat.card_Ico _ _
          _ ≤ E.P ^ e := by omega
  have h_step_25930 : 5 ≤ E.P := E.aux_sym_10850
  have h_step_5230 : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast (by omega : 0 < E.P)
  have hm : (0 : ℝ) < ((E.P ^ e : ℕ) : ℝ) := by positivity
  have h_step_20916 : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E.Υ)
  have h_step_28292 : ((E.P ^ e : ℕ) : ℝ) / (q (some k) : ℝ) = 1 / (E.Υ : ℝ) ^ 2 := by
    rw [hsome k]
    push_cast
    field_simp
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h1 : Fintype.card E.w.D < E.P ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast h1.le
    exact h2.trans (E.pow_le.trans hZT)
  have hW := E.aux_sym_7415.1.2
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have hβ : (1 : ℝ) ≤ E.g.β := (one_le_pow₀ (by linarith)).trans hW.2.2.1
  have hx : (100 : ℝ) ≤ E.g.β * E.sc.T := by nlinarith
  have h_step_9587 : E.g.β * E.sc.T ≤ E.sc.lo :=
    (le_self_pow₀ (by linarith) (by omega)).trans hW.2.2.2.1
  have h_step_2954 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.fld_1571
    simpa [AuxNs3964.Υ] using this
  have h_step_28230 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have h1 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by linarith) h_step_9587 2
    have h2 : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) := h1.trans h_step_2954
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have hτ : E.g.β⁻¹ ≤ E.sc.τ := E.aux_sym_7415.1.1.2
  calc aux_sym_297 (fun o => E.w.algHomDef_175 1 (E.aux_sym_10502 (V (some k)) (V none)) o ≠
               E.w.algHomDef_175 1 (V (some k)) o + E.w.algHomDef_175 1 (V none) o)
      ≤ aux_sym_297 (fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q (some k) - E.P ^ e ≤ (V (some k) o j).val) :=
        MeasureGaloisNs80.aux_le_lem_857 hsub
    _ ≤ ∑ j, aux_sym_297 (fun o => q (some k) - E.P ^ e ≤ (V (some k) o j).val) := hunion
    _ ≤ ∑ _j : E.w.D, ((E.P ^ e : ℕ) : ℝ) / (q (some k) : ℝ) := Finset.sum_le_sum fun j _ => h_step_40667 j
    _ = (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_step_28292]
        ring
    _ ≤ E.sc.T / (E.g.β * E.sc.T) ^ 4 := div_le_div₀ (by linarith) hD (by positivity) h_step_28230
    _ ≤ E.g.β⁻¹ / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hx3 : (8 : ℝ) ≤ (E.g.β * E.sc.T) ^ 3 := by
          have := le_self_pow₀ (by linarith : (1 : ℝ) ≤ E.g.β * E.sc.T) (by norm_num : (3 : ℕ) ≠ 0)
          linarith
        have : E.sc.T * 8 ≤ E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 := by
          have h_step_45916 : E.g.β ≠ 0 := by linarith
          have e1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 = E.sc.T * (E.g.β * E.sc.T) ^ 3 := by
            field_simp
          rw [e1]
          exact mul_le_mul_of_nonneg_left hx3 (by linarith)
        linarith
    _ ≤ E.sc.τ / 8 := by linarith

end aux_sym_10207.AuxNs3964.AuxNs3638

end

module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberFieldEq42
public import Proofs.ZMod.ZmodFinsetCardLe6

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs83
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_le_lem_19 (w : AuxNs1686 L) {κ : Type} [Fintype κ] [DecidableEq κ] {q q' q₂ : ℕ} [NeZero q]
    [NeZero q'] [NeZero q₂] (hq₂ : q₂ ≤ q) (X : aux_sym_1797 → aux_sym_8728 w.D q') (h_step_54834 : κ → aux_sym_1797 → aux_sym_8728 w.D q)
    (h_step_49720 : κ → aux_sym_1797 → aux_sym_8728 w.D q₂) (hU' : AuxNs2909 (aux_sym_352 X fun o k => h_step_49720 k o)) :
    aux_sym_297 (fun o => (fun k => w.auxDef_6287 1 (h_step_54834 k) (fun o' => -w.algHomDef_175 1 X o') o) ≠
             fun k j => (((w.auxDef_6287 1 (h_step_49720 k) (fun o' => -w.algHomDef_175 1 X o') o j).val : ℕ) : ZMod q)) ≤
      aux_sym_297 (fun o => ∃ k j, ((h_step_49720 k o j).val : ℕ) ≠ (h_step_54834 k o j).val) +
        Fintype.card κ * Fintype.card w.D * (q' : ℝ) / q₂ := by
  classical
  have hrep : ∀ (t : aux_sym_8728 w.D q') (j : w.D), (w.aux_decl_33 1).repr (-aux_sym_1850 (w.aux_decl_33 1) t) j = -((t j).val : ℤ) := by
    intro t j
    rw [map_neg, Finsupp.neg_apply, w.aux_eq_lem_7382]
  refine (AuxNs325.aux_le_lem_2945 (B := fun o => ∃ k j, ((h_step_49720 k o j).val : ℕ) ≠ (h_step_54834 k o j).val)
    (C := fun o => ∃ x ∈ (Finset.univ : Finset (κ × w.D)), (h_step_49720 x.1 o x.2).val < (X o x.2).val) ?_).trans ?_
  · intro o h1 h2 h
    apply h
    funext k j
    have e1 : (h_step_49720 k o j).val = (h_step_54834 k o j).val := by
      by_contra aux_sym_8036
      exact h1 ⟨k, j, aux_sym_8036⟩
    have e2 : (X o j).val ≤ (h_step_49720 k o j).val := by
      by_contra hlt
      exact h2 ⟨(k, j), Finset.mem_univ _, lt_of_not_ge hlt⟩
    simp only [AuxNs1686.auxDef_6287, AuxNs1686.algHomDef_175, auxDef_3892, zmodDef_268, Pi.add_apply, hrep]
    have hy : h_step_49720 k o j = (((h_step_49720 k o j).val : ℕ) : ZMod q₂) := (ZMod.natCast_zmod_val _).symm
    have hx : h_step_54834 k o j = (((h_step_49720 k o j).val : ℕ) : ZMod q) := by
      rw [e1, ZMod.natCast_zmod_val]
    have h3 : h_step_49720 k o j + (((-((X o j).val : ℤ)) : ℤ) : ZMod q₂) =
        (((h_step_49720 k o j).val - (X o j).val : ℕ) : ZMod q₂) := by
      rw [Nat.cast_sub e2]
      conv_lhs => rw [hy]
      push_cast
      ring
    rw [h3, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _)), hx,
      Nat.cast_sub e2]
    push_cast
    ring
  · gcongr
    refine (ZmodFinsetNs8.sum_le_lem_240 _ _).trans ?_
    have hp := aux_sym_3104.1 hU'
    have h_step_40667 : ∀ x : κ × w.D, aux_sym_297 (fun o => (h_step_49720 x.1 o x.2).val < (X o x.2).val) ≤ (q' : ℝ) / q₂ := by
      intro x
      have hE : AuxNs2909 fun o => h_step_49720 x.1 o x.2 :=
        ZmodFinsetNs8.aux_lem_25377 (((aux_iff_lem_1763 (E := fun k o => h_step_49720 k o)).1 hp.2.1).1 x.1) x.2
      have hI : Indep (fun o => h_step_49720 x.1 o x.2) (fun o => X o x.2) :=
        hp.2.2.symm.mono (fun o o' e => by simp only at e; rw [show h_step_49720 x.1 o = h_step_49720 x.1 o' from congrFun e x.1])
          (fun o o' e => by rw [e])
      have hb := AuxNs325.le_of_finset_card_lem_19 (E := fun o => h_step_49720 x.1 o x.2) (Z := fun o => X o x.2) hE hI
        (fun (u : ZMod q') (v : ZMod q₂) => v.val < u.val) (m := q') (fun o => by
          have hsub : (Finset.univ.filter fun v : ZMod q₂ => v.val < (X o x.2).val).card ≤
              (Finset.range (X o x.2).val).card := by
            refine Finset.card_le_card_of_injOn ZMod.val (fun v aux_sym_6589 => ?_) (fun v _ v' _ e => ZMod.val_injective _ e)
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at aux_sym_6589
            simpa using aux_sym_6589
          rw [Finset.card_range] at hsub
          have h4 : ((Finset.univ.filter fun v : ZMod q₂ => v.val < (X o x.2).val).card : ℝ) ≤ q' := by
            exact_mod_cast hsub.trans (ZMod.val_lt _).le
          convert h4)
      rwa [ZMod.card] at hb
    calc ∑ x ∈ (Finset.univ : Finset (κ × w.D)), aux_sym_297 (fun o => (h_step_49720 x.1 o x.2).val < (X o x.2).val)
        ≤ ∑ _x ∈ (Finset.univ : Finset (κ × w.D)), (q' : ℝ) / q₂ := Finset.sum_le_sum fun x _ => h_step_40667 x
      _ = Fintype.card κ * Fintype.card w.D * (q' : ℝ) / q₂ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
        push_cast
        ring

end aux_sym_10207.AuxNs205.MeasureGaloisNs83

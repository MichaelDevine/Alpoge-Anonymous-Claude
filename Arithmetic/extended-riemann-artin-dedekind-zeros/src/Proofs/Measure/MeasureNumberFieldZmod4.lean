module
public import Proofs.ZMod.ZmodFinset3

@[expose] public section

noncomputable section
open scoped NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

namespace MeasureNumberFieldNs3

def aux_sym_62 {M : ℕ} (M₀ : ℕ) (p : ZMod M × ZMod M₀) : ZMod M₀ :=
  if p.1.val < M₀ then (p.1.val : ZMod M₀) else p.2

def map {D : Type} {M : ℕ} (M₀ : ℕ) (p : aux_sym_8728 D M × aux_sym_8728 D M₀) : aux_sym_8728 D M₀ :=
  fun j => aux_sym_62 M₀ (p.1 j, p.2 j)

def auxDef_5259 {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) (c : ZMod M₀) :
    {p : ZMod M × ZMod M₀ // aux_sym_62 M₀ p = c} ≃ ZMod M where
  toFun p := if p.1.1.val < M₀ then (p.1.2.val : ZMod M) else p.1.1
  invFun z := if hz : z.val < M₀ then
      ⟨((c.val : ZMod M), (z.val : ZMod M₀)), by
        have hc : (c.val : ZMod M).val = c.val := ZMod.val_cast_of_lt ((ZMod.val_lt c).trans_le h)
        simp only [aux_sym_62, hc, ZMod.val_lt c, if_true, ZMod.natCast_zmod_val]⟩
    else ⟨(z, c), by simp only [aux_sym_62, hz, if_false]⟩
  left_inv p := by
    rcases p with ⟨⟨x, y⟩, hp⟩
    simp only [aux_sym_62] at hp
    by_cases hx : x.val < M₀
    · rw [if_pos hx] at hp
      have hy : (y.val : ZMod M).val = y.val := ZMod.val_cast_of_lt ((ZMod.val_lt y).trans_le h)
      have hcx : c.val = x.val := by rw [← hp, ZMod.val_cast_of_lt hx]
      simp only [hx, if_true, hy, ZMod.val_lt y, dif_pos, hcx, ZMod.natCast_zmod_val]
    · rw [if_neg hx] at hp
      simp only [hx, if_false, dif_neg, not_false_eq_true, hp]
  right_inv z := by
    by_cases hz : z.val < M₀
    · have hc : (c.val : ZMod M).val = c.val := ZMod.val_cast_of_lt ((ZMod.val_lt c).trans_le h)
      have hz' : ((z.val : ZMod M₀)).val = z.val := ZMod.val_cast_of_lt hz
      simp only [hz, dif_pos, hc, ZMod.val_lt c, if_true, hz', ZMod.natCast_zmod_val]
    · simp only [hz, dif_neg, not_false_eq_true, if_false]

def zmodDef_111 {D : Type} {M M₀ : ℕ} (c : aux_sym_8728 D M₀) :
    {p : aux_sym_8728 D M × aux_sym_8728 D M₀ // map M₀ p = c} ≃ ∀ j, {p : ZMod M × ZMod M₀ // aux_sym_62 M₀ p = c j} where
  toFun p j := ⟨(p.1.1 j, p.1.2 j), congrFun p.2 j⟩
  invFun f := ⟨(fun j => (f j).1.1, fun j => (f j).1.2), funext fun j => (f j).2⟩
  left_inv p := rfl
  right_inv f := rfl

theorem aux_lem_13538 {D : Type} [Fintype D] [DecidableEq D] {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) :
    AuxNs234 (map (D := D) (M := M) M₀) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (zmodDef_111 c), Fintype.card_pi,
    Finset.prod_congr rfl fun j _ => Fintype.card_congr (auxDef_5259 h (c j))]
  simp [Fintype.card_prod, Fintype.card_fun, ZMod.card, Finset.prod_const]

theorem zmod_finset_le_lem_25 {M M₀ : ℕ} [NeZero M] (h : M₀ ≤ M) :
    (Finset.univ.filter fun z : ZMod M => M₀ ≤ z.val).card = M - M₀ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  have h1 : (Finset.univ.filter fun z : Fin (n + 1) => (z : ℕ) < M₀).card = M₀ := by
    rw [Fin.card_filter_val_lt]
    omega
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 1))))
    (fun z : Fin (n + 1) => (z : ℕ) < M₀)
  simp only [Finset.card_univ, Fintype.card_fin, not_lt] at h2
  show (Finset.univ.filter fun z : Fin (n + 1) => M₀ ≤ (z : ℕ)).card = _
  omega

theorem zmod_finset_le_lem_19 {M M₀ : ℕ} [NeZero M] (h : M₀ ≤ M) [DecidablePred fun z : ZMod M => M₀ ≤ z.val] :
    (Finset.univ.filter fun z : ZMod M => M₀ ≤ z.val).card = M - M₀ := by
  convert zmod_finset_le_lem_25 h

end MeasureNumberFieldNs3

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

theorem card_le_lem_47 (b : Module.Basis D ℤ (𝓞 L)) {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) (X : aux_sym_1797 → aux_sym_8728 D M)
    (hX : AuxNs2909 X) :
    ∃ X' : aux_sym_1797 → aux_sym_8728 D M₀, AuxNs2909 X' ∧
      aux_sym_297 (fun o => aux_sym_1850 b (X o) ≠ aux_sym_1850 b (X' o)) ≤ (Fintype.card D : ℝ) * ((M : ℝ) - M₀) / M := by
  classical
  obtain ⟨Y, hY, hYX⟩ := aux_sym_4249.aux_sym_1256.aux_lem_9289 (aux_sym_8728 D M₀) hX.1
  have hP : AuxNs2909 (aux_sym_352 X Y) := aux_sym_4249.aux_sym_1256.aux_sym_3104.2 ⟨hX, hY, hYX.symm⟩
  have hU : AuxNs2909 (fun o => MeasureNumberFieldNs3.map M₀ (X o, Y o)) := AuxNs2909.comp hP (MeasureNumberFieldNs3.aux_lem_13538 h)
  refine ⟨fun o => MeasureNumberFieldNs3.map M₀ (X o, Y o), hU, ?_⟩
  have hsub : ∀ o, aux_sym_1850 b (X o) ≠ aux_sym_1850 b (MeasureNumberFieldNs3.map M₀ (X o, Y o)) → ∃ j ∈ (Finset.univ : Finset D),
      M₀ ≤ (X o j).val := by
    intro o aux_sym_8036
    by_contra aux_sym_3246
    push_neg at aux_sym_3246
    apply aux_sym_8036
    unfold aux_sym_9833.Field.aux_sym_1850
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := aux_sym_3246 j (Finset.mem_univ j)
    simp only [MeasureNumberFieldNs3.map, MeasureNumberFieldNs3.aux_sym_62, if_pos hj, ZMod.val_cast_of_lt hj]
  have h_step_40667 : ∀ j, aux_sym_297 (fun o => M₀ ≤ (X o j).val) = ((M : ℝ) - M₀) / M := by
    intro j
    have h_step_22776 : AuxNs2909 (fun o => X o j) :=
      AuxNs2909.comp hX (aux_lem_30302 (Pi.evalAddMonoidHom (fun _ : D => ZMod M) j) fun z => ⟨fun _ => z, rfl⟩)
    rw [aux_sym_4249.aux_sym_1256.AuxNs325.aux_eq_lem_7618 h_step_22776 (fun z : ZMod M => M₀ ≤ z.val), Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, ZMod.card]
    congr 1
    have hs : (∑ i : ZMod M, if M₀ ≤ i.val then (1 : ℝ) else 0) = (M : ℝ) - M₀ := by
      rw [Finset.sum_boole, MeasureNumberFieldNs3.zmod_finset_le_lem_19 h, Nat.cast_sub h]
    convert hs
  calc aux_sym_297 (fun o => aux_sym_1850 b (X o) ≠ aux_sym_1850 b (MeasureNumberFieldNs3.map M₀ (X o, Y o)))
      ≤ aux_sym_297 (fun o => ∃ j ∈ (Finset.univ : Finset D), M₀ ≤ (X o j).val) := aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 hsub
    _ ≤ ∑ j ∈ (Finset.univ : Finset D), aux_sym_297 (fun o => M₀ ≤ (X o j).val) := by
        unfold aux_sym_4249.aux_sym_1256.aux_sym_297
        have h_step_10179 : {ω : aux_sym_1797 | ∃ j ∈ (Finset.univ : Finset D), M₀ ≤ (X ω j).val} =
            ⋃ j ∈ (Finset.univ : Finset D), {ω | M₀ ≤ (X ω j).val} := by
          ext ω
          simp
        rw [h_step_10179]
        exact MeasureTheory.measureReal_biUnion_finset_le _ _
    _ = (Fintype.card D : ℝ) * ((M : ℝ) - M₀) / M := by
        simp only [h_step_40667, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end aux_sym_9833.Field.AuxNs305

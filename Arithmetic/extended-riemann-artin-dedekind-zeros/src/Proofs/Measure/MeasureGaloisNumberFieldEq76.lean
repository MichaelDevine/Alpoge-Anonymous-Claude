module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs151
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eq_of_zmod_lem_37 {a M N : ℕ} [NeZero a] [NeZero M] (hN : N = a * M) {z z' : ZMod a} {h h' : ZMod M}
    (he : ((z.val + a * h.val : ℕ) : ZMod N) = ((z'.val + a * h'.val : ℕ) : ZMod N)) : z = z' ∧ h = h' := by
  subst hN
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have bound : ∀ (y : ZMod a) (k : ZMod M), y.val + a * k.val < a * M := fun y k => by
    have hy := ZMod.val_lt y
    have hk := ZMod.val_lt k
    calc y.val + a * k.val < a + a * k.val := by omega
      _ = a * (k.val + 1) := by ring
      _ ≤ a * M := Nat.mul_le_mul_left _ hk
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (bound z h), Nat.mod_eq_of_lt (bound z' h')] at he
  have hz : z.val = z'.val := by
    have := congrArg (· % a) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt z),
      Nat.mod_eq_of_lt (ZMod.val_lt z')] at this
    exact this
  have hh : h.val = h'.val := by
    have := congrArg (· / a) he
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt z),
      Nat.div_eq_of_lt (ZMod.val_lt z'), zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ hz, ZMod.val_injective _ hh⟩

theorem zmod_eq_lem_172 (E : AuxNs3964 L) (r : ℕ) {q : ℕ} (Y : aux_sym_1797 → aux_sym_8728 E.w.D q) (o : aux_sym_1797) (j : E.w.D) :
    E.aux_sym_81 r Y o j = ((Y o j).val : ZMod (E.P ^ r)) := by
  show (((E.w.aux_decl_33 1).repr (aux_sym_1850 (E.w.aux_decl_33 1) (Y o)) j : ℤ) : ZMod (E.P ^ r)) = _
  rw [aux_eq_lem_9834]
  exact Int.cast_natCast _

theorem aux_lem_24174 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] (r e : ℕ)
    (X : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
    (H : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e)) (hr : r ≤ e)
    (hU : AuxNs2909 (fun ω => (X ω, Y ω, H ω, fun z => T z ω))) :
    AuxNs2909 (aux_sym_352 X fun ω => (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X ω, fun z => T z ω)) := by
  have hN : E.P ^ e * E.Υ ^ 4 = E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hr]
  have hdvd : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ hr
  let g : ZMod (E.P ^ e) →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let aux_sym_10916 : aux_sym_8728 E.w.D (E.P ^ e) →+ aux_sym_8728 E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have h_step_234 : Function.Surjective aux_sym_10916 := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f1 : aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × aux_sym_8728 E.w.D (E.P ^ e) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → aux_sym_8728 E.w.D (E.P ^ e)) →+ aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × aux_sym_8728 E.w.D (E.P ^ r) ×
      aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) × (ι → aux_sym_8728 E.w.D (E.P ^ e)) :=
    (AddMonoidHom.id _).prodMap (aux_sym_10916.prodMap (AddMonoidHom.id _))
  have hf1 : Function.Surjective f1 := by
    rintro ⟨x, y, h, t⟩
    obtain ⟨y', hy'⟩ := h_step_234 y
    exact ⟨(x, y', h, t), by simp [f1, hy']⟩
  have h1 := AuxNs2909.comp hU (aux_lem_30302 f1 hf1)
  let φ : aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × aux_sym_8728 E.w.D (E.P ^ r) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → aux_sym_8728 E.w.D (E.P ^ e)) → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) ×
      (aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 4) × (ι → aux_sym_8728 E.w.D (E.P ^ e))) := fun q =>
    (q.1, fun j => (((q.2.1 j).val + E.P ^ r * (q.2.2.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((q.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), q.2.2.2)
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, z, h, t⟩ ⟨x', z', h', t'⟩ he
      simp only [φ, Prod.mk.injEq] at he
      obtain ⟨rfl, hw, rfl⟩ := he
      have key : ∀ j, z j = z' j ∧ h j = h' j := fun j => by
        have hj := congrFun hw j
        exact eq_of_zmod_lem_37 hN (add_right_cancel hj)
      have hz : z = z' := funext fun j => (key j).1
      have hh : h = h' := funext fun j => (key j).2
      subst hz
      subst hh
      rfl
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card]
      rw [hN, mul_pow]
      ring
  have h2 := AuxNs2909.comp h1 (aux_lem_18682 (Equiv.ofBijective φ hφ))
  convert h2 using 1
  funext ω
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext j
  show (((E.aux_sym_81 r Y ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((X ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) =
    (((g (Y ω j)).val + E.P ^ r * (H ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((X ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
  rw [zmod_eq_lem_172]
  simp only [g, ZMod.castHom_apply, ZMod.cast_eq_val]

end aux_sym_10207.AuxNs3964.MeasureGaloisNs151

end

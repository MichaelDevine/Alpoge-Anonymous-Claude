module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
import Proofs.Measure.MeasureGaloisNumberFieldIff3
import Proofs.Measure.MeasureZmodFilterLe30
import Proofs.Measure.MeasureFinsetCard2
import Proofs.NumberField.NumberFieldFinrankLinearMapEq3
import Proofs.Ideal.IdealRingHomDistEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs52
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def zmodDef_141 (E : AuxNs3964 L) (r : ℕ) (a : ZMod (E.P ^ r)) (h : ZMod (E.auxDef_6353 r)) : ZMod E.top :=
  ((a.val + E.P ^ r * h.val : ℕ) : ZMod E.top)

theorem eq_of_zmod_lem_277 (E : AuxNs3964 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) [NeZero (E.P ^ r)]
    (a : ZMod (E.P ^ r)) (h : ZMod (E.auxDef_6353 r)) :
    (zmodDef_141 E r a h).val = a.val + E.P ^ r * h.val := by
  have htop : E.P ^ r * E.auxDef_6353 r = E.top := by
    simp only [AuxNs3964.auxDef_6353, AuxNs3964.top]; rw [← pow_add, Nat.add_sub_cancel' hr]
  have ha := ZMod.val_lt a
  have hh := ZMod.val_lt h
  have hlt : a.val + E.P ^ r * h.val < E.top := by
    rw [← htop]
    have : E.P ^ r * h.val + E.P ^ r ≤ E.P ^ r * E.auxDef_6353 r := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hh
    omega
  unfold zmodDef_141
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

theorem eq_of_zmod_lem_311 (E : AuxNs3964 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) [NeZero (E.P ^ r)]
    {a a' : ZMod (E.P ^ r)} {h h' : ZMod (E.auxDef_6353 r)} (he : zmodDef_141 E r a h = zmodDef_141 E r a' h') :
    a = a' ∧ h = h' := by
  have aux_sym_6589 := congrArg ZMod.val he
  rw [eq_of_zmod_lem_277 E hr, eq_of_zmod_lem_277 E hr] at aux_sym_6589
  have h_step_50477 : 0 < E.P ^ r := Nat.pos_of_ne_zero (NeZero.ne _)
  have ha := ZMod.val_lt a
  have ha' := ZMod.val_lt a'
  have h1 : a.val = a'.val := by
    have := congrArg (· % E.P ^ r) aux_sym_6589
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at this
    exact this
  have h2 : h.val = h'.val := by
    have := congrArg (· / E.P ^ r) aux_sym_6589
    simp only [Nat.add_mul_div_left _ _ h_step_50477, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt ha', zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem zmod_eq_lem_13 (E : AuxNs3964 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) [NeZero (E.P ^ r)]
    (z : ZMod E.top) : ∃ p : ZMod (E.P ^ r) × ZMod (E.auxDef_6353 r), zmodDef_141 E r p.1 p.2 = z := by
  have htop : E.P ^ r * E.auxDef_6353 r = E.top := by
    simp only [AuxNs3964.auxDef_6353, AuxNs3964.top]; rw [← pow_add, Nat.add_sub_cancel' hr]
  have h_step_50477 : 0 < E.P ^ r := Nat.pos_of_ne_zero (NeZero.ne _)
  have hz := ZMod.val_lt z
  have aux_sym_2075 : z.val / E.P ^ r < E.auxDef_6353 r := by
    rw [Nat.div_lt_iff_lt_mul h_step_50477, mul_comm, htop]; exact hz
  refine ⟨(((z.val % E.P ^ r : ℕ) : ZMod (E.P ^ r)), ((z.val / E.P ^ r : ℕ) : ZMod (E.auxDef_6353 r))), ?_⟩
  apply ZMod.val_injective
  rw [eq_of_zmod_lem_277 E hr, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_eq_of_lt aux_sym_2075,
    Nat.mod_add_div]

theorem aux_lem_20165 (E : AuxNs3964 L) {ν : Type} [Fintype ν] [DecidableEq ν] (r : ℕ) (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Ê : ν → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r)) {Γ : Type} [Fintype Γ] (V : aux_sym_1797 → Γ)
    (h : AuxNs2909 (fun ω => ((fun i => Ê i ω), V ω))) :
    ∃ aux_sym_2741 : ν → aux_sym_1797 → aux_sym_8728 E.w.D E.top, AuxNs2909 (fun ω => ((fun i => aux_sym_2741 i ω), V ω)) ∧ ∀ i, E.aux_sym_81 r (aux_sym_2741 i) = Ê i := by
  classical
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  set aux_sym_10993 : aux_sym_1797 → (ν → aux_sym_8728 E.w.D (E.P ^ r)) × Γ := fun ω => ((fun i => Ê i ω), V ω) with h_step_22719
  obtain ⟨H, hH, hind⟩ := AuxNs205.aux_exists_lem_103 (fun _ : Unit => aux_sym_10993) (fun _ => h.1)
    (ν × E.w.D → ZMod (E.auxDef_6353 r))
  have h_step_5858 : aux_sym_4249.aux_sym_1256.Indep aux_sym_10993 H := aux_sym_4249.aux_sym_1256.Indep.mono hind (fun ω ω' e => congrFun e ()) (AuxNs1721.aux_lem_22342 H)
  have hU := AuxNs1721.aux_lem_10183 h hH h_step_5858
  have hbij : Function.Bijective (fun p : ((ν → aux_sym_8728 E.w.D (E.P ^ r)) × Γ) × (ν × E.w.D → ZMod (E.auxDef_6353 r)) =>
      (((fun i j => zmodDef_141 E r (p.1.1 i j) (p.2 (i, j))) : ν → aux_sym_8728 E.w.D E.top), p.1.2)) := by
    constructor
    · rintro ⟨⟨a, v⟩, k⟩ ⟨⟨a', v'⟩, k'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨he1, rfl⟩ := he
      have hij : ∀ i j, a i j = a' i j ∧ k (i, j) = k' (i, j) := fun i j =>
        eq_of_zmod_lem_311 E hr (congrFun (congrFun he1 i) j)
      exact Prod.ext (Prod.ext (funext fun i => funext fun j => (hij i j).1) rfl)
        (funext fun p => (hij p.1 p.2).2)
    · rintro ⟨x, v⟩
      refine ⟨⟨⟨fun i j => (zmod_eq_lem_13 E hr (x i j)).choose.1, v⟩,
        fun p => (zmod_eq_lem_13 E hr (x p.1 p.2)).choose.2⟩, ?_⟩
      simp only [Prod.mk.injEq, and_true]
      funext i j
      exact (zmod_eq_lem_13 E hr (x i j)).choose_spec
  refine ⟨fun i ω j => zmodDef_141 E r (Ê i ω j) (H ω (i, j)), ?_, fun i => ?_⟩
  · exact aux_sym_1069.aux_lem_17925 hU (Equiv.ofBijective _ hbij)
  · funext ω j
    have key : E.aux_sym_81 r (fun ω j => zmodDef_141 E r (Ê i ω j) (H ω (i, j))) ω j =
        (((zmodDef_141 E r (Ê i ω j) (H ω (i, j))).val : ℤ) : ZMod (E.P ^ r)) := by
      simp only [AuxNs3964.aux_sym_81, zmodDef_268, AuxNs305.AuxNs1686.algHomDef_175, aux_eq_lem_9834]
    rw [key, eq_of_zmod_lem_277 E hr, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero, ZMod.natCast_zmod_val]

end aux_sym_10207.AuxNs3964.MeasureGaloisNs52

end

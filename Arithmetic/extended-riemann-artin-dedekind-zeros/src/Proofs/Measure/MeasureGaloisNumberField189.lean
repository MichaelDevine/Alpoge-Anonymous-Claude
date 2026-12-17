module
public import Proofs.Measure.MeasureGaloisNumberFieldEq17
public import Proofs.Measure.MeasureGaloisNumberFieldLe202

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2255.MeasureGaloisNs227
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section h_step_43333

variable {E : AuxNs3964 L}

def aux_sym_4692 (F : E.AuxNs6642) (i : Option (Fin F.M)) : ℕ := i.elim F.q fun _ => F.q₁

instance h_step_47193 (F : E.AuxNs6642) (i : Option (Fin F.M)) : NeZero (aux_sym_4692 F i) := by
  cases i with
  | none => exact F.hq
  | some _ => exact F.hq₁

def aux_sym_1535 (F : E.AuxNs6642) : ∀ i : Option (Fin F.M), aux_sym_1797 → aux_sym_8728 E.w.D (aux_sym_4692 F i)
  | none => F.X
  | some k => F.aux_sym_2741 k

theorem aux_lem_21088 (F : E.AuxNs6642) :
    AuxNs2909 F.X ∧ E.auxDef_4480 F.aux_sym_2741 ∧ (∀ k, AuxNs2909 (E.aux_sym_10502 F.X (F.aux_sym_2741 k))) ∧ E.auxDef_4480 (aux_sym_1535 F) := by
  have hU := F.aux_sym_4795
  obtain ⟨hX, hXs, -⟩ := (aux_sym_4249.aux_sym_1256.aux_sym_3104 (E := F.X) (E' := fun ω k => F.aux_sym_2741 k ω)).1 hU
  refine ⟨hX, hXs, fun k => ?_, ?_⟩
  · let e : (aux_sym_8728 E.w.D F.q × (Fin F.M → aux_sym_8728 E.w.D F.q₁)) ≃ (aux_sym_8728 E.w.D F.q × (Fin F.M → aux_sym_8728 E.w.D F.q₁)) :=
      { toFun := fun p => (fun j => p.1 j + (((p.2 k j).val : ℕ) : ZMod F.q), p.2)
        invFun := fun p => (fun j => p.1 j - (((p.2 k j).val : ℕ) : ZMod F.q), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    have h := aux_sym_1069.aux_lem_17925 hU e
    exact ((aux_sym_4249.aux_sym_1256.aux_sym_3104 (E := E.aux_sym_10502 F.X (F.aux_sym_2741 k)) (E' := fun ω k => F.aux_sym_2741 k ω)).1 h).1
  · let e : (aux_sym_8728 E.w.D F.q × (Fin F.M → aux_sym_8728 E.w.D F.q₁)) ≃ (∀ i : Option (Fin F.M), aux_sym_8728 E.w.D (aux_sym_4692 F i)) :=
      { toFun := fun p i => Option.rec (motive := fun i => aux_sym_8728 E.w.D (aux_sym_4692 F i)) p.1 (fun k => p.2 k) i
        invFun := fun f => (f none, fun k => f (some k))
        left_inv := fun p => rfl
        right_inv := fun f => by funext i; cases i <;> rfl }
    have h := aux_sym_1069.aux_lem_17925 hU e
    have h_step_55675 : (fun o i => aux_sym_1535 F i o) = fun ω => e (F.X ω, fun k => F.aux_sym_2741 k ω) := by
      funext o i
      cases i <;> rfl
    show AuxNs2909 (fun o i => aux_sym_1535 F i o)
    rw [h_step_55675]
    exact h

end h_step_43333

theorem aux_eq_lem_10890 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, ∀ j, aux_sym_2804 (F.aux_sym_3549 j) = F.aux_decl_458 := by
  obtain ⟨aux_sym_10146, h3⟩ := aux_sym_10207.AuxNs3964.AuxNs2255.MeasureGaloisNs200.aux_le_lem_1443 (L := L)
  refine ⟨aux_sym_10146, fun E hE F j => ?_⟩
  have h_step_34073 : E.AuxNs2627 F.m F.c F.q := (h3 E hE F).1 F.c (by simp) F.q (by simp)
  have aux_sym_939 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m F.c := ⟨h_step_34073.1, h_step_34073.2.1, E.g, E.aux_sym_7415, E.fld_2971, h_step_34073.2.2.2.1⟩
  obtain ⟨hX, -, h_step_22776, -⟩ := aux_lem_21088 F
  obtain ⟨g, hg⟩ := aux_sym_4249.aux_sym_1256.AuxNs2909.conj hX (h_step_22776 j)
  unfold AuxNs6642.aux_sym_3549 AuxNs6642.aux_decl_458
  rw [← hg, ← (E.ℛ.eqv aux_sym_939 h_step_34073.2.2.2.2) g F.X hX]
  have h := AuxStruct53.aux_eq_lem_13580 (A := E.w.W) g (E.ℛ.aux_sym_3555 F.c F.q F.X) (E.ℛ.aux_sym_3555 F.c F.q F.X)
  rw [aux_sym_10020.aux_sym_2604, aux_sym_10020.aux_sym_2604, ← AuxStruct53.aux_eq_lem_22] at h
  exact (pow_left_inj₀ (aux_sym_10020.aux_sym_6881 _) (aux_sym_10020.aux_sym_6881 _) two_ne_zero).1 h

end aux_sym_10207.AuxNs3964.AuxNs2255.MeasureGaloisNs227

end

module

public import Proofs.Measure.MeasureGaloisNumberField121
public import Proofs.Measure.MeasureGaloisNumberFieldLe244
public import Proofs.Measure.MeasureGaloisNumberField224
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureLinIndepZmodEq2
public import Proofs.Measure.MeasurableMeasureFinsetLe2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs4336.AuxNs3976
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_17552 {E : AuxNs3964 L} (F : E.AuxNs1635) :
    AuxNs2909 fun ω => ((fun j : Fin F.S.r => F.X.U ω j), fun j : Fin F.S.r => aux_sym_9732 F j ω) := by
  have h := F.X.aux_lem_18355 F.S.r le_rfl
  let e : ((i : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → aux_sym_8728 E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → aux_sym_8728 E.w.D F.S.aux_sym_3030) ≃
      ((Fin F.S.r → aux_sym_8728 E.w.D F.S.aux_sym_3030) × ((j : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N j))) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → aux_sym_8728 E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => ((p.2.2, fun j => p.1 j - aux_sym_141.AuxNs5544.zmodDef_91 (F.S.N j) (p.2.2 j)), p.2.1)
      invFun := fun q => (fun j => q.1.2 j + aux_sym_141.AuxNs5544.zmodDef_91 (F.S.N j) (q.1.1 j), q.2, q.1.1)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨⟨a, b⟩, d⟩ := q
        simp }
  have h2 : AuxNs2909 (aux_sym_352 (fun ω => ((fun j : Fin F.S.r => F.X.U ω j), fun j : Fin F.S.r => aux_sym_9732 F j ω))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    aux_sym_1069.aux_lem_17925 h e
  exact AuxNs2909.aux_decl_90 h2

theorem aux_lem_12598 {E : AuxNs3964 L} (F : E.AuxNs1635) (j : ℕ) : E.P ^ F.r ∣ F.S.N j := by
  rw [← F.aux_sym_5281, ← F.r_eq]
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_right dvd_rfl _) _

theorem zmod_eq_lem_204 {E : AuxNs3964 L} (F : E.AuxNs1635) (j : Fin F.S.r) (ω : aux_sym_1797) :
    E.aux_sym_81 F.r (F.X.X' j) ω = (fun c => (((aux_sym_9732 F j ω c).val : ℕ) : ZMod (E.P ^ F.r))) +
      E.aux_sym_81 F.r (fun ω => F.X.U ω j) ω := by
  have d := aux_lem_12598 F j
  funext c
  rw [Pi.add_apply, AuxNs1393.zmod_eq_lem_172, AuxNs1393.zmod_eq_lem_172, AuxNs1393.zmod_eq_lem_101 d,
    AuxNs1393.zmod_eq_lem_101 d]
  simp only [aux_sym_9732, aux_sym_141.AuxNs5544.zmodDef_91, Pi.sub_apply, map_sub, map_natCast, sub_add_cancel]

theorem aux_sym_1041 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs1635,
    ∃ Ê : Fin F.S.r → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ F.r),
      AuxNs2909 (fun ω => ((fun j => Ê j ω), fun j : Fin F.S.r => aux_sym_9732 F j ω)) ∧
        ∀ j, aux_sym_297 (fun ω => Ê j ω ≠ E.aux_sym_81 F.r (F.X.X' j) ω) ≤ E.sc.τ / 8 := by
  obtain ⟨c, hc⟩ := AuxNs3964.aux_le_lem_5675 (L := L)
  refine ⟨c, fun E hE F => ?_⟩
  have hY : (1 : ℝ) ≤ E.sc.Y := by
    obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := E.sc.ω.aux_sym_7409
      rw [h, Finset.sum_empty] at this
      norm_num at this
    have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast E.sc.ω.aux_sym_9979 P hP
    linarith [(E.sc.aux_sym_7862 P hP).2]
  have hq : ∀ _ : Fin F.S.r, E.P ^ F.r * E.Υ ^ 2 ≤ F.S.aux_sym_3030 := by
    intro _
    have h1 : (1 : ℝ) ≤ E.sc.Y ^ F.m' := one_le_pow₀ hY
    have h0 : (0 : ℝ) ≤ (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by positivity
    have h2 := F.aux_sym_9825
    have h3 : ((E.P ^ F.r * E.Υ ^ 2 : ℕ) : ℝ) ≤ F.S.aux_sym_3030 := by
      push_cast
      nlinarith
    exact_mod_cast h3
  obtain ⟨Û, h_step_24487, hpr⟩ := hc E hE (ι := Fin F.S.r) (Γ := (j : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N j)) F.r
    (fun _ => F.S.aux_sym_3030) (fun j ω => F.X.U ω j) (fun ω j => aux_sym_9732 F j ω) (aux_lem_17552 F) hq
  let κ : ((j : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N j)) → Fin F.S.r → aux_sym_8728 E.w.D (E.P ^ F.r) :=
    fun z j c => (((z j c).val : ℕ) : ZMod (E.P ^ F.r))
  refine ⟨fun j ω => Û j ω + κ (fun i => aux_sym_9732 F i ω) j, ?_, fun j => ?_⟩
  · exact AuxNs2909.aux_lem_5600 h_step_24487 κ
  · refine (AuxNs325.aux_le_lem_3747 fun ω hω => ?_).trans ((hpr j).trans ?_)
    · intro h
      apply hω
      rw [zmod_eq_lem_204, ← h]
      exact add_comm _ _
    · linarith [E.sc.aux_sym_3445]

end aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs4336.AuxNs3976

end

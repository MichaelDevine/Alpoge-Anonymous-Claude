module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Galois.GaloisNumberFieldNnrealEq3
public import Proofs.Measure.MeasureGaloisNumberFieldIff3
public import Proofs.Measure.MeasureLinIndepZmodEq2
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace aux_sym_10207.AuxNs3964.AuxNs1747.MeasureGaloisNs204
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_eq_lem_172 (E : AuxNs3964 L) (r : ℕ) {q : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (o : aux_sym_1797) (j : E.w.D) :
    E.aux_sym_81 r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [AuxNs3964.aux_sym_81, zmodDef_268, AuxNs305.AuxNs1686.algHomDef_175, aux_eq_lem_9834]

theorem aux_lem_5862 (E : AuxNs3964 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : aux_sym_1797 → aux_sym_8728 E.w.D E.top) (H : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)) (h : AuxNs2909 (aux_sym_352 Y H)) :
    AuxNs2909 (aux_sym_352 (E.aux_sym_81 r Y) H) := by
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ hr
  let g : ZMod E.top →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let aux_sym_10916 : aux_sym_8728 E.w.D E.top →+ aux_sym_8728 E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have h_step_234 : Function.Surjective aux_sym_10916 := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : aux_sym_8728 E.w.D E.top × aux_sym_8728 E.w.D (E.auxDef_6353 r) →+ aux_sym_8728 E.w.D (E.P ^ r) × aux_sym_8728 E.w.D (E.auxDef_6353 r) :=
    aux_sym_10916.prodMap (AddMonoidHom.id _)
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨x, hx⟩ := h_step_234 y
    exact ⟨(x, v), by simp [f, hx]⟩
  have hu := AuxNs2909.comp h (aux_lem_30302 f hf)
  convert hu using 1
  funext o
  refine Prod.ext ?_ rfl
  funext j
  show E.aux_sym_81 r Y o j = ZMod.cast (Y o j)
  rw [zmod_eq_lem_172, ZMod.cast_eq_val, Int.cast_natCast]

theorem aux_lem_31301 (E : AuxNs3964 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : aux_sym_1797 → aux_sym_8728 E.w.D E.top) (H : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)) (h : AuxNs2909 (aux_sym_352 Y H)) :
    AuxNs2909 (E.aux_decl_914 r Y H) := by
  have hp := aux_lem_5862 E r hr Y H h
  have key : ∀ (N : ℕ) [NeZero N], E.P ^ r * E.auxDef_6353 r = N →
      AuxNs2909 (fun o (j : E.w.D) => ((((E.aux_sym_81 r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N)) := by
    intro N _ hN
    subst hN
    exact (AuxNs205.aux_decl_914 (E.aux_sym_81 r Y) H hp).1
  exact key E.top (by simp only [AuxNs3964.auxDef_6353, AuxNs3964.top]; rw [← pow_add, Nat.add_sub_cancel' hr])

theorem aux_le_lem_10484 (E : AuxNs3964 L) {m r : ℕ} (hs : E.AuxNs421 m r E.top) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have hP : 1 < E.P := lt_of_lt_of_le (by norm_num) E.aux_sym_10850
  have h_step_2954 : 0 < E.Υ ^ 2 := pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2
  have h1 : E.P ^ r ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := le_trans (Nat.le_mul_of_pos_right _ h_step_2954) hs.2.1
  exact (Nat.pow_le_pow_iff_right hP).mp h1

theorem aux_eq_lem_6582 (E : AuxNs3964 L) (r : ℕ) (g : auxDef_4947) (X : aux_sym_1797 → aux_sym_8728 E.w.D E.top)
    (H : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)) : E.aux_decl_914 r (aux_decl_574 g X) (aux_decl_574 g H) = aux_decl_574 g (E.aux_decl_914 r X H) := by
  funext o j
  simp only [AuxNs3964.aux_decl_914, zmod_eq_lem_172, aux_decl_574, Function.comp]

end aux_sym_10207.AuxNs3964.AuxNs1747.MeasureGaloisNs204

namespace aux_sym_10207.AuxNs3964.AuxNs1747
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_le_lem_46 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r : ℕ) (δ : ℝ) (a : aux_sym_4209 L), E.AuxNs2627 m a E.top →
      ∀ (X₀ : aux_sym_1797 → aux_sym_8728 E.w.D E.top) (H₀ : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)), AuxNs2909 (fun ω => (X₀ ω, H₀ ω)) →
        dist (E.aux_sym_74 a E.top X₀) (E.aux_sym_74 a E.top (E.aux_decl_914 r X₀ H₀)) ≤ δ → E.distDef_7 m r δ a := by
  refine ⟨0, ?_⟩
  intro E _ m r δ a h_step_34073 X₀ H₀ hU₀ hd hs X H hU
  have hr := MeasureGaloisNs204.aux_le_lem_10484 E hs
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  obtain ⟨g, rfl, rfl⟩ := AuxNs2909.aux_lem_2523 (E₀ := X₀) (h_step_21666 := H₀) (E := X) (E' := H) hU₀ hU
  have aux_sym_7163 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a := ⟨h_step_34073.1, h_step_34073.2.1, E.g, E.aux_sym_7415, E.fld_2971, h_step_34073.2.2.2.1⟩
  have heqv := E.ℛ.eqv aux_sym_7163 h_step_34073.2.2.2.2
  have h_step_36059 : AuxNs2909 X₀ := AuxNs2909.aux_decl_90 hU₀
  have hR₀ : AuxNs2909 (E.aux_decl_914 r X₀ H₀) := MeasureGaloisNs204.aux_lem_31301 E r hr X₀ H₀ hU₀
  rw [MeasureGaloisNs204.aux_eq_lem_6582]
  simp only [AuxNs3964.aux_sym_74] at hd ⊢
  rw [← heqv g X₀ h_step_36059, ← heqv g _ hR₀, E.S.aux_lem_5077, E.S.aux_lem_5077, _root_.dist_smul]
  exact hd

end aux_sym_10207.AuxNs3964.AuxNs1747

end

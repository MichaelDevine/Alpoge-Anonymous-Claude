module
public import Proofs.Measure.MeasureGaloisNumberField26
public import Proofs.Measure.MeasureExists

@[expose] public section

noncomputable section
open MeasureTheory
namespace aux_sym_10207.AuxNs3964.MeasureFinsetNs
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_9833 aux_sym_9833.Field

theorem aux_exists_lem_490 {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q q' : ι → ℕ}
    [∀ z, NeZero (q z)] [∀ z, NeZero (q' z)] (Θ : ι → Type) [∀ z, Fintype (Θ z)] [∀ z, Nonempty (Θ z)]
    (f : ∀ z, aux_sym_8728 D (q z) → Θ z → aux_sym_8728 D (q' z))
    (hf : ∀ z (X : aux_sym_1797 → aux_sym_8728 D (q z)) (W : aux_sym_1797 → Θ z) {Γ : Type} [Fintype Γ] (V : aux_sym_1797 → Γ),
      AuxNs2909 (aux_sym_352 (aux_sym_352 X W) V) → AuxNs2909 (aux_sym_352 (fun o => f z (X o) (W o)) V))
    (X : ∀ z, aux_sym_1797 → aux_sym_8728 D (q z)) (hX : AuxNs2909 (fun o z => X z o)) :
    ∃ W : ∀ z, aux_sym_1797 → Θ z, AuxNs2909 (fun o z => (X z o, W z o)) ∧ AuxNs2909 (fun o z => f z (X z o) (W z o)) := by
  classical
  obtain ⟨aux_sym_7879, h_step_40416⟩ := AuxNs1842.aux_exists_lem_9 (Θ := ∀ z, Θ z) (fun o z => X z o) hX
  let e : (∀ z, aux_sym_8728 D (q z)) × (∀ z, Θ z) ≃ ∀ z, aux_sym_8728 D (q z) × Θ z :=
    { toFun := fun p z => (p.1 z, p.2 z)
      invFun := fun p => (fun z => (p z).1, fun z => (p z).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_step_16836 : AuxNs2909 (fun o z => (X z o, aux_sym_7879 o z)) := aux_lem_17925 h_step_40416 e
  refine ⟨fun z o => aux_sym_7879 o z, h_step_16836, ?_⟩
  have hE : ∀ z, AuxNs2909 (fun o => (X z o, aux_sym_7879 o z)) := (aux_iff_lem_1763.mp h_step_16836).1
  have h_step_43223 : ∀ z, AuxNs234 (fun p : aux_sym_8728 D (q z) × Θ z => f z p.1 p.2) := by
    intro z c
    have h1 : AuxNs2909 (aux_sym_352 (aux_sym_352 (X z) (fun o => aux_sym_7879 o z)) (fun _ : aux_sym_1797 => ())) :=
      aux_lem_17925 (hE z) (Equiv.prodPUnit _).symm
    have h2 := aux_sym_9113 (hf z (X z) (fun o => aux_sym_7879 o z) (fun _ : aux_sym_1797 => ()) h1)
    have h3 := h2.2 c
    have h4 := aux_eq_lem_2616 (hE z) (fun p => f z p.1 p.2 = c)
    have h5 : aux_sym_10343.aux_sym_297 (fun p : aux_sym_8728 D (q z) × Θ z => f z p.1 p.2 = c) =
        1 / Fintype.card (aux_sym_8728 D (q' z)) := h4.symm.trans h3
    simp only [aux_sym_10343.aux_sym_297] at h5
    have hΓ : (0 : ℝ) < Fintype.card (aux_sym_8728 D (q z) × Θ z) := by exact_mod_cast Fintype.card_pos
    have hΔ : (0 : ℝ) < Fintype.card (aux_sym_8728 D (q' z)) := by exact_mod_cast Fintype.card_pos
    rw [div_eq_div_iff hΓ.ne' hΔ.ne', one_mul] at h5
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have aux_sym_10106 : ((Finset.univ.filter fun p : aux_sym_8728 D (q z) × Θ z => f z p.1 p.2 = c).card : ℝ) *
        Fintype.card (aux_sym_8728 D (q' z)) = Fintype.card (aux_sym_8728 D (q z) × Θ z) := by
      convert h5 using 4
      ext p
      simp only [Finset.mem_filter]
    exact_mod_cast aux_sym_10106
  have hG : AuxNs234 (fun p : (∀ z, aux_sym_8728 D (q z) × Θ z) => fun z => f z (p z).1 (p z).2) := by
    intro c
    have e2 : {p : ∀ z, aux_sym_8728 D (q z) × Θ z // (fun z => f z (p z).1 (p z).2) = c} ≃
        ∀ z, {b : aux_sym_8728 D (q z) × Θ z // f z b.1 b.2 = c z} :=
      (Equiv.subtypeEquivRight (fun p => funext_iff)).trans
        (Equiv.subtypePiEquivPi (β := fun z => aux_sym_8728 D (q z) × Θ z) (p := fun z b => f z b.1 b.2 = c z))
    rw [Nat.card_congr e2, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun z _ => h_step_43223 z (c z)
  exact AuxNs2909.comp h_step_16836 hG

end aux_sym_10207.AuxNs3964.MeasureFinsetNs

end

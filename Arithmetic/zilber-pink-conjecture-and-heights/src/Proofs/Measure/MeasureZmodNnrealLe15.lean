module

public import Proofs.Integration.IntegralZmodPrime3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

theorem zmod_option_le_lem {σ Γ : Type} [Fintype σ] [DecidableEq σ] {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) {N m : ℕ} [NeZero N]
    [NeZero m] (hm : m ≤ N) {X : aux_sym_1797 → ZMod N} (hX : AuxNs2909 X) (hXZ : Indep X Z) {V : σ → aux_sym_1797 → ℤ}
    (hV : ∀ β, auxDef_10189 (V β) Z) {E : σ → aux_sym_1797 → ZMod m} (hE : AuxNs2909 (fun ω β => E β ω)) :
    ∃ E' : Option σ → aux_sym_1797 → ZMod m, AuxNs2909 (fun ω α => E' α ω) ∧
      (∀ β, aux_sym_297 (fun ω => E' (some β) ω ≠ aux_sym_4713 m (V β) ω) ≤ aux_sym_297 (fun ω => E β ω ≠ aux_sym_4713 m (V β) ω)) ∧
      aux_sym_297 (fun ω => E' none ω ≠ aux_sym_4713 m (aux_sym_1850 X) ω) ≤ m / N := by
  classical
  set aux_sym_9612 : aux_sym_1797 → (σ → ZMod m) := fun ω β => E β ω with h_step_31211
  obtain ⟨I, h_step_42346, hXI⟩ := aux_sym_1069.finset_exists_lem_9 aux_sym_5944 hX.1
  have hci : AuxNs6388 Z aux_sym_9612 Z := by
    refine ⟨aux_sym_5944, hE.1, aux_sym_5944, fun c z e => ?_⟩
    by_cases hce : c = e
    · subst hce
      have h1 : aux_sym_297 (fun ω => Z ω = c ∧ aux_sym_9612 ω = z ∧ Z ω = c) = aux_sym_297 (fun ω => aux_sym_9612 ω = z ∧ Z ω = c) :=
        aux_sym_1069.aux_eq_lem_4678 fun ω => ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2⟩⟩
      have h2 : aux_sym_297 (fun ω => Z ω = c ∧ Z ω = c) = aux_sym_297 (fun ω => Z ω = c) :=
        aux_sym_1069.aux_eq_lem_4678 fun ω => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
      rw [h1, h2, mul_comm]
    · have h1 : aux_sym_297 (fun ω => Z ω = c ∧ aux_sym_9612 ω = z ∧ Z ω = e) = 0 :=
        aux_sym_1069.aux_eq_zero_lem_86 fun ω h => hce (h.1.symm.trans h.2.2)
      have h2 : aux_sym_297 (fun ω => Z ω = c ∧ Z ω = e) = 0 :=
        aux_sym_1069.aux_eq_zero_lem_86 fun ω h => hce (h.1.symm.trans h.2)
      rw [h1, h2, zero_mul, zero_mul]
  obtain ⟨g, I₁, hd, h_step_25692, h_step_5022⟩ := hci.aux_lem_28708 (fun _ _ h => h) h_step_42346
  set E₁ : aux_sym_1797 → (σ → ZMod m) := aux_decl_574 g aux_sym_9612 with h_step_20940
  have hT : Indep (aux_sym_9859 I₁) (aux_sym_352 X Z) :=
    of_finset_lem_76 (aux_sym_1069.of_finset_lem_354 I₁)
      (by simpa using aux_sym_1069.aux_lem_1273 hXI h_step_42346) hd.symm
  have h_step_1663 : Indep X (aux_sym_352 (aux_sym_9859 I₁) Z) := (Indep.aux_lem_58 hT hXZ).2
  have h_step_13466 : Indep X E₁ :=
    h_step_1663.mono (aux_sym_1069.aux_lem_22342 X) fun ω ω' h => h_step_5022 ω ω' (by
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩)
  have h_step_27798 : AuxNs2909 E₁ := hE.aux_decl_574 g
  have hgV : ∀ β, aux_decl_574 g (V β) = V β := fun β => funext fun ω =>
    hV β _ _ (congrFun h_step_25692 ω)
  obtain ⟨aux_sym_2678, Q, h_step_4984, h_step_56054, hsplit⟩ := aux_lem_18055 hm hX h_step_13466
  have h_step_55244 : AuxNs2909 aux_sym_2678 := aux_sym_1069.aux_sym_9113 h_step_4984
  have h_step_55798 : Indep aux_sym_2678 E₁ := h_step_56054.mono (aux_sym_1069.aux_sym_10186 aux_sym_2678 Q) (aux_sym_1069.aux_lem_22342 E₁)
  have h_step_16059 : AuxNs2909 (aux_sym_352 aux_sym_2678 E₁) := aux_sym_3104.2 ⟨h_step_55244, h_step_27798, h_step_55798⟩
  refine ⟨fun α ω => Option.elim α (aux_sym_2678 ω) (fun β => E₁ ω β), ?_, fun β => ?_, ?_⟩
  · have h := aux_sym_1069.aux_lem_17925 h_step_16059 (Equiv.piOptionEquivProd (β := fun _ => ZMod m)).symm
    convert h using 2 with ω
    funext α
    cases α <;> rfl
  ·
    have hloc : Loc (fun ω => E β ω ≠ aux_sym_4713 m (V β) ω) :=
      (Loc.aux_sym_352 (hE.1.comp fun t => t β) (aux_sym_5944.aux_decl_1006 (hV β))).comp fun p : ZMod m × ℤ => p.1 ≠ (p.2 : ZMod m)
    have : (fun ω => (Option.elim (some β) (aux_sym_2678 ω) fun β => E₁ ω β) ≠ aux_sym_4713 m (V β) ω) =
        aux_decl_574 g (fun ω => E β ω ≠ aux_sym_4713 m (V β) ω) := by
      funext ω
      simp only [Option.elim_some, h_step_20940, aux_decl_574, Function.comp_apply, aux_sym_4713, h_step_31211]
      rw [show V β (g.1.symm ω) = V β ω from congrFun (hgV β) ω]
    rw [this, aux_eq_lem_7317 g hloc]
  ·
    refine le_trans (MeasureTheory.measureReal_mono fun ω (hω : aux_sym_2678 ω ≠ aux_sym_4713 m (aux_sym_1850 X) ω) => ?_) hsplit
    intro h
    apply hω
    simp only [aux_sym_4713, aux_sym_1850] at h ⊢
    rw [h]
    push_cast
    simp

end aux_sym_9833

module
public import Proofs.ZMod.RingHomZmodSum
public import Proofs.Measure.MeasureZmodNnrealLe15
public import Proofs.ZMod.RingHomZmodPrimeExists2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_1256

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem aux_eq_lem_666 {Γ Δ Θ : Type} [Fintype Γ] {X : aux_sym_1797 → Γ} (hX : AuxNs2909 X) {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z)
    (hXZ : Indep X Z) {E : aux_sym_1797 → Θ} (hE : Loc E) :
    ∃ g : auxDef_4947, aux_decl_574 g Z = Z ∧ Indep X (aux_sym_352 Z (aux_decl_574 g E)) := by
  classical
  obtain ⟨I, h_step_42346, hXI⟩ := aux_sym_1069.finset_exists_lem_9 aux_sym_5944 hX.1
  have hci : AuxNs6388 Z E Z := by
    refine ⟨aux_sym_5944, hE, aux_sym_5944, fun c z e => ?_⟩
    by_cases hce : c = e
    · subst hce
      have h1 : aux_sym_297 (fun ω => Z ω = c ∧ E ω = z ∧ Z ω = c) = aux_sym_297 (fun ω => E ω = z ∧ Z ω = c) :=
        aux_sym_1069.aux_eq_lem_4678 fun ω => ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2⟩⟩
      have h2 : aux_sym_297 (fun ω => Z ω = c ∧ Z ω = c) = aux_sym_297 (fun ω => Z ω = c) :=
        aux_sym_1069.aux_eq_lem_4678 fun ω => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
      rw [h1, h2, mul_comm]
    · have h1 : aux_sym_297 (fun ω => Z ω = c ∧ E ω = z ∧ Z ω = e) = 0 :=
        aux_sym_1069.aux_eq_zero_lem_86 fun ω h => hce (h.1.symm.trans h.2.2)
      have h2 : aux_sym_297 (fun ω => Z ω = c ∧ Z ω = e) = 0 :=
        aux_sym_1069.aux_eq_zero_lem_86 fun ω h => hce (h.1.symm.trans h.2)
      rw [h1, h2, zero_mul, zero_mul]
  obtain ⟨g, I₁, hd, h_step_25692, h_step_5022⟩ := hci.aux_lem_28708 (fun _ _ h => h) h_step_42346
  have hT : Indep (aux_sym_9859 I₁) (aux_sym_352 X Z) :=
    of_finset_lem_76 (aux_sym_1069.of_finset_lem_354 I₁)
      (by simpa using aux_sym_1069.aux_lem_1273 hXI h_step_42346) hd.symm
  have h_step_1663 : Indep X (aux_sym_352 (aux_sym_9859 I₁) Z) := (Indep.aux_lem_58 hT hXZ).2
  refine ⟨g, h_step_25692, h_step_1663.mono (aux_sym_1069.aux_lem_22342 X) fun ω ω' h => ?_⟩
  simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
  exact ⟨h.2, h_step_5022 ω ω' (by simp only [aux_sym_352, Prod.mk.injEq]; exact ⟨h.2, h.1⟩)⟩

theorem zmod_card_le_of_ring_hom_lem {σ Γ T : Type} [Fintype σ] [DecidableEq σ] [Fintype T] [DecidableEq T] {Z : aux_sym_1797 → Γ}
    (aux_sym_5944 : Loc Z) {N m : ℕ} [NeZero N] [NeZero m] (hm : m ≤ N) (b : Module.Basis D ℤ O)
    (ρ : T → O →+* ZMod m) (aux_sym_10077 : Function.Bijective (sumDef_37 b ρ)) {X : aux_sym_1797 → aux_sym_8728 D N} (hX : AuxNs2909 X)
    (hXZ : Indep X Z) {t : σ → aux_sym_1797 → ZMod m} (ht : ∀ β, auxDef_10189 (t β) Z) {E : σ → aux_sym_1797 → ZMod m}
    (hE : AuxNs2909 (fun ω β => E β ω)) :
    ∃ E' : σ ⊕ T → aux_sym_1797 → ZMod m, AuxNs2909 (fun ω α => E' α ω) ∧
      (∀ β, aux_sym_297 (fun ω => E' (Sum.inl β) ω ≠ t β ω) ≤ aux_sym_297 (fun ω => E β ω ≠ t β ω)) ∧
      aux_sym_297 (fun ω => ∃ τ, E' (Sum.inr τ) ω ≠ ρ τ (aux_sym_1850 b (X ω))) ≤ Fintype.card D * (m : ℝ) / N := by
  classical
  set aux_sym_9612 : aux_sym_1797 → (σ → ZMod m) := fun ω β => E β ω with h_step_31211
  obtain ⟨g, h_step_25692, h_step_22154⟩ := aux_eq_lem_666 hX aux_sym_5944 hXZ hE.1
  set E₁ : aux_sym_1797 → (σ → ZMod m) := aux_decl_574 g aux_sym_9612 with h_step_20940
  have h_step_27798 : AuxNs2909 E₁ := hE.aux_decl_574 g
  have h_step_36164 : Loc (aux_sym_352 Z E₁) := Loc.aux_sym_352 aux_sym_5944 h_step_27798.1
  have h_step_36681 : AuxNs2909 fun o (_ : Unit) => X o := by
    exact aux_sym_1069.aux_lem_17925 hX
      { toFun := fun x (_ : Unit) => x, invFun := fun f => f (), left_inv := fun _ => rfl,
        right_inv := fun f => funext fun u => by cases u; rfl }
  have h_step_30983 : Indep (fun o (_ : Unit) => X o) (aux_sym_352 Z E₁) :=
    h_step_22154.mono (fun ω ω' h => by simp only [h]) (aux_sym_1069.aux_lem_22342 _)
  obtain ⟨F, Q, h_step_7463, hind, h_step_1806⟩ :=
    card_sum_le_lem_56 (σ := Unit) (q := fun _ => N) (fun _ => b) h_step_36681 h_step_36164 h_step_30983 (fun _ => hm)
  have h_step_30455 : AuxNs2909 (aux_sym_352 (F ()) (Q ())) := by
    exact aux_sym_1069.aux_lem_17925 h_step_7463
      { toFun := fun f => f (), invFun := fun x (_ : Unit) => x, left_inv := fun f => funext fun u => by cases u; rfl,
        right_inv := fun _ => rfl }
  have h_step_33499 : AuxNs2909 (F ()) := aux_sym_1069.aux_sym_9113 h_step_30455
  have h_step_23474 : AuxNs2909 fun ω => sumDef_37 b ρ (F () ω) :=
    aux_sym_1069.aux_lem_17925 h_step_33499 (Equiv.ofBijective _ aux_sym_10077)
  have h_step_42176 : Indep (fun ω => sumDef_37 b ρ (F () ω)) E₁ :=
    hind.mono (fun ω ω' h => by
      have h' : F () ω = F () ω' := congrFun (congrArg (fun p => p.2.1) h) ()
      simp only [h']) fun ω ω' h => by
        simp only [aux_sym_352, Prod.mk.injEq] at h
        exact h.2
  have h_step_16059 : AuxNs2909 (aux_sym_352 E₁ fun ω => sumDef_37 b ρ (F () ω)) := aux_sym_3104.2 ⟨h_step_27798, h_step_23474, h_step_42176.symm⟩
  have hgt : ∀ β, aux_decl_574 g (t β) = t β := fun β => funext fun ω => ht β _ _ (congrFun h_step_25692 ω)
  refine ⟨fun α ω => Sum.elim (fun β => E₁ ω β) (fun τ => sumDef_37 b ρ (F () ω) τ) α, ?_, fun β => ?_, ?_⟩
  · have h := aux_sym_1069.aux_lem_17925 h_step_16059 (Equiv.sumArrowEquivProdArrow σ T (ZMod m)).symm
    convert h using 2 with ω
    funext α
    cases α <;> rfl
  · have hloc : Loc (fun ω => E β ω ≠ t β ω) :=
      (Loc.aux_sym_352 (hE.1.comp fun s => s β) (aux_sym_5944.aux_decl_1006 (ht β))).comp fun p : ZMod m × ZMod m => p.1 ≠ p.2
    have : (fun ω => (Sum.elim (fun β => E₁ ω β) (fun τ => sumDef_37 b ρ (F () ω) τ) (Sum.inl β)) ≠ t β ω) =
        aux_decl_574 g (fun ω => E β ω ≠ t β ω) := by
      funext ω
      simp only [Sum.elim_inl, h_step_20940, aux_decl_574, Function.comp_apply, h_step_31211]
      rw [show t β (g.1.symm ω) = t β ω from congrFun (hgt β) ω]
    rw [this, aux_eq_lem_7317 g hloc]
  · refine le_trans (MeasureTheory.measureReal_mono fun ω
      (hω : ∃ τ, sumDef_37 b ρ (F () ω) τ ≠ ρ τ (aux_sym_1850 b (X ω))) => ?_) (h_step_1806 ())
    show aux_sym_1850 b (X ω) ≠ aux_sym_1850 b (F () ω) + (m : ℤ) • ∑ j, ((Q () ω j : ℕ) : ℤ) • b j
    intro h
    obtain ⟨τ, hτ⟩ := hω
    apply hτ
    rw [h, map_add, map_zsmul, zsmul_eq_mul, zmod_sum_eq_of_ring_hom_lem]
    simp [sumDef_37, ZMod.natCast_zmod_val]

end aux_sym_9833.Field

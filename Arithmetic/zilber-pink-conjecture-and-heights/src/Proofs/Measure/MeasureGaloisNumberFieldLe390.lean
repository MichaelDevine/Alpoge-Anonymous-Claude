module
public import Proofs.Measure.MeasureGaloisNumberField311
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.Measure.MeasureLogNnreal21

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem zmod_le_lem_13 (w : AuxNs1686 L) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → aux_sym_1797 → aux_sym_8728 w.D (q α)} (hX : AuxNs2909 fun o α => X α o) {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z)
    (hXZ : Indep (fun o α => X α o) Z) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    (hm : ∀ α, (P : ℕ) ^ n ≤ q α) :
    ∃ (Θ : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (Q : (α : σ) → aux_sym_1797 → Θ α)
      (dec : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α → aux_sym_8728 w.D (q α)),
      (∀ α, Function.Injective (dec α)) ∧
        (∀ α e θ, w.aux_sym_3555 P n (aux_sym_1850 (w.aux_decl_33 β) (dec α (e, θ))) = e) ∧
        AuxNs2909 (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, aux_sym_297 (fun o => X α o ≠ dec α (E α o, Q α o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := by
  classical
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨j, hj⟩ := MeasureGaloisNs134.aux_exists_lem_62 (w.aux_decl_33 β) (P : ℕ) n (w.ring_hom_zmod_fld P hP n)
  obtain ⟨E, Q, hU, hI, hpr⟩ := MeasureGaloisNs134.aux_lem_18055 (σ := σ)
    (fun c => w.ring_hom_zmod_fld P hP n (w.aux_decl_33 β c)) j hj.unit hX aux_sym_5944 hXZ hm
  refine ⟨fun α => Fin (q α / (P : ℕ) ^ n) × ({c // c ≠ j} → ZMod (q α)),
    fun α => (inferInstance : Fintype (Fin (q α / (P : ℕ) ^ n) × ({c // c ≠ j} → ZMod (q α)))),
    fun α => (inferInstance : DecidableEq (Fin (q α / (P : ℕ) ^ n) × ({c // c ≠ j} → ZMod (q α)))),
    fun α => ⟨(⟨0, Nat.div_pos (hm α) (NeZero.pos _)⟩, 0)⟩, E, Q,
    fun α => MeasureGaloisNs134.zmodDef_69 (q := q α) (fun c => w.ring_hom_zmod_fld P hP n (w.aux_decl_33 β c)) j hj.unit,
    fun α => MeasureGaloisNs134.aux_injective_lem_174 _ j hj.unit hj.unit_spec.symm, fun α e θ => ?_, hU, hI, ?_⟩
  · rw [MeasureGaloisNs134.zmod_sum_eq_of_galois_lem w hP n]
    exact MeasureGaloisNs134.zmod_sum_eq_lem_2 _ j hj.unit hj.unit_spec.symm (e, θ)
  · intro α
    exact_mod_cast hpr α

theorem aux_lem_33213 (w : AuxNs1686 L) {β : L ≃ₐ[ℚ] L} {ω : AuxNs26} {S : ℝ} (hS : 1 ≤ S) (hω : w.AuxStruct101 ω) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : AuxNs2219 ω S n a) {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.AuxNs2627 ω S n q) {X : (α : σ) → aux_sym_1797 → aux_sym_8728 w.D (q α)} (hX : AuxNs2909 fun o α => X α o) :
    w.AuxNs5212 ω S n a fun α => w.algHomDef_175 β (X α) := by
  obtain ⟨hA, hcard, aux_sym_5417⟩ := hst
  obtain ⟨aux_sym_7621, hIX⟩ := hX.1
  refine ⟨fun α => hX.1.aux_decl_1006 (fun o o' h => by
    have h' : X α o = X α o' := congrFun h α
    simp only [AuxNs1686.algHomDef_175, h']), hcard,
    fun P hP => ⟨(hA P hP).1, (hA P hP).2, aux_sym_5417 P hP, ?_⟩⟩
  have : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := Nat.cast_pos.2 P.2.pos
  have h_step_14798 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have aux_sym_1714 : ∀ α, (P : ℕ) ^ n ≤ q α := by
    intro α
    have h := (hq α).2 P hP
    have h_step_43576 := pow_pos hP0 n
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := by nlinarith
    exact_mod_cast this
  obtain ⟨Θ, h_step_43354, aux_sym_10537, iN, E, Q, dec, -, h_step_23599, h_step_4984, -, hpr⟩ := zmod_le_lem_13 w (β := β) hX
    (Z := fun _ : aux_sym_1797 => ()) ⟨∅, fun _ _ _ => rfl⟩
    (of_finset_lem_76 hIX (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _))
    (hω (Finset.mem_coe.2 hP)) aux_sym_1714
  let e : ((α : σ) → ZMod ((P : ℕ) ^ n) × Θ α) ≃ ((α : σ) → ZMod ((P : ℕ) ^ n)) × ((α : σ) → Θ α) :=
    { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
      invFun := fun r α => (r.1 α, r.2 α)
      left_inv := fun r => rfl
      right_inv := fun r => rfl }
  have hE : AuxNs2909 (aux_sym_352 (fun o α => E α o) (fun o α => Q α o)) := aux_sym_1069.aux_lem_17925 h_step_4984 e
  refine ⟨E, aux_sym_1069.aux_sym_9113 hE, fun α => ?_⟩
  have hsub : {o | E α o ≠ w.aux_sym_3555 P n (w.algHomDef_175 β (X α) o)} ⊆ {o | X α o ≠ dec α (E α o, Q α o)} := by
    intro o ho heq
    apply ho
    show E α o = w.aux_sym_3555 P n (aux_sym_1850 (w.aux_decl_33 β) (X α o))
    rw [heq, h_step_23599]
  have aux_sym_2439 : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos (q α))
  have h_step_34073 := (hq α).2 P hP
  calc aux_sym_297 (fun o => E α o ≠ w.aux_sym_3555 P n (w.algHomDef_175 β (X α) o))
      ≤ aux_sym_297 (fun o => X α o ≠ dec α (E α o, Q α o)) := measureReal_mono hsub
    _ ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := hpr α
    _ ≤ aux_sym_358 S := by
      rw [div_le_iff₀ aux_sym_2439, aux_sym_358, inv_pow]
      push_cast
      have hS0 : (0 : ℝ) < S ^ 20 := by linarith
      have h_step_43576 := pow_pos hP0 n
      calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (((P : ℕ) : ℝ) ^ n * S ^ 20) := by field_simp
        _ ≤ (S ^ 20)⁻¹ * q α := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hS0.le)
          nlinarith

end aux_sym_9833.Field.AuxNs305

module
public import Proofs.Measure.MeasureGaloisNumberFieldLe390
public import Proofs.Measure.MeasurableMeasureIntegrableLe84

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

theorem zmod_le_lem_6 (w : AuxNs1686 L) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → aux_sym_1797 → aux_sym_8728 w.D (q α)} (hX : AuxNs2909 fun o α => X α o) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458)
    {n : ℕ} [NeZero ((P : ℕ) ^ n)] (hm : ∀ α, (P : ℕ) ^ n ≤ q α) :
    ∃ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs2909 (fun o α => E α o) ∧
      ∀ α, aux_sym_297 (fun o => E α o ≠ w.aux_sym_3555 P n (w.algHomDef_175 β (X α) o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := by
  have aux_sym_5944 : Loc (fun _ : aux_sym_1797 => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hind : Indep (fun o α => X α o) (fun _ : aux_sym_1797 => ()) := by
    refine ⟨hX.1, aux_sym_5944, fun c z => ?_⟩
    cases z
    simp [aux_sym_297]
  obtain ⟨Θ, _, _, _, E, Q, dec, -, h_step_31253, h_step_4984, -, hpr⟩ := zmod_le_lem_13 w (β := β) hX aux_sym_5944 hind hP hm
  refine ⟨E, ?_, fun α => ?_⟩
  · have h_step_43223 : AuxNs234 (fun (x : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α) (α : σ) => (x α).1) := by
      intro c
      have e : {x : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α // (fun α => (x α).1) = c} ≃ ((α : σ) → Θ α) :=
        { toFun := fun x α => (x.1 α).2
          invFun := fun b => ⟨fun α => (c α, b α), rfl⟩
          left_inv := fun x => by
            obtain ⟨x, hx⟩ := x
            subst hx
            rfl
          right_inv := fun b => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun α _ => ?_
      rw [Fintype.card_prod, mul_comm]
    exact h_step_4984.comp h_step_43223
  · refine le_trans ?_ (hpr α)
    unfold aux_sym_297
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro o ho
    simp only [Set.mem_setOf_eq] at ho ⊢
    intro heq
    apply ho
    show E α o = w.aux_sym_3555 P n (aux_sym_1850 (w.aux_decl_33 β) (X α o))
    rw [heq, h_step_31253]

theorem AuxNs1686.dist_sum_eq_of_zmod_lem (w : AuxNs1686 L) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, AuxNs5949 n (A α)) (hB : ∀ α, AuxNs5949 n (B α))
    {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun o α => E α o) :
    dist (w.aux_sym_345.aux_decl_413 P n A E) (w.aux_sym_345.aux_decl_413 P n B E) ^ 2 = ∑ α, Cone.aux_sym_6029 (P : ℕ) n (A α) (B α) := by
  exact w.aux_sym_345.dist_sum_eq_of_zmod_lem hP hA hB hE

end aux_sym_9833.Field.AuxNs305

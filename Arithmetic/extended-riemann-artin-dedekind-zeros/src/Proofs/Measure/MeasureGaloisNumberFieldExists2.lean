module

public import Proofs.Measure.MeasureGaloisNumberFieldEq115
public import Proofs.Measure.MeasureGaloisNumberFieldLe298
public import Proofs.Measure.MeasureGaloisNumberFieldExists14

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs140
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_4249.aux_sym_1256.AuxNs325

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_zmod_exists_lem_2 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    {Ω v : ℕ} [NeZero Ω] [NeZero v] {X : aux_sym_1797 → aux_sym_8728 w.D (Ω * v)} (hX : AuxNs2909 X) (hm : (P : ℕ) ^ n ≤ Ω) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      w.algHomZmodDef_5 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / Ω) E (fun _ => w.algHomDef_175 1 X) ∧
        Indep (fun o i => E i o) fun o => (auxDef_6172 w.D Ω v (X o)).2 := by
  letI : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨hU, -, hUV⟩ := aux_lem_22706 hX
  have h_step_25688 : Loc fun o => (auxDef_6172 w.D Ω v (X o)).2 := hUV.2.1
  obtain ⟨E', h_step_42058, h_step_34122⟩ := aux_sym_9833.Field.AuxNs305.AuxNs4125.alg_hom_zmod_exists_lem_3 w hP n hm hU h_step_25688 hUV
  let g : (w.D → Fin v) → (Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) := fun k i =>
    w.aux_sym_3555 P n (i.2 • ∑ c, (((Ω * (k c).val : ℕ) : ℤ)) • w.aux_decl_33 1 c)
  obtain ⟨h_step_47734, h_step_7181⟩ := Indep.aux_sym_4519 h_step_42058.1 h_step_34122 fun k => Equiv.addRight (g k)
  refine ⟨fun i o => E' i o + g ((auxDef_6172 w.D Ω v (X o)).2) i, ⟨h_step_47734, fun α τ' => ?_⟩, h_step_7181⟩
  refine le_trans (aux_le_lem_3747 ?_) (h_step_42058.2 α τ')
  intro o aux_sym_8036 heq
  apply aux_sym_8036
  show E' (α, τ') o + g ((auxDef_6172 w.D Ω v (X o)).2) (α, τ') = w.aux_sym_3555 P n (τ' • aux_sym_1850 (w.aux_decl_33 1) (X o))
  rw [heq, sum_eq_lem_856 (w.aux_decl_33 1) (X o), smul_add, map_add]

end aux_sym_10207.AuxNs205.MeasureGaloisNs140

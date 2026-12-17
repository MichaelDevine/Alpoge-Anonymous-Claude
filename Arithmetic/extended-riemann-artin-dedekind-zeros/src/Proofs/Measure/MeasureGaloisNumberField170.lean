module

public import Proofs.Measure.MeasureGaloisNumberFieldMem7
public import Proofs.Galois.GaloisNumberFieldAlgHomEq5
public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberField238
public import Proofs.Measure.MeasureGaloisNumberFieldNe3
public import Proofs.Measure.MeasureGaloisNumberFieldEq44

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs4780
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624 aux_sym_10207.AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : AuxNs3964 L)

theorem of_card_lem_74 {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} (a : ν → aux_sym_4209 L) (q : ν → ℕ)
    [∀ i, NeZero (q i)] (Y : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (hcard : (Fintype.card ν : ℝ) ≤ E.sc.T)
    (h_step_34073 : ∀ i, E.AuxNs2627 m (a i) (q i)) (hY : ∀ i, AuxNs2909 (Y i)) :
    E.w.AuxNs6522 (AuxStruct286.depth E.sc m) (fun p => a p.1 p.2) (fun i => E.w.algHomDef_175 1 (Y i)) (E.finsetDef_88 a q Y) := by
  have hT : ∀ i, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (a i) := fun i =>
    ⟨(h_step_34073 i).1, (h_step_34073 i).2.1, E.g, E.aux_sym_7415, E.fld_2971, (h_step_34073 i).2.2.2.1⟩
  have h := E.ℛ.fld_2934 m a q Y (fun _ => 1) hcard hT (fun i => (h_step_34073 i).2.2.2.2) hY (fun _ => le_rfl)
  simp only [one_smul] at h
  exact h

theorem aux_lem_31303 {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ E.sc.n)
    {x y : ι} (hxy : x ≠ y) (a : ι → aux_sym_4209 L) (h_step_23016 : ∀ z, aux_sym_4209.aux_sym_7508 E.g m (a z)) {V : ι → aux_sym_1797 → 𝓞 L}
    {z : E.w.W.M.F} (h : E.w.AuxNs6522 (AuxStruct286.depth E.sc m) (fun p => a p.1 p.2) V z) :
    E.w.AuxNs6522 (AuxStruct286.depth E.sc m) (fun i => a (aux_sym_6703 x y hxy i.1) i.2)
      (fun β => V (aux_sym_6703 x y hxy β)) z := by
  have hω : E.w.AuxStruct101 (AuxStruct286.depth E.sc m).ω := E.aux_sym_7415.2.2.1.aux_sym_1790
  have hs : ∀ i : ι × (L ≃ₐ[ℚ] L), AuxNs5949 (AuxStruct286.depth E.sc m).n (a i.1 i.2) := by
    intro i
    rw [AuxStruct286.aux_eq_lem_8452 hm hmn]
    exact ((h_step_23016 i.1) i.2).1
  have h2 := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs6522.aux_sym_89 E.w hω (aux_sym_6703 x y hxy).symm hs h
  simpa only [Equiv.symm_symm] using h2

theorem aux_lem_19588 {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ z, NeZero (q z)]
    {X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z)} (hX : E.auxDef_4480 X) {x y : ι} (hxy : x ≠ y) (u : 𝓞 L) :
    ∀ z, AuxNs2909 (Function.update X x (E.w.auxDef_6287 1 (X x) fun o => u * E.w.algHomDef_175 1 (X y) o) z) := by
  obtain ⟨g, hg1, -⟩ := AuxNs634.MeasureGaloisNs79.aux_ne_lem_190 E.w X hX hxy u
  intro z
  by_cases hz : z = x
  · subst hz
    rw [Function.update_self, ← hg1]
    exact AuxNs2909.aux_decl_574 (AuxNs634.MeasureGaloisNs79.aux_lem_20924 E.w X hX z) g
  · rw [Function.update_of_ne hz]
    exact AuxNs634.MeasureGaloisNs79.aux_lem_20924 E.w X hX z

end aux_sym_10207.AuxNs4780

end

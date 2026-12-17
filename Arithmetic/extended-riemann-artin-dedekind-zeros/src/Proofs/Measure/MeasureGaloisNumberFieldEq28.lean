module
public import Proofs.Measure.MeasureGaloisNumberField157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs133
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964.AuxNs2857

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_eq_lem_3579 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y)
    (a : ι → aux_sym_4209 L) (m : ℕ) {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z)) (hx : q x = n₁) (hz : ∀ z, z ≠ x → q z = n₂) (aux_sym_5952 : E.auxDef_4480 X)
    (hF : ∀ z, E.AuxNs2627 m (a z) (q z)) :
    E.finsetDef_88 a q X = E.ℛ.aux_sym_3555 (a x) n₁ (auxDef_13164 hx (X x)) ⊞₂ E.ℛ.aux_sym_3555 (a y) n₂ (auxDef_13164 (hz y hxy.symm) (X y)) ⊞₂
      E.finsetDef_88 (fun z : auxDef_2800 x y => a z.1) (fun _ => n₂) (fun z => auxDef_13164 (hz z.1 z.2.1) (X z.1)) := by
  let U := auxDef_13164 hx (X x)
  let Y₀ := auxDef_13164 (hz y hxy.symm) (X y)
  let T₀ : auxDef_2800 x y → aux_sym_1797 → aux_sym_8728 E.w.D n₂ := fun z => auxDef_13164 (hz z.1 z.2.1) (X z.1)
  let a' : Option (Option (auxDef_2800 x y)) → aux_sym_4209 L := fun o => match o with
    | none => a x
    | some none => a y
    | some (some z) => a z.1
  let qq := AuxNs1393.optionDef_42 (ι := auxDef_2800 x y) n₁ n₂ n₂
  let aux_sym_7814 : ∀ o, aux_sym_1797 → aux_sym_8728 E.w.D (qq o) := AuxNs1393.optionDef_43 U Y₀ T₀
  have aux_sym_9446 : AuxNs2909 fun ω => (U ω, Y₀ ω, fun z => T₀ z ω) := aux_lem_9246 E hxy q X hx hz aux_sym_5952
  have hJX : E.auxDef_4480 aux_sym_7814 := AuxNs1393.aux_lem_23623 _ _ _ aux_sym_9446
  have h_step_34073 : ∀ o, E.AuxNs2627 m (a' o) (qq o) := by
    intro o
    rcases o with _ | _ | z
    · show E.AuxNs2627 m (a x) n₁
      rw [← hx]
      exact hF x
    · show E.AuxNs2627 m (a y) n₂
      rw [← hz y hxy.symm]
      exact hF y
    · show E.AuxNs2627 m (a z.1) n₂
      rw [← hz z.1 z.2.1]
      exact hF z.1
  have hX' := aux_iff_lem_1763.1 hJX
  have hxo : ∀ o, AuxNs3846 (E.ℛ.aux_sym_3555 (a' o) (qq o) (aux_sym_7814 o)) ∧ aux_sym_34 (aux_sym_7814 o) (E.ℛ.aux_sym_3555 (a' o) (qq o) (aux_sym_7814 o)) := by
    intro o
    have hT : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (a' o) :=
      ⟨(h_step_34073 o).1, (h_step_34073 o).2.1, E.g, E.aux_sym_7415, E.fld_2971, (h_step_34073 o).2.2.2.1⟩
    exact ⟨E.ℛ.aux_sym_3123 (aux_sym_7814 o) hT (h_step_34073 o).2.2.2.2 (hX'.1 o), E.ℛ.fix (aux_sym_7814 o) hT (h_step_34073 o).2.2.2.2 (hX'.1 o)⟩
  have hD : E.w.W.IsDense := E.w.toAuxStruct6.aux_lem_6289
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 hX'.2 hxo
  let e : Option (Option (auxDef_2800 x y)) ≃ ι := auxDef_6047 hxy
  have aux_sym_2202 : ∀ o, E.ℛ.aux_sym_3555 (a (e o)) (q (e o)) (X (e o)) = E.ℛ.aux_sym_3555 (a' o) (qq o) (aux_sym_7814 o) := by
    intro o
    rcases o with _ | _ | z
    · show E.ℛ.aux_sym_3555 (a x) (q x) (X x) = E.ℛ.aux_sym_3555 (a x) n₁ (auxDef_13164 hx (X x))
      exact aux_eq_lem_4564 E hx (a x) _
    · show E.ℛ.aux_sym_3555 (a y) (q y) (X y) = E.ℛ.aux_sym_3555 (a y) n₂ Y₀
      exact aux_eq_lem_4564 E _ (a y) _
    · show E.ℛ.aux_sym_3555 (a z.1) (q z.1) (X z.1) = E.ℛ.aux_sym_3555 (a z.1) n₂ (T₀ z)
      exact aux_eq_lem_4564 E _ (a z.1) _
  calc E.finsetDef_88 a q X = aux_sym_4518 Finset.univ (fun i => E.ℛ.aux_sym_3555 (a i) (q i) (X i)) := rfl
    _ = aux_sym_4518 (Finset.univ.map e.toEmbedding) (fun i => E.ℛ.aux_sym_3555 (a i) (q i) (X i)) := by
      rw [Finset.map_univ_equiv]
    _ = aux_sym_4518 Finset.univ (fun o => E.ℛ.aux_sym_3555 (a (e o)) (q (e o)) (X (e o))) :=
      aux_sym_4366.eq_of_finset_lem_98 h_step_11735 e.toEmbedding (fun o _ => by
        show E.ℛ.aux_sym_3555 (a (e o)) (q (e o)) (X (e o)) ∈ 𝒦
        rw [aux_sym_2202 o]
        exact hmem o)
    _ = aux_sym_4518 Finset.univ (fun o => E.ℛ.aux_sym_3555 (a' o) (qq o) (aux_sym_7814 o)) := by
      congr 1
      funext o
      exact aux_sym_2202 o
    _ = _ := AuxNs1393.finset_eq_of_option_lem_3 h_step_11735 _ hmem

end aux_sym_10207.AuxNs3964.MeasureGaloisNs133

end

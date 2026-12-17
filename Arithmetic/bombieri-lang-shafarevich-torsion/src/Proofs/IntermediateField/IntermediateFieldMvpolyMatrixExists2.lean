import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankLe2
import Proofs.MvPolynomial.MvpolyPolyMatrixEq4

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620
open aux_sym_9078 Matrix Complex MvPolynomial aux_sym_5125
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem aux_lem_28127 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} (hN : F.AuxStruct322 X (F.aux_sym_4243 θ)) {V : Set A}
    (hV : F.aux_sym_223 X (F.aux_sym_4243 θ) V) : ∃ δ D K, AuxNs317 D K ∧ AuxNs6792 X θ K δ V := by
  classical
  obtain ⟨T, hT, rfl⟩ := hV
  obtain ⟨_, ⟨s, hs, rfl⟩, aux_sym_2099⟩ := hN.wf {Y | ∃ s : Finset (A → ℂ), ↑s ⊆ T ∧ Y = {τ ∈ X | ∀ f ∈ s, f τ = 0}}
    ⟨_, ∅, by simp, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, hs.trans hT, rfl⟩)
  choose k P h1 _ h3 using fun f : s => hT (hs f.2)
  obtain ⟨r, e, b, hb, H⟩ := AuxNs54.intermediate_field_finrank_le_of_finset_lem_4 (Finset.univ.biUnion fun f => (P f).coeffs)
  obtain ⟨a1, a2⟩ := H 1 ⊥ inferInstance IntermediateField.finrank_bot.le _ fun x hx =>
    IntermediateField.mem_bot.2 ⟨⟨x, Subfield.subset_closure hx⟩, rfl⟩
  refine ⟨Finset.univ.sup k, _, _, ⟨r, b, _, hb, a1, a2, rfl⟩, Set.range P, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩
    refine ⟨⟨k f, Finset.le_sup (Finset.mem_univ f), h1 f⟩, fun m => ?_⟩
    by_cases h0 : (P f).coeff m = 0
    · rw [h0]
      exact IntermediateField.zero_mem _
    · exact IntermediateField.subset_adjoin (IntermediateField.adjoin ℚ (Set.range b)) _ (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ f, coeff_mem_coeffs m h0⟩)
  · ext τ
    refine and_congr_right fun hτ => ⟨?_, fun h f hf => ?_⟩
    · rintro h _ ⟨f, rfl⟩
      exact (congrFun (h3 f) τ).symm.trans (h f (hs f.2))
    · exact (aux_sym_2099 ⟨insert f s, by simpa [Set.insert_subset_iff, hf] using hs, rfl⟩
        (fun x hx => ⟨hx.1, fun f' hf' => hx.2 f' (Finset.mem_insert_of_mem hf')⟩)
        ⟨hτ, fun f' hf' => (congrFun (h3 ⟨f', hf'⟩) τ).trans (h _ ⟨_, rfl⟩)⟩).2 f (Finset.mem_insert_self f s)

theorem of_subgroup_lem_26 (f : aux_sym_4831) {M N : ℕ} {𝒯} {c C ω : ℝ} (hl : AuxNs5727 g M 𝒯) {Γ : Subgroup (aux_sym_5458 g)} (hΓ : Over Γ M)
    (h_step_23599 : ∀ τ ∈ aux_sym_5808 g, ∃ γ : aux_sym_5458 g, AuxNs143 c (aux_sym_47 γ.1 τ)) (hS : AuxNs3778 g c C) {S : Set (aux_sym_3628 g)} (h : auxDef_2384 M S N)
    (hω : C * N ^ 2 ≤ ω) : submoduleDef_86 Γ ω (aux_sym_1032 Γ S) := by
  obtain ⟨𝔥, τ, hA, hD, rfl⟩ := h
  obtain ⟨γ, hγ⟩ := h_step_23599 τ hA.1
  obtain ⟨hcj, -, h_step_12352⟩ := f.fld_2676 g _ ((f.fld_1768 g).2.1 γ).1
  obtain ⟨h_step_36266, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := h_step_12352 𝔥 h_step_36266 h'
  obtain ⟨-, -, hadm, hws, -⟩ := hτ τ hA.1
  rw [← funext ((f.fld_1768 g).1 γ.1)] at hadm hws
  obtain ⟨h_step_28412, hdom, -⟩ := (f.fld_2942 g _).2.1 h_step_36266 (hadm hA)
  have hD' := hden γ rfl N hD
  obtain ⟨v, hb, aux_sym_6589⟩ := hS h_step_36266 _ N hγ h_step_28412 hD'
  have hs : ∀ (q : aux_sym_6975 g × aux_sym_6975 g) i j, aux_sym_387 v (single q.1 q.2 1) i j = v (i, j) q := fun q i j => by
    rw [aux_sym_387, Matrix.of_apply, Finset.sum_eq_single q (fun q' _ h => by
      rw [single_apply_of_ne _ _ _ _ _ fun h' => h (Prod.ext h'.1.symm h'.2.symm), mul_zero]) (by simp)]
    simp
  refine ⟨γ⁻¹, h_step_36266, ?_, fun A hA' => ?_⟩
  · rw [eq_of_subgroup_finset_lem_3 f.fld_1768 hl hΓ fun _ h => h.1, hdom, ← hws, ← ((f.fld_2942 g τ).2.1 𝔥 hA).2.1, Set.image_image,
      Set.image_congr fun x hx => aux_eq_lem_11418 f.fld_1768 γ hx.1, Set.image_id']
  · have h1 := ((f.fld_547 g h_step_36266 _ h_step_28412).2.2.2.2.2 N v ⟨hD'.1, aux_sym_6589⟩).2.1 (toR A) (Submodule.subset_span ⟨A, hA', rfl⟩)
    have hN : (N : ℚ) ≠ 0 := by exact_mod_cast hD'.1.ne'
    have e : A = ∑ q : aux_sym_6975 g × aux_sym_6975 g, (A q.1 q.2 / N) • aux_sym_345 (aux_sym_387 v (single q.1 q.2 1)) := by
      ext i j
      have h2 := congrFun (congrFun h1 i) j
      simp only [aux_sym_387, toR, Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h2
      have h3 : ∑ q : aux_sym_6975 g × aux_sym_6975 g, (v (i, j) q : ℚ) * A q.1 q.2 = N * A i j := by exact_mod_cast h2
      simp only [Matrix.sum_apply, Matrix.smul_apply, aux_sym_345, Matrix.map_apply, hs, smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div,
        mul_comm (A _ _), h3]
      rw [mul_div_cancel_left₀ _ hN]
    rw [e]
    refine sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(aux_sym_6589 _).1, _, rfl, fun i j => ?_⟩)
    rw [hs]
    exact (hb _ _).trans hω

end aux_sym_3620

import Proofs.IntermediateField.IntermediateFieldValuationPoly30

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_170

open Filter

theorem aux_sym_4095 : auxDef_12224 := by
  intro K _ A
  have h : AuxNs5148 (gen K) (B := fun τ : AuxNs147 K => τ.k) fun τ => τ.φ := aux_lem_5260
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro f g ⟨a, ha, hf⟩ hfg
    refine ⟨a, ha, ?_⟩
    filter_upwards [hf, hfg] with τ h1 h2
    rw [← h2, h1]
  · exact fun a ha => ⟨a, ha, .of_forall fun _ => rfl⟩
  · intro n
    refine ⟨n, natCast_mem A n, ?_⟩
    filter_upwards [h.natCast n] with τ hτ
    exact hτ.symm
  · rintro f g ⟨a, ha, hf⟩ ⟨b, hb, hg⟩
    refine ⟨a + b, A.add_mem ha hb, ?_⟩
    filter_upwards [hf, hg, h.add a b] with τ h1 h2 h3
    rw [h3, h1, h2]
  · rintro f g ⟨a, ha, hf⟩ ⟨b, hb, hg⟩
    refine ⟨a - b, A.sub_mem ha hb, ?_⟩
    filter_upwards [hf, hg, h.aux_sym_60 a b] with τ h1 h2 h3
    rw [h3, h1, h2]
  · rintro f g ⟨a, ha, hf⟩ ⟨b, hb, hg⟩
    refine ⟨a * b, A.mul_mem ha hb, ?_⟩
    filter_upwards [hf, hg, h.mul a b] with τ h1 h2 h3
    rw [h3, h1, h2]
  · rintro f g ⟨a, ha, hf⟩ ⟨b, hb, hg⟩
    refine ⟨a / b, A.div_mem ha hb, ?_⟩
    filter_upwards [hf, hg, h.aux_decl_448 a b] with τ h1 h2 h3
    rw [h3, h1, h2]
  · intro r M hM
    choose a ha hf using hM
    have hmem : (Matrix.of a).det ∈ A := by
      have e : Matrix.of a = A.subtype.mapMatrix (Matrix.of fun i j => (⟨a i j, ha i j⟩ : A)) := by
        ext i j
        rfl
      rw [e, ← RingHom.map_det]
      exact SetLike.coe_mem _
    refine ⟨(Matrix.of a).det, hmem, ?_⟩
    filter_upwards [h.det (Matrix.of a), eventually_all.mpr fun i => eventually_all.mpr fun j => hf i j]
      with τ h1 h2
    rw [h1]
    congr 1
    ext i j
    exact h2 i j

end aux_sym_5167.AuxNs6225.aux_sym_170

import Proofs.General.AuxDefs36

namespace aux_sym_5167.AuxNs2369.aux_sym_126
open CategoryTheory AlgebraicGeometry AuxNs409 AuxStruct314 IntermediateField

theorem aux_lem_27478 : auxDef_6817 := by
  intro b Φ P K L _ _ _ t q e m
  have m' : aux_sym_234 t ∈ P.V := by
    have h : aux_sym_234 (q ≫ Φ.π) ∈ P.V := P.le m
    rw [e] at h
    exact (congrArg t (Subsingleton.elim (α := PrimeSpectrum K) _ _)).subst h
  obtain ⟨⟨t', ht⟩, k⟩ := ((b.fld_1992 Φ.T P.V K).1 t).imp (· m') (·.1 L (algebraMap K L))
  obtain ⟨⟨ρ, hρ⟩, k'⟩ := ((b.fld_1992 Φ.X P.U L).1 q).imp (· m) (·.2 _ Φ.π P.V P.le)
  obtain ⟨⟨φ, h1, h2⟩, v, -⟩ := b.fld_782 Φ.X L q
  have V : ∀ a, algHomDef_4 q (P.ι a) (ρ a) := fun a => (v P.U P.mem a _ m).2 (((hρ a).1 _).2 rfl)
  refine ⟨t', ρ, fun g => ((ht g).1 _).2 rfl, V, RingHom.ext fun g => ((hρ _).1 _).1 ((k' g _ m).2 ?_),
    le_antisymm (adjoin.mono _ _ _ ?_) (adjoin_le_iff.2 ?_)⟩
  · rw [e]
    exact k g _ (((ht g).1 _).2 rfl)
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, V a⟩
  · rintro w ⟨f, hf⟩
    obtain ⟨r, rfl⟩ := (h1 _ _).1 hf
    obtain ⟨_, ⟨_, s, rfl⟩, s0, s1, _, a, e'⟩ := ((b.sections' ℚ Φ.X (Φ.π ≫ Φ.b) P.U P.mem).2.2 P.affine).1 _ m f r
    obtain ⟨aux_sym_4713, aux_sym_4847⟩ := (h1 _ _).1 (V s)
    obtain ⟨aux_sym_5026, aux_sym_10896⟩ := (h1 _ _).1 (V a)
    have n : ρ s ≠ 0 := aux_sym_4847 ▸ (h2 _).2 ⟨s0, aux_sym_4713, s1⟩
    have : ρ a = ρ s * φ ⟨f, r⟩ := by
      rw [← aux_sym_4847, ← aux_sym_10896, ← map_mul]
      exact congrArg φ (Subtype.ext e')
    rw [← mul_div_cancel_left₀ (φ ⟨f, r⟩) n, ← this]
    exact div_mem (subset_adjoin _ _ ⟨a, rfl⟩) (subset_adjoin _ _ ⟨s, rfl⟩)

end aux_sym_5167.AuxNs2369.aux_sym_126

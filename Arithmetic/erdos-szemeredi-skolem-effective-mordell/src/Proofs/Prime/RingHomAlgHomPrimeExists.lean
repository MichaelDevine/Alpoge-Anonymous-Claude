module

public import Proofs.MvPolynomial.MvpolyRingHomAlgHom10

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

private theorem exists_of_prime_lem_10 (hS : ringHomAlgHomPrimeDef_6) (p : ℕ) [Fact p.Prime] {k : Type}
    [Field k] {𝒮 : AuxNs1802 k} {R : Type} [CommRing R] [Algebra k R] [CharP R p]
    (M : AuxNs400 𝒮 R) : ∃ δ : M.fld_850 → R, AuxNs1965 p M.aux_sym_3970.base 1 δ := by
  have := M.smooth
  have h : M.aux_sym_3970.base.comp (algebraMap ℤ M.fld_850) = Int.castRingHom R := RingHom.ext_int _ _
  obtain ⟨δ, hδ, -⟩ := hS p ℤ M.fld_850 R M.aux_sym_3970.base 1 _ (h ▸ of_prime_lem_146)
  exact ⟨δ, hδ⟩

theorem aux_lem_30138 : auxDef_1763 := by
  intro hS hF hE p _ k _ _ 𝒮 R _ _ _ M
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have : CharP M.Total p := charP_of_injective_algebraMap M.aux_sym_3970.injective p
  obtain ⟨δ, hδ⟩ := exists_of_prime_lem_10 hS p M
  have aux_sym_5952 f := hF p M.fld_850 R 𝒮.Coord _ _ (M.aux_sym_9004 f) M.aux_sym_3970.base δ hδ
  choose h_step_16134 h_step_1778 using fun f => hE p _ _ _ _ _ _ _ _ M.aux_sym_3970 _ _ (aux_sym_5952 f).1
  choose ϖ hϖ using fun f i => hE p _ _ _ _ _ _ _ _ M.aux_sym_3970 _ _ ((aux_sym_5952 f).2.1 i)
  exact ⟨fun l f => M.aux_sym_9223.polynomial l.1 l.2 (h_step_16134 f) (ϖ f), δ, h_step_16134, ϖ, hδ,
    fun f => ⟨h_step_1778 f, hϖ f⟩, fun _ _ => rfl⟩

end aux_sym_5167.aux_sym_6953.AuxNs60

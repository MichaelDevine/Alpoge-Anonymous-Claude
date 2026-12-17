module
public import Proofs.MvPolynomial.MvpolyLinIndepIdeal2

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open aux_sym_5167.AuxNs256 TensorProduct

theorem aux_lem_12802 : auxDef_3900 := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ h_step_24746 hμ s z hz E j l
  set v := linearMapDef_50 B F.coord F.origin F.order s
  set p : aux_sym_2433 B F.coord (F.order + 2) :=
    ⟨_, π.fld_1200.aux_mem_lem_2168 F.aux_sym_9665 E j F.origin s.2⟩
  have aux_sym_6589 : ((v : aux_sym_2624 B F.coord) : K) = (s : K) / F.coord F.origin ^ F.order := rfl
  have key : π.fld_1200.minor π.base • linearMapDef_50 B F.coord F.origin _ p =
      ∑ i, π.aux_decl_4 E j i • 𝒟.derivation_fld i v := by
    apply Subtype.ext
    have hw := h_step_24746.2.2.2.2.2.2
    simp only [Algebra.smul_def, AuxNs4935.aux_decl_4, map_mul, mul_assoc]
    push_cast
    simp only [hw]
    rw [← (hF B K _ _ g F.coord π.fld_1200 π.injective).1 π.base E j]
    simp [linearMapDef_50, p, aux_sym_6589, mul_div_cancel_left₀ _ (pow_ne_zero _ (F.aux_sym_9665 _))]
  rw [hμ.2 E j l (𝒟.linearMapDef_2 z) ((1 : T) ⊗ₜ[B] p)]
  · simp [linearMapDef_110, p, Algebra.algebraMap_eq_smul_one]
  · have hd : ∀ i, (𝒟.linearMapDef_2 z : Fin g → T ⊗[B] aux_sym_2624 B F.coord) i =
        (1 : T) ⊗ₜ[B] 𝒟.derivation_fld i v := fun i => by
      change 𝒟.field i z = _
      rw [hz, ← h_step_24746.2.1, 𝒟.fld_181, h_step_24746.2.1]
    simp only [hd, auxDef_11666, LinearMap.baseChange_tmul, algebraMap_smul, ← tmul_smul,
      ← tmul_sum, key]

end aux_sym_5167.aux_sym_6953.AuxNs1443

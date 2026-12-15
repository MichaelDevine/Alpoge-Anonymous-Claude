import Proofs.WittSubspace.FixedDegreeMatrixStruct24

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Arithmetic2.V.WittSubspaceNs66 Arithmetic2.RelativeForm
open Arithmetic2.One (MatrixStruct32)

theorem core_arithmetic_prop_lem_2288 (hq : MatrixLinearNs1008) (hf : WittSubspaceNs910)
    (hm : MatrixLinearNs336) (hc : CoreArithmeticNs3280) (hs : IsWittSubspaceEqPred864) (hp : IsWittSubspaceEqPred102) :
    WittSubspaceSignNs := by
  intro hF hB hBD hQ hP hLK hM hD F _ _ K k s r D W T θ y g 𝓛 c x V A J hk hs0 hK h_step_hyp_27566 h_eq_hyp_5894 hKW
    hθ hT h_nat_deg_le_hyp_114 hL h_le_hyp_8720 matrix_eq_zero_lem_168 hx artin_galois_eq_lem_4258
  have hx0 := h_le_hyp_8720.ne_zero
  have : Nonempty (Fin s ⊕ Fin r) := ⟨.inl ⟨0, hs0⟩⟩
  have h_le_hyp_7972 : K ≤ W := le_trans (Nat.lt_pow_self (by omega : 1 < K + 1)).le hKW
  obtain ⟨u, inf_place_fld_8, κ₁, S, hk'⟩ := hLK F (Fin s ⊕ Fin r) K D W x J (by simpa using hK) (by omega)
    (by omega) hx0 (hs hF F K W g 𝓛.γ c J h_le_hyp_7972 h_nat_deg_le_hyp_114 matrix_eq_zero_lem_168) hx
  have hΦ := hf F _ K D W x J u inf_place_fld_8 κ₁ S hx0 hk'
  obtain ⟨ν, L, hν, hL'⟩ := hm hM F k s r x V _ S J hk hx0 h_le_hyp_8720.dual hΦ artin_galois_eq_lem_4258
  exact hp hF hB hBD hQ hP hD hc F K k s r D W T θ y g 𝓛 c x V A J u inf_place_fld_8 κ₁ S ν L hk hs0 hK h_step_hyp_27566
    h_eq_hyp_5894 hKW hθ hT h_nat_deg_le_hyp_114 hL h_le_hyp_8720 matrix_eq_zero_lem_168 hx artin_galois_eq_lem_4258 (hq F s r g 𝓛 c x V A hL (by omega) h_le_hyp_8720) hk' hν hL'

end Arithmetic2.FixedDegree

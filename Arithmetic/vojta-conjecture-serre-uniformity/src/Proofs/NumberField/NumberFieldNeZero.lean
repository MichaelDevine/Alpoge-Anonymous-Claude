module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField25

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module

theorem ne_zero_of_number_field_lem_9 {L : Type} [Field L] [NumberField L] (x : L) :
    {v : HeightOneSpectrum (𝓞 L) | aux_sym_7900 v x ≠ 0}.Finite := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · convert Set.finite_empty
    ext v
    simp [aux_sym_7900]
  refine ((HeightOneSpectrum.Support.finite (𝓞 L) x).union
    (HeightOneSpectrum.Support.finite (𝓞 L) x⁻¹)).subset ?_
  intro v aux_sym_6589
  simp only [Set.mem_ofPred_eq] at aux_sym_6589
  have h1 : v.valuation L x ≠ 1 := by
    intro h
    apply aux_sym_6589
    simp [aux_sym_7900, h]
  have h0 : v.valuation L x ≠ 0 := by simpa using hx
  rcases lt_or_gt_of_ne h1 with h | h
  · right
    change 1 < v.valuation L x⁻¹
    rw [map_inv₀]
    exact one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h0, h⟩
  · left
    exact h

end AuxNs3019

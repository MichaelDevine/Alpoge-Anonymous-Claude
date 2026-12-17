module
public import Proofs.NumberField.NumberFieldPlaceFinrank9
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1866

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

private lemma aux_mem_lem_385 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : aux_sym_7900 v x ≠ 0) :
    v ∈ HeightOneSpectrum.Support (𝓞 F) x ∪ HeightOneSpectrum.Support (𝓞 F) x⁻¹ := by
  have h1 : v.valuation F x ≠ 1 := by
    intro h1
    exact h (by simp [aux_sym_7900, h1])
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  simp only [HeightOneSpectrum.Support, Set.mem_union, Set.mem_ofPred_eq, map_inv₀]
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · exact Or.inr (one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h0, hlt⟩)
  · exact Or.inl hgt

theorem aux_lem_15350 : numberFieldDef_177 := by
  intro F _ _ x hx
  exact ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset
    fun _ aux_sym_6589 => aux_mem_lem_385 hx aux_sym_6589

end aux_sym_5167.AuxNs1866

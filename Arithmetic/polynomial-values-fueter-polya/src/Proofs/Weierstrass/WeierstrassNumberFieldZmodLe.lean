module
public import Proofs.Weierstrass.WeierstrassNumberFieldAlgHomNeZero
public import Proofs.Weierstrass.WeierstrassNumberFieldAlgHomLt

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
variable {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} {P : HeightOneSpectrum (𝓞 L)}
  {u : L} {W : WeierstrassCurve L}
  {e : open Classical in (Fin 2 → ZMod p) →+ W.toAffine.Point} {ρ : Option (ZMod p) → F}

theorem aux_le_lem_9791 (hD : WeierstrassNumberFieldAlgHomStruct p v P u W e ρ) :
    (p : ℤ) ≤ 24 * aux_sym_7900 v (p : F) + 1 := by
  classical
  by_cases h : ∃ σ ∈ aux_sym_6768 F P, σ u = u ∧ ∃ c : ZMod p, c ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 ∧
      ∀ a, σ ((e a).xRep 0) = (e (c • a)).xRep 0
  · have h₁ := le_of_zmod_lem_8 hD h
    have h₂ := hD.aux_sym_1394
    omega
  · refine aux_le_lem_10093 hD fun σ hσ hu a => ?_
    obtain ⟨c, hc0, hc⟩ := hD.scalar σ hσ hu
    rw [hc a]
    by_cases h1 : c = 1
    · rw [h1, one_smul]
    by_cases hm1 : c = -1
    · rw [hm1, neg_one_smul, map_neg, Affine.Point.xRep_neg]
    exact absurd ⟨σ, hσ, hu, c, hc0, h1, hm1, hc⟩ h

end AuxNs3019

module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixLe

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem ring_hom_lt_of_alg_hom_zmod_lem (f : Frame W p L)
    (w : HeightOneSpectrum (𝓞 L)) (hw : aux_sym_7900 w (6 * p : L) = 0) (s : L ≃ₐ[ℚ] L) (a : F →+* L)
    (h_step_26083 : 0 ≤ aux_sym_7900 w (a (aux_sym_4971 W)))
    (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) (k : Fin 3) {v : Fin 2 → ZMod p}
    (aux_sym_6589 : v ≠ 0) :
    w.valuation L (f.ξ ((s : L →+* L).comp a) k (f.S s a *ᵥ v) - f.ξ a k v) < 1 := by
  have h := hs _ (le_of_ring_hom_zmod_lem_3 f w hw a h_step_26083 k aux_sym_6589)
  rwa [f.aux_sym_10310] at h

end AuxNs3019.AuxNs273

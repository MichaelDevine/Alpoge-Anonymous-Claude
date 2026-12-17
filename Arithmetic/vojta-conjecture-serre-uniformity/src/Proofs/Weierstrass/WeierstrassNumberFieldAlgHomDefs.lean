module
public import Proofs.Weierstrass.WeierstrassNumberFieldValuation3

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField WeierstrassCurve Module

open Classical in
structure WeierstrassNumberFieldAlgHomStruct {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F))
    (P : HeightOneSpectrum (𝓞 L)) (u : L) (W : WeierstrassCurve L)
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) (ρ : Option (ZMod p) → F) : Prop where
  aux_sym_10850 : 5 ≤ p
  good : WeierstrassValuationStruct (P.valuation L) W
  injective : Function.Injective e
  aux_sym_1832 : ∀ r : F, aux_sym_7900 P (algebraMap F L r) = Nat.card (aux_sym_6768 F P) * aux_sym_7900 v r
  ratio : ∀ c, algebraMap F L (ρ c) = weierstrassFinsetProdDef W p (e (zmodOptionDef_5 p c))
  sum_fld : ∑ c, aux_sym_7900 v (ρ c) = -12 * aux_sym_7900 v (p : F)
  aux_sym_10210 : ∀ c, aux_sym_7900 v (ρ c) ≤ 0
  aux_sym_1394 : 0 < aux_sym_7900 v (p : F)
  scalar : ∀ σ ∈ aux_sym_6768 F P, σ u = u →
    ∃ c : ZMod p, c ≠ 0 ∧ ∀ a, σ ((e a).xRep 0) = (e (c • a)).xRep 0
  card_le : Nat.card (aux_sym_6768 F P) ≤
    12 * Nat.card ↥(aux_sym_6768 F P ⊓ MulAction.stabilizer (L ≃ₐ[F] L) u)

end AuxNs3019

module

public import Proofs.Weierstrass.WeierstrassNumberFieldAlgHom

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

theorem aux_lem_33330 : weierstrassAlgHomDef_7 := by
  classical
  intro F K K' _ _ _ _ _ W f p T
  have hc (x : K) : aux_sym_6085 (W.baseChange K') (f x) = f (aux_sym_6085 (W.baseChange K) x) := by
    simp [aux_sym_6085, baseChange, map_ofNat]
  have hx (P : (W.baseChange K).toAffine.Point) :
      (Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
    cases P
    exacts [(map_one f).symm, rfl]
  have hk (k : ℕ) : aux_sym_6085 (W.baseChange K') ((k • Affine.Point.map (W' := W) f T).xRep 0) =
      f (aux_sym_6085 (W.baseChange K) ((k • T).xRep 0)) := by
    rw [← map_nsmul, hx, hc]
  have hΔ : (W.baseChange K').Δ = f (W.baseChange K).Δ := by simp [baseChange]
  simp only [weierstrassFinsetProdDef, map_div₀, map_pow, map_prod, hk, hΔ]

end AuxNs3019

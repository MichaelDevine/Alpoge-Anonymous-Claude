module
public import Proofs.MvPolynomial.MvpolyPolyRingHom15
import Proofs.Submodule.SubmoduleIdealRingHomEq
import Proofs.Prime.PrimeDefs
import Proofs.MvPolynomial.MvpolyPrimeEvalEq

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs4388
open MvPolynomial AuxNs60

public theorem aux_lem_31512 : mvpolyRingHomAlgHomDef_12 := by
  intro p _ σ S _ _ P x ξ
  have ring := aux_lem_19573 aux_lem_30552
  obtain ⟨V, _, first, second, hj, hb⟩ := ring p S 1
  choose v aux_sym_6589 using fun j => hb.2 (x (algebraMap (MvPolynomial σ ℤ) P.Ring (X j)), ξ j)
  let h := eval₂Hom (Int.castRingHom V) v
  have e : ∀ a, first (h a) = x.comp (algebraMap _ P.Ring) a := fun a => RingHom.congr_fun (f := first.comp h)
    (MvPolynomial.ringHom_ext (fun r => by simp) fun j => by simpa [h] using congrArg Prod.fst (aux_sym_6589 j)) a
  obtain ⟨δ, h₁, h₂⟩ := aux_lem_24276 ring p (MvPolynomial σ ℤ) P.Ring S x 1 (fun a => second (h a))
    ⟨fun a b => by rw [map_add, hj.map_add, e, e], fun a b => by rw [map_mul, hj.map_mul, e, e]⟩
  exact ⟨δ, h₁, fun j => by simpa [h, h₂] using congrArg Prod.snd (aux_sym_6589 j)⟩

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs4388

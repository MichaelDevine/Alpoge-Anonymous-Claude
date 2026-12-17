import Proofs.Valuation.ValuationMatrixDet
import Proofs.Valuation.ValuationAlgHomNnrealNeZero
import Proofs.Valuation.ValuationAlgHomNnreal4

namespace aux_sym_5167.AuxNs6291.AuxNs6143

open Module AuxNs253
open scoped Classical NNReal

theorem SubmoduleNnrealNs.fin (cl : AuxNs2638) {L : Type} [Field L] (S : AuxNs5357 L) (n : ℤ) (E : ∀ i, AuxNs84 L (S.K i)) :
    Module.Finite L (S.aux_sym_4509 n E) :=
  have : Module.Finite L (Submodule.pi Set.univ fun i => (S.X i).R n (n • S.aux_sym_5043 i + E i)) :=
    Module.Finite.iff_fg.2 (Submodule.fg_pi fun _ => Module.Finite.iff_fg.1 (cl.fld_1753 _ _ _))
  Submodule.finiteDimensional_of_le (S₂ := Submodule.pi Set.univ fun i => (S.X i).R n (n • S.aux_sym_5043 i + E i))
    (Submodule.span_le.2 fun _ hq i _ => hq.1 i)

theorem aux_lem_9228 : auxDef_5622 := by
  intro cl sk aux_sym_8265 L _ S n E T hE h1 h2 h3
  have dg : ∀ i, (n • (S.X i).K + (n • S.aux_sym_5043 i + E i)).aux_sym_377 = n * S.d i + (E i).aux_sym_377 := fun i => by
    rw [← add_assoc, ← smul_add, AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, AuxNs5357.d]
  refine ⟨SubmoduleNnrealNs.fin cl S n E, (aux_sym_8265 L S ((-1) ^ n) _ (fun β => S.gen β ^ n) T (by rw [← mul_zpow]; simp)
    (fun β hβ => ⟨zpow_ne_zero _ ((sk L S).2.2.1 β).1, ?_⟩) h2 (fun i hi => ?_) fun i hi => ?_).trans
    (Finset.sum_congr rfl fun i _ => ?_)⟩
  · rw [β.2.aux_eq_lem_11419 cl.aux_sym_7194 ((sk L S).2.2.1 β).1, ((sk L S).2.2.1 β).2]
    simp [hE β hβ, mul_add]
  · rw [dg, (h1 i hi).1, (h1 i hi).2.1]
    have := (h1 i hi).2.2
    omega
  · rw [dg]
    linarith [h3 i hi]
  · rw [dg]
    ring

end aux_sym_5167.AuxNs6291.AuxNs6143

import Proofs.MatrixLinear.WCoreArithmeticNs134
import Proofs.MatrixLinear.CoreArithmeticNs1616MvpolyPolyDeriv

open SmoothHypersurfaces.EffectiveForm
namespace ProjectiveVarieties.W

theorem computable_card_eq_lem : CoreArithmeticNs14 → IsComputableEqPred14 → IsPolyNatDegTotDegExistsPred := fun _ e =>
  ⟨fun σ => (σ * σ + 1) ^ σ, ((e _ _).2 ((e _ _).2 ((e _ _).2 Computable.id Computable.id).2.1 (Computable.const 1)).1 Computable.id).2.2.1,
    fun σ c h _ _ _ _ _ _ G x t => CoreArithmeticNs1616.ideal_exists_of_prime_lem σ ((Fintype.card_fin c).trans_le h) G x t⟩
end ProjectiveVarieties.W

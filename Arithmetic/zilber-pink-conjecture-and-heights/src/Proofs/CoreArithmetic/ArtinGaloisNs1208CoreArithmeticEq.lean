import Proofs.CoreArithmetic.MatrixLinearNs832CoreArithmeticLe
import Proofs.ArtinGalois.CombinatoricsGraphNs618InjEq352
import Proofs.SchemesCurves.ArtinGaloisNs1208SchemesCurvesEq
set_option autoImplicit false
namespace PureShimura.MatrixLinearNs832.ArtinGaloisNs1208
open PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs

theorem core_arithmetic_eq_lem_5624 : IsCoreArithmeticLePred26 := fun T m V _ _ A A' l ⟨le, e⟩ a b => by
  have l' : m.ConvexMeasureSitesNs A' := ⟨l.1, l.2.1, l.2.2⟩
  refine ⟨m.artin_galois_le_lem_568 b, fun c hc s hs => schemes_curves_finite_lem_24 _ (fun f h => m.val_exists_lem_148.2 ((m.val_exists_lem_148.1 h).imp_left fun u g v => u g (a v))) le
    (fun x h hx => m.val_exists_lem_148.2 ⟨fun g u => hx (T.ρ g).toRingEquiv (fun y k => ⟨l'.artin_galois_exists_of_submodule_lem V (b u) k, ?_⟩) fun y k => (m.val_exists_lem_148.1 k).1 g u,
      (m.val_exists_lem_148.1 h).2⟩) s (e c hc s hs)⟩
  rw [show (T.ρ g).toRingEquiv.symm y = T.ρ g⁻¹ y from (RingEquiv.symm_apply_eq _).2 (artin_galois_eq_lem_12 g y).symm]
  exact l'.artin_galois_exists_of_submodule_lem V (inv_mem (b u)) k

end PureShimura.MatrixLinearNs832.ArtinGaloisNs1208

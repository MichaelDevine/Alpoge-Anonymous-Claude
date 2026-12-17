import Proofs.Convex.ConvexGaloisIntermediateField
import Proofs.Polynomial.PolyMatrixRingHomMem
set_option autoImplicit false

namespace aux_sym_4033
open MvPolynomial
theorem aux_lem_25655 : derivationMvpolyMatrixDef_4 → aux_sym_6479 → mvpolyDef_136 := fun aux_sym_6682 sh n d L _ F d3 ho aux_sym_10448 => PolyMatrixNs8.fin fun Γ i j h inj => by
  obtain ⟨Ω, _, π, O, c, o⟩ := PolyMatrixNs8.aux_sym_308 inj
  have a : subst Γ.val (map (Pi.constRingHom ℕ L) F) = map (Pi.constRingHom ℕ L) F := MvPolynomial.ext _ _ fun α => funext fun m => by
    obtain ⟨g, q, e⟩ := h m
    have u : map (Pi.evalRingHom (fun _ => L) m) (map (Pi.constRingHom ℕ L) F) = F := (map_map _ _ F).trans (map_id F)
    have v := ((aux_sym_6682 n _ (map (Pi.constRingHom ℕ L) F)).2.2.2.2.2.1 L (Pi.evalRingHom (fun _ => L) m)).1 Γ.val
    rw [e, u, show subst g.val F = F from q] at v
    exact (coeff_map (Pi.evalRingHom (fun _ => L) m) _ α).symm.trans ((congrArg (·.coeff α) (v.trans u.symm)).trans (coeff_map (Pi.evalRingHom (fun _ => L) m) _ α))
  have b := ((aux_sym_6682 n _ (map (Pi.constRingHom ℕ L) F)).2.2.2.2.2.1 Ω π).1 Γ.val
  rw [a, map_map] at b
  have g : AuxNs6688 O (map (π.comp (Pi.constRingHom ℕ L)) F) :=
    ⟨map ((π.comp (Pi.constRingHom ℕ L)).codRestrict O c) F, map_map _ _ F, ((aux_sym_6682 n L F).2.2.2.2.2.1 O _).2.2.2.2 aux_sym_10448⟩
  exact o (sh n d Ω O _ (Matrix.GeneralLinearGroup.map π Γ) d3 (ho.map _) g ((congrArg (AuxNs6688 O) b).mp g) i j).1
end aux_sym_4033

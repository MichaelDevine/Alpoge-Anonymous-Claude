import Proofs.ArtinGalois.SmoothHypersurfacesCoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs1020ArtinGaloisExists
set_option autoImplicit false

namespace SmoothHypersurfaces
open MvPolynomial
theorem polynomial_rings_eq_lem_5744 : IsMvpolyPolyEqPred100 → MatrixLinearNs1664 → IsMvpolyPolyAbsLePred2 := fun artin_galois_le_lem_2234 sh n d L _ F d3 ho matrix_linear_le_lem_2338 => CoreArithmeticNs1020.fin fun Γ i j h inj => by
  obtain ⟨Ω, _, π, O, c, o⟩ := CoreArithmeticNs1020.artin_galois_exists_lem_16 inj
  have a : subst Γ.val (map (Pi.constRingHom ℕ L) F) = map (Pi.constRingHom ℕ L) F := MvPolynomial.ext _ _ fun α => funext fun m => by
    obtain ⟨g, q, e⟩ := h m
    have u : map (Pi.evalRingHom (fun _ => L) m) (map (Pi.constRingHom ℕ L) F) = F := (map_map _ _ F).trans (map_id F)
    have v := ((artin_galois_le_lem_2234 n _ (map (Pi.constRingHom ℕ L) F)).2.2.2.2.2.1 L (Pi.evalRingHom (fun _ => L) m)).1 Γ.val
    rw [e, u, show subst g.val F = F from q] at v
    exact (coeff_map (Pi.evalRingHom (fun _ => L) m) _ α).symm.trans ((congrArg (·.coeff α) (v.trans u.symm)).trans (coeff_map (Pi.evalRingHom (fun _ => L) m) _ α))
  have b := ((artin_galois_le_lem_2234 n _ (map (Pi.constRingHom ℕ L) F)).2.2.2.2.2.1 Ω π).1 Γ.val
  rw [a, map_map] at b
  have g : ArtinGaloisNs3078 O (map (π.comp (Pi.constRingHom ℕ L)) F) :=
    ⟨map ((π.comp (Pi.constRingHom ℕ L)).codRestrict O c) F, map_map _ _ F, ((artin_galois_le_lem_2234 n L F).2.2.2.2.2.1 O _).2.2.2.2 matrix_linear_le_lem_2338⟩
  exact o (sh n d Ω O _ (Matrix.GeneralLinearGroup.map π Γ) d3 (ho.map _) g ((congrArg (ArtinGaloisNs3078 O) b).mp g) i j).1
end SmoothHypersurfaces

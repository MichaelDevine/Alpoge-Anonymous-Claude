import Proofs.ArtinGalois.SmoothHypersurfacesCoreArithmeticLe
import Proofs.ArtinGalois.ArtinGaloisNs2012CoreArithmeticEq

set_option autoImplicit false
open Polynomial
namespace SmoothHypersurfaces

theorem artin_galois_mem_lem_890 : IsArtinGaloisExistsPred220 → GaloisStruct := by
  intro mvpolyPolyDef_182 k Ω _ _ _ _ _ _ _ T hT
  have hS : (⋃ t ∈ T, t.denom.rootSet ℂ).Finite := hT.biUnion fun t _ => rootSet_finite _ _
  obtain ⟨s, hs⟩ := mvpolyPolyDef_182 _ hS
  refine ⟨s, fun M _ _ hM => ?_⟩
  letI : Algebra k[X] M := ((algebraMap (RatFunc k) M).comp (algebraMap k[X] (RatFunc k))).toAlgebra
  haveI : IsScalarTower k[X] (RatFunc k) M := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower k k[X] M := IsScalarTower.of_algebraMap_eq fun c =>
    (IsScalarTower.algebraMap_apply k (RatFunc k) M c).trans
      (congrArg (algebraMap (RatFunc k) M) (IsScalarTower.algebraMap_apply k k[X] (RatFunc k) c))
  obtain ⟨B, _, _, ρ, x, h1, h2, h3, h4⟩ := ArtinGaloisNs2012.SchemesCurvesNs32 k M
  obtain ⟨g, hg⟩ := hs k B _ ρ x ⟨h1, h2, fun φ g hφ h => (h3 φ g h).elim id fun ⟨O, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ =>
    hM O (fun t ht => matrix_linear_le_lem_2040 t fun e => hφ (Set.mem_iUnion₂.2 ⟨t, ht, (mem_rootSet_of_ne t.denom_ne_zero).2 e⟩)) g polynomial_rings_le_lem_1078⟩
  refine ⟨g, fun y hy => ?_⟩
  obtain ⟨b, q, μ, q0, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩ := h4 y
  obtain ⟨p, hp⟩ := hg b fun i => abelian_heights_eq_lem_2914 _ (hy i)
  have := ArtinGaloisNs2012.IsAbelianHeightsLePred24 k Ω _ hS μ m1 p (fun t ht => by
    obtain ⟨φ, e1, e2⟩ := hp t ht
    have h := val_fld_1812 φ
    rwa [e1, e2] at h) ((q • y : M) : Ω) ((IntermediateField.minpoly_eq (q • y : M)).symm.trans log_sum_prod_exists_lem)
  have e : (y : Ω) = q⁻¹ • ((q • y : M) : Ω) := (inv_smul_smul₀ q0 (y : Ω)).symm
  rw [e]
  exact (absDef_272 k Ω).smul_mem this

end SmoothHypersurfaces

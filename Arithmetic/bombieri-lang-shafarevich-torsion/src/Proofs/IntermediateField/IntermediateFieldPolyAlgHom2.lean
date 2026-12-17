import Proofs.Convex.ConvexGaloisIntermediateField
import Proofs.Galois.GaloisIntermediateFieldPolyLt

set_option autoImplicit false
open Polynomial
namespace aux_sym_4033

theorem aux_lem_21485 : polyAlgHomComplexDef → galoisIntermediateFieldAlgHomDef := by
  intro aux_sym_1403 k Ω _ _ _ _ _ _ _ T hT
  have hS : (⋃ t ∈ T, t.denom.rootSet ℂ).Finite := hT.biUnion fun t _ => rootSet_finite _ _
  obtain ⟨s, hs⟩ := aux_sym_1403 _ hS
  refine ⟨s, fun M _ _ hM => ?_⟩
  letI : Algebra k[X] M := ((algebraMap (RatFunc k) M).comp (algebraMap k[X] (RatFunc k))).toAlgebra
  haveI : IsScalarTower k[X] (RatFunc k) M := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower k k[X] M := IsScalarTower.of_algebraMap_eq fun c =>
    (IsScalarTower.algebraMap_apply k (RatFunc k) M c).trans
      (congrArg (algebraMap (RatFunc k) M) (IsScalarTower.algebraMap_apply k k[X] (RatFunc k) c))
  obtain ⟨B, _, _, ρ, x, h1, h2, h3, h4⟩ := GaloisIntermediateFieldNs11.AuxNs334 k M
  obtain ⟨g, hg⟩ := hs k B _ ρ x ⟨h1, h2, fun φ g hφ h => (h3 φ g h).elim id fun ⟨O, aux_sym_9003, aux_sym_6212⟩ =>
    hM O (fun t ht => aux_sym_9003 t fun e => hφ (Set.mem_iUnion₂.2 ⟨t, ht, (mem_rootSet_of_ne t.denom_ne_zero).2 e⟩)) g aux_sym_6212⟩
  refine ⟨g, fun y hy => ?_⟩
  obtain ⟨b, q, μ, q0, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ := h4 y
  obtain ⟨p, hp⟩ := hg b fun i => aux_sym_9946 _ (hy i)
  have := GaloisIntermediateFieldNs11.aux_sym_2745 k Ω _ hS μ m1 p (fun t ht => by
    obtain ⟨φ, e1, e2⟩ := hp t ht
    have h := aux_sym_3185 φ
    rwa [e1, e2] at h) ((q • y : M) : Ω) ((IntermediateField.minpoly_eq (q • y : M)).symm.trans aux_sym_1112)
  have e : (y : Ω) = q⁻¹ • ((q • y : M) : Ω) := (inv_smul_smul₀ q0 (y : Ω)).symm
  rw [e]
  exact (intermediateFieldDef_33 k Ω).smul_mem this

end aux_sym_4033

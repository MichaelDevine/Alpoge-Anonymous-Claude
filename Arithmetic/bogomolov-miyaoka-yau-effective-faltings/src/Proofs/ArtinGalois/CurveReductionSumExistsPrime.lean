module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3446Part2
public import Proofs.CoreArithmetic.CurveReductionMapCoreArithmetic2662
public import Proofs.ArtinGalois.CurveReductionWittSubspace150
import all Proofs.ArtinGalois.CurveReductionWittSubspace150

@[expose] public section

noncomputable section

open PlacedTensorLiouville ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module Arithmetic2.V.EffectiveForm
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {s : ArtinGaloisNs502} {φ A : Type} [CommRing A] {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ}
include hG

theorem CoreArithmeticNs3828.ArtinGaloisNs2492.sum_exists_of_prime_lem_2 {u : CoreArithmeticNs1012 s A} {t : CoreArithmeticNs3828 s φ A} {c : CoreArithmeticStruct222 s φ}
    (hu : u.ArtinGaloisNs2492) (ht : t.ArtinGaloisNs2492 c u) (IsPolyCoeffNatDegLePred6 : t.CoreArithmeticNs3446 (coreArithmeticDef_2662 A) (G^[i] b)) :
    ∃ D ≤ G^[i + 5] b, ∀ (p : ℕ) [Fact p.Prime] (f : φ), ∀ η ∈ c.lines f, ∀ β : CoreArithmeticStruct444 s.σ.g → ℕ,
      ∃ Q ∈ WittSubspaceNs32.submoduleDef_124 (wittSubspaceDef_150 p (t.core_arithmetic_le_lem_12 c u f)) (D * (∑ l, β l + 1)),
        ∀ (x : ArtinGaloisNs1010 p A) (C : IsMvpolyPolyInfPlaceExistsPred4 (u.schemesCurvesDef_528 x.combinatoricsGraphDef_30).core),
          Algebra.trace (MatrixLinearNs370.AlgClosureLoc6 p)⟮(u.schemesCurvesDef_528 x.combinatoricsGraphDef_30).schemesCurvesDef_380 C η⟯ C.K
              (∏ l, (u.schemesCurvesDef_528 x.combinatoricsGraphDef_30).artin_galois_prop_lem_426 C ((t.schemesCurvesDef_528 x.combinatoricsGraphDef_30).scale f) η l ^ β l) =
            aeval (AdjoinSimple.gen (MatrixLinearNs370.AlgClosureLoc6 p) ((u.schemesCurvesDef_528 x.combinatoricsGraphDef_30).schemesCurvesDef_380 C η))
              (Q.map (Pi.evalRingHom (fun _ => MatrixLinearNs370.AlgClosureLoc6 p) x)) := by
  classical
  set B := G^[i + 1] b with hB
  have hB₁ : ∀ f η c k, (((t.table f η).χ c).coeff k).natDegree ≤ B := fun f η c k =>
    (nat_deg_le_lem_46 _).symm.trans_le (IsSubadditiveTensorNorm.coeff_abs_le_of_finrank_lem (coreArithmeticDef_2662 A).witt_subspace_eq_of_mvpoly_poly_lem hG ((IsPolyCoeffNatDegLePred6.table f η).eqn c) k)
  have hB₂ : ∀ f η γ, ((t.table f η).τ γ).natDegree ≤ B := fun f η γ =>
    hG.up ((nat_deg_le_lem_46 _).symm.trans_le ((IsPolyCoeffNatDegLePred6.table f η).trace γ)) (by omega)
  have hD : 1 + (B + B) ≤ G^[i + 5] b := by
    have h₂ : B + B ≤ G^[i + 2] b := hG.log_le_lem_14 (i := i + 1) le_rfl le_rfl
    have h₃ : B + B + 1 ≤ G^[i + 3] b := hG.combinatorics_graph_le_lem_26 (i := i + 2) h₂
    exact hG.up (i := i + 3) (by omega) (by omega)
  refine ⟨1 + (B + B), hD, fun p _ f η hη β => ?_⟩
  have IsConvexMeasureExistsPred82 : (t.table f η).coeffDef_2 ⊆ t.core_arithmetic_le_lem_12 c u f := fun a ha =>
    Set.mem_insert_of_mem _ (Set.mem_biUnion hη ha)
  have h_eq_hyp_6184 := ht f η hη
  have hn := s.deg_abs_le_lem_2 η
  obtain ⟨Q, hQ, h_step_hyp_59266⟩ := sum_prod_exists_of_coeff_nat_deg_lem ((wittSubspaceDef_948 p (t.core_arithmetic_le_lem_12 c u f)).coreArithmeticDef_1730 1) hn.le
    (χ := fun c => ((t.table f η).χ c).map (mapRingHom (IsWittSubspaceLtPred p)))
    (τ := fun γ => ((t.table f η).τ γ).map (IsWittSubspaceLtPred p))
    (c₀ := ((1 + (B + B) : ℕ) : ℤ)) (c₁ := ((1 + (B + B) : ℕ) : ℤ)) (by positivity)
    (fun c => by rw [coeff_map, (h_eq_hyp_6184.monic c).1, map_one])
    (fun c => natDegree_map_le.trans (h_eq_hyp_6184.monic c).2)
    (fun c k _ => by
      rw [coeff_map, coe_mapRingHom]
      exact artin_galois_mem_of_prime_coeff_lem (hB₁ f η c k) (by push_cast; omega)
        fun e => IsConvexMeasureExistsPred82 (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, ⟨(e, k), rfl⟩⟩)))
    (fun γ => artin_galois_mem_of_prime_coeff_lem (hB₂ f η γ) (by push_cast; omega)
      fun e => IsConvexMeasureExistsPred82 (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, ⟨e, rfl⟩⟩))) β
  have hQ' : Q ∈ ((wittSubspaceDef_948 p (t.core_arithmetic_le_lem_12 c u f)).coreArithmeticDef_1730 1).F ((1 + (B + B)) * (∑ l, β l + 1) : ℕ) 0 :=
    ((wittSubspaceDef_948 p (t.core_arithmetic_le_lem_12 c u f)).coreArithmeticDef_1730 1).mono (le_of_eq (by push_cast; ring)) le_rfl hQ
  refine ⟨Q, artin_galois_mem_of_prime_lem_52 hQ', fun x C => ?_⟩
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (Pi.evalRingHom (fun _ => MatrixLinearNs370.AlgClosureLoc6 p) x).comp (IsWittSubspaceLtPred p) = x.combinatoricsGraphDef_30 :=
    RingHom.ext fun _ => rfl
  have hu' : (u.schemesCurvesDef_528 x.combinatoricsGraphDef_30).ArtinGaloisNs2492 := CoreArithmeticNs1012.ArtinGaloisNs2492.map (f := x.combinatoricsGraphDef_30) hu
  have hh := CoreArithmeticNs1012.ArtinGaloisNs2492.matrix_linear_prop_lem_1154 (C := C) hu' (ht.map hu x.combinatoricsGraphDef_30 f η hη)
  refine h_step_hyp_59266 _ _ (Pi.evalRingHom _ x) _ _ (fun c' => ?_) (fun γ => ?_)
  · rw [Polynomial.map_map, mapRingHom_comp, matrix_linear_eq_of_mvpoly_poly_lem_12]
    exact hh.eqn c'
  · rw [Polynomial.map_map, matrix_linear_eq_of_mvpoly_poly_lem_12]
    exact hh.trace γ

end Arithmetic2.CurveReduction

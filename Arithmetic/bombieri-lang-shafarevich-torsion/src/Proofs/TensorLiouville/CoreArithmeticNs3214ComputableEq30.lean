import Proofs.ConvexMeasure.ProjectiveVarietiesWittSubspaceExists
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace ComplexAnalyticNs70
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {k : ℕ}

theorem computable_eq_lem_30 {j : ℕ} (f : Fin (j + 1) → Matrix (Fin k) (Fin k) ℂ) (x : Fin k → ℂ) :
    (List.ofFn f).prod *ᵥ x = f 0 *ᵥ ((List.ofFn fun i : Fin j => f i.succ).prod *ᵥ x) := by
  rw [List.ofFn_succ, List.prod_cons, mulVec_mulVec]

theorem mvpoly_poly_eq_lem_20 (f : Fin 0 → Matrix (Fin k) (Fin k) ℂ) (x : Fin k → ℂ) : (List.ofFn f).prod *ᵥ x = x := by
  rw [List.ofFn_zero, List.prod_nil, one_mulVec]

theorem gen (θ : B → B →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) (x : B → Fin k → ℂ) (s : B) (j : ℕ) (v : Fin j → B) :
    GeneralPosition θ (fun _ => {x}) s fun t => (List.ofFn fun i => θ t (v i)).prod *ᵥ x t := by
  induction j with
  | zero =>
    simp only [mvpoly_poly_eq_lem_20]
    exact GeneralPosition.base x rfl
  | succ j ih =>
    simp only [computable_eq_lem_30]
    exact GeneralPosition.field _ (v 0) (ih fun i => v i.succ)

theorem euclid_norm_eq_lem_8 (β : Fin k → ℂ) : matrixNormSumDef β = ‖ev β‖ ^ 2 := (EuclideanSpace.norm_sq_eq (ev β)).symm

end ComplexAnalyticNs70

open ComplexAnalyticNs70 in
theorem tensor_liouville_eq_lem_294 : ConvexMeasureStruct46 → IsConvexMeasureEqPred88 fun _ J _ _ _ D => ConvexMeasureGenNs.witt_subspace_exists_lem_2 J D.ϑ ∧ ConvexMeasureGenNs.matrix_linear_eq_lem_192 J D.θ D.ϑ D.ν ∧ ConvexMeasureGenNs.artin_galois_prop_lem_1672 J D.ϑ := by
  intro o σ J J' _ _ D hD
  refine ⟨fun p U G G' P hc y hy v => ?_, fun p U G G' P hc y hy j v₀ v => ?_, fun p U G G' P hc y hy => ?_⟩
  all_goals obtain ⟨k, O, θ, x, polynomial_rings_eq_lem_7340, hi, h⟩ := o.ArtinGaloisNs1022 σ J J' D hD p U G G' P hc y hy
  · obtain ⟨-, -, ι, hι⟩ := h y polynomial_rings_eq_lem_7340
    have z := hi.nil y polynomial_rings_eq_lem_7340 (List.ofFn v) (by simp)
    rw [List.map_ofFn] at z
    rw [hι, show (List.ofFn fun i => θ y (v i)).prod = 0 from z, zero_mulVec]
    exact map_zero ι
  · obtain ⟨rk, nm, ι, hι⟩ := h y polynomial_rings_eq_lem_7340
    have a := ((o.M0 k).2 (θ y v₀) 0).2.2.2.2.1 ((List.ofFn fun i => θ y (v i)).prod *ᵥ x y)
    rw [euclid_norm_eq_lem_8, euclid_norm_eq_lem_8, ← mul_pow, nm] at a
    rw [hι, hι, computable_eq_lem_30, LinearIsometry.norm_map, LinearIsometry.norm_map]
    refine ((pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 a).trans ?_
    gcongr
    rw [Data2.ν, rk]
    exact le_add_of_nonneg_right (by positivity)
  · obtain ⟨C, A, Y, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := (o.C1 _ _ k O θ _ hi).1.frame y polynomial_rings_eq_lem_7340
    have ex : ∀ t, ∃ ι : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] ComplexAnalyticStruct16, t ∈ O → ∀ (j : ℕ) (v : Fin j → E p),
        mvpoly_poly_tot_deg_ne_zero_lem D.ϑ G' P t v = ι (ev ((List.ofFn fun i => θ t (v i)).prod *ᵥ x t)) := fun t => by
      by_cases ht : t ∈ O
      · exact (h t ht).2.2.imp fun _ h _ => h
      · exact (h y polynomial_rings_eq_lem_7340).2.2.imp fun _ _ h => (ht h).elim
    choose ι hι using ex
    have h_step_hyp_55344 : MatrixStruct64 (σ.r * σ.n) k O θ fun s => {z | s = y ∧ ∃ a, z = fun t => A t *ᵥ a} := by
      refine ⟨hi.isOpen, hi.comm, hi.nil, hi.matrixLinearDef_1292, fun s hs => ?_⟩
      by_cases e : s = y
      · subst e
        refine ⟨C, A, Y, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, ?_⟩
        rintro _ ⟨-, a, rfl⟩
        exact polynomial_rings_le_lem_1128.eventually_nhds.mono fun t d => (differentiableAt_const a).congr_of_eventuallyEq
          (d.mono fun t d => by
            dsimp only
            rw [mulVec_mulVec, d.1, one_mulVec])
      · obtain ⟨C, A, Y, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, -⟩ := hi.frame s hs
        exact ⟨C, A, Y, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, fun _ m => (e m.1).elim⟩
    refine ⟨k, fun t => (ι t).toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℂ (Fin k → ℂ)).symm.toLinearMap ∘ₗ (A t).mulVecLin,
      fun a b => ?_, fun a b e => ?_, fun j v => ⟨_, o.CoreArithmeticNs3034 _ _ _ _ (polynomial_rings_exists_lem_148 _ (ComplexAnalyticNs70.gen θ x y j v)), ?_⟩⟩
    · exact (((o.C1 _ _ k O θ _ h_step_hyp_55344).2 y polynomial_rings_eq_lem_7340).2 _ ⟨rfl, a, rfl⟩ _ ⟨rfl, b, rfl⟩).congr
        (.of_forall fun t => ((ι t).inner_map_map _ _).symm)
    · have e' : ev (A y *ᵥ a) = ev (A y *ᵥ b) := (ι y).injective e
      rw [a2, one_mulVec, one_mulVec] at e'
      exact congrArg WithLp.ofLp e'
    · filter_upwards [polynomial_rings_le_lem_1128, hi.isOpen.mem_nhds polynomial_rings_eq_lem_7340] with t d ht
      refine (hι t ht j v).trans (congrArg (fun u => ι t (ev u)) ?_)
      change _ = A t *ᵥ ((Y t)ᴴ *ᵥ _)
      rw [mulVec_mulVec _ (A t), mul_eq_one_comm.1 d.1, one_mulVec]

end ProjectiveVarieties.CoreArithmeticNs3214

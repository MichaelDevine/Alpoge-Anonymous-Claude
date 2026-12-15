module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2
public import Proofs.CoreArithmetic.DualPrimeExists30

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open Filter

theorem core_arithmetic_eq_lem_21046 : IsCoreArithmeticEqPred584 := by
  intro hG _ hL hN hV _ g M hM τ he hτ E _ _ x hx Θ hΘ
  obtain ⟨_, gen⟩ := hN g M hM τ he hτ E x hx
  have V := hV g M hM τ he hτ E x hx
  have prop_fld_1538 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (M : ℂ) ^ 2 := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hc ▸ pow_ne_zero _ prop_fld_1538
  have hs : Tendsto (fun z : Unit → Fin g → ℂ => c • z) (residual _) (residual _) :=
    tendsto_residual_of_isOpenMap (continuous_const_smul c) (isOpenMap_smul₀ hc0)
  obtain ⟨z, ⟨ev, matrix_linear_eq_of_mvpoly_poly_lem_12, -⟩, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, h_step_hyp_38134, -⟩ :=
    (dense_of_mem_residual ((gen Unit).and (hs.eventually (gen Unit)))).nonempty
  replace matrix_linear_eq_of_mvpoly_poly_lem_12 : CombinatoricsGraphAnalyticNs τ x (z ()) (ev ()) := matrix_linear_eq_of_mvpoly_poly_lem_12 ()
  replace h_step_hyp_38134 : CombinatoricsGraphAnalyticNs τ x (c • z ()) (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 ()) := h_step_hyp_38134 ()
  have h_step_hyp_32620 : ∀ {w : Fin g → ℂ}, MatrixLinearNs2484 τ M w → MatrixLinearNs2484 τ M (c • w) := by
    rintro w ⟨n, rfl⟩
    refine ⟨fun j => (M : ℤ) ^ 2 * n j, ?_⟩
    rw [convex_measure_exists_lem_240, convex_measure_exists_lem_240, ← Matrix.mulVec_smul]
    congr 1
    ext j
    simp [hc]
    ring
  obtain ⟨T, hT⟩ : ∃ T : (Unit → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ), ∀ y, T y = c • y () :=
    ⟨{ toFun := fun y => c • y ()
       map_add' := fun y y' => smul_add _ _ _
       map_smul' := fun a y => by
         simp only [Pi.smul_apply, RingHom.id_apply]
         exact smul_comm _ _ _ }, fun _ => rfl⟩
  have hper : ∀ y : Unit → Fin g → ℂ, (∀ j, MatrixLinearNs2484 τ M (y j)) → MatrixLinearNs2484 τ M (T y) := fun y hy => by
    rw [hT]
    exact h_step_hyp_32620 (hy ())
  have scale : ∀ {σ : ℂ ≃ₐ[ArtinGaloisStruct462] ℂ} {w w' : Fin g → ℂ}, ConvexMeasureNs1152 τ M σ w w' → ConvexMeasureNs1152 τ M σ (c • w) (c • w') := by
    intro σ w w' hm
    have key := hL g M hM τ he hτ g M τ Unit T hM he hτ hper σ (fun _ => w) (fun _ => w') fun _ => hm
    rwa [hT, hT] at key
  have hrange : ∀ y, matrix_linear_ne_zero_of_mvpoly_poly_lem_16 () y ∈ Set.range (ev ()) := fun y =>
    ((V _ _ matrix_linear_eq_of_mvpoly_poly_lem_12).2.2.2 _).2 fun σ hm => by
      have h1 := ((V _ _ h_step_hyp_38134).2.1 σ _).1 (scale hm)
      have h2 := (V _ _ h_step_hyp_38134).1 _ h1
      exact congrArg (fun f : E →ₐ[ArtinGaloisStruct462] ℂ => f y) h2
  obtain ⟨ν, hν⟩ := core_arithmetic_eq_lem_1416 (ev ()) (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 ()) hrange
  refine ⟨ν, fun a y => ?_⟩
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  obtain ⟨n, rfl⟩ : ∃ n : Fin g ⊕ Fin g → ℤ, (fun j => (n j : ZMod (M ^ 2))) = a :=
    ⟨fun j => (a j).val, funext fun j => by simp⟩
  have hva := hΘ.value n (z ()) (ev ()) matrix_linear_eq_of_mvpoly_poly_lem_12
  obtain ⟨σ, hσ⟩ := (hG E (ev ())).2 ((ev ()).comp (Θ.t fun j => (n j : ZMod (M ^ 2))))
  have h_zmod_eq_hyp_50 : (σ : ℂ →ₐ[ArtinGaloisStruct462] ℂ).comp (ev ()) = (ev ()).comp (Θ.t fun j => (n j : ZMod (M ^ 2))) :=
    AlgHom.ext hσ
  have hm : ConvexMeasureNs1152 τ M σ (z ()) (z () + convex_measure_exists_lem_240 τ fun j => n j / M) := by
    refine ((V _ _ matrix_linear_eq_of_mvpoly_poly_lem_12).2.1 σ _).2 ?_
    rw [h_zmod_eq_hyp_50]
    exact hva
  have h1 := ((V _ _ h_step_hyp_38134).2.1 σ _).1 (scale hm)
  have h2 : CombinatoricsGraphAnalyticNs τ x (c • (z () + convex_measure_exists_lem_240 τ fun j => n j / M)) (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 ()) := by
    refine ((V _ _ h_step_hyp_38134).2.2.1 _).2 ⟨fun j => -n j, ?_⟩
    have hsub : c • z () - c • (z () + convex_measure_exists_lem_240 τ fun j => n j / M) = -(c • convex_measure_exists_lem_240 τ fun j => n j / M) := by
      rw [smul_add]
      abel
    rw [hsub, convex_measure_exists_lem_240, convex_measure_exists_lem_240, ← Matrix.mulVec_smul, ← Matrix.mulVec_neg]
    congr 1
    ext j
    simp [hc]
    field_simp
  have h3 := (V _ _ h2).1 _ h1
  apply (ev ()).injective
  calc (ev ()) (Θ.t _ (ν y)) = σ (ev () (ν y)) := (hσ (ν y)).symm
    _ = σ (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 () y) := by rw [hν]
    _ = matrix_linear_ne_zero_of_mvpoly_poly_lem_16 () y := congrArg (fun f : E →ₐ[ArtinGaloisStruct462] ℂ => f y) h3
    _ = ev () (ν y) := (hν y).symm

end Arithmetic2.AbelianHeights.Dual

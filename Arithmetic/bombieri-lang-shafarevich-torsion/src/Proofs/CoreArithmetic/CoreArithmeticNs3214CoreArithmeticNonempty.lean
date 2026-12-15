import Proofs.ConvexMeasure.CoreArithmeticNs3214CoreArithmeticNs1920
import Proofs.MatrixLinear.CoreArithmeticNs3954ListsSwap

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.CoreArithmeticNs3214
open Module Complex
open scoped ComplexConjugate

theorem CoreArithmeticNs3954.core_arithmetic_nonempty_lem_2 {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
    [FiniteDimensional ℂ (E n →L[ℝ] ℂ)] (matrix_linear_le_lem_368 : ∀ q : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ, ∃ Q : V →L⋆[ℂ] V →L[ℂ] ℂ, ∀ u v, Q u v = q v u)
    {e : (E n →L[ℝ] ℂ) →ₗ[ℂ] End ℂ V} {c : Dual ℂ (E n →L[ℝ] ℂ) →ₗ[ℂ] End ℂ V} {o : V} (p : CoreArithmeticNs3954.CoreArithmeticNs228 e c o) : Nonempty (ConvexMeasureNs1070 n V) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : (E n →L[ℝ] ℂ) →ₗ⋆[ℂ] (E n →L[ℝ] ℂ), ∀ ξ, κ ξ = val_lt_lem_128 ξ :=
    ⟨{ toFun := val_lt_lem_128
       map_add' := fun x y => ContinuousLinearMap.ext fun z => map_add (starRingEnd ℂ) (x z) (y z)
       map_smul' := fun a x => ContinuousLinearMap.ext fun z => map_mul (starRingEnd ℂ) a (x z) }, fun _ => rfl⟩
  have convexMeasureDef_372 : ∀ ξ y, κ ξ y = conj (ξ y) := fun ξ y => by
    rw [hκ]
    rfl
  have IsCoreArithmeticLePred110 : ∀ ξ, κ (κ ξ) = ξ := fun ξ => ContinuousLinearMap.ext fun y => by rw [convexMeasureDef_372, convexMeasureDef_372, conj_conj]
  have artinGaloisDef_98 : ∀ (j : Fin n) (y : E n), mvpoly_poly_tot_deg_le_lem_236 j y = y j := fun _ _ => rfl
  obtain ⟨ev, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ : ∃ ev : E n → Dual ℂ (E n →L[ℝ] ℂ), ∀ X ξ, ev X ξ = ξ X :=
    ⟨fun X => { toFun := fun ξ => ξ X, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, fun _ _ => rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : Fin n → Dual ℂ (E n →L[ℝ] ℂ), ∀ j ξ, α j ξ = 1 / 2 * (ξ (Pi.single j 1) - I * ξ (Pi.single j I)) :=
    ⟨fun j => (1 / 2 : ℂ) • (ev (Pi.single j 1) - I • ev (Pi.single j I)), fun j ξ => by
      rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12, smul_eq_mul, smul_eq_mul]⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin n → Dual ℂ (E n →L[ℝ] ℂ), ∀ j ξ, β j ξ = 1 / 2 * (ξ (Pi.single j 1) + I * ξ (Pi.single j I)) :=
    ⟨fun j => (1 / 2 : ℂ) • (ev (Pi.single j 1) + I • ev (Pi.single j I)), fun j ξ => by
      rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12, smul_eq_mul, smul_eq_mul]⟩
  have h1 : ∀ j k, α j (mvpoly_poly_tot_deg_le_lem_236 k) = if k = j then 1 else 0 := fun j k => by
    rw [hα, artinGaloisDef_98, artinGaloisDef_98, Pi.single_apply, Pi.single_apply]
    split_ifs
    · rw [I_mul_I]
      ring
    · ring
  have h2 : ∀ j k, β j (κ (mvpoly_poly_tot_deg_le_lem_236 k)) = if k = j then 1 else 0 := fun j k => by
    rw [hβ, convexMeasureDef_372, convexMeasureDef_372, artinGaloisDef_98, artinGaloisDef_98, Pi.single_apply, Pi.single_apply]
    split_ifs
    · rw [map_one, conj_I, mul_neg, I_mul_I]
      ring
    · rw [map_zero]
      ring
  have h3 : ∀ j k, β j (mvpoly_poly_tot_deg_le_lem_236 k) = 0 := fun j k => by
    rw [hβ, artinGaloisDef_98, artinGaloisDef_98, Pi.single_apply, Pi.single_apply]
    split_ifs
    · rw [I_mul_I]
      ring
    · ring
  have dec : ∀ ξ : E n →L[ℝ] ℂ, ξ = ∑ j, (α j ξ • mvpoly_poly_tot_deg_le_lem_236 j + β j ξ • κ (mvpoly_poly_tot_deg_le_lem_236 j)) := fun ξ => ContinuousLinearMap.ext fun y => by
    rw [CoreArithmeticNs3954.split ξ y, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, hα, hβ, convexMeasureDef_372, artinGaloisDef_98, smul_eq_mul, smul_eq_mul]
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := p.matrixDef_10 κ IsCoreArithmeticLePred110 mvpoly_poly_tot_deg_le_lem_236 α β h1 h2 h3 dec
  obtain ⟨Q, hQ⟩ := matrix_linear_le_lem_368 q
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : End ℂ V →ₐ[ℂ] (V →L[ℂ] V), ∀ X u, Ψ X u = X u := ⟨(End.toContinuousLinearMap V).toAlgHom, fun _ _ => rfl⟩
  obtain ⟨e', he⟩ : ∃ e' : (E n →L[ℝ] ℂ) →L[ℂ] V →L[ℂ] V, ∀ ξ, e' ξ = Ψ (e ξ) :=
    ⟨LinearMap.toContinuousLinearMap (Ψ.toLinearMap ∘ₗ e), fun _ => rfl⟩
  have abs_mem_lem_212 : ∀ X Y, ev (X + Y) = ev X + ev Y := fun X Y => LinearMap.ext fun ξ => by rw [LinearMap.add_apply, matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12, map_add]
  have submodule_abs_mem_lem_20 : ∀ (r : ℝ) X, ev (r • X) = (r : ℂ) • ev X := fun r X => LinearMap.ext fun ξ => by
    rw [LinearMap.smul_apply, matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12, map_smul, real_smul, smul_eq_mul]
  have matrix_linear_le_lem_2338 : ∀ (r : ℝ) (Y : V →L[ℂ] V), (r : ℂ) • Y = r • Y := fun r Y => ContinuousLinearMap.ext fun u => Complex.coe_smul r (Y u)
  obtain ⟨i', hi⟩ : ∃ i' : E n →L[ℝ] V →L[ℂ] V, ∀ X, i' X = Ψ (c (ev X)) :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun X => Ψ (c (ev X))
        map_add' := fun X Y => by rw [abs_mem_lem_212, map_add, map_add]
        map_smul' := fun r X => by rw [submodule_abs_mem_lem_20, map_smul, map_smul, matrix_linear_le_lem_2338, RingHom.id_apply] }, fun _ => rfl⟩
  have g : ∀ A : E n →L[ℝ] E n, ∃ F : End ℂ V, F o = o ∧ ∀ ξ u, F (e ξ u) = e (ξ ∘L A) (F u) := fun A =>
    p.univ V (e ∘ₗ { toFun := fun ξ => ξ ∘L A, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }) (fun ξ => p.complexAnalyticDef_42 (ξ ∘L A)) o
  choose Γ g1 g2 using g
  have submoduleDef_184 : (List.ofFn fun j => e' (mvpoly_poly_tot_deg_le_lem_236 j)).prod o = ((List.ofFn mvpoly_poly_tot_deg_le_lem_236).map e).prod o := by
    rw [← hΨ, map_list_prod, List.map_ofFn, List.map_ofFn]
    exact congrArg (fun f : Fin n → V →L[ℂ] V => (List.ofFn f).prod o) (funext fun j => he (mvpoly_poly_tot_deg_le_lem_236 j))
  refine ⟨⟨e', i', o, fun A => Ψ (Γ A), Q, fun ξ ζ => ?_, fun X Y => ?_, fun ξ X => ?_, fun X => ?_, fun S a b => ?_, fun A => ?_,
    fun A ξ => ?_, fun ξ u v => ?_, fun X u v => ?_, fun u v => ?_, ?_⟩⟩
  · rw [he, he, ← map_mul Ψ, ← map_mul Ψ, ← map_add Ψ, CoreArithmeticNs3954.swap p.complexAnalyticDef_42, map_zero]
  · rw [hi, hi, ← map_mul Ψ, ← map_mul Ψ, ← map_add Ψ, CoreArithmeticNs3954.swap p.cc, map_zero]
  · have k : e ξ * c (ev X) + c (ev X) * e ξ = ξ X • 1 := LinearMap.ext fun u => by
      rw [LinearMap.add_apply, End.mul_apply, End.mul_apply, p.mvpoly_poly_eq_lem_1066, matrix_linear_eq_of_mvpoly_poly_lem_12, add_sub_cancel]
      rfl
    rw [he, hi, ← map_mul Ψ, ← map_mul Ψ, ← map_add Ψ, k, map_smul, map_one]
  · rw [hi, hΨ, p.co]
  · exact p.cyc S a fun ξ u m => by
      have := b ξ u m
      rwa [he, hΨ] at this
  · rw [hΨ, g1]
  · have k : Γ A * e ξ = e (ξ ∘L A) * Γ A := LinearMap.ext (g2 A ξ)
    rw [he, he, ← map_mul Ψ, ← map_mul Ψ, k]
  · rw [hQ, hQ, he, he, hΨ, hΨ, witt_subspace_eq_lem_336, ← hκ, IsCoreArithmeticLePred110]
  · rw [hQ, hQ, hi, hΨ, hΨ, core_arithmetic_exists_lem_182 (ev X) (ev X) fun ξ => by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12, convexMeasureDef_372, conj_conj]]
  · rw [hQ, hQ, matrix_linear_ne_zero_lem_334]
  · rw [hQ, submoduleDef_184, core_arithmetic_exists_lem_1208]

theorem core_arithmetic_eq_lem_20378 : IsConvexMeasureExistsPred104 := fun n => by
  have : FiniteDimensional ℂ (E n →L[ℝ] ℂ) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  obtain ⟨m, e, c, o, p⟩ := CoreArithmeticNs3954.convexMeasureDef_26 (E n →L[ℝ] ℂ)
  exact ⟨m, CoreArithmeticNs3954.core_arithmetic_nonempty_lem_2 CoreArithmeticNs3954.cont_eq_lem p⟩

end ProjectiveVarieties.CoreArithmeticNs3214

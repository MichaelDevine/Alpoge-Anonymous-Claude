import Proofs.Measure.MeasurableMeasureIntegrable23
import Proofs.Submodule.SubmoduleLinearMapRingHomEqZero2

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.aux_sym_8701
open Module Complex
open scoped ComplexConjugate

theorem aux_sym_10825.nonempty_of_linear_map_complex_lem {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
    [FiniteDimensional ℂ (E n →L[ℝ] ℂ)] (aux_sym_1771 : ∀ q : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ, ∃ Q : V →L⋆[ℂ] V →L[ℂ] ℂ, ∀ u v, Q u v = q v u)
    {e : (E n →L[ℝ] ℂ) →ₗ[ℂ] End ℂ V} {c : Dual ℂ (E n →L[ℝ] ℂ) →ₗ[ℂ] End ℂ V} {o : V} (p : aux_sym_10825.AuxStruct28 e c o) : Nonempty (AuxNs3443 n V) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : (E n →L[ℝ] ℂ) →ₗ⋆[ℂ] (E n →L[ℝ] ℂ), ∀ ξ, κ ξ = aux_sym_4629 ξ :=
    ⟨{ toFun := aux_sym_4629
       map_add' := fun x y => ContinuousLinearMap.ext fun z => map_add (starRingEnd ℂ) (x z) (y z)
       map_smul' := fun a x => ContinuousLinearMap.ext fun z => map_mul (starRingEnd ℂ) a (x z) }, fun _ => rfl⟩
  have aux_sym_4640 : ∀ ξ y, κ ξ y = conj (ξ y) := fun ξ y => by
    rw [hκ]
    rfl
  have aux_sym_2730 : ∀ ξ, κ (κ ξ) = ξ := fun ξ => ContinuousLinearMap.ext fun y => by rw [aux_sym_4640, aux_sym_4640, conj_conj]
  have aux_sym_529 : ∀ (j : Fin n) (y : E n), aux_sym_9322 j y = y j := fun _ _ => rfl
  obtain ⟨ev, aux_sym_398⟩ : ∃ ev : E n → Dual ℂ (E n →L[ℝ] ℂ), ∀ X ξ, ev X ξ = ξ X :=
    ⟨fun X => { toFun := fun ξ => ξ X, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, fun _ _ => rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : Fin n → Dual ℂ (E n →L[ℝ] ℂ), ∀ j ξ, α j ξ = 1 / 2 * (ξ (Pi.single j 1) - I * ξ (Pi.single j I)) :=
    ⟨fun j => (1 / 2 : ℂ) • (ev (Pi.single j 1) - I • ev (Pi.single j I)), fun j ξ => by
      rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, aux_sym_398, aux_sym_398, smul_eq_mul, smul_eq_mul]⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin n → Dual ℂ (E n →L[ℝ] ℂ), ∀ j ξ, β j ξ = 1 / 2 * (ξ (Pi.single j 1) + I * ξ (Pi.single j I)) :=
    ⟨fun j => (1 / 2 : ℂ) • (ev (Pi.single j 1) + I • ev (Pi.single j I)), fun j ξ => by
      rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, aux_sym_398, aux_sym_398, smul_eq_mul, smul_eq_mul]⟩
  have h1 : ∀ j k, α j (aux_sym_9322 k) = if k = j then 1 else 0 := fun j k => by
    rw [hα, aux_sym_529, aux_sym_529, Pi.single_apply, Pi.single_apply]
    split_ifs
    · rw [I_mul_I]
      ring
    · ring
  have h2 : ∀ j k, β j (κ (aux_sym_9322 k)) = if k = j then 1 else 0 := fun j k => by
    rw [hβ, aux_sym_4640, aux_sym_4640, aux_sym_529, aux_sym_529, Pi.single_apply, Pi.single_apply]
    split_ifs
    · rw [map_one, conj_I, mul_neg, I_mul_I]
      ring
    · rw [map_zero]
      ring
  have h3 : ∀ j k, β j (aux_sym_9322 k) = 0 := fun j k => by
    rw [hβ, aux_sym_529, aux_sym_529, Pi.single_apply, Pi.single_apply]
    split_ifs
    · rw [I_mul_I]
      ring
    · ring
  have dec : ∀ ξ : E n →L[ℝ] ℂ, ξ = ∑ j, (α j ξ • aux_sym_9322 j + β j ξ • κ (aux_sym_9322 j)) := fun ξ => ContinuousLinearMap.ext fun y => by
    rw [aux_sym_10825.split ξ y, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, hα, hβ, aux_sym_4640, aux_sym_529, smul_eq_mul, smul_eq_mul]
  obtain ⟨q, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ := p.aux_sym_288 κ aux_sym_2730 aux_sym_9322 α β h1 h2 h3 dec
  obtain ⟨Q, hQ⟩ := aux_sym_1771 q
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : End ℂ V →ₐ[ℂ] (V →L[ℂ] V), ∀ X u, Ψ X u = X u := ⟨(End.toContinuousLinearMap V).toAlgHom, fun _ _ => rfl⟩
  obtain ⟨e', he⟩ : ∃ e' : (E n →L[ℝ] ℂ) →L[ℂ] V →L[ℂ] V, ∀ ξ, e' ξ = Ψ (e ξ) :=
    ⟨LinearMap.toContinuousLinearMap (Ψ.toLinearMap ∘ₗ e), fun _ => rfl⟩
  have aux_sym_5536 : ∀ X Y, ev (X + Y) = ev X + ev Y := fun X Y => LinearMap.ext fun ξ => by rw [LinearMap.add_apply, aux_sym_398, aux_sym_398, aux_sym_398, map_add]
  have aux_sym_5617 : ∀ (r : ℝ) X, ev (r • X) = (r : ℂ) • ev X := fun r X => LinearMap.ext fun ξ => by
    rw [LinearMap.smul_apply, aux_sym_398, aux_sym_398, map_smul, real_smul, smul_eq_mul]
  have aux_sym_10448 : ∀ (r : ℝ) (Y : V →L[ℂ] V), (r : ℂ) • Y = r • Y := fun r Y => ContinuousLinearMap.ext fun u => Complex.coe_smul r (Y u)
  obtain ⟨i', hi⟩ : ∃ i' : E n →L[ℝ] V →L[ℂ] V, ∀ X, i' X = Ψ (c (ev X)) :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun X => Ψ (c (ev X))
        map_add' := fun X Y => by rw [aux_sym_5536, map_add, map_add]
        map_smul' := fun r X => by rw [aux_sym_5617, map_smul, map_smul, aux_sym_10448, RingHom.id_apply] }, fun _ => rfl⟩
  have g : ∀ A : E n →L[ℝ] E n, ∃ F : End ℂ V, F o = o ∧ ∀ ξ u, F (e ξ u) = e (ξ ∘L A) (F u) := fun A =>
    p.univ V (e ∘ₗ { toFun := fun ξ => ξ ∘L A, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }) (fun ξ => p.aux_sym_2758 (ξ ∘L A)) o
  choose Γ g1 g2 using g
  have aux_sym_5862 : (List.ofFn fun j => e' (aux_sym_9322 j)).prod o = ((List.ofFn aux_sym_9322).map e).prod o := by
    rw [← hΨ, map_list_prod, List.map_ofFn, List.map_ofFn]
    exact congrArg (fun f : Fin n → V →L[ℂ] V => (List.ofFn f).prod o) (funext fun j => he (aux_sym_9322 j))
  refine ⟨⟨e', i', o, fun A => Ψ (Γ A), Q, fun ξ ζ => ?_, fun X Y => ?_, fun ξ X => ?_, fun X => ?_, fun S a b => ?_, fun A => ?_,
    fun A ξ => ?_, fun ξ u v => ?_, fun X u v => ?_, fun u v => ?_, ?_⟩⟩
  · rw [he, he, ← map_mul Ψ, ← map_mul Ψ, ← map_add Ψ, aux_sym_10825.swap p.aux_sym_2758, map_zero]
  · rw [hi, hi, ← map_mul Ψ, ← map_mul Ψ, ← map_add Ψ, aux_sym_10825.swap p.cc, map_zero]
  · have k : e ξ * c (ev X) + c (ev X) * e ξ = ξ X • 1 := LinearMap.ext fun u => by
      rw [LinearMap.add_apply, End.mul_apply, End.mul_apply, p.aux_sym_4538, aux_sym_398, add_sub_cancel]
      rfl
    rw [he, hi, ← map_mul Ψ, ← map_mul Ψ, ← map_add Ψ, k, map_smul, map_one]
  · rw [hi, hΨ, p.co]
  · exact p.cyc S a fun ξ u m => by
      have := b ξ u m
      rwa [he, hΨ] at this
  · rw [hΨ, g1]
  · have k : Γ A * e ξ = e (ξ ∘L A) * Γ A := LinearMap.ext (g2 A ξ)
    rw [he, he, ← map_mul Ψ, ← map_mul Ψ, k]
  · rw [hQ, hQ, he, he, hΨ, hΨ, aux_sym_1323, ← hκ, aux_sym_2730]
  · rw [hQ, hQ, hi, hΨ, hΨ, aux_sym_1492 (ev X) (ev X) fun ξ => by rw [aux_sym_398, aux_sym_398, aux_sym_4640, conj_conj]]
  · rw [hQ, hQ, aux_sym_4257]
  · rw [hQ, aux_sym_5862, aux_sym_9620]

theorem aux_lem_26435 : complexDef_411 := fun n => by
  have : FiniteDimensional ℂ (E n →L[ℝ] ℂ) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  obtain ⟨m, e, c, o, p⟩ := aux_sym_10825.aux_decl_200 (E n →L[ℝ] ℂ)
  exact ⟨m, aux_sym_10825.nonempty_of_linear_map_complex_lem aux_sym_10825.aux_decl_22 p⟩

end aux_sym_7646.aux_sym_8701

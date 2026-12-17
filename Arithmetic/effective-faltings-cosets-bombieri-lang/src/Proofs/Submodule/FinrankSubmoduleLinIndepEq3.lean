module
public import Mathlib

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389

theorem finrank_submodule_eq_of_linear_map_lem {E L V α : Type} [Field E] [Field L] [Algebra E L]
    [AddCommGroup V] [Module L V] [Module E V] [IsScalarTower E L V] {d : ℕ}
    (π : V →ₗ[L] Fin d → L) (hπ : Function.Injective π) (v : α → V)
    (aux_sym_6589 : ∀ a j, π (v a) j ∈ Set.range (algebraMap E L)) (P : Fin d → α)
    (hP : ∀ i j, π (v (P i)) j = if i = j then 1 else 0) :
    Module.finrank E (Submodule.span E (Set.range v)) = d := by
  classical
  let πE : V →ₗ[E] Fin d → L := π.restrictScalars E
  let ι : (Fin d → E) →ₗ[E] Fin d → L :=
    LinearMap.pi fun j => (Algebra.linearMap E L).comp (LinearMap.proj j)
  have h_step_51832 : ∀ x j, ι x j = algebraMap E L (x j) := fun x j => rfl
  have h_step_25634 : Function.Injective ι := fun x y hxy =>
    funext fun j => (algebraMap E L).injective (congrFun hxy j)
  set W := Submodule.span E (Set.range v)
  have hle : W.map πE ≤ LinearMap.range ι := by
    rw [Submodule.map_span_le]
    rintro _ ⟨a, rfl⟩
    choose x hx using aux_sym_6589 a
    exact ⟨x, funext fun j => by rw [h_step_51832, hx]; rfl⟩
  have : FiniteDimensional E (W.map πE) := Submodule.finiteDimensional_of_le hle
  let e := Submodule.equivMapOfInjective πE (fun x y h => hπ h) W
  have : FiniteDimensional E W := Module.Finite.equiv e.symm
  apply le_antisymm
  · calc Module.finrank E W = Module.finrank E (W.map πE) := e.finrank_eq
      _ ≤ Module.finrank E (LinearMap.range ι) := Submodule.finrank_mono hle
      _ ≤ Module.finrank E (Fin d → E) := LinearMap.finrank_range_le ι
      _ = d := Module.finrank_fin_fun E
  · let u : Fin d → W := fun i => ⟨v (P i), Submodule.subset_span ⟨P i, rfl⟩⟩
    have hcomp : (πE.comp W.subtype) ∘ u = ι ∘ Pi.basisFun E (Fin d) := by
      funext i j
      simp only [Function.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply, h_step_51832,
        Pi.basisFun_apply]
      change π (v (P i)) j = _
      rw [hP, Pi.single_apply]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    have hli : LinearIndependent E u := by
      apply LinearIndependent.of_comp (πE.comp W.subtype)
      rw [hcomp]
      exact (Pi.basisFun E (Fin d)).linearIndependent.map' ι (LinearMap.ker_eq_bot.mpr h_step_25634)
    simpa using hli.fintype_card_le_finrank

end AuxNs3019.AuxNs4389

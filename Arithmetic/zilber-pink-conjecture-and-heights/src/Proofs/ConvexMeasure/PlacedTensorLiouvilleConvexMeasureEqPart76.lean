module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart22

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs1716
variable {R : Type} [CommRing R] {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem convex_measure_eq_lem_5934 {J : Type} (s : Finset J) (w : J → ConvexMeasureNs1716 R A ι) :
    ∃ w' : ConvexMeasureNs1716 R A ι, ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit), w'.eval U = s.inf fun j => (w j).eval U := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨.comap 0 (.bot ι), fun M U => by simp [ConvexMeasureNs1716.eval]⟩
  | cons j s hj ih =>
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := ih
    exact ⟨.inf (w j) v, fun M U => by simp [ConvexMeasureNs1716.eval, core_arithmetic_eq_lem_15176]⟩

theorem matrix_linear_exists_lem_444 (w : ConvexMeasureNs1716 R A ι) (κ : Type) [Fintype κ] : ∃ w' : ConvexMeasureNs1716 R A (ι × κ),
    ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit), w'.eval U = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : κ => w.eval U := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ :=
    convex_measure_eq_lem_5934 Finset.univ fun j : κ => ConvexMeasureNs1716.comap (IsCoreArithmeticExistsPred526 R fun i : ι => (i, j)) w
  exact ⟨v, fun M U => by rw [core_arithmetic_eq_lem_15176, CoreArithmeticNs170.Sub.submodule_eq_lem_2]; rfl⟩

theorem submodule_abs_exists_lem_40 (w : ConvexMeasureNs1716 R A ι) (w' : ConvexMeasureNs1716 R A κ) : ∃ v : ConvexMeasureNs1716 R A (ι × κ),
    ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit), v.eval U = (w.eval U).convexMeasureDef_624 (w'.eval U) := by
  obtain ⟨v₁, h₁⟩ := matrix_linear_exists_lem_444.{u} w κ
  obtain ⟨v₂, h₂⟩ := matrix_linear_exists_lem_444.{u} w' ι
  classical
  exact ⟨.inf v₁ (.comap (fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0) v₂),
    fun M U => by
      simp only [ConvexMeasureNs1716.eval, CoreArithmeticNs170.Sub.convexMeasureDef_624]
      rw [h₁, h₂]⟩
end ConvexMeasureNs1716

variable {N : Type} [ConvexMeasureTypeclass N] {K : Type} [Field K] {Q : ConvexMeasureNs406 N → Prop}

theorem convex_measure_mem_lem_282 {M : ConvexMeasureNs826.{u} K} {F : ConvexMeasureNs406 N → M.F} {A : Finset N} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 Q F A) ι S) : ∃ w : ConvexMeasureNs1716 K ({x // Q x} × ℝ) ι, w.eval (convexMeasureDef_612 Q F) = S ∧
      ∀ (M' : ConvexMeasureNs826.{u} K) (F' : ConvexMeasureNs406 N → M'.F) (𝒰 : Set (M'.Sub Unit)),
        (∀ x a, Q x → x.ConvexMeasureNs1992 A → (F' x).step a ∈ 𝒰) → CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι (w.eval (convexMeasureDef_612 Q F')) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, hA, rfl⟩ := hU
    exact ⟨.gen (⟨x, hx⟩, a), rfl, fun _ _ _ h => .gen (h x a hx hA)⟩
  | bot ι => exact ⟨.bot ι, rfl, fun _ _ _ _ => .bot ι⟩
  | inf _ _ ih ih' =>
    obtain ⟨w, rfl, hw⟩ := ih
    obtain ⟨w', rfl, hw'⟩ := ih'
    exact ⟨.inf w w', rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).inf (hw' M' F' 𝒰 h)⟩
  | sup _ _ ih ih' =>
    obtain ⟨w, rfl, hw⟩ := ih
    obtain ⟨w', rfl, hw'⟩ := ih'
    exact ⟨.sup w w', rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).sup (hw' M' F' 𝒰 h)⟩
  | map t _ ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    exact ⟨.map t w, rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).map t⟩
  | comap t _ ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    exact ⟨.comap t w, rfl, fun M' F' 𝒰 h => (hw M' F' 𝒰 h).comap t⟩

end PlacedTensorLiouville

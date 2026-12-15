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
  | empty => exact ⟨(ConvexMeasureNs1716.bot ι).comap 0, fun M U => by simp [eval]⟩
  | cons j s _ ih =>
    obtain ⟨v, e⟩ := ih
    exact ⟨(w j).inf v, fun M U => by simp only [eval, e, Finset.inf_cons]⟩

theorem matrix_linear_exists_lem_444 (w : ConvexMeasureNs1716 R A ι) (κ : Type) [Fintype κ] : ∃ w' : ConvexMeasureNs1716 R A (ι × κ),
    ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit), w'.eval U = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : κ => w.eval U := by
  obtain ⟨v, e⟩ := convex_measure_eq_lem_5934.{u} Finset.univ fun j : κ => w.comap (IsCoreArithmeticExistsPred526 R fun i => (i, j))
  exact ⟨v, fun M U => by rw [e, CoreArithmeticNs170.Sub.submodule_eq_lem_2]; rfl⟩

theorem submodule_abs_exists_lem_40 (w : ConvexMeasureNs1716 R A ι) (w' : ConvexMeasureNs1716 R A κ) : ∃ v : ConvexMeasureNs1716 R A (ι × κ),
    ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit), v.eval U = (w.eval U).convexMeasureDef_624 (w'.eval U) := by
  obtain ⟨p, e⟩ := w.matrix_linear_exists_lem_444.{u} κ
  obtain ⟨p', e'⟩ := w'.matrix_linear_exists_lem_444.{u} ι
  classical
  exact ⟨p.inf (p'.comap fun (a : κ × ι) (b : ι × κ) => if a = b.swap then 1 else 0), fun M U => by
    rw [CoreArithmeticNs170.Sub.convexMeasureDef_624, ← e, ← e']
    rfl⟩
end ConvexMeasureNs1716

variable {N : Type} [ConvexMeasureTypeclass N] {K : Type} [Field K] {Q : ConvexMeasureNs406 N → Prop}

theorem convex_measure_mem_lem_282 {M : ConvexMeasureNs826.{u} K} {F : ConvexMeasureNs406 N → M.F} {A : Finset N} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 Q F A) ι S) : ∃ w : ConvexMeasureNs1716 K ({x // Q x} × ℝ) ι, w.eval (convexMeasureDef_612 Q F) = S ∧
      ∀ (M' : ConvexMeasureNs826.{u} K) (F' : ConvexMeasureNs406 N → M'.F) (𝒰 : Set (M'.Sub Unit)),
        (∀ x a, Q x → x.ConvexMeasureNs1992 A → (F' x).step a ∈ 𝒰) → CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι (w.eval (convexMeasureDef_612 Q F')) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, on, rfl⟩ := hU
    exact ⟨.gen (⟨x, hx⟩, a), rfl, fun _ _ _ h => .gen (h x a hx on)⟩
  | bot ι => exact ⟨.bot ι, rfl, fun _ _ _ _ => .bot ι⟩
  | inf _ _ h h' =>
    obtain ⟨⟨w, rfl, e⟩, w', rfl, e'⟩ := And.intro h h'
    exact ⟨w.inf w', rfl, fun _ _ _ h => (e _ _ _ h).inf (e' _ _ _ h)⟩
  | sup _ _ h h' =>
    obtain ⟨⟨w, rfl, e⟩, w', rfl, e'⟩ := And.intro h h'
    exact ⟨w.sup w', rfl, fun _ _ _ h => (e _ _ _ h).sup (e' _ _ _ h)⟩
  | map t _ h =>
    obtain ⟨w, rfl, e⟩ := h
    exact ⟨w.map t, rfl, fun _ _ _ h => (e _ _ _ h).map t⟩
  | comap t _ h =>
    obtain ⟨w, rfl, e⟩ := h
    exact ⟨w.comap t, rfl, fun _ _ _ h => (e _ _ _ h).comap t⟩

end PlacedTensorLiouville

module

public import Proofs.ConvexMeasure.MatrixLinearNs370DefsTowerBound
public import Proofs.ConvexMeasure.AnalyticZeroFreeSplitZmodZmodLt

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem zmod_exists_lem_14 {ι Θ D : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ] [Fintype D] [DecidableEq D]
    {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : ι → towerBound → D → ZMod q} {T : towerBound → Θ}
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o x => X x o) T)) :
    ∃ (F₀ : ι → towerBound → D → ZMod m) (Q : ι → towerBound → D → Fin (q / m)),
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (fun o x => F₀ x o) fun o x => Q x o) T) ∧
      ∀ x j, card_abs_prod_le_lem (fun o => (((X x o j).val : ℕ) : ℤ) ≠ (((F₀ x o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤
        (m : ℝ) / q := by
  classical
  obtain ⟨hX, hT, h_le_hyp_470⟩ := convex_measure_iff_lem_102.1 hU
  have hX' : MatrixLinearNs1134 fun o (α : ι × D) => X α.1 o α.2 :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX (Equiv.curry ι D (ZMod q)).symm
  have h_step_hyp_19532 : Indep (fun o (α : ι × D) => X α.1 o α.2) T :=
    h_le_hyp_470.mono (fun o o' h => by
      funext α
      exact congrFun (congrFun h α.1) α.2) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 T)
  obtain ⟨E, polyPrimeDef_2, h_le_hyp_1350, hind, hb⟩ := AnalyticZeroFree.zmod_exists_lem_30 (σ := ι × D) (q := fun _ => q)
    (X := fun α o => X α.1 o α.2) hX' hT.1 h_step_hyp_19532 (m := m) (fun _ => hm)
  let e : ((ι × D) → ZMod m × Fin (q / m)) ≃ (ι → D → ZMod m) × (ι → D → Fin (q / m)) :=
    { toFun := fun g => (fun x j => (g (x, j)).1, fun x j => (g (x, j)).2)
      invFun := fun p α => (p.1 α.1 α.2, p.2 α.1 α.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_eq_hyp_1298 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o x j => E (x, j) o) fun o x j => polyPrimeDef_2 (x, j) o) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_le_hyp_1350 e
  have h_step_hyp_15246 : Indep (mvpoly_poly_eq_lem_28 (fun o x j => E (x, j) o) fun o x j => polyPrimeDef_2 (x, j) o) T := by
    refine hind.mono (fun o o' h => ?_) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 T)
    have h1 : (fun α => E α o) = fun α => E α o' := congrArg (fun p => p.2.1) h
    have h2 : (fun α => polyPrimeDef_2 α o) = fun α => polyPrimeDef_2 α o' := congrArg (fun p => p.2.2) h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]
    exact ⟨funext fun x => funext fun j => congrFun h1 (x, j), funext fun x => funext fun j => congrFun h2 (x, j)⟩
  refine ⟨fun x o j => E (x, j) o, fun x o j => polyPrimeDef_2 (x, j) o, convex_measure_iff_lem_102.2 ⟨h_eq_hyp_1298, hT, h_step_hyp_15246⟩, fun x j => ?_⟩
  exact hb (x, j)

end ArtinDedekindLSeries.ArtinGaloisNs38

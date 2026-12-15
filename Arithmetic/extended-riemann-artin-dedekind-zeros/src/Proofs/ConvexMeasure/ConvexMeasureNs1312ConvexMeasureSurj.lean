module
public import Proofs.ConvexMeasure.ConvexMeasureNs1312AbelianHeights530

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1312

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200

variable {Pl h_step_hyp_49496 σ : Type} [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

theorem convex_measure_prop_of_surj_lem {G K : Type} [AddCommGroup G] [AddCommGroup K] [Fintype G] [Fintype K]
    (φ : G →+ K) (hφ : Function.Surjective φ) : CoreArithmeticNs118 φ := by
  intro c
  obtain ⟨a₀, rfl⟩ := hφ c
  have e1 : {a // φ a = φ a₀} ≃ φ.ker :=
    { toFun := fun a => ⟨a.1 - a₀, by simp [AddMonoidHom.mem_ker, a.2]⟩
      invFun := fun k => ⟨k.1 + a₀, by
        have hk : φ k.1 = 0 := k.2
        simp [hk]⟩
      left_inv := fun a => by simp
      right_inv := fun k => by simp }
  have e2 := (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ).toEquiv
  rw [Nat.card_congr e1, ← Nat.card_eq_fintype_card (α := K), ← Nat.card_congr e2, mul_comm,
    ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup, Nat.card_eq_fintype_card]

theorem surj_eq_lem_10 (π : Pl) {Q : σ → ℕ} :
    Function.Surjective fun (x : Box Q) (i : Fin 2) => x (injDef_22 e π i) := by
  classical
  intro y
  let p : σ → Prop := fun α => α ∈ Set.range (injDef_22 e π)
  let g : ∀ a : Subtype p, ZMod (Q a) :=
    Equiv.piCongrLeft (fun b : Subtype p => ZMod (Q b)) (Equiv.ofInjective _ (inj_eq_lem_270 e π)) y
  refine ⟨(Equiv.piEquivPiSubtypeProd p (fun α => ZMod (Q α))).symm (g, 0), ?_⟩
  funext i
  have hi : p (injDef_22 e π i) := ⟨i, rfl⟩
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos hi, g]
  exact Equiv.piCongrLeft_apply_apply (fun b : Subtype p => ZMod (Q b))
    (Equiv.ofInjective _ (inj_eq_lem_270 e π)) y i

theorem matrix_linear_eq_lem_14012 {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] {B' : towerBound → Box Q} {Z : towerBound → Box N}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z)) (π : Pl) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o i => B' o (injDef_22 e π i)) (fun o i => Z o (injDef_22 e π i))) := by
  let φ : Box Q × Box N →+ (∀ i : Fin 2, ZMod (Q (injDef_22 e π i))) × (∀ i : Fin 2, ZMod (N (injDef_22 e π i))) :=
    { toFun := fun x => (fun i => x.1 (injDef_22 e π i), fun i => x.2 (injDef_22 e π i))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, ha⟩ := surj_eq_lem_10 e π (Q := Q) y.1
    obtain ⟨b, hb⟩ := surj_eq_lem_10 e π (Q := N) y.2
    exact ⟨(a, b), Prod.ext ha hb⟩
  exact PolynomialRingsNs52.convex_measure_eq_lem_5558 (convex_measure_prop_of_surj_lem φ hφ) _ h

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1312

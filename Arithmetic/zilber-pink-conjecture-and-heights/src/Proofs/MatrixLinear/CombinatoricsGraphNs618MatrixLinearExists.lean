module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeZmodLt
public import Proofs.ConvexMeasure.IndepFramesSurjective

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem matrix_linear_exists_of_zmod_lem_4 {E₁ E₂ : towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (x y : ZMod (p ^ n)) :
    ∃ ω, E₁ ω = x ∧ E₂ ω = y := by
  obtain ⟨ω, hω⟩ := MatrixLinearNs1134.surjective h (x, y)
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at hω
  exact ⟨ω, hω.1, hω.2⟩

theorem zmod_eq_of_matrix_det_lem (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det)
    (E₁ E₂ : towerBound → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    ∃ α β γ δ : ZMod (p ^ n),
      (∀ ω, matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂] ω = α * absZmodDef_14 E₁ E₂ v ω + β * absZmodDef_26 E₁ E₂ v ω) ∧
      (∀ ω, matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ![E₁, E₂] ω = γ * absZmodDef_14 E₁ E₂ v ω + δ * absZmodDef_26 E₁ E₂ v ω) ∧
      IsUnit (α * δ - β * γ) := by
  rw [Matrix.det_fin_two] at hg
  induction v using OnePoint.rec with
  | infty =>
    refine ⟨g 0 1, g 0 0, g 1 1, g 1 0, fun ω => ?_, fun ω => ?_, ?_⟩
    · simp [matrix_linear_prop_of_mvpoly_poly_lem_16, absZmodDef_14, absZmodDef_26, Fin.sum_univ_two]
      ring
    · simp [matrix_linear_prop_of_mvpoly_poly_lem_16, absZmodDef_14, absZmodDef_26, Fin.sum_univ_two]
      ring
    · have : g 0 1 * g 1 0 - g 0 0 * g 1 1 = -(g 0 0 * g 1 1 - g 0 1 * g 1 0) := by ring
      rw [this]
      exact hg.neg
  | coe s =>
    refine ⟨g 0 0, g 0 1 - g 0 0 * (s.val : ZMod (p ^ n)), g 1 0, g 1 1 - g 1 0 * (s.val : ZMod (p ^ n)),
      fun ω => ?_, fun ω => ?_, ?_⟩
    · simp [matrix_linear_prop_of_mvpoly_poly_lem_16, absZmodDef_14, absZmodDef_26, Fin.sum_univ_two]
      ring
    · simp [matrix_linear_prop_of_mvpoly_poly_lem_16, absZmodDef_14, absZmodDef_26, Fin.sum_univ_two]
      ring
    · have : g 0 0 * (g 1 1 - g 1 0 * (s.val : ZMod (p ^ n))) - (g 0 1 - g 0 0 * (s.val : ZMod (p ^ n))) * g 1 0 =
          g 0 0 * g 1 1 - g 0 1 * g 1 0 := by ring
      rw [this]
      exact hg

theorem bij_zmod_eq_lem_6 (x : ZMod (p ^ n)) : zmodZmodDef_58 p 0 x = (x.val : ZMod p) := by
  simp [zmodZmodDef_58]

theorem prime_eq_of_zmod_lem (x : ZMod (p ^ n)) (hx : zmodZmodDef_58 p 0 x ≠ 0) : IsUnit x := by
  rw [bij_zmod_eq_lem_6] at hx
  have hp : p.Prime := Fact.out
  have hnd : ¬ p ∣ x.val := fun h => hx ((ZMod.natCast_eq_zero_iff x.val p).2 h)
  have hcop : Nat.Coprime x.val (p ^ n) :=
    Nat.Coprime.pow_right n ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd))
  have := (ZMod.isUnit_iff_coprime x.val (p ^ n)).2 hcop
  rwa [ZMod.natCast_zmod_val] at this

theorem zmod_eq_lem_238 (x : ZMod (p ^ n)) (hx : zmodZmodDef_58 p 0 x = 0) : ∃ k : ZMod (p ^ n), x = (p : ZMod (p ^ n)) * k := by
  rw [bij_zmod_eq_lem_6] at hx
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff x.val p).1 hx
  refine ⟨(k : ZMod (p ^ n)), ?_⟩
  rw [← ZMod.natCast_zmod_val x, hk]
  push_cast
  rfl

end AnalyticZeroFree.Cone

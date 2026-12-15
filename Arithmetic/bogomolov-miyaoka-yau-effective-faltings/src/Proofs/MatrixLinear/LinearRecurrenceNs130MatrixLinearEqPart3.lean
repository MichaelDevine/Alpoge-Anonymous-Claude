import Proofs.CoreArithmetic.LinearRecurrenceNs130EchelonDerivEq10

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

theorem matrix_linear_eq_lem_7154 : IsWittSubspaceEqPred462 := by
  intro cl g P hP S G C hC hc
  obtain ⟨p₀⟩ := hP
  let ev : P → S →+* ℂ := fun p => (Pi.evalRingHom (fun _ => ℂ) p).comp S.val.toRingHom
  have hmem : ∀ (j : ℕ) (n : ℤ), (fun p => ((C p).f j).coeff n) ∈ S := fun j n => by
    simpa [CoreArithmeticNs2430.c] using hc j (n + j)
  have h_step_hyp_59630 : ∀ p (j : ℕ), CoreArithmeticEchelonNs4 (j + 2 * g : ℕ) ((C p).f j) := fun p j n hn =>
    (cl g ℂ (C p) (hC p).1).2.2.1 j n (by omega) (by omega)
  let f₀ : ℕ → S⸨X⸩ := fun j => HahnSeries.ofSuppBddBelow (fun n => ⟨_, hmem j n⟩) ⟨-(j + 2 * g : ℕ), fun n hn =>
    not_lt.1 fun h => hn (Subtype.ext (funext fun p => h_step_hyp_59630 p j n h))⟩
  have mvpoly_poly_coeff_eq_lem_106 : ∀ p j, IsTensorLiouvilleEqPred8 (ev p) (f₀ j) = (C p).f j := fun p j => HahnSeries.ext rfl
  have schemes_curves_eq_lem_3492 : ∀ y z : S⸨X⸩, (∀ p, IsTensorLiouvilleEqPred8 (ev p) y = IsTensorLiouvilleEqPred8 (ev p) z) → y = z := fun y z h =>
    HahnSeries.ext (funext fun n => Subtype.ext (funext fun p => congrArg (·.coeff n) (h p)))
  refine ⟨⟨G, f₀⟩, ⟨(hC p₀).2 ▸ (hC p₀).1.card, (hC p₀).2 ▸ (hC p₀).1.range, schemes_curves_eq_lem_3492 _ _ fun p => ?_,
    fun j hj => schemes_curves_eq_lem_3492 _ _ fun p => ?_, fun j hj i hi => Subtype.ext (funext fun p => ?_), fun i j => ?_⟩, fun p => ?_⟩
  · rw [mvpoly_poly_coeff_eq_lem_106, map_one, (hC p).1.one]
  · rw [mvpoly_poly_coeff_eq_lem_106, map_zero, (hC p).1.zero j ((hC p).2 ▸ hj)]
  · refine ((hC p).1.mvpoly_poly_submodule_exists_lem_28 j ((hC p).2 ▸ hj) i ((hC p).2 ▸ hi)).trans ?_
    split_ifs <;> rfl
  · have h : f₀ i * f₀ j = ∑ l ∈ Finset.range ((i + 2 * g) + (j + 2 * g) + 1),
        (f₀ i * f₀ j).coeff (-(l : ℤ)) • f₀ l := schemes_curves_eq_lem_3492 _ _ fun p => by
      have hy : IsTensorLiouvilleEqPred8 (ev p) (f₀ i * f₀ j) = (C p).f i * (C p).f j := by rw [map_mul, mvpoly_poly_coeff_eq_lem_106, mvpoly_poly_coeff_eq_lem_106]
      rw [hy, (cl g ℂ (C p) (hC p).1).2.1 _
        (mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) (Algebra.subset_adjoin ⟨j, rfl⟩)) ((i + 2 * g) + (j + 2 * g))
        (by rw [Nat.cast_add]; exact (h_step_hyp_59630 p i).mul (h_step_hyp_59630 p j)), map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [core_arithmetic_eq_lem_6704, mvpoly_poly_coeff_eq_lem_106, ← hy]; rfl
    rw [h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · exact congrArg₂ CoreArithmeticNs2430.mk (hC p).2.symm (funext (mvpoly_poly_coeff_eq_lem_106 p))

end Arithmetic2.MilnorWood.LinearRecurrenceNs130

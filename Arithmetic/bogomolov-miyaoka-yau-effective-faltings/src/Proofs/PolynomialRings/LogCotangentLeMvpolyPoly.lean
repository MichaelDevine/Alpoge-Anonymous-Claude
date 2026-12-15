module
public import Proofs.ArtinGalois.LogCotangentDefsMatrixLinearNs836
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq
public import Proofs.ArtinGalois.PolynomialRingsNs430PolynomialRingsExists
public import Proofs.CoreArithmetic.PolynomialRingsNs430ArtinGaloisLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
open scoped WithZero

namespace PolynomialRingsNs430

theorem val_le_of_mvpoly_poly_lem_2 {k K σ : Type} [Field k] [Field K] [Algebra k K] (v : Valuation K ℤᵐ⁰)
    (hk : ∀ c : k, v (algebraMap k K c) ≤ 1) (x : σ → K) (hx : ∀ j, v (x j) ≤ 1) (p : MvPolynomial σ k) :
    v (aeval x p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => rw [map_add]; exact (v.map_add _ _).trans (max_le hp hq)
  | mul_X p j hp => rw [map_mul, map_mul, aeval_X]; exact mul_le_one' hp (hx j)

end PolynomialRingsNs430

theorem polynomial_rings_eq_lem_6898 : PolynomialRingsNs430 := by
  intro k _ _ r ι ρ hρ ω E K _ _ _ _ _ _ o ξ ho hξ s μ hs v
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  by_cases halg : IsAlgebraic E s
  · exact MatrixLinearNs1930.schemes_curves_eq_zero_lem_154 (C := K) v halg
  exfalso
  obtain ⟨E', w, π, D, c, hπ, h_exp_le_hyp_114, hws, hres, hD, hc, h_step_hyp_3686⟩ :=
    PolynomialRingsNs430.poly_exists_lem_18 hξ halg
  have : CharZero E' := charZero_of_injective_algebraMap (algebraMap E E').injective
  obtain ⟨δ, h_mem_hyp_2402, h_ne_zero_hyp_1980, h_mem_hyp_26⟩ := PolynomialRingsNs430.core_arithmetic_ne_zero_of_poly_lem_6 w hπ h_exp_le_hyp_114 hres hD hc h_step_hyp_3686
  have h_step_hyp_60436 : ∀ e : E, w (algebraMap E K e) ≤ 1 := fun e => h_exp_le_hyp_114 (algebraMap E E' e)
  have hk : ∀ a : k, w (algebraMap k K a) ≤ 1 := fun a => by
    rw [IsScalarTower.algebraMap_apply k E K]
    exact h_step_hyp_60436 _
  obtain ⟨b, hb⟩ := Finite.exists_max fun l => w (ξ l)
  have polynomial_rings_eq_lem_496 : ξ b ≠ 0 := fun h => by
    have := hb o
    rw [ho.2.1, h, map_one, map_zero] at this
    exact one_ne_zero (le_antisymm this zero_le')
  have hint : Interior ω.Λ ξ := ⟨o, ho.1, by rw [ho.2.1]; exact one_ne_zero⟩
  have hx : ∀ l, w (ξ l / ξ b) ≤ 1 := fun l => by
    rw [map_div₀]
    exact (div_le_one₀ (by simpa [pos_iff_ne_zero] using polynomial_rings_eq_lem_496)).mpr (hb l)
  let h_step_hyp_10260 : Derivation k K K := (δ.restrictScalars E).restrictScalars k
  have zmodDef_48 : ∀ a, w (ω.value_2 a o ξ h_step_hyp_10260) ≤ 1 := fun a => by
    rw [PolynomialRingsNs1216.sum_mem_lem_1618 hρ ho polynomial_rings_eq_lem_496 a h_step_hyp_10260]
    refine w.map_sum_le fun l _ => ?_
    rw [map_mul]
    refine mul_le_one' (PolynomialRingsNs430.val_le_of_mvpoly_poly_lem_2 w hk _ hx _) ?_
    split_ifs with hl
    · exact h_ne_zero_hyp_1980 _ (hx l) (div_ne_zero (ω.unit K ξ ho.2.2 hint b polynomial_rings_eq_lem_496 l hl) polynomial_rings_eq_lem_496)
    · exact h_mem_hyp_2402 _ (hx l)
  have hle : w (δ s) ≤ 1 := by
    change w ((δ.restrictScalars E) s) ≤ 1
    rw [hs (δ.restrictScalars E)]
    refine w.map_sum_le fun a _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact mul_le_one' (h_step_hyp_60436 _) (zmodDef_48 a)
  exact (h_mem_hyp_26 s hws).not_ge hle

end Corollaries.LogCotangent

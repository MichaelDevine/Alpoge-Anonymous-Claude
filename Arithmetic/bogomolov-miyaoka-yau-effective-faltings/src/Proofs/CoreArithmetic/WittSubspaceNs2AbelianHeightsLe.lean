import Proofs.CoreArithmetic.WittSubspaceNs2CoreArithmeticEqPart4

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting
open scoped Classical

private theorem abelian_heights_le_of_abs_lem {V M submoduleAbsDef_18 χ L f d MatrixLinearNs2194 η A' W V₀ PolynomialRingsNs402 MatrixLinearNs298 ε ε₁ ε₂ a H hb : ℝ} (hM : 1 ≤ M) (hf : 0 < f) (hfd : f ≤ d)
    (hL : 0 ≤ L) (h_step_hyp_34548 : 0 ≤ MatrixLinearNs2194) (hH : 0 ≤ H) (hε : 0 < ε) (h1 : 0 < ε₁) (h2 : 0 < ε₂)
    (hη : η = ε₁ * (hb + 1)) (hW : hb ≤ W) (h_analytic_hyp_30 : W ≤ a * (H + 1)) (h_eq_hyp_6110 : PolynomialRingsNs402 ≤ MatrixLinearNs298)
    (e1 : MatrixLinearNs2194 * ε₁ * a ≤ ε / 3) (e2 : ε₂ ≤ ε / 3) (matrix_linear_eq_lem_9940 : ε₂ * (ε₁ + MatrixLinearNs2194) * a ≤ ε / 3) (matrix_linear_eq_lem_662 : ε₂ * MatrixLinearNs2194 * d ≤ ε)
    (h : V ≤ M * ((submoduleAbsDef_18 + χ * L) / f + MatrixLinearNs2194 * η) + A' + (V₀ + ε₂ * (H + 1) + PolynomialRingsNs402) + ε₂ * (η + MatrixLinearNs2194 * (W + L + 1))) :
    V ≤ V₀ + M * ((submoduleAbsDef_18 + (χ + ε) * L) / f + ε * H) +
      (M * (MatrixLinearNs2194 * ε₁ * (a + 1)) + A' + ε₂ + MatrixLinearNs298 + ε₂ * (ε₁ + MatrixLinearNs2194) * (a + 1)) := by
  have prop_fld_1538 : 0 ≤ M := by linarith
  have mvpoly_poly_eq_lem_1986 : η ≤ ε₁ * (a * (H + 1) + 1) := by
    rw [hη]; exact mul_le_mul_of_nonneg_left (by linarith) h1.le
  have polynomial_rings_eq_lem_4406 : MatrixLinearNs2194 * η ≤ ε / 3 * H + MatrixLinearNs2194 * ε₁ * (a + 1) := by
    have := mul_le_mul_of_nonneg_left mvpoly_poly_eq_lem_1986 h_step_hyp_34548
    have := mul_le_mul_of_nonneg_right e1 hH
    nlinarith
  have polynomial_rings_eq_lem_3516 : M * (MatrixLinearNs2194 * η) ≤ M * (ε / 3 * H + MatrixLinearNs2194 * ε₁ * (a + 1)) := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_4406 prop_fld_1538
  have polynomial_rings_exists_lem_690 : ε₂ * (H + 1) ≤ M * (ε / 3) * H + ε₂ := by
    have := mul_le_mul_of_nonneg_right e2 hH
    have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
    linarith
  have core_arithmetic_le_lem_4402 : ε₂ * (η + MatrixLinearNs2194 * (W + 1)) ≤ M * (ε / 3) * H + ε₂ * (ε₁ + MatrixLinearNs2194) * (a + 1) := by
    have c1 : MatrixLinearNs2194 * (W + 1) ≤ MatrixLinearNs2194 * (a * (H + 1) + 1) := mul_le_mul_of_nonneg_left (by linarith) h_step_hyp_34548
    have c2 : ε₂ * (η + MatrixLinearNs2194 * (W + 1)) ≤ ε₂ * ((ε₁ + MatrixLinearNs2194) * (a * (H + 1) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h2.le
    have matrix_linear_eq_lem_12938 := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 hH
    have combinatoricsGraphDef_634 : ε / 3 * H ≤ M * (ε / 3) * H := by
      have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
      linarith
    nlinarith
  have val_fld_2500 : ε₂ * MatrixLinearNs2194 * L ≤ M * (ε * L / f) := by
    have c1 : ε₂ * MatrixLinearNs2194 ≤ ε / f := by
      rw [le_div_iff₀ hf]
      exact (mul_le_mul_of_nonneg_left hfd (by positivity)).trans matrix_linear_eq_lem_662
    have c2 : ε₂ * MatrixLinearNs2194 * L ≤ ε * L / f := by
      have := mul_le_mul_of_nonneg_right c1 hL
      rwa [div_mul_eq_mul_div] at this
    have : 0 ≤ (M - 1) * (ε * L / f) := mul_nonneg (by linarith) (by positivity)
    linarith
  have val_fld_2352 : (submoduleAbsDef_18 + (χ + ε) * L) / f = (submoduleAbsDef_18 + χ * L) / f + ε * L / f := by ring
  rw [val_fld_2352]
  nlinarith

private theorem small {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : ∃ e > 0, e * x ≤ y :=
  ⟨y / (x + 1), by positivity, by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith⟩

theorem core_arithmetic_eq_lem_20558 : IsCoreArithmeticEqPred1626 := by
  intro pl mvpolyPolyDef_182 ch core ar g n hg
  obtain ⟨n₀, n₁, N₀, A₀, h₀, h₁, hodd, A, matrix_linear_eq_zero_lem_1486⟩ := ar g n hg
  refine ⟨N₀, A₀, fun d m ε hm hε => ?_⟩
  obtain ⟨MatrixLinearNs2194, h_step_hyp_34548, h_norm_lt_hyp_26⟩ := core g d N₀ hg
  obtain ⟨ε₁, p1, e1⟩ := small (x := MatrixLinearNs2194 * |A₀|) (y := ε / 3) (by positivity) (by positivity)
  obtain ⟨ε₂, p2, e2⟩ := small (x := (ε₁ + MatrixLinearNs2194) * |A₀| + MatrixLinearNs2194 * d + 1) (y := ε / 3) (by positivity) (by positivity)
  choose P hP using fun s => mvpolyPolyDef_182 d s ε₁ p1
  obtain ⟨A', hc⟩ := h_norm_lt_hyp_26 m hm
  refine ⟨m * (m - 1) / 2 * (MatrixLinearNs2194 * ε₁ * (|A₀| + 1)) + A' + ε₂ +
    (∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A m s p.1 p.2 ε₂|) + ε₂ * (ε₁ + MatrixLinearNs2194) * (|A₀| + 1), ?_⟩
  intro F K _ _ _ _ _ _ C hd hgen
  obtain ⟨Y, s, b, e, V, polynomial_rings_eq_of_mvpoly_poly_lem_560, hV, h_cont_hyp_126⟩ := matrix_linear_eq_zero_lem_1486 F K C hgen
  refine ⟨Y, s, b, V, ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560.branch, ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560.branch.inj, polynomial_rings_eq_of_mvpoly_poly_lem_560.ne, polynomial_rings_eq_of_mvpoly_poly_lem_560.schemes_curves_eq_lem_248⟩, polynomial_rings_eq_of_mvpoly_poly_lem_560.rat.1, polynomial_rings_eq_of_mvpoly_poly_lem_560.card⟩, polynomial_rings_eq_of_mvpoly_poly_lem_560.height, hV, ?_⟩
  intro E _ _ _ X R N f γ γ' hFE hX hR hli mvpoly_poly_submodule_exists_lem_6 hno
  have hN : N = dim g m := by
    have := finrank_span_eq_card hli
    rw [mvpoly_poly_submodule_exists_lem_6, ((ch K X).1 g m hgen hg hm).1] at this
    simpa using this.symm
  subst hN
  obtain ⟨p, hp, r, u, h_mem_hyp_2074, hmo⟩ := hP s F hd b ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560.branch.inj, polynomial_rings_eq_of_mvpoly_poly_lem_560.ne, polynomial_rings_eq_of_mvpoly_poly_lem_560.schemes_curves_eq_lem_248⟩
  have polynomial_rings_eq_lem_496 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hH : 0 ≤ C.H := (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have key := hc F K n C E X Y n₀ n₁ s r b u e R f γ γ' A₀ _ ε₂ _ hFE hd hgen h₀ h₁ hodd (by have := h_mem_hyp_2074.1; omega)
    (by positivity) hX polynomial_rings_eq_of_mvpoly_poly_lem_560 hmo (h_cont_hyp_126 m hm r p.1 p.2 u h_mem_hyp_2074 ε₂ p2) hR mvpoly_poly_submodule_exists_lem_6 hno
  have hE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have matrix_linear_eq_zero_lem_508 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h_eq_hyp_6110 : A m s p.1 p.2 ε₂ ≤ ∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A m s p.1 p.2 ε₂| := by
    refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun p => |A m s p.1 p.2 ε₂|)
      (fun _ _ => abs_nonneg _) hp).trans ?_)
    exact Finset.single_le_sum (f := fun s => ∑ p ∈ P s, |A m s p.1 p.2 ε₂|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by have := polynomial_rings_eq_of_mvpoly_poly_lem_560.card; omega))
  have x1 : 0 ≤ ε₂ * (MatrixLinearNs2194 * d) := by positivity
  have core_arithmetic_le_lem_5742 : 0 ≤ ε₂ * ((ε₁ + MatrixLinearNs2194) * |A₀|) := by positivity
  have fin := abelian_heights_le_of_abs_lem (M := m * (m - 1) / 2) (d := d) (a := |A₀|) (H := C.H) (ε := ε) (by nlinarith) hF
    (by exact_mod_cast hd) (pl.plain F).2.2.2.1 h_step_hyp_34548 hH hε p1 p2 rfl polynomial_rings_eq_of_mvpoly_poly_lem_560.height
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) h_eq_hyp_6110 (by linarith) (by linarith)
    (by linarith) (by linarith) key
  rw [div_le_iff₀' hE] at fin
  exact fin

end Arithmetic2.Parshin.WittSubspaceNs2

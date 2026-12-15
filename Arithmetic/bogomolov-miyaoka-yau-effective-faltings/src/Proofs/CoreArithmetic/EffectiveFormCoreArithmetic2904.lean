import Proofs.WittSubspace.ParshinMvpolyPolyFinrank
import Proofs.CoreArithmetic.CoreArithmeticNs1788PolynomialRingsEq

noncomputable section

namespace Arithmetic2.EffectiveForm

open Parshin Parshin.WittSubspaceNs2
open Module CoreArithmeticNs3662 NumberField DynamicalSetting
open scoped Classical

private theorem core_arithmetic_prop_lem_2904 {V M submoduleAbsDef_18 χ L f d MatrixLinearNs2194 η A' W V₀ PolynomialRingsNs402 MatrixLinearNs298 ε ε₁ ε₂ a H hb : ℝ} (hM : 1 ≤ M) (hf : 0 < f) (hfd : f ≤ d)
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

private theorem small {α : Type} [PolynomialRingsNs10 α] {x : α → ℝ} {y : α → ArtinGaloisNs2132} (hx : ArtinGaloisNs2378 x) (hy : ArtinGaloisNs2378 y) :
    ∃ e : α → ℝ, ArtinGaloisNs2378 (fun a => expDef_4 (e a)) ∧ ∀ a, 0 < (y a).val → 0 < e a ∧ e a * x a ≤ (y a).val / 3 :=
  ⟨fun a => (y a).val / (3 * (|x a| + 1)), hy.core_arithmetic_eq_lem_22710 (by fun_prop) fun a => by linarith [abs_nonneg (x a)],
    fun a h => ⟨by positivity, by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [le_abs_self (x a)]⟩⟩

theorem core_arithmetic_eq_lem_8976 : IsWittSubspaceEqPred826 := by
  intro pl ch ⟨c₁, t₁, mvpolyPolyDef_182⟩ ⟨c₂, c₃, t₂, t₃, core⟩ ⟨cN, coreArithmeticDef_2748, A, core_arithmetic_eq_lem_25240, artinGaloisDef_970, t₄, ar⟩
  obtain ⟨f₁, u₁, v₁⟩ := small (α := ℕ × ℕ × ℕ × ℕ × ℕ × ArtinGaloisNs2132) (y := fun p => p.2.2.2.2.2)
    (x := fun p => c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1) * |coreArithmeticDef_2748 (p.1, p.2.1)|) (by fun_prop) (by fun_prop)
  have w₁ : ArtinGaloisNs2378 f₁ := u₁.core_arithmetic_eq_lem_11790
  obtain ⟨f₂, tensorLiouvilleDef_56, v₂⟩ := small (α := ℕ × ℕ × ℕ × ℕ × ℕ × ArtinGaloisNs2132) (y := fun p => p.2.2.2.2.2)
    (x := fun p => (f₁ p + c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1)) * |coreArithmeticDef_2748 (p.1, p.2.1)| +
      c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1) * p.2.2.2.1 + 1) (by fun_prop) (by fun_prop)
  have w₂ : ArtinGaloisNs2378 f₂ := tensorLiouvilleDef_56.core_arithmetic_eq_lem_11790
  have w₃ : ArtinGaloisNs2378 fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ArtinGaloisNs2132 => A (p.1, p.2.1, p.2.2.1, p.2.2.2.2.1,
      ∑ s ∈ Finset.range (cN (p.1, p.2.1) + 1), c₁ (p.2.2.2.1, s, expDef_4 (f₁ p)), expDef_4 (f₂ p)) :=
    t₄.comp (.mvpoly_poly_eq_lem_28 (by fun_prop) (.mvpoly_poly_eq_lem_28 (by fun_prop) (.mvpoly_poly_eq_lem_28 (by fun_prop) (.mvpoly_poly_eq_lem_28 (by fun_prop) (.mvpoly_poly_eq_lem_28
      (CoreArithmeticNs1788.polynomial_rings_eq_of_mvpoly_poly_lem_4 (f := fun q : (ℕ × ℕ × ℕ × ℕ × ℕ × ArtinGaloisNs2132) × ℕ => c₁ (q.1.2.2.2.1, q.2, expDef_4 (f₁ q.1)))
        (t₁.comp (.mvpoly_poly_eq_lem_28 (by fun_prop) (.mvpoly_poly_eq_lem_28 (by fun_prop) (u₁.comp (by fun_prop))))) (by fun_prop)) tensorLiouvilleDef_56)))))
  refine ⟨cN, coreArithmeticDef_2748, fun p => p.2.2.2.2.1 * (p.2.2.2.2.1 - 1) / 2 *
      (c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1) * f₁ p * (|coreArithmeticDef_2748 (p.1, p.2.1)| + 1)) +
      c₃ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1, p.2.2.2.2.1) + f₂ p + A (p.1, p.2.1, p.2.2.1, p.2.2.2.2.1,
      ∑ s ∈ Finset.range (cN (p.1, p.2.1) + 1), c₁ (p.2.2.2.1, s, expDef_4 (f₁ p)), expDef_4 (f₂ p)) +
      f₂ p * (f₁ p + c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1)) * (|coreArithmeticDef_2748 (p.1, p.2.1)| + 1), core_arithmetic_eq_lem_25240, artinGaloisDef_970,
    .polynomial_rings_eq_lem_6698 (.polynomial_rings_eq_lem_6698 (by fun_prop) w₃) (by fun_prop), fun g n hg => ?_⟩
  obtain ⟨n₀, n₁, N₀, A₀, coreArithmeticDef_782, eA, h₀, h₁, hodd, matrix_linear_eq_zero_lem_1486⟩ := ar g n hg
  refine ⟨N₀, A₀, coreArithmeticDef_782, eA, fun J d m ε hm hε => ⟨_, rfl, ?_⟩⟩
  obtain ⟨MatrixLinearNs2194, polynomialRingsDef_244, h_step_hyp_34548, h_norm_lt_hyp_26⟩ := core g d N₀ J hg
  obtain ⟨A', matrix_linear_le_lem_188, hc⟩ := h_norm_lt_hyp_26 m hm
  obtain ⟨p1, e1⟩ := v₁ (g, n, J, d, m, expDef_4 ε) hε
  obtain ⟨p2, e2⟩ := v₂ (g, n, J, d, m, expDef_4 ε) hε
  dsimp only at e1 e2 ⊢
  rw [← coreArithmeticDef_782, ← eA, ← polynomialRingsDef_244] at e1 e2 ⊢
  rw [← matrix_linear_le_lem_188]
  generalize f₁ (g, n, J, d, m, expDef_4 ε) = ε₁ at p1 e1 e2 ⊢
  generalize f₂ (g, n, J, d, m, expDef_4 ε) = ε₂ at p2 e2 ⊢
  obtain ⟨a, matrix_linear_eq_lem_13958⟩ : ∃ a, a = ∑ s ∈ Finset.range (N₀ + 1), c₁ (d, s, expDef_4 ε₁) := ⟨_, rfl⟩
  rw [← matrix_linear_eq_lem_13958]
  choose P IsConvexMeasureExistsPred82 hP using fun s => mvpolyPolyDef_182 d s ε₁ p1
  clear coreArithmeticDef_782 eA polynomialRingsDef_244 matrix_linear_le_lem_188 v₁ v₂ w₃ core ar
  intro F K _ _ _ _ _ _ C hd hgen
  obtain ⟨Y, s, b, e, V, polynomial_rings_eq_of_mvpoly_poly_lem_560, hV, h_cont_hyp_126⟩ := matrix_linear_eq_zero_lem_1486 F K C hgen
  refine ⟨Y, s, b, V, ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560.branch, ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560.branch.inj, polynomial_rings_eq_of_mvpoly_poly_lem_560.ne, polynomial_rings_eq_of_mvpoly_poly_lem_560.schemes_curves_eq_lem_248⟩, polynomial_rings_eq_of_mvpoly_poly_lem_560.rat.1, polynomial_rings_eq_of_mvpoly_poly_lem_560.card⟩, polynomial_rings_eq_of_mvpoly_poly_lem_560.height, hV, ?_⟩
  intro E _ _ _ R N f γ γ' hFE hR hli mvpoly_poly_submodule_exists_lem_6 hno
  have hN : N = dim g m := by
    have := finrank_span_eq_card hli
    rw [mvpoly_poly_submodule_exists_lem_6, ((ch K Y).1 g m hgen hg hm).1] at this
    simpa using this.symm
  subst hN
  obtain ⟨p, hp, r, u, h_mem_hyp_2074, hmo⟩ := hP s F hd b ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560.branch.inj, polynomial_rings_eq_of_mvpoly_poly_lem_560.ne, polynomial_rings_eq_of_mvpoly_poly_lem_560.schemes_curves_eq_lem_248⟩
  have ha : ∀ j, linear_recurrence_exists_of_abs_lem (p.2 j) ≤ a := fun j => (IsConvexMeasureExistsPred82 s p hp j).trans (matrix_linear_eq_lem_13958 ▸ Finset.single_le_sum
    (f := fun s => c₁ (d, s, expDef_4 ε₁)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by have := polynomial_rings_eq_of_mvpoly_poly_lem_560.card; omega)))
  have polynomial_rings_eq_lem_496 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hH : 0 ≤ C.H := (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have key := hc F K n C E Y n₀ n₁ s r b u e R f γ γ' A₀ _ ε₂ _ hFE hd hgen h₀ h₁ hodd (by have := h_mem_hyp_2074.1; omega)
    (by positivity) polynomial_rings_eq_of_mvpoly_poly_lem_560 hmo (h_cont_hyp_126 J m hm r p.1 a p.2 u ha h_mem_hyp_2074 ε₂ p2) hR mvpoly_poly_submodule_exists_lem_6 hno
  have hE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have matrix_linear_eq_zero_lem_508 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have x1 : 0 ≤ ε₂ * (MatrixLinearNs2194 * d) := by positivity
  have core_arithmetic_le_lem_5742 : 0 ≤ ε₂ * ((ε₁ + MatrixLinearNs2194) * |A₀|) := by positivity
  have fin := core_arithmetic_prop_lem_2904 (M := m * (m - 1) / 2) (d := d) (a := |A₀|) (H := C.H) (ε := ε) (by nlinarith) hF
    (by exact_mod_cast hd) (pl.plain F).2.2.2.1 h_step_hyp_34548 hH hε p1 p2 rfl polynomial_rings_eq_of_mvpoly_poly_lem_560.height
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) le_rfl (by linarith) (by linarith)
    (by linarith) (by linarith) key
  rw [div_le_iff₀' hE] at fin
  exact fin

end Arithmetic2.EffectiveForm

import Proofs.WittSubspace.ParshinMvpolyPolyFinrank
import Proofs.CoreArithmetic.CoreArithmeticNs1788PolynomialRingsEq

noncomputable section

namespace Arithmetic2.EffectiveForm

open Parshin Parshin.WittSubspaceNs2
open Module CoreArithmeticNs3662 NumberField DynamicalSetting
open scoped Classical

private theorem abelian_heights_le_of_abs_lem {V m e PolynomialRingsNs410 IsMatrixLinearExistsPred212 ty Y c h_step_hyp_58368 η A B t : ℝ} (he : 0 < e) (hm : 2 ≤ m)
    (hη : 0 ≤ η) (hA : h_step_hyp_58368 ≤ A) (h1 : e * (V - PolynomialRingsNs410) ≤ IsMatrixLinearExistsPred212) (h2 : IsMatrixLinearExistsPred212 ≤ m * (m - 1) / 2 * ty + e * (B + t))
    (h3 : ty ≤ e * (Y + c + h_step_hyp_58368 * η)) : 
    V ≤ m * (m - 1) / 2 * (Y + A * η) + (PolynomialRingsNs410 + m * (m - 1) / 2 * c) + B + t := by
  have mvpoly_poly_eq_lem_1986 : m * (m - 1) / 2 * ty ≤ m * (m - 1) / 2 * (e * (Y + c + h_step_hyp_58368 * η)) :=
    mul_le_mul_of_nonneg_left h3 (by nlinarith)
  have polynomial_rings_eq_lem_4406 : m * (m - 1) / 2 * (Y + c + h_step_hyp_58368 * η) ≤ m * (m - 1) / 2 * (Y + c + A * η) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by nlinarith)
  have polynomial_rings_eq_lem_3516 := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_4406 he.le
  refine le_of_mul_le_mul_left ?_ he
  nlinarith

theorem log_eq_lem_180 : IsWittSubspaceEqPred236 := by
  intro pl mvpolyPolyDef_182 ch st psum ⟨c₁, t₁, hc₁⟩ ⟨c₂, t₂, hc₂⟩ ⟨c₃, t₃, hc₃⟩
  have t1 : ArtinGaloisNs2378 fun n : ℕ => Real.log n.factorial := .log_eq_lem_178 (by fun_prop)
  refine ⟨fun p => c₃ p.2 * (p.2.1 * p.2.1 + 1) + ∑ s ∈ Finset.range (p.2.2.1 + 1), c₁ (p.2.1, s) +
      (2 * p.1 - 2) * p.2.2.1,
    fun p => c₂ (p.2.2.1, p.2.2.2.2, (2 * p.2.2.2.2 - 1) * (p.1 - 1)) + p.2.2.2.2 * (p.2.2.2.2 - 1) / 2 *
      ((2 * p.1 - 2) * Real.log p.2.2.1.factorial + (2 * p.1 - 2) * (p.2.2.1 * p.2.2.1)),
    .polynomial_rings_eq_lem_6698 (.polynomial_rings_eq_lem_6698 (by fun_prop) (CoreArithmeticNs1788.log_le_lem (f := fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ => c₁ (q.1.2.1, q.2))
      (by fun_prop) (by fun_prop))) (by fun_prop),
    .polynomial_rings_eq_lem_6698 (by fun_prop) (.polynomial_rings_eq_lem_2186 (by fun_prop) (.polynomial_rings_eq_lem_6698 (.polynomial_rings_eq_lem_2186 (by fun_prop) (t1.comp (by fun_prop)))
      (by fun_prop))), fun g d N₀ J hg => ?_⟩
  obtain ⟨PolynomialRingsNs402, eA, h_eq_hyp_6110, h_eq_hyp_8302⟩ := hc₃ d N₀ J
  choose CoreArithmeticNs812 polynomialRingsDef_244 h_card_hyp_78 h_eq_hyp_7622 using fun s => hc₁ d s
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), CoreArithmeticNs812 s := Finset.sum_nonneg fun s _ => h_card_hyp_78 s
  refine ⟨PolynomialRingsNs402 * (d * d + 1) + ∑ s ∈ Finset.range (N₀ + 1), CoreArithmeticNs812 s + (2 * g - 2) * N₀, by simp only [eA, polynomialRingsDef_244],
    by positivity, fun m hm => ?_⟩
  obtain ⟨PolynomialRingsNs410, eL, hleft⟩ := hc₂ N₀ m (dim g m) (by omega)
  refine ⟨PolynomialRingsNs410 + m * (m - 1) / 2 * ((2 * g - 2) * Real.log N₀.factorial + (2 * g - 2) * (N₀ * N₀)), by rw [eL], ?_⟩
  clear eA polynomialRingsDef_244 eL hc₁ hc₂ hc₃
  intro F K _ _ _ _ _ _ n C E _ _ _ Y n₀ n₁ s r b u e R f γ γ' A₀ η ε B hFE hd hgen h₀ h₁ hodd hrs hη polynomial_rings_eq_of_mvpoly_poly_lem_560 hmo h_cont_hyp_126
    hR mvpoly_poly_submodule_exists_lem_6 hno
  obtain ⟨h_step_hyp_59480, h_step_hyp_62602⟩ := st F K n C g n₀ n₁ N₀ s Y b e A₀ polynomial_rings_eq_of_mvpoly_poly_lem_560
  obtain ⟨P⟩ := pl.IsDisjointAbsPrimeEventuallyPred F
  obtain ⟨c, q, ⟨hq, hq', hc⟩, h_eq_hyp_8388⟩ := h_eq_hyp_8302 F K n C hd P Y s r g n₀ n₁ b u η _ e R h_step_hyp_59480 hmo hgen hg h₀ h₁ hodd
    polynomial_rings_eq_of_mvpoly_poly_lem_560.rat.2 h_step_hyp_62602 hR
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := h_cont_hyp_126 _ ((((ch K Y).2.2 Y).2.2 m).2.2 _ f mvpoly_poly_submodule_exists_lem_6)
  obtain ⟨E', _, _, _, h_step_hyp_336, h_step_hyp_29334⟩ := (pl.plain E).2.1 Z
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨D⟩ := pl.below F E' T (hFE.trans h_step_hyp_336)
  choose ι hι using fun a : F => (hFE.trans h_step_hyp_336) (up a) ⟨a, rfl⟩
  obtain ⟨y, hy, hyi, hyf, polynomial_rings_le_lem_1006⟩ := psum F E' P T D R N₀.factorial (2 * g - 2) ((2 * g - 2) * (N₀ * (N₀ + η)))
    N₀.factorial_ne_zero hχ
  obtain ⟨l, hl, hlv, hlt⟩ := hleft F K n C E E' T Y Y s b f γ γ' hT h_step_hyp_336 h_step_hyp_59480
    (fun j => mvpoly_poly_submodule_exists_lem_6 ▸ Submodule.subset_span ⟨j, rfl⟩) hno
  have polynomial_rings_eq_lem_496 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hW := polynomial_rings_eq_of_mvpoly_poly_lem_560.height
  have hL := (pl.plain F).2.2.2.1
  have hsN : s ≤ N₀ := by have := polynomial_rings_eq_of_mvpoly_poly_lem_560.card; omega
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hE : (0 : ℝ) < finrank ℚ E' := by exact_mod_cast finrank_pos
  have hd' : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  generalize A₀ * (C.H + 1) = W at *
  have h_prod_ne_zero_hyp_6 : 0 ≤ W := polynomial_rings_eq_lem_496.trans hW
  have x0 : 0 ≤ W + IsSumLtPred F + 1 := by positivity
  have x1 : 0 ≤ PolynomialRingsNs402 * (d * d + 1) * (W + IsSumLtPred F + 1) := by positivity
  have core_arithmetic_le_lem_5742 := mul_nonneg hS x0
  have core_arithmetic_le_lem_5916 : 0 ≤ (2 * g - 2) * N₀ * (W + IsSumLtPred F + 1) := by positivity
  have hh : PolynomialRingsNs402 * (finrank ℚ F * (finrank ℚ F * W) + ht b + IsSumLtPred F + 1) ≤ η + (PolynomialRingsNs402 * (d * d + 1) +
      ∑ s ∈ Finset.range (N₀ + 1), CoreArithmeticNs812 s + (2 * g - 2) * N₀) * (W + IsSumLtPred F + 1) := by
    have core_arithmetic_le_lem_1694 : (finrank ℚ F : ℝ) * (finrank ℚ F * W) ≤ d * (d * W) := by gcongr
    have y2 : 0 ≤ (d : ℝ) * d * (IsSumLtPred F + 1) := by positivity
    have h_val_hyp_172 : PolynomialRingsNs402 * (finrank ℚ F * (finrank ℚ F * W) + ht b + IsSumLtPred F + 1) ≤ PolynomialRingsNs402 * ((d * d + 1) * (W + IsSumLtPred F + 1)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) h_eq_hyp_6110
    nlinarith
  have key := IsConvexMeasureExistsPred82 E' T (fun ν w => (c ν w).map ι) (fun _ => ι q) _ y l h_step_hyp_29334
    (fun ν => ⟨fun h => hq (by have := hι q; rw [h] at this; simpa [up] using this.symm), fun w hw =>
      ⟨fun h => (hc ν w hw).1 ?_, fun i => by simpa only [Matrix.map_apply, hι] using ((hc ν w hw).2 i).trans hh⟩⟩)
    (by simpa only [hι] using hq'.trans hh) (fun a => (h_eq_hyp_7622 s F hd b r u η hη h_step_hyp_59480.points hmo a).trans ?_) hy hl hlv
    (fun v => ?_) (fun v => ?_)
  · refine abelian_heights_le_of_abs_lem hE (by exact_mod_cast hm) (h_step_hyp_58368 := (2 * g - 2) * N₀) hη ?_ hlt key (polynomial_rings_le_lem_1006.trans (le_of_eq (by ring)))
    have : 0 ≤ PolynomialRingsNs402 * (d * d + 1) := by positivity
    linarith
  · have e1 : (algebraMap E' ArtinGaloisStruct462).mapMatrix ((c ν w).map ι) = (algebraMap F ArtinGaloisStruct462).mapMatrix (c ν w) := by
      ext i j; exact hι _
    have e2 := (algebraMap E' ArtinGaloisStruct462).map_det ((c ν w).map ι)
    rw [h, e1, ← RingHom.map_det, map_zero] at e2
    exact (map_eq_zero _).1 e2.symm
  · have core_arithmetic_le_lem_1694 : CoreArithmeticNs812 s ≤ ∑ s ∈ Finset.range (N₀ + 1), CoreArithmeticNs812 s :=
      Finset.single_le_sum (fun s _ => h_card_hyp_78 s) (Finset.mem_range.2 (by omega))
    have y2 : CoreArithmeticNs812 s * (ht b + IsSumLtPred F + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), CoreArithmeticNs812 s) * (W + IsSumLtPred F + 1) :=
      mul_le_mul core_arithmetic_le_lem_1694 (by linarith) (by positivity) hS
    nlinarith
  · obtain ⟨σ, hσ⟩ := hT.inf v
    have e1 : ⇑(T.inf v) = fun a => ‖σ a‖ := funext hσ
    have e2 := (mvpolyPolyDef_182.pole (T.inf v) s r b u).1 η hη (e1 ▸ hmo.inf σ)
    have matrix_linear_eq_lem_9940 : (r : ℝ) ≤ N₀ := by exact_mod_cast hrs.trans hsN
    rw [hyi]
    exact mul_le_mul_of_nonneg_left (e2.trans (by gcongr)) hχ
  · have := h_eq_hyp_8388 (T.fin v) (D.fin v) (D.t v) (hT.fin v) (one_pos.trans_le (D.pos v)) (D.mvpoly_poly_exists_lem_152 v)
    rw [hyf]
    simpa only [matrix_linear_eq_lem_120, Matrix.map_apply, hι] using this

end Arithmetic2.EffectiveForm

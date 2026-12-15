import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

theorem artin_galois_eq_lem_3678 : IsArtinGaloisEqPred258 := by
  intro k hY hH hG L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE K _ _ _ _ hK B hI n d hd ι _ s m z s0 hs hz hm
  have mvpolyPolySumDef_62 := k.artin_galois_eq_lem_4804 hb
  have := hb.core_arithmetic_eq_lem_294
  obtain ⟨⟨convexMeasureDef_642, l1⟩, hh⟩ := hH L Ω F t hb hg ρ r E η ξ hE
  obtain ⟨⟨u0, u1⟩, ⟨matrixLinearDef_936, g1⟩, -⟩ := hh n d hd
  have core_arithmetic_eq_lem_3926 := hI.polynomial_rings_mem_of_has_deriv_deriv_lem F _ rfl ι s s0
  obtain ⟨Z₁, matrix_linear_mem_lem_1776, h1⟩ := core_arithmetic_eq_lem_3926.convexMeasureDef_638 _ _ u0
  obtain ⟨Z₂, matrix_linear_ne_zero_lem_38, h2⟩ := core_arithmetic_eq_lem_3926.convexMeasureDef_638 _ _ convexMeasureDef_642
  obtain ⟨Z₃, matrix_linear_mem_lem_616, h3⟩ := core_arithmetic_eq_lem_3926.convexMeasureDef_638 _ _ matrixLinearDef_936
  obtain ⟨h_step_hyp_2916, polynomialRingsDef_754, h4⟩ := hm
  obtain ⟨l', l, hl, -⟩ := (hY L Ω F ι s).1 (fun q => ∃ l : ι → L, (∀ z ∈ Z₁ ∪ Z₂ ∪ Z₃ ∪ h_step_hyp_2916, l ⬝ᵥ z ≠ 0) ∧ True)
    ⟨Z₁ ∪ Z₂ ∪ Z₃ ∪ h_step_hyp_2916, by simp [matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754], fun l hl => ⟨l, hl, trivial⟩⟩
  have matrix_linear_le_lem_512 := h4 l fun z hz => hl z (by simp [hz])
  generalize hσ : ∑ i, IsAbelianHeightsLePred24 Ω (l i) * s i = σ at matrix_linear_le_lem_512
  obtain ⟨h_step_hyp_7516, -, p1⟩ := h1 l (fun z hz => hl z (by simp [hz])) σ hσ.symm
  obtain ⟨-, -, p2⟩ := h2 l (fun z hz => hl z (by simp [hz])) σ hσ.symm
  obtain ⟨-, -, core_arithmetic_ne_zero_lem_70⟩ := h3 l (fun z hz => hl z (by simp [hz])) σ hσ.symm
  have p0 := core_arithmetic_eq_lem_3926.fibre
  choose ψ hψ h_measurable_hyp_84 h_diff_on_diff_hyp_28 using hG L Ω F t hb hg ρ r E η ξ hE n d hd
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 s0
  have fs : ∀ y : Place Ω F, {n | ∃ i, s i ≠ 0 ∧ y.nat_deg_exists_lem (s i) = n}.Finite := fun y =>
    (Set.finite_range fun i => y.nat_deg_exists_lem (s i)).subset fun _ ⟨i, _, e⟩ => ⟨i, e⟩
  have h_step_hyp_37942 : ∀ (y : Place Ω F) i, y.suppSumProdDef (low s y) (s i) := fun y i => (em _).imp id fun h =>
    csInf_le (fs y).bddBelow ⟨i, h, rfl⟩
  have fin : (Function.support fun y : Place Ω F => -low s y).Finite := by
    refine (Set.finite_iUnion fun i : {i // s i ≠ 0} => k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_6160 Ω F _ i.2).subset fun y hy => ?_
    obtain ⟨i, hi, e⟩ : low s y ∈ {n | ∃ i, s i ≠ 0 ∧ y.nat_deg_exists_lem (s i) = n} := Set.Nonempty.csInf_mem ⟨_, i₀, hi₀, rfl⟩
      (fs y)
    exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, fun h => hy (by simp [← e, h])⟩
  have pos : ∀ y, 0 ≤ (core_arithmetic_eq_lem_300 Ω σ + matrix_eq_of_mvpoly_poly_lem_14 Ω s) y := fun y => by
    have : y.suppSumProdDef (low s y) σ := hσ ▸ y.sum_mem_lem_1008 k.polynomial_rings_mem_of_has_deriv_deriv_lem.artinGaloisDef_482 _ _ _ fun i _ => by
      simpa using y.matrix_linear_le_lem_176 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308 (y.artin_galois_eq_lem_1500 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_270 _) (h_step_hyp_37942 y i)
    rw [Finsupp.add_apply, supp_eq_lem k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_6160 h_step_hyp_7516, matrix_eq_of_mvpoly_poly_lem_14, SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ fin]
    linarith [(y.matrix_linear_iff_lem_570 h_step_hyp_7516).1 this]
  have dg : ((matrix_eq_of_mvpoly_poly_lem_14 Ω s).deg_ne_lem : ℝ) = (core_arithmetic_eq_lem_300 Ω σ + matrix_eq_of_mvpoly_poly_lem_14 Ω s).sum fun _ c => (c : ℝ) := by
    have : (core_arithmetic_eq_lem_300 Ω σ + matrix_eq_of_mvpoly_poly_lem_14 Ω s).deg_ne_lem = (matrix_eq_of_mvpoly_poly_lem_14 Ω s).deg_ne_lem := by rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_6542 Ω F σ h_step_hyp_7516, zero_add]
    rw [← this, SchemesCurvesNs8.deg_ne_lem, Finsupp.sum, Finsupp.sum, Int.cast_sum]
  set A := core_arithmetic_eq_lem_300 Ω σ + matrix_eq_of_mvpoly_poly_lem_14 Ω s with hA
  have matrix_linear_le_lem_2338 : ∀ y ∈ A.support, ConvexMeasureNs18 ((A y : ℝ) • ψ y) := fun y _ =>
    mvpolyPolySumDef_62.map₂ (fun u _ => (A y : ℝ) * u) _ _ (by simp) (hψ y) (hψ y)
  obtain ⟨s1, s2⟩ := mvpolyPolySumDef_62.val_fld_2324.core_arithmetic_prop_lem_8 mvpolyPolySumDef_62.both A.support _ matrix_linear_le_lem_2338
  have le := mvpolyPolySumDef_62.val_fld_2324.mono mvpolyPolySumDef_62.both s1 hz fun b => by
    obtain ⟨μ, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := matrix_linear_le_lem_512 b
    rw [matrixLinearDef_392, ← hs, ← hA, Finsupp.sum] at core_arithmetic_exists_lem_182
    rw [Finset.sum_apply]
    exact (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h_diff_on_diff_hyp_28 y b μ witt_subspace_eq_lem_336) (by exact_mod_cast pos y)).trans core_arithmetic_exists_lem_182
  rw [s2, Finset.sum_congr rfl fun y _ => mvpolyPolySumDef_62.val_fld_2324.smul _ _ (hψ y)] at le
  have e : 3 * ∑ y ∈ A.support, (A y : ℝ) * integrable_integral_eq_of_tendsto_lem (ψ y) = 3 * A.sum (fun y c => c * affineHeight L (fun i : d => i.1.s) t y) +
      A.sum (fun y c => c * affineHeight L (fun q : E.l => q.1) t y) - E.k * A.sum (fun _ c => (c : ℝ)) -
        3 * A.sum fun y c => c * affineHeight L (fun i : d => i.1.g.2) t y := by
    simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by linear_combination (A y : ℝ) * h_measurable_hyp_84 y
  rw [u1, SchemesCurvesNs8.matrix_linear_le_lem_708] at p1
  rw [l1, SchemesCurvesNs8.matrix_linear_le_lem_708] at p2
  rw [g1, SchemesCurvesNs8.matrix_linear_le_lem_708] at core_arithmetic_ne_zero_lem_70
  rw [dg] at p0
  push_cast at p1 p2 core_arithmetic_ne_zero_lem_70
  simp only [artinGaloisDef_34, artinGaloisDef_1328, cont_deriv_norm_eq_lem_4, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Rat.smul_def]
  push_cast
  linear_combination le - e / 3 + p1 + p2 / 3 - E.k / 3 * p0 - core_arithmetic_ne_zero_lem_70

end Arithmetic2.Parshin.ArtinGaloisNs2

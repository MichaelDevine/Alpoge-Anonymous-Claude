import Mathlib
import Proofs.CombinatoricsGraph.PMatrixLinearNs1222
import Proofs.ComplexAnalytic.ComplexAnalyticNs84ComplexAnalyticEq
import Proofs.CoreArithmetic.ComplexAnalyticNs84Cont66
import Proofs.CombinatoricsGraph.PCombinatoricsGraphNe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.P
namespace CombinatoricsGraphNs316

open Polynomial Filter Topology

noncomputable section

theorem nat_deg_exists_lem_8 (n : ℕ) : ∀ F : CoreArithmeticNs16[X], F.Monic → F.natDegree = n →
    ∃ (e : ℕ+) (m : Multiset CoreArithmeticNs16), F.map (matrix_linear_ne_zero_lem_412 e) = (m.map fun a => X - C a).prod := by
  induction n with
  | zero =>
    intro F hF hn
    refine ⟨1, 0, ?_⟩
    rw [Multiset.map_zero, Multiset.prod_zero, eq_one_of_monic_natDegree_zero hF hn,
      Polynomial.map_one]
  | succ n ih =>
    intro F hF hn
    have h_eq_hyp_1120 : (F.map ev).Monic := hF.map ev
    have IsPolyCoeffNatDegLePred6 : (F.map ev).natDegree = n + 1 := by rw [hF.natDegree_map, hn]
    have hF0 : F.map ev ≠ 0 := h_eq_hyp_1120.ne_zero
    obtain ⟨sumDef_200, hy0⟩ := IsAlgClosed.exists_root (F.map ev) (by
      rw [degree_eq_natDegree hF0, IsPolyCoeffNatDegLePred6]; exact_mod_cast n.succ_ne_zero)
    obtain ⟨e, y, -, hy⟩ := combinatorics_graph_eq_lem_5408 F sumDef_200 hF0 hy0
    have h_eq_hyp_8116 : (F.map (matrix_linear_ne_zero_lem_412 e)).Monic := hF.map _
    have hQ := mul_divByMonic_eq_iff_isRoot.mpr hy
    have h_eq_hyp_5318 : (F.map (matrix_linear_ne_zero_lem_412 e) /ₘ (X - C y)).Monic :=
      (monic_X_sub_C y).of_mul_monic_left (by rw [hQ]; exact h_eq_hyp_8116)
    have h_step_hyp_19510 : (F.map (matrix_linear_ne_zero_lem_412 e) /ₘ (X - C y)).natDegree = n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C y), hF.natDegree_map, hn, natDegree_X_sub_C]
      omega
    obtain ⟨e2, log_sum_prod_exists_lem, matrix_linear_eq_zero_lem_508⟩ := ih _ h_eq_hyp_5318 h_step_hyp_19510
    refine ⟨e2 * e, matrix_linear_ne_zero_lem_412 e2 y ::ₘ log_sum_prod_exists_lem, ?_⟩
    rw [← deriv_le_lem_10 complex_analytic_eq_lem_450, ← Polynomial.map_map, ← hQ, Polynomial.map_mul, matrix_linear_eq_zero_lem_508,
      Multiset.map_cons, Multiset.prod_cons, Polynomial.map_sub, map_X, map_C]

def combinatoricsGraphDef_544 : MatrixLinearNs1222 →+* Germ (𝓝 (0 : ℂ)) ℂ[X] where
  toFun f := Germ.map (fun z : ℂ => C z) f
  map_one' := by
    show Germ.map _ ((fun _ => (1 : ℂ) : ℂ → ℂ) : MatrixLinearNs1222) = ((fun _ => (1 : ℂ[X]) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
    rw [Germ.map_coe]
    congr 1
  map_mul' f g := Germ.inductionOn₂ f g fun f g => by
    show Germ.map _ ((f * g : ℂ → ℂ) : MatrixLinearNs1222) = Germ.map _ (f : MatrixLinearNs1222) * Germ.map _ (g : MatrixLinearNs1222)
    rw [Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_mul]
    congr 1
    try (funext z; simp)
  map_zero' := by
    show Germ.map _ ((fun _ => (0 : ℂ) : ℂ → ℂ) : MatrixLinearNs1222) = ((fun _ => (0 : ℂ[X]) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
    rw [Germ.map_coe]
    congr 1
    try (funext z; simp)
  map_add' f g := Germ.inductionOn₂ f g fun f g => by
    show Germ.map _ ((f + g : ℂ → ℂ) : MatrixLinearNs1222) = Germ.map _ (f : MatrixLinearNs1222) + Germ.map _ (g : MatrixLinearNs1222)
    rw [Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_add]
    congr 1
    try (funext z; simp)

def combinatoricsGraphDef_210 : CoreArithmeticNs16 →+* Germ (𝓝 (0 : ℂ)) ℂ[X] := combinatoricsGraphDef_544.comp CoreArithmeticNs16.subtype

theorem combinatorics_graph_eq_lem_5478 (b : CoreArithmeticNs16) :
    combinatoricsGraphDef_210 b = ((fun s => C (polynomial_rings_eq_lem_74 b s) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  show Germ.map _ (b : MatrixLinearNs1222) = _
  rw [← combinatorics_graph_exists_lem_274 b, Germ.map_coe]
  rfl

theorem combinatorics_graph_eq_lem_2036 (e : ℕ+) (b : CoreArithmeticNs16) :
    combinatoricsGraphDef_210 (matrix_linear_ne_zero_lem_412 e b) = ((fun s => C (polynomial_rings_eq_lem_74 b (s ^ (e : ℕ))) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  show Germ.map _ ((b : MatrixLinearNs1222).compTendsto (fun t : ℂ => t ^ (e : ℕ)) (tendsto_eq_lem_208 e)) = _
  rw [← combinatorics_graph_exists_lem_274 b, Germ.coe_compTendsto, Germ.map_coe]
  rfl

theorem coeff_nat_deg_sum_mem_lem_20 (φ : CoreArithmeticNs16 →+* Germ (𝓝 (0 : ℂ)) ℂ[X]) (g : CoreArithmeticNs16 → ℂ → ℂ)
    (hφ : ∀ b, φ b = ((fun s => C (g b s) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])) (F : CoreArithmeticNs16[X]) :
    F.eval₂ φ ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) =
      ((fun s => ∑ j ∈ Finset.range (F.natDegree + 1), C (g (F.coeff j) s) * X ^ j :
        ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  rw [eval₂_eq_sum_range]
  calc ∑ j ∈ Finset.range (F.natDegree + 1), φ (F.coeff j) * ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) ^ j
      = ∑ j ∈ Finset.range (F.natDegree + 1),
          Germ.coeRingHom (𝓝 (0 : ℂ)) (fun s => C (g (F.coeff j) s) * X ^ j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hφ]
        rfl
    _ = Germ.coeRingHom (𝓝 (0 : ℂ))
          (∑ j ∈ Finset.range (F.natDegree + 1), fun s => C (g (F.coeff j) s) * X ^ j) :=
        (map_sum _ _ _).symm
    _ = _ := by
        rw [Finset.sum_fn]
        rfl

theorem combinatorics_graph_eq_lem_2542 (m : Multiset CoreArithmeticNs16) (h : CoreArithmeticNs16 → ℂ → ℂ[X]) :
    (m.map fun y => ((h y : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])).prod =
      ((fun s => (m.map fun y => h y s).prod : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  induction m using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    rfl
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih]
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rfl

theorem combinatorics_graph_eventually_lem_10 (a : CoreArithmeticNs16) (ha : a ≠ 0) (e : ℕ+) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), polynomial_rings_eq_lem_74 a (s ^ (e : ℕ)) ≠ 0 := by
  obtain ⟨g, hg, hfg⟩ := combinatorics_graph_eq_lem_4398 a
  have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), polynomial_rings_eq_lem_74 a z ≠ 0 := by
    rcases hg.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      apply ha
      apply Subtype.ext
      rw [← combinatorics_graph_exists_lem_274 a]
      show ((polynomial_rings_eq_lem_74 a : ℂ → ℂ) : MatrixLinearNs1222) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : MatrixLinearNs1222)
      exact Germ.coe_eq.mpr (hfg.trans (h.mono fun z hz => hz))
    · filter_upwards [h, hfg.filter_mono nhdsWithin_le_nhds] with z hz hz'
      rw [hz']
      exact hz
  have ht : Tendsto (fun s : ℂ => s ^ (e : ℕ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(tendsto_eq_lem_208 e).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact pow_ne_zero _ hs
  exact ht.eventually h1


theorem combinatorics_graph_eq_lem_332 : IsPolyEventuallyPred2 := by
  classical
  intro F hF
  have hA := combinatorics_graph_eventually_lem_10 F.leadingCoeff (leadingCoeff_ne_zero.mpr hF)
  by_cases hd : F.natDegree = 0
  · refine ⟨1, 0, ?_⟩
    filter_upwards [hA 1] with s hs w hw
    exfalso
    have h2 : (matrix_linear_eventually_of_cont_lem F (s ^ ((1 : ℕ+) : ℕ))).eval w = polynomial_rings_eq_lem_74 F.leadingCoeff (s ^ ((1 : ℕ+) : ℕ)) := by
      simp [matrix_linear_eventually_of_cont_lem, hd, leadingCoeff]
    exact hs (h2.symm.trans hw.eq_zero)
  have core_arithmetic_eq_lem_3242 : 1 ≤ F.natDegree := Nat.one_le_iff_ne_zero.mpr hd
  obtain ⟨e, m, hm⟩ := nat_deg_exists_lem_8 _ _ (monic_integralNormalization hF) rfl
  refine ⟨e, m, ?_⟩
  have key := integralNormalization_eval₂_leadingCoeff_mul core_arithmetic_eq_lem_3242 (combinatoricsGraphDef_210.comp (matrix_linear_ne_zero_lem_412 e))
    ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
  rw [← eval₂_map, hm, eval₂_multiset_prod, Multiset.map_map,
    coeff_nat_deg_sum_mem_lem_20 (combinatoricsGraphDef_210.comp (matrix_linear_ne_zero_lem_412 e)) (fun b s => polynomial_rings_eq_lem_74 b (s ^ (e : ℕ)))
      (fun b => combinatorics_graph_eq_lem_2036 e b)] at key
  have mvpoly_poly_tot_deg_le_lem_206 : (m.map ((eval₂ combinatoricsGraphDef_210 ((combinatoricsGraphDef_210.comp (matrix_linear_ne_zero_lem_412 e)) F.leadingCoeff *
        ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]))) ∘ fun a => X - C a)) =
      m.map fun y => ((fun s => C (polynomial_rings_eq_lem_74 F.leadingCoeff (s ^ (e : ℕ))) * X - C (polynomial_rings_eq_lem_74 y s) :
        ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
    refine Multiset.map_congr rfl fun y _ => ?_
    simp only [Function.comp_apply, eval₂_sub, eval₂_X, eval₂_C, RingHom.comp_apply]
    rw [combinatorics_graph_eq_lem_2036, combinatorics_graph_eq_lem_5478]
    rfl
  rw [mvpoly_poly_tot_deg_le_lem_206, combinatorics_graph_eq_lem_2542, RingHom.comp_apply, combinatorics_graph_eq_lem_2036] at key
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := Germ.coe_eq.mp key
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12.filter_mono nhdsWithin_le_nhds, hA e] with s hs hAs w hw
  have h2 := congrArg (eval w) hs
  simp only [eval_multiset_prod, Multiset.map_map] at h2
  have h3 : eval w ((C (polynomial_rings_eq_lem_74 F.leadingCoeff (s ^ (e : ℕ))) ^ (F.natDegree - 1) *
      ∑ j ∈ Finset.range (F.natDegree + 1), C (polynomial_rings_eq_lem_74 (F.coeff j) (s ^ (e : ℕ))) * X ^ j)) = 0 := by
    rw [eval_mul]
    have h4 : eval w (∑ j ∈ Finset.range (F.natDegree + 1),
        C (polynomial_rings_eq_lem_74 (F.coeff j) (s ^ (e : ℕ))) * X ^ j) = 0 := hw.eq_zero
    rw [h4, mul_zero]
  have h5 := h2.trans h3
  obtain ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h5)
  refine ⟨v, core_arithmetic_eq_lem_15176, ?_⟩
  simp only [Function.comp_apply, eval_sub, eval_mul, eval_C, eval_X] at abs_sum_le_lem_246
  rw [eq_div_iff hAs]
  linear_combination abs_sum_le_lem_246

end

end CombinatoricsGraphNs316

theorem combinatorics_graph_eq_lem_152 : IsPolyExistsPred12 := fun F hF => CombinatoricsGraphNs316.nat_deg_exists_lem_8 _ F hF rfl

theorem combinatorics_graph_eq_lem_5678 : IsPolyEventuallyPred2 := CombinatoricsGraphNs316.combinatorics_graph_eq_lem_332

theorem combinatorics_graph_eq_lem_4604 : BinaryPolynomial := ⟨combinatorics_graph_eq_lem_5408, combinatorics_graph_eq_lem_152, combinatorics_graph_eq_lem_5678⟩

end PolynomialRingsNs360.P

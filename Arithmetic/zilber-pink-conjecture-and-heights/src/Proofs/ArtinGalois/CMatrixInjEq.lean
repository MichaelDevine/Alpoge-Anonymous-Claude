import Mathlib
import Proofs.ArtinGalois.CPoly30
import Proofs.CoreArithmetic.CoreArithmeticNs3272DiscrDiffOn
import Proofs.MatrixLinear.AbelianHeightsNs220RiemannZetaNe
import Proofs.MatrixLinear.MatrixLinearNs2352PolyDiscrCoeff

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.C

open Polynomial UpperHalfPlane

noncomputable section

namespace AbelianHeightsNs342

theorem matrix_inj_eq_lem_42 : Countable (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  Function.Injective.countable
    (f := fun (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) => (γ : Matrix (Fin 2) (Fin 2) ℤ) i j)
    (fun _a _b h => Subtype.ext (Matrix.ext fun i j => congrFun (congrFun h i) j))

theorem abs_prop_lem_6 (h_step_hyp_8718 : PolynomialRingsNs360.P.IsCombinatoricsGraphExistsPred36) (N : ℕ) (x : ℂ) :
    {y | IsPolynomialRingsExistsPred266 N x y}.Countable := by
  have := matrix_inj_eq_lem_42
  by_cases h : ∃ h_lt_hyp_930 : ℍ, discrDef_12 h_lt_hyp_930 = x
  · obtain ⟨h_lt_hyp_930, h_le_hyp_8702⟩ := h
    have hsub : {y | IsPolynomialRingsExistsPred266 N x y} ⊆
        Set.range (fun γ : Matrix.SpecialLinearGroup (Fin 2) ℤ => artinGaloisDef_834 ((N : ℂ) * ((γ • h_lt_hyp_930 : ℍ) : ℂ))) := by
      rintro y ⟨τ, τ', hτ', hx, hy⟩
      obtain ⟨γ, hγ⟩ := h_step_hyp_8718 h_lt_hyp_930 τ (h_le_hyp_8702.trans hx)
      refine ⟨γ, ?_⟩
      show artinGaloisDef_834 ((N : ℂ) * ((γ • h_lt_hyp_930 : ℍ) : ℂ)) = y
      rw [← hγ, ← hτ', norm_iff_lem_6, hy]
    exact (Set.countable_range _).mono hsub
  · have he : {y | IsPolynomialRingsExistsPred266 N x y} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨τ, τ', -, hx, -⟩
      exact h ⟨τ, hx.symm⟩
    rw [he]
    exact Set.countable_empty

theorem abs_eq_lem_744 (h_step_hyp_8718 : PolynomialRingsNs360.P.IsCombinatoricsGraphExistsPred36) (h_step_hyp_39536 : PolynomialRingsNs360.J.IsPolyIffPred) (N : ℕ) (hN : 1 ≤ N) (x : ℂ) :
    {y | IsPolynomialRingsExistsPred266 N x y}.Finite := by
  obtain ⟨Φ, -, hΦ⟩ := h_step_hyp_39536 N hN
  have h_closed_hyp_32 : {y | IsPolynomialRingsExistsPred266 N x y} = {y | (Φ.map (evalRingHom x)).IsRoot y} := by
    ext y
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, map_evalRingHom_eval, hΦ]
  have coeff_ne_zero_of_val_lem : Φ.map (evalRingHom x) ≠ 0 := by
    intro h0
    apply not_countable_complex
    have : (Set.univ : Set ℂ) = {y | IsPolynomialRingsExistsPred266 N x y} := by
      rw [h_closed_hyp_32]
      ext y
      simp [h0]
    rw [this]
    exact abs_prop_lem_6 h_step_hyp_8718 N x
  rw [h_closed_hyp_32]
  exact Polynomial.finite_setOfPred_isRoot coeff_ne_zero_of_val_lem

end AbelianHeightsNs342

theorem artin_galois_prop_lem_2964
    (h_step_hyp_20296 : ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), IsPolynomialRingsExistsPred266 N x y → IsPolynomialRingsExistsPred266 N (σ x) (σ y))
    (val_fld_5610 : SchemesCurvesNs34) : IsArtinGaloisEqPred1496 := by
  intro N x y hxy hx
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    exact absurd hxy (polynomial_rings_eq_lem_5200 _ _)
  have hfin := AbelianHeightsNs342.abs_eq_lem_744 PolynomialRingsNs360.J.matrix_linear_eq_lem_12044 PolynomialRingsNs360.J.matrix_linear_eq_lem_9994 N hN x
  have h_step_hyp_17542 : IsAlgebraic (IntermediateField.adjoin ℚ ({x} : Set ℂ)) y := by
    by_contra matrix_linear_mem_lem_1702
    have hinf : (Set.range (fun m : ℤ => y + (m : ℂ))).Infinite :=
      Set.infinite_range_of_injective (fun a b h => by simpa using h)
    apply hinf
    apply hfin.subset
    rintro _ ⟨m, rfl⟩
    obtain ⟨σ, hσ⟩ := val_fld_5610 (IntermediateField.adjoin ℚ ({x} : Set ℂ)) y matrix_linear_mem_lem_1702 m
    have h_step_hyp_32424 : σ x = x :=
      σ.commutes (⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ :
        IntermediateField.adjoin ℚ ({x} : Set ℂ))
    have h2 : IsPolynomialRingsExistsPred266 N (σ x) (σ y) := h_step_hyp_20296 (σ : ℂ →+* ℂ) N x y hxy
    rw [h_step_hyp_32424, hσ] at h2
    exact h2
  have : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ ({x} : Set ℂ)) :=
    IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
  exact h_step_hyp_17542.restrictScalars ℚ

end

end PolynomialRingsNs360.C


namespace PolynomialRingsNs360.C

open Polynomial

noncomputable section

theorem artin_galois_eq_lem_7448 : IsMatrixLinearEqPred740 := by
  intro k _ _ Φ
  classical
  let cs : Finset ℂ :=
    Φ.support.biUnion (fun i => (Φ.coeff i).support.image (fun l => (Φ.coeff i).coeff l))
  let W : Submodule k ℂ := Submodule.span k (cs : Set ℂ)
  have hmem : ∀ i l, (Φ.coeff i).coeff l ∈ W := by
    intro i l
    by_cases h : (Φ.coeff i).coeff l = 0
    · rw [h]
      exact W.zero_mem
    · apply Submodule.subset_span
      have hi : i ∈ Φ.support := by
        rw [mem_support_iff]
        intro h'
        apply h
        rw [h', coeff_zero]
      have hl : l ∈ (Φ.coeff i).support := mem_support_iff.2 h
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image.2 ⟨l, hl, rfl⟩⟩)
  have hfd : FiniteDimensional k W := FiniteDimensional.span_finset k cs
  let combinatoricsGraphDef_180 := Module.finBasis k W
  let f : ℕ → ℕ → Fin (Module.finrank k W) → k := fun i l j => combinatoricsGraphDef_180.repr ⟨_, hmem i l⟩ j
  have core_arithmetic_eq_zero_lem_46 : ∀ i l j, (Φ.coeff i).coeff l = 0 → f i l j = 0 := by
    intro i l j h
    have h0 : (⟨_, hmem i l⟩ : W) = 0 := Subtype.ext h
    simp only [f, h0, map_zero, Finsupp.zero_apply]
  let Ψ : Fin (Module.finrank k W) → Polynomial (Polynomial k) := fun j =>
    ∑ i ∈ Φ.support, monomial i (∑ l ∈ (Φ.coeff i).support, monomial l (f i l j))
  have hΨ : ∀ j i l, ((Ψ j).coeff i).coeff l = f i l j := by
    intro j i l
    have h1 : (Ψ j).coeff i = if i ∈ Φ.support then
        ∑ l ∈ (Φ.coeff i).support, monomial l (f i l j) else 0 := by
      simp only [Ψ, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
    rw [h1]
    split_ifs with hi
    · simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
      split_ifs with hl
      · rfl
      · exact (core_arithmetic_eq_zero_lem_46 i l j (notMem_support_iff.1 hl)).symm
    · rw [coeff_zero]
      refine (core_arithmetic_eq_zero_lem_46 i l j ?_).symm
      rw [notMem_support_iff.1 hi, coeff_zero]
  refine ⟨Module.finrank k W, fun j => (combinatoricsGraphDef_180 j : ℂ), Ψ, ?_, ?_⟩
  · exact combinatoricsGraphDef_180.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · ext i l
    have key : (Φ.coeff i).coeff l = ∑ j, f i l j • (combinatoricsGraphDef_180 j : ℂ) := by
      calc (Φ.coeff i).coeff l = ((⟨_, hmem i l⟩ : W) : ℂ) := rfl
        _ = ((∑ j, combinatoricsGraphDef_180.repr ⟨_, hmem i l⟩ j • combinatoricsGraphDef_180 j : W) : ℂ) := by rw [combinatoricsGraphDef_180.sum_repr]
        _ = ∑ j, f i l j • (combinatoricsGraphDef_180 j : ℂ) := by
          rw [Submodule.coe_sum]
          rfl
    rw [key]
    simp only [finsetSum_coeff, coeff_C_mul, polyDef_30, coe_mapRingHom, coeff_map, hΨ,
      Algebra.smul_def]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end

end PolynomialRingsNs360.C


namespace PolynomialRingsNs360.C

open Polynomial UpperHalfPlane

noncomputable section

namespace AbelianHeightsNs342

theorem cont_eq_of_poly_lem_2 (p : Polynomial (Polynomial ℂ)) :
    Continuous (fun z : ℂ × ℂ => evalEval z.1 z.2 p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [evalEval_add]
    exact hp.add hq
  | monomial n a =>
    have h : (fun z : ℂ × ℂ => evalEval z.1 z.2 (monomial n a)) = fun z => a.eval z.1 * z.2 ^ n := by
      funext z
      simp [evalEval, eval_monomial]
    rw [h]
    exact (a.continuous.comp continuous_fst).mul (continuous_snd.pow n)

theorem artin_galois_lt_lem_316 (z : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ w : ℂ, w ∈ algebraicClosure ℚ ℂ ∧ dist w z < ε := by
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re + ε / 2 by linarith)
  obtain ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im + ε / 2 by linarith)
  refine ⟨(p : ℂ) + (q : ℂ) * Complex.I, ?_, ?_⟩
  · have hI : Complex.I ∈ algebraicClosure ℚ ℂ := by
      refine mem_algebraicClosure_iff.2 ⟨X ^ 2 + C 1, (monic_X_pow_add_C 1 two_ne_zero).ne_zero, ?_⟩
      simp
    exact add_mem (SubfieldClass.ratCast_mem _ p) (mul_mem (SubfieldClass.ratCast_mem _ q) hI)
  · rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 : |((p : ℂ) + (q : ℂ) * Complex.I - z).re| < ε / 2 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ratCast_re,
        Complex.ratCast_im, Complex.I_re, Complex.I_im]
      rw [abs_lt]
      constructor <;> linarith
    have h2 : |((p : ℂ) + (q : ℂ) * Complex.I - z).im| < ε / 2 := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ratCast_re,
        Complex.ratCast_im, Complex.I_re, Complex.I_im]
      rw [abs_lt]
      constructor <;> linarith
    linarith

theorem complex_analytic_eq_lem_402 : IsOpen MatrixLinearNs4 := isOpen_lt continuous_const Complex.continuous_im

theorem convex_eq_lem_26 : Convex ℝ MatrixLinearNs4 := by
  intro u hu v core_arithmetic_eq_lem_15176 a b ha hb hab
  show 0 < (a • u + b • v).im
  have hu' : 0 < u.im := hu
  have hv' : 0 < v.im := core_arithmetic_eq_lem_15176
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  rcases ha.lt_or_eq with ha' | ha'
  · nlinarith
  · subst ha'
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hv'

theorem analytic_subset_lem_2 : ∀ s ⊆ MatrixLinearNs4, IsOpen s → IsOpen (artinGaloisDef_834 '' s) := by
  have han : AnalyticOnNhd ℂ artinGaloisDef_834 MatrixLinearNs4 := (PolynomialRingsNs360.J.matrix_linear_eq_lem_2860.1.1).analyticOnNhd complex_analytic_eq_lem_402
  rcases han.is_constant_or_isOpen convex_eq_lem_26.isPreconnected with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨τ, hτ⟩ := PolynomialRingsNs360.J.matrix_linear_mem_lem_374 (w + 1)
    have := hw (τ : ℂ) τ.im_pos
    rw [norm_iff_lem_6, hτ] at this
    simp at this
  · exact h

end AbelianHeightsNs342

theorem artin_galois_eq_lem_8310 (hG : IsArtinGaloisEqPred1496) : IsPolyLinIndepSumIffPred := by
  intro N hN Φ hΦ q b Ψ hb h_exists_hyp_268
  subst h_exists_hyp_268
  intro x y
  constructor
  · rintro ⟨τ, τ', hτ', rfl, rfl⟩ j
    let g : ℂ → ℂ := fun u => evalEval (artinGaloisDef_834 u) (artinGaloisDef_834 ((N : ℂ) * u)) (polyDef_30 AlgebraicNumbers (Ψ j))
    have hjc : ContinuousOn artinGaloisDef_834 MatrixLinearNs4 := (PolynomialRingsNs360.J.matrix_linear_eq_lem_2860.1.1).continuousOn
    have hmul : Set.MapsTo (fun u : ℂ => (N : ℂ) * u) MatrixLinearNs4 MatrixLinearNs4 := by
      intro u hu
      show 0 < ((N : ℂ) * u).im
      have hu' : 0 < u.im := hu
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
      exact mul_pos hN' hu'
    have hcont : ContinuousOn g MatrixLinearNs4 :=
      (AbelianHeightsNs342.cont_eq_of_poly_lem_2 (polyDef_30 AlgebraicNumbers (Ψ j))).comp_continuousOn
        (hjc.prodMk (hjc.comp (continuousOn_const.mul continuousOn_id) hmul))
    have witt_subspace_eq_zero_lem_174 : ∀ u ∈ MatrixLinearNs4, g u = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      push Not at coeff_ne_zero_of_val_lem
      obtain ⟨u0, hu0, hg0⟩ := coeff_ne_zero_of_val_lem
      set s : Set ℂ := MatrixLinearNs4 ∩ g ⁻¹' {0}ᶜ with h_step_hyp_21154
      have hs : IsOpen s := hcont.isOpen_inter_preimage AbelianHeightsNs342.complex_analytic_eq_lem_402 isOpen_compl_singleton
      have hopen := AbelianHeightsNs342.analytic_subset_lem_2 s Set.inter_subset_left hs
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (artinGaloisDef_834 u0) ⟨u0, ⟨hu0, hg0⟩, rfl⟩
      obtain ⟨w, h_step_hyp_63250, h_deriv_hyp_20⟩ := AbelianHeightsNs342.artin_galois_lt_lem_316 (artinGaloisDef_834 u0) ε hε
      obtain ⟨u1, ⟨hu1, hg1⟩, hw⟩ := hball h_deriv_hyp_20
      have h_lt_hyp_1928 : 0 < u1.im := hu1
      have h_lt_hyp_892 : 0 < ((N : ℂ) * u1).im := hmul hu1
      have hrel : IsPolynomialRingsExistsPred266 N (artinGaloisDef_834 u1) (artinGaloisDef_834 ((N : ℂ) * u1)) := by
        refine ⟨UpperHalfPlane.mk u1 h_lt_hyp_1928, UpperHalfPlane.mk _ h_lt_hyp_892, ?_, ?_, ?_⟩
        · simp only
        · rw [← norm_iff_lem_6, UpperHalfPlane.coe_mk]
        · rw [← norm_iff_lem_6, UpperHalfPlane.coe_mk]
      have hx1 : artinGaloisDef_834 u1 ∈ algebraicClosure ℚ ℂ := hw ▸ h_step_hyp_63250
      have hy1 : artinGaloisDef_834 ((N : ℂ) * u1) ∈ algebraicClosure ℚ ℂ := artin_galois_mem_lem_1368 hG N _ _ hrel hx1
      have h_le_hyp_2018 := (hΦ _ _).2 hrel
      have core_arithmetic_eq_lem_7230 := (sum_iff_of_poly_lin_indep_lem AlgebraicNumbers b Ψ hb ⟨_, hx1⟩ ⟨_, hy1⟩).1 h_le_hyp_2018 j
      apply hg1
      show evalEval (artinGaloisDef_834 u1) (artinGaloisDef_834 ((N : ℂ) * u1)) (polyDef_30 AlgebraicNumbers (Ψ j)) = 0
      have he := artin_galois_eq_of_poly_lem_10 AlgebraicNumbers ⟨_, hx1⟩ ⟨_, hy1⟩ (Ψ j)
      rw [core_arithmetic_eq_lem_7230, map_zero] at he
      exact he
    have h0 := witt_subspace_eq_zero_lem_174 (τ : ℂ) τ.im_pos
    have h_step_hyp_51768 : artinGaloisDef_834 ((N : ℂ) * (τ : ℂ)) = discrDef_12 τ' := by rw [← hτ', norm_iff_lem_6]
    show evalEval (discrDef_12 τ) (discrDef_12 τ') (polyDef_30 AlgebraicNumbers (Ψ j)) = 0
    rw [← h_step_hyp_51768, ← norm_iff_lem_6]
    exact h0
  · intro h
    rw [← hΦ, evalEval_finsetSum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [evalEval_mul, h j, mul_zero]

theorem artin_galois_prop_lem_2488
    (h_step_hyp_20296 : ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), IsPolynomialRingsExistsPred266 N x y → IsPolynomialRingsExistsPred266 N (σ x) (σ y))
    (val_fld_5610 : SchemesCurvesNs34) : MatrixLinearNs1582 :=
  artin_galois_eq_lem_3746 PolynomialRingsNs360.J.matrix_linear_eq_lem_9994 artin_galois_eq_lem_7448 (artin_galois_eq_lem_8310 (artin_galois_prop_lem_2964 h_step_hyp_20296 val_fld_5610))

end

end PolynomialRingsNs360.C


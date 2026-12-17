import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly16
import Proofs.Matrix.MatrixComplexAnalytic5
import Proofs.Weierstrass.WeierstrassMatrixSubmoduleNeZero
import Proofs.Polynomial.PolyPowerSeriesMatrixEq3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.C

open Polynomial UpperHalfPlane

noncomputable section

namespace AuxNs4196

theorem matrix_lem_125 : Countable (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  Function.Injective.countable
    (f := fun (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) => (γ : Matrix (Fin 2) (Fin 2) ℤ) i j)
    (fun _a _b h => Subtype.ext (Matrix.ext fun i j => congrFun (congrFun h i) j))

theorem of_complex_lem_120 (h_step_7660 : aux_sym_1422.P.auxDef_10666) (N : ℕ) (x : ℂ) :
    {y | complexDef_349 N x y}.Countable := by
  have := matrix_lem_125
  by_cases h : ∃ h_step_23458 : ℍ, aux_sym_8934 h_step_23458 = x
  · obtain ⟨h_step_23458, h_step_31128⟩ := h
    have hsub : {y | complexDef_349 N x y} ⊆
        Set.range (fun γ : Matrix.SpecialLinearGroup (Fin 2) ℤ => aux_sym_5590 ((N : ℂ) * ((γ • h_step_23458 : ℍ) : ℂ))) := by
      rintro y ⟨τ, τ', hτ', hx, hy⟩
      obtain ⟨γ, hγ⟩ := h_step_7660 h_step_23458 τ (h_step_31128.trans hx)
      refine ⟨γ, ?_⟩
      show aux_sym_5590 ((N : ℂ) * ((γ • h_step_23458 : ℍ) : ℂ)) = y
      rw [← hγ, ← hτ', complex_eq_lem_22, hy]
    exact (Set.countable_range _).mono hsub
  · have he : {y | complexDef_349 N x y} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨τ, τ', -, hx, -⟩
      exact h ⟨τ, hx.symm⟩
    rw [he]
    exact Set.countable_empty

theorem aux_lem_16053 (h_step_7660 : aux_sym_1422.P.auxDef_10666) (h_step_34922 : aux_sym_1422.J.polyComplexDef_5) (N : ℕ) (hN : 1 ≤ N) (x : ℂ) :
    {y | complexDef_349 N x y}.Finite := by
  obtain ⟨Φ, -, hΦ⟩ := h_step_34922 N hN
  have h_step_10179 : {y | complexDef_349 N x y} = {y | (Φ.map (evalRingHom x)).IsRoot y} := by
    ext y
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, map_evalRingHom_eval, hΦ]
  have aux_sym_8036 : Φ.map (evalRingHom x) ≠ 0 := by
    intro h0
    apply not_countable_complex
    have : (Set.univ : Set ℂ) = {y | complexDef_349 N x y} := by
      rw [h_step_10179]
      ext y
      simp [h0]
    rw [this]
    exact of_complex_lem_120 h_step_7660 N x
  rw [h_step_10179]
  exact Polynomial.finite_setOfPred_isRoot aux_sym_8036

end AuxNs4196

theorem of_ring_hom_complex_lem_79
    (h_step_17952 : ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), complexDef_349 N x y → complexDef_349 N (σ x) (σ y))
    (aux_sym_9197 : AuxNs335) : complexDef_438 := by
  intro N x y hxy hx
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    exact absurd hxy (of_complex_lem_649 _ _)
  have hfin := AuxNs4196.aux_lem_16053 aux_sym_1422.J.aux_lem_28575 aux_sym_1422.J.aux_lem_23684 N hN x
  have h_step_15471 : IsAlgebraic (IntermediateField.adjoin ℚ ({x} : Set ℂ)) y := by
    by_contra aux_sym_6778
    have hinf : (Set.range (fun m : ℤ => y + (m : ℂ))).Infinite :=
      Set.infinite_range_of_injective (fun a b h => by simpa using h)
    apply hinf
    apply hfin.subset
    rintro _ ⟨m, rfl⟩
    obtain ⟨σ, hσ⟩ := aux_sym_9197 (IntermediateField.adjoin ℚ ({x} : Set ℂ)) y aux_sym_6778 m
    have h_step_28580 : σ x = x :=
      σ.commutes (⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ :
        IntermediateField.adjoin ℚ ({x} : Set ℂ))
    have h2 : complexDef_349 N (σ x) (σ y) := h_step_17952 (σ : ℂ →+* ℂ) N x y hxy
    rw [h_step_28580, hσ] at h2
    exact h2
  have : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ ({x} : Set ℂ)) :=
    IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
  exact h_step_15471.restrictScalars ℚ

end

end aux_sym_1422.C


namespace aux_sym_1422.C

open Polynomial

noncomputable section

theorem aux_lem_23784 : auxDef_5558 := by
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
  let aux_sym_2422 := Module.finBasis k W
  let f : ℕ → ℕ → Fin (Module.finrank k W) → k := fun i l j => aux_sym_2422.repr ⟨_, hmem i l⟩ j
  have aux_sym_706 : ∀ i l j, (Φ.coeff i).coeff l = 0 → f i l j = 0 := by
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
      · exact (aux_sym_706 i l j (notMem_support_iff.1 hl)).symm
    · rw [coeff_zero]
      refine (aux_sym_706 i l j ?_).symm
      rw [notMem_support_iff.1 hi, coeff_zero]
  refine ⟨Module.finrank k W, fun j => (aux_sym_2422 j : ℂ), Ψ, ?_, ?_⟩
  · exact aux_sym_2422.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · ext i l
    have key : (Φ.coeff i).coeff l = ∑ j, f i l j • (aux_sym_2422 j : ℂ) := by
      calc (Φ.coeff i).coeff l = ((⟨_, hmem i l⟩ : W) : ℂ) := rfl
        _ = ((∑ j, aux_sym_2422.repr ⟨_, hmem i l⟩ j • aux_sym_2422 j : W) : ℂ) := by rw [aux_sym_2422.sum_repr]
        _ = ∑ j, f i l j • (aux_sym_2422 j : ℂ) := by
          rw [Submodule.coe_sum]
          rfl
    rw [key]
    simp only [finsetSum_coeff, coeff_C_mul, polyRingHomAlgHomDef_4, coe_mapRingHom, coeff_map, hΨ,
      Algebra.smul_def]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end

end aux_sym_1422.C


namespace aux_sym_1422.C

open Polynomial UpperHalfPlane

noncomputable section

namespace AuxNs4196

theorem complex_continuous_of_poly_lem_3 (p : Polynomial (Polynomial ℂ)) :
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

theorem complex_dist_lt_lem_2 (z : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ w : ℂ, w ∈ algebraicClosure ℚ ℂ ∧ dist w z < ε := by
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re + ε / 2 by linarith)
  obtain ⟨q, aux_sym_1386, aux_sym_5010⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im + ε / 2 by linarith)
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

theorem aux_lem_13327 : IsOpen AuxNs14 := isOpen_lt continuous_const Complex.continuous_im

theorem aux_sym_9744 : Convex ℝ AuxNs14 := by
  intro u hu v aux_sym_6589 a b ha hb hab
  show 0 < (a • u + b • v).im
  have hu' : 0 < u.im := hu
  have hv' : 0 < v.im := aux_sym_6589
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  rcases ha.lt_or_eq with ha' | ha'
  · nlinarith
  · subst ha'
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hv'

theorem aux_subset_lem_162 : ∀ s ⊆ AuxNs14, IsOpen s → IsOpen (aux_sym_5590 '' s) := by
  have han : AnalyticOnNhd ℂ aux_sym_5590 AuxNs14 := (aux_sym_1422.J.aux_lem_6848.1.1).analyticOnNhd aux_lem_13327
  rcases han.is_constant_or_isOpen aux_sym_9744.isPreconnected with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨τ, hτ⟩ := aux_sym_1422.J.aux_lem_4689 (w + 1)
    have := hw (τ : ℂ) τ.im_pos
    rw [complex_eq_lem_22, hτ] at this
    simp at this
  · exact h

end AuxNs4196

theorem aux_lem_26312 (hG : complexDef_438) : polyLinIndepComplexDef := by
  intro N hN Φ hΦ q b Ψ hb h_step_31253
  subst h_step_31253
  intro x y
  constructor
  · rintro ⟨τ, τ', hτ', rfl, rfl⟩ j
    let g : ℂ → ℂ := fun u => evalEval (aux_sym_5590 u) (aux_sym_5590 ((N : ℂ) * u)) (polyRingHomAlgHomDef_4 aux_sym_4014 (Ψ j))
    have hjc : ContinuousOn aux_sym_5590 AuxNs14 := (aux_sym_1422.J.aux_lem_6848.1.1).continuousOn
    have hmul : Set.MapsTo (fun u : ℂ => (N : ℂ) * u) AuxNs14 AuxNs14 := by
      intro u hu
      show 0 < ((N : ℂ) * u).im
      have hu' : 0 < u.im := hu
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
      exact mul_pos hN' hu'
    have hcont : ContinuousOn g AuxNs14 :=
      (AuxNs4196.complex_continuous_of_poly_lem_3 (polyRingHomAlgHomDef_4 aux_sym_4014 (Ψ j))).comp_continuousOn
        (hjc.prodMk (hjc.comp (continuousOn_const.mul continuousOn_id) hmul))
    have aux_sym_6647 : ∀ u ∈ AuxNs14, g u = 0 := by
      by_contra aux_sym_8036
      push Not at aux_sym_8036
      obtain ⟨u0, hu0, hg0⟩ := aux_sym_8036
      set s : Set ℂ := AuxNs14 ∩ g ⁻¹' {0}ᶜ with h_step_18713
      have hs : IsOpen s := hcont.isOpen_inter_preimage AuxNs4196.aux_lem_13327 isOpen_compl_singleton
      have hopen := AuxNs4196.aux_subset_lem_162 s Set.inter_subset_left hs
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (aux_sym_5590 u0) ⟨u0, ⟨hu0, hg0⟩, rfl⟩
      obtain ⟨w, h_step_56019, h_step_40688⟩ := AuxNs4196.complex_dist_lt_lem_2 (aux_sym_5590 u0) ε hε
      obtain ⟨u1, ⟨hu1, hg1⟩, hw⟩ := hball h_step_40688
      have h_step_46587 : 0 < u1.im := hu1
      have h_step_22522 : 0 < ((N : ℂ) * u1).im := hmul hu1
      have hrel : complexDef_349 N (aux_sym_5590 u1) (aux_sym_5590 ((N : ℂ) * u1)) := by
        refine ⟨UpperHalfPlane.mk u1 h_step_46587, UpperHalfPlane.mk _ h_step_22522, ?_, ?_, ?_⟩
        · simp only
        · rw [← complex_eq_lem_22, UpperHalfPlane.coe_mk]
        · rw [← complex_eq_lem_22, UpperHalfPlane.coe_mk]
      have hx1 : aux_sym_5590 u1 ∈ algebraicClosure ℚ ℂ := hw ▸ h_step_56019
      have hy1 : aux_sym_5590 ((N : ℂ) * u1) ∈ algebraicClosure ℚ ℂ := complex_mem_lem_80 hG N _ _ hrel hx1
      have h_step_7447 := (hΦ _ _).2 hrel
      have aux_sym_3246 := (alg_hom_complex_iff_of_poly_lem aux_sym_4014 b Ψ hb ⟨_, hx1⟩ ⟨_, hy1⟩).1 h_step_7447 j
      apply hg1
      show evalEval (aux_sym_5590 u1) (aux_sym_5590 ((N : ℂ) * u1)) (polyRingHomAlgHomDef_4 aux_sym_4014 (Ψ j)) = 0
      have he := alg_hom_complex_eq_of_poly_lem_4 aux_sym_4014 ⟨_, hx1⟩ ⟨_, hy1⟩ (Ψ j)
      rw [aux_sym_3246, map_zero] at he
      exact he
    have h0 := aux_sym_6647 (τ : ℂ) τ.im_pos
    have h_step_45830 : aux_sym_5590 ((N : ℂ) * (τ : ℂ)) = aux_sym_8934 τ' := by rw [← hτ', complex_eq_lem_22]
    show evalEval (aux_sym_8934 τ) (aux_sym_8934 τ') (polyRingHomAlgHomDef_4 aux_sym_4014 (Ψ j)) = 0
    rw [← h_step_45830, ← complex_eq_lem_22]
    exact h0
  · intro h
    rw [← hΦ, evalEval_finsetSum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [evalEval_mul, h j, mul_zero]

theorem of_ring_hom_complex_lem_63
    (h_step_17952 : ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), complexDef_349 N x y → complexDef_349 N (σ x) (σ y))
    (aux_sym_9197 : AuxNs335) : aux_sym_6164 :=
  aux_lem_12182 aux_sym_1422.J.aux_lem_23684 aux_lem_23784 (aux_lem_26312 (of_ring_hom_complex_lem_79 h_step_17952 aux_sym_9197))

end

end aux_sym_1422.C


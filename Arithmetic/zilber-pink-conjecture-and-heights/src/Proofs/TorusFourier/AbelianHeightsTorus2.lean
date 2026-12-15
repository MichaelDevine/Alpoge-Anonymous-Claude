module
public import Proofs.MatrixLinear.AbelianHeightsMatrixExistsPred124
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.ParametricIntegral

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Complex Matrix MeasureTheory Set UnitAddTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

variable {g : ℕ}

private def torusDef_2 (x : Fin g → ℝ) : Fin g → ℂ := fun j => (x j : ℂ)

private def torusDef (x : Fin g → ℝ) : UnitAddTorus (Fin g) := fun j => (x j : UnitAddCircle)

private def torusFourierDef_10 : Set (Fin g → ℝ) := Set.pi univ fun _ => Ioc (0 : ℝ) 1

private def contDef_56 (k : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  exp (2 * Real.pi * I * (matrixDef_858 k ⬝ᵥ z))

private lemma cont_eq_lem_152 : Continuous (torusDef_2 (g := g)) :=
  continuous_pi fun j => continuous_ofReal.comp (continuous_apply j)

private lemma torus_fourier_eq_lem_42 (x : Fin g → ℝ) (m : Fin g → ℤ) :
    torusDef_2 (x + fun j => (m j : ℝ)) = torusDef_2 x + matrixDef_858 m := by
  funext j; simp [torusDef_2, matrixDef_858]

private lemma torus_eq_lem : IsOpenQuotientMap (torusDef (g := g)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

private def IsTorusEqPred (P : (Fin g → ℝ) → ℂ) (t : UnitAddTorus (Fin g)) : ℂ :=
  P (Function.surjInv torus_eq_lem.surjective t)

private lemma torus_fourier_eq_lem_28 (P : (Fin g → ℝ) → ℂ)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) (x : Fin g → ℝ) :
    IsTorusEqPred P (torusDef x) = P x := by
  set y := Function.surjInv torus_eq_lem.surjective (torusDef x)
  have hy : torusDef y = torusDef x := Function.surjInv_eq _ _
  have hn : ∀ j, ∃ n : ℤ, x j = y j + n := by
    intro j
    have h := congrFun hy j
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h)
    exact ⟨n, by simp at hn; linarith⟩
  choose n hn using hn
  have hx : x = y + fun j => (n j : ℝ) := funext fun j => by simp [hn j]
  change P y = P x
  rw [hx, hP]

private lemma cont_prop_lem_40 (P : (Fin g → ℝ) → ℂ) (hPc : Continuous P)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) : Continuous (IsTorusEqPred P) := by
  rw [← torus_eq_lem.continuous_comp_iff]
  have h : IsTorusEqPred P ∘ torusDef = P := funext (torus_fourier_eq_lem_28 P hP)
  rw [h]
  exact hPc

private lemma measurable_eq_lem_22 : MeasurableSet (torusFourierDef_10 (g := g)) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

private lemma torus_fourier_subset_lem : torusFourierDef_10 (g := g) ⊆ Icc 0 1 := fun _ hx =>
  ⟨fun j => ((mem_univ_pi.mp hx) j).1.le, fun j => ((mem_univ_pi.mp hx) j).2⟩

private lemma cont_integrable_eq_lem : volume (torusFourierDef_10 (g := g)) = 1 := by
  simp [torusFourierDef_10, volume_pi_pi, Real.volume_Ioc]

private lemma integrable_prop_of_cont_lem {E : Type*} [NormedAddCommGroup E] {F : (Fin g → ℝ) → E}
    (hF : Continuous F) :
    IntegrableOn F torusFourierDef_10 :=
  (hF.continuousOn.integrableOn_Icc).mono_set torus_fourier_subset_lem

private lemma abs_mem_lem_408 :
    {x : Fin g → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin g → ℝ) i) ((0 : Fin g → ℝ) i + 1)} = torusFourierDef_10 := by
  ext x; simp [torusFourierDef_10]

private lemma integral_eq_lem_226 (P : (Fin g → ℝ) → ℂ)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) :
    ∫ t, IsTorusEqPred P t = ∫ x in torusFourierDef_10, P x := by
  rw [integral_preimage _ 0, abs_mem_lem_408]
  congr 1 with x
  exact torus_fourier_eq_lem_28 P hP x

private lemma integral_eq_lem_314 (P : (Fin g → ℝ) → ℂ)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) (t : Fin g → ℝ) :
    ∫ x in torusFourierDef_10, P (t + x) = ∫ x in torusFourierDef_10, P x := by
  have h_step_hyp_29500 : ∀ x (m : Fin g → ℤ), P (t + (x + fun j => (m j : ℝ))) = P (t + x) := by
    intro x m; rw [← add_assoc, hP]
  rw [← integral_eq_lem_226 P hP, ← integral_eq_lem_226 (fun x => P (t + x)) h_step_hyp_29500]
  have h : ∀ s, IsTorusEqPred (fun x => P (t + x)) s = IsTorusEqPred P (torusDef t + s) := by
    intro s
    obtain ⟨x, rfl⟩ := torus_eq_lem.surjective s
    rw [torus_fourier_eq_lem_28 _ h_step_hyp_29500]
    have : torusDef t + torusDef x = torusDef (t + x) := rfl
    rw [this, torus_fourier_eq_lem_28 _ hP]
  simp_rw [h]
  exact integral_add_left_eq_self (IsTorusEqPred P) (torusDef t)

private lemma diff_integral_eq_lem (j : Fin g) (c : ℂ) : Pi.single j c = c • Pi.single j (1 : ℂ) := by
  funext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [hi]

private lemma diff_integral_eq_lem_2 (h : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ h)
    (w : Fin g → ℂ) (j : Fin g) (s₀ : ℂ) :
    DifferentiableAt ℂ (fun s : ℂ => ∫ x in torusFourierDef_10, h (torusDef_2 x + (w + s • Pi.single j 1)))
      s₀ := by
  set e : Fin g → ℂ := Pi.single j 1
  have mvpoly_poly_coeff_eq_lem_106 : Continuous (fun p : (Fin g → ℝ) × ℂ => torusDef_2 p.1 + (w + p.2 • e)) :=
    (cont_eq_lem_152.comp continuous_fst).add
      (continuous_const.add (continuous_snd.smul continuous_const))
  have hK : IsCompact ((fun p : (Fin g → ℝ) × ℂ => torusDef_2 p.1 + (w + p.2 • e)) ''
      (Icc 0 1 ×ˢ Metric.closedBall s₀ 2)) :=
    (isCompact_Icc.prod (isCompact_closedBall s₀ 2)).image mvpoly_poly_coeff_eq_lem_106
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hd.continuous.continuousOn
  have hcont : ∀ s : ℂ, Continuous (fun x : Fin g → ℝ => h (torusDef_2 x + (w + s • e))) :=
    fun s => hd.continuous.comp (cont_eq_lem_152.add continuous_const)
  have hψ : ∀ x : Fin g → ℝ, Differentiable ℂ (fun s : ℂ => h (torusDef_2 x + (w + s • e))) :=
    fun x => hd.comp ((differentiable_id.smul_const e).const_add w |>.const_add (torusDef_2 x))
  have hderiv : ∀ (x : Fin g → ℝ) (s : ℂ),
      deriv (fun s : ℂ => h (torusDef_2 x + (w + s • e))) s =
        fderiv ℂ h (torusDef_2 x + (w + s • e)) e := by
    intro x s
    have h1 : HasDerivAt (fun s : ℂ => torusDef_2 x + (w + s • e)) e s := by
      simpa using (((hasDerivAt_id s).smul_const e).const_add w).const_add (torusDef_2 x)
    exact ((hd _).hasFDerivAt.comp_hasDerivAt s h1).deriv
  have hmeas : Measurable (fun x : Fin g → ℝ =>
      deriv (fun s : ℂ => h (torusDef_2 x + (w + s • e))) s₀) := by
    simp_rw [hderiv]
    exact (measurable_fderiv_apply_const ℂ h e).comp
      (cont_eq_lem_152.add continuous_const).measurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (F' := fun s x => deriv (fun s : ℂ => h (torusDef_2 x + (w + s • e))) s)
    (Metric.ball_mem_nhds s₀ one_pos)
    (Filter.Eventually.of_forall fun s => (hcont s).aestronglyMeasurable)
    (integrable_prop_of_cont_lem (hcont s₀)) hmeas.aestronglyMeasurable ?_ ?_ ?_).2.differentiableAt
  · refine (ae_restrict_mem measurable_eq_lem_22).mono fun x hx s hs => ?_
    have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos (hψ x).diffContOnCl
      (C := C) (c := s) fun z hz => hC _ ⟨(x, z), ⟨torus_fourier_subset_lem hx, ?_⟩, rfl⟩
    · simpa using hb
    · rw [Metric.mem_closedBall]
      rw [Metric.mem_sphere] at hz
      rw [Metric.mem_ball] at hs
      linarith [dist_triangle z s s₀]
  · exact integrable_prop_of_cont_lem continuous_const
  · exact Filter.Eventually.of_forall fun x s _ => ((hψ x) s).hasDerivAt

private lemma integral_eq_of_diff_lem_6 (h : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ h)
    (hp : ∀ z (m : Fin g → ℤ), h (z + matrixDef_858 m) = h z) (w : Fin g → ℂ) (j : Fin g) (s : ℂ) :
    ∫ x in torusFourierDef_10, h (torusDef_2 x + (w + s • Pi.single j 1)) =
      ∫ x in torusFourierDef_10, h (torusDef_2 x + w) := by
  set φ := fun s : ℂ => ∫ x in torusFourierDef_10, h (torusDef_2 x + (w + s • Pi.single j 1)) with hφ
  have h_diff_hyp_44 := diff_integral_eq_lem_2 h hd w j
  have hper : ∀ (s : ℂ) (t : ℝ), φ (s + t) = φ s := by
    intro s t
    have hP : ∀ x (m : Fin g → ℤ), h (torusDef_2 (x + fun j => (m j : ℝ)) +
        (w + s • Pi.single j 1)) = h (torusDef_2 x + (w + s • Pi.single j 1)) := by
      intro x m; rw [torus_fourier_eq_lem_42, add_right_comm, hp]
    have key := integral_eq_lem_314 (fun x => h (torusDef_2 x + (w + s • Pi.single j 1))) hP
      (Pi.single j t)
    have core_arithmetic_eq_lem_15176 : ∀ x : Fin g → ℝ, torusDef_2 (Pi.single j t + x) + (w + s • Pi.single j 1) =
        torusDef_2 x + (w + (s + t) • Pi.single j 1) := by
      intro x; funext i
      by_cases hi : i = j
      · subst hi; simp [torusDef_2]; ring
      · simp [torusDef_2, hi]
    simp only [core_arithmetic_eq_lem_15176] at key
    exact key
  have hderiv : ∀ s₀, deriv φ s₀ = 0 := by
    intro s₀
    obtain ⟨L, hL⟩ : ∃ L, HasDerivAt φ L s₀ := ⟨_, (h_diff_hyp_44 s₀).hasDerivAt⟩
    have hL' : HasDerivAt φ L (s₀ + ((0 : ℝ) : ℂ)) := by simpa using hL
    have h1 := (hL'.comp_const_add s₀ ((0 : ℝ) : ℂ)).comp_ofReal
    have h2 : (fun r : ℝ => φ (s₀ + r)) = fun _ => φ s₀ := funext fun r => hper s₀ r
    rw [h2] at h1
    rw [hL.deriv]
    exact h1.unique (hasDerivAt_const _ _)
  have := is_const_of_deriv_eq_zero (fun s => h_diff_hyp_44 s) hderiv s 0
  simpa [hφ] using this

private lemma integral_eq_of_diff_lem_2 (h : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ h)
    (hp : ∀ z (m : Fin g → ℤ), h (z + matrixDef_858 m) = h z) (w : Fin g → ℂ) :
    ∫ x in torusFourierDef_10, h (torusDef_2 x + w) = ∫ x in torusFourierDef_10, h (torusDef_2 x) := by
  have key : ∀ S : Finset (Fin g), ∫ x in torusFourierDef_10, h (torusDef_2 x + ∑ j ∈ S, Pi.single j (w j)) =
      ∫ x in torusFourierDef_10, h (torusDef_2 x) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.sum_insert hj, add_comm (Pi.single j (w j) : Fin g → ℂ), diff_integral_eq_lem,
        integral_eq_of_diff_lem_6 h hd hp, ih]
  simpa [Finset.univ_sum_single] using key Finset.univ

private lemma matrix_linear_prop_of_abs_prod_lem :
    ∀ (g : ℕ) (f : Fin g → ℤ → ℝ), (∀ j k, 0 ≤ f j k) → (∀ j, Summable (f j)) →
      Summable fun n : Fin g → ℤ => ∏ j, f j (n j)
  | 0, _, _, _ => Summable.of_finite
  | g + 1, f, hf, hs => by
    let e : ℤ × (Fin g → ℤ) ≃ (Fin (g + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun n => (n 0, Fin.tail n)
        left_inv := fun p => by simp
        right_inv := fun n => by simp [Fin.cons_self_tail] }
    rw [← e.summable_iff]
    have h_prod_mem_hyp_4 := matrix_linear_prop_of_abs_prod_lem g (fun j => f j.succ) (fun j k => hf _ _)
      (fun j => hs _)
    refine (Summable.mul_of_nonneg (hs 0) h_prod_mem_hyp_4 (fun k => hf 0 k)
      (fun n => Finset.prod_nonneg fun j _ => hf _ _)).congr fun p => ?_
    simp [e, Fin.prod_univ_succ]

private lemma exp_abs_eq_lem_8 :
    Summable fun n : ℤ => Real.exp (-(2 * Real.pi) * |(n : ℝ)|) := by
  have hg : Summable fun n : ℕ => Real.exp (-(2 * Real.pi)) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (by simpa using Real.exp_lt_exp.mpr (show -(2 * Real.pi) < 0 by linarith [Real.pi_pos]))
  refine Summable.of_nat_of_neg ?_ ?_
  · exact hg.congr fun n => by rw [← Real.exp_nat_mul]; congr 1; simp; ring
  · exact hg.congr fun n => by rw [← Real.exp_nat_mul]; congr 1; simp; ring

private lemma sum_eq_lem_558 (k : Fin g → ℤ) (x : Fin g → ℝ) :
    matrixDef_858 k ⬝ᵥ torusDef_2 x = ((∑ j, (k j : ℝ) * x j : ℝ) : ℂ) := by
  simp [matrixDef_858, torusDef_2, dotProduct]

private lemma torus_fourier_eq_lem_24 (k : Fin g → ℤ) (z z' : Fin g → ℂ) :
    contDef_56 k (z + z') = contDef_56 k z * contDef_56 k z' := by
  simp only [contDef_56, dotProduct_add, mul_add, exp_add]

private lemma torus_fourier_eq_lem_4 (k l : Fin g → ℤ) (z : Fin g → ℂ) :
    contDef_56 (k + l) z = contDef_56 k z * contDef_56 l z := by
  have h : matrixDef_858 (k + l) = matrixDef_858 k + matrixDef_858 l := by funext j; simp [matrixDef_858]
  simp only [contDef_56, h, add_dotProduct, mul_add, exp_add]

private lemma torus_fourier_eq_lem_18 (z : Fin g → ℂ) : contDef_56 0 z = 1 := by
  simp [contDef_56, matrixDef_858, dotProduct]

private lemma torus_fourier_eq_lem_16 (k : Fin g → ℤ) : contDef_56 k 0 = 1 := by
  simp [contDef_56]

private lemma torus_fourier_eq_lem_8 (k : Fin g → ℤ) (z : Fin g → ℂ) :
    contDef_56 (-k) z * contDef_56 k z = 1 := by
  rw [← torus_fourier_eq_lem_4, neg_add_cancel, torus_fourier_eq_lem_18]

private lemma sum_eq_lem_1256 (k m : Fin g → ℤ) : contDef_56 k (matrixDef_858 m) = 1 := by
  have h : matrixDef_858 k ⬝ᵥ matrixDef_858 m = ((∑ j, k j * m j : ℤ) : ℂ) := by
    simp [matrixDef_858, dotProduct]
  rw [contDef_56, h, show 2 * (Real.pi : ℂ) * I * ((∑ j, k j * m j : ℤ) : ℂ) =
    ((∑ j, k j * m j : ℤ) : ℂ) * (2 * Real.pi * I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

private lemma exp_norm_sum_eq_lem_2 (k : Fin g → ℤ) (z : Fin g → ℂ) :
    ‖contDef_56 k z‖ = Real.exp (-(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im)) := by
  rw [contDef_56, Complex.norm_exp]
  congr 1
  simp [matrixDef_858, dotProduct, Complex.mul_re, Complex.mul_im, Finset.mul_sum]

private lemma norm_eq_lem_8 (k : Fin g → ℤ) (x : Fin g → ℝ) :
    ‖contDef_56 k (torusDef_2 x)‖ = 1 := by
  rw [exp_norm_sum_eq_lem_2]
  simp [torusDef_2]

private lemma fourier_diff_eq_lem (k : Fin g → ℤ) : Differentiable ℂ (contDef_56 k) := by
  unfold contDef_56 dotProduct
  fun_prop

private lemma fourier_eq_lem_2 (k : Fin g → ℤ) (x : Fin g → ℝ) :
    mFourier k (torusDef x) = contDef_56 k (torusDef_2 x) := by
  simp only [mFourier, ContinuousMap.coe_mk, torusDef, fourier_coe_apply, contDef_56,
    sum_eq_lem_558]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private def IsDiffIntegralEqPred (f : (Fin g → ℂ) → ℂ) (k : Fin g → ℤ) : ℂ :=
  ∫ x in torusFourierDef_10, contDef_56 (-k) (torusDef_2 x) * f (torusDef_2 x)

private lemma integral_eq_of_diff_lem_4 (f : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ f)
    (hp : ∀ z (m : Fin g → ℤ), f (z + matrixDef_858 m) = f z) (k : Fin g → ℤ) (w : Fin g → ℂ) :
    ∫ x in torusFourierDef_10, contDef_56 (-k) (torusDef_2 x) * f (torusDef_2 x + w) =
      contDef_56 k w * IsDiffIntegralEqPred f k := by
  have hh : Differentiable ℂ (fun z => contDef_56 (-k) z * f z) :=
    (fourier_diff_eq_lem _).mul hd
  have h_step_hyp_11700 : ∀ z (m : Fin g → ℤ), contDef_56 (-k) (z + matrixDef_858 m) * f (z + matrixDef_858 m) =
      contDef_56 (-k) z * f z := by
    intro z m; rw [torus_fourier_eq_lem_24, sum_eq_lem_1256, mul_one, hp]
  have key := integral_eq_of_diff_lem_2 (fun z => contDef_56 (-k) z * f z) hh h_step_hyp_11700 w
  simp only [torus_fourier_eq_lem_24] at key
  rw [IsDiffIntegralEqPred, ← key, ← integral_const_mul]
  congr 1 with x
  have h1 := torus_fourier_eq_lem_8 k w
  linear_combination (-(contDef_56 (-k) (torusDef_2 x) * f (torusDef_2 x + w))) * h1

private lemma exp_norm_le_of_diff_lem_2 (f : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ f)
    (hp : ∀ z (m : Fin g → ℤ), f (z + matrixDef_858 m) = f z) (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℝ, ∀ k, ‖IsDiffIntegralEqPred f k‖ ≤ M * Real.exp (-(2 * Real.pi * R * ∑ j, |(k j : ℝ)|)) := by
  have mvpoly_poly_coeff_eq_lem_106 : Continuous (fun p : (Fin g → ℝ) × (Fin g → ℝ) =>
      torusDef_2 p.1 + I • torusDef_2 p.2) :=
    (cont_eq_lem_152.comp continuous_fst).add
      ((cont_eq_lem_152.comp continuous_snd).const_smul I)
  have hK : IsCompact ((fun p : (Fin g → ℝ) × (Fin g → ℝ) => torusDef_2 p.1 + I • torusDef_2 p.2)
      '' (Icc 0 1 ×ˢ Icc (-(fun _ => R)) (fun _ => R))) :=
    (isCompact_Icc.prod isCompact_Icc).image mvpoly_poly_coeff_eq_lem_106
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hd.continuous.continuousOn
  refine ⟨M, fun k => ?_⟩
  set y : Fin g → ℝ := fun j => if 0 ≤ k j then -R else R with h_step_hyp_12596
  have hy : y ∈ Icc (-(fun _ => R)) (fun _ => R) := by
    constructor <;> intro j <;> simp only [y, Pi.neg_apply] <;> split_ifs <;> linarith
  have key := integral_eq_of_diff_lem_4 f hd hp k (I • torusDef_2 y)
  have hc : IsDiffIntegralEqPred f k = contDef_56 (-k) (I • torusDef_2 y) *
      ∫ x in torusFourierDef_10, contDef_56 (-k) (torusDef_2 x) * f (torusDef_2 x + I • torusDef_2 y) := by
    rw [key, ← mul_assoc, torus_fourier_eq_lem_8, one_mul]
  have hj : ∀ j, (((-k) j : ℤ) : ℝ) * ((I • torusDef_2 y) j).im = R * |(k j : ℝ)| := by
    intro j
    simp only [y, torusDef_2, Pi.smul_apply, smul_eq_mul, Complex.mul_im, I_re, I_im,
      ofReal_re, ofReal_im, Pi.neg_apply, Int.cast_neg]
    split_ifs with h
    · rw [abs_of_nonneg (by exact_mod_cast h)]; ring
    · rw [abs_of_neg (by exact_mod_cast not_le.mp h)]; ring
  have h1 : ‖contDef_56 (-k) (I • torusDef_2 y)‖ =
      Real.exp (-(2 * Real.pi * R * ∑ j, |(k j : ℝ)|)) := by
    rw [exp_norm_sum_eq_lem_2]
    simp_rw [hj, ← Finset.mul_sum]
    ring_nf
  have h2 : ‖∫ x in torusFourierDef_10, contDef_56 (-k) (torusDef_2 x) *
      f (torusDef_2 x + I • torusDef_2 y)‖ ≤ M := by
    have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := torusFourierDef_10 (g := g))
      (C := M) (by simp [cont_integrable_eq_lem]) (f := fun x => contDef_56 (-k) (torusDef_2 x) *
        f (torusDef_2 x + I • torusDef_2 y)) fun x hx => by
      rw [norm_mul, norm_eq_lem_8, one_mul]
      exact hM _ ⟨(x, y), ⟨torus_fourier_subset_lem hx, hy⟩, rfl⟩
    simpa [Measure.real, cont_integrable_eq_lem] using hb
  rw [hc, norm_mul, h1, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

private lemma has_sum_eq_of_diff_lem (f : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ f)
    (hp : ∀ z (m : Fin g → ℤ), f (z + matrixDef_858 m) = f z) (z : Fin g → ℂ) :
    HasSum (fun k => IsDiffIntegralEqPred f k * contDef_56 k z) (f z) := by
  set P : (Fin g → ℝ) → ℂ := fun x => f (torusDef_2 x + z) with h_step_hyp_50862
  have hPc : Continuous P := hd.continuous.comp (cont_eq_lem_152.add continuous_const)
  have hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x := by
    intro x m; simp only [P]; rw [torus_fourier_eq_lem_42, add_right_comm, hp]
  set F : C(UnitAddTorus (Fin g), ℂ) := ⟨IsTorusEqPred P, cont_prop_lem_40 P hPc hP⟩
  have hcoeff : ∀ k, mFourierCoeff F k = IsDiffIntegralEqPred f k * contDef_56 k z := by
    intro k
    rw [mFourierCoeff_eq_integral F k 0]
    rw [abs_mem_lem_408, mul_comm, ← integral_eq_of_diff_lem_4 f hd hp k z]
    congr 1 with x
    change mFourier (-k) (torusDef x) • IsTorusEqPred P (torusDef x) = _
    rw [torus_fourier_eq_lem_28 P hP, fourier_eq_lem_2, smul_eq_mul]
  set R : ℝ := ∑ j, |(z j).im| + 1 with h_eq_hyp_7114
  obtain ⟨M, hM⟩ := exp_norm_le_of_diff_lem_2 f hd hp R (by positivity)
  have prop_fld_1538 : 0 ≤ M := (norm_nonneg _).trans (by simpa using hM 0)
  have h_step_hyp_19100 : Summable fun k : Fin g → ℤ => M * ∏ j, Real.exp (-(2 * Real.pi) * |(k j : ℝ)|) :=
    (matrix_linear_prop_of_abs_prod_lem g (fun _ n => Real.exp (-(2 * Real.pi) * |(n : ℝ)|))
      (fun _ _ => (Real.exp_pos _).le) fun _ => exp_abs_eq_lem_8).mul_left M
  have hsum : Summable (mFourierCoeff F) := by
    refine Summable.of_norm_bounded h_step_hyp_19100 fun k => ?_
    rw [hcoeff, norm_mul, exp_norm_sum_eq_lem_2, ← Real.exp_sum]
    have matrix_linear_eq_lem_5150 : -(2 * Real.pi * R * ∑ j, |(k j : ℝ)|) + -(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im)
        ≤ ∑ j, -(2 * Real.pi) * |(k j : ℝ)| := by
      have hle : -(∑ j, (k j : ℝ) * (z j).im) ≤ (R - 1) * ∑ j, |(k j : ℝ)| := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have hb : |(z j).im| ≤ R - 1 := by
          rw [h_eq_hyp_7114, add_sub_cancel_right]
          exact Finset.single_le_sum (f := fun i => |(z i).im|) (fun i _ => abs_nonneg _)
            (Finset.mem_univ j)
        have h1 : -((k j : ℝ) * (z j).im) ≤ |(k j : ℝ)| * |(z j).im| := by
          rw [← abs_mul]; exact neg_le_abs _
        nlinarith [abs_nonneg (k j : ℝ)]
      rw [← Finset.mul_sum]
      nlinarith [Real.pi_pos]
    calc ‖IsDiffIntegralEqPred f k‖ * Real.exp (-(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im))
        ≤ M * Real.exp (-(2 * Real.pi * R * ∑ j, |(k j : ℝ)|)) *
          Real.exp (-(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im)) :=
          mul_le_mul_of_nonneg_right (hM k) (Real.exp_pos _).le
      _ ≤ M * Real.exp (∑ j, -(2 * Real.pi) * |(k j : ℝ)|) := by
          rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr matrix_linear_eq_lem_5150) prop_fld_1538
  have key := hasSum_mFourier_series_apply_of_summable hsum (torusDef 0)
  have h0 : torusDef_2 (0 : Fin g → ℝ) = 0 := by funext j; simp [torusDef_2]
  convert key using 1
  · funext k
    rw [hcoeff, fourier_eq_lem_2, smul_eq_mul, h0, torus_fourier_eq_lem_16, mul_one]
  · change _ = IsTorusEqPred P (torusDef 0)
    rw [torus_fourier_eq_lem_28 P hP]
    simp [P, h0]

private lemma torus_fourier_eq_of_matrix_lem {a : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {f : (Fin g → ℂ) → ℂ}
    (hf : IsDiffSubmoduleMatrixEqPred a τ f) (k m : Fin g → ℤ) :
    contDef_56 k (τ *ᵥ matrixDef_858 m) * IsDiffIntegralEqPred f k =
      exp (-(Real.pi * I * a * (matrixDef_858 m ⬝ᵥ τ *ᵥ matrixDef_858 m))) *
        IsDiffIntegralEqPred f (k + (a : ℤ) • m) := by
  have hp : ∀ z (m : Fin g → ℤ), f (z + matrixDef_858 m) = f z := fun z m => (hf.2 m z).1
  rw [← integral_eq_of_diff_lem_4 f hf.1 hp k, IsDiffIntegralEqPred, ← integral_const_mul]
  congr 1 with x
  rw [(hf.2 m (torusDef_2 x)).2]
  have hm : matrixDef_858 (-((a : ℤ) • m)) = -((a : ℂ) • matrixDef_858 m) := by
    funext j; simp [matrixDef_858]
  have h1 : contDef_56 (-(k + (a : ℤ) • m)) (torusDef_2 x) = contDef_56 (-k) (torusDef_2 x) *
      exp (-(2 * Real.pi * I * a * (matrixDef_858 m ⬝ᵥ torusDef_2 x))) := by
    rw [neg_add, torus_fourier_eq_lem_4]
    congr 1
    rw [contDef_56, hm, neg_dotProduct, smul_dotProduct, smul_eq_mul]
    ring_nf
  rw [h1, show ∀ A B : ℂ, exp (-A - B) = exp (-A) * exp (-B) from fun A B => by
    rw [sub_eq_add_neg, exp_add]]
  ring

private lemma torus_fourier_eq_of_matrix_lem_10 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u v : Fin g → ℂ) : u ⬝ᵥ τ *ᵥ v = v ⬝ᵥ τ *ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]

private lemma torus_fourier_eq_of_matrix_lem_8 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (v u : Fin g → ℂ) (c : ℂ) :
    (v + c • u) ⬝ᵥ τ *ᵥ (v + c • u) =
      v ⬝ᵥ τ *ᵥ v + 2 * c * (v ⬝ᵥ τ *ᵥ u) + c ^ 2 * (u ⬝ᵥ τ *ᵥ u) := by
  have hs := torus_fourier_eq_of_matrix_lem_10 hτ u v
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, hs]
  ring

private def matrixDef_606 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (k : Fin g → ℤ) : ℂ :=
  IsDiffIntegralEqPred f k * exp (-(Real.pi * I / a * (matrixDef_858 k ⬝ᵥ τ *ᵥ matrixDef_858 k)))

private lemma torus_fourier_eq_of_matrix_lem_4 {a : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {f : (Fin g → ℂ) → ℂ}
    (ha : 0 < a) (hτ : τ.IsSymm) (hf : IsDiffSubmoduleMatrixEqPred a τ f) (k m : Fin g → ℤ) :
    matrixDef_606 a τ f (k + (a : ℤ) • m) = matrixDef_606 a τ f k := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h := torus_fourier_eq_of_matrix_lem hf k m
  set A := Real.pi * I * a * (matrixDef_858 m ⬝ᵥ τ *ᵥ matrixDef_858 m)
  have hc : IsDiffIntegralEqPred f (k + (a : ℤ) • m) =
      exp A * contDef_56 k (τ *ᵥ matrixDef_858 m) * IsDiffIntegralEqPred f k := by
    rw [mul_assoc, h, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have core_arithmetic_eq_lem_15176 : matrixDef_858 (k + (a : ℤ) • m) = matrixDef_858 k + (a : ℂ) • matrixDef_858 m := by
    funext j; simp [matrixDef_858]
  rw [matrixDef_606, matrixDef_606, hc, core_arithmetic_eq_lem_15176, torus_fourier_eq_of_matrix_lem_8 hτ, contDef_56]
  rw [show ∀ X Y c Z : ℂ, X * Y * c * Z = c * (X * Y * Z) from fun _ _ _ _ => by ring,
    ← exp_add, ← exp_add]
  congr 2
  simp only [A]
  field_simp
  ring

theorem torus_fourier_eq_lem_40 : IsSubmoduleMatrixLtPred := by
  intro g a τ ha hτ f hf
  have hp : ∀ z (m : Fin g → ℤ), f (z + matrixDef_858 m) = f z := fun z m => (hf.2 m z).1
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hpos : (0 : ℤ) < a := by exact_mod_cast ha
  set idx : (Fin g → Fin a) × (Fin g → ℤ) → (Fin g → ℤ) :=
    fun p => (fun j => ((p.1 j : ℕ) : ℤ)) + (a : ℤ) • p.2 with hidx
  have key : ∀ (r r' : ℕ) (s s' : ℤ), r < a → r' < a → (r : ℤ) + a * s = r' + a * s' →
      r = r' ∧ s = s' := by
    intro r r' s s' hr hr' h
    have h1 : ((r : ℤ) + a * s) % a = ((r' : ℤ) + a * s') % a := by rw [h]
    rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr')] at h1
    have h_eq_hyp_2206 : r = r' := by exact_mod_cast h1
    subst h_eq_hyp_2206
    exact ⟨rfl, mul_left_cancel₀ (show (a : ℤ) ≠ 0 by exact_mod_cast ha.ne') (by linarith)⟩
  have hbij : Function.Bijective idx := by
    constructor
    · rintro ⟨u, n⟩ ⟨u', n'⟩ h
      have hj : ∀ j, (u j : ℕ) = u' j ∧ n j = n' j := fun j =>
        key _ _ _ _ (u j).2 (u' j).2 (by simpa [idx] using congrFun h j)
      exact Prod.ext (funext fun j => Fin.ext (hj j).1) (funext fun j => (hj j).2)
    · intro k
      refine ⟨(fun j => ⟨(k j % a).toNat, ?_⟩, fun j => k j / a), ?_⟩
      · have := Int.emod_nonneg (k j) hpos.ne'; have := Int.emod_lt_of_pos (k j) hpos; omega
      · funext j
        simp only [idx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]
        rw [Int.emod_def]
        ring
  set e := Equiv.ofBijective idx hbij
  have h_abs_hyp_36 : ∀ (z : Fin g → ℂ) (u : Fin g → Fin a) (n : Fin g → ℤ),
      matrixDef_606 a τ f (fun j => ((u j : ℕ) : ℤ)) *
        (let w : Fin g → ℂ := fun j => n j + (((u j : ℕ) : ℤ) : ℂ) / a;
          exp (Real.pi * I * a * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * a * (w ⬝ᵥ z))) =
      IsDiffIntegralEqPred f (idx (u, n)) * contDef_56 (idx (u, n)) z := by
    intro z u n
    have h_step_hyp_29502 : idx (u, n) = (fun j => ((u j : ℕ) : ℤ)) + (a : ℤ) • n := rfl
    rw [← torus_fourier_eq_of_matrix_lem_4 ha hτ.1 hf (fun j => ((u j : ℕ) : ℤ)) n, ← h_step_hyp_29502]
    have hw : (fun j => (n j : ℂ) + (((u j : ℕ) : ℤ) : ℂ) / a) =
        (a : ℂ)⁻¹ • matrixDef_858 (idx (u, n)) := by
      funext j
      simp only [matrixDef_858, hidx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring
    dsimp only
    rw [hw, matrixDef_606, contDef_56, mul_assoc, ← exp_add]
    congr 2
    simp only [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
    field_simp
    ring
  have hfz : f = ∑ u : Fin g → Fin a, matrixDef_606 a τ f (fun j => ((u j : ℕ) : ℤ)) •
      sumMatrixDef_4 a τ (fun j => ((u j : ℕ) : ℤ)) := by
    funext z
    have hs := has_sum_eq_of_diff_lem f hf.1 hp z
    rw [← e.hasSum_iff] at hs
    have h_step_hyp_26934 : ∀ u : Fin g → Fin a,
        HasSum (fun n => ((fun k => IsDiffIntegralEqPred f k * contDef_56 k z) ∘ e) (u, n))
          (matrixDef_606 a τ f (fun j => ((u j : ℕ) : ℤ)) *
            sumMatrixDef_4 a τ (fun j => ((u j : ℕ) : ℤ)) z) := by
      intro u
      convert (hs.summable.prod_factor u).hasSum using 1
      rw [sumMatrixDef_4, ← tsum_mul_left]
      exact tsum_congr fun n => h_abs_hyp_36 z u n
    have hsum := hs.prod_fiberwise h_step_hyp_26934
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hsum.unique (hasSum_fintype _)
  rw [hfz]
  exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end Arithmetic2.AbelianHeights

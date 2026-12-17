import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet115

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

private lemma le_of_complex_lem_68 {u : ℂ} (aux_sym_8919 : |u.re| ≤ 1) (aux_sym_6739 : 1 ≤ u.im) :
    0 ≤ aux_sym_10288 u ∧ aux_sym_10288 u ≤ 5 * u.im := by
  have hpos : 0 < u.im := by linarith
  have hn : ‖u + I‖ ^ 2 = u.re ^ 2 + (u.im + 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.I_re, Complex.add_im, Complex.I_im, add_zero]
    ring
  have h_step_32956 : u.re ^ 2 ≤ 1 := by
    have := abs_le.mp aux_sym_8919
    nlinarith
  refine ⟨div_nonneg (sq_nonneg _) hpos.le, ?_⟩
  rw [aux_sym_10288, div_le_iff₀ hpos, hn]
  nlinarith [mul_nonneg (sub_nonneg.2 aux_sym_6739) (by linarith : (0 : ℝ) ≤ 4 * u.im + 2)]

private lemma eq_of_det_lem_30 (aux_sym_4079 : complexAnalyticDef_5) {g : ℕ} {γ : aux_sym_5458 g} {v : complexDef_360 g}
    (hden : (den γ.1 (sym v)).det ≠ 0) : auxDef_2809 γ⁻¹ (auxDef_2809 γ v) = v := by
  have h := (((aux_sym_4079 g v).2 γ hden).2.2.2 γ⁻¹).2
  rw [inv_mul_cancel, (aux_sym_4079 g v).1] at h
  exact h.symm

private lemma eq_of_det_lem_34 (aux_sym_4079 : complexAnalyticDef_5) {g : ℕ} {γ : aux_sym_5458 g} {v : complexDef_360 g}
    (hden : (den (γ⁻¹).1 (sym v)).det ≠ 0) : auxDef_2809 γ (auxDef_2809 γ⁻¹ v) = v := by
  have h := eq_of_det_lem_30 aux_sym_4079 (γ := γ⁻¹) hden
  rwa [inv_inv] at h

theorem aux_lem_12266 : auxDef_11039 := by
  intro aux_sym_4079 aux_sym_7749 aux_sym_3657 g d e _ _ h S Γ hS g' X φ hφ hinv f hf hfh
  obtain ⟨h_step_45657, h_step_55959, h_step_50932⟩ := hφ.aux_sym_6938
  have hI : I ∈ AuxNs14 := by simp [AuxNs14]
  obtain ⟨r, hr, 𝓑, h_step_22566, h_step_37615, hcov⟩ := hS.loc (f I) (hfh I hI)
  choose! aux_sym_8644 h_step_47369 using aux_sym_3657 g'
  set A : ℝ := 125 * (2 + ∑ σ ∈ h_step_22566.toFinset, |aux_sym_8644 (X.pr (σ (f I)).1)|) with hA
  have hsum : 0 ≤ ∑ σ ∈ h_step_22566.toFinset, |aux_sym_8644 (X.pr (σ (f I)).1)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA2 : 2 ≤ A := by rw [hA]; linarith
  have h_step_46586 : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  refine ⟨h_step_45657 * Real.log A + 3 * h_step_45657, fun u aux_sym_8919 aux_sym_6739 q hq => ?_⟩
  have hu : u ∈ AuxNs14 := show 0 < u.im by linarith
  obtain ⟨β, h_step_35453, h_step_29485, h_step_13205⟩ := aux_sym_7749 g d e h S Γ hS f hf hfh u hu q hq
  subst h_step_29485
  have aux_sym_4296 : f I ∈ ball (f I) r := mem_ball_self hr
  obtain ⟨γ, hγ, σ, hσ, h_step_5365⟩ := hcov _ (h_step_13205 I hI) aux_sym_4296
  have h_step_1495 : β I = aux_sym_5466 γ (σ (f I)) := h_step_5365
  have h_step_10321 : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have hS' : ∀ v ∈ AuxNs14, (f v, aux_sym_5466 γ⁻¹ (β v)) ∈ S := fun v aux_sym_6589 => hS.aux_sym_940 _ h_step_10321 _ (h_step_13205 v aux_sym_6589)
  have h_step_23319 : (f I, σ (f I)) ∈ S := (h_step_37615 σ hσ).2 _ aux_sym_4296
  have hbase : auxDef_2809 γ⁻¹ (β I).1 = (σ (f I)).1 := by
    rw [h_step_1495]
    exact eq_of_det_lem_30 aux_sym_4079 ((hS.mem _ h_step_23319).2 γ hγ)
  let α : ℂ → complexDef_360 g' := fun v => X.pr (auxDef_2809 γ⁻¹ (β v).1)
  have h_step_24027 : AnalyticOnNhd ℂ α AuxNs14 := by
    intro v aux_sym_6589
    have hden := (hS.mem _ (h_step_13205 v aux_sym_6589)).2 _ h_step_10321
    have hb : AnalyticAt ℂ (fun y => (β y).1) v := analyticAt_fst.comp (f := β) (h_step_35453 v aux_sym_6589)
    have ha : AnalyticAt ℂ (auxDef_2809 γ⁻¹) (β v).1 := ((aux_sym_4079 g _).2 _ hden).1
    have hc : AnalyticAt ℂ (fun y => auxDef_2809 γ⁻¹ (β y).1) v := ha.comp (f := fun y => (β y).1) hb
    have hp : AnalyticAt ℂ X.pr (auxDef_2809 γ⁻¹ (β v).1) := (X.aux_sym_5420 _ (hS' v aux_sym_6589)).1
    exact hp.comp (f := fun y => auxDef_2809 γ⁻¹ (β y).1) hc
  have h_step_51005 : Set.MapsTo α AuxNs14 (aux_sym_7103 g') := fun v aux_sym_6589 => (X.aux_sym_5420 _ (hS' v aux_sym_6589)).2
  have aux_sym_10642 : X.pr (σ (f I)).1 ∈ aux_sym_7103 g' := (X.aux_sym_5420 _ h_step_23319).2
  have h_step_41949 : α I = X.pr (σ (f I)).1 := congrArg X.pr hbase
  have aux_sym_5952 := h_step_47369 _ aux_sym_10642 α h_step_24027 h_step_51005 h_step_41949 u hu
  have h_step_7002 : φ (X.pr (β u).1) = φ (α u) := by
    have aux_sym_1386 : auxDef_2809 γ (auxDef_2809 γ⁻¹ (β u).1) = (β u).1 :=
      eq_of_det_lem_34 aux_sym_4079 ((hS.mem _ hq).2 _ h_step_10321)
    have he := X.aux_sym_2144 ⟨γ, hγ⟩ (f u, aux_sym_5466 γ⁻¹ (β u)) (hS' u hu)
    dsimp only [aux_sym_5466] at he
    rw [aux_sym_1386] at he
    rw [he]
    exact hinv ⟨γ, hγ⟩ (α u) (h_step_51005 hu)
  obtain ⟨aux_sym_6142, h_step_45680⟩ := le_of_complex_lem_68 aux_sym_8919 aux_sym_6739
  have hy : 0 < u.im := hu
  have h_step_6417 : |aux_sym_8644 (X.pr (σ (f I)).1)| ≤ ∑ τ ∈ h_step_22566.toFinset, |aux_sym_8644 (X.pr (τ (f I)).1)| :=
    Finset.single_le_sum (f := fun τ => |aux_sym_8644 (X.pr (τ (f I)).1)|) (fun _ _ => abs_nonneg _)
      (h_step_22566.mem_toFinset.2 hσ)
  have h_step_40754 : 1 ≤ u.im ^ 3 := one_le_pow₀ aux_sym_6739
  have hbound : ∀ i j, |aux_sym_10930 (α u) i j| ≤ A * u.im ^ 3 := by
    intro i j
    have aux_sym_9068 : aux_sym_10288 u ^ 3 ≤ (5 * u.im) ^ 3 := pow_le_pow_left₀ aux_sym_6142 h_step_45680 3
    have h1 : aux_sym_8644 (X.pr (σ (f I)).1) * aux_sym_10288 u ^ 3 ≤ |aux_sym_8644 (X.pr (σ (f I)).1)| * aux_sym_10288 u ^ 3 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg aux_sym_6142 3)
    have h2 : |aux_sym_8644 (X.pr (σ (f I)).1)| * aux_sym_10288 u ^ 3 ≤ |aux_sym_8644 (X.pr (σ (f I)).1)| * (5 * u.im) ^ 3 :=
      mul_le_mul_of_nonneg_left aux_sym_9068 (abs_nonneg _)
    have h3 : |aux_sym_8644 (X.pr (σ (f I)).1)| * u.im ^ 3 ≤
        (2 + ∑ τ ∈ h_step_22566.toFinset, |aux_sym_8644 (X.pr (τ (f I)).1)|) * u.im ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hy.le 3)
    calc |aux_sym_10930 (α u) i j| ≤ aux_sym_8644 (X.pr (σ (f I)).1) * aux_sym_10288 u ^ 3 := aux_sym_5952 i j
      _ ≤ |aux_sym_8644 (X.pr (σ (f I)).1)| * (5 * u.im) ^ 3 := h1.trans h2
      _ ≤ A * u.im ^ 3 := by rw [hA]; nlinarith
  have hX2 : 2 ≤ A * u.im ^ 3 := by nlinarith
  have h_step_33254 := h_step_50932 (α u) (h_step_51005 hu) _ hX2 hbound
  have aux_sym_5417 : Real.log (A * u.im ^ 3) = Real.log A + 3 * Real.log u.im := by
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    push_cast
    ring
  have h_step_16264 : 0 ≤ Real.log u.im := Real.log_nonneg aux_sym_6739
  rw [h_step_7002]
  rw [aux_sym_5417] at h_step_33254
  nlinarith [mul_nonneg (mul_nonneg h_step_55959 h_step_46586) h_step_16264]

end aux_sym_9078.aux_sym_5475

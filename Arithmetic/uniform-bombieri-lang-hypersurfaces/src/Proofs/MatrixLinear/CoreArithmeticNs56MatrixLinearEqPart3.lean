import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X]

private lemma matrix_linear_eq_lem_8074 {m : ℕ} (U : MatrixLinearNs626 X m) : U.AbelianHeightsNs8 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have h : IsEvenlyCovered (id : X → X) x Unit :=
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      ((Homeomorph.Set.univ X).trans (Homeomorph.prodUnique X Unit).symm).trans
        ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl Unit)), fun y => rfl⟩
  exact h.to_isEvenlyCovered_preimage

private lemma matrix_linear_prop_lem_2328 (hl : CoreArithmeticNs134) (h_step_hyp_41566 : IsContEqPred10) {m d : ℕ} {U : MatrixLinearNs626 X m} {y : X → Space2 (d + 2)}
    {κ : X → ℝ} (hU : U.IsMvpolyPolyAbsNeZeroPred2) (hy : U.IsContInjEqZeroPred y) (hκ : U.WittSubspaceNs614 y κ) (v : ℤ × ℤ × ℤ) :
    U.ConvexMeasureAlgebraNs (U.polynomial_rings_mem_lem_2 y κ v) := by
  obtain ⟨-, -, -, -, -, -, hα, -, -⟩ := hl.matrix_linear_prop_of_norm_lem_16 m X U hU
  have hψ := (h_step_hyp_41566 m d X U y hU hy).1
  obtain ⟨c, hc⟩ := hκ.free
  have h_supp_mem_hyp_54 : ∀ B, U.MatrixLinearNs220 B → U.ConvexMeasureAlgebraNs B := fun B hB => Submodule.subset_span hB
  have h_step_hyp_26230 : U.ConvexMeasureAlgebraNs κ := by
    have : κ = (κ + (c : ℝ) • U.α) - (c : ℝ) • U.α := by abel
    rw [this]
    exact Submodule.sub_mem _ (h_supp_mem_hyp_54 _ hc) (Submodule.smul_mem _ _ (h_supp_mem_hyp_54 _ hα))
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (h_supp_mem_hyp_54 _ hα))
    (Submodule.smul_mem _ _ (h_supp_mem_hyp_54 _ hψ))) (Submodule.smul_mem _ _ h_step_hyp_26230)

private lemma norm_mem_of_cont_lem (hl : CoreArithmeticNs134) {m : ℕ} {U V : MatrixLinearNs626 X m} {J : X → ℂ} (hU : U.IsMatrixLinearEqPred1430)
    (hUV : U.IsCoeffEqZeroPred6 V J) {φ : X → ℝ} (hφ : ContinuousOn φ U.Ω) {h : X → ℂ} (hh : h ∈ V.core_arithmetic_eq_lem_244 (φ - V.α)) :
    ∃ σ : Fin (m + 1) → X → ℂ, (∀ i, σ i ∈ U.core_arithmetic_eq_lem_244 φ) ∧ ∀ x ∈ V.Ω, cont_measurable_norm_eq_lem σ x = ‖h x‖ ^ 2 * (1 + matrixNormSumDef (V.p x)) := by
  obtain ⟨h_step_hyp_59684, witt_subspace_eq_zero_lem_174, C, hC⟩ := hh
  have h_step_hyp_41780 : ∀ x, 0 ≤ matrixNormSumDef (V.p x) := fun x => Finset.sum_nonneg fun j _ => by positivity
  have matrix_linear_eq_lem_5150 : ∀ x, Real.exp (V.α x) = 1 + matrixNormSumDef (V.p x) := fun x => by
    unfold MatrixLinearNs626.α
    rw [Real.exp_log]
    linarith [h_step_hyp_41780 x]
  have h_eq_hyp_1326 : ∀ x ∈ V.Ω, ‖h x‖ ^ 2 * (1 + matrixNormSumDef (V.p x)) ≤ C * Real.exp (φ x) := by
    intro x hx
    have h1 := hC x hx
    rw [← matrix_linear_eq_lem_5150, show φ x = (φ - V.α) x + V.α x by simp, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have h_step_hyp_46074 : ∀ i : Fin m, V.ComplexAnalyticNs154 fun x => V.p x i := by
    intro i O σ' hσ'
    refine ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).differentiable.differentiableOn).congr
      fun ξ hξ => ?_
    simp [(hσ'.2.2 ξ hξ).2]
  let f : Fin (m + 1) → X → ℂ := Fin.cons h (fun i x => h x * V.p x i)
  have core_arithmetic_eq_zero_lem_46 : f 0 = h := rfl
  have matrix_eq_lem_1888 : ∀ i : Fin m, f i.succ = fun x => h x * V.p x i := fun i => rfl
  have hfb : ∀ i, ∀ x ∈ V.Ω, ‖f i x‖ ^ 2 ≤ ‖h x‖ ^ 2 * (1 + matrixNormSumDef (V.p x)) := by
    intro i x hx
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [core_arithmetic_eq_zero_lem_46]
      nlinarith [h_step_hyp_41780 x, sq_nonneg ‖h x‖]
    · rw [matrix_eq_lem_1888, norm_mul, mul_pow]
      have hj : ‖V.p x j‖ ^ 2 ≤ matrixNormSumDef (V.p x) :=
        Finset.single_le_sum (f := fun j => ‖V.p x j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ j)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_mem_hyp_3670 : ∀ i, f i ∈ V.core_arithmetic_eq_lem_244 φ := by
    intro i
    refine ⟨?_, ?_, C, fun x hx => (hfb i x hx).trans (h_eq_hyp_1326 x hx)⟩
    · refine Fin.cases h_step_hyp_59684 (fun j => ?_) i
      rw [matrix_eq_lem_1888]
      intro O σ' hσ'
      exact (h_step_hyp_59684 O σ' hσ').mul (h_step_hyp_46074 j O σ' hσ')
    · intro x hx
      refine Fin.cases (witt_subspace_eq_zero_lem_174 x hx) (fun j => ?_) i
      simp [matrix_eq_lem_1888, witt_subspace_eq_zero_lem_174 x hx]
  have schemes_curves_eq_lem_3492 := fun i => (((hl.change m X U V J hU hUV).2.2.2 X id 1 (matrix_linear_eq_lem_8074 U)).2.2.2.2 φ hφ).2.1 (f i)
    (h_mem_hyp_3670 i)
  choose σ hσ h_step_hyp_36278 using schemes_curves_eq_lem_3492
  refine ⟨σ, fun i => hσ i, fun x hx => ?_⟩
  have h_step_hyp_32424 : ∀ i, σ i x = f i x := fun i => h_step_hyp_36278 i hx
  simp only [cont_measurable_norm_eq_lem, matrixNormSumDef, h_step_hyp_32424, Fin.sum_univ_succ, core_arithmetic_eq_zero_lem_46, matrix_eq_lem_1888, norm_mul, mul_pow]
  rw [← Finset.mul_sum]
  ring

private lemma matrix_linear_exists_lem_1082 (hl : CoreArithmeticNs134) {m : ℕ} {V T : MatrixLinearNs626 X m} {J : X → ℂ} (hV : V.IsMatrixLinearEqPred1430)
    (h_mem_hyp_3372 : V.IsCoeffEqZeroPred6 T J) {h : X → ℂ} (hh : V.ComplexAnalyticNs154 h) (hx : ∃ x ∈ V.Ω, h x ≠ 0) : ∃ x ∈ T.Ω, h x ≠ 0 := by
  obtain ⟨-, -, -, -, -, hcont, coreArithmeticDef_2274, -⟩ := hl.deriv_sum_eq_of_analytic_lem m X V hV.1
  obtain ⟨k, hk, h_step_hyp_43302, -⟩ := h_mem_hyp_3372.2.2.1
  obtain ⟨x₀, hx₀⟩ := h_mem_hyp_3372.2.1
  rw [h_step_hyp_43302] at hx₀ ⊢
  obtain ⟨h_mem_hyp_1546, h_step_hyp_23488⟩ := hx₀
  have h_cont_eq_hyp := (coreArithmeticDef_2274 hV.2.isPreconnected h hh hx).1 h_mem_hyp_1546
  have h_cont_hyp_248 : ContinuousWithinAt k V.Ω x₀ := hcont k hk.1 x₀ h_mem_hyp_1546
  have hmem : k ⁻¹' {0}ᶜ ∈ 𝓝[V.Ω] x₀ :=
    h_cont_hyp_248.preimage_mem_nhdsWithin (isOpen_compl_singleton.mem_nhds h_step_hyp_23488)
  obtain ⟨t, ht, primeSpectrumIdealPrimeDef⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hmem
  obtain ⟨y, polynomial_rings_le_lem_1006, hyV, hy⟩ := mem_closure_iff_nhds.1 h_cont_eq_hyp t ht
  exact ⟨y, ⟨hyV, primeSpectrumIdealPrimeDef ⟨polynomial_rings_le_lem_1006, hyV⟩⟩, hy⟩

private lemma matrix_linear_exists_of_exp_norm_lem {m l : ℕ} {T : MatrixLinearNs626 X m} {h q : X → ℂ} (hh : T.ComplexAnalyticNs154 h) (hq : T.ComplexAnalyticNs154 q)
    (polynomial_rings_eq_lem_1442 : ∀ x ∈ T.Ω, q x ≠ 0) {ψ : X → ℝ} {K : ℝ}
    (hb : ∀ x ∈ T.Ω, ‖h x‖ ^ 2 ≤ K * (‖q x‖ ^ 2) ^ l * Real.exp (ψ x)) (hx : ∃ x ∈ T.Ω, h x ≠ 0) :
    ∃ g ∈ T.core_arithmetic_eq_lem_244 ψ, g ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀, h_step_hyp_11834⟩ := hx
  refine ⟨fun x => if x ∈ T.Ω then h x * (q x)⁻¹ ^ l else 0, ⟨?_, ?_, K, ?_⟩, ?_⟩
  · intro O σ hσ
    have hd : DifferentiableOn ℂ (fun ξ => h (σ ξ) * (q (σ ξ))⁻¹ ^ l) O :=
      (hh O σ hσ).mul (((hq O σ hσ).inv fun ξ hξ => polynomial_rings_eq_lem_1442 _ (hσ.2.2 ξ hξ).1).pow l)
    refine hd.congr fun ξ hξ => ?_
    simp [Function.comp, (hσ.2.2 ξ hξ).1]
  · intro x hx
    simp [hx]
  · intro x h_step_hyp_16180
    have hQ : 0 < (‖q x‖ ^ 2) ^ l := pow_pos (pow_pos (norm_pos_iff.2 (polynomial_rings_eq_lem_1442 x h_step_hyp_16180)) 2) l
    have e : ‖h x * (q x)⁻¹ ^ l‖ ^ 2 = ‖h x‖ ^ 2 / (‖q x‖ ^ 2) ^ l := by
      rw [norm_mul, norm_pow, norm_inv, div_eq_mul_inv]
      ring
    simp only [h_step_hyp_16180, ite_true]
    rw [e, div_le_iff₀ hQ]
    calc ‖h x‖ ^ 2 ≤ K * (‖q x‖ ^ 2) ^ l * Real.exp (ψ x) := hb x h_step_hyp_16180
      _ = K * Real.exp (ψ x) * (‖q x‖ ^ 2) ^ l := by ring
  · intro h0
    have := congrFun h0 x₀
    simp [hx₀, h_step_hyp_11834, polynomial_rings_eq_lem_1442 x₀ hx₀] at this

private lemma log_exp_le_lem_10 {l c : ℕ} (hl : 0 < l) {a s u w q t C C₂ : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hw : 0 ≤ w) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (h₁ : (a * (1 + s)) ^ (l : ℝ)⁻¹ * Real.exp (c * Real.log (1 + u)) ≤ C * w)
    (h₂ : w * (1 + u) ≤ C₂ * (q * (1 + t))) :
    a ≤ (max C 0 * max C₂ 0) ^ l * q ^ l *
      Real.exp (l * (Real.log (1 + t) - (c + 1 : ℝ) * Real.log (1 + u)) - Real.log (1 + s)) := by
  have hA : 0 ≤ a * (1 + s) := mul_nonneg ha (by linarith)
  have h_witt_eq_hyp_10 : Real.exp (Real.log (1 + u)) = 1 + u := Real.exp_log (by linarith)
  have h1s : Real.exp (Real.log (1 + s)) = 1 + s := Real.exp_log (by linarith)
  have h1t : Real.exp (Real.log (1 + t)) = 1 + t := Real.exp_log (by linarith)
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have hC₂ : 0 ≤ max C₂ 0 := le_max_right _ _
  have hR : 0 ≤ (a * (1 + s)) ^ (l : ℝ)⁻¹ := Real.rpow_nonneg hA _
  have h3 : (a * (1 + s)) ^ (l : ℝ)⁻¹ * Real.exp ((c + 1 : ℝ) * Real.log (1 + u)) ≤
      max C 0 * max C₂ 0 * (q * (1 + t)) := by
    have e : Real.exp ((c + 1 : ℝ) * Real.log (1 + u)) = Real.exp (c * Real.log (1 + u)) * (1 + u) := by
      rw [add_mul, one_mul, Real.exp_add, h_witt_eq_hyp_10]
    rw [e, ← mul_assoc]
    calc (a * (1 + s)) ^ (l : ℝ)⁻¹ * Real.exp (c * Real.log (1 + u)) * (1 + u)
        ≤ (max C 0 * w) * (1 + u) :=
          mul_le_mul_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw))
            (by linarith)
      _ = max C 0 * (w * (1 + u)) := by ring
      _ ≤ max C 0 * (max C₂ 0 * (q * (1 + t))) :=
          mul_le_mul_of_nonneg_left
            (h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hq (by linarith)))) hC
      _ = max C 0 * max C₂ 0 * (q * (1 + t)) := by ring
  have h4 := pow_le_pow_left₀ (mul_nonneg hR (Real.exp_pos _).le) h3 l
  rw [mul_pow, Real.rpow_inv_natCast_pow hA (by omega), ← Real.exp_nat_mul] at h4
  have hE : 0 < Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) * (1 + s) :=
    mul_pos (Real.exp_pos _) (by linarith)
  have coreArithmeticDef_1016 : Real.exp (l * (Real.log (1 + t) - (c + 1 : ℝ) * Real.log (1 + u)) - Real.log (1 + s)) =
      (1 + t) ^ l / (Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) * (1 + s)) := by
    rw [show (l : ℝ) * (Real.log (1 + t) - (c + 1 : ℝ) * Real.log (1 + u)) - Real.log (1 + s) =
        l * Real.log (1 + t) - (l * ((c + 1 : ℝ) * Real.log (1 + u)) + Real.log (1 + s)) by ring,
      Real.exp_sub, Real.exp_add, h1s, Real.exp_nat_mul, h1t]
  rw [coreArithmeticDef_1016, ← mul_div_assoc, le_div_iff₀ hE]
  calc a * (Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) * (1 + s))
      = a * (1 + s) * Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) := by ring
    _ ≤ (max C 0 * max C₂ 0 * (q * (1 + t))) ^ l := h4
    _ = (max C 0 * max C₂ 0) ^ l * q ^ l * (1 + t) ^ l := by
      rw [mul_pow (max C 0 * max C₂ 0), mul_pow q, ← mul_assoc]

private lemma matrix_linear_eq_lem_7472 (hl : CoreArithmeticNs134) {n : ℕ} {V W : MatrixLinearNs626 X (n + 1)} (hV : V.IsMvpolyPolyAbsNeZeroPred2) (hW : W.IsMvpolyPolyAbsNeZeroPred2)
    (hp : W.p = V.p) (h_step_hyp_61992 : W.Ω ⊆ V.Ω) (coeff_ne_zero_of_val_lem : V.Ω.Nonempty) (IsPolyCoeffNatDegLePred6 : W.deg_ne_lem = V.deg_ne_lem) {φ : X → ℝ}
    (hφ : V.ConvexMeasureAlgebraNs φ) : W.IsAbsEventuallyPred14 φ = V.IsAbsEventuallyPred14 φ := by
  have hpos : 1 ≤ V.deg_ne_lem := by
    obtain ⟨x, hx⟩ := coeff_ne_zero_of_val_lem
    have hcard := (hl.deriv_sum_eq_of_analytic_lem (n + 1) X V hV).2.1 (V.p x) (hV.2.1 x hx)
    have hfin : (V.abs_le_lem_6 (V.p x)).Finite := hV.2.2.2 _
    have hmem : x ∈ V.abs_le_lem_6 (V.p x) := ⟨hx, rfl⟩
    rw [← hcard]
    exact Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos hfin).mpr ⟨x, hmem⟩).ne'
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ L in polynomial_rings_exists_of_prime_lem n, (W.poly_eq_lem_2 L).degree_2 φ = (V.poly_eq_lem_2 L).degree_2 φ := by
    filter_upwards [(hl.line n).2.2.2.2.2 X V hV, (hl.line n).2.2.2.2.2 X W hW] with L h_step_hyp_53104 coreArithmeticDef_2040
    obtain ⟨h_step_hyp_40454, h_step_hyp_48324, -, -, -, h_step_hyp_12218, -, -⟩ := h_step_hyp_53104
    obtain ⟨h_log_le_hyp_870, h_step_hyp_47764, -⟩ := coreArithmeticDef_2040
    obtain ⟨a, c, hac⟩ := ((hl.degree X (V.poly_eq_lem_2 L) h_step_hyp_40454).2.2.2.2 φ (h_step_hyp_12218 φ hφ)).1
    refine (hl.degree X (W.poly_eq_lem_2 L) h_log_le_hyp_870).1 φ _ ⟨a, c, fun s hs hsa => ?_⟩
    have hsub : (W.poly_eq_lem_2 L).abs_le_lem_6 s ⊆ (V.poly_eq_lem_2 L).abs_le_lem_6 s := by
      rintro x ⟨⟨hxW, hxL⟩, hxs⟩
      refine ⟨⟨h_step_hyp_61992 hxW, ?_⟩, ?_⟩
      · rw [hp] at hxL; exact hxL
      · simp only [MatrixLinearNs626.poly_eq_lem_2, Set.mem_preimage, Set.mem_singleton_iff] at hxs ⊢
        rw [← hp]; exact hxs
    have h_card_hyp_112 := (hl.deriv_sum_eq_of_analytic_lem 1 X (W.poly_eq_lem_2 L) h_log_le_hyp_870).2.1 s hs
    have hne' : ((W.poly_eq_lem_2 L).abs_le_lem_6 s).Nonempty := by
      apply Set.nonempty_of_ncard_ne_zero
      rw [h_card_hyp_112, h_step_hyp_47764, IsPolyCoeffNatDegLePred6]; omega
    obtain ⟨z, hz⟩ := hne'
    have hzV := hsub hz
    have h_card_supp_le_hyp : MvPolynomial.eval s (V.poly_eq_lem_2 L).Δ ≠ 0 := by
      have h1 := h_step_hyp_40454.2.1 z hzV.1
      have h2 : (V.poly_eq_lem_2 L).p z = s := hzV.2
      rwa [h2] at h1
    have h_eq_hyp_5874 := (hl.deriv_sum_eq_of_analytic_lem 1 X (V.poly_eq_lem_2 L) h_step_hyp_40454).2.1 s h_card_supp_le_hyp
    have heq : (W.poly_eq_lem_2 L).abs_le_lem_6 s = (V.poly_eq_lem_2 L).abs_le_lem_6 s :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [h_card_hyp_112, h_eq_hyp_5874, h_step_hyp_47764, h_step_hyp_48324, IsPolyCoeffNatDegLePred6]) (h_step_hyp_40454.2.2.2 s)
    rw [heq]
    exact hac s h_card_supp_le_hyp hsa
  unfold MatrixLinearNs626.IsAbsEventuallyPred14
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hb
    filter_upwards [hb, matrix_linear_eq_of_mvpoly_poly_lem_12] with L h1 h2
    rw [← h2]; exact h1
  · intro hb
    filter_upwards [hb, matrix_linear_eq_of_mvpoly_poly_lem_12] with L h1 h2
    rw [h2]; exact h1

theorem matrix_linear_eq_lem_8280 : IsMatrixLinearEqPred1682 := by
  intro hl h_step_hyp_2104 _ hvc h_step_hyp_7254 finrank_le_lem_260 matrix_linear_eq_of_mvpoly_poly_lem_12 h_exists_hyp_124 h_step_hyp_41566 n d X _ U y κ hD
  obtain ⟨h_le_hyp_3910, -, hy, -, hcan⟩ := hD
  have hUs := h_le_hyp_3910.1
  obtain ⟨c₀, hex⟩ := hcan.exact
  refine ⟨c₀ + 1, fun v V' l h_ne_zero_hyp_608 hbelow => ?_⟩
  obtain ⟨⟨J', hUV'⟩, h', hh', h_le_hyp_2900⟩ := hbelow
  have h_step_hyp_57016 := matrix_linear_prop_lem_2328 hl h_step_hyp_41566 hUs hy hcan v
  obtain ⟨-, -, -, -, -, -, h_step_hyp_4644, -, htc⟩ := hl.matrix_linear_prop_of_norm_lem_16 (n + 1) X U hUs
  have h_step_hyp_53662 : ∀ {W : MatrixLinearNs626 X (n + 1)} {B}, W.MatrixLinearNs220 B → W.ConvexMeasureAlgebraNs B := fun hB => Submodule.subset_span hB
  have h_step_hyp_33454 : U.ConvexMeasureAlgebraNs ((l : ℝ) • U.polynomial_rings_mem_lem_2 y κ v) := Submodule.smul_mem _ _ h_step_hyp_57016
  obtain ⟨h_step_hyp_18080, h_step_hyp_20916, h_step_hyp_16416, -⟩ := hl.change (n + 1) X U V' J' h_le_hyp_3910 hUV'
  obtain ⟨σ, hσ, h_step_hyp_32424⟩ := norm_mem_of_cont_lem hl h_le_hyp_3910 hUV' (htc _ h_step_hyp_33454).1 hh'
  obtain ⟨C, hC⟩ := hex v l (n + 2) σ h_ne_zero_hyp_608 hσ
  have hφ₀ : U.ConvexMeasureAlgebraNs (U.polynomial_rings_mem_lem_2 y κ v + (c₀ : ℝ) • U.α) :=
    Submodule.add_mem _ h_step_hyp_57016 (Submodule.smul_mem _ _ (h_step_hyp_53662 h_step_hyp_4644))
  obtain ⟨r, W, hW, h_step_hyp_44912⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12 (n + 1) X U _ hUs hφ₀).2
  have hdom : ∀ x ∈ U.Ω, cont_measurable_norm_eq_lem σ x ^ (l : ℝ)⁻¹ * Real.exp (c₀ * U.α x) ≤ C * cont_measurable_norm_eq_lem W x := by
    intro x hx
    obtain ⟨f, hf, hfb, hfx⟩ := hC x hx
    exact hfx.trans (h_step_hyp_44912 f C hf (fun z hz => by simpa using hfb z hz) x hx)
  have h_step_hyp_45534 : ∀ x ∉ V'.Ω, h' x = 0 := hh'.2.1
  obtain ⟨x₁, hx₁⟩ := Function.ne_iff.1 h_le_hyp_2900
  have h_mem_hyp_556 : x₁ ∈ V'.Ω := by
    by_contra hx
    exact hx₁ (h_step_hyp_45534 x₁ hx)
  obtain ⟨k', -, h_step_hyp_44882, -⟩ := hUV'.2.2.1
  have h_le_hyp_10690 : V'.Ω ⊆ U.Ω := fun x hx => by rw [h_step_hyp_44882] at hx; exact hx.1
  have h_prod_ne_zero_hyp_6 : W ≠ 0 := by
    rintro rfl
    have h1 := hdom x₁ (h_le_hyp_10690 h_mem_hyp_556)
    have h_le_hyp_7788 : cont_measurable_norm_eq_lem (0 : Fin r → X → ℂ) x₁ = 0 := by simp [cont_measurable_norm_eq_lem, matrixNormSumDef]
    rw [h_le_hyp_7788, mul_zero, h_step_hyp_32424 x₁ h_mem_hyp_556] at h1
    have hpos : 0 < ‖h' x₁‖ ^ 2 * (1 + matrixNormSumDef (V'.p x₁)) := by
      have : 0 ≤ matrixNormSumDef (V'.p x₁) := Finset.sum_nonneg fun i _ => by positivity
      have : 0 < ‖h' x₁‖ := norm_pos_iff.2 hx₁
      positivity
    have := mul_pos (Real.rpow_pos_of_pos hpos (l : ℝ)⁻¹) (Real.exp_pos (c₀ * U.α x₁))
    linarith
  obtain ⟨V, hM, C₂, h_step_hyp_5920, h_step_hyp_8488, hMb⟩ := h_exists_hyp_124 (n + 1) r X U _ W h_le_hyp_3910 hφ₀ hW h_prod_ne_zero_hyp_6
  have h_step_hyp_62044 : U.polynomial_rings_mem_lem_2 y κ v + (c₀ : ℝ) • U.α + U.α = U.polynomial_rings_mem_lem_2 y κ (v + (((c₀ + 1 : ℕ) : ℤ), 0, 0)) := by
    funext x
    simp only [MatrixLinearNs626.polynomial_rings_mem_lem_2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add, add_zero]
    push_cast
    ring
  rw [h_step_hyp_62044] at h_step_hyp_5920
  refine ⟨V, h_step_hyp_5920, ?_⟩
  obtain ⟨⟨J, hUV⟩, -⟩ := h_step_hyp_5920
  obtain ⟨h_step_hyp_2370, h_step_hyp_48592, -, -⟩ := hl.change (n + 1) X U V J h_le_hyp_3910 hUV
  obtain ⟨T, I, I', h_prime_mem_hyp_6, h_mem_hyp_3372, h_step_hyp_20364⟩ := h_step_hyp_2104 (n + 1) X U V V' J J' h_le_hyp_3910 hUV hUV'
  obtain ⟨h_val_lt_hyp_40, h_step_hyp_51398, h_step_hyp_25846, -⟩ := hl.change (n + 1) X V T I h_step_hyp_2370 h_mem_hyp_3372
  obtain ⟨-, -, h_step_hyp_32386, -⟩ := hl.change (n + 1) X V' T I' h_step_hyp_18080 h_step_hyp_20364
  obtain ⟨T₂, I₂, -, h_step_hyp_54728, h_le_hyp_12290, -⟩ := h_step_hyp_2104 (n + 1) X V' T T I' I' h_step_hyp_18080 h_step_hyp_20364 h_step_hyp_20364
  obtain ⟨h_step_hyp_44754, -, -, -⟩ := hl.change (n + 1) X T T₂ I₂ h_val_lt_hyp_40 h_le_hyp_12290
  have hsub : ∀ {A B : MatrixLinearNs626 X (n + 1)} {K : X → ℂ}, A.IsCoeffEqZeroPred6 B K → B.Ω ⊆ A.Ω := by
    intro A B K hAB x hx
    obtain ⟨k, -, hk, -⟩ := hAB.2.2.1
    rw [hk] at hx
    exact hx.1
  have h_subset_hyp_194 : T₂.Ω ⊆ T.Ω := hsub h_le_hyp_12290
  have h_step_hyp_27640 : T.Ω ⊆ V.Ω := hsub h_mem_hyp_3372
  have h_subset_hyp_62 : T.Ω ⊆ V'.Ω := hsub h_step_hyp_20364
  have hVU : V.Ω ⊆ U.Ω := hsub hUV
  set c : ℕ := c₀ + 1 with hc
  set φ : X → ℝ := V.α - (c : ℝ) • U.α with hφ
  have h_step_hyp_53682 : V.MatrixLinearNs220 V.α := by
    obtain ⟨-, -, -, -, -, -, h, -, -⟩ := hl.matrix_linear_prop_of_norm_lem_16 (n + 1) X V h_step_hyp_2370.1
    exact h
  have h_step_hyp_44198 : T.ConvexMeasureAlgebraNs φ := Submodule.sub_mem _ (h_step_hyp_53662 (h_step_hyp_51398 _ h_step_hyp_53682))
    (Submodule.smul_mem _ _ (h_step_hyp_53662 (h_step_hyp_51398 _ (h_step_hyp_48592 _ h_step_hyp_4644))))
  have h_step_hyp_40968 : T.MatrixLinearNs220 U.α := h_step_hyp_51398 _ (h_step_hyp_48592 _ h_step_hyp_4644)
  have h_step_hyp_24256 : T₂.α = V'.α := by
    funext x
    simp only [MatrixLinearNs626.α, h_step_hyp_54728]
  have h_step_hyp_20230 : V'.MatrixLinearNs1264 h' := by
    have h_step_hyp_59142 : V'.ConvexMeasureAlgebraNs ((l : ℝ) • U.polynomial_rings_mem_lem_2 y κ v - V'.α) :=
      Submodule.sub_mem _ (h_step_hyp_16416 _ h_step_hyp_33454) (h_step_hyp_53662 (by
        obtain ⟨-, -, -, -, -, -, h, -, -⟩ := hl.matrix_linear_prop_of_norm_lem_16 (n + 1) X V' h_step_hyp_18080.1
        exact h))
    exact ((hl.val_fld_2340 (n + 1) X V' h_step_hyp_18080.1).2 _ h_step_hyp_59142).2.2.1 h' (Or.inr hh')
  have h_step_hyp_30994 : T.MatrixLinearNs1264 h' := h_step_hyp_20364.2.2.2.1 h' h_step_hyp_20230
  have h_step_hyp_5444 : T₂.MatrixLinearNs1264 h' := h_le_hyp_12290.2.2.2.1 h' h_step_hyp_30994
  have h_step_hyp_16368 : T₂.MatrixLinearNs1264 hM := h_le_hyp_12290.2.2.2.1 _ (h_mem_hyp_3372.2.2.2.1 _ (hUV.2.2.2.1 _ h_step_hyp_8488))
  obtain ⟨x₂, hx₂, h_eq_hyp_5516⟩ := matrix_linear_exists_lem_1082 hl h_step_hyp_18080 h_step_hyp_20364 h_step_hyp_20230.1 ⟨x₁, h_mem_hyp_556, hx₁⟩
  obtain ⟨x₃, hx₃, h_step_hyp_42682⟩ := matrix_linear_exists_lem_1082 hl h_val_lt_hyp_40 h_le_hyp_12290 h_step_hyp_30994.1 ⟨x₂, hx₂, h_eq_hyp_5516⟩
  have hbound : ∀ x ∈ T₂.Ω, ‖h' x‖ ^ 2 ≤ (max C 0 * max C₂ 0) ^ l * (‖hM x‖ ^ 2) ^ l *
      Real.exp (((l : ℝ) • φ - T₂.α) x) := by
    intro x hx
    have h_step_hyp_16180 := h_subset_hyp_194 hx
    have hxV := h_step_hyp_27640 h_step_hyp_16180
    have h_mem_hyp_364 := h_subset_hyp_62 h_step_hyp_16180
    have hxU := hVU hxV
    have h1 := hdom x hxU
    rw [h_step_hyp_32424 x h_mem_hyp_364] at h1
    have h2 := (hMb x hxV).2
    have hn : ∀ {k : ℕ} (z : Fin k → ℂ), 0 ≤ matrixNormSumDef z := fun z => Finset.sum_nonneg fun i _ => by positivity
    have h_eq_hyp_8490 : (‖h' x‖ ^ 2 * (1 + matrixNormSumDef (V'.p x))) ^ (l : ℝ)⁻¹ * Real.exp (c₀ * Real.log (1 + matrixNormSumDef (U.p x))) ≤
        C * cont_measurable_norm_eq_lem W x := h1
    have key := log_exp_le_lem_10 (c := c₀) (a := ‖h' x‖ ^ 2) (s := matrixNormSumDef (V'.p x)) (u := matrixNormSumDef (U.p x)) (w := cont_measurable_norm_eq_lem W x)
      (q := ‖hM x‖ ^ 2) (t := matrixNormSumDef (V.p x)) h_ne_zero_hyp_608 (sq_nonneg _) (hn _) (hn _) (hn _) (sq_nonneg _) (hn _) h_eq_hyp_8490 h2
    convert key using 3
    simp only [hφ, h_step_hyp_24256, hc, MatrixLinearNs626.α, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  obtain ⟨g, hg, hg0⟩ := matrix_linear_exists_of_exp_norm_lem h_step_hyp_5444.1 h_step_hyp_16368.1
    (fun x hx => ((hMb x (h_step_hyp_27640 (h_subset_hyp_194 hx))).1)) hbound ⟨x₃, hx₃, h_step_hyp_42682⟩
  have h_step_hyp_51870 : T.Below T₂ ((l : ℝ) • φ) := ⟨⟨I₂, h_le_hyp_12290⟩, g, hg, hg0⟩
  have h_le_hyp_14200 : (0 : ℝ) < l := by exact_mod_cast h_ne_zero_hyp_608
  have h_eq_hyp_3262 := finrank_le_lem_260 n X T T₂ φ U.α l (c : ℝ) h_val_lt_hyp_40 h_step_hyp_44198 h_step_hyp_40968 h_le_hyp_14200 h_step_hyp_51870
  have hφc : φ + (c : ℝ) • U.α = V.α := by simp [hφ]
  rw [hφc] at h_eq_hyp_3262
  have hα' : V'.ConvexMeasureAlgebraNs V'.α := h_step_hyp_53662 (by
    obtain ⟨-, -, -, -, -, -, h, -, -⟩ := hl.matrix_linear_prop_of_norm_lem_16 (n + 1) X V' h_step_hyp_18080.1
    exact h)
  have h_step_hyp_44014 : T₂.deg_ne_lem = V'.deg_ne_lem := by
    have e1 := (h_step_hyp_7254 n X T₂ h_step_hyp_44754).2.1
    have e2 := (h_step_hyp_7254 n X V' h_step_hyp_18080).2.1
    have matrix_linear_eq_lem_9940 := (hvc n X T T₂ I₂ V'.α h_val_lt_hyp_40 h_le_hyp_12290 (h_step_hyp_32386 _ hα')).1
    have matrix_linear_eq_lem_662 := (hvc n X V' T I' V'.α h_step_hyp_18080 h_step_hyp_20364 hα').1
    rw [h_step_hyp_24256] at e1
    exact_mod_cast e1.symm.trans (matrix_linear_eq_lem_9940.trans (matrix_linear_eq_lem_662.trans e2))
  have h_nat_deg_le_hyp_24 : T₂.IsAbsEventuallyPred14 U.α = V'.IsAbsEventuallyPred14 U.α :=
    matrix_linear_eq_lem_7472 hl h_step_hyp_18080.1 h_step_hyp_44754.1 h_step_hyp_54728 (h_subset_hyp_194.trans h_subset_hyp_62) hUV'.2.1 h_step_hyp_44014 (h_step_hyp_53662 (h_step_hyp_20916 _ h_step_hyp_4644))
  have matrix_linear_eq_lem_8308 := (hvc n X V T I V.α h_step_hyp_2370 h_mem_hyp_3372 (h_step_hyp_53662 h_step_hyp_53682)).1
  have core_arithmetic_eq_lem_18972 := (h_step_hyp_7254 n X V h_step_hyp_2370).2.1
  rw [h_step_hyp_44014, h_nat_deg_le_hyp_24, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972] at h_eq_hyp_3262
  exact h_eq_hyp_3262

end Arithmetic2.MilnorWood.CoreArithmeticNs56

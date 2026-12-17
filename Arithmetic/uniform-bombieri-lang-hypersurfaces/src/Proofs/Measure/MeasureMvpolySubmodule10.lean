import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace aux_sym_5167.aux_sym_7962.aux_sym_116
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def aux_decl_206 (t : Fin n → Fin (n + 1)) (p : AuxStruct22 n) : ℂ := ∏ l, (Fin.cons 1 p : Fin (n + 1) → ℂ) (t l)

private lemma aux_sym_7220 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma norm_sum_eq_lem_2 (p : AuxStruct22 n) :
    ∑ t : Fin n → Fin (n + 1), ‖aux_decl_206 t p‖ ^ 2 = (1 + aux_sym_1914 p) ^ n := by
  have h1 : 1 + aux_sym_1914 p = ∑ i : Fin (n + 1), ‖(Fin.cons 1 p : Fin (n + 1) → ℂ) i‖ ^ 2 := by
    simp [Fin.sum_univ_succ, aux_sym_1914]
  rw [h1, ← Fin.prod_const n, Fintype.prod_sum]
  simp [aux_decl_206, norm_prod, Finset.prod_pow]

private lemma norm_le_lem_180 (t : Fin n → Fin (n + 1)) (p : AuxStruct22 n) :
    ‖aux_decl_206 t p‖ ^ 2 ≤ (1 + aux_sym_1914 p) ^ n := by
  rw [← norm_sum_eq_lem_2 p]
  exact Finset.single_le_sum (f := fun t => ‖aux_decl_206 t p‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ t)

private lemma aux_sym_8660 {U : aux_sym_2191 X n} {f g : X → ℂ} (hf : U.aux_sym_8435 f) (hg : U.aux_sym_8435 g) :
    U.aux_sym_8435 fun x => f x * g x :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma complex_deriv_lem_36 (t : Fin n → Fin (n + 1)) : Differentiable ℂ (aux_decl_206 t) := by
  have h : aux_decl_206 t = ∏ l, fun p : AuxStruct22 n => (Fin.cons 1 p : Fin (n + 1) → ℂ) (t l) := by
    funext p; simp [aux_decl_206, Finset.prod_apply]
  rw [h]
  refine Finset.prod_induction _ (fun f => Differentiable ℂ f) (fun f g hf hg => hf.mul hg)
    (differentiable_const 1) fun l _ => ?_
  generalize t l = i
  induction i using Fin.cases with
  | zero => simp
  | succ j => simpa using differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin n => ℂ) j

private lemma aux_lem_922 (U : aux_sym_2191 X n) (t : Fin n → Fin (n + 1)) : U.aux_sym_8435 fun x => aux_decl_206 t (U.p x) :=
  fun _ _ hσ => (complex_deriv_lem_36 t).differentiableOn.congr fun ξ hξ => by
    simp only [Function.comp_apply, (hσ.2.2 ξ hξ).2]

omit [TopologicalSpace X] in
private lemma exp_eq_lem_49 (U : aux_sym_2191 X n) (x : X) (m : ℕ) :
    Real.exp (m * U.α x) = (1 + aux_sym_1914 (U.p x)) ^ m := by
  unfold aux_sym_2191.α
  rw [Real.exp_nat_mul, Real.exp_log (by linarith [aux_sym_7220 (U.p x)])]

omit [TopologicalSpace X] in
private lemma complex_eq_lem_263 (U : aux_sym_2191 X n) {r : ℕ} (V : Fin r → X → ℂ) :
    ∃ (r' : ℕ) (W : Fin r' → X → ℂ), (∀ j, ∃ (t : Fin n → Fin (n + 1)) (i : Fin r),
      W j = fun x => aux_decl_206 t (U.p x) * V i x) ∧ ∀ x, aux_sym_273 W x = (1 + aux_sym_1914 (U.p x)) ^ n * aux_sym_273 V x := by
  let e := Fintype.equivFin ((Fin n → Fin (n + 1)) × Fin r)
  refine ⟨_, fun j x => aux_decl_206 (e.symm j).1 (U.p x) * V (e.symm j).2 x, fun j => ⟨_, _, rfl⟩, fun x => ?_⟩
  simp only [aux_sym_5167.aux_sym_7962.aux_sym_273, aux_sym_1914]
  calc ∑ j, ‖aux_decl_206 (e.symm j).1 (U.p x) * V (e.symm j).2 x‖ ^ 2
      = ∑ q : (Fin n → Fin (n + 1)) × Fin r, ‖aux_decl_206 q.1 (U.p x) * V q.2 x‖ ^ 2 :=
        e.symm.sum_comp fun q => ‖aux_decl_206 q.1 (U.p x) * V q.2 x‖ ^ 2
    _ = ∑ t : Fin n → Fin (n + 1), ∑ i, ‖aux_decl_206 t (U.p x)‖ ^ 2 * ‖V i x‖ ^ 2 := by
        rw [Fintype.sum_prod_type]; simp only [norm_mul, mul_pow]
    _ = (1 + aux_sym_1914 (U.p x)) ^ n * ∑ i, ‖V i x‖ ^ 2 := by
        rw [← Finset.sum_mul_sum, norm_sum_eq_lem_2]

private lemma norm_le_of_complex_exp_lem_2 (hP : auxDef_8153) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {φ : X → ℝ} {s k : ℝ}
    (hk : 0 < k) {σ : X → ℂ} (hσ : σ ∈ U.aux_decl_379 (k • s • φ)) {r : ℕ} {W : Fin r → X → ℂ}
    (hW : ∀ f ∈ U.aux_decl_76 (s • φ + ((n : ℝ) + 1) • U.α), ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤
      (U.aux_sym_127 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) z))).toReal *
        aux_sym_273 W x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω, ‖σ x‖ ^ (2 / k) ≤ C * ((1 + aux_sym_1914 (U.p x)) ^ n * aux_sym_273 W x) := by
  obtain ⟨h_step_30643, -, aux_sym_677, h_step_6417⟩ := hσ
  obtain ⟨C₀, hC₀⟩ := hP n
  have hk' : 0 < 1 / k := by positivity
  have hC' : 0 < max aux_sym_677 1 := lt_max_of_lt_right one_pos
  have hK : 0 < max aux_sym_677 1 ^ (1 / k) := Real.rpow_pos_of_pos hC' _
  have h_step_22832 : ∀ x, 0 ≤ aux_sym_273 W x := fun x => aux_sym_7220 _
  have hsq : ∀ x, aux_sym_273 (fun _ : Unit => σ) x = ‖σ x‖ ^ 2 := by
    intro x; simp [aux_sym_5167.aux_sym_7962.aux_sym_273, aux_sym_1914]
  have aux_sym_2202 : ∀ x ∈ U.Ω, ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) x)) ≤
      ENNReal.ofReal (max aux_sym_677 1 ^ (1 / k)) * U.aux_decl_192 (fun _ : Unit => σ) (1 / k) (n + 1) x := by
    intro x hx
    have hq : 0 < 1 + aux_sym_1914 (U.p x) := by linarith [aux_sym_7220 (U.p x)]
    unfold aux_sym_2191.aux_decl_192
    rw [hsq]
    by_cases h0 : σ x = 0
    · rw [h0, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
        ENNReal.top_mul (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hq _))).ne',
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK).ne']
      exact le_top
    have hb : 0 < ‖σ x‖ ^ 2 := by positivity
    rw [ENNReal.ofReal_rpow_of_pos hb, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    have hα : Real.exp (((n : ℝ) + 1) * U.α x) = (1 + aux_sym_1914 (U.p x)) ^ (n + 1) := by
      unfold aux_sym_2191.α
      rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul, Real.exp_log hq]
    have aux_sym_5102 : (‖σ x‖ ^ 2) ^ (1 / k) ≤ max aux_sym_677 1 ^ (1 / k) * Real.exp (s * φ x) := by
      have h1 : ‖σ x‖ ^ 2 ≤ max aux_sym_677 1 * Real.exp (k * (s * φ x)) := by
        have := h_step_6417 x hx
        simp only [Pi.smul_apply, smul_eq_mul] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      calc (‖σ x‖ ^ 2) ^ (1 / k) ≤ (max aux_sym_677 1 * Real.exp (k * (s * φ x))) ^ (1 / k) :=
            Real.rpow_le_rpow hb.le h1 hk'.le
        _ = max aux_sym_677 1 ^ (1 / k) * Real.exp (s * φ x) := by
            rw [Real.mul_rpow hC'.le (Real.exp_pos _).le, ← Real.exp_mul]
            congr 2
            field_simp
    have hsplit : Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) x) =
        (Real.exp (s * φ x))⁻¹ * ((1 + aux_sym_1914 (U.p x)) ^ (n + 1))⁻¹ := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hα, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
    rw [hsplit, Real.rpow_neg hb.le, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hr : 0 < (‖σ x‖ ^ 2) ^ (1 / k) := Real.rpow_pos_of_pos hb _
    rw [← div_eq_mul_inv, le_div_iff₀ hr]
    calc (Real.exp (s * φ x))⁻¹ * (‖σ x‖ ^ 2) ^ (1 / k) ≤
        (Real.exp (s * φ x))⁻¹ * (max aux_sym_677 1 ^ (1 / k) * Real.exp (s * φ x)) :=
          mul_le_mul_of_nonneg_left aux_sym_5102 (by positivity)
      _ = max aux_sym_677 1 ^ (1 / k) := by field_simp
  refine ⟨max aux_sym_677 1 ^ (1 / k) * max C₀ 0, by positivity, fun x₀ hx₀ => ?_⟩
  by_cases h0 : σ x₀ = 0
  · rw [h0, norm_zero, Real.zero_rpow (by positivity)]
    exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (by linarith [aux_sym_7220 (U.p x₀)]) _) (h_step_22832 x₀))
  obtain ⟨F, ⟨h_step_7540, hF0, -⟩, aux_sym_2568, -, h_step_24052⟩ := hC₀ X U Unit (fun _ => σ) (1 / k) hU (fun _ => h_step_30643) hk'.le
    x₀ hx₀ (by rw [hsq]; positivity)
  have hcmp : U.aux_sym_127 (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) z))) ≤
      ENNReal.ofReal (max aux_sym_677 1 ^ (1 / k)) *
        U.aux_sym_127 (fun z => ‖F z‖ₑ ^ 2 * U.aux_decl_192 (fun _ : Unit => σ) (1 / k) (n + 1) z) := by
    unfold aux_sym_2191.aux_sym_127
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ => ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun x => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (aux_sym_2202 x x.2.1) bot_le
  rw [hsq] at h_step_24052
  have hb : 0 < ‖σ x₀‖ ^ 2 := by positivity
  have aux_sym_2439 : 0 ≤ 1 + aux_sym_1914 (U.p x₀) := by linarith [aux_sym_7220 (U.p x₀)]
  have hbound : U.aux_sym_127 (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) z))) ≤
      ENNReal.ofReal (max aux_sym_677 1 ^ (1 / k) *
        (max C₀ 0 * (1 + aux_sym_1914 (U.p x₀)) ^ n * (‖σ x₀‖ ^ 2) ^ (-(1 / k)))) := by
    rw [ENNReal.ofReal_mul hK.le]
    refine hcmp.trans (mul_le_mul_of_nonneg_left (h_step_24052.trans (ENNReal.ofReal_le_ofReal ?_)) bot_le)
    gcongr
    exact le_max_left _ _
  have h_step_14135 : F ∈ U.aux_decl_76 (s • φ + ((n : ℝ) + 1) • U.α) :=
    ⟨h_step_7540, hF0, lt_of_le_of_lt hbound ENNReal.ofReal_lt_top⟩
  have h1 := hW F h_step_14135 x₀ hx₀
  rw [aux_sym_2568, norm_one, one_pow] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_right
    (ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg hK.le (mul_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg aux_sym_2439 _)) (Real.rpow_nonneg hb.le _)))
      hbound) (h_step_22832 x₀))
  have hr : 0 < (‖σ x₀‖ ^ 2) ^ (1 / k) := Real.rpow_pos_of_pos hb _
  have aux_sym_5406 : ‖σ x₀‖ ^ (2 / k) = (‖σ x₀‖ ^ 2) ^ (1 / k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  rw [aux_sym_5406, Real.rpow_neg hb.le] at *
  rw [aux_sym_5406]
  have h3 : 1 ≤ max aux_sym_677 1 ^ (1 / k) * max C₀ 0 * ((1 + aux_sym_1914 (U.p x₀)) ^ n * aux_sym_273 W x₀) / (‖σ x₀‖ ^ 2) ^ (1 / k) := by
    rw [div_eq_mul_inv]
    calc (1 : ℝ) ≤ _ := h2
      _ = _ := by ring
  exact (one_le_div hr).mp h3

theorem aux_lem_15801 : auxDef_11772 := by
  intro hL hP hE n X _ U φ hU hφ
  have h_step_13895 : U.AuxNs670 U.α := (hL.aux_sym_11016 n X U hU).2.2.2.2.2.2.1
  have h_step_56059 : U.AuxNs627 U.α := Submodule.subset_span h_step_13895
  obtain ⟨E, c, h_step_7328⟩ := hL.pointwise n X U (Fin 2) ![φ, U.α] hU (by
    intro i; fin_cases i
    · exact hφ
    · exact h_step_56059)
  refine ⟨E, c + 2 * n + 1, fun s => ?_⟩
  have h_step_17018 : s • φ + ((n : ℝ) + 1) • U.α ∈ Submodule.span ℝ (range ![φ, U.α]) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have h_step_23964 : U.AuxNs627 (s • φ + ((n : ℝ) + 1) • U.α) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ h_step_56059)
  obtain ⟨⟨r, W', h_step_10928, hW'⟩, -⟩ := hE n X U _ hU h_step_23964
  set V : Fin r → X → ℂ := fun i x => MvPolynomial.eval (U.p x) U.Δ ^ E * W' i x with h_step_49860
  have hV : ∀ i, V i ∈ U.aux_decl_379 (s • φ + ((n : ℝ) + 1) • U.α + (c : ℝ) • U.α) :=
    fun i => h_step_7328 _ h_step_17018 (W' i) (h_step_10928 i)
  obtain ⟨r', W, h_step_43593, h_step_17099⟩ := complex_eq_lem_263 U V
  refine ⟨r', W, fun j => ?_, fun k hk σ hσ => ?_⟩
  · obtain ⟨t, i, h_step_14214⟩ := h_step_43593 j
    obtain ⟨h_step_33429, hV0, C, hC⟩ := hV i
    rw [h_step_14214]
    refine ⟨aux_sym_8660 (aux_lem_922 U t) h_step_33429, fun x hx => by simp [hV0 x hx], max C 0, fun x hx => ?_⟩
    have h1 := norm_le_lem_180 t (U.p x)
    have h2 := hC x hx
    rw [← exp_eq_lem_49 U x n] at h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    rw [norm_mul, mul_pow]
    calc ‖aux_decl_206 t (U.p x)‖ ^ 2 * ‖V i x‖ ^ 2
        ≤ Real.exp (n * U.α x) * (max C 0 * Real.exp (s * φ x + ((n : ℝ) + 1) * U.α x + c * U.α x)) :=
          mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
            (sq_nonneg _) (Real.exp_pos _).le
      _ = max C 0 * Real.exp (s * φ x + ((c + 2 * n + 1 : ℕ) : ℝ) * U.α x) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          push_cast
          ring
  · obtain ⟨C, aux_sym_9176, hC⟩ := norm_le_of_complex_exp_lem_2 hP hU hk hσ hW'
    refine ⟨C, fun x hx => ?_⟩
    have h_step_11835 : aux_sym_273 V x = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) * aux_sym_273 W' x := by
      simp only [aux_sym_5167.aux_sym_7962.aux_sym_273, aux_sym_1914, h_step_49860, Finset.mul_sum, norm_mul, norm_pow, mul_pow, ← pow_mul]
      ring_nf
    calc ‖σ x‖ ^ (2 / k) * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E)
        ≤ C * ((1 + aux_sym_1914 (U.p x)) ^ n * aux_sym_273 W' x) * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) :=
          mul_le_mul_of_nonneg_right (hC x hx) (by positivity)
      _ = C * aux_sym_273 W x := by rw [h_step_17099, h_step_11835]; ring

end aux_sym_5167.aux_sym_7962.aux_sym_116

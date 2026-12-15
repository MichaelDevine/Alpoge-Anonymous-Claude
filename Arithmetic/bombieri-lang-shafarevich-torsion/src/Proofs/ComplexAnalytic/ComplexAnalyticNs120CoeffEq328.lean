import Mathlib
import Proofs.PolynomialRings.BProd94

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.B.ComplexAnalyticNs120

open scoped NNReal ENNReal Topology
open Filter TensorLiouvilleNs66.B

noncomputable section

theorem coeff_eq_lem_328 {σ : Type} (α : σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries.coeff α f = f α := rfl

theorem linear_recurrence_prop_lem_114 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E → F)
    (matrix_linear_le_lem_250 : ∀ x y, L (x + y) = L x + L y) (supp_deg_mem_lem : ∀ (c : ℂ) x, L (c • x) = c • L x) (x : E) :
    AnalyticAt ℂ L x :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := L, map_add' := matrix_linear_le_lem_250, map_smul' := supp_deg_mem_lem } : E →ₗ[ℂ] F)).analyticAt x

theorem tendsto_eq_lem_542 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E → F)
    (matrix_linear_le_lem_250 : ∀ x y, L (x + y) = L x + L y) (supp_deg_mem_lem : ∀ (c : ℂ) x, L (c • x) = c • L x) :
    Tendsto L (𝓝 0) (𝓝 0) := by
  have h0 : L 0 = 0 := by simpa using supp_deg_mem_lem 0 0
  have := (linear_recurrence_prop_lem_114 L matrix_linear_le_lem_250 supp_deg_mem_lem 0).continuousAt.tendsto
  rwa [h0] at this

theorem complex_analytic_le_lem_2 {ι : Type} [Fintype ι] (F : ι → ℝ≥0) (hF : ∀ i, 0 < F i) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ i, δ ≤ F i := by
  refine ⟨(1 + ∑ i, (F i)⁻¹)⁻¹, inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos zero_le),
    fun i => ?_⟩
  have h1 : (F i)⁻¹ ≤ 1 + ∑ j, (F j)⁻¹ :=
    le_add_left (Finset.single_le_sum (f := fun j => (F j)⁻¹) (fun j _ => zero_le)
      (Finset.mem_univ i))
  have h2 := inv_anti₀ (inv_pos.mpr (hF i)) h1
  rwa [inv_inv] at h2

theorem complex_analytic_le_lem_12 (h_step_hyp_19358 : PolynomialRingsStruct418) {σ : Type} [Fintype σ] {ι : Type} [Fintype ι]
    (F : ι → MvPowerSeries σ ℂ) (hF : ∀ i, F i ∈ IsAbsExistsPred254 σ) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ δ' : ℝ≥0, δ' ≤ δ → ∀ i, coeffNormSumDef_2 (fun _ => δ') (F i) < ⊤ := by
  simp only [IsAbsExistsPred254, Set.mem_setOf_eq] at hF
  choose ρ hρ hfin using hF
  obtain ⟨δ, hδ, hle⟩ := complex_analytic_le_lem_2 (fun p : ι × σ => ρ p.1 p.2) (fun p => hρ p.1 p.2)
  exact ⟨δ, hδ, fun δ' prop_fld_1140 i => lt_of_le_of_lt
    (h_step_hyp_19358 σ _ _ (fun j => prop_fld_1140.trans (hle (i, j))) (F i)) (hfin i)⟩

theorem complex_analytic_mem_lem_138 {σ : Type} [Fintype σ] {δ : ℝ≥0} (hδ : 0 < δ) {f : MvPowerSeries σ ℂ}
    (h : coeffNormSumDef_2 (fun _ => δ) f < ⊤) : f ∈ IsAbsExistsPred254 σ := ⟨fun _ => δ, fun _ => hδ, h⟩

theorem complex_analytic_eq_of_has_sum_coeff_lem (h_step_hyp_7796 : HasSumCoeffNormStruct) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {f g : MvPowerSeries σ ℂ} (hf : f ∈ IsAbsLtPred30 ρ) (hg : g ∈ IsAbsLtPred30 ρ) :
    HasSum (fun α => MvPowerSeries.coeff α f • prodDef_94 y α) (ev f y) ∧
      ‖ev f y‖ ≤ (coeffNormSumDef_2 ρ f).toReal ∧ ev (f + g) y = ev f y + ev g y ∧
      ev (f * g) y = ev f y * ev g y ∧ ev (1 : MvPowerSeries σ ℂ) y = 1 ∧
      ∀ c : ℂ, ev (c • f) y = c * ev f y :=
  h_step_hyp_7796 σ ℂ (by simp) ρ y hy f hf g hg

theorem complex_analytic_mem_lem_4 (val_fld_6692 : NormStruct24) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ IsAbsLtPred30 ρ) (hg : g ∈ IsAbsLtPred30 ρ) : f + g ∈ IsAbsLtPred30 ρ :=
  lt_of_le_of_lt (val_fld_6692 σ ρ f g 0).1 (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)

theorem witt_subspace_iff_lem_2 (val_fld_6692 : NormStruct24) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f : MvPowerSeries σ ℂ}
    (c : ℂ) (hf : f ∈ IsAbsLtPred30 ρ) : c • f ∈ IsAbsLtPred30 ρ := by
  show coeffNormSumDef_2 ρ (c • f) < ⊤
  rw [(val_fld_6692 σ ρ f f c).2.1]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hf

theorem complex_analytic_mem_lem_20 {σ : Type} (f g : MvPowerSeries σ ℂ) : f - g = f + (-1 : ℂ) • g := by
  rw [neg_one_smul, sub_eq_add_neg]

theorem convex_measure_iff_lem_6 (val_fld_6692 : NormStruct24) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ IsAbsLtPred30 ρ) (hg : g ∈ IsAbsLtPred30 ρ) : f - g ∈ IsAbsLtPred30 ρ := by
  rw [complex_analytic_mem_lem_20]; exact complex_analytic_mem_lem_4 val_fld_6692 hf (witt_subspace_iff_lem_2 val_fld_6692 _ hg)

theorem complex_analytic_mem_lem_2 (h_step_hyp_17388 : PolynomialRingsStruct182) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ IsAbsLtPred30 ρ) (hg : g ∈ IsAbsLtPred30 ρ) : f * g ∈ IsAbsLtPred30 ρ :=
  lt_of_le_of_lt (h_step_hyp_17388 σ ρ f g) (ENNReal.mul_lt_top hf hg)

theorem sum_mem_lem_12 (val_fld_6692 : NormStruct24) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {ι : Type} (s : Finset ι)
    (F : ι → MvPowerSeries σ ℂ) (h : ∀ i ∈ s, F i ∈ IsAbsLtPred30 ρ) : ∑ i ∈ s, F i ∈ IsAbsLtPred30 ρ := by
  refine Finset.sum_induction F (fun g => g ∈ IsAbsLtPred30 ρ) (fun a b ha hb => complex_analytic_mem_lem_4 val_fld_6692 ha hb) ?_ h
  show coeffNormSumDef_2 ρ 0 < ⊤
  rw [mvpoly_poly_supp_ne_zero_lem_2]; exact ENNReal.zero_lt_top

theorem complex_analytic_eq_of_norm_lem_2 (val_fld_6692 : NormStruct24) (h_step_hyp_7796 : HasSumCoeffNormStruct) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {f g : MvPowerSeries σ ℂ} (hf : f ∈ IsAbsLtPred30 ρ) (hg : g ∈ IsAbsLtPred30 ρ) :
    ev (f - g) y = ev f y - ev g y := by
  rw [complex_analytic_mem_lem_20, (complex_analytic_eq_of_has_sum_coeff_lem h_step_hyp_7796 hy hf (witt_subspace_iff_lem_2 val_fld_6692 (-1) hg)).2.2.1, (complex_analytic_eq_of_has_sum_coeff_lem h_step_hyp_7796 hy hg hg).2.2.2.2.2 (-1)]
  ring

theorem sum_mem_of_norm_lem_4 (val_fld_6692 : NormStruct24) (h_step_hyp_7796 : HasSumCoeffNormStruct) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries σ ℂ)
    (h : ∀ i ∈ s, F i ∈ IsAbsLtPred30 ρ) : ev (∑ i ∈ s, F i) y = ∑ i ∈ s, ev (F i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold ev polynomialRingsDef_784; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      (complex_analytic_eq_of_has_sum_coeff_lem h_step_hyp_7796 hy (h a (Finset.mem_insert_self a s))
        (sum_mem_lem_12 val_fld_6692 s F fun i hi => h i (Finset.mem_insert_of_mem hi))).2.2.1,
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem complex_analytic_eq_zero_lem_16 {σ : Type} [Fintype σ] (α : σ →₀ ℕ) :
    prodDef_94 (0 : σ → ℂ) α = if α = 0 then 1 else 0 := by
  unfold prodDef_94
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra hc; push Not at hc; exact h (Finsupp.ext fun i => by simpa using hc i)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])

theorem coeff_eq_lem_690 {σ : Type} [Fintype σ] (f : MvPowerSeries σ ℂ) :
    ev f 0 = MvPowerSeries.coeff 0 f := by
  unfold ev polynomialRingsDef_784
  rw [tsum_eq_single 0]
  · simp [complex_analytic_eq_zero_lem_16]
  · intro b hb; simp [complex_analytic_eq_zero_lem_16, hb]

theorem mvpoly_poly_supp_mem_lem_108 {σ : Type} [Fintype σ] (α : σ →₀ ℕ) (y : σ → ℂ) :
    ev (MvPowerSeries.monomial α (1 : ℂ)) y = prodDef_94 y α := by
  classical
  unfold ev polynomialRingsDef_784
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro b hb; simp [MvPowerSeries.coeff_monomial, hb]

theorem complex_analytic_eq_lem_946 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) :
    coeffNormSumDef_2 ρ (MvPowerSeries.monomial α (1 : ℂ)) = wt ρ α := by
  classical
  unfold coeffNormSumDef_2
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro b hb; simp [MvPowerSeries.coeff_monomial, hb]

theorem mvpoly_poly_cont_eq_lem_6 (h_step_hyp_57020 : PolynomialRingsStruct56) {σ : Type} [Fintype σ] {f : MvPowerSeries σ ℂ} (hf : f ∈ IsAbsExistsPred254 σ) :
    AnalyticAt ℂ (ev f) 0 :=
  (h_step_hyp_57020 σ (ev f)).mpr ⟨f, hf, EventuallyEq.rfl⟩

theorem convex_measure_le_lem_1438 {E : Type} [NormedAddCommGroup E] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 (0 : E), ‖w‖ < ε := by
  have : Tendsto (fun w : E => ‖w‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : E))
  exact this.eventually (gt_mem_nhds hε)

theorem norm_le_lem_904 {z : ℂ} {a : ℝ≥0∞} (ha : a ≠ ⊤) (h : ‖z‖ ≤ a.toReal) :
    (‖z‖₊ : ℝ≥0∞) ≤ a := by
  rw [← ENNReal.coe_toNNReal ha, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm]
  exact h

theorem core_arithmetic_ne_zero_lem_762 {σ : Type} [Fintype σ] {δ : ℝ≥0} (hδ : 0 < δ) (β : σ →₀ ℕ) :
    wt (fun _ => δ) β ≠ 0 := by
  unfold wt
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hδ.ne')

theorem coeff_norm_ne_lem {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (β : σ →₀ ℕ) : wt ρ β ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

theorem complex_analytic_lt_lem_26 {a b : ℝ≥0∞} (h : a * b < ⊤) (hb : b ≠ 0) : a < ⊤ := by
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  rw [hc, ENNReal.top_mul hb] at h
  exact lt_irrefl _ h

theorem matrix_deriv_eq_lem_4 (zmodDef_324 : DetDerivCardStruct) : TensorLiouvilleNs66.F.IsFinrankMatrixDetEventuallyPred := by
  intro M r h hh artin_galois_exists_of_submodule_matrix_lem hrk
  have h_step_hyp_5298 : ∀ x (k : ℕ) (e₁ : Fin k → Fin r) (e₂ : Fin k → Fin M),
      (matrix_linear_eq_lem_128 h x).submatrix e₁ e₂ =
        Matrix.of fun a b => fderiv ℂ h x (Pi.single (e₂ b) 1) (e₁ a) := by
    intro x k e₁ e₂; ext a b; simp [matrix_linear_eq_lem_128, LinearMap.toMatrix'_apply]
  obtain ⟨γ, h0, ha, hd, he⟩ := zmodDef_324 (Fin M) (Fin r) h hh.contDiffAt
    (fun k e₁ e₂ diff_det_eq_of_matrix_lem_6 => by
      rw [h_step_hyp_5298] at diff_det_eq_of_matrix_lem_6
      filter_upwards [artin_galois_exists_of_submodule_matrix_lem k e₁ e₂ diff_det_eq_of_matrix_lem_6] with x hx
      rw [h_step_hyp_5298]; exact hx)
    (by
      rw [Fintype.card_fin]
      have : (matrix_linear_eq_lem_128 h 0).rank =
          Module.finrank ℂ (LinearMap.range (fderiv ℂ h 0).toLinearMap) := by
        unfold Matrix.rank matrix_linear_eq_lem_128
        rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
      rw [this]; exact hrk)
  exact ⟨γ, ha, h0, hd, he⟩

def complexAnalyticDef_50 {Λ ArtinGaloisStruct252 I : Type} (v : Λ ⊕ (ArtinGaloisStruct252 ⊕ I) → ℂ) : (Λ → ℂ) × (ArtinGaloisStruct252 → ℂ) × (I → ℂ) :=
  (fun i => v (Sum.inl i), fun j => v (Sum.inr (Sum.inl j)), fun k => v (Sum.inr (Sum.inr k)))

def tendstoDef_6 {Λ ArtinGaloisStruct252 I : Type} (w : (Λ → ℂ) × (ArtinGaloisStruct252 → ℂ) × (I → ℂ)) : Λ ⊕ (ArtinGaloisStruct252 ⊕ I) → ℂ :=
  Sum.elim w.1 (Sum.elim w.2.1 w.2.2)

theorem tendsto_prop_lem_26 {Λ ArtinGaloisStruct252 I : Type} [Fintype Λ] [Fintype ArtinGaloisStruct252] [Fintype I] :
    Tendsto (tendstoDef_6 (Λ := Λ) (ArtinGaloisStruct252 := ArtinGaloisStruct252) (I := I)) (𝓝 0) (𝓝 0) :=
  tendsto_eq_lem_542 _ (fun x y => by funext k; rcases k with i | i | i <;> rfl)
    (fun c x => by funext k; rcases k with i | i | i <;> rfl)

def complexAnalyticDef_44 {ArtinGaloisStruct252 I : Type} [Fintype ArtinGaloisStruct252] [Fintype I] {n : ℕ} (α : I → Fin n) : ArtinGaloisStruct252 ⊕ I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ => 0) (fun i => (α i : ℕ)))

theorem complex_analytic_eq_lem_358 {ArtinGaloisStruct252 I : Type} [Fintype ArtinGaloisStruct252] [Fintype I] {n : ℕ} (α : I → Fin n) (k : ArtinGaloisStruct252 ⊕ I) :
    complexAnalyticDef_44 α k = Sum.elim (fun _ => 0) (fun i => (α i : ℕ)) k := rfl

def complexAnalyticDef_106 (ArtinGaloisStruct252 I : Type) [Fintype I] : Finset (ArtinGaloisStruct252 ⊕ I) := Finset.univ.map Function.Embedding.inr

theorem sum_prod_lt_lem_4 (ArtinGaloisStruct252 I : Type) [Fintype ArtinGaloisStruct252] [Fintype I] [DecidableEq I] (n : ℕ)
    (g : MvPowerSeries (ArtinGaloisStruct252 ⊕ I) ℂ) (ν : ArtinGaloisStruct252 → ℂ) (t : I → ℂ) :
    ev (polynomialRingsDef_204 (complexAnalyticDef_106 ArtinGaloisStruct252 I) n g) (Sum.elim ν t) =
      ∑ α : I → Fin n, (if ∑ i, (α i : ℕ) < n then g (complexAnalyticDef_44 α) * ∏ i, t i ^ (α i : ℕ) else 0) := by
  classical
  have h_eq_hyp_2418 : Function.Injective (complexAnalyticDef_44 (ArtinGaloisStruct252 := ArtinGaloisStruct252) (I := I) (n := n)) := by
    intro α α' h
    funext i
    have := DFunLike.congr_fun h (Sum.inr i)
    simp only [complex_analytic_eq_lem_358, Sum.elim_inr] at this
    exact Fin.ext this
  have hS : ∀ β : ArtinGaloisStruct252 ⊕ I →₀ ℕ, ∑ k ∈ complexAnalyticDef_106 ArtinGaloisStruct252 I, β k = ∑ i, β (Sum.inr i) := by
    intro β; simp [complexAnalyticDef_106, Finset.sum_map]
  unfold ev polynomialRingsDef_784
  rw [tsum_eq_sum (s := (Finset.univ.filter fun α : I → Fin n => ∑ i, (α i : ℕ) < n).image complexAnalyticDef_44)]
  · rw [Finset.sum_image (fun a _ b _ h => h_eq_hyp_2418 h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs with h
    · have h_diff_on_diff_eventually_hyp : (∑ k ∈ complexAnalyticDef_106 ArtinGaloisStruct252 I, (complexAnalyticDef_44 α) k) < n ∧ ∀ k, k ∉ complexAnalyticDef_106 ArtinGaloisStruct252 I → (complexAnalyticDef_44 α) k = 0 := by
        refine ⟨by rw [hS]; simpa [complex_analytic_eq_lem_358] using h, fun k hk => ?_⟩
        rcases k with j | i
        · rfl
        · exact absurd (by simp [complexAnalyticDef_106]) hk
      simp only [coeff_eq_lem_328, polynomialRingsDef_204]
      rw [if_pos h_diff_on_diff_eventually_hyp]
      simp [prodDef_94, Fintype.prod_sum_type, complex_analytic_eq_lem_358, smul_eq_mul]
    · rfl
  · intro β hβ
    simp only [coeff_eq_lem_328, polynomialRingsDef_204]
    split_ifs with hc
    · exfalso; apply hβ
      rw [Finset.mem_image]
      refine ⟨fun i => ⟨β (Sum.inr i), ?_⟩, ?_, ?_⟩
      · have h1 : β (Sum.inr i) ≤ ∑ k ∈ complexAnalyticDef_106 ArtinGaloisStruct252 I, β k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp [complexAnalyticDef_106])
        exact lt_of_le_of_lt h1 hc.1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hS]; exact hc.1
      · ext k; rcases k with j | i
        · rw [complex_analytic_eq_lem_358]; exact (hc.2 (Sum.inl j) (by simp [complexAnalyticDef_106])).symm
        · rfl
    · simp

theorem complex_analytic_le_lem_46 {σ : Type} [Fintype σ] (S : Finset σ) (n : ℕ) (ρ : σ → ℝ≥0)
    (f : MvPowerSeries σ ℂ) : coeffNormSumDef_2 ρ (polynomialRingsDef_204 S n f) ≤ coeffNormSumDef_2 ρ f := by
  unfold coeffNormSumDef_2
  refine ENNReal.tsum_le_tsum fun α => ?_
  gcongr
  simp only [coeff_eq_lem_328, polynomialRingsDef_204]
  split_ifs <;> simp

def complexAnalyticDef_24 {Λ X : Type} [Fintype Λ] (f : MvPowerSeries (Λ ⊕ X) ℂ) (lam : Λ → ℂ) :
    MvPowerSeries X ℂ := fun β => ev (slice f β) lam

theorem complex_analytic_prop_lem_12 (val_fld_6692 : NormStruct24) (h_step_hyp_19358 : PolynomialRingsStruct418) (h_step_hyp_7796 : HasSumCoeffNormStruct) (h_step_hyp_57020 : PolynomialRingsStruct56) (val_fld_1848 : NormStruct38) (val_fld_4436 : SumStruct94)
    (h_step_hyp_46638 : IsHasSumNormLePred) : TensorLiouvilleNs66.F.IsNormSumProdEventuallyPred := by
  intro Λ ArtinGaloisStruct252 I _ _ _ _ φ hφ n'
  classical
  have hφ' : AnalyticAt ℂ (fun v => φ (complexAnalyticDef_50 v)) 0 :=
    AnalyticAt.comp (g := φ) (f := complexAnalyticDef_50) (x := 0) hφ
      (linear_recurrence_prop_lem_114 (complexAnalyticDef_50 (Λ := Λ) (ArtinGaloisStruct252 := ArtinGaloisStruct252) (I := I)) (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨fs, matrix_eq_lem_1888, hfe⟩ := (h_step_hyp_57020 _ _).mp hφ'
  obtain ⟨ρ₀, h_le_hyp_2296, h_step_hyp_4238⟩ := complex_analytic_le_lem_12 h_step_hyp_19358 (fun _ : Unit => fs) (fun _ => matrix_eq_lem_1888)
  have hW : coeffNormSumDef_2 (fun _ => ρ₀) fs < ⊤ := h_step_hyp_4238 ρ₀ le_rfl ()
  have he : (Sum.elim (fun _ : Λ => ρ₀) (fun _ : ArtinGaloisStruct252 ⊕ I => ρ₀)) = fun _ => ρ₀ := by
    funext k; rcases k with i | i <;> rfl
  have hsum : coeffNormSumDef_2 (fun _ => ρ₀) fs =
      ∑' β : ArtinGaloisStruct252 ⊕ I →₀ ℕ, coeffNormSumDef_2 (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β := by
    have := val_fld_4436 Λ (ArtinGaloisStruct252 ⊕ I) (fun _ => ρ₀) (fun _ => ρ₀) fs
    rw [he] at this; exact this
  have polynomial_rings_eq_lem_5442 : ∀ β : ArtinGaloisStruct252 ⊕ I →₀ ℕ, coeffNormSumDef_2 (fun _ : Λ => ρ₀) (slice fs β) < ⊤ := by
    intro β
    have h1 : coeffNormSumDef_2 (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β ≤ coeffNormSumDef_2 (fun _ => ρ₀) fs := by
      rw [hsum]
      exact ENNReal.le_tsum (f := fun β => coeffNormSumDef_2 (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β) β
    exact complex_analytic_lt_lem_26 (lt_of_le_of_lt h1 hW) (core_arithmetic_ne_zero_lem_762 h_le_hyp_2296 β)
  set W₀ : ℝ := (coeffNormSumDef_2 (fun _ => ρ₀) fs).toReal with h_step_hyp_49882
  set CoreArithmeticNs966 : ℝ := ∑ α : I → Fin n', (coeffNormSumDef_2 (fun _ : Λ => ρ₀) (slice fs (complexAnalyticDef_44 (ArtinGaloisStruct252 := ArtinGaloisStruct252) α))).toReal
    with h_compact_hyp_6
  have h_le_hyp_12582 : 0 ≤ CoreArithmeticNs966 := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have h_prod_ne_zero_hyp_6 : 0 ≤ W₀ := ENNReal.toReal_nonneg
  have hq : (0 : ℝ) ≤ (ρ₀ : ℝ)⁻¹ := inv_nonneg.mpr ρ₀.2
  refine ⟨CoreArithmeticNs966 + W₀ * ((ρ₀ : ℝ)⁻¹ ^ n' + (ρ₀ : ℝ)⁻¹),
    fun α => ev (slice fs (complexAnalyticDef_44 (ArtinGaloisStruct252 := ArtinGaloisStruct252) α)),
    fun α => mvpoly_poly_cont_eq_lem_6 h_step_hyp_57020 (complex_analytic_mem_lem_138 h_le_hyp_2296 (polynomial_rings_eq_lem_5442 _)), ?_⟩
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (ArtinGaloisStruct252 → ℂ) × (I → ℂ)), φ w = ev fs (tendstoDef_6 w) :=
    tendsto_prop_lem_26.eventually hfe
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, convex_measure_le_lem_1438 (E := (Λ → ℂ) × (ArtinGaloisStruct252 → ℂ) × (I → ℂ)) (ρ₀ : ℝ)
    (by exact_mod_cast h_le_hyp_2296)] with w hw polynomial_rings_eq_of_mvpoly_poly_lem_560
  rcases w with ⟨lam, ν, t⟩
  have h_norm_lt_hyp_92 : ‖lam‖ < ρ₀ := lt_of_le_of_lt (norm_fst_le (lam, ν, t)) polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_norm_lt_hyp_24 : ‖ν‖ < ρ₀ := lt_of_le_of_lt ((norm_fst_le (ν, t)).trans (norm_snd_le (lam, ν, t))) polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_eq_hyp_1834 : ‖t‖ < ρ₀ := lt_of_le_of_lt ((norm_snd_le (ν, t)).trans (norm_snd_le (lam, ν, t))) polynomial_rings_eq_of_mvpoly_poly_lem_560
  have val_fld_4140 : ∀ i, ‖lam i‖ ≤ (ρ₀ : ℝ) := fun i => (norm_le_pi_norm lam i).trans h_norm_lt_hyp_92.le
  have hx : ∀ k, ‖Sum.elim ν t k‖ ≤ (ρ₀ : ℝ) := by
    intro k; rcases k with j | i
    · exact (norm_le_pi_norm ν j).trans h_norm_lt_hyp_24.le
    · exact (norm_le_pi_norm t i).trans h_eq_hyp_1834.le
  have hcb : ∀ α : I → Fin n', ‖ev (slice fs (complexAnalyticDef_44 (ArtinGaloisStruct252 := ArtinGaloisStruct252) α)) lam‖ ≤ CoreArithmeticNs966 := by
    intro α
    refine ((complex_analytic_eq_of_has_sum_coeff_lem h_step_hyp_7796 (ρ := fun _ => ρ₀) val_fld_4140 (polynomial_rings_eq_lem_5442 (complexAnalyticDef_44 α)) (polynomial_rings_eq_lem_5442 (complexAnalyticDef_44 α))).2.1).trans ?_
    exact Finset.single_le_sum (f := fun α : I → Fin n' =>
      (coeffNormSumDef_2 (fun _ : Λ => ρ₀) (slice fs (complexAnalyticDef_44 (ArtinGaloisStruct252 := ArtinGaloisStruct252) α))).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ α)
  refine ⟨fun α => (hcb α).trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  set g : MvPowerSeries (ArtinGaloisStruct252 ⊕ I) ℂ := complexAnalyticDef_24 fs lam with hg
  have h_step_hyp_3412 : coeffNormSumDef_2 (fun _ => ρ₀) g ≤ coeffNormSumDef_2 (fun _ => ρ₀) fs := by
    rw [hsum]
    unfold coeffNormSumDef_2
    refine ENNReal.tsum_le_tsum fun β => ?_
    gcongr
    exact norm_le_lem_904 (polynomial_rings_eq_lem_5442 β).ne
      (complex_analytic_eq_of_has_sum_coeff_lem h_step_hyp_7796 (ρ := fun _ => ρ₀) val_fld_4140 (polynomial_rings_eq_lem_5442 β) (polynomial_rings_eq_lem_5442 β)).2.1
  have h_supp_eq_hyp_60 : coeffNormSumDef_2 (fun _ => ρ₀) g < ⊤ := lt_of_le_of_lt h_step_hyp_3412 hW
  have h_step_hyp_33326 : coeffNormSumDef_2 (Sum.elim (fun _ : Λ => ρ₀) (fun _ : ArtinGaloisStruct252 ⊕ I => ρ₀)) fs < ⊤ := by
    rw [he]; exact hW
  have h_step_hyp_46900 : ev g (Sum.elim ν t) = ev fs (tendstoDef_6 (lam, ν, t)) :=
    (h_step_hyp_46638.1 Λ (ArtinGaloisStruct252 ⊕ I) (fun _ => ρ₀) (fun _ => ρ₀) fs h_step_hyp_33326 lam (Sum.elim ν t) val_fld_4140 hx).tsum_eq
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : polynomialRingsDef_204 (complexAnalyticDef_106 ArtinGaloisStruct252 I) n' g ∈ IsAbsLtPred30 (fun _ => ρ₀) :=
    lt_of_le_of_lt (complex_analytic_le_lem_46 _ _ _ _) h_supp_eq_hyp_60
  have hsub := complex_analytic_eq_of_norm_lem_2 val_fld_6692 h_step_hyp_7796 hx (show g ∈ IsAbsLtPred30 (fun _ => ρ₀) from h_supp_eq_hyp_60) polynomial_rings_le_of_mvpoly_poly_lem_152
  have combinatorics_graph_ne_zero_lem_98 := sum_prod_lt_lem_4 ArtinGaloisStruct252 I n' g ν t
  have hB := val_fld_1848 (ArtinGaloisStruct252 ⊕ I) (complexAnalyticDef_106 ArtinGaloisStruct252 I) ρ₀ ‖t‖₊ ‖ν‖₊ n' g (Sum.elim ν t) h_le_hyp_2296
    (by exact_mod_cast h_eq_hyp_1834.le) (by exact_mod_cast h_norm_lt_hyp_24.le) h_supp_eq_hyp_60
    (fun k hk => by
      rcases k with j | i
      · exact absurd hk (by simp [complexAnalyticDef_106])
      · simpa using norm_le_pi_norm t i)
    (fun k hk => by
      rcases k with j | i
      · simpa using norm_le_pi_norm ν j
      · exact absurd (by simp [complexAnalyticDef_106]) hk)
  have key : φ (lam, ν, t) - ∑ α : I → Fin n', (if ∑ i, (α i : ℕ) < n' then
      ev (slice fs (complexAnalyticDef_44 (ArtinGaloisStruct252 := ArtinGaloisStruct252) α)) lam * ∏ i, t i ^ (α i : ℕ) else 0) =
      ev (g - polynomialRingsDef_204 (complexAnalyticDef_106 ArtinGaloisStruct252 I) n' g) (Sum.elim ν t) := by
    rw [hsub, combinatorics_graph_ne_zero_lem_98, h_step_hyp_46900, ← hw]; rfl
  simp only
  rw [key]
  refine hB.trans ?_
  have h_nat_deg_le_hyp_114 : (coeffNormSumDef_2 (fun _ => ρ₀) g).toReal ≤ W₀ := ENNReal.toReal_mono hW.ne h_step_hyp_3412
  have hr1 : (0 : ℝ) ≤ ‖t‖ := norm_nonneg _
  have norm_le_lem_480 : (0 : ℝ) ≤ ‖ν‖ := norm_nonneg _
  have hpos : 0 ≤ ((‖t‖₊ : ℝ) / ρ₀) ^ n' + (‖ν‖₊ : ℝ) / ρ₀ := by positivity
  refine (mul_le_mul_of_nonneg_right h_nat_deg_le_hyp_114 hpos).trans ?_
  rw [coe_nnnorm, coe_nnnorm, div_eq_mul_inv, div_eq_mul_inv, mul_pow]
  nlinarith [mul_nonneg h_prod_ne_zero_hyp_6 (mul_nonneg (pow_nonneg hq n') norm_le_lem_480),
    mul_nonneg h_prod_ne_zero_hyp_6 (mul_nonneg hq (pow_nonneg hr1 n')),
    mul_nonneg h_le_hyp_12582 (add_nonneg (pow_nonneg hr1 n') norm_le_lem_480),
    mul_nonneg h_prod_ne_zero_hyp_6 (mul_nonneg (pow_nonneg hq n') (pow_nonneg hr1 n')),
    mul_nonneg h_prod_ne_zero_hyp_6 (mul_nonneg hq norm_le_lem_480)]

def complexAnalyticDef_76 {Y : Type} (u : ℂ) : Option Y → ℂ := fun o => o.elim u fun _ => 0

def complexAnalyticDef_132 {Y : Type} (k : Unit →₀ ℕ) : Option Y →₀ ℕ := Finsupp.single none (k ())

def injDef_70 {Y : Type} (P : MvPowerSeries (Option Y) ℂ) : MvPowerSeries Unit ℂ :=
  fun k => P (complexAnalyticDef_132 k)

theorem inj_eq_lem_86 {Y : Type} : Function.Injective (complexAnalyticDef_132 (Y := Y)) := by
  intro k k' h
  have h1 : k () = k' () := by simpa [complexAnalyticDef_132] using DFunLike.congr_fun h none
  exact Finsupp.ext fun u => by cases u; exact h1

theorem complex_analytic_prop_lem_46 {Y : Type} [Fintype Y] (u : ℂ) (k : Unit →₀ ℕ) :
    prodDef_94 (complexAnalyticDef_76 (Y := Y) u) (complexAnalyticDef_132 k) = u ^ (k ()) := by
  simp [prodDef_94, Fintype.prod_option, complexAnalyticDef_76, complexAnalyticDef_132, Finsupp.single_apply]

theorem complex_analytic_eq_lem_964 (v : Unit → ℂ) (k : Unit →₀ ℕ) : prodDef_94 v k = v () ^ (k ()) := by
  simp [prodDef_94]

theorem artin_galois_mem_lem_1220 {Y : Type} [Fintype Y] (P : MvPowerSeries (Option Y) ℂ) (u : ℂ) :
    ev P (complexAnalyticDef_76 u) = ev (injDef_70 P) (fun _ => u) := by
  unfold ev polynomialRingsDef_784
  rw [← (inj_eq_lem_86 (Y := Y)).tsum_eq (f := fun α => MvPowerSeries.coeff α P • prodDef_94 (complexAnalyticDef_76 u) α)]
  · refine tsum_congr fun k => ?_
    simp only [coeff_eq_lem_328, injDef_70, complex_analytic_prop_lem_46, complex_analytic_eq_lem_964]
  · intro α hα
    rw [Function.mem_support] at hα
    have hx : prodDef_94 (complexAnalyticDef_76 u) α ≠ 0 := fun h => hα (by simp only [h, smul_zero])
    have hz : ∀ y, α (some y) = 0 := by
      intro y; by_contra hy
      apply hx; unfold prodDef_94
      exact Finset.prod_eq_zero (Finset.mem_univ (some y)) (by simp [complexAnalyticDef_76, zero_pow hy])
    refine ⟨Finsupp.single () (α none), ?_⟩
    ext o; rcases o with _ | y
    · simp [complexAnalyticDef_132]
    · simp [complexAnalyticDef_132, hz y]

theorem complex_analytic_eq_lem_230 {Y : Type} [Fintype Y] (ρ : ℝ≥0) (k : Unit →₀ ℕ) :
    wt (fun _ : Option Y => ρ) (complexAnalyticDef_132 k) = wt (fun _ => ρ) k := by
  simp [wt, Fintype.prod_option, complexAnalyticDef_132, Finsupp.single_apply]

theorem complex_analytic_le_lem_52 {Y : Type} [Fintype Y] (ρ : ℝ≥0) (P : MvPowerSeries (Option Y) ℂ) :
    coeffNormSumDef_2 (fun _ => ρ) (injDef_70 P) ≤ coeffNormSumDef_2 (fun _ => ρ) P := by
  unfold coeffNormSumDef_2
  have := ENNReal.tsum_comp_le_tsum_of_injective (inj_eq_lem_86 (Y := Y))
    (fun α => (‖MvPowerSeries.coeff α P‖₊ : ℝ≥0∞) * wt (fun _ => ρ) α)
  simp only [complex_analytic_eq_lem_230] at this
  exact this

theorem coeff_ne_zero_of_analytic_order_lem (h_step_hyp_17388 : PolynomialRingsStruct182) (h_step_hyp_19358 : PolynomialRingsStruct418) (h_step_hyp_7796 : HasSumCoeffNormStruct) (h_step_hyp_57020 : PolynomialRingsStruct56) (h_step_hyp_19848 : IsPolynomialRingsMemPred2)
    {Y : Type} [Fintype Y] (P : (Option Y → ℂ) → ℂ) (μ : ℕ) (Ps : MvPowerSeries (Option Y) ℂ)
    (hPs : Ps ∈ IsAbsExistsPred254 (Option Y)) (hPe : P =ᶠ[𝓝 0] ev Ps) (hP : AnalyticAt ℂ P 0)
    (h_step_hyp_30152 : analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞)) :
    (∀ k < μ, MvPowerSeries.coeff (Finsupp.single none k) Ps = 0) ∧
      MvPowerSeries.coeff (Finsupp.single none μ) Ps ≠ 0 := by
  classical
  have matrixLinearDef_1242 : Tendsto (complexAnalyticDef_76 (Y := Y)) (𝓝 0) (𝓝 0) :=
    tendsto_eq_lem_542 _ (fun x y => by funext o; rcases o with _ | y <;> simp [complexAnalyticDef_76])
      (fun c x => by funext o; rcases o with _ | y <;> simp [complexAnalyticDef_76])
  have h_val_hyp_196 : AnalyticAt ℂ (fun u : ℂ => P (complexAnalyticDef_76 u)) 0 :=
    AnalyticAt.comp (g := P) (f := complexAnalyticDef_76) (x := 0)
      (by have h0 : complexAnalyticDef_76 (Y := Y) 0 = 0 := (by funext o; rcases o with _ | y <;> rfl)
          rw [h0]; exact hP)
      (linear_recurrence_prop_lem_114 _ (fun x y => by funext o; rcases o with _ | y <;> simp [complexAnalyticDef_76])
        (fun c x => by funext o; rcases o with _ | y <;> simp [complexAnalyticDef_76]) 0)
  obtain ⟨g, hg, hg0, IsSumExistsPred28⟩ := (h_val_hyp_196.analyticOrderAt_eq_natCast).mp h_step_hyp_30152
  have hunit : Tendsto (fun v : Unit → ℂ => v ()) (𝓝 0) (𝓝 0) :=
    tendsto_eq_lem_542 _ (fun _ _ => rfl) (fun _ _ => rfl)
  have hG : AnalyticAt ℂ (fun v : Unit → ℂ => g (v ())) 0 :=
    AnalyticAt.comp (g := g) (f := fun v : Unit → ℂ => v ()) (x := 0) hg
      (linear_recurrence_prop_lem_114 _ (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨gt, hgt, h_step_hyp_61126⟩ := (h_step_hyp_57020 Unit _).mp hG
  obtain ⟨ρ₁, h_le_hyp_12318, h_step_hyp_2922⟩ := complex_analytic_le_lem_12 h_step_hyp_19358 (fun _ : Unit => gt) (fun _ => hgt)
  have h_mem_hyp_2942 : gt ∈ IsAbsLtPred30 (fun _ : Unit => ρ₁) := h_step_hyp_2922 ρ₁ le_rfl ()
  set h_step_hyp_54470 : MvPowerSeries Unit ℂ := MvPowerSeries.monomial (Finsupp.single () μ) (1 : ℂ) with h_step_hyp_26674
  have hXB : h_step_hyp_54470 ∈ IsAbsLtPred30 (fun _ : Unit => ρ₁) := by
    show coeffNormSumDef_2 _ h_step_hyp_54470 < ⊤
    rw [h_step_hyp_26674, complex_analytic_eq_lem_946]; exact lt_top_iff_ne_top.mpr (coeff_norm_ne_lem _ _)
  have h_prod_mem_hyp_8 := complex_analytic_mem_lem_2 h_step_hyp_17388 hXB h_mem_hyp_2942
  have hq : injDef_70 Ps ∈ IsAbsExistsPred254 Unit := by
    obtain ⟨ρ₂, h_le_hyp_13762, h_step_hyp_19592⟩ := complex_analytic_le_lem_12 h_step_hyp_19358 (fun _ : Unit => Ps) (fun _ => hPs)
    exact complex_analytic_mem_lem_138 h_le_hyp_13762 (lt_of_le_of_lt (complex_analytic_le_lem_52 ρ₂ Ps) (h_step_hyp_19592 ρ₂ le_rfl ()))
  have heq : injDef_70 Ps = h_step_hyp_54470 * gt := by
    refine h_step_hyp_19848 _ hq _ (complex_analytic_mem_lem_138 h_le_hyp_12318 h_prod_mem_hyp_8) ?_
    have h1 : ∀ᶠ v in 𝓝 (0 : Unit → ℂ), P (complexAnalyticDef_76 (v ())) = ev Ps (complexAnalyticDef_76 (v ())) :=
      (matrixLinearDef_1242.comp hunit).eventually hPe
    have h2 : ∀ᶠ v in 𝓝 (0 : Unit → ℂ), P (complexAnalyticDef_76 (v ())) = (v () - 0) ^ μ • g (v ()) :=
      hunit.eventually IsSumExistsPred28
    filter_upwards [h1, h2, h_step_hyp_61126, convex_measure_le_lem_1438 (E := Unit → ℂ) (ρ₁ : ℝ) (by exact_mod_cast h_le_hyp_12318)]
      with v hv1 matrix_linear_eq_lem_4296 h_log_le_hyp_782 h_val_hyp_28
    have h_eq_hyp_9068 : (fun _ : Unit => v ()) = v := by funext u; cases u; rfl
    have hy : ∀ i, ‖v i‖ ≤ ((fun _ : Unit => ρ₁) i : ℝ) := fun i => (norm_le_pi_norm v i).trans h_val_hyp_28.le
    rw [(complex_analytic_eq_of_has_sum_coeff_lem h_step_hyp_7796 hy hXB h_mem_hyp_2942).2.2.2.1, h_step_hyp_26674, mvpoly_poly_supp_mem_lem_108, complex_analytic_eq_lem_964, ← h_eq_hyp_9068, ← artin_galois_mem_lem_1220, ← hv1, matrix_linear_eq_lem_4296]
    simp only [sub_zero, smul_eq_mul, Finsupp.single_eq_same]
    rw [h_eq_hyp_9068, ← h_log_le_hyp_782]
  have hc : ∀ k, MvPowerSeries.coeff (Finsupp.single none k) Ps =
      MvPowerSeries.coeff (Finsupp.single () k) (h_step_hyp_54470 * gt) := by
    intro k; rw [← heq]
    show Ps (Finsupp.single none k) = Ps (complexAnalyticDef_132 (Finsupp.single () k))
    simp [complexAnalyticDef_132]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hc, h_step_hyp_26674, MvPowerSeries.coeff_monomial_mul, if_neg]
    rw [Finsupp.single_le_iff]; simpa using hk
  · rw [hc, h_step_hyp_26674, MvPowerSeries.coeff_monomial_mul, if_pos le_rfl, tsub_self, one_mul,
      ← coeff_eq_lem_690, ← h_step_hyp_61126.self_of_nhds]
    exact hg0

def complexAnalyticDef_20 {Y : Type} [Fintype Y] (γ : Y →₀ ℕ) (i : ℕ) : Option Y →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun o => o.elim i fun y => γ y)

theorem complex_analytic_eq_lem_346 {Y : Type} [Fintype Y] (γ : Y →₀ ℕ) (i : ℕ) (o : Option Y) :
    complexAnalyticDef_20 γ i o = o.elim i fun y => γ y := rfl

def injDef_106 {Y : Type} [Fintype Y] (R : MvPowerSeries (Option Y) ℂ) (i : ℕ) : MvPowerSeries Y ℂ :=
  fun γ => R (complexAnalyticDef_20 γ i)

theorem complex_analytic_eq_of_inj_lem_4 {Y : Type} [Fintype Y] (i : ℕ) : Function.Injective fun γ : Y →₀ ℕ => complexAnalyticDef_20 γ i := by
  intro γ γ' h
  exact Finsupp.ext fun y => by simpa [complex_analytic_eq_lem_346] using DFunLike.congr_fun h (some y)

theorem complex_analytic_eq_lem_1008 {Y : Type} [Fintype Y] (ρ : ℝ≥0) (γ : Y →₀ ℕ) (i : ℕ) :
    wt (fun _ : Option Y => ρ) (complexAnalyticDef_20 γ i) = (ρ : ℝ≥0∞) ^ i * wt (fun _ => ρ) γ := by
  simp [wt, Fintype.prod_option, complex_analytic_eq_lem_346]

theorem complex_analytic_eq_lem_394 {Y : Type} [Fintype Y] (w : Option Y → ℂ) (γ : Y →₀ ℕ) (i : ℕ) :
    prodDef_94 w (complexAnalyticDef_20 γ i) = w none ^ i * prodDef_94 (fun y => w (some y)) γ := by
  simp [prodDef_94, Fintype.prod_option, complex_analytic_eq_lem_346]

theorem complex_analytic_mem_lem_162 {Y : Type} [Fintype Y] {ρ : ℝ≥0} (hρ : 0 < ρ) (R : MvPowerSeries (Option Y) ℂ)
    (hR : R ∈ IsAbsLtPred30 (fun _ => ρ)) (i : ℕ) : injDef_106 R i ∈ IsAbsLtPred30 (fun _ => ρ) := by
  have h1 : (ρ : ℝ≥0∞) ^ i * coeffNormSumDef_2 (fun _ => ρ) (injDef_106 R i) ≤ coeffNormSumDef_2 (fun _ => ρ) R := by
    unfold coeffNormSumDef_2
    rw [← ENNReal.tsum_mul_left]
    have := ENNReal.tsum_comp_le_tsum_of_injective (complex_analytic_eq_of_inj_lem_4 (Y := Y) i)
      (fun α => (‖MvPowerSeries.coeff α R‖₊ : ℝ≥0∞) * wt (fun _ => ρ) α)
    simp only [complex_analytic_eq_lem_1008] at this
    refine le_trans (le_of_eq (tsum_congr fun γ => ?_)) this
    simp only [coeff_eq_lem_328, injDef_106]; ring
  have h2 : coeffNormSumDef_2 (fun _ => ρ) (injDef_106 R i) * (ρ : ℝ≥0∞) ^ i < ⊤ := by
    rw [mul_comm]; exact lt_of_le_of_lt h1 hR
  exact complex_analytic_lt_lem_26 h2 (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hρ.ne'))

theorem complex_analytic_eq_of_has_sum_coeff_lem_2 {Y : Type} [Fintype Y] (μ : ℕ) (R : MvPowerSeries (Option Y) ℂ)
    (hR : ∀ α : Option Y →₀ ℕ, μ ≤ α none → MvPowerSeries.coeff α R = 0) (w : Option Y → ℂ)
    (hs : ∀ i : Fin μ, HasSum (fun γ => MvPowerSeries.coeff γ (injDef_106 R i) • prodDef_94 (fun y => w (some y)) γ)
      (ev (injDef_106 R i) (fun y => w (some y)))) :
    ev R w = ∑ i : Fin μ, ev (injDef_106 R i) (fun y => w (some y)) * w none ^ (i : ℕ) := by
  classical
  let F : Fin μ → (Option Y →₀ ℕ) → ℂ := fun i α =>
    if α none = (i : ℕ) then MvPowerSeries.coeff α R • prodDef_94 w α else 0
  have hF : ∀ i : Fin μ, HasSum (F i) (ev (injDef_106 R i) (fun y => w (some y)) * w none ^ (i : ℕ)) := by
    intro i
    rw [← (complex_analytic_eq_of_inj_lem_4 (Y := Y) i).hasSum_iff]
    · have h_eq_hyp_9734 : (F i ∘ fun γ => complexAnalyticDef_20 γ i) = fun γ =>
          (MvPowerSeries.coeff γ (injDef_106 R i) • prodDef_94 (fun y => w (some y)) γ) * w none ^ (i : ℕ) := by
        funext γ
        simp only [F, Function.comp_apply, complex_analytic_eq_lem_346, Option.elim_none, if_true, coeff_eq_lem_328, injDef_106,
          complex_analytic_eq_lem_394, smul_eq_mul]
        ring
      rw [h_eq_hyp_9734]; exact (hs i).mul_right _
    · intro α hα
      simp only [F]
      split_ifs with h
      · exact absurd ⟨Finsupp.equivFunOnFinite.symm (fun y => α (some y)),
          Finsupp.ext fun o => by rcases o with _ | y <;> simp [complex_analytic_eq_lem_346, h]⟩ hα
      · rfl
  have core_arithmetic_eq_lem_7230 := hasSum_sum (s := Finset.univ) fun i _ => hF i
  unfold ev polynomialRingsDef_784 at *
  rw [← core_arithmetic_eq_lem_7230.tsum_eq]
  refine tsum_congr fun α => ?_
  by_cases hα : α none < μ
  · rw [Finset.sum_eq_single ⟨α none, hα⟩]
    · simp [F]
    · intro j _ hj
      simp only [F]
      rw [if_neg]
      intro h; apply hj; exact Fin.ext h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hR α (not_lt.mp hα), zero_smul]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    simp only [F]
    rw [if_neg]
    intro h; exact hα (h ▸ j.isLt)

theorem complex_analytic_prop_lem_4 (val_fld_6692 : NormStruct24) (h_step_hyp_17388 : PolynomialRingsStruct182) (h_step_hyp_19358 : PolynomialRingsStruct418) (h_step_hyp_7796 : HasSumCoeffNormStruct) (h_step_hyp_57020 : PolynomialRingsStruct56) (h_step_hyp_19848 : IsPolynomialRingsMemPred2)
    (h_step_hyp_46356 : CoeffStruct2) : TensorLiouvilleNs66.F.AnalyticOrderSumStruct := by
  intro Y _ P μ hP h_step_hyp_30152 f hf
  classical
  obtain ⟨Ps, hPs, hPe⟩ := (h_step_hyp_57020 _ P).mp hP
  obtain ⟨fs, matrix_eq_lem_1888, hfe⟩ := (h_step_hyp_57020 _ f).mp hf
  obtain ⟨hk, hμ⟩ := coeff_ne_zero_of_analytic_order_lem h_step_hyp_17388 h_step_hyp_19358 h_step_hyp_7796 h_step_hyp_57020 h_step_hyp_19848 P μ Ps hPs hPe hP h_step_hyp_30152
  obtain ⟨h, hh, hR⟩ := h_step_hyp_46356 Y Ps μ hPs hk hμ fs matrix_eq_lem_1888
  obtain ⟨ρ, hρ, h_step_hyp_4238⟩ := complex_analytic_le_lem_12 h_step_hyp_19358 ![Ps, fs, h]
    (fun i => by fin_cases i <;> simpa using ‹_›)
  have h_le_hyp_15198 : Ps ∈ IsAbsLtPred30 (fun _ => ρ) := by show coeffNormSumDef_2 _ _ < ⊤; simpa using h_step_hyp_4238 ρ le_rfl 0
  have hfB : fs ∈ IsAbsLtPred30 (fun _ => ρ) := by show coeffNormSumDef_2 _ _ < ⊤; simpa using h_step_hyp_4238 ρ le_rfl 1
  have h_eq_hyp_6446 : h ∈ IsAbsLtPred30 (fun _ => ρ) := by show coeffNormSumDef_2 _ _ < ⊤; simpa using h_step_hyp_4238 ρ le_rfl 2
  set R := fs - h * Ps with h_eq_hyp_7114
  have h_mem_hyp_10 : h * Ps ∈ IsAbsLtPred30 (fun _ => ρ) := complex_analytic_mem_lem_2 h_step_hyp_17388 h_eq_hyp_6446 h_le_hyp_15198
  have h_le_hyp_8554 : R ∈ IsAbsLtPred30 (fun _ => ρ) := convex_measure_iff_lem_6 val_fld_6692 hfB h_mem_hyp_10
  refine ⟨ev h, fun i => ev (injDef_106 R i), mvpoly_poly_cont_eq_lem_6 h_step_hyp_57020 hh,
    fun i => mvpoly_poly_cont_eq_lem_6 h_step_hyp_57020 (complex_analytic_mem_lem_138 hρ (complex_analytic_mem_lem_162 hρ R h_le_hyp_8554 i)), ?_⟩
  filter_upwards [hPe, hfe, convex_measure_le_lem_1438 (E := Option Y → ℂ) (ρ : ℝ) (by exact_mod_cast hρ)]
    with w hw1 core_arithmetic_exists_lem_718 h_le_hyp_7358
  have hy : ∀ o, ‖w o‖ ≤ ((fun _ : Option Y => ρ) o : ℝ) := fun o => (norm_le_pi_norm w o).trans h_le_hyp_7358.le
  have hy' : ∀ y, ‖w (some y)‖ ≤ ((fun _ : Y => ρ) y : ℝ) := fun y => hy (some y)
  have h_exists_hyp_268 := complex_analytic_eq_of_has_sum_coeff_lem_2 μ R hR w
    (fun i => (complex_analytic_eq_of_has_sum_coeff_lem h_step_hyp_7796 hy' (complex_analytic_mem_lem_162 hρ R h_le_hyp_8554 i) (complex_analytic_mem_lem_162 hρ R h_le_hyp_8554 i)).1)
  have h_step_hyp_1466 : fs = R + h * Ps := (sub_add_cancel fs (h * Ps)).symm
  rw [core_arithmetic_exists_lem_718, h_step_hyp_1466, (complex_analytic_eq_of_has_sum_coeff_lem h_step_hyp_7796 hy h_le_hyp_8554 h_mem_hyp_10).2.2.1, (complex_analytic_eq_of_has_sum_coeff_lem h_step_hyp_7796 hy h_eq_hyp_6446 h_le_hyp_15198).2.2.2.1, h_exists_hyp_268, hw1]
  ring

theorem complex_analytic_eq_lem_922 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : F → ℂ} (hg : AnalyticAt ℂ g 0) (L : E → F)
    (matrix_linear_le_lem_250 : ∀ x y, L (x + y) = L x + L y) (supp_deg_mem_lem : ∀ (c : ℂ) x, L (c • x) = c • L x) :
    AnalyticAt ℂ (fun x => g (L x)) 0 := by
  have h0 : L 0 = 0 := by simpa using supp_deg_mem_lem 0 0
  exact AnalyticAt.comp (g := g) (f := L) (x := 0) (by rw [h0]; exact hg) (linear_recurrence_prop_lem_114 L matrix_linear_le_lem_250 supp_deg_mem_lem 0)

theorem complex_analytic_lt_lem_30 (val_fld_4436 : SumStruct94) {Λ X : Type} [Fintype Λ] [Fintype X] {δ : ℝ≥0} (hδ : 0 < δ)
    (f : MvPowerSeries (Λ ⊕ X) ℂ) (hf : coeffNormSumDef_2 (fun _ => δ) f < ⊤) (β : X →₀ ℕ) :
    coeffNormSumDef_2 (fun _ => δ) (slice f β) < ⊤ := by
  have he : (Sum.elim (fun _ : Λ => δ) (fun _ : X => δ)) = fun _ => δ := by
    funext k; rcases k with i | i <;> rfl
  have hs := val_fld_4436 Λ X (fun _ => δ) (fun _ => δ) f
  rw [he] at hs
  have h1 : coeffNormSumDef_2 (fun _ : Λ => δ) (slice f β) * wt (fun _ => δ) β ≤ coeffNormSumDef_2 (fun _ => δ) f := by
    rw [hs]
    exact ENNReal.le_tsum (f := fun β => coeffNormSumDef_2 (fun _ : Λ => δ) (slice f β) * wt (fun _ => δ) β) β
  exact complex_analytic_lt_lem_26 (lt_of_le_of_lt h1 hf) (core_arithmetic_ne_zero_lem_762 hδ β)

theorem matrix_linear_eq_lem_1562 {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (a : Λ) :
    polynomialRingsDef_500 γ β (Sum.inl a) = γ a := by
  simp [polynomialRingsDef_500, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply]

theorem matrix_linear_eq_lem_13632 {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (x : X) :
    polynomialRingsDef_500 γ β (Sum.inr x) = β x := by
  simp [polynomialRingsDef_500, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply]

theorem complex_analytic_eq_lem_434 {A B : Type} (β : A ⊕ B →₀ ℕ) (a : A) :
    (Finsupp.sumFinsuppEquivProdFinsupp β).1 a = β (Sum.inl a) := by
  simp [Finsupp.sumFinsuppEquivProdFinsupp_apply, Finsupp.comapDomain_apply]

theorem complex_analytic_eq_lem_816 {A B : Type} (β : A ⊕ B →₀ ℕ) (b : B) :
    (Finsupp.sumFinsuppEquivProdFinsupp β).2 b = β (Sum.inr b) := by
  simp [Finsupp.sumFinsuppEquivProdFinsupp_apply, Finsupp.comapDomain_apply]

theorem complex_analytic_eq_lem_874 {Y R ArtinGaloisStruct252 : Type} (γ : Y ⊕ (R ⊕ ArtinGaloisStruct252) →₀ ℕ) (j : ArtinGaloisStruct252) :
    polynomialRingsDef_82 γ j = γ (Sum.inr (Sum.inr j)) := by
  simp only [polynomialRingsDef_82, complex_analytic_eq_lem_816]

open Classical in
theorem complex_analytic_prop_lem_2 {Λ X : Type} (a : MvPowerSeries Λ ℂ) (β : X →₀ ℕ) :
    slice (coeffDef_74 (X := X) a) β = if β = 0 then a else 0 := by
  classical
  funext γ
  simp only [slice, coeffDef_74, polynomialRingsDef_500, coeff_eq_lem_328, Equiv.apply_symm_apply]
  split_ifs <;> rfl

theorem complex_analytic_eq_lem_566 (val_fld_4436 : SumStruct94) {Λ X : Type} [Fintype Λ] [Fintype X] (δ : ℝ≥0)
    (a : MvPowerSeries Λ ℂ) : coeffNormSumDef_2 (fun _ => δ) (coeffDef_74 (X := X) a) = coeffNormSumDef_2 (fun _ => δ) a := by
  classical
  have he : (Sum.elim (fun _ : Λ => δ) (fun _ : X => δ)) = fun _ => δ := by
    funext k; rcases k with i | i <;> rfl
  have hs := val_fld_4436 Λ X (fun _ => δ) (fun _ => δ) (coeffDef_74 (X := X) a)
  rw [he] at hs
  rw [hs, tsum_eq_single 0]
  · simp [complex_analytic_prop_lem_2, wt]
  · intro b hb; simp [complex_analytic_prop_lem_2, hb, mvpoly_poly_supp_ne_zero_lem_2]

theorem complex_analytic_eq_lem_322 {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) : TensorLiouvilleNs66.F.mono v α = prodDef_94 v α := by
  unfold TensorLiouvilleNs66.F.mono prodDef_94
  rw [Finsupp.prod_fintype]
  intro i; simp

theorem prod_eq_lem_410 {I ArtinGaloisStruct252 : Type} [Fintype I] [Fintype ArtinGaloisStruct252] (t : I → ℂ) (ν : ArtinGaloisStruct252 → ℂ)
    (β : I ⊕ ArtinGaloisStruct252 →₀ ℕ) :
    prodDef_94 (Sum.elim t ν) β = TensorLiouvilleNs66.F.mono t (Finsupp.sumFinsuppEquivProdFinsupp β).1 *
      TensorLiouvilleNs66.F.mono ν (Finsupp.sumFinsuppEquivProdFinsupp β).2 := by
  rw [complex_analytic_eq_lem_322, complex_analytic_eq_lem_322]
  simp only [prodDef_94, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, complex_analytic_eq_lem_434, complex_analytic_eq_lem_816]

theorem complex_analytic_prop_lem_58 {Λ X : Type} [Fintype Λ] [Fintype X] (β : X →₀ ℕ) (l : Λ → ℂ) (x : X → ℂ) :
    ev (polynomialRingsDef_100 (Λ := Λ) β) (Sum.elim l x) = prodDef_94 x β := by
  unfold polynomialRingsDef_100
  rw [mvpoly_poly_supp_mem_lem_108]
  simp [prodDef_94, Fintype.prod_sum_type, matrix_linear_eq_lem_1562, matrix_linear_eq_lem_13632]

theorem complex_analytic_eq_lem_986 {Λ X : Type} [Fintype Λ] [Fintype X] (δ : ℝ≥0) (β : X →₀ ℕ) :
    coeffNormSumDef_2 (fun _ => δ) (polynomialRingsDef_100 (Λ := Λ) β) < ⊤ := by
  unfold polynomialRingsDef_100
  rw [complex_analytic_eq_lem_946]; exact lt_top_iff_ne_top.mpr (coeff_norm_ne_lem _ _)

theorem complex_analytic_eq_lem_720 {σ τ : Type} (e : σ ≃ τ) (α : σ →₀ ℕ) :
    Finsupp.equivMapDomain e.symm (Finsupp.equivMapDomain e α) = α := by
  ext s; simp [Finsupp.equivMapDomain_apply]

theorem complex_analytic_eq_lem_758 {σ τ : Type} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (δ : ℝ≥0) (α : σ →₀ ℕ) :
    wt (fun _ => δ) (Finsupp.equivMapDomain e α) = wt (fun _ => δ) α := by
  unfold wt
  simp only [Finsupp.equivMapDomain_apply]
  exact Equiv.prod_comp e.symm (fun s => (δ : ℝ≥0∞) ^ α s)

theorem complex_analytic_eq_lem_340 {σ τ : Type} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (δ : ℝ≥0)
    (f : MvPowerSeries σ ℂ) : coeffNormSumDef_2 (fun _ => δ) (coeffDef_82 e f) = coeffNormSumDef_2 (fun _ => δ) f := by
  unfold coeffNormSumDef_2
  rw [← (Finsupp.domCongr e).toEquiv.tsum_eq]
  refine tsum_congr fun α => ?_
  have h1 : (Finsupp.domCongr e).toEquiv α = Finsupp.equivMapDomain e α := rfl
  rw [h1, complex_analytic_eq_lem_758]
  simp only [coeff_eq_lem_328, coeffDef_82, complex_analytic_eq_lem_720]

def complexAnalyticDef_80 (Λ I R ArtinGaloisStruct252 : Type) : (Λ ⊕ I) ⊕ (R ⊕ ArtinGaloisStruct252) ≃ (Λ ⊕ R) ⊕ (I ⊕ ArtinGaloisStruct252) where
  toFun := Sum.elim (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun i => Sum.inr (Sum.inl i)))
    (Sum.elim (fun k => Sum.inl (Sum.inr k)) (fun j => Sum.inr (Sum.inr j)))
  invFun := Sum.elim (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun k => Sum.inr (Sum.inl k)))
    (Sum.elim (fun i => Sum.inl (Sum.inr i)) (fun j => Sum.inr (Sum.inr j)))
  left_inv := by intro x; rcases x with (a | i) | (k | j) <;> rfl
  right_inv := by intro x; rcases x with (a | k) | (i | j) <;> rfl

def mvpolyPolySuppDef_10 {Λ R I ArtinGaloisStruct252 : Type} (w : (Λ → ℂ) × (R → ℂ) × (I → ℂ) × (ArtinGaloisStruct252 → ℂ)) :
    (Λ ⊕ R) ⊕ (I ⊕ ArtinGaloisStruct252) → ℂ :=
  Sum.elim (Sum.elim w.1 w.2.1) (Sum.elim w.2.2.1 w.2.2.2)

def complexAnalyticDef_114 {Λ I ArtinGaloisStruct252 : Type} (v : (Λ ⊕ I) ⊕ ArtinGaloisStruct252 → ℂ) : (Λ → ℂ) × (I → ℂ) × (ArtinGaloisStruct252 → ℂ) :=
  (fun a => v (Sum.inl (Sum.inl a)), fun i => v (Sum.inl (Sum.inr i)), fun j => v (Sum.inr j))

def coefficientNorm {Λ R I ArtinGaloisStruct252 : Type} (w : (Λ → ℂ) × (R → ℂ) × (I → ℂ) × (ArtinGaloisStruct252 → ℂ)) : (Λ ⊕ I) ⊕ ArtinGaloisStruct252 → ℂ :=
  Sum.elim (Sum.elim w.1 w.2.2.1) w.2.2.2

theorem complex_analytic_prop_lem_20 (val_fld_6692 : NormStruct24) (h_step_hyp_17388 : PolynomialRingsStruct182) (h_step_hyp_19358 : PolynomialRingsStruct418) (h_step_hyp_7796 : HasSumCoeffNormStruct) (h_step_hyp_57020 : PolynomialRingsStruct56) (val_fld_4436 : SumStruct94)
    (h_step_hyp_46638 : IsHasSumNormLePred) (h_step_hyp_7780 : MatrixLinearNs1352) (h_step_hyp_54350 : MatrixLinearNs1398) : TensorLiouvilleNs66.F.IsComplexAnalyticExistsPred6 := by
  intro Λ I ArtinGaloisStruct252 _ _ _ ℓ lt hlt matrix_linear_le_lem_250 h0 κ
  classical
  obtain ⟨r, β, β', hββ', h_step_hyp_44706⟩ := h_step_hyp_54350 (Λ ⊕ I) ArtinGaloisStruct252 ℓ lt hlt matrix_linear_le_lem_250 h0 κ
  refine ⟨r, β, β', hββ', ?_⟩
  intro Φ hΦ
  have h_step_hyp_48670 : AnalyticAt ℂ (fun v => Φ (complexAnalyticDef_114 v)) 0 :=
    AnalyticAt.comp (g := Φ) (f := complexAnalyticDef_114) (x := 0) hΦ
      (linear_recurrence_prop_lem_114 (complexAnalyticDef_114 (Λ := Λ) (I := I) (ArtinGaloisStruct252 := ArtinGaloisStruct252)) (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨h_step_hyp_39370, hΦs, h_step_hyp_17968⟩ := (h_step_hyp_57020 _ _).mp h_step_hyp_48670
  obtain ⟨h_step_hyp_26664, h_step_hyp_54202, h_step_hyp_62494, h_step_hyp_31090, h_step_hyp_42878, h_step_hyp_54810, ArtinGaloisNs714, heval⟩ := h_step_hyp_44706 h_step_hyp_39370 hΦs
  set Ψ : MvPowerSeries ((Λ ⊕ Fin r) ⊕ (I ⊕ ArtinGaloisStruct252)) ℂ := coeffDef_82 (complexAnalyticDef_80 Λ I (Fin r) ArtinGaloisStruct252) h_step_hyp_26664 with hΨ
  have h_mem_hyp_2128 : Ψ ∈ IsAbsExistsPred254 _ := by
    obtain ⟨δ, hδ, h_step_hyp_27010⟩ := complex_analytic_le_lem_12 h_step_hyp_19358 (fun _ : Unit => h_step_hyp_26664) (fun _ => h_step_hyp_54202)
    exact complex_analytic_mem_lem_138 hδ (by rw [hΨ, complex_analytic_eq_lem_340]; exact h_step_hyp_27010 δ le_rfl ())
  obtain ⟨A, U, hA, hU, h_exists_hyp_268⟩ := h_step_hyp_7780 (Λ ⊕ Fin r) (I ⊕ ArtinGaloisStruct252) Ψ h_mem_hyp_2128
  obtain ⟨δ, hδ, h_step_hyp_27010⟩ := complex_analytic_le_lem_12 h_step_hyp_19358
    (fun o : Option A => o.elim Ψ fun b => U b.1)
    (fun o => by
      rcases o with _ | b
      · exact h_mem_hyp_2128
      · exact (hU b.1 b.2).1)
  have h_mem_hyp_720 : Ψ ∈ IsAbsLtPred30 (fun _ => δ) := h_step_hyp_27010 δ le_rfl none
  have h_step_hyp_6948 : ∀ b ∈ A, U b ∈ IsAbsLtPred30 (fun _ => δ) := fun b hb => h_step_hyp_27010 δ le_rfl (some ⟨b, hb⟩)
  have h_mem_hyp_3088 : ∀ b, slice Ψ b ∈ IsAbsLtPred30 (fun _ => δ) := fun b => complex_analytic_lt_lem_30 val_fld_4436 hδ Ψ h_mem_hyp_720 b
  have h_step_hyp_54290 : ∀ b, coeffDef_74 (X := I ⊕ ArtinGaloisStruct252) (slice Ψ b) ∈ IsAbsLtPred30 (fun _ => δ) := fun b => by
    show coeffNormSumDef_2 _ _ < ⊤; rw [complex_analytic_eq_lem_566 val_fld_4436]; exact h_mem_hyp_3088 b
  have h_step_hyp_51444 : ∀ b : I ⊕ ArtinGaloisStruct252 →₀ ℕ, polynomialRingsDef_100 (Λ := Λ ⊕ Fin r) b ∈ IsAbsLtPred30 (fun _ => δ) :=
    fun b => complex_analytic_eq_lem_986 δ b
  have h_mem_hyp_858 : ∀ b ∈ A, coeffDef_74 (X := I ⊕ ArtinGaloisStruct252) (slice Ψ b) * polynomialRingsDef_100 b * U b ∈ IsAbsLtPred30 (fun _ => δ) :=
    fun b hb => complex_analytic_mem_lem_2 h_step_hyp_17388 (complex_analytic_mem_lem_2 h_step_hyp_17388 (h_step_hyp_54290 b) (h_step_hyp_51444 b)) (h_step_hyp_6948 b hb)
  refine ⟨A.map Finsupp.sumFinsuppEquivProdFinsupp.toEmbedding,
    fun q p => ev (slice Ψ (Finsupp.sumFinsuppEquivProdFinsupp.symm q)) (Sum.elim p.1 p.2),
    fun q w => ev (U (Finsupp.sumFinsuppEquivProdFinsupp.symm q)) (mvpolyPolySuppDef_10 w), ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨witt_subspace_eq_lem_336, polynomial_rings_eq_lem_774, rfl⟩ := hx
    obtain ⟨core_arithmetic_exists_lem_182, norm_le_lem_540, rfl⟩ := hy
    obtain ⟨mvpoly_poly_eq_lem_1986, hb1, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp polynomial_rings_eq_lem_774)
    obtain ⟨polynomial_rings_eq_lem_4406, hb2, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp norm_le_lem_540)
    simp only [Equiv.toEmbedding_apply] at hxy ⊢
    have hnz : ∀ b ∈ A, ∃ γ : (Λ ⊕ I) ⊕ (Fin r ⊕ ArtinGaloisStruct252) →₀ ℕ, MvPowerSeries.coeff γ h_step_hyp_26664 ≠ 0 ∧
        polynomialRingsDef_82 γ = (Finsupp.sumFinsuppEquivProdFinsupp b).2 := by
      intro b hb
      have coeff_ne_zero_of_val_lem := hA b hb
      obtain ⟨h_det_ne_zero_hyp_26, h_le_hyp_8336⟩ : ∃ h_det_ne_zero_hyp_26, slice Ψ b h_det_ne_zero_hyp_26 ≠ 0 := by
        by_contra hc; push Not at hc; exact coeff_ne_zero_of_val_lem (funext hc)
      refine ⟨Finsupp.equivMapDomain (complexAnalyticDef_80 Λ I (Fin r) ArtinGaloisStruct252).symm (polynomialRingsDef_500 h_det_ne_zero_hyp_26 b), h_le_hyp_8336, ?_⟩
      ext j
      rw [complex_analytic_eq_lem_874, complex_analytic_eq_lem_816, Finsupp.equivMapDomain_apply, Equiv.symm_symm]
      exact matrix_linear_eq_lem_13632 h_det_ne_zero_hyp_26 b (Sum.inr j)
    obtain ⟨h_mem_hyp_2934, h1, e1⟩ := hnz mvpoly_poly_eq_lem_1986 hb1
    obtain ⟨h_step_hyp_49720, h2, e2⟩ := hnz polynomial_rings_eq_lem_4406 hb2
    rw [← e1, ← e2] at hxy ⊢
    exact h_step_hyp_62494 h_mem_hyp_2934 h_step_hyp_49720 h1 h2 hxy
  · intro q hq
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hq
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    refine ⟨complex_analytic_eq_lem_922 (mvpoly_poly_cont_eq_lem_6 h_step_hyp_57020 (complex_analytic_mem_lem_138 hδ (h_mem_hyp_3088 b)))
        (fun p : (Λ → ℂ) × (Fin r → ℂ) => Sum.elim p.1 p.2)
        (fun x y => by funext k; rcases k with i | i <;> rfl)
        (fun c x => by funext k; rcases k with i | i <;> rfl),
      complex_analytic_eq_lem_922 (mvpoly_poly_cont_eq_lem_6 h_step_hyp_57020 (hU b hb).1) mvpolyPolySuppDef_10
        (fun x y => by funext k; rcases k with (i | i) | (i | i) <;> rfl)
        (fun c x => by funext k; rcases k with (i | i) | (i | i) <;> rfl), ?_⟩
    have hc0 : mvpolyPolySuppDef_10 (0 : (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (ArtinGaloisStruct252 → ℂ)) = 0 := by
      funext k; rcases k with (i | i) | (i | i) <;> rfl
    show ev (U b) (mvpolyPolySuppDef_10 0) = 1
    rw [hc0, coeff_eq_lem_690]
    have h1 : MvPowerSeries.coeff (polynomialRingsDef_500 0 0) (U b) =
        MvPowerSeries.coeff 0 (1 : MvPowerSeries ((Λ ⊕ Fin r) ⊕ (I ⊕ ArtinGaloisStruct252)) ℂ) :=
      congrFun (hU b hb).2 0
    have hs0 : polynomialRingsDef_500 (0 : Λ ⊕ Fin r →₀ ℕ) (0 : I ⊕ ArtinGaloisStruct252 →₀ ℕ) = 0 := by simp [polynomialRingsDef_500]
    rw [hs0] at h1
    rw [h1]; simp
  · have val_fld_5668 : Tendsto (coefficientNorm (Λ := Λ) (R := Fin r) (I := I) (ArtinGaloisStruct252 := ArtinGaloisStruct252)) (𝓝 0) (𝓝 0) :=
      tendsto_eq_lem_542 _ (fun x y => by funext k; rcases k with (i | i) | i <;> rfl)
        (fun c x => by funext k; rcases k with (i | i) | i <;> rfl)
    have h_eventually_hyp_10 := val_fld_5668.eventually h_step_hyp_17968
    have hε : 0 < min (min (h_step_hyp_31090 : ℝ) ((h_step_hyp_31090 : ℝ) ^ ArtinGaloisNs714)) (δ : ℝ) := by
      have : (0 : ℝ) < h_step_hyp_31090 := by exact_mod_cast h_step_hyp_42878
      have : (0 : ℝ) < δ := by exact_mod_cast hδ
      positivity
    filter_upwards [h_eventually_hyp_10, convex_measure_le_lem_1438 (E := (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (ArtinGaloisStruct252 → ℂ)) _ hε]
      with w hw1 core_arithmetic_exists_lem_718 hrel
    rcases w with ⟨a, l, t, ν⟩
    have n1 : ‖a‖ ≤ ‖(a, l, t, ν)‖ := norm_fst_le (a, l, t, ν)
    have polynomial_rings_not_lem_24 : ‖l‖ ≤ ‖(a, l, t, ν)‖ := (norm_fst_le (l, t, ν)).trans (norm_snd_le (a, l, t, ν))
    have convexMeasureDef_106 : ‖t‖ ≤ ‖(a, l, t, ν)‖ :=
      ((norm_fst_le (t, ν)).trans (norm_snd_le (l, t, ν))).trans (norm_snd_le (a, l, t, ν))
    have polynomial_rings_le_lem_1608 : ‖ν‖ ≤ ‖(a, l, t, ν)‖ :=
      ((norm_snd_le (t, ν)).trans (norm_snd_le (l, t, ν))).trans (norm_snd_le (a, l, t, ν))
    have hm1 : ‖(a, l, t, ν)‖ < h_step_hyp_31090 :=
      lt_of_lt_of_le core_arithmetic_exists_lem_718 ((min_le_left _ _).trans (min_le_left _ _))
    have matrix_linear_eq_zero_lem_508 : ‖(a, l, t, ν)‖ < (h_step_hyp_31090 : ℝ) ^ ArtinGaloisNs714 :=
      lt_of_lt_of_le core_arithmetic_exists_lem_718 ((min_le_left _ _).trans (min_le_right _ _))
    have prop_fld_212 : ‖(a, l, t, ν)‖ < δ := lt_of_lt_of_le core_arithmetic_exists_lem_718 (min_le_right _ _)
    have h_dvd_hyp_98 := heval (Sum.elim a t) l ν
      (fun k => by
        rcases k with i | i
        · exact lt_of_le_of_lt ((norm_le_pi_norm a i).trans n1) hm1
        · exact lt_of_le_of_lt ((norm_le_pi_norm t i).trans convexMeasureDef_106) hm1)
      (fun j => lt_of_le_of_lt ((norm_le_pi_norm ν j).trans polynomial_rings_le_lem_1608) hm1)
      (fun i => ((norm_le_pi_norm l i).trans polynomial_rings_not_lem_24).trans matrix_linear_eq_zero_lem_508.le)
      (fun i => by rw [← complex_analytic_eq_lem_322, ← complex_analytic_eq_lem_322]; exact hrel i)
    have h_mem_hyp_3800 : ∀ k, ‖mvpolyPolySuppDef_10 (a, l, t, ν) k‖ ≤ ((fun _ => δ) k : ℝ) := by
      intro k; rcases k with (i | i) | (i | i)
      · exact ((norm_le_pi_norm a i).trans n1).trans prop_fld_212.le
      · exact ((norm_le_pi_norm l i).trans polynomial_rings_not_lem_24).trans prop_fld_212.le
      · exact ((norm_le_pi_norm t i).trans convexMeasureDef_106).trans prop_fld_212.le
      · exact ((norm_le_pi_norm ν i).trans polynomial_rings_le_lem_1608).trans prop_fld_212.le
    have h_step_hyp_53984 : ev Ψ (mvpolyPolySuppDef_10 (a, l, t, ν)) = ev h_step_hyp_26664 (Sum.elim (Sum.elim a t) (Sum.elim l ν)) := by
      rw [hΨ, h_step_hyp_46638.2.2]
      congr 1
      funext k; rcases k with (i | i) | (i | i) <;> rfl
    have h_step_hyp_60726 : ev Ψ (mvpolyPolySuppDef_10 (a, l, t, ν)) = ∑ b ∈ A, ev (slice Ψ b) (Sum.elim a l) *
        prodDef_94 (Sum.elim t ν) b * ev (U b) (mvpolyPolySuppDef_10 (a, l, t, ν)) := by
      conv_lhs => rw [h_exists_hyp_268]
      rw [sum_mem_of_norm_lem_4 val_fld_6692 h_step_hyp_7796 h_mem_hyp_3800 A (fun b => coeffDef_74 (X := I ⊕ ArtinGaloisStruct252) (slice Ψ b) * polynomialRingsDef_100 b * U b)
        h_mem_hyp_858]
      refine Finset.sum_congr rfl fun b hb => ?_
      beta_reduce
      rw [(complex_analytic_eq_of_has_sum_coeff_lem h_step_hyp_7796 h_mem_hyp_3800 (complex_analytic_mem_lem_2 h_step_hyp_17388 (h_step_hyp_54290 b) (h_step_hyp_51444 b)) (h_step_hyp_6948 b hb)).2.2.2.1,
        (complex_analytic_eq_of_has_sum_coeff_lem h_step_hyp_7796 h_mem_hyp_3800 (h_step_hyp_54290 b) (h_step_hyp_51444 b)).2.2.2.1]
      congr 2
      · exact h_step_hyp_46638.2.1 (Λ ⊕ Fin r) (I ⊕ ArtinGaloisStruct252) (slice Ψ b) (Sum.elim a l) (Sum.elim t ν)
      · exact complex_analytic_prop_lem_58 b (Sum.elim a l) (Sum.elim t ν)
    show Φ (a, t, ν) = _
    rw [Finset.sum_map]
    have h_step_hyp_7718 : Φ (a, t, ν) = ev h_step_hyp_39370 (Sum.elim (Sum.elim a t) ν) := hw1
    rw [h_step_hyp_7718, ← h_dvd_hyp_98, ← h_step_hyp_53984, h_step_hyp_60726]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply, prod_eq_lem_410]
    ring

end

end TensorLiouvilleNs66.B.ComplexAnalyticNs120

namespace TensorLiouvilleNs66.B

theorem matrix_linear_eq_lem_704 : TensorLiouvilleNs66.B.WittSubspaceWeightNs6 := by
  intro val_fld_6692 h_step_hyp_17388 h_step_hyp_19358 h_step_hyp_14766 h_step_hyp_7796 h_step_hyp_57020 h_step_hyp_19848 val_fld_1848 val_fld_4436 h_step_hyp_20172 h_step_hyp_46638 h_step_hyp_36260 h_step_hyp_44650 h_step_hyp_46356 h_step_hyp_19678 h_step_hyp_32204 h_step_hyp_7780 h_step_hyp_54350
    h_step_hyp_46468 h_step_hyp_43664
  exact ⟨ComplexAnalyticNs120.complex_analytic_prop_lem_4 val_fld_6692 h_step_hyp_17388 h_step_hyp_19358 h_step_hyp_7796 h_step_hyp_57020 h_step_hyp_19848 h_step_hyp_46356,
    ComplexAnalyticNs120.complex_analytic_prop_lem_20 val_fld_6692 h_step_hyp_17388 h_step_hyp_19358 h_step_hyp_7796 h_step_hyp_57020 val_fld_4436 h_step_hyp_46638 h_step_hyp_7780 h_step_hyp_54350,
    ComplexAnalyticNs120.complex_analytic_prop_lem_12 val_fld_6692 h_step_hyp_19358 h_step_hyp_7796 h_step_hyp_57020 val_fld_1848 val_fld_4436 h_step_hyp_46638, ComplexAnalyticNs120.matrix_deriv_eq_lem_4 h_step_hyp_46468, h_step_hyp_43664⟩

end TensorLiouvilleNs66.B

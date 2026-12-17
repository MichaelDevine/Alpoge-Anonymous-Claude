import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet14

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.B.MatrixFinrankNs2

open scoped NNReal ENNReal Topology
open Filter aux_sym_2662.B

noncomputable section

theorem coeff_eq_of_complex_lem_7 {σ : Type} (α : σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries.coeff α f = f α := rfl

theorem analytic_lem_2 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E → F)
    (aux_sym_1264 : ∀ x y, L (x + y) = L x + L y) (aux_sym_2955 : ∀ (c : ℂ) x, L (c • x) = c • L x) (x : E) :
    AnalyticAt ℂ L x :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := L, map_add' := aux_sym_1264, map_smul' := aux_sym_2955 } : E →ₗ[ℂ] F)).analyticAt x

theorem tendsto_nhds_lem_262 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E → F)
    (aux_sym_1264 : ∀ x y, L (x + y) = L x + L y) (aux_sym_2955 : ∀ (c : ℂ) x, L (c • x) = c • L x) :
    Tendsto L (𝓝 0) (𝓝 0) := by
  have h0 : L 0 = 0 := by simpa using aux_sym_2955 0 0
  have := (analytic_lem_2 L aux_sym_1264 aux_sym_2955 0).continuousAt.tendsto
  rwa [h0] at this

theorem nnreal_le_lem_10 {ι : Type} [Fintype ι] (F : ι → ℝ≥0) (hF : ∀ i, 0 < F i) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ i, δ ≤ F i := by
  refine ⟨(1 + ∑ i, (F i)⁻¹)⁻¹, inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos zero_le),
    fun i => ?_⟩
  have h1 : (F i)⁻¹ ≤ 1 + ∑ j, (F j)⁻¹ :=
    le_add_left (Finset.single_le_sum (f := fun j => (F j)⁻¹) (fun j _ => zero_le)
      (Finset.mem_univ i))
  have h2 := inv_anti₀ (inv_pos.mpr (hF i)) h1
  rwa [inv_inv] at h2

theorem nnreal_le_of_complex_lem (h_step_17124 : complexDef_580) {σ : Type} [Fintype σ] {ι : Type} [Fintype ι]
    (F : ι → MvPowerSeries σ ℂ) (hF : ∀ i, F i ∈ complexNnrealDef σ) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ δ' : ℝ≥0, δ' ≤ δ → ∀ i, coeffSumDef_14 (fun _ => δ') (F i) < ⊤ := by
  simp only [complexNnrealDef, Set.mem_setOf_eq] at hF
  choose ρ hρ hfin using hF
  obtain ⟨δ, hδ, hle⟩ := nnreal_le_lem_10 (fun p : ι × σ => ρ p.1 p.2) (fun p => hρ p.1 p.2)
  exact ⟨δ, hδ, fun δ' aux_sym_5513 i => lt_of_le_of_lt
    (h_step_17124 σ _ _ (fun j => aux_sym_5513.trans (hle (i, j))) (F i)) (hfin i)⟩

theorem mem_of_complex_nnreal_lem_2 {σ : Type} [Fintype σ] {δ : ℝ≥0} (hδ : 0 < δ) {f : MvPowerSeries σ ℂ}
    (h : coeffSumDef_14 (fun _ => δ) f < ⊤) : f ∈ complexNnrealDef σ := ⟨fun _ => δ, fun _ => hδ, h⟩

theorem complex_norm_le_of_nnreal_lem (h_step_6863 : complexNormNnrealDef_3) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {f g : MvPowerSeries σ ℂ} (hf : f ∈ aux_sym_7891 ρ) (hg : g ∈ aux_sym_7891 ρ) :
    HasSum (fun α => MvPowerSeries.coeff α f • aux_decl_790 y α) (ev f y) ∧
      ‖ev f y‖ ≤ (coeffSumDef_14 ρ f).toReal ∧ ev (f + g) y = ev f y + ev g y ∧
      ev (f * g) y = ev f y * ev g y ∧ ev (1 : MvPowerSeries σ ℂ) y = 1 ∧
      ∀ c : ℂ, ev (c • f) y = c * ev f y :=
  h_step_6863 σ ℂ (by simp) ρ y hy f hf g hg

theorem aux_mem_lem_29 (aux_sym_10908 : complexDef_319) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ aux_sym_7891 ρ) (hg : g ∈ aux_sym_7891 ρ) : f + g ∈ aux_sym_7891 ρ :=
  lt_of_le_of_lt (aux_sym_10908 σ ρ f g 0).1 (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)

theorem aux_lem_607 (aux_sym_10908 : complexDef_319) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f : MvPowerSeries σ ℂ}
    (c : ℂ) (hf : f ∈ aux_sym_7891 ρ) : c • f ∈ aux_sym_7891 ρ := by
  show coeffSumDef_14 ρ (c • f) < ⊤
  rw [(aux_sym_10908 σ ρ f f c).2.1]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hf

theorem complex_eq_lem_58 {σ : Type} (f g : MvPowerSeries σ ℂ) : f - g = f + (-1 : ℂ) • g := by
  rw [neg_one_smul, sub_eq_add_neg]

theorem aux_lem_378 (aux_sym_10908 : complexDef_319) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ aux_sym_7891 ρ) (hg : g ∈ aux_sym_7891 ρ) : f - g ∈ aux_sym_7891 ρ := by
  rw [complex_eq_lem_58]; exact aux_mem_lem_29 aux_sym_10908 hf (aux_lem_607 aux_sym_10908 _ hg)

theorem aux_mem_lem_17 (h_step_15347 : complexDef_247) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ aux_sym_7891 ρ) (hg : g ∈ aux_sym_7891 ρ) : f * g ∈ aux_sym_7891 ρ :=
  lt_of_le_of_lt (h_step_15347 σ ρ f g) (ENNReal.mul_lt_top hf hg)

theorem sum_mem_of_complex_nnreal_lem (aux_sym_10908 : complexDef_319) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {ι : Type} (s : Finset ι)
    (F : ι → MvPowerSeries σ ℂ) (h : ∀ i ∈ s, F i ∈ aux_sym_7891 ρ) : ∑ i ∈ s, F i ∈ aux_sym_7891 ρ := by
  refine Finset.sum_induction F (fun g => g ∈ aux_sym_7891 ρ) (fun a b ha hb => aux_mem_lem_29 aux_sym_10908 ha hb) ?_ h
  show coeffSumDef_14 ρ 0 < ⊤
  rw [aux_sym_1570]; exact ENNReal.zero_lt_top

theorem eq_of_complex_norm_lem_7 (aux_sym_10908 : complexDef_319) (h_step_6863 : complexNormNnrealDef_3) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {f g : MvPowerSeries σ ℂ} (hf : f ∈ aux_sym_7891 ρ) (hg : g ∈ aux_sym_7891 ρ) :
    ev (f - g) y = ev f y - ev g y := by
  rw [complex_eq_lem_58, (complex_norm_le_of_nnreal_lem h_step_6863 hy hf (aux_lem_607 aux_sym_10908 (-1) hg)).2.2.1, (complex_norm_le_of_nnreal_lem h_step_6863 hy hg hg).2.2.2.2.2 (-1)]
  ring

theorem sum_eq_of_complex_norm_lem_2 (aux_sym_10908 : complexDef_319) (h_step_6863 : complexNormNnrealDef_3) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries σ ℂ)
    (h : ∀ i ∈ s, F i ∈ aux_sym_7891 ρ) : ev (∑ i ∈ s, F i) y = ∑ i ∈ s, ev (F i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold ev aux_sym_6737; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      (complex_norm_le_of_nnreal_lem h_step_6863 hy (h a (Finset.mem_insert_self a s))
        (sum_mem_of_complex_nnreal_lem aux_sym_10908 s F fun i hi => h i (Finset.mem_insert_of_mem hi))).2.2.1,
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem aux_sym_2574 {σ : Type} [Fintype σ] (α : σ →₀ ℕ) :
    aux_decl_790 (0 : σ → ℂ) α = if α = 0 then 1 else 0 := by
  unfold aux_decl_790
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra hc; push Not at hc; exact h (Finsupp.ext fun i => by simpa using hc i)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])

theorem coeff_eq_of_complex_lem_13 {σ : Type} [Fintype σ] (f : MvPowerSeries σ ℂ) :
    ev f 0 = MvPowerSeries.coeff 0 f := by
  unfold ev aux_sym_6737
  rw [tsum_eq_single 0]
  · simp [aux_sym_2574]
  · intro b hb; simp [aux_sym_2574, hb]

theorem aux_lem_29723 {σ : Type} [Fintype σ] (α : σ →₀ ℕ) (y : σ → ℂ) :
    ev (MvPowerSeries.monomial α (1 : ℂ)) y = aux_decl_790 y α := by
  classical
  unfold ev aux_sym_6737
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro b hb; simp [MvPowerSeries.coeff_monomial, hb]

theorem complex_eq_of_nnreal_lem {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) :
    coeffSumDef_14 ρ (MvPowerSeries.monomial α (1 : ℂ)) = wt ρ α := by
  classical
  unfold coeffSumDef_14
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro b hb; simp [MvPowerSeries.coeff_monomial, hb]

theorem aux_sym_4205 (h_step_50471 : aux_sym_1229) {σ : Type} [Fintype σ] {f : MvPowerSeries σ ℂ} (hf : f ∈ complexNnrealDef σ) :
    AnalyticAt ℂ (ev f) 0 :=
  (h_step_50471 σ (ev f)).mpr ⟨f, hf, EventuallyEq.rfl⟩

theorem eventually_lem_6 {E : Type} [NormedAddCommGroup E] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 (0 : E), ‖w‖ < ε := by
  have : Tendsto (fun w : E => ‖w‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : E))
  exact this.eventually (gt_mem_nhds hε)

theorem norm_ennreal_le_of_complex_lem_5 {z : ℂ} {a : ℝ≥0∞} (ha : a ≠ ⊤) (h : ‖z‖ ≤ a.toReal) :
    (‖z‖₊ : ℝ≥0∞) ≤ a := by
  rw [← ENNReal.coe_toNNReal ha, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm]
  exact h

theorem ne_zero_of_nnreal_lem_8 {σ : Type} [Fintype σ] {δ : ℝ≥0} (hδ : 0 < δ) (β : σ →₀ ℕ) :
    wt (fun _ => δ) β ≠ 0 := by
  unfold wt
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hδ.ne')

theorem ne_of_nnreal_lem_2 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (β : σ →₀ ℕ) : wt ρ β ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

theorem lt_of_ennreal_nnreal_lem_3 {a b : ℝ≥0∞} (h : a * b < ⊤) (hb : b ≠ 0) : a < ⊤ := by
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  rw [hc, ENNReal.top_mul hb] at h
  exact lt_irrefl _ h

theorem aux_lem_6596 (aux_sym_8794 : detComplexAnalyticDef_2) : aux_sym_2662.F.matrixDetFinrankDef_4 := by
  intro M r h hh aux_sym_2099 hrk
  have h_step_4656 : ∀ x (k : ℕ) (e₁ : Fin k → Fin r) (e₂ : Fin k → Fin M),
      (aux_sym_211 h x).submatrix e₁ e₂ =
        Matrix.of fun a b => fderiv ℂ h x (Pi.single (e₂ b) 1) (e₁ a) := by
    intro x k e₁ e₂; ext a b; simp [aux_sym_211, LinearMap.toMatrix'_apply]
  obtain ⟨γ, h0, ha, hd, he⟩ := aux_sym_8794 (Fin M) (Fin r) h hh.contDiffAt
    (fun k e₁ e₂ aux_sym_6395 => by
      rw [h_step_4656] at aux_sym_6395
      filter_upwards [aux_sym_2099 k e₁ e₂ aux_sym_6395] with x hx
      rw [h_step_4656]; exact hx)
    (by
      rw [Fintype.card_fin]
      have : (aux_sym_211 h 0).rank =
          Module.finrank ℂ (LinearMap.range (fderiv ℂ h 0).toLinearMap) := by
        unfold Matrix.rank aux_sym_211
        rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
      rw [this]; exact hrk)
  exact ⟨γ, ha, h0, hd, he⟩

def complexDef_186 {Λ aux_sym_4414 I : Type} (v : Λ ⊕ (aux_sym_4414 ⊕ I) → ℂ) : (Λ → ℂ) × (aux_sym_4414 → ℂ) × (I → ℂ) :=
  (fun i => v (Sum.inl i), fun j => v (Sum.inr (Sum.inl j)), fun k => v (Sum.inr (Sum.inr k)))

def complexDef_71 {Λ aux_sym_4414 I : Type} (w : (Λ → ℂ) × (aux_sym_4414 → ℂ) × (I → ℂ)) : Λ ⊕ (aux_sym_4414 ⊕ I) → ℂ :=
  Sum.elim w.1 (Sum.elim w.2.1 w.2.2)

theorem tendsto_nhds_lem_221 {Λ aux_sym_4414 I : Type} [Fintype Λ] [Fintype aux_sym_4414] [Fintype I] :
    Tendsto (complexDef_71 (Λ := Λ) (aux_sym_4414 := aux_sym_4414) (I := I)) (𝓝 0) (𝓝 0) :=
  tendsto_nhds_lem_262 _ (fun x y => by funext k; rcases k with i | i | i <;> rfl)
    (fun c x => by funext k; rcases k with i | i | i <;> rfl)

def finsuppDef_16 {aux_sym_4414 I : Type} [Fintype aux_sym_4414] [Fintype I] {n : ℕ} (α : I → Fin n) : aux_sym_4414 ⊕ I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ => 0) (fun i => (α i : ℕ)))

theorem aux_eq_lem_5645 {aux_sym_4414 I : Type} [Fintype aux_sym_4414] [Fintype I] {n : ℕ} (α : I → Fin n) (k : aux_sym_4414 ⊕ I) :
    finsuppDef_16 α k = Sum.elim (fun _ => 0) (fun i => (α i : ℕ)) k := rfl

def aux_sym_6959 (aux_sym_4414 I : Type) [Fintype I] : Finset (aux_sym_4414 ⊕ I) := Finset.univ.map Function.Embedding.inr

theorem sum_prod_lt_of_complex_lem (aux_sym_4414 I : Type) [Fintype aux_sym_4414] [Fintype I] [DecidableEq I] (n : ℕ)
    (g : MvPowerSeries (aux_sym_4414 ⊕ I) ℂ) (ν : aux_sym_4414 → ℂ) (t : I → ℂ) :
    ev (aux_sym_1769 (aux_sym_6959 aux_sym_4414 I) n g) (Sum.elim ν t) =
      ∑ α : I → Fin n, (if ∑ i, (α i : ℕ) < n then g (finsuppDef_16 α) * ∏ i, t i ^ (α i : ℕ) else 0) := by
  classical
  have h_step_13798 : Function.Injective (finsuppDef_16 (aux_sym_4414 := aux_sym_4414) (I := I) (n := n)) := by
    intro α α' h
    funext i
    have := DFunLike.congr_fun h (Sum.inr i)
    simp only [aux_eq_lem_5645, Sum.elim_inr] at this
    exact Fin.ext this
  have hS : ∀ β : aux_sym_4414 ⊕ I →₀ ℕ, ∑ k ∈ aux_sym_6959 aux_sym_4414 I, β k = ∑ i, β (Sum.inr i) := by
    intro β; simp [aux_sym_6959, Finset.sum_map]
  unfold ev aux_sym_6737
  rw [tsum_eq_sum (s := (Finset.univ.filter fun α : I → Fin n => ∑ i, (α i : ℕ) < n).image finsuppDef_16)]
  · rw [Finset.sum_image (fun a _ b _ h => h_step_13798 h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs with h
    · have h_step_28198 : (∑ k ∈ aux_sym_6959 aux_sym_4414 I, (finsuppDef_16 α) k) < n ∧ ∀ k, k ∉ aux_sym_6959 aux_sym_4414 I → (finsuppDef_16 α) k = 0 := by
        refine ⟨by rw [hS]; simpa [aux_eq_lem_5645] using h, fun k hk => ?_⟩
        rcases k with j | i
        · rfl
        · exact absurd (by simp [aux_sym_6959]) hk
      simp only [coeff_eq_of_complex_lem_7, aux_sym_1769]
      rw [if_pos h_step_28198]
      simp [aux_decl_790, Fintype.prod_sum_type, aux_eq_lem_5645, smul_eq_mul]
    · rfl
  · intro β hβ
    simp only [coeff_eq_of_complex_lem_7, aux_sym_1769]
    split_ifs with hc
    · exfalso; apply hβ
      rw [Finset.mem_image]
      refine ⟨fun i => ⟨β (Sum.inr i), ?_⟩, ?_, ?_⟩
      · have h1 : β (Sum.inr i) ≤ ∑ k ∈ aux_sym_6959 aux_sym_4414 I, β k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp [aux_sym_6959])
        exact lt_of_le_of_lt h1 hc.1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hS]; exact hc.1
      · ext k; rcases k with j | i
        · rw [aux_eq_lem_5645]; exact (hc.2 (Sum.inl j) (by simp [aux_sym_6959])).symm
        · rfl
    · simp

theorem le_of_complex_nnreal_lem_3 {σ : Type} [Fintype σ] (S : Finset σ) (n : ℕ) (ρ : σ → ℝ≥0)
    (f : MvPowerSeries σ ℂ) : coeffSumDef_14 ρ (aux_sym_1769 S n f) ≤ coeffSumDef_14 ρ f := by
  unfold coeffSumDef_14
  refine ENNReal.tsum_le_tsum fun α => ?_
  gcongr
  simp only [coeff_eq_of_complex_lem_7, aux_sym_1769]
  split_ifs <;> simp

def complexDef_80 {Λ X : Type} [Fintype Λ] (f : MvPowerSeries (Λ ⊕ X) ℂ) (lam : Λ → ℂ) :
    MvPowerSeries X ℂ := fun β => ev (slice f β) lam

theorem aux_lem_5639 (aux_sym_10908 : complexDef_319) (h_step_17124 : complexDef_580) (h_step_6863 : complexNormNnrealDef_3) (h_step_50471 : aux_sym_1229) (aux_sym_3225 : complexDef_538) (aux_sym_7324 : complexSumDef_40)
    (h_step_41213 : complexNormNnrealDef_2) : aux_sym_2662.F.complexAnalyticEventuallyDef_14 := by
  intro Λ aux_sym_4414 I _ _ _ _ φ hφ n'
  classical
  have hφ' : AnalyticAt ℂ (fun v => φ (complexDef_186 v)) 0 :=
    AnalyticAt.comp (g := φ) (f := complexDef_186) (x := 0) hφ
      (analytic_lem_2 (complexDef_186 (Λ := Λ) (aux_sym_4414 := aux_sym_4414) (I := I)) (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨fs, aux_sym_6822, hfe⟩ := (h_step_50471 _ _).mp hφ'
  obtain ⟨ρ₀, h_step_8417, h_step_3735⟩ := nnreal_le_of_complex_lem h_step_17124 (fun _ : Unit => fs) (fun _ => aux_sym_6822)
  have hW : coeffSumDef_14 (fun _ => ρ₀) fs < ⊤ := h_step_3735 ρ₀ le_rfl ()
  have he : (Sum.elim (fun _ : Λ => ρ₀) (fun _ : aux_sym_4414 ⊕ I => ρ₀)) = fun _ => ρ₀ := by
    funext k; rcases k with i | i <;> rfl
  have hsum : coeffSumDef_14 (fun _ => ρ₀) fs =
      ∑' β : aux_sym_4414 ⊕ I →₀ ℕ, coeffSumDef_14 (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β := by
    have := aux_sym_7324 Λ (aux_sym_4414 ⊕ I) (fun _ => ρ₀) (fun _ => ρ₀) fs
    rw [he] at this; exact this
  have aux_sym_8119 : ∀ β : aux_sym_4414 ⊕ I →₀ ℕ, coeffSumDef_14 (fun _ : Λ => ρ₀) (slice fs β) < ⊤ := by
    intro β
    have h1 : coeffSumDef_14 (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β ≤ coeffSumDef_14 (fun _ => ρ₀) fs := by
      rw [hsum]
      exact ENNReal.le_tsum (f := fun β => coeffSumDef_14 (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β) β
    exact lt_of_ennreal_nnreal_lem_3 (lt_of_le_of_lt h1 hW) (ne_zero_of_nnreal_lem_8 h_step_8417 β)
  set W₀ : ℝ := (coeffSumDef_14 (fun _ => ρ₀) fs).toReal with h_step_44149
  set aux_sym_2428 : ℝ := ∑ α : I → Fin n', (coeffSumDef_14 (fun _ : Λ => ρ₀) (slice fs (finsuppDef_16 (aux_sym_4414 := aux_sym_4414) α))).toReal
    with h_step_10688
  have h_step_45135 : 0 ≤ aux_sym_2428 := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have h_step_30850 : 0 ≤ W₀ := ENNReal.toReal_nonneg
  have hq : (0 : ℝ) ≤ (ρ₀ : ℝ)⁻¹ := inv_nonneg.mpr ρ₀.2
  refine ⟨aux_sym_2428 + W₀ * ((ρ₀ : ℝ)⁻¹ ^ n' + (ρ₀ : ℝ)⁻¹),
    fun α => ev (slice fs (finsuppDef_16 (aux_sym_4414 := aux_sym_4414) α)),
    fun α => aux_sym_4205 h_step_50471 (mem_of_complex_nnreal_lem_2 h_step_8417 (aux_sym_8119 _)), ?_⟩
  have aux_sym_398 : ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (aux_sym_4414 → ℂ) × (I → ℂ)), φ w = ev fs (complexDef_71 w) :=
    tendsto_nhds_lem_221.eventually hfe
  filter_upwards [aux_sym_398, eventually_lem_6 (E := (Λ → ℂ) × (aux_sym_4414 → ℂ) × (I → ℂ)) (ρ₀ : ℝ)
    (by exact_mod_cast h_step_8417)] with w hw aux_sym_4595
  rcases w with ⟨lam, ν, t⟩
  have h_step_51435 : ‖lam‖ < ρ₀ := lt_of_le_of_lt (norm_fst_le (lam, ν, t)) aux_sym_4595
  have h_step_20257 : ‖ν‖ < ρ₀ := lt_of_le_of_lt ((norm_fst_le (ν, t)).trans (norm_snd_le (lam, ν, t))) aux_sym_4595
  have h_step_10498 : ‖t‖ < ρ₀ := lt_of_le_of_lt ((norm_snd_le (ν, t)).trans (norm_snd_le (lam, ν, t))) aux_sym_4595
  have aux_sym_6910 : ∀ i, ‖lam i‖ ≤ (ρ₀ : ℝ) := fun i => (norm_le_pi_norm lam i).trans h_step_51435.le
  have hx : ∀ k, ‖Sum.elim ν t k‖ ≤ (ρ₀ : ℝ) := by
    intro k; rcases k with j | i
    · exact (norm_le_pi_norm ν j).trans h_step_20257.le
    · exact (norm_le_pi_norm t i).trans h_step_10498.le
  have hcb : ∀ α : I → Fin n', ‖ev (slice fs (finsuppDef_16 (aux_sym_4414 := aux_sym_4414) α)) lam‖ ≤ aux_sym_2428 := by
    intro α
    refine ((complex_norm_le_of_nnreal_lem h_step_6863 (ρ := fun _ => ρ₀) aux_sym_6910 (aux_sym_8119 (finsuppDef_16 α)) (aux_sym_8119 (finsuppDef_16 α))).2.1).trans ?_
    exact Finset.single_le_sum (f := fun α : I → Fin n' =>
      (coeffSumDef_14 (fun _ : Λ => ρ₀) (slice fs (finsuppDef_16 (aux_sym_4414 := aux_sym_4414) α))).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ α)
  refine ⟨fun α => (hcb α).trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  set g : MvPowerSeries (aux_sym_4414 ⊕ I) ℂ := complexDef_80 fs lam with hg
  have h_step_2978 : coeffSumDef_14 (fun _ => ρ₀) g ≤ coeffSumDef_14 (fun _ => ρ₀) fs := by
    rw [hsum]
    unfold coeffSumDef_14
    refine ENNReal.tsum_le_tsum fun β => ?_
    gcongr
    exact norm_ennreal_le_of_complex_lem_5 (aux_sym_8119 β).ne
      (complex_norm_le_of_nnreal_lem h_step_6863 (ρ := fun _ => ρ₀) aux_sym_6910 (aux_sym_8119 β) (aux_sym_8119 β)).2.1
  have h_step_50163 : coeffSumDef_14 (fun _ => ρ₀) g < ⊤ := lt_of_le_of_lt h_step_2978 hW
  have h_step_29356 : coeffSumDef_14 (Sum.elim (fun _ : Λ => ρ₀) (fun _ : aux_sym_4414 ⊕ I => ρ₀)) fs < ⊤ := by
    rw [he]; exact hW
  have h_step_41431 : ev g (Sum.elim ν t) = ev fs (complexDef_71 (lam, ν, t)) :=
    (h_step_41213.1 Λ (aux_sym_4414 ⊕ I) (fun _ => ρ₀) (fun _ => ρ₀) fs h_step_29356 lam (Sum.elim ν t) aux_sym_6910 hx).tsum_eq
  have aux_sym_8976 : aux_sym_1769 (aux_sym_6959 aux_sym_4414 I) n' g ∈ aux_sym_7891 (fun _ => ρ₀) :=
    lt_of_le_of_lt (le_of_complex_nnreal_lem_3 _ _ _ _) h_step_50163
  have hsub := eq_of_complex_norm_lem_7 aux_sym_10908 h_step_6863 hx (show g ∈ aux_sym_7891 (fun _ => ρ₀) from h_step_50163) aux_sym_8976
  have aux_sym_2101 := sum_prod_lt_of_complex_lem aux_sym_4414 I n' g ν t
  have hB := aux_sym_3225 (aux_sym_4414 ⊕ I) (aux_sym_6959 aux_sym_4414 I) ρ₀ ‖t‖₊ ‖ν‖₊ n' g (Sum.elim ν t) h_step_8417
    (by exact_mod_cast h_step_10498.le) (by exact_mod_cast h_step_20257.le) h_step_50163
    (fun k hk => by
      rcases k with j | i
      · exact absurd hk (by simp [aux_sym_6959])
      · simpa using norm_le_pi_norm t i)
    (fun k hk => by
      rcases k with j | i
      · simpa using norm_le_pi_norm ν j
      · exact absurd (by simp [aux_sym_6959]) hk)
  have key : φ (lam, ν, t) - ∑ α : I → Fin n', (if ∑ i, (α i : ℕ) < n' then
      ev (slice fs (finsuppDef_16 (aux_sym_4414 := aux_sym_4414) α)) lam * ∏ i, t i ^ (α i : ℕ) else 0) =
      ev (g - aux_sym_1769 (aux_sym_6959 aux_sym_4414 I) n' g) (Sum.elim ν t) := by
    rw [hsub, aux_sym_2101, h_step_41431, ← hw]; rfl
  simp only
  rw [key]
  refine hB.trans ?_
  have h_step_53399 : (coeffSumDef_14 (fun _ => ρ₀) g).toReal ≤ W₀ := ENNReal.toReal_mono hW.ne h_step_2978
  have hr1 : (0 : ℝ) ≤ ‖t‖ := norm_nonneg _
  have aux_sym_4352 : (0 : ℝ) ≤ ‖ν‖ := norm_nonneg _
  have hpos : 0 ≤ ((‖t‖₊ : ℝ) / ρ₀) ^ n' + (‖ν‖₊ : ℝ) / ρ₀ := by positivity
  refine (mul_le_mul_of_nonneg_right h_step_53399 hpos).trans ?_
  rw [coe_nnnorm, coe_nnnorm, div_eq_mul_inv, div_eq_mul_inv, mul_pow]
  nlinarith [mul_nonneg h_step_30850 (mul_nonneg (pow_nonneg hq n') aux_sym_4352),
    mul_nonneg h_step_30850 (mul_nonneg hq (pow_nonneg hr1 n')),
    mul_nonneg h_step_45135 (add_nonneg (pow_nonneg hr1 n') aux_sym_4352),
    mul_nonneg h_step_30850 (mul_nonneg (pow_nonneg hq n') (pow_nonneg hr1 n')),
    mul_nonneg h_step_30850 (mul_nonneg hq aux_sym_4352)]

def aux_sym_5279 {Y : Type} (u : ℂ) : Option Y → ℂ := fun o => o.elim u fun _ => 0

def finsuppOptionDef_5 {Y : Type} (k : Unit →₀ ℕ) : Option Y →₀ ℕ := Finsupp.single none (k ())

def complexOptionDef_3 {Y : Type} (P : MvPowerSeries (Option Y) ℂ) : MvPowerSeries Unit ℂ :=
  fun k => P (finsuppOptionDef_5 k)

theorem aux_injective_lem_64 {Y : Type} : Function.Injective (finsuppOptionDef_5 (Y := Y)) := by
  intro k k' h
  have h1 : k () = k' () := by simpa [finsuppOptionDef_5] using DFunLike.congr_fun h none
  exact Finsupp.ext fun u => by cases u; exact h1

theorem eq_of_complex_lem_392 {Y : Type} [Fintype Y] (u : ℂ) (k : Unit →₀ ℕ) :
    aux_decl_790 (aux_sym_5279 (Y := Y) u) (finsuppOptionDef_5 k) = u ^ (k ()) := by
  simp [aux_decl_790, Fintype.prod_option, aux_sym_5279, finsuppOptionDef_5, Finsupp.single_apply]

theorem eq_of_complex_lem_1046 (v : Unit → ℂ) (k : Unit →₀ ℕ) : aux_decl_790 v k = v () ^ (k ()) := by
  simp [aux_decl_790]

theorem aux_lem_28898 {Y : Type} [Fintype Y] (P : MvPowerSeries (Option Y) ℂ) (u : ℂ) :
    ev P (aux_sym_5279 u) = ev (complexOptionDef_3 P) (fun _ => u) := by
  unfold ev aux_sym_6737
  rw [← (aux_injective_lem_64 (Y := Y)).tsum_eq (f := fun α => MvPowerSeries.coeff α P • aux_decl_790 (aux_sym_5279 u) α)]
  · refine tsum_congr fun k => ?_
    simp only [coeff_eq_of_complex_lem_7, complexOptionDef_3, eq_of_complex_lem_392, eq_of_complex_lem_1046]
  · intro α hα
    rw [Function.mem_support] at hα
    have hx : aux_decl_790 (aux_sym_5279 u) α ≠ 0 := fun h => hα (by simp only [h, smul_zero])
    have hz : ∀ y, α (some y) = 0 := by
      intro y; by_contra hy
      apply hx; unfold aux_decl_790
      exact Finset.prod_eq_zero (Finset.mem_univ (some y)) (by simp [aux_sym_5279, zero_pow hy])
    refine ⟨Finsupp.single () (α none), ?_⟩
    ext o; rcases o with _ | y
    · simp [finsuppOptionDef_5]
    · simp [finsuppOptionDef_5, hz y]

theorem option_eq_of_nnreal_lem {Y : Type} [Fintype Y] (ρ : ℝ≥0) (k : Unit →₀ ℕ) :
    wt (fun _ : Option Y => ρ) (finsuppOptionDef_5 k) = wt (fun _ => ρ) k := by
  simp [wt, Fintype.prod_option, finsuppOptionDef_5, Finsupp.single_apply]

theorem le_of_complex_nnreal_lem_5 {Y : Type} [Fintype Y] (ρ : ℝ≥0) (P : MvPowerSeries (Option Y) ℂ) :
    coeffSumDef_14 (fun _ => ρ) (complexOptionDef_3 P) ≤ coeffSumDef_14 (fun _ => ρ) P := by
  unfold coeffSumDef_14
  have := ENNReal.tsum_comp_le_tsum_of_injective (aux_injective_lem_64 (Y := Y))
    (fun α => (‖MvPowerSeries.coeff α P‖₊ : ℝ≥0∞) * wt (fun _ => ρ) α)
  simp only [option_eq_of_nnreal_lem] at this
  exact this

theorem coeff_finsupp_ne_zero_of_complex_lem (h_step_15347 : complexDef_247) (h_step_17124 : complexDef_580) (h_step_6863 : complexNormNnrealDef_3) (h_step_50471 : aux_sym_1229) (h_step_17565 : nhdsDef)
    {Y : Type} [Fintype Y] (P : (Option Y → ℂ) → ℂ) (μ : ℕ) (Ps : MvPowerSeries (Option Y) ℂ)
    (hPs : Ps ∈ complexNnrealDef (Option Y)) (hPe : P =ᶠ[𝓝 0] ev Ps) (hP : AnalyticAt ℂ P 0)
    (h_step_26621 : analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞)) :
    (∀ k < μ, MvPowerSeries.coeff (Finsupp.single none k) Ps = 0) ∧
      MvPowerSeries.coeff (Finsupp.single none μ) Ps ≠ 0 := by
  classical
  have aux_sym_8385 : Tendsto (aux_sym_5279 (Y := Y)) (𝓝 0) (𝓝 0) :=
    tendsto_nhds_lem_262 _ (fun x y => by funext o; rcases o with _ | y <;> simp [aux_sym_5279])
      (fun c x => by funext o; rcases o with _ | y <;> simp [aux_sym_5279])
  have h_step_32599 : AnalyticAt ℂ (fun u : ℂ => P (aux_sym_5279 u)) 0 :=
    AnalyticAt.comp (g := P) (f := aux_sym_5279) (x := 0)
      (by have h0 : aux_sym_5279 (Y := Y) 0 = 0 := (by funext o; rcases o with _ | y <;> rfl)
          rw [h0]; exact hP)
      (analytic_lem_2 _ (fun x y => by funext o; rcases o with _ | y <;> simp [aux_sym_5279])
        (fun c x => by funext o; rcases o with _ | y <;> simp [aux_sym_5279]) 0)
  obtain ⟨g, hg, hg0, aux_sym_1561⟩ := (h_step_32599.analyticOrderAt_eq_natCast).mp h_step_26621
  have hunit : Tendsto (fun v : Unit → ℂ => v ()) (𝓝 0) (𝓝 0) :=
    tendsto_nhds_lem_262 _ (fun _ _ => rfl) (fun _ _ => rfl)
  have hG : AnalyticAt ℂ (fun v : Unit → ℂ => g (v ())) 0 :=
    AnalyticAt.comp (g := g) (f := fun v : Unit → ℂ => v ()) (x := 0) hg
      (analytic_lem_2 _ (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨gt, hgt, h_step_54085⟩ := (h_step_50471 Unit _).mp hG
  obtain ⟨ρ₁, h_step_44265, h_step_2519⟩ := nnreal_le_of_complex_lem h_step_17124 (fun _ : Unit => gt) (fun _ => hgt)
  have h_step_38088 : gt ∈ aux_sym_7891 (fun _ : Unit => ρ₁) := h_step_2519 ρ₁ le_rfl ()
  set h_step_48237 : MvPowerSeries Unit ℂ := MvPowerSeries.monomial (Finsupp.single () μ) (1 : ℂ) with h_step_23603
  have hXB : h_step_48237 ∈ aux_sym_7891 (fun _ : Unit => ρ₁) := by
    show coeffSumDef_14 _ h_step_48237 < ⊤
    rw [h_step_23603, complex_eq_of_nnreal_lem]; exact lt_top_iff_ne_top.mpr (ne_of_nnreal_lem_2 _ _)
  have h_step_16032 := aux_mem_lem_17 h_step_15347 hXB h_step_38088
  have hq : complexOptionDef_3 Ps ∈ complexNnrealDef Unit := by
    obtain ⟨ρ₂, h_step_49900, h_step_17354⟩ := nnreal_le_of_complex_lem h_step_17124 (fun _ : Unit => Ps) (fun _ => hPs)
    exact mem_of_complex_nnreal_lem_2 h_step_49900 (lt_of_le_of_lt (le_of_complex_nnreal_lem_5 ρ₂ Ps) (h_step_17354 ρ₂ le_rfl ()))
  have heq : complexOptionDef_3 Ps = h_step_48237 * gt := by
    refine h_step_17565 _ hq _ (mem_of_complex_nnreal_lem_2 h_step_44265 h_step_16032) ?_
    have h1 : ∀ᶠ v in 𝓝 (0 : Unit → ℂ), P (aux_sym_5279 (v ())) = ev Ps (aux_sym_5279 (v ())) :=
      (aux_sym_8385.comp hunit).eventually hPe
    have h2 : ∀ᶠ v in 𝓝 (0 : Unit → ℂ), P (aux_sym_5279 (v ())) = (v () - 0) ^ μ • g (v ()) :=
      hunit.eventually aux_sym_1561
    filter_upwards [h1, h2, h_step_54085, eventually_lem_6 (E := Unit → ℂ) (ρ₁ : ℝ) (by exact_mod_cast h_step_44265)]
      with v hv1 aux_sym_3543 h_step_38136 h_step_4784
    have h_step_51869 : (fun _ : Unit => v ()) = v := by funext u; cases u; rfl
    have hy : ∀ i, ‖v i‖ ≤ ((fun _ : Unit => ρ₁) i : ℝ) := fun i => (norm_le_pi_norm v i).trans h_step_4784.le
    rw [(complex_norm_le_of_nnreal_lem h_step_6863 hy hXB h_step_38088).2.2.2.1, h_step_23603, aux_lem_29723, eq_of_complex_lem_1046, ← h_step_51869, ← aux_lem_28898, ← hv1, aux_sym_3543]
    simp only [sub_zero, smul_eq_mul, Finsupp.single_eq_same]
    rw [h_step_51869, ← h_step_38136]
  have hc : ∀ k, MvPowerSeries.coeff (Finsupp.single none k) Ps =
      MvPowerSeries.coeff (Finsupp.single () k) (h_step_48237 * gt) := by
    intro k; rw [← heq]
    show Ps (Finsupp.single none k) = Ps (finsuppOptionDef_5 (Finsupp.single () k))
    simp [finsuppOptionDef_5]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hc, h_step_23603, MvPowerSeries.coeff_monomial_mul, if_neg]
    rw [Finsupp.single_le_iff]; simpa using hk
  · rw [hc, h_step_23603, MvPowerSeries.coeff_monomial_mul, if_pos le_rfl, tsub_self, one_mul,
      ← coeff_eq_of_complex_lem_13, ← h_step_54085.self_of_nhds]
    exact hg0

def finsuppOptionDef {Y : Type} [Fintype Y] (γ : Y →₀ ℕ) (i : ℕ) : Option Y →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun o => o.elim i fun y => γ y)

theorem aux_sym_3737 {Y : Type} [Fintype Y] (γ : Y →₀ ℕ) (i : ℕ) (o : Option Y) :
    finsuppOptionDef γ i o = o.elim i fun y => γ y := rfl

def complexOptionDef_11 {Y : Type} [Fintype Y] (R : MvPowerSeries (Option Y) ℂ) (i : ℕ) : MvPowerSeries Y ℂ :=
  fun γ => R (finsuppOptionDef γ i)

theorem aux_injective_lem_195 {Y : Type} [Fintype Y] (i : ℕ) : Function.Injective fun γ : Y →₀ ℕ => finsuppOptionDef γ i := by
  intro γ γ' h
  exact Finsupp.ext fun y => by simpa [aux_sym_3737] using DFunLike.congr_fun h (some y)

theorem ennreal_nnreal_eq_lem_18 {Y : Type} [Fintype Y] (ρ : ℝ≥0) (γ : Y →₀ ℕ) (i : ℕ) :
    wt (fun _ : Option Y => ρ) (finsuppOptionDef γ i) = (ρ : ℝ≥0∞) ^ i * wt (fun _ => ρ) γ := by
  simp [wt, Fintype.prod_option, aux_sym_3737]

theorem eq_of_complex_option_lem_3 {Y : Type} [Fintype Y] (w : Option Y → ℂ) (γ : Y →₀ ℕ) (i : ℕ) :
    aux_decl_790 w (finsuppOptionDef γ i) = w none ^ i * aux_decl_790 (fun y => w (some y)) γ := by
  simp [aux_decl_790, Fintype.prod_option, aux_sym_3737]

theorem mem_of_complex_nnreal_lem_3 {Y : Type} [Fintype Y] {ρ : ℝ≥0} (hρ : 0 < ρ) (R : MvPowerSeries (Option Y) ℂ)
    (hR : R ∈ aux_sym_7891 (fun _ => ρ)) (i : ℕ) : complexOptionDef_11 R i ∈ aux_sym_7891 (fun _ => ρ) := by
  have h1 : (ρ : ℝ≥0∞) ^ i * coeffSumDef_14 (fun _ => ρ) (complexOptionDef_11 R i) ≤ coeffSumDef_14 (fun _ => ρ) R := by
    unfold coeffSumDef_14
    rw [← ENNReal.tsum_mul_left]
    have := ENNReal.tsum_comp_le_tsum_of_injective (aux_injective_lem_195 (Y := Y) i)
      (fun α => (‖MvPowerSeries.coeff α R‖₊ : ℝ≥0∞) * wt (fun _ => ρ) α)
    simp only [ennreal_nnreal_eq_lem_18] at this
    refine le_trans (le_of_eq (tsum_congr fun γ => ?_)) this
    simp only [coeff_eq_of_complex_lem_7, complexOptionDef_11]; ring
  have h2 : coeffSumDef_14 (fun _ => ρ) (complexOptionDef_11 R i) * (ρ : ℝ≥0∞) ^ i < ⊤ := by
    rw [mul_comm]; exact lt_of_le_of_lt h1 hR
  exact lt_of_ennreal_nnreal_lem_3 h2 (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hρ.ne'))

theorem sum_eq_of_complex_coeff_lem {Y : Type} [Fintype Y] (μ : ℕ) (R : MvPowerSeries (Option Y) ℂ)
    (hR : ∀ α : Option Y →₀ ℕ, μ ≤ α none → MvPowerSeries.coeff α R = 0) (w : Option Y → ℂ)
    (hs : ∀ i : Fin μ, HasSum (fun γ => MvPowerSeries.coeff γ (complexOptionDef_11 R i) • aux_decl_790 (fun y => w (some y)) γ)
      (ev (complexOptionDef_11 R i) (fun y => w (some y)))) :
    ev R w = ∑ i : Fin μ, ev (complexOptionDef_11 R i) (fun y => w (some y)) * w none ^ (i : ℕ) := by
  classical
  let F : Fin μ → (Option Y →₀ ℕ) → ℂ := fun i α =>
    if α none = (i : ℕ) then MvPowerSeries.coeff α R • aux_decl_790 w α else 0
  have hF : ∀ i : Fin μ, HasSum (F i) (ev (complexOptionDef_11 R i) (fun y => w (some y)) * w none ^ (i : ℕ)) := by
    intro i
    rw [← (aux_injective_lem_195 (Y := Y) i).hasSum_iff]
    · have h_step_55675 : (F i ∘ fun γ => finsuppOptionDef γ i) = fun γ =>
          (MvPowerSeries.coeff γ (complexOptionDef_11 R i) • aux_decl_790 (fun y => w (some y)) γ) * w none ^ (i : ℕ) := by
        funext γ
        simp only [F, Function.comp_apply, aux_sym_3737, Option.elim_none, if_true, coeff_eq_of_complex_lem_7, complexOptionDef_11,
          eq_of_complex_option_lem_3, smul_eq_mul]
        ring
      rw [h_step_55675]; exact (hs i).mul_right _
    · intro α hα
      simp only [F]
      split_ifs with h
      · exact absurd ⟨Finsupp.equivFunOnFinite.symm (fun y => α (some y)),
          Finsupp.ext fun o => by rcases o with _ | y <;> simp [aux_sym_3737, h]⟩ hα
      · rfl
  have aux_sym_3246 := hasSum_sum (s := Finset.univ) fun i _ => hF i
  unfold ev aux_sym_6737 at *
  rw [← aux_sym_3246.tsum_eq]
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

theorem aux_lem_3459 (aux_sym_10908 : complexDef_319) (h_step_15347 : complexDef_247) (h_step_17124 : complexDef_580) (h_step_6863 : complexNormNnrealDef_3) (h_step_50471 : aux_sym_1229) (h_step_17565 : nhdsDef)
    (h_step_40941 : complexCoeffFinsuppDef) : aux_sym_2662.F.complexAnalyticNhdsDef_2 := by
  intro Y _ P μ hP h_step_26621 f hf
  classical
  obtain ⟨Ps, hPs, hPe⟩ := (h_step_50471 _ P).mp hP
  obtain ⟨fs, aux_sym_6822, hfe⟩ := (h_step_50471 _ f).mp hf
  obtain ⟨hk, hμ⟩ := coeff_finsupp_ne_zero_of_complex_lem h_step_15347 h_step_17124 h_step_6863 h_step_50471 h_step_17565 P μ Ps hPs hPe hP h_step_26621
  obtain ⟨h, hh, hR⟩ := h_step_40941 Y Ps μ hPs hk hμ fs aux_sym_6822
  obtain ⟨ρ, hρ, h_step_3735⟩ := nnreal_le_of_complex_lem h_step_17124 ![Ps, fs, h]
    (fun i => by fin_cases i <;> simpa using ‹_›)
  have h_step_55255 : Ps ∈ aux_sym_7891 (fun _ => ρ) := by show coeffSumDef_14 _ _ < ⊤; simpa using h_step_3735 ρ le_rfl 0
  have hfB : fs ∈ aux_sym_7891 (fun _ => ρ) := by show coeffSumDef_14 _ _ < ⊤; simpa using h_step_3735 ρ le_rfl 1
  have h_step_37174 : h ∈ aux_sym_7891 (fun _ => ρ) := by show coeffSumDef_14 _ _ < ⊤; simpa using h_step_3735 ρ le_rfl 2
  set R := fs - h * Ps with h_step_40938
  have h_step_150 : h * Ps ∈ aux_sym_7891 (fun _ => ρ) := aux_mem_lem_17 h_step_15347 h_step_37174 h_step_55255
  have h_step_30675 : R ∈ aux_sym_7891 (fun _ => ρ) := aux_lem_378 aux_sym_10908 hfB h_step_150
  refine ⟨ev h, fun i => ev (complexOptionDef_11 R i), aux_sym_4205 h_step_50471 hh,
    fun i => aux_sym_4205 h_step_50471 (mem_of_complex_nnreal_lem_2 hρ (mem_of_complex_nnreal_lem_3 hρ R h_step_30675 i)), ?_⟩
  filter_upwards [hPe, hfe, eventually_lem_6 (E := Option Y → ℂ) (ρ : ℝ) (by exact_mod_cast hρ)]
    with w hw1 aux_sym_5848 h_step_26305
  have hy : ∀ o, ‖w o‖ ≤ ((fun _ : Option Y => ρ) o : ℝ) := fun o => (norm_le_pi_norm w o).trans h_step_26305.le
  have hy' : ∀ y, ‖w (some y)‖ ≤ ((fun _ : Y => ρ) y : ℝ) := fun y => hy (some y)
  have h_step_31253 := sum_eq_of_complex_coeff_lem μ R hR w
    (fun i => (complex_norm_le_of_nnreal_lem h_step_6863 hy' (mem_of_complex_nnreal_lem_3 hρ R h_step_30675 i) (mem_of_complex_nnreal_lem_3 hρ R h_step_30675 i)).1)
  have h_step_1247 : fs = R + h * Ps := (sub_add_cancel fs (h * Ps)).symm
  rw [aux_sym_5848, h_step_1247, (complex_norm_le_of_nnreal_lem h_step_6863 hy h_step_30675 h_step_150).2.2.1, (complex_norm_le_of_nnreal_lem h_step_6863 hy h_step_37174 h_step_55255).2.2.2.1, h_step_31253, hw1]
  ring

theorem complex_analytic_of_norm_lem_13 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : F → ℂ} (hg : AnalyticAt ℂ g 0) (L : E → F)
    (aux_sym_1264 : ∀ x y, L (x + y) = L x + L y) (aux_sym_2955 : ∀ (c : ℂ) x, L (c • x) = c • L x) :
    AnalyticAt ℂ (fun x => g (L x)) 0 := by
  have h0 : L 0 = 0 := by simpa using aux_sym_2955 0 0
  exact AnalyticAt.comp (g := g) (f := L) (x := 0) (by rw [h0]; exact hg) (analytic_lem_2 L aux_sym_1264 aux_sym_2955 0)

theorem lt_of_complex_nnreal_lem (aux_sym_7324 : complexSumDef_40) {Λ X : Type} [Fintype Λ] [Fintype X] {δ : ℝ≥0} (hδ : 0 < δ)
    (f : MvPowerSeries (Λ ⊕ X) ℂ) (hf : coeffSumDef_14 (fun _ => δ) f < ⊤) (β : X →₀ ℕ) :
    coeffSumDef_14 (fun _ => δ) (slice f β) < ⊤ := by
  have he : (Sum.elim (fun _ : Λ => δ) (fun _ : X => δ)) = fun _ => δ := by
    funext k; rcases k with i | i <;> rfl
  have hs := aux_sym_7324 Λ X (fun _ => δ) (fun _ => δ) f
  rw [he] at hs
  have h1 : coeffSumDef_14 (fun _ : Λ => δ) (slice f β) * wt (fun _ => δ) β ≤ coeffSumDef_14 (fun _ => δ) f := by
    rw [hs]
    exact ENNReal.le_tsum (f := fun β => coeffSumDef_14 (fun _ : Λ => δ) (slice f β) * wt (fun _ => δ) β) β
  exact lt_of_ennreal_nnreal_lem_3 (lt_of_le_of_lt h1 hf) (ne_zero_of_nnreal_lem_8 hδ β)

theorem aux_eq_lem_1951 {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (a : Λ) :
    auxDef_5687 γ β (Sum.inl a) = γ a := by
  simp [auxDef_5687, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply]

theorem aux_eq_lem_16129 {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (x : X) :
    auxDef_5687 γ β (Sum.inr x) = β x := by
  simp [auxDef_5687, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply]

theorem finsupp_eq_lem_70 {A B : Type} (β : A ⊕ B →₀ ℕ) (a : A) :
    (Finsupp.sumFinsuppEquivProdFinsupp β).1 a = β (Sum.inl a) := by
  simp [Finsupp.sumFinsuppEquivProdFinsupp_apply, Finsupp.comapDomain_apply]

theorem finsupp_eq_lem_141 {A B : Type} (β : A ⊕ B →₀ ℕ) (b : B) :
    (Finsupp.sumFinsuppEquivProdFinsupp β).2 b = β (Sum.inr b) := by
  simp [Finsupp.sumFinsuppEquivProdFinsupp_apply, Finsupp.comapDomain_apply]

theorem aux_eq_lem_14127 {Y R aux_sym_4414 : Type} (γ : Y ⊕ (R ⊕ aux_sym_4414) →₀ ℕ) (j : aux_sym_4414) :
    finsuppDef_5 γ j = γ (Sum.inr (Sum.inr j)) := by
  simp only [finsuppDef_5, finsupp_eq_lem_141]

open Classical in
theorem aux_sym_1302 {Λ X : Type} (a : MvPowerSeries Λ ℂ) (β : X →₀ ℕ) :
    slice (complexCoeffFinsuppDef_3 (X := X) a) β = if β = 0 then a else 0 := by
  classical
  funext γ
  simp only [slice, complexCoeffFinsuppDef_3, auxDef_5687, coeff_eq_of_complex_lem_7, Equiv.apply_symm_apply]
  split_ifs <;> rfl

theorem eq_of_complex_nnreal_lem_3 (aux_sym_7324 : complexSumDef_40) {Λ X : Type} [Fintype Λ] [Fintype X] (δ : ℝ≥0)
    (a : MvPowerSeries Λ ℂ) : coeffSumDef_14 (fun _ => δ) (complexCoeffFinsuppDef_3 (X := X) a) = coeffSumDef_14 (fun _ => δ) a := by
  classical
  have he : (Sum.elim (fun _ : Λ => δ) (fun _ : X => δ)) = fun _ => δ := by
    funext k; rcases k with i | i <;> rfl
  have hs := aux_sym_7324 Λ X (fun _ => δ) (fun _ => δ) (complexCoeffFinsuppDef_3 (X := X) a)
  rw [he] at hs
  rw [hs, tsum_eq_single 0]
  · simp [aux_sym_1302, wt]
  · intro b hb; simp [aux_sym_1302, hb, aux_sym_1570]

theorem eq_of_complex_lem_332 {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) : aux_sym_2662.F.mono v α = aux_decl_790 v α := by
  unfold aux_sym_2662.F.mono aux_decl_790
  rw [Finsupp.prod_fintype]
  intro i; simp

theorem eq_of_complex_lem_826 {I aux_sym_4414 : Type} [Fintype I] [Fintype aux_sym_4414] (t : I → ℂ) (ν : aux_sym_4414 → ℂ)
    (β : I ⊕ aux_sym_4414 →₀ ℕ) :
    aux_decl_790 (Sum.elim t ν) β = aux_sym_2662.F.mono t (Finsupp.sumFinsuppEquivProdFinsupp β).1 *
      aux_sym_2662.F.mono ν (Finsupp.sumFinsuppEquivProdFinsupp β).2 := by
  rw [eq_of_complex_lem_332, eq_of_complex_lem_332]
  simp only [aux_decl_790, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, finsupp_eq_lem_70, finsupp_eq_lem_141]

theorem eq_of_complex_lem_478 {Λ X : Type} [Fintype Λ] [Fintype X] (β : X →₀ ℕ) (l : Λ → ℂ) (x : X → ℂ) :
    ev (aux_sym_890 (Λ := Λ) β) (Sum.elim l x) = aux_decl_790 x β := by
  unfold aux_sym_890
  rw [aux_lem_29723]
  simp [aux_decl_790, Fintype.prod_sum_type, aux_eq_lem_1951, aux_eq_lem_16129]

theorem lt_of_nnreal_lem_17 {Λ X : Type} [Fintype Λ] [Fintype X] (δ : ℝ≥0) (β : X →₀ ℕ) :
    coeffSumDef_14 (fun _ => δ) (aux_sym_890 (Λ := Λ) β) < ⊤ := by
  unfold aux_sym_890
  rw [complex_eq_of_nnreal_lem]; exact lt_top_iff_ne_top.mpr (ne_of_nnreal_lem_2 _ _)

theorem finsupp_eq_lem_117 {σ τ : Type} (e : σ ≃ τ) (α : σ →₀ ℕ) :
    Finsupp.equivMapDomain e.symm (Finsupp.equivMapDomain e α) = α := by
  ext s; simp [Finsupp.equivMapDomain_apply]

theorem finsupp_eq_of_nnreal_lem {σ τ : Type} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (δ : ℝ≥0) (α : σ →₀ ℕ) :
    wt (fun _ => δ) (Finsupp.equivMapDomain e α) = wt (fun _ => δ) α := by
  unfold wt
  simp only [Finsupp.equivMapDomain_apply]
  exact Equiv.prod_comp e.symm (fun s => (δ : ℝ≥0∞) ^ α s)

theorem eq_of_complex_nnreal_lem {σ τ : Type} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (δ : ℝ≥0)
    (f : MvPowerSeries σ ℂ) : coeffSumDef_14 (fun _ => δ) (complexCoeffFinsuppDef_4 e f) = coeffSumDef_14 (fun _ => δ) f := by
  unfold coeffSumDef_14
  rw [← (Finsupp.domCongr e).toEquiv.tsum_eq]
  refine tsum_congr fun α => ?_
  have h1 : (Finsupp.domCongr e).toEquiv α = Finsupp.equivMapDomain e α := rfl
  rw [h1, finsupp_eq_of_nnreal_lem]
  simp only [coeff_eq_of_complex_lem_7, complexCoeffFinsuppDef_4, finsupp_eq_lem_117]

def auxDef_6960 (Λ I R aux_sym_4414 : Type) : (Λ ⊕ I) ⊕ (R ⊕ aux_sym_4414) ≃ (Λ ⊕ R) ⊕ (I ⊕ aux_sym_4414) where
  toFun := Sum.elim (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun i => Sum.inr (Sum.inl i)))
    (Sum.elim (fun k => Sum.inl (Sum.inr k)) (fun j => Sum.inr (Sum.inr j)))
  invFun := Sum.elim (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun k => Sum.inr (Sum.inl k)))
    (Sum.elim (fun i => Sum.inl (Sum.inr i)) (fun j => Sum.inr (Sum.inr j)))
  left_inv := by intro x; rcases x with (a | i) | (k | j) <;> rfl
  right_inv := by intro x; rcases x with (a | k) | (i | j) <;> rfl

def aux_sym_1184 {Λ R I aux_sym_4414 : Type} (w : (Λ → ℂ) × (R → ℂ) × (I → ℂ) × (aux_sym_4414 → ℂ)) :
    (Λ ⊕ R) ⊕ (I ⊕ aux_sym_4414) → ℂ :=
  Sum.elim (Sum.elim w.1 w.2.1) (Sum.elim w.2.2.1 w.2.2.2)

def complexDef_457 {Λ I aux_sym_4414 : Type} (v : (Λ ⊕ I) ⊕ aux_sym_4414 → ℂ) : (Λ → ℂ) × (I → ℂ) × (aux_sym_4414 → ℂ) :=
  (fun a => v (Sum.inl (Sum.inl a)), fun i => v (Sum.inl (Sum.inr i)), fun j => v (Sum.inr j))

def AuxNs382 {Λ R I aux_sym_4414 : Type} (w : (Λ → ℂ) × (R → ℂ) × (I → ℂ) × (aux_sym_4414 → ℂ)) : (Λ ⊕ I) ⊕ aux_sym_4414 → ℂ :=
  Sum.elim (Sum.elim w.1 w.2.2.1) w.2.2.2

theorem aux_lem_6970 (aux_sym_10908 : complexDef_319) (h_step_15347 : complexDef_247) (h_step_17124 : complexDef_580) (h_step_6863 : complexNormNnrealDef_3) (h_step_50471 : aux_sym_1229) (aux_sym_7324 : complexSumDef_40)
    (h_step_41213 : complexNormNnrealDef_2) (h_step_6836 : aux_sym_5200) (h_step_48128 : aux_sym_5329) : aux_sym_2662.F.complexAnalyticEventuallyDef_6 := by
  intro Λ I aux_sym_4414 _ _ _ ℓ lt hlt aux_sym_1264 h0 κ
  classical
  obtain ⟨r, β, β', hββ', h_step_39478⟩ := h_step_48128 (Λ ⊕ I) aux_sym_4414 ℓ lt hlt aux_sym_1264 h0 κ
  refine ⟨r, β, β', hββ', ?_⟩
  intro Φ hΦ
  have h_step_43071 : AnalyticAt ℂ (fun v => Φ (complexDef_457 v)) 0 :=
    AnalyticAt.comp (g := Φ) (f := complexDef_457) (x := 0) hΦ
      (analytic_lem_2 (complexDef_457 (Λ := Λ) (I := I) (aux_sym_4414 := aux_sym_4414)) (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨h_step_34791, hΦs, h_step_15869⟩ := (h_step_50471 _ _).mp h_step_43071
  obtain ⟨h_step_23591, h_step_47982, h_step_55336, h_step_27433, h_step_37869, h_step_48529, aux_sym_2359, heval⟩ := h_step_39478 h_step_34791 hΦs
  set Ψ : MvPowerSeries ((Λ ⊕ Fin r) ⊕ (I ⊕ aux_sym_4414)) ℂ := complexCoeffFinsuppDef_4 (auxDef_6960 Λ I (Fin r) aux_sym_4414) h_step_23591 with hΨ
  have h_step_27615 : Ψ ∈ complexNnrealDef _ := by
    obtain ⟨δ, hδ, h_step_23885⟩ := nnreal_le_of_complex_lem h_step_17124 (fun _ : Unit => h_step_23591) (fun _ => h_step_47982)
    exact mem_of_complex_nnreal_lem_2 hδ (by rw [hΨ, eq_of_complex_nnreal_lem]; exact h_step_23885 δ le_rfl ())
  obtain ⟨A, U, hA, hU, h_step_31253⟩ := h_step_6836 (Λ ⊕ Fin r) (I ⊕ aux_sym_4414) Ψ h_step_27615
  obtain ⟨δ, hδ, h_step_23885⟩ := nnreal_le_of_complex_lem h_step_17124
    (fun o : Option A => o.elim Ψ fun b => U b.1)
    (fun o => by
      rcases o with _ | b
      · exact h_step_27615
      · exact (hU b.1 b.2).1)
  have h_step_8754 : Ψ ∈ aux_sym_7891 (fun _ => δ) := h_step_23885 δ le_rfl none
  have h_step_6070 : ∀ b ∈ A, U b ∈ aux_sym_7891 (fun _ => δ) := fun b hb => h_step_23885 δ le_rfl (some ⟨b, hb⟩)
  have h_step_39917 : ∀ b, slice Ψ b ∈ aux_sym_7891 (fun _ => δ) := fun b => lt_of_complex_nnreal_lem aux_sym_7324 hδ Ψ h_step_8754 b
  have h_step_48075 : ∀ b, complexCoeffFinsuppDef_3 (X := I ⊕ aux_sym_4414) (slice Ψ b) ∈ aux_sym_7891 (fun _ => δ) := fun b => by
    show coeffSumDef_14 _ _ < ⊤; rw [eq_of_complex_nnreal_lem_3 aux_sym_7324]; exact h_step_39917 b
  have h_step_45567 : ∀ b : I ⊕ aux_sym_4414 →₀ ℕ, aux_sym_890 (Λ := Λ ⊕ Fin r) b ∈ aux_sym_7891 (fun _ => δ) :=
    fun b => lt_of_nnreal_lem_17 δ b
  have h_step_10547 : ∀ b ∈ A, complexCoeffFinsuppDef_3 (X := I ⊕ aux_sym_4414) (slice Ψ b) * aux_sym_890 b * U b ∈ aux_sym_7891 (fun _ => δ) :=
    fun b hb => aux_mem_lem_17 h_step_15347 (aux_mem_lem_17 h_step_15347 (h_step_48075 b) (h_step_45567 b)) (h_step_6070 b hb)
  refine ⟨A.map Finsupp.sumFinsuppEquivProdFinsupp.toEmbedding,
    fun q p => ev (slice Ψ (Finsupp.sumFinsuppEquivProdFinsupp.symm q)) (Sum.elim p.1 p.2),
    fun q w => ev (U (Finsupp.sumFinsuppEquivProdFinsupp.symm q)) (aux_sym_1184 w), ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨aux_sym_1323, aux_sym_1386, rfl⟩ := hx
    obtain ⟨aux_sym_1492, aux_sym_5010, rfl⟩ := hy
    obtain ⟨aux_sym_8407, hb1, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp aux_sym_1386)
    obtain ⟨aux_sym_6691, hb2, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp aux_sym_5010)
    simp only [Equiv.toEmbedding_apply] at hxy ⊢
    have hnz : ∀ b ∈ A, ∃ γ : (Λ ⊕ I) ⊕ (Fin r ⊕ aux_sym_4414) →₀ ℕ, MvPowerSeries.coeff γ h_step_23591 ≠ 0 ∧
        finsuppDef_5 γ = (Finsupp.sumFinsuppEquivProdFinsupp b).2 := by
      intro b hb
      have aux_sym_8036 := hA b hb
      obtain ⟨h_step_18614, h_step_29846⟩ : ∃ h_step_18614, slice Ψ b h_step_18614 ≠ 0 := by
        by_contra hc; push Not at hc; exact aux_sym_8036 (funext hc)
      refine ⟨Finsupp.equivMapDomain (auxDef_6960 Λ I (Fin r) aux_sym_4414).symm (auxDef_5687 h_step_18614 b), h_step_29846, ?_⟩
      ext j
      rw [aux_eq_lem_14127, finsupp_eq_lem_141, Finsupp.equivMapDomain_apply, Equiv.symm_symm]
      exact aux_eq_lem_16129 h_step_18614 b (Sum.inr j)
    obtain ⟨h_step_37974, h1, e1⟩ := hnz aux_sym_8407 hb1
    obtain ⟨h_step_44019, h2, e2⟩ := hnz aux_sym_6691 hb2
    rw [← e1, ← e2] at hxy ⊢
    exact h_step_55336 h_step_37974 h_step_44019 h1 h2 hxy
  · intro q hq
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hq
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    refine ⟨complex_analytic_of_norm_lem_13 (aux_sym_4205 h_step_50471 (mem_of_complex_nnreal_lem_2 hδ (h_step_39917 b)))
        (fun p : (Λ → ℂ) × (Fin r → ℂ) => Sum.elim p.1 p.2)
        (fun x y => by funext k; rcases k with i | i <;> rfl)
        (fun c x => by funext k; rcases k with i | i <;> rfl),
      complex_analytic_of_norm_lem_13 (aux_sym_4205 h_step_50471 (hU b hb).1) aux_sym_1184
        (fun x y => by funext k; rcases k with (i | i) | (i | i) <;> rfl)
        (fun c x => by funext k; rcases k with (i | i) | (i | i) <;> rfl), ?_⟩
    have hc0 : aux_sym_1184 (0 : (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (aux_sym_4414 → ℂ)) = 0 := by
      funext k; rcases k with (i | i) | (i | i) <;> rfl
    show ev (U b) (aux_sym_1184 0) = 1
    rw [hc0, coeff_eq_of_complex_lem_13]
    have h1 : MvPowerSeries.coeff (auxDef_5687 0 0) (U b) =
        MvPowerSeries.coeff 0 (1 : MvPowerSeries ((Λ ⊕ Fin r) ⊕ (I ⊕ aux_sym_4414)) ℂ) :=
      congrFun (hU b hb).2 0
    have hs0 : auxDef_5687 (0 : Λ ⊕ Fin r →₀ ℕ) (0 : I ⊕ aux_sym_4414 →₀ ℕ) = 0 := by simp [auxDef_5687]
    rw [hs0] at h1
    rw [h1]; simp
  · have aux_sym_9303 : Tendsto (AuxNs382 (Λ := Λ) (R := Fin r) (I := I) (aux_sym_4414 := aux_sym_4414)) (𝓝 0) (𝓝 0) :=
      tendsto_nhds_lem_262 _ (fun x y => by funext k; rcases k with (i | i) | i <;> rfl)
        (fun c x => by funext k; rcases k with (i | i) | i <;> rfl)
    have h_step_2205 := aux_sym_9303.eventually h_step_15869
    have hε : 0 < min (min (h_step_27433 : ℝ) ((h_step_27433 : ℝ) ^ aux_sym_2359)) (δ : ℝ) := by
      have : (0 : ℝ) < h_step_27433 := by exact_mod_cast h_step_37869
      have : (0 : ℝ) < δ := by exact_mod_cast hδ
      positivity
    filter_upwards [h_step_2205, eventually_lem_6 (E := (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (aux_sym_4414 → ℂ)) _ hε]
      with w hw1 aux_sym_5848 hrel
    rcases w with ⟨a, l, t, ν⟩
    have n1 : ‖a‖ ≤ ‖(a, l, t, ν)‖ := norm_fst_le (a, l, t, ν)
    have aux_sym_6544 : ‖l‖ ≤ ‖(a, l, t, ν)‖ := (norm_fst_le (l, t, ν)).trans (norm_snd_le (a, l, t, ν))
    have aux_sym_1186 : ‖t‖ ≤ ‖(a, l, t, ν)‖ :=
      ((norm_fst_le (t, ν)).trans (norm_snd_le (l, t, ν))).trans (norm_snd_le (a, l, t, ν))
    have aux_sym_9071 : ‖ν‖ ≤ ‖(a, l, t, ν)‖ :=
      ((norm_snd_le (t, ν)).trans (norm_snd_le (l, t, ν))).trans (norm_snd_le (a, l, t, ν))
    have hm1 : ‖(a, l, t, ν)‖ < h_step_27433 :=
      lt_of_lt_of_le aux_sym_5848 ((min_le_left _ _).trans (min_le_left _ _))
    have aux_sym_3668 : ‖(a, l, t, ν)‖ < (h_step_27433 : ℝ) ^ aux_sym_2359 :=
      lt_of_lt_of_le aux_sym_5848 ((min_le_left _ _).trans (min_le_right _ _))
    have aux_sym_1236 : ‖(a, l, t, ν)‖ < δ := lt_of_lt_of_le aux_sym_5848 (min_le_right _ _)
    have h_step_21241 := heval (Sum.elim a t) l ν
      (fun k => by
        rcases k with i | i
        · exact lt_of_le_of_lt ((norm_le_pi_norm a i).trans n1) hm1
        · exact lt_of_le_of_lt ((norm_le_pi_norm t i).trans aux_sym_1186) hm1)
      (fun j => lt_of_le_of_lt ((norm_le_pi_norm ν j).trans aux_sym_9071) hm1)
      (fun i => ((norm_le_pi_norm l i).trans aux_sym_6544).trans aux_sym_3668.le)
      (fun i => by rw [← eq_of_complex_lem_332, ← eq_of_complex_lem_332]; exact hrel i)
    have h_step_48792 : ∀ k, ‖aux_sym_1184 (a, l, t, ν) k‖ ≤ ((fun _ => δ) k : ℝ) := by
      intro k; rcases k with (i | i) | (i | i)
      · exact ((norm_le_pi_norm a i).trans n1).trans aux_sym_1236.le
      · exact ((norm_le_pi_norm l i).trans aux_sym_6544).trans aux_sym_1236.le
      · exact ((norm_le_pi_norm t i).trans aux_sym_1186).trans aux_sym_1236.le
      · exact ((norm_le_pi_norm ν i).trans aux_sym_9071).trans aux_sym_1236.le
    have h_step_47780 : ev Ψ (aux_sym_1184 (a, l, t, ν)) = ev h_step_23591 (Sum.elim (Sum.elim a t) (Sum.elim l ν)) := by
      rw [hΨ, h_step_41213.2.2]
      congr 1
      funext k; rcases k with (i | i) | (i | i) <;> rfl
    have h_step_53744 : ev Ψ (aux_sym_1184 (a, l, t, ν)) = ∑ b ∈ A, ev (slice Ψ b) (Sum.elim a l) *
        aux_decl_790 (Sum.elim t ν) b * ev (U b) (aux_sym_1184 (a, l, t, ν)) := by
      conv_lhs => rw [h_step_31253]
      rw [sum_eq_of_complex_norm_lem_2 aux_sym_10908 h_step_6863 h_step_48792 A (fun b => complexCoeffFinsuppDef_3 (X := I ⊕ aux_sym_4414) (slice Ψ b) * aux_sym_890 b * U b)
        h_step_10547]
      refine Finset.sum_congr rfl fun b hb => ?_
      beta_reduce
      rw [(complex_norm_le_of_nnreal_lem h_step_6863 h_step_48792 (aux_mem_lem_17 h_step_15347 (h_step_48075 b) (h_step_45567 b)) (h_step_6070 b hb)).2.2.2.1,
        (complex_norm_le_of_nnreal_lem h_step_6863 h_step_48792 (h_step_48075 b) (h_step_45567 b)).2.2.2.1]
      congr 2
      · exact h_step_41213.2.1 (Λ ⊕ Fin r) (I ⊕ aux_sym_4414) (slice Ψ b) (Sum.elim a l) (Sum.elim t ν)
      · exact eq_of_complex_lem_478 b (Sum.elim a l) (Sum.elim t ν)
    show Φ (a, t, ν) = _
    rw [Finset.sum_map]
    have h_step_6783 : Φ (a, t, ν) = ev h_step_34791 (Sum.elim (Sum.elim a t) ν) := hw1
    rw [h_step_6783, ← h_step_21241, ← h_step_47780, h_step_53744]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply, eq_of_complex_lem_826]
    ring

end

end aux_sym_2662.B.MatrixFinrankNs2

namespace aux_sym_2662.B

theorem aux_lem_1730 : aux_sym_2662.B.AuxNs5739 := by
  intro aux_sym_10908 h_step_15347 h_step_17124 h_step_13011 h_step_6863 h_step_50471 h_step_17565 aux_sym_3225 aux_sym_7324 h_step_17845 h_step_41213 h_step_31979 h_step_39436 h_step_40941 h_step_17427 h_step_28404 h_step_6836 h_step_48128
    h_step_41039 h_step_38565
  exact ⟨MatrixFinrankNs2.aux_lem_3459 aux_sym_10908 h_step_15347 h_step_17124 h_step_6863 h_step_50471 h_step_17565 h_step_40941,
    MatrixFinrankNs2.aux_lem_6970 aux_sym_10908 h_step_15347 h_step_17124 h_step_6863 h_step_50471 aux_sym_7324 h_step_41213 h_step_6836 h_step_48128,
    MatrixFinrankNs2.aux_lem_5639 aux_sym_10908 h_step_17124 h_step_6863 h_step_50471 aux_sym_3225 aux_sym_7324 h_step_41213, MatrixFinrankNs2.aux_lem_6596 h_step_41039, h_step_38565⟩

end aux_sym_2662.B

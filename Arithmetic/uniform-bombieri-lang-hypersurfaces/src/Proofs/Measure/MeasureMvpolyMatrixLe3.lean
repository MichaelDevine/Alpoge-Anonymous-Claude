import Proofs.General.AuxLemmas649
import Proofs.Measure.MeasureIntegralComplexEq
import Proofs.Measure.MeasureMvpolyMatrixEq13
import Proofs.Measure.MeasureMvpolyMatrixLe2
import Proofs.Measure.MeasureIntegralComplex2
import Proofs.Measure.MeasureIntegralComplex9

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs3546
open aux_sym_5167.AuxNs5459.AuxNs376.AuxNs3344.AuxNs3546

namespace aux_sym_5167.AuxNs5459.AuxNs376

variable {N n : ℕ}

private theorem norm_le_lem_264 {P : ℕ} (u v : AuxStruct22 P) : ‖u ⬝ᵥ v‖ ≤ P * (‖u‖ * ‖v‖) := by
  unfold dotProduct
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖u i * v i‖ ≤ ∑ _i : Fin P, ‖u‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (norm_nonneg _) (norm_nonneg _)
    _ = P * (‖u‖ * ‖v‖) := by simp

private theorem lin_indep_complex_of_norm_lem {m P : ℕ} (l w v : Fin m → AuxStruct22 P) (A ε : ℝ)
    (hl : ∀ a, ‖l a‖ ≤ A) (h_step_35907 : ∀ a b, l a ⬝ᵥ w b = if a = b then 1 else 0)
    (aux_sym_6589 : ∀ b, ‖w b - v b‖ ≤ ε) (hA : 0 ≤ A) (h_step_41736 : m * (P * (A * ε)) ≤ 1 / 2) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h_step_2030 : ∀ a, g a = ∑ b, g b * (l a ⬝ᵥ (w b - v b)) := by
    intro a
    have h1 : l a ⬝ᵥ (∑ b, g b • v b) = 0 := by rw [hg, dotProduct_zero]
    rw [dotProduct_sum] at h1
    simp only [dotProduct_smul, smul_eq_mul] at h1
    simp only [dotProduct_sub, mul_sub, Finset.sum_sub_distrib, h1, sub_zero, h_step_35907]
    simp
  have hb : ∀ a, ‖g a‖ ≤ ‖g‖ / 2 := by
    intro a
    rw [h_step_2030 a]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ b, ‖g b * (l a ⬝ᵥ (w b - v b))‖ ≤ ∑ _b : Fin m, ‖g‖ * (P * (A * ε)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [norm_mul]
          refine mul_le_mul (norm_le_pi_norm g b) ?_ (norm_nonneg _) (norm_nonneg _)
          refine (norm_le_lem_264 _ _).trans ?_
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hl a) (aux_sym_6589 b) (norm_nonneg _) hA) (Nat.cast_nonneg _)
      _ = ‖g‖ * (m * (P * (A * ε))) := by simp; ring
      _ ≤ ‖g‖ * (1 / 2) := mul_le_mul_of_nonneg_left h_step_41736 (norm_nonneg _)
      _ = ‖g‖ / 2 := by ring
  have hg0 : ‖g‖ ≤ ‖g‖ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 hb
  have h_step_5611 : ‖g‖ = 0 := le_antisymm (by linarith [norm_nonneg g]) (norm_nonneg g)
  intro a
  have := norm_le_pi_norm g a
  rw [h_step_5611] at this
  exact norm_le_zero_iff.1 this

private theorem continuous_lem_145 (C : Pair N n) :
    Continuous (fun p : AuxStruct22 N × (Fin n → AuxStruct22 C.R) => C.aux_sym_77 p.1 p.2) := by
  refine continuous_pi fun b => ?_
  refine Fin.cases ?_ (fun j => ?_) b
  · simp only [Pair.aux_sym_77, Fin.cons_zero]
    exact continuous_pi fun a => (MvPolynomial.continuous_eval _).comp continuous_fst
  · simp only [Pair.aux_sym_77, Fin.cons_succ]
    refine continuous_pi fun l => ?_
    simp only [aux_decl_119]
    refine continuous_finsetSum _ fun i _ => ?_
    have h1 : Continuous fun a : AuxStruct22 N × (Fin n → AuxStruct22 C.R) => a.2 j i := by fun_prop
    exact h1.mul ((MvPolynomial.continuous_eval (C.value i l)).comp continuous_fst)

private theorem complex_dist_le_lem_4 (C : Pair N n) (ρ T : ℝ) (hρ : 0 < ρ) :
    ∃ s₁ > 0, s₁ ≤ ρ ∧ ∀ (X : ℂ → AuxStruct22 N) c L (V : ℂ → AuxStruct22 N) Y, C.complexDistDef_11 T X c L → integralComplexDerivDef_12 T V →
      C.aux_decl_738 ρ T X V Y → ∀ t ∈ ball (0 : ℂ) s₁, ∀ z ∈ closedBall (0 : ℂ) 1, C.AuxNs146 (Y t z) (c z) := by
  set T₁ : ℝ := max T 1 with hT₁
  have h_step_19271 : 1 ≤ T₁ := le_max_right _ _
  have h_step_42665 : 0 < T₁ := by linarith
  have h_step_13033 : T ≤ T₁ := le_max_left _ _
  set ε : ℝ := 1 / (2 * (((n : ℝ) + 1) * (((C.P : ℝ) + 1) * T₁))) with hε
  have h_step_49640 : 0 < ε := by positivity
  have h_step_41736 : ((n + 1 : ℕ) : ℝ) * ((C.P : ℝ) * (T₁ * ε)) ≤ 1 / 2 := by
    have h1 : ((n + 1 : ℕ) : ℝ) * ((C.P : ℝ) * (T₁ * ε)) ≤ ((n : ℝ) + 1) * (((C.P : ℝ) + 1) * T₁) * ε := by
      push_cast
      have : (C.P : ℝ) * (T₁ * ε) ≤ ((C.P : ℝ) + 1) * T₁ * ε := by nlinarith
      nlinarith
    have h2 : ((n : ℝ) + 1) * (((C.P : ℝ) + 1) * T₁) * ε = 1 / 2 := by
      rw [hε]; field_simp
    linarith
  set S := closedBall (0 : AuxStruct22 N × (Fin n → AuxStruct22 C.R)) (T₁ + 1) with hS
  obtain ⟨δ₁, hδ₁, hU⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous (continuous_lem_145 C).continuousOn) ε h_step_49640
  set s₁ : ℝ := min (min ρ 1) (min δ₁ 1 / (3 * T₁)) with hs₁
  have h_step_44972 : 0 < s₁ := lt_min (lt_min hρ one_pos) (by positivity)
  refine ⟨s₁, h_step_44972, (min_le_left _ _).trans (min_le_left _ _), ?_⟩
  intro X c L V Y hX hV hY t ht z hz
  have ht' : ‖t‖ < s₁ := by simpa using ht
  have h_step_30321 : ‖t‖ < ρ := ht'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have aux_sym_799 : ‖t‖ < 1 := ht'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h_step_54808 : 3 * T₁ * ‖t‖ < min δ₁ 1 := by
    have h := ht'.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  have aux_sym_8993 : t ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff]; exact h_step_30321
  obtain ⟨h_step_11579, W, R, hW, hR⟩ := hY
  obtain ⟨h_step_17170, h_step_39829, -⟩ := hR t aux_sym_8993
  have h_step_48588 : ‖X z‖ ≤ T₁ := (hX.2.1.2.1 z hz).trans h_step_13033
  have hcz : ‖c z‖ ≤ T₁ := (hX.2.2.1.2.1 z hz).trans h_step_13033
  have h_step_2787 : ‖V z‖ ≤ T₁ := (hV.2.1 z hz).trans h_step_13033
  have h_step_52757 : ‖W z‖ ≤ T₁ := (hW.2.1 z hz).trans h_step_13033
  have h_step_10338 : ‖R t z‖ ≤ T₁ := (h_step_17170.2.1 z hz).trans h_step_13033
  have hdiff : ‖Y t z - X z‖ ≤ 3 * T₁ * ‖t‖ := by
    rw [h_step_39829 z hz]
    have heq : X z + t • V z + t ^ 2 • W z + t ^ 3 • R t z - X z = t • V z + t ^ 2 • W z + t ^ 3 • R t z := by
      abel
    rw [heq]
    have h0 : 0 ≤ ‖t‖ := norm_nonneg _
    have h2 : ‖t‖ ^ 2 ≤ ‖t‖ := by nlinarith
    have h3 : ‖t‖ ^ 3 ≤ ‖t‖ := by nlinarith
    calc ‖t • V z + t ^ 2 • W z + t ^ 3 • R t z‖ ≤ ‖t‖ * T₁ + ‖t‖ ^ 2 * T₁ + ‖t‖ ^ 3 * T₁ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [norm_smul]; exact mul_le_mul_of_nonneg_left h_step_2787 h0
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left h_step_52757 (by positivity)
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left h_step_10338 (by positivity)
      _ ≤ 3 * T₁ * ‖t‖ := by nlinarith
  have aux_sym_1538 : ‖Y t z - X z‖ < δ₁ := by linarith [min_le_left δ₁ 1]
  have aux_sym_5488 : ‖Y t z - X z‖ < 1 := by linarith [min_le_right δ₁ 1]
  have h_step_53824 : (X z, c z) ∈ S := by
    rw [hS, mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (by linarith) (by linarith)
  have h_step_13063 : (Y t z, c z) ∈ S := by
    rw [hS, mem_closedBall, dist_zero_right, Prod.norm_def]
    refine max_le ?_ (by linarith)
    have := norm_le_insert' (Y t z) (X z)
    linarith
  have hdist : dist (X z, c z) (Y t z, c z) < δ₁ := by
    rw [Prod.dist_eq, dist_self, dist_eq_norm, norm_sub_rev]
    exact max_lt aux_sym_1538 hδ₁
  have h_step_18966 := hU _ h_step_53824 _ h_step_13063 hdist
  rw [dist_eq_norm] at h_step_18966
  refine ⟨(h_step_11579 t aux_sym_8993 z hz).2, ?_⟩
  refine lin_indep_complex_of_norm_lem (L z) (C.aux_sym_77 (X z) (c z)) (C.aux_sym_77 (Y t z) (c z)) T₁ ε
    (fun a => (norm_le_pi_norm (L z) a).trans ((hX.2.2.2.2.1 z hz).trans h_step_13033)) (hX.1 z hz).2
    (fun b => ?_) h_step_42665.le h_step_41736
  have := norm_le_pi_norm (C.aux_sym_77 (X z) (c z) - C.aux_sym_77 (Y t z) (c z)) b
  rw [Pi.sub_apply] at this
  exact this.trans h_step_18966.le

private theorem aux_eq_lem_9692 (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ) (y V : AuxStruct22 N) (r : ℝ) :
    C.aux_sym_198 δ φ y (r • V) = r ^ 2 * C.aux_sym_198 δ φ y V := by
  unfold aux_sym_1527.aux_sym_198
  rw [MeasureMvpolyNs.eq_of_matrix_complex_lem_77, MeasureMvpolyNs.aux_eq_lem_6773, MeasureMvpolyNs.eq_of_complex_norm_lem_10]
  ring

theorem aux_lem_31629 : AuxNs3546 := by
  intro hG h_step_52494 aux_sym_7773 aux_sym_2575 N n C δ φ ρ T hφ hρ η hη
  obtain ⟨ρ₁, h_step_44265, h_step_37489, aux_sym_2060⟩ := complex_dist_le_lem_4 C.toPair ρ T hρ
  obtain ⟨s₀, hs₀, aux_sym_4336⟩ := MeasureMvpolyNs4.complex_deriv_le_lem_9 aux_sym_2575 C δ φ ρ T hφ hρ η hη
  have h_step_15572 := (aux_sym_2575 N n C δ φ hφ).2.2.2
  have h_step_3715 := (aux_sym_2575 N n C δ φ hφ).2.2.1
  filter_upwards [Ioo_mem_nhdsGT (lt_min h_step_44265 hs₀)] with s hs
  intro X c L V Y hX hV hY
  have hs0 : 0 < s := hs.1
  have h_step_24225 : s < ρ₁ := hs.2.trans_le (min_le_left _ _)
  have h_step_12654 : s < s₀ := hs.2.trans_le (min_le_right _ _)
  have hb := aux_sym_2060 X c L V Y hX hV hY
  have h_step_44786 : ball (0 : ℂ) ρ₁ ⊆ ball (0 : ℂ) ρ := ball_subset_ball h_step_37489
  obtain ⟨W, R, -, h_step_16686⟩ := hY.2
  have h_step_11579 : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) :=
    fun t ht z hz => (hY.1 t (h_step_44786 ht) z hz).1
  have h_step_33655 : ∀ t ∈ ball (0 : ℂ) ρ₁, Y t 0 = X 0 := fun t ht => (h_step_16686 t (h_step_44786 ht)).2.2.1
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ₁ := mem_ball_self h_step_44265
  have hYX : ∀ z ∈ closedBall (0 : ℂ) 1, Y 0 z = X z := fun z hz => by
    simpa using (h_step_16686 0 (h_step_44786 h0)).2.1 z hz
  have hcan : AnalyticOnNhd ℂ c (closedBall 0 1) := hX.2.2.1.1
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ → ℝ, P = fun t z => C.aux_sym_1459 δ φ (Y t z) (c z) := ⟨_, rfl⟩
  have hchar : ∀ t ∈ ball (0 : ℂ) ρ₁, C.integralComplexDerivDef_2 δ φ (Y t) =
      Real.circleAverage (P t) 0 1 - C.aux_sym_1459 δ φ (X 0) (c 0) := by
    intro t ht
    subst hP
    rw [h_step_15572 (Y t) c (fun z hz => (h_step_11579 t ht z hz).comp (analyticAt_const.prod analyticAt_id)) hcan
      (fun z hz => hb t ht z hz), h_step_33655 t ht]
  have h_step_44286 : C.integralComplexDerivDef_2 δ φ X = Real.circleAverage (P 0) 0 1 - C.aux_sym_1459 δ φ (X 0) (c 0) := by
    subst hP
    rw [h_step_15572 X c hX.2.1.1 hcan (fun z hz => by rw [← hYX z hz]; exact hb 0 h0 z hz)]
    congr 1
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [abs_one] at hz
    simp only [hYX z (sphere_subset_closedBall hz)]
  have h_step_42936 : ∀ p ∈ closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1, p.1 ∈ ball (0 : ℂ) ρ₁ ∧ p.2 ∈ closedBall (0 : ℂ) 1 :=
    fun p hp => ⟨closedBall_subset_ball h_step_24225 hp.1, sphere_subset_closedBall hp.2⟩
  have hPc : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1) := by
    subst hP
    exact MeasureMvpolyNs4.continuous_of_complex_lem_27 h_step_52494 C.toPair δ φ hφ _ Y c
      (fun p hp => (h_step_11579 p.1 (h_step_42936 p hp).1 p.2 (h_step_42936 p hp).2).continuousAt.continuousWithinAt)
      (fun p hp => ((hcan p.2 (h_step_42936 p hp).2).continuousAt.comp continuous_snd.continuousAt).continuousWithinAt)
      (fun p hp => hb p.1 (h_step_42936 p hp).1 p.2 (h_step_42936 p hp).2)
  have habs : |s| = s := abs_of_pos hs0
  have h_step_32348 : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (sphere (0 : ℂ) |s| ×ˢ sphere (0 : ℂ) 1) :=
    hPc.mono (prod_mono (by rw [habs]; exact sphere_subset_closedBall) le_rfl)
  obtain ⟨hint, hswap⟩ := MeasureIntegralNs16.of_complex_continuous_lem_4 P s h_step_32348
  have h_step_14816 := MeasureIntegralNs9.of_complex_continuous_lem_9 P s h_step_32348
  have h_step_27049 : ContinuousOn (P 0) (sphere (0 : ℂ) 1) :=
    hPc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨mem_closedBall_self hs0.le, hz⟩)
  have h_step_32763 := MeasureMvpolyNs4.continuous_of_complex_lem_36 aux_sym_2575 C δ φ T hφ X c L V hX hV
  have hK : EqOn (fun t => C.integralComplexDerivDef_2 δ φ (Y t))
      (fun t => Real.circleAverage (P t) 0 1 - C.aux_sym_1459 δ φ (X 0) (c 0)) (sphere (0 : ℂ) |s|) := by
    intro t ht
    rw [habs] at ht
    exact hchar t (sphere_subset_ball h_step_24225 ht)
  have h_step_24071 : CircleIntegrable (fun t => Real.circleAverage (P t) 0 1 - C.aux_sym_1459 δ φ (X 0) (c 0)) 0 s :=
    hint.sub (circleIntegrable_const _ _ _)
  refine ⟨(circleIntegrable_congr hK).2 h_step_24071, ?_⟩
  have aux_sym_2202 : ∀ z ∈ sphere (0 : ℂ) |1|, Real.circleAverage (fun t => P t z) 0 s ≤
      P 0 z + s ^ 2 * (C.aux_sym_198 δ φ (X z) (V z) + η) := by
    intro z hz
    subst hP
    rw [abs_one] at hz
    have aux_sym_1439 : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hmem : ∀ u ∈ closedBall (0 : ℂ) 1, (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁ := by
      intro u hu
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
      rw [mem_closedBall_zero_iff] at hu
      nlinarith
    have hopen : IsOpen {u : ℂ | (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁} :=
      isOpen_ball.preimage (continuous_const.mul continuous_id)
    have aux_sym_8385 : ∀ u : ℂ, AnalyticAt ℂ (fun u : ℂ => ((s : ℂ) * u, z)) u := fun u => by fun_prop
    have h_step_21911 : ∀ u ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun u => Y ((s : ℂ) * u) z) u := fun u hu =>
      AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun u : ℂ => ((s : ℂ) * u, z))
        (h_step_11579 _ (hmem u hu) z aux_sym_1439) (aux_sym_8385 u)
    have hbu : ∀ u ∈ closedBall (0 : ℂ) 1, ∀ᶠ v in 𝓝 u, C.AuxNs146 (Y ((s : ℂ) * v) z) ((fun _ : ℂ => c z) v) :=
      fun u hu => Filter.eventually_of_mem (hopen.mem_nhds (hmem u hu)) fun v aux_sym_6589 => hb _ aux_sym_6589 z aux_sym_1439
    have aux_sym_5952 := MeasureIntegralNs43.le_of_complex_dist_lem_3 hG (fun u => C.aux_sym_1459 δ φ (Y ((s : ℂ) * u) z) (c z))
      (s ^ 2 * (C.aux_sym_198 δ φ (X z) (V z) + η))
      (fun u hu => (h_step_3715 _ (fun _ => c z) u (h_step_21911 u hu) analyticAt_const (hbu u hu)).1) (by
        intro u hu
        have hu' : u ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hu
        rw [(h_step_3715 _ (fun _ => c z) u (h_step_21911 u hu') analyticAt_const (hbu u hu')).2]
        have hd : deriv (fun u => Y ((s : ℂ) * u) z) u = (s : ℂ) • deriv (fun t => Y t z) ((s : ℂ) * u) :=
          deriv_comp_mul_left (f := fun t => Y t z) (c := (s : ℂ)) (x := u)
        rw [hd, Complex.coe_smul, aux_eq_lem_9692]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
        apply aux_sym_4336 X c L V Y hX hV hY _ _ z hz
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
        rw [mem_ball_zero_iff] at hu
        nlinarith)
    rw [Real.circleAverage_eq_circleAverage_zero_one]
    simp only [mul_zero, add_zero] at aux_sym_5952 ⊢
    linarith
  have h_step_24149 : CircleIntegrable (fun z => P 0 z + s ^ 2 * (C.aux_sym_198 δ φ (X z) (V z) + η)) 0 1 :=
    (h_step_27049.add (continuousOn_const.mul (h_step_32763.add continuousOn_const))).circleIntegrable zero_le_one
  have hmono := Real.circleAverage_mono h_step_14816 h_step_24149 aux_sym_2202
  have hsplit : Real.circleAverage (fun z => P 0 z + s ^ 2 * (C.aux_sym_198 δ φ (X z) (V z) + η)) 0 1 =
      Real.circleAverage (P 0) 0 1 + s ^ 2 * (Real.circleAverage (fun z => C.aux_sym_198 δ φ (X z) (V z)) 0 1 + η) := by
    have hf1 : CircleIntegrable (P 0) 0 1 := h_step_27049.circleIntegrable zero_le_one
    have hf2 : CircleIntegrable (fun z => C.aux_sym_198 δ φ (X z) (V z)) 0 1 := h_step_32763.circleIntegrable zero_le_one
    rw [Real.circleAverage_fun_add (f₂ := fun z => s ^ 2 * (C.aux_sym_198 δ φ (X z) (V z) + η)) hf1
      ((continuousOn_const.mul (h_step_32763.add continuousOn_const)).circleIntegrable zero_le_one)]
    congr 1
    have e : (fun z => s ^ 2 * (C.aux_sym_198 δ φ (X z) (V z) + η)) = fun z => s ^ 2 • (C.aux_sym_198 δ φ (X z) (V z) + η) := rfl
    rw [e, Real.circleAverage_fun_smul, Real.circleAverage_fun_add hf2 (circleIntegrable_const η 0 1),
      Real.circleAverage_const, smul_eq_mul]
  rw [Real.circleAverage_congr_sphere hK, Real.circleAverage_fun_sub hint (circleIntegrable_const _ _ _),
    Real.circleAverage_const, hswap, h_step_44286]
  linarith

end aux_sym_5167.AuxNs5459.AuxNs376

import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureComplexDeriv
import Proofs.Measure.MeasureComplexAnalyticEq
import Proofs.Measure.MeasureMatrixComplexEq3
import Proofs.Measure.MeasureComplexDerivLe5

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459

private lemma eq_of_complex_lem_134 (hG : sum_aux_7) {N : ℕ} {y : AuxStruct22 N} (hy : y ≠ 0) (V : AuxStruct22 N) {c : ℂ}
    (hc : c ≠ 0) (a : ℂ) : aux_decl_566 (c • y) (c • V + a • y) = aux_decl_566 y V :=
  (((hG N 0).2 y hy).2 V).2.2.2 c a hc

private lemma norm_le_lem_191 {N : ℕ} (v : AuxStruct22 N) (i : Fin N) : ‖v i‖ ^ 2 ≤ aux_sym_1914 v :=
  Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)

private lemma norm_sqrt_le_lem {N : ℕ} {v : AuxStruct22 N} {b : ℝ} (h : aux_sym_1914 v ≤ b) : ‖v‖ ≤ Real.sqrt b :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    (le_abs_self _).trans (Real.abs_le_sqrt ((norm_le_lem_191 v i).trans h))

private lemma aux_eq_lem_2454 {N : ℕ} (c : ℂ) (v : AuxStruct22 N) : aux_sym_1914 (c • v) = ‖c‖ ^ 2 * aux_sym_1914 v := by
  simp [aux_sym_1914, Finset.mul_sum, mul_pow]

private lemma continuous_lem_26 {N : ℕ} : Continuous (aux_sym_1914 : AuxStruct22 N → ℝ) := by
  unfold aux_sym_1914; fun_prop

private lemma aux_eq_zero_lem_864 {N : ℕ} : aux_sym_1914 (0 : AuxStruct22 N) = 0 := by simp [aux_sym_1914]

private lemma aux_lt_lem_788 {N : ℕ} {v : AuxStruct22 N} (aux_sym_6589 : v ≠ 0) : 0 < aux_sym_1914 v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact aux_sym_6589 (funext h)
  exact (by positivity : 0 < ‖v i‖ ^ 2).trans_le (norm_le_lem_191 v i)

private lemma tendsto_nhds_lem_80 {N : ℕ} {y V : AuxStruct22 N} (hy : y ≠ 0) {aux_sym_7479 aux_sym_1603 : ℕ → AuxStruct22 N}
    (h1 : Tendsto aux_sym_7479 atTop (𝓝 y)) (h2 : Tendsto aux_sym_1603 atTop (𝓝 V)) :
    Tendsto (fun k => aux_decl_566 (aux_sym_7479 k) (aux_sym_1603 k)) atTop (𝓝 (aux_decl_566 y V)) := by
  have aux_sym_8036 : aux_sym_1914 y ^ 2 ≠ 0 := (pow_pos (aux_lt_lem_788 hy) 2).ne'
  have hn : Continuous (aux_sym_1914 : AuxStruct22 N → ℝ) := continuous_lem_26
  have h_step_16954 : Continuous (fun p : AuxStruct22 N × AuxStruct22 N => star p.1 ⬝ᵥ p.2) :=
    (continuous_fst.star).dotProduct continuous_snd
  have hnum : Continuous (fun p : AuxStruct22 N × AuxStruct22 N => aux_sym_1914 p.1 * aux_sym_1914 p.2 - ‖star p.1 ⬝ᵥ p.2‖ ^ 2) :=
    ((hn.comp continuous_fst).mul (hn.comp continuous_snd)).sub ((continuous_norm.comp h_step_16954).pow 2)
  have hden : Continuous (fun p : AuxStruct22 N × AuxStruct22 N => aux_sym_1914 p.1 ^ 2) := (hn.comp continuous_fst).pow 2
  have hd : ContinuousAt (fun p : AuxStruct22 N × AuxStruct22 N => aux_decl_566 p.1 p.2) (y, V) :=
    hnum.continuousAt.div hden.continuousAt aux_sym_8036
  have h3 : Tendsto (fun k => (aux_sym_7479 k, aux_sym_1603 k)) atTop (𝓝 (y, V)) := Filter.Tendsto.prodMk_nhds h1 h2
  have h4 := Filter.Tendsto.comp (ContinuousAt.tendsto hd) h3
  exact h4

private lemma aux_eq_zero_lem_2165 {N : ℕ} (hG : sum_aux_7) {y V : AuxStruct22 N} (hy : y ≠ 0)
    (h : ∀ i j, V i * y j = V j * y i) : aux_decl_566 y V = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra h'; push Not at h'; exact hy (funext h')
  have hV : V = (V i / y i) • y := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h j i
  have h1 := eq_of_complex_lem_134 hG hy 0 one_ne_zero (V i / y i)
  simp only [one_smul, smul_zero, zero_add] at h1
  rw [hV, h1]
  simp [aux_decl_566, dotProduct, aux_sym_1914]

private lemma complex_dist_eq_lem_4 : ∃ aux_sym_5619 : ℕ → ℂ, ∀ m m' : ℕ, ∀ z,
    z ∈ ball (aux_sym_5619 m) ((m : ℝ) + 1) → z ∈ ball (aux_sym_5619 m') ((m' : ℝ) + 1) → m = m' := by
  refine ⟨fun m => ((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ), ?_⟩
  have key : ∀ m m' : ℕ, m < m' → ∀ z, z ∈ ball (((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)) ((m : ℝ) + 1) →
      z ∉ ball (((4 * ((m' : ℝ) + 1) ^ 2 : ℝ) : ℂ)) ((m' : ℝ) + 1) := by
    intro m m' hmm z h1 h2
    rw [mem_ball] at h1 h2
    have h3 := dist_triangle_left (((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)) (((4 * ((m' : ℝ) + 1) ^ 2 : ℝ) : ℂ)) z
    rw [dist_eq_norm (((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)), ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h3
    have hm : ((m : ℝ) + 1) ≤ (m' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hmm
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [abs_of_nonpos (by nlinarith)] at h3
    nlinarith
  intro m m' z h1 h2
  rcases lt_trichotomy m m' with h | h | h
  · exact absurd h2 (key m m' h z h1)
  · exact h
  · exact absurd h1 (key m' m h z h2)

theorem aux_lem_29268 : auxDef_2764 := by
  intro hL hH hG h_step_8232 N S hS h_step_10895
  obtain ⟨hS0, hSc, h_step_41095⟩ := hS
  by_contra hcon
  push Not at hcon
  have h_step_35572 : ∀ k : ℕ, ∃ g : ℂ → AuxStruct22 N, DifferentiableOn ℂ g (ball 0 ((k : ℝ) + 1)) ∧
      (∀ z ∈ ball (0 : ℂ) ((k : ℝ) + 1), g z ∈ S) ∧ aux_decl_566 (g 0) (deriv g 0) = 1 ∧
      ∀ z ∈ ball (0 : ℂ) ((k : ℝ) + 1), aux_decl_566 (g z) (deriv g z) ≤ 16 := by
    intro k
    obtain ⟨X, hX, h_step_20085, h_step_42629⟩ := hcon (64 * ((k : ℝ) + 1) ^ 2)
    exact MeasureMatrixNs52.complex_deriv_le_lem_6 hS0 hX h_step_20085 (by positivity) h_step_42629.le
  choose g hgd h_step_2469 hg0 h_step_40708 using h_step_35572
  have hN : (1 : ℝ) ≤ N := by
    have h0 : g 0 0 ≠ 0 := fun h => hS0 (h ▸ h_step_2469 0 0 (mem_ball_self (by positivity)))
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; exact absurd (Subsingleton.elim _ _) h0
    · exact_mod_cast hN
  have hlift : ∀ m k : ℕ, m < k → ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 ((m : ℝ) + 1)) ∧
      (h 0).im = 0 ∧ ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1),
        Real.exp (-(16 + 1) * ((m : ℝ) + 1) ^ 2) ≤ aux_sym_1914 (exp (h z) • g k z) ∧
        aux_sym_1914 (exp (h z) • g k z) ≤ N := by
    intro m k aux_sym_1068
    have : (m : ℝ) + 1 < (k : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ aux_sym_1068
    exact MeasureComplexNs12.complex_deriv_eq_zero_lem_6 hL hG h_step_8232 hS0 (by positivity) this (by norm_num)
      (hgd k) (h_step_2469 k) (h_step_40708 k)
  choose! h h_step_3438 aux_sym_8602 h_step_28942 using hlift
  set G : ℕ → ℕ → ℂ → AuxStruct22 N := fun m k z => exp (h m k z) • g k z with h_step_15761
  set ψ : ℕ → ℕ → ℂ → ℂ := fun m k z => h (m + 1) k z - h m k z with h_step_40154
  have h_step_15377 : ∀ m k z, G (m + 1) k z = exp (ψ m k z) • G m k z := by
    intro m k z
    simp only [h_step_15761, h_step_40154, smul_smul, ← Complex.exp_add, sub_add_cancel]
  have h_step_43943 : ∀ m k : ℕ, m < k → DifferentiableOn ℂ (G m k) (ball 0 ((m : ℝ) + 1)) := by
    intro m k aux_sym_1068
    have hsub : ball (0 : ℂ) ((m : ℝ) + 1) ⊆ ball 0 ((k : ℝ) + 1) :=
      ball_subset_ball (by exact_mod_cast (Nat.succ_le_succ aux_sym_1068.le))
    exact (h_step_3438 m k aux_sym_1068).cexp.smul ((hgd k).mono hsub)
  have h_step_39906 : ∀ m k : ℕ, m < k → ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), G m k z ∈ S := by
    intro m k aux_sym_1068 z hz
    have hsub : ball (0 : ℂ) ((m : ℝ) + 1) ⊆ ball 0 ((k : ℝ) + 1) :=
      ball_subset_ball (by exact_mod_cast (Nat.succ_le_succ aux_sym_1068.le))
    exact h_step_41095 _ (h_step_2469 k z (hsub hz)) _ (Complex.exp_ne_zero _)
  have h_step_32322 : ∀ m k : ℕ, m + 1 < k → DifferentiableOn ℂ (ψ m k) (ball 0 ((m : ℝ) + 1)) := by
    intro m k aux_sym_1068
    have hsub : ball (0 : ℂ) ((m : ℝ) + 1) ⊆ ball 0 (((m + 1 : ℕ) : ℝ) + 1) :=
      ball_subset_ball (by push_cast; linarith)
    exact ((h_step_3438 (m + 1) k aux_sym_1068).mono hsub).sub (h_step_3438 m k (by omega))
  set A : ℕ → ℝ := fun m => Real.log N + 17 * ((m : ℝ) + 2) ^ 2 + 1 with h_step_53407
  have h_step_33088 : 0 ≤ Real.log N := Real.log_nonneg hN
  have h_step_51935 : ∀ m, 0 < A m := fun m => by simp only [h_step_53407]; positivity
  have h_step_19704 : ∀ m k : ℕ, m + 1 < k → ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), |(ψ m k z).re| ≤ A m := by
    intro m k aux_sym_1068 z hz
    have hz' : z ∈ ball (0 : ℂ) (((m + 1 : ℕ) : ℝ) + 1) := ball_subset_ball (by push_cast; linarith) hz
    obtain ⟨l1, u1⟩ := h_step_28942 m k (by omega) z hz
    obtain ⟨aux_sym_1247, aux_sym_8753⟩ := h_step_28942 (m + 1) k aux_sym_1068 z hz'
    change _ ≤ aux_sym_1914 (G m k z) at l1
    change aux_sym_1914 (G m k z) ≤ _ at u1
    change _ ≤ aux_sym_1914 (G (m + 1) k z) at aux_sym_1247
    change aux_sym_1914 (G (m + 1) k z) ≤ _ at aux_sym_8753
    set x := (ψ m k z).re
    have hrel : aux_sym_1914 (G (m + 1) k z) = Real.exp (2 * x) * aux_sym_1914 (G m k z) := by
      rw [h_step_15377, aux_eq_lem_2454, Complex.norm_exp, sq, ← Real.exp_add, two_mul]
    set a := aux_sym_1914 (G m k z)
    have h_step_7190 : (0 : ℝ) < N := by linarith
    have hN' : (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log h_step_7190).symm
    push_cast at aux_sym_1247
    have up : Real.exp (2 * x + (-(16 + 1) * ((m : ℝ) + 1) ^ 2)) ≤ Real.exp (Real.log N) := by
      rw [Real.exp_add, ← hN']
      calc Real.exp (2 * x) * Real.exp (-(16 + 1) * ((m : ℝ) + 1) ^ 2) ≤ Real.exp (2 * x) * a :=
            mul_le_mul_of_nonneg_left l1 (Real.exp_pos _).le
        _ ≤ N := hrel ▸ aux_sym_8753
    have lo : Real.exp (-(16 + 1) * ((m : ℝ) + 1 + 1) ^ 2) ≤ Real.exp (2 * x + Real.log N) := by
      rw [Real.exp_add, ← hN']
      calc Real.exp (-(16 + 1) * ((m : ℝ) + 1 + 1) ^ 2) ≤ Real.exp (2 * x) * a := hrel ▸ aux_sym_1247
        _ ≤ Real.exp (2 * x) * N := mul_le_mul_of_nonneg_left u1 (Real.exp_pos _).le
    rw [Real.exp_le_exp] at up lo
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [abs_le]; simp only [h_step_53407]; constructor <;> nlinarith
  obtain ⟨aux_sym_5619, hdisj⟩ := complex_dist_eq_lem_4
  obtain ⟨idx, hidx⟩ : ∃ idx : ℂ → ℕ, ∀ m : ℕ, ∀ z ∈ ball (aux_sym_5619 m) ((m : ℝ) + 1), idx z = m := by
    classical
    refine ⟨fun z => if hz : ∃ m : ℕ, z ∈ ball (aux_sym_5619 m) ((m : ℝ) + 1) then hz.choose else 0, ?_⟩
    intro m z hz
    have hex : ∃ m : ℕ, z ∈ ball (aux_sym_5619 m) ((m : ℝ) + 1) := ⟨m, hz⟩
    simp only [hex, dite_true]
    exact hdisj _ _ _ hex.choose_spec hz
  set Ω : Set ℂ := ⋃ m : ℕ, ball (aux_sym_5619 m) ((m : ℝ) + 1) with h_step_54041
  have h_step_54887 : IsOpen Ω := isOpen_iUnion fun _ => isOpen_ball
  have h_step_26358 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), z + aux_sym_5619 m ∈ ball (aux_sym_5619 m) ((m : ℝ) + 1) := by
    intro m z hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; rwa [mem_ball_zero_iff] at hz
  have hshift : ∀ m : ℕ, ∀ z ∈ ball (aux_sym_5619 m) ((m : ℝ) + 1), z - aux_sym_5619 m ∈ ball (0 : ℂ) ((m : ℝ) + 1) := by
    intro m z hz
    rw [mem_ball_zero_iff, ← dist_eq_norm]; exact hz
  set H : ℕ → ℂ → AuxStruct22 N := fun k z => G (idx z) k (z - aux_sym_5619 (idx z)) with h_step_41540
  have h_step_51771 : ∀ m k, ∀ z ∈ ball (aux_sym_5619 m) ((m : ℝ) + 1), H k z = G m k (z - aux_sym_5619 m) := by
    intro m k z hz; simp only [h_step_41540, hidx m z hz]
  have h_step_3505 : ∀ y ∈ Ω, ∃ m : ℕ, ∃ s > 0, ∃ r < (m : ℝ) + 1, ball y s ⊆ ball (aux_sym_5619 m) ((m : ℝ) + 1) ∧
      ∀ z ∈ ball y s, ‖z - aux_sym_5619 m‖ ≤ r := by
    intro y hy
    obtain ⟨m, hm⟩ := mem_iUnion.1 hy
    have hd := mem_ball.1 hm
    refine ⟨m, ((m : ℝ) + 1 - dist y (aux_sym_5619 m)) / 2, by linarith, dist y (aux_sym_5619 m) + ((m : ℝ) + 1 - dist y (aux_sym_5619 m)) / 2,
      by linarith, ball_subset_ball' (by linarith), fun z hz => ?_⟩
    rw [← dist_eq_norm]
    linarith [dist_triangle z y (aux_sym_5619 m), mem_ball.1 hz]
  have h_step_46829 : ∀ m k : ℕ, m < k → DifferentiableOn ℂ (H k) (ball (aux_sym_5619 m) ((m : ℝ) + 1)) := by
    intro m k aux_sym_1068
    refine DifferentiableOn.congr ?_ (fun z hz => h_step_51771 m k z hz)
    exact (h_step_43943 m k aux_sym_1068).comp (differentiableOn_id.sub_const _) (fun z hz => hshift m z hz)
  obtain ⟨aux_sym_10518, σ1, hσ1, h_step_10374, h_step_12701⟩ := AuxNs443.complex_deriv_exists_of_eventually_lem_3 hH h_step_54887 H (by
    intro y hy
    obtain ⟨m, s, hs, r, hr, hsub, -⟩ := h_step_3505 y hy
    refine ⟨s, hs, Real.sqrt N, ?_⟩
    filter_upwards [eventually_gt_atTop m] with k hk
    refine ⟨(h_step_46829 m k hk).mono hsub, fun z hz => ?_⟩
    rw [h_step_51771 m k z (hsub hz)]
    exact norm_sqrt_le_lem (h_step_28942 m k hk _ (hshift m z (hsub hz))).2)
  set Ψ : ℕ → ℂ → ℂ := fun k z => ψ (idx z) (σ1 k) (z - aux_sym_5619 (idx z)) with h_step_53690
  have h_step_8568 : ∀ m k, ∀ z ∈ ball (aux_sym_5619 m) ((m : ℝ) + 1), Ψ k z = ψ m (σ1 k) (z - aux_sym_5619 m) := by
    intro m k z hz; simp only [h_step_53690, hidx m z hz]
  obtain ⟨h_step_1788, σ2, hσ2, h_step_39812, h_step_6686⟩ := AuxNs443.complex_deriv_exists_of_eventually_lem_2 hH h_step_54887 Ψ (by
    intro y hy
    obtain ⟨m, s, hs, r, hr, hsub, hnorm⟩ := h_step_3505 y hy
    have hR : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hrR : 0 < (m : ℝ) + 1 - r := by linarith
    refine ⟨s, hs, 2 * A m * ((m : ℝ) + 1) / ((m : ℝ) + 1 - r) + A m * (2 * ((m : ℝ) + 1)) / ((m : ℝ) + 1 - r),
      ?_⟩
    filter_upwards [(hσ1.tendsto_atTop).eventually (eventually_gt_atTop (m + 1))] with k hk
    have hdm : DifferentiableOn ℂ (ψ m (σ1 k)) (ball 0 ((m : ℝ) + 1)) := h_step_32322 m (σ1 k) hk
    refine ⟨DifferentiableOn.congr (hdm.comp (differentiableOn_id.sub_const _)
      (fun z hz => hshift m z (hsub hz))) (fun z hz => h_step_8568 m k z (hsub hz)), fun z hz => ?_⟩
    rw [h_step_8568 m k z (hsub hz)]
    set w := z - aux_sym_5619 m
    have hw : w ∈ ball (0 : ℂ) ((m : ℝ) + 1) := hshift m z (hsub hz)
    have hwr : ‖w‖ ≤ r := hnorm z hz
    have hmaps : MapsTo (ψ m (σ1 k)) (ball 0 ((m : ℝ) + 1)) {z | z.re ≤ A m} :=
      fun x hx => (abs_le.1 (h_step_19704 m (σ1 k) hk x hx)).2
    have hBC := Complex.borelCaratheodory (h_step_51935 m) hdm hmaps hR hw
    have h_step_44196 : ‖ψ m (σ1 k) 0‖ ≤ A m := by
      have aux_sym_6739 : (ψ m (σ1 k) 0).im = 0 := by
        simp only [h_step_40154, Complex.sub_im, aux_sym_8602 (m + 1) (σ1 k) hk, aux_sym_8602 m (σ1 k) (by omega), sub_zero]
      rw [← Complex.re_add_im (ψ m (σ1 k) 0), aux_sym_6739]
      simpa using h_step_19704 m (σ1 k) hk 0 (mem_ball_self hR)
    have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
    have h_step_5902 := h_step_51935 m
    calc ‖ψ m (σ1 k) w‖ ≤ 2 * A m * ‖w‖ / ((m : ℝ) + 1 - ‖w‖) + ‖ψ m (σ1 k) 0‖ * ((m : ℝ) + 1 + ‖w‖) /
          ((m : ℝ) + 1 - ‖w‖) := hBC
      _ ≤ _ := by gcongr <;> linarith)
  set σ : ℕ → ℕ := fun k => σ1 (σ2 k) with h_step_55035
  have hσ : StrictMono σ := hσ1.comp hσ2
  have h_step_29590 : TendstoLocallyUniformlyOn (fun k => H (σ k)) aux_sym_10518 atTop Ω := fun u hu x hx => by
    obtain ⟨t, ht, aux_sym_398⟩ := h_step_12701 u hu x hx
    exact ⟨t, ht, hσ2.tendsto_atTop.eventually aux_sym_398⟩
  set L : ℕ → ℂ → AuxStruct22 N := fun m z => aux_sym_10518 (z + aux_sym_5619 m) with h_step_47527
  set Φ : ℕ → ℂ → ℂ := fun m z => h_step_1788 (z + aux_sym_5619 m) with h_step_8332
  have h_step_17372 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1),
      Tendsto (fun k => G m (σ k) z) atTop (𝓝 (L m z)) := by
    intro m z hz
    have := h_step_29590.tendsto_at (mem_iUnion.2 ⟨m, h_step_26358 m z hz⟩)
    refine this.congr fun k => ?_
    rw [h_step_51771 m _ _ (h_step_26358 m z hz), add_sub_cancel_right]
  have h_step_44105 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1),
      Tendsto (fun k => ψ m (σ k) z) atTop (𝓝 (Φ m z)) := by
    intro m z hz
    have := h_step_6686.tendsto_at (mem_iUnion.2 ⟨m, h_step_26358 m z hz⟩)
    refine this.congr fun k => ?_
    rw [h_step_8568 m _ _ (h_step_26358 m z hz), add_sub_cancel_right]
  have h_step_30822 : ∀ m : ℕ, DifferentiableOn ℂ (L m) (ball 0 ((m : ℝ) + 1)) := fun m =>
    h_step_10374.comp (differentiableOn_id.add_const _) (fun z hz => mem_iUnion.2 ⟨m, h_step_26358 m z hz⟩)
  have h_step_26462 : ∀ m : ℕ, DifferentiableOn ℂ (Φ m) (ball 0 ((m : ℝ) + 1)) := fun m =>
    h_step_39812.comp (differentiableOn_id.add_const _) (fun z hz => mem_iUnion.2 ⟨m, h_step_26358 m z hz⟩)
  have h_step_25535 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), L m z ≠ 0 := by
    intro m z hz h0
    have hlim := (continuous_lem_26.tendsto _).comp (h_step_17372 m z hz)
    have aux_sym_1561 : Real.exp (-(16 + 1) * ((m : ℝ) + 1) ^ 2) ≤ aux_sym_1914 (L m z) :=
      ge_of_tendsto hlim ((hσ.tendsto_atTop.eventually (eventually_gt_atTop m)).mono
        fun k hk => (h_step_28942 m (σ k) hk z hz).1)
    rw [h0, aux_eq_zero_lem_864] at aux_sym_1561
    exact absurd aux_sym_1561 (not_le.2 (Real.exp_pos _))
  have h_step_8232 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), L m z ∈ S := by
    intro m z hz
    have hmem : L m z ∈ insert 0 S := hSc.mem_of_tendsto (h_step_17372 m z hz)
      ((hσ.tendsto_atTop.eventually (eventually_gt_atTop m)).mono
        fun k hk => Set.mem_insert_of_mem _ (h_step_39906 m (σ k) hk z hz))
    exact (Set.mem_insert_iff.1 hmem).resolve_left (h_step_25535 m z hz)
  have hrel : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), L (m + 1) z = exp (Φ m z) • L m z := by
    intro m z hz
    have hz' : z ∈ ball (0 : ℂ) (((m + 1 : ℕ) : ℝ) + 1) := ball_subset_ball (by push_cast; linarith) hz
    refine tendsto_nhds_unique (h_step_17372 (m + 1) z hz') ?_
    simp only [h_step_15377]
    exact ((Complex.continuous_exp.tendsto _).comp (h_step_44105 m z hz)).smul (h_step_17372 m z hz)
  obtain ⟨f, hfd, aux_sym_3593, c, a, hc, aux_sym_706, hfd0⟩ :=
    MeasureComplexNs6.complex_deriv_ne_zero_of_dist_lem (fun y hy c hc => h_step_41095 y hy c hc) L Φ h_step_30822 h_step_8232 h_step_26462 hrel
  have h_step_32323 : (0 : ℂ) ∈ ball (0 : ℂ) (((0 : ℕ) : ℝ) + 1) := mem_ball_self (by norm_num)
  have h_step_31895 := h_step_25535 0 0 h_step_32323
  have h_step_42266 : aux_decl_566 (L 0 0) (deriv (L 0) 0) = 1 := by
    have hU : ball (aux_sym_5619 0) (((0 : ℕ) : ℝ) + 1) ⊆ Ω := subset_iUnion (fun m : ℕ => ball (aux_sym_5619 m) ((m : ℝ) + 1)) 0
    have hderiv := ((h_step_29590.mono hU).deriv ((hσ.tendsto_atTop.eventually (eventually_gt_atTop 0)).mono
      fun k hk => h_step_46829 0 (σ k) hk) isOpen_ball).tendsto_at (h_step_26358 0 0 h_step_32323)
    have h_step_40507 : deriv (L 0) 0 = deriv aux_sym_10518 (0 + aux_sym_5619 0) := by
      simp only [h_step_47527]; exact deriv_comp_add_const _ _ _
    rw [h_step_40507]
    refine tendsto_nhds_unique (tendsto_nhds_lem_80 h_step_31895 (h_step_17372 0 0 h_step_32323) hderiv) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hσ.tendsto_atTop.eventually (eventually_gt_atTop 0)] with k hk
    have aux_sym_398 : H (σ k) =ᶠ[𝓝 (0 + aux_sym_5619 0)] fun z => G 0 (σ k) (z - aux_sym_5619 0) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (h_step_26358 0 0 h_step_32323)) fun z hz => h_step_51771 0 _ z hz
    simp only [Function.comp_apply]
    rw [aux_sym_398.deriv_eq, deriv_comp_sub_const, zero_add, sub_self]
    have h_step_31433 : DifferentiableAt ℂ (h 0 (σ k)) 0 :=
      (h_step_3438 0 (σ k) hk).differentiableAt (isOpen_ball.mem_nhds h_step_32323)
    have h_step_40402 : DifferentiableAt ℂ (g (σ k)) 0 :=
      (hgd (σ k)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
    have hD : HasDerivAt (fun z => exp (h 0 (σ k) z) • g (σ k) z) _ 0 :=
      h_step_31433.hasDerivAt.cexp.smul h_step_40402.hasDerivAt
    simp only [h_step_15761]
    rw [hD.deriv, eq_of_complex_lem_134 hG (fun h0 => hS0 (h0 ▸ h_step_2469 (σ k) 0 (mem_ball_self (by positivity))))
      _ (Complex.exp_ne_zero _), hg0]
  have h_step_55199 : f 0 ≠ 0 := fun h0 => hS0 (h0 ▸ aux_sym_3593 0)
  have aux_sym_5649 : ∀ i j, deriv f 0 i * f 0 j = deriv f 0 j * f 0 i := by
    intro i j
    have hD := (hfd 0).hasDerivAt
    have hi := (hasDerivAt_pi.1 hD i).mul_const (f 0 j)
    have hj := (hasDerivAt_pi.1 hD j).mul_const (f 0 i)
    have heq : (fun z => f z i * f 0 j) = fun z => f z j * f 0 i := funext fun z => h_step_10895 f hfd aux_sym_3593 z 0 i j
    rw [heq] at hi
    exact hi.unique hj
  have aux_sym_6647 := aux_eq_zero_lem_2165 hG h_step_55199 aux_sym_5649
  rw [aux_sym_706, hfd0, eq_of_complex_lem_134 hG h_step_31895 _ hc, h_step_42266] at aux_sym_6647
  exact one_ne_zero aux_sym_6647

end aux_sym_5167.AuxNs5459

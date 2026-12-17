import Mathlib
import Proofs.Calculus.ComplexDerivDist4
import Proofs.Metric.ComplexDistFinset
import Proofs.Topology.ComplexNhdsFilter
import Proofs.Convex.ConvexComplexDerivLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.A.AuxNs6252

open Metric aux_sym_1422.A.AuxNs1248

noncomputable section

theorem lt_of_complex_dist_lem {z ζ : ℂ} {s : ℝ} (h : z ∈ ball ζ s) : |z.re - ζ.re| < s ∧ |z.im - ζ.im| < s := by
  rw [mem_ball, dist_eq_norm] at h
  exact ⟨lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (z - ζ)) h,
    lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (z - ζ)) h⟩

theorem dist_subset_of_complex_lem {ζ : ℂ} {s : ℝ} (h : s ≤ ζ.im) : ball ζ s ⊆ AuxNs14 := fun z hz => by
  have := (lt_of_complex_dist_lem hz).2
  show 0 < z.im
  rw [abs_lt] at this
  linarith

def auxDef_9962 (aux_sym_2778 : ℝ) : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ aux_sym_2778 ≤ u.im ∧ u.im ≤ aux_sym_2778 + 1}

theorem compact_lem_4 (aux_sym_2778 : ℝ) : IsCompact (auxDef_9962 aux_sym_2778) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact ((isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const))))
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨|aux_sym_2778| + 2, fun u hu => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hu
    rw [mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
    rw [abs_of_nonneg h1]
    have : |u.im| ≤ |aux_sym_2778| + 1 := by
      rw [abs_le]
      constructor <;> cases abs_cases aux_sym_2778 <;> linarith
    linarith

theorem complex_log_ne_zero_of_deriv_lem (aux_sym_10106 : aux_sym_5345) (h7 : complexDerivDistDef_17) (N δ : ℕ) (g : Fin N → ℂ → ℂ) (m p : ℕ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
      (c : ∀ a, ℂ → J a → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (r η : ℝ),
      Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) →
      (∀ a α, ∀ u ∈ AuxNs14, c a u α = complexSumDef_57 g (w a α) u) →
      (∀ a, ∃ α, ∃ u ∈ AuxNs14, c a u α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 → ∀ aux_sym_3129 aux_sym_2778 : ℝ,
      AuxNs2555 c r η (R ∩ {u | aux_sym_3129 ≤ u.im ∧ u.im ≤ aux_sym_2778})
        ((max (aux_sym_2778 - aux_sym_3129) 0 + 2) * (D * r⁻¹ ^ 2 * Real.log (1 / η))) := by
  obtain ⟨μ, κ, h_step_21577⟩ := h7 N δ g hg
  set h_step_29649 := max κ 1 with h_step_9480
  have h_step_8571 : 1 ≤ h_step_29649 := le_max_right _ _
  obtain ⟨aux_sym_10324, h_step_17493⟩ := aux_sym_10106 μ h_step_29649 m p
  have hθ : 0 < aux_sym_153 μ h_step_29649 := aux_lt_lem_492 μ h_step_29649 h_step_8571
  have h_step_37396 : aux_sym_153 μ h_step_29649 ≤ 1 := aux_le_lem_10594 μ h_step_29649 h_step_8571
  have hε : 0 < aux_sym_153 μ h_step_29649 * (1 / 4) / 2 := by positivity
  obtain ⟨t, aux_sym_1270, htf, hcov⟩ := finite_cover_balls_of_compact (compact_lem_4 1) hε
  refine ⟨max ((htf.toFinset.card : ℝ) * aux_sym_10324) 0, le_max_right _ _, ?_⟩
  intro ι _ J _ c w r η hι aux_sym_5952 hc aux_sym_8036 hr0 hr1 h_step_25833 h_step_21851 aux_sym_3129 aux_sym_2778
  have aux_sym_5417 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ h_step_25833]; linarith)
  have h_step_45970 : 0 ≤ r⁻¹ ^ 2 * Real.log (1 / η) := by positivity
  have hball : ∀ h_step_3633 ∈ R, AuxNs2555 c r η (ball h_step_3633 (aux_sym_153 μ h_step_29649 * (1 / 4) / 2))
      (aux_sym_10324 * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro h_step_3633 aux_sym_4691
    obtain ⟨h_step_10447, h_step_36103, aux_sym_6739⟩ := aux_sym_4691
    have h_step_34046 : ball h_step_3633 (3 * (1 / 4)) ⊆ AuxNs14 := dist_subset_of_complex_lem (by linarith)
    apply h_step_17493 ι J c h_step_3633 (1 / 4) r η hι aux_sym_5952 (by norm_num) ?_ ?_ hr0 hr1 h_step_25833 h_step_21851
    · intro a α
      by_cases hz : ∃ u ∈ AuxNs14, complexSumDef_57 g (w a α) u ≠ 0
      · right
        intro ζ hζ
        obtain ⟨hr, hi⟩ := lt_of_complex_dist_lem hζ
        rw [abs_lt] at hr hi
        have h_step_7302 : ζ ∈ aux_sym_8586 := ⟨by nlinarith, by nlinarith, by nlinarith⟩
        have htd := aux_lem_2062 _ _ _ _ _ _ _ (h_step_21577 (w a α) hz ζ h_step_7302) le_rfl (le_max_left κ 1)
        refine of_complex_dist_lem_2 aux_sym_1422.A.AuxNs4138.aux_lem_25555 (by norm_num) (dist_subset_of_complex_lem ?_) (fun u hu => (hc a α u hu).symm) htd
        have : (3 : ℝ) / 4 ≤ ζ.im := h_step_7302.2.2
        linarith
      · left
        push Not at hz
        intro z hz'
        rw [hc a α z (h_step_34046 hz')]
        exact hz z (h_step_34046 hz')
    · intro a
      obtain ⟨α, u, hu, h_step_13150⟩ := aux_sym_8036 a
      refine ⟨α, ?_⟩
      have hz : ∃ u ∈ AuxNs14, complexSumDef_57 g (w a α) u ≠ 0 := ⟨u, hu, by rwa [← hc a α u hu]⟩
      have h_step_7302 : h_step_3633 ∈ aux_sym_8586 := ⟨by linarith, by linarith, by linarith⟩
      obtain ⟨-, -, l, -, aux_sym_8854, -⟩ := h_step_21577 (w a α) hz h_step_3633 h_step_7302
      by_contra aux_sym_3246
      push Not at aux_sym_3246
      apply aux_sym_8854
      refine eq_zero_of_complex_dist_lem (s := 3 * (1 / 4)) (by norm_num) (fun z hz' => ?_) l
      rw [← hc a α z (h_step_34046 hz')]
      exact aux_sym_3246 z hz'
  have aux_sym_903 : ∀ aux_sym_2778 : ℝ, 1 ≤ aux_sym_2778 → AuxNs2555 c r η (auxDef_9962 aux_sym_2778)
      (max ((htf.toFinset.card : ℝ) * aux_sym_10324) 0 * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro aux_sym_2778 hy1
    let e := htf.toFinset.equivFin
    let aux_sym_2728 : Fin htf.toFinset.card → ℂ :=
      fun j => ((e.symm j : htf.toFinset) : ℂ) + ((aux_sym_2778 - 1 : ℝ) : ℂ) * Complex.I
    have h_step_46732 : ∀ j, aux_sym_2728 j ∈ R := fun j => by
      obtain ⟨h1, h2, h3, -⟩ := aux_sym_1270 (htf.mem_toFinset.1 (e.symm j).2)
      refine ⟨?_, ?_, ?_⟩ <;> simp [aux_sym_2728] <;> linarith
    have hU := aux_lem_25530 ι J c r η htf.toFinset.card
      (fun j => ball (aux_sym_2728 j) (aux_sym_153 μ h_step_29649 * (1 / 4) / 2))
      (fun _ => aux_sym_10324 * r⁻¹ ^ 2 * Real.log (1 / η)) (fun j => hball (aux_sym_2728 j) (h_step_46732 j))
    refine of_complex_lem_774 c r η hU ?_ ?_
    · intro z hz
      obtain ⟨h1, h2, h3, h4⟩ := hz
      have aux_sym_10234 : z - ((aux_sym_2778 - 1 : ℝ) : ℂ) * Complex.I ∈ auxDef_9962 1 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hcov aux_sym_10234)
      refine Set.mem_iUnion.2 ⟨e ⟨x, htf.mem_toFinset.2 hx⟩, ?_⟩
      show z ∈ ball (((e.symm (e ⟨x, htf.mem_toFinset.2 hx⟩) : htf.toFinset) : ℂ) +
        ((aux_sym_2778 - 1 : ℝ) : ℂ) * Complex.I) _
      rw [Equiv.symm_apply_apply]
      rw [mem_ball, dist_eq_norm] at hzx ⊢
      convert hzx using 2
      simp only
      ring
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have := le_max_left ((htf.toFinset.card : ℝ) * aux_sym_10324) 0
      nlinarith
  obtain ⟨S, hS, h_step_50624⟩ := finset_card_le_lem_79 1 aux_sym_3129 aux_sym_2778 one_pos
  have := of_complex_finset_lem_4 c r η (R ∩ {u | aux_sym_3129 ≤ u.im ∧ u.im ≤ aux_sym_2778}) (fun u => ⌊u.im / 1⌋) S
    (max (aux_sym_2778 - aux_sym_3129) 0 + 2) (max ((htf.toFinset.card : ℝ) * aux_sym_10324) 0 * r⁻¹ ^ 2 * Real.log (1 / η))
    (fun u hu => h_step_50624 u.im hu.2.1 hu.2.2) (by simpa using hS) (by positivity) ?_
  · convert this using 1
  · intro n _
    refine of_complex_lem_774 c r η (aux_sym_903 (max (n : ℝ) 1) (le_max_right _ _)) ?_ le_rfl
    rintro u ⟨⟨⟨h1, h2, h3⟩, -⟩, hn⟩
    simp only [div_one] at hn
    have hfl := Int.floor_le u.im
    have hlt := Int.lt_floor_add_one u.im
    rw [hn] at hfl hlt
    have hn1 : (1 : ℝ) ≤ n := by
      have : (1 : ℤ) ≤ n := by
        rw [← hn]
        exact Int.le_floor.2 (by simpa using h3)
      exact_mod_cast this
    rw [max_eq_left hn1]
    exact ⟨h1, h2, hfl, by linarith⟩

end

end aux_sym_1422.A.AuxNs6252

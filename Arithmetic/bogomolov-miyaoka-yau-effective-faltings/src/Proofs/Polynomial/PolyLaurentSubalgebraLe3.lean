import Proofs.LaurentSeries.LaurentAlgHomSubalgebra
import Proofs.LaurentSeries.LaurentComplexDerivEq
import Proofs.Calculus.ComplexDerivNhds4
import Proofs.PowerSeries.PowerSeriesLaurentComplexEqZero
import Proofs.LaurentSeries.LaurentComplexDerivNeZero

noncomputable section

open scoped LaurentSeries
open Metric Filter Topology

namespace aux_sym_5167.aux_sym_7962.AuxNs5246.AuxNs3344.AuxNs1991.PolyLaurentNs4

open aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs4633 LaurentAlgHomNs
open aux_sym_5167.aux_sym_7962.AuxNs5246.AuxNs3344.AuxNs1991.AuxNs6637
open aux_sym_5167.aux_sym_7962.AuxNs5246.AuxNs3344.AuxNs1991.LaurentComplexNs3

private lemma norm_le_of_complex_lem_113 {d : ℕ} {a : ℕ → ℂ} {x : ℂ}
    (h : x ^ d + ∑ i ∈ Finset.range d, a i * x ^ i = 0) :
    ‖x‖ ≤ 1 + ∑ i ∈ Finset.range d, ‖a i‖ := by
  have hS : 0 ≤ ∑ i ∈ Finset.range d, ‖a i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hx : ‖x‖ ≤ 1
  · linarith
  push Not at hx
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp at h
  have hxd : x ^ d = -∑ i ∈ Finset.range d, a i * x ^ i := eq_neg_of_add_eq_zero_left h
  have hle : ‖x‖ ^ d ≤ (∑ i ∈ Finset.range d, ‖a i‖) * ‖x‖ ^ (d - 1) := by
    rw [← norm_pow, hxd, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow]
    have hi' : i ≤ d - 1 := by
      have := Finset.mem_range.mp hi
      omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx.le hi') (norm_nonneg _)
  have hpos : 0 < ‖x‖ ^ (d - 1) := pow_pos (by linarith) _
  have hsplit : ‖x‖ ^ d = ‖x‖ * ‖x‖ ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hsplit] at hle
  have := le_of_mul_le_mul_right hle hpos
  linarith

private lemma laurent_mem_of_complex_lem (n : ℤ) (a : ℂ) : HahnSeries.single n a ∈ laurentSubalgebraComplexDef := by
  intro s _ _
  refine summable_of_ne_finset_zero (s := {n}) fun m hm => ?_
  rw [Finset.mem_singleton] at hm
  simp [HahnSeries.coeff_single_of_ne hm]

private lemma laurent_eq_of_complex_norm_lem {y : ℂ⸨X⸩} (hy : y ∈ laurentSubalgebraComplexDef) (n : ℤ) {s : ℂ} (hs : s ≠ 0)
    (hs1 : ‖s‖ < 1) : aux_sym_636 (HahnSeries.single n 1 * y) s = s ^ n * aux_sym_636 y s := by
  have h := map_mul (aux_sym_6692 s hs hs1) ⟨_, laurent_mem_of_complex_lem n 1⟩ ⟨y, hy⟩
  simp only [eq_of_complex_norm_lem_4] at h
  rw [show HahnSeries.single n (1 : ℂ) * y = ((⟨_, laurent_mem_of_complex_lem n 1⟩ * ⟨y, hy⟩ : laurentSubalgebraComplexDef) : ℂ⸨X⸩)
    from rfl, h]
  congr 1
  unfold aux_sym_636
  rw [tsum_eq_single n fun m hm => by simp [HahnSeries.coeff_single_of_ne hm]]
  simp

private lemma complex_dist_ne_zero_of_laurent_lem {y c : ℂ⸨X⸩} (hy : y ∈ laurentSubalgebraComplexDef) (hc : c ∈ laurentSubalgebraComplexDef) (hc0 : c ≠ 0)
    (hyc : ∀ n < c.order, y.coeff n = 0) :
    ∃ ε > 0, ∃ C, ∀ t ∈ ball (0 : ℂ) ε, t ≠ 0 → ‖aux_sym_636 y t / aux_sym_636 c t‖ ≤ C := by
  set k := c.order
  have hY := LaurentComplexNs.tendsto_nhds_ne_of_laurent_lem hy k hyc
  have hC := LaurentComplexNs.tendsto_nhds_ne_of_laurent_lem hc k fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn
  have h_step_54076 : c.coeff k ≠ 0 := by
    rw [← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr hc0
  have hlim := (hY.div hC h_step_54076).norm
  have aux_sym_398 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖y.coeff k / c.coeff k‖ + 1 > ‖aux_sym_636 y t / aux_sym_636 c t‖ := by
    filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_one _)), self_mem_nhdsWithin] with t ht aux_sym_9449
    have h_step_47576 : t ≠ 0 := aux_sym_9449
    have hu : t ^ (-k) ≠ 0 := zpow_ne_zero _ h_step_47576
    simp only [Pi.div_apply] at ht
    rw [mul_div_mul_right _ _ hu] at ht
    exact ht
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp aux_sym_398)
  exact ⟨ε, hε, _, fun t ht aux_sym_9449 => (hball (by simpa using ht) aux_sym_9449).le⟩

theorem mem_of_laurent_complex_lem_2 {f : ℂ⸨X⸩} (hf : IsIntegral laurentSubalgebraComplexDef f) {c : ℂ⸨X⸩}
    (hc : c ∈ laurentSubalgebraComplexDef) (hc0 : c ≠ 0) (hcf : c * f ∈ laurentSubalgebraComplexDef) : f ∈ laurentSubalgebraComplexDef := by
  classical
  by_cases aux_sym_706 : f = 0
  · rw [aux_sym_706]
    exact Subalgebra.zero_mem _
  obtain ⟨p, aux_sym_6094, hp⟩ := hf
  set d := p.natDegree
  set N : ℕ := (-f.order).toNat
  set y : ℂ⸨X⸩ := HahnSeries.single (N : ℤ) 1 * (c * f)
  have hy : y ∈ laurentSubalgebraComplexDef := Subalgebra.mul_mem _ (laurent_mem_of_complex_lem _ _) hcf
  have hyc : ∀ n < c.order, y.coeff n = 0 := by
    intro n hn
    apply HahnSeries.coeff_eq_zero_of_lt_order
    have h1 : y.order = N + (c.order + f.order) := by
      rw [HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) (mul_ne_zero hc0 aux_sym_706),
        HahnSeries.order_single one_ne_zero, HahnSeries.order_mul hc0 aux_sym_706]
    have h2 : (0 : ℤ) ≤ N + f.order := by
      have := Int.self_le_toNat (-f.order)
      omega
    rw [h1]
    omega
  set G : ℂ → ℝ := fun t => 1 + ∑ i ∈ Finset.range d, ‖aux_sym_636 (p.coeff i : ℂ⸨X⸩) t‖
  have h_step_41509 : ∀ t, 0 ≤ G t := fun t => by positivity
  have hbound : ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 → ‖aux_sym_636 y t / aux_sym_636 c t‖ ≤ G t := by
    intro t aux_sym_9449 aux_sym_799
    have h_step_31300 : aux_sym_636 y t = t ^ (N : ℤ) * aux_sym_636 (c * f) t := laurent_eq_of_complex_norm_lem hcf N aux_sym_9449 aux_sym_799
    by_cases hct : aux_sym_636 c t = 0
    · rw [hct, div_zero, norm_zero]
      exact h_step_41509 t
    set φ := aux_sym_636 (c * f) t / aux_sym_636 c t with h_step_6776
    have hrel : (∑ i ∈ Finset.range (d + 1),
        p.coeff i * (⟨c, hc⟩ : laurentSubalgebraComplexDef) ^ (d - i) * (⟨c * f, hcf⟩ : laurentSubalgebraComplexDef) ^ i) = 0 := by
      apply Subtype.ext
      push_cast
      have hp' : ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℂ⸨X⸩) * f ^ i = 0 := by
        rw [Polynomial.eval₂_eq_sum_range] at hp
        exact hp
      calc ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℂ⸨X⸩) * c ^ (d - i) * (c * f) ^ i
          = c ^ d * ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℂ⸨X⸩) * f ^ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            have aux_sym_8526 : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [← pow_sub_mul_pow c aux_sym_8526]
            ring
        _ = 0 := by rw [hp', mul_zero]
    have hE := congrArg (aux_sym_6692 t aux_sym_9449 aux_sym_799) hrel
    simp only [map_sum, map_zero, map_mul, map_pow, eq_of_complex_norm_lem_4] at hE
    have aux_sym_3753 : aux_sym_636 (1 : ℂ⸨X⸩) t = 1 := by
      have := map_one (aux_sym_6692 t aux_sym_9449 aux_sym_799)
      simpa [eq_of_complex_norm_lem_4] using this
    have hlead : p.coeff d = 1 := aux_sym_6094.coeff_natDegree
    have aux_sym_5102 : φ ^ d + ∑ i ∈ Finset.range d, aux_sym_636 (p.coeff i : ℂ⸨X⸩) t * φ ^ i = 0 := by
      have hmul : aux_sym_636 c t ^ d *
          (∑ i ∈ Finset.range (d + 1), aux_sym_636 (p.coeff i : ℂ⸨X⸩) t * φ ^ i) = 0 := by
        rw [← hE, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have aux_sym_8526 : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [h_step_6776, div_pow, ← pow_sub_mul_pow (aux_sym_636 c t) aux_sym_8526]
        field_simp
      have hsum := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hct)
      rw [Finset.sum_range_succ, hlead, Subalgebra.coe_one, aux_sym_3753, one_mul] at hsum
      linear_combination hsum
    have hφ := norm_le_of_complex_lem_113 aux_sym_5102
    rw [h_step_31300, mul_div_assoc, norm_mul, zpow_natCast, norm_pow]
    calc ‖t‖ ^ N * ‖φ‖ ≤ 1 * ‖φ‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) aux_sym_799.le) (norm_nonneg _)
      _ ≤ G t := by rw [one_mul]; exact hφ
  obtain ⟨ε₀, hε₀, aux_sym_8036⟩ := complex_norm_ne_zero_of_laurent_lem hc hc0
  have hiso := ComplexDerivNs14.ne_zero_of_complex_lem_17 one_pos (complex_deriv_of_laurent_lem hc)
    ⟨ε₀, hε₀, aux_sym_8036⟩
  set S : Set ℂ := {t | t = 0 ∨ aux_sym_636 c t = 0}
  have hS : ∀ s ∈ ball (0 : ℂ) 1, ∃ ε > 0, ∀ t ∈ ball s ε, t ≠ s → t ∉ S := by
    intro s hs
    obtain ⟨ε, hε, h⟩ := hiso s hs
    by_cases hs0 : s = 0
    · refine ⟨ε, hε, fun t ht aux_sym_1270 => ?_⟩
      rintro (h0 | h0)
      · exact aux_sym_1270 (h0.trans hs0.symm)
      · exact h t ht aux_sym_1270 h0
    · refine ⟨min ε ‖s‖, lt_min hε (norm_pos_iff.mpr hs0), fun t ht aux_sym_1270 => ?_⟩
      have aux_sym_799 : t ∈ ball s ε := ball_subset_ball (min_le_left _ _) ht
      have aux_sym_4050 : dist t s < ‖s‖ := lt_of_lt_of_le ht (min_le_right _ _)
      rintro (h0 | h0)
      · rw [h0, dist_zero_left] at aux_sym_4050
        exact lt_irrefl _ aux_sym_4050
      · exact h t aux_sym_799 aux_sym_1270 h0
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hsub : ball (0 : ℂ) 1 \ S ⊆ ball 0 1 \ {0} := fun t ht => ⟨ht.1, fun h0 => ht.2 (Or.inl h0)⟩
  have hψ : DifferentiableOn ℂ (fun t => aux_sym_636 y t / aux_sym_636 c t) (ball 0 1 \ S) :=
    ((complex_deriv_of_laurent_lem hy).mono hsub).div ((complex_deriv_of_laurent_lem hc).mono hsub)
      fun t ht h0 => ht.2 (Or.inr h0)
  have hb : ∀ s ∈ ball (0 : ℂ) 1 ∩ S, ∃ ε > 0, ∃ C, ∀ t ∈ ball s ε, t ≠ s →
      ‖aux_sym_636 y t / aux_sym_636 c t‖ ≤ C := by
    rintro s ⟨hs, -⟩
    by_cases hs0 : s = 0
    · subst hs0
      exact complex_dist_ne_zero_of_laurent_lem hy hc hc0 hyc
    have h_step_33768 : s ∈ ball (0 : ℂ) 1 \ {0} := ⟨hs, hs0⟩
    have h_step_32086 : ContinuousAt G s := by
      refine continuousAt_const.add (tendsto_finsetSum _ fun i _ => ?_)
      exact (((complex_deriv_of_laurent_lem (p.coeff i).2).differentiableAt
        (hopen.mem_nhds h_step_33768)).continuousAt).norm
    obtain ⟨δ, hδ, hGδ⟩ := Metric.eventually_nhds_iff.mp
      (h_step_32086.eventually (gt_mem_nhds (lt_add_one (G s))))
    have hs1 : ‖s‖ < 1 := mem_ball_zero_iff.mp hs
    refine ⟨min δ (min ‖s‖ (1 - ‖s‖)), lt_min hδ (lt_min (norm_pos_iff.mpr hs0) (by linarith)),
      G s + 1, fun t ht _ => ?_⟩
    have h_step_54808 : dist t s < δ := lt_of_lt_of_le ht (min_le_left _ _)
    have aux_sym_1270 : dist t s < min ‖s‖ (1 - ‖s‖) := lt_of_lt_of_le ht (min_le_right _ _)
    have h_step_38217 : dist t s < ‖s‖ := lt_of_lt_of_le aux_sym_1270 (min_le_left _ _)
    have aux_sym_1875 : dist t s < 1 - ‖s‖ := lt_of_lt_of_le aux_sym_1270 (min_le_right _ _)
    have aux_sym_9449 : t ≠ 0 := by
      rintro rfl
      rw [dist_zero_left] at h_step_38217
      exact lt_irrefl _ h_step_38217
    have aux_sym_799 : ‖t‖ < 1 := by
      have := norm_le_norm_add_norm_sub' t s
      rw [dist_eq_norm] at aux_sym_1875
      linarith [norm_sub_rev t s]
    exact (hbound t aux_sym_9449 aux_sym_799).trans (hGδ h_step_54808).le
  obtain ⟨g, hg, h_step_13064⟩ := ComplexDerivNs14.complex_deriv_eq_of_norm_lem_4 hS hψ hb
  obtain ⟨P, hP, -, h_step_38128⟩ := laurent_complex_ne_zero_of_deriv_lem hg
  have hD : c * P - y = 0 := by
    refine eq_zero_of_laurent_complex_lem_2 (Subalgebra.sub_mem _ (Subalgebra.mul_mem _ hc hP) hy)
      (lt_min hε₀ one_pos) fun t aux_sym_9449 ht => ?_
    have h_step_15519 : ‖t‖ < ε₀ := lt_of_lt_of_le ht (min_le_left _ _)
    have aux_sym_799 : ‖t‖ < 1 := lt_of_lt_of_le ht (min_le_right _ _)
    have hct := aux_sym_8036 t aux_sym_9449 h_step_15519
    have htS : t ∈ ball (0 : ℂ) 1 \ S := ⟨mem_ball_zero_iff.mpr aux_sym_799, by
      rintro (h | h)
      exacts [aux_sym_9449 h, hct h]⟩
    have hE := map_sub (aux_sym_6692 t aux_sym_9449 aux_sym_799) ((⟨c, hc⟩ : laurentSubalgebraComplexDef) * ⟨P, hP⟩) ⟨y, hy⟩
    rw [map_mul] at hE
    simp only [eq_of_complex_norm_lem_4] at hE
    rw [show c * P - y = (((⟨c, hc⟩ : laurentSubalgebraComplexDef) * ⟨P, hP⟩ - ⟨y, hy⟩ : laurentSubalgebraComplexDef) : ℂ⸨X⸩) from rfl,
      hE, h_step_38128 t aux_sym_9449 aux_sym_799, h_step_13064 t htS, mul_div_cancel₀ _ hct, sub_self]
  have hPf : P = HahnSeries.single (N : ℤ) 1 * f := by
    apply mul_left_cancel₀ hc0
    rw [sub_eq_zero.mp hD]
    ring
  have hfP : f = HahnSeries.single (-(N : ℤ)) 1 * P := by
    rw [hPf, ← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, one_mul,
      HahnSeries.single_zero_one, one_mul]
  rw [hfP]
  exact Subalgebra.mul_mem _ (laurent_mem_of_complex_lem _ _) hP

end aux_sym_5167.aux_sym_7962.AuxNs5246.AuxNs3344.AuxNs1991.PolyLaurentNs4

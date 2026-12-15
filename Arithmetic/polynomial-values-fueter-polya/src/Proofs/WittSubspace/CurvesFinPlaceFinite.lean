module
public import Proofs.ArtinGalois.CurvesArtinGaloisKernel

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial AbcStatement Finset

section WittSubspaceNs360
variable {F : Type} [Field F] [NumberField F]

private theorem fin_place_finite_lem (x : F) :
    (fun w : FinitePlace F => Real.posLog (w x)).HasFiniteSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteSupport]
  · refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
    intro h1
    exact hw (by simp [h1])

private theorem fin_place_log_eq_lem {x : F} (hx : x ≠ 0) :
    (fun w : FinitePlace F => Real.log (w x)).HasFiniteSupport := by
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
  intro h1
  exact hw (by simp [h1])

private theorem fin_place_log_eq_zero_of_inf_place_lem_4 {x : F} (hx : x ≠ 0) :
    ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0 := by
  have h := congrArg Real.log (prod_abs_eq_one hx)
  have hpos : ∀ w : FinitePlace F, 0 < w x := fun w => (FinitePlace.pos_iff).2 hx
  rw [Real.log_one, Real.log_mul, Real.log_prod, Real.log_finprod hpos] at h
  · simpa [Real.log_pow] using h
  · intro v _
    exact pow_ne_zero _ ((_root_.map_ne_zero _).2 hx)
  · exact Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ ((_root_.map_ne_zero _).2 hx)
  · exact (finprod_induction (fun y : ℝ => 0 < y) one_pos (fun _ _ => mul_pos) hpos).ne'

private theorem log_eq_lem_134 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Real.log (max a b) = Real.posLog (a / b) + Real.log b := by
  rcases le_or_gt a b with h | h
  · rw [max_eq_right h, (Real.posLog_eq_zero_iff _).2, zero_add]
    rw [abs_of_nonneg (div_nonneg ha hb.le)]
    exact (div_le_one hb).2 h
  · have ha' : 0 < a := hb.trans h
    rw [max_eq_left h.le, Real.posLog_eq_log, Real.log_div ha'.ne' hb.ne', sub_add_cancel]
    rw [abs_of_nonneg (div_nonneg ha hb.le)]
    exact (one_le_div hb).2 h.le

private theorem sum_mem_lem_30 {α β : Type} (T : Finset β) (f : β → α → ℝ)
    (h : ∀ c ∈ T, (f c).HasFiniteSupport) : (fun a => ∑ c ∈ T, f c a).HasFiniteSupport :=
  (T.finite_toSet.biUnion fun c hc => h c hc).subset fun a ha => by
    by_contra hn
    simp only [Set.mem_iUnion, Finset.mem_coe, Function.mem_support, not_exists, not_not] at hn
    exact ha (Finset.sum_eq_zero fun c hc => hn c hc)

private theorem fin_place_log_height_mem_of_inf_place_lem (T : Finset F) :
    ∑ v : InfinitePlace F, v.mult * ∑ c ∈ T, Real.posLog (v c) +
      ∑ᶠ w : FinitePlace F, ∑ c ∈ T, Real.posLog (w c) = ∑ c ∈ T, Height.logHeight₁ c := by
  rw [finsum_sum_comm T _ fun c _ => fin_place_finite_lem c]
  simp_rw [Finset.mul_sum, logHeight₁_eq, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

private theorem log_height_le_lem_144 {x₁ x₂ : F} (h₂ : x₂ ≠ 0) (T : Finset F) (Q : Finset F) (hQ : 0 ∉
    Q)
    (a : InfinitePlace F → F) (b : FinitePlace F → F) (hb : ∀ w, b w ∈ Q) {L B : ℝ}
    (h_mem_hyp_368 : ∀ v : InfinitePlace F, v x₁ ≤ Real.exp (L + B * ∑ c ∈ T, Real.posLog (v c)) * v (a v) ∧
      v x₂ ≤ Real.exp (L + B * ∑ c ∈ T, Real.posLog (v c)) * v (a v))
    (hfin : ∀ w : FinitePlace F, w x₁ ≤ Real.exp (B * ∑ c ∈ T, Real.posLog (w c)) * w (b w) ∧
      w x₂ ≤ Real.exp (B * ∑ c ∈ T, Real.posLog (w c)) * w (b w)) :
    Height.logHeight₁ (x₁ / x₂) ≤ finrank ℚ F * L + B * ∑ c ∈ T, Height.logHeight₁ c +
      (∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ w : FinitePlace F, Real.log (w (b
          w))) := by
  have key : ∀ (u : AbsoluteValue F ℝ) (e q : ℝ), u x₁ ≤ Real.exp e * q → u x₂ ≤ Real.exp e * q →
      Real.posLog (u (x₁ / x₂)) + Real.log (u x₂) ≤ e + Real.log q := by
    intro u e q h1 h2
    have hu2 : 0 < u x₂ := u.pos h₂
    have hq : 0 < q := pos_of_mul_pos_right (hu2.trans_le h2) (Real.exp_pos e).le
    rw [map_div₀, ← log_eq_lem_134 (u.nonneg _) hu2, ← Real.log_exp e, ← Real.log_mul (Real.exp_pos
        e).ne' hq.ne']
    exact Real.log_le_log (lt_max_of_lt_right hu2) (max_le h1 h2)
  have mvpoly_poly_tot_deg_le_lem_206 := fin_place_log_eq_zero_of_inf_place_lem_4 h₂
  have h_step_hyp_10668 : (fun w : FinitePlace F => Real.posLog (w (x₁ / x₂))).HasFiniteSupport :=
    fin_place_finite_lem _
  have h_step_hyp_62976 : (fun w : FinitePlace F => Real.log (w x₂)).HasFiniteSupport := fin_place_log_eq_lem
      h₂
  have h_fin_place_sum_mem_hyp : (fun w : FinitePlace F => B * ∑ c ∈ T, Real.posLog (w c)).HasFiniteSupport :=
    Function.HasFiniteSupport.mul_right (fun _ => B)
      (sum_mem_lem_30 T (fun c (w : FinitePlace F) => Real.posLog (w c)) fun c _ =>
        fin_place_finite_lem c)
  have h_fin_place_log_eq_hyp_26 : (fun w : FinitePlace F => Real.log (w (b w))).HasFiniteSupport := by
    refine (Q.finite_toSet.biUnion fun q hq => fin_place_log_eq_lem (fun h => hQ (h ▸ hq))).subset
        ?_
    intro w hw
    exact Set.mem_biUnion (hb w) hw
  have h_sum_hyp_220 : ∑ᶠ w : FinitePlace F, (Real.posLog (w (x₁ / x₂)) + Real.log (w x₂)) ≤
      ∑ᶠ w : FinitePlace F, (B * ∑ c ∈ T, Real.posLog (w c) + Real.log (w (b w))) :=
    finsum_le_finsum (h_step_hyp_10668.add h_step_hyp_62976) (h_fin_place_sum_mem_hyp.add h_fin_place_log_eq_hyp_26) fun w => key w.1 _ _ (hfin w).1 (hfin w).2
  have h_sum_hyp_10 : ∑ v : InfinitePlace F, v.mult * (Real.posLog (v (x₁ / x₂)) + Real.log (v x₂)) ≤
      ∑ v : InfinitePlace F, v.mult * (L + B * ∑ c ∈ T, Real.posLog (v c) + Real.log (v (a v))) :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (key v.1 _ _ (h_mem_hyp_368 v).1 (h_mem_hyp_368 v).2) (by
        positivity)
  rw [finsum_add_distrib (h_step_hyp_10668) (h_step_hyp_62976)] at h_sum_hyp_220
  rw [finsum_add_distrib h_fin_place_sum_mem_hyp h_fin_place_log_eq_hyp_26, ← mul_finsum] at h_sum_hyp_220
  simp only [mul_add, Finset.sum_add_distrib] at h_sum_hyp_10
  have hd : ∑ v : InfinitePlace F, (v.mult : ℝ) * L = finrank ℚ F * L := by
    rw [← Finset.sum_mul]
    exact_mod_cast congrArg (fun n : ℕ => (n : ℝ) * L) InfinitePlace.sum_mult_eq
  have hΛ := fin_place_log_height_mem_of_inf_place_lem T
  have hB : ∑ v : InfinitePlace F, (v.mult : ℝ) * (B * ∑ c ∈ T, Real.posLog (v c)) =
      B * ∑ v : InfinitePlace F, v.mult * ∑ c ∈ T, Real.posLog (v c) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [logHeight₁_eq, ← hΛ]
  nlinarith [h_sum_hyp_220, h_sum_hyp_10, mvpoly_poly_tot_deg_le_lem_206, hd, hB]

omit [NumberField F] in
private theorem exp_sum_le_lem_16 (w : AbsoluteValue F ℝ) (S : Finset F) {c : F} (hc : c ∈ S) :
    w c ≤ Real.exp (∑ c ∈ S, Real.posLog (w c)) := by
  have hx : w c ≤ Real.exp (Real.posLog (w c)) := by
    rcases le_or_gt (w c) 0 with h | h
    · exact h.trans (Real.exp_pos _).le
    · calc w c = Real.exp (Real.log (w c)) := (Real.exp_log h).symm
        _ ≤ Real.exp (Real.posLog (w c)) := Real.exp_le_exp.2 (by
          simp only [Real.posLog_def, Pi.sup_apply, Pi.zero_apply]; exact le_max_right _ _)
  exact hx.trans (Real.exp_le_exp.2 (Finset.single_le_sum (f := fun c => Real.posLog (w c))
    (fun _ _ => Real.posLog_nonneg) hc))

theorem witt_subspace_prop_of_inf_place_lem_2 {ι : Type} (Ξ : Finset ι) (q : ι → F) (U : ι → AbsoluteValue F ℝ →
    Prop) {x₁ x₂ : F}
    (hx₂ : x₂ ≠ 0) (S : Finset F) {N : ℕ} (hN : 1 ≤ N) (E : ℝ)
    (h₁ : ∀ w : AbsoluteValue F ℝ, ∀ ν : ℝ, 1 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∃ u ∈ Ξ,
      IsInfPlaceFinPlaceLePred w N x₁ (ν ^ N * w (q u)) ∧ IsInfPlaceFinPlaceLePred w N x₂ (ν ^ N * w (q u)))
    (h₂ : ∀ w : AbsoluteValue F ℝ, IsNonarchimedean w → (∀ c ∈ S, w c ≤ 1) → ∃ u ∈ Ξ,
      w x₁ ≤ w (q u) ∧ w x₂ ≤ w (q u) ∧ U u w)
    (h_step_hyp_47216 : ∀ (a : InfinitePlace F → ι) (b : FinitePlace F → ι), (∀ v, a v ∈ Ξ) → (∀ w, b w ∈ Ξ) →
      (∀ w : FinitePlace F, (∀ c ∈ S, w c ≤ 1) → U (b w) w.1) →
        infPlaceFinPlaceFinrankDef (fun v => q (a v)) (fun w => q (b w)) ≤ E) :
    ht (x₁ / x₂) ≤ Real.log N + N * ∑ c ∈ S, ht c + E := by
  classical
  set Λ : AbsoluteValue F ℝ → ℝ := fun w => ∑ c ∈ S, Real.posLog (w c) with h_step_hyp_40176
  have h_le_hyp_6862 : ∀ w, 0 ≤ Λ w := fun w => Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
  have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast hN
  have deriv_coeff_nat_deg_le_lem_6 : ∀ w : AbsoluteValue F ℝ, Real.exp (Λ w) ^ N = Real.exp (N * Λ w) := fun w => by
    rw [← Real.exp_nat_mul]
  have h_mem_hyp_368 : ∀ v : InfinitePlace F, ∃ u ∈ Ξ, v x₁ ≤ Real.exp (Real.log N + N * Λ v.1) * v (q u) ∧
      v x₂ ≤ Real.exp (Real.log N + N * Λ v.1) * v (q u) := by
    intro v
    obtain ⟨u, hu, h1, h2⟩ := h₁ v.1 (Real.exp (Λ v.1)) (Real.one_le_exp (h_le_hyp_6862 _))
      fun c hc => exp_sum_le_lem_16 v.1 S hc
    refine ⟨u, hu, ?_, ?_⟩
    · calc v x₁ ≤ N * (Real.exp (Λ v.1) ^ N * v (q u)) := h1.1
        _ = Real.exp (Real.log N + N * Λ v.1) * v (q u) := by
          rw [deriv_coeff_nat_deg_le_lem_6, Real.exp_add, Real.exp_log val_fld_4070]; ring
    · calc v x₂ ≤ N * (Real.exp (Λ v.1) ^ N * v (q u)) := h2.1
        _ = Real.exp (Real.log N + N * Λ v.1) * v (q u) := by
          rw [deriv_coeff_nat_deg_le_lem_6, Real.exp_add, Real.exp_log val_fld_4070]; ring
  have hfin : ∀ w : FinitePlace F, ∃ u ∈ Ξ, (w x₁ ≤ Real.exp (N * Λ w.1) * w (q u) ∧
      w x₂ ≤ Real.exp (N * Λ w.1) * w (q u)) ∧ ((∀ c ∈ S, w c ≤ 1) → U u w.1) := by
    intro w
    have hna : IsNonarchimedean w.1 := fun x y => FinitePlace.add_le w x y
    have matrix_linear_le_lem_796 : 1 ≤ Real.exp (N * Λ w.1) := Real.one_le_exp (by positivity [h_le_hyp_6862 w.1])
    by_cases h_step_hyp_58940 : ∀ c ∈ S, w c ≤ 1
    · obtain ⟨u, hu, h1, h2, hU⟩ := h₂ w.1 hna h_step_hyp_58940
      refine ⟨u, hu, ⟨?_, ?_⟩, fun _ => hU⟩
      · exact h1.trans (le_mul_of_one_le_left (w.1.nonneg _) matrix_linear_le_lem_796)
      · exact h2.trans (le_mul_of_one_le_left (w.1.nonneg _) matrix_linear_le_lem_796)
    · obtain ⟨u, hu, h1, h2⟩ := h₁ w.1 (Real.exp (Λ w.1)) (Real.one_le_exp (h_le_hyp_6862 _))
        fun c hc => exp_sum_le_lem_16 w.1 S hc
      refine ⟨u, hu, ⟨?_, ?_⟩, fun h => absurd h h_step_hyp_58940⟩
      · rw [← deriv_coeff_nat_deg_le_lem_6]; exact h1.2 hna
      · rw [← deriv_coeff_nat_deg_le_lem_6]; exact h2.2 hna
  choose a ha hba using h_mem_hyp_368
  choose b hb h_ne_zero_hyp_1932 hU using hfin
  have polynomial_rings_eq_lem_1442 : ∀ w : FinitePlace F, q (b w) ≠ 0 := by
    intro w h0
    have h := (h_ne_zero_hyp_1932 w).2
    rw [h0, map_zero, mul_zero] at h
    exact (w.1.pos hx₂).not_ge h
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := h_step_hyp_47216 a b ha hb hU
  have diff_on_diff_exists_lem_8 := log_height_le_lem_144 hx₂ S ((Ξ.image q).erase 0) (Finset.notMem_erase 0 _)
    (fun v => q (a v)) (fun w => q (b w))
    (fun w => Finset.mem_erase.2 ⟨polynomial_rings_eq_lem_1442 w, Finset.mem_image_of_mem _ (hb w)⟩) (L := Real.log N) (B :=
        N)
    (fun v => hba v) (fun w => h_ne_zero_hyp_1932 w)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  simp only [infPlaceFinPlaceFinrankDef] at polynomial_rings_eq_of_mvpoly_poly_lem_560
  rw [div_le_iff₀ hd] at polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_eq_hyp_7622 : ∀ x : F, Height.logHeight₁ x = finrank ℚ F * ht x := by
    intro x
    simp only [ht]
    field_simp
  simp only [h_eq_hyp_7622, ← Finset.mul_sum] at diff_on_diff_exists_lem_8
  refine le_of_mul_le_mul_left ?_ hd
  nlinarith [diff_on_diff_exists_lem_8, polynomial_rings_eq_of_mvpoly_poly_lem_560]

end WittSubspaceNs360

end Corollaries.Curves

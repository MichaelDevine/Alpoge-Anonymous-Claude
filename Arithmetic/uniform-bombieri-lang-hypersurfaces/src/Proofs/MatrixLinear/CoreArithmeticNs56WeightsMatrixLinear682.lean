import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56
open Hyperbolic (Space2 matrixNormSumDef)

section Weights
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma matrix_linear_prop_lem_682 (hM : IsMvpolyPolyProdExistsPred2) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {B : X → ℝ}
    (hB : U.MatrixLinearNs220 B) (k : ℕ) : U.MatrixLinearNs220 ((k : ℝ) • B) := by
  obtain ⟨-, -, -, -, -, hz, -, matrix_linear_le_lem_250, -⟩ := hM n X U hU
  induction k with
  | zero => simpa using hz
  | succ k ih => rw [Nat.cast_succ, add_smul, one_smul]; exact matrix_linear_le_lem_250 _ _ ih hB

private lemma matrix_linear_prop_lem_1384 (hM : IsMvpolyPolyProdExistsPred2) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ ψ : X → ℝ}
    (hφ : U.MatrixLinearNs48 φ) (hψ : U.MatrixLinearNs48 ψ) : U.MatrixLinearNs48 (φ + ψ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  obtain ⟨-, -, -, -, -, -, -, matrix_linear_le_lem_250, -⟩ := hM n X U hU
  exact ⟨B + C, B' + C', matrix_linear_le_lem_250 _ _ hB hC, matrix_linear_le_lem_250 _ _ hB' hC', by abel⟩

private lemma matrix_linear_prop_lem_540 (hM : IsMvpolyPolyProdExistsPred2) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ : X → ℝ}
    (hφ : U.MatrixLinearNs48 φ) (k : ℕ) : U.MatrixLinearNs48 ((k : ℝ) • φ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  exact ⟨(k : ℝ) • B, (k : ℝ) • B', matrix_linear_prop_lem_682 hM hU hB k, matrix_linear_prop_lem_682 hM hU hB' k,
    smul_sub _ _ _⟩

private lemma matrix_linear_prop_lem_1646 (hM : IsMvpolyPolyProdExistsPred2) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ : X → ℝ}
    (hφ : U.MatrixLinearNs48 φ) (k : ℤ) : U.MatrixLinearNs48 ((k : ℝ) • φ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact ⟨(j : ℝ) • B, (j : ℝ) • B', matrix_linear_prop_lem_682 hM hU hB j, matrix_linear_prop_lem_682 hM hU hB' j,
      by push_cast; rw [smul_sub]⟩
  · exact ⟨(j : ℝ) • B', (j : ℝ) • B, matrix_linear_prop_lem_682 hM hU hB' j, matrix_linear_prop_lem_682 hM hU hB j,
      by push_cast; rw [neg_smul, smul_sub, neg_sub]⟩

private lemma matrix_linear_prop_lem_1774 {U : MatrixLinearNs626 X n} {φ : X → ℝ} (hφ : U.MatrixLinearNs48 φ) : U.ConvexMeasureAlgebraNs φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma matrix_linear_prop_lem_1502 (hM : IsMvpolyPolyProdExistsPred2) {d : ℕ} {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {y : X → Space2 d}
    {κ : X → ℝ} (hψ : U.MatrixLinearNs220 (IsSuppAbsLePred y)) (hκ : U.MatrixLinearNs48 κ) (v : ℤ × ℤ × ℤ) : U.MatrixLinearNs48 (U.polynomial_rings_mem_lem_2 y κ v) := by
  obtain ⟨-, -, -, -, -, hz, hα, -, -⟩ := hM n X U hU
  have hα' : U.MatrixLinearNs48 U.α := ⟨U.α, 0, hα, hz, (sub_zero _).symm⟩
  have hψ' : U.MatrixLinearNs48 (IsSuppAbsLePred y) := ⟨IsSuppAbsLePred y, 0, hψ, hz, (sub_zero _).symm⟩
  exact matrix_linear_prop_lem_1384 hM hU (matrix_linear_prop_lem_1384 hM hU (matrix_linear_prop_lem_1646 hM hU hα' _)
    (matrix_linear_prop_lem_1646 hM hU hψ' _)) (matrix_linear_prop_lem_1646 hM hU hκ _)

end Weights

private lemma matrix_linear_eq_lem_9722 {X : Type} {n d : ℕ} (U : MatrixLinearNs626 X n) (y : X → Space2 d) (κ : X → ℝ) (v : ℤ × ℤ × ℤ) (m : ℕ) :
    U.polynomial_rings_mem_lem_2 y κ ((m : ℤ) * v.1, (m : ℤ) * v.2.1, (m : ℤ) * v.2.2) = (m : ℝ) • U.polynomial_rings_mem_lem_2 y κ v := by
  simp only [MatrixLinearNs626.polynomial_rings_mem_lem_2, Int.cast_mul, Int.cast_natCast, mul_smul, smul_add]


private lemma matrix_linear_eq_lem_13042 (f : ℕ → ℤ) (c : ℝ) (n m : ℕ) :
    (fwdDiff 1)^[n] (fun k => (f k : ℝ) / c) m = (((fwdDiff 1)^[n] f m : ℤ) : ℝ) / c := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  ring

private lemma matrix_linear_le_of_submodule_lem_82 {X : Type} {A B : Set (X → ℂ)} (hAB : A ⊆ B)
    [Module.Finite ℂ (Submodule.span ℂ B)] : dim A ≤ dim B :=
  Submodule.finrank_mono (Submodule.span_mono hAB)

theorem tensor_liouville_prop_lem_94 : IsArtinGaloisEqPred580 := by
  intro l card_le_of_mvpoly_poly_lem_20 common val_fld_2960 val_fld_806 val_fld_3864 abelian_heights_ne_zero_lem_372 lowerBound val_fld_768 deep artin_galois_eq_lem_1622 n d M X _ U V y κ v
    hD h_step_hyp_30200 η hη
  obtain ⟨h_step_hyp_41956, hopen, h_step_hyp_41566, ⟨b, hind⟩, hcan⟩ := hD
  obtain ⟨⟨J, hUV⟩, h, hh, infPlaceFinPlaceDiscrDef⟩ := h_step_hyp_30200
  have hUs : U.IsMvpolyPolyAbsNeZeroPred2 := h_step_hyp_41956.1
  obtain ⟨-, -, -, -, -, h_eq_hyp_4974, h_step_hyp_4644, -, h_step_hyp_55290⟩ := l.matrix_linear_prop_of_norm_lem_16 (n + 1) X U hUs
  obtain ⟨hψ, -⟩ := val_fld_768 (n + 1) d X U y hUs h_step_hyp_41566
  have hκ : U.MatrixLinearNs48 κ := by
    obtain ⟨c, hc⟩ := hcan.free
    exact ⟨κ + (c : ℝ) • U.α, (c : ℝ) • U.α, hc, matrix_linear_prop_lem_682 l.matrix_linear_prop_of_norm_lem_16 hUs h_step_hyp_4644 c,
      (add_sub_cancel_right _ _).symm⟩
  have h_step_hyp_57016 : U.MatrixLinearNs48 (U.polynomial_rings_mem_lem_2 y κ v) := matrix_linear_prop_lem_1502 l.matrix_linear_prop_of_norm_lem_16 hUs hψ hκ v
  obtain ⟨h_step_hyp_36406, h_step_hyp_48592, h_step_hyp_7674, h_step_hyp_35636⟩ := l.change (n + 1) X U V J h_step_hyp_41956 hUV
  have hVs : V.IsMvpolyPolyAbsNeZeroPred2 := h_step_hyp_36406.1
  obtain ⟨-, -, -, -, -, -, h_step_hyp_53682, -, h_step_hyp_47078⟩ := l.matrix_linear_prop_of_norm_lem_16 (n + 1) X V hVs
  obtain ⟨T, I, -, h_prime_mem_hyp_6, h_mem_hyp_3372, -⟩ := common (n + 1) X U V V J J h_step_hyp_41956 hUV hUV
  obtain ⟨-, -, h_step_hyp_25846, h_step_hyp_584⟩ := l.change (n + 1) X V T I h_step_hyp_36406 h_mem_hyp_3372
  set g := V.IsAbsEventuallyPred14 (matrixLinearDef_20 y)
  obtain ⟨X', _, π, e, m', he, hm', hcov, hlift, hroots, h_le_hyp_13234⟩ :=
    deep n d ⌈2 * |g| / η⌉₊ X (Fin (M + 1)) U y b (fun i => κ + ((i : ℕ) : ℝ) • U.polynomial_rings_mem_lem_2 y κ v) h_step_hyp_41956 hopen h_step_hyp_41566
      hind (fun i => matrix_linear_prop_lem_1384 l.matrix_linear_prop_of_norm_lem_16 hUs hκ (matrix_linear_prop_lem_540 l.matrix_linear_prop_of_norm_lem_16 hUs h_step_hyp_57016 i)) η hη
  obtain ⟨h_step_hyp_52216, -, -, -, h_step_hyp_53120⟩ := h_step_hyp_35636 X' π e hcov
  obtain ⟨h_step_hyp_39160, -, -, -, h_step_hyp_15818⟩ := h_step_hyp_584 X' π e h_step_hyp_52216
  obtain ⟨hWs, h_tot_deg_le_hyp, -⟩ := l.cover (n + 1) X X' V π e hVs h_step_hyp_52216
  have matrix_linear_eq_zero_lem_1192 : (0 : ℝ) < e := by exact_mod_cast he
  refine ⟨fun m => (((dim ((V.pull π).matrix_linear_eventually_lem_2 ((m : ℝ) • (V.pull π).α)) : ℤ) : ℝ) / e), ?_, ?_, ?_⟩
  · obtain ⟨coeff_ne_zero_of_val_lem, -, -, -, -, h_eq_hyp_7388⟩ := l.line n
    obtain ⟨-, -, -, -, -, h_step_hyp_59616, -, -, -⟩ := l.matrix_linear_prop_of_norm_lem_16 (n + 1) X' (V.pull π) hWs
    have h_eq_hyp_9156 := card_le_of_mvpoly_poly_lem_20.val_fld_3290 n X' (V.pull π) 0 hWs h_step_hyp_59616
    have h_step_hyp_18880 := artin_galois_eq_lem_1622 n d m' e X X' U V J y κ π h_step_hyp_41956 h_step_hyp_41566 hκ hcan.finite hUV hcov (by omega) hroots
    obtain ⟨L, val_fld_5668, hL2, val_fld_4420⟩ := (h_eq_hyp_9156.and ((h_eq_hyp_7388 X' (V.pull π) hWs).and h_step_hyp_18880)).exists
    obtain ⟨hCs, h_step_hyp_45570, -⟩ := hL2
    obtain ⟨-, -, -, -, -, h_eq_hyp_5310, -, -, -⟩ := l.matrix_linear_prop_of_norm_lem_16 1 X' ((V.pull π).poly_eq_lem_2 L) hCs
    have val_fld_5594 : ((V.pull π).poly_eq_lem_2 L).degree_2 0 = 0 := by
      have := ((l.degree X' _ hCs).2.2.2.2 0 (Submodule.zero_mem _)).2.1 0
      simpa using this
    have h_le_hyp_11328 : 2 * g / m' ≤ η := by
      have h_ne_zero_hyp_428 : (0 : ℝ) < m' := by exact_mod_cast (show 0 < m' by omega)
      have h1 : 2 * |g| / η < m' := (Nat.le_ceil _).trans_lt (by exact_mod_cast hm')
      rw [div_lt_iff₀ hη] at h1
      rw [div_le_iff₀ h_ne_zero_hyp_428]
      nlinarith [le_abs_self g]
    intro m hm
    have h_eq_hyp_6686 := val_fld_5668 m hm
    simp only [zero_add] at h_eq_hyp_6686
    have h_eq_hyp_1778 := card_le_of_mvpoly_poly_lem_20.val_fld_1850 X' ((V.pull π).poly_eq_lem_2 L) 0 m hCs h_eq_hyp_5310 hm
    simp only [zero_add] at h_eq_hyp_1778
    rw [matrix_linear_eq_lem_13042 (fun k => (dim ((V.pull π).matrix_linear_eventually_lem_2 ((k : ℝ) • (V.pull π).α)) : ℤ)), h_eq_hyp_6686,
      Int.cast_natCast, h_eq_hyp_1778, val_fld_5594, h_step_hyp_45570, h_tot_deg_le_hyp, le_div_iff₀ matrix_linear_eq_zero_lem_1192]
    have h_eq_hyp_112 := val_fld_4420
    push_cast at h_eq_hyp_112 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_11328 matrix_linear_eq_zero_lem_1192.le]
  · intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    set t : ℝ := -(2 * n + 4) / m with ht
    have h_step_hyp_63370 : V.MatrixLinearNs220 U.α := h_step_hyp_48592 _ h_step_hyp_4644
    have hφ : V.ConvexMeasureAlgebraNs (V.α + t • U.α) :=
      Submodule.add_mem _ (Submodule.subset_span h_step_hyp_53682) (Submodule.smul_mem _ t (Submodule.subset_span h_step_hyp_63370))
    have h_step_hyp_7254 := (abelian_heights_ne_zero_lem_372 n X V h_step_hyp_36406).2.2 U.α h_step_hyp_63370 t
    have hhom := (val_fld_806 n X V _ h_step_hyp_36406 hφ).2.1 m hm0
    have h_eq_hyp_8672 := (val_fld_3864 n X V T I _ h_step_hyp_36406 h_mem_hyp_3372 (Submodule.smul_mem _ (m : ℝ) hφ)).1
    have h_step_hyp_23524 : T.α = U.α := by
      funext x
      simp only [MatrixLinearNs626.α, h_prime_mem_hyp_6]
    have h_eq_hyp_1476 : V.ConvexMeasureAlgebraNs ((m : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span h_step_hyp_53682)
    have h_log_hyp_276 := lowerBound n e X X' T π ((m : ℝ) • V.α) (h_mem_hyp_3372.1) h_step_hyp_39160 (h_step_hyp_25846 _ h_eq_hyp_1476)
    have hcont : ContinuousOn (((m : ℝ) • V.α) ∘ π) (π ⁻¹' V.Ω) :=
      ((h_step_hyp_47078 _ h_eq_hyp_1476).1.comp h_step_hyp_52216.1.continuousOn fun _ hx => hx)
    rw [(h_step_hyp_15818 _ hcont).2.2.1] at h_log_hyp_276
    have hsplit : (m : ℝ) • V.α - (2 * n + 4 : ℝ) • T.α = (m : ℝ) • (V.α + t • U.α) := by
      rw [h_step_hyp_23524, smul_add, smul_smul, ht, mul_div_cancel₀ _ hm0.ne', neg_smul, sub_eq_add_neg]
    rw [hsplit, h_eq_hyp_8672, hhom] at h_log_hyp_276
    have key : (m : ℝ) ^ (n + 1) * (V.deg_ne_lem + t * ((n + 1) * V.IsAbsEventuallyPred14 U.α)) =
        (m : ℝ) ^ (n + 1) * V.deg_ne_lem - (2 * n + 4) * m ^ n * ((n + 1) * V.IsAbsEventuallyPred14 U.α) := by
      rw [ht, pow_succ]
      field_simp
      ring
    have deriv_coeff_nat_deg_le_lem_6 : (0 : ℝ) ≤ (m : ℝ) ^ (n + 1) := by positivity
    beta_reduce
    rw [Int.cast_natCast, ← mul_div_assoc, le_div_iff₀ matrix_linear_eq_zero_lem_1192, ← key]
    have := mul_le_mul_of_nonneg_left h_step_hyp_7254 deriv_coeff_nat_deg_le_lem_6
    have hdim : (((V.pull π).matrix_linear_eventually_lem_2 (((m : ℝ) • V.α) ∘ π))) = (V.pull π).matrix_linear_eventually_lem_2 ((m : ℝ) • (V.pull π).α) := rfl
    rw [hdim] at h_log_hyp_276
    nlinarith
  · intro m hmM
    beta_reduce
    have hb := h_le_hyp_13234 ⟨m, by omega⟩
    simp only at hb
    have h_step_hyp_45010 : U.ConvexMeasureAlgebraNs (U.polynomial_rings_mem_lem_2 y κ v) := matrix_linear_prop_lem_1774 h_step_hyp_57016
    have h_eq_hyp_1476 : V.ConvexMeasureAlgebraNs ((m : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span h_step_hyp_53682)
    have hβ : V.ConvexMeasureAlgebraNs (U.polynomial_rings_mem_lem_2 y κ v - V.α) :=
      Submodule.sub_mem _ (h_step_hyp_7674 _ h_step_hyp_45010) (Submodule.subset_span h_step_hyp_53682)
    have hmul := (val_fld_2960 (n + 1) X X' V π e ((m : ℝ) • V.α) (U.polynomial_rings_mem_lem_2 y κ v - V.α) h m h_step_hyp_36406 h_step_hyp_52216 h_eq_hyp_1476 hβ hh
      infPlaceFinPlaceDiscrDef).2
    rw [← smul_add, add_sub_cancel] at hmul
    have hcont : ContinuousOn (((m : ℝ) • U.polynomial_rings_mem_lem_2 y κ v) ∘ π) (π ⁻¹' U.Ω) :=
      ((h_step_hyp_55290 _ (Submodule.smul_mem _ _ h_step_hyp_45010)).1.comp hcov.1.continuousOn fun _ hx => hx)
    rw [(h_step_hyp_53120 _ hcont).2.2.1] at hmul
    have hsub := hcan.bounded ((m : ℤ) * v.1, (m : ℤ) * v.2.1, (m : ℤ) * v.2.2) X' π e hcov hlift
    rw [matrix_linear_eq_lem_9722] at hsub
    obtain ⟨h_step_hyp_58358, -, -, -, -, h_step_hyp_33632, -⟩ := l.cover (n + 1) X X' U π e hUs hcov
    have h_step_hyp_36102 : U.ConvexMeasureAlgebraNs (κ + (m : ℝ) • U.polynomial_rings_mem_lem_2 y κ v) :=
      Submodule.add_mem _ (matrix_linear_prop_lem_1774 hκ) (Submodule.smul_mem _ _ h_step_hyp_45010)
    have := ((l.val_fld_2340 (n + 1) X' (U.pull π) h_step_hyp_58358).2 _ (h_step_hyp_33632 _ h_step_hyp_36102)).2.1
    have hle : dim ((V.pull π).matrix_linear_eventually_lem_2 ((m : ℝ) • (V.pull π).α)) ≤
        dim ((U.pull π).core_arithmetic_eq_lem_244 ((κ + (m : ℝ) • U.polynomial_rings_mem_lem_2 y κ v) ∘ π)) :=
      hmul.trans (matrix_linear_le_of_submodule_lem_82 hsub)
    have hle' : ((n + 1).factorial * dim ((V.pull π).matrix_linear_eventually_lem_2 ((m : ℝ) • (V.pull π).α)) : ℝ) ≤
        e * (U.convex_measure_eq_lem_7024 (κ + (m : ℝ) • U.polynomial_rings_mem_lem_2 y κ v - (1 / 2 : ℝ) • IsSuppAbsLePred y) + η) :=
      le_trans (by gcongr) hb
    rw [Int.cast_natCast, ← mul_div_assoc, div_le_iff₀ matrix_linear_eq_zero_lem_1192]
    linarith

end Arithmetic2.MilnorWood.CoreArithmeticNs56

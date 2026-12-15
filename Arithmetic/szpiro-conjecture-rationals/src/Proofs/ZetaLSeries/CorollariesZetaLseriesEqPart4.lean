module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart112

@[expose] public section

namespace Corollaries

open Real UpperHalfPlane CongruenceSubgroup

private theorem zeta_lseries_eq_lem_70 (Λ : PeriodPair) :
    ∃ Ω : ℝ, ∀ x : ℝ, (x : ℂ) ∈ Λ.lattice ↔ ∃ n : ℤ, x = n * Ω := by
  let S : AddSubgroup ℝ := Λ.lattice.toAddSubgroup.comap Complex.ofRealHom.toAddMonoidHom
  have hS : ∀ x : ℝ, x ∈ S ↔ (x : ℂ) ∈ Λ.lattice := fun x => Iff.rfl
  have hdisc : DiscreteTopology S := by
    let e : S → Λ.lattice := fun x => ⟨((x : ℝ) : ℂ), (hS x).1 x.2⟩
    have hc : Continuous e :=
      (Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _
    have hi : Function.Injective e := by
      intro x y h
      exact Subtype.ext (Complex.ofReal_injective (congrArg Subtype.val h))
    exact DiscreteTopology.of_continuous_injective hc hi
  have hcyc : IsAddCyclic S := AddSubgroup.discrete_iff_addCyclic.mpr hdisc
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  refine ⟨(g : ℝ), fun x => ?_⟩
  rw [← hS]
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨x, hx⟩)
    refine ⟨n, ?_⟩
    have h := congrArg Subtype.val hn
    simp only [AddSubgroup.coe_zsmul] at h
    rw [← h, zsmul_eq_mul]
  · rintro ⟨n, rfl⟩
    rw [← zsmul_eq_mul]
    exact S.zsmul_mem g.2 n

private theorem zeta_lseries_lt_of_diff_on_diff_lem {L G : ℂ → ℂ} {σ : ℝ} (hσ : σ < 2)
    (hL : DifferentiableOn ℂ L {s : ℂ | σ < s.re}) (hG : Differentiable ℂ G)
    (h : ∀ s : ℂ, 2 < s.re → L s = G s) : ∀ s : ℂ, σ < s.re → L s = G s := by
  have hU : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h_le_hyp_5712 := hL.analyticOnNhd hU
  have h_le_hyp_4510 : AnalyticOnNhd ℂ G {s : ℂ | σ < s.re} := fun s _ => hG.analyticAt s
  have hpre : IsPreconnected {s : ℂ | σ < s.re} := (convex_halfSpace_re_gt σ).isPreconnected
  have h3 : (3 : ℂ) ∈ {s : ℂ | σ < s.re} := by
    change σ < (3 : ℂ).re
    norm_num
    linarith
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : L =ᶠ[nhds (3 : ℂ)] G := by
    have hmem : {s : ℂ | (2 : ℝ) < s.re} ∈ nhds (3 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with s hs
    exact h s hs
  intro s hs
  exact h_le_hyp_5712.eqOn_of_preconnected_of_eventuallyEq h_le_hyp_4510 hpre h3 matrix_linear_eq_of_mvpoly_poly_lem_12 hs

open scoped Classical in
private theorem prod_mem_lem_296 (W : WeierstrassCurve ℤ) :
    abelianHeightsDef_422 W = ∏ p ∈ W.Δ.natAbs.primeFactors, if (p : ℤ) ∣ W.c₄ then p ^ 2 else p := by
  unfold abelianHeightsDef_422 prodDef_90
  exact Finset.prod_congr rfl fun p _ => by split_ifs <;> rfl

private theorem abelian_heights_ne_zero_lem_74 (W : WeierstrassCurve ℤ) : 1 ≤ abelianHeightsDef_422 W := by
  unfold abelianHeightsDef_422 prodDef_90
  change 0 < _
  refine Finset.prod_pos fun p hp => ?_
  have := Nat.pos_of_mem_primeFactors hp
  split_ifs <;> positivity

private theorem log_exp_lt_lem_4 : Real.log 110592 < 12 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : Real.exp 12 = Real.exp 1 ^ 12 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  calc (110592 : ℝ) < 2.7182818283 ^ 12 := by norm_num
    _ ≤ Real.exp 1 ^ 12 :=
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) Real.exp_one_gt_d9.le 12

private theorem log_le_lem_1482 {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (h : (M : ℝ) ≤ 110592 * N) :
    0 ≤ 1 + Real.log M ∧ 1 + Real.log M ≤ 13 + Real.log N := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : 0 ≤ Real.log M := Real.log_nonneg hM'
  refine ⟨by linarith, ?_⟩
  have h1 : Real.log M ≤ Real.log (110592 * N) := Real.log_le_log (by linarith) h
  rw [Real.log_mul (by norm_num) (by positivity)] at h1
  linarith [log_exp_lt_lem_4]

private theorem zeta_lseries_le_lem_38 {M N : ℕ} (h : (M : ℝ) ≤ 110592 * N) :
    (M : ℝ) ^ (1 / 4 : ℝ) ≤ 19 * (N : ℝ) ^ (1 / 4 : ℝ) := by
  calc (M : ℝ) ^ (1 / 4 : ℝ) ≤ (110592 * N : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h (by norm_num)
    _ = (110592 : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 19 * (N : ℝ) ^ (1 / 4 : ℝ) := by
        gcongr
        calc (110592 : ℝ) ^ (1 / 4 : ℝ) ≤ ((19 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
          _ = 19 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num

private theorem abelian_heights_le_lem_376 {M N : ℕ} (n : ℕ) (h : (M : ℝ) ≤ 110592 * N) :
    (M : ℝ) ^ (1 / (n + 1) : ℝ) ≤ 110592 * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
  have he0 : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  have he1 : (1 / (n + 1) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  calc (M : ℝ) ^ (1 / (n + 1) : ℝ) ≤ (110592 * N : ℝ) ^ (1 / (n + 1) : ℝ) :=
        Real.rpow_le_rpow (by positivity) h he0
    _ = (110592 : ℝ) ^ (1 / (n + 1) : ℝ) * (N : ℝ) ^ (1 / (n + 1) : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 110592 * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
        gcongr
        calc (110592 : ℝ) ^ (1 / (n + 1) : ℝ) ≤ (110592 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
          _ = 110592 := Real.rpow_one _

private theorem zeta_lseries_le_lem_26 {a b x y S : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hx0 : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x ≤ 19 * y) (hS : 0 ≤ S) :
    10 ^ 9 * a ^ 3 * (1 * 10 ^ 4 * 1 * x * a) * S ≤ 10 ^ 15 * b ^ 4 * y * S := by
  have polynomial_rings_eq_lem_496 : 0 ≤ b := ha0.trans hab
  have h1 : a ^ 4 * x ≤ b ^ 4 * (19 * y) := by gcongr
  have hP : 0 ≤ b ^ 4 * y * S := by positivity
  calc 10 ^ 9 * a ^ 3 * (1 * 10 ^ 4 * 1 * x * a) * S = 10 ^ 13 * (a ^ 4 * x) * S := by ring
    _ ≤ 10 ^ 13 * (b ^ 4 * (19 * y)) * S := by gcongr
    _ = 19 / 100 * (10 ^ 15 * b ^ 4 * y * S) := by ring
    _ ≤ 10 ^ 15 * b ^ 4 * y * S := by nlinarith

private theorem zeta_lseries_le_lem_42 {C a b x y S : ℝ} (hC : 0 ≤ C) (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hx0 : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ 110592 * y) (hS : 0 ≤ S) :
    10 ^ 9 * a ^ 3 * (C * x) * S ≤ 10 ^ 15 * C * b ^ 3 * y * S := by
  have polynomial_rings_eq_lem_496 : 0 ≤ b := ha0.trans hab
  have hP : 0 ≤ C * b ^ 3 * y * S := by positivity
  calc 10 ^ 9 * a ^ 3 * (C * x) * S ≤ 10 ^ 9 * b ^ 3 * (C * (110592 * y)) * S := by gcongr
    _ = 110592 / 10 ^ 6 * (10 ^ 15 * C * b ^ 3 * y * S) := by ring
    _ ≤ 10 ^ 15 * C * b ^ 3 * y * S := by nlinarith

private theorem zeta_lseries_le_lem_34 {ε K : ℝ} (hK : 1 ≤ K) (N : ℕ) : 0 ≤ sizeRoot ε K N := by
  unfold sizeRoot
  have : 0 ≤ K * (36 * (N : ℝ)) ^ (1 + ε) := mul_nonneg (by linarith) (by positivity)
  positivity

private theorem zeta_lseries_prop_of_abs_lem (h_step_hyp_52294 : IsAbsIffPred44) (h_step_hyp_39358 : IsWittSubspaceNeZeroPred50) (primeDef_116 : IsWittSubspaceNeZeroPred36)
    (h_step_hyp_37990 : IsMatrixLinearExistsPred452) (h_mvpoly_poly_hyp_76 : AbelianHeightsNs170) {ε K : ℝ} (hε : 0 < ε) (h_le_hyp_15370 : ε < 1 / 5)
    (hK : 1 ≤ K) (h_step_hyp_11966 : AbcStatement.NaturalInequalityAt ε K) (W : WeierstrassCurve ℤ) (Λ : PeriodPair) (M : ℕ)
    (f : CuspForm (CongruenceSubgroup.Gamma0 M) 2) (w : ℤ) (σ : ℝ) (L : ℂ → ℂ) (hΔ : W.Δ ≠ 0)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
      W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|)
    (hg₂ : Λ.g₂ = (W.c₄ : ℂ) / 12) (hg₃ : Λ.g₃ = (W.c₆ : ℂ) / 216) (hM : 1 ≤ M)
    (hq : ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
      (((W.baseChange ℚ).LFunction n : ℤ) : ℂ))
    (hw : w = 1 ∨ w = -1) (hf : ∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
      f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ)
    (hσ : σ < 1) (h_eq_hyp_5348 : DifferentiableOn ℂ L {s : ℂ | σ < s.re})
    (h_le_hyp_1048 : ∀ s : ℂ, 3 / 2 < s.re → L s = (W.baseChange ℚ).LSeries s) (val_fld_5668 : L 1 ≠ 0) :
    ∃ G : ℂ → ℂ, (∀ s : ℂ, σ < s.re → L s = G s) ∧ IsMatrixLinearExistsPred600 f ∧
      (M : ℝ) ≤ 110592 * abelianHeightsDef_422 W ∧ ∀ B : ℝ, IsAbelianHeightsExistsPred116 f G 0 B →
        ∃ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ Λ.lattice ↔ ∃ n : ℤ, x = n * Ω) ∧ ∀ r : ℚ, L 1 = r * Ω →
          |(r.num : ℝ)| ≤ 10 ^ 9 * (1 + Real.log M) ^ 3 * B * sizeRoot ε K (abelianHeightsDef_422 W) := by
  have hper : IsAbelianHeightsEqPred336 (W.map (Int.castRingHom ℂ)) Λ :=
    ⟨by rw [hg₂, WeierstrassCurve.map_c₄]; simp, by rw [hg₃, WeierstrassCurve.map_c₆]; simp⟩
  have h_mem_hyp_568 : IsAbelianHeightsPropPred32 W Λ f := ⟨hΔ, artin_galois_exists_of_submodule_matrix_lem, hper, hM, hq⟩
  have hfr : IsMatrixLinearExistsPred600 f := by
    rcases hw with rfl | rfl
    · exact ⟨1, by simpa using hf⟩
    · exact ⟨-1, by simpa using hf⟩
  have h_deriv_eq_hyp_6 := h_mvpoly_poly_hyp_76 W hΔ artin_galois_exists_of_submodule_matrix_lem
  have h_eq_hyp_4524 := h_step_hyp_39358 M f _ hM hq (by rw [h_deriv_eq_hyp_6.2.1]; norm_num) hfr
  have hdvd := primeDef_116 W _ M hΔ h_deriv_eq_hyp_6 h_eq_hyp_4524
  have hN1 := abelian_heights_ne_zero_lem_74 W
  have hMN : M ≤ 110592 * abelianHeightsDef_422 W :=
    Nat.le_of_dvd (by positivity) (by simpa using hdvd)
  obtain ⟨G, hG⟩ := (h_step_hyp_37990 M f _ hM hq).1
  have h_eq_hyp_4060 : ∀ s : ℂ, σ < s.re → L s = G s := by
    refine zeta_lseries_lt_of_diff_on_diff_lem (by linarith) h_eq_hyp_5348 hG.1 fun s hs => ?_
    rw [h_le_hyp_1048 s (by linarith), hG.2 s hs]
    rfl
  refine ⟨G, h_eq_hyp_4060, hfr, by exact_mod_cast hMN, fun B hB => ?_⟩
  obtain ⟨Ω, h_step_hyp_61992⟩ := zeta_lseries_eq_lem_70 Λ
  refine ⟨Ω, h_step_hyp_61992, fun r hr => ?_⟩
  have h1 : L 1 = G 1 := h_eq_hyp_4060 1 (by simpa using hσ)
  rw [h1] at hr val_fld_5668
  exact h_step_hyp_52294 ε K hε h_le_hyp_15370 hK h_step_hyp_11966 W Λ M f G B h_mem_hyp_568 hG hB Ω h_step_hyp_61992 r hr val_fld_5668

theorem zeta_lseries_eq_lem_12 : IsCoreArithmeticEqPred2972 := by
  intro h_step_hyp_52294 h_step_hyp_39358 primeDef_116 h_step_hyp_37990 h_mvpoly_poly_hyp_76 ε K hε h_le_hyp_15370 hK h_step_hyp_11966
  refine ⟨?_, fun n => ?_⟩
  · intro W Λ M f w σ L hΔ artin_galois_exists_of_submodule_matrix_lem hg₂ hg₃ hM hq hw hf hσ h_eq_hyp_5348 h_le_hyp_1048 _ val_fld_5668
    obtain ⟨G, -, hfr, hMN, h_eq_hyp_1326⟩ := zeta_lseries_prop_of_abs_lem h_step_hyp_52294 h_step_hyp_39358 primeDef_116 h_step_hyp_37990 h_mvpoly_poly_hyp_76 hε h_le_hyp_15370 hK h_step_hyp_11966
      W Λ M f w σ L hΔ artin_galois_exists_of_submodule_matrix_lem hg₂ hg₃ hM hq hw hf hσ h_eq_hyp_5348 h_le_hyp_1048 val_fld_5668
    obtain ⟨Ω, h_step_hyp_61992, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := h_eq_hyp_1326 _ (Or.inl ⟨hfr, rfl⟩)
    refine ⟨Ω, h_step_hyp_61992, fun r hr => (supp_coeff_le_of_mvpoly_poly_lem_80 r hr).trans ?_⟩
    rw [← prod_mem_lem_296]
    obtain ⟨ha0, hab⟩ := log_le_lem_1482 hM (abelian_heights_ne_zero_lem_74 W) hMN
    have hx := zeta_lseries_le_lem_38 hMN
    have hS := zeta_lseries_le_lem_34 (ε := ε) hK (abelianHeightsDef_422 W)
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, zero_add, pow_one]
    exact zeta_lseries_le_lem_26 ha0 hab (by positivity) (by positivity) hx hS
  · intro W Λ M f w σ L hΔ artin_galois_exists_of_submodule_matrix_lem hg₂ hg₃ hM hq hw hf hσ h_eq_hyp_5348 h_le_hyp_1048 IsConvexMeasureExistsPred82 val_fld_5668
    obtain ⟨G, h_eq_hyp_4060, -, hMN, h_eq_hyp_1326⟩ := zeta_lseries_prop_of_abs_lem h_step_hyp_52294 h_step_hyp_39358 primeDef_116 h_step_hyp_37990 h_mvpoly_poly_hyp_76 hε h_le_hyp_15370 hK h_step_hyp_11966
      W Λ M f w σ L hΔ artin_galois_exists_of_submodule_matrix_lem hg₂ hg₃ hM hq hw hf hσ h_eq_hyp_5348 h_le_hyp_1048 val_fld_5668
    have h_step_hyp_8710 : ∀ s : ℂ, 1 < s.re → G s ≠ 0 := fun s hs => by
      rw [← h_eq_hyp_4060 s (by linarith)]
      exact IsConvexMeasureExistsPred82 s hs
    obtain ⟨Ω, h_step_hyp_61992, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := h_eq_hyp_1326 _ (Or.inr ⟨h_step_hyp_8710, n, rfl⟩)
    refine ⟨Ω, h_step_hyp_61992, fun r hr => (supp_coeff_le_of_mvpoly_poly_lem_80 r hr).trans ?_⟩
    rw [← prod_mem_lem_296]
    obtain ⟨ha0, hab⟩ := log_le_lem_1482 hM (abelian_heights_ne_zero_lem_74 W) hMN
    have hx := abelian_heights_le_lem_376 n hMN
    have hS := zeta_lseries_le_lem_34 (ε := ε) hK (abelianHeightsDef_422 W)
    exact zeta_lseries_le_lem_42 (Nat.cast_nonneg _) ha0 hab (by positivity) (by positivity) hx hS

end Corollaries

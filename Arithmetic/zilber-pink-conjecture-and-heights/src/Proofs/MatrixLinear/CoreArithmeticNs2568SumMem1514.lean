import Mathlib
import Proofs.MatrixLinear.CoreArithmeticNs2568ModuleUnit
import Proofs.MatrixLinear.CoreArithmeticNs2568MatrixLinearLe
import Proofs.MatrixLinear.CoreArithmeticNs2568AbsExists316

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem sum_mem_lem_1514 {ι : Type} (A : CoreArithmeticNs1920 n K) (s : Finset ι) (x : ι → IsPolynomialRingsEqPred490 n K) :
    A *ᵥ (∑ i ∈ s, x i) = ∑ i ∈ s, A *ᵥ x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mulVec_add, ih]

theorem matrix_linear_le_lem_928 {H x : IsPolynomialRingsEqPred490 n K} {j : ℤ} (hx : x ∈ lo L H j) : ad L K H *ᵥ x - (j : K) • x ∈ lo L H (j - 1) := by
  have key : lo L H j ≤ (lo L H (j - 1)).comap ((ad L K H).mulVecLin - (j : K) • LinearMap.id) := by
    refine iSup₂_le fun k hk y hy => ?_
    simp only [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Matrix.mulVecLin_apply]
    rw [(matrix_linear_iff_lem_706 L).1 hy, ← sub_smul]
    rcases hk.lt_or_eq with hk | hk
    · exact (lo L H (j - 1)).smul_mem _ (matrix_linear_le_lem_1916 L H (by omega) (matrix_linear_le_lem_878 L H k hy))
    · subst hk; simp
  have := key hx
  simpa using this

theorem matrix_linear_mem_lem_1688 {g : CoreArithmeticNs1920 n K} (hg : PureShimura.L.MatrixLinearNs2814 L g) {H x : IsPolynomialRingsEqPred490 n K} {j : ℤ} (hx : x ∈ wt L H j) :
    g *ᵥ x ∈ wt L (g *ᵥ H) j := by
  rw [matrix_linear_iff_lem_706] at *
  rw [mulVec_mulVec, ← hg H, ← mulVec_mulVec, hx, mulVec_smul]

theorem matrix_linear_le_lem_1624 {g : CoreArithmeticNs1920 n K} (hg : PureShimura.L.MatrixLinearNs2814 L g) (H : IsPolynomialRingsEqPred490 n K) (i : ℤ) :
    lo L H i ≤ (lo L (g *ᵥ H) i).comap g.mulVecLin :=
  iSup₂_le fun k hk y hy => matrix_linear_le_lem_1916 L _ hk (matrix_linear_le_lem_878 L _ k (matrix_linear_mem_lem_1688 L hg hy))

theorem matrix_linear_eq_lem_13732 {g : GL (Fin n) K} (hg : PureShimura.L.MatrixLinearNs2814 L g.1) (H : IsPolynomialRingsEqPred490 n K) (i : ℤ) :
    lo L (g.1 *ᵥ H) i = (lo L H i).map g.1.mulVecLin := by
  refine le_antisymm (fun x hx => ?_) (Submodule.map_le_iff_le_comap.2 (matrix_linear_le_lem_1624 L hg H i))
  have hg' : PureShimura.L.MatrixLinearNs2814 L (g⁻¹).1 := hg.core_arithmetic_eq_lem_90 (Units.mul_inv g)
  have := matrix_linear_le_lem_1624 L hg' (g.1 *ᵥ H) i hx
  simp only [Submodule.mem_comap, Matrix.mulVecLin_apply, mulVec_mulVec, Units.inv_mul, one_mulVec] at this
  exact Submodule.mem_map.2 ⟨_, this, by simp [mulVec_mulVec]⟩

theorem matrix_linear_mem_lem_2272 {c : ℕ} {h : IsPolynomialRingsEqPred490 n K} {π : CoreArithmeticNs1920 n K} {k : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ ({k} : Set ℤ) → π *ᵥ y = y) ∧ (j ∉ ({k} : Set ℤ) → π *ᵥ y = 0))
    (hz : MatrixLinearNs2588 L c h) (x : IsPolynomialRingsEqPred490 n K) : π *ᵥ x ∈ wt L h k := by
  have key : (⊤ : Submodule K (IsPolynomialRingsEqPred490 n K)) ≤ (wt L h k).comap π.mulVecLin := by
    refine hz.symm.le.trans (iSup₂_le fun j _ y hy => ?_)
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
    by_cases hj : j = k
    · subst hj; rw [(hπ j y hy).1 rfl]; exact hy
    · rw [(hπ j y hy).2 hj]; exact Submodule.zero_mem _
  exact key Submodule.mem_top

theorem matrix_linear_eq_zero_lem_920 {h : IsPolynomialRingsEqPred490 n K} {π : CoreArithmeticNs1920 n K} {k : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ ({k} : Set ℤ) → π *ᵥ y = y) ∧ (j ∉ ({k} : Set ℤ) → π *ᵥ y = 0))
    {l : ℤ} (hl : l < k) {x : IsPolynomialRingsEqPred490 n K} (hx : x ∈ lo L h l) : π *ᵥ x = 0 := by
  have key : lo L h l ≤ LinearMap.ker π.mulVecLin :=
    iSup₂_le fun j hj y hy => by
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact (hπ j y hy).2 (by simp only [Set.mem_singleton_iff]; omega)
  simpa using key hx

theorem sum_mem_lem_52 {c : ℕ} {h : IsPolynomialRingsEqPred490 n K} {h_step_hyp_20498 : ℤ → CoreArithmeticNs1920 n K}
    (hπ : ∀ k, ∀ j, ∀ y ∈ wt L h j, (j ∈ ({k} : Set ℤ) → h_step_hyp_20498 k *ᵥ y = y) ∧ (j ∉ ({k} : Set ℤ) → h_step_hyp_20498 k *ᵥ y = 0))
    (hz : MatrixLinearNs2588 L c h) (x : IsPolynomialRingsEqPred490 n K) : ∑ k ∈ Finset.Icc (-(c : ℤ)) c, h_step_hyp_20498 k *ᵥ x = x := by
  have key : (⊤ : Submodule K (IsPolynomialRingsEqPred490 n K)) ≤ LinearMap.ker ((∑ k ∈ Finset.Icc (-(c : ℤ)) c, h_step_hyp_20498 k) - 1).mulVecLin := by
    refine hz.symm.le.trans (iSup₂_le fun j hj y hy => ?_)
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec, one_mulVec, sum_mem_lem_862, sub_eq_zero]
    rw [Finset.sum_eq_single j (fun k _ hk => (hπ k j y hy).2 (by simpa using Ne.symm hk))
      (fun hj' => absurd (Finset.mem_Icc.2 hj) hj'), (hπ j j y hy).1 rfl]
  have := key (Submodule.mem_top (x := x))
  simpa [sub_mulVec, sum_mem_lem_862, sub_eq_zero] using this

theorem matrix_linear_eq_lem_1026 {c : ℕ} {h : IsPolynomialRingsEqPred490 n K} {π π' : CoreArithmeticNs1920 n K} {j k : ℤ}
    (hπ : ∀ i, ∀ y ∈ wt L h i, (i ∈ ({k} : Set ℤ) → π *ᵥ y = y) ∧ (i ∉ ({k} : Set ℤ) → π *ᵥ y = 0))
    (hπ' : ∀ i, ∀ y ∈ wt L h i, (i ∈ ({j + k} : Set ℤ) → π' *ᵥ y = y) ∧ (i ∉ ({j + k} : Set ℤ) → π' *ᵥ y = 0))
    (hz : MatrixLinearNs2588 L c h) {y : IsPolynomialRingsEqPred490 n K} (hy : y ∈ wt L h j) (d : IsPolynomialRingsEqPred490 n K) :
    π' *ᵥ (ad L K d *ᵥ y) = ad L K (π *ᵥ d) *ᵥ y := by
  let T : IsPolynomialRingsEqPred490 n K →ₗ[K] IsPolynomialRingsEqPred490 n K := π'.mulVecLin ∘ₗ matrixLinearDef_1058 L y - matrixLinearDef_1058 L y ∘ₗ π.mulVecLin
  have key : (⊤ : Submodule K (IsPolynomialRingsEqPred490 n K)) ≤ LinearMap.ker T := by
    refine hz.symm.le.trans (iSup₂_le fun l _ x hx => ?_)
    simp only [T, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply, matrixLinearDef_1058,
      LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero]
    have hb := matrix_linear_mem_lem_920 L hx hy
    by_cases hl : l = k
    · subst hl; rw [(hπ' _ _ hb).1 (by simp; ring), (hπ l x hx).1 rfl]
    · rw [(hπ' _ _ hb).2 (by simp; omega), (hπ l x hx).2 hl, PureShimura.L.sum_eq_zero_lem_176, zero_mulVec]
  have := key (Submodule.mem_top (x := d))
  simpa [T, matrixLinearDef_1058, sub_eq_zero] using this
end

theorem matrix_linear_eq_lem_4692 (hG : IsFinrankEqPred26) (hE : IsArtinGaloisExistsPred356) (hU : IsArtinGaloisExistsPred586) (hF : CoreArithmeticNs1604) : IsFinrankExistsPred178 := by
  intro c
  obtain ⟨IsLogSumLePred8, h_step_hyp_55322⟩ := hG c
  obtain ⟨polynomialRingsDef_178, hCE⟩ := hE c
  obtain ⟨MatrixLinearFramesNs, h_step_hyp_49010⟩ := hU c
  obtain ⟨polynomialRingsDef_1176, hCF⟩ := hF c
  refine ⟨(MatrixLinearFramesNs + polynomialRingsDef_1176 + 2) * (MatrixLinearFramesNs + 1) + IsLogSumLePred8, ?_⟩
  intro n L K _ _ v b h_step_hyp_7150 V h h' r s hz hh hV h_le_hyp_3440 h0 hrs finrank_le_lem_260
  have hb := matrix_linear_le_lem_2060 L v h_step_hyp_7150
  have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
  have hp0 : ∀ k : ℕ, 0 ≤ b ^ k := fun k => by linarith [hp k]
  have h_le_hyp_9172 : ∀ k ≤ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 2) * (MatrixLinearFramesNs + 1) + IsLogSumLePred8, b ^ k * r ≤ b ^ ((MatrixLinearFramesNs + polynomialRingsDef_1176 + 2) * (MatrixLinearFramesNs + 1) + IsLogSumLePred8) * r :=
    fun k hk => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk) h0
  obtain ⟨h_det_hyp_70, -, -⟩ := hCE n L K v b h_step_hyp_7150
  have hz' := matrix_linear_eq_lem_7674 L hz
  have h_mem_hyp_2458 : -h ∈ V := V.neg_mem h_le_hyp_3440
  have hs0 : 0 ≤ s := h0.trans hrs
  have h_le_hyp_11988 : ∀ g : GL (Fin n) K, g ∈ IsSubmoduleAbsExistsPred80 L K → PureShimura.L.MatrixLinearNs2814 L g.1 := fun g hg =>
    ((Submonoid.mem_units_iff _ _).1 (h_det_hyp_70 hg).1).1
  constructor
  · intro hcf hz2 h_step_hyp_23750 hs polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_47996
    have h_mem_hyp_3406 := hCF n L K v b h_step_hyp_7150 V h r (fun i => V ⊓ lo L h' i) Set.univ hz hh hV h_le_hyp_3440 h0
      (lt_of_le_of_lt (h_le_hyp_9172 polynomialRingsDef_1176 (by nlinarith)) polynomial_rings_eq_of_mvpoly_poly_lem_560) trivial
      (fun i _ => ⟨inf_le_left, fun x hx y hy => ⟨hV x hx.1 y hy.1, by simpa using matrix_linear_mem_lem_72 L hx.2 hy.2⟩,
        (h_step_hyp_47996 i).1, (h_step_hyp_47996 i).2⟩)
    obtain ⟨u, hu, h_step_hyp_36160⟩ := h_mem_hyp_3406
    have hr1 : b ^ polynomialRingsDef_1176 * r < 1 := lt_of_le_of_lt (h_le_hyp_9172 polynomialRingsDef_1176 (by nlinarith)) polynomial_rings_eq_of_mvpoly_poly_lem_560
    have hB := (h_step_hyp_49010 n L K v b h_step_hyp_7150 V h (b ^ polynomialRingsDef_1176 * r) hz hh hV h_le_hyp_3440 (mul_nonneg (hp0 _) h0) (by linarith)).2
    obtain ⟨huG, -, h_step_hyp_29152, -, -, -⟩ := hB u hu
    obtain ⟨-, h_eventually_hyp_30, -, -, -, -⟩ := hB u⁻¹ h_step_hyp_29152
    have hδ : b ^ MatrixLinearFramesNs * (b ^ polynomialRingsDef_1176 * r) = b ^ (MatrixLinearFramesNs + polynomialRingsDef_1176) * r := by ring
    have hδ1 : b ^ MatrixLinearFramesNs * (b ^ polynomialRingsDef_1176 * r) ≤ 1 := by
      rw [hδ]; linarith [h_le_hyp_9172 (MatrixLinearFramesNs + polynomialRingsDef_1176) (by nlinarith)]
    have h_step_hyp_33568 : MatrixLinearNs2280 v 1 (u⁻¹).1 := matrix_linear_eq_lem_466 v h_eventually_hyp_30 hδ1
    have h_eq_hyp_9392 : PureShimura.L.MatrixLinearNs2814 L (u⁻¹).1 := h_le_hyp_11988 _ ((IsSubmoduleAbsExistsPred80 L K).inv_mem huG)
    have h_mem_hyp_1448 : ∀ i y, y ∈ V ⊓ lo L h i → u.1 *ᵥ y ∈ V ⊓ lo L h' i := fun i y hy => by
      rw [← h_step_hyp_36160 i trivial]; exact Submodule.mem_map_of_mem hy
    have h_step_hyp_16948 : ∀ i w, w ∈ V ⊓ lo L h' i → (u⁻¹).1 *ᵥ w ∈ V ⊓ lo L h i := fun i w hw => by
      rw [← h_step_hyp_36160 i trivial] at hw
      obtain ⟨z, matrix_linear_eq_lem_13028, rfl⟩ := hw
      simpa [mulVec_mulVec] using matrix_linear_eq_lem_13028
    obtain ⟨h2, h_log_height_hyp⟩ : ∃ h2, h2 = (u⁻¹).1 *ᵥ h' := ⟨_, rfl⟩
    have h_mem_hyp_412 : h' ∈ V ⊓ lo L h' 0 :=
      ⟨h_step_hyp_23750, matrix_linear_le_lem_878 L h' 0 ((matrix_linear_iff_lem_706 L).2 (by rw [PureShimura.L.matrix_linear_eq_zero_lem_986]; simp))⟩
    have h_mem_hyp_2598 : h2 ∈ V := by rw [h_log_height_hyp]; exact (h_step_hyp_16948 0 h' h_mem_hyp_412).1
    have h_mem_hyp_2414 : h2 - h ∈ V := V.sub_mem h_mem_hyp_2598 h_le_hyp_3440
    have val_fld_2826 : ∀ j y, y ∈ V → y ∈ wt L h j → ad L K (h2 - h) *ᵥ y ∈ lo L h (j - 1) := by
      intro j y hy hyw
      have huy := h_mem_hyp_1448 j y ⟨hy, matrix_linear_le_lem_878 L h j hyw⟩
      have hw : ad L K h' *ᵥ (u.1 *ᵥ y) - (j : K) • (u.1 *ᵥ y) ∈ V ⊓ lo L h' (j - 1) :=
        ⟨V.sub_mem (hV h' h_step_hyp_23750 _ huy.1) (V.smul_mem _ huy.1), matrix_linear_le_lem_928 L huy.2⟩
      have := (h_step_hyp_16948 (j - 1) _ hw).2
      have e1 : (u⁻¹).1 *ᵥ (ad L K h' *ᵥ (u.1 *ᵥ y)) = ad L K h2 *ᵥ y := by
        rw [mulVec_mulVec, h_eq_hyp_9392 h', ← mulVec_mulVec, mulVec_mulVec y (u⁻¹).1 u.1, h_log_height_hyp]; simp
      have e2 : (u⁻¹).1 *ᵥ ((j : K) • (u.1 *ᵥ y)) = (j : K) • y := by
        rw [mulVec_smul, mulVec_mulVec]; simp
      rw [mulVec_sub, e1, e2] at this
      rw [PureShimura.L.matrix_linear_eq_lem_7996, sub_mulVec, (matrix_linear_iff_lem_706 L).1 hyw]
      exact this
    have h_step_hyp_30096 := h_step_hyp_55322 n L K v b h_step_hyp_7150 h hz hh
    choose h_step_hyp_20498 h_step_hyp_18484 h_step_hyp_9362 h_ideal_hyp_106 using fun k : ℤ => h_step_hyp_30096 {k}
    have h_mem_hyp_2218 : ∀ x ∈ V, ad L K h *ᵥ x ∈ V := fun x hx => hV h h_le_hyp_3440 x hx
    have prop_fld_860 : ∀ k : ℤ, 0 ≤ k → ∀ y ∈ V, ad L K (h_step_hyp_20498 k *ᵥ (h2 - h)) *ᵥ y = 0 := by
      intro k hk y hy
      rw [← sum_mem_lem_52 L h_ideal_hyp_106 hz y, sum_mem_lem_1514]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h_mem_hyp_924 : h_step_hyp_20498 j *ᵥ y ∈ V := matrix_linear_mem_of_submodule_lem_180 h_mem_hyp_2218 (h_step_hyp_18484 j) hy
      have h_mem_hyp_3650 : h_step_hyp_20498 j *ᵥ y ∈ wt L h j := matrix_linear_mem_lem_2272 L (h_ideal_hyp_106 j) hz y
      rw [← matrix_linear_eq_lem_1026 L (h_ideal_hyp_106 k) (h_ideal_hyp_106 (j + k)) hz h_mem_hyp_3650]
      exact matrix_linear_eq_zero_lem_920 L (h_ideal_hyp_106 (j + k)) (by omega : j - 1 < j + k) (val_fld_2826 j _ h_mem_hyp_924 h_mem_hyp_3650)
    have core_arithmetic_exists_lem_758 : ∀ k : ℤ, 0 ≤ k → h_step_hyp_20498 k *ᵥ (h2 - h) = 0 := fun k hk =>
      hcf _ (matrix_linear_mem_of_submodule_lem_180 h_mem_hyp_2218 (h_step_hyp_18484 k) h_mem_hyp_2414) (prop_fld_860 k hk)
    have h_card_le_hyp_274 : h2 - h ∈ lo L h (-1) := by
      rw [← sum_mem_lem_52 L h_ideal_hyp_106 hz (h2 - h)]
      refine Submodule.sum_mem _ fun k _ => ?_
      by_cases hk : 0 ≤ k
      · rw [core_arithmetic_exists_lem_758 k hk]; exact Submodule.zero_mem _
      · exact matrix_linear_le_lem_1916 L h (by omega) (matrix_linear_le_lem_878 L h k (matrix_linear_mem_lem_2272 L (h_ideal_hyp_106 k) hz _))
    set core_arithmetic_eq_lem_13686 := b ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * s with hrm
    have h_le_hyp_2286 : 0 ≤ core_arithmetic_eq_lem_13686 := mul_nonneg (hp0 _) hs0
    have hdb : ConvexMeasureSitesNs v core_arithmetic_eq_lem_13686 (h2 - h) := by
      have e : h2 - h = (u⁻¹).1 *ᵥ (h' - h) + ((u⁻¹).1 - 1) *ᵥ h := by
        rw [h_log_height_hyp, mulVec_sub, sub_mulVec, one_mulVec]; abel
      rw [e]
      refine ConvexMeasureSitesNs.add (matrix_linear_le_lem_1488 v (h_step_hyp_33568.suppCoeffDef hs zero_le_one hs0) ?_)
        (matrix_linear_le_lem_1488 v (h_eventually_hyp_30.suppCoeffDef hh (mul_nonneg (hp0 _) (mul_nonneg (hp0 _) h0)) (by linarith)) ?_)
      · rw [hrm, one_mul]; nlinarith [hp (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1)]
      · rw [hδ, hrm]
        calc b ^ (MatrixLinearFramesNs + polynomialRingsDef_1176) * r * b ≤ b ^ (MatrixLinearFramesNs + polynomialRingsDef_1176) * s * b :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrs (hp0 _)) (by linarith)
          _ = b ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * s := by ring
    set b' := b ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 2) with hb'
    have hbb' : b ≤ b' := by
      calc b = b ^ 1 := (pow_one b).symm
        _ ≤ b' := pow_le_pow_right₀ hb (by omega)
    have h_eq_hyp_4860 : ConvexMeasureSitesNs2 L v c b' := ⟨h_step_hyp_7150.1, le_trans h_step_hyp_7150.2 (mul_le_mul_of_nonneg_right hbb' (v.ν.nonneg _))⟩
    have h_le_hyp_8194 : core_arithmetic_eq_lem_13686 ≤ b' := by
      rw [hrm, hb']
      calc b ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * s ≤ b ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 1) * b := mul_le_mul_of_nonneg_left finrank_le_lem_260 (hp0 _)
        _ = b ^ (MatrixLinearFramesNs + polynomialRingsDef_1176 + 2) := by ring
    have hmem : -(h2 - h) ∈ V ⊓ lo L (-(-h)) (-1) := by
      rw [neg_neg]; exact ⟨V.neg_mem h_mem_hyp_2414, (lo L h (-1)).neg_mem h_card_le_hyp_274⟩
    obtain ⟨u', hu', h_step_hyp_13174⟩ := (h_step_hyp_49010 n L K v b' h_eq_hyp_4860 V (-h) core_arithmetic_eq_lem_13686 hz' (matrix_linear_le_lem_1488 v (matrix_linear_eq_lem_7106 v hh) hbb') hV h_mem_hyp_2458
      h_le_hyp_2286 h_le_hyp_8194).1 _ hmem (matrix_linear_eq_lem_7106 v hdb)
    refine ⟨u, u', matrix_linear_prop_of_submodule_lem_102 L v hu (h_le_hyp_9172 polynomialRingsDef_1176 (by nlinarith)), matrix_linear_prop_of_submodule_lem_102 L v hu' ?_, ?_⟩
    · rw [hb', hrm, ← mul_assoc, ← pow_mul, ← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by nlinarith)) hs0
    · have e : u'.1 *ᵥ h = h2 := by
        have := congrArg Neg.neg h_step_hyp_13174
        rw [Matrix.mulVec_neg, neg_neg] at this
        rw [this]; abel
      rw [Units.val_mul, ← mulVec_mulVec, e, h_log_height_hyp, mulVec_mulVec]; simp
  · intro u u' hu hu' hh' i
    by_cases h_eq_hyp_6070 : 1 ≤ b ^ ((MatrixLinearFramesNs + polynomialRingsDef_1176 + 2) * (MatrixLinearFramesNs + 1) + IsLogSumLePred8) * r
    · have triv : ∀ P Q : Submodule K (IsPolynomialRingsEqPred490 n K), MatrixLinearExpansionNs v (b ^ ((MatrixLinearFramesNs + polynomialRingsDef_1176 + 2) * (MatrixLinearFramesNs + 1) + IsLogSumLePred8) * r) P Q :=
        fun P Q x _ t t0 ht => ⟨0, Q.zero_mem, fun k => by simpa using t0, fun k => by
          simpa using (ht k).trans (by nlinarith)⟩
      exact ⟨triv _ _, triv _ _⟩
    push_neg at h_eq_hyp_6070
    have h_subset_hyp_210 := (h_step_hyp_49010 n L K v b h_step_hyp_7150 V h r hz hh hV h_le_hyp_3440 h0 (hrs.trans finrank_le_lem_260)).2
    have hBs := (h_step_hyp_49010 n L K v b h_step_hyp_7150 V (-h) s hz' (matrix_linear_eq_lem_7106 v hh) hV h_mem_hyp_2458 hs0 finrank_le_lem_260).2
    obtain ⟨huG, combinatoricsGraphDef_132, h_step_hyp_29152, -, -, -⟩ := h_subset_hyp_210 u hu
    obtain ⟨-, h_eventually_hyp_30, -, -, -, -⟩ := h_subset_hyp_210 u⁻¹ h_step_hyp_29152
    obtain ⟨h_mem_hyp_4002, -, h_step_hyp_980, -, h_step_hyp_55970, -⟩ := hBs u' hu'
    obtain ⟨-, -, -, -, h_step_hyp_39064, -⟩ := hBs u'⁻¹ h_step_hyp_980
    simp only [neg_neg] at h_step_hyp_55970 h_step_hyp_39064
    have hcu : b ^ MatrixLinearFramesNs * r ≤ b ^ ((MatrixLinearFramesNs + polynomialRingsDef_1176 + 2) * (MatrixLinearFramesNs + 1) + IsLogSumLePred8) * r := h_le_hyp_9172 MatrixLinearFramesNs (by nlinarith)
    have h_le_hyp_8170 : 0 ≤ b ^ MatrixLinearFramesNs * r := mul_nonneg (hp0 _) h0
    have hu1 : MatrixLinearNs2280 v 1 u.1 := matrix_linear_eq_lem_466 v combinatoricsGraphDef_132 (by linarith)
    have h_lt_hyp_1928 : MatrixLinearNs2280 v 1 (u⁻¹).1 := matrix_linear_eq_lem_466 v h_eventually_hyp_30 (by linarith)
    have hg : PureShimura.L.MatrixLinearNs2814 L (u * u').1 := h_le_hyp_11988 _ ((IsSubmoduleAbsExistsPred80 L K).mul_mem huG h_mem_hyp_4002)
    have hlo : lo L h' i = (lo L h i).map (u * u').1.mulVecLin := by rw [hh']; exact matrix_linear_eq_lem_13732 L hg h i
    have keep : ∀ (w : GL (Fin n) K), (∀ i, ∀ y ∈ lo L h i, w.1 *ᵥ y - y ∈ lo L h (i - 1)) →
        ∀ y ∈ lo L h i, w.1 *ᵥ y ∈ lo L h i := fun w hw y hy => by
      have := (lo L h i).add_mem hy (matrix_linear_le_lem_1916 L h (by omega) (hw i y hy))
      simpa using this
    refine ⟨fun x hx t t0 ht => ?_, fun x hx t t0 ht => ?_⟩
    · rw [hlo] at hx
      obtain ⟨z', hz', rfl⟩ := hx
      refine ⟨u'.1 *ᵥ z', keep u' h_step_hyp_55970 z' hz', ?_, ?_⟩
      · have := h_lt_hyp_1928.suppCoeffDef ht zero_le_one t0
        simpa [mulVec_mulVec] using this
      · have hzt : ConvexMeasureSitesNs v t (u'.1 *ᵥ z') := by
          have := h_lt_hyp_1928.suppCoeffDef ht zero_le_one t0
          simpa [mulVec_mulVec] using this
        have e : (u * u').1.mulVecLin z' - u'.1 *ᵥ z' = (u.1 - 1) *ᵥ (u'.1 *ᵥ z') := by
          rw [Matrix.mulVecLin_apply, Units.val_mul, sub_mulVec, one_mulVec, mulVec_mulVec]
        rw [e]
        exact matrix_linear_le_lem_1488 v (combinatoricsGraphDef_132.suppCoeffDef hzt h_le_hyp_8170 t0) (mul_le_mul_of_nonneg_right hcu t0)
    · have hy : u.1 *ᵥ x ∈ lo L h' i := by
        rw [hlo]
        refine Submodule.mem_map.2 ⟨(u'⁻¹).1 *ᵥ x, keep u'⁻¹ h_step_hyp_39064 x hx, ?_⟩
        simp [mulVec_mulVec]
      refine ⟨u.1 *ᵥ x, hy, by simpa using hu1.suppCoeffDef ht zero_le_one t0, ?_⟩
      have e : x - u.1 *ᵥ x = -((u.1 - 1) *ᵥ x) := by rw [sub_mulVec, one_mulVec]; abel
      rw [e]
      exact matrix_linear_eq_lem_7106 v (matrix_linear_le_lem_1488 v (combinatoricsGraphDef_132.suppCoeffDef ht h_le_hyp_8170 t0) (mul_le_mul_of_nonneg_right hcu t0))

theorem matrix_linear_eq_lem_6636 : IsFinrankExistsPred178 := matrix_linear_eq_lem_4692 matrix_linear_eq_lem_3164 linear_recurrence_eq_lem_24 matrix_linear_eq_lem_12698 matrix_linear_eq_lem_12740

end PureShimura.CoreArithmeticNs2568

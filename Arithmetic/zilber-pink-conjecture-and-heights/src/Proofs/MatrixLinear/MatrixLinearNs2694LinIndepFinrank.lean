import Mathlib
import Proofs.PolynomialRings.BProd94

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.B.MatrixLinearNs2694

open scoped Topology
open Filter Module

noncomputable section

theorem lin_indep_prop_of_finrank_submodule_lem {ι V : Type} [Finite ι] [AddCommGroup V] [Module ℂ V]
    (v : ι → V) (n : ℕ) (hn : n ≤ finrank ℂ (Submodule.span ℂ (Set.range v))) :
    ∃ e : Fin n → ι, LinearIndependent ℂ (v ∘ e) := by
  obtain ⟨κ, a, ha, mvpoly_poly_submodule_exists_lem_6, hli⟩ := exists_linearIndependent' ℂ v
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : finrank ℂ (Submodule.span ℂ (Set.range (v ∘ a))) = Fintype.card κ :=
    finrank_span_eq_card hli
  rw [mvpoly_poly_submodule_exists_lem_6] at hcard
  have hle : n ≤ Fintype.card κ := hcard ▸ hn
  let emb : Fin n ↪ κ := (Fin.castLEEmb hle).trans (Fintype.equivFin κ).symm.toEmbedding
  exact ⟨a ∘ emb, hli.comp emb emb.injective⟩

theorem matrix_det_ne_zero_of_lin_indep_lem_8 {R D : Type} [Fintype R] [Fintype D] (A : Matrix R D ℂ) (n : ℕ)
    (hn : n ≤ A.rank) : ∃ (e₁ : Fin n → R) (e₂ : Fin n → D), (A.submatrix e₁ e₂).det ≠ 0 := by
  rw [Matrix.rank_eq_finrank_span_cols] at hn
  obtain ⟨e₂, he₂⟩ := lin_indep_prop_of_finrank_submodule_lem A.col n hn
  let B : Matrix R (Fin n) ℂ := A.submatrix id e₂
  have hBc : LinearIndependent ℂ B.transpose.row := he₂
  have hBt : B.transpose.rank = n := by rw [hBc.rank_matrix, Fintype.card_fin]
  have h_subset_hyp_210 : n ≤ finrank ℂ (Submodule.span ℂ (Set.range B.row)) := by
    rw [← Matrix.rank_eq_finrank_span_row, ← Matrix.rank_transpose, hBt]
  obtain ⟨e₁, he₁⟩ := lin_indep_prop_of_finrank_submodule_lem B.row n h_subset_hyp_210
  have hC : LinearIndependent ℂ (A.submatrix e₁ e₂).row := he₁
  have hu : IsUnit (A.submatrix e₁ e₂) := Matrix.linearIndependent_rows_iff_isUnit.mp hC
  exact ⟨e₁, e₂, ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero⟩

theorem matrix_linear_le_of_matrix_det_lem_22 {R D : Type} [Fintype R] [Fintype D] (A : Matrix R D ℂ) (n : ℕ)
    (e₁ : Fin n → R) (e₂ : Fin n → D) (h : (A.submatrix e₁ e₂).det ≠ 0) : n ≤ A.rank := by
  have hu : IsUnit (A.submatrix e₁ e₂) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  have h1 := Matrix.rank_of_isUnit _ hu
  rw [Fintype.card_fin] at h1
  exact h1 ▸ Matrix.rank_submatrix_le A e₁ e₂

theorem finrank_deriv_eq_lem {D R : Type} [Fintype D] [Fintype R] [DecidableEq D]
    (h : (D → ℂ) → (R → ℂ)) (x : D → ℂ) :
    (TensorLiouvilleNs66.B.matrix_linear_eq_lem_128 h x).rank = finrank ℂ (LinearMap.range
      ((fderiv ℂ h x : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ))) := by
  have e : (TensorLiouvilleNs66.B.matrix_linear_eq_lem_128 h x).mulVecLin =
      ((fderiv ℂ h x : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ)) := by
    apply LinearMap.ext; intro v
    simp only [TensorLiouvilleNs66.B.matrix_linear_eq_lem_128, Matrix.mulVecLin_apply, LinearMap.toMatrix'_mulVec]
  rw [Matrix.rank, e]

theorem matrix_linear_eq_zero_of_finrank_lem_2 {V K F X : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup K] [Module ℂ K] [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup X] [Module ℂ X]
    (G : V × K →ₗ[ℂ] F) (A : X →ₗ[ℂ] F) (B : V × K →ₗ[ℂ] X) (hG : G = A.comp B)
    (p : F →ₗ[ℂ] V) (hp : p.comp G = LinearMap.fst ℂ V K)
    (hA : finrank ℂ (LinearMap.range A) ≤ finrank ℂ V) (e : K) : G (0, e) = 0 := by
  by_contra hz
  let S : V × ℂ →ₗ[ℂ] F :=
    G.comp (LinearMap.prodMap LinearMap.id (LinearMap.toSpanSingleton ℂ K e))
  have hS : ∀ u c, S (u, c) = G (u, c • e) := fun u c => rfl
  have h_dvd_hyp_36 : ∀ x, p (G x) = x.1 := fun x => LinearMap.congr_fun hp x
  have hinj : Function.Injective S := by
    refine (injective_iff_map_eq_zero S).mpr ?_
    rintro ⟨u, c⟩ huc
    have hu0 : p (S (u, c)) = u := h_dvd_hyp_36 (u, c • e)
    rw [huc, map_zero] at hu0
    subst hu0
    have hc : c • G (0, e) = 0 := by
      rw [← map_smul, Prod.smul_mk, smul_zero]; exact huc
    rcases smul_eq_zero.mp hc with hc | hc
    · simp [hc]
    · exact absurd hc hz
  have h1 : finrank ℂ (LinearMap.range S) = finrank ℂ V + 1 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_self]
  have h2 : LinearMap.range S ≤ LinearMap.range A := by
    refine (LinearMap.range_comp_le_range _ _).trans ?_
    rw [hG]; exact LinearMap.range_comp_le_range B A
  have h3 := Submodule.finrank_mono h2
  omega

theorem matrix_linear_prop_of_finrank_deriv_lem {D R : Type} [Fintype D] [Fintype R] (h : (D → ℂ) → (R → ℂ))
    (hcd : ContDiffAt ℂ 1 h 0)
    (hrank : ∀ᶠ x in 𝓝 (0 : D → ℂ),
      finrank ℂ (LinearMap.range ((fderiv ℂ h x : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ)))
        ≤ finrank ℂ (LinearMap.range
          ((fderiv ℂ h 0 : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ))))
    (hlt : finrank ℂ (LinearMap.range
      ((fderiv ℂ h 0 : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ))) < Fintype.card D) :
    ∃ γ : ℂ → (D → ℂ), γ 0 = 0 ∧ AnalyticAt ℂ γ 0 ∧ deriv γ 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), h (γ w) = h 0 := by
  classical
  set L : (D → ℂ) →L[ℂ] (R → ℂ) := fderiv ℂ h 0 with hL
  set V : Submodule ℂ (R → ℂ) := LinearMap.range (L : (D → ℂ) →ₗ[ℂ] (R → ℂ)) with hV
  set K : Submodule ℂ (D → ℂ) := LinearMap.ker (L : (D → ℂ) →ₗ[ℂ] (R → ℂ)) with hK
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  obtain ⟨W', hKW⟩ := Submodule.exists_isCompl K
  let p : (R → ℂ) →L[ℂ] V :=
    LinearMap.toContinuousLinearMap (Submodule.projectionOnto V W hVW)
  let q : (D → ℂ) →L[ℂ] K :=
    LinearMap.toContinuousLinearMap (Submodule.projectionOnto K W' hKW)
  have hpV : ∀ v : V, p v = v := fun v => Submodule.projectionOnto_apply_left hVW v
  have h_step_hyp_29984 : ∀ v : K, q v = v := fun v => Submodule.projectionOnto_apply_left hKW v
  have hdiff : HasFDerivAt h L 0 := (hcd.differentiableAt one_ne_zero).hasFDerivAt
  let φ : (D → ℂ) → V × K := fun x => (p (h x), q x)
  let T : (D → ℂ) →L[ℂ] V × K := (p.comp L).prod q
  have h_inj_hyp_76 : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun x hx => ?_
    have h1 : p (L x) = 0 := congrArg Prod.fst hx
    have h2 : q x = 0 := congrArg Prod.snd hx
    have h_le_hyp_5122 : L x = 0 := by
      have e1 := hpV ⟨L x, LinearMap.mem_range_self _ x⟩
      rw [show ((⟨L x, LinearMap.mem_range_self _ x⟩ : V) : R → ℂ) = L x from rfl, h1] at e1
      have e2 := congrArg Subtype.val e1
      simpa using e2.symm
    have hxK : x ∈ K := LinearMap.mem_ker.mpr h_le_hyp_5122
    have matrix_linear_eq_lem_9940 := h_step_hyp_29984 ⟨x, hxK⟩
    rw [show ((⟨x, hxK⟩ : K) : D → ℂ) = x from rfl, h2] at matrix_linear_eq_lem_9940
    have matrix_linear_eq_lem_662 := congrArg Subtype.val matrix_linear_eq_lem_9940
    simpa using matrix_linear_eq_lem_662.symm
  have hdim : finrank ℂ (D → ℂ) = finrank ℂ (V × K) := by
    rw [Module.finrank_prod]
    exact (LinearMap.finrank_range_add_finrank_ker (L : (D → ℂ) →ₗ[ℂ] (R → ℂ))).symm
  have h_surj_hyp_22 : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (T : (D → ℂ) →ₗ[ℂ] V × K))).mp h_inj_hyp_76
  let MatrixLinearTypeclass : (D → ℂ) ≃L[ℂ] V × K :=
    (LinearEquiv.ofBijective (T : (D → ℂ) →ₗ[ℂ] V × K) ⟨h_inj_hyp_76, h_surj_hyp_22⟩).toContinuousLinearEquiv
  have h_step_hyp_45116 : (MatrixLinearTypeclass : (D → ℂ) →L[ℂ] V × K) = T := ContinuousLinearMap.ext fun x => rfl
  have h_diff_hyp_44 : HasFDerivAt φ (MatrixLinearTypeclass : (D → ℂ) →L[ℂ] V × K) 0 := by
    rw [h_step_hyp_45116]; exact (p.hasFDerivAt.comp 0 hdiff).prodMk q.hasFDerivAt
  have hφc : ContDiffAt ℂ 1 φ 0 :=
    (p.contDiff.contDiffAt.comp 0 hcd).prodMk q.contDiff.contDiffAt
  have hn : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  set ψ := hφc.localInverse h_diff_hyp_44 hn with h_step_hyp_45494
  have h_step_hyp_23174 : ContDiffAt ℂ 1 ψ (φ 0) := hφc.to_localInverse h_diff_hyp_44 hn
  have h_ne_zero_hyp_1598 : ψ (φ 0) = 0 := hφc.localInverse_apply_image h_diff_hyp_44 hn
  have hri : ∀ᶠ y in 𝓝 (φ 0), φ (ψ y) = y :=
    (hφc.hasStrictFDerivAt' h_diff_hyp_44 hn).eventually_right_inverse
  have h_step_hyp_7344 : HasFDerivAt ψ (MatrixLinearTypeclass.symm : V × K →L[ℂ] (D → ℂ)) (φ 0) :=
    (hφc.hasStrictFDerivAt' h_diff_hyp_44 hn).to_localInverse.hasFDerivAt
  have h_step_hyp_2088 : Tendsto ψ (𝓝 (φ 0)) (𝓝 0) := by
    have := h_step_hyp_23174.continuousAt.tendsto
    rwa [h_ne_zero_hyp_1598] at this
  have h_nat_deg_le_hyp_12 : ∀ᶠ x in 𝓝 (0 : D → ℂ), DifferentiableAt ℂ h x :=
    (hcd.eventually (by simp)).mono fun x hx => hx.differentiableAt one_ne_zero
  have h_eventually_hyp_188 : ∀ᶠ y in 𝓝 (φ 0), DifferentiableAt ℂ ψ y :=
    (h_step_hyp_23174.eventually (by simp)).mono fun y hy => hy.differentiableAt one_ne_zero
  have h_step_hyp_58940 : ∀ᶠ y in 𝓝 (φ 0), DifferentiableAt ℂ ψ y ∧ DifferentiableAt ℂ h (ψ y) ∧
      finrank ℂ (LinearMap.range
        ((fderiv ℂ h (ψ y) : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ))) ≤ finrank ℂ V ∧
      ∀ᶠ y' in 𝓝 y, φ (ψ y') = y' :=
    h_eventually_hyp_188.and ((h_step_hyp_2088.eventually h_nat_deg_le_hyp_12).and ((h_step_hyp_2088.eventually hrank).and hri.eventually_nhds))
  have witt_subspace_eq_zero_lem_174 : ∀ᶠ y in 𝓝 (φ 0), ∀ e : K,
      fderiv ℂ (fun y' => h (ψ y')) y ((0 : V), e) = 0 := by
    filter_upwards [h_step_hyp_58940] with y hy e
    obtain ⟨h_step_hyp_47396, hhy, h_step_hyp_59334, h_step_hyp_23510⟩ := hy
    have hg : HasFDerivAt (fun y' => h (ψ y')) ((fderiv ℂ h (ψ y)).comp (fderiv ℂ ψ y)) y :=
      hhy.hasFDerivAt.comp y h_step_hyp_47396.hasFDerivAt
    have h1 : HasFDerivAt (fun y' => p (h (ψ y')))
        (p.comp ((fderiv ℂ h (ψ y)).comp (fderiv ℂ ψ y))) y :=
      p.hasFDerivAt.comp y hg
    have h2 : HasFDerivAt (fun y' => p (h (ψ y'))) (ContinuousLinearMap.fst ℂ V K) y :=
      hasFDerivAt_fst.congr_of_eventuallyEq (h_step_hyp_23510.mono fun y' hy' => congrArg Prod.fst hy')
    have h12 := h1.unique h2
    rw [hg.fderiv]
    exact matrix_linear_eq_zero_of_finrank_lem_2
      (((fderiv ℂ h (ψ y)).comp (fderiv ℂ ψ y) : V × K →L[ℂ] (R → ℂ)) : V × K →ₗ[ℂ] (R → ℂ))
      ((fderiv ℂ h (ψ y) : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ))
      ((fderiv ℂ ψ y : V × K →L[ℂ] (D → ℂ)) : V × K →ₗ[ℂ] (D → ℂ)) rfl
      (p : (R → ℂ) →ₗ[ℂ] V) (LinearMap.ext fun x => DFunLike.congr_fun h12 x) h_step_hyp_59334 e
  obtain ⟨e, he⟩ : ∃ e : K, e ≠ 0 := by
    have h_ideal_norm_ideal_lt_hyp_12 : 0 < finrank ℂ K := by
      have h7 : finrank ℂ V + finrank ℂ K = finrank ℂ (D → ℂ) :=
        LinearMap.finrank_range_add_finrank_ker (L : (D → ℂ) →ₗ[ℂ] (R → ℂ))
      rw [Module.finrank_fintype_fun_eq_card] at h7
      omega
    exact Module.finrank_pos_iff_exists_ne_zero.mp h_ideal_norm_ideal_lt_hyp_12
  let ℓ : ℂ → V × K := fun w => φ 0 + w • ((0 : V), e)
  have h_has_deriv_hyp_8 : ∀ w, HasDerivAt ℓ ((0 : V), e) w := fun w => by
    have h_dvd_hyp_98 := ((hasDerivAt_id w).smul_const ((0 : V), e)).const_add (φ 0)
    simp only [one_smul] at h_dvd_hyp_98
    exact h_dvd_hyp_98
  have h_step_hyp_7750 : ℓ 0 = φ 0 := by simp [ℓ]
  have h_tendsto_hyp_128 : Tendsto ℓ (𝓝 0) (𝓝 (φ 0)) := by
    have hc : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
    have h_eq_hyp_32 := hc.tendsto 0
    rw [h_step_hyp_7750] at h_eq_hyp_32
    exact h_eq_hyp_32
  refine ⟨fun w => ψ (ℓ w), ?_, ?_, ?_, ?_⟩
  · show ψ (ℓ 0) = 0
    rw [h_step_hyp_7750, h_ne_zero_hyp_1598]
  · apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [h_tendsto_hyp_128.eventually h_eventually_hyp_188] with w hw
    exact hw.comp w (h_has_deriv_hyp_8 w).differentiableAt
  · have h_step_hyp_29200 : HasFDerivAt ψ (MatrixLinearTypeclass.symm : V × K →L[ℂ] (D → ℂ)) (ℓ 0) := by
      rw [h_step_hyp_7750]; exact h_step_hyp_7344
    have hd : HasDerivAt (fun w => ψ (ℓ w)) (MatrixLinearTypeclass.symm ((0 : V), e)) 0 :=
      h_step_hyp_29200.comp_hasDerivAt (0 : ℂ) (h_has_deriv_hyp_8 0)
    rw [hd.deriv]
    intro h0
    apply he
    have h5 := congrArg MatrixLinearTypeclass h0
    simp at h5
    exact h5
  · have hG : ∀ᶠ w in 𝓝 (0 : ℂ), HasDerivAt (fun w => h (ψ (ℓ w))) 0 w := by
      filter_upwards [h_tendsto_hyp_128.eventually (h_step_hyp_58940.and witt_subspace_eq_zero_lem_174)] with w hw
      obtain ⟨⟨h_step_hyp_47396, hhy, -, -⟩, hz⟩ := hw
      have hg : HasFDerivAt (fun y' => h (ψ y')) (fderiv ℂ (fun y' => h (ψ y')) (ℓ w)) (ℓ w) :=
        (hhy.comp (ℓ w) h_step_hyp_47396).hasFDerivAt
      have core_arithmetic_eq_lem_23628 := hg.comp_hasDerivAt w (h_has_deriv_hyp_8 w)
      rw [hz e] at core_arithmetic_eq_lem_23628
      exact core_arithmetic_eq_lem_23628
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hG
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with w hw
    have hconst : h (ψ (ℓ w)) = h (ψ (ℓ 0)) :=
      (convex_ball (0 : ℂ) ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
        (f := fun w => h (ψ (ℓ w)))
        (fun z hz => (hball z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hz, (hball z hz).hasFDerivAt.fderiv]
          simp)
        hw (Metric.mem_ball_self hε)
    rw [hconst, h_step_hyp_7750, h_ne_zero_hyp_1598]

theorem det_eq_zero_lem_26 : TensorLiouvilleNs66.B.DetDerivCardStruct := by
  intro D R _ _ _ h hcd artin_galois_exists_of_submodule_matrix_lem hrk
  classical
  have witt_subspace_eq_zero_lem_174 : ∀ (e₁ : Fin ((TensorLiouvilleNs66.B.matrix_linear_eq_lem_128 h 0).rank + 1) → R)
      (e₂ : Fin ((TensorLiouvilleNs66.B.matrix_linear_eq_lem_128 h 0).rank + 1) → D),
      ((TensorLiouvilleNs66.B.matrix_linear_eq_lem_128 h 0).submatrix e₁ e₂).det = 0 := by
    intro e₁ e₂
    by_contra coeff_ne_zero_of_val_lem
    have := matrix_linear_le_of_matrix_det_lem_22 _ _ e₁ e₂ coeff_ne_zero_of_val_lem
    omega
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ x in 𝓝 (0 : D → ℂ), ∀ (e₁ : Fin ((TensorLiouvilleNs66.B.matrix_linear_eq_lem_128 h 0).rank + 1) → R)
      (e₂ : Fin ((TensorLiouvilleNs66.B.matrix_linear_eq_lem_128 h 0).rank + 1) → D),
      ((TensorLiouvilleNs66.B.matrix_linear_eq_lem_128 h x).submatrix e₁ e₂).det = 0 := by
    rw [eventually_all]; intro e₁
    rw [eventually_all]; intro e₂
    exact artin_galois_exists_of_submodule_matrix_lem _ e₁ e₂ (witt_subspace_eq_zero_lem_174 e₁ e₂)
  have hrank : ∀ᶠ x in 𝓝 (0 : D → ℂ), (TensorLiouvilleNs66.B.matrix_linear_eq_lem_128 h x).rank ≤ (TensorLiouvilleNs66.B.matrix_linear_eq_lem_128 h 0).rank := by
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with x hx
    by_contra hlt
    push Not at hlt
    obtain ⟨e₁, e₂, coeff_ne_zero_of_val_lem⟩ := matrix_det_ne_zero_of_lin_indep_lem_8 (TensorLiouvilleNs66.B.matrix_linear_eq_lem_128 h x) _ (Nat.succ_le_of_lt hlt)
    exact coeff_ne_zero_of_val_lem (hx e₁ e₂)
  simp only [finrank_deriv_eq_lem] at hrank hrk
  exact matrix_linear_prop_of_finrank_deriv_lem h hcd hrank hrk

end

end TensorLiouvilleNs66.B.MatrixLinearNs2694

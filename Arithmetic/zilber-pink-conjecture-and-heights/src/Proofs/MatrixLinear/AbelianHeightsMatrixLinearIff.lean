module
public import Proofs.PolynomialRings.AbelianHeightsMatrix232
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPolyMatrix
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearAbsPart5
public import Proofs.MatrixLinear.AbelianHeightsSchemesCurvesIff

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private lemma matrix_linear_iff_of_mvpoly_poly_lem_20 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (P : MvPolynomial (CoreArithmeticNs3768 g M) L) :
    P ∈ mvpolyPolyIdealDef_176 L i τ M ↔ ∀ z, eval₂ i (fun c => matrixDef_362 M τ z c) P = 0 := by
  rw [mvpolyPolyIdealDef_176, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  have h := RingHom.congr_fun (comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
    (fun c z => matrixDef_362 M τ z c) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)) P
  rw [hc] at h
  have h' : (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
      (fun c z => matrixDef_362 M τ z c) P) z = eval₂ i (fun c => matrixDef_362 M τ z c) P := h
  rw [Pi.zero_apply, h']

private lemma polynomial_rings_ne_zero_of_mvpoly_poly_lem_78 {L : Type} [Field L] (p : MvPolynomial (Fin g) L) :
    ∃ (H : MvPolynomial (Option (Fin g)) L) (D : ℕ), ∀ (K : Type) [Field K] (φ : L →+* K)
      (u : Option (Fin g) → K), u none ≠ 0 →
        eval₂ φ u H = u none ^ D * eval₂ φ (fun j => u (some j) / u none) p := by
  refine ⟨∑ m ∈ p.support, C (p.coeff m) * X none ^ (p.totalDegree - ∑ j, m j) *
      ∏ j, X (some j) ^ m j, p.totalDegree, fun K _ φ u hu => ?_⟩
  rw [eval₂_eq' φ _ p, Finset.mul_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : ∑ j, m j ≤ p.totalDegree := by
    have := le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_prod, div_pow,
    Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
  field_simp

private lemma sum_eq_lem_1652 {n : ℕ} (T : (Fin n → ℂ) →L[ℂ] ℂ) (v : Fin n → ℂ) :
    T v = ∑ k, v k * T (Pi.single k 1) := by
  conv_lhs => rw [show v = ∑ k, v k • (Pi.single k 1 : Fin n → ℂ) by
    ext j; simp [Pi.single_apply]]
  simp [map_sum, map_smul, smul_eq_mul]

private lemma matrix_linear_eq_zero_of_mvpoly_poly_lem_136 {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (U : Set (Fin n → ℂ)) (hU : IsOpen U) (coeff_ne_zero_of_val_lem : U.Nonempty) (h : ∀ w ∈ U, eval w p = 0) :
    p = 0 := by
  obtain ⟨a, ha⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU a ha
  have hinf : ∀ j : Fin n, (Metric.ball (a j) ε).Infinite := fun j =>
    infinite_of_mem_nhds (a j) (Metric.ball_mem_nhds (a j) hε)
  refine MvPolynomial.funext_set (fun j => Metric.ball (a j) ε) hinf fun x hx => ?_
  rw [map_zero]
  exact h x (hball (by rwa [ball_pi a hε]))

private lemma cont_eq_of_matrix_lem {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (I : Option (Fin g) → CoreArithmeticNs3768 g M) : Continuous fun z => matrixDef_878 M τ z I := by
  have hA : ∀ c, AnalyticOnNhd ℂ (fun z => matrixDef_362 M τ z c) Set.univ :=
    fun c => matrix_linear_eq_lem_6734 g M τ hτ c
  unfold matrixDef_878
  refine Continuous.matrix_det ?_
  refine continuous_pi fun s => continuous_pi fun t => ?_
  cases t with
  | none => simpa using continuousOn_univ.mp (hA (I s)).continuousOn
  | some j =>
    simpa using (continuousOn_univ.mp (hA (I s)).fderiv.continuousOn).clm_apply continuous_const

private lemma matrix_linear_eq_zero_of_mvpoly_poly_lem_42 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (I : Option (Fin g) → CoreArithmeticNs3768 g M) (hW : ∃ z, matrixDef_878 M τ z I ≠ 0)
    (p : MvPolynomial (Fin g) ℂ)
    (hp : ∀ z, matrixDef_362 M τ z (I none) ≠ 0 →
      eval (fun j => matrixDef_362 M τ z (I (some j)) / matrixDef_362 M τ z (I none)) p = 0) :
    p = 0 := by
  classical
  have hA : ∀ c, AnalyticOnNhd ℂ (fun z => matrixDef_362 M τ z c) Set.univ :=
    fun c => matrix_linear_eq_lem_6734 g M τ hτ c
  have hcont : ∀ c, Continuous fun z => matrixDef_362 M τ z c :=
    fun c => continuousOn_univ.mp (hA c).continuousOn
  obtain ⟨z0, h_step_hyp_21172⟩ := hW
  have hopen : IsOpen {z | matrixDef_878 M τ z I ≠ 0} :=
    isOpen_ne_fun (cont_eq_of_matrix_lem hτ I) continuous_const
  obtain ⟨matrix_linear_mem_lem_1776, val_fld_3716, matrix_linear_le_lem_662⟩ :
      ∃ matrix_linear_mem_lem_1776, matrixDef_878 M τ matrix_linear_mem_lem_1776 I ≠ 0 ∧ matrixDef_362 M τ matrix_linear_mem_lem_1776 (I none) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun z => matrixDef_362 M τ z (I none)) =ᶠ[nhds z0] fun _ => (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds h_step_hyp_21172] with z hz using hcon z hz
    apply h_step_hyp_21172
    unfold matrixDef_878
    apply Matrix.det_eq_zero_of_row_eq_zero none
    intro t
    cases t with
    | none => simpa using matrix_linear_eq_of_mvpoly_poly_lem_12.eq_of_nhds
    | some k => simp [matrix_linear_eq_of_mvpoly_poly_lem_12.fderiv_eq]
  set val_fld_6330 : (Fin g → ℂ) → ℂ := fun z => matrixDef_362 M τ z (I none) with hθ₀
  set R : (Fin g → ℂ) → Fin g → ℂ := fun z j =>
    matrixDef_362 M τ z (I (some j)) / matrixDef_362 M τ z (I none) with hR
  have h_step_hyp_27608 : AnalyticAt ℂ R matrix_linear_mem_lem_1776 :=
    AnalyticAt.pi fun j => ((hA _) matrix_linear_mem_lem_1776 (Set.mem_univ _)).div ((hA _) matrix_linear_mem_lem_1776 (Set.mem_univ _)) matrix_linear_le_lem_662
  set D := fderiv ℂ R matrix_linear_mem_lem_1776 with hD
  have h_step_hyp_33862 : HasFDerivAt R D matrix_linear_mem_lem_1776 := h_step_hyp_27608.differentiableAt.hasFDerivAt
  have h_inj_hyp_106 : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    intro v core_arithmetic_eq_lem_15176
    by_contra h_ne_zero_hyp_1860
    have artin_galois_le_lem_3434 : ∀ j : Fin g, val_fld_6330 matrix_linear_mem_lem_1776 * fderiv ℂ (fun w => matrixDef_362 M τ w (I (some j))) matrix_linear_mem_lem_1776 v =
        matrixDef_362 M τ matrix_linear_mem_lem_1776 (I (some j)) * fderiv ℂ val_fld_6330 matrix_linear_mem_lem_1776 v := by
      intro j
      have h_step_hyp_24194 : HasFDerivAt (fun w => R w j) ((ContinuousLinearMap.proj j).comp D) matrix_linear_mem_lem_1776 :=
        hasFDerivAt_pi'.1 h_step_hyp_33862 j
      have h0d : HasFDerivAt val_fld_6330 (fderiv ℂ val_fld_6330 matrix_linear_mem_lem_1776) matrix_linear_mem_lem_1776 :=
        ((hA _) matrix_linear_mem_lem_1776 (Set.mem_univ _)).differentiableAt.hasFDerivAt
      have mvpoly_poly_tot_deg_le_lem_206 : HasFDerivAt (fun w => R w j * val_fld_6330 w)
          (R matrix_linear_mem_lem_1776 j • fderiv ℂ val_fld_6330 matrix_linear_mem_lem_1776 + val_fld_6330 matrix_linear_mem_lem_1776 • (ContinuousLinearMap.proj j).comp D) matrix_linear_mem_lem_1776 :=
        h_step_hyp_24194.mul h0d
      have heq : (fun w => R w j * val_fld_6330 w) =ᶠ[nhds matrix_linear_mem_lem_1776]
          fun w => matrixDef_362 M τ w (I (some j)) := by
        filter_upwards [(isOpen_ne_fun (hcont (I none)) continuous_const).mem_nhds matrix_linear_le_lem_662]
          with w hw
        simp only [hR, hθ₀]
        exact div_mul_cancel₀ _ hw
      rw [← heq.fderiv_eq, mvpoly_poly_tot_deg_le_lem_206.fderiv]
      have h_eq_zero_hyp_56 : (D v) j = 0 := by rw [core_arithmetic_eq_lem_15176]; rfl
      simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, h_eq_zero_hyp_56, smul_eq_mul,
        mul_zero, add_zero]
      simp only [hR, hθ₀]
      field_simp
    apply val_fld_3716
    unfold matrixDef_878
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun t => t.elim (-(fderiv ℂ val_fld_6330 matrix_linear_mem_lem_1776 v)) fun k => val_fld_6330 matrix_linear_mem_lem_1776 * v k, ?_, ?_⟩
    · intro h0
      apply h_ne_zero_hyp_1860
      funext k
      have := congr_fun h0 (some k)
      simpa [matrix_linear_le_lem_662, hθ₀] using this
    · funext s
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_option,
        Option.elim, Pi.zero_apply]
      have hsum : ∑ k : Fin g, fderiv ℂ (fun w => matrixDef_362 M τ w (I s)) matrix_linear_mem_lem_1776 (Pi.single k 1) *
          (val_fld_6330 matrix_linear_mem_lem_1776 * v k) = val_fld_6330 matrix_linear_mem_lem_1776 * fderiv ℂ (fun w => matrixDef_362 M τ w (I s)) matrix_linear_mem_lem_1776 v := by
        rw [sum_eq_lem_1652 _ v, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsum]
      cases s with
      | none => simp only [hθ₀]; ring
      | some j => rw [artin_galois_le_lem_3434 j]; ring
  have h_surj_hyp_70 : Function.Surjective D :=
    (LinearMap.injective_iff_surjective (f := (D : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ))).mp h_inj_hyp_106
  let E := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr h_inj_hyp_106)
    (LinearMap.range_eq_top.mpr h_surj_hyp_70)
  have hstrict : HasStrictFDerivAt R (E : (Fin g → ℂ) →L[ℂ] Fin g → ℂ) matrix_linear_mem_lem_1776 := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact h_step_hyp_27608.hasStrictFDerivAt
  have hV : {z | val_fld_6330 z ≠ 0} ∈ nhds matrix_linear_mem_lem_1776 :=
    (isOpen_ne_fun (hcont (I none)) continuous_const).mem_nhds matrix_linear_le_lem_662
  have h_step_hyp_6472 : R '' {z | val_fld_6330 z ≠ 0} ∈ nhds (R matrix_linear_mem_lem_1776) := by
    rw [← hstrict.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map hV
  obtain ⟨U, h_step_hyp_29072, hUo, h_step_hyp_26⟩ := mem_nhds_iff.mp h_step_hyp_6472
  refine matrix_linear_eq_zero_of_mvpoly_poly_lem_136 p U hUo ⟨_, h_step_hyp_26⟩ fun w hw => ?_
  obtain ⟨z, hz, rfl⟩ := h_step_hyp_29072 hw
  exact hp z hz

private def mvpolyPolyDef_2 {L σ : Type} [Field L] (φ : ℂ →+ L) (p : MvPolynomial σ ℂ) :
    MvPolynomial σ L :=
  ∑ m ∈ p.support, monomial m (φ (p.coeff m))

private lemma coeff_eq_of_mvpoly_poly_lem {L σ : Type} [Field L] (φ : ℂ →+ L) (p : MvPolynomial σ ℂ)
    (n : σ →₀ ℕ) : (mvpolyPolyDef_2 φ p).coeff n = φ (p.coeff n) := by
  classical
  unfold mvpolyPolyDef_2
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]

private lemma matrix_linear_eq_of_mvpoly_poly_lem_540 {L σ : Type} [Field L] (φ : ℂ →+ L) (p q : MvPolynomial σ ℂ) :
    mvpolyPolyDef_2 φ (p + q) = mvpolyPolyDef_2 φ p + mvpolyPolyDef_2 φ q := by
  ext n
  simp [coeff_eq_of_mvpoly_poly_lem]

private lemma matrix_linear_eq_lem_52 {L σ : Type} [Field L] (φ : ℂ →+ L) (m : σ →₀ ℕ) (a : ℂ) :
    mvpolyPolyDef_2 φ (monomial m a) = monomial m (φ a) := by
  classical
  ext n
  rw [coeff_eq_of_mvpoly_poly_lem, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

private lemma mvpoly_poly_eq_lem_1230 {L σ : Type} [Field L] (i : L →+* ℂ) (φ : ℂ →+ L)
    (hφ : ∀ a l, φ (a * i l) = φ a * l) (h : MvPolynomial σ ℂ) (q : MvPolynomial σ L) :
    mvpolyPolyDef_2 φ (h * MvPolynomial.map i q) = mvpolyPolyDef_2 φ h * q := by
  classical
  ext n
  rw [coeff_eq_of_mvpoly_poly_lem, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MvPolynomial.coeff_map, hφ, coeff_eq_of_mvpoly_poly_lem]

private lemma matrix_linear_eq_of_mvpoly_poly_lem_382 {L σ ι : Type} [Field L] (φ : ℂ →+ L) (f : σ → ι)
    (p : MvPolynomial σ ℂ) : mvpolyPolyDef_2 φ (rename f p) = rename f (mvpolyPolyDef_2 φ p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a => rw [rename_monomial, matrix_linear_eq_lem_52, matrix_linear_eq_lem_52, rename_monomial]
  | add p q hp hq => rw [map_add, matrix_linear_eq_of_mvpoly_poly_lem_540, matrix_linear_eq_of_mvpoly_poly_lem_540, hp, hq, map_add]

private lemma mvpoly_poly_ne_zero_lem_216 {L : Type} [Field L] (i : L →+* ℂ) {σ ι : Type}
    (f : σ → ι) (J : Ideal (MvPolynomial ι L)) (G : MvPolynomial σ ℂ) (hG : G ≠ 0)
    (hmem : rename f G ∈ Ideal.map (MvPolynomial.map i) J) :
    ∃ G' : MvPolynomial σ L, G' ≠ 0 ∧ rename f G' ∈ J := by
  classical
  let _ : Algebra L ℂ := i.toAlgebra
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hG
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual L ℂ, ψ (G.coeff m) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hm ((Module.forall_dual_apply_eq_zero_iff L (G.coeff m)).mp hcon)
  set φ : ℂ →+ L := ψ.toAddMonoidHom with h_step_hyp_7710
  have hφ : ∀ a l, φ (a * i l) = φ a * l := by
    intro a l
    have matrix_linear_ne_zero_lem_686 : a * i l = l • a := by
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm]
    simp only [h_step_hyp_7710, LinearMap.toAddMonoidHom_coe, matrix_linear_ne_zero_lem_686, map_smul, smul_eq_mul, mul_comm]
  have key : ∀ x ∈ Ideal.map (MvPolynomial.map i) J, ∀ h, mvpolyPolyDef_2 φ (h * x) ∈ J := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      intro h
      rw [mvpoly_poly_eq_lem_1230 i φ hφ]
      exact J.mul_mem_left _ hq
    | zero =>
      intro h
      have : mvpolyPolyDef_2 φ (h * 0) = 0 := by
        ext n
        simp [coeff_eq_of_mvpoly_poly_lem]
      rw [this]
      exact J.zero_mem
    | add x y _ _ hx hy =>
      intro h
      rw [mul_add, matrix_linear_eq_of_mvpoly_poly_lem_540]
      exact J.add_mem (hx h) (hy h)
    | smul a x _ hx =>
      intro h
      rw [smul_eq_mul, ← mul_assoc]
      exact hx (h * a)
  refine ⟨mvpolyPolyDef_2 φ G, fun h0 => hψ ?_, ?_⟩
  · have := congrArg (fun p => p.coeff m) h0
    simpa [coeff_eq_of_mvpoly_poly_lem, h_step_hyp_7710] using this
  · rw [← matrix_linear_eq_of_mvpoly_poly_lem_382]
    simpa using key _ hmem 1

private lemma matrix_linear_eq_of_mvpoly_poly_lem_368 {R : Type} [CommSemiring R] {σ ι : Type} (f : σ → ι)
    (P : MvPolynomial σ R) (d : ℕ) :
    homogeneousComponent d (rename f P) = rename f (homogeneousComponent d P) :=
  (rename_homogeneousComponent d P).symm

private lemma matrix_linear_eq_of_mvpoly_poly_lem_186 {L K σ : Type} [Field L] [Field K] [Algebra L K]
    {H : MvPolynomial σ L} {d : ℕ} (hH : H.IsHomogeneous d) (t : K) (u : σ → K) :
    aeval (fun o => t * u o) H = t ^ d * aeval u H := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ m.support, m i = d := by
    have := hH (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply] at this
    simpa [Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

private lemma mvpoly_poly_eq_lem_1836 {L K ι : Type} [Field L] [Field K] [Algebra L K]
    {H : MvPolynomial (Option ι) L} {d : ℕ} (hH : H.IsHomogeneous d) (u : Option ι → K)
    (hu : u none ≠ 0) :
    aeval (fun j => u (some j) / u none)
        (aeval (fun o : Option ι => o.elim (1 : MvPolynomial ι L) X) H) =
      (u none)⁻¹ ^ d * aeval u H := by
  have hcomp : aeval (fun j => u (some j) / u none)
      (aeval (fun o : Option ι => o.elim (1 : MvPolynomial ι L) X) H) =
      aeval (fun o => (u none)⁻¹ * u o) H := by
    change aeval _ (bind₁ _ H) = _
    rw [aeval_bind₁]
    congr 2
    funext o
    cases o <;> simp [div_eq_inv_mul, hu]
  rw [hcomp, matrix_linear_eq_of_mvpoly_poly_lem_186 hH]

private lemma mvpoly_poly_ne_zero_lem_260 {L : Type} [Field L] [Infinite L] {ι K : Type} [Field K]
    [Algebra L K] (H : MvPolynomial (Option ι) L) (d : ℕ) (hH : H.IsHomogeneous d)
    (coeff_ne_zero_of_val_lem : H ≠ 0) (u : Option ι → K) (hu : u none ≠ 0) (h : aeval u H = 0) :
    ∃ p : MvPolynomial ι L, p ≠ 0 ∧ aeval (fun j => u (some j) / u none) p = 0 := by
  refine ⟨aeval (fun o : Option ι => o.elim (1 : MvPolynomial ι L) X) H, fun hp => coeff_ne_zero_of_val_lem ?_,
    by rw [mvpoly_poly_eq_lem_1836 hH u hu, h, mul_zero]⟩
  have hX : (X none : MvPolynomial (Option ι) L) * H = 0 := by
    refine MvPolynomial.funext fun v => ?_
    rw [map_zero, map_mul, eval_X]
    by_cases core_arithmetic_eq_lem_15176 : v none = 0
    · rw [core_arithmetic_eq_lem_15176, zero_mul]
    · have h1 := mvpoly_poly_eq_lem_1836 (K := L) hH v core_arithmetic_eq_lem_15176
      rw [hp, map_zero] at h1
      have h2 : aeval v H = 0 := by
        have := h1.symm
        rwa [mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero core_arithmetic_eq_lem_15176))] at this
      have h3 : eval v H = 0 := h2
      rw [h3, mul_zero]
  exact (mul_eq_zero.mp hX).resolve_left (X_ne_zero _)

private def matrixLinearDef_928 (c : CoreArithmeticNs3768 g M) : CoreArithmeticNs3768 g (2 * M) :=
  (fun j => ⟨2 * (c.1 j : ℕ), by have := (c.1 j).2; omega⟩,
    fun j => ⟨2 * (c.2 j : ℕ), by have := (c.2 j).2; omega⟩)

private lemma matrix_linear_eq_of_matrix_lem_1106 (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : CoreArithmeticNs3768 g M) :
    matrixDef_362 (2 * M) τ z (matrixLinearDef_928 c) = matrixDef_362 M τ z c := by
  unfold matrixDef_362 matrixLinearDef_928
  refine tsum_congr fun n => ?_
  simp only [Nat.cast_mul, Nat.cast_ofNat,
    mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0)]

private lemma matrix_linear_ne_zero_of_mvpoly_poly_lem {L : Type} [Field L] {i : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F} (hcone : IsMvpolyPolyPropPred40 L i τ M F ρ)
    (I : Option (Fin g) → CoreArithmeticNs3768 g M) (hW : ∃ z, matrixDef_878 M τ z I ≠ 0) :
    ρ (X (I none)) ≠ 0 := by
  obtain ⟨z, hz⟩ := hW
  intro h0
  have hrel : X (I none) ∈ mvpolyPolyIdealDef_176 L i τ M := by
    rw [← hcone]; exact RingHom.mem_ker.mpr h0
  rw [matrix_linear_iff_of_mvpoly_poly_lem_20] at hrel
  have hθ : (fun w => matrixDef_362 M τ w (I none)) = fun _ => 0 :=
    funext fun w => by simpa using hrel w
  apply hz
  apply Matrix.det_eq_zero_of_row_eq_zero none
  intro t
  cases t with
  | none => simpa using hrel z
  | some k => simp [hθ]

theorem matrix_linear_eq_lem_2382 (h : IsMvpolyPolyMatrixExistsPred126) : IsMvpolyPolyIdealExistsPred34 := by
  intro g M hM τ hτ L _ _ i F _ _ ρ hcone h_step_hyp_61424 hgen I hW
  have : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  have hc0 : ρ (X (I none)) ≠ 0 := matrix_linear_ne_zero_of_mvpoly_poly_lem hcone I hW
  have hρ : ∀ P, ρ P = aeval (fun c => ρ (X c)) P := fun P => by
    conv_lhs => rw [MvPolynomial.aeval_unique ρ]
    rfl
  have hmem : ∀ c, ρ (X c) / ρ (X (I none)) ∈ mvpolyPolyDef_804 hM ρ := by
    intro c
    have e : ρ (X c) / ρ (X (I none)) = (ρ (X c) / ρ (X (IsMatrixLinearLtPred38 hM))) /
        (ρ (X (I none)) / ρ (X (IsMatrixLinearLtPred38 hM))) := by
      field_simp
    rw [e]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨I none, rfl⟩)
  let s : CoreArithmeticNs3768 g M → mvpolyPolyDef_804 hM ρ := fun c => ⟨_, hmem c⟩
  let x : Fin g → mvpolyPolyDef_804 hM ρ := fun j => s (I (some j))
  refine ⟨x, fun j => rfl, ?_⟩
  have h_step_hyp_38500 : AlgebraicIndependent L
      (fun j : Fin g => ρ (X (I (some j))) / ρ (X (I none))) := by
    rw [algebraicIndependent_iff]
    intro p hp
    obtain ⟨H, D, hH⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_78 p
    have hrel : rename I H ∈ mvpolyPolyIdealDef_176 L i τ M := by
      rw [← hcone, RingHom.mem_ker, hρ, aeval_rename, aeval_def]
      rw [hH F (algebraMap L F) ((fun c => ρ (X c)) ∘ I) hc0]
      rw [aeval_def] at hp
      simp only [Function.comp_apply]
      rw [hp, mul_zero]
    rw [matrix_linear_iff_of_mvpoly_poly_lem_20] at hrel
    have hpi : p.map i = 0 := by
      refine matrix_linear_eq_zero_of_mvpoly_poly_lem_42 hτ I hW _ fun z hz => ?_
      have h1 := hrel z
      rw [eval₂_rename, hH ℂ i _ hz] at h1
      rw [eval_map]
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hz)
    exact (MvPolynomial.map_injective i i.injective) (by rw [hpi, map_zero])
  have hind : AlgebraicIndependent L x :=
    AlgebraicIndependent.of_comp (mvpolyPolyDef_804 hM ρ).val h_step_hyp_38500
  have halg : ∀ c, IsAlgebraic (IntermediateField.adjoin L (Set.range x)) (s c) := by
    intro c
    rw [IntermediateField.isAlgebraic_adjoin_iff]
    by_cases hcc : c = I none
    · subst hcc
      have : s (I none) = 1 := Subtype.ext (div_self hc0)
      rw [this]; exact isAlgebraic_one
    by_contra hc
    have h_step_hyp_51478 : AlgebraicIndependent L (fun o : Option (Fin g) => o.elim (s c) x) :=
      AlgebraicIndependent.option_iff.mpr ⟨hind, hc⟩
    have hF := h_step_hyp_51478.map' (f := (mvpolyPolyDef_804 hM ρ).val) Subtype.val_injective
    let cs : Option (Option (Fin g)) → CoreArithmeticNs3768 g M :=
      fun o => o.elim (I none) fun o' => o'.elim c fun j => I (some j)
    have hg : 1 ≤ g := by
      rcases Nat.eq_zero_or_pos g with rfl | hg
      · exact absurd (Subsingleton.elim _ _) hcc
      · exact hg
    set J := mvpolyPolyIdealDef_146 ℂ (RingHom.id ℂ) τ (2 * M) (Equiv.refl _) (fun _ => 1)
      with h_log_height_sum_hyp_2
    have matrix_eq_zero_lem_168 : J = mvpolyPolyIdealDef_176 ℂ (RingHom.id ℂ) τ (2 * M) := by
      simp only [h_log_height_sum_hyp_2, mvpolyPolyIdealDef_146, mvpolyPolyIdealDef_176, Equiv.refl_apply, one_mul]
    let e : Fin (g + 2) ≃ Option (Option (Fin g)) :=
      (_root_.finSuccEquiv (g + 1)).trans (Equiv.optionCongr (_root_.finSuccEquiv g))
    let f2 : Option (Option (Fin g)) → CoreArithmeticNs3768 g (2 * M) :=
      fun o => matrixLinearDef_928 (cs o)
    let v : Option (Option (Fin g)) → MvPolynomial (CoreArithmeticNs3768 g (2 * M)) ℂ ⧸ J :=
      fun o => Ideal.Quotient.mk J (X (f2 o))
    have h_lin_indep_not_hyp := (h g (2 * M) τ (Equiv.refl _) (fun _ => 1) hg (by omega) (dvd_mul_right 2 M)
      hτ fun _ => one_ne_zero).2 (v ∘ e)
    rw [algebraicIndependent_equiv, algebraicIndependent_iff] at h_lin_indep_not_hyp
    push Not at h_lin_indep_not_hyp
    obtain ⟨G, h_step_hyp_25874, hG⟩ := h_lin_indep_not_hyp
    have core_arithmetic_eq_lem_15176 : aeval v G = Ideal.Quotient.mkₐ ℂ J (rename f2 G) := by
      rw [MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ ℂ J), aeval_rename]
      rfl
    have h_mem_hyp_3018 : rename f2 G ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℂ, ← core_arithmetic_eq_lem_15176, h_step_hyp_25874]
    rw [matrix_eq_zero_lem_168, matrix_linear_iff_of_mvpoly_poly_lem_20] at h_mem_hyp_3018
    have h_step_hyp_54284 : rename cs G ∈ mvpolyPolyIdealDef_176 ℂ (RingHom.id ℂ) τ M := by
      rw [matrix_linear_iff_of_mvpoly_poly_lem_20]
      intro z
      have := h_mem_hyp_3018 z
      rw [eval₂_rename] at this ⊢
      simpa only [f2, Function.comp_def, matrix_linear_eq_of_matrix_lem_1106] using this
    obtain ⟨G', hG', h_step_hyp_32734⟩ := mvpoly_poly_ne_zero_lem_216 i cs _ G hG (hgen h_step_hyp_54284)
    obtain ⟨d, hd⟩ : ∃ d, homogeneousComponent d G' ≠ 0 := by
      by_contra core_arithmetic_eq_lem_7230
      push Not at core_arithmetic_eq_lem_7230
      apply hG'
      rw [← sum_homogeneousComponent G']
      exact Finset.sum_eq_zero fun d _ => core_arithmetic_eq_lem_7230 d
    have h_eq_hyp_178 := abs_eq_lem_166 g M hg L i τ hτ _ h_step_hyp_32734 d
    rw [matrix_linear_eq_of_mvpoly_poly_lem_368, ← hcone, RingHom.mem_ker, hρ, aeval_rename] at h_eq_hyp_178
    obtain ⟨p, hp, hp0⟩ := mvpoly_poly_ne_zero_lem_260 _ d (homogeneousComponent_isHomogeneous d G')
      hd ((fun c => ρ (X c)) ∘ cs) hc0 h_eq_hyp_178
    rw [algebraicIndependent_iff] at hF
    apply hp
    apply hF
    have h_eq_hyp_9734 : (⇑(mvpolyPolyDef_804 hM ρ).val ∘ fun o : Option (Fin g) => o.elim (s c) x) =
        fun j => ((fun c => ρ (X c)) ∘ cs) (some j) / ((fun c => ρ (X c)) ∘ cs) none := by
      funext o
      cases o <;> rfl
    rw [h_eq_hyp_9734]
    exact hp0
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨hind, ?_⟩
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set E := IntermediateField.adjoin L (Set.range x)
  have core_arithmetic_eq_lem_7230 : ∀ k : mvpolyPolyDef_804 hM ρ, k ∈ algebraicClosure E (mvpolyPolyDef_804 hM ρ) := by
    intro k
    have h_step_hyp_46490 : ∀ c, (⟨ρ (X c) / ρ (X (IsMatrixLinearLtPred38 hM)),
        IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : mvpolyPolyDef_804 hM ρ) ∈
          algebraicClosure E (mvpolyPolyDef_804 hM ρ) := by
      intro c
      have e : (⟨ρ (X c) / ρ (X (IsMatrixLinearLtPred38 hM)),
          IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : mvpolyPolyDef_804 hM ρ) =
            s c / s (IsMatrixLinearLtPred38 hM) := by
        apply Subtype.ext
        simp only [s, IntermediateField.coe_div]
        field_simp
      rw [e]
      exact div_mem (mem_algebraicClosure_iff.mpr (halg c))
        (mem_algebraicClosure_iff.mpr (halg _))
    let T := ((algebraicClosure E (mvpolyPolyDef_804 hM ρ)).restrictScalars L).map
      (mvpolyPolyDef_804 hM ρ).val
    have hle : mvpolyPolyDef_804 hM ρ ≤ T := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨c, rfl⟩
      exact ⟨_, h_step_hyp_46490 c, rfl⟩
    obtain ⟨y, hy, hyk⟩ := hle k.2
    have : y = k := Subtype.ext hyk
    exact this ▸ hy
  exact ⟨fun k => mem_algebraicClosure_iff.mp (core_arithmetic_eq_lem_7230 k)⟩

end Arithmetic2.AbelianHeights

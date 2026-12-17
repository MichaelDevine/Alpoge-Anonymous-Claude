module
public import Proofs.Measure.MeasureIntermediateFieldNumberField
public import Proofs.Measure.MeasureNumberFieldMvpoly3
public import Proofs.Matrix.MatrixComplexContinuousLe2
public import Proofs.MvPolynomial.MvpolyPolyMatrixIff3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

private lemma eval_iff_of_mvpoly_matrix_lem {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (P : MvPolynomial (aux_sym_10374 g M) L) :
    P ∈ mvpolyMatrixIdealDef_10 L i τ M ↔ ∀ z, eval₂ i (fun c => aux_sym_3667 M τ z c) P = 0 := by
  rw [mvpolyMatrixIdealDef_10, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  have h := RingHom.congr_fun (comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
    (fun c z => aux_sym_3667 M τ z c) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)) P
  rw [hc] at h
  have h' : (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
      (fun c z => aux_sym_3667 M τ z c) P) z = eval₂ i (fun c => aux_sym_3667 M τ z c) P := h
  rw [Pi.zero_apply, h']

private lemma mvpoly_lem_229 {L : Type} [Field L] (p : MvPolynomial (Fin g) L) :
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

private lemma sum_eq_of_complex_lem_65 {n : ℕ} (T : (Fin n → ℂ) →L[ℂ] ℂ) (v : Fin n → ℂ) :
    T v = ∑ k, v k * T (Pi.single k 1) := by
  conv_lhs => rw [show v = ∑ k, v k • (Pi.single k 1 : Fin n → ℂ) by
    ext j; simp [Pi.single_apply]]
  simp [map_sum, map_smul, smul_eq_mul]

private lemma eq_zero_of_mvpoly_complex_lem_18 {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (U : Set (Fin n → ℂ)) (hU : IsOpen U) (aux_sym_8036 : U.Nonempty) (h : ∀ w ∈ U, eval w p = 0) :
    p = 0 := by
  obtain ⟨a, ha⟩ := aux_sym_8036
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU a ha
  have hinf : ∀ j : Fin n, (Metric.ball (a j) ε).Infinite := fun j =>
    infinite_of_mem_nhds (a j) (Metric.ball_mem_nhds (a j) hε)
  refine MvPolynomial.funext_set (fun j => Metric.ball (a j) ε) hinf fun x hx => ?_
  rw [map_zero]
  exact h x (hball (by rwa [ball_pi a hε]))

private lemma continuous_of_matrix_complex_lem {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    (I : Option (Fin g) → aux_sym_10374 g M) : Continuous fun z => matrixDetComplexDef_71 M τ z I := by
  have hA : ∀ c, AnalyticOnNhd ℂ (fun z => aux_sym_3667 M τ z c) Set.univ :=
    fun c => aux_lem_15788 g M τ hτ c
  unfold matrixDetComplexDef_71
  refine Continuous.matrix_det ?_
  refine continuous_pi fun s => continuous_pi fun t => ?_
  cases t with
  | none => simpa using continuousOn_univ.mp (hA (I s)).continuousOn
  | some j =>
    simpa using (continuousOn_univ.mp (hA (I s)).fderiv.continuousOn).clm_apply continuous_const

private lemma eq_zero_of_mvpoly_matrix_lem_4 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    (I : Option (Fin g) → aux_sym_10374 g M) (hW : ∃ z, matrixDetComplexDef_71 M τ z I ≠ 0)
    (p : MvPolynomial (Fin g) ℂ)
    (hp : ∀ z, aux_sym_3667 M τ z (I none) ≠ 0 →
      eval (fun j => aux_sym_3667 M τ z (I (some j)) / aux_sym_3667 M τ z (I none)) p = 0) :
    p = 0 := by
  classical
  have hA : ∀ c, AnalyticOnNhd ℂ (fun z => aux_sym_3667 M τ z c) Set.univ :=
    fun c => aux_lem_15788 g M τ hτ c
  have hcont : ∀ c, Continuous fun z => aux_sym_3667 M τ z c :=
    fun c => continuousOn_univ.mp (hA c).continuousOn
  obtain ⟨z0, h_step_18726⟩ := hW
  have hopen : IsOpen {z | matrixDetComplexDef_71 M τ z I ≠ 0} :=
    isOpen_ne_fun (continuous_of_matrix_complex_lem hτ I) continuous_const
  obtain ⟨aux_sym_7014, aux_sym_6200, aux_sym_3145⟩ :
      ∃ aux_sym_7014, matrixDetComplexDef_71 M τ aux_sym_7014 I ≠ 0 ∧ aux_sym_3667 M τ aux_sym_7014 (I none) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have aux_sym_398 : (fun z => aux_sym_3667 M τ z (I none)) =ᶠ[nhds z0] fun _ => (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds h_step_18726] with z hz using hcon z hz
    apply h_step_18726
    unfold matrixDetComplexDef_71
    apply Matrix.det_eq_zero_of_row_eq_zero none
    intro t
    cases t with
    | none => simpa using aux_sym_398.eq_of_nhds
    | some k => simp [aux_sym_398.fderiv_eq]
  set aux_sym_10320 : (Fin g → ℂ) → ℂ := fun z => aux_sym_3667 M τ z (I none) with hθ₀
  set R : (Fin g → ℂ) → Fin g → ℂ := fun z j =>
    aux_sym_3667 M τ z (I (some j)) / aux_sym_3667 M τ z (I none) with hR
  have h_step_24417 : AnalyticAt ℂ R aux_sym_7014 :=
    AnalyticAt.pi fun j => ((hA _) aux_sym_7014 (Set.mem_univ _)).div ((hA _) aux_sym_7014 (Set.mem_univ _)) aux_sym_3145
  set D := fderiv ℂ R aux_sym_7014 with hD
  have h_step_29834 : HasFDerivAt R D aux_sym_7014 := h_step_24417.differentiableAt.hasFDerivAt
  have h_step_17126 : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    intro v aux_sym_6589
    by_contra h_step_49562
    have aux_sym_10077 : ∀ j : Fin g, aux_sym_10320 aux_sym_7014 * fderiv ℂ (fun w => aux_sym_3667 M τ w (I (some j))) aux_sym_7014 v =
        aux_sym_3667 M τ aux_sym_7014 (I (some j)) * fderiv ℂ aux_sym_10320 aux_sym_7014 v := by
      intro j
      have h_step_21433 : HasFDerivAt (fun w => R w j) ((ContinuousLinearMap.proj j).comp D) aux_sym_7014 :=
        hasFDerivAt_pi'.1 h_step_29834 j
      have h0d : HasFDerivAt aux_sym_10320 (fderiv ℂ aux_sym_10320 aux_sym_7014) aux_sym_7014 :=
        ((hA _) aux_sym_7014 (Set.mem_univ _)).differentiableAt.hasFDerivAt
      have aux_sym_8200 : HasFDerivAt (fun w => R w j * aux_sym_10320 w)
          (R aux_sym_7014 j • fderiv ℂ aux_sym_10320 aux_sym_7014 + aux_sym_10320 aux_sym_7014 • (ContinuousLinearMap.proj j).comp D) aux_sym_7014 :=
        h_step_21433.mul h0d
      have heq : (fun w => R w j * aux_sym_10320 w) =ᶠ[nhds aux_sym_7014]
          fun w => aux_sym_3667 M τ w (I (some j)) := by
        filter_upwards [(isOpen_ne_fun (hcont (I none)) continuous_const).mem_nhds aux_sym_3145]
          with w hw
        simp only [hR, hθ₀]
        exact div_mul_cancel₀ _ hw
      rw [← heq.fderiv_eq, aux_sym_8200.fderiv]
      have h_step_20349 : (D v) j = 0 := by rw [aux_sym_6589]; rfl
      simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, h_step_20349, smul_eq_mul,
        mul_zero, add_zero]
      simp only [hR, hθ₀]
      field_simp
    apply aux_sym_6200
    unfold matrixDetComplexDef_71
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun t => t.elim (-(fderiv ℂ aux_sym_10320 aux_sym_7014 v)) fun k => aux_sym_10320 aux_sym_7014 * v k, ?_, ?_⟩
    · intro h0
      apply h_step_49562
      funext k
      have := congr_fun h0 (some k)
      simpa [aux_sym_3145, hθ₀] using this
    · funext s
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_option,
        Option.elim, Pi.zero_apply]
      have hsum : ∑ k : Fin g, fderiv ℂ (fun w => aux_sym_3667 M τ w (I s)) aux_sym_7014 (Pi.single k 1) *
          (aux_sym_10320 aux_sym_7014 * v k) = aux_sym_10320 aux_sym_7014 * fderiv ℂ (fun w => aux_sym_3667 M τ w (I s)) aux_sym_7014 v := by
        rw [sum_eq_of_complex_lem_65 _ v, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsum]
      cases s with
      | none => simp only [hθ₀]; ring
      | some j => rw [aux_sym_10077 j]; ring
  have h_step_51998 : Function.Surjective D :=
    (LinearMap.injective_iff_surjective (f := (D : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ))).mp h_step_17126
  let E := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr h_step_17126)
    (LinearMap.range_eq_top.mpr h_step_51998)
  have hstrict : HasStrictFDerivAt R (E : (Fin g → ℂ) →L[ℂ] Fin g → ℂ) aux_sym_7014 := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact h_step_24417.hasStrictFDerivAt
  have hV : {z | aux_sym_10320 z ≠ 0} ∈ nhds aux_sym_7014 :=
    (isOpen_ne_fun (hcont (I none)) continuous_const).mem_nhds aux_sym_3145
  have h_step_5657 : R '' {z | aux_sym_10320 z ≠ 0} ∈ nhds (R aux_sym_7014) := by
    rw [← hstrict.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map hV
  obtain ⟨U, h_step_25699, hUo, h_step_23⟩ := mem_nhds_iff.mp h_step_5657
  refine eq_zero_of_mvpoly_complex_lem_18 p U hUo ⟨_, h_step_23⟩ fun w hw => ?_
  obtain ⟨z, hz, rfl⟩ := h_step_25699 hw
  exact hp z hz

private def mvpolyDef {L σ : Type} [Field L] (φ : ℂ →+ L) (p : MvPolynomial σ ℂ) :
    MvPolynomial σ L :=
  ∑ m ∈ p.support, monomial m (φ (p.coeff m))

private lemma aux_sym_9 {L σ : Type} [Field L] (φ : ℂ →+ L) (p : MvPolynomial σ ℂ)
    (n : σ →₀ ℕ) : (mvpolyDef φ p).coeff n = φ (p.coeff n) := by
  classical
  unfold mvpolyDef
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]

private lemma eq_of_mvpoly_complex_lem_45 {L σ : Type} [Field L] (φ : ℂ →+ L) (p q : MvPolynomial σ ℂ) :
    mvpolyDef φ (p + q) = mvpolyDef φ p + mvpolyDef φ q := by
  ext n
  simp [aux_sym_9]

private lemma eq_of_complex_lem_6 {L σ : Type} [Field L] (φ : ℂ →+ L) (m : σ →₀ ℕ) (a : ℂ) :
    mvpolyDef φ (monomial m a) = monomial m (φ a) := by
  classical
  ext n
  rw [aux_sym_9, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

private lemma mvpoly_eq_of_ring_hom_complex_lem {L σ : Type} [Field L] (i : L →+* ℂ) (φ : ℂ →+ L)
    (hφ : ∀ a l, φ (a * i l) = φ a * l) (h : MvPolynomial σ ℂ) (q : MvPolynomial σ L) :
    mvpolyDef φ (h * MvPolynomial.map i q) = mvpolyDef φ h * q := by
  classical
  ext n
  rw [aux_sym_9, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MvPolynomial.coeff_map, hφ, aux_sym_9]

private lemma eq_of_mvpoly_complex_lem_28 {L σ ι : Type} [Field L] (φ : ℂ →+ L) (f : σ → ι)
    (p : MvPolynomial σ ℂ) : mvpolyDef φ (rename f p) = rename f (mvpolyDef φ p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a => rw [rename_monomial, eq_of_complex_lem_6, eq_of_complex_lem_6, rename_monomial]
  | add p q hp hq => rw [map_add, eq_of_mvpoly_complex_lem_45, eq_of_mvpoly_complex_lem_45, hp, hq, map_add]

private lemma mvpoly_ne_zero_of_ideal_ring_hom_lem {L : Type} [Field L] (i : L →+* ℂ) {σ ι : Type}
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
  set φ : ℂ →+ L := ψ.toAddMonoidHom with h_step_6776
  have hφ : ∀ a l, φ (a * i l) = φ a * l := by
    intro a l
    have aux_sym_8854 : a * i l = l • a := by
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm]
    simp only [h_step_6776, LinearMap.toAddMonoidHom_coe, aux_sym_8854, map_smul, smul_eq_mul, mul_comm]
  have key : ∀ x ∈ Ideal.map (MvPolynomial.map i) J, ∀ h, mvpolyDef φ (h * x) ∈ J := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      intro h
      rw [mvpoly_eq_of_ring_hom_complex_lem i φ hφ]
      exact J.mul_mem_left _ hq
    | zero =>
      intro h
      have : mvpolyDef φ (h * 0) = 0 := by
        ext n
        simp [aux_sym_9]
      rw [this]
      exact J.zero_mem
    | add x y _ _ hx hy =>
      intro h
      rw [mul_add, eq_of_mvpoly_complex_lem_45]
      exact J.add_mem (hx h) (hy h)
    | smul a x _ hx =>
      intro h
      rw [smul_eq_mul, ← mul_assoc]
      exact hx (h * a)
  refine ⟨mvpolyDef φ G, fun h0 => hψ ?_, ?_⟩
  · have := congrArg (fun p => p.coeff m) h0
    simpa [aux_sym_9, h_step_6776] using this
  · rw [← eq_of_mvpoly_complex_lem_28]
    simpa using key _ hmem 1

private lemma eq_of_mvpoly_lem_188 {R : Type} [CommSemiring R] {σ ι : Type} (f : σ → ι)
    (P : MvPolynomial σ R) (d : ℕ) :
    homogeneousComponent d (rename f P) = rename f (homogeneousComponent d P) :=
  (rename_homogeneousComponent d P).symm

private lemma aeval_lem_22 {L K σ : Type} [Field L] [Field K] [Algebra L K]
    {H : MvPolynomial σ L} {d : ℕ} (hH : H.IsHomogeneous d) (t : K) (u : σ → K) :
    aeval (fun o => t * u o) H = t ^ d * aeval u H := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have aux_sym_8921 : ∑ i ∈ m.support, m i = d := by
    have := hH (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply] at this
    simpa [Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

private lemma aeval_of_mvpoly_lem_70 {L K ι : Type} [Field L] [Field K] [Algebra L K]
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
  rw [hcomp, aeval_lem_22 hH]

private lemma mvpoly_aeval_ne_zero_of_option_lem_3 {L : Type} [Field L] [Infinite L] {ι K : Type} [Field K]
    [Algebra L K] (H : MvPolynomial (Option ι) L) (d : ℕ) (hH : H.IsHomogeneous d)
    (aux_sym_8036 : H ≠ 0) (u : Option ι → K) (hu : u none ≠ 0) (h : aeval u H = 0) :
    ∃ p : MvPolynomial ι L, p ≠ 0 ∧ aeval (fun j => u (some j) / u none) p = 0 := by
  refine ⟨aeval (fun o : Option ι => o.elim (1 : MvPolynomial ι L) X) H, fun hp => aux_sym_8036 ?_,
    by rw [aeval_of_mvpoly_lem_70 hH u hu, h, mul_zero]⟩
  have hX : (X none : MvPolynomial (Option ι) L) * H = 0 := by
    refine MvPolynomial.funext fun v => ?_
    rw [map_zero, map_mul, eval_X]
    by_cases aux_sym_6589 : v none = 0
    · rw [aux_sym_6589, zero_mul]
    · have h1 := aeval_of_mvpoly_lem_70 (K := L) hH v aux_sym_6589
      rw [hp, map_zero] at h1
      have h2 : aeval v H = 0 := by
        have := h1.symm
        rwa [mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero aux_sym_6589))] at this
      have h3 : eval v H = 0 := h2
      rw [h3, mul_zero]
  exact (mul_eq_zero.mp hX).resolve_left (X_ne_zero _)

private def auxDef_8406 (c : aux_sym_10374 g M) : aux_sym_10374 g (2 * M) :=
  (fun j => ⟨2 * (c.1 j : ℕ), by have := (c.1 j).2; omega⟩,
    fun j => ⟨2 * (c.2 j : ℕ), by have := (c.2 j).2; omega⟩)

private lemma eq_of_matrix_complex_lem_242 (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : aux_sym_10374 g M) :
    aux_sym_3667 (2 * M) τ z (auxDef_8406 c) = aux_sym_3667 M τ z c := by
  unfold aux_sym_3667 auxDef_8406
  refine tsum_congr fun n => ?_
  simp only [Nat.cast_mul, Nat.cast_ofNat,
    mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0)]

private lemma ne_zero_of_mvpoly_matrix_lem_2 {L : Type} [Field L] {i : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F} (hcone : mvpolyMatrixRingHomDef_8 L i τ M F ρ)
    (I : Option (Fin g) → aux_sym_10374 g M) (hW : ∃ z, matrixDetComplexDef_71 M τ z I ≠ 0) :
    ρ (X (I none)) ≠ 0 := by
  obtain ⟨z, hz⟩ := hW
  intro h0
  have hrel : X (I none) ∈ mvpolyMatrixIdealDef_10 L i τ M := by
    rw [← hcone]; exact RingHom.mem_ker.mpr h0
  rw [eval_iff_of_mvpoly_matrix_lem] at hrel
  have hθ : (fun w => aux_sym_3667 M τ w (I none)) = fun _ => 0 :=
    funext fun w => by simpa using hrel w
  apply hz
  apply Matrix.det_eq_zero_of_row_eq_zero none
  intro t
  cases t with
  | none => simpa using hrel z
  | some k => simp [hθ]

theorem aux_lem_5697 (h : mvpolyMatrixRingHomDef_27) : numberFieldMvpolyMatrixDef_19 := by
  intro g M hM τ hτ L _ _ i F _ _ ρ hcone h_step_54353 hgen I hW
  have : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  have hc0 : ρ (X (I none)) ≠ 0 := ne_zero_of_mvpoly_matrix_lem_2 hcone I hW
  have hρ : ∀ P, ρ P = aeval (fun c => ρ (X c)) P := fun P => by
    conv_lhs => rw [MvPolynomial.aeval_unique ρ]
    rfl
  have hmem : ∀ c, ρ (X c) / ρ (X (I none)) ∈ intermediateFieldMvpolyAlgHomDef_5 hM ρ := by
    intro c
    have e : ρ (X c) / ρ (X (I none)) = (ρ (X c) / ρ (X (aux_sym_5276 hM))) /
        (ρ (X (I none)) / ρ (X (aux_sym_5276 hM))) := by
      field_simp
    rw [e]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨I none, rfl⟩)
  let s : aux_sym_10374 g M → intermediateFieldMvpolyAlgHomDef_5 hM ρ := fun c => ⟨_, hmem c⟩
  let x : Fin g → intermediateFieldMvpolyAlgHomDef_5 hM ρ := fun j => s (I (some j))
  refine ⟨x, fun j => rfl, ?_⟩
  have h_step_33993 : AlgebraicIndependent L
      (fun j : Fin g => ρ (X (I (some j))) / ρ (X (I none))) := by
    rw [algebraicIndependent_iff]
    intro p hp
    obtain ⟨H, D, hH⟩ := mvpoly_lem_229 p
    have hrel : rename I H ∈ mvpolyMatrixIdealDef_10 L i τ M := by
      rw [← hcone, RingHom.mem_ker, hρ, aeval_rename, aeval_def]
      rw [hH F (algebraMap L F) ((fun c => ρ (X c)) ∘ I) hc0]
      rw [aeval_def] at hp
      simp only [Function.comp_apply]
      rw [hp, mul_zero]
    rw [eval_iff_of_mvpoly_matrix_lem] at hrel
    have hpi : p.map i = 0 := by
      refine eq_zero_of_mvpoly_matrix_lem_4 hτ I hW _ fun z hz => ?_
      have h1 := hrel z
      rw [eval₂_rename, hH ℂ i _ hz] at h1
      rw [eval_map]
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hz)
    exact (MvPolynomial.map_injective i i.injective) (by rw [hpi, map_zero])
  have hind : AlgebraicIndependent L x :=
    AlgebraicIndependent.of_comp (intermediateFieldMvpolyAlgHomDef_5 hM ρ).val h_step_33993
  have halg : ∀ c, IsAlgebraic (IntermediateField.adjoin L (Set.range x)) (s c) := by
    intro c
    rw [IntermediateField.isAlgebraic_adjoin_iff]
    by_cases hcc : c = I none
    · subst hcc
      have : s (I none) = 1 := Subtype.ext (div_self hc0)
      rw [this]; exact isAlgebraic_one
    by_contra hc
    have h_step_45595 : AlgebraicIndependent L (fun o : Option (Fin g) => o.elim (s c) x) :=
      AlgebraicIndependent.option_iff.mpr ⟨hind, hc⟩
    have hF := h_step_45595.map' (f := (intermediateFieldMvpolyAlgHomDef_5 hM ρ).val) Subtype.val_injective
    let cs : Option (Option (Fin g)) → aux_sym_10374 g M :=
      fun o => o.elim (I none) fun o' => o'.elim c fun j => I (some j)
    have hg : 1 ≤ g := by
      rcases Nat.eq_zero_or_pos g with rfl | hg
      · exact absurd (Subsingleton.elim _ _) hcc
      · exact hg
    set J := mvpolyMatrixIdealDef_7 ℂ (RingHom.id ℂ) τ (2 * M) (Equiv.refl _) (fun _ => 1)
      with h_step_5234
    have aux_sym_5952 : J = mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) τ (2 * M) := by
      simp only [h_step_5234, mvpolyMatrixIdealDef_7, mvpolyMatrixIdealDef_10, Equiv.refl_apply, one_mul]
    let e : Fin (g + 2) ≃ Option (Option (Fin g)) :=
      (_root_.finSuccEquiv (g + 1)).trans (Equiv.optionCongr (_root_.finSuccEquiv g))
    let f2 : Option (Option (Fin g)) → aux_sym_10374 g (2 * M) :=
      fun o => auxDef_8406 (cs o)
    let v : Option (Option (Fin g)) → MvPolynomial (aux_sym_10374 g (2 * M)) ℂ ⧸ J :=
      fun o => Ideal.Quotient.mk J (X (f2 o))
    have h_step_32633 := (h g (2 * M) τ (Equiv.refl _) (fun _ => 1) hg (by omega) (dvd_mul_right 2 M)
      hτ fun _ => one_ne_zero).2 (v ∘ e)
    rw [algebraicIndependent_equiv, algebraicIndependent_iff] at h_step_32633
    push Not at h_step_32633
    obtain ⟨G, h_step_22868, hG⟩ := h_step_32633
    have aux_sym_6589 : aeval v G = Ideal.Quotient.mkₐ ℂ J (rename f2 G) := by
      rw [MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ ℂ J), aeval_rename]
      rfl
    have h_step_38932 : rename f2 G ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℂ, ← aux_sym_6589, h_step_22868]
    rw [aux_sym_5952, eval_iff_of_mvpoly_matrix_lem] at h_step_38932
    have h_step_48072 : rename cs G ∈ mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) τ M := by
      rw [eval_iff_of_mvpoly_matrix_lem]
      intro z
      have := h_step_38932 z
      rw [eval₂_rename] at this ⊢
      simpa only [f2, Function.comp_def, eq_of_matrix_complex_lem_242] using this
    obtain ⟨G', hG', h_step_28847⟩ := mvpoly_ne_zero_of_ideal_ring_hom_lem i cs _ G hG (hgen h_step_48072)
    obtain ⟨d, hd⟩ : ∃ d, homogeneousComponent d G' ≠ 0 := by
      by_contra aux_sym_3246
      push Not at aux_sym_3246
      apply hG'
      rw [← sum_homogeneousComponent G']
      exact Finset.sum_eq_zero fun d _ => aux_sym_3246 d
    have h_step_1222 := aux_lem_3337 g M hg L i τ hτ _ h_step_28847 d
    rw [eq_of_mvpoly_lem_188, ← hcone, RingHom.mem_ker, hρ, aeval_rename] at h_step_1222
    obtain ⟨p, hp, hp0⟩ := mvpoly_aeval_ne_zero_of_option_lem_3 _ d (homogeneousComponent_isHomogeneous d G')
      hd ((fun c => ρ (X c)) ∘ cs) hc0 h_step_1222
    rw [algebraicIndependent_iff] at hF
    apply hp
    apply hF
    have h_step_55675 : (⇑(intermediateFieldMvpolyAlgHomDef_5 hM ρ).val ∘ fun o : Option (Fin g) => o.elim (s c) x) =
        fun j => ((fun c => ρ (X c)) ∘ cs) (some j) / ((fun c => ρ (X c)) ∘ cs) none := by
      funext o
      cases o <;> rfl
    rw [h_step_55675]
    exact hp0
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨hind, ?_⟩
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set E := IntermediateField.adjoin L (Set.range x)
  have aux_sym_3246 : ∀ k : intermediateFieldMvpolyAlgHomDef_5 hM ρ, k ∈ algebraicClosure E (intermediateFieldMvpolyAlgHomDef_5 hM ρ) := by
    intro k
    have h_step_41060 : ∀ c, (⟨ρ (X c) / ρ (X (aux_sym_5276 hM)),
        IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) ∈
          algebraicClosure E (intermediateFieldMvpolyAlgHomDef_5 hM ρ) := by
      intro c
      have e : (⟨ρ (X c) / ρ (X (aux_sym_5276 hM)),
          IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) =
            s c / s (aux_sym_5276 hM) := by
        apply Subtype.ext
        simp only [s, IntermediateField.coe_div]
        field_simp
      rw [e]
      exact div_mem (mem_algebraicClosure_iff.mpr (halg c))
        (mem_algebraicClosure_iff.mpr (halg _))
    let T := ((algebraicClosure E (intermediateFieldMvpolyAlgHomDef_5 hM ρ)).restrictScalars L).map
      (intermediateFieldMvpolyAlgHomDef_5 hM ρ).val
    have hle : intermediateFieldMvpolyAlgHomDef_5 hM ρ ≤ T := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨c, rfl⟩
      exact ⟨_, h_step_41060 c, rfl⟩
    obtain ⟨y, hy, hyk⟩ := hle k.2
    have : y = k := Subtype.ext hyk
    exact this ▸ hy
  exact ⟨fun k => mem_algebraicClosure_iff.mp (aux_sym_3246 k)⟩

end aux_sym_5167.aux_sym_6953

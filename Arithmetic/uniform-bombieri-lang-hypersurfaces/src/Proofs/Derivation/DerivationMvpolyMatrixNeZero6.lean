import Proofs.General.AuxLemmas941

noncomputable section

open Metric Set Topology Filter

namespace aux_sym_5167.aux_sym_7962.aux_sym_279
open AuxNs5459 (AuxStruct22 aux_sym_1914 aux_decl_1015)

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ}

private lemma mvpoly_eval_ne_zero_of_complex_lem_3 {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) {S : Set (AuxStruct22 n)}
    {w : AuxStruct22 n} (hS : S ∈ 𝓝 w) : ∃ ζ ∈ S, MvPolynomial.eval ζ Q ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hS
  refine hQ (MvPolynomial.funext_set (fun i => ball (w i) ε)
    (fun i => infinite_of_mem_nhds (w i) (ball_mem_nhds (w i) hε)) fun x hx => ?_)
  rw [map_zero]
  apply hcon x
  apply hball
  rw [ball_pi w hε]
  exact hx

private lemma norm_eval_le_of_complex_lem (H : MvPolynomial (Fin n) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : AuxStruct22 n, ‖MvPolynomial.eval ζ H‖ ≤ C * (1 + aux_sym_1914 ζ) ^ H.totalDegree := by
  refine ⟨∑ s ∈ H.support, ‖H.coeff s‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ζ => ?_⟩
  have h_step_36865 : 0 ≤ aux_sym_1914 ζ := Finset.sum_nonneg fun _ _ => by positivity
  have hT : 1 ≤ 1 + aux_sym_1914 ζ := by linarith
  have h_step_40667 : ∀ i, ‖ζ i‖ ≤ 1 + aux_sym_1914 ζ := fun i => by
    have hi : ‖ζ i‖ ^ 2 ≤ aux_sym_1914 ζ :=
      Finset.single_le_sum (f := fun j => ‖ζ j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖ζ i‖ - 1)]
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖ζ i ^ s i‖ ≤ ∏ i, (1 + aux_sym_1914 ζ) ^ s i := by
        simp_rw [norm_pow]
        gcongr with i
        exact h_step_40667 i
    _ = (1 + aux_sym_1914 ζ) ^ ∑ i, s i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + aux_sym_1914 ζ) ^ H.totalDegree := by
        refine pow_le_pow_right₀ hT ?_
        have := MvPolynomial.le_totalDegree hs
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private lemma aux_lem_319 {R : Subalgebra k K} (φ : aux_sym_7939 R) : φ.val 1 = 1 := by
  simp only [aux_sym_7939.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

private lemma aux_lem_585 {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : b ∈ R) (φ : aux_sym_7939 R) :
    φ.val (a * b) = φ.val a * φ.val b := by
  simp only [aux_sym_7939.val, ha, hb, R.mul_mem ha hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private lemma matrix_det_eq_of_derivation_lem_17 {R : Subalgebra k K} {z : Fin n → K} {D : Fin n → Derivation k K K}
    (h : ∀ i j, D j (z i) ∈ R) :
    aux_sym_211 D z ∈ R ∧ ∀ φ : aux_sym_7939 R, φ.val (aux_sym_211 D z) = (Matrix.of fun i j => φ.val (D j (z i))).det := by
  let M : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => ⟨D j (z i), h i j⟩
  have e : ((M.det : R) : K) = aux_sym_211 D z := by
    change (R.val : R →+* K) M.det = _
    rw [RingHom.map_det]
    rfl
  refine ⟨e ▸ M.det.2, fun φ => ?_⟩
  have hmem : aux_sym_211 D z ∈ R := e ▸ M.det.2
  simp only [aux_sym_7939.val, hmem, ↓reduceDIte]
  have e' : (⟨aux_sym_211 D z, hmem⟩ : R) = M.det := Subtype.ext e.symm
  rw [e', show (show R →ₐ[k] ℂ from φ) M.det = ((show R →ₐ[k] ℂ from φ) : R →+* ℂ) M.det from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [M, h i j]
  rfl

private lemma of_subalgebra_lem_28 (R : Subalgebra k K) : T2Space (aux_sym_7939 R) := by
  refine T2Space.of_injective_continuous (f := fun (φ : aux_sym_7939 R) (s : K) => φ.val s) (fun φ ψ hφψ => ?_)
    continuous_induced_dom
  refine AlgHom.ext (φ₁ := (show R →ₐ[k] ℂ from φ)) (φ₂ := (show R →ₐ[k] ℂ from ψ)) fun s => ?_
  have := congrFun hφψ s
  simpa [aux_sym_7939.val, s.2] using this

private lemma complex_continuous_of_subalgebra_lem {R : Subalgebra k K} {ι : Type} (s : ι → K) :
    Continuous (aux_sym_7939.aux_sym_317 s : aux_sym_7939 R → ι → ℂ) :=
  continuous_pi fun i => (continuous_apply (s i)).comp
    (continuous_induced_dom (f := fun (φ : aux_sym_7939 R) (t : K) => φ.val t))

private lemma det_complex_eq_of_derivation_lem {R : Subalgebra k K} {U : aux_sym_2191 (aux_sym_7939 R) n} {z : Fin n → K}
    {D : Fin n → Derivation k K K} (hD : derivationComplexDerivDef U D) (hz : ∀ i, z i ∈ R) (h_step_52819 : ∀ i, U.aux_sym_8435 (aux_sym_7939.val (z i)))
    {O : Set (AuxStruct22 n)} {σ : AuxStruct22 n → aux_sym_7939 R} (hσ : U.auxDef_2664 O σ) {ζ : AuxStruct22 n} (hζ : ζ ∈ O) :
    (fderiv ℂ (aux_sym_7939.aux_sym_317 z ∘ σ) ζ).det = (σ ζ).val (aux_sym_211 D z) := by
  have hdiff : ∀ i, DifferentiableAt ℂ (aux_sym_7939.val (z i) ∘ σ) ζ := fun i =>
    ((h_step_52819 i) O σ hσ ζ hζ).differentiableAt (hσ.1.mem_nhds hζ)
  have hF : (aux_sym_7939.aux_sym_317 z ∘ σ) = fun w i => (aux_sym_7939.val (z i) ∘ σ) w := rfl
  rw [hF, fderiv_pi hdiff, ContinuousLinearMap.det, ← LinearMap.det_toMatrix',
    (matrix_det_eq_of_derivation_lem_17 fun i j => (hD (z i) (hz i) j).1).2]
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply, Matrix.of_apply]
  exact (hD (z i) (hz i) j).2 O σ hσ ζ hζ

private lemma mvpoly_eval_of_complex_lem_5 (aux_sym_11016 : mvpolyPolyComplexDef_9) {X : Type} [TopologicalSpace X] {U : aux_sym_2191 X n}
    (hU : U.mvpolyEvalDef_9) {f : Fin n → X → ℂ} (hf : ∀ i, U.AuxNs3221 (f i)) (H : MvPolynomial (Fin n) ℂ) :
    U.AuxNs3221 fun x => MvPolynomial.eval (fun i => f i x) H := by
  obtain ⟨aux_sym_8159, h_step_35653, -⟩ := aux_sym_11016 n X U hU
  induction H using MvPolynomial.induction_on with
  | C a => simpa using aux_sym_8159 (MvPolynomial.C a)
  | add p q hp hq =>
    convert (h_step_35653 _ _ hp hq).1 using 1
    funext x
    simp
  | mul_X p i hp =>
    convert (h_step_35653 _ _ hp (hf i)).2 using 1
    funext x
    simp

private lemma of_derivation_subalgebra_lem (aux_sym_8186 : AuxNs263) {R : Subalgebra k K} {U : aux_sym_2191 (aux_sym_7939 R) n}
    {ξ z : Fin n → K} {D : Fin n → Derivation k K K} (hU : DerivationStruct U ξ D) (hz : ∀ i, z i ∈ R)
    (aux_sym_8036 : ∀ φ : aux_sym_7939 R, φ.val (aux_sym_211 D z) ≠ 0) : U.Indep (fun i => aux_sym_7939.val (z i)) 1 := by
  intro Q hQ
  obtain ⟨h_step_37212, hconn⟩ := hU.aux_sym_645
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have h_step_46560 := h_step_37212.2.1 x₀ hx₀
  have hopen : IsOpen {ζ : AuxStruct22 n | MvPolynomial.eval ζ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen _ h_step_46560
  obtain ⟨-, -, h_step_19393, -⟩ := aux_sym_8186.aux_sym_8886 n (aux_sym_7939 R) U h_step_37212
  obtain ⟨σ, hσ, hbij⟩ := h_step_19393 (ball (U.p x₀) r) isOpen_ball (convex_ball _ _) fun ζ hζ => hball hζ
  obtain ⟨i, -, hi⟩ := (hbij _ (mem_ball_self hr)).surjOn (show x₀ ∈ U.aux_sym_124 (U.p x₀) from ⟨hx₀, rfl⟩)
  have h_step_52819 : ∀ j, U.aux_sym_8435 (aux_sym_7939.val (z j)) := fun j => (hU.aux_sym_11016 _ (hz j)).1
  have h_step_14166 : AnalyticAt ℂ (aux_sym_7939.aux_sym_317 z ∘ σ i) (U.p x₀) := by
    have : ∀ j, AnalyticAt ℂ (aux_sym_7939.val (z j) ∘ σ i) (U.p x₀) := fun j =>
      ((aux_sym_8186.aux_sym_6007.aux_sym_4241 n _ isOpen_ball).1 _ (h_step_52819 j _ _ (hσ i))).1 _ (mem_ball_self hr)
    exact AnalyticAt.pi this
  have h_step_5008 : (fderiv ℂ (aux_sym_7939.aux_sym_317 z ∘ σ i) (U.p x₀)).det ≠ 0 := by
    rw [det_complex_eq_of_derivation_lem hU.aux_sym_2725 hz h_step_52819 (hσ i) (mem_ball_self hr)]
    exact aux_sym_8036 _
  let e := (LinearMap.equivOfDetNeZero _ h_step_5008).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt (aux_sym_7939.aux_sym_317 z ∘ σ i) (e : AuxStruct22 n →L[ℂ] AuxStruct22 n) (U.p x₀) :=
    h_step_14166.hasStrictFDerivAt
  have hmem : (aux_sym_7939.aux_sym_317 z ∘ σ i) '' ball (U.p x₀) r ∈ 𝓝 ((aux_sym_7939.aux_sym_317 z ∘ σ i) (U.p x₀)) := by
    rw [← hstrict.map_nhds_eq_of_equiv]
    exact image_mem_map (ball_mem_nhds _ hr)
  obtain ⟨w, ⟨ζ, hζ, rfl⟩, hw⟩ := mvpoly_eval_ne_zero_of_complex_lem_3 hQ hmem
  refine ⟨σ i ζ, ((hσ i).2.2 ζ hζ).1, one_ne_zero, ?_⟩
  simp only [Pi.one_apply, div_one]
  exact hw

private lemma of_mvpoly_complex_lem_27 {X : Type} [TopologicalSpace X] {V : aux_sym_2191 X n} (hV : V.mvpolyEvalDef_9) {q : X → AuxStruct22 n}
    (hq : ∀ x ∈ V.Ω, V.p x = q x) {H : MvPolynomial (Fin n) ℂ} (hH : H ≠ 0)
    (h_step_16007 : ∀ x ∈ V.Ω, MvPolynomial.eval (q x) H ≠ 0) : (⟨V.Ω, q, V.Δ * H⟩ : aux_sym_2191 X n).mvpolyEvalDef_9 := by
  obtain ⟨hΔ, h_step_54887, hcov, hfin⟩ := hV
  refine ⟨mul_ne_zero hΔ hH, fun x hx => ?_, fun ξ hξ => ?_, fun ξ => (hfin ξ).subset ?_⟩
  · show MvPolynomial.eval (q x) (V.Δ * H) ≠ 0
    rw [MvPolynomial.eval_mul, ← hq x hx]
    exact mul_ne_zero (h_step_54887 x hx) (by rw [hq x hx]; exact h_step_16007 x hx)
  · have hres : (V.Ω.domRestrict q : V.Ω → AuxStruct22 n) = V.Ω.domRestrict V.p :=
      funext fun x => (hq x.1 x.2).symm
    have h_step_26704 : MvPolynomial.eval ξ (V.Δ * H) ≠ 0 := hξ
    rw [MvPolynomial.eval_mul] at h_step_26704
    show IsEvenlyCovered (V.Ω.domRestrict q) ξ _
    rw [hres]
    exact hcov ξ (left_ne_zero_of_mul h_step_26704)
  · rintro x ⟨hx, h_step_44047⟩
    exact ⟨hx, by rw [mem_preimage, hq x hx]; exact h_step_44047⟩

private lemma aux_lem_8303 {X : Type} [TopologicalSpace X] {V : aux_sym_2191 X n} (hΔ : V.Δ ≠ 0) {q : X → AuxStruct22 n}
    (hq : ∀ x ∈ V.Ω, V.p x = q x) {H : MvPolynomial (Fin n) ℂ} (hH : H ≠ 0) {f : X → ℂ} (hf : V.AuxNs3221 f) :
    (⟨V.Ω, q, V.Δ * H⟩ : aux_sym_2191 X n).AuxNs3221 f := by
  obtain ⟨h_step_52819, a, C, hC⟩ := hf
  obtain ⟨C', h_step_54855, hC'⟩ := norm_eval_le_of_complex_lem H
  refine ⟨fun O σ hσ => h_step_52819 O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨(hσ.2.2 ξ hξ).1, ?_⟩⟩, a, C' ^ a * max C 0,
    fun x hx => ?_⟩
  · rw [hq _ (hσ.2.2 ξ hξ).1]
    exact (hσ.2.2 ξ hξ).2
  · show ‖MvPolynomial.eval (q x) (V.Δ * H)‖ ^ a * ‖f x‖ ≤
      C' ^ a * max C 0 * (1 + aux_sym_1914 (q x)) ^ (a * ((V.Δ * H).totalDegree + 1))
    have h1 := hC x hx
    rw [hq x hx] at h1
    have hT : 1 ≤ 1 + aux_sym_1914 (q x) := by
      have : 0 ≤ aux_sym_1914 (q x) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    rw [MvPolynomial.eval_mul, norm_mul, mul_pow, MvPolynomial.totalDegree_mul_of_isDomain hΔ hH]
    have h2 : ‖MvPolynomial.eval (q x) H‖ ^ a ≤ (C' * (1 + aux_sym_1914 (q x)) ^ H.totalDegree) ^ a :=
      pow_le_pow_left₀ (norm_nonneg _) (hC' _) _
    have h3 : ‖MvPolynomial.eval (q x) V.Δ‖ ^ a * ‖f x‖ ≤
        max C 0 * (1 + aux_sym_1914 (q x)) ^ (a * (V.Δ.totalDegree + 1)) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc ‖MvPolynomial.eval (q x) V.Δ‖ ^ a * ‖MvPolynomial.eval (q x) H‖ ^ a * ‖f x‖
        = ‖MvPolynomial.eval (q x) H‖ ^ a * (‖MvPolynomial.eval (q x) V.Δ‖ ^ a * ‖f x‖) := by ring
      _ ≤ (C' * (1 + aux_sym_1914 (q x)) ^ H.totalDegree) ^ a *
          (max C 0 * (1 + aux_sym_1914 (q x)) ^ (a * (V.Δ.totalDegree + 1))) :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = C' ^ a * max C 0 * (1 + aux_sym_1914 (q x)) ^ (a * (V.Δ.totalDegree + H.totalDegree + 1)) := by
        rw [mul_pow, ← pow_mul]
        rw [show a * (V.Δ.totalDegree + H.totalDegree + 1) = H.totalDegree * a + a * (V.Δ.totalDegree + 1) by ring,
          pow_add]
        ring

private lemma aux_mem_lem_148 (aux_sym_4316 : mvpolyComplexDerivDef_4) {X : Type} [TopologicalSpace X] [T2Space X] {V : aux_sym_2191 X n}
    (hV : V.mvpolyEvalDef_9) {q : X → AuxStruct22 n} (hqc : Continuous q) (hq : ∀ x ∈ V.Ω, V.p x = q x) {x : X}
    (hx : x ∈ closure V.Ω) (hΔ : MvPolynomial.eval (q x) V.Δ ≠ 0) : x ∈ V.Ω := by
  obtain ⟨-, -, h_step_45126, -⟩ := aux_sym_4316 n X V hV
  have hopen : IsOpen {ζ : AuxStruct22 n | MvPolynomial.eval ζ V.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval V.Δ) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (q x) hΔ
  obtain ⟨σ, hσ, hbij⟩ := h_step_45126 (ball (q x) ε) isOpen_ball (convex_ball _ _) fun ξ hξ => hball hξ
  have hr : ε / 2 < ε := half_lt_self hε
  have hsub : closedBall (q x) (ε / 2) ⊆ ball (q x) ε := closedBall_subset_ball hr
  set C : Set X := ⋃ i, σ i '' closedBall (q x) (ε / 2)
  have hC : IsCompact C := isCompact_iUnion fun i =>
    (isCompact_closedBall (q x) (ε / 2)).image_of_continuousOn ((hσ i).2.1.mono hsub)
  have h_step_35719 : C ⊆ V.Ω := by
    rintro _ ⟨_, ⟨i, rfl⟩, ζ, hζ, rfl⟩
    exact ((hσ i).2.2 ζ (hsub hζ)).1
  have h_step_34393 : V.Ω ∩ q ⁻¹' ball (q x) (ε / 2) ⊆ C := by
    rintro y ⟨hy, aux_sym_4921⟩
    have h_step_33697 : q y ∈ ball (q x) ε := ball_subset_ball hr.le aux_sym_4921
    have h_step_23817 : y ∈ V.aux_sym_124 (q y) := ⟨hy, by simp [hq y hy]⟩
    obtain ⟨i, -, hi⟩ := (hbij (q y) h_step_33697).surjOn h_step_23817
    exact mem_iUnion.2 ⟨i, q y, ball_subset_closedBall aux_sym_4921, hi⟩
  have hxq : x ∈ q ⁻¹' ball (q x) (ε / 2) := mem_ball_self (half_pos hε)
  have aux_sym_446 : x ∈ closure (q ⁻¹' ball (q x) (ε / 2) ∩ V.Ω) :=
    (isOpen_ball.preimage hqc).inter_closure ⟨hxq, hx⟩
  rw [inter_comm] at aux_sym_446
  exact h_step_35719 (hC.isClosed.closure_subset_iff.2 h_step_34393 aux_sym_446)

theorem aux_lem_29434 : auxDef_801 := by
  intro aux_sym_8186 _ k K _ _ _ _ n R U ξ z D hU hz h_step_4656 hinv
  have h_step_10387 : ∀ i j, D j (z i) ∈ R := fun i j => (hU.aux_sym_2725 (z i) (hz i) j).1
  obtain ⟨h_step_35353, -⟩ := matrix_det_eq_of_derivation_lem_17 h_step_10387
  have aux_sym_8036 : ∀ φ : aux_sym_7939 R, φ.val (aux_sym_211 D z) ≠ 0 := by
    intro φ h
    have := aux_lem_585 h_step_35353 hinv φ
    rw [mul_inv_cancel₀ h_step_4656, aux_lem_319, h, zero_mul] at this
    exact one_ne_zero this
  have hind : U.Indep (fun i => aux_sym_7939.val (z i)) 1 := of_derivation_subalgebra_lem aux_sym_8186 hU hz aux_sym_8036
  refine ⟨hind, fun H hH => ?_⟩
  have h_step_36015 : ∀ i, U.AuxNs3221 (aux_sym_7939.val (z i)) := fun i => hU.aux_sym_11016 _ (hz i)
  have h_step_34671 : U.AuxNs3221 fun φ : aux_sym_7939 R => MvPolynomial.eval (φ.aux_sym_317 z) H :=
    mvpoly_eval_of_complex_lem_5 aux_sym_8186.aux_sym_11016 hU.aux_sym_645.1 h_step_36015 H
  have hgne : ∃ x ∈ U.Ω, MvPolynomial.eval (x.aux_sym_317 z) H ≠ 0 := by
    obtain ⟨x, hx, -, hQ⟩ := hind H hH
    simp only [Pi.one_apply, div_one] at hQ
    exact ⟨x, hx, hQ⟩
  have aux_sym_3753 : U.AuxNs3221 (1 : aux_sym_7939 R → ℂ) := by
    have := hU.aux_sym_11016 1 R.one_mem
    convert this using 1
    funext φ
    exact (aux_lem_319 φ).symm
  obtain ⟨-, aux_sym_8919⟩ := aux_sym_8186.fld_1417 n (aux_sym_7939 R) U (fun φ => MvPolynomial.eval (φ.aux_sym_317 z) H) hU.aux_sym_645 h_step_34671 hgne
  obtain ⟨V, J, h_step_16585, hV⟩ := aux_sym_8919 (fun i => aux_sym_7939.val (z i)) 1 h_step_36015 aux_sym_3753 hind
  have h_step_30129 : ∀ x ∈ V.Ω, V.p x = x.aux_sym_317 z := fun x hx => funext fun i => by
    simpa [aux_sym_7939.aux_sym_317] using (hV x hx).2.2 i
  obtain ⟨hVs, h_step_30291, ⟨h, h_step_8225, h_step_38991, h_step_40667⟩, h_step_8883, -, -, -⟩ := h_step_16585
  have aux_sym_8532 : ∀ x ∈ V.Ω, MvPolynomial.eval (x.aux_sym_317 z) H ≠ 0 := fun x hx => (hV x hx).1
  have := of_subalgebra_lem_28 R
  refine ⟨⟨V.Ω, aux_sym_7939.aux_sym_317 z, V.Δ * H⟩, aux_sym_7939.val (aux_sym_211 D z), ⟨of_mvpoly_complex_lem_27 hVs h_step_30129 hH aux_sym_8532, h_step_30291,
    ⟨h, h_step_8225, h_step_38991, fun i => ?_⟩, fun f hf => aux_lem_8303 hVs.1 h_step_30129 hH (h_step_8883 f hf),
    aux_lem_8303 hVs.1 h_step_30129 hH (h_step_8883 _ (hU.aux_sym_11016 _ h_step_35353)), fun x _ => aux_sym_8036 x,
    fun O σ hσ ζ hζ _ => det_complex_eq_of_derivation_lem hU.aux_sym_2725 hz (fun i => (h_step_36015 i).1) hσ hζ⟩, ?_, ?_,
    fun φ _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨f, hf, hfe⟩ := h_step_40667 i
    refine ⟨f, hf, fun x hx => ?_⟩
    show x.aux_sym_317 z i * h x = f x
    rw [← h_step_30129 x hx]
    exact hfe x hx
  · ext x
    constructor
    · intro hx
      have hxU : x ∈ U.Ω := by rw [h_step_38991] at hx; exact hx.1
      refine ⟨hxU, ?_⟩
      rw [MvPolynomial.eval_mul]
      exact mul_ne_zero (by rw [← h_step_30129 x hx]; exact hVs.2.1 x hx) (aux_sym_8532 x hx)
    · rintro ⟨hxU, hx⟩
      rw [MvPolynomial.eval_mul] at hx
      have h_step_39047 : x ∈ closure V.Ω := by
        obtain ⟨y, hy⟩ := h_step_30291
        have hy' := hy
        rw [h_step_38991] at hy'
        have := (aux_sym_8186.aux_sym_8886 n (aux_sym_7939 R) U hU.aux_sym_645.1).2.2.2.2.2.2.1 hU.aux_sym_645.2.isPreconnected h h_step_8225.1
          ⟨y, hy'.1, hy'.2⟩ |>.1 hxU
        rwa [h_step_38991]
      exact aux_mem_lem_148 aux_sym_8186.aux_sym_8886 hVs (complex_continuous_of_subalgebra_lem z) h_step_30129 h_step_39047 (left_ne_zero_of_mul hx)
  · intro ζ hζ
    rw [MvPolynomial.eval_mul] at hζ
    exact right_ne_zero_of_mul hζ

end aux_sym_5167.aux_sym_7962.aux_sym_279

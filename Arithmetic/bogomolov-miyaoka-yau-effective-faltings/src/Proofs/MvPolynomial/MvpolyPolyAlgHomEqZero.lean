import Proofs.General.AuxLemmas941
import Proofs.MvPolynomial.MvpolyPolyComplexLe
import Proofs.MvPolynomial.MvpolyPolyComplex18

noncomputable section

open Metric Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.aux_sym_279
open AuxNs5459 (AuxStruct22 aux_sym_1914 aux_sym_280 AuxNs5779 aux_sym_636 auxDef_7241 aux_sym_4501)

variable {n : ℕ}

private theorem aux_lem_17496 (Z : aux_sym_280 n) (h_step_30717 : AuxStruct22 n) :
    {p : AuxStruct22 n × ℂ | p.1 = h_step_30717 ∧ aux_sym_636 Z.eqn p = 0}.Finite := by
  refine ((Polynomial.finite_setOfPred_isRoot ((Z.monic.map (MvPolynomial.eval h_step_30717)).ne_zero)).image
    fun s => (h_step_30717, s)).subset ?_
  rintro ⟨ξ, s⟩ ⟨rfl, hs⟩
  refine ⟨s, ?_, rfl⟩
  simpa [Polynomial.IsRoot, Polynomial.eval_map, aux_sym_636] using hs

private theorem of_eventually_nhds_lem_3 {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {g : E → X}
    (hg : Continuous g) (h : ∀ x : E, ∃ B : Set X, IsOpen B ∧ g x ∈ B ∧ ∃ σ : X → E, ContinuousOn σ B ∧
      (∀ y ∈ B, g (σ y) = y) ∧ ∀ᶠ x' in 𝓝 x, σ (g x') = x') : IsLocalHomeomorph g := by
  refine IsLocalHomeomorph.mk g fun x => ?_
  obtain ⟨B, hB, hxB, σ, h_step_34771, h_step_27942, aux_sym_398⟩ := h x
  obtain ⟨V, h_step_3844, hV, hxV⟩ := mem_nhds_iff.1 aux_sym_398
  let e : OpenPartialHomeomorph E X :=
    { toFun := g
      invFun := σ
      source := V ∩ g ⁻¹' B
      target := B ∩ σ ⁻¹' V
      map_source' := fun x' hx' => ⟨hx'.2, by
        show σ (g x') ∈ V
        rw [show σ (g x') = x' from h_step_3844 hx'.1]; exact hx'.1⟩
      map_target' := fun y hy => ⟨hy.2, by
        show g (σ y) ∈ B
        rw [h_step_27942 y hy.1]; exact hy.1⟩
      left_inv' := fun x' hx' => h_step_3844 hx'.1
      right_inv' := fun y hy => h_step_27942 y hy.1
      open_source := hV.inter (hB.preimage hg)
      open_target := h_step_34771.isOpen_inter_preimage hB hV
      continuousOn_toFun := hg.continuousOn
      continuousOn_invFun := h_step_34771.mono inter_subset_left }
  exact ⟨e, ⟨hxV, hxB⟩, fun _ _ => rfl⟩

private theorem aux_lem_23881 (hS : AuxNs5779) (Z : aux_sym_280 n) :
    IsCoveringMapOn (fun q : Z.aux_sym_8060 => q.1.1) {ξ | MvPolynomial.eval ξ Z.aux_sym_8326 ≠ 0} := by
  set S : Set (AuxStruct22 n) := {ξ | MvPolynomial.eval ξ Z.aux_sym_8326 ≠ 0}
  have hSo : IsOpen S := isOpen_ne_fun (MvPolynomial.continuous_eval Z.aux_sym_8326) continuous_const
  have hcont : Continuous (aux_sym_636 Z.eqn) := (AuxNs5459.MvpolyPolyNs48.complex_deriv_of_mvpoly_lem_2 Z.eqn).continuous
  refine IsCoveringMapOn.of_isCoveringMap_subtype hSo (fun q => q.2.2) ?_
  set g : Z.aux_sym_8060 → S := fun q => ⟨q.1.1, q.2.2⟩
  have aux_sym_8786 : Continuous g := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hclosed : IsClosedMap g := by
    refine (isProperMap_iff_isCompact_preimage.2 ⟨aux_sym_8786, fun K hK => ?_⟩).isClosedMap
    have hK' : IsCompact (Subtype.val '' K : Set (AuxStruct22 n)) := hK.image continuous_subtype_val
    obtain ⟨aux_sym_2857, aux_sym_10287, h_step_2826, aux_sym_5102⟩ := AuxNs5459.MvpolyPolyNs48.mvpoly_complex_eq_zero_of_poly_lem_8 Z.eqn Z.monic
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hK'.isBounded
    have himage : Subtype.val '' (g ⁻¹' K) = {p : AuxStruct22 n × ℂ | p.1 ∈ Subtype.val '' K ∧ aux_sym_636 Z.eqn p = 0} := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨g q, hq, rfl⟩, q.2.1⟩
      · rintro ⟨⟨y, hy, hyp⟩, hp⟩
        have hmem : p ∈ Z.aux_sym_8060 := ⟨hp, by rw [← hyp]; exact y.2⟩
        refine ⟨⟨p, hmem⟩, ?_, rfl⟩
        have : g ⟨p, hmem⟩ = y := Subtype.ext hyp.symm
        show g ⟨p, hmem⟩ ∈ K
        rw [this]; exact hy
    rw [Subtype.isCompact_iff, himage]
    refine Metric.isCompact_of_isClosed_isBounded
      ((hK'.isClosed.preimage continuous_fst).inter (isClosed_eq hcont continuous_const)) ?_
    refine (hK'.isBounded.prod (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := aux_sym_2857 * (1 + M) ^ aux_sym_10287))).subset ?_
    rintro p ⟨hp1, hp2⟩
    refine ⟨hp1, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (aux_sym_5102 p.1 p.2 hp2).trans ?_
    have := hM p.1 hp1
    gcongr
  have hfin : ∀ y ∈ (univ : Set S), (g ⁻¹' {y}).Finite := by
    intro y _
    refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
    refine (aux_lem_17496 Z y.1).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨congrArg Subtype.val hq, q.2.1⟩
  have hloc : IsLocalHomeomorph g := by
    classical
    refine of_eventually_nhds_lem_3 aux_sym_8786 fun q => ?_
    obtain ⟨a, ha⟩ := ((hS n 0 0 Z Fin.elim0).2.2).exists
    obtain ⟨-, -, t, h_step_16355, aux_sym_8012, -⟩ := ha q.1 q.2
    set r := Z.aux_sym_10411 a q.1.1
    have h_step_36865 : 0 ≤ aux_sym_1914 q.1.1 := Finset.sum_nonneg fun _ _ => by positivity
    have hr0 : 0 < r := pow_pos (div_pos (norm_pos_iff.2 q.2.2) (pow_pos (by linarith) _)) _
    have huniq := (hS n 0 0 Z Fin.elim0).2.1 q.1 q.2 _ t h_step_16355 (mem_ball_self hr0) aux_sym_8012
    let σ : S → Z.aux_sym_8060 := fun y => if h : y.1 ∈ ball q.1.1 r then ⟨(y.1, t y.1), h_step_16355.2.2 y.1 h⟩ else q
    refine ⟨Subtype.val ⁻¹' ball q.1.1 r, isOpen_ball.preimage continuous_subtype_val, mem_ball_self hr0, σ,
      ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : (Subtype.val ⁻¹' ball q.1.1 r).domRestrict σ =
          fun y => ⟨(y.1.1, t y.1.1), h_step_16355.2.2 y.1.1 y.2⟩ := by
        funext y
        have hy : dist y.1.1 q.1.1 < r := y.2
        simp [σ, Set.domRestrict, hy]
      rw [heq]
      exact ((continuous_subtype_val.comp continuous_subtype_val).prodMk
        (h_step_16355.2.1.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2)).subtype_mk _
    · intro y hy
      apply Subtype.ext
      have hy' : dist y.1 q.1.1 < r := hy
      simp [σ, g, hy']
    · rw [nhdsWithin_eq_map_subtype_coe q.2, Filter.eventually_map] at huniq
      filter_upwards [huniq, (isOpen_ball.preimage (continuous_fst.comp continuous_subtype_val)).mem_nhds
        (show q.1.1 ∈ ball q.1.1 r from mem_ball_self hr0)] with q' h1 h2
      apply Subtype.ext
      simp only [σ, g, show q'.1.1 ∈ ball q.1.1 r from h2, dite_true]
      exact Prod.ext rfl h1
  refine isCoveringMap_iff_isCoveringMapOn_univ.2
    (hclosed.isCoveringMapOn_of_isLocalHomeomorphOn hfin ?_)
  simpa using hloc.isLocalHomeomorphOn

private theorem complex_deriv_of_continuous_lem_3 (hS : AuxNs5779) (Z : aux_sym_280 n) {O : Set (AuxStruct22 n)} {τ : AuxStruct22 n → ℂ}
    (hO : IsOpen O) (hτ : ContinuousOn τ O) (hmem : ∀ ζ ∈ O, (ζ, τ ζ) ∈ Z.aux_sym_8060) : DifferentiableOn ℂ τ O := by
  intro h_step_10285 h_step_48321
  obtain ⟨-, hloc, aux_sym_398⟩ := hS n 0 0 Z Fin.elim0
  obtain ⟨a, ha⟩ := aux_sym_398.exists
  obtain ⟨-, -, t', ht', h_step_42759, -⟩ := ha (h_step_10285, τ h_step_10285) (hmem h_step_10285 h_step_48321)
  have h_step_36865 : 0 ≤ aux_sym_1914 h_step_10285 := Finset.sum_nonneg fun _ _ => by positivity
  have hr : 0 < Z.aux_sym_10411 a h_step_10285 :=
    pow_pos (div_pos (norm_pos_iff.2 (hmem h_step_10285 h_step_48321).2) (pow_pos (by linarith) _)) _
  have h_step_28353 := hloc (h_step_10285, τ h_step_10285) (hmem h_step_10285 h_step_48321) _ t' ht' (mem_ball_self hr) h_step_42759
  have htend : Tendsto (fun ζ => (ζ, τ ζ)) (𝓝 h_step_10285) (𝓝[Z.aux_sym_8060] (h_step_10285, τ h_step_10285)) :=
    tendsto_nhdsWithin_iff.2 ⟨continuousAt_id.prodMk (hτ.continuousAt (hO.mem_nhds h_step_48321)),
      Filter.mem_of_superset (hO.mem_nhds h_step_48321) fun ζ hζ => hmem ζ hζ⟩
  have heq : τ =ᶠ[𝓝 h_step_10285] t' := (htend.eventually h_step_28353).mono fun _ h => h.symm
  have hd : DifferentiableAt ℂ t' h_step_10285 :=
    (ht'.2.1 h_step_10285 (mem_ball_self hr)).differentiableAt (ball_mem_nhds _ hr)
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

private theorem norm_le_lem_268 (x : AuxStruct22 n) (i : Fin n) : ‖x i‖ ≤ 1 + aux_sym_1914 x := by
  have h : ‖x i‖ ^ 2 ≤ aux_sym_1914 x := by
    unfold aux_sym_1914
    exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg (x i)]

private theorem norm_le_lem_10 (x : AuxStruct22 n) : ‖x‖ ≤ 1 + aux_sym_1914 x :=
  (pi_norm_le_iff_of_nonneg (by unfold aux_sym_1914; positivity)).2 fun i => norm_le_lem_268 x i

private theorem mvpoly_norm_le_of_complex_lem_3 (D : MvPolynomial (Fin n) ℂ) (x : AuxStruct22 n) :
    ‖MvPolynomial.eval x D‖ ≤ (∑ d ∈ D.support, ‖D.coeff d‖) * (1 + aux_sym_1914 x) ^ D.totalDegree := by
  have hm : 1 ≤ 1 + aux_sym_1914 x := by unfold aux_sym_1914; linarith [show 0 ≤ ∑ i, ‖x i‖ ^ 2 by positivity]
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i ∈ d.support, ‖x i ^ d i‖ ≤ ∏ i ∈ d.support, (1 + aux_sym_1914 x) ^ d i := by
        refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_lem_268 x i) _
    _ = (1 + aux_sym_1914 x) ^ (d.sum fun _ e => e) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + aux_sym_1914 x) ^ D.totalDegree := pow_le_pow_right₀ hm (MvPolynomial.le_totalDegree hd)

private theorem mvpoly_complex_le_of_poly_lem (Z : aux_sym_280 n) (S : Polynomial (MvPolynomial (Fin n) ℂ)) (e : ℕ) :
    ∃ (a : ℕ) (C : ℝ), ∀ p ∈ Z.aux_sym_8060, ∀ v : ℂ, MvPolynomial.eval p.1 Z.aux_sym_8326 ^ e * v = aux_sym_636 S p →
      ‖MvPolynomial.eval p.1 Z.aux_sym_8326‖ ^ a * ‖v‖ ≤ C * (1 + aux_sym_1914 p.1) ^ (a * (Z.aux_sym_8326.totalDegree + 1)) := by
  obtain ⟨C₁, k, hC₁⟩ := AuxNs5459.AuxNs3344.AuxNs5818.MvpolyPolyNs78.norm_eval_le_of_complex_lem_2 S
  obtain ⟨C₂, D₂, hC₂, aux_sym_5102⟩ := AuxNs5459.MvpolyPolyNs48.mvpoly_complex_eq_zero_of_poly_lem_8 Z.eqn Z.monic
  set c := ∑ d ∈ Z.aux_sym_8326.support, ‖Z.aux_sym_8326.coeff d‖
  set T := Z.aux_sym_8326.totalDegree
  set N := k + k * D₂
  set B := max C₁ 0 * (1 + C₂) ^ k * 2 ^ N
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨e + N, c ^ N * B, fun p hp v aux_sym_6589 => ?_⟩
  set x := p.1
  set m := 1 + aux_sym_1914 x
  have hm : 1 ≤ m := by
    simp only [m, aux_sym_1914]; linarith [show 0 ≤ ∑ i, ‖x i‖ ^ 2 by positivity]
  have aux_sym_9303 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hL : 1 + ‖x‖ ≤ 2 * m := by linarith [norm_le_lem_10 x]
  have hs : ‖p.2‖ ≤ C₂ * (1 + ‖x‖) ^ D₂ := aux_sym_5102 x p.2 hp.1
  have hs' : 1 + ‖p.2‖ ≤ (1 + C₂) * (1 + ‖x‖) ^ D₂ := by
    have : 1 ≤ (1 + ‖x‖) ^ D₂ := one_le_pow₀ aux_sym_9303
    nlinarith
  have hSp : ‖aux_sym_636 S p‖ ≤ B * m ^ N := by
    have h1 : ‖aux_sym_636 S p‖ ≤ max C₁ 0 * (1 + ‖x‖) ^ k * (1 + ‖p.2‖) ^ k :=
      (hC₁ x p.2).trans (by gcongr; exact le_max_left _ _)
    calc ‖aux_sym_636 S p‖ ≤ max C₁ 0 * (1 + ‖x‖) ^ k * ((1 + C₂) * (1 + ‖x‖) ^ D₂) ^ k := by
          refine h1.trans ?_
          gcongr
      _ = max C₁ 0 * (1 + C₂) ^ k * (1 + ‖x‖) ^ N := by
          simp only [N, mul_pow, ← pow_mul, pow_add, mul_comm D₂ k]; ring_nf
      _ ≤ max C₁ 0 * (1 + C₂) ^ k * (2 * m) ^ N := by gcongr
      _ = B * m ^ N := by simp only [B]; ring_nf
  have hB : 0 ≤ B := by positivity
  have hΔ : ‖MvPolynomial.eval x Z.aux_sym_8326‖ ≤ c * m ^ T := mvpoly_norm_le_of_complex_lem_3 Z.aux_sym_8326 x
  have hv' : ‖MvPolynomial.eval x Z.aux_sym_8326‖ ^ e * ‖v‖ = ‖aux_sym_636 S p‖ := by
    rw [← norm_pow, ← norm_mul, aux_sym_6589]
  calc ‖MvPolynomial.eval x Z.aux_sym_8326‖ ^ (e + N) * ‖v‖
        = ‖MvPolynomial.eval x Z.aux_sym_8326‖ ^ N * (‖MvPolynomial.eval x Z.aux_sym_8326‖ ^ e * ‖v‖) := by ring_nf
    _ ≤ (c * m ^ T) ^ N * (B * m ^ N) := by
        rw [hv']
        gcongr
    _ = c ^ N * B * m ^ (T * N + N) := by ring_nf
    _ ≤ c ^ N * B * m ^ ((e + N) * (T + 1)) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by nlinarith)) (by positivity)

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

private theorem aux_lem_585 {R : Subalgebra k K} (φ : aux_sym_7939 R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x * y) = φ.val x * φ.val y := by
  simp only [aux_sym_7939.val, hx, hy, R.mul_mem hx hy, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨x, hx⟩ ⟨y, hy⟩

private theorem aux_lem_531 {R : Subalgebra k K} (φ : aux_sym_7939 R) {x : K} (hx : x ∈ R) (m : ℕ) :
    φ.val (x ^ m) = φ.val x ^ m := by
  induction m with
  | zero =>
    simp only [aux_sym_7939.val, pow_zero, R.one_mem, ↓reduceDIte]
    exact map_one (show R →ₐ[k] ℂ from φ)
  | succ m ih => rw [pow_succ, aux_lem_585 φ (R.pow_mem hx m) hx, ih, pow_succ]

theorem aux_lem_31369 : auxDef_12335 := by
  intro hS hP k K _ _ _ _ n ξ t Δ Z aux_sym_5944
  obtain ⟨h_step_13798, hrange, -, aux_sym_1515, aux_sym_8159⟩ := hP k K n ξ t Δ Z aux_sym_5944
  have hdisc : Z.aux_sym_8326 = MvPolynomial.map (algebraMap k ℂ) Δ := aux_sym_5944.1
  have h_step_31441 : ∀ φ : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ), (φ.aux_sym_317 ξ, φ.val t) ∈ Z.aux_sym_8060 := fun φ => hrange ▸ ⟨φ, rfl⟩
  have h_step_47674 : MvPolynomial.aeval ξ Δ ∈ mvpolySubalgebraAevalDef_3 ξ t Δ := by
    simpa [auxDef_7241] using (aux_sym_1515 (Polynomial.C Δ)).1
  have hD : ∀ φ : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ), φ.val (MvPolynomial.aeval ξ Δ) = MvPolynomial.eval (φ.aux_sym_317 ξ) Z.aux_sym_8326 := by
    intro φ
    have := (aux_sym_1515 (Polynomial.C Δ)).2 φ
    simpa [auxDef_7241, aux_sym_4501, aux_sym_636, hdisc] using this
  let H : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ) ≃ₜ Z.aux_sym_8060 := h_step_13798.toHomeomorph.trans (Homeomorph.setCongr hrange)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show MvPolynomial.map (algebraMap k ℂ) Δ ≠ 0
    rw [← hdisc]
    exact Z.aux_sym_2307
  · intro φ _
    show MvPolynomial.eval (φ.aux_sym_317 ξ) (MvPolynomial.map (algebraMap k ℂ) Δ) ≠ 0
    rw [← hdisc]
    exact (h_step_31441 φ).2
  · have h := (aux_lem_23881 hS Z).comp_homeomorph ((Homeomorph.Set.univ _).trans H)
    rw [hdisc] at h
    exact h
  · intro h_step_30717
    refine Set.Finite.of_finite_image (f := fun φ : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ) => (φ.aux_sym_317 ξ, φ.val t)) ?_
      (h_step_13798.injective.injOn)
    refine (aux_lem_17496 Z h_step_30717).subset ?_
    rintro _ ⟨φ, ⟨-, hφ⟩, rfl⟩
    exact ⟨hφ, (h_step_31441 φ).1⟩
  · obtain ⟨p, hp⟩ := (hS n 0 0 Z Fin.elim0).1
    rw [← hrange] at hp
    obtain ⟨φ, -⟩ := hp
    exact ⟨φ⟩
  · intro s hs
    obtain ⟨m, S, hS'⟩ := (aux_sym_8159 s hs).exists
    have h_step_709 : ∀ φ : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ),
        MvPolynomial.eval (φ.aux_sym_317 ξ) Z.aux_sym_8326 ^ m * φ.val s = aux_sym_636 (aux_sym_4501 S) (φ.aux_sym_317 ξ, φ.val t) := by
      intro φ
      rw [← (aux_sym_1515 S).2 φ, hS', aux_lem_585 φ (Subalgebra.pow_mem _ h_step_47674 m) hs, aux_lem_531 φ h_step_47674, hD]
    refine ⟨?_, ?_⟩
    · intro O σ hσ
      obtain ⟨hO, h_step_34771, h_step_11270⟩ := hσ
      have aux_sym_7047 : ∀ ζ ∈ O, (σ ζ).aux_sym_317 ξ = ζ := fun ζ hζ => (h_step_11270 ζ hζ).2
      have hcont : Continuous fun φ : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ) => φ.val t :=
        continuous_snd.comp h_step_13798.continuous
      have hτ : DifferentiableOn ℂ (fun ζ => (σ ζ).val t) O := by
        refine complex_deriv_of_continuous_lem_3 hS Z hO (hcont.comp_continuousOn h_step_34771) fun ζ hζ => ?_
        simpa [aux_sym_7047 ζ hζ] using h_step_31441 (σ ζ)
      intro ζ hζ
      have h_step_48166 : MvPolynomial.eval ζ Z.aux_sym_8326 ≠ 0 := by simpa [aux_sym_7047 ζ hζ] using (h_step_31441 (σ ζ)).2
      have h1 : DifferentiableAt ℂ (fun ζ' => aux_sym_636 (aux_sym_4501 S) (ζ', (σ ζ').val t)) ζ :=
        AuxNs5459.AuxNs3344.AuxNs5818.MvpolyPolyNs78.mvpoly_complex_of_poly_lem_4 (aux_sym_4501 S)
          ((hτ ζ hζ).differentiableAt (hO.mem_nhds hζ))
      have h2 : DifferentiableAt ℂ (fun ζ' => MvPolynomial.eval ζ' Z.aux_sym_8326 ^ m) ζ :=
        (AuxNs5459.AuxNs3344.AuxNs5818.MvpolyPolyNs78.complex_deriv_of_mvpoly_lem_6 Z.aux_sym_8326 ζ).pow m
      have aux_sym_8036 : (fun ζ' => MvPolynomial.eval ζ' Z.aux_sym_8326 ^ m) ζ ≠ 0 := pow_ne_zero m h_step_48166
      have hf : DifferentiableAt ℂ (fun ζ' => aux_sym_636 (aux_sym_4501 S) (ζ', (σ ζ').val t) *
          (MvPolynomial.eval ζ' Z.aux_sym_8326 ^ m)⁻¹) ζ := h1.mul (h2.inv aux_sym_8036)
      refine (hf.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hO.mem_nhds hζ] with ζ' hζ'
      have h := h_step_709 (σ ζ')
      rw [aux_sym_7047 ζ' hζ'] at h
      have h_step_49070 : MvPolynomial.eval ζ' Z.aux_sym_8326 ≠ 0 := by simpa [aux_sym_7047 ζ' hζ'] using (h_step_31441 (σ ζ')).2
      simp only [Function.comp_apply]
      rw [← div_eq_mul_inv, eq_div_iff (pow_ne_zero m h_step_49070), mul_comm, h]
    · obtain ⟨a, C, hC⟩ := mvpoly_complex_le_of_poly_lem Z (aux_sym_4501 S) m
      refine ⟨a, C, fun φ _ => ?_⟩
      have := hC _ (h_step_31441 φ) (φ.val s) (h_step_709 φ)
      rw [hdisc] at this
      exact this

end aux_sym_5167.aux_sym_7962.aux_sym_279

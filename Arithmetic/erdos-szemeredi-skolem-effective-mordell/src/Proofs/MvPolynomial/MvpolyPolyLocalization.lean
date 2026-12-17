module
public import Proofs.MvPolynomial.MvpolyPolyRingHom6

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial Finset

variable {d : ℕ}

private def mvpolyPolyComplexDef_23 (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ) : Finset ℂ :=
  (F.map (MvPolynomial.eval s)).roots.toFinset

private def mvpolyPolyComplexDef_30 (F : Polynomial (MvPolynomial (Fin d) ℂ)) (v : (Fin d → ℂ) × ℂ → ℂ)
    (k : ℕ) (s : Fin d → ℂ) : ℂ :=
  ∑ r ∈ mvpolyPolyComplexDef_23 F s, v (s, r) * r ^ k

private theorem iff_of_mvpoly_poly_lem_3 {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    (s : Fin d → ℂ) (y : ℂ) : y ∈ mvpolyPolyComplexDef_23 F s ↔ auxDef_8561 F s y = 0 := by
  rw [mvpolyPolyComplexDef_23, Multiset.mem_toFinset, Polynomial.mem_roots (hF.map _).ne_zero]
  rfl

private theorem poly_eq_of_mvpoly_complex_lem_3 {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    {s : Fin d → ℂ} (hs : (F.map (MvPolynomial.eval s)).Separable) :
    #(mvpolyPolyComplexDef_23 F s) = F.natDegree := by
  rw [mvpolyPolyComplexDef_23, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
    IsAlgClosed.card_roots_eq_natDegree, hF.natDegree_map]

private theorem prod_eq_of_mvpoly_poly_lem {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    {s : Fin d → ℂ} (hs : (F.map (MvPolynomial.eval s)).Separable) (y : ℂ) :
    auxDef_8561 F s y = ∏ r ∈ mvpolyPolyComplexDef_23 F s, (y - r) := by
  have hp := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hF.map
    (MvPolynomial.eval s)) IsAlgClosed.card_roots_eq_natDegree
  rw [auxDef_8561, ← hp, Polynomial.eval_multiset_prod, Multiset.map_map, mvpolyPolyComplexDef_23,
    Finset.prod_eq_multiset_prod, Multiset.toFinset_val, (Polynomial.nodup_roots hs).dedup]
  simp

private theorem norm_of_poly_lem_3 {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    {s : Fin d → ℂ} (hs : (F.map (MvPolynomial.eval s)).Separable) {y : ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ‖auxDef_8561 F s y‖ < ε ^ F.natDegree) :
    ∃ r ∈ mvpolyPolyComplexDef_23 F s, ‖y - r‖ < ε := by
  by_contra aux_sym_8036
  simp only [not_exists, not_and, not_lt] at aux_sym_8036
  refine h.not_ge ?_
  rw [prod_eq_of_mvpoly_poly_lem hF hs, norm_prod, ← poly_eq_of_mvpoly_complex_lem_3 hF hs, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hε) aux_sym_8036

private theorem poly_coeff_of_mvpoly_lem_17 (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : auxDef_8561 F s y =
      ∑ j ∈ range (F.natDegree + 1), MvPolynomial.eval s (F.coeff j) * y ^ j := by
  rw [auxDef_8561, Polynomial.eval_eq_sum_range'
    (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
  simp [Polynomial.coeff_map]

private theorem continuous_of_mvpoly_lem_2 (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => auxDef_8561 F p.1 p.2 := by
  simp_rw [poly_coeff_of_mvpoly_lem_17]
  exact continuous_finsetSum _ fun j _ =>
    ((MvPolynomial.continuous_eval (p := F.coeff j)).comp continuous_fst).mul
      (continuous_snd.pow j)

private theorem complex_continuous_ne_zero_of_mvpoly_lem {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (hF : F.Monic)
    (hsep : ∀ s : Fin d → ℂ, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    {v : (Fin d → ℂ) × ℂ → ℂ}
    (aux_sym_6589 : ContinuousOn v {p : (Fin d → ℂ) × ℂ | eval p.1 D ≠ 0 ∧ auxDef_8561 F p.1 p.2 = 0})
    (k : ℕ) : ContinuousOn (mvpolyPolyComplexDef_30 F v k) {s : Fin d → ℂ | eval s D ≠ 0} := by
  have hU : IsOpen {s : Fin d → ℂ | eval s D ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval (p := D)) continuous_const
  refine hU.continuousOn_iff.2 fun s₀ hs₀ => ?_
  set C := {p : (Fin d → ℂ) × ℂ | eval p.1 D ≠ 0 ∧ auxDef_8561 F p.1 p.2 = 0} with hC
  set g : (Fin d → ℂ) × ℂ → ℂ := fun p => v p * p.2 ^ k with h_step_39327
  have hg : ContinuousOn g C := aux_sym_6589.mul (continuous_snd.pow k).continuousOn
  set n := F.natDegree with hn
  set R₀ := mvpolyPolyComplexDef_23 F s₀ with hR₀
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have aux_sym_600 : 0 < η / (n + 1) := by positivity
  have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a ∈ R₀, ∀ p ∈ C,
      dist p (s₀, a) < ε → dist (g p) (g (s₀, a)) < η / (n + 1) := by
    refine (Filter.eventually_all_finset R₀).2 fun a ha => ?_
    have aux_sym_10452 : (s₀, a) ∈ C := ⟨hs₀, (iff_of_mvpoly_poly_lem_3 hF s₀ a).1 ha⟩
    obtain ⟨δ, hδ, h_step_32629⟩ := Metric.continuousWithinAt_iff.1 (hg _ aux_sym_10452) _ aux_sym_600
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hδ)] with ε hε p hp hpd
    exact h_step_32629 hp (hpd.trans hε)
  have h3 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a ∈ R₀, ∀ b ∈ R₀,
      a ≠ b → 2 * ε < ‖a - b‖ := by
    refine (Filter.eventually_all_finset R₀).2 fun a _ => ?_
    refine (Filter.eventually_all_finset R₀).2 fun b _ => ?_
    by_cases hab : a = b
    · exact Filter.Eventually.of_forall fun _ h => absurd hab h
    · have hpos : 0 < ‖a - b‖ / 2 := half_pos (norm_pos_iff.2 (sub_ne_zero.2 hab))
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hpos)] with ε hε _
      linarith
  obtain ⟨ε, hε0, h_step_17449, h_step_37498⟩ := (h1.and (h2.and h3)).exists
  have h_step_42453 : ∀ a ∈ R₀, ∀ᶠ s in nhds s₀, ‖auxDef_8561 F s a‖ < ε ^ n := by
    intro a ha
    have hcont : Continuous fun s => auxDef_8561 F s a :=
      (continuous_of_mvpoly_lem_2 F).comp (continuous_id.prodMk continuous_const)
    have h0 : ‖auxDef_8561 F s₀ a‖ < ε ^ n := by
      rw [(iff_of_mvpoly_poly_lem_3 hF s₀ a).1 ha, norm_zero]
      exact pow_pos hε0 n
    exact (hcont.norm.tendsto s₀).eventually (eventually_lt_nhds h0)
  filter_upwards [hU.mem_nhds hs₀, Metric.ball_mem_nhds s₀ hε0,
    (Filter.eventually_all_finset R₀).2 h_step_42453] with s hs aux_sym_8090 hsn
  have h_step_56013 := hsep s hs
  have h_step_46074 := hsep s₀ hs₀
  choose! τ h_step_48853 h_step_185 using fun a (ha : a ∈ R₀) =>
    norm_of_poly_lem_3 hF h_step_56013 hε0.le (hsn a ha)
  have hinj : ∀ a ∈ R₀, ∀ b ∈ R₀, τ a = τ b → a = b := by
    intro a ha b hb hab
    by_contra aux_sym_8036
    have hlt := h_step_37498 a ha b hb aux_sym_8036
    have : ‖a - b‖ < 2 * ε := by
      calc ‖a - b‖ = ‖(a - τ a) - (b - τ b)‖ := by rw [hab]; congr 1; ring
        _ ≤ ‖a - τ a‖ + ‖b - τ b‖ := norm_sub_le _ _
        _ < 2 * ε := by linarith [h_step_185 a ha, h_step_185 b hb]
    linarith
  have himage : R₀.image τ = mvpolyPolyComplexDef_23 F s := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hr
      exact h_step_48853 a ha
    · rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h),
        poly_eq_of_mvpoly_complex_lem_3 hF h_step_56013, hR₀, poly_eq_of_mvpoly_complex_lem_3 hF h_step_46074]
  have hsum : mvpolyPolyComplexDef_30 F v k s = ∑ a ∈ R₀, g (s, τ a) := by
    rw [mvpolyPolyComplexDef_30, ← himage, Finset.sum_image hinj]
  have h_step_24555 : mvpolyPolyComplexDef_30 F v k s₀ = ∑ a ∈ R₀, g (s₀, a) := rfl
  have h_step_12338 : ∀ a ∈ R₀, ‖g (s, τ a) - g (s₀, a)‖ ≤ η / (n + 1) := by
    intro a ha
    rw [← dist_eq_norm]
    have h_step_22649 : (s, τ a) ∈ C := ⟨hs, (iff_of_mvpoly_poly_lem_3 hF s (τ a)).1 (h_step_48853 a ha)⟩
    refine (h_step_17449 a ha (s, τ a) h_step_22649 ?_).le
    rw [Prod.dist_eq]
    refine max_lt (Metric.mem_ball.1 aux_sym_8090) ?_
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    exact h_step_185 a ha
  rw [dist_eq_norm, hsum, h_step_24555, ← Finset.sum_sub_distrib]
  calc ‖∑ a ∈ R₀, (g (s, τ a) - g (s₀, a))‖ ≤ ∑ a ∈ R₀, ‖g (s, τ a) - g (s₀, a)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _a ∈ R₀, η / (n + 1) := Finset.sum_le_sum h_step_12338
    _ = n * (η / (n + 1)) := by
        rw [Finset.sum_const, hR₀, poly_eq_of_mvpoly_complex_lem_3 hF h_step_46074, nsmul_eq_mul]
    _ < η := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith

private def mvpolyRingHomComplexDef_2 (D : MvPolynomial (Fin d) ℂ) :
    MvPolynomial (Fin d) ℂ →+* ({s : Fin d → ℂ // eval s D ≠ 0} → ℂ) :=
  RingHom.pi fun s => MvPolynomial.eval s.1

private theorem mvpoly_eval_eq_of_poly_lem_2 {D : MvPolynomial (Fin d) ℂ}
    (P : Polynomial (MvPolynomial (Fin d) ℂ)) (x : {s : Fin d → ℂ // eval s D ≠ 0} → ℂ)
    (s : {s : Fin d → ℂ // eval s D ≠ 0}) :
    P.eval₂ (mvpolyRingHomComplexDef_2 D) x s = (P.map (MvPolynomial.eval s.1)).eval (x s) := by
  rw [Polynomial.eval_map]
  change Pi.evalRingHom (fun _ => ℂ) s (P.eval₂ (mvpolyRingHomComplexDef_2 D) x) = _
  rw [Polynomial.hom_eval₂]
  have h : (Pi.evalRingHom (fun _ => ℂ) s).comp (mvpolyRingHomComplexDef_2 D) = MvPolynomial.eval s.1 :=
    RingHom.ext fun _ => rfl
  rw [h]
  rfl

private theorem mvpoly_poly_ne_zero_of_ring_hom_lem {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (hF : F.Monic)
    (hsep : ∀ s : Fin d → ℂ, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    {Q : Polynomial (Polynomial (MvPolynomial (Fin d) ℂ))} {v : (Fin d → ℂ) × ℂ → ℂ}
    (hQ : Q.Monic)
    (aux_sym_5102 : ∀ p : (Fin d → ℂ) × ℂ, eval p.1 D ≠ 0 → auxDef_8561 F p.1 p.2 = 0 →
      (Q.map (Polynomial.eval₂RingHom (MvPolynomial.eval p.1) p.2)).eval (v p) = 0)
    (k : ℕ) : ∃ P : Polynomial (MvPolynomial (Fin d) ℂ), P.Monic ∧
      ∀ s : Fin d → ℂ, eval s D ≠ 0 →
        (P.map (MvPolynomial.eval s)).eval (mvpolyPolyComplexDef_30 F v k s) = 0 := by
  let U := {s : Fin d → ℂ // eval s D ≠ 0}
  let _ : Algebra (MvPolynomial (Fin d) ℂ) (U → ℂ) := (mvpolyRingHomComplexDef_2 D).toAlgebra
  have halg : algebraMap (MvPolynomial (Fin d) ℂ) (U → ℂ) = mvpolyRingHomComplexDef_2 D := rfl
  let σ : ∀ s : U, Fin F.natDegree ≃ mvpolyPolyComplexDef_23 F s.1 := fun s =>
    (Finset.equivFinOfCardEq (poly_eq_of_mvpoly_complex_lem_3 hF (hsep s.1 s.2))).symm
  let Y : Fin F.natDegree → U → ℂ := fun i s => (σ s i : ℂ)
  let W : Fin F.natDegree → U → ℂ := fun i s => v (s.1, Y i s)
  have h_step_36559 : ∀ i s, auxDef_8561 F s.1 (Y i s) = 0 := fun i s =>
    (iff_of_mvpoly_poly_lem_3 hF _ _).1 (σ s i).2
  have hY : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (Y i) := fun i =>
    ⟨F, hF, funext fun s => by
      rw [halg, mvpoly_eval_eq_of_poly_lem_2]
      exact h_step_36559 i s⟩
  have hW : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (W i) := by
    intro i
    let S := integralClosure (MvPolynomial (Fin d) ℂ) (U → ℂ)
    let φ : Polynomial (MvPolynomial (Fin d) ℂ) →+* S :=
      (Polynomial.aeval (⟨Y i, (mem_integralClosure_iff _ _).2 (hY i)⟩ : S)).toRingHom
    refine isIntegral_trans (A := S) _ ⟨Q.map φ, hQ.map φ, funext fun s => ?_⟩
    rw [Polynomial.eval₂_map]
    change Pi.evalRingHom (fun _ => ℂ) s (Q.eval₂ ((algebraMap S (U → ℂ)).comp φ) (W i)) = 0
    rw [Polynomial.hom_eval₂]
    have hφ : (Pi.evalRingHom (fun _ : U => ℂ) s).comp ((algebraMap S (U → ℂ)).comp φ) =
        Polynomial.eval₂RingHom (MvPolynomial.eval s.1) (Y i s) := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.comp_apply, φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          Polynomial.aeval_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rfl
      · simp [φ]
    rw [hφ]
    have h := aux_sym_5102 (s.1, Y i s) s.2 (h_step_36559 i s)
    rwa [Polynomial.eval_map] at h
  have hE : (fun s : U => mvpolyPolyComplexDef_30 F v k s.1) = ∑ i, W i * Y i ^ k := by
    funext s
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]
    rw [mvpolyPolyComplexDef_30, ← Finset.sum_coe_sort (mvpolyPolyComplexDef_23 F s.1)]
    exact ((σ s).sum_comp (fun r : mvpolyPolyComplexDef_23 F s.1 => v (s.1, r) * (r : ℂ) ^ k)).symm
  have h_step_685 : IsIntegral (MvPolynomial (Fin d) ℂ) (fun s : U => mvpolyPolyComplexDef_30 F v k s.1) := by
    rw [hE, ← mem_integralClosure_iff]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _
      ((mem_integralClosure_iff _ _).2 (hW i))
      (Subalgebra.pow_mem _ ((mem_integralClosure_iff _ _).2 (hY i)) k)
  obtain ⟨P, h_step_1237, hP⟩ := h_step_685
  refine ⟨P, h_step_1237, fun s hs => ?_⟩
  have h := congrFun hP ⟨s, hs⟩
  rw [halg, mvpoly_eval_eq_of_poly_lem_2] at h
  exact h

private theorem aux_sym_7186 {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    (hirr : Irreducible F) :
    ∃ (H K : Polynomial (MvPolynomial (Fin d) ℂ)) (B : MvPolynomial (Fin d) ℂ), B ≠ 0 ∧
      H * Polynomial.derivative F + K * F = Polynomial.C B := by
  let L := FractionRing (MvPolynomial (Fin d) ℂ)
  have h_step_5440 : Irreducible (F.map (algebraMap (MvPolynomial (Fin d) ℂ) L)) :=
    (hF.irreducible_iff_irreducible_map_fraction_map).1 hirr
  obtain ⟨a, b, hab⟩ := h_step_5440.separable
  obtain ⟨α, hα, ha⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) a
  obtain ⟨β, hβ, hb⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) b
  refine ⟨Polynomial.C α *
      IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) b,
    Polynomial.C β *
      IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) a, α * β,
    mul_ne_zero (nonZeroDivisors.ne_zero hα) (nonZeroDivisors.ne_zero hβ), ?_⟩
  apply Polynomial.map_injective (algebraMap (MvPolynomial (Fin d) ℂ) L)
    (IsFractionRing.injective (MvPolynomial (Fin d) ℂ) L)
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at ha hb
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb,
    ← Polynomial.derivative_map, map_mul]
  linear_combination (Polynomial.C (algebraMap _ L α) * Polynomial.C (algebraMap _ L β)) * hab

private def polyCoeffSumDef_3 (F : Polynomial (MvPolynomial (Fin d) ℂ)) (k : ℕ) :
    Polynomial (MvPolynomial (Fin d) ℂ) :=
  ∑ j ∈ range (F.natDegree + 1),
    if k < j then Polynomial.C (F.coeff j) * Polynomial.X ^ (j - 1 - k) else 0

private theorem eq_of_mvpoly_poly_lem_62 (P R : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : auxDef_8561 (P * R) s y = auxDef_8561 P s y * auxDef_8561 R s y := by
  simp [auxDef_8561]

private theorem eq_of_mvpoly_poly_lem_17 (P R : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : auxDef_8561 (P + R) s y = auxDef_8561 P s y + auxDef_8561 R s y := by
  simp [auxDef_8561]

private theorem poly_eval_eq_of_mvpoly_lem_2 (c : MvPolynomial (Fin d) ℂ) (s : Fin d → ℂ) (y : ℂ) :
    auxDef_8561 (Polynomial.C c) s y = eval s c := by
  simp [auxDef_8561]

private theorem sum_eq_of_mvpoly_poly_lem_2 (t : Finset ℕ) (P : ℕ → Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) : auxDef_8561 (∑ k ∈ t, P k) s y = ∑ k ∈ t, auxDef_8561 (P k) s y := by
  simp only [auxDef_8561, Polynomial.eval_map, Polynomial.eval₂_finsetSum]

private theorem poly_coeff_lt_of_mvpoly_lem_2 (F : Polynomial (MvPolynomial (Fin d) ℂ)) (k : ℕ)
    (s : Fin d → ℂ) (y : ℂ) : auxDef_8561 (polyCoeffSumDef_3 F k) s y =
      ∑ j ∈ range (F.natDegree + 1),
        if k < j then eval s (F.coeff j) * y ^ (j - 1 - k) else 0 := by
  rw [polyCoeffSumDef_3, sum_eq_of_mvpoly_poly_lem_2]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [eq_of_mvpoly_poly_lem_62, poly_eval_eq_of_mvpoly_lem_2]
    simp [auxDef_8561]
  · simp [auxDef_8561]

private theorem poly_sum_mem_of_mvpoly_lem {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    (hF : F.Monic) {s : Fin d → ℂ} (v : (Fin d → ℂ) × ℂ → ℂ) {y : ℂ}
    (hy : y ∈ mvpolyPolyComplexDef_23 F s) :
    ∑ k ∈ range F.natDegree, mvpolyPolyComplexDef_30 F v k s * auxDef_8561 (polyCoeffSumDef_3 F k) s y =
      v (s, y) * auxDef_8561 (Polynomial.derivative F) s y := by
  set n := F.natDegree
  let cross : ℂ → ℂ := fun r => ∑ j ∈ range (n + 1),
    eval s (F.coeff j) * ∑ i ∈ range j, r ^ i * y ^ (j - 1 - i)
  have h_step_9400 : ∀ r, ∑ k ∈ range n, r ^ k * auxDef_8561 (polyCoeffSumDef_3 F k) s y = cross r := by
    intro r
    simp_rw [poly_coeff_lt_of_mvpoly_lem_2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h_step_44008 : (range n).filter (· < j) = range j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter, h_step_44008, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hmul : ∀ r, cross r * (r - y) = auxDef_8561 F s r - auxDef_8561 F s y := by
    intro r
    rw [poly_coeff_of_mvpoly_lem_17, poly_coeff_of_mvpoly_lem_17, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, Commute.geom_sum₂_mul (Commute.all r y), mul_sub]
  have aux_sym_6294 : cross y = auxDef_8561 (Polynomial.derivative F) s y := by
    rw [auxDef_8561, ← Polynomial.derivative_map,
      Polynomial.derivative_eval, Polynomial.sum_over_range' _ (fun _ => by simp) (n + 1)
        (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [geom_sum₂_self, Polynomial.coeff_map]
    ring
  have aux_sym_6647 : ∀ r ∈ mvpolyPolyComplexDef_23 F s, r ≠ y → cross r = 0 := by
    intro r hr aux_sym_8036
    have h := hmul r
    rw [(iff_of_mvpoly_poly_lem_3 hF s r).1 hr, (iff_of_mvpoly_poly_lem_3 hF s y).1 hy, sub_zero] at h
    exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 aux_sym_8036)
  calc ∑ k ∈ range n, mvpolyPolyComplexDef_30 F v k s * auxDef_8561 (polyCoeffSumDef_3 F k) s y
      = ∑ r ∈ mvpolyPolyComplexDef_23 F s, v (s, r) *
          ∑ k ∈ range n, r ^ k * auxDef_8561 (polyCoeffSumDef_3 F k) s y := by
        simp_rw [mvpolyPolyComplexDef_30, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ r ∈ mvpolyPolyComplexDef_23 F s, v (s, r) * cross r := by simp_rw [h_step_9400]
    _ = v (s, y) * cross y := Finset.sum_eq_single_of_mem y hy fun r hr aux_sym_8036 => by
        rw [aux_sym_6647 r hr aux_sym_8036, mul_zero]
    _ = v (s, y) * auxDef_8561 (Polynomial.derivative F) s y := by rw [aux_sym_6294]

theorem aux_lem_9564 : auxDef_13903 := by
  intro hbase d F D hF hirr hD hsep Q v hQ aux_sym_5102 aux_sym_6589
  obtain ⟨H, K, B, hB, hHK⟩ := aux_sym_7186 hF hirr
  have hc : ∀ k, ∃ c : MvPolynomial (Fin d) ℂ,
      ∀ s : Fin d → ℂ, eval s D ≠ 0 → mvpolyPolyComplexDef_30 F v k s = eval s c := by
    intro k
    obtain ⟨P, hP, h_step_13496⟩ := mvpoly_poly_ne_zero_of_ring_hom_lem hF hsep hQ aux_sym_5102 k
    exact hbase d D P (mvpolyPolyComplexDef_30 F v k) hD hP h_step_13496 (complex_continuous_ne_zero_of_mvpoly_lem hF hsep aux_sym_6589 k)
  choose c hc using hc
  refine ⟨B, H * ∑ k ∈ range F.natDegree, Polynomial.C (c k) * polyCoeffSumDef_3 F k, hB, ?_⟩
  rintro ⟨s, y⟩ hs hy
  dsimp only at hs hy ⊢
  have key := poly_sum_mem_of_mvpoly_lem hF v ((iff_of_mvpoly_poly_lem_3 hF s y).2 hy)
  have h1 := congrArg (fun P => auxDef_8561 P s y) hHK
  simp only [eq_of_mvpoly_poly_lem_17, eq_of_mvpoly_poly_lem_62, poly_eval_eq_of_mvpoly_lem_2, hy, mul_zero, add_zero] at h1
  rw [← h1, eq_of_mvpoly_poly_lem_62, sum_eq_of_mvpoly_poly_lem_2, mul_assoc, mul_comm (auxDef_8561 _ s y) (v (s, y)), ← key]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eq_of_mvpoly_poly_lem_62, poly_eval_eq_of_mvpoly_lem_2, hc k s hs]

end aux_sym_5167.aux_sym_6953

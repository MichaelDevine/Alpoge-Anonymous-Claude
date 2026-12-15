module
public import Proofs.AbelianHeights.LogCotangentDiscrLogAbs
public import Proofs.ArtinGalois.WittSubspaceNs1082ArtinGaloisMvpoly
public import Proofs.WittSubspace.WittSubspaceNs1082PointPolynomialRingsEq
public import Proofs.WittSubspace.WittSubspaceNs1082FinPlaceStruct6

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace WittSubspaceNs1082
open NumberField Module MvPolynomial Arithmetic2.V MatrixLinearNs2124

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}
  {K : Type} [Field K] [Algebra k K]

def MvpolyPolyStruct346 (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) {ι' : Type} (τ : ι' → MvPolynomial (Fin (r + 1)) k) :
    ∀ (F : Type) [Field F] [NumberField F], CoreArithmeticNs62 K F → ℝ → Prop :=
  fun F _ _ z t => ∃ T : Finset (FinitePlace F), (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
    t = ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))))

private theorem log_le_lem_562 {x c : ℝ} (hx : 0 ≤ x) (hxc : x ≤ c) (hc : 1 ≤ c) :
    0 ≤ -Real.log x + Real.log c := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    linarith [Real.log_nonneg hc]
  · linarith [Real.log_le_log h hxc]

private theorem log_le_lem_128 {ν ν' c : ℝ} (hν : 0 ≤ ν) (hνν' : ν ≤ ν') (h : ν' ≤ c * ν) (hc : 1 ≤ c) :
    -Real.log ν ≤ -Real.log ν' + Real.log c := by
  rcases hν.eq_or_lt with h0 | hpos
  · rw [← h0] at h hνν' ⊢
    have : ν' = 0 := le_antisymm (by simpa using h) hνν'
    rw [this, Real.log_zero]
    linarith [Real.log_nonneg hc]
  · have h_lt_hyp_466 : 0 < ν' := hpos.trans_le hνν'
    have := Real.log_le_log h_lt_hyp_466 h
    rw [Real.log_mul (by linarith) hpos.ne'] at this
    linarith

private theorem log_le_lem_388 {ν h_step_hyp_47976 h_step_hyp_16804 c : ℝ} (hν : 0 ≤ ν) (hf : ν ≤ h_step_hyp_47976) (hg : ν ≤ h_step_hyp_16804)
    (hfg : h_step_hyp_47976 * h_step_hyp_16804 ≤ c * ν) (hfc : h_step_hyp_47976 ≤ c) (matrix_linear_mem_lem_2216 : h_step_hyp_16804 ≤ c) (hc : 1 ≤ c) :
    -Real.log ν ≤ -Real.log h_step_hyp_47976 + -Real.log h_step_hyp_16804 + Real.log c := by
  rcases hν.eq_or_lt with h0 | hpos
  · rw [← h0] at hf hg hfg ⊢
    have h_deriv_hyp_28 : h_step_hyp_47976 * h_step_hyp_16804 = 0 := le_antisymm (by simpa using hfg) (mul_nonneg hf hg)
    rw [Real.log_zero]
    rcases mul_eq_zero.1 h_deriv_hyp_28 with h | h
    · rw [h, Real.log_zero]
      linarith [log_le_lem_562 hg matrix_linear_mem_lem_2216 hc]
    · rw [h, Real.log_zero]
      linarith [log_le_lem_562 hf hfc hc]
  · have h1 := Real.log_le_log (mul_pos (hpos.trans_le hf) (hpos.trans_le hg)) hfg
    rw [Real.log_mul (hpos.trans_le hf).ne' (hpos.trans_le hg).ne', Real.log_mul (by linarith) hpos.ne'] at h1
    linarith

private theorem witt_subspace_eq_lem_42 {ι' : Type} [Finite ι'] (h : Option ι' → ℝ) (h0 : ∀ o, 0 ≤ h o) :
    ⨆ o, h o = max (h none) (⨆ i, h (some i)) := by
  apply le_antisymm
  · refine ciSup_le fun o => ?_
    cases o with
    | none => exact le_max_left _ _
    | some i => exact (le_ciSup (f := fun i => h (some i)) (Set.finite_range _).bddAbove i).trans (le_max_right _ _)
  · exact max_le (le_ciSup (Set.finite_range h).bddAbove none)
      (Real.iSup_le (fun i => le_ciSup (Set.finite_range h).bddAbove (some i)) (Real.iSup_nonneg fun o => h0 o))

theorem FinPlaceCoeffMvpolyStruct [NumberField k] (S : Finset (MvPolynomial (Fin (r + 1)) k)) :
    ∃ R : ℕ, 0 < R ∧ ∀ (F : Type) [Field F] [NumberField F] (χ : k →+* F) (w : FinitePlace F),
      ∀ p ∈ S, ∀ m, w ((R : F) * χ (p.coeff m)) ≤ 1 := by
  classical
  obtain ⟨R, hR, h⟩ := FinPlaceStruct6 (S.biUnion fun p => p.support.image p.coeff)
  refine ⟨R, hR, fun F _ _ χ w p hp m => ?_⟩
  by_cases hm : m ∈ p.support
  · exact h F χ w _ (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2 ⟨m, hm, rfl⟩⟩)
  · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero, mul_zero, map_zero]
    exact zero_le_one

private theorem sum_le_of_mvpoly_poly_lem_40 {F : Type} [Field F] [NumberField F] {z : CoreArithmeticNs62 K F}
    (hk : ∀ c : k, algebraMap k K c ∈ z.A) {y : Fin (r + 1) → K} (hy : ∀ l, y l ∈ z.A) (w : FinitePlace F)
    (R : ℕ) {ι' : Type} [Fintype ι'] (a τ : ι' → MvPolynomial (Fin (r + 1)) k)
    (ha : ∀ i m, w ((R : F) * polynomialRingsDef_1218 z hk ((a i).coeff m)) ≤ 1) (hw : ∀ l, w (z.val (y l)) ≤ 1) :
    w (R : F) * w (∑ i, z.val (aeval y (a i)) * z.val (aeval y (τ i))) ≤ ⨆ i, w (z.val (aeval y (τ i))) := by
  rw [← map_mul, Finset.mul_sum]
  refine WittSubspaceNs418.sum_le_of_fin_place_lem_8 w _ _ (Real.iSup_nonneg fun i => apply_nonneg w _) fun i _ => ?_
  rw [← mul_assoc, map_mul, map_mul]
  have h1 := witt_subspace_le_of_mvpoly_poly_lem_68 hk hy w R (a i) (ha i) hw
  have h2 : w (z.val (aeval y (τ i))) ≤ ⨆ i, w (z.val (aeval y (τ i))) :=
    le_ciSup (f := fun i => w (z.val (aeval y (τ i)))) (Set.finite_range _).bddAbove i
  calc w (R : F) * w (z.val (aeval y (a i))) * w (z.val (aeval y (τ i)))
      ≤ 1 * w (z.val (aeval y (τ i))) := mul_le_mul_of_nonneg_right h1 (apply_nonneg w _)
    _ ≤ _ := by rw [one_mul]; exact h2

private theorem witt_subspace_eq_of_mvpoly_poly_lem_492 {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 K F) (y : Fin (r + 1) → K)
    (w : FinitePlace F) {ι' : Type} [Finite ι'] (f : MvPolynomial (Fin (r + 1)) k)
    (τ : ι' → MvPolynomial (Fin (r + 1)) k) :
    ⨆ q : Option ι', w (z.val (aeval y (q.elim f τ))) =
      max (w (z.val (aeval y f))) (⨆ i, w (z.val (aeval y (τ i)))) :=
  witt_subspace_eq_lem_42 (fun q => w (z.val (aeval y (q.elim f τ)))) fun _ => apply_nonneg w _

private theorem witt_subspace_le_lem_1120 {A B n c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hn : 0 ≤ n) (h_step_hyp_34548 : A ≤ c)
    (hBc : B ≤ c) (hnc : n ≤ c) (hAB : A * B ≤ c * n) : max A n * max B n ≤ c * n := by
  rcases le_total A n with h | h <;> rcases le_total B n with h' | h'
  · rw [max_eq_right h, max_eq_right h']
    nlinarith
  · rw [max_eq_right h, max_eq_left h']
    nlinarith
  · rw [max_eq_left h, max_eq_right h']
    nlinarith
  · rw [max_eq_left h, max_eq_left h']
    exact hAB

private theorem witt_subspace_eq_lem_2728 (D₁ D₂ : Derivation k K K) {A B : K} (hB : B ≠ 0) :
    D₁ A * D₂ B - D₂ A * D₁ B = B * (D₁ (A / B) * D₂ B - D₂ (A / B) * D₁ B) := by
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

private theorem inf_place_sum_le_lem {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (x y : F) :
    w (x - y) ≤ max (w x) (w y) := by
  rw [sub_eq_add_neg]
  exact (FinitePlace.add_le w x (-y)).trans (by rw [map_neg_eq_map])

private theorem matrix_linear_eq_of_prime_lem_60 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {U : F} (hU : w U < 1) :
    w (1 + U) = 1 := by
  apply le_antisymm
  · exact (FinitePlace.add_le w 1 U).trans (by rw [map_one]; exact max_le le_rfl hU.le)
  · have h := FinitePlace.add_le w (1 + U) (-U)
    rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h
    rcases le_max_iff.1 h with h' | h'
    · exact h'
    · exact absurd h' (not_le.2 hU)

private theorem log_le_lem_178 {ν m a G c : ℝ} (hν : 0 ≤ ν) (ha0 : 0 ≤ a) (hG : 0 ≤ G)
    (ha : a ≤ c * ν) (hm : m ≤ a * (G * c)) (hc : 1 ≤ c) :
    -Real.log ν ≤ -Real.log (max m ν) + Real.log (max 1 G) + 2 * Real.log c := by
  have hc0 : 0 ≤ c := by linarith
  have hC : 1 ≤ c ^ 2 * max 1 G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (le_max_left _ _)
  have h := log_le_lem_128 hν (le_max_right m ν) (c := c ^ 2 * max 1 G) ?_ hC
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
    push_cast at h
    linarith
  · refine max_le ?_ (by nlinarith)
    calc m ≤ a * (G * c) := hm
      _ ≤ (c * ν) * (max 1 G * c) :=
        mul_le_mul ha (mul_le_mul_of_nonneg_right (le_max_right 1 G) hc0) (by positivity) (by positivity)
      _ = c ^ 2 * max 1 G * ν := by ring

private theorem log_sum_mem_of_fin_place_lem {F B : Type} [Field F] [NumberField F] (j : Option B → F)
    (u : Option B → Unit → F) (hj : j none = 1) (hu : ∀ i, u none i = 1) (T : Finset (FinitePlace F))
    (IsCoreArithmeticExistsPred526 : FinitePlace F → Option B) (prop_fld_1984 : ∀ w ∉ T, IsCoreArithmeticExistsPred526 w = none) (h_step_hyp_59480 : ∀ w ∈ T, ∀ i, w (u (IsCoreArithmeticExistsPred526 w) i) = 1) :
    infPlaceFinPlaceDef_4 j u (fun _ => none) IsCoreArithmeticExistsPred526 = ∑ w ∈ T, Real.log (w (j (IsCoreArithmeticExistsPred526 w))) := by
  classical
  unfold infPlaceFinPlaceDef_4
  have h1 : ∑ v : InfinitePlace F, v.mult * Real.log (v (j none)) = 0 := by simp [hj]
  rw [h1, zero_add, finsum_eq_sum_of_support_subset (s := T)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have : ¬ ∃ i, w (u (IsCoreArithmeticExistsPred526 w) i) ≠ 1 := by
      push_neg
      exact h_step_hyp_59480 w hw
    rw [if_neg this, sub_zero]
  · intro w hw
    by_contra h_mem_hyp_3222
    apply hw
    simp [prop_fld_1984 w h_mem_hyp_3222, hj, hu]

theorem witt_subspace_prop_of_mvpoly_poly_lem_338 [NumberField k] (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) {ι' : Type} [Finite ι']
    (τ : ι' → MvPolynomial (Fin (r + 1)) k) (hτ : Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) = ⊤) :
    ω.ConvexMeasurePermNs ξ (MvpolyPolyStruct346 ξ b τ) := by
  classical
  have := Fintype.ofFinite ι'
  obtain ⟨a, ha⟩ := mvpoly_poly_sum_eq_lem_2 τ
    (show (1 : MvPolynomial (Fin (r + 1)) k) ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) from hτ ▸ Submodule.mem_top)
  obtain ⟨R, hR, h_le_hyp_12520⟩ := FinPlaceCoeffMvpolyStruct (r := r) (Finset.univ.image a)
  refine PolynomialRingsNs1216.ConvexMeasurePermNs.core_arithmetic_le_lem_78 0 (Finset.univ.image fun l => ξ l / ξ b) fun d =>
    ⟨d * Real.log R, fun F _ _ hd z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hy : ∀ l, ξ l / ξ b ∈ z.A := fun l => hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  have h_step_hyp_14294 : ∀ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i)))) ≤
      -Real.log (w (R : F)) := by
    intro w hw
    have h_step_hyp_14068 : 0 < w (R : F) := FinitePlace.pos_iff.2 (by exact_mod_cast hR.ne')
    have h1 := sum_le_of_mvpoly_poly_lem_40 hk hy w R a τ
      (fun i m => h_le_hyp_12520 F (polynomialRingsDef_1218 z hk) w (a i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) m) (hT w hw)
    rw [← sum_eq_of_mvpoly_poly_lem_10 hk hy, ← ha, map_one, tensor_liouville_eq_zero_lem_2, map_one, mul_one] at h1
    linarith [Real.log_le_log h_step_hyp_14068 h1]
  have hsum := finrank_log_le_of_fin_place_lem_4 R hR T
  have hL := PolynomialRingsNs1216.discr_log_abs_le_lem_26 F
  have h_step_hyp_37910 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  rw [ht]
  calc ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))))
      ≤ ∑ w ∈ T, -Real.log (w (R : F)) := Finset.sum_le_sum h_step_hyp_14294
    _ ≤ finrank ℚ F * Real.log R := hsum
    _ ≤ 0 * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 (fun l => z.val (ξ l)) + d * Real.log R * (1 + Real.log |(discr F : ℝ)|) := by
      rw [hd, zero_mul, zero_add]
      nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) h_step_hyp_37910]

theorem witt_subspace_prop_of_mvpoly_poly_lem_192 [NumberField k] (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) {ι' : Type} [Finite ι']
    (τ : ι' → MvPolynomial (Fin (r + 1)) k) (f g : MvPolynomial (Fin (r + 1)) k)
    (hfg : f * g ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K))
    (hf : ω.ConvexMeasurePermNs ξ (MvpolyPolyStruct346 ξ b fun q : Option ι' => q.elim f τ))
    (hg : ω.ConvexMeasurePermNs ξ (MvpolyPolyStruct346 ξ b fun q : Option ι' => q.elim g τ)) :
    ω.ConvexMeasurePermNs ξ (MvpolyPolyStruct346 ξ b τ) := by
  classical
  have := Fintype.ofFinite ι'
  obtain ⟨a, ha⟩ := mvpoly_poly_sum_eq_lem_2 τ hfg
  obtain ⟨R, hR, h_le_hyp_12520⟩ := FinPlaceCoeffMvpolyStruct (r := r) (Finset.univ.image a ∪ Finset.univ.image τ ∪ {f, g})
  refine (hf.add hg).mono (Finset.univ.image fun l => ξ l / ξ b) 0 fun d =>
    ⟨d * Real.log R, fun F _ _ hd z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hy : ∀ l, ξ l / ξ b ∈ z.A := fun l => hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  refine ⟨(∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim f τ))))) +
      ∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim g τ)))),
    ⟨_, _, ⟨T, hT, rfl⟩, ⟨T, hT, rfl⟩, le_rfl⟩, ?_⟩
  have h_step_hyp_14294 : ∀ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i)))) ≤
      -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim f τ)))) +
      -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim g τ)))) +
      -Real.log (w (R : F)) := by
    intro w hw
    have h_step_hyp_14068 : 0 < w (R : F) := FinitePlace.pos_iff.2 (by exact_mod_cast hR.ne')
    have hc : 1 ≤ (w (R : F))⁻¹ := (one_le_inv₀ h_step_hyp_14068).2 (mvpoly_poly_fin_place_le_lem w R)
    have hle : ∀ p ∈ Finset.univ.image a ∪ Finset.univ.image τ ∪ {f, g},
        w (z.val (aeval (fun l => ξ l / ξ b) p)) ≤ (w (R : F))⁻¹ := fun p hp => by
      rw [← one_div, le_div_iff₀' h_step_hyp_14068]
      exact witt_subspace_le_of_mvpoly_poly_lem_68 hk hy w R p (h_le_hyp_12520 F (polynomialRingsDef_1218 z hk) w p hp) (hT w hw)
    have h_lt_hyp_468 : 0 ≤ ⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))) :=
      Real.iSup_nonneg fun i => apply_nonneg w _
    have h_val_hyp_252 : ⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))) ≤ (w (R : F))⁻¹ :=
      Real.iSup_le (fun i => hle _ (by simp)) (inv_nonneg.2 h_step_hyp_14068.le)
    have hfg' : w (z.val (aeval (fun l => ξ l / ξ b) f)) * w (z.val (aeval (fun l => ξ l / ξ b) g)) ≤
        (w (R : F))⁻¹ * ⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))) := by
      have h1 := sum_le_of_mvpoly_poly_lem_40 hk hy w R a τ
        (fun i m => h_le_hyp_12520 F (polynomialRingsDef_1218 z hk) w (a i) (by simp) m) (hT w hw)
      rw [← sum_eq_of_mvpoly_poly_lem_10 hk hy, ← ha, map_mul, artin_galois_mem_lem_24 z (artin_galois_mem_of_mvpoly_poly_lem_90 hk hy f) (artin_galois_mem_of_mvpoly_poly_lem_90 hk hy g), map_mul] at h1
      rw [inv_mul_eq_div, le_div_iff₀' h_step_hyp_14068]
      exact h1
    rw [witt_subspace_eq_of_mvpoly_poly_lem_492 z _ w f τ, witt_subspace_eq_of_mvpoly_poly_lem_492 z _ w g τ]
    have := log_le_lem_388 h_lt_hyp_468 (le_max_right _ _) (le_max_right _ _)
      (witt_subspace_le_lem_1120 (apply_nonneg w _) (apply_nonneg w _) h_lt_hyp_468 (hle f (by simp)) (hle g (by simp)) h_val_hyp_252 hfg')
      (max_le (hle f (by simp)) h_val_hyp_252) (max_le (hle g (by simp)) h_val_hyp_252) hc
    rwa [Real.log_inv] at this
  have hsum := finrank_log_le_of_fin_place_lem_4 R hR T
  have hL := PolynomialRingsNs1216.discr_log_abs_le_lem_26 F
  have h_step_hyp_37910 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  have h2 := Finset.sum_le_sum h_step_hyp_14294
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
  rw [ht, hd] at *
  nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) h_step_hyp_37910]

theorem witt_subspace_prop_of_mvpoly_poly_lem_70 [NumberField k] (hρ : Homogeneous2 ρ) {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (Φ : ω.SchemesCurvesNs168 o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) (h_mem_hyp_2296 : ξ b ≠ 0)
    {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l)) (h_le_hyp_1704 : ArtinGaloisStruct418) {ι' : Type}
    [Finite ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k) {s₁ s₂ : MvPolynomial (Fin (r + 1)) k}
    (h₁ : s₁ ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K)) (h₂ : s₂ ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K)) (i j : Fin Φ.n)
    (hM : (∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂) ∉ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K))
    (hs : ω.ConvexMeasurePermNs ξ (MvpolyPolyStruct346 ξ b fun q : Option ι' => q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ)) :
    ω.ConvexMeasurePermNs ξ (MvpolyPolyStruct346 ξ b τ) := by
  classical
  have := Fintype.ofFinite ι'
  have hchain : ∀ (c : Fin Φ.n) (s : MvPolynomial (Fin (r + 1)) k),
      aeval (fun l => ξ l / ξ b) (∑ l, d c l * pderiv l s) = Φ.D c (aeval (fun l => ξ l / ξ b) s) := by
    intro c s
    rw [MatrixLinearNs1930.mvpoly_poly_eq_lem_6 (Φ.D c) (fun l => ξ l / ξ b) s, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show _ = _ • Φ.D c (ξ l / ξ b)
    rw [hd c l, map_mul, smul_eq_mul, mul_comm]
  have det_exists_lem_30 : RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) ≤ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) := le_sup_right
  have h_step_hyp_61512 : aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) = Φ.D i (aeval (fun l => ξ l / ξ b) s₁) * Φ.D j (aeval (fun l => ξ l / ξ b) s₂) -
      Φ.D j (aeval (fun l => ξ l / ξ b) s₁) * Φ.D i (aeval (fun l => ξ l / ξ b) s₂) := by
    simp only [map_sub, map_mul, hchain]
  have h_eq_hyp_6080 : aeval (fun l => ξ l / ξ b) s₁ ≠ 0 := fun h0 => hM (det_exists_lem_30 (by rw [RingHom.mem_ker, h_step_hyp_61512, h0]; simp))
  have h_eq_hyp_9002 : aeval (fun l => ξ l / ξ b) s₂ ≠ 0 := fun h0 => hM (det_exists_lem_30 (by rw [RingHom.mem_ker, h_step_hyp_61512, h0]; simp))
  obtain ⟨fn, matrix_eq_lem_224⟩ : ∃ fn : Fin 2 × Fin 2 × Fin 2 → K, ∀ e p c, fn (e, p, c) = (if p = 0 then 0 else 1) +
      (if e = 0 then aeval (fun l => ξ l / ξ b) s₁ / aeval (fun l => ξ l / ξ b) s₂ else aeval (fun l => ξ l / ξ b) s₂ / aeval (fun l => ξ l / ξ b) s₁) :=
    ⟨fun β => (if β.2.1 = 0 then 0 else 1) +
      (if β.1 = 0 then aeval (fun l => ξ l / ξ b) s₁ / aeval (fun l => ξ l / ξ b) s₂ else aeval (fun l => ξ l / ξ b) s₂ / aeval (fun l => ξ l / ξ b) s₁), fun _ _ _ => rfl⟩
  obtain ⟨idx, hidx⟩ : ∃ idx : Fin 2 × Fin 2 × Fin 2 → Fin Φ.n, ∀ e p c, idx (e, p, c) = if c = 0 then i else j :=
    ⟨fun β => if β.2.2 = 0 then i else j, fun _ _ _ => rfl⟩
  have h_eq_hyp_8310 := h_le_hyp_1704 k r ι ρ hρ ω K o ξ Φ {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0} (fun β => fn β.1) (fun β => idx β.1) (fun β => β.2)
  obtain ⟨a₁, ha₁⟩ := mvpoly_poly_sum_eq_lem_2 τ h₁
  obtain ⟨a₂, ha₂⟩ := mvpoly_poly_sum_eq_lem_2 τ h₂
  obtain ⟨R, hR, h_le_hyp_12520⟩ := FinPlaceCoeffMvpolyStruct (r := r) (Finset.univ.image a₁ ∪ Finset.univ.image a₂ ∪
    Finset.univ.image τ ∪ {∑ l, d i l * pderiv l s₁, ∑ l, d j l * pderiv l s₁, ∑ l, d i l * pderiv l s₂,
      ∑ l, d j l * pderiv l s₂})
  refine (hs.add h_eq_hyp_8310).mono (Finset.univ.image (fun l => ξ l / ξ b) ∪ (Finset.univ.image fn ∪
    (Finset.univ.image (fun β => Φ.D (idx β) (fn β)) ∪ Finset.univ.image (fun β => Φ.D (idx β) (fn β) / fn β)))) 0
    fun mvpoly_poly_det_exists_lem_2 => ⟨2 * mvpoly_poly_det_exists_lem_2 * Real.log R, fun F _ _ h_diff_on_diff_hyp_6 z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hy : ∀ l, ξ l / ξ b ∈ z.A := fun l => hz _ (by simp)
  have h_mem_hyp_2920 : ∀ β, fn β ∈ z.A := fun β => hz _ (by simp)
  have hDA : ∀ β, Φ.D (idx β) (fn β) ∈ z.A := fun β => hz _ (by simp)
  have h_step_hyp_52444 : ∀ β, Φ.D (idx β) (fn β) / fn β ∈ z.A := fun β => hz _ (by simp)
  obtain ⟨combinatoricsGraphDef_306, h_step_hyp_38906⟩ : ∃ combinatoricsGraphDef_306 : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0} → F,
      combinatoricsGraphDef_306 = fun β => β.elim 1 fun β => z.val (Φ.D (idx β.1) (fn β.1) / fn β.1) := ⟨_, rfl⟩
  obtain ⟨sumDef_606, h_step_hyp_24928⟩ : ∃ sumDef_606 : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0} → Unit → F,
      sumDef_606 = fun β _ => β.elim 1 fun β => z.val (fn β.1) := ⟨_, rfl⟩
  have h_step_hyp_14294 : ∀ w ∈ T, ∃ β : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, (∀ i', w (sumDef_606 β i') = 1) ∧
      -Real.log (⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q)))) ≤
        -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ)))) + Real.log (w (combinatoricsGraphDef_306 β)) +
          2 * -Real.log (w (R : F)) := by
    intro w hw
    have h_step_hyp_14068 : 0 < w (R : F) := FinitePlace.pos_iff.2 (by exact_mod_cast hR.ne')
    have hc : 1 ≤ (w (R : F))⁻¹ := (one_le_inv₀ h_step_hyp_14068).2 (mvpoly_poly_fin_place_le_lem w R)
    have h_step_hyp_37910 : 0 ≤ -Real.log (w (R : F)) := by
      linarith [Real.log_nonpos h_step_hyp_14068.le (mvpoly_poly_fin_place_le_lem w R)]
    have hle : ∀ p ∈ Finset.univ.image a₁ ∪ Finset.univ.image a₂ ∪ Finset.univ.image τ ∪
        {∑ l, d i l * pderiv l s₁, ∑ l, d j l * pderiv l s₁, ∑ l, d i l * pderiv l s₂, ∑ l, d j l * pderiv l s₂},
        w (z.val (aeval (fun l => ξ l / ξ b) p)) ≤ (w (R : F))⁻¹ := fun p hp => by
      rw [← one_div, le_div_iff₀' h_step_hyp_14068]
      exact witt_subspace_le_of_mvpoly_poly_lem_68 hk hy w R p (h_le_hyp_12520 F (polynomialRingsDef_1218 z hk) w p hp) (hT w hw)
    have h_lt_hyp_468 : 0 ≤ ⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q))) := Real.iSup_nonneg fun q => apply_nonneg w _
    have h_sum_hyp_34 : ∀ (s : MvPolynomial (Fin (r + 1)) k) (a : ι' → MvPolynomial (Fin (r + 1)) k),
        aeval (fun l => ξ l / ξ b) s = aeval (fun l => ξ l / ξ b) (∑ q, a q * τ q) →
        (∀ q m, w ((R : F) * polynomialRingsDef_1218 z hk ((a q).coeff m)) ≤ 1) →
        w (z.val (aeval (fun l => ξ l / ξ b) s)) ≤ (w (R : F))⁻¹ * ⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q))) := by
      intro s a convex_measure_prop_lem_1812 ham
      have h1 := sum_le_of_mvpoly_poly_lem_40 hk hy w R a τ ham (hT w hw)
      rw [← sum_eq_of_mvpoly_poly_lem_10 hk hy, ← convex_measure_prop_lem_1812] at h1
      rw [inv_mul_eq_div, le_div_iff₀' h_step_hyp_14068]
      exact h1
    have hs₁ := h_sum_hyp_34 s₁ a₁ ha₁ fun q m => h_le_hyp_12520 F (polynomialRingsDef_1218 z hk) w (a₁ q) (by simp) m
    have hs₂ := h_sum_hyp_34 s₂ a₂ ha₂ fun q m => h_le_hyp_12520 F (polynomialRingsDef_1218 z hk) w (a₂ q) (by simp) m
    rw [witt_subspace_eq_of_mvpoly_poly_lem_492 z _ w _ τ]
    generalize (⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q)))) = ν at h_lt_hyp_468 hs₁ hs₂ ⊢
    have h_step_hyp_45610 : ∀ (e : Fin 2) (convexMeasureDef_132 h_step_hyp_36044 : MvPolynomial (Fin (r + 1)) k) (c₁ c₂ : Fin Φ.n),
        (if e = 0 then aeval (fun l => ξ l / ξ b) s₁ / aeval (fun l => ξ l / ξ b) s₂ else aeval (fun l => ξ l / ξ b) s₂ / aeval (fun l => ξ l / ξ b) s₁) =
          aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044 →
        aeval (fun l => ξ l / ξ b) h_step_hyp_36044 ≠ 0 → (c₁ = i ∧ c₂ = j ∨ c₁ = j ∧ c₂ = i) →
        aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) = aeval (fun l => ξ l / ξ b) h_step_hyp_36044 * (Φ.D c₁ (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044) * Φ.D c₂ (aeval (fun l => ξ l / ξ b) h_step_hyp_36044) -
          Φ.D c₂ (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044) * Φ.D c₁ (aeval (fun l => ξ l / ξ b) h_step_hyp_36044)) →
        w (z.val (aeval (fun l => ξ l / ξ b) convexMeasureDef_132)) ≤ w (z.val (aeval (fun l => ξ l / ξ b) h_step_hyp_36044)) →
        w (z.val (aeval (fun l => ξ l / ξ b) h_step_hyp_36044)) ≤ (w (R : F))⁻¹ * ν →
        w (z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₁ l * pderiv l h_step_hyp_36044))) ≤ (w (R : F))⁻¹ →
        w (z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₂ l * pderiv l h_step_hyp_36044))) ≤ (w (R : F))⁻¹ →
        ∃ β : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, (∀ i', w (sumDef_606 β i') = 1) ∧
          -Real.log ν ≤ -Real.log (max (w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂))))) ν) + Real.log (w (combinatoricsGraphDef_306 β)) +
            2 * -Real.log (w (R : F)) := by
      intro e convexMeasureDef_132 h_step_hyp_36044 c₁ c₂ hbase hD h_le_hyp_5458 h_step_hyp_10188 matrix_eq_of_mvpoly_poly_lem_14 h_step_hyp_9500 he₁ he₂
      have h_mem_hyp_664 : aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044 ∈ z.A := by
        have := h_mem_hyp_2920 (e, 0, 0)
        rwa [matrix_eq_lem_224, if_pos rfl, zero_add, hbase] at this
      have h_step_hyp_3348 : ∀ c : Fin 2, Φ.D (if c = 0 then i else j) (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044) ∈ z.A := fun c => by
        have := hDA (e, 0, c)
        rwa [matrix_eq_lem_224, hidx, if_pos rfl, zero_add, hbase] at this
      have h_step_hyp_5772 : ∀ c, (c = i ∨ c = j) → Φ.D c (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044) ∈ z.A := by
        rintro c (rfl | rfl)
        · simpa using h_step_hyp_3348 0
        · simpa using h_step_hyp_3348 1
      have hc₁ : c₁ = i ∨ c₁ = j := by rcases h_le_hyp_5458 with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
      have hc₂ : c₂ = i ∨ c₂ = j := by rcases h_le_hyp_5458 with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
      have h_step_hyp_58938 : z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂))) = z.val (aeval (fun l => ξ l / ξ b) h_step_hyp_36044) *
          (z.val (Φ.D c₁ (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044)) * z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₂ l * pderiv l h_step_hyp_36044)) -
            z.val (Φ.D c₂ (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044)) * z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₁ l * pderiv l h_step_hyp_36044))) := by
        rw [h_step_hyp_10188, ← hchain c₂ h_step_hyp_36044, ← hchain c₁ h_step_hyp_36044,
          artin_galois_mem_lem_24 z (artin_galois_mem_of_mvpoly_poly_lem_90 hk hy _) (z.A.sub_mem (z.A.mul_mem (h_step_hyp_5772 c₁ hc₁) (artin_galois_mem_of_mvpoly_poly_lem_90 hk hy _))
            (z.A.mul_mem (h_step_hyp_5772 c₂ hc₂) (artin_galois_mem_of_mvpoly_poly_lem_90 hk hy _))),
          artin_galois_mem_lem_14 z (z.A.mul_mem (h_step_hyp_5772 c₁ hc₁) (artin_galois_mem_of_mvpoly_poly_lem_90 hk hy _)) (z.A.mul_mem (h_step_hyp_5772 c₂ hc₂) (artin_galois_mem_of_mvpoly_poly_lem_90 hk hy _)),
          artin_galois_mem_lem_24 z (h_step_hyp_5772 c₁ hc₁) (artin_galois_mem_of_mvpoly_poly_lem_90 hk hy _), artin_galois_mem_lem_24 z (h_step_hyp_5772 c₂ hc₂) (artin_galois_mem_of_mvpoly_poly_lem_90 hk hy _)]
      have h_ne_zero_hyp_1506 : 0 ≤ max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044))))
          (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044)))) := le_max_of_le_left (apply_nonneg w _)
      have h_step_hyp_34698 : w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)))) ≤ w (z.val (aeval (fun l => ξ l / ξ b) h_step_hyp_36044)) *
          (max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044)))) * (w (R : F))⁻¹) := by
        have key : w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)))) ≤ w (z.val (aeval (fun l => ξ l / ξ b) h_step_hyp_36044)) *
            (max (w (z.val (Φ.D c₁ (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044))))
              (w (z.val (Φ.D c₂ (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044)))) * (w (R : F))⁻¹) := by
          rw [h_step_hyp_58938, map_mul]
          refine mul_le_mul_of_nonneg_left ((inf_place_sum_le_lem w _ _).trans (max_le ?_ ?_)) (apply_nonneg w _)
          · rw [map_mul]
            exact mul_le_mul (le_max_left _ _) he₂ (apply_nonneg w _) (le_max_of_le_left (apply_nonneg w _))
          · rw [map_mul]
            exact mul_le_mul (le_max_right _ _) he₁ (apply_nonneg w _) (le_max_of_le_left (apply_nonneg w _))
        rcases h_le_hyp_5458 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact key
        · rwa [max_comm] at key
      by_cases hD0 : w (z.val (aeval (fun l => ξ l / ξ b) h_step_hyp_36044)) = 0
      · refine ⟨none, fun _ => by simp [h_step_hyp_24928], ?_⟩
        have hm0 : w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)))) = 0 :=
          le_antisymm (by simpa [hD0] using h_step_hyp_34698) (apply_nonneg w _)
        rw [hm0, max_eq_right h_lt_hyp_468, h_step_hyp_38906]
        simp only [Option.elim_none, map_one, Real.log_one]
        linarith
      have h_lt_hyp_780 : 0 < w (z.val (aeval (fun l => ξ l / ξ b) h_step_hyp_36044)) := lt_of_le_of_ne (apply_nonneg w _) (Ne.symm hD0)
      have hUle : w (z.val (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044)) ≤ 1 := by
        have hmul : z.val (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044) * z.val (aeval (fun l => ξ l / ξ b) h_step_hyp_36044) = z.val (aeval (fun l => ξ l / ξ b) convexMeasureDef_132) := by
          rw [← artin_galois_mem_lem_24 z h_mem_hyp_664 (artin_galois_mem_of_mvpoly_poly_lem_90 hk hy _), div_mul_cancel₀ _ hD]
        have h2 := congrArg w hmul
        rw [map_mul] at h2
        nlinarith
      obtain ⟨β, h_step_hyp_59480, diff_on_diff_exists_lem_8⟩ : ∃ β : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, (∀ i', w (sumDef_606 β i') = 1) ∧
          Real.log (w (combinatoricsGraphDef_306 β)) = Real.log (max 1 (max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044)))))) := by
        by_cases hG : max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044)))) ≤ 1
        · refine ⟨none, fun _ => by simp [h_step_hyp_24928], ?_⟩
          rw [h_step_hyp_38906, max_eq_left hG]
          simp
        push_neg at hG
        obtain ⟨cs, hcs⟩ : ∃ cs : Fin 2, w (z.val (Φ.D (if cs = 0 then i else j) (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044))) =
            max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044)))) (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044)))) := by
          rcases le_total (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044)))) with h | h
          · exact ⟨1, by simp [max_eq_right h]⟩
          · exact ⟨0, by simp [max_eq_left h]⟩
        obtain ⟨mvpolyPolyIdealDef_138, hps⟩ : ∃ mvpolyPolyIdealDef_138 : Fin 2, mvpolyPolyIdealDef_138 = if w (z.val (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044)) = 1 then 0 else 1 :=
          ⟨_, rfl⟩
        have h_step_hyp_28256 : fn (e, mvpolyPolyIdealDef_138, cs) = (if mvpolyPolyIdealDef_138 = 0 then 0 else 1) + aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044 := by
          rw [matrix_eq_lem_224, hbase]
        have h_step_hyp_54440 : Φ.D (idx (e, mvpolyPolyIdealDef_138, cs)) (fn (e, mvpolyPolyIdealDef_138, cs)) =
            Φ.D (if cs = 0 then i else j) (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044) := by
          rw [h_step_hyp_28256, hidx, map_add]
          split_ifs <;> simp
        have h_finrank_ne_zero_hyp_2 : Φ.D (idx (e, mvpolyPolyIdealDef_138, cs)) (fn (e, mvpolyPolyIdealDef_138, cs)) ≠ 0 := by
          intro h0
          rw [h_step_hyp_54440] at h0
          rw [h0, artin_galois_eq_zero_lem_6, map_zero] at hcs
          linarith
        have hw1 : w (z.val (fn (e, mvpolyPolyIdealDef_138, cs))) = 1 := by
          rw [h_step_hyp_28256]
          by_cases val_fld_4958 : w (z.val (aeval (fun l => ξ l / ξ b) convexMeasureDef_132 / aeval (fun l => ξ l / ξ b) h_step_hyp_36044)) = 1
          · rw [hps, if_pos val_fld_4958, if_pos rfl, zero_add]
            exact val_fld_4958
          · rw [hps, if_neg val_fld_4958, if_neg (by decide), artin_galois_mem_lem_22 z z.A.one_mem h_mem_hyp_664, tensor_liouville_eq_zero_lem_2]
            exact matrix_linear_eq_of_prime_lem_60 w (lt_of_le_of_ne hUle val_fld_4958)
        refine ⟨some ⟨(e, mvpolyPolyIdealDef_138, cs), h_finrank_ne_zero_hyp_2⟩, fun _ => by simpa [h_step_hyp_24928] using hw1, ?_⟩
        have h_step_hyp_41370 : fn (e, mvpolyPolyIdealDef_138, cs) ≠ 0 := fun h => h_finrank_ne_zero_hyp_2 (by rw [h, map_zero])
        have h_step_hyp_13938 : z.val (Φ.D (idx (e, mvpolyPolyIdealDef_138, cs)) (fn (e, mvpolyPolyIdealDef_138, cs)) / fn (e, mvpolyPolyIdealDef_138, cs)) * z.val (fn (e, mvpolyPolyIdealDef_138, cs)) =
            z.val (Φ.D (idx (e, mvpolyPolyIdealDef_138, cs)) (fn (e, mvpolyPolyIdealDef_138, cs))) := by
          rw [← artin_galois_mem_lem_24 z (h_step_hyp_52444 _) (h_mem_hyp_2920 _), div_mul_cancel₀ _ h_step_hyp_41370]
        have h2 := congrArg w h_step_hyp_13938
        rw [map_mul, hw1, mul_one] at h2
        rw [h_step_hyp_38906, max_eq_right hG.le]
        simp only [Option.elim_some]
        rw [h2, h_step_hyp_54440, hcs]
      have h := log_le_lem_178 h_lt_hyp_468 (apply_nonneg w _) h_ne_zero_hyp_1506 h_step_hyp_9500 h_step_hyp_34698 hc
      rw [Real.log_inv, ← diff_on_diff_exists_lem_8] at h
      exact ⟨β, h_step_hyp_59480, h⟩
    rcases le_total (w (z.val (aeval (fun l => ξ l / ξ b) s₁))) (w (z.val (aeval (fun l => ξ l / ξ b) s₂))) with matrix_eq_of_mvpoly_poly_lem_14 | matrix_eq_of_mvpoly_poly_lem_14
    · exact h_step_hyp_45610 0 s₁ s₂ i j (by simp) h_eq_hyp_9002 (Or.inl ⟨rfl, rfl⟩)
        (h_step_hyp_61512.trans (witt_subspace_eq_lem_2728 (Φ.D i) (Φ.D j) h_eq_hyp_9002)) matrix_eq_of_mvpoly_poly_lem_14 hs₂ (hle _ (by simp)) (hle _ (by simp))
    · refine h_step_hyp_45610 1 s₂ s₁ j i (by simp) h_eq_hyp_6080 (Or.inr ⟨rfl, rfl⟩) ?_ matrix_eq_of_mvpoly_poly_lem_14 hs₁ (hle _ (by simp)) (hle _ (by simp))
      rw [h_step_hyp_61512, ← witt_subspace_eq_lem_2728 (Φ.D j) (Φ.D i) h_eq_hyp_6080]
      ring
  choose IsCoreArithmeticExistsPred526 prop_fld_1984 using h_step_hyp_14294
  obtain ⟨h_fin_place_finite_hyp_4, h_step_hyp_53922⟩ : ∃ h_fin_place_finite_hyp_4 : FinitePlace F → Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, h_fin_place_finite_hyp_4 = fun w => if h : w ∈ T then IsCoreArithmeticExistsPred526 w h else none :=
    ⟨_, rfl⟩
  have hsum := log_sum_mem_of_fin_place_lem combinatoricsGraphDef_306 sumDef_606 (by rw [h_step_hyp_38906]; rfl) (fun _ => by rw [h_step_hyp_24928]; rfl) T h_fin_place_finite_hyp_4
    (fun w hw => by simp only [h_step_hyp_53922, dif_neg hw]) (fun w hw i' => by simp only [h_step_hyp_53922, dif_pos hw]; exact (prop_fld_1984 w hw).1 i')
  refine ⟨(∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ))))) +
      infPlaceFinPlaceDef_4 combinatoricsGraphDef_306 sumDef_606 (fun _ => none) h_fin_place_finite_hyp_4,
    ⟨_, _, ⟨T, hT, rfl⟩, ⟨fun _ => none, h_fin_place_finite_hyp_4, by rw [h_step_hyp_38906, h_step_hyp_24928]⟩, le_rfl⟩, ?_⟩
  have hR' := finrank_log_le_of_fin_place_lem_4 R hR T
  have hL := PolynomialRingsNs1216.discr_log_abs_le_lem_26 F
  have h_step_hyp_37910 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  have h2 : t ≤ (∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ))))) +
      (∑ w ∈ T, Real.log (w (combinatoricsGraphDef_306 (h_fin_place_finite_hyp_4 w)))) + 2 * ∑ w ∈ T, -Real.log (w (R : F)) := by
    rw [ht]
    calc ∑ w ∈ T, -Real.log (⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q))))
        ≤ ∑ w ∈ T, (-Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ)))) +
            Real.log (w (combinatoricsGraphDef_306 (h_fin_place_finite_hyp_4 w))) + 2 * -Real.log (w (R : F))) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have := (prop_fld_1984 w hw).2
          simp only [h_step_hyp_53922, dif_pos hw]
          exact this
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  rw [h_diff_on_diff_hyp_6] at hR'
  nlinarith [mul_nonneg (Nat.cast_nonneg mvpoly_poly_det_exists_lem_2 : (0 : ℝ) ≤ mvpoly_poly_det_exists_lem_2) h_step_hyp_37910]

theorem MvpolyPolyIdealStruct28 [NumberField k] (hρ : Homogeneous2 ρ) {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (Φ : ω.SchemesCurvesNs168 o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) (h_mem_hyp_2296 : ξ b ≠ 0)
    {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l)) (h_le_hyp_1704 : ArtinGaloisStruct418)
    (J : Ideal (MvPolynomial (Fin (r + 1)) k)) :
    ∀ (ι' : Type) [Finite ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k),
      Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) = J →
      (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), PolynomialRingsNs808 k (fun l => ξ l / ξ b) x →
        (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
      ω.ConvexMeasurePermNs ξ (MvpolyPolyStruct346 ξ b τ) := by
  induction J using WellFoundedGT.induction with
  | _ J ih =>
  intro ι' _ τ matrix_eq_zero_lem_168 hH
  have schemes_curves_eq_lem_3492 : ∀ f : MvPolynomial (Fin (r + 1)) k,
      Ideal.span (Set.range fun q : Option ι' => q.elim f τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) = J ⊔ Ideal.span {f} := fun f => by
    have hr : Set.range (fun q : Option ι' => q.elim f τ) = insert f (Set.range τ) := by
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        cases q with
        | none => exact Set.mem_insert _ _
        | some i => exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
      · rintro (rfl | ⟨i, rfl⟩)
        exacts [⟨none, rfl⟩, ⟨some i, rfl⟩]
    rw [hr, Ideal.span_insert, ← matrix_eq_zero_lem_168, sup_assoc]
    exact sup_comm _ _
  have h_lt_hyp_1960 : ∀ f : MvPolynomial (Fin (r + 1)) k, ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L),
      PolynomialRingsNs808 k (fun l => ξ l / ξ b) x → (∀ q : Option ι', aeval x (q.elim f τ) = 0) →
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n :=
    fun f L _ _ x hx h0 => hH L x hx fun i => h0 (some i)
  have hlt : ∀ f, f ∉ J → J < J ⊔ Ideal.span {f} := fun f hf =>
    lt_of_le_of_ne le_sup_left fun h => hf (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
  by_cases htop : J = ⊤
  · exact witt_subspace_prop_of_mvpoly_poly_lem_338 ξ b τ (matrix_eq_zero_lem_168.trans htop)
  by_cases hprime : J.IsPrime
  · have det_exists_lem_30 : RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) ≤ J := matrix_eq_zero_lem_168 ▸ le_sup_right
    have matrix_linear_mem_lem_1702 := hH (CoreArithmeticNs1350 J) (mvpolyPolyDef_30 J)
      (fun q hq => (artin_galois_iff_of_mvpoly_poly_lem_32 J q).2 (det_exists_lem_30 (RingHom.mem_ker.2 hq)))
      fun i => (artin_galois_iff_of_mvpoly_poly_lem_32 J _).2 (matrix_eq_zero_lem_168 ▸ Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    obtain ⟨s₁, h₁, s₂, h₂, i, j, hM⟩ := artin_galois_exists_of_mvpoly_poly_lem_60 hρ Φ hb h_mem_hyp_2296 hd J det_exists_lem_30 matrix_linear_mem_lem_1702
    exact witt_subspace_prop_of_mvpoly_poly_lem_70 hρ Φ hb h_mem_hyp_2296 hd h_le_hyp_1704 τ (matrix_eq_zero_lem_168 ▸ h₁) (matrix_eq_zero_lem_168 ▸ h₂) i j (matrix_eq_zero_lem_168 ▸ hM)
      (ih _ (hlt _ hM) (Option ι') _ (schemes_curves_eq_lem_3492 _) (h_lt_hyp_1960 _))
  · obtain ⟨f, g, hfg, hf, hg⟩ : ∃ f g, f * g ∈ J ∧ f ∉ J ∧ g ∉ J := by
      by_contra hcon
      push_neg at hcon
      exact hprime ⟨htop, fun {f g} h => or_iff_not_imp_left.2 (hcon f g h)⟩
    exact witt_subspace_prop_of_mvpoly_poly_lem_192 ξ b τ f g (matrix_eq_zero_lem_168 ▸ hfg) (ih _ (hlt f hf) (Option ι') _ (schemes_curves_eq_lem_3492 f) (h_lt_hyp_1960 f))
      (ih _ (hlt g hg) (Option ι') _ (schemes_curves_eq_lem_3492 g) (h_lt_hyp_1960 g))

end WittSubspaceNs1082

theorem witt_subspace_eq_lem_2278 : WittSubspaceNs1082 := by
  intro h_le_hyp_1704 k _ _ r ι ρ hρ ω K _ _ o ξ Φ _ b hb h_mem_hyp_2296 ι' _ τ hτ
  obtain ⟨d, hd⟩ := MatrixLinearNs2124.abelian_heights_exists_of_prime_spectrum_lem_2 Φ hb
  exact WittSubspaceNs1082.MvpolyPolyIdealStruct28 hρ Φ hb h_mem_hyp_2296 hd h_le_hyp_1704 _ ι' τ rfl fun L _ _ x hx h0 => hτ L x hx h0

end Corollaries.LogCotangent

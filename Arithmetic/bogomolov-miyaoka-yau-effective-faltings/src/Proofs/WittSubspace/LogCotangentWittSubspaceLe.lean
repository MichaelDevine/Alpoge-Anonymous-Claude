module
public import Proofs.WittSubspace.WittSubspaceNs988ValuesSuppCoeff4
public import Proofs.WittSubspace.WittSubspaceNs988WittSubspaceEq
public import Proofs.WittSubspace.WittSubspaceNs988FinPlaceNe
public import Proofs.WittSubspace.LogCotangentMvpolyPolyFin

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial IsDedekindDomain Arithmetic2.V WittSubspaceNs988 WittSubspaceNs494

private theorem witt_subspace_le_of_mvpoly_poly_lem_46 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : PolynomialRingsNs1216 ρ) (R : ℕ) : 1 ≤ cardSuppSumDef ω R := by
  unfold cardSuppSumDef
  have : (0 : ℝ) ≤ 2 * ω.g * (∑ p : Fin ω.g × Fin (r + 1) × Fin (r + 1),
      (ω.c p.1 p.2.1 p.2.2).support.card) * (R : ℝ) ^ 2 := by positivity
  linarith

private theorem exp_le_lem_402 {h_step_hyp_25590 h_step_hyp_1656 X Y Z complexAnalyticDef_134 hP hξ C₁ C₀ ε L : ℝ} (hcmp : h_step_hyp_25590 ≤ h_step_hyp_1656 + X + Y + Z)
    (h_step_hyp_47076 : h_step_hyp_1656 ≤ ε * hP + C₁ * (1 + L)) (supp_coeff_le_of_mvpoly_poly_lem_80 : Z ≤ complexAnalyticDef_134) (hH : hP ≤ hξ + C₀) (hε : 0 < ε) (hL : 1 ≤ 1 + L) :
    h_step_hyp_25590 ≤ ε * hξ + 1 * complexAnalyticDef_134 + (|C₁| + ε * |C₀| + |X| + |Y|) * (1 + L) := by
  have gen : ∀ x : ℝ, x ≤ |x| * (1 + L) := fun x =>
    (le_abs_self x).trans (le_mul_of_one_le_right (abs_nonneg x) hL)
  have e1 : C₁ * (1 + L) ≤ |C₁| * (1 + L) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have e2 : ε * C₀ ≤ ε * |C₀| * (1 + L) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (gen _) hε.le
  have matrix_linear_eq_lem_9940 := gen X
  have matrix_linear_eq_lem_662 := gen Y
  have h_log_height_le_hyp := mul_le_mul_of_nonneg_left hH hε.le
  rw [mul_add] at h_log_height_le_hyp
  rw [add_mul, add_mul, add_mul]
  linarith

set_option maxHeartbeats 1000000 in
theorem witt_subspace_eq_lem_1596 : WittSubspaceNs988 := by
  intro h_mem_hyp_2840 k _ _ r ι ρ hρ ω K _ _ o ξ Φ B _ u i hu
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := Fintype.ofFinite B
  obtain ⟨lam, val_fld_4140⟩ := polynomial_rings_eq_lem_2502 Φ.e Φ.independent
  have h_step_hyp_59752 : ξ o = 1 := Φ.mvpolyPolyCardDef_18.2.1
  have h_step_hyp_7720 : ω.Λ o = ∅ := Φ.mvpolyPolyCardDef_18.1
  set P := wittSubspaceDef_968 ξ o h_step_hyp_59752 Φ.adjoin Φ.D with hP
  have hPJ : ∀ y : Fin Φ.n → K, P.matrixDetDef_90 y = matrixDetDef_46 Φ y := fun y =>
    matrix_det_eq_lem_256 ξ o h_step_hyp_59752 Φ.adjoin Φ.D y
  have hu0 : ∀ β, u β ≠ 0 := fun β h => hu β (by rw [h, map_zero])
  set U : Finset K := Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × Fin (r + 1) =>
    coreArithmeticDef_646 ξ p.1 p.2.1 p.2.2) ∪ Finset.univ.image u with hU
  have h_log_le_hyp_854 : ∀ b β l, coreArithmeticDef_646 ξ b β l ∈ U := fun b β l => by
    rw [hU]; exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(b, β, l), Finset.mem_univ _, rfl⟩)
  have h_eq_hyp_734 : ∀ β, u β ∈ U := fun β => by
    rw [hU]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ β))
  have h_step_hyp_57028 : ∀ b β (x : K), x ∈ U → ∀ t : Fin (r + 2), IsCardAbsSumLePred2 ξ b β x t ∈ U := by
    intro b β x hx t
    refine Fin.cases ?_ (fun l => ?_) t
    · simpa [IsCardAbsSumLePred2] using hx
    · simpa [IsCardAbsSumLePred2] using h_log_le_hyp_854 b β l
  haveI : Fintype (Frames2 P U) := WittSubspaceNs494.instFintypeFrames2 P U
  set IsMvpolyPolyMatrixExistsPred80 : Frames2 P U → Fin P.n → P.K := fun f m => ((f.1 m).1 : K) with huF
  have h_step_hyp_2418 : ∀ y : Fin Φ.n → K, (∀ m, y m ∈ U) → matrixDetDef_46 Φ y ≠ 0 →
      ∃ f : Frames2 P U, ∀ m, ((f.1 m).1 : K) = y m := fun y hy matrix_eq_zero_lem_168 => by
    have hJ' : P.matrixDetDef_90 y ≠ 0 := by rw [hPJ]; exact matrix_eq_zero_lem_168
    exact ⟨⟨fun m => ⟨y m, hy m⟩, witt_subspace_ne_zero_lem_210 P hJ', hJ'⟩, fun _ => rfl⟩
  set h_step_hyp_52252 : Fin (r + 1) → (Fin (r + 1) → Bool) → K := fun b β => coreArithmeticDef_646 ξ b β o with h_step_hyp_32366
  set IsMatrixAbsExistsPred8 : B → Fin Φ.n → Fin (Φ.n + 1) := fun β m => if m = i β then 0 else m.succ with h_step_hyp_21432
  have h_step_hyp_60900 : MatrixLinearNs450 Φ lam 1 h_step_hyp_52252 Fin.succ := fun b β hb hβ =>
    matrix_det_eq_of_sum_lem_12 hρ Φ lam val_fld_4140 hb β hβ (coreArithmeticDef_646 ξ b β o)
  have h_step_hyp_4654 : ∀ β, MatrixLinearNs450 Φ lam (Φ.D (i β) (u β) / u β) (fun _ _ => u β) (IsMatrixAbsExistsPred8 β) :=
    fun β b β' hb hβ' => sum_eq_of_matrix_det_lem_12 hρ Φ lam val_fld_4140 hb β' hβ' (u β) (i β)
  set h_step_hyp_36932 : Finset K := Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) =>
      matrixDetDef_46 Φ fun m => IsCardAbsSumLePred2 ξ p.1 p.2.1 (h_step_hyp_52252 p.1 p.2.1) (p.2.2 m)) ∪
    Finset.univ.image (fun p : B × Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) =>
      matrixDetDef_46 Φ fun m => IsCardAbsSumLePred2 ξ p.2.1 p.2.2.1 (u p.1) (p.2.2.2 m)) with h_step_hyp_21464
  set G₂ : Finset K := wittSubspaceDef_706 ω lam ξ ∪ U ∪ U.image (·⁻¹) ∪ h_step_hyp_36932 ∪
    Finset.univ.image (fun β => Φ.D (i β) (u β) / u β) with hG₂
  obtain ⟨R, hR, h_le_hyp_12520⟩ := inf_place_le_of_fin_place_lem_4 (suppCoeffDef_4 ω lam)
  obtain ⟨G₀, C₀, hC₀⟩ := log_height_finrank_exists_lem_20 ξ o h_step_hyp_59752 Φ.adjoin Φ.D
  set IsNormAbsExistsPred : ℝ := (((r : ℝ) + 2) * cardSuppSumDef ω R) ^ Φ.n with h_step_hyp_33296
  have h_le_hyp_7110 : 1 ≤ IsNormAbsExistsPred := by
    have h1 : 1 ≤ cardSuppSumDef ω R := witt_subspace_le_of_mvpoly_poly_lem_46 ω R
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by have := (r.cast_nonneg : (0 : ℝ) ≤ r); linarith) h1)
  refine ⟨1, fun ε hε => ?_⟩
  obtain ⟨G₁, hG₁⟩ := h_mem_hyp_2840 P (Frames2 P U) IsMvpolyPolyMatrixExistsPred80 (fun f m => f.2.1 m) (fun f => f.2.2) ε hε
  refine ⟨G₁ ∪ G₀ ∪ G₂, fun d => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hG₁ d trivial
  refine ⟨|C₁| + ε * |C₀ d| + |d * Real.log IsNormAbsExistsPred| + |2 * Φ.n * (d * Real.log R)|, ?_⟩
  intro F _ _ hd z h_step_hyp_24340 matrix_linear_eq_lem_8390 t ⟨a, b, ht⟩
  subst ht hd
  have hA₁ : ∀ g ∈ G₁, g ∈ z.A := fun g hg => h_step_hyp_24340 g (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl hg))))
  have hA₀ : ∀ g ∈ G₀, g ∈ z.A := fun g hg => h_step_hyp_24340 g (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr hg))))
  have hA₂ : ∀ g ∈ G₂, g ∈ z.A := fun g hg => h_step_hyp_24340 g (Finset.mem_union.2 (Or.inr hg))
  have h_cont_hyp_150 : ∀ g ∈ wittSubspaceDef_706 ω lam ξ, g ∈ z.A := fun g hg => hA₂ g (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
      (Finset.mem_union.2 (Or.inl hg))))))))
  have h_mem_hyp_3324 : ∀ x ∈ U, x ∈ z.A := fun x hx => hA₂ x (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
      (Finset.mem_union.2 (Or.inr hx))))))))
  have h_mem_hyp_2194 : ∀ x ∈ U, x⁻¹ ∈ z.A := fun x hx => hA₂ _ (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
      (Finset.mem_image_of_mem _ hx)))))))
  have h_step_hyp_28164 : ∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b β (h_step_hyp_52252 b β) (τ m)) ∈ z.A := fun b β τ => hA₂ _ (by
    rw [hG₂]; refine Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr ?_)))
    rw [h_step_hyp_21464]; exact Finset.mem_union.2 (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (b, β, τ)))))
  have h_step_hyp_20046 : ∀ β (b : Fin (r + 1)) (β' : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b β' ((fun _ _ => u β) b β') (τ m)) ∈ z.A := fun β b β' τ => hA₂ _ (by
    rw [hG₂]; refine Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr ?_)))
    rw [h_step_hyp_21464]; exact Finset.mem_union.2 (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ (β, b, β', τ)))))
  have h_mem_hyp_18 : ∀ β, Φ.D (i β) (u β) / u β ∈ z.A := fun β => hA₂ _ (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ β))))
  have hUne : ∀ x ∈ U, x ≠ 0 → z.val x ≠ 0 := fun x hx h0 => polynomial_rings_ne_zero_lem_4 z (h_mem_hyp_3324 x hx) (h_mem_hyp_2194 x hx) h0
  have hQ : ∀ q : ℚ, ((q : ℚ) : K) ∈ z.A := fun q => by simpa using matrix_linear_eq_lem_8390 (q : k)
  have h_step_hyp_23680 : ∀ c ∈ suppCoeffDef_4 ω lam, ∀ w : FinitePlace F, w ((R : F) * polynomialRingsDef_1218 z matrix_linear_eq_lem_8390 c) ≤ 1 :=
    fun c hc => (h_le_hyp_12520 F (polynomialRingsDef_1218 z matrix_linear_eq_lem_8390) c hc).1
  have h_mem_hyp_2112 : ∀ c ∈ suppCoeffDef_4 ω lam, ∀ v : InfinitePlace F, v (polynomialRingsDef_1218 z matrix_linear_eq_lem_8390 c) ≤ R :=
    fun c hc => (h_le_hyp_12520 F (polynomialRingsDef_1218 z matrix_linear_eq_lem_8390) c hc).2
  have h_coeff_ne_hyp : z.val (ξ o) = 1 := by rw [h_step_hyp_59752, tensor_liouville_eq_zero_lem_2]
  set combinatoricsGraphDef_306 : Option B → F := fun β => β.elim 1 fun β => z.val (Φ.D (i β) (u β) / u β) with h_step_hyp_38906
  set sumDef_606 : Option B → Unit → F := fun β _ => β.elim 1 fun β => z.val (u β) with h_step_hyp_24928
  have h_step_hyp_60440 : ∀ v : InfinitePlace F, ∃ f : Frames2 P U,
      Real.log (v (combinatoricsGraphDef_306 (a v))) ≤ Real.log IsNormAbsExistsPred + Real.log (v (z.val (P.matrixDetDef_90 (IsMvpolyPolyMatrixExistsPred80 f)))) := by
    intro v
    have key : ∀ (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)),
        MatrixLinearNs450 Φ lam q u₀ J → q ∈ z.A → (∀ b β, u₀ b β ∈ U) →
        (∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
          matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b β (u₀ b β) (τ m)) ∈ z.A) →
        z.val q ≠ 0 → ∃ f : Frames2 P U, v (z.val q) ≤ IsNormAbsExistsPred * v (z.val (P.matrixDetDef_90 (IsMvpolyPolyMatrixExistsPred80 f))) := by
      intro q u₀ J hq h_mem_hyp_2038 h_ne_zero_hyp_810 h_mem_hyp_3576 polynomial_rings_eq_lem_1442
      obtain ⟨b', β', τ, hle⟩ := card_prod_ne_zero_of_inf_place_lem hρ Φ lam z matrix_linear_eq_lem_8390 h_cont_hyp_150 R h_mem_hyp_2112 q u₀ J hq h_mem_hyp_2038 h_mem_hyp_3576 v
      have matrix_eq_zero_lem_168 : matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b' β' (u₀ b' β') (τ m)) ≠ 0 := by
        intro h
        rw [h, artin_galois_eq_zero_lem_6, map_zero, mul_zero] at hle
        exact (not_le.2 (InfinitePlace.pos_iff.2 polynomial_rings_eq_lem_1442)) hle
      obtain ⟨f, hf⟩ := h_step_hyp_2418 _ (fun m => h_step_hyp_57028 b' β' _ (h_ne_zero_hyp_810 b' β') (τ m)) matrix_eq_zero_lem_168
      refine ⟨f, ?_⟩
      have hfe : IsMvpolyPolyMatrixExistsPred80 f = fun m => IsCardAbsSumLePred2 ξ b' β' (u₀ b' β') (τ m) := funext hf
      rw [hfe, hPJ]
      exact hle
    have h_log_hyp_524 : ∀ x y : ℝ, 0 < x → 0 ≤ y → x ≤ IsNormAbsExistsPred * y → Real.log x ≤ Real.log IsNormAbsExistsPred + Real.log y := by
      intro x y hx hy h
      have hy' : 0 < y := by
        rcases hy.lt_or_eq with hy' | hy'
        · exact hy'
        · rw [← hy', mul_zero] at h; linarith
      rw [← Real.log_mul (by linarith) hy'.ne']
      exact Real.log_le_log hx h
    by_cases hc : ∃ β, a v = some β ∧ z.val (Φ.D (i β) (u β) / u β) ≠ 0
    · obtain ⟨β, hβ, coeff_ne_zero_of_val_lem⟩ := hc
      obtain ⟨f, hf⟩ := key _ _ _ (h_step_hyp_4654 β) (h_mem_hyp_18 β) (fun _ _ => h_eq_hyp_734 β) (h_step_hyp_20046 β) coeff_ne_zero_of_val_lem
      refine ⟨f, ?_⟩
      rw [h_step_hyp_38906, hβ]
      exact h_log_hyp_524 _ _ (InfinitePlace.pos_iff.2 coeff_ne_zero_of_val_lem) (apply_nonneg v _) hf
    · have h_log_le_hyp_998 : Real.log (v (combinatoricsGraphDef_306 (a v))) = 0 := by
        rcases hav : a v with _ | β
        · simp [h_step_hyp_38906]
        · have h0 : z.val (Φ.D (i β) (u β) / u β) = 0 := by
            by_contra h
            exact hc ⟨β, hav, h⟩
          simp [h_step_hyp_38906, h0]
      obtain ⟨f, hf⟩ := key 1 h_step_hyp_52252 Fin.succ h_step_hyp_60900 (one_mem _) (fun b β => h_log_le_hyp_854 b β o) h_step_hyp_28164
        (by rw [tensor_liouville_eq_zero_lem_2]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [h_log_le_hyp_998]
      rw [tensor_liouville_eq_zero_lem_2, map_one] at hf
      have := h_log_hyp_524 1 _ one_pos (apply_nonneg v _) hf
      rwa [Real.log_one] at this
  have val_fld_4070 : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
  have h_step_hyp_23124 : ∀ (w : FinitePlace F) (p p' q' : Prop) [Decidable p] [Decidable p'] [Decidable q'],
      (p → p' ∨ q') → (if p then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        (if p' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          (if q' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w p p' q' _ _ _ h
    have := val_fld_4070 w
    by_cases hp : p
    · rw [if_pos hp]
      rcases h hp with h' | h'
      · rw [if_pos h']; split_ifs <;> linarith
      · rw [if_pos h' (c := q')]; split_ifs <;> linarith
    · rw [if_neg hp]; split_ifs <;> linarith
  have h_step_hyp_28538 : ∀ w : FinitePlace F, 0 < w (R : F) := fun w => FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 hR.ne')
  have h_log_hyp_70 : ∀ (w : FinitePlace F) (x y : F), x ≠ 0 → w ((R : F) ^ (2 * Φ.n) * x) ≤ w y →
      Real.log (w x) ≤ 2 * Φ.n * Real.log (w (R : F))⁻¹ + Real.log (w y) := by
    intro w x y hx h
    have hx' : 0 < w x := FinitePlace.pos_iff.2 hx
    have hpos : 0 < w ((R : F) ^ (2 * Φ.n) * x) := by
      rw [map_mul, map_pow]; exact mul_pos (pow_pos (h_step_hyp_28538 w) _) hx'
    have h2 := Real.log_le_log hpos h
    rw [map_mul, map_pow, Real.log_mul (pow_ne_zero _ (h_step_hyp_28538 w).ne') hx'.ne', Real.log_pow] at h2
    rw [Real.log_inv]
    push_cast at h2 ⊢
    linarith
  set PolynomialRingsNs1260 : FinitePlace F → Prop := fun w => ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) with hPb
  have h_finite_hyp_136 : ∀ w : FinitePlace F, ∃ f : Frames2 P U,
      Real.log (w (combinatoricsGraphDef_306 (b w))) -
          (if ∃ t, w (sumDef_606 (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        2 * Φ.n * Real.log (w (R : F))⁻¹ + (Real.log (w (z.val (P.matrixDetDef_90 (IsMvpolyPolyMatrixExistsPred80 f)))) -
          (if ∃ t, w (z.val (IsMvpolyPolyMatrixExistsPred80 f t)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) +
          (if PolynomialRingsNs1260 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w
    have key : ∀ (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)),
        MatrixLinearNs450 Φ lam q u₀ J → q ∈ z.A → (∀ b β, u₀ b β ∈ U) →
        (∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
          matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b β (u₀ b β) (τ m)) ∈ z.A) →
        z.val q ≠ 0 → ∃ (f : Frames2 P U) (b' : Fin (r + 1)) (β' : Fin (r + 1) → Bool),
          (∀ m, w (z.val (IsMvpolyPolyMatrixExistsPred80 f m)) ≠ 1 → w (z.val (u₀ b' β')) ≠ 1 ∨ PolynomialRingsNs1260 w) ∧
          (∀ l, w (z.val (coreArithmeticDef_646 ξ b' β' l)) ≠ 1 → PolynomialRingsNs1260 w) ∧
          Real.log (w (z.val q)) ≤ 2 * Φ.n * Real.log (w (R : F))⁻¹ +
            Real.log (w (z.val (P.matrixDetDef_90 (IsMvpolyPolyMatrixExistsPred80 f)))) := by
      intro q u₀ J hq h_mem_hyp_2038 h_ne_zero_hyp_810 h_mem_hyp_3576 polynomial_rings_eq_lem_1442
      obtain ⟨b', β', τ, hle, hunit⟩ := prod_ne_zero_of_fin_place_lem hρ Φ lam z matrix_linear_eq_lem_8390 h_cont_hyp_150 R h_step_hyp_23680 q u₀ J hq h_mem_hyp_2038 h_mem_hyp_3576 w
      have matrix_eq_zero_lem_168 : matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b' β' (u₀ b' β') (τ m)) ≠ 0 := by
        intro h
        rw [h, artin_galois_eq_zero_lem_6, map_zero] at hle
        have hpos : 0 < w ((R : F) ^ (2 * Φ.n) * z.val q) :=
          FinitePlace.pos_iff.2 (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hR.ne')) polynomial_rings_eq_lem_1442)
        linarith
      obtain ⟨f, hf⟩ := h_step_hyp_2418 _ (fun m => h_step_hyp_57028 b' β' _ (h_ne_zero_hyp_810 b' β') (τ m)) matrix_eq_zero_lem_168
      have hfe : IsMvpolyPolyMatrixExistsPred80 f = fun m => IsCardAbsSumLePred2 ξ b' β' (u₀ b' β') (τ m) := funext hf
      refine ⟨f, b', β', fun m hm => ?_, hunit, ?_⟩
      · rw [hfe] at hm
        beta_reduce at hm
        rcases Fin.eq_zero_or_eq_succ (τ m) with h | ⟨l, h⟩
        · rw [h] at hm
          exact Or.inl (by simpa [IsCardAbsSumLePred2] using hm)
        · rw [h] at hm
          exact Or.inr (hunit l (by simpa [IsCardAbsSumLePred2] using hm))
      · rw [hfe, hPJ]
        exact h_log_hyp_70 w _ _ polynomial_rings_eq_lem_1442 hle
    by_cases hc : ∃ β, b w = some β ∧ z.val (Φ.D (i β) (u β) / u β) ≠ 0
    · obtain ⟨β, hβ, coeff_ne_zero_of_val_lem⟩ := hc
      obtain ⟨f, b', β', h_step_hyp_59480, -, diff_on_diff_exists_lem_8⟩ := key _ _ _ (h_step_hyp_4654 β) (h_mem_hyp_18 β) (fun _ _ => h_eq_hyp_734 β) (h_step_hyp_20046 β) coeff_ne_zero_of_val_lem
      refine ⟨f, ?_⟩
      have hp := h_step_hyp_23124 w (∃ t, w (z.val (IsMvpolyPolyMatrixExistsPred80 f t)) ≠ 1) (∃ t : Unit, w (z.val (u β)) ≠ 1) (PolynomialRingsNs1260 w)
        (fun ⟨m, hm⟩ => (h_step_hyp_59480 m hm).imp (fun h => ⟨(), h⟩) id)
      have hj : combinatoricsGraphDef_306 (b w) = z.val (Φ.D (i β) (u β) / u β) := by simp only [h_step_hyp_38906, hβ, Option.elim]
      have hpo : (if ∃ t, w (sumDef_606 (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
          (if ∃ t : Unit, w (z.val (u β)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        simp only [h_step_hyp_24928, hβ, Option.elim]
      rw [hj, hpo]
      linarith
    · have h_log_le_hyp_998 : Real.log (w (combinatoricsGraphDef_306 (b w))) = 0 := by
        rcases hbw : b w with _ | β
        · simp [h_step_hyp_38906]
        · have h0 : z.val (Φ.D (i β) (u β) / u β) = 0 := by
            by_contra h
            exact hc ⟨β, hbw, h⟩
          simp [h_step_hyp_38906, h0]
      obtain ⟨f, b', β', h_step_hyp_59480, h_step_hyp_33320, diff_on_diff_exists_lem_8⟩ := key 1 h_step_hyp_52252 Fin.succ h_step_hyp_60900 (one_mem _) (fun b β => h_log_le_hyp_854 b β o) h_step_hyp_28164
        (by rw [tensor_liouville_eq_zero_lem_2]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [tensor_liouville_eq_zero_lem_2, map_one, Real.log_one] at diff_on_diff_exists_lem_8
      have hp := h_step_hyp_23124 w (∃ t, w (z.val (IsMvpolyPolyMatrixExistsPred80 f t)) ≠ 1) False (PolynomialRingsNs1260 w) (fun ⟨m, hm⟩ => by
        rcases h_step_hyp_59480 m hm with h | h
        · exact Or.inr (h_step_hyp_33320 o h)
        · exact Or.inr h)
      have hours : 0 ≤ (if ∃ t, w (sumDef_606 (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        split_ifs
        · exact val_fld_4070 w
        · exact le_rfl
      rw [if_neg not_false] at hp
      rw [h_log_le_hyp_998]
      linarith
  choose a' ha' using h_step_hyp_60440
  choose b' hb' using h_finite_hyp_136
  have h_step_hyp_36870 : ∀ (β : Option B) (t : Unit), sumDef_606 β t ≠ 0 := by
    rintro (_ | β) t
    · simp [h_step_hyp_24928]
    · simpa [h_step_hyp_24928] using hUne (u β) (h_eq_hyp_734 β) (hu0 β)
  have h_step_hyp_40210 : ∀ (f : Frames2 P U) m, z.val (IsMvpolyPolyMatrixExistsPred80 f m) ≠ 0 := fun f m =>
    hUne _ (f.1 m).2 (f.2.1 m)
  have hsupp : (Function.support fun w : FinitePlace F => Real.log (w (R : F))⁻¹).Finite :=
    (FinitePlace.hasFiniteMulSupport (Nat.cast_ne_zero.2 hR.ne')).subset fun w hw h1 => hw (by
      simp only [Function.mem_mulSupport, not_not] at h1
      simp [h1])
  have h_fin_place_log_eq_hyp_10 : (Function.support fun w : FinitePlace F => 2 * (Φ.n : ℝ) * Real.log (w (R : F))⁻¹).Finite :=
    hsupp.subset fun w hw h1 => hw (by simp [h1])
  have h_abs_eq_hyp_18 : {w | PolynomialRingsNs1260 w}.Finite := by
    have hfin : (⋃ l, {w : FinitePlace F | 1 < w (z.val (ξ l))}).Finite := by
      refine Set.finite_iUnion fun l => ?_
      by_cases hl : z.val (ξ l) = 0
      · refine Set.finite_empty.subset fun w hw => ?_
        have hlt : (1 : ℝ) < w (z.val (ξ l)) := hw
        rw [hl, map_zero] at hlt
        exact absurd hlt (by norm_num)
      · exact (FinitePlace.hasFiniteMulSupport hl).subset fun w hw => ne_of_gt hw
    refine hfin.subset fun w hw => ?_
    obtain ⟨l, hl⟩ := hw o h_step_hyp_7720
    rw [h_coeff_ne_hyp, map_one] at hl
    exact Set.mem_iUnion.2 ⟨l, hl⟩
  have hcmp := witt_subspace_prop_of_inf_place_fin_place_lem_8 combinatoricsGraphDef_306 sumDef_606 a b (fun f => z.val (P.matrixDetDef_90 (IsMvpolyPolyMatrixExistsPred80 f)))
    (fun f m => z.val (IsMvpolyPolyMatrixExistsPred80 f m)) a' b' h_step_hyp_36870 h_step_hyp_40210 (fun _ => Real.log IsNormAbsExistsPred)
    (fun w => 2 * (Φ.n : ℝ) * Real.log (w (R : F))⁻¹) h_fin_place_log_eq_hyp_10 PolynomialRingsNs1260 h_abs_eq_hyp_18 ha' (fun w => by convert hb' w)
  have h_step_hyp_47076 := hC₁ F rfl z hA₁ hQ a' b'
  have hH := hC₀ F z hA₀ matrix_linear_eq_lem_8390
  try rw [← hP] at hH
  have supp_coeff_le_of_mvpoly_poly_lem_80 := PolynomialRingsNs1850.fin_place_ideal_norm_le_of_sum_lem ω (fun l => z.val (ξ l)) o h_coeff_ne_hyp h_step_hyp_7720 PolynomialRingsNs1260 fun w h => h
  rw [inf_place_ideal_norm_exists_of_sum_lem] at hcmp
  rw [← mul_finsum (fun w : FinitePlace F => Real.log (w (R : F))⁻¹) (2 * (Φ.n : ℝ))] at hcmp
  rw [fin_place_finrank_eq_of_sum_lem_2 hR] at hcmp
  exact exp_le_lem_402 hcmp h_step_hyp_47076 supp_coeff_le_of_mvpoly_poly_lem_80 hH hε (discr_log_abs_le_lem_26 F)

end Corollaries.LogCotangent

import Proofs.WittSubspace.RelativeFormCoreArithmeticModelPart2

noncomputable section
namespace Arithmetic2.RelativeForm
open NumberField Module

namespace WittSubspaceNs566

theorem sum_eq_zero_of_supp_lem_2 {A B : Type} (below : B → A) (t : A → Finset B)
    (ht : ∀ a W, W ∈ t a ↔ below W = a)
    (g : B → ℝ) (hg : (Function.support g).Finite) :
    ∃ S : Finset A, (∀ a ∉ S, ∑ W ∈ t a, g W = 0) ∧ ∑ a ∈ S, ∑ W ∈ t a, g W = ∑ᶠ W, g W := by
  classical
  refine ⟨hg.toFinset.image below, fun a ha => Finset.sum_eq_zero fun W hW => ?_, ?_⟩
  · by_contra coeff_ne_zero_of_val_lem
    exact ha (Finset.mem_image.2 ⟨W, hg.mem_toFinset.2 coeff_ne_zero_of_val_lem, (ht a W).1 hW⟩)
  · rw [finsum_eq_sum_of_support_subset g (s := hg.toFinset) (by simp),
      ← Finset.sum_fiberwise_of_maps_to (fun W hW => Finset.mem_image_of_mem below hW)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter_of_ne (p := (· ∈ hg.toFinset)) fun W _ coeff_ne_zero_of_val_lem => hg.mem_toFinset.2 coeff_ne_zero_of_val_lem]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext W
    simp [ht, and_comm]

theorem log_supp_eq_lem_4 {L : Type} [Field L] [NumberField L] {M : L} (hM : M ≠ 0) :
    (Function.support fun W : FinitePlace L => Real.log (W M)).Finite := by
  refine (FinitePlace.hasFiniteMulSupport hM).subset fun W hW => ?_
  intro h
  exact hW (by simp only [h, Real.log_one])

end WittSubspaceNs566

open WittSubspaceNs566 in
theorem witt_subspace_eq_lem_316 : WittSubspaceNs566 := by
  intro h_eq_hyp_4406 hLP _ k L σ ι _ _ _ _ _ _ _ x V M β β' G hM hβ hC hG
  classical
  obtain ⟨⟨below, m, hm, h_step_hyp_26934⟩, hinf⟩ := h_eq_hyp_4406 k L (algebraMap k L)
  choose t ht IsPolyCoeffNatDegLePred6 using h_step_hyp_26934
  have h_inj_hyp_240 : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have h_le_hyp_8228 : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
  have diff_on_diff_exists_lem_8 := log_supp_eq_lem_4 hM
  obtain ⟨S, hS0, h_log_sum_mem_hyp_26⟩ := sum_eq_zero_of_supp_lem_2 below t ht (fun W => β W + Real.log (W M))
      ((hβ.union diff_on_diff_exists_lem_8).subset
    (Function.support_add _ _))
  refine ⟨S, fun w => finrank ℚ k / finrank ℚ L * ∑ W ∈ t w, (β W + Real.log (W M)),
    fun w => finrank ℚ k / (finrank ℚ L * w.mult) * ∑ W : InfinitePlace L,
      if W.comap (algebraMap k L) = w then (W.mult : ℝ) * (β' W + Real.log (W M)) else 0,
    fun w hw => by simp only [hS0 w hw, mul_zero], ?_, fun C val_fld_5594 =>
                     ⟨fun w h_step_hyp_7594 => ?_, fun w hw => ?_⟩⟩
  · have h_eq_hyp_8354 : ∀ w : InfinitePlace k, (w.mult : ℝ) * (finrank ℚ k / (finrank ℚ L * w.mult)) =
        finrank ℚ k / finrank ℚ L := fun w => by
      field_simp [(Nat.cast_pos.2 w.mult_pos : (0 : ℝ) < w.mult).ne']
    have h_sum_hyp_260 : ∑ w : InfinitePlace k, (w.mult : ℝ) * (finrank ℚ k / (finrank ℚ L * w.mult) *
        ∑ W : InfinitePlace L, if W.comap (algebraMap k L) =
            w then (W.mult : ℝ) * (β' W + Real.log (W M)) else 0) =
        finrank ℚ k / finrank ℚ L * ∑ W : InfinitePlace L,
            (W.mult : ℝ) * (β' W + Real.log (W M)) := by
      simp_rw [← mul_assoc, h_eq_hyp_8354, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq]
    have hsplit : ∑ W : InfinitePlace L, (W.mult : ℝ) * (β' W + Real.log (W M)) =
        ∑ W : InfinitePlace L, (W.mult : ℝ) * β' W + ∑ W : InfinitePlace L,
            (W.mult : ℝ) * Real.log (W M) := by
      simp only [mul_add, Finset.sum_add_distrib]
    have h0 := hLP L M hM
    rw [h_sum_hyp_260, ← Finset.mul_sum, h_log_sum_mem_hyp_26, finsum_add_distrib hβ diff_on_diff_exists_lem_8, hsplit]
    calc (finrank ℚ k : ℝ) * G = finrank ℚ k / finrank ℚ L * (finrank ℚ L * G) := by field_simp
      _ ≤ finrank ℚ k / finrank ℚ L * (∑ᶠ W, β W + ∑ W : InfinitePlace L, (W.mult : ℝ) * β' W) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
      _ = _ := by linear_combination (-((finrank ℚ k : ℝ) / finrank ℚ L)) * h0
  · have hwc : 0 < w C.det := FinitePlace.pos_iff.2 val_fld_5594
    have hloc : ∀ W ∈ t w, β W + Real.log (W M) ≤ -((m W : ℝ) * Real.log (w C.det)) := by
      intro W hW
      have hbw := (ht w W).1 hW
      have hU : CoreArithmeticModelNs2 (algebraMap k L) W w := ⟨m W, (hm W).1, fun z => hbw ▸ (hm W).2 z⟩
      have h1 := (hC C val_fld_5594).1 w W hU h_step_hyp_7594
      rw [map_mul, (hm W).2, hbw, Real.log_mul (pow_pos hwc _).ne' (FinitePlace.pos_iff.2 hM).ne',
        Real.log_pow] at h1
      linarith
    have hsum : ∑ W ∈ t w, (β W + Real.log (W M)) ≤
        -((∑ W ∈ t w, (m W : ℝ)) * Real.log (w C.det)) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum hloc
    have hd : (finrank ℚ k : ℝ) * ∑ W ∈ t w, (m W : ℝ) = finrank ℚ L := by exact_mod_cast IsPolyCoeffNatDegLePred6 w
    calc _ ≤ (finrank ℚ k : ℝ) / finrank ℚ L * -((∑ W ∈ t w, (m W : ℝ)) * Real.log (w C.det)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by
          rw [div_mul_eq_mul_div, mul_neg, ← mul_assoc, hd, neg_div, mul_div_cancel_left₀ _ h_le_hyp_8228.ne']
  · have hwc : 0 < w C.det := InfinitePlace.pos_iff.2 val_fld_5594
    have hloc : ∀ W : InfinitePlace L, (if W.comap (algebraMap k L) =
        w then (W.mult : ℝ) * (β' W + Real.log (W M))
        else 0) ≤ -Real.log (w C.det) * (if W.comap (algebraMap k L) =
            w then (W.mult : ℝ) else 0) := by
      intro W
      split_ifs with hW
      · have hap : ∀ z, W (algebraMap k L z) = w z := fun z => by
          rw [← InfinitePlace.comap_apply, hW]
        have h1 := (hC C val_fld_5594).2 W fun a l => by rw [hap]; exact hw a l
        rw [map_mul, hap, Real.log_mul hwc.ne' (InfinitePlace.pos_iff.2 hM).ne'] at h1
        have h_prod_ne_zero_hyp_6 : (0 : ℝ) < W.mult := Nat.cast_pos.2 W.mult_pos
        nlinarith
      · simp
    have hd : (finrank ℚ k : ℝ) * ∑ W : InfinitePlace L,
        (if W.comap (algebraMap k L) = w then (W.mult : ℝ) else 0) = finrank ℚ L * w.mult := by
      simpa [Finset.sum_ite_eq'] using hinf fun w' => if w' = w then (1 : ℝ) else 0
    have hw0 : (0 : ℝ) < finrank ℚ L * w.mult := mul_pos h_le_hyp_8228 (Nat.cast_pos.2 w.mult_pos)
    calc _ ≤ (finrank ℚ k : ℝ) / (finrank ℚ L * w.mult) * ∑ W : InfinitePlace L,
          -Real.log (w C.det) * (if W.comap (algebraMap k L) = w then (W.mult : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun W _ => hloc W) (by positivity)
      _ = _ := by
          rw [← Finset.mul_sum, div_mul_eq_mul_div, mul_left_comm, hd,
              mul_div_cancel_right₀ _ hw0.ne']

end Arithmetic2.RelativeForm

end

noncomputable section
namespace Arithmetic2.RelativeForm
open NumberField Module IsDedekindDomain Arithmetic2.AllDegreesForm

namespace WittSubspaceNs876

theorem witt_subspace_iff_of_fin_place_lem_8 {K : Type} [Field K] [NumberField K] (w : FinitePlace K) {x : K}
    (hx : x ≠ 0) :
    w x < 1 ↔ 0 < order w x := by
  have core_arithmetic_eq_lem_15176 : w.maximalIdeal.valuation K x ≠ 0 := by simpa using hx
  have hw : w x = WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal)
      (w.maximalIdeal.valuation K x) := by
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def]
  have hmono := WithZeroMulInt.toNNReal_strictMono
      (HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)
  rw [hw, order, Left.neg_pos_iff, WithZero.log_lt_iff_lt_exp core_arithmetic_eq_lem_15176, WithZero.exp_zero,
      ← NNReal.coe_one,
    NNReal.coe_lt_coe, ← map_one (WithZeroMulInt.toNNReal
        (HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal)),
    hmono.lt_iff_lt]

theorem matrix_linear_le_lem_14 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    {e : FinitePlace F → ℤ} (he : IsFinPlacePropPred10 k e) (P : FinitePlace F) : 1 ≤ e P := by
  obtain ⟨w, π, ⟨m, hm, hP⟩, hπ, hPe⟩ := he P
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    rintro rfl
    simp [order] at hπ
  have hw : w π < 1 := (witt_subspace_iff_of_fin_place_lem_8 w nat_deg_lt_fld_2).2 (by rw [hπ]; exact one_pos)
  have hlt : P (algebraMap k F π) < 1 := by
    rw [hP]
    exact pow_lt_one₀ (apply_nonneg w π) hw hm.ne'
  have h := (witt_subspace_iff_of_fin_place_lem_8 P ((map_ne_zero _).2 nat_deg_lt_fld_2)).1 hlt
  rw [hPe] at h
  exact h

theorem ideal_norm_ideal_le_of_fin_place_lem_14 {F : Type} [Field F] [NumberField F] (P : FinitePlace F) :
    (2 : ℝ) ≤ Ideal.absNorm P.maximalIdeal.asIdeal := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm P.maximalIdeal

theorem abs_le_of_fin_place_lem_2 (hR : WittSubspaceNs342) {k F : Type} [Field k] [NumberField k] [Field F]
    [NumberField F]
    [Algebra k F] {e : FinitePlace F → ℤ} (he : IsFinPlacePropPred10 k e) : {P | 2 ≤ e P}.Finite := by
  by_contra hT
  have diff_on_diff_exists_lem_8 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hT
    (⌈(finrank ℚ F * discrFinrankLogDef_4 F) / Real.log 2⌉₊ + 1)
  have hsum := hR k F s e (fun P _ => he P)
  have h_abs_hyp_36 : ∀ P ∈ s, Real.log 2 ≤ ((e P : ℝ) - 1) * Real.log
      (Ideal.absNorm P.maximalIdeal.asIdeal) := by
    intro P hP
    have h2 : (2 : ℝ) ≤ e P := by exact_mod_cast (hs hP : 2 ≤ e P)
    have hN := Real.log_le_log two_pos (ideal_norm_ideal_le_of_fin_place_lem_14 P)
    nlinarith
  have hle := Finset.card_nsmul_le_sum s _ _ h_abs_hyp_36
  rw [hcard, nsmul_eq_mul] at hle
  have hc := Nat.le_ceil ((finrank ℚ F * discrFinrankLogDef_4 F) / Real.log 2)
  rw [div_le_iff₀ diff_on_diff_exists_lem_8] at hc
  push_cast at hle
  nlinarith

end WittSubspaceNs876

open WittSubspaceNs876 in
theorem fin_place_abs_ne_zero_lem_6 : WittSubspaceNs876 := by
  intro hR k F _ _ _ _ _ d x₀ e hx0 hx1 he
  have hfin : ∀ z : F, z ≠ 0 → {P : FinitePlace F | P z ≠ 1}.Finite :=
    fun z hz => FinitePlace.hasFiniteMulSupport hz
  have hd : (d.factorial : F) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  have h1 : (1 - x₀ : F) ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  refine ((((hfin _ hd).union (hfin _ hx0)).union (hfin _ h1)).union
      (abs_le_of_fin_place_lem_2 hR he)).subset ?_
  intro P hP
  simp only [Function.mem_support, idealNormIdealLogDef_4] at hP
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  split_ifs at hP with core_arithmetic_eq_lem_3242 hc
  · right
    have coeff_ne_zero_of_val_lem : (e P : ℝ) ≠ 1 := by
      intro h
      apply hP
      rw [h]
      ring
    have h_le_hyp_2632 := matrix_linear_le_lem_14 he P
    have : e P ≠ 1 := fun h => coeff_ne_zero_of_val_lem (by exact_mod_cast h)
    omega
  · left
    by_cases hx : P x₀ = 1
    · exact Or.inr (fun h => hc ⟨hx, h⟩)
    · exact Or.inl (Or.inr hx)
  · left; left; left
    exact core_arithmetic_eq_lem_3242

end Arithmetic2.RelativeForm

end

noncomputable section
namespace Arithmetic2.RelativeForm
open NumberField Module Arithmetic2.One

namespace WittSubspaceNs346

private lemma sum_eq_of_mvpoly_poly_lem_60 {k : Type} [Field k] [NumberField k] {d s : ℕ} (t : Fin d → k)
    (c : Fin s → k)
    (v : Matrix (Fin s) (Fin d) k) (f : MvPolynomial (Fin d) ℚ) :
    polynomialRingsDef_630 t (fun l => ∑ b, c b * v b l) f = ∑ b, c b * polynomialRingsDef_630 t (v b) f := by
  simp only [polynomialRingsDef_630, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring

private lemma witt_subspace_le_of_inf_place_matrix_lem_4 {k F L ι : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] [Field L]
    [NumberField L] [Algebra k L] {d s e : ℕ} {x₀ : F} {v : Matrix (Fin s) (Fin d) k} {x : ι → k}
    {V : Matrix (Fin s) ι k} (ψ : Fin s → F →ₐ[k] L) (W : InfinitePlace L)
    (C : Matrix (Fin s) (Fin s) k)
    (hSB : ArtinGaloisNs2506) (hG : IsMatrixPropPred36 k d s e x₀ v x V)
    (hW : ∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) (b a : Fin s) :
    W (ψ a (MatrixLinearNs108 x₀ ((C * v) b))) ≤ (4 * d * 4 ^ d) ^ d * min (W (ψ a x₀)) (W (1 - ψ a x₀)) := by
  obtain ⟨hd, h0, h1, -, h_step_hyp_40584, h_step_hyp_22306⟩ := hG
  have artin_galois_le_lem_3434 : (C * v) b = fun l => ∑ b', C b b' * v b' l := by
    ext l
    simp [Matrix.mul_apply]
  obtain ⟨γ, hγ⟩ := h_step_hyp_40584 (C b)
  rw [← artin_galois_le_lem_3434] at hγ
  let w : AbsoluteValue F ℝ := W.1.comp (ψ a).toRingHom.injective
  have hw : ∀ z, w z = W (ψ a z) := fun z => rfl
  let τ : F →+* ℂ := W.embedding.comp (ψ a).toRingHom
  have hτ : ∀ z, w z = ‖τ z‖ := fun z => by
    rw [hw]
    exact (InfinitePlace.norm_embedding_eq W (ψ a z)).symm
  have diff_on_diff_exists_lem_8 : ∀ f ∈ linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      w (algebraMap k F (polynomialRingsDef_630 (coeffDef_90 k d x₀) ((C * v) b) f)) ≤ 1 := by
    intro f hf
    by_cases hz : MvPolynomial.aeval (coeffDef_90 k d x₀) f = 0
    · simp [polynomialRingsDef_630, hz]
    obtain ⟨l, -, hV⟩ := h_step_hyp_22306 f hf hz
    have hsum : polynomialRingsDef_630 (coeffDef_90 k d x₀) ((C * v) b) f = (C * V) b l / x l := by
      rw [artin_galois_le_lem_3434, sum_eq_of_mvpoly_poly_lem_60]
      simp only [← hV, Matrix.mul_apply, Finset.sum_div, mul_div_assoc]
    rw [hsum, hw, AlgHom.commutes]
    exact hW b l
  have hfac : max 1 (w (d.factorial : F))⁻¹ = 1 := by
    rw [hτ, map_natCast, Complex.norm_natCast]
    exact max_eq_left (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.factorial_pos d)))
  have key := (hSB k F w d x₀ ((C * v) b) γ hd h0 h1 hγ (Or.inr ⟨τ, hτ⟩) diff_on_diff_exists_lem_8).1
  rw [hfac, mul_one, hw, hw, hw, map_sub, map_one] at key
  exact key

end WittSubspaceNs346

open WittSubspaceNs346 in
theorem witt_subspace_le_lem_844 : WittSubspaceNs346 := by
  intro hSB h_step_hyp_27950 k F L ι _ _ _ _ _ _ _ _ d s e x₀ v x V ψ W C hG hW
  have hK : (0 : ℝ) ≤ (4 * d * 4 ^ d) ^ d := by positivity
  have diff_det_eq_of_matrix_lem_6 := h_step_hyp_27950 s ((W.embedding).mapMatrix (Matrix.of fun b a => ψ a (MatrixLinearNs108 x₀ ((C * v) b))))
    ((4 * d * 4 ^ d) ^ d) (fun a => min (W (ψ a x₀)) (W (1 - ψ a x₀))) hK fun b a => by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
          InfinitePlace.norm_embedding_eq]
      exact witt_subspace_le_of_inf_place_matrix_lem_4 ψ W C hSB hG hW b a
  rw [← RingHom.map_det, InfinitePlace.norm_embedding_eq, ← pow_mul] at diff_det_eq_of_matrix_lem_6
  exact diff_det_eq_of_matrix_lem_6

end Arithmetic2.RelativeForm

end

noncomputable section
namespace Arithmetic2.RelativeForm
open NumberField Module Arithmetic2.One

namespace WittSubspaceNs416

variable {k : Type} [Field k] {d s : ℕ}

theorem sum_eq_of_matrix_lem_122 (t : k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k) (b : Fin s) :
    t • (C * v) b = fun l => ∑ b', t * C b b' * v b' l := by
  funext l
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

theorem sum_eq_of_matrix_lem_84 {ι : Type} (C : Matrix (Fin s) (Fin s) k) (V : Matrix (Fin s) ι k) (x : ι → k)
    (b : Fin s)
    (l : ι) : (C * V) b l / x l = ∑ b', C b b' * (V b' l / x l) := by
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc]

variable [NumberField k] {F : Type} [Field F] [NumberField F] [Algebra k F]

theorem sum_eq_of_mvpoly_poly_lem_42 (t : Fin d → k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k)
    (b : Fin s)
    (f : MvPolynomial (Fin d) ℚ) :
    polynomialRingsDef_630 t ((C * v) b) f = ∑ b', C b b' * polynomialRingsDef_630 t (v b') f := by
  simp only [polynomialRingsDef_630, Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem witt_subspace_prop_of_fin_place_lem {L : Type} [Field L] [NumberField L] [Algebra k L] (hB : ArtinGaloisNs406)
    (ψ : F →ₐ[k] L)
    (W : FinitePlace L) (w : FinitePlace k) (P : FinitePlace F) (m : ℕ)
    (hW : CoreArithmeticModelNs2 (algebraMap k L) W w)
    (hψ : ∀ z, W (ψ z) = P z ^ m) : LiesOver2 P w := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h0 := hψ 0
      simp [h] at h0
    · exact h
  obtain ⟨w', m', hm', hw'⟩ := (hB k F (algebraMap k F)).1 P
  have hU : CoreArithmeticModelNs2 (algebraMap k L) W w' := ⟨m' * m, Nat.mul_pos hm' hm, fun z => by
    rw [← AlgHom.commutes ψ z, hψ, hw', pow_mul]⟩
  rw [(hB k L (algebraMap k L)).2.1 W w w' hW hU]
  exact ⟨m', hm', hw'⟩

end WittSubspaceNs416

open WittSubspaceNs416 in
theorem witt_subspace_eq_lem_3294 : WittSubspaceNs416 := by
  intro h_step_hyp_27950 hB k F L ι _ _ _ _ _ _ _ _ d s e x₀ v x V ψ IsLogPrimeEqPred W w P m C hG h_step_hyp_24002 hW hψ h_step_hyp_31524
  obtain ⟨-, -, -, -, h_step_hyp_40584, h_step_hyp_22306⟩ := hG
  have hentry : ∀ b a, P a (MatrixLinearNs108 x₀ ((C * v) b)) ≤
      Real.exp (IsLogPrimeEqPred (P a)) * min (P a x₀) (P a (1 - x₀)) := by
    intro b a
    obtain ⟨c, hc, polynomial_rings_eq_lem_148⟩ := h_step_hyp_31524 b
    refine h_step_hyp_24002 (P a) w ((C * v) b) c e (witt_subspace_prop_of_fin_place_lem hB (ψ a) W w (P a) (m a) hW (hψ a))
        (fun t => ?_) hc ?_
    · obtain ⟨γ, hγ⟩ := h_step_hyp_40584 fun b' => t * C b b'
      exact ⟨γ, by rwa [sum_eq_of_matrix_lem_122]⟩
    · intro f hf core_arithmetic_eq_zero_lem_46
      obtain ⟨l, hxl, hVl⟩ := h_step_hyp_22306 f hf core_arithmetic_eq_zero_lem_46
      have h1 : (C * V) b l / x l = polynomialRingsDef_630 (coeffDef_90 k d x₀) ((C * v) b) f := by
        rw [sum_eq_of_matrix_lem_84, sum_eq_of_mvpoly_poly_lem_42]
        simp only [hVl]
      have h2 := polynomial_rings_eq_lem_148 l
      rwa [h1, hxl] at h2
  have hna : IsNonarchimedean W.val := fun y z => W.add_le y z
  refine h_step_hyp_27950 L W.val s (Matrix.of fun b a => ψ a (MatrixLinearNs108 x₀ ((C * v) b)))
    (fun a => (Real.exp (IsLogPrimeEqPred (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a) hna fun b a => ?_
  change W (ψ a (MatrixLinearNs108 x₀ ((C * v) b))) ≤ _
  rw [hψ]
  exact pow_le_pow_left₀ (apply_nonneg _ _) (hentry b a) (m a)

end Arithmetic2.RelativeForm

end

noncomputable section
namespace Arithmetic2.RelativeForm
open NumberField

namespace WittSubspaceNs306

variable {F : Type} [Field F] [NumberField F]

theorem ideal_norm_ideal_eq_of_fin_place_lem_2 (P : FinitePlace F) {z : F} (hz : z ≠ 0) :
    P z = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z) := by
  have h0 : P.maximalIdeal.valuation F z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz
  conv_lhs => rw [← FinitePlace.mk_maximalIdeal P]
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ h0, WithZero.toAdd_unzero_eq_log, order, neg_neg]
  push_cast
  rfl

theorem ideal_norm_ideal_ne_of_fin_place_lem (P : FinitePlace F) : (1 : ℝ) < Ideal.absNorm P.maximalIdeal.asIdeal := by
  have h1 : Ideal.absNorm P.maximalIdeal.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact P.maximalIdeal.isPrime.ne_top
  have h0 : Ideal.absNorm P.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact P.maximalIdeal.ne_bot
  exact_mod_cast (by omega : 1 < Ideal.absNorm P.maximalIdeal.asIdeal)

theorem ideal_norm_ideal_le_of_fin_place_lem_10 (P : FinitePlace F) {y z : F} (hz : z ≠ 0) (h : P y < P z) :
    P y * Ideal.absNorm P.maximalIdeal.asIdeal ≤ P z := by
  by_cases hy : y = 0
  · rw [hy, map_zero, zero_mul]
    exact apply_nonneg P z
  have hN := ideal_norm_ideal_ne_of_fin_place_lem P
  rw [ideal_norm_ideal_eq_of_fin_place_lem_2 P hz, ideal_norm_ideal_eq_of_fin_place_lem_2 P hy] at h ⊢
  have hlt := (zpow_lt_zpow_iff_right₀ hN).mp h
  calc (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P y) * Ideal.absNorm
        P.maximalIdeal.asIdeal
      = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P y + 1) := by
        rw [zpow_add_one₀ (by positivity)]
    _ ≤ (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z) :=
        zpow_le_zpow_right₀ hN.le (by omega)

end WittSubspaceNs306

theorem witt_subspace_eq_lem_748 : WittSubspaceNs306 :=
  fun _ _ _ P => ⟨fun _ hz => WittSubspaceNs306.ideal_norm_ideal_eq_of_fin_place_lem_2 P hz, fun _ _ hz h =>
      WittSubspaceNs306.ideal_norm_ideal_le_of_fin_place_lem_10 P hz h⟩

end Arithmetic2.RelativeForm

end

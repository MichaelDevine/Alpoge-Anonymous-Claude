import Proofs.WittSubspace.FixedDegreeHypFinPlaceMatrix

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Arithmetic2.V Arithmetic2.AllDegreesForm Arithmetic2.RelativeForm
open AbcStatement (ht)

namespace WittSubspaceNs604
variable {F : Type} [Field F]

theorem witt_subspace_ne_zero_of_matrix_lem (hD : ArtinGaloisNs58) {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) F)
    (τ : Fin n ≃ ι) (i : Fin n) : (MatrixCardStruct M τ).2 i i ≠ 0 := by
  unfold MatrixCardStruct
  split_ifs with h
  · obtain ⟨Y, B, h_step_hyp_56102⟩ := hD F ι n M τ h
    have hF : PolynomialRingsNs46 M τ _ _ := Classical.epsilon_spec
      (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F => PolynomialRingsNs46 M τ p.1 p.2)
      ⟨(Y, B), h_step_hyp_56102⟩
    intro h0
    have h1 := hF.2.2.1 i
    rw [h0, zero_mul] at h1
    exact h i.succ h1.symm
  · simp

theorem log_eq_lem_140 (w : AbsoluteValue F ℝ) {X P u v : F} (hX : X ≠ 0) (hP : P ≠ 0) (hu : u ≠ 0)
    (core_arithmetic_eq_lem_15176 : v ≠ 0) (D N p q : ℕ) :
    Real.log (w (X ^ D * P ^ N / (u ^ p * v ^ q))) =
      D * Real.log (w X) + N * Real.log (w P) - (p * Real.log (w u) + q * Real.log (w v)) := by
  have hX' := (w.pos hX).ne'
  have hP' := (w.pos hP).ne'
  have hu' := (w.pos hu).ne'
  have hv' := (w.pos core_arithmetic_eq_lem_15176).ne'
  rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    Real.log_div (mul_ne_zero (pow_ne_zero _ hX') (pow_ne_zero _ hP'))
      (mul_ne_zero (pow_ne_zero _ hu') (pow_ne_zero _ hv')),
    Real.log_mul (pow_ne_zero _ hX') (pow_ne_zero _ hP'),
    Real.log_mul (pow_ne_zero _ hu') (pow_ne_zero _ hv'),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]

theorem sum_mem_lem_1938 {ι : Type} (s : Finset ι) (f a b c m : ι → ℝ) (D N p : ℝ)
    (h : ∀ i ∈ s, f i = D * a i + N * b i - c i + p * m i) :
    ∑ i ∈ s, f i = D * ∑ i ∈ s, a i + N * ∑ i ∈ s, b i - ∑ i ∈ s, c i + p * ∑ i ∈ s, m i := by
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

theorem log_eq_zero_of_fin_place_lem [NumberField F] {y : F} {T : Finset (FinitePlace F)}
    (h : Function.mulSupport (fun w : FinitePlace F => w y) ⊆ T) {w : FinitePlace F}
    (hw : w ∉ T) : Real.log (w y) = 0 := by
  have h1 : w y = 1 := by
    by_contra h'
    exact hw (h h')
  rw [h1, Real.log_one]

theorem witt_subspace_ne_zero_lem_26 {a b c e : ℝ} (he : 0 < e) (h : a + e * b ≤ c) : a / e + b ≤ c / e := by
  rw [div_add' _ _ _ he.ne', div_le_div_iff_of_pos_right he]
  linarith [mul_comm b e]

theorem witt_subspace_eq_lem_1358 {e N G D R X Y : ℝ} (he : e ≠ 0) :
    e * (N * (G / e) - D * (R / e) - X - Y) = N * G - D * R - e * X - e * Y := by
  field_simp

end WittSubspaceNs604

open WittSubspaceNs604 in
theorem witt_subspace_eq_lem_616 : WittSubspaceNs604 := by
  intro _ hD hG hM hE F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_le_hyp_8720, -, h_eq_hyp_7622, -, -, hK, -, -, -⟩ := id hP
  obtain ⟨hu, hinf, hfin, h_step_hyp_59630⟩ := id hK
  classical
  have hx : ∀ l, d.x l ≠ 0 := h_le_hyp_8720.ne_zero
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hX : (∏ l, d.x l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hx l
  have hb : ∀ f i, (d.matrixDef_744 ch f j).2 i i ≠ 0 := fun f i =>
    witt_subspace_ne_zero_of_matrix_lem hD _ _ i
  have h_le_hyp_8214 : ∀ f, (∏ i : Fin (s + r) with j.val ≤ i.val, (d.matrixDef_744 ch f j).2 i i) ≠ 0 :=
    fun f => Finset.prod_ne_zero_iff.2 fun i _ => hb f i
  have nat_deg_eq_of_mvpoly_poly_lem_12 : (0 : ℕ) < d.tensorLiouvilleDef_6 := Nat.ceil_pos.2 (Real.exp_pos _)
  have core_arithmetic_eq_lem_15176 : ∀ a, d.computableDef_40 a ≠ 0 := by
    intro a
    cases a
    · simp [WittSubspaceFactorsNs.computableDef_40]
    · simp [WittSubspaceFactorsNs.computableDef_40, nat_deg_eq_of_mvpoly_poly_lem_12.ne']
  have diff_on_diff_exists_lem_8 : ∀ (w : AbsoluteValue F ℝ) (f : φ), Real.log (w ((d.mvpolyPolyCoeffDef ch e).β (some j) f)) =
      d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.defect j - 1 : ℕ) : ℝ) *
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.matrixDef_744 ch f j).2 i i)) -
        ((ch.shape f).artin_galois_exists_lem_16 d.D d.W * Real.log (w (d.u (ch.shape f).real)) +
          d.power_2 j * Real.log (w (d.computableDef_40 (ch.shape f).real))) := by
    intro w f
    have h1 := log_eq_lem_140 w hX (h_le_hyp_8214 f) (hu (ch.shape f).real).1 (core_arithmetic_eq_lem_15176 (ch.shape f).real) d.D
      (d.T - 2 * d.defect j - 1) ((ch.shape f).artin_galois_exists_lem_16 d.D d.W) (d.power_2 j)
    have h2 : Real.log (w (∏ i : Fin (s + r) with j.val ≤ i.val, (d.matrixDef_744 ch f j).2 i i)) =
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.matrixDef_744 ch f j).2 i i)) := by
      rw [map_prod, Real.log_prod (fun i _ => (w.pos (hb f i)).ne')]
    rw [h2] at h1
    exact h1
  have h_step_hyp_6086 : ∀ v, ch.shape (d.finPlaceInfPlaceDef ch v) = d.inf_place_fld_8 v := fun v =>
    (hC.2.1 (d.inf_place_fld_8 v) (hinf v).1 _).1
  have h_step_hyp_8466 : ∀ w, ch.shape (d.finPlaceDef_4 ch w) = d.κ₁ w := fun w =>
    (hC.2.1 (d.κ₁ w) (hfin w).1 _).1
  have h_step_hyp_59410 : ∀ v : InfinitePlace F,
      Real.log (v ((d.mvpolyPolyCoeffDef ch e).β (some j) (d.finPlaceInfPlaceDef ch v))) =
        d.D * Real.log (v (∏ l, d.x l)) + ((d.T - 2 * d.defect j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (v ((d.matrixDef_744 ch (d.finPlaceInfPlaceDef ch v) j).2 i i)) -
          ((d.inf_place_fld_8 v).artin_galois_exists_lem_16 d.D d.W * Real.log (v (d.u true)) + d.power_2 j * -d.logDef_26) := by
    intro v
    have h1 := diff_on_diff_exists_lem_8 v.1 (d.finPlaceInfPlaceDef ch v)
    have h2 : v.1 (d.computableDef_40 true) = ((d.tensorLiouvilleDef_6 : ℕ) : ℝ)⁻¹ := by
      simp only [WittSubspaceFactorsNs.computableDef_40, ite_true, map_inv₀]
      exact congrArg _ (InfinitePlace.map_natCast v d.tensorLiouvilleDef_6)
    rw [h_step_hyp_6086 v, (hinf v).2.1, h2, Real.log_inv] at h1
    exact h1
  have h_step_hyp_42226 : ∀ w : FinitePlace F,
      Real.log (w ((d.mvpolyPolyCoeffDef ch e).β (some j) (d.finPlaceDef_4 ch w))) =
        d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.defect j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (w ((d.matrixDef_744 ch (d.finPlaceDef_4 ch w) j).2 i i)) -
          (d.κ₁ w).artin_galois_exists_lem_16 d.D d.W * Real.log (w (d.u false)) := by
    intro w
    have h1 := diff_on_diff_exists_lem_8 w.1 (d.finPlaceDef_4 ch w)
    have h2 : w.1 (d.computableDef_40 false) = 1 := by simp [WittSubspaceFactorsNs.computableDef_40]
    rw [h_step_hyp_8466 w, (hfin w).2.1, h2, Real.log_one, mul_zero, add_zero] at h1
    exact h1
  have h_fin_place_prod_eq_hyp_2 : (Function.mulSupport fun w : FinitePlace F => w (∏ l, d.x l)).Finite :=
    FinitePlace.mulSupport_finite hX
  have hbf : ∀ f i, (Function.mulSupport fun w : FinitePlace F =>
      w ((d.matrixDef_744 ch f j).2 i i)).Finite := fun f i => FinitePlace.mulSupport_finite (hb f i)
  let T : Finset (FinitePlace F) := S ∪ h_fin_place_prod_eq_hyp_2.toFinset ∪
    Finset.univ.biUnion fun f => Finset.univ.biUnion fun i => (hbf f i).toFinset
  have h_le_hyp_286 : Function.mulSupport (fun w : FinitePlace F => w (∏ l, d.x l)) ⊆ ↑T := fun w hw =>
    Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (h_fin_place_prod_eq_hyp_2.mem_toFinset.2 hw)))
  have h_le_hyp_12414 : ∀ f i, Function.mulSupport (fun w : FinitePlace F =>
      w ((d.matrixDef_744 ch f j).2 i i)) ⊆ ↑T := fun f i w hw =>
    Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (hbf f i).mem_toFinset.2 hw⟩⟩))
  have hST : S ⊆ T := fun w hw => Finset.mem_union_left _ (Finset.mem_union_left _ hw)
  have h_step_hyp_56098 : ∀ w ∉ S, (((d.κ₁ w).artin_galois_exists_lem_16 d.D d.W : ℕ) : ℝ) = 0 := by
    intro w hw
    simp [WittSubspaceNs8.artin_galois_exists_lem_16, (hfin w).2.2.1 hw]
  have hGf : ∀ w ∉ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixDef_744 ch (d.finPlaceDef_4 ch w) j).2 i i)) = 0 := fun w hw =>
    Finset.sum_eq_zero fun i _ => log_eq_zero_of_fin_place_lem (h_le_hyp_12414 _ i) hw
  have h_sum_hyp_158 : ∑ᶠ w : FinitePlace F,
      Real.log (w ((d.mvpolyPolyCoeffDef ch e).β (some j) (d.finPlaceDef_4 ch w))) =
      ∑ w ∈ T, Real.log (w ((d.mvpolyPolyCoeffDef ch e).β (some j) (d.finPlaceDef_4 ch w))) := by
    refine finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun h_mem_hyp_3222 => hw ?_
    beta_reduce
    rw [h_step_hyp_42226 w, log_eq_zero_of_fin_place_lem h_le_hyp_286 h_mem_hyp_3222, hGf w h_mem_hyp_3222,
      h_step_hyp_56098 w fun h => h_mem_hyp_3222 (hST h)]
    ring
  have h_sum_hyp_310 : ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixDef_744 ch (d.finPlaceDef_4 ch w) j).2 i i)) =
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.matrixDef_744 ch (d.finPlaceDef_4 ch w) j).2 i i)) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun h_mem_hyp_3222 => hw (hGf w h_mem_hyp_3222)
  have CoreArithmeticNs3744 := sum_mem_lem_1938 Finset.univ
    (fun v : InfinitePlace F => (v.mult : ℝ) *
      Real.log (v ((d.mvpolyPolyCoeffDef ch e).β (some j) (d.finPlaceInfPlaceDef ch v))))
    (fun v => (v.mult : ℝ) * Real.log (v (∏ l, d.x l)))
    (fun v => (v.mult : ℝ) * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (v ((d.matrixDef_744 ch (d.finPlaceInfPlaceDef ch v) j).2 i i)))
    (fun v => (v.mult : ℝ) * ((d.inf_place_fld_8 v).artin_galois_exists_lem_16 d.D d.W : ℕ) * Real.log (v (d.u true)))
    (fun v => (v.mult : ℝ)) d.D ((d.T - 2 * d.defect j - 1 : ℕ) : ℝ) (d.power_2 j * d.logDef_26)
    (fun v _ => by rw [h_step_hyp_59410 v]; ring)
  have E2 := sum_mem_lem_1938 T
    (fun w : FinitePlace F => Real.log (w ((d.mvpolyPolyCoeffDef ch e).β (some j) (d.finPlaceDef_4 ch w))))
    (fun w => Real.log (w (∏ l, d.x l)))
    (fun w => ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixDef_744 ch (d.finPlaceDef_4 ch w) j).2 i i)))
    (fun w => ((d.κ₁ w).artin_galois_exists_lem_16 d.D d.W : ℕ) * Real.log (w (d.u false)))
    (fun _ => 0) d.D ((d.T - 2 * d.defect j - 1 : ℕ) : ℝ) 0
    (fun w _ => by rw [h_step_hyp_42226 w]; ring)
  have primeZmodPrimeDef_2 : ∑ w ∈ T, ((d.κ₁ w).artin_galois_exists_lem_16 d.D d.W : ℕ) * Real.log (w (d.u false)) =
      ∑ w ∈ S, ((d.κ₁ w).artin_galois_exists_lem_16 d.D d.W : ℕ) * Real.log (w (d.u false)) :=
    (Finset.sum_subset hST fun w _ h_step_hyp_60128 => by rw [h_step_hyp_56098 w h_step_hyp_60128, zero_mul]).symm
  have PolynomialRingsNs606 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (∏ l, d.x l)) +
      ∑ w ∈ T, Real.log (w (∏ l, d.x l)) = 0 := by
    have h1 := congrArg Real.log (NumberField.prod_abs_eq_one hX)
    rw [finprod_eq_prod_of_mulSupport_subset _ h_le_hyp_286, Real.log_one,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (v.1.pos hX).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (w.1.pos hX).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (v.1.pos hX).ne'),
      Real.log_prod (fun w _ => (w.1.pos hX).ne')] at h1
    simpa only [Real.log_pow] using h1
  have CoreArithmeticNs2568 : d.wittSubspaceDef_534 ch j = -(∑ v : InfinitePlace F, (v.mult : ℝ) *
      ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (v ((d.matrixDef_744 ch (d.finPlaceInfPlaceDef ch v) j).2 i i)) +
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.matrixDef_744 ch (d.finPlaceDef_4 ch w) j).2 i i))) := by
    rw [WittSubspaceFactorsNs.wittSubspaceDef_534, h_sum_hyp_310]
  have ArtinGaloisNs896 : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_step_hyp_14068 : 0 ≤ logSumFinPlaceDef d S / finrank ℚ F := by
    refine div_nonneg (neg_nonneg.2 (Finset.sum_nonpos fun w _ => ?_)) hd.le
    exact Real.log_nonpos (w.1.nonneg _) (hfin w).2.2.2.1
  have hR1 : logSumFinPlaceDef d S / finrank ℚ F ≤ 2 * d.K * d.J := by
    rw [div_le_iff₀ hd]
    have h1 : logSumFinPlaceDef d S ≤ 2 * finrank ℚ F * ∑ l, ht (d.x l) :=
      hE F (Fin s ⊕ Fin r) d.K d.D d.W d.x d.J d.u d.inf_place_fld_8 d.κ₁ S hx hK
    have h2 := mul_le_mul_of_nonneg_left h_eq_hyp_7622 (show (0 : ℝ) ≤ 2 * finrank ℚ F by positivity)
    linarith
  have h_eq_hyp_1620 := witt_subspace_ne_zero_lem_26 hd (hG ‹_› hD F s r φ d k θ g 𝓛 c V A S ch hP hC j)
  have h_finrank_eq_hyp_24 := hM F s r φ d k θ g 𝓛 c V A S ch hP hC j hj (logSumFinPlaceDef d S / finrank ℚ F)
    (d.wittSubspaceDef_534 ch j / finrank ℚ F) h_step_hyp_14068 hR1 (by linarith [h_eq_hyp_1620])
  have h_eq_hyp_3040 := mul_le_mul_of_nonneg_left h_finrank_eq_hyp_24 hd.le
  rw [witt_subspace_eq_lem_1358 hd.ne'] at h_eq_hyp_3040
  have val_fld_3162 := congrArg (fun z : ℝ => (d.D : ℝ) * z) PolynomialRingsNs606
  have val_fld_5996 := congrArg (fun z : ℝ => ((d.T - 2 * d.defect j - 1 : ℕ) : ℝ) * z) CoreArithmeticNs2568
  simp only [mul_add, mul_zero, mul_neg] at val_fld_3162 val_fld_5996
  rw [infPlaceFinPlaceDef_2, h_sum_hyp_158, CoreArithmeticNs3744, E2, primeZmodPrimeDef_2, ArtinGaloisNs896]
  unfold logSumFinPlaceDef at h_eq_hyp_3040
  linarith

end Arithmetic2.FixedDegree

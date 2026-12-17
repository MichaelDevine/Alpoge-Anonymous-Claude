import Proofs.NumberField.NumberFieldPlaceMvpoly9

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module aux_sym_5167.V aux_sym_5167.aux_sym_10058 aux_sym_5167.AuxNs108
open aux_sym_4157 (ht)

namespace AuxNs3639
variable {F : Type} [Field F]

theorem ne_zero_of_matrix_lem_2 (hD : AuxNs277) {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) F)
    (τ : Fin n ≃ ι) (i : Fin n) : (aux_decl_115 M τ).2 i i ≠ 0 := by
  unfold aux_decl_115
  split_ifs with h
  · obtain ⟨Y, B, h_step_49671⟩ := hD F ι n M τ h
    have hF : AuxNs169 M τ _ _ := Classical.epsilon_spec
      (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F => AuxNs169 M τ p.1 p.2)
      ⟨(Y, B), h_step_49671⟩
    intro h0
    have h1 := hF.2.2.1 i
    rw [h0, zero_mul] at h1
    exact h i.succ h1.symm
  · simp

theorem log_lem_43 (w : AbsoluteValue F ℝ) {X P u v : F} (hX : X ≠ 0) (hP : P ≠ 0) (hu : u ≠ 0)
    (aux_sym_6589 : v ≠ 0) (D N p q : ℕ) :
    Real.log (w (X ^ D * P ^ N / (u ^ p * v ^ q))) =
      D * Real.log (w X) + N * Real.log (w P) - (p * Real.log (w u) + q * Real.log (w v)) := by
  have hX' := (w.pos hX).ne'
  have hP' := (w.pos hP).ne'
  have hu' := (w.pos hu).ne'
  have hv' := (w.pos aux_sym_6589).ne'
  rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    Real.log_div (mul_ne_zero (pow_ne_zero _ hX') (pow_ne_zero _ hP'))
      (mul_ne_zero (pow_ne_zero _ hu') (pow_ne_zero _ hv')),
    Real.log_mul (pow_ne_zero _ hX') (pow_ne_zero _ hP'),
    Real.log_mul (pow_ne_zero _ hu') (pow_ne_zero _ hv'),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]

theorem aux_lem_29532 {ι : Type} (s : Finset ι) (f a b c m : ι → ℝ) (D N p : ℝ)
    (h : ∀ i ∈ s, f i = D * a i + N * b i - c i + p * m i) :
    ∑ i ∈ s, f i = D * ∑ i ∈ s, a i + N * ∑ i ∈ s, b i - ∑ i ∈ s, c i + p * ∑ i ∈ s, m i := by
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

theorem log_eq_zero_of_number_field_place_lem [NumberField F] {y : F} {T : Finset (FinitePlace F)}
    (h : Function.mulSupport (fun w : FinitePlace F => w y) ⊆ T) {w : FinitePlace F}
    (hw : w ∉ T) : Real.log (w y) = 0 := by
  have h1 : w y = 1 := by
    by_contra h'
    exact hw (h h')
  rw [h1, Real.log_one]

theorem aux_le_lem_1066 {a b c e : ℝ} (he : 0 < e) (h : a + e * b ≤ c) : a / e + b ≤ c / e := by
  rw [div_add' _ _ _ he.ne', div_le_div_iff_of_pos_right he]
  linarith [mul_comm b e]

theorem aux_eq_lem_6413 {e N G D R X Y : ℝ} (he : e ≠ 0) :
    e * (N * (G / e) - D * (R / e) - X - Y) = N * G - D * R - e * X - e * Y := by
  field_simp

end AuxNs3639

open AuxNs3639 in
theorem aux_lem_6008 : AuxNs3639 := by
  intro _ hD hG hM hE F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_step_31185, -, h_step_43670, -, -, hK, -, -, -⟩ := id hP
  obtain ⟨hu, hinf, hfin, h_step_52772⟩ := id hK
  classical
  have hx : ∀ l, d.x l ≠ 0 := h_step_31185.ne_zero
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hX : (∏ l, d.x l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hx l
  have hb : ∀ f i, (d.matrixDef_282 ch f j).2 i i ≠ 0 := fun f i =>
    ne_zero_of_matrix_lem_2 hD _ _ i
  have h_step_29513 : ∀ f, (∏ i : Fin (s + r) with j.val ≤ i.val, (d.matrixDef_282 ch f j).2 i i) ≠ 0 :=
    fun f => Finset.prod_ne_zero_iff.2 fun i _ => hb f i
  have aux_sym_3318 : (0 : ℕ) < d.aux_sym_226 := Nat.ceil_pos.2 (Real.exp_pos _)
  have aux_sym_6589 : ∀ a, d.aux_sym_9852 a ≠ 0 := by
    intro a
    cases a
    · simp [aux_sym_3910.aux_sym_9852]
    · simp [aux_sym_3910.aux_sym_9852, aux_sym_3318.ne']
  have aux_sym_5417 : ∀ (w : AbsoluteValue F ℝ) (f : φ), Real.log (w ((d.aux_sym_77 ch e).β (some j) f)) =
      d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.aux_sym_3781 j - 1 : ℕ) : ℝ) *
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.matrixDef_282 ch f j).2 i i)) -
        ((ch.shape f).aux_sym_308 d.D d.W * Real.log (w (d.u (ch.shape f).real)) +
          d.aux_decl_196 j * Real.log (w (d.aux_sym_9852 (ch.shape f).real))) := by
    intro w f
    have h1 := log_lem_43 w hX (h_step_29513 f) (hu (ch.shape f).real).1 (aux_sym_6589 (ch.shape f).real) d.D
      (d.T - 2 * d.aux_sym_3781 j - 1) ((ch.shape f).aux_sym_308 d.D d.W) (d.aux_decl_196 j)
    have h2 : Real.log (w (∏ i : Fin (s + r) with j.val ≤ i.val, (d.matrixDef_282 ch f j).2 i i)) =
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.matrixDef_282 ch f j).2 i i)) := by
      rw [map_prod, Real.log_prod (fun i _ => (w.pos (hb f i)).ne')]
    rw [h2] at h1
    exact h1
  have h_step_5310 : ∀ v, ch.shape (d.placeDef_23 ch v) = d.aux_sym_6518 v := fun v =>
    (hC.2.1 (d.aux_sym_6518 v) (hinf v).1 _).1
  have h_step_7453 : ∀ w, ch.shape (d.placeDef_4 ch w) = d.κ₁ w := fun w =>
    (hC.2.1 (d.κ₁ w) (hfin w).1 _).1
  have h_step_52564 : ∀ v : InfinitePlace F,
      Real.log (v ((d.aux_sym_77 ch e).β (some j) (d.placeDef_23 ch v))) =
        d.D * Real.log (v (∏ l, d.x l)) + ((d.T - 2 * d.aux_sym_3781 j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (v ((d.matrixDef_282 ch (d.placeDef_23 ch v) j).2 i i)) -
          ((d.aux_sym_6518 v).aux_sym_308 d.D d.W * Real.log (v (d.u true)) + d.aux_decl_196 j * -d.logDef_37) := by
    intro v
    have h1 := aux_sym_5417 v.1 (d.placeDef_23 ch v)
    have h2 : v.1 (d.aux_sym_9852 true) = ((d.aux_sym_226 : ℕ) : ℝ)⁻¹ := by
      simp only [aux_sym_3910.aux_sym_9852, ite_true, map_inv₀]
      exact congrArg _ (InfinitePlace.map_natCast v d.aux_sym_226)
    rw [h_step_5310 v, (hinf v).2.1, h2, Real.log_inv] at h1
    exact h1
  have h_step_37242 : ∀ w : FinitePlace F,
      Real.log (w ((d.aux_sym_77 ch e).β (some j) (d.placeDef_4 ch w))) =
        d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.aux_sym_3781 j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (w ((d.matrixDef_282 ch (d.placeDef_4 ch w) j).2 i i)) -
          (d.κ₁ w).aux_sym_308 d.D d.W * Real.log (w (d.u false)) := by
    intro w
    have h1 := aux_sym_5417 w.1 (d.placeDef_4 ch w)
    have h2 : w.1 (d.aux_sym_9852 false) = 1 := by simp [aux_sym_3910.aux_sym_9852]
    rw [h_step_7453 w, (hfin w).2.1, h2, Real.log_one, mul_zero, add_zero] at h1
    exact h1
  have h_step_35875 : (Function.mulSupport fun w : FinitePlace F => w (∏ l, d.x l)).Finite :=
    FinitePlace.mulSupport_finite hX
  have hbf : ∀ f i, (Function.mulSupport fun w : FinitePlace F =>
      w ((d.matrixDef_282 ch f j).2 i i)).Finite := fun f i => FinitePlace.mulSupport_finite (hb f i)
  let T : Finset (FinitePlace F) := S ∪ h_step_35875.toFinset ∪
    Finset.univ.biUnion fun f => Finset.univ.biUnion fun i => (hbf f i).toFinset
  have h_step_1003 : Function.mulSupport (fun w : FinitePlace F => w (∏ l, d.x l)) ⊆ ↑T := fun w hw =>
    Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (h_step_35875.mem_toFinset.2 hw)))
  have h_step_44532 : ∀ f i, Function.mulSupport (fun w : FinitePlace F =>
      w ((d.matrixDef_282 ch f j).2 i i)) ⊆ ↑T := fun f i w hw =>
    Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (hbf f i).mem_toFinset.2 hw⟩⟩))
  have hST : S ⊆ T := fun w hw => Finset.mem_union_left _ (Finset.mem_union_left _ hw)
  have h_step_49668 : ∀ w ∉ S, (((d.κ₁ w).aux_sym_308 d.D d.W : ℕ) : ℝ) = 0 := by
    intro w hw
    simp [AuxNs38.aux_sym_308, (hfin w).2.2.1 hw]
  have hGf : ∀ w ∉ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixDef_282 ch (d.placeDef_4 ch w) j).2 i i)) = 0 := fun w hw =>
    Finset.sum_eq_zero fun i _ => log_eq_zero_of_number_field_place_lem (h_step_44532 _ i) hw
  have h_step_27898 : ∑ᶠ w : FinitePlace F,
      Real.log (w ((d.aux_sym_77 ch e).β (some j) (d.placeDef_4 ch w))) =
      ∑ w ∈ T, Real.log (w ((d.aux_sym_77 ch e).β (some j) (d.placeDef_4 ch w))) := by
    refine finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun h_step_41654 => hw ?_
    beta_reduce
    rw [h_step_37242 w, log_eq_zero_of_number_field_place_lem h_step_1003 h_step_41654, hGf w h_step_41654,
      h_step_49668 w fun h => h_step_41654 (hST h)]
    ring
  have h_step_48219 : ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixDef_282 ch (d.placeDef_4 ch w) j).2 i i)) =
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.matrixDef_282 ch (d.placeDef_4 ch w) j).2 i i)) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun h_step_41654 => hw (hGf w h_step_41654)
  have aux_sym_10280 := aux_lem_29532 Finset.univ
    (fun v : InfinitePlace F => (v.mult : ℝ) *
      Real.log (v ((d.aux_sym_77 ch e).β (some j) (d.placeDef_23 ch v))))
    (fun v => (v.mult : ℝ) * Real.log (v (∏ l, d.x l)))
    (fun v => (v.mult : ℝ) * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (v ((d.matrixDef_282 ch (d.placeDef_23 ch v) j).2 i i)))
    (fun v => (v.mult : ℝ) * ((d.aux_sym_6518 v).aux_sym_308 d.D d.W : ℕ) * Real.log (v (d.u true)))
    (fun v => (v.mult : ℝ)) d.D ((d.T - 2 * d.aux_sym_3781 j - 1 : ℕ) : ℝ) (d.aux_decl_196 j * d.logDef_37)
    (fun v _ => by rw [h_step_52564 v]; ring)
  have E2 := aux_lem_29532 T
    (fun w : FinitePlace F => Real.log (w ((d.aux_sym_77 ch e).β (some j) (d.placeDef_4 ch w))))
    (fun w => Real.log (w (∏ l, d.x l)))
    (fun w => ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixDef_282 ch (d.placeDef_4 ch w) j).2 i i)))
    (fun w => ((d.κ₁ w).aux_sym_308 d.D d.W : ℕ) * Real.log (w (d.u false)))
    (fun _ => 0) d.D ((d.T - 2 * d.aux_sym_3781 j - 1 : ℕ) : ℝ) 0
    (fun w _ => by rw [h_step_37242 w]; ring)
  have aux_sym_3736 : ∑ w ∈ T, ((d.κ₁ w).aux_sym_308 d.D d.W : ℕ) * Real.log (w (d.u false)) =
      ∑ w ∈ S, ((d.κ₁ w).aux_sym_308 d.D d.W : ℕ) * Real.log (w (d.u false)) :=
    (Finset.sum_subset hST fun w _ h_step_53232 => by rw [h_step_49668 w h_step_53232, zero_mul]).symm
  have aux_sym_2639 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (∏ l, d.x l)) +
      ∑ w ∈ T, Real.log (w (∏ l, d.x l)) = 0 := by
    have h1 := congrArg Real.log (NumberField.prod_abs_eq_one hX)
    rw [finprod_eq_prod_of_mulSupport_subset _ h_step_1003, Real.log_one,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (v.1.pos hX).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (w.1.pos hX).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (v.1.pos hX).ne'),
      Real.log_prod (fun w _ => (w.1.pos hX).ne')] at h1
    simpa only [Real.log_pow] using h1
  have aux_sym_6929 : d.aux_sym_5421 ch j = -(∑ v : InfinitePlace F, (v.mult : ℝ) *
      ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (v ((d.matrixDef_282 ch (d.placeDef_23 ch v) j).2 i i)) +
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.matrixDef_282 ch (d.placeDef_4 ch w) j).2 i i))) := by
    rw [aux_sym_3910.aux_sym_5421, h_step_48219]
  have aux_sym_3065 : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_step_12408 : 0 ≤ aux_decl_52 d S / finrank ℚ F := by
    refine div_nonneg (neg_nonneg.2 (Finset.sum_nonpos fun w _ => ?_)) hd.le
    exact Real.log_nonpos (w.1.nonneg _) (hfin w).2.2.2.1
  have hR1 : aux_decl_52 d S / finrank ℚ F ≤ 2 * d.K * d.J := by
    rw [div_le_iff₀ hd]
    have h1 : aux_decl_52 d S ≤ 2 * finrank ℚ F * ∑ l, ht (d.x l) :=
      hE F (Fin s ⊕ Fin r) d.K d.D d.W d.x d.J d.u d.aux_sym_6518 d.κ₁ S hx hK
    have h2 := mul_le_mul_of_nonneg_left h_step_43670 (show (0 : ℝ) ≤ 2 * finrank ℚ F by positivity)
    linarith
  have h_step_9445 := aux_le_lem_1066 hd (hG ‹_› hD F s r φ d k θ g 𝓛 c V A S ch hP hC j)
  have h_step_33369 := hM F s r φ d k θ g 𝓛 c V A S ch hP hC j hj (aux_decl_52 d S / finrank ℚ F)
    (d.aux_sym_5421 ch j / finrank ℚ F) h_step_12408 hR1 (by linarith [h_step_9445])
  have h_step_17374 := mul_le_mul_of_nonneg_left h_step_33369 hd.le
  rw [aux_eq_lem_6413 hd.ne'] at h_step_17374
  have aux_sym_5308 := congrArg (fun z : ℝ => (d.D : ℝ) * z) aux_sym_2639
  have aux_sym_9796 := congrArg (fun z : ℝ => ((d.T - 2 * d.aux_sym_3781 j - 1 : ℕ) : ℝ) * z) aux_sym_6929
  simp only [mul_add, mul_zero, mul_neg] at aux_sym_5308 aux_sym_9796
  rw [numberFieldPlaceLogDef_2, h_step_27898, aux_sym_10280, E2, aux_sym_3736, aux_sym_3065]
  unfold aux_decl_52 at h_step_17374
  linarith

end aux_sym_5167.AuxNs1036

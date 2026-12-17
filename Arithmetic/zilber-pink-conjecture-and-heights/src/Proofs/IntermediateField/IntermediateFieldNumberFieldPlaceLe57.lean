import Proofs.Matrix.MatrixDetLinearMap27
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq11

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_1874
open Filter Topology Matrix Complex aux_sym_9078 aux_sym_2832.aux_sym_7288 NumberField aux_sym_9078.aux_sym_6091.I
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_1184 auxDef_2809 aux_sym_7103 AuxNs2290)
open aux_sym_9078.aux_sym_3096 (aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 aux_sym_4958)
open aux_sym_9078.aux_sym_6091 (finsetCardDef_52 aux_sym_5701 complexExpDef_3 aux_sym_4323 mvpolyOptionDef mvpolyComplexDef_27 AuxNs32)
open aux_sym_9078.aux_sym_6091.R (aux_eq_lem_13595)
variable {g r M m n : ℕ}

theorem aux_decl_267 {k κ : Type} [Field k] [NumberField k] [Fintype κ] {x : κ → k} {η : ℝ} (h0 : 0 ≤ η)
    (h : ∀ i, IsIntegral ℤ (x i) ∧ ∀ φ : k →+* ℂ, ‖φ (x i)‖ ≤ Real.exp η) :
    Height.logHeight x ≤ Module.finrank ℚ k * η := by
  obtain rfl | x0 := eq_or_ne x 0
  · rw [Height.logHeight_zero]; positivity
  have : Nonempty κ := ⟨(Function.ne_iff.1 x0).choose⟩
  rw [Height.logHeight_eq_log_mulHeight, Real.log_le_iff_le_exp (Height.mulHeight_pos _),
    NumberField.mulHeight_eq x0, Real.exp_nat_mul, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  have f := finprod_induction (f := fun v : FinitePlace k => ⨆ i, v (x i)) (fun t : ℝ => 0 ≤ t ∧ t ≤ 1)
    ⟨zero_le_one, le_rfl⟩ (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩) fun v =>
    ⟨Real.iSup_nonneg fun i => apply_nonneg v _, ciSup_le fun i => by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one k v.maximalIdeal ⟨_, (h i).1⟩⟩
  have a : ∀ v : InfinitePlace k, 0 ≤ ⨆ i, v (x i) := fun v => Real.iSup_nonneg fun i => apply_nonneg v _
  refine (mul_le_of_le_one_right (Finset.prod_nonneg fun v _ => pow_nonneg (a v) _) f.2).trans
    (Finset.prod_le_prod₀ (fun v _ => pow_nonneg (a v) _) fun v _ => pow_le_pow_left₀ (a v) (ciSup_le fun i => ?_) _)
  rw [← InfinitePlace.norm_embedding_eq]
  exact (h i).2 v.embedding

theorem aux_lem_16339 (X : ℕ) : (2 : ℝ) ^ X ≤ Real.exp X := by
  rw [← mul_one (X : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X

theorem aux_lem_9406 {a b c R : Type} [Fintype b] [SeminormedRing R] {A : Matrix a b R} {B : Matrix b c R} {x y : ℝ}
    (h : aux_sym_5701 x A) (h' : aux_sym_5701 y B) : aux_sym_5701 (Fintype.card b * (x * y)) (A * B) := fun i j =>
  (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => (norm_mul_le _ _).trans
    (mul_le_mul (h i l) (h' l j) (norm_nonneg _) ((norm_nonneg _).trans (h i l)))).trans_eq (nsmul_eq_mul _ _))

theorem of_norm_lem_40 (R : Type) [NormedField R] : aux_sym_5701 1 (J (Fin g) R) := by
  rintro (i | i) (j | j) <;> simp [J, one_apply, apply_ite norm] <;> split_ifs <;> simp

theorem aux_le_lem_2341 (aux_sym_3185 : auxDef_11251) : ∃ K : ℕ, ∀ (T : aux_sym_3628 (g + r)) (c P : ℝ), auxDef_12497 c T → 1 ≤ P → aux_sym_5701 P (aux_sym_822 (aux_sym_358 T)) →
    (∀ i j, |(aux_sym_9323 T i j).im| ≤ P) → aux_sym_5701 (K * P) (aux_sym_8744 T) := by
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (aux_sym_6975 g) = q := ⟨_, rfl⟩
  refine ⟨q ^ 3 + q ^ 2 + q + 4, fun T c P h aux_sym_918 h1 h2 => ?_⟩
  have v : aux_sym_5701 1 (aux_sym_4028 T) := h.2.2.1
  have w := aux_lem_9406 h1 v
  have x : aux_sym_5701 (1 + Fintype.card (aux_sym_6975 g) * (P * 1)) (I • aux_sym_267 (aux_sym_4028 T) - aux_sym_267 (aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T)) := fun i j =>
    (norm_sub_le _ _).trans (add_le_add (by simpa [aux_sym_267] using v i j) ((norm_real _).trans_le (w i j)))
  have x' := aux_lem_9406 (A := _ᵀ) (fun i j => x j i) (of_norm_lem_40 ℂ)
  have y := aux_lem_9406 (aux_lem_9406 (A := _ᵀ) (fun i j => w j i) (of_norm_lem_40 ℝ)) v
  have y' := aux_lem_9406 (aux_lem_9406 (A := _ᵀ) (fun i j => v j i) (of_norm_lem_40 ℝ)) w
  rw [hq] at x x' y y'
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have := mul_le_mul_of_nonneg_left aux_sym_918 q0
  have := mul_nonneg (pow_nonneg q0 2) (zero_le_one.trans aux_sym_918)
  have := mul_nonneg (pow_nonneg q0 3) (zero_le_one.trans aux_sym_918)
  have o : ∀ (c : ℂ) (a b : Fin r), ‖c‖ = 1 → ‖(c • (1 : AuxNs4330 r ℂ)) a b‖ ≤ 1 := fun c a b h => by
    rw [Matrix.smul_apply, one_apply]; split_ifs <;> simp [h]
  rw [(aux_sym_3185 g r T h.1).2.2.1]
  intro i j
  rw [aux_sym_241, aux_sym_7739, reindex_apply, submatrix_apply]
  generalize (aux_sym_7858 g r).symm i = a, (aux_sym_7858 g r).symm j = b
  push_cast
  obtain a | a | a := a <;> obtain b | b | b := b
  exacts [((norm_real _).trans_le (h1 a b)).trans (by linarith), norm_zero.trans_le (by linarith),
    (x a b).trans (by linarith), ((norm_neg _).trans_le (x' a b)).trans (by linarith),
    (o _ a b (by simp)).trans (by linarith), ((norm_sub_le _ _).trans (add_le_add ((norm_mul _ _).trans_le
      (mul_le_mul (show ‖(2 * I : ℂ)‖ ≤ 2 by simp) ((norm_le_abs_re_add_abs_im _).trans (add_le_add (h.2.2.2 a b) (h2 a b)))
        (norm_nonneg _) zero_le_two)) ((norm_mul _ _).trans_le (mul_le_mul (show ‖(2 : ℂ)⁻¹‖ ≤ 2⁻¹ by simp)
      ((norm_real _).trans_le ((norm_sub_le _ _).trans (add_le_add (y a b) (y' a b)))) (norm_nonneg _)
        (by norm_num))))).trans (by linarith), norm_zero.trans_le (by linarith), norm_zero.trans_le (by linarith),
    (o _ a b (by simp)).trans (by linarith)]

theorem ne_zero_of_complex_lem_96 {I : aux_sym_6957 g r M m} {c₀ T T'} {s : Fin m → ℂ} (h : aux_sym_6738 I c₀ T T' s) (j) : cond j T' T ∈ aux_sym_10858 g r ∧
    aux_sym_2832.co M (cond j T' T) (none, c₀) ≠ 0 ∧ F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) (cond j T' T) = s ∘ cond j I.u' I.u :=
  j.rec ⟨h.1, h.2.2.1, funext fun c => (h.2.2.2.2.2 c).1.symm⟩
    ⟨h.2.1, h.2.2.2.1, funext fun c => (h.2.2.2.2.2 c).2.symm⟩

theorem aux_sym_4329 (aux_sym_1247 : AuxNs459) (aux_sym_10718 : aux_sym_7320.aux_sym_2249) (aux_sym_1654 : aux_sym_7320.aux_sym_6404) (f2 : aux_sym_2859.aux_sym_4354) (c1 : aux_sym_2859.AuxNs335) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251)
    (aux_sym_629 : auxDef_5463) (aux_sym_8407 : aux_sym_10729) {c 𝒯} (aux_sym_1573 : aux_sym_8606 g M c 𝒯) (b : DetComplexDerivStruct g r M 𝒯) (lc : numberFieldFinrankDef_75 (g + g) M) :
    ∃ C e : ℕ, ∀ (I : aux_sym_6957 g r M m) c₀ T T' (s : Fin m → ℂ) (k : AuxStruct297) [FiniteDimensional ℚ k] (D : ℂ) (η P : ℝ),
      aux_sym_6738 I c₀ T T' s → D ≠ 0 → 1 ≤ η → (∀ i, s i ∈ k ∧ D * s i ∈ k ∧ IsIntegral ℤ (D * s i) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (D * s i)‖ ≤ Real.exp η) → C * ((Module.finrank ℚ k + 1) * η + 1) ≤ P →
      (∃ N : ℕ, aux_sym_1601 (aux_sym_10014 ⊥ (aux_sym_2836 T T')) N ∧ (N : ℝ) ≤ P ^ e) ∧
        ∀ j, ∃ α : aux_sym_5458 (g + r), AuxNs3229 α ∧ aux_sym_5701 P (aux_sym_8744 (aux_sym_47 α.1 (cond j T' T))) := by
  obtain ⟨C1, H1⟩ := aux_sym_1654 g M c 𝒯 aux_sym_1573.base aux_sym_1573.red.1
  obtain ⟨h_step_48095, h1⟩ := exists_nat_ge C1
  obtain ⟨aux_sym_2246, H2⟩ := aux_sym_6938 b aux_sym_1573.base.card
  obtain ⟨K, aux_sym_7685⟩ := aux_le_lem_2341 (g := g) (r := r) aux_sym_3185
  obtain ⟨e, aux_sym_9913⟩ := lc (r + r)
  obtain ⟨π₁, π₂, hπ, -⟩ := (aux_sym_8407 g r).2 g r M
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (aux_sym_3063 (g + g) (r + r) M × aux_sym_3063 (g + g) (r + r) M) = q := ⟨_, rfl⟩
  refine ⟨K * (h_step_48095 + aux_sym_2246 + 1) + (2 * q + 2), e, fun I c₀ T T' s k _ D η P h aux_sym_1531 hη hs hP => ?_⟩
  have : NumberField k := ⟨⟩
  have d0 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have aux_sym_3836 : ∀ j c, aux_sym_2832.co M (cond j T' T) c = aux_sym_2832.co M (cond j T' T) (none, c₀) / D * (D * s (cond j I.u' I.u c)) :=
    fun j c => by
      rw [← show _ = s (cond j I.u' I.u c) from congrFun (ne_zero_of_complex_lem_96 h j).2.2 c, F.aux_sym_138, ← mul_assoc,
        div_mul_cancel₀ _ aux_sym_1531, mul_div_cancel₀ _ (ne_zero_of_complex_lem_96 h j).2.1]
  have n0 := fun j => div_ne_zero (ne_zero_of_complex_lem_96 h j).2.1 aux_sym_1531
  have aux_sym_10280 := mul_le_mul_of_nonneg_left hη d0.le
  obtain ⟨E, hE⟩ : ∃ E, (Module.finrank ℚ k + 1) * η + 1 = E := ⟨_, rfl⟩
  have aux_sym_5432 : 1 ≤ E := by linarith
  rw [hE] at hP
  push_cast at hP
  refine ⟨?_, fun j => ?_⟩
  · let a : aux_sym_3063 (g + g) (r + r) M → k := fun c =>
      ⟨D * s (I.u (π₁ c)) * (D * s (I.u' (π₂ c))), mul_mem (hs _).2.1 (hs _).2.1⟩
    have ha : ∀ c, IsIntegral ℤ (a c) ∧ ∀ φ : k →+* ℂ, ‖φ (a c)‖ ≤ Real.exp (η + η) := fun c =>
      ⟨(isIntegral_algHom_iff (algebraMap k ℂ).toIntAlgHom Subtype.val_injective).1
        ((hs _).2.2.1.mul (hs _).2.2.1), fun φ => by
        obtain ⟨σ, e⟩ := aux_sym_2859.ring_hom_complex_eq_of_intermediate_field_lem c1 k φ.toRatAlgHom
        rw [← show σ (_ * _) = φ (a c) from e (a c), map_mul, norm_mul, Real.exp_add]
        exact mul_le_mul ((hs _).2.2.2 σ) ((hs _).2.2.2 σ) (norm_nonneg _) (Real.exp_nonneg _)⟩
    obtain ⟨N, n1, aux_sym_6544⟩ := aux_sym_9913 (aux_sym_2836 T T') k (fun i => a i.1 / a i.2) ⟨((aux_sym_629 g r g r).1 _ _).1.2 ⟨h.1, h.2.1⟩,
      h.2.2.2.2.1 ▸ (hs _).1, fun i => by
        have : ∀ c, aux_sym_2832.co M (aux_sym_2836 T T') c = _ * _ * (a c : ℂ) := fun c => (hπ T h.1 T' h.2.1 c).trans
          ((congrArg₂ _ (aux_sym_3836 false _) (aux_sym_3836 true _)).trans (mul_mul_mul_comm _ _ _ _))
        rw [aux_sym_638, this, this, mul_div_mul_left _ _ (mul_ne_zero (n0 false) (n0 true))]
        rfl⟩
    have t0 : 0 ≤ ht fun i : _ × _ => a i.1 / a i.2 :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) d0.le
    have t1 : (ht fun i : _ × _ => a i.1 / a i.2) ≤ q * (η + η) := (div_le_iff₀ d0).2 ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => (Height.logHeight₁_div_eq_logHeight _ _).trans_le (aux_decl_267 (by linarith)
        (Fin.forall_fin_two.2 ⟨ha _, ha _⟩))).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ, hq]; ring))
    refine ⟨N, n1, aux_sym_6544.trans (pow_le_pow_left₀ (by positivity) ?_ e)⟩
    have := mul_le_mul_of_nonneg_left (show η ≤ E by linarith) q.cast_nonneg
    have : 0 ≤ K * (h_step_48095 + aux_sym_2246 + 1) * E := by positivity
    linarith
  · obtain ⟨t1, t2, -⟩ := ne_zero_of_complex_lem_96 h j
    replace aux_sym_3836 := aux_sym_3836 j
    replace n0 := n0 j
    generalize cond j T' T = T₀, cond j I.u' I.u = u at t1 t2 aux_sym_3836 n0
    have nu : ∀ c, aux_sym_9136 M (aux_sym_358 T₀) c = _ := fun c => (((aux_sym_8407 g r).1 T₀ t1).2.2.2 M (none, c)).2.symm.trans (aux_sym_3836 _)
    obtain ⟨α, a1, a2⟩ := (aux_sym_9946 g r).2.2.2.2.2.2 c aux_sym_1573.red.2 T₀ t1
    obtain ⟨-, -, ⟨γ, a3⟩, aux_sym_6438⟩ := aux_lem_22877 aux_sym_1247 aux_sym_1112 aux_sym_9946 a1 t1
    obtain ⟨aux_sym_7635, aux_sym_4725⟩ := (aux_sym_10718 g γ (aux_sym_358 T₀)).2 M c 𝒯 k aux_sym_1573.base aux_sym_1573.aux_sym_5190.1 ⟨t1.2, ‹_›, 
      (h.2.2.2.2.1 ▸ (hs I.ζ).1 : aux_sym_7288.aux_sym_9820 M ∈ k), fun c c' => by
      rw [aux_sym_177, nu, nu, mul_div_mul_left _ _ n0]
      exact div_mem (hs _).2.1 (hs _).2.1⟩
    have aux_sym_8407 := H1 _ k η (a3 ▸ a2.2.1) aux_sym_7635 (aux_sym_4725 η ⟨by linarith, _, inv_ne_zero n0, fun c => by
      rw [nu, inv_mul_cancel_left₀ n0]; exact (hs _).2⟩)
    have aux_sym_6691 := H2 T₀ t1 (aux_sym_2832.co M T₀ · ≠ 0) E aux_sym_5432 ((b.off _ t1).1.imp fun U h =>
      ⟨h.1, Finset.prod_ne_zero_iff.1 h.2⟩) (b.off _ t1).2 fun c hc c' => by
        rw [aux_sym_3836 c, aux_sym_3836 c', norm_mul, norm_mul _ (D * _), mul_left_comm]
        refine mul_le_mul_of_nonneg_left (((hs _).2.2.2 (RingEquiv.refl ℂ)).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (f2 k _ η (hs _).2.1 (right_ne_zero_of_mul (aux_sym_3836 c ▸ hc)) (by linarith)
            (hs _).2.2.1 (hs _).2.2.2) (Real.exp_nonneg _)))) (norm_nonneg _)
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
    rw [hE, ← a3] at aux_sym_8407
    have := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans aux_sym_5432)
    have : 0 ≤ h_step_48095 * E := by positivity
    have : 0 ≤ aux_sym_2246 * E := by positivity
    have : 0 ≤ q * E := by positivity
    exact ⟨α, a1, fun x y => (aux_sym_7685 _ c ((h_step_48095 + aux_sym_2246 + 1) * E) a2 (by linarith) (fun i j => (aux_sym_8407 i j).trans (by linarith))
      (fun i j => aux_sym_6438 i j ▸ (aux_sym_6691 i j).trans (by linarith)) x y).trans (by linarith)⟩

section
variable {L : Type} [Field L] [CharZero L] {C X Z N : ℕ} {S : Fin m → ℂ} {T : Fin (n + 1) → L} {ξ : Fin m → L}
  {ev : aux_sym_4464 T →+* ℂ} {I : aux_sym_6957 g r M m} {t : aux_sym_7292 g r M}

theorem aux_lem_7882 [IsAlgClosed L] (p1 : aux_sym_3096.aux_sym_918) (h3 : aux_sym_3096.aux_sym_5587) (aux_sym_5412 : AuxNs400 S X Z T ξ ev N) (φ : aux_sym_4464 T →+* ℂ) {W : ℝ}
    (hW : 0 ≤ W) (h : complexExpDef_3 W (aux_sym_4323 fun i => val φ (T i))) : ∃ (k : AuxStruct297) (D : ℂ), FiniteDimensional ℚ k ∧
      Module.finrank ℚ k ≤ X ^ m ∧ D ≠ 0 ∧ ∀ i, val φ (ξ i) ∈ k ∧ D * val φ (ξ i) ∈ k ∧ IsIntegral ℤ (D * val φ (ξ i)) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (D * val φ (ξ i))‖ ≤ Real.exp (X + 2 * (X * W)) := by
  obtain ⟨q, a, q0, aux_sym_1323, ha⟩ := h
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by rw [← (ha _).2]; simp [aux_sym_4323]
  have aux_sym_6589 : ∀ i, val φ (N * ξ i) = N * val φ (ξ i) := fun i => by
    rw [aux_sym_3096.aux_lem_585 φ (natCast_mem _ N) (aux_mem_lem_80 aux_sym_5412 i), aux_sym_3096.aux_eq_lem_4]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * val φ (ξ i))) ∧
      (minpoly ℚ ((q : ℂ) ^ X * (N * val φ (ξ i)))).natDegree ≤ X := fun i => by
    obtain ⟨P, a1, a2, a3, aux_sym_6438⟩ := h3 _ L T aux_sym_5412.basis _ (aux_sym_5412.hs i).1
    have aux_sym_6135 := aux_sym_6091.R.aux_sym_8601 φ (aux_sym_5412.hs i).aux_sym_6480 (P := P) (by
      rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
    simp only [hT, aux_sym_6589] at aux_sym_6135
    have := AuxNs6879.poly_complex_le_of_mvpoly_lem a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (aux_sym_6438 _ _ (one_le_pow₀ one_le_two) (aux_sym_5412.hs i) k)).1) _ aux_sym_6135
    exact ⟨this.1, this.2.trans (a2 ▸ aux_sym_6091.R.aux_sym_2988 aux_sym_5412 i)⟩
  obtain ⟨k, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := AuxNs6879.finrank_lem_8 _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast aux_sym_5412.pos.ne')
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  refine ⟨k, _, aux_sym_5336, by simpa using aux_sym_5555, s0, fun i => ⟨?_, ?_⟩⟩
  · have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (aux_sym_3657 i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  rw [mul_assoc]
  refine ⟨aux_sym_3657 _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
  have aux_sym_8367 : ∀ x ∈ aux_sym_4464 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
    rw [aux_sym_3096.aux_lem_9595 _ hx, aux_sym_3096.aux_lem_9595 _ hx]; rfl
  have aux_sym_8407 := (aux_sym_5412.hs i).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
    rw [aux_sym_8367 _ (aux_sym_3096.aux_sym_1568 T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
    exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
  rw [aux_sym_8367 _ (aux_sym_5412.hs _).aux_sym_6480, aux_sym_6589] at aux_sym_8407
  have aux_sym_6691 := aux_lem_16339 X
  rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
    Real.exp_add, Real.exp_nat_mul, mul_comm]
  exact mul_le_mul (aux_sym_8407.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)

omit [CharZero L] in
theorem of_ring_hom_complex_lem_68 (h : Is I C X ξ t) (a1 : ∀ i, ξ i ∈ aux_sym_4464 T) (φ : aux_sym_4464 T →+* ℂ) : Is I C X (fun i => val φ (ξ i)) t := by
  lift ξ to Fin m → aux_sym_4464 T using a1
  have K : ∀ a b : aux_sym_4464 T, (a : L) = b → φ a = φ b := fun a b e => congrArg φ (Subtype.ext e)
  simp only [aux_sym_3096.aux_sym_12]
  obtain ⟨U, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · obtain ⟨q, h1, h2, h3, h4⟩ := h
    exact ⟨q, by simpa using K (ξ I.χ * ∏ c ∈ U, ξ (I.u c)) 1 (by push_cast; exact h1),
      by simpa using K (ξ I.χ' * ∏ c ∈ U, ξ (I.u' c)) 1 (by push_cast; exact h2), by simpa using K _ (_ - _) h3,
      fun c => by simpa using K (_ - _) (_ * _) (h4 c)⟩
  · obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, h1, h2, h3, h4, q⟩ := h
    exact ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, K _ _ h1, fun c => K _ _ (h2 c), fun c hc => (K _ 0 (h3 c hc)).trans (map_zero φ), fun c hc =>
      ⟨(map_pow φ _ _).symm.trans ((K _ _ (by exact (h4 c hc).1)).trans ((map_mul φ _ _).trans
        (congrArg (· * _) (map_pow φ _ _)))), by simpa using K (ξ _ * ξ _) 1 (h4 c hc).2⟩, q⟩

theorem aux_sym_3679 (D : AuxStruct54 I C t S X Z T ξ ev N) (J : MvPolynomial (Fin (n + 1)) ℤ) : ∃ A : ℝ, ∀ p ∈ aux_sym_6091.I.aux_sym_7939 T ξ,
    MvPolynomial.eval p.1 (mvpolyComplexDef_27 (mvpolyOptionDef J)) ≠ 0 → Is I C X p.2 t ∧ p.2 I.z ≠ 0 ∧ ∀ R, 1 ≤ R → ‖p.1‖ ≤ Real.exp R →
      (∀ i, ‖p.2 i‖ ≤ Real.exp (2 * X * R)) ∧
        (Real.exp (-R) ≤ ‖MvPolynomial.eval p.1 (mvpolyComplexDef_27 (mvpolyOptionDef J))‖ → |Real.log ‖p.2 I.z‖| ≤ A * R) := by
  obtain ⟨Y, hY⟩ := (eventually_filter_of_mvpoly_lem_7 J).exists
  obtain ⟨Q, hQ, e⟩ := D.div
  have a1 := aux_mem_lem_80 D.mod
  refine ⟨2 * X + X * (2 * X) + 2 * Y + 1, ?_⟩
  rintro ⟨_, s⟩ ⟨φ, rfl, h2⟩ h
  obtain rfl : s = _ := funext h2
  rw [mvpoly_aeval_eq_of_complex_lem_8, map_mul, MvPolynomial.aeval_X, e, aux_sym_3096.aux_lem_585 φ (a1 _) (aux_sym_3096.aux_sym_8037 _ a1 Q), aux_sym_3096.aux_sym_10227 φ a1] at h ⊢
  have z := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  refine ⟨of_ring_hom_complex_lem_68 D.ty a1 φ, z, fun R hR hw => ?_⟩
  have k : ∀ {x y : ℝ} (a : ℕ), x ≤ 2 ^ a * Real.exp y ^ a → x ≤ Real.exp (a * R + a * y) := fun a h => h.trans (by
    rw [Real.exp_add, Real.exp_nat_mul _ a, Real.exp_nat_mul _ a]
    gcongr
    linarith [Real.add_one_le_exp R])
  have aux_sym_7579 := zero_le_one.trans hR
  have t1 : ∀ i, ‖val φ (T i)‖ ≤ Real.exp R := fun i => le_trans (by
    simpa [aux_sym_4323] using norm_le_pi_norm (aux_sym_4323 fun i => val φ (T i)) (finSuccEquiv n i)) hw
  have t2 : ∀ i, ‖val φ (ξ i)‖ ≤ Real.exp (2 * X * R) := fun i =>
    (k X (norm_le_of_ring_hom_complex_lem_18 D.mod φ (Real.one_le_exp aux_sym_7579) t1 i)).trans_eq (by ring_nf)
  refine ⟨t2, fun h' => ?_⟩
  rw [norm_mul, norm_mul] at h'
  replace h' := h'.trans (mul_le_mul (mul_le_mul_of_nonneg_left (k X (hQ _ _ (Real.one_le_exp (by positivity)) t2))
    (norm_nonneg _)) (k Y (hY _ _ (Real.one_le_exp aux_sym_7579) t1)) (norm_nonneg _) (by positivity))
  rw [← Real.exp_log (norm_pos_iff.2 z), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp] at h'
  have := (Real.log_le_iff_le_exp (norm_pos_iff.2 z)).2 (t2 _)
  have : 0 ≤ X * R := by positivity
  have : 0 ≤ X * (X * R) := by positivity
  have : 0 ≤ Y * R := by positivity
  exact abs_le.2 ⟨by linarith, by linarith⟩

end

theorem aux_eq_lem_12605 (G : ℕ) : ∃ (R : Type) (_ : Monoid R) (_ : Fintype R) (f : aux_sym_5458 G →* R),
    ∀ γ, f γ = 1 → AuxNs1940 32 γ.1 1 :=
  ⟨_, _, inferInstance, (AuxNs6879.aux_sym_7793 32).toMonoidHom.comp (symplecticGroup (Fin G) ℤ).subtype, fun _ h =>
    AuxNs6879.aux_iff_lem_1224.2 (h.trans (map_one _).symm)⟩

theorem aux_sym_229 (aux_sym_1247 : AuxNs459) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (aux_sym_725 : aux_sym_5475.aux_sym_8014) (c0 : aux_sym_5475.AuxNs195) (ci : aux_sym_5475.complexAnalyticDerivDef_5) (c2 : aux_sym_5475.auxDef_11752) (aux_sym_1112 : auxDef_12460)
    (aux_sym_9946 : auxDef_13014) (aux_sym_629 : auxDef_5463) (aux_sym_8407 : aux_sym_10729) {𝒯} (b : DetComplexDerivStruct g r M 𝒯) {R : Type} [Monoid R] [Fintype R]
    {f : aux_sym_5458 (aux_sym_4202 g r) →* R} (hf : ∀ γ, f γ = 1 → AuxNs1940 32 γ.1 1) {X a : ℕ} {I : aux_sym_6957 g r M m} {c₀ h}
    {Q : AuxNs2290 (Option (Fin n)) (Fin m)} {𝒟} (aux_sym_4257 : Q.h = h ^ (a + 1)) (aux_sym_9620 : ∀ k, (Q.P k).natDegree ≤ X) (B : AuxNs2654 Q 𝒟)
    (hD : ∀ p ∈ 𝒟, MvPolynomial.eval p.1 h ≠ 0 → ∃ T T', aux_sym_6738 I c₀ T T' p.2) {w s T T'} (h0 : (w, s) ∈ 𝒟)
    (h1 : MvPolynomial.eval w h ≠ 0) (h2 : aux_sym_6738 I c₀ T T' s) : ∃ (𝒮 : Set (TM g r n m)) (Γ : Subgroup (aux_sym_5458 (aux_sym_4202 g r)))
      (ρ : Bool → Γ →* aux_sym_5458 (g + r)),
      aux_sym_5475.MvpolySubgroupComplexStruct6 h 𝒮 Γ ∧ IsConnected 𝒮 ∧ aux_sym_6091.subgroupFinsetCardDef (X ^ m * Fintype.card R : ℕ) 𝒮 Γ ∧
      (∀ γ : Γ, γ.1.1 = aux_sym_5776 (ρ false γ).1 (ρ true γ).1 ∧ AuxNs1940 4 γ.1.1 1 ∧ ∀ j, AuxStruct23 M (ρ j γ)) ∧
      (∀ p ∈ 𝒮, (p.1, p.2.2) ∈ 𝒟 ∧ sym p.2.1 = aux_sym_2836 (aux_sym_2646 false p.2.1) (aux_sym_2646 true p.2.1) ∧
        aux_sym_6738 I c₀ (aux_sym_2646 false p.2.1) (aux_sym_2646 true p.2.1) p.2.2) ∧
      ∃ p ∈ 𝒮, p.1 = w ∧ aux_sym_2646 false p.2.1 = T ∧ aux_sym_2646 true p.2.1 = T' ∧ p.2.2 = s := by
  obtain ⟨φ, f1, f2, aux_sym_2616⟩ := aux_sym_3228 aux_sym_1247 aux_sym_4350 aux_sym_1112 aux_sym_9946 aux_sym_629 fun γ h => ((b.mem γ).1 h).1
  have on : ∀ {T T' s}, aux_sym_6738 I c₀ T T' s → ∀ j, aux_sym_7508 {v | sym v ∈ aux_sym_10858 g r} (fun v => aux_sym_2832.co M (sym v)) (none, c₀)
      (aux_sym_1184 (cond j T' T)) (s ∘ cond j I.u' I.u) := fun h j => by
    have := ne_zero_of_complex_lem_96 h j
    rwa [← aux_eq_lem_13595 this.1.1] at this
  obtain ⟨c, tr⟩ := AuxNs334 (aux_sym_3790 aux_sym_1247 aux_sym_4350 aux_sym_725 aux_sym_1112 aux_sym_9946 aux_sym_8407 b) c0 ci h_step_14905 B aux_sym_4257 complex_analytic_lem_79 (π := fun v j => aux_sym_1184 (aux_sym_2646 j v))
    (continuous_pi fun j => continuous_lem_37 _) (fun v => funext fun j => by rw [aux_eq_lem_10702 aux_sym_4350, ((aux_sym_4350 _).2.1 _).1]) φ aux_sym_2616
    (u := fun j => cond j I.u' I.u) fun p hp h j => (hD p hp h).elim fun _ h => h.elim fun _ h => ⟨_, on h j⟩
  have p0 : (w, aux_sym_180 fun j => aux_sym_1184 (cond j T' T), s) ∈ aux_sym_7370 _ _ _ aux_sym_180 h 𝒟 fun j => cond j I.u' I.u :=
    ⟨h1, h0, _, rfl, on h2⟩
  obtain ⟨Γ, g1, g2, aux_sym_8244⟩ := aux_sym_23 c2 h_step_14905 c tr f (N := X ^ m) (fun w => (aux_sym_3750 Q aux_sym_9620 w).imp fun F h =>
      ⟨by simpa using h.1, fun q hq => h.2 (by rw [aux_sym_4257, map_pow]; exact pow_ne_zero _ hq.1) _ (B.root _ hq.2.1)⟩) p0
  obtain ⟨l, hl⟩ : ∃ l : Γ →* (Bool → aux_sym_5353 g r M), ∀ γ, φ (l γ) = γ.1 :=
    ⟨(MonoidHom.ofInjective f1).symm.toMonoidHom.comp (Subgroup.inclusion (g1.trans inf_le_left)),
      fun γ => MonoidHom.apply_ofInjective_symm f1 ⟨γ.1, (g1 γ.2).1⟩⟩
  have e0 := aux_eq_lem_10702 aux_sym_4350 fun j => aux_sym_1184 (cond j T' T)
  refine ⟨_, Γ, fun j => (aux_sym_5353 g r M).subtype.comp ((Pi.evalMonoidHom _ j).comp l), g2,
    isConnected_connectedComponentIn_iff.2 p0, aux_sym_8244, fun γ => ?_, fun p hp => ?_, _, mem_connectedComponentIn p0, rfl,
    (e0 false).trans (aux_eq_lem_13595 h2.1.1), (e0 true).trans (aux_eq_lem_13595 h2.2.1.1), rfl⟩
  · have e : γ.1.1 = aux_sym_5776 (l γ false).1.1 (l γ true).1.1 :=
      (congrArg Subtype.val (hl γ)).symm.trans (f2 _)
    have k : AuxNs1940 32 γ.1.1 1 := hf _ (g1 γ.2).2
    have k' := aux_lem_17456 ((congrArg (AuxNs1940 32 · 1) e).mp k)
    exact ⟨e, AuxNs6879.aux_sym_2711.aux_sym_339 k (by norm_num), Bool.forall_bool.2 ⟨⟨(l γ false).2, k'.1⟩, (l γ true).2, k'.2⟩⟩
  · obtain ⟨a1, a2, v, e, o⟩ := connectedComponentIn_subset _ _ hp
    obtain ⟨_, _, a3⟩ := hD _ a2 a1
    simp only [e, aux_eq_lem_10702 aux_sym_4350, aux_eq_lem_8271 aux_sym_4350, true_and]
    exact ⟨a2, Set.mem_setOf.1 (o false).1, Set.mem_setOf.1 (o true).1, (o false).2.1, (o true).2.1, a3.2.2.2.2.1, fun c =>
      ⟨(congrFun (o false).2.2 c).symm, (congrFun (o true).2.2 c).symm⟩⟩

theorem aux_lem_19650 (aux_sym_1247 : AuxNs459) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (aux_sym_725 : aux_sym_5475.aux_sym_8014) (c0 : aux_sym_5475.AuxNs195) (ci : aux_sym_5475.complexAnalyticDerivDef_5) (c2 : aux_sym_5475.auxDef_11752) (p1 : aux_sym_3096.aux_sym_918)
    (aux_sym_6249 : aux_sym_3096.auxDef_10730) (h3 : aux_sym_3096.aux_sym_5587) (dq : aux_sym_6091.aux_sym_8132) (re : aux_sym_6091.auxDef_3761) (aux_sym_2835 : aux_sym_6091.auxDef_8563) (op : aux_sym_6091.auxDef_13882) (aux_sym_10718 : aux_sym_7320.aux_sym_2249) (aux_sym_1654 : aux_sym_7320.aux_sym_6404)
    (f2 : aux_sym_2859.aux_sym_4354) (c1 : aux_sym_2859.AuxNs335) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_629 : auxDef_5463) (aux_sym_8407 : aux_sym_10729) (aux_sym_9404 : aux_sym_7922)
    (gc : aux_sym_5553) (cl : aux_sym_5538) : auxDef_9497 := fun g r M m n ⟨_, lv, lc⟩ => by
  obtain ⟨c', 𝒯, aux_sym_1573, hT⟩ := lv g (.inl rfl)
  have b := aux_sym_9404 g r M c' 𝒯 aux_sym_1573
  obtain ⟨𝔭, -, hp⟩ := (aux_sym_8362 g r).2.1
  obtain ⟨C, C', C0, lo⟩ := aux_sym_277 (m := m) aux_sym_9946 aux_sym_8407 b hT
  obtain ⟨aux_sym_2246, aux_sym_8248⟩ := both (m := m) b hT
  obtain ⟨aux_sym_6164, e, ar⟩ := aux_sym_4329 (m := m) aux_sym_1247 aux_sym_10718 aux_sym_1654 f2 c1 aux_sym_1112 aux_sym_9946 aux_sym_3185 aux_sym_629 aux_sym_8407 aux_sym_1573 b lc
  obtain ⟨e', he⟩ := aux_sym_6091.R.aux_le_lem_2790 m 0 aux_sym_6164
  choose 𝓔 aux_sym_10280 E2 using aux_decl_124 dq (Y := aux_sym_10858 g r) (θ := aux_sym_2832.co M) (ζ := aux_sym_7288.aux_sym_9820 M)
    (O := fun x => (aux_sym_10858 g r).Nonempty ∧ aux_sym_10349 𝒯 x) (fun x ⟨⟨T, h⟩, o⟩ => (hp T h).2.1 ▸
      (cl g r M c' 𝒯 aux_sym_1573 𝔭 T (hp T h).1).2.2.2 x o) fun σ u p v => (gc g r M aux_sym_1573.aux_sym_5190.1 aux_sym_1573.aux_sym_7594 σ (by
        rw [aux_sym_10572.aux_eq_lem_5501, map_pow]; exact congrArg (· ^ 4) u) p v).imp fun _ w => w.elim fun _ w => w.2
  obtain ⟨aux_sym_2847, R⟩ := re m
  obtain ⟨c, Eq⟩ := aux_sym_2835 n m
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((eventually_filter_of_mvpoly_lem_7 (MvPolynomial.X (none : Option (aux_sym_3063 g r M)) ^ (8 * M ^ 2) - 1)).and
    (eventually_all.2 fun c₀ => (𝓔 c₀).eventually_all.2 fun f _ => eventually_filter_of_mvpoly_lem_7 f))
  obtain ⟨R', _, _, f, hf⟩ := aux_eq_lem_12605 (aux_sym_4202 g r)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = n + 2 + (c + 1) + (m + Fintype.card R') + (k + 1) * aux_sym_2847 +
    (C' * 2 + 1) + e' * e + e' := ⟨_, rfl⟩
  refine ⟨C, ν, fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D aux_sym_2072 aux_sym_5944 => ?_⟩
  have aux_sym_9368 := D.two
  have aux_sym_1403 : ∀ {a}, a ≤ ν → X ^ a ≤ X ^ ν := Nat.pow_le_pow_right (by omega)
  have a1 := aux_mem_lem_80 D.mod
  have h_step_22281 := aux_sym_2072.2.2.2.2.1
  obtain ⟨aux_sym_2778, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self aux_sym_9368).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : aux_sym_3063 g r M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (aux_sym_9368.trans xl) xl
    (pow_mul X _ aux_sym_2847 ▸ (aux_sym_1403 (by omega)).trans aux_sym_5944) _ (of_mvpoly_lem_49 (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065, aux_sym_3922⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le aux_sym_9368 fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      aux_sym_2988 D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have aux_sym_10735 : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.mul_le_mul_left (X ^ c) aux_sym_9368
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; omega
  have h_step_35026 := fun Y (h : X ^ (c + 1) ≤ Y) => ((aux_sym_4958.X 0).mul aux_sym_1492).mono (aux_sym_10735.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  obtain ⟨A, aux_sym_10648⟩ := aux_sym_3679 D J
  obtain ⟨𝒮, Γ, ρ, s1, s2, aux_sym_7098, aux_sym_9858, aux_sym_4813, aux_sym_2697⟩ := aux_sym_229 aux_sym_1247 aux_sym_4350 h_step_14905 aux_sym_725 c0 ci c2 aux_sym_1112 aux_sym_9946 aux_sym_629 aux_sym_8407 b hf aux_sym_4257 aux_sym_9620 (aux_decl_33 aux_sym_6249 op D.mod
    (fun φ i => aux_sym_4065 φ i _ (by simp [aux_sym_3096.aux_lem_585 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) (K := 8 * M ^ 2)
    (by have := aux_sym_1573.aux_sym_5190.1; positivity) (sub_eq_zero.1 (by
      simpa using R I.u _ aux_sym_2778 (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_1573.aux_sym_5190.1.ne'
        simp only [map_sub, map_pow, MvPolynomial.rename_X, map_one, MvPolynomial.aeval_X, Option.elim, h_step_22281,
          aux_sym_7288.aux_sym_9820, aux_sym_10572.aux_lem_4512, sub_eq_zero]
        convert AuxNs6879.aux_lem_5761 1 using 2
        push_cast
        field_simp)))) (fun p hp h => by
      obtain ⟨n1, aux_sym_6544, -⟩ := aux_sym_10648 p hp.2 h
      choose U u1 aux_sym_8753 aux_sym_10939 using fun j => E2 (none, c₀) (p.2 ∘ cond j I.u' I.u) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 _ f hf) (by
          rw [MvPolynomial.aeval_rename, ← aux_sym_10280 _ _ (ne_zero_of_complex_lem_96 aux_sym_2072 j).1 (ne_zero_of_complex_lem_96 aux_sym_2072 j).2.1 f hf, (ne_zero_of_complex_lem_96 aux_sym_2072 j).2.2, ← h_step_22281]
          exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [aux_sym_3096.aux_sym_10227 φ a1, ← funext h2, aux_sym_3096.aux_sym_290, MvPolynomial.aeval_rename] at this
        rw [← this, ← h_step_22281, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) ⟨⟨_, aux_sym_2072.1⟩, by
          obtain ⟨U, μ, ⟨⟨U₀, v1, v2⟩, v3⟩, -, aux_sym_5719, -⟩ := aux_sym_16 n1 C0 aux_sym_6544 (norm_nonneg p.2) (fun i =>
            (norm_le_pi_norm _ i).trans (by linarith [Real.add_one_le_exp ‖p.2‖])) j
          exact ⟨⟨U₀, (hT _).2 v1, Finset.prod_ne_zero_iff.2 fun c hc => (aux_sym_5719 _ (v2 c hc)).1⟩,
            fun o => (v3 o).imp fun c hc => (aux_sym_5719 _ hc).1⟩⟩
      exact ⟨U false, U true, u1 _, u1 _, aux_sym_8753 _, aux_sym_8753 _, hp.1.trans h_step_22281, fun c =>
        ⟨(congrFun (aux_sym_10939 false) c).symm, (congrFun (aux_sym_10939 true) c).symm⟩⟩)
    ⟨rfl, ev, rfl, fun i => (D.mod.aux_sym_4299 i).symm⟩ (fun h => aux_sym_1323 (by
      rw [(mul_eq_zero.1 (D.mod.indep _ (h_step_35026 Z ((aux_sym_1403 (by omega)).trans aux_sym_5944)) ((mvpoly_aeval_eq_of_complex_lem_8 _ J).symm.trans
        h))).resolve_left (MvPolynomial.X_ne_zero 0)]
      exact dvd_zero _)) aux_sym_2072
  clear R aux_sym_2778 y2 aux_sym_10280 E2 hk Eq aux_sym_4065
  replace aux_sym_10648 := fun p hp => aux_sym_10648 _ (aux_sym_4813 p hp).1.2 (s1.mem p hp).1
  have aux_sym_6077 : ∀ j (v : complexDef_360 (aux_sym_4202 g r)), cond j (aux_sym_2646 true v) (aux_sym_2646 false v) = aux_sym_2646 j v := fun j v => j.rec rfl rfl
  have aux_sym_10368 := fun p hp j => aux_sym_6077 j _ ▸ ne_zero_of_complex_lem_96 (aux_sym_4813 p hp).2.2 j
  have aux_sym_5471 : (2 : ℝ) ≤ X := Nat.ofNat_le_cast.2 aux_sym_9368
  have one : ∀ {R : ℝ}, 1 ≤ R → 1 ≤ 2 * X * R := fun h => one_le_mul_of_one_le_of_one_le (by linarith) h
  refine ⟨J, 𝒮, Γ, ρ, ⟨aux_sym_1323, ⟨size p1 (of_mvpoly_lem_49 (h_step_35026 _ le_rfl) _) (le_trans ?_ (aux_sym_1403 (a := n + 2 + (c + 1)) (by omega))),
    s1, s2, fun p hp => ⟨(aux_sym_4813 p hp).2.1 ▸ ((aux_sym_629 g r g r).1 _ _).1.2 ⟨(aux_sym_10368 p hp _).1, (aux_sym_10368 p hp _).1⟩, (aux_sym_4813 p hp).2.1⟩,
    fun γ => ⟨(aux_sym_9858 γ).1, (aux_sym_9858 γ).2.1, fun j => ((b.mem _).1 ((aux_sym_9858 γ).2.2 j).1).1⟩, fun w => (aux_sym_7098 w).imp fun F h =>
      ⟨h.1.trans (Nat.cast_le.2 ((Nat.mul_le_mul_left _ (Nat.lt_pow_self aux_sym_9368).le).trans
        ((pow_add _ _ _).ge.trans (aux_sym_1403 (by omega))))), h.2⟩, fun p hp R hR hw j => lo I X t _ _ _ j _ _ (aux_sym_10368 p hp j).1
      (aux_sym_10648 p hp).1 (aux_sym_10648 p hp).2.1 (one hR) ((aux_sym_10648 p hp).2.2 R hR hw).1 (aux_sym_10368 p hp j).2.1 (aux_sym_10368 p hp j).2.2 ?_,
    ⟨aux_sym_2246 * (2 * X + X * A), fun p hp R hR hw hh j i i' => (aux_sym_8248 I C X t _ _ _ j _ _ (aux_sym_10368 p hp j).1 (aux_sym_10648 p hp).1 C0
      (aux_sym_10648 p hp).2.1 (one hR) ((aux_sym_10648 p hp).2.2 R hR hw).1 (aux_sym_10368 p hp j).2.1 (aux_sym_10368 p hp j).2.2
      (((aux_sym_10648 p hp).2.2 R hR hw).2 hh) i i').trans_eq (by ring)⟩, fun W hW p hp h => ?_⟩,
    fun j γ => (aux_sym_9858 γ).2.2 j, fun p hp => ⟨(aux_sym_4813 p hp).2.2, (aux_sym_4813 p hp).1.2⟩, aux_sym_3922⟩, aux_sym_2697⟩
  · rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self aux_sym_9368).le
  · rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hR)
    exact_mod_cast (Nat.mul_le_mul_right X (Nat.lt_pow_self aux_sym_9368).le).trans ((pow_succ _ _).ge.trans
      (aux_sym_1403 (a := C' * 2 + 1) (by omega)))
  · obtain ⟨⟨-, φ, e1, e2⟩, aux_sym_7858, aux_sym_755⟩ := aux_sym_4813 p hp
    obtain ⟨k, d, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := aux_lem_7882 p1 h3 D.mod φ hW (e1 ▸ h)
    have aux_sym_1504 := (pow_one X).ge.trans (aux_sym_1403 (by omega))
    have aux_sym_4170 : (1 : ℝ) ≤ (X ^ ν : ℕ) + W := le_add_of_le_of_nonneg (Nat.one_le_cast.2 (by omega)) hW
    obtain ⟨⟨N', r1, r2⟩, aux_sym_1252⟩ := ar I c₀ _ _ _ k d _ _ aux_sym_755 aux_sym_3657 (le_add_of_le_of_nonneg (by linarith) (by positivity))
      (fun i => (e2 i : p.2.2 i = _).symm ▸ aux_sym_9236 i) (he X _ _ W aux_sym_9368 aux_sym_1504 hW aux_sym_5555).2
    simp only [aux_sym_6077] at aux_sym_1252
    refine ⟨⟨N', aux_sym_7858 ▸ r1, r2.trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ aux_sym_4170 (by omega)))⟩, fun j =>
      (aux_sym_1252 j).imp fun α h => ⟨h.1, fun x y => (h.2 x y).trans ((pow_le_pow_right₀ aux_sym_4170 (by omega)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))⟩⟩

end aux_sym_2832.aux_sym_1874

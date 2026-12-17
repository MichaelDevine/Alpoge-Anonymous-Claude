import Proofs.Integration.IntegralIntermediateFieldNumberField
import Proofs.General.AuxModule63
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace66

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661.AuxNs2630

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs9 Polynomial aux_sym_7037
open AuxNs2369 (integralRingHomComplexDef schemeAlgHomDef AuxNs3650 numberFieldMvpolyCoeffDef)
open scoped Classical

theorem aux_lem_29595 (hPL : AuxNs1230) (aux_sym_2575 : algHomDef_262) (hIM : ringHomComplexNormDef_12) (h_step_5478 : auxDef_6647) (h_step_18091 : placeFinrankLogDef_3)
    (h_step_16681 : matrixDetLinIndepDef) : placeMatrixFinrankDef := by
  obtain ⟨c₁, t₁, h_step_18091⟩ := h_step_18091
  obtain ⟨c₂, t₂, hIM⟩ := hIM
  refine ⟨fun p => p.2.2.2.1 * (p.2.1 + 1) * Real.log p.2.1.factorial + p.2.2.2.1 * Real.log (2 *
    max (c₂ (p.1, p.2.1, p.2.2.1, aux_decl_401 (p.2.2.2.2.val / (p.2.2.2.1 * max (c₁ p.1) 0 + 1)))) 1) + p.2.2.2.2.val, ?_,
    fun N₀ N w r ε hε hN hw => ?_⟩
  · have h : AuxNs5212 fun p : ℕ × ℕ × ℕ × ℕ × AuxNs4607 => aux_decl_401 (p.2.2.2.2.val / (p.2.2.2.1 * max (c₁ p.1) 0 + 1)) :=
      AuxNs5212.aux_lem_29364 (by fun_prop) (by fun_prop) fun p => le_add_of_nonneg_left (by positivity)
    refine AuxNs5212.aux_lem_30031 (AuxNs5212.aux_lem_30031 (AuxNs5212.aux_lem_9962 (by fun_prop) (AuxNs5212.log_lem_52 (by fun_prop)))
      (AuxNs5212.aux_lem_9962 (by fun_prop) (AuxNs5212.aux_decl_95 (AuxNs5212.aux_lem_9962 (.const _) (AuxNs5212.aux_lem_18262 (t₂.comp
        (AuxNs5212.aux_sym_352 (by fun_prop) (AuxNs5212.aux_sym_352 (by fun_prop) (AuxNs5212.aux_sym_352 (by fun_prop) h)))) (.const _)))
        (AuxNs5212.aux_lem_28723 _ fun p => one_le_mul_of_one_le_of_one_le one_le_two (le_max_right _ _))))) (by fun_prop)
  obtain ⟨aux_sym_7833, e₁, aux_sym_1012⟩ := h_step_18091 N₀
  have h_step_16523 : 0 < (r : ℝ) * max aux_sym_7833 0 + 1 := by positivity
  set δ : ℝ := ε / (r * max aux_sym_7833 0 + 1) with h_step_52427
  have hδ : 0 < δ := div_pos hε h_step_16523
  have h_step_11070 : (r : ℝ) * δ * aux_sym_7833 ≤ ε := by
    have h1 : (r : ℝ) * max aux_sym_7833 0 / (r * max aux_sym_7833 0 + 1) ≤ 1 := by
      rw [div_le_one h_step_16523]; linarith
    have h2 : (r : ℝ) * δ * max aux_sym_7833 0 = ε * ((r : ℝ) * max aux_sym_7833 0 / (r * max aux_sym_7833 0 + 1)) := by
      rw [h_step_52427]; ring
    have h3 : (r : ℝ) * δ * aux_sym_7833 ≤ (r : ℝ) * δ * max aux_sym_7833 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    nlinarith
  obtain ⟨aux_sym_998, e₂, h_step_5902⟩ := hIM N₀ N w δ hδ
  set A' : ℝ := max aux_sym_998 1 with hA'
  have h_step_26996 : 1 ≤ A' := le_max_right _ _
  refine ⟨r * (N + 1) * Real.log N.factorial + r * Real.log (2 * A') + ε, by rw [hA', e₂, h_step_52427, e₁], ?_⟩
  clear e₁ e₂
  intro F K _ _ _ _ _ _ n C X s b f hP hli aux_sym_2720
  have hmem : ∀ j, f j ∈ X.R w 0 := fun j => aux_sym_2720 ▸ Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨aux_sym_10725, aux_sym_1266⟩ := h_step_16681 N₀ N w K X s b hP.branch hP.le hN hw r f hli hmem
  obtain ⟨aux_sym_8426, hZ2⟩ := h_step_5478 F K n C (Finset.univ.image f)
  refine ⟨aux_sym_10725 ∪ aux_sym_8426 ∪ Finset.univ.image b, ?_⟩
  intro E _ _ _ hFE aux_sym_5944 T
  have hb : ∀ i, AuxStruct101 E (b i) := fun i => aux_sym_5944 _ (by simp)
  choose b' hb' using hb
  obtain rfl : b = fun i => up (b' i) := funext fun i => (hb' i).symm
  obtain ⟨h_step_30507, hγ⟩ := aux_sym_1266 E (fun a ha => aux_sym_5944 a (by simp [ha]))
  choose h_step_18614 h_step_29846 using hγ
  have aux_sym_8683 := hZ2 E (fun a ha => aux_sym_5944 a (by simp [ha]))
  have hs : s ≤ N₀ := by have := hP.le; omega
  have hinj : Function.Injective b' := fun i j h => hP.branch.inj (by simp only [h])
  obtain ⟨rr, aux_sym_5734, h_step_33797, hsum⟩ := aux_sym_1012 E s hs b' hinj
  have h_step_43670 : 0 ≤ ht fun i => up (b' i) :=
    (hPL.part.1 (Fin s) (Fin s) _ _ fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  have h_step_36651 : ∀ v, 1 ≤ aux_sym_5734 v / rr v := fun v => by
    have h0 := (h_step_33797 v).2.1
    rw [le_div_iff₀ h0]; linarith [(h_step_33797 v).1]
  have hX1 : ∀ v, 1 ≤ A' * (aux_sym_5734 v / rr v) ^ δ := fun v => by
    have := Real.one_le_rpow (h_step_36651 v) hδ.le
    nlinarith
  set M : InfinitePlace E → ℕ := fun v => ⌈A' * (aux_sym_5734 v / rr v) ^ δ⌉₊ with h_step_20107
  have hM1 : ∀ v, A' * (aux_sym_5734 v / rr v) ^ δ ≤ M v := fun v => Nat.le_ceil _
  have hM2 : ∀ v, (M v : ℝ) ≤ 2 * A' * (aux_sym_5734 v / rr v) ^ δ := fun v => by
    have := Nat.ceil_lt_add_one (show 0 ≤ A' * (aux_sym_5734 v / rr v) ^ δ by linarith [hX1 v])
    have h' : (M v : ℝ) = (⌈A' * (aux_sym_5734 v / rr v) ^ δ⌉₊ : ℝ) := rfl
    linarith [hX1 v]
  have h_step_52482 : ∀ v, (0 : ℝ) < M v := fun v => by linarith [hX1 v, hM1 v]
  have h_step_14570 : ∀ v, Real.log (M v) ≤ Real.log (2 * A') + δ * Real.log (aux_sym_5734 v / rr v) :=
    fun v => by
    have h1 := Real.log_le_log (h_step_52482 v) (hM2 v)
    have hp : 0 < aux_sym_5734 v / rr v := by linarith [h_step_36651 v]
    rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hp _).ne', Real.log_rpow hp] at h1
    exact h1
  have h_step_29117 : ∀ (c : E) (g : Matrix (Fin r) (Fin r) E) i,
      ∑ j, up ((c • g) i j) • f j = up c • ∑ j, up (g i j) • f j := by
    intro c g i
    simp [Matrix.smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum]
  have h_step_51011 : ∀ (g : Matrix (Fin r) (Fin r) E) i, ∑ j, up (g i j) • f j ∈ X.R w 0 :=
    fun g i => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem j)
  have h_step_42961 : ∀ v : InfinitePlace E,
      v (h_step_18614 v.1).det * iSupDef_4 (T.inf v) X (fun i => up (b' i)) N w f = 1 :=
    fun v => (h_step_29846 v.1 (T.inf v) (T.inf_eq v)).1
  have h_step_31417 : ∀ v : FinitePlace E,
      v (h_step_18614 v.1).det * iSupDef_4 (T.fin v) X (fun i => up (b' i)) N w f = 1 :=
    fun v => (h_step_29846 v.1 (T.fin v) (T.aux_sym_5051 v)).1
  have h_step_3785 : ∀ (v : InfinitePlace E) (c : E) (g : Matrix (Fin r) (Fin r) E),
      v (c • g).det = v c ^ r * v g.det := by
    intro v c g; rw [Matrix.det_smul, Fintype.card_fin, map_mul, map_pow]
  have h_step_46286 : ∀ (v : FinitePlace E) (c : E) (g : Matrix (Fin r) (Fin r) E),
      v (c • g).det = v c ^ r * v g.det := by
    intro v c g; rw [Matrix.det_smul, Fintype.card_fin, map_mul, map_pow]
  have h_step_12914 : ∀ v : InfinitePlace E, v (((M v : ℚ)⁻¹ : ℚ) : E) = (M v : ℝ)⁻¹ :=
    fun v => by
    rw [Rat.cast_inv, Rat.cast_natCast, map_inv₀, ← v.norm_embedding_eq, map_natCast,
      Complex.norm_natCast]
  have h_step_34820 : ((N.factorial : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
  have h_step_34814 : ∀ v : FinitePlace E, 0 < v ((N.factorial : ℕ) : E) := fun v =>
    FinitePlace.pos_iff.2 h_step_34820
  obtain ⟨hsupp, aux_sym_8200⟩ := (hPL.plain E).2.2.2.2 N.factorial (Nat.factorial_ne_zero N)
  set q : InfinitePlace E → ℚ := fun v => ((M v : ℚ))⁻¹ with h_step_4024
  have aux_sym_2439 : ∀ v, ((q v : ℚ) : E) ≠ 0 := fun v => by
    have : (M v : ℚ) ≠ 0 := by exact_mod_cast (h_step_52482 v).ne'
    exact Rat.cast_ne_zero.2 (inv_ne_zero this)
  refine ⟨fun v => ((q v : ℚ) : E) • h_step_18614 v.1,
    fun v => (((N.factorial : ℕ) : E) ^ (N + 1)) • h_step_18614 v.1,
    ⟨fun j => aux_sym_8683 (f j) (Finset.mem_image_of_mem f (Finset.mem_univ j)), ⟨hli, aux_sym_2720⟩,
      ?_, ?_, ?_⟩, ?_⟩
  ·
    intro v
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_smul]
      refine mul_ne_zero (pow_ne_zero _ (aux_sym_2439 v)) fun h => ?_
      have := h_step_42961 v
      rw [h, map_zero, zero_mul] at this
      exact zero_ne_one this
    · intro i σ hσ
      rw [h_step_29117]
      have aux_sym_10764 : up ((q v : ℚ) : E) = ((q v : ℚ) : aux_sym_7787) := map_ratCast _ _
      rw [aux_sym_10764]
      set v' : AbsoluteValue aux_sym_7787 ℝ := (NormedField.toAbsoluteValue ℂ).comp σ.injective
        with h_step_28695
      have hv' : ∀ a, v' a = ‖σ a‖ := fun a => by
        rw [h_step_28695, AbsoluteValue.comp_apply, NormedField.toAbsoluteValue_apply]
      have h_step_37507 : ∀ a : E, v' (up a) = v.1 a := fun a => by rw [hv']; exact hσ a
      obtain ⟨_, h_step_26073⟩ := h_step_29846 v.1 v' h_step_37507
      have h_step_55675 : (⇑v' : aux_sym_7787 → ℝ) = fun a => ‖σ a‖ := funext hv'
      rw [h_step_55675] at h_step_26073
      refine h_step_5902 K X s _ hP.branch hP.le hN hw σ (rr v) (aux_sym_5734 v) _ (h_step_51011 _ i) (h_step_26073 i)
        ⟨(h_step_33797 v).2.1, fun i j hij => ?_⟩ (q v) ?_
      · show rr v ≤ ‖σ (up (b' i) - up (b' j))‖ ∧
          ‖σ (up (b' i) - up (b' j))‖ ≤ aux_sym_5734 v
        rw [← map_sub, hσ]; exact (h_step_33797 v).2.2 i j hij
      · have hqr : ((q v : ℚ) : ℝ) = (M v : ℝ)⁻¹ := by simp [h_step_4024]
        rw [hqr, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ (h_step_52482 v), mul_one]
        calc aux_sym_998 * (aux_sym_5734 v / rr v) ^ δ ≤ A' * (aux_sym_5734 v / rr v) ^ δ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _)
                (Real.rpow_nonneg (by linarith [h_step_36651 v]) _)
          _ ≤ M v := hM1 v
  ·
    intro v
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_smul]
      refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ h_step_34820)) fun h => ?_
      have := h_step_31417 v
      rw [h, map_zero, zero_mul] at this
      exact zero_ne_one this
    · intro i v' V h_step_37507 hV
      obtain ⟨_, h_step_26073⟩ := h_step_29846 v.1 v' h_step_37507
      have hna : IsNonarchimedean v' := AuxNs1063.aux_sym_10548 v' fun m => by
        have := h_step_37507 (m : E)
        rw [show up (m : E) = (m : aux_sym_7787) from map_natCast _ _] at this
        rw [this]
        exact AuxNs1063.le_of_number_field_place_lem_19 v m
      obtain ⟨i0, aux_sym_8999⟩ :=
        aux_sym_2575 N₀ N w K X s _ hP.branch hP.le hN hw v' hna _ (h_step_51011 _ i) (h_step_26073 i) V hV
      refine ⟨_, aux_sym_8999, X.x - algebraMap aux_sym_7787 K (up (b' i0)), ?_, ?_⟩
      · show C.AuxNs243 E _
        intro γ hγ
        rw [map_sub, AuxNs1063.aux_lem_32701 C hFE hP.rat γ hγ, C.aux_sym_1933, hγ]
      · have hD : X.D (X.x - algebraMap aux_sym_7787 K (up (b' i0))) = 1 := by
          rw [map_sub, X.hD, X.D.map_algebraMap, sub_zero]
        have hu : X.x - algebraMap aux_sym_7787 K (up (b' i0)) ≠ 0 := fun h => by
          rw [h, map_zero] at hD
          exact zero_ne_one hD
        have hc : algebraMap aux_sym_7787 K (up (((N.factorial : ℕ) : E) ^ (N + 1))) =
            ((N.factorial : ℕ) : K) ^ (N + 1) := by simp [up]
        beta_reduce
        rw [h_step_29117, hD, Algebra.smul_def, hc, div_pow, one_pow, mul_one_div, mul_div_assoc,
          div_self (pow_ne_zero _ hu), mul_one]
  ·
    refine (hsupp.union (h_step_30507 T)).subset fun v aux_sym_6589 => ?_
    by_contra hc
    rw [Set.mem_union, not_or] at hc
    obtain ⟨h1, h2⟩ := hc
    have h_step_48525 : Real.log (v ((N.factorial : ℕ) : E)) = 0 := by
      by_contra aux_sym_8036; exact h1 aux_sym_8036
    have h2' : iSupDef_4 (T.fin v) X (fun i => up (b' i)) N w f = 1 := by simpa using h2
    have h_step_16367 := Real.eq_one_of_pos_of_log_eq_zero (h_step_34814 v) h_step_48525
    have h3 := h_step_31417 v
    rw [h2', mul_one] at h3
    apply aux_sym_6589
    show v ((((N.factorial : ℕ) : E) ^ (N + 1)) • h_step_18614 v.1).det = 1
    rw [h_step_46286, map_pow, h_step_16367, h3]
    simp
  ·
    simp only [Ext.aux_sym_134, AuxNs9.aux_sym_10069]
    have h_step_508 : ∀ v : InfinitePlace E, v ((q v : ℚ) : E) = (M v : ℝ)⁻¹ := fun v => by
      rw [h_step_4024]; exact h_step_12914 v
    have hinf : ∀ v : InfinitePlace E,
        (v.mult : ℝ) * -Real.log (iSupDef_4 (T.inf v) X (fun i => up (b' i)) N w f)
          ≤ v.mult * Real.log (v ((((q v : ℚ) : E)) • h_step_18614 v.1).det)
            + v.mult * r * (Real.log (2 * A') + δ * Real.log (aux_sym_5734 v / rr v)) := by
      intro v
      have aux_sym_6653 : v (h_step_18614 v.1).det ≠ 0 := left_ne_zero_of_mul_eq_one (h_step_42961 v)
      have aux_sym_1386 : v ((q v : ℚ) : E) ^ r ≠ 0 := by
        rw [h_step_508]; exact pow_ne_zero _ (inv_ne_zero (h_step_52482 v).ne')
      rw [AuxNs1063.log_eq_lem_85 _ _ (h_step_42961 v), h_step_3785, Real.log_mul aux_sym_1386 aux_sym_6653, Real.log_pow, h_step_508,
        Real.log_inv]
      have hm : (0 : ℝ) ≤ v.mult := Nat.cast_nonneg _
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left (h_step_14570 v) (mul_nonneg hm hr)]
    have hI := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v
    rw [Finset.sum_add_distrib] at hI
    have hm : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
      rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    have aux_sym_4200 : ∑ v : InfinitePlace E,
        (v.mult : ℝ) * r * (Real.log (2 * A') + δ * Real.log (aux_sym_5734 v / rr v))
        = r * Real.log (2 * A') * ∑ v : InfinitePlace E, (v.mult : ℝ)
          + r * δ * ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (aux_sym_5734 v / rr v) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have h_step_27853 : ∀ v : FinitePlace E,
        Real.log (v ((((N.factorial : ℕ) : E) ^ (N + 1)) • h_step_18614 v.1).det)
          = -Real.log (iSupDef_4 (T.fin v) X (fun i => up (b' i)) N w f)
            + (r * (N + 1)) * Real.log (v ((N.factorial : ℕ) : E)) := by
      intro v
      have aux_sym_6653 : v (h_step_18614 v.1).det ≠ 0 := left_ne_zero_of_mul_eq_one (h_step_31417 v)
      rw [h_step_46286, map_pow, ← pow_mul, Real.log_mul (pow_ne_zero _ (h_step_34814 v).ne') aux_sym_6653,
        Real.log_pow, AuxNs1063.log_eq_lem_85 _ _ (h_step_31417 v)]
      push_cast; ring
    have ha : (Function.support fun v : FinitePlace E =>
        -Real.log (iSupDef_4 (T.fin v) X (fun i => up (b' i)) N w f)).Finite :=
      (h_step_30507 T).subset fun v aux_sym_6589 => by
        rw [Function.mem_support] at aux_sym_6589
        simp only [Set.mem_ofPred_eq]
        intro h
        exact aux_sym_6589 (by rw [h, Real.log_one, neg_zero])
    have hb2 : (Function.support fun v : FinitePlace E =>
        ((r : ℝ) * (N + 1)) * Real.log (v ((N.factorial : ℕ) : E))).Finite :=
      hsupp.subset fun v aux_sym_6589 => by
        rw [Function.mem_support] at aux_sym_6589 ⊢
        intro h
        exact aux_sym_6589 (by rw [h, mul_zero])
    have hF :
        ∑ᶠ v : FinitePlace E, Real.log (v ((((N.factorial : ℕ) : E) ^ (N + 1)) • h_step_18614 v.1).det)
        = ∑ᶠ v : FinitePlace E, -Real.log (iSupDef_4 (T.fin v) X (fun i => up (b' i)) N w f)
          - (r * (N + 1)) * (finrank ℚ E * Real.log (N.factorial : ℕ)) := by
      rw [finsum_congr h_step_27853, finsum_add_distrib ha hb2, ← mul_finsum, aux_sym_8200]
      ring
    have key : (r : ℝ) * δ * (finrank ℚ E * (aux_sym_7833 * ((ht fun i => up (b' i)) + 1)))
        ≤ finrank ℚ E * (ε * ((ht fun i => up (b' i)) + 1)) := by
      have hd : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
      have e1 : (r : ℝ) * δ * aux_sym_7833 * ((ht fun i => up (b' i)) + 1)
          ≤ ε * ((ht fun i => up (b' i)) + 1) :=
        mul_le_mul_of_nonneg_right h_step_11070 (by linarith)
      calc _ = (finrank ℚ E : ℝ) * ((r : ℝ) * δ * aux_sym_7833 * ((ht fun i => up (b' i)) + 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e1 hd
    have hsum' := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ r * δ by positivity)
    rw [aux_sym_4200, hm] at hI
    linarith [hI, hF, key, hsum']

end aux_sym_5167.AuxNs6225.aux_sym_3661.AuxNs2630

namespace aux_sym_5167.aux_sym_7037

open AuxNs6225 AuxNs6225.aux_sym_3661

theorem aux_sym_9089 : auxDef_10926 := fun g m =>
  AuxNs2630.aux_lem_29595 g.place (AuxNs4393 g.val g.aux_sym_7165 (AuxNs4144 g.aux_sym_5632 g.val g.fld_2074.eq aux_lem_3594)) m AuxNs3526
    (AuxNs2630.aux_lem_7526 g.place) (AuxNs1376 g.aux_sym_5632 g.fld_2074.eq (AuxNs4277 g.aux_sym_5632 g.val) aux_lem_9684)

end aux_sym_5167.aux_sym_7037

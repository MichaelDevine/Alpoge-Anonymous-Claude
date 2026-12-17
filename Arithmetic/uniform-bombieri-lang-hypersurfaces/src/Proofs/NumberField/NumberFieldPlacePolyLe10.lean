import Proofs.Galois.GaloisIntermediateFieldNumberField19

noncomputable section

namespace aux_sym_5167.aux_sym_7962.aux_sym_279

open NumberField Height Module Polynomial

namespace AuxNs4892

lemma aux_le_lem_6229 {K : Type} [Field K] [NumberField K] (w : FinitePlace K) (n : ℤ) :
    w (n : K) ≤ 1 := by
  have aux_sym_6589 : IsNonarchimedean (w ·) := FinitePlace.add_le w
  exact aux_sym_6589.apply_intCast_le_one (map_zero_le w 1) (map_one w) (map_neg_eq_map w)

lemma aux_lt_lem_924 (m : ℤ) : 0 < aux_sym_6549 m :=
  Finset.prod_pos fun _ hp => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos

lemma poly_exists_of_alg_hom_lem {K : Type} [Field K] [CharZero K] (f : ℤ[X])
    (hs : (f.map (algebraMap ℤ K)).Splits) : ∃ α : Fin f.natDegree → K, polyProdDef_14 f α := by
  have hinj : Function.Injective (algebraMap ℤ K) := RingHom.injective_int _
  have aux_sym_8921 : (f.map (algebraMap ℤ K)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective hinj f
  obtain ⟨l, hl⟩ : ∃ l : List K, (l : Multiset K) = (f.map (algebraMap ℤ K)).roots :=
    ⟨_, Multiset.coe_toList _⟩
  have hlen : l.length = f.natDegree := by
    rw [← aux_sym_8921, hs.natDegree_eq_card_roots, ← hl, Multiset.coe_card]
  refine ⟨fun i => l[(Fin.cast hlen.symm i : Fin l.length)], ?_⟩
  unfold polyProdDef_14
  rw [← leadingCoeff_map_of_injective hinj]
  conv_lhs => rw [hs.eq_prod_roots]
  congr 1
  rw [← hl, Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_fun_getElem]
  exact Fintype.prod_equiv (finCongr hlen) _ _ (fun i => rfl)

lemma aux_lem_26987 {K : Type} [Field K] {d : ℕ} (f : ℤ[X]) (α : Fin d → K)
    (hα : polyProdDef_14 f α) (σ : K →+* ℂ) (z : ℂ) (hz : z ∈ f.rootSet ℂ) : ∃ i, σ (α i) = z := by
  rw [mem_rootSet'] at hz
  obtain ⟨aux_sym_8036, aux_sym_398⟩ := hz
  have hf : f ≠ 0 := by rintro rfl; exact aux_sym_8036 (Polynomial.map_zero _)
  have aux_sym_5060 : f.map (algebraMap ℤ ℂ) = (f.map (algebraMap ℤ K)).map σ := by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
  rw [aeval_def, ← eval_map, aux_sym_5060, hα, Polynomial.map_mul, map_C, Polynomial.map_prod,
    eval_mul, eval_C, eval_prod] at aux_sym_398
  rcases mul_eq_zero.mp aux_sym_398 with h | h
  · exfalso
    simp only [eq_intCast, map_intCast, Int.cast_eq_zero, leadingCoeff_eq_zero] at h
    exact hf h
  · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h
    refine ⟨i, ?_⟩
    simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hi
    exact (sub_eq_zero.mp hi).symm

lemma bound {E : Type} [Field E] [NumberField E] (aux_sym_4142 : polyAlgHomFinsetDef) (h_step_19167 : numberFieldPlaceAlgHomDef_4)
    (ε aux_sym_9577 : ℝ) (hε : 0 < ε) (f : ℤ[X]) (N : ℕ) (q : ℚ)
    (aux_sym_2075 : ∀ (aux_sym_3294 : ℚ[X]) (α : Fin f.natDegree → E), Function.Injective α →
      aux_sym_3294.map (algebraMap ℚ E) = ∏ i, (X - C (α i)) →
        diffHeight_2 α / finrank ℚ E ≤
          (1 + ε) * (primeSum_2 {w | ¬ AuxNs6688 aux_sym_3294 w} + Real.log |(NumberField.discr ℚ : ℝ)|) + aux_sym_9577)
    (hD : f.discr ≠ 0) (hN : 0 < N) (hq : q ≠ 0)
    (hw : ∀ (α : Fin f.natDegree → E) (w : FinitePlace E), polyProdDef_14 f α →
      w (q : E) ≤ aux_decl_97 w.1 α ^ N)
    (hs : (f.map (algebraMap ℤ E)).Splits) (aux_sym_7014 aux_sym_619 : ℂ) (aux_sym_10234 : aux_sym_7014 ∈ f.rootSet ℂ)
    (hz2 : aux_sym_619 ∈ f.rootSet ℂ) :
    ‖aux_sym_7014 - aux_sym_619‖ ≤ Real.exp aux_sym_9577 * aux_sym_6549 (f.leadingCoeff * f.discr) ^ (1 + ε) * |(q : ℝ)| ^ (N : ℝ)⁻¹ := by
  have h_step_3470 := aux_lt_lem_924 (f.leadingCoeff * f.discr)
  rcases eq_or_lt_of_le (norm_nonneg (aux_sym_7014 - aux_sym_619)) with h0 | hcpos
  · rw [← h0]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos h_step_3470 _).le)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl; exact (mem_rootSet'.mp aux_sym_10234).1 (Polynomial.map_zero _)
  have h_step_37854 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr aux_sym_706
  have h_step_25909 : (algebraMap ℚ E).comp (algebraMap ℤ ℚ) = algebraMap ℤ E := RingHom.ext_int _ _
  obtain ⟨α, hα⟩ := poly_exists_of_alg_hom_lem f hs
  have h_step_48539 : Function.Injective (algebraMap ℤ E) := RingHom.injective_int _
  have h_step_56113 : Function.Injective (algebraMap ℚ E) := (algebraMap ℚ E).injective
  obtain ⟨-, h_step_42762⟩ := aux_sym_4142 ℤ E f f.natDegree α aux_sym_706 hα
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2 with h_step_45036
  have hP : P ≠ 0 := by
    intro h
    rw [h, mul_zero, map_eq_zero_iff _ h_step_48539] at h_step_42762
    exact hD h_step_42762
  have hinj : Function.Injective α := by
    intro i j hij
    by_contra aux_sym_8036
    apply hP
    rcases lt_or_gt_of_ne aux_sym_8036 with h | h
    · exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_Ioi.mpr h) (by simp [hij]))
    · exact Finset.prod_eq_zero (Finset.mem_univ j)
        (Finset.prod_eq_zero (Finset.mem_Ioi.mpr h) (by simp [hij]))
  set aux_sym_3294 : ℚ[X] := C ((f.leadingCoeff : ℚ)⁻¹) * f.map (algebraMap ℤ ℚ) with h_step_10982
  have h_step_34161 : aux_sym_3294.map (algebraMap ℚ E) = ∏ i, (X - C (α i)) := by
    have h1 : algebraMap ℚ E ((f.leadingCoeff : ℚ)⁻¹) * algebraMap ℤ E f.leadingCoeff = 1 := by
      simp [h_step_37854]
    rw [h_step_10982, Polynomial.map_mul, map_C, Polynomial.map_map, h_step_25909, hα, ← mul_assoc, ← C_mul,
      h1, C_1, one_mul]
  have hmonic : aux_sym_3294.Monic := by
    rw [Monic.def, h_step_10982, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_map_of_injective (RingHom.injective_int _)]
    simp [h_step_37854]
  have h_step_22480 : polyProdDef_14 aux_sym_3294 α := by
    rw [polyProdDef_14, hmonic.leadingCoeff, map_one, C_1, one_mul, h_step_34161]
  obtain ⟨-, hQP⟩ := aux_sym_4142 ℚ E aux_sym_3294 f.natDegree α hmonic.ne_zero h_step_22480
  rw [hmonic.leadingCoeff, map_one, one_pow, one_mul] at hQP
  have h_step_3613 : aux_sym_3294.discr * (f.leadingCoeff : ℚ) ^ (2 * f.natDegree - 2) = (f.discr : ℚ) := by
    apply h_step_56113
    rw [map_mul, hQP, map_pow, mul_comm]
    simpa using h_step_42762.symm
  have hAD : f.leadingCoeff * f.discr ≠ 0 := mul_ne_zero h_step_37854 hD
  obtain ⟨hTfin, h_step_31346⟩ := h_step_19167.2.2.2 _ hAD
  have hsub : {w : FinitePlace ℚ | ¬ AuxNs6688 aux_sym_3294 w} ⊆
      {w : FinitePlace ℚ | w ((f.leadingCoeff * f.discr : ℤ) : ℚ) < 1} := by
    intro w hw'
    simp only [Set.mem_ofPred_eq] at hw' ⊢
    by_contra hlt
    apply hw'
    have h1 : w ((f.leadingCoeff * f.discr : ℤ) : ℚ) = 1 :=
      le_antisymm (aux_le_lem_6229 w _) (not_lt.mp hlt)
    rw [Int.cast_mul, map_mul] at h1
    have ha := aux_le_lem_6229 w f.leadingCoeff
    have hb := aux_le_lem_6229 w f.discr
    have ha0 : 0 ≤ w (f.leadingCoeff : ℚ) := by positivity
    have aux_sym_989 : 0 ≤ w (f.discr : ℚ) := by positivity
    have hA1 : w (f.leadingCoeff : ℚ) = 1 := le_antisymm ha (by nlinarith)
    have hD1 : w (f.discr : ℚ) = 1 := le_antisymm hb (by nlinarith)
    refine ⟨1, 0, 1, aux_sym_3294, one_ne_zero, by simp, hmonic, fun i => ?_, ?_⟩
    · rw [h_step_10982, coeff_C_mul, coeff_map, map_mul, map_inv₀, hA1, inv_one, one_mul]
      simpa using aux_le_lem_6229 w (f.coeff i)
    · have h2 := congrArg w h_step_3613
      rw [map_mul, map_pow, hA1, one_pow, mul_one, hD1] at h2
      exact h2
  have h_step_21078 : primeSum_2 {w : FinitePlace ℚ | ¬ AuxNs6688 aux_sym_3294 w} ≤
      Real.log (aux_sym_6549 (f.leadingCoeff * f.discr)) := by
    rw [← h_step_31346]
    exact (h_step_19167.1 ℚ _ _).2 hTfin hsub
  have h_step_36430 := aux_sym_2075 aux_sym_3294 α hinj h_step_34161
  rw [NumberField.discr_rat] at h_step_36430
  simp only [Int.cast_one, abs_one, Real.log_one, add_zero] at h_step_36430
  have h_step_39491 : diffHeight_2 α / finrank ℚ E ≤
      (1 + ε) * Real.log (aux_sym_6549 (f.leadingCoeff * f.discr)) + aux_sym_9577 := by
    have : (1 + ε) * primeSum_2 {w : FinitePlace ℚ | ¬ AuxNs6688 aux_sym_3294 w} ≤
        (1 + ε) * Real.log (aux_sym_6549 (f.leadingCoeff * f.discr)) :=
      mul_le_mul_of_nonneg_left h_step_21078 (by linarith)
    linarith
  let x : Fin f.natDegree × Fin f.natDegree → E := fun p => α p.1 - α p.2
  have hdiff : diffHeight_2 α = Real.log (mulHeight x) := rfl
  have h_step_12597 : ∀ v : InfinitePlace E, ∃ p, v (x p) = ‖aux_sym_7014 - aux_sym_619‖ := by
    intro v
    obtain ⟨i, hi⟩ := aux_lem_26987 f α hα v.embedding aux_sym_7014 aux_sym_10234
    obtain ⟨j, hj⟩ := aux_lem_26987 f α hα v.embedding aux_sym_619 hz2
    refine ⟨(i, j), ?_⟩
    rw [← InfinitePlace.norm_embedding_eq, map_sub, hi, hj]
  have hqv : ∀ v : InfinitePlace E, v (q : E) = |(q : ℝ)| := by
    intro v
    rw [← InfinitePlace.norm_embedding_eq, map_ratCast, Complex.norm_ratCast]
  obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace E))
  have hx : x ≠ 0 := by
    obtain ⟨p, hp⟩ := h_step_12597 v0
    intro h
    rw [h] at hp
    simp only [Pi.zero_apply, map_zero] at hp
    linarith
  have h_step_49614 : (q : E) ≠ 0 := Rat.cast_ne_zero.mpr hq
  have hy : (q : E)⁻¹ • x ^ N ≠ 0 := by
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hx
    intro h
    have := congrFun h p
    simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero,
      inv_eq_zero, h_step_49614, false_or] at this
    exact hp (pow_eq_zero_iff hN.ne' |>.mp this)
  have h_step_26561 : mulHeight x ^ N = mulHeight ((q : E)⁻¹ • x ^ N) := by
    rw [mulHeight_smul_eq_mulHeight _ (inv_ne_zero h_step_49614), mulHeight_pow]
  rw [NumberField.mulHeight_eq hy] at h_step_26561
  obtain ⟨p0, -⟩ := Function.ne_iff.mp hx
  have : Nonempty (Fin f.natDegree × Fin f.natDegree) := ⟨p0⟩
  have hfin : 1 ≤ ∏ᶠ w : FinitePlace E, ⨆ p, w (((q : E)⁻¹ • x ^ N) p) := by
    refine one_le_finprod fun w => ?_
    have hwq := hw α w hα
    obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite (f := fun p => w (x p))
    have h_step_46554 : aux_decl_97 w.1 α = w (x p) := hp.symm
    rw [h_step_46554] at hwq
    have h_step_11596 : 0 < w (q : E) := w.1.pos h_step_49614
    refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) p)
    rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_inv₀, map_pow,
      le_inv_mul_iff₀ h_step_11596, mul_one]
    exact hwq
  have h_step_4221 : (‖aux_sym_7014 - aux_sym_619‖ ^ N / |(q : ℝ)|) ^ finrank ℚ E ≤
      ∏ v : InfinitePlace E, (⨆ p, v (((q : E)⁻¹ • x ^ N) p)) ^ v.mult := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun v _ => by positivity) (fun v _ => ?_)
    refine pow_le_pow_left₀ (by positivity) ?_ _
    obtain ⟨p, hp⟩ := h_step_12597 v
    refine le_trans (le_of_eq ?_) (le_ciSup (Finite.bddAbove_range _) p)
    rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_inv₀, map_pow, hp, hqv]
    ring
  have h_step_7688 : (‖aux_sym_7014 - aux_sym_619‖ ^ N / |(q : ℝ)|) ^ finrank ℚ E ≤ mulHeight x ^ N := by
    rw [h_step_26561]
    refine h_step_4221.trans (le_mul_of_one_le_right ?_ hfin)
    exact Finset.prod_nonneg fun v _ => pow_nonneg (Real.iSup_nonneg fun p => by positivity) _
  have hn : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.mpr finrank_pos
  have aux_sym_3331 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h_step_27044 : 0 < |(q : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hq)
  have hH := mulHeight_pos x
  have aux_sym_5417 := Real.log_le_log (by positivity) h_step_7688
  rw [Real.log_pow, Real.log_pow, Real.log_div (by positivity) h_step_27044.ne', Real.log_pow] at aux_sym_5417
  rw [hdiff, div_le_iff₀ hn] at h_step_39491
  set L := Real.log (aux_sym_6549 (f.leadingCoeff * f.discr)) with hL
  set K := (1 + ε) * L + aux_sym_9577 with hK
  have h1 : (finrank ℚ E : ℝ) * (N * Real.log ‖aux_sym_7014 - aux_sym_619‖ - Real.log |(q : ℝ)|) ≤
      finrank ℚ E * (N * K) := by nlinarith
  have h2 := le_of_mul_le_mul_left h1 hn
  have h3 : (N : ℝ) * Real.log ‖aux_sym_7014 - aux_sym_619‖ ≤ N * (K + Real.log |(q : ℝ)| * (N : ℝ)⁻¹) := by
    rw [mul_add, mul_comm (N : ℝ) (_ * _), mul_assoc, inv_mul_cancel₀ aux_sym_3331.ne', mul_one]
    linarith
  have key := le_of_mul_le_mul_left h3 aux_sym_3331
  rw [Real.rpow_def_of_pos h_step_3470, Real.rpow_def_of_pos h_step_27044, ← Real.exp_add, ← Real.exp_add]
  calc ‖aux_sym_7014 - aux_sym_619‖ = Real.exp (Real.log ‖aux_sym_7014 - aux_sym_619‖) := (Real.exp_log hcpos).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by rw [← hL]; linarith)

end AuxNs4892


theorem AuxNs4892 : auxDef_11495 := by
  intro aux_sym_4142 h_step_19167 aux_sym_2075 d ε hε
  obtain ⟨aux_sym_9577, hB0⟩ := aux_sym_2075 d 1 ε hε
  refine ⟨Real.exp aux_sym_9577, (Real.exp_pos _).le, ?_⟩
  intro f N q hd hD hN hq hw aux_sym_7014 aux_sym_10234 aux_sym_619 hz2
  subst hd
  let E := SplittingField (f.map (algebraMap ℤ ℚ))
  have : NumberField E := {}
  have hs : (f.map (algebraMap ℤ E)).Splits := by
    rw [show algebraMap ℤ E = (algebraMap ℚ E).comp (algebraMap ℤ ℚ) from RingHom.ext_int _ _,
      ← Polynomial.map_map]
    exact SplittingField.splits _
  exact AuxNs4892.bound aux_sym_4142 h_step_19167 ε aux_sym_9577 hε f N q
    (fun aux_sym_3294 α => hB0 ℚ E (by simp) aux_sym_3294 α) hD hN hq (hw E) hs aux_sym_7014 aux_sym_619 aux_sym_10234 hz2

end aux_sym_5167.aux_sym_7962.aux_sym_279

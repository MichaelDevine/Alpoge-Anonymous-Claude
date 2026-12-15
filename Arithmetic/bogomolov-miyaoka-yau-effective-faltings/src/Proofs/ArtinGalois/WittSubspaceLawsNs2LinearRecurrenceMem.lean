import Proofs.WittSubspace.WittSubspaceLawsNs2ArtinGaloisNs1088

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

namespace ArtinGaloisNs2046

theorem linear_recurrence_mem_of_coeff_val_lem {K : Type} [Field K] (V : ValuationSubring K) (n : ℕ) (c : ℕ → K) (y : K)
    (hc0 : c 0 = 1) (hc : ∀ j ≤ n, c j ∈ V)
    (h : ∑ j ∈ Finset.range (n + 1), c j * y ^ (n - j) = 0) : y ∈ V := by
  by_contra hy
  have hy0 : y ≠ 0 := fun h0 => hy (h0 ▸ V.zero_mem)
  have hinv : y⁻¹ ∈ V := (V.mem_or_inv_mem y).resolve_left hy
  rcases n with _ | n
  · simp [hc0] at h
  rw [Finset.sum_range_succ', hc0] at h
  simp only [Nat.sub_zero, one_mul] at h
  have key : y = -∑ j ∈ Finset.range (n + 1), c (j + 1) * y⁻¹ ^ j := by
    have deriv_coeff_nat_deg_le_lem_6 : y ^ n ≠ 0 := pow_ne_zero _ hy0
    apply mul_left_cancel₀ deriv_coeff_nat_deg_le_lem_6
    have e1 : ∀ j ∈ Finset.range (n + 1), y ^ n * (c (j + 1) * y⁻¹ ^ j) =
        c (j + 1) * y ^ (n + 1 - (j + 1)) := by
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 1 - (j + 1) = n - j by omega, pow_sub₀ _ hy0 hj', inv_pow]
      ring
    rw [mul_neg, Finset.mul_sum, Finset.sum_congr rfl e1, ← pow_succ]
    linear_combination h
  apply hy
  rw [key]
  refine V.neg_mem _ (V.sum_mem fun j hj => V.mul_mem _ _ (hc _ ?_) (V.pow_mem hinv _))
  have := Finset.mem_range.mp hj
  omega

theorem artin_galois_le_of_sum_lem_22 {K : Type} [Field K] (V : ValuationSubring K) (n : ℕ) (a : K) (E T : ℕ → K)
    (ha : a ∈ V) (h_step_hyp_4904 : E 0 = 1)
    (hrec : ∀ j : ℕ, (j : K) * E j = -∑ i ∈ Finset.range j, E i * T (j - i))
    (hT : ∀ t, 0 < t → t ≤ n → a * T t ∈ V) :
    ∀ j ≤ n, a ^ j * (j.factorial : K) * E j ∈ V := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  rcases j with _ | j
  · simp [h_step_hyp_4904, V.one_mem]
  have eq : a ^ (j + 1) * ((j + 1).factorial : K) * E (j + 1) =
      -∑ i ∈ Finset.range (j + 1), ((j.factorial / i.factorial : ℕ) : K) *
        (a ^ i * (i.factorial : K) * E i) * a ^ (j - i) * (a * T (j + 1 - i)) := by
    have h1 : a ^ (j + 1) * ((j + 1).factorial : K) * E (j + 1) =
        a ^ (j + 1) * (j.factorial : K) * (((j + 1 : ℕ) : K) * E (j + 1)) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [h1, hrec, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hf : (j.factorial : K) = ((j.factorial / i.factorial : ℕ) : K) * (i.factorial : K) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.factorial_dvd_factorial hi')]
    have hp : a ^ (j + 1) = a ^ i * a ^ (j - i) * a := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    rw [hf, hp]; ring
  rw [eq]
  refine V.neg_mem _ (V.sum_mem fun i hi => ?_)
  have hi' : i < j + 1 := Finset.mem_range.mp hi
  refine V.mul_mem _ _ (V.mul_mem _ _ (V.mul_mem _ _ (natCast_mem V _) (ih i hi' (by omega)))
    (V.pow_mem ha _)) (hT _ (by omega) (by omega))

theorem artin_galois_mem_of_sum_lem_12 {K : Type} [Field K] (V : ValuationSubring K) (n : ℕ) (θ a : K) (E T : ℕ → K)
    (ha : a ∈ V) (h_step_hyp_4904 : E 0 = 1)
    (hrec : ∀ j : ℕ, (j : K) * E j = -∑ i ∈ Finset.range j, E i * T (j - i))
    (hsum : ∑ j ∈ Finset.range (n + 1), E j * θ ^ (n - j) = 0)
    (hT : ∀ t, 0 < t → t ≤ n → a * T t ∈ V) : (n.factorial : K) * a * θ ∈ V := by
  have hs := artin_galois_le_of_sum_lem_22 V n a E T ha h_step_hyp_4904 hrec hT
  refine linear_recurrence_mem_of_coeff_val_lem V n (fun j => E j * ((n.factorial : K) * a) ^ j) _ (by simp [h_step_hyp_4904]) ?_ ?_
  · intro j hj
    have hd : j.factorial ∣ n.factorial ^ j := by
      rcases j with _ | j
      · simp
      · exact dvd_pow (Nat.factorial_dvd_factorial hj) (by omega)
    have : E j * ((n.factorial : K) * a) ^ j =
        (a ^ j * (j.factorial : K) * E j) * ((n.factorial ^ j / j.factorial : ℕ) : K) := by
      have hc : ((n.factorial ^ j : ℕ) : K) =
          (j.factorial : K) * ((n.factorial ^ j / j.factorial : ℕ) : K) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
      rw [mul_pow, ← Nat.cast_pow, hc]; ring
    rw [this]
    exact V.mul_mem _ _ (hs j hj) (natCast_mem V _)
  · have e : ∀ j ∈ Finset.range (n + 1), E j * ((n.factorial : K) * a) ^ j *
        ((n.factorial : K) * a * θ) ^ (n - j) =
          ((n.factorial : K) * a) ^ n * (E j * θ ^ (n - j)) := by
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_pow _ θ, show ((n.factorial : K) * a) ^ n = ((n.factorial : K) * a) ^ j *
        ((n.factorial : K) * a) ^ (n - j) by rw [← pow_add, Nat.add_sub_cancel' hj']]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, hsum, mul_zero]

end ArtinGaloisNs2046

namespace ArtinGaloisNs2046

theorem submodule_le_lem_2 {K : Type} [Field K] (φ d q : K) (hq : q ≠ 0) (w t : ℕ) :
    (φ * d ^ w) ^ t = (q ^ (w * t))⁻¹ * (φ * (d * q) ^ w) ^ t := by
  field_simp
  ring

end ArtinGaloisNs2046

theorem ArtinGaloisNs2046 : IsWittSubspaceEqPred488 := by
  intro hL hML h_le_hyp_5486 N₀ N w K _ _ _ X s b hB IsPolyCoeffNatDegLePred6 hN hw v core_arithmetic_eq_lem_15176 φ hφ h_step_hyp_29500 V hV
  obtain ⟨A, hA⟩ := h_le_hyp_5486 N₀ N w
  have h_eq_hyp_2338 := hA K X s b hB IsPolyCoeffNatDegLePred6 hN hw v φ hφ h_step_hyp_29500
  obtain ⟨β, h_ne_zero_hyp_1262⟩ := hL.val_fld_5240 ArtinGaloisStruct462 v fun n => core_arithmetic_eq_lem_15176.apply_natCast_le_one (by simp) (by simp)
  obtain ⟨matrix_linear_mem_lem_1702, hfd, -⟩ := hL.coreArithmeticDef_992 ArtinGaloisStruct462 K X s b hB
  have det_eq_lem_132 := hB.two
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j => V.valuation (X.x - algebraMap ArtinGaloisStruct462 K (b j)))
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  have hx : ∀ c, X.x ≠ algebraMap ArtinGaloisStruct462 K c := fun c h => matrix_linear_mem_lem_1702 (h ▸ isAlgebraic_algebraMap c)
  have : FiniteDimensional ArtinGaloisStruct462⟮X.x⟯ K := hfd
  set θ := φ * (X.x - algebraMap ArtinGaloisStruct462 K (b i)) ^ w with hθ
  set q := ∏ l ∈ Finset.univ.erase i, (X.x - algebraMap ArtinGaloisStruct462 K (b l)) with hq
  set q' : ArtinGaloisStruct462⟮X.x⟯ :=
    ∏ l ∈ Finset.univ.erase i, (AdjoinSimple.gen ArtinGaloisStruct462 X.x - algebraMap ArtinGaloisStruct462 ArtinGaloisStruct462⟮X.x⟯ (b l))
  have h_step_hyp_62604 : algebraMap ArtinGaloisStruct462⟮X.x⟯ K q' = q := by
    simp only [q', q, map_prod, map_sub, AdjoinSimple.algebraMap_gen,
      ← IsScalarTower.algebraMap_apply]
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => sub_ne_zero.mpr (hx _)
  have h_step_hyp_28732 : derivDef_8 X b = (X.x - algebraMap ArtinGaloisStruct462 K (b i)) * q :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  obtain ⟨e, he0, hrec, hsum⟩ := hL.matrix_linear_ne_of_mvpoly_poly_lem ArtinGaloisStruct462⟮X.x⟯ K θ
  set n := finrank ArtinGaloisStruct462⟮X.x⟯ K with hn
  have hnN : n ≤ N := by
    have : n = deg_ne_lem X := rfl
    nlinarith
  set a : K := (N.factorial : K) ^ N with ha
  have key := ArtinGaloisNs2046.artin_galois_mem_of_sum_lem_12 V n θ a (fun j => algebraMap ArtinGaloisStruct462⟮X.x⟯ K (e j))
    (fun t => algebraMap ArtinGaloisStruct462⟮X.x⟯ K (Algebra.trace ArtinGaloisStruct462⟮X.x⟯ K (θ ^ t)))
    (V.pow_mem (natCast_mem V _) _)
    (by simp [he0]) ?_ ?_ ?_
  · obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hnN
    have : (N.factorial : K) ^ (N + 1) * φ * (X.x - algebraMap ArtinGaloisStruct462 K (b i)) ^ w =
        (c : K) * ((n.factorial : K) * a * θ) := by
      have hc' : (N.factorial : K) = (n.factorial : K) * c := by rw [hc, Nat.cast_mul]
      rw [hθ, ha, pow_succ]
      linear_combination ((N.factorial : K) ^ N * φ * (X.x - algebraMap ArtinGaloisStruct462 K (b i)) ^ w) * hc'
    refine ⟨i, ?_⟩
    rw [this]
    exact V.mul_mem _ _ (natCast_mem V c) key
  · intro j
    have := congrArg (algebraMap ArtinGaloisStruct462⟮X.x⟯ K) (hrec j)
    simpa only [map_neg, map_sum, map_mul, map_natCast] using this
  · simpa only [Algebra.smul_def] using hsum
  · intro t ht core_arithmetic_eq_lem_4152
    have hnd : n = deg_ne_lem X := rfl
    have hC := (h_eq_hyp_2338 t ht (by omega)).1 core_arithmetic_eq_lem_15176
    obtain ⟨hIs, matrix_linear_eq_lem_5466⟩ := hL.primeDef_30 ArtinGaloisStruct462 K X s b hB w φ hφ t
    set p := mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ t) with hp
    have hM := hML ArtinGaloisStruct462 K β V X.x s (w * t) b i (C ((N.factorial : ArtinGaloisStruct462) ^ N) * p) ?_ hB.inj det_eq_lem_132
      hx ?_
      (fun j => hi j (Finset.mem_univ j)) ?_
    · convert hM using 1
      have matrix_linear_eq_of_mvpoly_poly_lem_12 : aeval X.x p = algebraMap ArtinGaloisStruct462⟮X.x⟯ K (aeval (AdjoinSimple.gen ArtinGaloisStruct462 X.x) p) := by
        rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
      have h_ne_zero_hyp_728 : θ ^ t = (q' ^ (w * t))⁻¹ • ((φ * derivDef_8 X b ^ w) ^ t) := by
        rw [Algebra.smul_def, map_inv₀, map_pow, h_step_hyp_62604, h_step_hyp_28732, hθ]
        exact ArtinGaloisNs2046.submodule_le_lem_2 φ _ q polynomial_rings_eq_lem_1442 w t
      have h_step_hyp_34870 : aeval (AdjoinSimple.gen ArtinGaloisStruct462 X.x) p =
          Algebra.trace ArtinGaloisStruct462⟮X.x⟯ K ((φ * derivDef_8 X b ^ w) ^ t) := hIs
      rw [aeval_mul, aeval_C, matrix_linear_eq_of_mvpoly_poly_lem_12, h_step_hyp_34870, h_ne_zero_hyp_728, LinearMap.map_smul, smul_eq_mul, map_mul, map_inv₀,
        map_pow (algebraMap ArtinGaloisStruct462⟮X.x⟯ K), h_step_hyp_62604, ha, map_pow (algebraMap ArtinGaloisStruct462 K),
        map_natCast (algebraMap ArtinGaloisStruct462 K)]
      ring
    · intro c
      rw [hV c, h_ne_zero_hyp_1262]
      exact NNReal.coe_le_one
    · calc (C ((N.factorial : ArtinGaloisStruct462) ^ N) * p).natDegree ≤ p.natDegree := natDegree_C_mul_le _ _
        _ ≤ (s - 2) * w * t := matrix_linear_eq_lem_5466
        _ ≤ (s - 1) * (w * t) := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    · intro j hj
      have coeff_ne_zero_of_val_lem : b i - b j ≠ 0 := sub_ne_zero.mpr (hB.inj.ne hj.symm)
      have hρ : (0 : ℝ) < β (b i - b j) :=
        NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff β).mpr coeff_ne_zero_of_val_lem))
      have hP := hL.poly ArtinGaloisStruct462 β (b i) _ hρ
      rw [hP.mul, hP.const]
      have h1 := hC i j hj
      rw [h_ne_zero_hyp_1262] at h1
      push_cast [map_pow, one_mul] at h1 ⊢
      exact h1

end Arithmetic2.Parshin.WittSubspaceLawsNs2

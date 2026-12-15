import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem core_arithmetic_eq_of_abs_sum_lem_6 {ι : Type} {Pl : ι → Type} (o o' : Σ i, Pl i) (ho : o'.1 = o.1) (coeff_ne_zero_of_val_lem : o' ≠ o) (f : (Σ i, Pl i) → ℤ)
    (fin : {P | f ⟨o.1, P⟩ ≠ 0}.Finite) (sum : ∑ᶠ P, f ⟨o.1, P⟩ = 0)
    (lo : ∀ γ, γ.1 = o.1 → (if γ = o then 1 else if γ = o' then -1 else 0) ≤ f γ) :
    ∀ γ, γ.1 = o.1 → f γ = if γ = o then 1 else if γ = o' then -1 else 0 := by
  obtain ⟨i, Q⟩ := o
  obtain ⟨_, Q'⟩ := o'
  obtain rfl := ho
  rintro ⟨_, P⟩ rfl
  have hq : Q' ≠ Q := fun h => coeff_ne_zero_of_val_lem (h ▸ rfl)
  let s := fin.toFinset ∪ {Q, Q', P}
  rw [finsum_eq_sum_of_support_subset (s := s) _ fun x hx => by simp [s, Function.mem_support.mp hx]] at sum
  refine ((Finset.sum_eq_sum_iff_of_le (s := s) fun x _ => lo ⟨_, x⟩ rfl).mp ?_ P (by simp [s])).symm
  have : ∀ x, (if x = Q then 1 else if x = Q' then -1 else 0 : ℤ) =
      (if x = Q then 1 else 0) - if x = Q' then 1 else 0 := fun x => by
    by_cases h : x = Q
    · simp [h, hq.symm]
    · simp only [h, if_false]
      split_ifs <;> rfl
  simp only [sum, Sigma.mk.injEq, heq_eq_eq, true_and, this, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp [s]

theorem core_arithmetic_eq_lem_14206 : IsMatrixLinearEqPred1304 := by
  intro T hb hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM hS β hβ hl k t ht matrix_eq_zero_lem_168 h1
  have hC := T.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hR := T.matrix_linear_eq_lem_7804.val_fld_1726.mean L Ω t₀ hB
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have K := T.matrix_linear_eq_lem_7804.val_fld_6114 L Ω F b.1 S M.toCoreArithmeticNs3360 (T.matrix_linear_eq_lem_7804.val_fld_6612 L Ω t₀ hB b) hM.toCoreArithmeticNs1792
  have matrixLinearDef_1292 := T.matrix_linear_eq_lem_7804.form.val_fld_4822 L Ω F t₀ hB X b S M hM
  have co := T.loc.coord L Ω F t₀ hB X b S M hM
  have IsNormLePred22 := T.loc.val_fld_226 L Ω F t₀ hB X b S M hM
  have sk := T.loc.skel L S
  obtain ⟨n1, d1⟩ := Finset.mem_filter.mp hβ
  obtain ⟨f1, f2, -, linear_recurrence_eq_lem_836⟩ := sk.2.2.2.1 β n1 ((sk.2.2.2.2.1 hS β n1).2 hβ).1
  have tt := (linear_recurrence_eq_lem_836 _ (S.artin_galois_ne_zero_lem_92.mpr f1)).mpr (.inr rfl)
  have d0 : S.d (S.matrix_linear_eq_lem_3368 β).1 = 0 := (hS.2 _ (S.artin_galois_ne_zero_lem_92.mpr n1)).mpr (by rwa [S.prop_fld_1118])
  have hO := ((hb L Ω F t₀ hB X b S M hM k).1 t).mp ht
  obtain ⟨⟨CoreArithmeticNs3954, -, G2⟩, -⟩ := T.val_fld_6154 L Ω F t₀ hB X b S M hM
  have matrixLinearDef_936 : ∀ γ, M.gen X γ ≠ 0 := fun γ h => CoreArithmeticNs3954.ne γ (by simp [h])
  have abelianHeightsDef_526 : convex_measure_eq_lem_128 X M k (S.log_eventually_lem_8 β) t ≠ 0 := fun h => by simp [h, Place.artin_galois_eq_zero_lem_4] at h1
  have v1 := (hM.core_arithmetic_iff_lem_1046 (hO (S.log_eventually_lem_8 β)).2.1).mpr abelianHeightsDef_526
  have t0 : t ≠ 0 := fun h => by simp [h] at v1
  have MatrixLinearNs2180 : ∀ γ, t * M.gen X γ ^ k ≠ 0 := fun γ => mul_ne_zero t0 (pow_ne_zero _ (matrixLinearDef_936 γ))
  have card_le_of_mvpoly_poly_lem_20 : ∀ γ, 0 ≤ M.idealIdealDef Ω γ (t * M.gen X γ ^ k) +
      if γ ∈ S.convexMeasureDef_14 then M.idealIdealDef Ω (S.matrix_linear_eq_lem_3368 γ) (t * M.gen X γ ^ k) else 0 := fun γ =>
    (M.core_arithmetic_le_lem_6458 hC (MatrixLinearNs2180 γ) (hO γ).1).trans_eq (hM.sum_le_lem_1498 hC hR hm.group γ (MatrixLinearNs2180 γ))
  have sg : ∀ γ ∈ S.convexMeasureDef_14, ∀ δ, M.idealIdealDef Ω δ (t * M.gen X (S.matrix_linear_eq_lem_3368 γ) ^ k) = M.idealIdealDef Ω δ (t * M.gen X γ ^ k) :=
    fun γ hγ δ => by
    have c0 : ((-1) ^ k : Ω) ≠ 0 := pow_ne_zero _ (by simp)
    rw [(T.loc.val_fld_974 L Ω F t₀ hB X b S M hM γ hγ).1, neg_pow, mul_left_comm, show ((-1) ^ k : F) =
      algebraMap Ω F ((-1) ^ k) by simp, K.matrix_eq_lem_2122 _ _ _ ((map_ne_zero _).mpr c0) (MatrixLinearNs2180 γ), K.combinatorics_graph_lt_lem_382 _ _ c0, zero_add]
  obtain ⟨ArtinGaloisNs2546, -, ArtinGaloisNs678⟩ := ((T.mul L Ω F t₀ hB X b S M hM).2 _ CoreArithmeticNs3954).1 k
  have dg := (T.deg L Ω F t₀ hB X b S M hM _ ArtinGaloisNs2546).2.1 t t0 (S.matrix_linear_eq_lem_3368 β).1
  simp only [Pi.pow_apply, Pi.inv_apply, zpow_natCast, inv_pow, div_inv_eq_mul] at dg
  refine core_arithmetic_eq_of_abs_sum_lem_6 _ _ tt (fun h => f2 (S.inj_bij_eq_lem_2 h)) (fun γ : S.CoreArithmeticNs3758 => M.idealIdealDef Ω γ (t * M.gen X γ ^ k)) dg.1
    (dg.2.trans ?_) fun γ hγ => ?_
  · have := (ArtinGaloisNs678 (S.matrix_linear_eq_lem_3368 β).1).2.1
    rw [(G2 _).1, d0, mul_zero] at this
    simpa using this
  split_ifs with a1 a2
  · rw [a1, sg β n1]
    obtain ⟨a, ha, h, hh, e⟩ := matrix_eq_zero_lem_168
    have s1 := (IsNormLePred22 _ f1 _ (hO _).1 v1).1
    rw [show (S.log_eventually_lem_8 β).2.nat_deg_exists_lem (M.red (S.log_eventually_lem_8 β).1 (t * M.gen X (S.log_eventually_lem_8 β) ^ k)) = 1 from h1, Int.cast_one, one_mul,
      ← zpow_natCast, (matrixLinearDef_1292 _ k t).2.1, tt, ← (matrixLinearDef_1292 β k t).2.1, zpow_natCast] at s1
    have x0 : M.par β ≠ 0 := fun h => by simpa [h] using (co β).2.2.1
    have core_arithmetic_le_lem_1694 := (co (S.matrix_linear_eq_lem_3368 β)).2.2.1
    have h_step_hyp_7516 : M.v (S.matrix_linear_eq_lem_3368 β).1 (t * M.gen X β ^ k) ≠ 0 := (map_ne_zero _).mpr (MatrixLinearNs2180 β)
    have s2 : M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par (S.matrix_linear_eq_lem_3368 β) * h - t * M.gen X β ^ k) < M.v (S.matrix_linear_eq_lem_3368 β).1 (t * M.gen X β ^ k) := by
      have : M.par (S.matrix_linear_eq_lem_3368 β) * h - t * M.gen X β ^ k = -(M.par β * a) := by rw [e]; ring
      rw [this, Valuation.map_neg, map_mul]
      refine (mul_le_of_le_one_right' ha.2.2).trans_lt (not_le.mp fun h' => ?_)
      exact (s1.trans_lt hl).not_ge ((log_iff_lem_6 ((map_ne_zero _).mpr x0) h_step_hyp_7516).mpr h')
    have witt_subspace_eq_lem_2272 := Valuation.map_eq_of_sub_lt _ s2
    rw [map_mul, core_arithmetic_le_lem_1694, one_mul] at witt_subspace_eq_lem_2272
    have h0 : h ≠ 0 := fun h' => h_step_hyp_7516 (by rw [← witt_subspace_eq_lem_2272, h', map_zero])
    have witt_subspace_eq_lem_3180 : M.idealIdealDef Ω (S.matrix_linear_eq_lem_3368 β) (M.par (S.matrix_linear_eq_lem_3368 β) * h) = M.idealIdealDef Ω (S.matrix_linear_eq_lem_3368 β) (t * M.gen X β ^ k) :=
      hM.core_arithmetic_ne_zero_lem_508 hC hR (hm.group _) _ s2
    obtain ⟨c, hc⟩ := K.scale (S.matrix_linear_eq_lem_3368 β).1 h h0
    rw [← witt_subspace_eq_lem_3180, K.matrix_eq_lem_2122 _ _ _ (fun h' => by simp [h'] at core_arithmetic_le_lem_1694) h0, K.matrix_linear_eq_of_ideal_lem_72 _ _ 1 (by rwa [one_smul]), one_smul,
      (hM.par _).2.1, K.matrix_linear_eq_of_ideal_lem_72 _ _ c hc]
    have witt_subspace_le_lem_560 := (IsNormLePred22 _ (S.artin_galois_ne_zero_lem_92.mpr n1) (c • h) (fun x hx => by
      rw [Algebra.smul_def]
      simpa using x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (x.artin_galois_eq_lem_1500 hC.val_fld_270 c) (hh.1 x (M.core_arithmetic_iff_lem_572.mp hx))) hc).1
    rw [K.smul, witt_subspace_eq_lem_2272] at hc
    have c0 : b.1 c ≠ 0 := left_ne_zero_of_mul_eq_one hc
    have core_arithmetic_eq_lem_5898 := congrArg matrixLinearDef_900 hc
    have polynomial_rings_lt_lem_158 : M.v β.1 h ≠ 0 := (map_ne_zero _).mpr h0
    have val_mem_lem_44 := (log_iff_lem_6 one_ne_zero polynomial_rings_lt_lem_158).mpr hh.2.1
    rw [artin_galois_le_lem_1172 c0 h_step_hyp_7516, matrix_linear_eq_zero_lem_146] at core_arithmetic_eq_lem_5898
    rw [S.prop_fld_1118, K.smul, artin_galois_le_lem_1172 c0 polynomial_rings_lt_lem_158, ((co β).2.2.2 n1).2] at witt_subspace_le_lem_560
    rw [matrix_linear_eq_zero_lem_146] at val_mem_lem_44
    have convexMeasureDef_642 := ((co β).2.2.2 n1).1
    have : ((-1 : ℤ) : ℝ) < (S.matrix_linear_eq_lem_3368 β).2.nat_deg_exists_lem (M.red (S.matrix_linear_eq_lem_3368 β).1 (c • h)) :=
      lt_of_mul_lt_mul_right (by push_cast; linarith) convexMeasureDef_642.le
    have := Int.cast_lt.mp this
    omega
  · have := card_le_of_mvpoly_poly_lem_20 (S.log_eventually_lem_8 β)
    rw [if_pos f1, K.matrix_linear_eq_of_ideal_lem_72 _ _ 1 (by rwa [one_smul]), one_smul,
      show (S.log_eventually_lem_8 β).2.nat_deg_exists_lem (M.red (S.log_eventually_lem_8 β).1 (t * M.gen X (S.log_eventually_lem_8 β) ^ k)) = 1 from h1] at this
    rw [a2, sg _ f1]
    omega
  · have := card_le_of_mvpoly_poly_lem_20 γ
    rwa [if_neg fun h => ((linear_recurrence_eq_lem_836 γ h).mp hγ).elim a1 a2, add_zero] at this

end Arithmetic2.Parshin.Loc

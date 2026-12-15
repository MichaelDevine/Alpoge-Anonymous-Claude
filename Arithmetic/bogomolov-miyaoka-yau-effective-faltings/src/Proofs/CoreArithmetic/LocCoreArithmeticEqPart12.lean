import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_9842 : IsMatrixLinearEqPred1388 := by
  intro T hb hI hD hT L Ω F _ _ _ _ _ _ t₀ hB X b S M hM hS β hβ hl k t ht matrix_eq_zero_lem_168 h1 μ hμ
  have IsPolynomialRingsIffPred48 := hT L Ω F t₀ hB X b S M hM hS β hβ hl k t ht matrix_eq_zero_lem_168 h1
  have hC := T.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hR := T.matrix_linear_eq_lem_7804.val_fld_1726.mean L Ω t₀ hB
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have K := T.matrix_linear_eq_lem_7804.val_fld_6114 L Ω F b.1 S M.toCoreArithmeticNs3360 (T.matrix_linear_eq_lem_7804.val_fld_6612 L Ω t₀ hB b) hM.toCoreArithmeticNs1792
  have matrixLinearDef_1292 := T.matrix_linear_eq_lem_7804.form.val_fld_4822 L Ω F t₀ hB X b S M hM
  have co := T.loc.coord L Ω F t₀ hB X b S M hM
  have go := T.loc.val_fld_974 L Ω F t₀ hB X b S M hM
  have sk := T.loc.skel L S
  obtain ⟨n1, d1⟩ := Finset.mem_filter.mp hβ
  obtain ⟨f1, f2, -, linear_recurrence_eq_lem_836⟩ := sk.2.2.2.1 β n1 ((sk.2.2.2.2.1 hS β n1).2 hβ).1
  have tt := (linear_recurrence_eq_lem_836 _ (S.artin_galois_ne_zero_lem_92.mpr f1)).mpr (.inr rfl)
  have hO := ((hb L Ω F t₀ hB X b S M hM k).1 t).mp ht
  have matrixLinearDef_936 : ∀ γ, M.gen X γ ≠ 0 := fun γ h => (T.val_fld_6154 L Ω F t₀ hB X b S M hM).1.1.ne γ (by simp [h])
  have abelianHeightsDef_526 : convex_measure_eq_lem_128 X M k (S.log_eventually_lem_8 β) t ≠ 0 := fun h => by simp [h, Place.artin_galois_eq_zero_lem_4] at h1
  have v1 := (hM.core_arithmetic_iff_lem_1046 (hO (S.log_eventually_lem_8 β)).2.1).mpr abelianHeightsDef_526
  have t0 : t ≠ 0 := fun h => by simp [h] at v1
  have MatrixLinearNs2180 : ∀ γ, t * M.gen X γ ^ k ≠ 0 := fun γ => mul_ne_zero t0 (pow_ne_zero _ (matrixLinearDef_936 γ))
  have x0 : ∀ γ, M.par γ ≠ 0 := fun γ h => by simpa [h] using (co γ).2.2.1
  have sg : ∀ γ ∈ S.convexMeasureDef_14, ∀ δ, M.idealIdealDef Ω δ (t * M.gen X (S.matrix_linear_eq_lem_3368 γ) ^ k) = M.idealIdealDef Ω δ (t * M.gen X γ ^ k) :=
    fun γ hγ δ => by
    have c0 : ((-1) ^ k : Ω) ≠ 0 := pow_ne_zero _ (by simp)
    rw [(go γ hγ).1, neg_pow, mul_left_comm, show ((-1) ^ k : F) =
      algebraMap Ω F ((-1) ^ k) by simp, K.matrix_eq_lem_2122 _ _ _ ((map_ne_zero _).mpr c0) (MatrixLinearNs2180 γ), K.combinatorics_graph_lt_lem_382 _ _ c0, zero_add]
  have card_le_of_mvpoly_poly_lem_20 : ∀ γ, (M.idealIdealDef Ω γ (t * M.gen X γ ^ k) +
      if γ ∈ S.convexMeasureDef_14 then M.idealIdealDef Ω (S.matrix_linear_eq_lem_3368 γ) (t * M.gen X γ ^ k) else 0) = 0 →
      ∀ x, M.Over x γ → x.nat_deg_exists_lem (t * M.gen X γ ^ k) = 0 := fun γ h =>
    (M.core_arithmetic_iff_lem_914 hC (MatrixLinearNs2180 γ) (hO γ).1).mp ((hM.sum_le_lem_1498 hC hR hm.group γ (MatrixLinearNs2180 γ)).trans h)
  have h_eq_hyp_8490 : (S.log_eventually_lem_8 β).2.nat_deg_exists_lem (M.red (S.log_eventually_lem_8 β).1 (t * M.gen X (S.log_eventually_lem_8 β) ^ k)) = 1 := h1
  have ne : S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β) ≠ S.matrix_linear_eq_lem_3368 β := fun h => f2 (S.inj_bij_eq_lem_2 h)
  have matrix_linear_mem_lem_1776 := card_le_of_mvpoly_poly_lem_20 (S.log_eventually_lem_8 β) (by
    rw [if_pos f1, K.matrix_linear_eq_of_ideal_lem_72 _ _ 1 (by rwa [one_smul]), one_smul, h_eq_hyp_8490, ← sg _ f1, IsPolynomialRingsIffPred48 _ tt, if_neg ne, if_pos rfl]
    rfl)
  have convexMeasureDef_642 := ((co _).2.2.2 f1).1
  have μb : b.1 μ ≠ 0 := fun h => by simp [hμ, h, matrix_linear_eq_zero_lem_502] at convexMeasureDef_642
  have core_arithmetic_ne_zero_lem_264 : μ ≠ 0 := (map_ne_zero _).mp μb
  have μ1 : b.1 μ < 1 := (log_iff_lem_10 μb).mp (hμ ▸ convexMeasureDef_642)
  have core_arithmetic_le_lem_4344 : M.val_le_lem_110 X k (S.matrix_linear_eq_lem_3368 β).1 t = b.1 μ := by
    have IsNormLePred22 := T.loc.val_fld_226 L Ω F t₀ hB X b S M hM _ f1
    have a1 := (IsNormLePred22 _ (hO _).1 v1).1
    have a2 := (IsNormLePred22 _ (fun x hx => x.core_arithmetic_ne_zero_lem_790 hC (MatrixLinearNs2180 _) (matrix_linear_mem_lem_1776 x hx)) (by rw [map_inv₀, v1, inv_one])).1
    rw [hM.core_arithmetic_ne_zero_lem_542 v1, Place.artin_galois_eq_lem_9850 _ hC.val_eq_lem_308 ((hM.core_arithmetic_iff_lem_1046 v1.le).mp v1), h_eq_hyp_8490, map_inv₀, log_le_lem_40] at a2
    rw [h_eq_hyp_8490] at a1
    have polynomial_rings_lt_lem_158 : M.v (S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β)).1 (t * M.gen X (S.log_eventually_lem_8 β) ^ k) ≠ 0 := (map_ne_zero _).mpr (MatrixLinearNs2180 _)
    rw [← tt, ← (matrixLinearDef_1292 _ k t).2.1, zpow_natCast]
    push_cast at a1 a2
    exact le_antisymm ((log_iff_lem_6 μb polynomial_rings_lt_lem_158).mp (by linarith)) ((log_iff_lem_6 polynomial_rings_lt_lem_158 μb).mp (by linarith))
  have val_iff_lem_160 : ∀ γ, (∀ x, M.Over x γ → x.nat_deg_exists_lem (t * M.gen X γ ^ k) = 0) → b.1 μ ≤ M.val_le_lem_110 X k γ.1 t →
      b.1 μ ≤ M.val_le_lem_110 X k (S.matrix_linear_eq_lem_3368 γ).1 t → ∃ u ∈ M.CoreArithmeticNs16 γ, algebraMap Ω F μ = t * M.gen X γ ^ k * u := fun γ a1 a2 a3 => by
    rw [← (matrixLinearDef_1292 γ k t).1, zpow_natCast] at a2
    rw [← (matrixLinearDef_1292 γ k t).2.1, zpow_natCast] at a3
    refine ⟨algebraMap Ω F μ * (t * M.gen X γ ^ k)⁻¹, ⟨fun x hx => ?_, ?_, ?_⟩, by field_simp [matrixLinearDef_936 γ]⟩
    · simpa only [add_zero] using x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (x.artin_galois_eq_lem_1500 hC.val_fld_270 μ) (x.core_arithmetic_ne_zero_lem_790 hC (MatrixLinearNs2180 γ) (a1 x hx))
    · rw [map_mul, map_inv₀, hM.ext]
      exact div_le_one_of_le₀ a2 zero_le
    · rw [map_mul, map_inv₀, hM.ext]
      exact div_le_one_of_le₀ a3 zero_le
  refine ⟨fun γ hγ coeff_ne_zero_of_val_lem => ?_, ?_⟩
  · by_cases a2 : γ = S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β)
    · refine val_iff_lem_160 γ (fun x hx => ?_) (by rw [hγ, core_arithmetic_le_lem_4344]) ?_
      · rw [a2] at hx ⊢
        rw [← matrix_linear_mem_lem_1776 x (M.core_arithmetic_iff_lem_572.mp hx), (go _ f1).1, neg_pow, mul_left_comm]
        rcases neg_one_pow_eq_or F k with h | h <;> simp [h, x.artin_galois_eq_lem_102 hC.val_eq_lem_308]
      · rw [a2, S.prop_fld_1118, ← (matrixLinearDef_1292 _ k t).1, zpow_natCast, v1]
        exact μ1.le
    · have nn : γ ∉ S.convexMeasureDef_14 := fun h => ((linear_recurrence_eq_lem_836 γ h).mp hγ).elim coeff_ne_zero_of_val_lem a2
      refine val_iff_lem_160 γ (card_le_of_mvpoly_poly_lem_20 γ ?_) (by rw [hγ, core_arithmetic_le_lem_4344]) (by rw [S.core_arithmetic_iff_lem_156.mp nn, hγ, core_arithmetic_le_lem_4344])
      rw [if_neg nn, IsPolynomialRingsIffPred48 γ hγ, if_neg coeff_ne_zero_of_val_lem, if_neg a2, add_zero]
  · obtain ⟨a, ha, h, hh, e⟩ := matrix_eq_zero_lem_168
    have core_arithmetic_le_lem_1694 := (co (S.matrix_linear_eq_lem_3368 β)).2.2.1
    rw [← (matrixLinearDef_1292 β k t).2.1, zpow_natCast] at core_arithmetic_le_lem_4344
    have mvpolyPolyDef_720 : M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β) < b.1 μ := not_le.mp fun h' =>
      (hμ ▸ hl).not_ge ((log_iff_lem_6 ((map_ne_zero _).mpr (x0 β)) μb).mpr h')
    have matrix_linear_le_lem_2338 : ∀ a ∈ M.CoreArithmeticNs16 β, ∀ h, t * M.gen X β ^ k = M.par β * a + M.par (S.matrix_linear_eq_lem_3368 β) * h →
        M.v (S.matrix_linear_eq_lem_3368 β).1 h = b.1 μ ∧ M.idealIdealDef Ω (S.matrix_linear_eq_lem_3368 β) h = 0 := fun a ha h e => by
      have s2 : M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par (S.matrix_linear_eq_lem_3368 β) * h - t * M.gen X β ^ k) < M.v (S.matrix_linear_eq_lem_3368 β).1 (t * M.gen X β ^ k) := by
        have : M.par (S.matrix_linear_eq_lem_3368 β) * h - t * M.gen X β ^ k = -(M.par β * a) := by rw [e]; ring
        rw [this, Valuation.map_neg, map_mul, core_arithmetic_le_lem_4344]
        exact (mul_le_of_le_one_right' ha.2.2).trans_lt mvpolyPolyDef_720
      have witt_subspace_eq_lem_2272 := Valuation.map_eq_of_sub_lt _ s2
      rw [map_mul, core_arithmetic_le_lem_1694, one_mul, core_arithmetic_le_lem_4344] at witt_subspace_eq_lem_2272
      have witt_subspace_eq_lem_3180 : M.idealIdealDef Ω (S.matrix_linear_eq_lem_3368 β) (M.par (S.matrix_linear_eq_lem_3368 β) * h) = M.idealIdealDef Ω (S.matrix_linear_eq_lem_3368 β) (t * M.gen X β ^ k) :=
        hM.core_arithmetic_ne_zero_lem_508 hC hR (hm.group _) _ s2
      rw [← sg β n1, IsPolynomialRingsIffPred48 _ rfl, if_pos rfl, K.matrix_eq_lem_2122 _ _ _ (x0 _) fun h' => μb (by rw [← witt_subspace_eq_lem_2272, h', map_zero]),
        K.matrix_linear_eq_of_ideal_lem_72 _ _ 1 (by rwa [one_smul]), one_smul, (hM.par _).2.1] at witt_subspace_eq_lem_3180
      exact ⟨witt_subspace_eq_lem_2272, by omega⟩
    obtain ⟨g, hg, a', ha', e'⟩ := hD L Ω F t₀ hB X b S M hM β n1 h hh μ (matrix_linear_le_lem_2338 a ha h e).1.le
    have y2 : M.par (S.matrix_linear_eq_lem_3368 β) ∈ M.ring hC β := by
      have := (hM.par (S.matrix_linear_eq_lem_3368 β)).1
      rwa [M.artin_galois_iff_lem_772] at this
    have m1 : a + M.par (S.matrix_linear_eq_lem_3368 β) * a' ∈ M.ring hC β := add_mem ha (mul_mem y2 ha')
    have e2 : t * M.gen X β ^ k = M.par β * (a + M.par (S.matrix_linear_eq_lem_3368 β) * a') + M.par (S.matrix_linear_eq_lem_3368 β) * μ • g := by
      rw [e, e']
      ring
    refine ⟨_, m1, g, hg, ?_, e2⟩
    obtain ⟨s1, s2⟩ := matrix_linear_le_lem_2338 _ m1 _ e2
    rw [K.smul, mul_eq_left₀ μb] at s1
    rw [K.matrix_linear_eq_of_ideal_lem_72 _ _ μ⁻¹ (by rwa [inv_smul_smul₀ core_arithmetic_ne_zero_lem_264]), inv_smul_smul₀ core_arithmetic_ne_zero_lem_264] at s2
    rw [CoreArithmeticNs3360.ev, hm.combinatorics_graph_eq_lem_5750 (fun c hc => b.core_arithmetic_le_lem_50 hc) hg]
    exact (Place.core_arithmetic_iff_lem_16 _ hC ((hM.core_arithmetic_iff_lem_1046 s1.le).mp s1) (.inr s2.ge)).mpr s2

end Arithmetic2.Parshin.Loc

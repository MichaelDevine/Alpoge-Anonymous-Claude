import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticLtPart2
import Proofs.CoreArithmetic.ArtinGaloisNs780ArtinGaloisLe

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

theorem abs_ne_zero_lem_266 {κ : Type} [Field κ] (two : (2 : κ) = 0) {x y : κ} (e : x ^ 8 = y ^ 8) : x = y :=
  sub_eq_zero.1 (pow_eq_zero_iff (by norm_num : 8 ≠ 0) |>.1 (by c2 two, e))
theorem core_arithmetic_le_lem_414 {F : Type} [Field F] {w : Valuation F Γ} {c : Fin 4 → F} (h : ¬ ArtinGaloisNs1284.IsCoreArithmeticEqPred w c < 1) (i : Fin 4) :
    w (c i) ≤ max (w (c 0)) (w (c 1)) := by
  refine le_of_not_gt fun b => h ?_
  have b' := b.trans_le (core_arithmetic_le_lem_2832 w c i)
  exact (div_lt_one₀ (zero_le'.trans_lt b')).2 b'

theorem core_arithmetic_eq_lem_5048 (p1 : CoreArithmeticNs3856.PolynomialRingsNs244) (p2 : CoreArithmeticNs3856.BinaryPolynomial) (hg : CoreArithmeticNs3856.CoreArithmeticNs3170) : CoreArithmeticNs3856.NormStruct32 := by
  rintro K F _ _ _ _ _ _ D S a ζ X linear_recurrence_eq_lem_476 mvpolyPolyDef_720 h2 hζ hs - hN hd hO hk matrix_linear_le_lem_2088 t0 IsMatrixLinearExistsPred212 s0 sd ⟨w, hw, he⟩
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have h_eq_hyp_6650 : algebraMap K F ζ ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have convexMeasureDef_106 := hs.ne 3
  have matrix_linear_ne_zero_lem_334 : ∀ v : Valuation F Γ, 0 < v (a 3) := fun v => zero_lt_iff.2 (v.ne_zero_iff.2 convexMeasureDef_106)
  have artin_galois_le_lem_3698 : ∀ {c : K}, ‖c‖ ≤ 1 → S.polynomial_rings_lt_lem_158 (algebraMap K F c) ≤ 1 := fun {c} h => by
    simpa using (hN c 1).2 (by simpa using h)
  have h_step_hyp_9140 : ∀ {c : K}, S.polynomial_rings_lt_lem_158 (algebraMap K F c) < 1 ↔ ‖c‖ < 1 := fun {c} => by
    rw [← not_le, ← not_le, not_iff_not]; simpa using hN 1 c
  have t1 : S.polynomial_rings_lt_lem_158 (a 1 / a 3) = 1 := he.eq_one_iff_eq_one.2 (core_arithmetic_eq_lem_7106 hw)
  have log_eventually_lem_8 : ∀ c : K, ¬ S.polynomial_rings_lt_lem_158 (a 1 / a 3 - algebraMap K F c) < 1 := fun c b => by
    have := hw.2 (Polynomial.X - Polynomial.C c)
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
    refine (he.lt_one_iff_lt_one.1 b).not_ge ?_
    rw [this]
    refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
    simp
  obtain ⟨d, core_arithmetic_exists_lem_828⟩ : ∃ d, S.w d (a 1 / a 3) < 1 := by
    by_contra b
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3)⁻¹ fun d => by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_gt fun z => b ⟨d, z⟩)
    have c1 : S.polynomial_rings_lt_lem_158 (algebraMap K F c) = 1 := by
      rw [Valuation.map_sub_swap] at hc
      rw [S.polynomial_rings_lt_lem_158.map_eq_of_sub_lt (by rwa [map_inv₀, t1, inv_one]), map_inv₀, t1, inv_one]
    have c0 : algebraMap K F c ≠ 0 := fun z => by simp [z] at c1
    have matrix_linear_eq_lem_4104 := div_ne_zero (hs.ne 1) convexMeasureDef_106
    refine log_eventually_lem_8 c⁻¹ ?_
    rw [map_inv₀, show a 1 / a 3 - (algebraMap K F c)⁻¹ =
      -(((a 1 / a 3)⁻¹ - algebraMap K F c) * (a 1 / a 3) * (algebraMap K F c)⁻¹) by
        generalize a 1 / a 3 = t at matrix_linear_eq_lem_4104; field_simp; ring,
      Valuation.map_neg, map_mul, map_mul, t1, map_inv₀ S.polynomial_rings_lt_lem_158, c1, inv_one, mul_one, mul_one]
    exact hc
  obtain ⟨u0, core_arithmetic_eq_lem_20322⟩ : S.w d (a 0) = S.w d (a 3) ∧ S.w d (a 2) = S.w d (a 3) := by
    have core_arithmetic_le_lem_4224 := (p1 K F D _ _ a _ X (core_arithmetic_lt_lem_446 S d norm_ne_zero_lem_56) h_eq_hyp_6650 hs (hO d)).1
    have wz : S.w d (algebraMap K F ζ) = 1 := (pow_eq_one_iff_of_nonneg zero_le' (by norm_num : 8 ≠ 0)).1 (by
      rw [← map_pow, h_eq_hyp_6650, Valuation.map_neg, map_one])
    rw [map_div₀, div_lt_one₀ (matrix_linear_ne_zero_lem_334 _)] at core_arithmetic_exists_lem_828
    have mvpoly_poly_eq_lem_1986 : S.w d (a 3) ≤ max (S.w d (a 0)) (S.w d (a 1)) := core_arithmetic_le_lem_414 (core_arithmetic_le_lem_4224 (0, false)) 3
    have polynomial_rings_eq_lem_4406 : S.w d (a 0) ≤ max (S.w d (a 1)) (S.w d (a 3)) := core_arithmetic_le_lem_414 (core_arithmetic_le_lem_4224 (1, true)) 2
    have polynomial_rings_eq_lem_3516 : S.w d (a 2) ≤ max (S.w d (a 1)) (S.w d (a 3)) := core_arithmetic_le_lem_414 (core_arithmetic_le_lem_4224 (1, true)) 3
    have polynomial_rings_exists_lem_690 : S.w d (algebraMap K F ζ * a 3) ≤ max (S.w d (a 2)) (S.w d (algebraMap K F ζ * a 1)) :=
      core_arithmetic_le_lem_414 (core_arithmetic_le_lem_4224 (2, true)) 3
    rw [map_mul, map_mul, wz, one_mul, one_mul] at polynomial_rings_exists_lem_690
    rw [max_eq_right core_arithmetic_exists_lem_828.le] at polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
    exact ⟨le_antisymm polynomial_rings_eq_lem_4406 ((le_max_iff.1 mvpoly_poly_eq_lem_1986).resolve_right core_arithmetic_exists_lem_828.not_ge),
      le_antisymm polynomial_rings_eq_lem_3516 ((le_max_iff.1 polynomial_rings_exists_lem_690).resolve_right core_arithmetic_exists_lem_828.not_ge)⟩
  have polynomial_rings_eq_lem_6484 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = S.polynomial_rings_lt_lem_158 (a 3) := fun i => by
    fin_cases i
    · exact le_antisymm (abs_ne_zero_lem_330 S d u0.le) (abs_ne_zero_lem_330 S d u0.ge)
    · rwa [map_div₀, div_eq_one_iff_eq (matrix_linear_ne_zero_lem_334 _).ne'] at t1
    · exact le_antisymm (abs_ne_zero_lem_330 S d core_arithmetic_eq_lem_20322.le) (abs_ne_zero_lem_330 S d core_arithmetic_eq_lem_20322.ge)
    · rfl
  have top : ∀ v : Valuation F Γ, (∀ i, v (a i) = v (a 3)) → ∀ i, v (a i) = norm_le_lem v a := fun v h i => by
    obtain ⟨j, hj⟩ := core_arithmetic_exists_lem_402 v a
    rw [← hj, h, h j]
  have all := top _ polynomial_rings_eq_lem_6484
  have one : ∀ i, S.polynomial_rings_lt_lem_158 (a i / a 3) = 1 := fun i => by rw [map_div₀, polynomial_rings_eq_lem_6484, div_self (matrix_linear_ne_zero_lem_334 _).ne']
  have nd : ∀ i j, ‖mvpolyPolyDef_720 j - mvpolyPolyDef_720 i‖ ≤ max ‖mvpolyPolyDef_720 j‖ ‖mvpolyPolyDef_720 i‖ := fun i j => by
    rw [sub_eq_add_neg, ← norm_neg (mvpolyPolyDef_720 i)]; exact IsUltrametricDist.norm_add_le_max _ _
  obtain ⟨h_ne_zero_hyp_584, matrix_linear_mem_of_mvpoly_poly_lem_134⟩ : algebraMap K F linear_recurrence_eq_lem_476 ≠ 0 ∧ ¬ (‖mvpolyPolyDef_720 1‖ < 1 ∧ ‖mvpolyPolyDef_720 2‖ < 1) := by
    obtain ⟨e, matrix_linear_eq_zero_lem_1192⟩ := hg K F D S (Finset.univ.image a) (by simpa using hs.ne) hd
    have cmp : ∀ {g : F}, IsPolynomialRingsIffPred48 (S.w e g) = 0 → S.w e g = S.polynomial_rings_lt_lem_158 g := fun {g} h => by
      rcases eq_or_ne g 0 with rfl | matrixLinearDef_936
      · simp
      · have mvpoly_poly_eq_lem_1986 := (S.w e).ne_zero_iff.2 matrixLinearDef_936
        have polynomial_rings_eq_lem_4406 := S.polynomial_rings_lt_lem_158.ne_zero_iff.2 matrixLinearDef_936
        exact le_antisymm ((artin_galois_le_of_val_lem mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406).2 (Or.inr ⟨S.size _ _, by rw [h, S.prop_fld_810]⟩))
          ((artin_galois_le_of_val_lem polynomial_rings_eq_lem_4406 mvpoly_poly_eq_lem_1986).2 (Or.inr ⟨(S.size _ _).symm, by rw [h, S.prop_fld_810]⟩))
    have al := top (S.w e) fun i => by rw [cmp (matrix_linear_eq_zero_lem_1192 _ (by simp)), cmp (matrix_linear_eq_zero_lem_1192 (a 3) (by simp)), polynomial_rings_eq_lem_6484]
    have mvpoly_poly_eq_lem_1986 := (p2 K F D _ _ a _ X (core_arithmetic_lt_lem_446 S e norm_ne_zero_lem_56) h_eq_hyp_6650 hs (hO e) al).2.1
    rw [← hk, ← cmp (S.const e linear_recurrence_eq_lem_476), pow_left_inj₀ zero_le' zero_le' two_ne_zero, tensor_liouville_eq_lem,
      div_eq_iff (pow_ne_zero 2 (al 3 ▸ (matrix_linear_ne_zero_lem_334 _).ne'))] at mvpoly_poly_eq_lem_1986
    obtain ⟨⟨i, j⟩, -, polynomial_rings_eq_lem_4406⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun q : Fin 4 × Fin 4 => S.w e (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)
    have h_ne_zero_hyp_584 : algebraMap K F linear_recurrence_eq_lem_476 ≠ 0 := fun z => by
      have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w e (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) (Finset.mem_univ (0, 1))
      rw [mvpoly_poly_eq_lem_1986, z, map_zero, zero_mul] at this
      exact hs.core_arithmetic_exists_lem_1016 0 1 (by decide) ((S.w e).zero_iff.1 (le_antisymm this zero_le'))
    refine ⟨h_ne_zero_hyp_584, fun ⟨c1, matrix_linear_eq_lem_12938⟩ => ?_⟩
    have matrix_linear_le_lem_2338 : ∀ i, ‖mvpolyPolyDef_720 i‖ < 1 := fun i => by
      fin_cases i
      · exact (congrArg norm t0).trans_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt c1 matrix_linear_eq_lem_12938))
      · exact c1
      · exact matrix_linear_eq_lem_12938
      · exact (congrArg norm matrix_linear_le_lem_2088).trans_lt (by simp)
    have polynomial_rings_eq_lem_3516 := (S.w e).map_add_lt (sd e i j (al i) (al j))
      (core_arithmetic_lt_lem_446 S e (h_step_hyp_9140.2 ((nd i j).trans_lt (max_lt (matrix_linear_le_lem_2338 j) (matrix_linear_le_lem_2338 i)))))
    rw [sub_add_cancel, la, map_div₀, map_div₀, map_mul, al i, al j, ← pow_two, ← polynomial_rings_eq_lem_4406, mvpoly_poly_eq_lem_1986,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (al 3 ▸ (matrix_linear_ne_zero_lem_334 _).ne')), div_self ((S.w e).ne_zero_iff.2 h_ne_zero_hyp_584)] at polynomial_rings_eq_lem_3516
    exact polynomial_rings_eq_lem_3516.false
  have prime_le_lem_54 : ∀ i j, S.polynomial_rings_lt_lem_158 (la D a i j / algebraMap K F linear_recurrence_eq_lem_476) ≤ 1 := fun i j => by
    have := S.polynomial_rings_lt_lem_158.map_add_le (s0 i j (all i) (all j)).le (artin_galois_le_lem_3698 ((nd i j).trans (max_le (IsMatrixLinearExistsPred212 j) (IsMatrixLinearExistsPred212 i))))
    rwa [sub_add_cancel] at this
  let ρ := IsLocalRing.residue S.polynomial_rings_lt_lem_158.valuationSubring
  have hz : ∀ y : S.polynomial_rings_lt_lem_158.valuationSubring, ρ y = 0 ↔ S.polynomial_rings_lt_lem_158 y < 1 := fun y => by
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  have two : (2 : IsLocalRing.ResidueField S.polynomial_rings_lt_lem_158.valuationSubring) = 0 := (map_ofNat ρ 2).symm.trans ((hz 2).2 norm_ne_zero_lem_56)
  let Y : Fin 4 → S.polynomial_rings_lt_lem_158.valuationSubring := fun i => ⟨a i / a 3, (one i).le⟩
  let L : Fin 4 → S.polynomial_rings_lt_lem_158.valuationSubring := fun i => ⟨la D a 3 i / algebraMap K F linear_recurrence_eq_lem_476, prime_le_lem_54 3 i⟩
  let Θ : Fin 4 → S.polynomial_rings_lt_lem_158.valuationSubring := fun i => ⟨algebraMap K F (mvpolyPolyDef_720 i), artin_galois_le_lem_3698 (IsMatrixLinearExistsPred212 i)⟩
  have r1 : ∀ i, ρ (L i) = ρ (Θ i) := fun i => by
    have := s0 3 i (all 3) (all i)
    rw [matrix_linear_le_lem_2088, sub_zero] at this
    exact sub_eq_zero.1 ((map_sub ρ _ _).symm.trans ((hz _).2 this))
  have r2 := congrArg ρ (show Θ 0 = Θ 1 + Θ 2 from Subtype.ext ((congrArg (algebraMap K F) t0).trans
    (map_add (algebraMap K F) _ _)))
  have matrix_linear_le_lem_238 := congrArg ρ (show Y 0 ^ 8 + 1 = Y 1 ^ 8 + Y 2 ^ 8 from Subtype.ext (by
    show (a 0 / a 3) ^ 8 + 1 = (a 1 / a 3) ^ 8 + (a 2 / a 3) ^ 8
    field_simp
    exact hs.eq))
  have matrix_linear_le_lem_1950 := congrArg ρ (show Y 0 ^ 8 * L 0 = Y 1 ^ 8 * L 1 + Y 2 ^ 8 * L 2 from Subtype.ext (by
    show (a 0 / a 3) ^ 8 * (la D a 3 0 / _) = (a 1 / a 3) ^ 8 * (la D a 3 1 / _) + (a 2 / a 3) ^ 8 * (la D a 3 2 / _)
    have h := congrArg D hs.eq
    have := hs.ne 0; have := hs.ne 1; have := hs.ne 2
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one] at h
    simp only [la, mvpoly_poly_coeff_ne_zero_lem]
    field_simp
    linear_combination (a 3 / 8) * h - D (a 3) * hs.eq))
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at r2 matrix_linear_le_lem_238 matrix_linear_le_lem_1950
  rw [r1, r1, r1, r2] at matrix_linear_le_lem_1950
  have val_fld_864 : ρ (Θ 1) * (ρ (Y 0) - ρ (Y 1)) ^ 8 = ρ (Θ 2) * (1 + ρ (Y 1)) ^ 8 := by c2 two, matrix_linear_le_lem_1950 + ρ (Θ 2) * matrix_linear_le_lem_238
  have prop_fld_2136 : ρ (Y 2) - 1 = ρ (Y 0) - ρ (Y 1) := abs_ne_zero_lem_266 two (by c2 two, matrix_linear_le_lem_238)
  have prop_fld_1418 : ρ (Θ 1) ≠ 0 := fun z => by
    rw [z, zero_mul] at val_fld_864
    rcases mul_eq_zero.1 val_fld_864.symm with b | b
    · exact matrix_linear_mem_of_mvpoly_poly_lem_134 ⟨h_step_hyp_9140.1 ((hz _).1 z), h_step_hyp_9140.1 ((hz _).1 b)⟩
    · refine log_eventually_lem_8 1 ?_
      rw [map_one]
      exact (hz (Y 1 - 1)).1 (by
        rw [map_sub, map_one]; c2 two, (pow_eq_zero_iff (by norm_num : 8 ≠ 0) |>.1 b))
  have n1 : ‖mvpolyPolyDef_720 1‖ = 1 := le_antisymm (IsMatrixLinearExistsPred212 1) (le_of_not_gt fun b => prop_fld_1418 ((hz _).2 (h_step_hyp_9140.2 b)))
  have abelianHeightsDef_260 : S.polynomial_rings_lt_lem_158 (algebraMap K F (mvpolyPolyDef_720 1)) = 1 := le_antisymm (artin_galois_le_lem_3698 n1.le) (le_of_not_gt fun b => (h_step_hyp_9140.1 b).ne n1)
  have h_step_hyp_48100 : mvpolyPolyDef_720 1 ≠ 0 := fun z => by simp [z] at n1
  have h_eq_hyp_8490 : algebraMap K F (mvpolyPolyDef_720 1) ≠ 0 := (map_ne_zero _).2 h_step_hyp_48100
  refine ⟨n1, all, fun i j => ?_, ?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  · have := hs.ne i; have := hs.ne j
    rw [show mvpoly_poly_coeff_ne_zero_lem D a i j / a 3 ^ 2 = la D a i j / algebraMap K F linear_recurrence_eq_lem_476 * (a i / a 3) * (a j / a 3) * algebraMap K F linear_recurrence_eq_lem_476 by
      rw [la]; field_simp, map_mul, map_mul, map_mul, one, one, mul_one, mul_one, map_mul, map_mul, abelianHeightsDef_260, mul_one]
    exact mul_le_of_le_one_left' (prime_le_lem_54 i j)
  · have b := s0 2 0 (all 2) (all 0)
    have := hs.ne 0; have := hs.ne 2
    rw [t0, add_sub_cancel_right] at b
    rw [show mvpoly_poly_coeff_ne_zero_lem D a 2 0 / (a 3 ^ 2 * algebraMap K F (linear_recurrence_eq_lem_476 * mvpolyPolyDef_720 1)) - a 0 / a 3 * (a 2 / a 3) =
      (la D a 2 0 / algebraMap K F linear_recurrence_eq_lem_476 - algebraMap K F (mvpolyPolyDef_720 1)) * (a 0 / a 3) * (a 2 / a 3) / algebraMap K F (mvpolyPolyDef_720 1) by
        rw [la, map_mul]; field_simp, map_div₀, map_mul, map_mul, one, one, abelianHeightsDef_260, mul_one, mul_one, div_one]
    exact b
  · have v1 : ‖v‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) (by norm_num : 8 ≠ 0)).1 (by
      rw [← norm_pow, core_arithmetic_eq_lem_15176, norm_div, n1, div_one]; exact IsMatrixLinearExistsPred212 2)
    let V : S.polynomial_rings_lt_lem_158.valuationSubring := ⟨algebraMap K F v, artin_galois_le_lem_3698 v1⟩
    have prop_fld_2338 := congrArg ρ (show V ^ 8 * Θ 1 = Θ 2 from Subtype.ext (by
      show algebraMap K F v ^ 8 * algebraMap K F (mvpolyPolyDef_720 1) = algebraMap K F (mvpolyPolyDef_720 2)
      rw [← map_pow, ← map_mul, core_arithmetic_eq_lem_15176, div_mul_cancel₀ _ h_step_hyp_48100]))
    rw [map_mul, map_pow] at prop_fld_2338
    have h_step_hyp_53632 : ρ (Y 0) - ρ (Y 1) = ρ V * (1 + ρ (Y 1)) :=
      abs_ne_zero_lem_266 two (mul_left_cancel₀ prop_fld_1418 (by rw [val_fld_864, ← prop_fld_2338]; ring))
    have no : ∀ i, S.w d (a i) = S.w d (a 3) → ρ (Y i) - ρ (Y 1) ≠ 0 := fun i h z => by
      have b : S.polynomial_rings_lt_lem_158 (a i / a 3 - a 1 / a 3) < 1 := (hz (Y i - Y 1)).1 ((map_sub ρ _ _).trans z)
      have := (S.w d).map_add_lt (core_arithmetic_lt_lem_446 S d b) core_arithmetic_exists_lem_828
      rw [sub_add_cancel, map_div₀, h, div_self (matrix_linear_ne_zero_lem_334 _).ne'] at this
      exact this.false
    refine ⟨le_antisymm v1 (le_of_not_gt fun b => no 0 u0 (by rw [h_step_hyp_53632, (hz V).2 (h_step_hyp_9140.2 b), zero_mul])),
      le_antisymm ?_ (le_of_not_gt fun b => no 2 core_arithmetic_eq_lem_20322 ?_), (hz (Y 2 - 1 - V * (1 + Y 1))).1 ?_,
      (hz (Y 0 - Y 1 - V * (1 + Y 1))).1 ?_⟩
    · rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le v1 (by simp))
    · have b' := h_step_hyp_9140.2 b
      rw [map_sub, map_one] at b'
      have := (hz (V - 1)).2 b'
      rw [map_sub, map_one] at this
      c2 two, prop_fld_2136 + h_step_hyp_53632 + (1 + ρ (Y 1)) * this
    · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      linear_combination prop_fld_2136 + h_step_hyp_53632
    · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      linear_combination h_step_hyp_53632

end Arithmetic2.ArtinGaloisNs780

module
public import Proofs.CoreArithmetic.AbelianHeightsNs156PolynomialRingsNs942

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open MvPolynomial Module AbcStatement Arithmetic2.V.EffectiveForm

variable {F : Type} [Field F]

private theorem matrix_linear_eq_zero_lem_1330 [CharZero F] {j : F} (hj : j ^ 2 = -1) {a b : ℚ}
    (h : (a : F) + j * b = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
    have h_mem_hyp_2638 : j = ((-a / b : ℚ) : F) := by
      push_cast
      field_simp
      linear_combination h
    have hsq : ((-a / b) ^ 2 : ℚ) = -1 := by
      rw [h_mem_hyp_2638] at hj
      exact_mod_cast hj
    nlinarith [sq_nonneg (-a / b)]
  subst hb
  simpa using h

private theorem lin_indep_prop_lem_24 [CharZero F] {j : F} (hj : j ^ 2 = -1) :
    LinearIndependent ℚ ![1, j] := by
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  rw [Rat.smul_def, Rat.smul_def, mul_one, mul_comm] at h
  exact matrix_linear_eq_zero_lem_1330 hj h

private theorem mvpoly_poly_eq_lem_1868 [NumberField F] (hF : finrank ℚ F = 2) {j : F}
    (hj : j ^ 2 = -1) (K : MvPolynomial (Fin 2) F) :
    ∃ A B : MvPolynomial (Fin 2) ℚ, K = map (Rat.castHom F) A + C j * map (Rat.castHom F) B := by
  have hli := lin_indep_prop_lem_24 hj
  have hc : Fintype.card (Fin 2) = finrank ℚ F := by rw [Fintype.card_fin, hF]
  obtain ⟨b, hb1⟩ : ∃ b : Basis (Fin 2) ℚ F, ⇑b = ![1, j] :=
    ⟨Basis.mk hli (hli.span_eq_top_of_card_eq_finrank hc).ge, Basis.coe_mk _ _⟩
  have hb (a : F) : a = (b.repr a 0 : F) + j * b.repr a 1 := by
    conv_lhs => rw [← b.sum_repr a]
    simp [hb1, Fin.sum_univ_two, Rat.smul_def, mul_comm]
  let A (k : Fin 2) : MvPolynomial (Fin 2) ℚ := ∑ m ∈ K.support, monomial m (b.repr (K.coeff m) k)
  have hA (k : Fin 2) (m : Fin 2 →₀ ℕ) : (A k).coeff m = b.repr (K.coeff m) k := by
    simp only [A, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · simp [notMem_support_iff.1 h]
  refine ⟨A 0, A 1, ?_⟩
  ext m
  simpa [hA, coeff_map] using hb (K.coeff m)

private theorem matrix_linear_eq_of_mvpoly_poly_lem_208 [CharZero F] (A : MvPolynomial (Fin 2) ℚ) (x y : ℚ) :
    eval ![(x : F), y] (map (Rat.castHom F) A) = eval ![x, y] A := by
  rw [eval_map, show ((eval ![x, y] A : ℚ) : F) = Rat.castHom F (eval ![x, y] A) from rfl,
    eval₂_comp]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem log_le_lem_1624 [NumberField F] : ht (2 : F) = Real.log 2 := by
  rw [show (2 : F) = ((2 : ℤ) : F) by norm_num, log_abs_le_lem_132]
  norm_num

private theorem log_le_lem_392 [NumberField F] (c : ℕ) : ht (c : F) ≤ c := by
  rw [← Int.cast_natCast, log_abs_le_lem_132]
  have hpos : (0 : ℝ) < max |((c : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  have hmax : max |((c : ℤ) : ℝ)| 1 ≤ c + 1 := by
    refine max_le ?_ (by linarith [Nat.cast_nonneg (α := ℝ) c])
    simp
  linarith [Real.log_le_sub_one_of_pos hpos]

private theorem matrix_linear_prop_of_mvpoly_poly_lem_118 [NumberField F] {g : ℕ} {H : MvPolynomial (Fin 2) ℤ}
    (hH : Bounded2 g H) : AbelianHeightsFieldNs4 g (map (Int.castRingHom F) H) := by
  refine ⟨le_trans (Finset.sup_mono (support_map_subset _ H)) hH.1, fun m => ?_⟩
  rw [coeff_map, eq_intCast, log_abs_le_lem_132]
  have hm : (H.coeff m).natAbs ≤ 2 ^ g := by
    by_cases hm : m ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm).trans hH.2
    · simp [notMem_support_iff.1 hm]
  have h1 : max |((H.coeff m : ℤ) : ℝ)| 1 ≤ 2 ^ g := by
    refine max_le ?_ (one_le_pow₀ one_le_two)
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hm
  calc Real.log (max |((H.coeff m : ℤ) : ℝ)| 1) ≤ Real.log (2 ^ g) :=
        Real.log_le_log (lt_max_of_lt_right one_pos) h1
    _ = g * Real.log 2 := Real.log_pow 2 g
    _ ≤ g := mul_le_of_le_one_right (Nat.cast_nonneg _)
        (Real.log_two_lt_d9.le.trans (by norm_num))

private theorem matrix_linear_prop_lem_2248 [NumberField F] {g c : ℕ} (hc : c ≤ g) {u : F}
    (hu : ht u = 0) : AbelianHeightsFieldNs4 (g + 2) (X 0 + C (c : F) + C u * X 1) := by
  refine ⟨?_, fun m => ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · rw [totalDegree_X]
      omega
    · rw [totalDegree_C]
      omega
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, totalDegree_X]
      omega
  · have hX (i : Fin 2) : ht ((X i : MvPolynomial (Fin 2) F).coeff m) ≤ 0 := by
      rw [coeff_X]
      split_ifs <;> simp
    have hC : ht ((C (c : F) : MvPolynomial (Fin 2) F).coeff m) ≤ c := by
      rw [coeff_C]
      split_ifs
      · exact log_le_lem_392 c
      · simp
    have h2 := Real.log_two_lt_d9
    have hcg : (c : ℝ) ≤ g := by exact_mod_cast hc
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, coeff_C_mul]
    refine (log_le_lem_156 _ _).trans ?_
    push_cast
    linarith [log_le_lem_156 ((X 0 : MvPolynomial (Fin 2) F).coeff m) ((C (c : F)).coeff m),
      log_height_le_lem_132 u ((X 1 : MvPolynomial (Fin 2) F).coeff m), hX 0, hX 1]

private theorem mvpoly_poly_ne_zero_lem_292 [CharZero F] {j : F} (hj : j ≠ 0) (c : F)
    {P : MvPolynomial (Fin 2) F} (hP : P ≠ 0) :
    bind₁ ![(X 0 : MvPolynomial (Fin 2) F) + C c + C j * X 1, X 0 + C c + C (-j) * X 1] P ≠ 0 := by
  have h1 : (C j * C (2 * j)⁻¹ : MvPolynomial (Fin 2) F) = C 2⁻¹ := by
    rw [← C_mul]
    congr 1
    field_simp
  have h2 : (2 * C 2⁻¹ : MvPolynomial (Fin 2) F) = 1 := by
    rw [← map_ofNat C 2, ← C_mul, mul_inv_cancel₀ two_ne_zero, C_1]
  have hX : (fun i => bind₁ ![C 2⁻¹ * (X 0 + X 1) - C c, C (2 * j)⁻¹ * (X 0 - X 1)]
      (![(X 0 : MvPolynomial (Fin 2) F) + C c + C j * X 1, X 0 + C c + C (-j) * X 1] i)) = X := by
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_add, map_mul, bind₁_X_right,
        bind₁_C_right, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (X 0 - X 1) * h1 + X 0 * h2
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add,
        map_mul, map_neg, bind₁_X_right, bind₁_C_right, Matrix.cons_val_zero]
      linear_combination -(X 0 - X 1) * h1 + X 1 * h2
  have hinv : bind₁ ![C 2⁻¹ * (X 0 + X 1) - C c, C (2 * j)⁻¹ * (X 0 - X 1)]
      (bind₁ ![(X 0 : MvPolynomial (Fin 2) F) + C c + C j * X 1, X 0 + C c + C (-j) * X 1] P) =
        P := by
    rw [bind₁_bind₁, hX, bind₁_X_left]
    rfl
  exact fun h => hP (hinv.symm.trans ((congrArg _ h).trans (map_zero _)))

private theorem abelian_heights_prop_lem_178 {σ R : Type} [CommRing R] {e e' : ℕ} {t : σ → R}
    (h : Exceptional e t) (he : e ≤ e') : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right two_pos he)⟩, hz⟩

theorem matrix_linear_ne_zero_lem_860 : IsCoreArithmeticEqPred2656 := by
  intro G G' hGG' h_step_hyp_56674 h_step_hyp_34188 h_step_hyp_25470 g c F _ _ τ j hF hj hτ hc x y ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩
  have hj0 : j ≠ 0 := by
    rintro rfl
    norm_num at hj
  have h_step_hyp_59622 : ht j = 0 := by
    have h4 : j ^ 4 = 1 := by linear_combination (j ^ 2 - 1) * hj
    have := finrank_ne_zero_lem_20 j 4
    rw [h4, log_height_log_eq_zero_lem_2] at this
    push_cast at this
    linarith [log_height_le_lem_88 j]
  set P := map (Int.castRingHom F) H with h_step_hyp_50862
  have hPb : AbelianHeightsFieldNs4 (g + 2) P := (matrix_linear_prop_of_mvpoly_poly_lem_118 h_step_hyp_60686).mono (by omega)
  have hP0 : P ≠ 0 := fun h => h_ne_zero_hyp_280 (map_injective _ Int.cast_injective (h.trans (map_zero _).symm))
  set Q : Fin 2 → MvPolynomial (Fin 2) F :=
    ![X 0 + C (c : F) + C j * X 1, X 0 + C (c : F) + C (-j) * X 1] with h_step_hyp_55996
  set Q' : Fin 2 → MvPolynomial (Fin 2) F :=
    ![X 0 + C (c : F) + C (-j) * X 1, X 0 + C (c : F) + C j * X 1] with h_step_hyp_14838
  have h_step_hyp_59728 : ht (-j) = 0 := by rw [log_height_le_lem_20, h_step_hyp_59622]
  have hQ (i : Fin 2) : AbelianHeightsFieldNs4 (g + 2) (Q i) := by
    fin_cases i
    exacts [matrix_linear_prop_lem_2248 hc h_step_hyp_59622, matrix_linear_prop_lem_2248 hc h_step_hyp_59728]
  have hQ' (i : Fin 2) : AbelianHeightsFieldNs4 (g + 2) (Q' i) := by
    fin_cases i
    exacts [matrix_linear_prop_lem_2248 hc h_step_hyp_59728, matrix_linear_prop_lem_2248 hc h_step_hyp_59622]
  set K := bind₁ Q P with h_step_hyp_26958
  have hK := h_step_hyp_34188 (g + 2) F P Q hPb hQ
  have h_compact_hyp_22 : map (τ : F →+* F) K = bind₁ Q' P := by
    have h_mem_hyp_746 : (fun i => map (τ : F →+* F) (Q i)) = Q' := by
      funext i
      fin_cases i <;> simp [h_step_hyp_55996, h_step_hyp_14838, hτ]
    rw [h_step_hyp_26958, map_bind₁, h_step_hyp_50862, map_map, h_mem_hyp_746, RingHom.ext_int ((τ : F →+* F).comp _) _]
  have hK' := h_step_hyp_34188 (g + 2) F P Q' hPb hQ'
  rw [← h_compact_hyp_22] at hK'
  obtain ⟨A, B, hAB⟩ := mvpoly_poly_eq_lem_1868 hF hj K
  have h_coeff_eq_hyp_28 (m : Fin 2 →₀ ℕ) : K.coeff m = (A.coeff m : F) + j * B.coeff m := by
    rw [hAB]
    simp [coeff_map]
  set N := 2 * G (g + 2) + 2 with h_step_hyp_57466
  have h2 := Real.log_two_lt_d9
  have hcoeff (m : Fin 2 →₀ ℕ) :
      ht ((A.coeff m : ℚ) : F) ≤ (N : ℕ) ∧ ht ((B.coeff m : ℚ) : F) ≤ (N : ℕ) := by
    have h_step_hyp_49116 : τ (K.coeff m) = A.coeff m - j * B.coeff m := by
      rw [h_coeff_eq_hyp_28]
      simp [map_ratCast, hτ]
      ring
    have e1 : ((A.coeff m : ℚ) : F) = (K.coeff m + τ (K.coeff m)) / 2 := by
      rw [h_step_hyp_49116, h_coeff_eq_hyp_28]
      ring
    have e2 : ((B.coeff m : ℚ) : F) = (K.coeff m - τ (K.coeff m)) / (2 * j) := by
      rw [h_step_hyp_49116, h_coeff_eq_hyp_28]
      field_simp
      ring
    have linear_recurrence_eq_lem_486 := hK.2 m
    have linear_recurrence_eq_lem_500 : ht (τ (K.coeff m)) ≤ G (g + 2) := by simpa [coeff_map] using hK'.2 m
    have linear_recurrence_eq_lem_320 := log_height_le_lem_132 (2 : F) j
    rw [h_step_hyp_57466, e1, e2]
    push_cast
    constructor
    · linarith [log_height_le_lem_150 (K.coeff m + τ (K.coeff m)) 2, log_le_lem_156 (K.coeff m) (τ (K.coeff m)),
        log_le_lem_1624 (F := F)]
    · linarith [log_height_le_lem_150 (K.coeff m - τ (K.coeff m)) (2 * j),
        abelian_heights_le_lem_870 (K.coeff m) (τ (K.coeff m)), log_le_lem_1624 (F := F)]
  have hsupp (m : Fin 2 →₀ ℕ) (hm : K.coeff m = 0) : A.coeff m = 0 ∧ B.coeff m = 0 :=
    matrix_linear_eq_zero_lem_1330 hj ((h_coeff_eq_hyp_28 m).symm.trans hm)
  have h_val_ne_zero_hyp_18 : eval ![(x : F), y] K = 0 := by
    have core_arithmetic_eq_lem_15176 : (fun i => eval ![(x : F), y] (Q i)) =
        ![(x : F) + c + j * y, (x : F) + c - j * y] := by
      funext i
      fin_cases i
      · simp [h_step_hyp_55996]
      · simp [h_step_hyp_55996]
        ring
    change eval₂Hom (RingHom.id F) _ (bind₁ Q P) = 0
    rw [eval₂Hom_bind₁]
    change eval (fun i => eval ![(x : F), y] (Q i)) P = 0
    rw [core_arithmetic_eq_lem_15176, h_step_hyp_50862, eval_map, ← h_step_hyp_24646, aeval_def, algebraMap_int_eq]
  rw [hAB, map_add, map_mul, eval_C, matrix_linear_eq_of_mvpoly_poly_lem_208, matrix_linear_eq_of_mvpoly_poly_lem_208] at h_val_ne_zero_hyp_18
  have hxy := matrix_linear_eq_zero_lem_1330 hj h_val_ne_zero_hyp_18
  have hK0 : K ≠ 0 := mvpoly_poly_ne_zero_lem_292 hj0 _ hP0
  have IsPolyCoeffNatDegLePred6 (R : MvPolynomial (Fin 2) ℚ) (hR : ∀ m, K.coeff m = 0 → R.coeff m = 0) :
      R.totalDegree ≤ 3 ^ N := by
    refine le_trans (Finset.sup_mono fun m hm => ?_) (hK.1.trans ?_)
    · exact mem_support_iff.2 fun h => mem_support_iff.1 hm (hR m h)
    · exact (Nat.lt_pow_self (by norm_num : 1 < 3)).le.trans' (by omega)
  have h_le_hyp_5416 (q : ℚ) (h : ht (q : F) ≤ (N : ℕ)) : AbelianHeightsFieldNs6 (3 ^ N) q := (h_step_hyp_56674 F q N).2 h
  have hex : Exceptional (G (3 ^ N)) ![x, y] := by
    by_cases hA : A = 0
    · have hB : B ≠ 0 := fun hB => hK0 (by rw [hAB, hA, hB]; simp)
      exact h_step_hyp_25470 (3 ^ N) B hB (IsPolyCoeffNatDegLePred6 B fun m h => (hsupp m h).2)
        (fun m => h_le_hyp_5416 _ (hcoeff m).2) ![x, y] hxy.2
    · exact h_step_hyp_25470 (3 ^ N) A hA (IsPolyCoeffNatDegLePred6 A fun m h => (hsupp m h).1)
        (fun m => h_le_hyp_5416 _ (hcoeff m).1) ![x, y] hxy.1
  have hG := hGG'.1
  have h1 : g + 2 ≤ G^[1] g := hG.witt_subspace_le_lem_236 g
  have h_step_hyp_54196 : 1000 ≤ G^[2] g := hG.core_arithmetic_le_lem_2840 g
  have hb2 : G (g + 2) ≤ G^[2] g := hG.abelian_heights_le_lem_2 h1
  have h_mem_hyp_4052 : 2 * G (g + 2) ≤ G^[3] g := hG.tensor_liouville_le_lem_8 (by omega) hb2
  have h_step_hyp_38566 : N ≤ G^[4] g := hG.log_le_lem_14 h_mem_hyp_4052 (hG.up (by omega : 2 ≤ G^[2] g) (by norm_num))
  have h_le_hyp_14844 : 3 ^ N ≤ G^[5] g := hG.artin_galois_le_of_nat_deg_lem (hG.up (by omega : 3 ≤ G^[2] g) (by norm_num)) h_step_hyp_38566
  exact abelian_heights_prop_lem_178 hex (hGG'.le (hG.abelian_heights_le_lem_2 h_le_hyp_14844) (by norm_num))

end Corollaries.AbelianHeightsNs156

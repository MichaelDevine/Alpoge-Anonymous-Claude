module
public import Proofs.NumberField.NumberFieldFinrankAlgHom8

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open MvPolynomial Module aux_sym_4157 aux_sym_5167.V.aux_sym_7037

variable {F : Type} [Field F]

private theorem aux_eq_zero_lem_1692 [CharZero F] {j : F} (hj : j ^ 2 = -1) {a b : ℚ}
    (h : (a : F) + j * b = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
    have h_step_33973 : j = ((-a / b : ℚ) : F) := by
      push_cast
      field_simp
      linear_combination h
    have hsq : ((-a / b) ^ 2 : ℚ) = -1 := by
      rw [h_step_33973] at hj
      exact_mod_cast hj
    nlinarith [sq_nonneg (-a / b)]
  subst hb
  simpa using h

private theorem lin_indep_lem_14 [CharZero F] {j : F} (hj : j ^ 2 = -1) :
    LinearIndependent ℚ ![1, j] := by
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  rw [Rat.smul_def, Rat.smul_def, mul_one, mul_comm] at h
  exact aux_eq_zero_lem_1692 hj h

private theorem mvpoly_eq_of_number_field_finrank_lem [NumberField F] (hF : finrank ℚ F = 2) {j : F}
    (hj : j ^ 2 = -1) (K : MvPolynomial (Fin 2) F) :
    ∃ A B : MvPolynomial (Fin 2) ℚ, K = map (Rat.castHom F) A + C j * map (Rat.castHom F) B := by
  have hli := lin_indep_lem_14 hj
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

private theorem eval_eq_lem_51 [CharZero F] (A : MvPolynomial (Fin 2) ℚ) (x y : ℚ) :
    eval ![(x : F), y] (map (Rat.castHom F) A) = eval ![x, y] A := by
  rw [eval_map, show ((eval ![x, y] A : ℚ) : F) = Rat.castHom F (eval ![x, y] A) from rfl,
    eval₂_comp]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem log_eq_of_number_field_lem_3 [NumberField F] : ht (2 : F) = Real.log 2 := by
  rw [show (2 : F) = ((2 : ℤ) : F) by norm_num, log_lem_44]
  norm_num

private theorem aux_sym_2843 [NumberField F] (c : ℕ) : ht (c : F) ≤ c := by
  rw [← Int.cast_natCast, log_lem_44]
  have hpos : (0 : ℝ) < max |((c : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  have hmax : max |((c : ℤ) : ℝ)| 1 ≤ c + 1 := by
    refine max_le ?_ (by linarith [Nat.cast_nonneg (α := ℝ) c])
    simp
  linarith [Real.log_le_sub_one_of_pos hpos]

private theorem of_number_field_mvpoly_lem_8 [NumberField F] {g : ℕ} {H : MvPolynomial (Fin 2) ℤ}
    (hH : aux_sym_388 g H) : AuxNs4359 g (map (Int.castRingHom F) H) := by
  refine ⟨le_trans (Finset.sup_mono (support_map_subset _ H)) hH.1, fun m => ?_⟩
  rw [coeff_map, eq_intCast, log_lem_44]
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

private theorem of_number_field_lem_82 [NumberField F] {g c : ℕ} (hc : c ≤ g) {u : F}
    (hu : ht u = 0) : AuxNs4359 (g + 2) (X 0 + C (c : F) + C u * X 1) := by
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
      · exact aux_sym_2843 c
      · simp
    have h2 := Real.log_two_lt_d9
    have hcg : (c : ℝ) ≤ g := by exact_mod_cast hc
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, coeff_C_mul]
    refine (aux_le_lem_992 _ _).trans ?_
    push_cast
    linarith [aux_le_lem_992 ((X 0 : MvPolynomial (Fin 2) F).coeff m) ((C (c : F)).coeff m),
      aux_sym_8418 u ((X 1 : MvPolynomial (Fin 2) F).coeff m), hX 0, hX 1]

private theorem mvpoly_ne_zero_lem_36 [CharZero F] {j : F} (hj : j ≠ 0) (c : F)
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

private theorem aux_lem_7501 {σ R : Type} [CommRing R] {e e' : ℕ} {t : σ → R}
    (h : aux_sym_6190 e t) (he : e ≤ e') : aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right two_pos he)⟩, hz⟩

theorem aux_lem_33008 : auxDef_12387 := by
  intro G G' hGG' h_step_50180 h_step_30141 h_step_22530 g c F _ _ τ j hF hj hτ hc x y ⟨H, h_step_8519, h_step_53716, h_step_21811⟩
  have hj0 : j ≠ 0 := by
    rintro rfl
    norm_num at hj
  have h_step_52762 : ht j = 0 := by
    have h4 : j ^ 4 = 1 := by linear_combination (j ^ 2 - 1) * hj
    have := aux_eq_lem_12976 j 4
    rw [h4, aux_sym_7452] at this
    push_cast at this
    linarith [aux_sym_6339 j]
  set P := map (Int.castRingHom F) H with h_step_45036
  have hPb : AuxNs4359 (g + 2) P := (of_number_field_mvpoly_lem_8 h_step_53716).mono (by omega)
  have hP0 : P ≠ 0 := fun h => h_step_8519 (map_injective _ Int.cast_injective (h.trans (map_zero _).symm))
  set Q : Fin 2 → MvPolynomial (Fin 2) F :=
    ![X 0 + C (c : F) + C j * X 1, X 0 + C (c : F) + C (-j) * X 1] with h_step_49587
  set Q' : Fin 2 → MvPolynomial (Fin 2) F :=
    ![X 0 + C (c : F) + C (-j) * X 1, X 0 + C (c : F) + C j * X 1] with h_step_13088
  have h_step_52849 : ht (-j) = 0 := by rw [aux_sym_1665, h_step_52762]
  have hQ (i : Fin 2) : AuxNs4359 (g + 2) (Q i) := by
    fin_cases i
    exacts [of_number_field_lem_82 hc h_step_52762, of_number_field_lem_82 hc h_step_52849]
  have hQ' (i : Fin 2) : AuxNs4359 (g + 2) (Q' i) := by
    fin_cases i
    exacts [of_number_field_lem_82 hc h_step_52849, of_number_field_lem_82 hc h_step_52762]
  set K := bind₁ Q P with h_step_23840
  have hK := h_step_30141 (g + 2) F P Q hPb hQ
  have h_step_54709 : map (τ : F →+* F) K = bind₁ Q' P := by
    have h_step_9247 : (fun i => map (τ : F →+* F) (Q i)) = Q' := by
      funext i
      fin_cases i <;> simp [h_step_49587, h_step_13088, hτ]
    rw [h_step_23840, map_bind₁, h_step_45036, map_map, h_step_9247, RingHom.ext_int ((τ : F →+* F).comp _) _]
  have hK' := h_step_30141 (g + 2) F P Q' hPb hQ'
  rw [← h_step_54709] at hK'
  obtain ⟨A, B, hAB⟩ := mvpoly_eq_of_number_field_finrank_lem hF hj K
  have h_step_23588 (m : Fin 2 →₀ ℕ) : K.coeff m = (A.coeff m : F) + j * B.coeff m := by
    rw [hAB]
    simp [coeff_map]
  set N := 2 * G (g + 2) + 2 with h_step_50861
  have h2 := Real.log_two_lt_d9
  have hcoeff (m : Fin 2 →₀ ℕ) :
      ht ((A.coeff m : ℚ) : F) ≤ (N : ℕ) ∧ ht ((B.coeff m : ℚ) : F) ≤ (N : ℕ) := by
    have h_step_43447 : τ (K.coeff m) = A.coeff m - j * B.coeff m := by
      rw [h_step_23588]
      simp [map_ratCast, hτ]
      ring
    have e1 : ((A.coeff m : ℚ) : F) = (K.coeff m + τ (K.coeff m)) / 2 := by
      rw [h_step_43447, h_step_23588]
      ring
    have e2 : ((B.coeff m : ℚ) : F) = (K.coeff m - τ (K.coeff m)) / (2 * j) := by
      rw [h_step_43447, h_step_23588]
      field_simp
      ring
    have aux_sym_5336 := hK.2 m
    have aux_sym_5555 : ht (τ (K.coeff m)) ≤ G (g + 2) := by simpa [coeff_map] using hK'.2 m
    have aux_sym_3657 := aux_sym_8418 (2 : F) j
    rw [h_step_50861, e1, e2]
    push_cast
    constructor
    · linarith [aux_le_lem_9477 (K.coeff m + τ (K.coeff m)) 2, aux_le_lem_992 (K.coeff m) (τ (K.coeff m)),
        log_eq_of_number_field_lem_3 (F := F)]
    · linarith [aux_le_lem_9477 (K.coeff m - τ (K.coeff m)) (2 * j),
        log_le_lem_657 (K.coeff m) (τ (K.coeff m)), log_eq_of_number_field_lem_3 (F := F)]
  have hsupp (m : Fin 2 →₀ ℕ) (hm : K.coeff m = 0) : A.coeff m = 0 ∧ B.coeff m = 0 :=
    aux_eq_zero_lem_1692 hj ((h_step_23588 m).symm.trans hm)
  have h_step_47719 : eval ![(x : F), y] K = 0 := by
    have aux_sym_6589 : (fun i => eval ![(x : F), y] (Q i)) =
        ![(x : F) + c + j * y, (x : F) + c - j * y] := by
      funext i
      fin_cases i
      · simp [h_step_49587]
      · simp [h_step_49587]
        ring
    change eval₂Hom (RingHom.id F) _ (bind₁ Q P) = 0
    rw [eval₂Hom_bind₁]
    change eval (fun i => eval ![(x : F), y] (Q i)) P = 0
    rw [aux_sym_6589, h_step_45036, eval_map, ← h_step_21811, aeval_def, algebraMap_int_eq]
  rw [hAB, map_add, map_mul, eval_C, eval_eq_lem_51, eval_eq_lem_51] at h_step_47719
  have hxy := aux_eq_zero_lem_1692 hj h_step_47719
  have hK0 : K ≠ 0 := mvpoly_ne_zero_lem_36 hj0 _ hP0
  have aux_sym_8921 (R : MvPolynomial (Fin 2) ℚ) (hR : ∀ m, K.coeff m = 0 → R.coeff m = 0) :
      R.totalDegree ≤ 3 ^ N := by
    refine le_trans (Finset.sup_mono fun m hm => ?_) (hK.1.trans ?_)
    · exact mem_support_iff.2 fun h => mem_support_iff.1 hm (hR m h)
    · exact (Nat.lt_pow_self (by norm_num : 1 < 3)).le.trans' (by omega)
  have h_step_19484 (q : ℚ) (h : ht (q : F) ≤ (N : ℕ)) : AuxNs4904 (3 ^ N) q := (h_step_50180 F q N).2 h
  have hex : aux_sym_6190 (G (3 ^ N)) ![x, y] := by
    by_cases hA : A = 0
    · have hB : B ≠ 0 := fun hB => hK0 (by rw [hAB, hA, hB]; simp)
      exact h_step_22530 (3 ^ N) B hB (aux_sym_8921 B fun m h => (hsupp m h).2)
        (fun m => h_step_19484 _ (hcoeff m).2) ![x, y] hxy.2
    · exact h_step_22530 (3 ^ N) A hA (aux_sym_8921 A fun m h => (hsupp m h).1)
        (fun m => h_step_19484 _ (hcoeff m).1) ![x, y] hxy.1
  have hG := hGG'.1
  have h1 : g + 2 ≤ G^[1] g := hG.aux_le_lem_2123 g
  have h_step_47979 : 1000 ≤ G^[2] g := hG.aux_le_lem_4309 g
  have hb2 : G (g + 2) ≤ G^[2] g := hG.aux_le_lem_6 h1
  have h_step_52102 : 2 * G (g + 2) ≤ G^[3] g := hG.aux_sym_351 (by omega) hb2
  have h_step_34045 : N ≤ G^[4] g := hG.aux_sym_266 h_step_52102 (hG.up (by omega : 2 ≤ G^[2] g) (by norm_num))
  have h_step_53896 : 3 ^ N ≤ G^[5] g := hG.aux_sym_32 (hG.up (by omega : 3 ≤ G^[2] g) (by norm_num)) h_step_34045
  exact aux_lem_7501 hex (hGG'.le (hG.aux_le_lem_6 h_step_53896) (by norm_num))

end AuxNs3019.AuxNs1893

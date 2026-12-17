import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly23
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq18
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyExists

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open MvPolynomial aux_sym_1422 aux_sym_2662 AuxNs1566 aux_sym_2662.Z.IntermediateFieldMvpolyNs33
open aux_sym_2662.Z (complexDef_406 AuxNs38 intermediateFieldMvpolyAlgHomDef_8)

namespace AuxNs3786.IntermediateFieldMvpolyNs58

noncomputable section

theorem poly_finrank_le_of_intermediate_field_lem_4 {E : IntermediateField ℚ ℂ} (K0 : IntermediateField E ℂ) [FiniteDimensional E K0]
    (z : ℂ) (P : Polynomial ℂ) (hP : P ≠ 0) (hc : ∀ j, P.coeff j ∈ K0) (hz : P.eval z = 0) :
    IsAlgebraic E z ∧ (minpoly E z).natDegree ≤ Module.finrank E K0 * P.natDegree := by
  have hl : P ∈ Polynomial.lifts (algebraMap K0 ℂ) :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun j => ⟨⟨_, hc j⟩, rfl⟩
  obtain ⟨P', rfl⟩ := (Polynomial.mem_lifts _).1 hl
  have h_step_52263 : P' ≠ 0 := fun h => hP (by rw [h, Polynomial.map_zero])
  have hz' : Polynomial.aeval z P' = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz
  have halg : IsAlgebraic K0 z := ⟨P', h_step_52263, hz'⟩
  have hint : IsIntegral K0 z := halg.isIntegral
  have : FiniteDimensional K0 (IntermediateField.adjoin K0 {z}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have h := aux_sym_1422.C.AuxNs975.aux_sym_2988 K0 (IntermediateField.adjoin K0 {z}) z
    (IntermediateField.mem_adjoin_simple_self K0 z)
  refine ⟨h.1, h.2.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [IntermediateField.adjoin.finrank hint,
    Polynomial.natDegree_map_eq_of_injective (algebraMap K0 ℂ).injective]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K0 z hz') h_step_52263

theorem alg_hom_complex_lt_of_intermediate_field_lem {n : ℕ} (K0 : IntermediateField ℚ ℂ) (aux_sym_4881 : Finset (MvPolynomial (Fin n) K0))
    (T aux_sym_1951 : Finset (Fin n)) (a : Fin n → Fin n) (ε h_step_3797 : ℝ)
    (h_step_42658 : ∀ T' : ℝ, 1 ≤ T' → ∀ aux_sym_4990 : Finset (Fin n → ℂ),
      (∀ z ∈ aux_sym_4990, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
          aux_sym_2662.mvpolyMatrixDetDef_2 (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) a aux_sym_1951 g z) →
      h_step_3797 * T' ^ ε < (aux_sym_4990.card : ℝ) → ∃ p ∈ aux_sym_4990, mvpolyPolyMatrixDef_2 (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) a aux_sym_1951 p)
    (aux_sym_3129 : Fin n → ℂ) (hfd : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range aux_sym_3129)))
    (h_step_45126 : AuxNs38 T aux_sym_1951 a aux_sym_3129) (h_step_22058 : ∀ F ∈ aux_sym_4881, MvPolynomial.aeval aux_sym_3129 F = 0)
    (aux_sym_4774 : Fin n → ℕ) (X : ℝ) (hX : 1 ≤ X)
    (hrel : ∀ i, aux_sym_1422.complexDef_349 (aux_sym_4774 i) (aux_sym_3129 (a i)) (aux_sym_3129 i)) (h_step_11499 : ∀ i ∈ aux_sym_1951, 2 ≤ aux_sym_4774 i)
    (hNX : ∀ i, (aux_sym_4774 i : ℝ) ≤ X)
    (hineq : h_step_3797 * (10 * X ^ 2) ^ ε <
      (Module.finrank K0 (IntermediateField.adjoin K0 (Set.range aux_sym_3129)) : ℝ)) :
    ∃ (σ : ℂ →ₐ[K0] ℂ) (p : Fin n → ℂ), (∀ i, 0 < (p i).im) ∧ mvpolyPolyMatrixDef_2 (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) a aux_sym_1951 p ∧
      aux_sym_2662.aux_sym_3524 p = fun i => σ (aux_sym_3129 i) := by
  classical
  set L := IntermediateField.adjoin K0 (Set.range aux_sym_3129) with h_step_47527
  have h_step_48323 : ∀ i, aux_sym_3129 i ∈ L := fun i => IntermediateField.subset_adjoin K0 _ ⟨i, rfl⟩
  let aux_sym_7116 : (L →ₐ[K0] ℂ) → Fin n → ℂ := fun ι i => ι ⟨aux_sym_3129 i, h_step_48323 i⟩
  have aux_sym_9549 : ∀ ι : L →ₐ[K0] ℂ, ∃ σ : ℂ →ₐ[K0] ℂ, aux_sym_7116 ι = fun i => σ (aux_sym_3129 i) := by
    intro ι
    have : Algebra.IsAlgebraic K0 L := Algebra.IsAlgebraic.of_finite K0 L
    obtain ⟨σ, hσ⟩ := aux_sym_1422.C.aux_lem_21909.1 K0 L (L.val) ι
    exact ⟨σ, funext fun i => (congrArg (fun f : L →ₐ[K0] ℂ => f ⟨aux_sym_3129 i, h_step_48323 i⟩) hσ).symm⟩
  have hlift := fun (w : ℂ) => complex_norm_le_lem_40 w
  choose aux_sym_10578 h_step_40801 h_step_53936 h_step_27771 h_step_25099 using hlift
  let aux_sym_4636 : (Fin n → ℂ) → (Fin n → ℂ) := fun y i => aux_sym_10578 (y i)
  have h_step_14654 : ∀ y, aux_sym_2662.aux_sym_3524 (aux_sym_4636 y) = y := fun y => funext fun i => h_step_25099 (y i)
  let aux_sym_4990 : Finset (Fin n → ℂ) := Finset.univ.image (fun ι => aux_sym_4636 (aux_sym_7116 ι))
  have hinj : Function.Injective (fun ι : L →ₐ[K0] ℂ => aux_sym_4636 (aux_sym_7116 ι)) := by
    intro ι ι' h
    have h1 : aux_sym_7116 ι = aux_sym_7116 ι' := by
      have h2 := congrArg aux_sym_2662.aux_sym_3524 h
      simp only [h_step_14654] at h2
      exact h2
    refine IntermediateField.algHom_ext_of_eq_adjoin (↥K0) h_step_47527 ?_
    rintro _ ⟨i, rfl⟩
    exact congrFun h1 i
  have hcard : (aux_sym_4990.card : ℝ) = Module.finrank K0 L := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, AlgHom.card]
  have h_step_22655 : ∀ z ∈ aux_sym_4990, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ 10 * X ^ 2) ∧
        aux_sym_2662.mvpolyMatrixDetDef_2 (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) a aux_sym_1951 g z := by
    intro z hz
    obtain ⟨ι, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨σ, hσ⟩ := aux_sym_9549 ι
    have h_step_30960 : ∀ i, aux_sym_1422.complexDef_349 (aux_sym_4774 i) (aux_sym_7116 ι (a i)) (aux_sym_7116 ι i) := by
      intro i
      rw [hσ]
      exact ((aux_sym_2662.Z.IntermediateFieldMvpolyNs15.aux_lem_29435 σ.toRingHom).1 _ _ _).2 (hrel i)
    have hg : ∀ i, ∃ g : Matrix (Fin 2) (Fin 2) ℤ, aux_sym_1422.J.AuxNs369 g ∧ g.det = (aux_sym_4774 i : ℤ) ∧
        aux_sym_1422.matrixDetComplexDef_46 g (aux_sym_4636 (aux_sym_7116 ι) (a i)) (aux_sym_4636 (aux_sym_7116 ι) i) := by
      intro i
      have h1 : aux_sym_1422.complexDef_349 (aux_sym_4774 i) (aux_sym_1422.aux_sym_5590 (aux_sym_4636 (aux_sym_7116 ι) (a i))) (aux_sym_1422.aux_sym_5590 (aux_sym_4636 (aux_sym_7116 ι) i)) := by
        rw [← eq_of_complex_lem_566 (h_step_40801 _), ← eq_of_complex_lem_566 (h_step_40801 _)]
        show aux_sym_1422.complexDef_349 (aux_sym_4774 i) (aux_sym_2662.aux_sym_5590 (aux_sym_10578 (aux_sym_7116 ι (a i)))) (aux_sym_2662.aux_sym_5590 (aux_sym_10578 (aux_sym_7116 ι i)))
        rw [h_step_25099, h_step_25099]
        exact h_step_30960 i
      exact aux_sym_1422.J.aux_lem_10723 (aux_sym_4774 i) _ _ (h_step_40801 _) (h_step_40801 _) h1
    choose h_step_857 h_step_12339 h_step_234 h_step_56129 using hg
    have h_step_16623 : ∀ i, ((h_step_857 i).map (Int.cast : ℤ → ℝ)).det = (aux_sym_4774 i : ℝ) := by
      intro i
      have h := h_step_234 i
      rw [Matrix.det_fin_two] at h ⊢
      simp only [Matrix.map_apply]
      have h' : (((h_step_857 i 0 0 * h_step_857 i 1 1 - h_step_857 i 0 1 * h_step_857 i 1 0 : ℤ)) : ℝ) = ((aux_sym_4774 i : ℤ) : ℝ) := by
        rw [h]
      push_cast at h'
      exact h'
    have heqR : ∀ i, ((((h_step_857 i).map (Int.cast : ℤ → ℝ)) 0 0 : ℝ) : ℂ) * aux_sym_4636 (aux_sym_7116 ι) (a i) +
        ((((h_step_857 i).map (Int.cast : ℤ → ℝ)) 0 1 : ℝ) : ℂ) =
        aux_sym_4636 (aux_sym_7116 ι) i * (((((h_step_857 i).map (Int.cast : ℤ → ℝ)) 1 0 : ℝ) : ℂ) * aux_sym_4636 (aux_sym_7116 ι) (a i) +
          ((((h_step_857 i).map (Int.cast : ℤ → ℝ)) 1 1 : ℝ) : ℂ)) := by
      intro i
      have h := (h_step_56129 i).2
      simp only [Matrix.map_apply, Complex.ofReal_intCast]
      exact h
    refine ⟨fun i => (h_step_857 i).map (Int.cast : ℤ → ℝ), fun i r s => ⟨⟨h_step_857 i r s, rfl⟩, ?_⟩,
      ?_, fun i => ⟨h_step_53936 _, h_step_27771 _, h_step_40801 _, ?_, heqR i, fun hi => ⟨h_step_45126.2.1 i hi, ?_⟩⟩⟩
    · have hb := det_le_of_matrix_complex_lem ((h_step_857 i).map (Int.cast : ℤ → ℝ)) (aux_sym_4636 (aux_sym_7116 ι) (a i)) (aux_sym_4636 (aux_sym_7116 ι) i)
        (fun r s => ⟨h_step_857 i r s, rfl⟩) (by rw [h_step_16623]; exact_mod_cast (by
          have := (h_step_56129 i).1; rw [h_step_234 i] at this; exact_mod_cast this))
        (h_step_53936 _) (sqrt_le_of_complex_norm_lem (h_step_40801 _) (h_step_53936 _) (h_step_27771 _)) (h_step_53936 _)
        (sqrt_le_of_complex_norm_lem (h_step_40801 _) (h_step_53936 _) (h_step_27771 _)) (heqR i) r s
      rw [h_step_16623] at hb
      have aux_sym_6804 : (0 : ℝ) ≤ aux_sym_4774 i := Nat.cast_nonneg _
      have hsq : (aux_sym_4774 i : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ aux_sym_6804 (hNX i) 2
      linarith
    · exact mem_of_intermediate_field_mvpoly_lem_3 aux_sym_4881 _ (by
        rw [h_step_14654, hσ]
        intro F hF
        rw [aeval_eq_lem_3, h_step_22058 F hF, map_zero])
    · rw [h_step_16623]
      have := (h_step_56129 i).1
      rw [h_step_234 i] at this
      exact_mod_cast this
    · have hai := h_step_45126.2.1 i hi
      have hM := h_step_56129 i
      rw [hai] at hM
      have h2 : (2 : ℤ) ≤ (h_step_857 i).det := by rw [h_step_234 i]; exact_mod_cast h_step_11499 i hi
      have := ne_zero_of_matrix_det_lem_14 (h_step_857 i) (aux_sym_4636 (aux_sym_7116 ι) i) (h_step_40801 _) (h_step_12339 i) hM h2
      simp only [Matrix.map_apply]
      exact_mod_cast this
  have aux_sym_9572 : (1 : ℝ) ≤ 10 * X ^ 2 := by nlinarith
  have hlt : h_step_3797 * (10 * X ^ 2) ^ ε < (aux_sym_4990.card : ℝ) := by rw [hcard]; exact hineq
  obtain ⟨p, hp, hacc⟩ := h_step_42658 _ aux_sym_9572 aux_sym_4990 h_step_22655 hlt
  obtain ⟨ι, -, hι⟩ := Finset.mem_image.1 hp
  obtain ⟨σ, hσ⟩ := aux_sym_9549 ι
  refine ⟨σ, p, fun i => ?_, hacc, ?_⟩
  · rw [← hι]; exact h_step_40801 _
  · rw [← hι, h_step_14654, hσ]

theorem sqrt_le_lem_70 (M : ℝ) (κ : ℕ) (hκ : 1 ≤ κ) (hM : 0 ≤ M) :
    (10 * (M ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) ≤ 2 * Real.sqrt M := by
  have hκ' : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have h_step_18868 : (κ : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have e1 : (10 * (M ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) =
      (10 : ℝ) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) * Real.sqrt M := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← pow_mul, ← Real.rpow_natCast M (κ * 2),
      ← Real.rpow_mul hM, Real.sqrt_eq_rpow,
      show ((κ * 2 : ℕ) : ℝ) * (1 / ((4 * κ : ℕ) : ℝ)) = 1 / 2 by push_cast; field_simp; ring]
  rw [e1]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  calc (10 : ℝ) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) ≤ 10 ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (one_div_le_one_div_of_le (by norm_num) (by push_cast; linarith))
    _ ≤ 16 ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    _ = 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)

theorem aux_lt_lem_147 (A D c d : ℝ) (κ : ℕ) (hκ : 1 ≤ κ) (hA : 1 ≤ A) (hD : 1 ≤ D) (hc : 0 ≤ c)
    (hd : 8 * A * D * c ^ 2 < d) :
    c * (10 * ((2 * A * (D * d)) ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) < d := by
  have h_step_21241 : 0 ≤ 8 * A * D * c ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (sq_nonneg c)
  have aux_sym_6653 : 0 < d := lt_of_le_of_lt h_step_21241 hd
  have hM : 0 ≤ 2 * A * (D * d) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (mul_nonneg (by linarith) aux_sym_6653.le)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sqrt_le_lem_70 _ κ hκ hM) hc) ?_
  have hs := Real.sq_sqrt hM
  have h2 : (c * (2 * Real.sqrt (2 * A * (D * d)))) ^ 2 < d ^ 2 := by
    have e : (c * (2 * Real.sqrt (2 * A * (D * d)))) ^ 2 = 4 * c ^ 2 * (2 * A * (D * d)) := by
      rw [mul_pow, mul_pow, hs]; ring
    rw [e]; nlinarith [mul_lt_mul_of_pos_right hd aux_sym_6653]
  exact lt_of_pow_lt_pow_left₀ 2 aux_sym_6653.le h2

theorem aux_lem_32229 (h_step_30272 : AuxNs1566.AuxNs4084) : AuxNs452 := by
  intro A B ν n δ D r K x aux_sym_4881 hH hFG hδ halg aux_sym_2720 hrn h_step_22058
  classical
  obtain ⟨aux_sym_638, t, K₀, ht, hfin, hrank, hK⟩ := hFG
  have aux_sym_4237 : ∀ y : ℂ, y ∈ K → y ∈ K₀ := fun y hy => by
    rw [← hK] at hy; exact (IntermediateField.mem_restrictScalars ℚ).1 hy
  obtain ⟨⟨T, aux_sym_1951, a⟩, h_step_36666, h_step_45126⟩ := finset_card_le_of_complex_lem x r aux_sym_2720
  have h_step_19766 : T.card ≤ r := h_step_36666
  have hfd : FiniteDimensional K (IntermediateField.adjoin K (Set.range x)) :=
    IntermediateField.finiteDimensional_adjoin fun y hy => by
      obtain ⟨i, rfl⟩ := hy; exact (halg i).isIntegral
  have aux_sym_1538 : 0 < Module.finrank K (IntermediateField.adjoin K (Set.range x)) := Module.finrank_pos
  have hD1 : 0 < D := lt_of_lt_of_le Module.finrank_pos hrank
  set d := Module.finrank K (IntermediateField.adjoin K (Set.range x)) with hd
  have aux_sym_8921 : ∀ i, IsAlgebraic (aux_sym_1422.C.aux_sym_3604 t) (x i) ∧ (minpoly (aux_sym_1422.C.aux_sym_3604 t) (x i)).natDegree ≤ D * d := by
    intro i
    have hxi : x i ∈ IntermediateField.adjoin K (Set.range x) :=
      IntermediateField.subset_adjoin K _ ⟨i, rfl⟩
    have hint : IsIntegral K (x i) := (halg i).isIntegral
    obtain ⟨h1, h2⟩ := poly_finrank_le_of_intermediate_field_lem_4 K₀ (x i) ((minpoly K (x i)).map (algebraMap K ℂ))
      (Polynomial.map_ne_zero (minpoly.ne_zero hint))
      (fun j => by rw [Polynomial.coeff_map]; exact aux_sym_4237 _ ((minpoly K (x i)).coeff j).2)
      (by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact minpoly.aeval K (x i))
    refine ⟨h1, h2.trans (Nat.mul_le_mul hrank ?_)⟩
    have e : minpoly K (x i) =
        minpoly K (⟨x i, hxi⟩ : IntermediateField.adjoin K (Set.range x)) :=
      minpoly.algebraMap_eq (algebraMap (IntermediateField.adjoin K (Set.range x)) ℂ).injective ⟨x i, hxi⟩
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K ℂ).injective, e]
    haveI : Module.Free K (IntermediateField.adjoin K (Set.range x)) := Module.Free.of_divisionRing _ _
    exact minpoly.natDegree_le _
  have hL := h_step_30272 (A : ℝ) B (by exact_mod_cast hH.one) hH.abc aux_sym_638 t ht (D * d)
  have h_step_46906 := h_step_45126
  obtain ⟨h_step_11133, h_step_17808, -, hoff⟩ := h_step_46906
  have hN : ∀ i, ∃ N : ℕ, aux_sym_1422.complexDef_349 N (x (a i)) (x i) ∧ (i ∈ aux_sym_1951 → 2 ≤ N) ∧
      (N : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ aux_sym_10288 B := by
    intro i
    by_cases hi : i ∈ aux_sym_1951
    · have hai : a i = i := h_step_17808 i hi
      obtain ⟨N, hN2, h_step_16038, h_step_10881⟩ := (hL.2 (x i) (aux_sym_8921 i).1 (aux_sym_8921 i).2 ((h_step_11133 i).1 hi)).2
      exact ⟨N, by rw [hai]; exact h_step_10881, fun _ => hN2, h_step_16038⟩
    · obtain ⟨-, hac, N, aux_sym_3331⟩ := hoff i hi
      have h_step_36138 : ¬ aux_sym_1422.complexDef_637 (x (a i)) := fun h => hac ((h_step_11133 (a i)).2 h)
      exact ⟨N, aux_sym_3331, fun h => absurd h hi,
        hL.1 _ _ N (aux_sym_8921 (a i)).1 (aux_sym_8921 i).1 (aux_sym_8921 (a i)).2 (aux_sym_8921 i).2 h_step_36138 aux_sym_3331⟩
  choose aux_sym_4774 h_step_44371 h_step_49817 h_step_26513 using hN
  obtain ⟨i0, -, aux_sym_8999⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), i ∉ T :=
    Finset.exists_mem_notMem_of_card_lt_card (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hH.one
  have h_step_17732 : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have aux_sym_6640 : 1 ≤ aux_sym_10288 B := Nat.one_le_iff_ne_zero.2 (by unfold AuxNs1566.aux_sym_10288; positivity)
  have h_step_16601 : (1 : ℝ) ≤ ((D * d : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hM1 : (1 : ℝ) ≤ 2 * (A : ℝ) * ((D * d : ℕ) : ℝ) := by nlinarith
  by_cases h_step_41736 : (d : ℝ) ≤ 8 * (A : ℝ) * (D : ℝ) * ((ν δ : ℕ) : ℝ) ^ 2
  · left
    refine ⟨a i0, i0, aux_sym_4774 i0, ?_, h_step_44371 i0, fun h => ?_⟩
    · have h1 : 2 * (A : ℝ) * ((D * d : ℕ) : ℝ) ≤ (((4 * A * D * ν δ : ℕ) : ℝ)) ^ 2 := by
        have := mul_le_mul_of_nonneg_left h_step_41736
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith) : (0 : ℝ) ≤ 2 * A * D)
        push_cast; nlinarith [this]
      have h2 : (aux_sym_4774 i0 : ℝ) ≤ (((4 * A * D * ν δ) ^ (2 * aux_sym_10288 B) : ℕ) : ℝ) := by
        calc (aux_sym_4774 i0 : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ aux_sym_10288 B := h_step_26513 i0
          _ ≤ ((((4 * A * D * ν δ : ℕ) : ℝ)) ^ 2) ^ aux_sym_10288 B := pow_le_pow_left₀ (by linarith) h1 _
          _ = (((4 * A * D * ν δ) ^ (2 * aux_sym_10288 B) : ℕ) : ℝ) := by rw [← pow_mul]; push_cast; ring
      exact_mod_cast h2
    · by_cases hi : i0 ∈ aux_sym_1951
      · exact h_step_49817 i0 hi
      · exact absurd (by rw [← h]; exact (hoff i0 hi).1) aux_sym_8999
  · right
    push_neg at h_step_41736
    have h_step_35681 : ∀ G ∈ intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881, G.totalDegree ≤ δ := by
      intro G hG
      simp only [aux_sym_2662.Z.intermediateFieldMvpolyAlgHomDef_8, Finset.mem_image] at hG
      obtain ⟨aux_sym_4746, h_step_41509, rfl⟩ := hG
      have h1 : (MvPolynomial.map (algebraMap K ℂ) aux_sym_4746).totalDegree ≤ aux_sym_4746.totalDegree := by
        simp only [MvPolynomial.totalDegree]
        exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
      exact h1.trans (h_step_22058 aux_sym_4746 h_step_41509).1
    have h_step_42658 : ∀ T' : ℝ, 1 ≤ T' → ∀ aux_sym_4990 : Finset (Fin n → ℂ),
        (∀ z ∈ aux_sym_4990, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
          (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
            aux_sym_2662.mvpolyMatrixDetDef_2 (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) a aux_sym_1951 g z) →
        (ν δ : ℝ) * T' ^ ((1 : ℝ) / ((4 * aux_sym_10288 B : ℕ) : ℝ)) < (aux_sym_4990.card : ℝ) →
          ∃ p ∈ aux_sym_4990, mvpolyPolyMatrixDef_2 (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) a aux_sym_1951 p :=
      fun T' hT' aux_sym_4990 h_step_52683 hlt => hH.aux_sym_9569 n le_rfl δ (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) a aux_sym_1951 T' aux_sym_4990 h_step_35681 hT' h_step_52683 hlt
    have hX : (1 : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ aux_sym_10288 B := one_le_pow₀ hM1
    have hineq : (ν δ : ℝ) * (10 * ((2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ aux_sym_10288 B) ^ 2) ^
        ((1 : ℝ) / ((4 * aux_sym_10288 B : ℕ) : ℝ)) < (d : ℝ) := by
      have := aux_lt_lem_147 (A : ℝ) (D : ℝ) (ν δ : ℝ) (d : ℝ) (aux_sym_10288 B) aux_sym_6640 hA1 h_step_17732 (Nat.cast_nonneg _) h_step_41736
      rw [Nat.cast_mul]; exact this
    obtain ⟨σ, p, h_step_48877, hacc, h_step_3961⟩ := alg_hom_complex_lt_of_intermediate_field_lem K aux_sym_4881 T aux_sym_1951 a _ _ h_step_42658 x hfd h_step_45126
      (fun F hF => (h_step_22058 F hF).2) aux_sym_4774 _ hX h_step_44371 h_step_49817 h_step_26513 hineq
    exact ⟨σ, T, aux_sym_1951, a, p, h_step_19766, h_step_45126, h_step_48877, hacc, h_step_3961⟩

end

end AuxNs3786.IntermediateFieldMvpolyNs58

namespace AuxNs3786

theorem aux_lem_12566 : AuxNs1566.AuxNs1124 → AuxNs1566.AuxNs4084 → AuxNs452 := fun _ h => AuxNs3786.IntermediateFieldMvpolyNs58.aux_lem_32229 h

end AuxNs3786

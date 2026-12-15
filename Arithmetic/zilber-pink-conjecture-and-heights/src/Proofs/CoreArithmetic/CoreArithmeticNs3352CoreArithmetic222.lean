import Proofs.ArtinGalois.HAbsExists
import Proofs.CoreArithmetic.CoreArithmeticNs2564Rel

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3352
open PureShimura PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.H Polynomial Finset

def coreArithmeticDef_222 (k : ℕ) : ℕ := (2 * CoreArithmeticNs2564.K k + 1) ^ k * (CoreArithmeticNs2564.K k * CoreArithmeticNs2564.K k)
def IsSumEqPred54 (k : ℕ) : ℕ := (3 * (k * k * (k * (coreArithmeticDef_222 k + coreArithmeticDef_222 k))) + 1 + 1) * coreArithmeticDef_222 k * k
def convexMeasureDef_830 (n C : ℕ) : ℕ := (C + 1 + 1) * (2 * (n + 1) * (n + 1) + IsSumEqPred54 (n + 1))
theorem polynomialRingsDef_1234 (k : ℕ) : ∀ S : Finset ℂ, S.card ≤ k → AbelianHeightsNs16 S → 0 ∈ S → ∃ e : ℂ → ℂ → ℤ, (∀ a b, |e a b| ≤ coreArithmeticDef_222 k) ∧
    (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → ∀ c, e (a + b) c = e a c + e b c) ∧ (∀ (σ : ℂ ≃+* ℂ) a b, e (σ a) (σ b) = e a b) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ c ∈ S, c ≠ 0 ∧ e a c ≠ e b c := by
  classical
  have hK := CoreArithmeticNs2564.abs_ne_of_card_lem k
  rw [coreArithmeticDef_222]
  generalize CoreArithmeticNs2564.K k = K at hK ⊢
  intro S c st z
  let V := (Fintype.piFinset fun _ : S => Icc (-K : ℤ) K).filter (MatrixLinearNs2008 Subtype.val)
  have matrix_linear_iff_lem_784 : ∀ v, v ∈ V ↔ (∀ a, |v a| ≤ K) ∧ MatrixLinearNs2008 Subtype.val v := fun v => by
    simp only [V, mem_filter, Fintype.mem_piFinset, mem_Icc, abs_le]
  let u : (S → ℤ) → ℂ → ℤ := fun v a => if h : a ∈ S then v ⟨a, h⟩ else 0
  have hu : ∀ v a (h : a ∈ S), u v a = v ⟨a, h⟩ := fun v a h => dite_eq_left h
  have ub : ∀ v ∈ V, ∀ a, |u v a| ≤ K := fun v m a => by
    by_cases h : a ∈ S
    · rw [hu v a h]; exact ((matrix_linear_iff_lem_784 v).1 m).1 _
    · simp [u, h]
  refine ⟨fun a b => ∑ v ∈ V, u v a * u v b, fun a b => ?_, fun a matrix_eq_lem_2602 b coreArithmeticDef_2492 m c => ?_, fun σ a b => ?_, fun a matrix_eq_lem_2602 b coreArithmeticDef_2492 ne => ?_⟩
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ ((K : ℤ) * K) fun v m => ?_).trans ?_)
    · rw [abs_mul]; exact mul_le_mul (ub v m a) (ub v m b) (abs_nonneg _) K.cast_nonneg
    · have : V.card ≤ (2 * K + 1) ^ k := (card_filter_le _ _).trans (by
        rw [Fintype.card_piFinset, prod_const, Int.card_Icc, card_univ, Fintype.card_coe]
        exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) c))
      rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul K]
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.2 this) (mul_self_nonneg _)
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun v mv => by rw [← add_mul, hu v a matrix_eq_lem_2602, hu v b coreArithmeticDef_2492, hu v _ m, ((matrix_linear_iff_lem_784 v).1 mv).2 _ _ ⟨_, m⟩ rfl]
  · let g : S ≃ S := σ.toEquiv.subtypeEquiv (st σ)
    have e : ∀ v a, u v (σ a) = u (v ∘ g) a := fun v a => by
      by_cases h : a ∈ S
      · rw [hu _ _ h, hu _ _ ((st σ a).1 h)]; rfl
      · simp only [u, dite_eq_right h, dite_eq_right (mt (st σ a).2 h)]
    refine sum_bijective (· ∘ g) g.bijective.comp_right (fun v => ?_) fun v _ => by rw [e, e]
    rw [matrix_linear_iff_lem_784, matrix_linear_iff_lem_784, g.surjective.forall, MatrixLinearNs2008, g.surjective.forall₃]
    exact and_congr_right fun _ => forall₃_congr fun a b c => imp_congr_left
      (show σ a + σ b = σ c ↔ _ by rw [← map_add, σ.injective.eq_iff])
  · by_contra! h
    have h0 : ∀ c ∈ S, ∑ v ∈ V, u v a * u v c = ∑ v ∈ V, u v b * u v c := fun c m => by
      by_cases c0 : c = 0
      · refine sum_congr rfl fun v mv => ?_
        have := ((matrix_linear_iff_lem_784 v).1 mv).2 ⟨c, m⟩ ⟨c, m⟩ ⟨c, m⟩ (by simp [c0])
        rw [hu v c m, show v ⟨c, m⟩ = 0 by omega, mul_zero, mul_zero]
      · exact h c m c0
    obtain ⟨v, h1, h2, h3⟩ := hK S (by simpa using c) Subtype.val ⟨a, matrix_eq_lem_2602⟩ ⟨b, coreArithmeticDef_2492⟩ ne
    have : ∑ v ∈ V, (u v a - u v b) * (u v a - u v b) = 0 := by
      simp only [mul_sub, sub_mul, sum_sub_distrib, h0 a matrix_eq_lem_2602, h0 b coreArithmeticDef_2492, sub_self]
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 this v ((matrix_linear_iff_lem_784 v).2 ⟨h1, h2⟩)
    rw [mul_self_eq_zero, sub_eq_zero, hu _ _ matrix_eq_lem_2602, hu _ _ coreArithmeticDef_2492] at this
    exact h3 this
theorem matrix_linear_prop_of_matrix_lem (fx : SchemesCurvesNs450) (k : ℕ) : ∀ (S : Finset ℂ) (R : ℕ), S.card ≤ k → AbelianHeightsNs16 S → 0 ∈ S → (∀ b ∈ S, AbsVariant2 b ∧ ‖b‖ ≤ R) →
    ∃ (F : ℂ → ℂ) (W : ℕ), 0 < W ∧ W ≤ (R + 2) ^ IsSumEqPred54 k ∧ (∀ (σ : ℂ ≃+* ℂ) b, σ (F b) = F (σ b)) ∧
      (∀ b, F b ≠ 0 ∧ AbsVariant2 (W * F b) ∧ AbsVariant2 (W * (F b)⁻¹)) ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → F (a + b) = F a * F b) ∧
      ∀ m, 0 < m → Set.InjOn (F · ^ m) S := by
  classical
  have hE := polynomialRingsDef_1234 k
  rw [IsSumEqPred54]
  generalize coreArithmeticDef_222 k = E at hE ⊢
  intro S R c st z hS
  generalize hM : k * k * (k * (E + E)) = M
  obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := hE S c st z
  let Q : ℂ[X] := ∏ x ∈ S.offDiag, (up S (e x.1 - e x.2) - up S (e x.2 - e x.1))
  have dg : ∀ a b, (up S (e a - e b)).natDegree ≤ k * (E + E) := fun a b => (card_deg_nat_deg_le_lem (E := E + E) fun c => by
    have := abs_le.1 (e1 a c); have := abs_le.1 (e1 b c); simp only [Pi.sub_apply]; omega).trans (Nat.mul_le_mul_right _ c)
  have CoreArithmeticNs3418 : Q ≠ 0 := prod_ne_zero_iff.2 fun x m => sub_ne_zero.2 (by
    obtain ⟨c, m, c0, ne⟩ := matrix_linear_eq_lem_662 _ (mem_offDiag.1 m).1 _ (mem_offDiag.1 m).2.1 (mem_offDiag.1 m).2.2
    rcases ne.lt_or_gt with l | l
    · exact (core_arithmetic_ne_lem_34 m c0 (sub_pos.2 l) (sub_nonpos.2 l.le)).symm
    · exact core_arithmetic_ne_lem_34 m c0 (sub_pos.2 l) (sub_nonpos.2 l.le))
  have TensorLiouvilleNs94 : Q.natDegree ≤ M := (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ _ fun x _ =>
    (natDegree_sub_le _ _).trans (max_le (dg _ _) (dg _ _))).trans (hM ▸ Nat.mul_le_mul_right _
      (by rw [offDiag_card]; exact (Nat.sub_le _ _).trans (Nat.mul_le_mul c c))))
  obtain ⟨s, sl, hs⟩ : ∃ s ≤ M, Q.eval ↑(3 * s) ≠ 0 := by
    by_contra! h
    refine CoreArithmeticNs3418 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q ((range (M + 1)).image fun s => (3 * s : ℕ))
      (forall_mem_image.2 fun s m => h s (Nat.lt_succ_iff.1 (mem_range.1 m))) ?_)
    rw [card_image_of_injective _ fun a b h => by simpa using h, card_range]; omega
  let u : ℂ → ℂ := fun c => 1 + c * (3 * s : ℕ)
  have wittMvpolyPolyDef_84 : ∀ c ∈ S, u c ∈ PolynomialRingsNs1746 := fun c m => by
    have := (hS c m).1.mul (artin_galois_exists_lem_470 s)
    change AbsVariant2 _; convert this using 1; simp only [u]; push_cast; ring
  have u0 := fun c m => core_arithmetic_ne_zero_lem_32 (wittMvpolyPolyDef_84 c m)
  have us : ∀ (σ : ℂ ≃+* ℂ) c, σ (u c) = u (σ c) := fun σ c => by simp only [u, map_add, map_one, map_mul, map_natCast]
  have ev : ∀ d, (up S d).eval ↑(3 * s) = ∏ c ∈ S, u c ^ (d c).toNat := fun d => by
    simp only [u, up, eval_prod, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X]
  have core_arithmetic_ne_zero_lem_70 : ∀ d : ℂ → ℕ, ∏ c ∈ S, u c ^ d c ∈ PolynomialRingsNs1746 := fun d => prod_mem fun c m => pow_mem (wittMvpolyPolyDef_84 c m) _
  obtain ⟨W, CoreArithmeticNs2152, hW, IsPolynomialRingsLtPred158⟩ := norm_lt_lem_56 fx (fun σ => st.sum_prod_mem_of_mvpoly_poly_lem σ fun b _ => by rw [map_pow, us]) (core_arithmetic_eq_lem_16448 (core_arithmetic_ne_zero_lem_70 fun _ => E)) (core_arithmetic_ne_zero_lem_32 (core_arithmetic_ne_zero_lem_70 _))
  have it : ∀ d : ℂ → ℤ, (∀ c, |d c| ≤ E) → AbsVariant2 (W * ∏ c ∈ S, u c ^ d c) := fun d h => IsPolynomialRingsLtPred158 _ (by
    convert core_arithmetic_eq_lem_16448 (core_arithmetic_ne_zero_lem_70 fun c => (E + d c).toNat) using 1
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun c m => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (u0 c m), Int.toNat_of_nonneg (by have := abs_le.1 (h c); omega)])
  have artinGaloisDef_144 : ∀ a, ∏ c ∈ S, u c ^ e a c ≠ 0 := fun a => prod_ne_zero_iff.2 fun c m => zpow_ne_zero _ (u0 c m)
  refine ⟨fun a => ∏ c ∈ S, u c ^ e a c, W, CoreArithmeticNs2152, ?_, fun σ b => st.sum_prod_mem_of_mvpoly_poly_lem σ fun c _ => by rw [map_zpow₀, us, matrix_linear_eq_lem_9940],
    fun b => ⟨artinGaloisDef_144 b, it _ (e1 b), ?_⟩, fun a matrix_eq_lem_2602 b coreArithmeticDef_2492 m => ?_, fun m m0 a matrix_eq_lem_2602 b coreArithmeticDef_2492 h => by_contra fun ne => ?_⟩
  · have b : 1 + R * (3 * s) ≤ (R + 2) ^ (3 * M + 1 + 1) := by
      rw [pow_succ]; exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ (matrix_linear_exists_lem_1464 _ R))
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ c))
    rw [← Nat.cast_le (α := ℝ), hW, norm_prod, pow_mul, ← prod_const, Nat.cast_prod]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c m => ?_
    rw [norm_pow, pow_mul, Nat.cast_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (le_trans ?_ (Nat.cast_le.2 b))) _
    rw [norm_one, norm_mul, Complex.norm_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_mul R]
    gcongr; exact (hS c m).2
  · simpa only [zpow_neg, prod_inv_distrib] using it (fun c => -e b c) fun c => (abs_neg _).trans_le (e1 b c)
  · rw [← prod_mul_distrib]
    exact prod_congr rfl fun c polynomial_rings_eq_of_matrix_lem_166 => by rw [e2 a matrix_eq_lem_2602 b coreArithmeticDef_2492 m, zpow_add₀ (u0 c polynomial_rings_eq_of_matrix_lem_166)]
  · refine hs ((eval_prod _ _ _).trans (prod_eq_zero (i := (a, b)) (mem_offDiag.2 ⟨matrix_eq_lem_2602, coreArithmeticDef_2492, ne⟩) ?_))
    rw [eval_sub, ev, ev, sub_eq_zero]
    refine core_arithmetic_eq_lem_2006 fx (core_arithmetic_ne_zero_lem_70 _) (core_arithmetic_ne_zero_lem_70 _) m0 ((div_pow _ _ _).trans ((div_eq_one_iff_eq (pow_ne_zero _ (artinGaloisDef_144 b))).2 h)) ?_
    rw [← prod_div_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun c polynomial_rings_eq_of_matrix_lem_166 => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (u0 c polynomial_rings_eq_of_matrix_lem_166), ← zpow_add₀ (u0 c polynomial_rings_eq_of_matrix_lem_166)]
    congr 1; simp only [Pi.sub_apply]; omega
open Matrix PolynomialRingsNs280 PureShimura.L
theorem matrixLinearDef_20 (artinGaloisDef_260 : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) (D : PolynomialRingsNs280) {C : ℕ} (hC : ∀ i, ∑ j, ∑ k, (D.L.c k i j).natAbs ≤ C) : ∀ y ∈ D.X, ∀ (t : IsPolynomialRingsEqPred490 D.n ℤ) (B : ℕ),
    (∀ i, |t i| ≤ B) → ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = 0 → ∃ θ, ∃ N ≤ (B + 2) ^ convexMeasureDef_830 D.n C, CoreArithmeticNs1734.CoreArithmeticNs1748 D t θ N := by
  classical
  have hc := matrix_linear_prop_of_matrix_lem abs_exists_lem (D.n + 1)
  rw [convexMeasureDef_830]
  generalize IsSumEqPred54 (D.n + 1) = c at hc ⊢
  intro y hy t B hB e
  have eT : ad D.L ℚ (submoduleDef_248 t) = PolynomialRingsNs1684.matrixMatrixDef_106 (ad D.L ℤ t) := by
    ext; simp only [ad, PolynomialRingsNs1684.matrixMatrixDef_106, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply]; simp [submoduleDef_248]
  have mvpolyPolyMvpolyDef_202 : core_arithmetic_eq_lem_20068 ℝ (ad D.L ℚ (submoduleDef_248 t)) *ᵥ y = (0 : ℝ) • y := by
    rw [show core_arithmetic_eq_lem_20068 ℝ (ad D.L ℚ (submoduleDef_248 t)) = ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t)) from matrix_eq_lem_356 ℝ _, matrix_eq_lem_1910, e, neg_zero, zero_smul]
  have h := (linear_recurrence_eq_of_separable_lem_2 (separable_eq_lem_6 (connectedComponentIn_subset _ _ hy) e)).mono (subset_insert 0 _)
  have st : AbelianHeightsNs16 (insert 0 (combinatorics_graph_eq_zero_of_mvpoly_poly_lem (ad D.L ℚ (submoduleDef_248 t)))) := fun σ b => by rw [mem_insert, mem_insert, linear_recurrence_exists_lem_54 σ b, map_eq_zero]
  have cd := (card_insert_le 0 _).trans (Nat.succ_le_succ (separable_card_nat_deg_le_lem (A := ad D.L ℚ (submoduleDef_248 t))))
  have z := mem_insert_self 0 (combinatorics_graph_eq_zero_of_mvpoly_poly_lem (ad D.L ℚ (submoduleDef_248 t)))
  have hS : ∀ b ∈ insert 0 (combinatorics_graph_eq_zero_of_mvpoly_poly_lem (ad D.L ℚ (submoduleDef_248 t))), AbsVariant2 b ∧ ‖b‖ ≤ (C * B : ℕ) := fun b m => by
    rcases mem_insert.1 m with rfl | m
    · exact ⟨isIntegral_zero, norm_zero.trans_le (Nat.cast_nonneg _)⟩
    obtain ⟨v, v0, ev⟩ := linear_recurrence_exists_lem_80 m
    refine ⟨card_prop_lem_78 (eT ▸ matrix_mem_lem_126 _) ev v0, linear_recurrence_le_lem_74 (fun i => ?_) (Nat.cast_nonneg _) ev v0⟩
    refine le_trans ?_ (Nat.cast_le.2 (Nat.mul_le_mul_right B (hC i)))
    rw [sum_mul, Nat.cast_sum, matrix_eq_lem_356]
    refine sum_le_sum fun j _ => ?_
    rw [sum_mul, Nat.cast_sum, ad, Matrix.sum_apply]
    refine norm_sum_le_of_le _ fun k _ => ?_
    have : |(t k : ℝ)| ≤ B := by exact_mod_cast hB k
    simpa [submoduleDef_248, Nat.cast_natAbs, mul_comm] using mul_le_mul_of_nonneg_left this (abs_nonneg (D.L.c k i j : ℝ))
  generalize insert 0 (combinatorics_graph_eq_zero_of_mvpoly_poly_lem (ad D.L ℚ (submoduleDef_248 t))) = S at h st cd z hS
  obtain ⟨F, W, CoreArithmeticNs2152, coreArithmeticDef_392, PolynomialRingsNs1186, MatrixLinearNs1124, PolynomialRingsNs2176, MatrixLinearNs1284⟩ := hc S _ cd st z hS
  obtain ⟨d, d0, dl, hd⟩ := h.den abs_exists_lem st (R := C * B) cd one_pos (fun i j => by simpa [eT, PolynomialRingsNs1684.matrixMatrixDef_106] using core_arithmetic_eq_lem_16238 _) (by simpa using hS)
  have artinGaloisDef_144 : F 0 = 1 := mul_left_cancel₀ (MatrixLinearNs1124 0).1 (by rw [← PolynomialRingsNs2176 0 z 0 z (by rwa [add_zero]), add_zero, mul_one])
  obtain ⟨P, hP⟩ := artin_galois_eq_lem_492 abs_exists_lem st (Set.injOn_id _) (fun _ _ _ => rfl) fun σ b _ => PolynomialRingsNs1186 σ b
  obtain ⟨Q, hQ⟩ := artin_galois_eq_lem_492 abs_exists_lem st (F := fun b => (F b)⁻¹) (Set.injOn_id _) (fun _ _ _ => rfl) fun σ b _ => by rw [map_inv₀, PolynomialRingsNs1186]
  simp only [id] at hP hQ
  have core_arithmetic_le_lem_4728 : aeval (ad D.L ℚ (submoduleDef_248 t)) Q * aeval (ad D.L ℚ (submoduleDef_248 t)) P = 1 := (map_mul _ _ _).symm.trans
    ((h.eq fun b m => by rw [map_mul, map_one, hP b m, hQ b m, inv_mul_cancel₀ (MatrixLinearNs1124 b).1]).trans (map_one _))
  have core_arithmetic_le_lem_2850 := mul_eq_one_comm.1 core_arithmetic_le_lem_4728
  have hm := polynomial_rings_prop_lem_102 h fun a matrix_eq_lem_2602 b coreArithmeticDef_2492 m => by rw [hP a matrix_eq_lem_2602, hP b coreArithmeticDef_2492, hP _ m, PolynomialRingsNs2176 a matrix_eq_lem_2602 b coreArithmeticDef_2492 m]
  have polynomial_rings_eq_lem_7266 : ∀ P : ℚ[X], aeval (0 : ℂ) P = 1 → submoduleMatrixMatrixDef_2 (aeval (ad D.L ℚ (submoduleDef_248 t)) P) *ᵥ y = y := fun P h =>
    (linear_recurrence_eq_lem_100 mvpolyPolyMvpolyDef_202 P).trans (by rw [deriv_norm_integral_le_lem_2 (r := 1) (by rwa [map_zero, map_one]), one_smul])
  have mvpoly_poly_det_exists_lem_2 : ∀ P : ℚ[X], (∀ b ∈ S, AbsVariant2 (W * aeval b P)) → ∀ i j, ((d * W : ℕ) * aeval (ad D.L ℚ (submoduleDef_248 t)) P i j).den = 1 := fun P h i j => by
    obtain ⟨z, hz⟩ := hd ((W : ℚ) • aeval (ad D.L ℚ (submoduleDef_248 t)) P) (fun b m => ⟨_, h b m, fun v e => by
      rw [map_smul, smul_mulVec, linear_recurrence_eq_lem_100 e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]⟩) i j
    rw [Nat.cast_mul, mul_assoc, ← show (z : ℚ) = d * (W * _) from hz, Rat.den_intCast]
  refine ⟨_, d * W, ?_, ⟨mul_pos d0 CoreArithmeticNs2152, (artinGaloisDef_260 D y hy _ hm (det_ne_zero_of_left_inverse core_arithmetic_le_lem_4728) (polynomial_rings_eq_lem_7266 P ((hP 0 z).trans artinGaloisDef_144))).1.2.2, _,
    (artinGaloisDef_260 D y hy _ (hm.core_arithmetic_eq_lem_90 core_arithmetic_le_lem_2850) (det_ne_zero_of_left_inverse core_arithmetic_le_lem_2850) (polynomial_rings_eq_lem_7266 Q (by rw [hQ 0 z, artinGaloisDef_144, inv_one]))).1.2.2, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, fun i j =>
    ⟨mvpoly_poly_det_exists_lem_2 P (fun b m => hP b m ▸ (MatrixLinearNs1124 b).2.1) i j, mvpoly_poly_det_exists_lem_2 Q (fun b m => hQ b m ▸ (MatrixLinearNs1124 b).2.2) j i⟩⟩, aeval_mem_adjoin_singleton ℚ _,
    fun m m0 => ?_⟩
  · rw [pow_mul]
    refine ((Nat.mul_le_mul dl coreArithmeticDef_392).trans_eq (pow_add _ _ _).symm).trans (Nat.pow_le_pow_left ?_ _)
    rw [pow_succ]; exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ (matrix_linear_exists_lem_1464 _ B))
  obtain ⟨G, hG⟩ := artin_galois_eq_lem_492 abs_exists_lem st (F := id) (MatrixLinearNs1284 m m0) (fun σ b _ => by rw [map_pow, PolynomialRingsNs1186]) fun _ _ _ => rfl
  have h_le_hyp_10430 : aeval (aeval (ad D.L ℚ (submoduleDef_248 t)) P ^ m) G = ad D.L ℚ (submoduleDef_248 t) := by
    rw [← map_pow, aeval_algHom_apply]
    exact (h.eq fun b coreArithmeticDef_2492 => by rw [← aeval_algHom_apply, map_pow, hP b coreArithmeticDef_2492, aeval_X]; exact hG b coreArithmeticDef_2492).trans (aeval_X _)
  refine ⟨Set.mem_of_eq_of_mem h_le_hyp_10430.symm (aeval_mem_adjoin_singleton ℚ _), fun a => ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [← h_le_hyp_10430, linear_recurrence_eq_lem_52 (e.trans (one_smul ℚ a).symm), deriv_norm_integral_le_lem_2 (r := 0) (by simpa [artinGaloisDef_144] using hG 0 z), zero_smul]
  · rw [← map_pow, linear_recurrence_eq_lem_52 (e.trans (zero_smul ℚ a).symm), deriv_norm_integral_le_lem_2 (r := 1) (by simp [hP 0 z, artinGaloisDef_144]), one_smul]

end PureShimuraBounds.CoreArithmeticNs3352

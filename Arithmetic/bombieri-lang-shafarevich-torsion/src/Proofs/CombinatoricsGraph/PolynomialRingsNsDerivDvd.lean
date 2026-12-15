import Proofs.PolynomialRings.PolynomialRingsNsPolynomialRingsEq

namespace PolynomialRingsNs
variable {k Φ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [MatrixLinearNs232 k Φ]

def deriv_dvd_lem {r : ℕ} (D : Derivation k Φ Φ) (m : Fin r → Φ) : Φ :=
  (Matrix.of fun i j : Fin r => D^[i] (m j)).det

theorem combinatorics_graph_ne_zero_of_lin_indep_lem {D : Derivation k Φ Φ} (hD : D ≠ 0) {r : ℕ} {m : Fin r → Φ}
    (hm : LinearIndependent k m) : deriv_dvd_lem D m ≠ 0 := by
  have key : ∀ g : Fin r → Φ, (∀ i < r, ∑ j, D^[i] (m j) * g j = 0) → g = 0 := by
    induction r with
    | zero => exact fun g _ => Subsingleton.elim _ _
    | succ r ih =>
      have h0 : ∀ g : Fin (r + 1) → Φ, g 0 = 0 → (∀ i < r, ∑ j, D^[i] (m j) * g j = 0) → g = 0 :=
        fun g matrixLinearDef_936 h => funext (Fin.cases matrixLinearDef_936 (congrFun (ih (hm.comp _ (Fin.succ_injective r))
          (fun j => g j.succ) fun i hi => by simpa [Fin.sum_univ_succ, matrixLinearDef_936] using h i hi)))
      intro g h
      refine h0 g (by_contra fun matrixLinearDef_936 => ?_) fun i hi => h i (by omega)
      have h1 : ∀ i < r + 1, ∑ j, D^[i] (m j) * (g j / g 0) = 0 := fun i hi => by
        simp [← mul_div_assoc, ← Finset.sum_div, h i hi]
      choose c hc using fun j => (polynomial_rings_eq_lem_2034 hD _).1 (congrFun (h0 (fun j => D (g j / g 0))
        (by simp [matrixLinearDef_936]) fun i hi => by
          have h2 := congrArg D (h1 i (by omega))
          have h3 := h1 (i + 1) (by omega)
          simp only [Function.iterate_succ_apply', mul_comm (D _)] at h3
          simpa only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, h3,
            add_zero, map_zero] using h2) j)
      have h2 := Fintype.linearIndependent_iff.1 hm c (by
        simpa [hc, Algebra.smul_def, mul_comm] using h1 0 (by omega)) 0
      simpa [h2, matrixLinearDef_936] using hc 0
  intro h
  obtain ⟨g, matrixLinearDef_936, hg⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  exact matrixLinearDef_936 (key g fun i hi => congrFun hg ⟨i, hi⟩)

omit [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k Φ] in
theorem combinatorics_graph_eq_lem_6054 {r : ℕ} (D : Derivation k Φ Φ) (g a : Φ) (m : Fin r → Φ) :
    deriv_dvd_lem (g • D) (a • m) = a ^ r * g ^ r.choose 2 * deriv_dvd_lem D m := by
  have key : ∀ i : ℕ, ∃ c : ℕ → Φ, c i = a * g ^ i ∧ (∀ l, i < l → c l = 0) ∧
      ∀ u, (g • D)^[i] (a * u) = ∑ l ∈ Finset.range (i + 1), c l * D^[l] u := by
    intro i
    induction i with
    | zero => exact ⟨fun l => if l = 0 then a else 0, by simp, fun l hl => if_neg hl.ne', by simp⟩
    | succ i ih =>
      obtain ⟨c, h1, h2, h3⟩ := ih
      refine ⟨fun l => g * D (c l) + g * l.casesOn 0 c, by simp [h1, h2]; ring, ?_, fun u => ?_⟩
      · rintro (_ | l) hl
        · omega
        · simp [h2 (l + 1) (by omega), h2 l (by omega)]
      · simp only [add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_range_succ, Finset.sum_range_succ' _ (i + 1), h2 _ i.lt_succ_self,
          Function.iterate_succ_apply', h3, map_sum]
        simp only [map_zero, mul_zero, zero_mul, add_zero, Nat.rec_zero, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Function.iterate_succ_apply', Derivation.smul_apply, Derivation.leibniz,
          smul_eq_mul]
        ring
  choose c h1 h2 h3 using key
  have h4 : (Matrix.of fun i j : Fin r => (g • D)^[i] ((a • m) j)) =
      (Matrix.of fun i l : Fin r => c i l) * Matrix.of fun i j : Fin r => D^[i] (m j) := by
    ext i j
    refine (h3 i (m j)).trans ((Finset.sum_subset (Finset.range_subset_range.2 i.2)
      fun l _ hl => ?_).trans (Finset.sum_range _))
    rw [h2 i l (by simpa using hl), zero_mul]
  rw [deriv_dvd_lem, h4, Matrix.det_mul, Matrix.det_of_isLowerTriangular
    (Matrix.of fun i l : Fin r => c i l) fun i j h => h2 i j h]
  simp only [Matrix.of_apply, h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum, deriv_dvd_lem]
  rw [← Finset.sum_range fun i => i, Finset.sum_range_id, Nat.choose_two_right]

omit [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k Φ] in
theorem sum_prop_lem_20 {r : ℕ} (v : Place k Φ) (D : Derivation k Φ Φ) (m : Fin r → Φ) (n : Fin r → ℤ)
    (hm : ∀ j, v.ArtinGaloisNs3068 (m j) (n j)) (hD : ∀ j u, v.ArtinGaloisNs3068 u (n j) → v.ArtinGaloisNs3068 (D u) (n j)) :
    v.ArtinGaloisNs3068 (deriv_dvd_lem D m) (∑ j, n j) := by
  have h : ∀ (i : ℕ) j, v.ArtinGaloisNs3068 (D^[i] (m j)) (n j) := fun i j => by
    induction i with
    | zero => exact hm j
    | succ i ih => exact Function.iterate_succ_apply' D i _ ▸ hD j _ ih
  rw [deriv_dvd_lem, Matrix.det_apply']
  refine Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8 fun σ _ => ?_
  simpa using (v.artin_galois_eq_lem_1500 ((Equiv.Perm.sign σ : ℤ) : k)).mul
    (Place.ArtinGaloisNs3068.sum_prod_mem_of_mvpoly_poly_lem (s := Finset.univ) fun j _ => h (σ j) j)

theorem sum_le_lem_952 (v : Place k Φ) {D : Derivation k Φ Φ} (hD : D ≠ 0) {r : ℕ} {m : Fin r → Φ}
    (hm : deriv_dvd_lem D m ≠ 0) : (∀ n, (∀ j, v.ArtinGaloisNs3068 (m j) n) → r * n + r.choose 2 * v.artin_galois_ne_zero_lem_402 D ≤ v.nat_deg_exists_lem (deriv_dvd_lem D m)) ∧
      ∑ j, v.nat_deg_exists_lem (m j) + r.choose 2 * (v.artin_galois_ne_zero_lem_402 D - 1) ≤ v.nat_deg_exists_lem (deriv_dvd_lem D m) := by
  have t0 := v.artin_galois_ne_zero_lem_320
  have d0 := (v.polynomial_rings_ne_zero_lem_440 hD (u := v.deriv_norm_eventually_lem) (by simp)).1
  have key : ∀ g a : Φ, g ≠ 0 → a ≠ 0 → ∀ n, v.ArtinGaloisNs3068 (deriv_dvd_lem (g • D) (a • m)) n →
      n ≤ r * v.nat_deg_exists_lem a + r.choose 2 * v.nat_deg_exists_lem g + v.nat_deg_exists_lem (deriv_dvd_lem D m) := fun g a hg ha n h => by
    have h1 := mul_ne_zero (pow_ne_zero r ha) (pow_ne_zero (r.choose 2) hg)
    rwa [combinatorics_graph_eq_lem_6054, v.artin_galois_iff_lem_16 (mul_ne_zero h1 hm), v.artin_galois_ne_zero_lem_4 h1 hm,
      v.artin_galois_ne_zero_lem_4 (pow_ne_zero r ha) (pow_ne_zero _ hg), v.artin_galois_eq_lem_18, v.artin_galois_eq_lem_18] at h
  refine ⟨fun n hn => ?_, ?_⟩
  · have := key _ _ (inv_ne_zero d0) (zpow_ne_zero (-n) t0) _ (sum_prop_lem_20 v _ _ (fun _ => 0)
      (fun j => by simpa using (v.artin_galois_iff_lem_220 (v.deriv_norm_eventually_lem ^ (-n))).mul (hn j)) fun _ u hu => by
        simpa [Place.artin_galois_ne_zero_lem_402] using (v.artin_galois_iff_lem_220 (D v.deriv_norm_eventually_lem)⁻¹).mul (v.polynomial_rings_eq_lem_3096 D hu))
    simp [Place.artin_galois_ne_zero_lem_402] at this ⊢
    linarith
  · have := key _ _ (div_ne_zero t0 d0) one_ne_zero _ (sum_prop_lem_20 v _ _ (fun j => v.nat_deg_exists_lem (m j))
      (fun j => by simpa using v.artin_galois_iff_lem_220 (m j)) fun _ u hu =>
        ((v.artin_galois_iff_lem_220 (v.deriv_norm_eventually_lem / D v.deriv_norm_eventually_lem)).mul (v.polynomial_rings_prop_lem_436 D hu)).mono (by
          simp [v.sum_prod_ne_zero_lem_10 t0 d0, Place.artin_galois_ne_zero_lem_402]))
    simp [v.sum_prod_ne_zero_lem_10 t0 d0, Place.artin_galois_ne_zero_lem_402] at this ⊢
    linarith

theorem combinatorics_graph_le_of_lin_indep_lem {r : ℕ} (m : Fin r → Φ) (hm : LinearIndependent k m) :
    (r.choose 2 : ℤ) * polynomial_rings_prop_of_mvpoly_poly_lem_412 k Φ ≤ r * ht k m := by
  have hW := combinatorics_graph_ne_zero_of_lin_indep_lem polynomial_rings_iff_lem_322 hm
  have h1 : Function.HasFiniteSupport fun v : Place k Φ => r * -v.artinGaloisDef_1198 m :=
    (abs_ne_zero_lem_24 m).subset fun v core_arithmetic_eq_lem_15176 => neg_ne_zero.1 (right_ne_zero_of_mul core_arithmetic_eq_lem_15176)
  have h2 : Function.HasFiniteSupport fun v : Place k Φ => v.nat_deg_exists_lem (deriv_dvd_lem (deriv_sum_eq_of_coeff_lem k Φ) m) := abs_ne_zero_lem_46 _
  rw [← add_zero (r * ht k m), ← artin_galois_eq_zero_of_sum_lem_28 (k := k) (deriv_dvd_lem (deriv_sum_eq_of_coeff_lem k Φ) m), polynomial_rings_prop_of_mvpoly_poly_lem_412, ht, mul_finsum, mul_finsum,
    ← finsum_add_distrib h1 h2]
  refine finsum_le_finsum ((abs_ne_zero_lem_58 _).subset fun v core_arithmetic_eq_lem_15176 => right_ne_zero_of_mul core_arithmetic_eq_lem_15176) (h1.add h2)
    fun v => ?_
  linarith [(sum_le_lem_952 v polynomial_rings_iff_lem_322 hW).1 _ (v.artin_galois_eq_lem_4280 m)]

theorem card_le_of_lin_indep_sum_lem {r : ℕ} (m : Fin (r + 1) → Φ) (c : Fin (r + 1) → k) (hr : 0 < r) (hc : ∀ j, c j ≠ 0)
    (hsum : ∑ j, c j • m j = 0) (hm : LinearIndependent k fun j : Fin r => m j.succ) (S : Finset (Place k Φ))
    (hS : ∀ v : Place k Φ, v ∉ S → ∀ i j, v.nat_deg_exists_lem (m i) = v.nat_deg_exists_lem (m j)) :
    ht k m ≤ (r.choose 2 : ℤ) * (S.card - polynomial_rings_prop_of_mvpoly_poly_lem_412 k Φ) := by
  classical
  have hW := combinatorics_graph_ne_zero_of_lin_indep_lem polynomial_rings_iff_lem_322 hm
  have m0 : m 0 = ∑ j : Fin r, (-c j.succ / c 0) • m j.succ := by
    rw [Fin.sum_univ_succ, add_eq_zero_iff_eq_neg, ← eq_inv_smul_iff₀ (hc 0)] at hsum
    simp [hsum, Finset.smul_sum, smul_smul, div_eq_inv_mul]
  have mvpoly_poly_ideal_exists_lem_42 : ∀ j : Fin r, deriv_dvd_lem (deriv_sum_eq_of_coeff_lem k Φ) (Function.update (fun j : Fin r => m j.succ) j (m 0)) =
      algebraMap k Φ (-c j.succ / c 0) * deriv_dvd_lem (deriv_sum_eq_of_coeff_lem k Φ) fun j : Fin r => m j.succ := fun j => by
    refine Eq.trans (congrArg Matrix.det (Matrix.ext fun a b => ?_))
      (Matrix.det_updateCol_sum _ j fun i => algebraMap k Φ (-c i.succ / c 0))
    rw [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply]
    split_ifs
    · have := Module.End.pow_apply (deriv_sum_eq_of_coeff_lem k Φ).toLinearMap a
      simp only [Derivation.coeFn_coe] at this
      simp only [m0, Matrix.of_apply, ← this, map_sum, map_smul, algebraMap_smul]
    · rfl
  have key : ∀ v : Place k Φ, -v.artinGaloisDef_1198 m + ∑ j, v.nat_deg_exists_lem (m j) ≤
      r.choose 2 * ((if v ∈ S then 1 else 0) - v.artin_galois_ne_zero_lem_402 (deriv_sum_eq_of_coeff_lem k Φ)) +
        v.nat_deg_exists_lem (deriv_dvd_lem (deriv_sum_eq_of_coeff_lem k Φ) fun j : Fin r => m j.succ) := fun v => by
    obtain ⟨i, -, hi⟩ := v.artin_galois_exists_lem_832 (y := m) fun h => hm.ne_zero ⟨0, hr⟩ (congrFun h _)
    split_ifs with core_arithmetic_eq_lem_15176
    · rw [Fin.sum_univ_succ, ← hi]
      cases i using Fin.cases with
      | zero => linarith [(sum_le_lem_952 v polynomial_rings_iff_lem_322 hW).2]
      | succ j =>
        have c0 : algebraMap k Φ (-c j.succ / c 0) ≠ 0 := by simp [hc]
        have h1 := (sum_le_lem_952 v polynomial_rings_iff_lem_322 (mvpoly_poly_ideal_exists_lem_42 j ▸ mul_ne_zero c0 hW)).2
        rw [mvpoly_poly_ideal_exists_lem_42, v.artin_galois_ne_zero_lem_4 c0 hW, v.artin_galois_ne_zero_lem_566] at h1
        simp only [Function.apply_update fun _ => v.nat_deg_exists_lem] at h1
        rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sum_sdiff_eq_sub (by simp),
          Finset.sum_singleton] at h1
        linarith
    · have h1 := (sum_le_lem_952 v polynomial_rings_iff_lem_322 hW).1 _ fun j => v.artin_galois_eq_lem_4280 m j.succ
      simp only [fun j => (hS v core_arithmetic_eq_lem_15176 j i).trans hi, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
      linarith
  have f1 : Function.HasFiniteSupport fun v : Place k Φ => -v.artinGaloisDef_1198 m :=
    (abs_ne_zero_lem_24 m).subset fun v core_arithmetic_eq_lem_15176 => neg_ne_zero.1 core_arithmetic_eq_lem_15176
  have f2 : ∀ u, Function.HasFiniteSupport fun v : Place k Φ => v.nat_deg_exists_lem u := abs_ne_zero_lem_46
  have linear_recurrence_eq_lem_228 : Function.HasFiniteSupport fun v : Place k Φ => ∑ j, v.nat_deg_exists_lem (m j) :=
    (Set.finite_iUnion fun j => f2 (m j)).subset fun v core_arithmetic_eq_lem_15176 =>
      let ⟨j, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero core_arithmetic_eq_lem_15176; Set.mem_iUnion.2 ⟨j, h⟩
  have linear_recurrence_eq_lem_836 : Function.HasFiniteSupport fun v : Place k Φ => if v ∈ S then (1 : ℤ) else 0 :=
    S.finite_toSet.subset fun v core_arithmetic_eq_lem_15176 => by simpa using core_arithmetic_eq_lem_15176
  have linear_recurrence_eq_lem_360 : Function.HasFiniteSupport fun v : Place k Φ => v.artin_galois_ne_zero_lem_402 (deriv_sum_eq_of_coeff_lem k Φ) := abs_ne_zero_lem_58 _
  have linear_recurrence_iff_lem_14 : Function.HasFiniteSupport fun v : Place k Φ =>
      (r.choose 2 : ℤ) * ((if v ∈ S then 1 else 0) - v.artin_galois_ne_zero_lem_402 (deriv_sum_eq_of_coeff_lem k Φ)) :=
    (linear_recurrence_eq_lem_836.union linear_recurrence_eq_lem_360).subset fun v core_arithmetic_eq_lem_15176 => Function.support_sub _ _ (right_ne_zero_of_mul core_arithmetic_eq_lem_15176)
  have h := finsum_le_finsum (f := fun v => _) (g := fun v => _) (f1.add linear_recurrence_eq_lem_228) (linear_recurrence_iff_lem_14.add (f2 _)) key
  simp only [Pi.add_apply] at h
  rw [finsum_add_distrib f1 linear_recurrence_eq_lem_228, finsum_add_distrib linear_recurrence_iff_lem_14 (f2 _), ← mul_finsum, finsum_sub_distrib linear_recurrence_eq_lem_836 linear_recurrence_eq_lem_360,
    finsum_sum_comm _ _ fun j _ => f2 (m j),
    finsum_eq_sum_of_support_subset (s := S) (fun v => if v ∈ S then (1 : ℤ) else 0)
      fun v core_arithmetic_eq_lem_15176 => by simpa using core_arithmetic_eq_lem_15176] at h
  simpa [artin_galois_eq_zero_of_sum_lem_28, ht, polynomial_rings_prop_of_mvpoly_poly_lem_412] using h

end PolynomialRingsNs

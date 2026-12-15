import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

private theorem core_arithmetic_eq_lem_21674 (D : Derivation ℤ F F) {z : F} (hz : z ≠ 0) (m : ℤ) :
    D (z ^ m) = (m : F) * z ^ (m - 1) * D z := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast, D.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    rcases n with _ | n
    · simp
    · push_cast
      rw [add_sub_cancel_right, zpow_natCast]
      ring
  · rw [zpow_neg, zpow_natCast, D.leibniz_inv, D.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    rcases n with _ | n
    · simp
    · have he : -((n + 1 : ℕ) : ℤ) - 1 = -((n + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [he, zpow_neg, zpow_natCast, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring

private theorem core_arithmetic_eq_zero_lem_272 (hU : SumStruct102) (P : Place k F) {z : F} (hz : P.nat_deg_exists_lem z = 1) (i : ℤ) :
    P.mvpoly_poly_tot_deg_exists_lem z i 0 = 0 :=
  (hU k F P z 0 0 (i + 1) (i + 1) (fun _ => 0) hz (Or.inl rfl) le_rfl (by simp)).1 i
    (by omega)

private theorem coeff_eq_lem_498 (hO : ArtinGaloisStruct274) (hU : SumStruct102) (P : Place k F) {z : F}
    (hz : P.nat_deg_exists_lem z = 1) (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.sum_exists_lem_8 z f) (f : F)
    (i : ℤ) : P.mvpoly_poly_tot_deg_exists_lem z i f = (φ f).coeff i := by
  have h_supp_eq_hyp_44 : (Function.support fun i => P.mvpoly_poly_tot_deg_exists_lem z i f).IsPWO := by
    by_cases hf : f = 0
    · subst hf
      simp [core_arithmetic_eq_zero_lem_272 hU P hz]
    · refine Set.isPWO_iff_isWF.mpr (BddBelow.isWF ⟨P.nat_deg_exists_lem f, fun j hj => ?_⟩)
      by_contra hlt
      exact hj ((hO k F P z f hz hf).1 j (by omega))
  simp [hφ, Place.sum_exists_lem_8, h_supp_eq_hyp_44]

private theorem core_arithmetic_iff_lem_962 (hO : ArtinGaloisStruct274) (hU : SumStruct102) (P : Place k F) {z : F}
    (hz : P.nat_deg_exists_lem z = 1) (n : ℤ) (f : F) : P.suppSumProdDef n f ↔ ∀ i < n, P.mvpoly_poly_tot_deg_exists_lem z i f = 0 := by
  by_cases hf : f = 0
  · subst hf
    exact ⟨fun _ i _ => core_arithmetic_eq_zero_lem_272 hU P hz i, fun _ => Or.inl rfl⟩
  constructor
  · rintro (h | h) i hi
    · exact absurd h hf
    · exact (hO k F P z f hz hf).1 i (by omega)
  · intro h
    refine Or.inr (not_lt.mp fun hlt => (hO k F P z f hz hf).2 (h _ hlt))

private theorem matrix_linear_le_lem_176 (hM : ArtinGaloisStruct316) (P : Place k F) {n m : ℤ} {x y : F} (hx : P.suppSumProdDef n x)
    (hy : P.suppSumProdDef m y) : P.suppSumProdDef (n + m) (x * y) := by
  rcases hx with rfl | hx
  · exact Or.inl (zero_mul y)
  rcases hy with rfl | hy
  · exact Or.inl (mul_zero x)
  by_cases hx0 : x = 0
  · exact Or.inl (by simp [hx0])
  by_cases hy0 : y = 0
  · exact Or.inl (by simp [hy0])
  exact Or.inr (by rw [hM k F P x y hx0 hy0]; omega)

omit [MatrixLinearNs232 k F] in
private theorem sum_mem_lem_1812 (P : Place k F) {n m : ℤ} {x : F} (h : P.suppSumProdDef m x) (hnm : n ≤ m) :
    P.suppSumProdDef n x := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (le_trans hnm h)

theorem core_arithmetic_eq_lem_7192 : IsArtinGaloisEqPred658 := by
  intro hB hO hU hH _ _ hM hA _ hR _ k F _ _ _ _ P z a b hz hab
  obtain ⟨φ, hφ, h_step_hyp_53272⟩ := hH k F P z hz
  have h_step_hyp_21172 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at h_step_hyp_53272
    exact HahnSeries.single_ne_zero one_ne_zero h_step_hyp_53272.symm
  have hc : ∀ f i, P.mvpoly_poly_tot_deg_exists_lem z i f = (φ f).coeff i := coeff_eq_lem_498 hO hU P hz φ hφ
  have deriv_coeff_nat_deg_le_lem_6 : ∀ m : ℤ, φ (z ^ m) = HahnSeries.single m 1 := fun m => by
    rw [map_zpow₀, h_step_hyp_53272, ← RatFunc.single_zpow]
  have hφc : ∀ (r : k) (x : F) (j : ℤ),
      (φ (algebraMap k F r * x)).coeff j = r * (φ x).coeff j := fun r x j => by
    rw [map_mul, AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      HahnSeries.coeff_single_mul, sub_zero]
  have h_step_hyp_63004 : ∀ m : ℤ, P.suppSumProdDef m (z ^ m) := fun m => by
    rw [core_arithmetic_iff_lem_962 hO hU P hz]
    intro i hi
    rw [hc, deriv_coeff_nat_deg_le_lem_6, HahnSeries.coeff_single_of_ne (by omega)]
  obtain ⟨c, hcb⟩ := hB k F P a b hab
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ f, P.suppSumProdDef 0 f → P.suppSumProdDef (-max c 0) (a f) := fun f hf =>
    sum_mem_lem_1812 P (hcb f hf) (by omega)
  have h_eventually_hyp_194 : P.suppSumProdDef (-max c 0) (a z) := supp_coeff_le_of_mvpoly_poly_lem_80 z (Or.inr (by omega))
  have key : ∀ (f : F) (i : ℤ), P.mvpoly_poly_tot_deg_exists_lem z i (a f) = b (P.mvpoly_poly_tot_deg_exists_lem z i f) +
      ∑ j ∈ Finset.Icc (P.nat_deg_exists_lem (a z)) (i + 1 - P.nat_deg_exists_lem f),
        P.mvpoly_poly_tot_deg_exists_lem z j (a z) * ((i - j + 1 : ℤ) : k) * P.mvpoly_poly_tot_deg_exists_lem z (i - j + 1) f := by
    intro f i
    by_cases hf : f = 0
    · subst hf
      simp only [map_zero, core_arithmetic_eq_zero_lem_272 hU P hz, mul_zero, Finset.sum_const_zero, add_zero]
    set L := P.nat_deg_exists_lem (a z) with hL
    set M := P.nat_deg_exists_lem f with h_step_hyp_22732
    obtain ⟨N, hN⟩ : ∃ N : ℕ, |i| + |L| + max c 0 + |M| + 2 ≤ N :=
      ⟨(|i| + |L| + max c 0 + |M| + 2).toNat, Int.self_le_toNat _⟩
    have := le_abs_self i; have := neg_abs_le i; have := le_abs_self L; have := neg_abs_le L
    have := le_abs_self M; have := neg_abs_le M; have := le_max_right c 0
    set T := ∑ m ∈ Finset.Ico M (N : ℤ), algebraMap k F (P.mvpoly_poly_tot_deg_exists_lem z m f) * z ^ m with hT
    have h_step_hyp_44198 : ∀ i', (φ T).coeff i' = if i' ∈ Finset.Ico M (N : ℤ) then P.mvpoly_poly_tot_deg_exists_lem z i' f else 0 := by
      intro i'
      rw [hT, map_sum, HahnSeries.coeff_sum]
      simp_rw [hφc, deriv_coeff_nat_deg_le_lem_6, HahnSeries.coeff_single, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
    have h_le_hyp_10906 : P.suppSumProdDef N (f - T) := by
      rw [core_arithmetic_iff_lem_962 hO hU P hz]
      intro i' hi'
      rw [hc, map_sub, HahnSeries.coeff_sub, h_step_hyp_44198, ← hc]
      split_ifs with hm
      · ring
      · rw [Finset.mem_Ico] at hm
        rw [(hO k F P z f hz hf).1 i' (by omega), sub_zero]
    set g := (f - T) * z ^ (-(N : ℤ)) with hg
    have hg0 : P.suppSumProdDef 0 g := by
      have h := matrix_linear_le_lem_176 hM P h_le_hyp_10906 (h_step_hyp_63004 (-(N : ℤ)))
      rwa [add_neg_cancel] at h
    have h_le_hyp_1140 : f - T = z ^ (N : ℤ) * g := by
      rw [hg, mul_comm, mul_assoc, ← zpow_add₀ h_step_hyp_21172]
      simp
    have h_mem_hyp_1580 : P.suppSumProdDef (N - 1 - max c 0) (a (f - T)) := by
      rw [h_le_hyp_1140, Derivation.leibniz, smul_eq_mul, smul_eq_mul, core_arithmetic_eq_lem_21674 a h_step_hyp_21172]
      refine hA k F P _ _ _ (sum_mem_lem_1812 P (matrix_linear_le_lem_176 hM P (h_step_hyp_63004 N) (supp_coeff_le_of_mvpoly_poly_lem_80 g hg0)) (by omega)) ?_
      have hNF : P.suppSumProdDef 0 ((N : ℤ) : F) := (hR k F P _).1 (intCast_mem _ _)
      have h3 := matrix_linear_le_lem_176 hM P (matrix_linear_le_lem_176 hM P (matrix_linear_le_lem_176 hM P hg0 hNF) (h_step_hyp_63004 ((N : ℤ) - 1))) h_eventually_hyp_194
      exact sum_mem_lem_1812 P (by simpa only [mul_assoc] using h3) (by omega)
    have witt_subspace_eq_zero_lem_174 : (φ (a (f - T))).coeff i = 0 := by
      rw [← hc]
      exact (core_arithmetic_iff_lem_962 hO hU P hz _ _).1 h_mem_hyp_1580 i (by omega)
    have h_abs_hyp_36 : ∀ m : ℤ, (φ (a (algebraMap k F (P.mvpoly_poly_tot_deg_exists_lem z m f) * z ^ m))).coeff i =
        P.mvpoly_poly_tot_deg_exists_lem z m f * (m : k) * P.mvpoly_poly_tot_deg_exists_lem z (i - m + 1) (a z) +
          (if i = m then b (P.mvpoly_poly_tot_deg_exists_lem z m f) else 0) := by
      intro m
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, core_arithmetic_eq_lem_21674 a h_step_hyp_21172, hab,
        ← map_intCast (algebraMap k F) m]
      rw [show algebraMap k F (P.mvpoly_poly_tot_deg_exists_lem z m f) * (algebraMap k F (m : k) * z ^ (m - 1) * a z) =
          algebraMap k F (P.mvpoly_poly_tot_deg_exists_lem z m f * m) * (z ^ (m - 1) * a z) by rw [map_mul]; ring,
        mul_comm (z ^ m), map_add, HahnSeries.coeff_add, hφc, hφc, map_mul, deriv_coeff_nat_deg_le_lem_6, deriv_coeff_nat_deg_le_lem_6,
        HahnSeries.coeff_single_mul, HahnSeries.coeff_single, one_mul,
        show i - (m - 1) = i - m + 1 by ring, ← hc, mul_ite, mul_one, mul_zero]
      split_ifs <;> rfl
    have hsplit : a f = a T + a (f - T) := by rw [← map_add, add_sub_cancel]
    rw [hc, hsplit, map_add, HahnSeries.coeff_add, witt_subspace_eq_zero_lem_174, add_zero, hT, map_sum, map_sum,
      HahnSeries.coeff_sum]
    simp_rw [h_abs_hyp_36]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, add_comm]
    congr 1
    · split_ifs with core_arithmetic_eq_of_has_deriv_lem
      · rfl
      · rw [Finset.mem_Ico] at core_arithmetic_eq_of_has_deriv_lem
        rw [(hO k F P z f hz hf).1 i (by omega), map_zero]
    · symm
      rw [Finset.sum_nbij' (fun j => i - j + 1) (fun m => i - m + 1)
        (t := Finset.Icc M (i + 1 - L)) (g := fun m => P.mvpoly_poly_tot_deg_exists_lem z m f * (m : k) *
          P.mvpoly_poly_tot_deg_exists_lem z (i - m + 1) (a z))]
      · refine Finset.sum_subset (fun m hm => ?_) (fun m hm hn => ?_)
        · simp only [Finset.mem_Icc, Finset.mem_Ico] at hm ⊢
          omega
        · simp only [Finset.mem_Icc, Finset.mem_Ico, not_and, not_le] at hm hn
          rw [(core_arithmetic_iff_lem_962 hO hU P hz L (a z)).1 (Or.inr le_rfl) _ (by omega), mul_zero]
      · intro j hj
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm ⊢
        omega
      · intro j _
        ring
      · intro m _
        ring
      · intro j _
        simp only [show i - (i - j + 1) + 1 = j by ring]
        ring
  refine ⟨⟨fun h => h z ((hR k F P z).2 (Or.inr (by omega))), fun h_mem_hyp_2100 f hf => ?_⟩, key⟩
  have core_arithmetic_eq_zero_lem_46 := (hR k F P f).1 hf
  have ha0 := (hR k F P (a z)).1 h_mem_hyp_2100
  rw [hR, core_arithmetic_iff_lem_962 hO hU P hz]
  intro i hi
  rw [key, (core_arithmetic_iff_lem_962 hO hU P hz 0 f).1 core_arithmetic_eq_zero_lem_46 i hi, map_zero, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j < 0
  · rw [(core_arithmetic_iff_lem_962 hO hU P hz 0 _).1 ha0 j hj]
    ring
  by_cases hij : i - j + 1 = 0
  · rw [hij]
    simp
  · rw [(core_arithmetic_iff_lem_962 hO hU P hz 0 f).1 core_arithmetic_eq_zero_lem_46 (i - j + 1) (by omega)]
    ring

end Arithmetic2.CoreArithmeticNs3662

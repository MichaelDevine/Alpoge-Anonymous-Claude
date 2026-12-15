import Proofs.ArtinGalois.CoreArithmeticNs3662ArtinGalois748

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

set_option linter.unusedSectionVars false

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (P : Place k F)

namespace Place

theorem matrix_linear_le_lem_2294 (n : ℤ) : P.suppSumProdDef n 0 := Or.inl rfl

theorem sum_mem_lem_1812 {n m : ℤ} {a : F} (h : n ≤ m) (ha : P.suppSumProdDef m a) : P.suppSumProdDef n a :=
  ha.imp_right fun h' => le_trans h h'

theorem matrix_linear_iff_lem_570 {n : ℤ} {a : F} (ha : a ≠ 0) : P.suppSumProdDef n a ↔ n ≤ P.nat_deg_exists_lem a :=
  ⟨fun h => h.resolve_left ha, Or.inr⟩

theorem artin_galois_eq_zero_lem_10 (hM : ArtinGaloisStruct316) : P.nat_deg_exists_lem (1 : F) = 0 := by
  have h := hM k F P 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

theorem artin_galois_eq_lem_9850 (hM : ArtinGaloisStruct316) {a : F} (ha : a ≠ 0) : P.nat_deg_exists_lem a⁻¹ = -P.nat_deg_exists_lem a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, P.artin_galois_eq_zero_lem_10 hM] at h
  omega

theorem sum_prod_ne_zero_lem_10 (hM : ArtinGaloisStruct316) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    P.nat_deg_exists_lem (a / b) = P.nat_deg_exists_lem a - P.nat_deg_exists_lem b := by
  rw [div_eq_mul_inv, hM k F P a b⁻¹ ha (inv_ne_zero hb), P.artin_galois_eq_lem_9850 hM hb]
  ring

theorem artin_galois_eq_lem_18 (hM : ArtinGaloisStruct316) {a : F} (ha : a ≠ 0) (n : ℕ) : P.nat_deg_exists_lem (a ^ n) = n * P.nat_deg_exists_lem a := by
  induction n with
  | zero => simp [P.artin_galois_eq_zero_lem_10 hM]
  | succ n ih =>
    rw [pow_succ, hM k F P _ _ (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem artin_galois_eq_zero_lem_668 (hM : ArtinGaloisStruct316) {a : F} (ha : a ≠ 0) (n : ℤ) : P.nat_deg_exists_lem (a ^ n) = n * P.nat_deg_exists_lem a := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, P.artin_galois_eq_lem_18 hM ha]
  · rw [zpow_neg, zpow_natCast, P.artin_galois_eq_lem_9850 hM (pow_ne_zero m ha), P.artin_galois_eq_lem_18 hM ha]
    ring

theorem matrix_linear_eq_zero_lem_22 (hM : ArtinGaloisStruct316) : P.nat_deg_exists_lem (-1 : F) = 0 := by
  have h := hM k F P (-1) (-1) (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
  rw [neg_one_mul, neg_neg, P.artin_galois_eq_zero_lem_10 hM] at h
  omega

theorem artin_galois_eq_lem_102 (hM : ArtinGaloisStruct316) (a : F) : P.nat_deg_exists_lem (-a) = P.nat_deg_exists_lem a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [← neg_one_mul, hM k F P _ _ (neg_ne_zero.mpr one_ne_zero) ha, P.matrix_linear_eq_zero_lem_22 hM, zero_add]

theorem matrix_linear_eq_lem_9004 (hM : ArtinGaloisStruct316) {n : ℤ} {a : F} (ha : P.suppSumProdDef n a) : P.suppSumProdDef n (-a) := by
  rcases ha with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (by rwa [P.artin_galois_eq_lem_102 hM])

theorem matrix_linear_eq_lem_4472 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) {n : ℤ} {a b : F} (ha : P.suppSumProdDef n a) (hb : P.suppSumProdDef n b) :
    P.suppSumProdDef n (a - b) := by
  rw [sub_eq_add_neg]
  exact hA k F P n a _ ha (P.matrix_linear_eq_lem_9004 hM hb)

theorem matrix_linear_le_lem_176 (hM : ArtinGaloisStruct316) {n m : ℤ} {a b : F} (ha : P.suppSumProdDef n a) (hb : P.suppSumProdDef m b) :
    P.suppSumProdDef (n + m) (a * b) := by
  rcases ha with h | h
  · exact Or.inl (by simp [h])
  rcases hb with h' | h'
  · exact Or.inl (by simp [h'])
  by_cases ha0 : a = 0
  · exact Or.inl (by simp [ha0])
  by_cases polynomial_rings_eq_lem_496 : b = 0
  · exact Or.inl (by simp [polynomial_rings_eq_lem_496])
  exact Or.inr (by rw [hM k F P a b ha0 polynomial_rings_eq_lem_496]; omega)

theorem matrix_linear_eq_lem_1704 (hM : ArtinGaloisStruct316) (hC : ArtinGaloisStruct412) {c : k} (hc : c ≠ 0) (a : F) :
    P.nat_deg_exists_lem (algebraMap k F c * a) = P.nat_deg_exists_lem a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [hM k F P _ _ ((map_ne_zero _).mpr hc) ha, hC k F P c hc, zero_add]

theorem artin_galois_eq_lem_1500 (hC : ArtinGaloisStruct412) (c : k) : P.suppSumProdDef 0 (algebraMap k F c) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  · exact Or.inr (by rw [hC k F P c hc])

theorem sum_mem_lem_1008 (hA : ArtinGaloisStruct216) {ι : Type} (s : Finset ι) (n : ℤ) (f : ι → F)
    (h : ∀ i ∈ s, P.suppSumProdDef n (f i)) : P.suppSumProdDef n (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact hA k F P n _ _ (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem abs_eq_zero_lem_240 (hC : ArtinGaloisStruct412) {c : k} (h : P.suppSumProdDef 1 (algebraMap k F c)) : c = 0 := by
  by_contra hc
  rcases h with h | h
  · exact hc ((map_eq_zero_iff _ (algebraMap k F).injective).mp h)
  · rw [hC k F P c hc] at h
    omega

theorem matrix_linear_exists_lem_1188 (hP : ArtinGaloisStruct334) : P.nat_deg_exists_lem P.polynomial_rings_exists_lem_18 = 1 := by
  have h : ∃ z : F, P.nat_deg_exists_lem z = 1 := hP k F P
  unfold polynomial_rings_exists_lem_18
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem matrix_linear_ne_zero_lem_230 (hP : ArtinGaloisStruct334) : P.polynomial_rings_exists_lem_18 ≠ 0 := by
  intro h
  have := P.matrix_linear_exists_lem_1188 hP
  rw [h] at this
  unfold nat_deg_exists_lem at this
  simp only [ZeroMemClass.zero_mem, if_true] at this
  unfold IsIdealAbsExistsPred6 at this
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs] at this
  simp at this

theorem matrix_linear_prop_lem_254 (hV : ArtinGaloisStruct298) {a : F} (ha : P.suppSumProdDef 0 a) :
    P.suppSumProdDef 1 (a - algebraMap k F (P.val a)) := hV k F P a ha

theorem matrix_linear_eq_lem_226 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (hV : ArtinGaloisStruct298) {a : F} {c : k}
    (h : P.suppSumProdDef 1 (a - algebraMap k F c)) : P.val a = c := by
  have ha : P.suppSumProdDef 0 a := by
    have h2 : a = (a - algebraMap k F c) + algebraMap k F c := by ring
    rw [h2]
    exact hA k F P 0 _ _ (P.sum_mem_lem_1812 (by norm_num) h) (P.artin_galois_eq_lem_1500 hC c)
  have h1 := P.matrix_linear_prop_lem_254 hV ha
  have h3 := P.matrix_linear_eq_lem_4472 hM hA h h1
  have h4 : a - algebraMap k F c - (a - algebraMap k F (P.val a)) =
      algebraMap k F (P.val a - c) := by rw [map_sub]; ring
  rw [h4] at h3
  exact sub_eq_zero.mp (P.abs_eq_zero_lem_240 hC h3)

theorem val_iff_lem_102 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (hV : ArtinGaloisStruct298) (c : k) :
    P.val (algebraMap k F c) = c :=
  P.matrix_linear_eq_lem_226 hM hA hC hV (Or.inl (sub_self _))

theorem artin_galois_mem_lem_22 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (hV : ArtinGaloisStruct298) {a b : F}
    (ha : P.suppSumProdDef 0 a) (hb : P.suppSumProdDef 0 b) : P.val (a + b) = P.val a + P.val b := by
  apply P.matrix_linear_eq_lem_226 hM hA hC hV
  have h : a + b - algebraMap k F (P.val a + P.val b) =
      (a - algebraMap k F (P.val a)) + (b - algebraMap k F (P.val b)) := by rw [map_add]; ring
  rw [h]
  exact hA k F P 1 _ _ (P.matrix_linear_prop_lem_254 hV ha) (P.matrix_linear_prop_lem_254 hV hb)

theorem artin_galois_mem_lem_24 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (hV : ArtinGaloisStruct298) {a b : F}
    (ha : P.suppSumProdDef 0 a) (hb : P.suppSumProdDef 0 b) : P.val (a * b) = P.val a * P.val b := by
  apply P.matrix_linear_eq_lem_226 hM hA hC hV
  have h : a * b - algebraMap k F (P.val a * P.val b) =
      (a - algebraMap k F (P.val a)) * b + algebraMap k F (P.val a) * (b - algebraMap k F (P.val b)) := by
    rw [map_mul]; ring
  rw [h]
  refine hA k F P 1 _ _ ?_ ?_
  · simpa using P.matrix_linear_le_lem_176 hM (P.matrix_linear_prop_lem_254 hV ha) hb
  · simpa using P.matrix_linear_le_lem_176 hM (P.artin_galois_eq_lem_1500 hC (P.val a)) (P.matrix_linear_prop_lem_254 hV hb)

end Place

theorem SchemesCurvesNs8.witt_subspace_le_lem_1044 (D E : SchemesCurvesNs8 k F) : (D + E).deg_ne_lem = D.deg_ne_lem + E.deg_ne_lem := by
  unfold SchemesCurvesNs8.deg_ne_lem
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem SchemesCurvesNs8.matrix_linear_eq_lem_5160 (D : SchemesCurvesNs8 k F) : (-D).deg_ne_lem = -D.deg_ne_lem := by
  unfold SchemesCurvesNs8.deg_ne_lem
  rw [Finsupp.sum_neg_index (fun _ => rfl)]
  simp [Finsupp.sum]

theorem SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258 (D E : SchemesCurvesNs8 k F) : (D - E).deg_ne_lem = D.deg_ne_lem - E.deg_ne_lem := by
  rw [sub_eq_add_neg, SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_eq_lem_5160, sub_eq_add_neg]

theorem SchemesCurvesNs8.matrix_linear_le_lem_708 (n : ℤ) (D : SchemesCurvesNs8 k F) : (n • D).deg_ne_lem = n * D.deg_ne_lem := by
  unfold SchemesCurvesNs8.deg_ne_lem
  rw [Finsupp.sum_smul_index (fun _ => rfl)]
  simp [Finsupp.sum, Finset.mul_sum]

theorem artin_galois_le_lem_3462 (hI : ArtinGaloisStruct230) {D E : SchemesCurvesNs8 k F} (h : D ≤ E) : matrixDef_200 k D ≤ matrixDef_200 k E := by
  intro f hf
  rw [hI k F] at hf ⊢
  intro P
  exact P.sum_mem_lem_1812 (by have := h P; omega) (hf P)

theorem matrix_linear_mem_lem_2804 (hI : ArtinGaloisStruct230) (hC : ArtinGaloisStruct412) (c : k) : algebraMap k F c ∈ matrixDef_200 k 0 := by
  rw [hI k F]
  intro P
  simpa using P.artin_galois_eq_lem_1500 hC c


theorem Place.matrix_linear_eq_lem_12806 {P Q : Place k F} (h : P.R = Q.R) : P = Q := by
  obtain ⟨R, h1, h2⟩ := P
  obtain ⟨R', h_eq_hyp_8490, h2'⟩ := Q
  simp only at h
  subst h
  rfl

theorem SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 (φ : Place k F → ℤ) (h : (Function.support φ).Finite) (P : Place k F) :
    SchemesCurvesNs8.wittCoeffWittDef φ P = φ P := by
  unfold SchemesCurvesNs8.wittCoeffWittDef
  rw [dif_pos h]
  rfl

theorem supp_eq_lem (IsConvexMeasureExistsPred82 : AbsStruct76) {f : F} (hf : f ≠ 0) (P : Place k F) : core_arithmetic_eq_lem_300 k f P = P.nat_deg_exists_lem f :=
  SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ (IsConvexMeasureExistsPred82 k F f hf) P

end Arithmetic2.CoreArithmeticNs3662

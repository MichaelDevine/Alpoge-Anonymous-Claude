import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

namespace CoreArithmeticLaurentNs

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private noncomputable def sum_eq_lem_2318 {ι : Type} (z : F) (s : Finset ι) (e : ι → ℤ) (d : ι → k) : F :=
  ∑ j ∈ s, algebraMap k F (d j) * z ^ e j

private noncomputable def coreArithmeticDef_828 {ι : Type} (s : Finset ι) (e : ι → ℤ) (d : ι → k) :
    LaurentSeries k :=
  ∑ j ∈ s, HahnSeries.single (e j) (d j)

private def PolynomialRingsNs1352 (n : ℤ) (x : LaurentSeries k) : Prop := ∀ i < n, x.coeff i = 0

section Laurent

private lemma coeff_sum_mem_lem_92 {ι : Type} (s : Finset ι) (e : ι → ℤ) (d : ι → k) (i : ℤ) :
    (coreArithmeticDef_828 s e d).coeff i = ∑ j ∈ s with e j = i, d j := by
  rw [coreArithmeticDef_828, HahnSeries.coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [HahnSeries.coeff_single]
  by_cases h : e j = i
  · simp [h]
  · simp [h, Ne.symm h]

private lemma core_arithmetic_prop_lem_740 {ι : Type} {s : Finset ι} {e : ι → ℤ} (d : ι → k) {m : ℤ}
    (h : ∀ j ∈ s, m ≤ e j) : PolynomialRingsNs1352 m (coreArithmeticDef_828 s e d) := by
  intro i hi
  rw [coeff_sum_mem_lem_92]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_filter] at hj
  have := h j hj.1
  omega

private lemma core_arithmetic_prop_lem_1090 {m n : ℤ} {x : LaurentSeries k} (hmn : m ≤ n) (h : PolynomialRingsNs1352 n x) :
    PolynomialRingsNs1352 m x := fun i hi => h i (lt_of_lt_of_le hi hmn)

private lemma core_arithmetic_prop_lem_3414 {n : ℤ} {x y : LaurentSeries k} (hx : PolynomialRingsNs1352 n x)
    (hy : PolynomialRingsNs1352 n y) : PolynomialRingsNs1352 n (x + y) := fun i hi => by
  rw [HahnSeries.coeff_add, hx i hi, hy i hi, add_zero]

private lemma core_arithmetic_prop_lem_3342 {n : ℤ} {x y : LaurentSeries k} (hx : PolynomialRingsNs1352 n x)
    (hy : PolynomialRingsNs1352 n y) : PolynomialRingsNs1352 n (x - y) := fun i hi => by
  rw [HahnSeries.coeff_sub, hx i hi, hy i hi, sub_zero]

private lemma core_arithmetic_prop_lem_2544 {m n : ℤ} {x y : LaurentSeries k} (hx : PolynomialRingsNs1352 m x)
    (hy : PolynomialRingsNs1352 n y) : PolynomialRingsNs1352 (m + n) (x * y) := by
  intro i hi
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  obtain ⟨hp1, hp2, hp3⟩ := hp
  rw [HahnSeries.mem_support] at hp1 hp2
  have h1 : m ≤ p.1 := not_lt.1 fun h => hp1 (hx _ h)
  have h2 : n ≤ p.2 := not_lt.1 fun h => hp2 (hy _ h)
  omega

private lemma core_arithmetic_eq_lem_6288 {x y : LaurentSeries k} (h : ∀ N, PolynomialRingsNs1352 N (x - y)) : x = y := by
  ext i
  have := h (i + 1) i (lt_add_one i)
  rwa [HahnSeries.coeff_sub, sub_eq_zero] at this

private lemma core_arithmetic_eq_lem_23068 {ι κ : Type} (s : Finset ι) (t : Finset κ) (e : ι → ℤ) (e' : κ → ℤ)
    (d : ι → k) (d' : κ → k) :
    coreArithmeticDef_828 s e d * coreArithmeticDef_828 t e' d' =
      coreArithmeticDef_828 (s ×ˢ t) (fun p => e p.1 + e' p.2) (fun p => d p.1 * d' p.2) := by
  simp only [coreArithmeticDef_828, Finset.sum_mul_sum, Finset.sum_product, HahnSeries.single_mul_single]

private lemma core_arithmetic_eq_lem_17242 {ι κ : Type} (s : Finset ι) (t : Finset κ) (e : ι → ℤ) (e' : κ → ℤ)
    (d : ι → k) (d' : κ → k) :
    coreArithmeticDef_828 s e d + coreArithmeticDef_828 t e' d' =
      coreArithmeticDef_828 (s.disjSum t) (Sum.elim e e') (Sum.elim d d') := by
  simp only [coreArithmeticDef_828, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]

end Laurent

variable (P : Place k F)

section WittSubspaceNs1140

private lemma artin_galois_eq_zero_lem_4 : P.nat_deg_exists_lem 0 = 0 := by
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ :=
    Set.eq_univ_of_forall fun _ => ⟨P.R.zero_mem, Ideal.zero_mem _⟩
  have h0 : P.IsIdealAbsExistsPred6 0 = 0 := by
    unfold Place.IsIdealAbsExistsPred6
    rw [hs, csSup_of_not_bddAbove not_bddAbove_univ, csSup_empty]
    rfl
  simp [Place.nat_deg_exists_lem, h0]

private lemma core_arithmetic_ne_zero_lem_578 {z : F} (hz : P.nat_deg_exists_lem z = 1) : z ≠ 0 := by
  rintro rfl
  rw [artin_galois_eq_zero_lem_4] at hz
  exact zero_ne_one hz

private lemma sum_mem_lem_1812 {m n : ℤ} {a : F} (hmn : m ≤ n) (h : P.suppSumProdDef n a) : P.suppSumProdDef m a := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (le_trans hmn h)

variable [MatrixLinearNs232 k F]

private lemma artin_galois_eq_zero_lem_10 (hC : ArtinGaloisStruct412) : P.nat_deg_exists_lem 1 = 0 := by
  simpa using hC k F P 1 one_ne_zero

private lemma artin_galois_eq_zero_lem_668 (hM : ArtinGaloisStruct316) (hC : ArtinGaloisStruct412) {z : F} (hz : P.nat_deg_exists_lem z = 1) (n : ℤ) :
    P.nat_deg_exists_lem (z ^ n) = n := by
  have h_step_hyp_21172 := core_arithmetic_ne_zero_lem_578 P hz
  have log_height_abs_le_lem : ∀ m : ℕ, P.nat_deg_exists_lem (z ^ m) = m := by
    intro m
    induction m with
    | zero => simpa using artin_galois_eq_zero_lem_10 P hC
    | succ m ih =>
      rw [pow_succ, hM k F P _ _ (pow_ne_zero _ h_step_hyp_21172) h_step_hyp_21172, ih, hz]
      push_cast
      ring
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using log_height_abs_le_lem m
  · have h1 : z ^ (-(m : ℤ)) * z ^ m = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ h_step_hyp_21172)]
    have h2 := hM k F P (z ^ (-(m : ℤ))) (z ^ m) (zpow_ne_zero _ h_step_hyp_21172) (pow_ne_zero _ h_step_hyp_21172)
    rw [h1, artin_galois_eq_zero_lem_10 P hC, log_height_abs_le_lem] at h2
    omega

private lemma matrix_linear_le_lem_176 (hM : ArtinGaloisStruct316) {m n : ℤ} {a b : F} (ha : P.suppSumProdDef m a) (hb : P.suppSumProdDef n b) :
    P.suppSumProdDef (m + n) (a * b) := by
  by_cases a0 : a = 0
  · exact Or.inl (by simp [a0])
  by_cases matrix_linear_eq_lem_4104 : b = 0
  · exact Or.inl (by simp [matrix_linear_eq_lem_4104])
  right
  rw [hM k F P a b a0 matrix_linear_eq_lem_4104]
  have h1 := ha.resolve_left a0
  have h2 := hb.resolve_left matrix_linear_eq_lem_4104
  omega

private lemma core_arithmetic_eq_zero_lem_1050 (hC : ArtinGaloisStruct412) (c : k) : P.suppSumProdDef 0 (algebraMap k F c) := by
  by_cases c0 : c = 0
  · exact Or.inl (by simp [c0])
  · exact Or.inr (hC k F P c c0).ge

private lemma polynomial_rings_eq_lem_7276 (hM : ArtinGaloisStruct316) (hC : ArtinGaloisStruct412) {z : F} (hz : P.nat_deg_exists_lem z = 1) (n : ℤ) :
    P.suppSumProdDef n (z ^ n) := by
  exact Or.inr (artin_galois_eq_zero_lem_668 P hM hC hz n).ge

private lemma sum_mem_lem_1008 (hA : ArtinGaloisStruct216) {ι : Type} {n : ℤ} (s : Finset ι) (x : ι → F)
    (h : ∀ j ∈ s, P.suppSumProdDef n (x j)) : P.suppSumProdDef n (∑ j ∈ s, x j) := by
  exact Finset.sum_induction x (P.suppSumProdDef n) (fun a b ha hb => hA k F P n a b ha hb) (Or.inl rfl) h

private lemma core_arithmetic_prop_lem_2920 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) {z : F} (hz : P.nat_deg_exists_lem z = 1)
    {ι : Type} {s : Finset ι} {e : ι → ℤ} (d : ι → k) {m : ℤ} (h : ∀ j ∈ s, m ≤ e j) :
    P.suppSumProdDef m (sum_eq_lem_2318 z s e d) := by
  refine sum_mem_lem_1008 P hA s _ fun j hj => ?_
  have := matrix_linear_le_lem_176 P hM (core_arithmetic_eq_zero_lem_1050 P hC (d j)) (polynomial_rings_eq_lem_7276 P hM hC hz (e j))
  rw [zero_add] at this
  exact sum_mem_lem_1812 P (h j hj) this

private lemma core_arithmetic_exists_lem_1026 (hM : ArtinGaloisStruct316) (hC : ArtinGaloisStruct412) {z : F} (hz : P.nat_deg_exists_lem z = 1) {N : ℤ}
    {a : F} (ha : P.suppSumProdDef N a) : ∃ g, P.suppSumProdDef 0 g ∧ a = z ^ N * g := by
  have h_step_hyp_21172 := core_arithmetic_ne_zero_lem_578 P hz
  refine ⟨z ^ (-N) * a, ?_, ?_⟩
  · have := matrix_linear_le_lem_176 P hM (polynomial_rings_eq_lem_7276 P hM hC hz (-N)) ha
    rwa [neg_add_cancel] at this
  · rw [← mul_assoc, ← zpow_add₀ h_step_hyp_21172, add_neg_cancel, zpow_zero, one_mul]

end WittSubspaceNs1140

private lemma core_arithmetic_eq_lem_1598 {z : F} (hz : z ≠ 0) {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (e : ι → ℤ) (e' : κ → ℤ) (d : ι → k) (d' : κ → k) :
    sum_eq_lem_2318 z s e d * sum_eq_lem_2318 z t e' d' =
      sum_eq_lem_2318 z (s ×ˢ t) (fun p => e p.1 + e' p.2) (fun p => d p.1 * d' p.2) := by
  simp only [sum_eq_lem_2318, Finset.sum_mul_sum, Finset.sum_product, map_mul, zpow_add₀ hz]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

private lemma core_arithmetic_eq_lem_9164 (z : F) {ι κ : Type} (s : Finset ι) (t : Finset κ) (e : ι → ℤ) (e' : κ → ℤ)
    (d : ι → k) (d' : κ → k) :
    sum_eq_lem_2318 z s e d + sum_eq_lem_2318 z t e' d' =
      sum_eq_lem_2318 z (s.disjSum t) (Sum.elim e e') (Sum.elim d d') := by
  simp only [sum_eq_lem_2318, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]

private lemma coeff_eq_of_mvpoly_poly_lem_2 (z f : F) (i : ℤ) : (P.sum_exists_lem_8 z f).coeff i = P.mvpoly_poly_tot_deg_exists_lem z i f := by
  have h : (Function.support fun i => P.mvpoly_poly_tot_deg_exists_lem z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.nat_deg_exists_lem f, fun i hi => ?_⟩).isPWO
    by_contra hlt
    exact hi (by simp [Place.mvpoly_poly_tot_deg_exists_lem, not_le.1 hlt])
  unfold Place.sum_exists_lem_8
  simp only [h, ↓reduceDIte]

private lemma sum_lt_lem_78 (z f : F) : PolynomialRingsNs1352 (P.nat_deg_exists_lem f) (P.sum_exists_lem_8 z f) := by
  intro i hi
  rw [coeff_eq_of_mvpoly_poly_lem_2]
  simp [Place.mvpoly_poly_tot_deg_exists_lem, hi]

variable [MatrixLinearNs232 k F]

private lemma sum_mem_lem_1584 (hU : SumStruct102) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) {z : F}
    (hz : P.nat_deg_exists_lem z = 1) {ι : Type} {s : Finset ι} {e : ι → ℤ} {d : ι → k} {f : F} {N : ℤ}
    (h : P.suppSumProdDef N (f - sum_eq_lem_2318 z s e d)) (i : ℤ) (hi : i < N) :
    P.mvpoly_poly_tot_deg_exists_lem z i f = ∑ j ∈ s with e j = i, d j := by
  obtain ⟨m0, hm0⟩ := (s.image e).bddBelow
  have h_ne_zero_hyp_2012 : ∀ j ∈ s, m0 ≤ e j := fun j hj =>
    hm0 (Finset.mem_coe.2 (Finset.mem_image_of_mem e hj))
  obtain ⟨c, hc⟩ : ∃ c : ℤ → k, ∀ i, c i = ∑ j ∈ s with e j = i, d j := ⟨_, fun _ => rfl⟩
  have hsplit : sum_eq_lem_2318 z s e d = (∑ i ∈ Finset.Ico (min N m0) N, algebraMap k F (c i) * z ^ i) +
      ∑ j ∈ s with ¬ e j < N, algebraMap k F (d j) * z ^ e j := by
    rw [sum_eq_lem_2318, ← Finset.sum_filter_add_sum_filter_not s (fun j => e j < N)]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (s := s.filter (fun j => e j < N))
      (t := Finset.Ico (min N m0) N) (g := e) ?_]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      rw [hc, map_sum, Finset.sum_mul, Finset.filter_filter]
      refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun j hj => ?_
      · exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      · rw [(Finset.mem_filter.1 hj).2]
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Ico]
      exact ⟨le_trans (min_le_right _ _) (h_ne_zero_hyp_2012 j hj.1), hj.2⟩
  have h_prod_mem_hyp_4 : P.suppSumProdDef N (∑ j ∈ s with ¬ e j < N, algebraMap k F (d j) * z ^ e j) := by
    refine sum_mem_lem_1008 P hA _ _ fun j hj => ?_
    have := matrix_linear_le_lem_176 P hM (core_arithmetic_eq_zero_lem_1050 P hC (d j)) (polynomial_rings_eq_lem_7276 P hM hC hz (e j))
    rw [zero_add] at this
    exact sum_mem_lem_1812 P (not_lt.1 (Finset.mem_filter.1 hj).2) this
  obtain ⟨g, hg, h_norm_hyp_92⟩ := core_arithmetic_exists_lem_1026 P hM hC hz (hA k F P N _ _ h h_prod_mem_hyp_4)
  have hfeq : f = (∑ i ∈ Finset.Ico (min N m0) N, algebraMap k F (c i) * z ^ i) + z ^ N * g := by
    rw [← h_norm_hyp_92, hsplit]
    ring
  obtain ⟨polynomial_rings_le_of_mvpoly_poly_lem_152, hmid⟩ := hU k F P z f g (min N m0) N c hz hg (min_le_left _ _) hfeq
  rw [← hc]
  by_cases core_arithmetic_eq_of_has_deriv_lem : i < min N m0
  · rw [polynomial_rings_le_of_mvpoly_poly_lem_152 i core_arithmetic_eq_of_has_deriv_lem, hc]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have h1 := h_ne_zero_hyp_2012 j (Finset.mem_filter.1 hj).1
    have h2 := (Finset.mem_filter.1 hj).2
    have h3 : min N m0 ≤ m0 := min_le_right _ _
    omega
  · exact hmid i (Finset.mem_Ico.2 ⟨not_lt.1 core_arithmetic_eq_of_has_deriv_lem, hi⟩)

private lemma core_arithmetic_prop_lem_3560 (hU : SumStruct102) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    {z : F} (hz : P.nat_deg_exists_lem z = 1) {ι : Type} {s : Finset ι} {e : ι → ℤ} {d : ι → k} {f : F}
    {N : ℤ} (h : P.suppSumProdDef N (f - sum_eq_lem_2318 z s e d)) :
    PolynomialRingsNs1352 N (P.sum_exists_lem_8 z f - coreArithmeticDef_828 s e d) := by
  intro i hi
  rw [HahnSeries.coeff_sub, coeff_eq_of_mvpoly_poly_lem_2, coeff_sum_mem_lem_92, sum_mem_lem_1584 P hU hM hA hC hz h i hi,
    sub_self]

private lemma core_arithmetic_eq_lem_17988 (hU : SumStruct102) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) {z : F}
    (hz : P.nat_deg_exists_lem z = 1) {ι : Type} (s : Finset ι) (e : ι → ℤ) (d : ι → k) :
    P.sum_exists_lem_8 z (sum_eq_lem_2318 z s e d) = coreArithmeticDef_828 s e d := by
  refine core_arithmetic_eq_lem_6288 fun N => core_arithmetic_prop_lem_3560 P hU hM hA hC hz ?_
  rw [sub_self]
  exact Or.inl rfl

private lemma core_arithmetic_exists_lem_1388 (hM : ArtinGaloisStruct316) (hC : ArtinGaloisStruct412) (hV : ArtinGaloisStruct298) {z : F} (hz : P.nat_deg_exists_lem z = 1)
    (f : F) (N : ℤ) : ∃ (s : Finset ℕ) (e : ℕ → ℤ) (d : ℕ → k),
      (∀ j ∈ s, P.nat_deg_exists_lem f ≤ e j) ∧ P.suppSumProdDef N (f - sum_eq_lem_2318 z s e d) := by
  have h_step_hyp_21172 := core_arithmetic_ne_zero_lem_578 P hz
  have key : ∀ n : ℕ, P.suppSumProdDef 0 (P.norm_exists_of_submodule_lem z f n) ∧
      f - sum_eq_lem_2318 z (Finset.range n) (fun j => P.nat_deg_exists_lem f + j) (fun j => P.val (P.norm_exists_of_submodule_lem z f j)) =
        z ^ (P.nat_deg_exists_lem f + n) * P.norm_exists_of_submodule_lem z f n := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · show P.suppSumProdDef 0 (f * z ^ (-P.nat_deg_exists_lem f))
        by_cases linear_recurrence_eq_lem_96 : f = 0
        · exact Or.inl (by simp [linear_recurrence_eq_lem_96])
        · have := matrix_linear_le_lem_176 P hM (Or.inr le_rfl : P.suppSumProdDef (P.nat_deg_exists_lem f) f) (polynomial_rings_eq_lem_7276 P hM hC hz (-P.nat_deg_exists_lem f))
          rwa [add_neg_cancel] at this
      · simp only [sum_eq_lem_2318, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, add_zero]
        show f = z ^ P.nat_deg_exists_lem f * (f * z ^ (-P.nat_deg_exists_lem f))
        rw [mul_comm, mul_assoc, ← zpow_add₀ h_step_hyp_21172, neg_add_cancel, zpow_zero, mul_one]
    | succ n ih =>
      obtain ⟨hr, heq⟩ := ih
      refine ⟨?_, ?_⟩
      · show P.suppSumProdDef 0 ((P.norm_exists_of_submodule_lem z f n - algebraMap k F (P.val (P.norm_exists_of_submodule_lem z f n))) / z)
        rw [div_eq_mul_inv, ← zpow_neg_one]
        have := matrix_linear_le_lem_176 P hM (hV k F P _ hr) (polynomial_rings_eq_lem_7276 P hM hC hz (-1))
        rwa [add_neg_cancel] at this
      · have hs : sum_eq_lem_2318 z (Finset.range (n + 1)) (fun j => P.nat_deg_exists_lem f + j)
            (fun j => P.val (P.norm_exists_of_submodule_lem z f j)) =
            sum_eq_lem_2318 z (Finset.range n) (fun j => P.nat_deg_exists_lem f + j) (fun j => P.val (P.norm_exists_of_submodule_lem z f j)) +
              algebraMap k F (P.val (P.norm_exists_of_submodule_lem z f n)) * z ^ (P.nat_deg_exists_lem f + n) := by
          simp only [sum_eq_lem_2318, Finset.sum_range_succ]
        rw [hs, ← sub_sub, heq]
        show _ = z ^ (P.nat_deg_exists_lem f + ((n + 1 : ℕ) : ℤ)) *
          ((P.norm_exists_of_submodule_lem z f n - algebraMap k F (P.val (P.norm_exists_of_submodule_lem z f n))) / z)
        rw [Nat.cast_succ, ← add_assoc, zpow_add_one₀ h_step_hyp_21172]
        field_simp
  refine ⟨Finset.range (N - P.nat_deg_exists_lem f).toNat, fun j => P.nat_deg_exists_lem f + j, fun j => P.val (P.norm_exists_of_submodule_lem z f j),
    fun j _ => by dsimp only; omega, ?_⟩
  obtain ⟨hr, heq⟩ := key (N - P.nat_deg_exists_lem f).toNat
  rw [heq]
  have := matrix_linear_le_lem_176 P hM (polynomial_rings_eq_lem_7276 P hM hC hz (P.nat_deg_exists_lem f + (N - P.nat_deg_exists_lem f).toNat)) hr
  rw [add_zero] at this
  exact sum_mem_lem_1812 P (by omega) this

private lemma core_arithmetic_eq_lem_13750 (hU : SumStruct102) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    (hV : ArtinGaloisStruct298) {z : F} (hz : P.nat_deg_exists_lem z = 1) (f g : F) :
    P.sum_exists_lem_8 z (f + g) = P.sum_exists_lem_8 z f + P.sum_exists_lem_8 z g := by
  refine core_arithmetic_eq_lem_6288 fun N => ?_
  obtain ⟨s, e, d, -, hf⟩ := core_arithmetic_exists_lem_1388 P hM hC hV hz f N
  obtain ⟨t, e', d', -, hg⟩ := core_arithmetic_exists_lem_1388 P hM hC hV hz g N
  have hfg : P.suppSumProdDef N (f + g - sum_eq_lem_2318 z (s.disjSum t) (Sum.elim e e') (Sum.elim d d')) := by
    rw [← core_arithmetic_eq_lem_9164]
    have := hA k F P N _ _ hf hg
    rwa [show f - sum_eq_lem_2318 z s e d + (g - sum_eq_lem_2318 z t e' d') =
      f + g - (sum_eq_lem_2318 z s e d + sum_eq_lem_2318 z t e' d') by ring] at this
  have h3 := core_arithmetic_prop_lem_3560 P hU hM hA hC hz hfg
  rw [← core_arithmetic_eq_lem_17242] at h3
  have key : ∀ A B C S T : LaurentSeries k,
      A - (B + C) = (A - (S + T)) - ((B - S) + (C - T)) := by
    intros
    ring
  rw [key _ _ _ (coreArithmeticDef_828 s e d) (coreArithmeticDef_828 t e' d')]
  exact core_arithmetic_prop_lem_3342 h3 (core_arithmetic_prop_lem_3414 (core_arithmetic_prop_lem_3560 P hU hM hA hC hz hf)
    (core_arithmetic_prop_lem_3560 P hU hM hA hC hz hg))

private lemma core_arithmetic_eq_lem_10 (hU : SumStruct102) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    (hV : ArtinGaloisStruct298) {z : F} (hz : P.nat_deg_exists_lem z = 1) (f g : F) :
    P.sum_exists_lem_8 z (f * g) = P.sum_exists_lem_8 z f * P.sum_exists_lem_8 z g := by
  refine core_arithmetic_eq_lem_6288 fun N => ?_
  have h_step_hyp_21172 := core_arithmetic_ne_zero_lem_578 P hz
  obtain ⟨s, e, d, artin_galois_eq_lem_7136, hf⟩ := core_arithmetic_exists_lem_1388 P hM hC hV hz f (N - min (P.nat_deg_exists_lem f) (P.nat_deg_exists_lem g))
  obtain ⟨t, e', d', -, hg⟩ := core_arithmetic_exists_lem_1388 P hM hC hV hz g (N - min (P.nat_deg_exists_lem f) (P.nat_deg_exists_lem g))
  have hfg : P.suppSumProdDef N (f * g -
      sum_eq_lem_2318 z (s ×ˢ t) (fun p => e p.1 + e' p.2) (fun p => d p.1 * d' p.2)) := by
    rw [← core_arithmetic_eq_lem_1598 h_step_hyp_21172]
    have e1 := sum_mem_lem_1812 P (show N ≤ N - min (P.nat_deg_exists_lem f) (P.nat_deg_exists_lem g) + P.nat_deg_exists_lem g by omega) (matrix_linear_le_lem_176 P hM hf (Or.inr le_rfl : P.suppSumProdDef (P.nat_deg_exists_lem g) g))
    have e2 := sum_mem_lem_1812 P (show N ≤ P.nat_deg_exists_lem f + (N - min (P.nat_deg_exists_lem f) (P.nat_deg_exists_lem g)) by omega) (matrix_linear_le_lem_176 P hM (core_arithmetic_prop_lem_2920 P hM hA hC hz d artin_galois_eq_lem_7136) hg)
    have := hA k F P N _ _ e1 e2
    rwa [show (f - sum_eq_lem_2318 z s e d) * g + sum_eq_lem_2318 z s e d * (g - sum_eq_lem_2318 z t e' d') =
      f * g - sum_eq_lem_2318 z s e d * sum_eq_lem_2318 z t e' d' by ring] at this
  have h3 := core_arithmetic_prop_lem_3560 P hU hM hA hC hz hfg
  rw [← core_arithmetic_eq_lem_23068] at h3
  have h1 := core_arithmetic_prop_lem_1090 (show N ≤ N - min (P.nat_deg_exists_lem f) (P.nat_deg_exists_lem g) + P.nat_deg_exists_lem g by omega)
    (core_arithmetic_prop_lem_2544 (core_arithmetic_prop_lem_3560 P hU hM hA hC hz hf) (sum_lt_lem_78 P z g))
  have h2 := core_arithmetic_prop_lem_1090 (show N ≤ P.nat_deg_exists_lem f + (N - min (P.nat_deg_exists_lem f) (P.nat_deg_exists_lem g)) by omega)
    (core_arithmetic_prop_lem_2544 (core_arithmetic_prop_lem_740 d artin_galois_eq_lem_7136) (core_arithmetic_prop_lem_3560 P hU hM hA hC hz hg))
  have key : ∀ A B C S T : LaurentSeries k,
      A - B * C = (A - S * T) - ((B - S) * C + S * (C - T)) := by
    intros
    ring
  rw [key _ _ _ (coreArithmeticDef_828 s e d) (coreArithmeticDef_828 t e' d')]
  exact core_arithmetic_prop_lem_3342 h3 (core_arithmetic_prop_lem_3414 h1 h2)

private lemma core_arithmetic_eq_lem_9460 (hU : SumStruct102) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    {z : F} (hz : P.nat_deg_exists_lem z = 1) (c : k) :
    P.sum_exists_lem_8 z (algebraMap k F c) = algebraMap k (LaurentSeries k) c := by
  have h := core_arithmetic_eq_lem_17988 P hU hM hA hC hz ({()} : Finset Unit) (fun _ => 0) (fun _ => c)
  simp only [sum_eq_lem_2318, coreArithmeticDef_828, Finset.sum_singleton, zpow_zero, mul_one] at h
  rw [h, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]

private lemma core_arithmetic_eq_lem_2746 (hU : SumStruct102) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    {z : F} (hz : P.nat_deg_exists_lem z = 1) : P.sum_exists_lem_8 z z = HahnSeries.single (1 : ℤ) (1 : k) := by
  have h := core_arithmetic_eq_lem_17988 P hU hM hA hC hz ({()} : Finset Unit) (fun _ => 1) (fun _ => (1 : k))
  simpa [sum_eq_lem_2318, coreArithmeticDef_828] using h

end CoreArithmeticLaurentNs

open CoreArithmeticLaurentNs in
theorem core_arithmetic_eq_lem_14436 : IsArtinGaloisEqPred2046 := by
  intro _ hU hM hA hC _ hV k F _ _ _ _ P z hz
  refine ⟨{ toFun := P.sum_exists_lem_8 z
            map_one' := ?_
            map_mul' := core_arithmetic_eq_lem_10 P hU hM hA hC hV hz
            map_zero' := ?_
            map_add' := core_arithmetic_eq_lem_13750 P hU hM hA hC hV hz
            commutes' := core_arithmetic_eq_lem_9460 P hU hM hA hC hz }, fun _ => rfl,
    core_arithmetic_eq_lem_2746 P hU hM hA hC hz⟩
  · simpa using core_arithmetic_eq_lem_9460 P hU hM hA hC hz 1
  · simpa using core_arithmetic_eq_lem_9460 P hU hM hA hC hz 0

end Arithmetic2.CoreArithmeticNs3662

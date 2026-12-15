import Proofs.PolynomialRings.PolynomialRingsDomainNs4DomainMatrixLinearLe

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsDomainNs

open Arithmetic2.MilnorWood.PolynomialRingsNs482 Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsDomainNs2
  Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsDomainNs4

variable {R : Type} [CommRing R]

private lemma matrix_linear_le_lem_1900 (c : R) : algebraMap R R⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

private lemma matrix_linear_le_lem_178 {x : R⸨X⸩} {a : ℤ} (h : (a : WithTop ℤ) ≤ x.orderTop) (n : ℕ) :
    ((n * a : ℤ) : WithTop ℤ) ≤ (x ^ n).orderTop := by
  induction n with
  | zero =>
    rw [pow_zero, ← HahnSeries.single_zero_one]
    simpa using HahnSeries.orderTop_single_le (a := (0 : ℤ)) (r := (1 : R))
  | succ n ih =>
    rw [pow_succ]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have := add_le_add ih h
    rw [← WithTop.coe_add] at this
    simpa [add_mul] using this

private lemma matrix_linear_le_lem_1782 {X : Fin 3 → R⸨X⸩} (hX : ∀ i, ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop)
    (F : MvPolynomial (Fin 3) R) : ((0 : ℤ) : WithTop ℤ) ≤ (aeval X F).orderTop := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, matrix_linear_le_lem_1900]
    exact HahnSeries.orderTop_single_le
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) HahnSeries.min_orderTop_le_orderTop_add
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    simpa using add_le_add hp (hX i)


private lemma polynomial_rings_le_lem_414 {δ : ℕ} {G : PolynomialRingsNs232 R} {X : Fin 3 → R⸨X⸩} (hP : IsCoeffExistsPred28 δ G X) (i : Fin 3) :
    ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  exact (hρ.2.1 i).2 j (by exact_mod_cast hj)

private lemma polynomial_rings_le_lem_92 {δ : ℕ} {G : PolynomialRingsNs232 R} {X : Fin 3 → R⸨X⸩} (hP : IsCoeffExistsPred28 δ G X) :
    ((1 : ℤ) : WithTop ℤ) ≤ (X 2).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  have hj' : j < 1 := by exact_mod_cast hj
  rcases lt_or_eq_of_le (show j ≤ 0 by omega) with h | h
  · exact (hρ.2.1 2).2 j h
  · rw [h]; simpa using (hρ.2.1 2).1

private lemma coeff_eq_zero_lem_130 {δ : ℕ} {G : PolynomialRingsNs232 R} {X : Fin 3 → R⸨X⸩} (hP : IsCoeffExistsPred28 δ G X) {e u : R⸨X⸩}
    (hu : u ∈ (aeval X : PolynomialRingsNs232 R →ₐ[R] R⸨X⸩).range) {n : ℕ} (he : 1 - e = X 2 ^ (n + 1) * u) {i : ℤ}
    (hi : i < n + 1) : e.coeff i = if i = 0 then 1 else 0 := by
  have h_step_hyp_30152 : (((n + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (X 2 ^ (n + 1) * u).orderTop := by
    obtain ⟨U, rfl⟩ := hu
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have h1 := matrix_linear_le_lem_178 (polynomial_rings_le_lem_92 hP) (n + 1)
    have h2 := matrix_linear_le_lem_1782 (polynomial_rings_le_lem_414 hP) U
    have := add_le_add h1 h2
    rw [← WithTop.coe_add] at this
    simpa using this
  have hz := HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hi) h_step_hyp_30152)
  rw [← he] at hz
  have : e = 1 - (1 - e) := by ring
  rw [this, HahnSeries.coeff_sub, hz, sub_zero, ← HahnSeries.single_zero_one, HahnSeries.coeff_single]
  by_cases h0 : i = 0 <;> simp [h0]

section Domain

variable {D : Type} [CommRing D] [IsDomain D]

private def polynomialRingsDef_646 (X : Fin 3 → D⸨X⸩) (E : ℕ → PolynomialRingsNs232 D) (n : ℕ) : D⸨X⸩ :=
  HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : D) * aeval X (E n)

private lemma polynomial_rings_eq_lem_1020 {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1) (E : ℕ → PolynomialRingsNs232 D)
    (n : ℕ) : polynomialRingsDef_646 X E n * X 0 ^ (n + 1) = aeval X (E n) := by
  rw [polynomialRingsDef_646, hs, HahnSeries.single_pow, mul_comm, ← mul_assoc, HahnSeries.single_mul_single]
  simp

private lemma coeff_eq_lem_402 {δ : ℕ} {G : PolynomialRingsNs232 D} {X : Fin 3 → D⸨X⸩} (hP : IsCoeffExistsPred28 δ G X)
    {E : ℕ → PolynomialRingsNs232 D} (hE : IsDegExistsPred6 δ X E) (n m : ℕ) :
    (polynomialRingsDef_646 X E n).coeff (-((m + 1 : ℕ) : ℤ)) = if m = n then 1 else 0 := by
  rw [polynomialRingsDef_646, HahnSeries.coeff_single_mul, one_mul]
  obtain ⟨u, hu, he⟩ := (hE n).2.1
  rw [coeff_eq_zero_lem_130 hP hu he (by push_cast; omega)]
  by_cases h : m = n
  · subst h; simp
  · rw [if_neg (by push_cast; omega), if_neg h]

private lemma polynomial_rings_mem_lem_316 {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1)
    {δ : ℕ} {E : ℕ → PolynomialRingsNs232 D} (hE : IsDegExistsPred6 δ X E) (n : ℕ) :
    polynomialRingsDef_646 X E n * X 2 ^ (n + 1) ∈ (aeval X : PolynomialRingsNs232 D →ₐ[D] D⸨X⸩).range := by
  obtain ⟨w, hw, hw'⟩ := (hE n).2.2.1
  have : polynomialRingsDef_646 X E n * X 2 ^ (n + 1) = w := by
    rw [polynomialRingsDef_646, mul_assoc, mul_comm (aeval X (E n)), hw', ← mul_assoc, hs, HahnSeries.single_pow,
      HahnSeries.single_mul_single]
    simp
  rw [this]
  exact hw


lemma polynomial_rings_prop_lem_320 {P : PolynomialRingsNs232 R} {M : ℕ}
    (h : ∀ i k, M < i + k → suppCoeffSumDef_6 P i k = 0) : (mvpolyPolyDef_10 M P).IsHomogeneous M := by
  intro d hd
  have hd' := mem_support_iff.mpr hd
  obtain ⟨m, hm, hdm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd')
  have h_supp_eq_hyp_8 := Finset.mem_singleton.mp (support_monomial_subset hdm)
  rw [h_supp_eq_hyp_8] at hd
  rw [coeff_eq_lem] at hd
  have hle : m 0 + m 2 ≤ M := by
    by_contra hlt
    exact hd (h _ _ (by omega))
  rw [h_supp_eq_hyp_8]
  have := deg_eq_lem_78 (D := M) hle
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact this

lemma polynomial_rings_eq_lem_2108 (t : Fin 3 →₀ ℕ) (a : R) (i k : ℕ) :
    suppCoeffSumDef_6 (monomial t a) i k = if t 0 = i ∧ t 2 = k then a else 0 := by
  rw [coeff_eq_lem_338, polynomial_rings_eq_lem_2890, coeff_monomial]
  by_cases h : t 0 = i ∧ t 2 = k
  · rw [if_pos, if_pos h]
    rw [h.1, h.2]
  · rw [if_neg, if_neg h]
    intro he
    apply h
    have h0 := DFunLike.congr_fun he 0
    have h2 := DFunLike.congr_fun he 2
    simp at h0 h2
    exact ⟨h0, h2⟩

def submodule_le_lem_30 (L : ℕ) (F : PolynomialRingsNs232 R) : PolynomialRingsNs232 R :=
  ∑ m ∈ F.support.filter (fun m => L ≤ m 0), monomial (m - Finsupp.single 0 L) (F.coeff m)

lemma polynomial_rings_eq_lem_7388 (L : ℕ) (F : PolynomialRingsNs232 R) (i k : ℕ) :
    suppCoeffSumDef_6 (submodule_le_lem_30 L F) i k = suppCoeffSumDef_6 F (i + L) k := by
  rw [submodule_le_lem_30, sum_mem_lem_704]
  simp only [polynomial_rings_eq_lem_2108, Finsupp.tsub_apply, Finsupp.single_apply]
  rw [Finset.sum_filter, suppCoeffSumDef_6, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, tsub_zero]
  by_cases h1 : L ≤ m 0 <;> by_cases h2 : m 2 = k <;> by_cases h3 : m 0 = i + L <;> simp [h1, h2, h3] <;> omega

def polynomialRingsDef_204 (L : ℕ) (F : PolynomialRingsNs232 R) : PolynomialRingsNs232 R := F - MvPolynomial.X 0 ^ L * submodule_le_lem_30 L F

lemma polynomial_rings_lt_lem_168 (L : ℕ) (F : PolynomialRingsNs232 R) (i k : ℕ) :
    suppCoeffSumDef_6 (polynomialRingsDef_204 L F) i k = if i < L then suppCoeffSumDef_6 F i k else 0 := by
  rw [polynomialRingsDef_204, polynomial_rings_eq_lem_7212, mvpoly_poly_le_lem_258, polynomial_rings_eq_lem_7388]
  by_cases h : i < L
  · rw [if_neg (by omega), if_pos h, sub_zero]
  · rw [if_pos (by omega), if_neg h, Nat.sub_add_cancel (by omega), sub_self]

lemma polynomial_rings_eq_zero_of_deg_lem_2 {F : PolynomialRingsNs232 R} {δ : ℕ} (hF : degreeOf 2 F < δ) {i k : ℕ} (hk : δ ≤ k) :
    suppCoeffSumDef_6 F i k = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨hm, -, h2⟩ := Finset.mem_filter.mp hm
  exfalso
  have := monomial_le_degreeOf 2 hm
  omega

theorem coeff_eq_lem_150 (hB : PolynomialRingsNs634) (hK : IsMvpolyPolySumExistsPred2) {δ : ℕ} {G : PolynomialRingsNs232 D}
    {X : Fin 3 → D⸨X⸩} (hP : IsCoeffExistsPred28 δ G X) {E : ℕ → PolynomialRingsNs232 D} (hE : IsDegExistsPred6 δ X E) (c : ℕ →₀ D)
    (h0 : (c.sum fun n a => a • IsPolynomialRingsLePred156 δ E n) = 0) :
    ∃ y ∈ lin_indep_eq_lem X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n := by
  have hδ := polynomial_rings_lt_lem_184 hP
  have hs : X 0 = HahnSeries.single 1 1 := hP.2.2.2.1
  have h1 : X 1 = 1 := hP.2.2.2.2.1
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  have hz : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    intro n hn
    rcases lt_or_eq_of_le hn with h | h
    · exact (hρ.2.1 2).2 n h
    · rw [h]; simpa using (hρ.2.1 2).1
  set L := c.support.sup id + δ + 1 with hL
  have h_le_hyp_7124 : ∀ n ∈ c.support, n + 1 ≤ L := fun n hn => by
    have := Finset.le_sup (f := id) hn
    simp only [id] at this
    omega
  set W := ∑ n ∈ c.support, algebraMap D D⸨X⸩ (c n) * polynomialRingsDef_646 X E n with hW
  set F := ∑ n ∈ c.support, C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n) with hF
  have h_le_hyp_2188 : W * X 0 ^ L = aeval X F := by
    rw [hW, hF, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [map_mul, aeval_C, map_mul, map_pow, aeval_X, ← polynomial_rings_eq_lem_1020 hs E n]
    conv_lhs => rw [show L = (n + 1) + (L - (n + 1)) by have := h_le_hyp_7124 n hn; omega, pow_add]
    ring
  have h_cont_hyp_88 : ∀ m : ℕ, W.coeff (-(m + 1 : ℕ) : ℤ) = c m := by
    intro m
    rw [hW]
    simp only [HahnSeries.coeff_sum, matrix_linear_le_lem_1900, HahnSeries.coeff_single_mul, sub_zero,
      coeff_eq_lem_402 hP hE, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hm).symm
  have h_mem_hyp_390 : ∀ i, X i ∈ (aeval X : PolynomialRingsNs232 D →ₐ[D] D⸨X⸩).range := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have h_step_hyp_59616 : W * X 2 ^ L ∈ (aeval X : PolynomialRingsNs232 D →ₐ[D] D⸨X⸩).range := by
    rw [hW, Finset.sum_mul]
    refine Subalgebra.sum_mem _ fun n hn => ?_
    rw [mul_assoc, show L = (n + 1) + (L - (n + 1)) by have := h_le_hyp_7124 n hn; omega, pow_add,
      ← mul_assoc (polynomialRingsDef_646 X E n)]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.mul_mem _
      (polynomial_rings_mem_lem_316 hs hE n) (Subalgebra.pow_mem _ (h_mem_hyp_390 2) _))
  have h_le_hyp_9360 : degreeOf 2 F < δ := by
    rw [hF]
    refine Finset.sum_induction _ (fun P : PolynomialRingsNs232 D => degreeOf 2 P < δ) (fun a b ha hb =>
      lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt ha hb)) (by simpa using hδ) ?_
    intro n _
    exact lt_of_le_of_lt (degreeOf_C_mul_le _ _ _) (mvpoly_poly_deg_lt_lem_2 (hE n).1 _)
  have h_lt_hyp_1340 : ∀ i k, i < L → L < i + k → suppCoeffSumDef_6 F i k = 0 := by
    intro i k hi hik
    by_cases hk : δ ≤ k
    · exact polynomial_rings_eq_zero_of_deg_lem_2 h_le_hyp_9360 hk
    have hmem : (⟨k, L - i⟩ : Σ _ : ℕ, ℕ) ∈ (Finset.range δ).sigma fun k => Finset.Ioo 0 k := by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo]
      omega
    set ι := (absDef_100 δ).symm ⟨_, hmem⟩
    have hι : absDef_100 δ ι = ⟨_, hmem⟩ := by simp [ι]
    have zmodDef_48 := congrFun h0 ι
    rw [Finsupp.sum, Finset.sum_apply, Pi.zero_apply] at zmodDef_48
    have h_lt_hyp_4 : (absDef_100 δ ι).1.2 ≤ L := by rw [hι]; dsimp only; omega
    have key : suppCoeffSumDef_6 F (L - (absDef_100 δ ι).1.2) (absDef_100 δ ι).1.1 =
        ∑ n ∈ c.support, (c n • IsPolynomialRingsLePred156 δ E n) ι := by
      rw [hF, sum_mem_lem_704]
      refine Finset.sum_congr rfl fun n hn => ?_
      have := h_le_hyp_7124 n hn
      rw [sum_mem_lem_1456, mvpoly_poly_le_lem_258, Pi.smul_apply, smul_eq_mul, IsPolynomialRingsLePred156]
      congr 1
      by_cases hjn : (absDef_100 δ ι).1.2 ≤ n + 1
      · rw [if_pos (by omega), if_pos hjn]
        congr 1
        omega
      · rw [if_neg (by omega), if_neg hjn]
    rw [zmodDef_48, hι] at key
    simpa [show L - (L - i) = i by omega] using key
  set a := aeval X (submodule_le_lem_30 L F) with ha
  have haS : a ∈ (aeval X : PolynomialRingsNs232 D →ₐ[D] D⸨X⸩).range := ⟨submodule_le_lem_30 L F, rfl⟩
  set B := mvpolyPolyDef_10 L (polynomialRingsDef_204 L F) with h_step_hyp_21066
  have h_step_hyp_42714 : B.IsHomogeneous L := by
    apply polynomial_rings_prop_lem_320
    intro i k hik
    rw [polynomial_rings_lt_lem_168]
    split_ifs with hi
    · exact h_lt_hyp_1340 i k hi hik
    · rfl
  refine ⟨W - a, ?_, ?_⟩
  · have hyL : (W - a) * X 0 ^ L = aeval X B := by
      rw [h_step_hyp_21066, artin_galois_eq_of_mvpoly_poly_lem_270 h1, polynomialRingsDef_204, sub_mul, h_le_hyp_2188, ha, map_sub, map_mul, map_pow, aeval_X]
      ring
    have hyz : (W - a) * X 2 ^ L ∈ (aeval X : PolynomialRingsNs232 D →ₐ[D] D⸨X⸩).range := by
      rw [sub_mul]
      exact Subalgebra.sub_mem _ h_step_hyp_59616 (Subalgebra.mul_mem _ haS (Subalgebra.pow_mem _ (h_mem_hyp_390 2) _))
    obtain ⟨P, hP0⟩ := hyz
    have h_le_hyp_6594 : aeval X P = (W - a) * X 2 ^ L := hP0
    obtain ⟨P0, h_step_hyp_53252, h_step_hyp_40344⟩ := witt_subspace_prop_of_prime_spectrum_ideal_lem hP hδ P
    obtain ⟨CoreArithmeticNs3418, h_ne_zero_hyp_604, h_step_hyp_10896, h_step_hyp_28476⟩ := deg_lt_lem_44 hP hδ
      (h_step_hyp_42714.mul (isHomogeneous_X_pow (2 : Fin 3) L))
    have hdiff : aeval X (MvPolynomial.X 0 ^ L * P0 - CoreArithmeticNs3418) = 0 := by
      rw [map_sub, map_mul, map_pow, aeval_X, h_step_hyp_40344, h_le_hyp_6594, h_step_hyp_28476, map_mul, map_pow, aeval_X, ← hyL]
      ring
    have IsPolyCoeffNatDegLePred6 : degreeOf 2 (MvPolynomial.X 0 ^ L * P0 - CoreArithmeticNs3418) < δ :=
      lt_of_le_of_lt (degreeOf_sub_le _ _ _) (max_lt (mvpoly_poly_deg_lt_lem_2 h_step_hyp_53252 _) h_step_hyp_10896)
    have h_step_hyp_59982 : (mvpolyPolyDef_10 L P0).IsHomogeneous L := by
      apply polynomial_rings_prop_lem_320
      intro i k hik
      have := polynomial_rings_eq_zero_of_deg_lem_4 hK hP IsPolyCoeffNatDegLePred6 hdiff (i + L) k
      rw [polynomial_rings_eq_lem_7212, mvpoly_poly_le_lem_258, if_pos (by omega), Nat.add_sub_cancel,
        polynomial_rings_eq_zero_lem_252 h_ne_zero_hyp_604 (by omega), sub_zero] at this
      exact this
    have hreg : LinearRecurrenceNs X (W - a) :=
      (ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsNs528.polynomial_rings_iff_of_coeff_lem (by rw [hs]; simp) (by rw [h1]; simp)
        (hz 0 le_rfl) _).mpr ⟨⟨L, B, h_step_hyp_42714, hyL⟩, ⟨L, mvpolyPolyDef_10 L P0, h_step_hyp_59982,
          by rw [artin_galois_eq_of_mvpoly_poly_lem_270 h1, h_step_hyp_40344, h_le_hyp_6594]⟩⟩
    exact (((hB δ D G hP.1).2 _ X ρ hρ).1 _).mpr hreg
  · intro n
    rw [HahnSeries.coeff_sub, h_cont_hyp_88]
    have hneg : HahnSeries.coeff a (-((n + 1 : ℕ) : ℤ)) = 0 := by
      apply HahnSeries.coeff_eq_zero_of_lt_orderTop
      refine lt_of_lt_of_le ?_ (matrix_linear_le_lem_1782 (polynomial_rings_le_lem_414 hP) _)
      exact_mod_cast (by omega : (-((n + 1 : ℕ) : ℤ)) < 0)
    rw [hneg, sub_zero]

theorem coeff_eq_lem_152 (hB : PolynomialRingsNs634) (hK : IsMvpolyPolySumExistsPred2) {δ : ℕ} {G : PolynomialRingsNs232 D}
    {X : Fin 3 → D⸨X⸩} (hP : IsCoeffExistsPred28 δ G X) {E : ℕ → PolynomialRingsNs232 D} (hE : IsDegExistsPred6 δ X E) (c : ℕ →₀ D) :
    (c.sum fun n a => a • IsPolynomialRingsLePred156 δ E n) = 0 ↔
      ∃ y ∈ lin_indep_eq_lem X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n :=
  ⟨coeff_eq_lem_150 hB hK hP hE c,
    fun ⟨_, hy, hc⟩ => polynomial_rings_eq_zero_of_coeff_lem_4 hB hK hP hE c hy hc⟩

end Domain

end Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsDomainNs

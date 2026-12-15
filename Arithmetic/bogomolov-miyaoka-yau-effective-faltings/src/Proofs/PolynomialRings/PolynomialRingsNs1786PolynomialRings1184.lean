import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart3

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120.PolynomialRingsNs1786

variable {L : Type} [Field L]

def polynomialRingsDef_1184 (O : ValuationSubring L) : Subring L⸨X⸩ where
  carrier := {p | (∀ n, O.valuation (p.coeff n) ≤ 1) ∧ ∀ n, n ≠ 0 → O.valuation (p.coeff n) < 1}
  mul_mem' := by
    rintro p q ⟨hp1, hp2⟩ ⟨polynomial_rings_eq_lem_774, norm_le_lem_540⟩
    refine ⟨fun n => ?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_mul]
      refine Valuation.map_sum_le _ fun mvpolyPolyAbsDef_78 _ => ?_
      rw [map_mul]
      exact mul_le_one' (hp1 _) (polynomial_rings_eq_lem_774 _)
    · rw [HahnSeries.coeff_mul]
      refine Valuation.map_sum_lt _ one_ne_zero fun mvpolyPolyAbsDef_78 hij => ?_
      have hsum : mvpolyPolyAbsDef_78.1 + mvpolyPolyAbsDef_78.2 = n := (Finset.mem_antidiagonal.mp hij).2.2
      rw [map_mul]
      by_cases hi : mvpolyPolyAbsDef_78.1 = 0
      · have hj : mvpolyPolyAbsDef_78.2 ≠ 0 := by rw [hi, zero_add] at hsum; rw [hsum]; exact hn
        calc _ ≤ 1 * O.valuation (q.coeff mvpolyPolyAbsDef_78.2) := mul_le_mul_left (hp1 _) _
          _ < 1 := by rw [one_mul];    exact norm_le_lem_540 _ hj
      · calc _ ≤ O.valuation (p.coeff mvpolyPolyAbsDef_78.1) * 1 := mul_le_mul_right (polynomial_rings_eq_lem_774 _) _
          _ < 1 := by rw [mul_one]; exact hp2 _ hi
  one_mem' := by
    refine ⟨fun n => ?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_one]; split_ifs <;> simp
    · simp [HahnSeries.coeff_one, hn]
  add_mem' := by
    rintro p q ⟨hp1, hp2⟩ ⟨polynomial_rings_eq_lem_774, norm_le_lem_540⟩
    refine ⟨fun n => ?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_add]; exact (Valuation.map_add _ _ _).trans (max_le (hp1 n) (polynomial_rings_eq_lem_774 n))
    · rw [HahnSeries.coeff_add]; exact (Valuation.map_add _ _ _).trans_lt (max_lt (hp2 n hn) (norm_le_lem_540 n hn))
  zero_mem' := ⟨fun n => by simp, fun n _ => by simp⟩
  neg_mem' := by
    rintro p ⟨hp1, hp2⟩
    exact ⟨fun n => by rw [HahnSeries.coeff_neg, Valuation.map_neg]; exact hp1 n,
      fun n hn => by rw [HahnSeries.coeff_neg, Valuation.map_neg]; exact hp2 n hn⟩

theorem polynomial_rings_mem_of_val_lem_20 (O : ValuationSubring L) {n : ℤ} {c : L} (h1 : O.valuation c ≤ 1)
    (h2 : n ≠ 0 → O.valuation c < 1) : single n c ∈ polynomialRingsDef_1184 O := by
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · rw [HahnSeries.coeff_single]; split_ifs <;> simp [h1]
  · rw [HahnSeries.coeff_single]; split_ifs with h
    · exact h2 (h ▸ hk)
    · simp

theorem mvpoly_poly_supp_mem_lem_52 (n : ℤ) : (single (1 : ℤ) (1 : L) : L⸨X⸩) ^ n = single n 1 := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, HahnSeries.single_pow]; simp
  · rw [zpow_neg, zpow_natCast, HahnSeries.single_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [HahnSeries.single_mul_single]; simp

theorem supp_coeff_mem_of_mvpoly_poly_lem_156 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (u v : A) (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.aeval ![u, v] P = ∑ m ∈ P.support, algebraMap R A (P.coeff m) * (u ^ m 0 * v ^ m 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp

theorem deriv_eq_lem_10 {R : Type} [CommRing R] (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.C r :=
  (HahnSeries.algebraMap_apply' (Γ := ℤ) r).trans (by simp [HahnSeries.ofPowerSeries_C])

section MatrixLinearNs2736

variable {R : Type} [CommRing R] (ι : L →+* R) (μ : Rˣ)

def detDef_10 : L⸨X⸩ →+* R⸨X⸩ where
  toFun x := x.map ι
  map_one' := HahnSeries.map_one ι.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ι.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem mvpoly_poly_coeff_eq_lem_196 (x : L⸨X⸩) (n : ℤ) : (detDef_10 ι x).coeff n = ι (x.coeff n) := rfl

def mvpolyPolySuppDef_18 (a b : ℕ) (F : MvPolynomial (Fin 2) L) : MvPolynomial (Fin 2) R :=
  ∑ m ∈ F.support, MvPolynomial.monomial m
    (ι (F.coeff m) * ((μ ^ (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) : Rˣ) : R))

theorem coeff_eq_of_mvpoly_poly_lem_378 (a b : ℕ) (F : MvPolynomial (Fin 2) L) (m : Fin 2 →₀ ℕ) :
    (mvpolyPolySuppDef_18 ι μ a b F).coeff m =
      ι (F.coeff m) * ((μ ^ (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) : Rˣ) : R) := by
  rw [mvpolyPolySuppDef_18, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h]; simp

variable (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (hΦ : ∀ (x : R⸨X⸩) (n : ℤ), (Φ x).coeff n = (μ ^ n : Rˣ) * x.coeff n)
include hΦ

theorem coeff_eq_lem_292 (c : ℕ) (x : L⸨X⸩) (n : ℤ) :
    (HahnSeries.C ((μ ^ c : Rˣ) : R) * Φ (detDef_10 ι x)).coeff n =
      ((μ ^ ((c : ℤ) + n) : Rˣ) : R) * ι (x.coeff n) := by
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, hΦ, mvpoly_poly_coeff_eq_lem_196, smul_eq_mul, ← mul_assoc, zpow_add,
    zpow_natCast, Units.val_mul]

omit hΦ in
theorem witt_subspace_eq_of_mvpoly_poly_lem_398 (a b : ℕ) (y z : L⸨X⸩) (F : MvPolynomial (Fin 2) L) :
    MvPolynomial.aeval ![HahnSeries.C ((μ ^ a : Rˣ) : R) * Φ (detDef_10 ι y),
      HahnSeries.C ((μ ^ b : Rˣ) : R) * Φ (detDef_10 ι z)] (mvpolyPolySuppDef_18 ι μ a b F) =
      HahnSeries.C ((μ ^ (a * b) : Rˣ) : R) * Φ (detDef_10 ι (MvPolynomial.aeval ![y, z] F)) := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_156 y z F, map_sum, map_sum, Finset.mul_sum, mvpolyPolySuppDef_18, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  have halg : ∀ r : R, algebraMap R R⸨X⸩ r = HahnSeries.C r := deriv_eq_lem_10
  have hc : Φ (detDef_10 ι (algebraMap L L⸨X⸩ (F.coeff m))) = HahnSeries.C (ι (F.coeff m)) := by
    rw [deriv_eq_lem_10]
    change Φ ((HahnSeries.C (F.coeff m)).map ι) = _
    rw [HahnSeries.map_C, ← halg]
    exact Φ.commutes _
  have hu : μ ^ (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) * (μ ^ a) ^ m 0 * (μ ^ b) ^ m 1 =
      μ ^ (a * b) := by
    rw [← pow_mul, ← pow_mul, ← zpow_natCast μ (a * m 0), ← zpow_natCast μ (b * m 1), ← zpow_natCast μ (a * b),
      ← zpow_add, ← zpow_add]
    congr 1; push_cast; ring
  have key : ι (F.coeff m) * ((μ ^ (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) : Rˣ) : R) *
      ((μ ^ a : Rˣ) : R) ^ m 0 * ((μ ^ b : Rˣ) : R) ^ m 1 = ((μ ^ (a * b) : Rˣ) : R) * ι (F.coeff m) := by
    have h' := congrArg Units.val hu
    push_cast at h' ⊢
    rw [← h']; ring
  have h_eq_hyp_1512 := congrArg (HahnSeries.C : R →+* R⸨X⸩) key
  simp only [map_mul, map_pow] at h_eq_hyp_1512
  rw [hc]
  simp only [halg]
  linear_combination (Φ (detDef_10 ι y) ^ m 0 * Φ (detDef_10 ι z) ^ m 1) * h_eq_hyp_1512

end MatrixLinearNs2736

theorem coeff_mem_of_mvpoly_poly_lem_28 (val_fld_4804 : IdealCoeffStruct) (relation : ArtinGaloisNs24) (O : ValuationSubring L) (a b : ℕ)
    (y z : L⸨X⸩) (F : MvPolynomial (Fin 2) L) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hy : CoreArithmeticEchelonNs2 a y)
    (hz : CoreArithmeticEchelonNs2 b z) (h_mem_hyp_2612 : ∀ n, y.coeff n ∈ O) (h_mem_hyp_2126 : ∀ n, z.coeff n ∈ O)
    (h_step_hyp_56996 : ∀ w : ℕ, 0 < w → w ≤ a * b → O.valuation (y.coeff ((w : ℤ) - a)) < 1)
    (h_norm_sum_le_hyp_2 : ∀ w : ℕ, 0 < w → w ≤ a * b → O.valuation (z.coeff ((w : ℤ) - b)) < 1)
    (hF : IsMvpolyPolySuppEqZeroPred a b y z F) :
    (∀ m, F.coeff m ∈ O) ∧
      ∀ m, m ≠ Finsupp.single 1 a → m ≠ Finsupp.single 0 b → O.valuation (F.coeff m) < 1 := by
  have ht : (single (1 : ℤ) (1 : L) : L⸨X⸩) ≠ 0 := by simp
  set μ : (L⸨X⸩)ˣ := Units.mk0 _ ht with h_step_hyp_50600
  have hμ : ∀ n : ℤ, ((μ ^ n : (L⸨X⸩)ˣ) : L⸨X⸩) = single n 1 := fun n => by
    rw [Units.val_zpow_eq_zpow_val, h_step_hyp_50600, Units.val_mk0, mvpoly_poly_supp_mem_lem_52]
  obtain ⟨Φ, -, hΦ⟩ := ((val_fld_4804 L⸨X⸩).2 μ).1
  set ι : L →+* L⸨X⸩ := HahnSeries.C with h_step_hyp_33100
  have hcoeff : ∀ (c : ℕ) (x : L⸨X⸩) (n : ℤ),
      (HahnSeries.C ((μ ^ c : (L⸨X⸩)ˣ) : L⸨X⸩) * Φ (detDef_10 ι x)).coeff n = single ((c : ℤ) + n) (x.coeff n) :=
    fun c x n => by
      rw [coeff_eq_lem_292 ι μ Φ hΦ, hμ, h_step_hyp_33100, HahnSeries.C_apply, HahnSeries.single_mul_single]; simp
  have h_step_hyp_18768 : ∀ (c : ℕ) (x : L⸨X⸩), CoreArithmeticEchelonNs2 c x →
      CoreArithmeticEchelonNs2 c (HahnSeries.C ((μ ^ c : (L⸨X⸩)ˣ) : L⸨X⸩) * Φ (detDef_10 ι x)) := fun c x hx => by
    refine ⟨?_, fun n hn => ?_⟩
    · rw [hcoeff, hx.1]; simp
    · rw [hcoeff, hx.2 n hn]; simp
  have h_eq_hyp_4898 : ∀ (c : ℕ) (x : L⸨X⸩), (∀ n, x.coeff n ∈ O) →
      (∀ w : ℕ, 0 < w → w ≤ a * b → O.valuation (x.coeff ((w : ℤ) - c)) < 1) →
      IsCoeffLePred16 (polynomialRingsDef_1184 O : Set L⸨X⸩) c (a * b)
        (HahnSeries.C ((μ ^ c : (L⸨X⸩)ˣ) : L⸨X⸩) * Φ (detDef_10 ι x)) := fun c x h_eq_hyp_5250 hxm w hw => by
    rw [hcoeff, add_sub_cancel]
    exact polynomial_rings_mem_of_val_lem_20 O ((O.valuation_le_one_iff _).mpr (h_eq_hyp_5250 _))
      (fun hw0 => hxm w (by omega) hw)
  have coeff_ne_zero_of_val_lem : Finsupp.single (1 : Fin 2) a ≠ Finsupp.single 0 b := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp at this
    omega
  have mvpoly_poly_supp_mem_lem_114 : ∀ m, (mvpolyPolySuppDef_18 ι μ a b F).coeff m =
      single (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) (F.coeff m) := fun m => by
    rw [coeff_eq_of_mvpoly_poly_lem_378, hμ, h_step_hyp_33100, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  have hrel : IsMvpolyPolySuppEqZeroPred a b (HahnSeries.C ((μ ^ a : (L⸨X⸩)ˣ) : L⸨X⸩) * Φ (detDef_10 ι y))
      (HahnSeries.C ((μ ^ b : (L⸨X⸩)ˣ) : L⸨X⸩) * Φ (detDef_10 ι z)) (mvpolyPolySuppDef_18 ι μ a b F) := by
    refine ⟨?_, fun m hm => ?_⟩
    · rw [witt_subspace_eq_of_mvpoly_poly_lem_398, hF.1]; simp
    · by_contra hw
      rw [MvPolynomial.mem_support_iff] at hm
      apply hm
      have hG : (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).coeff m = 0 := by
        by_contra h
        exact hw (hF.2 m (MvPolynomial.mem_support_iff.mpr h))
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub,
        MvPolynomial.coeff_X_pow] at hG ⊢
      rw [mvpoly_poly_supp_mem_lem_114]
      by_cases h1 : Finsupp.single 1 a = m
      · subst h1
        simp only [coeff_ne_zero_of_val_lem.symm, ↓reduceIte] at hG ⊢
        have val_fld_1424 : F.coeff (Finsupp.single 1 a) = 1 := by linear_combination hG
        rw [val_fld_1424]
        simp [mul_comm]
      · by_cases h0 : Finsupp.single 0 b = m
        · subst h0
          simp only [coeff_ne_zero_of_val_lem, ↓reduceIte] at hG ⊢
          have hF0 : F.coeff (Finsupp.single 0 b) = -1 := by linear_combination hG
          rw [hF0]
          simp [mul_comm]
        · simp only [h1, h0, ↓reduceIte, sub_zero, add_zero] at hG ⊢
          rw [hG]; simp
  have hS := (relation L⸨X⸩ a b _ _ ha hb hab (h_step_hyp_18768 a y hy) (h_step_hyp_18768 b z hz)).2.1 _ (polynomialRingsDef_1184 O) hrel
    (h_eq_hyp_4898 a y h_mem_hyp_2612 h_step_hyp_56996) (h_eq_hyp_4898 b z h_mem_hyp_2126 h_norm_sum_le_hyp_2)
  have hmem : ∀ m, O.valuation (F.coeff m) ≤ 1 := fun m => by
    have h := (hS m).1 (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ))
    rwa [mvpoly_poly_supp_mem_lem_114, HahnSeries.coeff_single_same] at h
  refine ⟨fun m => (O.valuation_le_one_iff _).mp (hmem m), fun m h1 h0 => ?_⟩
  by_cases h_eq_hyp_1120 : F.coeff m = 0
  · rw [h_eq_hyp_1120, map_zero]; exact zero_lt_one
  have hG : (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).coeff m ≠ 0 := by
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub, MvPolynomial.coeff_X_pow,
      Ne.symm h1, Ne.symm h0, ↓reduceIte, sub_zero, add_zero]
    exact h_eq_hyp_1120
  have hw := hF.2 m (MvPolynomial.mem_support_iff.mpr hG)
  have h := (hS m).2 (((a * b : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ)) (by omega)
  rwa [mvpoly_poly_supp_mem_lem_114, HahnSeries.coeff_single_same] at h

end Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120.PolynomialRingsNs1786

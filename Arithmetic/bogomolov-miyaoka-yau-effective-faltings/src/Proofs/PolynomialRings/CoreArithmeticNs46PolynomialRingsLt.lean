import Proofs.CoreArithmetic.CoreArithmeticNs46CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1930ArtinGaloisLe

noncomputable section

open MvPolynomial Arithmetic2.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46
open PolynomialRingsNs50 CoreArithmeticNs1930

private def IsPolynomialRingsLtPred140 (g : ℕ) (S : Finset ℕ) (B : ℕ) : Finset (ℕ × ℕ × ℕ × ℤ) :=
  ((matrixLinearDef_1230 g).image fun q => (0, q.1, 0, q.2)) ∪
  (((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2)).filter fun p => p.1 ∉ S ∧ p.2 ∉ S).image
    fun p => (1, p.1, p.2, 0)) ∪
  (((Finset.range (2 * g) ×ˢ S).filter fun p => p.1 < p.2).image fun p => (2, p.1, p.2, 0)) ∪
  (((Finset.range (2 * g)).filter fun h => h ∉ S).image fun h => (3, h, 0, 0)) ∪
  ((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2) ×ˢ Finset.Icc (-(B : ℤ)) B).image
    fun p => (4, p.1, p.2.1, p.2.2))

private theorem card_le_lem_128 {g : ℕ} {S : Finset ℕ} (hS : IsCardLePred18 g S) {B : ℕ}
    (hB : (4 * g + 2) ^ 2 ≤ B) : (IsPolynomialRingsLtPred140 g S B).card ≤ 5 * ((4 * g + 2) ^ 2 * (2 * B + 1)) := by
  have hsq : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hM : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h0 : ((matrixLinearDef_1230 g).image fun q => ((0 : ℕ), q.1, (0 : ℕ), q.2)).card ≤
      (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ?_
    have e : ((4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ))) = (((4 * g + 2) ^ 2 + 2 * g + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    simp only [matrixLinearDef_1230, Finset.card_product, Finset.card_range, Int.card_Icc, e, Int.toNat_natCast]
    calc (4 * g + 2) * ((4 * g + 2) ^ 2 + 2 * g + 1) ≤ (4 * g + 2) * (2 * B + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ (4 * g + 2) * (4 * g + 2) * (2 * B + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
      _ = (4 * g + 2) ^ 2 * (2 * B + 1) := by ring
  have h1 : (((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2)).filter fun p => p.1 ∉ S ∧ p.2 ∉ S).image
      fun p => ((1 : ℕ), p.1, p.2, (0 : ℤ))).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_product, Finset.card_range]
    rw [← pow_two]
    exact hM
  have h2 : (((Finset.range (2 * g) ×ˢ S).filter fun p => p.1 < p.2).image
      fun p => ((2 : ℕ), p.1, p.2, (0 : ℤ))).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_product, Finset.card_range, hS.1]
    nlinarith
  have h3 : (((Finset.range (2 * g)).filter fun h => h ∉ S).image
      fun h => ((3 : ℕ), h, (0 : ℕ), (0 : ℤ))).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_range]
    omega
  have h4 : ((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2) ×ˢ Finset.Icc (-(B : ℤ)) B).image
      fun p => ((4 : ℕ), p.1, p.2.1, p.2.2)).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ?_
    have e : ((B : ℤ) + 1 - -(B : ℤ)) = ((2 * B + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    simp only [Finset.card_product, Finset.card_range, Int.card_Icc, e, Int.toNat_natCast]
    rw [pow_two, mul_assoc]
  unfold IsPolynomialRingsLtPred140
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)) _).trans ?_
  omega

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 a P) (hab : a ≤ b) :
    Bounded2 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

variable {R : Type} [CommRing R] {g : ℕ}

private def IsCoeffEqZeroPred12 (C : CoreArithmeticNs2430 R g) (x : ℕ × ℤ → R) (ω : ℕ × ℕ × ℕ × ℤ) : R :=
  if ω.1 = 0 then C.c ω.2.1 ω.2.2.2 - x (ω.2.1, ω.2.2.2)
  else if ω.1 = 1 then (C.f ω.2.1).coeff (-(ω.2.2.1 : ℤ)) - if ω.2.2.1 = ω.2.1 then 1 else 0
  else if ω.1 = 2 then (C.f ω.2.1).coeff (-(ω.2.2.1 : ℤ))
  else if ω.1 = 3 then (C.f (C.top + 2 * g - ω.2.1)).coeff (-(C.top : ℤ))
  else (C.IsCombinatoricsGraphLtPred14 ω.2.1 ω.2.2.1).coeff ω.2.2.2

private theorem coeff_eq_zero_lem_30 (h_step_hyp_30772 : IsLogExpLePred10) (ν : RingSeminorm R) (hν : ν 1 ≤ 1) (hg : 0 < g) (S : Finset ℕ)
    (hS : IsCardLePred18 g S) (C : CoreArithmeticNs2430 R g) (hCS : C.card_le_of_prime_lem_16 = S) (x : ℕ × ℤ → R) (hx : ∀ p, ν (x p) ≤ 2)
    (hf : ∀ j, AbelianHeightsNs314 ν (ex^[20 * (g + j + 1)] g) (C.f j)) :
    (∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, ∀ n < -(IsCoreArithmeticLePred510 g : ℤ), (C.IsCombinatoricsGraphLtPred14 i j).coeff n = 0) ∧
    ∀ ω ∈ IsPolynomialRingsLtPred140 g S (IsCoreArithmeticLePred510 g), ν (IsCoeffEqZeroPred12 C x ω) ≤ 2 ^ (ex (IsCoreArithmeticLePred510 g) + 1) := by
  obtain ⟨-, hy, hsum, -, -⟩ := h_step_hyp_30772 R ν hν
  have core_arithmetic_eq_zero_lem_46 : ∀ j ≤ 8 * g + 2, AbelianHeightsNs314 ν (ex^[20 * (9 * g + 3)] g) (C.f j) := fun j hj =>
    (hy _ _ (hf j)).1 _ (mono_le_lem_126 g (by omega))
  have hsq : (4 * g + 2) ^ 2 ≤ ex^[20 * (9 * g + 3)] g := polynomial_rings_le_lem_1466 g
  have hB : IsCoreArithmeticLePred510 g = 8 * ex (ex (ex^[20 * (9 * g + 3)] g)) := rfl
  rw [hB]
  generalize ex^[20 * (9 * g + 3)] g = s0 at core_arithmetic_eq_zero_lem_46 hsq ⊢
  have h_step_hyp_26216 : 2 * s0 + 1 ≤ ex s0 := core_arithmetic_le_lem_1502 s0
  have h_step_hyp_28532 : 2 * ex s0 + 1 ≤ ex (ex s0) := core_arithmetic_le_lem_1502 _
  have h_le_hyp_2736 : ex s0 ≤ ex (8 * ex (ex s0)) := artin_galois_le_lem_988 (by omega)
  have h1B : 1 ≤ ex (8 * ex (ex s0)) := by have := core_arithmetic_le_lem_1502 (8 * ex (ex s0)); omega
  generalize h_eq_hyp_3718 : ex (8 * ex (ex s0)) = eB at h_le_hyp_2736 h1B ⊢
  generalize h_step_hyp_28082 : ex (ex s0) = s2 at h_step_hyp_28532 h_eq_hyp_3718 ⊢
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, AbelianHeightsNs314 ν (ex s0) (C.f i * C.f j) := fun i hi j hj =>
    (hy _ _ ((hy _ _ (core_arithmetic_eq_zero_lem_46 i (by omega))).2.2.2.2.1 _ (core_arithmetic_eq_zero_lem_46 j (by omega)))).1 _ h_step_hyp_26216
  have hpc : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, ∀ l : ℕ, ν ((C.f i * C.f j).coeff (-(l : ℤ))) ≤ 2 ^ s2 :=
    fun i hi j hj l => h_step_hyp_28082 ▸ (hy _ _ (mvpoly_poly_tot_deg_le_lem_206 i hi j hj)).2.2.2.2.2 _ (by omega)
  have hcard : 8 * g + 3 ≤ 2 ^ (2 * s2) := by
    have h1 : s2 < 2 ^ s2 := Nat.lt_two_pow_self
    have h2 : 2 ^ s2 ≤ 2 ^ (2 * s2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have h_prod_mem_hyp_4 : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, AbelianHeightsNs314 ν (8 * s2) (C.IsCombinatoricsGraphLtPred14 i j) := by
    intro i hi j hj
    have h_abs_hyp_36 : ∀ l ∈ Finset.range (8 * g + 3),
        AbelianHeightsNs314 ν (2 * s2) ((C.f i * C.f j).coeff (-(l : ℤ)) • C.f l) := fun l hl =>
      (hy _ _ ((hy _ _ (core_arithmetic_eq_zero_lem_46 l (by simp at hl; omega))).1 s2 (by omega))).2.2.2.1 _ (hpc i hi j hj l)
    have hS2 := hsum ℕ (Finset.range (8 * g + 3)) _ (2 * s2) (by simpa using hcard) h_abs_hyp_36
    have hP : AbelianHeightsNs314 ν (4 * s2) (C.f i * C.f j) := (hy _ _ (mvpoly_poly_tot_deg_le_lem_206 i hi j hj)).1 _ (by omega)
    have hN : AbelianHeightsNs314 ν (4 * s2) (-∑ l ∈ Finset.range (8 * g + 3), (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l) := by
      have := (hy _ _ hS2).2.1
      rwa [show 2 * (2 * s2) = 4 * s2 by ring] at this
    have h2 := hsum (Fin 2) Finset.univ ![C.f i * C.f j, -∑ l ∈ Finset.range (8 * g + 3),
      (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l] (4 * s2)
      (by simp; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ 4 * s2)))
      (by
        intro k _
        fin_cases k
        · exact hP
        · exact hN)
    have : 2 * (4 * s2) = 8 * s2 := by ring
    rw [this, Fin.sum_univ_two] at h2
    simpa [CoreArithmeticNs2430.IsCombinatoricsGraphLtPred14, sub_eq_add_neg] using h2
  refine ⟨fun i hi j hj n hn => (h_prod_mem_hyp_4 i hi j hj).1 n (by exact_mod_cast hn), ?_⟩
  have h2B : (2 : ℝ) ≤ 2 ^ eB := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ eB := pow_le_pow_right₀ (by norm_num) h1B
  have matrix_linear_eq_lem_10524 : ∀ j ≤ 4 * g + 1, ∀ n : ℤ, n ≤ s0 → ν ((C.f j).coeff n) ≤ 2 ^ eB :=
    fun j hj n hn => ((hy _ _ (core_arithmetic_eq_zero_lem_46 j (by omega))).2.2.2.2.2 n hn).trans
      (pow_le_pow_right₀ (by norm_num) h_le_hyp_2736)
  have deriv_coeff_nat_deg_le_lem_6 : (2 : ℝ) ^ (eB + 1) = 2 ^ eB + 2 ^ eB := by
    ring
  have htop : C.top < 2 * g := by
    unfold CoreArithmeticNs2430.top
    rw [Finset.sup_lt_iff (by simp; omega)]
    intro i hi
    exact (hS.2 i (hCS ▸ hi)).2
  intro ω hω
  simp only [IsPolynomialRingsLtPred140, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Finset.mem_Icc, matrixLinearDef_1230] at hω
  rcases hω with (((⟨q, ⟨polynomial_rings_eq_lem_774, norm_le_lem_540⟩, rfl⟩ | ⟨p, ⟨⟨hp1, hp2⟩, -⟩, rfl⟩) | ⟨p, ⟨⟨hp1, -⟩, hp3⟩, rfl⟩) |
    ⟨h, ⟨hh, -⟩, rfl⟩) | ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩
  · simp only [IsCoeffEqZeroPred12, ite_true]
    refine (map_sub_le_add ν _ _).trans ?_
    rw [deriv_coeff_nat_deg_le_lem_6]
    gcongr
    · exact matrix_linear_eq_lem_10524 _ (by omega) _ (by
      have h : (4 * (g : ℤ) + 2) ^ 2 ≤ (s0 : ℤ) := by exact_mod_cast hsq
      have : (0 : ℤ) ≤ q.1 := by positivity
      linarith [norm_le_lem_540.2])
    · exact (hx _).trans h2B
  · simp only [IsCoeffEqZeroPred12, show (1 : ℕ) ≠ 0 from one_ne_zero, ite_false, ite_true]
    refine (map_sub_le_add ν _ _).trans ?_
    rw [deriv_coeff_nat_deg_le_lem_6]
    gcongr
    · exact matrix_linear_eq_lem_10524 _ (by omega) _ (by omega)
    · split_ifs
      · exact hν.trans (by linarith)
      · rw [map_zero]; positivity
  · simp only [IsCoeffEqZeroPred12, show (2 : ℕ) ≠ 0 from by norm_num, show (2 : ℕ) ≠ 1 from by norm_num, ite_false,
      ite_true]
    exact (matrix_linear_eq_lem_10524 _ (by omega) _ (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · simp only [IsCoeffEqZeroPred12, show (3 : ℕ) ≠ 0 from by norm_num, show (3 : ℕ) ≠ 1 from by norm_num,
      show (3 : ℕ) ≠ 2 from by norm_num, ite_false, ite_true]
    exact (matrix_linear_eq_lem_10524 _ (by omega) _ (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · simp only [IsCoeffEqZeroPred12, show (4 : ℕ) ≠ 0 from by norm_num, show (4 : ℕ) ≠ 1 from by norm_num,
      show (4 : ℕ) ≠ 2 from by norm_num, show (4 : ℕ) ≠ 3 from by norm_num, ite_false]
    exact ((hy _ _ (h_prod_mem_hyp_4 _ (by omega) _ (by omega))).2.2.2.2.2 _ (by exact_mod_cast hp3.2)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))

private def polynomialRingsDef_866 {K : Type} [CommRing K] (ρ : R →+* K) : R⸨X⸩ →+* K⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (ρ : R →ₙ+* K)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private theorem polynomial_rings_eq_lem_1356 {K : Type} [CommRing K] (ρ : R →+* K) (y : R⸨X⸩) :
    polynomialRingsDef_866 ρ y = y.map ρ := rfl

private theorem polynomial_rings_eq_lem_2378 {K : Type} [CommRing K] (ρ : R →+* K) (a : R) (y : R⸨X⸩) :
    polynomialRingsDef_866 ρ (a • y) = ρ a • polynomialRingsDef_866 ρ y := by
  ext n
  simp [polynomial_rings_eq_lem_1356]

private theorem polynomial_rings_eq_lem_7052 {K : Type} [CommRing K] (C : CoreArithmeticNs2430 R g) (ρ : R →+* K) (i j : ℕ) :
    (C.map ρ).IsCombinatoricsGraphLtPred14 i j = (C.IsCombinatoricsGraphLtPred14 i j).map ρ := by
  have hc : ∀ n, ((C.f i).map ρ * (C.f j).map ρ).coeff n = ρ ((C.f i * C.f j).coeff n) := fun n => by
    rw [← polynomial_rings_eq_lem_1356, ← polynomial_rings_eq_lem_1356, ← map_mul, polynomial_rings_eq_lem_1356, HahnSeries.map_coeff]
  show (C.f i).map ρ * (C.f j).map ρ - ∑ l ∈ Finset.range (8 * g + 3),
      ((C.f i).map ρ * (C.f j).map ρ).coeff (-(l : ℤ)) • (C.f l).map ρ = _
  conv_rhs => rw [CoreArithmeticNs2430.IsCombinatoricsGraphLtPred14, ← polynomial_rings_eq_lem_1356, map_sub, map_sum, map_mul]
  simp only [polynomial_rings_eq_lem_2378]
  simp only [polynomial_rings_eq_lem_1356, hc]

private theorem coeff_eq_zero_lem_350 {K : Type} [CommRing K] {y z : K⸨X⸩} {a b : ℤ}
    (hy : ∀ n < a, y.coeff n = 0) (hz : ∀ n < b, z.coeff n = 0) : ∀ n < a + b, (y * z).coeff n = 0 := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun mvpolyPolyAbsDef_78 hij => ?_
  simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
  rcases lt_or_ge mvpolyPolyAbsDef_78.1 a with h | h
  · rw [hy _ h, zero_mul]
  · rw [hz _ (by omega), mul_zero]

private theorem polynomial_rings_eq_zero_lem_94 (h_step_hyp_41010 : WittSubspaceNs56) {K : Type} [Field K] (C : CoreArithmeticNs2430 K g) (hV : C.CoreArithmeticModelNs) (hE : C.PolynomialRingsNs34)
    {i j : ℕ} (hi : i ≤ 4 * g + 1) (hj : j ≤ 4 * g + 1) : C.IsCombinatoricsGraphLtPred14 i j = 0 := by
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ k : ℕ, ∀ n < -(k : ℤ), (C.f k).coeff n = 0 := fun k n hn => by
    have := hE k (n + k) (by omega)
    simpa [CoreArithmeticNs2430.c] using this
  have hmem : C.f i * C.f j ∈ C.ring :=
    C.ring.mul_mem (Algebra.subset_adjoin (Set.mem_range_self i)) (Algebra.subset_adjoin (Set.mem_range_self j))
  have matrix_linear_eq_lem_5150 := ((h_step_hyp_41010.val_fld_5560 K g C hV).1 _).1 hmem
  have mvpoly_poly_tot_deg_le_lem_206 := coeff_eq_zero_lem_350 (polynomial_rings_le_of_mvpoly_poly_lem_152 i) (polynomial_rings_le_of_mvpoly_poly_lem_152 j)
  unfold CoreArithmeticNs2430.IsCombinatoricsGraphLtPred14
  rw [sub_eq_zero]
  conv_lhs => rw [matrix_linear_eq_lem_5150]
  apply finsum_eq_sum_of_support_subset
  intro l hl
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  apply hl
  show (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l = 0
  rw [mvpoly_poly_tot_deg_le_lem_206 _ (by omega), zero_smul]

private theorem polynomial_rings_mem_of_coeff_lem_2 (h_step_hyp_41010 : WittSubspaceNs56) (h_step_hyp_44922 : CoreArithmeticNs3956) (h_le_hyp_5486 : PolynomialRingsNs80) {L : Type} [Field L]
    (hg : 0 < g) {S : Finset ℕ} (hS : IsCardLePred18 g S) (C : CoreArithmeticNs2430 R g) (hCS : C.card_le_of_prime_lem_16 = S) (x : ℕ × ℤ → R) (ρ : R →+* L)
    (hT : (C.map ρ).IsCoreArithmeticPropPred16)
    (hu : ∀ C' : CoreArithmeticNs2430 L g, C'.CoreArithmeticModelNs → C'.PolynomialRingsNs74 → C'.card_le_of_prime_lem_16 = S → (∀ p ∈ matrixLinearDef_1230 g, C'.c p.1 p.2 = ρ (x p)) →
      C.map ρ = C')
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, ∀ n < -(IsCoreArithmeticLePred510 g : ℤ), (C.IsCombinatoricsGraphLtPred14 i j).coeff n = 0) :
    (∀ ω ∈ IsPolynomialRingsLtPred140 g S (IsCoreArithmeticLePred510 g), ρ (IsCoeffEqZeroPred12 C x ω) = 0) ↔
      ∃ C' : CoreArithmeticNs2430 L g, C'.IsForm S ∧ ∀ p ∈ matrixLinearDef_1230 g, C'.c p.1 p.2 = ρ (x p) := by
  classical
  have hDf : ∀ j n, ((C.map ρ).f j).coeff n = ρ ((C.f j).coeff n) := fun j n => by simp [CoreArithmeticNs2430.map]
  have hc : ∀ j w, (C.map ρ).c j w = ρ (C.c j w) := fun j w => hDf j _
  have h_le_hyp_5952 : ∀ i j n, ((C.map ρ).IsCombinatoricsGraphLtPred14 i j).coeff n = ρ ((C.IsCombinatoricsGraphLtPred14 i j).coeff n) := fun i j n => by
    rw [polynomial_rings_eq_lem_7052]; simp
  have h_eq_hyp_986 : (C.map ρ).card_le_of_prime_lem_16 = S := hCS
  have m0 : ∀ q ∈ matrixLinearDef_1230 g, ((0, q.1, 0, q.2) : ℕ × ℕ × ℕ × ℤ) ∈ IsPolynomialRingsLtPred140 g S (IsCoreArithmeticLePred510 g) :=
    fun q hq => by
      unfold IsPolynomialRingsLtPred140
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ ?_)))
      exact Finset.mem_image_of_mem _ hq
  have m1 : ∀ j < 4 * g + 2, ∀ i < 4 * g + 2, j ∉ S → i ∉ S →
      ((1, j, i, 0) : ℕ × ℕ × ℕ × ℤ) ∈ IsPolynomialRingsLtPred140 g S (IsCoreArithmeticLePred510 g) := fun j hj i hi h_mem_hyp_3684 hiS => by
    unfold IsPolynomialRingsLtPred140
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ ?_)))
    exact Finset.mem_image.2 ⟨(j, i), by simp [hj, hi, h_mem_hyp_3684, hiS], rfl⟩
  have log_sum_prod_exists_lem : ∀ j < 2 * g, ∀ i ∈ S, j < i →
      ((2, j, i, 0) : ℕ × ℕ × ℕ × ℤ) ∈ IsPolynomialRingsLtPred140 g S (IsCoreArithmeticLePred510 g) := fun j hj i hiS hji => by
    unfold IsPolynomialRingsLtPred140
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
    exact Finset.mem_image.2 ⟨(j, i), by simp [hj, hiS, hji], rfl⟩
  have abelian_heights_eq_lem_2914 : ∀ k < 2 * g, k ∉ S → ((3, k, 0, 0) : ℕ × ℕ × ℕ × ℤ) ∈ IsPolynomialRingsLtPred140 g S (IsCoreArithmeticLePred510 g) :=
    fun k hk h_step_hyp_19120 => by
      unfold IsPolynomialRingsLtPred140
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_image.2 ⟨k, by simp [hk, h_step_hyp_19120], rfl⟩
  have val_fld_1812 : ∀ i < 4 * g + 2, ∀ j < 4 * g + 2, ∀ n : ℤ, -(IsCoreArithmeticLePred510 g : ℤ) ≤ n → n ≤ IsCoreArithmeticLePred510 g →
      ((4, i, j, n) : ℕ × ℕ × ℕ × ℤ) ∈ IsPolynomialRingsLtPred140 g S (IsCoreArithmeticLePred510 g) := fun i hi j hj n hn1 hn2 => by
    unfold IsPolynomialRingsLtPred140
    refine Finset.mem_union_right _ ?_
    exact Finset.mem_image.2 ⟨(i, j, n), by simp [hi, hj, hn1, hn2], rfl⟩
  have v0 : ∀ a b, IsCoeffEqZeroPred12 C x ((0, a, 0, b) : ℕ × ℕ × ℕ × ℤ) = C.c a b - x (a, b) := fun a b => by
    simp [IsCoeffEqZeroPred12]
  have v1 : ∀ j i, IsCoeffEqZeroPred12 C x ((1, j, i, 0) : ℕ × ℕ × ℕ × ℤ) =
      (C.f j).coeff (-(i : ℤ)) - if i = j then 1 else 0 := fun j i => by simp [IsCoeffEqZeroPred12]
  have v2 : ∀ j i, IsCoeffEqZeroPred12 C x ((2, j, i, 0) : ℕ × ℕ × ℕ × ℤ) = (C.f j).coeff (-(i : ℤ)) := fun j i => by
    simp [IsCoeffEqZeroPred12]
  have v3 : ∀ k, IsCoeffEqZeroPred12 C x ((3, k, 0, 0) : ℕ × ℕ × ℕ × ℤ) =
      (C.f (C.top + 2 * g - k)).coeff (-(C.top : ℤ)) := fun k => by simp [IsCoeffEqZeroPred12]
  have matrix_linear_le_lem_1238 : ∀ i j n, IsCoeffEqZeroPred12 C x ((4, i, j, n) : ℕ × ℕ × ℕ × ℤ) = (C.IsCombinatoricsGraphLtPred14 i j).coeff n := fun i j n => by
    simp [IsCoeffEqZeroPred12]
  constructor
  · intro h
    have h0 : ∀ q ∈ matrixLinearDef_1230 g, (C.map ρ).c q.1 q.2 = ρ (x q) := fun q hq => by
      have := h _ (m0 q hq)
      rw [v0, map_sub, sub_eq_zero] at this
      rw [hc]; exact this
    have h1 : ∀ j ≤ 4 * g + 1, ∀ i ≤ 4 * g + 1, j ∉ (C.map ρ).card_le_of_prime_lem_16 → i ∉ (C.map ρ).card_le_of_prime_lem_16 →
        ((C.map ρ).f j).coeff (-(i : ℤ)) = if i = j then 1 else 0 := fun j hj i hi h_mem_hyp_3684 hiS => by
      rw [h_eq_hyp_986] at h_mem_hyp_3684 hiS
      have := h _ (m1 j (by omega) i (by omega) h_mem_hyp_3684 hiS)
      rw [v1, map_sub, sub_eq_zero] at this
      rw [hDf, this]
      split_ifs <;> simp
    have h2 : ∀ j < 2 * g, ∀ i ∈ S, j < i → ((C.map ρ).f j).coeff (-(i : ℤ)) = 0 := fun j hj i hiS hji => by
      have := h _ (log_sum_prod_exists_lem j hj i hiS hji)
      rw [v2] at this
      rw [hDf, this]
    have h4 : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, (C.map ρ).IsCombinatoricsGraphLtPred14 i j = 0 := by
      intro i hi j hj
      by_contra coeff_ne_zero_of_val_lem
      have h_step_hyp_30152 := h_step_hyp_44922 L g (C.map ρ) hg hT i hi j hj
      have hB : (ex (ex (4 * g)) : ℤ) ≤ IsCoreArithmeticLePred510 g := by exact_mod_cast core_arithmetic_le_lem_6490 g
      have hnz : ((C.map ρ).IsCombinatoricsGraphLtPred14 i j).coeff ((C.map ρ).IsCombinatoricsGraphLtPred14 i j).order ≠ 0 :=
        fun h0 => coeff_ne_zero_of_val_lem (HahnSeries.coeff_order_eq_zero.1 h0)
      set o := ((C.map ρ).IsCombinatoricsGraphLtPred14 i j).order with ho
      apply hnz
      rw [h_le_hyp_5952]
      rcases lt_or_ge o (-(IsCoreArithmeticLePred510 g : ℤ)) with hl | hl
      · rw [polynomial_rings_le_of_mvpoly_poly_lem_152 i hi j hj _ hl, map_zero]
      · have := h _ (val_fld_1812 i (by omega) j (by omega) o hl (by omega))
        rw [matrix_linear_le_lem_1238] at this
        exact this
    have hV : (C.map ρ).CoreArithmeticModelNs := h_le_hyp_5486 L g (C.map ρ) hg (by rw [h_eq_hyp_986]; exact hS) hT h1 h4
    have hE : (C.map ρ).PolynomialRingsNs34 := by
      intro j w hw
      by_cases h_mem_hyp_4124 : j ∈ (C.map ρ).card_le_of_prime_lem_16
      · rw [CoreArithmeticNs2430.c, hV.zero j h_mem_hyp_4124]; rfl
      obtain ⟨i, hi⟩ : ∃ i : ℕ, w - (j : ℤ) = -(i : ℤ) := ⟨(j - w).toNat, by omega⟩
      have hji : j < i := by omega
      rw [CoreArithmeticNs2430.c, hi]
      by_cases hig : i ∈ (C.map ρ).card_le_of_prime_lem_16
      · have hiS : i ∈ S := h_eq_hyp_986 ▸ hig
        exact h2 j (by have := (hS.2 i hiS).2; omega) i hiS hji
      · rw [hV.mvpoly_poly_submodule_exists_lem_28 j h_mem_hyp_4124 i hig]
        simp [show i ≠ j by omega]
    have hN : (C.map ρ).PolynomialRingsNs74 := by
      refine ⟨hT.base.2.2, fun k hk h_lt_hyp_224 => ?_⟩
      have := h _ (abelian_heights_eq_lem_2914 k hk (h_eq_hyp_986 ▸ h_lt_hyp_224))
      rw [v3] at this
      show ((C.map ρ).f (C.top + 2 * g - k)).coeff (-(C.top : ℤ)) = 0
      rw [hDf, this]
    exact ⟨C.map ρ, ⟨hV, hE, hN, h_eq_hyp_986⟩, h0⟩
  · rintro ⟨C', ⟨hV', h_exp_le_hyp_114, hN', hg'⟩, hc'⟩
    have hD := hu C' hV' hN' hg' hc'
    intro ω hω
    simp only [IsPolynomialRingsLtPred140, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_Icc] at hω
    rcases hω with ((((⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨p, hp, rfl⟩)
    · rw [v0, map_sub, ← hc, hD, hc' q hq, sub_self]
    · rw [v1, map_sub, ← hDf, hD, hV'.mvpoly_poly_submodule_exists_lem_28 _ (by rw [hg']; exact hp.2.1) _ (by rw [hg']; exact hp.2.2)]
      split_ifs <;> simp
    · rw [v2, ← hDf, hD]
      have := h_exp_le_hyp_114 p.1 ((p.1 : ℤ) - p.2) (by omega)
      simpa [CoreArithmeticNs2430.c] using this
    · rw [v3, ← hDf, show C.top = (C.map ρ).top from rfl, hD]
      exact hN'.2 k hk.1 (by rw [hg']; exact hk.2)
    · rw [matrix_linear_le_lem_1238, ← h_le_hyp_5952, hD, polynomial_rings_eq_zero_lem_94 h_step_hyp_41010 C' hV' h_exp_le_hyp_114 (by omega) (by omega)]
      rfl

theorem mvpoly_poly_ideal_eq_lem_58 : IsCoreArithmeticEqPred404 := by
  intro h_step_hyp_41010 h_step_hyp_62672 h_step_hyp_30772 h_step_hyp_33864 h_step_hyp_44922 h_le_hyp_5486 g N S co hg hS hinj matrix_linear_eq_lem_10524
  classical
  set I : Ideal (MvPolynomial (Option (Fin N)) ℤ) :=
    Ideal.span {MvPolynomial.C (small g : ℤ) * X none - 1} with hI
  let γ : Option (Fin N) → MvPolynomial (Option (Fin N)) ℤ ⧸ I := fun o => Ideal.Quotient.mk I (X o)
  have hγ : ∀ P, aeval γ P = Ideal.Quotient.mk I P := by
    intro P
    have h : (aeval γ : MvPolynomial (Option (Fin N)) ℤ →ₐ[ℤ] _) = Ideal.Quotient.mkₐ ℤ I :=
      MvPolynomial.algHom_ext fun o => by simp [γ]
    rw [h]
    rfl
  have hsurj : Function.Surjective (aeval γ : MvPolynomial (Option (Fin N)) ℤ → _ ⧸ I) := by
    intro a
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨P, hγ P⟩
  have ht : (small g : MvPolynomial (Option (Fin N)) ℤ ⧸ I) * γ none = 1 := by
    have h : MvPolynomial.C (small g : ℤ) * X none - 1 ∈ I := Ideal.subset_span rfl
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, sub_eq_zero] at h
    simpa using h
  let xR : ℕ × ℤ → MvPolynomial (Option (Fin N)) ℤ ⧸ I := fun q =>
    if h : q ∈ Set.range co then γ (some h.choose) else 0
  have hxR : ∀ p, xR (co p) = γ (some p) := by
    intro p
    have h : co p ∈ Set.range co := ⟨p, rfl⟩
    simp only [xR, h, ↓reduceDIte]
    rw [hinj h.choose_spec]
  obtain ⟨C, hCS, mvpoly_poly_coeff_eq_lem_106, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := h_step_hyp_33864 _ g S (γ none) xR hg hS ht
  obtain ⟨ν, h_le_hyp_8874, h_step_hyp_34864, hlift⟩ := h_step_hyp_62672.1 _ (Option (Fin N)) γ hsurj
  have h_le_hyp_538 : ∀ p, ν (xR p) ≤ 2 := by
    intro p
    simp only [xR]
    split_ifs
    · exact h_step_hyp_34864 _
    · simp
  obtain ⟨polynomial_rings_le_of_mvpoly_poly_lem_152, zmodDef_48⟩ := coeff_eq_zero_lem_30 h_step_hyp_30772 ν h_le_hyp_8874 hg S hS C hCS xR h_le_hyp_538 (supp_coeff_le_of_mvpoly_poly_lem_80 ν h_le_hyp_8874 (h_step_hyp_34864 none) h_le_hyp_538)
  set Ω := IsPolynomialRingsLtPred140 g S (IsCoreArithmeticLePred510 g)
  have ideal_mem_lem_130 : ∀ n, n ≤ ex n := fun n => by have := core_arithmetic_le_lem_1502 n; omega
  have hcard : Ω.card ≤ IsPolynomialRingsEqPred900 g := by
    refine (card_le_lem_128 hS ?_).trans (core_arithmetic_le_lem_314 hg)
    refine (polynomial_rings_le_lem_1466 g).trans ((ideal_mem_lem_130 _).trans ((ideal_mem_lem_130 _).trans ?_))
    unfold IsCoreArithmeticLePred510
    omega
  have hQ : ∀ ω, ∃ Q : MvPolynomial (Option (Fin N)) ℤ, ω ∈ Ω →
      Bounded2 (ex (IsCoreArithmeticLePred510 g) + 2) Q ∧ aeval γ Q = IsCoeffEqZeroPred12 C xR ω := by
    intro ω
    by_cases h : ω ∈ Ω
    · obtain ⟨Q, h_step_hyp_9322, h_le_hyp_5894⟩ := hlift _ _ (zmodDef_48 ω h)
      exact ⟨Q, fun _ => ⟨h_step_hyp_9322, h_le_hyp_5894⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Q hQ using hQ
  have hP : ∀ ω, ∃ P : MvPolynomial (Fin N) ℤ, ω ∈ Ω →
      Bounded2 (IsPolynomialRingsEqPred900 g) P ∧ ∀ (L : Type) [CommRing L] (x : Fin N → L) (t : L), (small g : L) * t = 1 →
        aeval x P = (small g : L) ^ (ex (IsCoreArithmeticLePred510 g) + 2) * aeval (fun o : Option (Fin N) => o.elim t x) (Q ω) := by
    intro ω
    by_cases h : ω ∈ Ω
    · obtain ⟨P, hP1, hP2⟩ := h_step_hyp_62672.2 (Fin N) (small g) _ (Q ω) (hQ ω h).1
      exact ⟨P, fun _ => ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 hP1 (core_arithmetic_le_lem_5118 hg), fun L _ x t ht => hP2 L x t ht⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose P hP using hP
  refine ⟨fun k => if h : k.1 < Ω.card then P (Ω.equivFin.symm ⟨k.1, h⟩) else 0, fun k => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact (hP _ (Ω.equivFin.symm ⟨k.1, h⟩).2).1
    · exact ⟨by simp, by simp⟩
  intro L _ _ x
  have hs : (small g : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hst : (small g : L) * (small g : L)⁻¹ = 1 := mul_inv_cancel₀ hs
  let ρ : (MvPolynomial (Option (Fin N)) ℤ ⧸ I) →+* L :=
    Ideal.Quotient.lift I (aeval fun o : Option (Fin N) => o.elim (small g : L)⁻¹ x).toRingHom (by
      intro a ha
      rw [hI, Ideal.mem_span_singleton'] at ha
      obtain ⟨b, rfl⟩ := ha
      simp [hst])
  have hρ : ∀ F : MvPolynomial (Option (Fin N)) ℤ, ρ (aeval γ F) = aeval (fun o : Option (Fin N) => o.elim (small g : L)⁻¹ x) F := by
    intro F
    rw [hγ]
    rfl
  have h_step_hyp_63056 : ∀ p, ρ (xR (co p)) = x p := by
    intro p
    rw [hxR]
    have h := hρ (X (some p))
    rw [aeval_X, aeval_X] at h
    exact h
  have key : (∀ k : Fin (IsPolynomialRingsEqPred900 g), aeval x (if h : k.1 < Ω.card then P (Ω.equivFin.symm ⟨k.1, h⟩) else 0) = 0) ↔
      ∀ ω ∈ Ω, ρ (IsCoeffEqZeroPred12 C xR ω) = 0 := by
    have hω : ∀ ω ∈ Ω, (aeval x (P ω) = 0 ↔ ρ (IsCoeffEqZeroPred12 C xR ω) = 0) := by
      intro ω h
      rw [(hP ω h).2 L x _ hst, ← (hQ ω h).2, hρ, mul_eq_zero]
      simp [hs]
    constructor
    · intro hk ω h
      have hi := (Ω.equivFin ⟨ω, h⟩).2
      have := hk ⟨_, hi.trans_le hcard⟩
      simp only [hi, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at this
      exact (hω ω h).1 this
    · intro hk k
      split_ifs with h
      · exact (hω _ (Ω.equivFin.symm ⟨k.1, h⟩).2).2 (hk _ (Ω.equivFin.symm ⟨k.1, h⟩).2)
      · simp
  rw [key, polynomial_rings_mem_of_coeff_lem_2 h_step_hyp_41010 h_step_hyp_44922 h_le_hyp_5486 hg hS C hCS xR ρ (mvpoly_poly_coeff_eq_lem_106 L ρ).1
    (fun C' h1 h2 h3 h4 => (mvpoly_poly_coeff_eq_lem_106 L ρ).2 C' inferInstance h1 h2 h3 h4) polynomial_rings_le_of_mvpoly_poly_lem_152]
  constructor
  · rintro ⟨C', hF, hc⟩
    refine ⟨C', hF, funext fun p => ?_⟩
    have hp : co p ∈ matrixLinearDef_1230 g := by
      rw [← Finset.mem_coe, ← matrix_linear_eq_lem_10524]
      exact ⟨p, rfl⟩
    simp only [CoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem]
    rw [hc _ hp, h_step_hyp_63056]
  · rintro ⟨C', hF, hc⟩
    refine ⟨C', hF, fun q hq => ?_⟩
    obtain ⟨p, rfl⟩ : q ∈ Set.range co := by
      rw [matrix_linear_eq_lem_10524]
      exact hq
    rw [h_step_hyp_63056, ← hc]
    rfl

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46

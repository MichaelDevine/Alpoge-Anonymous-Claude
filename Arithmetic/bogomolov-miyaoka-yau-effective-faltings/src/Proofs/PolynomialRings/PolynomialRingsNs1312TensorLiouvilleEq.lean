import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart3

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120.PolynomialRingsNs1312
open PolynomialRingsNs50

def IsTensorLiouvilleEqPred8 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun x := x.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero ρ.toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add ρ.toAddMonoidHom

theorem convex_measure_eq_lem_66 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (x : R⸨X⸩) :
    IsTensorLiouvilleEqPred8 ρ x = x.map ρ := rfl

theorem coeff_eq_lem_434 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (x : R⸨X⸩) (n : ℤ) :
    (IsTensorLiouvilleEqPred8 ρ x).coeff n = ρ (x.coeff n) := rfl

variable {L : Type} [Field L] (O : ValuationSubring L)

open Classical in
def coeffDef_62 (y : L⸨X⸩) : O⸨X⸩ where
  coeff n := if h : y.coeff n ∈ O then ⟨y.coeff n, h⟩ else 0
  isPWO_support' := y.isPWO_support.mono (by
    intro n hn
    simp only [Function.mem_support, ne_eq] at hn ⊢
    intro h0
    apply hn
    simp [h0]
    rfl)

theorem coeff_mem_lem_40 {y : L⸨X⸩} {n : ℤ} (h : y.coeff n ∈ O) : (coeffDef_62 O y).coeff n = ⟨y.coeff n, h⟩ := by
  simp [coeffDef_62, h]

theorem inj_eq_of_coeff_lem {y : L⸨X⸩} (h : ∀ n, y.coeff n ∈ O) : IsTensorLiouvilleEqPred8 O.subtype (coeffDef_62 O y) = y := by
  ext n
  rw [coeff_eq_lem_434, coeff_mem_lem_40 O (h n)]
  rfl

theorem inj_eq_lem_162 : Function.Injective (IsTensorLiouvilleEqPred8 O.subtype) := by
  intro x y hxy
  ext n
  have := congrArg (fun w : L⸨X⸩ => w.coeff n) hxy
  simp only [coeff_eq_lem_434] at this
  exact this

theorem mvpoly_poly_eq_lem_1552 {y : L⸨X⸩} : y ∈ (IsTensorLiouvilleEqPred8 O.subtype).range ↔ ∀ n, y.coeff n ∈ O := by
  constructor
  · rintro ⟨w, rfl⟩ n
    rw [coeff_eq_lem_434]
    exact (w.coeff n).2
  · intro h
    exact ⟨coeffDef_62 O y, inj_eq_of_coeff_lem O h⟩

theorem sum_eq_of_inj_lem {M N : Type} [AddCommMonoid M] [AddCommMonoid N] (φ : M →+ N)
    (hφ : Function.Injective φ) (f : ℕ → M) : φ (∑ᶠ i, f i) = ∑ᶠ i, φ (f i) := by
  by_cases hf : (Function.support f).Finite
  · exact φ.map_finsum hf
  · have hs : Function.support (fun i => φ (f i)) = Function.support f :=
      Function.support_comp_eq φ (fun {x} => ⟨fun h => hφ (h.trans φ.map_zero.symm), fun h => h ▸ φ.map_zero⟩) f
    rw [finsum_of_infinite_support hf, finsum_of_infinite_support (hs ▸ hf), φ.map_zero]

theorem polynomial_rings_mem_of_coeff_lem (cells : ConvexMeasureNs20) {g : ℕ} (D : CoreArithmeticNs2430 O g) (hD : D.CoreArithmeticModelNs) {y : L⸨X⸩}
    (hy : y ∈ (D.map O.subtype).ring) (h_mem_hyp_2612 : ∀ n, y.coeff n ∈ O) : coeffDef_62 O y ∈ D.ring := by
  have matrixLinearDef_486 := cells.core_arithmetic_eq_lem_24118.val_fld_5560
  have hDL : (D.map O.subtype).CoreArithmeticModelNs := ((matrixLinearDef_486 O g D hD).2.2.2.2.2.1 L O.subtype).1
  have h2 := ((matrixLinearDef_486 L g (D.map O.subtype) hDL).1 y).mp hy
  refine ((matrixLinearDef_486 O g D hD).1 (coeffDef_62 O y)).mpr (inj_eq_lem_162 O ?_)
  rw [inj_eq_of_coeff_lem O h_mem_hyp_2612]
  rw [show (IsTensorLiouvilleEqPred8 O.subtype) (∑ᶠ l : ℕ, (coeffDef_62 O y).coeff (-(l : ℤ)) • D.f l) =
      ∑ᶠ l : ℕ, IsTensorLiouvilleEqPred8 O.subtype ((coeffDef_62 O y).coeff (-(l : ℤ)) • D.f l) from
    sum_eq_of_inj_lem (IsTensorLiouvilleEqPred8 O.subtype).toAddMonoidHom (inj_eq_lem_162 O) _]
  conv_lhs => rw [h2]
  congr 1
  ext1 l
  ext n
  simp only [coeff_eq_lem_434, HahnSeries.coeff_smul,
    smul_eq_mul, map_mul, coeff_mem_lem_40 O (h_mem_hyp_2612 _)]
  rfl

theorem coeff_val_lt_of_mvpoly_poly_lem {a b : ℕ} {y z : L⸨X⸩} {F : MvPolynomial (Fin 2) L}
    (h_mem_hyp_2612 : ∀ n, y.coeff n ∈ O) (h_mem_hyp_2126 : ∀ n, z.coeff n ∈ O) (hF : IsMvpolyPolySuppEqZeroPred a b y z F)
    (h_step_hyp_47216 : ∀ m, m ≠ Finsupp.single 1 a → m ≠ Finsupp.single 0 b → O.valuation (F.coeff m) < 1) (n : ℤ) :
    O.valuation ((z ^ a - y ^ b).coeff n) < 1 := by
  set G := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hG
  have h_le_hyp_14450 : z ^ a - y ^ b = -MvPolynomial.aeval ![y, z] G := by
    rw [hG, map_add, map_sub, hF.1, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_sub]
    ring
  have h_cont_hyp_150 : ∀ d, O.valuation (G.coeff d) < 1 := by
    intro d
    by_cases hd : d ∈ G.support
    · have hw := hF.2 d hd
      have h1 : d ≠ Finsupp.single 1 a := by
        rintro rfl; simp at hw
      have h0 : d ≠ Finsupp.single 0 b := by
        rintro rfl; simp [mul_comm] at hw
      have : G.coeff d = F.coeff d := by
        simp [hG, MvPolynomial.coeff_X_pow, Ne.symm h1, Ne.symm h0]
      rw [this]; exact h_step_hyp_47216 d h1 h0
    · rw [MvPolynomial.notMem_support_iff.mp hd, map_zero]; exact zero_lt_one
  have hP : ∀ d : Fin 2 →₀ ℕ, ∀ n, (∏ i : Fin 2, (![y, z] i) ^ d i).coeff n ∈ O := by
    intro d
    rw [← mvpoly_poly_eq_lem_1552]
    refine Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _
    fin_cases i
    · exact (mvpoly_poly_eq_lem_1552 O).mpr h_mem_hyp_2612
    · exact (mvpoly_poly_eq_lem_1552 O).mpr h_mem_hyp_2126
  rw [h_le_hyp_14450, HahnSeries.coeff_neg, Valuation.map_neg, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    HahnSeries.coeff_sum]
  refine Valuation.map_sum_lt _ one_ne_zero fun d _ => ?_
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    Valuation.map_mul]
  calc O.valuation (G.coeff d) * O.valuation ((∏ i : Fin 2, (![y, z] i) ^ d i).coeff n)
      ≤ O.valuation (G.coeff d) * 1 :=
        mul_le_mul' le_rfl ((O.valuation_le_one_iff _).mpr (hP d n))
    _ < 1 := by rw [mul_one]; exact h_cont_hyp_150 d

theorem polynomial_rings_ne_zero_lem_6 {g : ℕ} (hs : IsUnit (small g : O)) (n : ℕ) (hn : 0 < n) (hn' : n ≤ 4 * g + 1) :
    (n : ResidueField O) ≠ 0 := by
  have hdvd : n ∣ small g := Nat.dvd_factorial hn (by
    calc n ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _)
  have hu : IsUnit (n : O) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hdvd) hs
  have := hu.map (residue O)
  rw [map_natCast] at this
  exact this.ne_zero

theorem inf_place_finrank_sum_exists_lem (cells : ConvexMeasureNs20) {g : ℕ} (D : CoreArithmeticNs2430 O g) (hD : D.CoreArithmeticModelNs) (Y : ℕ → L⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ (D.map O.subtype).ring ∧ CoreArithmeticEchelonNs2 j (Y j))
    (h_step_hyp_25902 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ n, (Y j).coeff n ∈ O)
    (F : ℕ → MvPolynomial (Fin 2) L)
    (hF : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      IsMvpolyPolySuppEqZeroPred j (j + 1) (Y j) (Y (j + 1)) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
        ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1) :
    ∃ Z : ℕ → (ResidueField O)⸨X⸩,
      (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Z j ∈ (D.map (residue O)).ring ∧ CoreArithmeticEchelonNs2 j (Z j)) ∧
      ∀ j ∈ Set.Icc (2 * g) (4 * g), Z (j + 1) ^ j = Z j ^ (j + 1) := by
  have matrixLinearDef_486 := cells.core_arithmetic_eq_lem_24118.val_fld_5560
  refine ⟨fun j => IsTensorLiouvilleEqPred8 (residue O) (coeffDef_62 O (Y j)), fun j hj => ⟨?_, ?_⟩, fun j hj => ?_⟩
  · exact ((matrixLinearDef_486 O g D hD).2.2.2.2.2.1 _ (residue O)).2.2.2.1 _ (polynomial_rings_mem_of_coeff_lem O cells D hD (hY j hj).1 (h_step_hyp_25902 j hj))
  · obtain ⟨h1, h0⟩ := (hY j hj).2
    refine ⟨?_, fun n hn => ?_⟩
    · rw [coeff_eq_lem_434, coeff_mem_lem_40 O (h_step_hyp_25902 j hj _)]
      have : (⟨(Y j).coeff (-(j : ℤ)), h_step_hyp_25902 j hj _⟩ : O) = 1 := Subtype.ext h1
      rw [this, map_one]
    · rw [coeff_eq_lem_434, coeff_mem_lem_40 O (h_step_hyp_25902 j hj _)]
      have : (⟨(Y j).coeff n, h_step_hyp_25902 j hj _⟩ : O) = 0 := Subtype.ext (h0 n hn)
      rw [this, map_zero]
  · have h_mem_hyp_632 : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
    have hj1 : j + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by have := hj.1; omega, by have := hj.2; omega⟩
    obtain ⟨hrel, -, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := hF j hj
    have core_arithmetic_eq_lem_15176 := coeff_val_lt_of_mvpoly_poly_lem O (h_step_hyp_25902 j h_mem_hyp_632) (h_step_hyp_25902 _ hj1) hrel polynomial_rings_eq_of_mvpoly_poly_lem_560
    rw [← sub_eq_zero, ← map_pow, ← map_pow, ← map_sub]
    ext n
    rw [coeff_eq_lem_434, HahnSeries.coeff_zero, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    have he : IsTensorLiouvilleEqPred8 O.subtype (coeffDef_62 O (Y (j + 1)) ^ j - coeffDef_62 O (Y j) ^ (j + 1)) =
        Y (j + 1) ^ j - Y j ^ (j + 1) := by
      rw [map_sub, map_pow, map_pow, inj_eq_of_coeff_lem O (h_step_hyp_25902 j h_mem_hyp_632), inj_eq_of_coeff_lem O (h_step_hyp_25902 _ hj1)]
    have := core_arithmetic_eq_lem_15176 n
    rw [← he, coeff_eq_lem_434] at this
    exact this

end Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120.PolynomialRingsNs1312

import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56
import Proofs.MatrixLinear.MatrixLinearNs2618SuppCoeffEq
import Proofs.PolynomialRings.PolynomialRingsNs716CoeffEqZero
import Proofs.PolynomialRings.PolynomialRingsNs2084MvpolyPolySupp
import Proofs.LinearRecurrence.LinearRecurrenceNs126FinrankSumEq

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
open Arithmetic2.MilnorWood.Genus MvPolynomial PolynomialRingsNs716 PolynomialRingsNs2084 LinearRecurrenceNs126

variable {R : Type} [CommRing R]

private theorem polynomial_rings_le_lem_392 {a b : ℕ} {m : Fin 2 →₀ ℕ} (h : m 0 * a + m 1 * b < a * b) : m 1 < a := by
  by_contra hc
  push Not at hc
  have : a * b ≤ m 1 * b := Nat.mul_le_mul_right b hc
  nlinarith [Nat.zero_le (m 0 * a)]

private theorem supp_coeff_mem_of_mvpoly_poly_lem_70 {a b : ℕ} {G : MvPolynomial (Fin 2) R}
    (hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) G.support) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ G.support) :
    ∑ m' ∈ G.support with m' 0 * a + m' 1 * b = m 0 * a + m 1 * b, G.coeff m' = G.coeff m := by
  refine Finset.sum_eq_single_of_mem m (Finset.mem_filter.2 ⟨hm, rfl⟩) fun m' hm' coeff_ne_zero_of_val_lem => ?_
  rw [Finset.mem_filter] at hm'
  exact absurd (hinj hm'.1 hm hm'.2) coeff_ne_zero_of_val_lem

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_888 {a b : ℕ} {y z : R⸨X⸩} (hab : a.Coprime b) (hy : CoreArithmeticEchelonNs2 a y)
    (hz : CoreArithmeticEchelonNs2 b z) {F F' : MvPolynomial (Fin 2) R} (hF : IsMvpolyPolySuppEqZeroPred a b y z F)
    (hF' : IsMvpolyPolySuppEqZeroPred a b y z F') : F = F' := by
  have key : F - F' = (F - X 1 ^ a + X 0 ^ b) - (F' - X 1 ^ a + X 0 ^ b) := by ring
  have hsupp : ∀ m ∈ (F - F').support, m 1 < a := by
    intro m hm
    rw [key] at hm
    rcases Finset.mem_union.1 (MvPolynomial.support_sub _ _ _ hm) with h | h
    · exact polynomial_rings_le_lem_392 (hF.2 m h)
    · exact polynomial_rings_le_lem_392 (hF'.2 m h)
  have h0 := polynomial_rings_eq_zero_of_mvpoly_poly_lem_2 hy hz ((abs_lt_of_coprime_lem hab).mono hsupp)
    (by rw [map_sub, hF.1, hF'.1, sub_zero])
  exact sub_eq_zero.1 h0

private theorem coeff_mem_of_mvpoly_poly_lem_6 {a b : ℕ} {y z : R⸨X⸩} (hab : a.Coprime b) (hy : CoreArithmeticEchelonNs2 a y)
    (hz : CoreArithmeticEchelonNs2 b z) {F : MvPolynomial (Fin 2) R} (S : Subring R) (hF : IsMvpolyPolySuppEqZeroPred a b y z F)
    (hyS : IsCoeffLePred16 (S : Set R) a (a * b) y) (h_step_hyp_3496 : IsCoeffLePred16 (S : Set R) b (a * b) z)
    (m : Fin 2 →₀ ℕ) : F.coeff m ∈ S := by
  set L := F - X 1 ^ a + X 0 ^ b with hL
  have prop_fld_480 : F = L + X 1 ^ a - X 0 ^ b := by rw [hL]; ring
  have h_step_hyp_18768 : ∀ m : Fin 2 →₀ ℕ, (∀ n < -((m 0 * a + m 1 * b : ℕ) : ℤ), (y ^ m 0 * z ^ m 1).coeff n = 0) ∧
      (y ^ m 0 * z ^ m 1).coeff (-((m 0 * a + m 1 * b : ℕ) : ℤ)) = 1 ∧
      IsCoeffLePred16 (S : Set R) (m 0 * a + m 1 * b) (a * b) (y ^ m 0 * z ^ m 1) := by
    intro m
    have h1 := coeff_abs_eq_lem_8 hy (m 0)
    have h2 := coeff_abs_eq_lem_8 hz (m 1)
    have h12 := MatrixLinearNs2618.core_arithmetic_prop_lem_2280 h1 h2
    exact ⟨h12.2, h12.1, polynomial_rings_prop_of_coeff_lem_16 S h1.2 h2.2 (polynomial_rings_prop_of_coeff_lem_8 S hy.2 hyS _) (polynomial_rings_prop_of_coeff_lem_8 S hz.2 h_step_hyp_3496 _)⟩
  have h_poly_hyp_84 : aeval ![y, z] L = y ^ b - z ^ a := by
    rw [hL, map_add, map_sub, hF.1]
    simp only [map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) L.support :=
    (abs_lt_of_coprime_lem hab).mono (fun m hm => polynomial_rings_le_lem_392 (hF.2 m hm))
  have h_finrank_le_hyp_28 : ∀ k, ∀ m ∈ L.support, a * b - (m 0 * a + m 1 * b) = k → L.coeff m ∈ S := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro m hm hk
    have h_lt_hyp_1256 : m 0 * a + m 1 * b < a * b := hF.2 m hm
    set w := m 0 * a + m 1 * b with hw
    have hsum := supp_coeff_mem_of_mvpoly_poly_lem_38 y z L (-(w : ℤ))
    rw [← Finset.add_sum_erase _ _ hm, (h_step_hyp_18768 m).2.1, mul_one, h_poly_hyp_84] at hsum
    have hlhs : (y ^ b - z ^ a).coeff (-(w : ℤ)) ∈ S := by
      rw [HahnSeries.coeff_sub]
      have e : ((a * b - w : ℕ) : ℤ) - ((b * a : ℕ) : ℤ) = -(w : ℤ) := by
        rw [Nat.cast_sub h_lt_hyp_1256.le]; push_cast; ring
      have e' : ((a * b - w : ℕ) : ℤ) - ((a * b : ℕ) : ℤ) = -(w : ℤ) := by
        rw [Nat.cast_sub h_lt_hyp_1256.le]; push_cast; ring
      have h1 := polynomial_rings_prop_of_coeff_lem_8 S hy.2 hyS b (a * b - w) (Nat.sub_le _ _)
      have h2 := polynomial_rings_prop_of_coeff_lem_8 S hz.2 h_step_hyp_3496 a (a * b - w) (Nat.sub_le _ _)
      rw [e] at h1
      rw [e'] at h2
      exact S.sub_mem h1 h2
    have h_prod_mem_hyp_4 : ∑ m' ∈ L.support.erase m, L.coeff m' * (y ^ m' 0 * z ^ m' 1).coeff (-(w : ℤ)) ∈ S := by
      refine S.sum_mem fun m' hm' => ?_
      obtain ⟨coeff_ne_zero_of_val_lem, hm'⟩ := Finset.mem_erase.1 hm'
      set w' := m' 0 * a + m' 1 * b with hw'
      rcases lt_trichotomy w' w with hlt | heq | hgt
      · rw [(h_step_hyp_18768 m').1 _ (by omega), mul_zero]
        exact S.zero_mem
      · exact absurd (hinj hm' hm heq) coeff_ne_zero_of_val_lem
      · have h_lt_hyp_110 : w' < a * b := hF.2 m' hm'
        refine S.mul_mem (ih _ (by omega) m' hm' rfl) ?_
        have h3 := (h_step_hyp_18768 m').2.2 (w' - w) (by omega)
        have e : ((w' - w : ℕ) : ℤ) - (w' : ℤ) = -(w : ℤ) := by
          rw [Nat.cast_sub hgt.le]; ring
        rw [e] at h3
        exact h3
    have : L.coeff m = (y ^ b - z ^ a).coeff (-(w : ℤ)) -
        ∑ m' ∈ L.support.erase m, L.coeff m' * (y ^ m' 0 * z ^ m' 1).coeff (-(w : ℤ)) := by
      rw [hsum]; ring
    rw [this]
    exact S.sub_mem hlhs h_prod_mem_hyp_4
  have h_step_hyp_43654 : ∀ m, L.coeff m ∈ S := by
    intro m
    by_cases hm : m ∈ L.support
    · exact h_finrank_le_hyp_28 _ m hm rfl
    · rw [MvPolynomial.notMem_support_iff.1 hm]
      exact S.zero_mem
  rw [prop_fld_480, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow, coeff_X_pow]
  refine S.sub_mem (S.add_mem (h_step_hyp_43654 m) ?_) ?_ <;> split_ifs
  all_goals first | exact S.one_mem | exact S.zero_mem

private theorem polynomial_rings_dvd_of_mvpoly_poly_lem_32 {a b : ℕ} {y z : R⸨X⸩} (hb : 0 < b) (hab : a.Coprime b)
    (hy : CoreArithmeticEchelonNs2 a y) (hz : CoreArithmeticEchelonNs2 b z) {F G : MvPolynomial (Fin 2) R} (hF : IsMvpolyPolySuppEqZeroPred a b y z F)
    (hG : aeval ![y, z] G = 0) : F ∣ G := by
  obtain ⟨Q, H, h_le_hyp_3070, hH⟩ := mvpoly_poly_supp_lt_lem (a := a) hb hF.2 G
  have h_ne_zero_hyp_280 : H = 0 := polynomial_rings_eq_zero_of_mvpoly_poly_lem_2 hy hz ((abs_lt_of_coprime_lem_2 hab).mono hH) (by
    have := congrArg (aeval ![y, z]) h_le_hyp_3070
    rw [map_add, map_mul, hF.1, zero_mul, zero_add, hG] at this
    exact this.symm)
  exact ⟨Q, by rw [h_le_hyp_3070, h_ne_zero_hyp_280, add_zero]⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1066 [Nontrivial R] {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) {y z : R⸨X⸩}
    (hy : CoreArithmeticEchelonNs2 a y) (hz : CoreArithmeticEchelonNs2 b z) {L : MvPolynomial (Fin 2) R} (hL : ∀ m ∈ L.support, m 1 < a)
    (h : aeval ![y, z] (X 1 ^ a + L) = 0) : IsMvpolyPolySuppEqZeroPred a b y z (X 1 ^ a + L) := by
  refine ⟨h, ?_⟩
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) L.support :=
    (abs_lt_of_coprime_lem hab).mono hL
  have h_lt_hyp_154 : aeval ![y, z] L = -(z ^ a) := by
    rw [map_add] at h
    simp only [map_pow, aeval_X, Matrix.cons_val_one] at h
    exact eq_neg_of_add_eq_zero_right h
  have hza : CoreArithmeticEchelonNs2 (a * b) (z ^ a) := coeff_abs_eq_lem_8 hz a
  have hle : ∀ m ∈ L.support, m 0 * a + m 1 * b ≤ a * b := by
    by_contra hc
    push Not at hc
    obtain ⟨m, hm, hlt⟩ := hc
    obtain ⟨m₀, hm₀, hsup⟩ := Finset.exists_mem_eq_sup L.support ⟨m, hm⟩
      (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b)
    have hmax : ∀ m' ∈ L.support, m' 0 * a + m' 1 * b ≤ m₀ 0 * a + m₀ 1 * b := fun m' hm' =>
      hsup ▸ Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) hm'
    have h_eq_hyp_6070 : a * b < m₀ 0 * a + m₀ 1 * b := lt_of_lt_of_le hlt (hmax m hm)
    obtain ⟨-, htop⟩ := supp_coeff_eq_zero_of_mvpoly_poly_lem_4 hy hz L hmax
    rw [supp_coeff_mem_of_mvpoly_poly_lem_70 hinj hm₀, h_lt_hyp_154, HahnSeries.coeff_neg, hza.2 _ (by push_cast; omega), neg_zero] at htop
    exact (MvPolynomial.mem_support_iff.1 hm₀) htop.symm
  obtain ⟨-, htop⟩ := supp_coeff_eq_zero_of_mvpoly_poly_lem_4 (N := a * b) hy hz L hle
  rw [h_lt_hyp_154, HahnSeries.coeff_neg, show (-((a * b : ℕ) : ℤ)) = -((a * b : ℕ) : ℤ) from rfl, hza.1] at htop
  set coreArithmeticDef_2492 : Fin 2 →₀ ℕ := Finsupp.single 0 b with hmb
  have h_step_hyp_9784 : coreArithmeticDef_2492 0 = b := by simp [hmb]
  have h_step_hyp_6394 : coreArithmeticDef_2492 1 = 0 := by simp [hmb]
  have h_step_hyp_61052 : coreArithmeticDef_2492 0 * a + coreArithmeticDef_2492 1 * b = a * b := by rw [h_step_hyp_9784, h_step_hyp_6394]; ring
  have h_supp_mem_hyp_2 : coreArithmeticDef_2492 ∈ L.support := by
    by_contra hc
    rw [Finset.sum_eq_zero] at htop
    · exact one_ne_zero (neg_eq_zero.1 htop)
    intro m' hm'
    rw [Finset.mem_filter] at hm'
    exact absurd (abs_lt_of_coprime_lem hab (hL m' hm'.1) (show coreArithmeticDef_2492 1 < a by rw [h_step_hyp_6394]; exact ha) (hm'.2.trans h_step_hyp_61052.symm)
      ▸ hm'.1) hc
  have h_step_hyp_40776 : L.coeff coreArithmeticDef_2492 = -1 := by
    rw [← h_step_hyp_61052, supp_coeff_mem_of_mvpoly_poly_lem_70 hinj h_supp_mem_hyp_2] at htop
    rw [← htop]
  intro m hm
  have e : X 1 ^ a + L - X 1 ^ a + X 0 ^ b = L + X 0 ^ b := by ring
  rw [e, MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow] at hm
  by_cases hmm : coreArithmeticDef_2492 = m
  · subst hmm
    rw [h_step_hyp_40776] at hm
    simp [hmb] at hm
  · have hc : ¬ (Finsupp.single 0 b = m) := fun h' => hmm (hmb.trans h')
    simp only [hc, ↓reduceIte, add_zero] at hm
    have h_log_supp_eq_hyp_4 : m ∈ L.support := MvPolynomial.mem_support_iff.2 hm
    refine lt_of_le_of_ne (hle m h_log_supp_eq_hyp_4) fun heq => hmm ?_
    exact (abs_lt_of_coprime_lem hab (hL m h_log_supp_eq_hyp_4) (show coreArithmeticDef_2492 1 < a by rw [h_step_hyp_6394]; exact ha) (heq.trans h_step_hyp_61052.symm)).symm

private def IsTensorLiouvilleEqPred8 {K : Type} [CommRing K] (ρ : R →+* K) : R⸨X⸩ →+* K⸨X⸩ where
  toFun x := x.map ρ
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := HahnSeries.map_mul (x := x) (y := y) ρ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private theorem coeff_eq_lem_234 {K : Type} [CommRing K] (ρ : R →+* K) (x : R⸨X⸩) (n : ℤ) :
    (IsTensorLiouvilleEqPred8 ρ x).coeff n = ρ (x.coeff n) := rfl

private theorem polynomial_rings_prop_lem_786 {K : Type} [CommRing K] (ρ : R →+* K) {k : ℕ} {y : R⸨X⸩} (hy : CoreArithmeticEchelonNs2 k y) :
    CoreArithmeticEchelonNs2 k (IsTensorLiouvilleEqPred8 ρ y) :=
  ⟨by rw [coeff_eq_lem_234, hy.1, map_one], fun n hn => by rw [coeff_eq_lem_234, hy.2 n hn, map_zero]⟩

private theorem mvpoly_poly_eq_lem_1858 {K : Type} [CommRing K] (ρ : R →+* K) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R) :
    IsTensorLiouvilleEqPred8 ρ (aeval ![y, z] F) = aeval ![IsTensorLiouvilleEqPred8 ρ y, IsTensorLiouvilleEqPred8 ρ z] (MvPolynomial.map ρ F) := by
  have h1 : (IsTensorLiouvilleEqPred8 ρ).comp (algebraMap R R⸨X⸩) = (algebraMap K K⸨X⸩).comp ρ := by
    refine RingHom.ext fun c => ?_
    simp only [RingHom.comp_apply, matrix_linear_le_lem_1900]
    refine HahnSeries.ext (funext fun n => ?_)
    rw [coeff_eq_lem_234]
    by_cases hn : n = 0
    · subst hn
      simp
    · simp [HahnSeries.coeff_single_of_ne hn]
  have h2 : (fun i => IsTensorLiouvilleEqPred8 ρ (![y, z] i)) = ![IsTensorLiouvilleEqPred8 ρ y, IsTensorLiouvilleEqPred8 ρ z] := by
    funext i
    fin_cases i <;> rfl
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂, h1, h2]

private theorem polynomial_rings_exists_of_mvpoly_poly_lem_4 {K : Type} [CommRing K] (ρ : R →+* K) (hρ : Function.Injective ρ)
    {a b : ℕ} (hab : a.Coprime b) {y z : R⸨X⸩} (hy : CoreArithmeticEchelonNs2 a y) (hz : CoreArithmeticEchelonNs2 b z)
    {CoreArithmeticStruct312 : MvPolynomial (Fin 2) K} (h_step_hyp_24142 : IsMvpolyPolySuppEqZeroPred a b (IsTensorLiouvilleEqPred8 ρ y) (IsTensorLiouvilleEqPred8 ρ z) CoreArithmeticStruct312) :
    ∃ F, IsMvpolyPolySuppEqZeroPred a b y z F := by
  have h_step_hyp_40776 : ∀ m, CoreArithmeticStruct312.coeff m ∈ ρ.range := coeff_mem_of_mvpoly_poly_lem_6 hab (polynomial_rings_prop_lem_786 ρ hy)
    (polynomial_rings_prop_lem_786 ρ hz) ρ.range h_step_hyp_24142 (fun w _ => ⟨_, (coeff_eq_lem_234 ρ y _).symm⟩)
    (fun w _ => ⟨_, (coeff_eq_lem_234 ρ z _).symm⟩)
  obtain ⟨F, hF⟩ : CoreArithmeticStruct312 ∈ Set.range (MvPolynomial.map ρ) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact h_step_hyp_40776 m
  have h_inj_hyp_272 : Function.Injective (IsTensorLiouvilleEqPred8 ρ) := by
    intro x x' hxx
    ext n
    exact hρ (by rw [← coeff_eq_lem_234, ← coeff_eq_lem_234, hxx])
  refine ⟨F, h_inj_hyp_272 ?_, fun m hm => h_step_hyp_24142.2 m ?_⟩
  · rw [mvpoly_poly_eq_lem_1858, hF, h_step_hyp_24142.1, map_zero]
  · have e : MvPolynomial.map ρ (F - X 1 ^ a + X 0 ^ b) = CoreArithmeticStruct312 - X 1 ^ a + X 0 ^ b := by
      simp [hF]
    rw [← e, MvPolynomial.support_map_of_injective _ hρ]
    exact hm

private theorem polynomial_rings_exists_of_coprime_lem_4 (val_fld_5560 : MatrixLinearNs1716) (val_fld_5536 : MatrixLinearNs2088) [IsDomain R] {a b : ℕ}
    (ha : 0 < a) (hab : a.Coprime b) {y z : R⸨X⸩} (hy : CoreArithmeticEchelonNs2 a y) (hz : CoreArithmeticEchelonNs2 b z) {g : ℕ}
    (C : CoreArithmeticNs2430 R g) (hC : C.CoreArithmeticModelNs) (h_step_hyp_36306 : y ∈ C.ring) (hzC : z ∈ C.ring) : ∃ F, IsMvpolyPolySuppEqZeroPred a b y z F := by
  let ρ : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hρ : Function.Injective ρ := IsFractionRing.injective R (FractionRing R)
  obtain ⟨InfPlacePrimeCardStruct, -, -, hmem, -⟩ := (val_fld_5560 R g C hC).2.2.2.2.2.1 (FractionRing R) ρ
  have h_eq_hyp_3718 := ((val_fld_5536 (FractionRing R) g (C.map ρ).ring).2 (C.map ρ) InfPlacePrimeCardStruct rfl).2.2
  let y' : (C.map ρ).ring := ⟨IsTensorLiouvilleEqPred8 ρ y, hmem y h_step_hyp_36306⟩
  let z' : (C.map ρ).ring := ⟨IsTensorLiouvilleEqPred8 ρ z, hmem z hzC⟩
  obtain ⟨hfin, hrank⟩ := h_eq_hyp_3718 a y' (polynomial_rings_prop_lem_786 ρ hy) ha
  obtain ⟨L, hL, h_le_hyp_5712⟩ := mvpoly_poly_eq_zero_of_finrank_lem_2 (C.map ρ).ring y' z' a hfin hrank
  exact polynomial_rings_exists_of_mvpoly_poly_lem_4 ρ hρ hab hy hz
    (polynomial_rings_prop_of_mvpoly_poly_lem_1066 ha hab (polynomial_rings_prop_lem_786 ρ hy) (polynomial_rings_prop_lem_786 ρ hz) hL h_le_hyp_5712)

theorem ArtinGaloisNs1642 : IsCoreArithmeticEqPred2476 := by
  intro val_fld_5560 val_fld_5536 R _ a b y z ha hb hab hy hz
  exact ⟨fun F F' hF hF' => polynomial_rings_eq_of_mvpoly_poly_lem_888 hab hy hz hF hF',
    fun F S hF hyS h_step_hyp_3496 m => coeff_mem_of_mvpoly_poly_lem_6 hab hy hz S hF hyS h_step_hyp_3496 m,
    fun F G hF hG => polynomial_rings_dvd_of_mvpoly_poly_lem_32 hb hab hy hz hF hG,
    fun g C hdom hC h_step_hyp_36306 hzC => by
      have := hdom
      exact polynomial_rings_exists_of_coprime_lem_4 val_fld_5560 val_fld_5536 ha hab hy hz C hC h_step_hyp_36306 hzC⟩

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50

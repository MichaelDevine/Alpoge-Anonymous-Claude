import Mathlib
import Proofs.AbelianHeights.XMvpolyPolyStruct20
import Proofs.CoreArithmetic.ECoreArithmeticEqPart12
import Proofs.PolynomialRings.PolynomialRingsNs2094SumLt90
import Proofs.PolynomialRings.PolynomialRingsNs1158LinearRecurrenceNs128
import Proofs.PolynomialRings.PolynomialRingsNs1158SuppCoeffMem
import Proofs.PolynomialRings.PolynomialRingsNs1158TotDegLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.X.PolynomialRingsNs1158

open MvPolynomial AbelianHeightsNs446.G AbelianHeightsNs446.E

theorem polynomial_rings_le_lem_1894 (d z : ℕ) (hd : 1024 ≤ d) (hz : z ≤ 10) :
    2 ^ ((d ^ 43 + 1) ^ 11) * ((mvpolyPolyDef_1386 d + 1) * ((d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 *
      IsWittSubspaceExistsPred74 z d (3 * d ^ 28 + 1) (d ^ 31))) ≤ 2 ^ (d ^ 892) := by
  have has_deriv_eq_lem_62 : d ≤ 2 ^ d := (Nat.lt_two_pow_self).le
  have h_step_hyp_30480 : 1 ≤ d := by omega
  have hk : mvpolyPolyDef_1386 d ≤ d ^ 14 := by
    unfold mvpolyPolyDef_1386 rho
    have : 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    calc 11 ^ 10 * d ^ 10 ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ this
      _ = d ^ 14 := by ring
  have h_card_le_hyp_420 : mvpolyPolyDef_1386 d * (3 * d ^ 28 + 1) + 1 ≤ d ^ 42 := by
    unfold mvpolyPolyDef_1386 rho
    have h4 : 4 * 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    have h_eq_hyp_7938 : 1 ≤ d ^ 28 := Nat.one_le_pow _ _ (by omega)
    have : 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 1 ≤ 4 * 11 ^ 10 * d ^ 38 := by
      have h_step_hyp_48100 : 1 ≤ 11 ^ 10 * d ^ 10 := Nat.one_le_iff_ne_zero.2 (by positivity)
      have h2 : 2 ≤ d ^ 28 := le_trans (by omega) (Nat.le_self_pow (by norm_num) d)
      calc 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 1
          ≤ 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 11 ^ 10 * d ^ 10 := by omega
        _ = 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 2) := by ring
        _ ≤ 11 ^ 10 * d ^ 10 * (4 * d ^ 28) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * 11 ^ 10 * d ^ 38 := by ring
    calc _ ≤ 4 * 11 ^ 10 * d ^ 38 := this
      _ ≤ d ^ 4 * d ^ 38 := Nat.mul_le_mul_right _ h4
      _ = d ^ 42 := by ring
  have h_le_hyp_10204 : d ^ 14 * (3 * d ^ 28 + 1) + 1 ≤ 4 * d ^ 42 := by
    have : d ^ 14 < d ^ 42 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    rw [show d ^ 14 * (3 * d ^ 28 + 1) = 3 * d ^ 42 + d ^ 14 by ring]
    omega
  have h_le_hyp_1094 : polynomialRingsDef_1036 z d (3 * d ^ 28 + 1) ≤ d ^ 435 := by
    unfold polynomialRingsDef_1036
    have h1 : (mvpolyPolyDef_1386 d * (3 * d ^ 28 + 1) + 1) ^ z ≤ d ^ 420 := by
      calc _ ≤ (d ^ 42) ^ z := Nat.pow_le_pow_left h_card_le_hyp_420 z
        _ ≤ (d ^ 42) ^ 10 := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hz
        _ = d ^ 420 := by ring
    have h2 : mvpolyPolyDef_1386 d + 1 ≤ d ^ 14 := by
      unfold mvpolyPolyDef_1386 rho
      have : 11 ^ 10 * d ^ 10 + 1 ≤ 2 * 11 ^ 10 * d ^ 10 := by
        have : 1 ≤ d ^ 10 := Nat.one_le_pow _ _ (by omega); nlinarith
      have h4 : 2 * 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
      calc _ ≤ 2 * 11 ^ 10 * d ^ 10 := this
        _ ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ h4
        _ = d ^ 14 := by ring
    have h3 : 10 * (d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 ≤ d ^ 423 := by
      have h5 : 10 * 4 ^ 10 ≤ d ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 3)
      calc _ ≤ 10 * (4 * d ^ 42) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h_le_hyp_10204 10)
        _ = 10 * 4 ^ 10 * d ^ 420 := by ring
        _ ≤ d ^ 3 * d ^ 420 := Nat.mul_le_mul_right _ h5
        _ = d ^ 423 := by ring
    have core_arithmetic_eq_lem_23628 : d ^ 423 ≤ d ^ 434 := Nat.pow_le_pow_right h_step_hyp_30480 (by norm_num)
    have e : d ^ 435 = d * d ^ 434 := by ring
    calc _ ≤ d ^ 420 * d ^ 14 + d ^ 423 := Nat.add_le_add (Nat.mul_le_mul h1 h2) h3
      _ = d ^ 434 + d ^ 423 := by ring
      _ ≤ d ^ 435 := by
        have : 2 * d ^ 434 ≤ d * d ^ 434 := Nat.mul_le_mul_right _ (by omega)
        rw [e]; omega
  have hB : IsWittSubspaceExistsPred74 z d (3 * d ^ 28 + 1) (d ^ 31) ≤ 2 ^ (d ^ 871) := by
    unfold IsWittSubspaceExistsPred74
    apply Nat.pow_le_pow_right (by norm_num)
    have h1 : 2 * (d ^ 31 * mvpolyPolyDef_1386 d) ≤ d ^ 46 := by
      calc _ ≤ 2 * (d ^ 31 * d ^ 14) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk)
        _ = 2 * d ^ 45 := by ring
        _ ≤ d * d ^ 45 := Nat.mul_le_mul_right _ (by omega)
        _ = d ^ 46 := by ring
    have h2 : d ^ 46 ≤ d ^ 435 := Nat.pow_le_pow_right h_step_hyp_30480 (by norm_num)
    have e : d ^ 436 = d * d ^ 435 := by ring
    calc _ ≤ d ^ 435 * (d ^ 46 + d ^ 435) := Nat.mul_le_mul h_le_hyp_1094 (Nat.add_le_add h1 h_le_hyp_1094)
      _ ≤ d ^ 435 * d ^ 436 := Nat.mul_le_mul_left _ (by rw [e]; nlinarith)
      _ = d ^ 871 := by ring
  have hc1 : (d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 ≤ 2 ^ (d ^ 2) := by
    have : 4 * d ^ 42 ≤ 2 ^ (d * 43) := by
      have h := polynomial_rings_le_lem_654 has_deriv_eq_lem_62 43
      have e : d ^ 43 = d * d ^ 42 := by ring
      have : 4 * d ^ 42 ≤ d ^ 43 := by rw [e]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    refine (polynomial_rings_le_lem_654 (h_le_hyp_10204.trans this) 10).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    nlinarith
  have norm_le_lem_26 : mvpolyPolyDef_1386 d + 1 ≤ 2 ^ (d ^ 2) := by
    have h := polynomial_rings_le_lem_654 has_deriv_eq_lem_62 14
    have : mvpolyPolyDef_1386 d + 1 ≤ 2 ^ (d * 14) := by
      have h_norm_lt_hyp_10 : d ^ 14 ≤ 2 ^ (d * 14) := h
      have : mvpolyPolyDef_1386 d < d ^ 14 := by
        unfold mvpolyPolyDef_1386 rho
        have : 11 ^ 10 < d ^ 4 := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_left hd 4)
        calc 11 ^ 10 * d ^ 10 < d ^ 4 * d ^ 10 :=
              Nat.mul_lt_mul_of_pos_right this (pow_pos (by omega) _)
          _ = d ^ 14 := by ring
      omega
    exact polynomial_rings_le_lem_1392 this (by nlinarith)
  have hG : (d ^ 43 + 1) ^ 11 ≤ d ^ 484 := by
    have : d ^ 43 + 1 ≤ d ^ 44 := by
      have e : d ^ 44 = d * d ^ 43 := by ring
      have : 1 ≤ d ^ 43 := Nat.one_le_pow _ _ (by omega)
      rw [e]; nlinarith
    calc _ ≤ (d ^ 44) ^ 11 := Nat.pow_le_pow_left this 11
      _ = d ^ 484 := by ring
  calc 2 ^ ((d ^ 43 + 1) ^ 11) * ((mvpolyPolyDef_1386 d + 1) * ((d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 *
        IsWittSubspaceExistsPred74 z d (3 * d ^ 28 + 1) (d ^ 31)))
      ≤ 2 ^ (d ^ 484) * (2 ^ (d ^ 2) * (2 ^ (d ^ 2) * 2 ^ (d ^ 871))) := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hG)
        exact Nat.mul_le_mul norm_le_lem_26 (Nat.mul_le_mul hc1 hB)
    _ = 2 ^ (d ^ 484 + d ^ 2 + d ^ 2 + d ^ 871) := by rw [pow_add, pow_add, pow_add]; ring
    _ ≤ 2 ^ (d ^ 892) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have h1 : d ^ 2 ≤ d ^ 871 := Nat.pow_le_pow_right h_step_hyp_30480 (by norm_num)
        have h2 : d ^ 484 ≤ d ^ 871 := Nat.pow_le_pow_right h_step_hyp_30480 (by norm_num)
        have h3 : d ^ 871 ≤ d ^ 891 := Nat.pow_le_pow_right h_step_hyp_30480 (by norm_num)
        have e : d ^ 892 = d * d ^ 891 := by ring
        rw [e]; nlinarith

theorem polynomial_rings_le_lem_76 (d : ℕ) (hd : 1024 ≤ d) : d ^ 14 * (3 * d ^ 28 + 1) + mvpolyPolyDef_1386 d ≤ d ^ 43 := by
  have hk : mvpolyPolyDef_1386 d ≤ d ^ 14 := by
    unfold mvpolyPolyDef_1386 rho
    have : 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    calc 11 ^ 10 * d ^ 10 ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ this
      _ = d ^ 14 := by ring
  have h1 : d ^ 14 ≤ d ^ 42 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e : d ^ 14 * (3 * d ^ 28 + 1) = 3 * d ^ 42 + d ^ 14 := by ring
  have e2 : d ^ 43 = d * d ^ 42 := by ring
  rw [e, e2]; nlinarith


theorem polynomial_rings_eq_lem_3684 {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] (lam : Fin 10 → MvpolyPolyStruct20) (η : Fin 10 → MvpolyPolyStruct378) :
    aeval η (bind₁ lam abelianHeightsDef_110) = mvpolyPolyMvpolyDef_136 lam η := by
  rw [aeval_bind₁]
  simp [abelianHeightsDef_110, mvpolyPolyDef_1216, mvpolyPolyDef_290, mvpolyPolyMvpolyDef_136, mvpolyPolyMvpolyDef_294, mvpolyPolyMvpolyDef_70]

theorem polynomial_rings_le_lem_1274 {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] (v : AddValuation MvpolyPolyStruct378 (WithTop ℤ)) (a b : MvpolyPolyStruct378)
    (hb : b ≠ 0) (hab : v b ≤ v a) : 0 ≤ v (a / b) := by
  by_contra h
  rw [not_le] at h
  obtain ⟨coreArithmeticDef_352, abs_eq_lem_1206⟩ := AbelianHeightsNs446.G.MatrixLinearLocNs.matrix_linear_eq_lem_10 v hb
  have coeff_ne_zero_of_val_lem : a / b ≠ 0 := by
    intro h0; rw [h0, AddValuation.map_zero] at h; exact absurd h (not_lt.2 le_top)
  obtain ⟨m, hm⟩ := AbelianHeightsNs446.G.MatrixLinearLocNs.matrix_linear_eq_lem_10 v coeff_ne_zero_of_val_lem
  have ha : v a = ((m + coreArithmeticDef_352 : ℤ) : WithTop ℤ) := by
    rw [show a = a / b * b by field_simp, AddValuation.map_mul, hm, abs_eq_lem_1206]; rfl
  rw [hm] at h
  rw [abs_eq_lem_1206, ha] at hab
  have h1 : coreArithmeticDef_352 ≤ m + coreArithmeticDef_352 := WithTop.coe_le_coe.1 hab
  have h2 : m < 0 := by exact_mod_cast h
  omega

theorem irred_eq_zero_lem {M MvpolyPolyStruct378 : Type} [CommRing M] [IsDomain M] [UniqueFactorizationMonoid M]
    [Field MvpolyPolyStruct378] (E : M →+* MvpolyPolyStruct378) (x : M) (hx : x ≠ 0) (h_step_hyp_10822 : E x = 0) :
    ∃ p : M, Irreducible p ∧ p ∣ x ∧ E p = 0 := by
  revert hx h_step_hyp_10822
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ hE
    exact absurd hE ((hx.map E).ne_zero)
  | h₃ a p ha hp ih =>
    intro _ hE
    rw [map_mul] at hE
    rcases mul_eq_zero.1 hE with h | h
    · exact ⟨p, hp.irreducible, dvd_mul_right p a, h⟩
    · obtain ⟨r, hr, hra, h_step_hyp_59776⟩ := ih ha h
      exact ⟨r, hr, dvd_mul_of_dvd_right hra p, h_step_hyp_59776⟩

theorem polynomial_rings_eq_lem_5588 {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] (a u v : MvpolyPolyStruct378) (core_arithmetic_eq_lem_15176 : v ≠ 0) (n K : ℕ) (hn : n ≤ K) :
    v ^ K * (a * (u / v) ^ n) = a * u ^ n * v ^ (K - n) := by
  rw [show v ^ K = v ^ n * v ^ (K - n) by rw [← pow_add, Nat.add_sub_cancel' hn], div_pow]
  field_simp

end AbelianHeightsNs446.X.PolynomialRingsNs1158

namespace AbelianHeightsNs446.X

open MvPolynomial AbelianHeightsNs446.G AbelianHeightsNs446.E AbelianHeightsNs446.X.PolynomialRingsNs1158

theorem polynomial_rings_eq_lem_2540 : AbelianHeightsNs446.X.PolynomialRingsNs1210 := by
  intro F _ _ y q z δ ξ lam mu m hδ hS MvpolyPolyStruct378 _ _ η hG w hw MatrixLinearNs996 h_step_hyp_43882 h_step_hyp_62966 c hc ht core_arithmetic_eq_lem_15176 zmodDef_48
  classical
  obtain ⟨hz, hLP, -, h_eq_hyp_688, -⟩ := hS
  obtain ⟨-, hAI, -, h_le_hyp_3248, hfin, -, -⟩ := hG
  have hl : ∀ i, (lam i).totalDegree ≤ 1 ∧ mvpolyPolySuppDef_6 (lam i) ≤ 2 ^ (δ ^ 2) := fun i =>
    ⟨(hLP.1 i).1.totalDegree_le, (hLP.1 i).2⟩
  obtain ⟨hud, h_nat_deg_hyp_74, h_eq_hyp_6104, h_eq_hyp_8526⟩ := tot_deg_le_lem_236 δ c hδ hc lam hl
  obtain ⟨b, h_step_hyp_9938, hb, A, -, hrel⟩ := AbelianHeightsNs446.E.core_arithmetic_eq_lem_6838 z δ (3 * δ ^ 28 + 1) (δ ^ 31) m
    (bind₁ lam (abelianHeightsDef_110 ^ polynomialRingsDef_702 δ)) (bind₁ lam (polySumDef_12 (polynomialRingsDef_702 δ) c)) hz hδ (by omega)
    (Nat.one_le_pow _ _ (by omega)) h_eq_hyp_688 hud h_eq_hyp_6104 h_nat_deg_hyp_74 h_eq_hyp_8526
  have h_sum_hyp_282 : ∑ i : Fin (mvpolyPolyDef_1386 δ + 1), aeval η (b i) * (mvpolyPolyMvpolyDef_136 lam η ^ polynomialRingsDef_702 δ) ^ (mvpolyPolyDef_1386 δ - i.val) *
      (aeval η (bind₁ lam (polySumDef_12 (polynomialRingsDef_702 δ) c))) ^ i.val = 0 := by
    have h1 := congrArg (aeval η) hrel
    simp only [map_sum, map_mul, map_pow, polynomial_rings_eq_lem_3684] at h1
    rw [h1]
    apply Finset.sum_eq_zero
    intro j hj
    rw [h_le_hyp_3248 j (Finset.mem_filter.1 hj).2, mul_zero]
  have h_le_hyp_6578 : ∀ i, ∃ b' : MvPolynomial (LinearRecurrenceNs128 z) ℤ, rename Subtype.val b' = b i := fun i =>
    exists_rename_eq_of_vars_subset_range (b i) Subtype.val Subtype.val_injective (by
      intro j hj
      have := (hb i).1 hj
      simp only [IsPolynomialRingsLtPred94, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨⟨j, this⟩, rfl⟩)
  choose b' hb' using h_le_hyp_6578
  set sumDef_606 := mvpolyPolyMvpolyDef_136 lam η ^ polynomialRingsDef_702 δ with h_step_hyp_24928
  set polynomial_rings_eq_lem_2610 := aeval η (bind₁ lam (polySumDef_12 (polynomialRingsDef_702 δ) c)) with h_eq_hyp_9068
  have h_step_hyp_26516 : ∀ i, (artinGaloisDef_478 z η).toRingHom (b' i) = aeval η (b i) := fun i => by
    rw [← hb' i, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, artinGaloisDef_478, aeval_rename]; rfl
  let B' : ℕ → MvPolynomial (LinearRecurrenceNs128 z) ℤ := fun n =>
    if h : n ≤ mvpolyPolyDef_1386 δ then b' ⟨mvpolyPolyDef_1386 δ - n, by omega⟩ else 0
  let χ : Polynomial (MvPolynomial (LinearRecurrenceNs128 z) ℤ) :=
    ∑ n ∈ Finset.range (mvpolyPolyDef_1386 δ + 1), Polynomial.C (B' n) * Polynomial.X ^ n
  have h_coeff_hyp_26 : ∀ n, χ.coeff n = B' n := by
    intro n
    simp only [χ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single n (fun i _ hi => if_neg (Ne.symm hi)) (fun hn => ?_), if_pos rfl]
    rw [if_pos rfl]
    simp only [B']
    rw [dif_neg (by simp at hn; omega)]
  have h_step_hyp_8446 : ∀ i : Fin (mvpolyPolyDef_1386 δ + 1), B' (mvpolyPolyDef_1386 δ - i.val) = b' i := by
    intro i
    simp only [B']
    rw [dif_pos (Nat.sub_le _ _)]
    exact congrArg b' (Fin.ext (by simp only; have := i.2; omega))
  have h_le_hyp_8654 : χ ≠ 0 := by
    obtain ⟨i, hi⟩ := h_step_hyp_9938
    intro h
    have h1 := h_coeff_hyp_26 (mvpolyPolyDef_1386 δ - i.val)
    rw [h, Polynomial.coeff_zero, h_step_hyp_8446] at h1
    apply hi
    rw [← hb' i, ← h1, map_zero]
  have h_step_hyp_44948 : polynomial_rings_eq_lem_2610 ^ mvpolyPolyDef_1386 δ * (χ.map (artinGaloisDef_478 z η).toRingHom).eval (sumDef_606 / polynomial_rings_eq_lem_2610) =
      ∑ n ∈ Finset.range (mvpolyPolyDef_1386 δ + 1), (artinGaloisDef_478 z η).toRingHom (B' n) * sumDef_606 ^ n * polynomial_rings_eq_lem_2610 ^ (mvpolyPolyDef_1386 δ - n) := by
    rw [Polynomial.eval_map]
    simp only [χ, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    exact polynomial_rings_eq_lem_5588 _ sumDef_606 polynomial_rings_eq_lem_2610 core_arithmetic_eq_lem_15176 n _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have h_eq_hyp_1790 : ∑ n ∈ Finset.range (mvpolyPolyDef_1386 δ + 1),
      (artinGaloisDef_478 z η).toRingHom (B' n) * sumDef_606 ^ n * polynomial_rings_eq_lem_2610 ^ (mvpolyPolyDef_1386 δ - n) =
      ∑ i : Fin (mvpolyPolyDef_1386 δ + 1), aeval η (b i) * sumDef_606 ^ (mvpolyPolyDef_1386 δ - i.val) * polynomial_rings_eq_lem_2610 ^ i.val := by
    rw [← Finset.sum_range_reflect, Finset.sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [show mvpolyPolyDef_1386 δ + 1 - 1 - i.val = mvpolyPolyDef_1386 δ - i.val by omega, h_step_hyp_8446, h_step_hyp_26516,
      show mvpolyPolyDef_1386 δ - (mvpolyPolyDef_1386 δ - i.val) = i.val by have := i.2; omega]
  have hχφ : (χ.map (artinGaloisDef_478 z η).toRingHom).eval (sumDef_606 / polynomial_rings_eq_lem_2610) = 0 := by
    have h := h_step_hyp_44948.trans (h_eq_hyp_1790.trans h_sum_hyp_282)
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ core_arithmetic_eq_lem_15176)
  obtain ⟨P, hPirr, h_step_hyp_62264, h_step_hyp_31814⟩ := irred_eq_zero_lem
    ((Polynomial.evalRingHom (sumDef_606 / polynomial_rings_eq_lem_2610)).comp (Polynomial.mapRingHom (artinGaloisDef_478 z η).toRingHom)) χ h_le_hyp_8654
    (by simpa using hχφ)
  have h_eq_zero_hyp_102 : (P.map (artinGaloisDef_478 z η).toRingHom).eval (sumDef_606 / polynomial_rings_eq_lem_2610) = 0 := by simpa using h_step_hyp_31814
  have h_eq_hyp_3564 := inj_prop_lem_194 z η hAI
  have h_eq_hyp_6742 : 1 ≤ P.natDegree := by
    by_contra h0
    have h1 : P.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h1, Polynomial.map_C, Polynomial.eval_C] at h_eq_zero_hyp_102
    have h2 : P.coeff 0 = 0 := h_eq_hyp_3564 (by rw [map_zero (artinGaloisDef_478 z η)]; exact h_eq_zero_hyp_102)
    exact hPirr.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero h1, h2, map_zero])
  let matrixLinearDef_204 : MvPolynomial (LinearRecurrenceNs128 z) ℤ →+* MvpolyPolyStruct20 := (rename (Subtype.val : LinearRecurrenceNs128 z → Fin 10)).toRingHom
  have h_inj_hyp_162 : Function.Injective matrixLinearDef_204 := rename_injective _ Subtype.val_injective
  have hρ : ∀ p, matrixLinearDef_204 p = rename Subtype.val p := fun p => rfl
  set MatrixLinearNs2128 := P.map matrixLinearDef_204 with h_step_hyp_20086
  have h_coeff_hyp_22 : ∀ n, MatrixLinearNs2128.coeff n = rename Subtype.val (P.coeff n) := fun n => by
    rw [h_step_hyp_20086, Polynomial.coeff_map]; rfl
  have h_nat_deg_hyp_12 : MatrixLinearNs2128.natDegree = P.natDegree := Polynomial.natDegree_map_eq_of_injective h_inj_hyp_162 P
  set f := (finSuccEquiv ℤ 10).symm MatrixLinearNs2128 with h_step_hyp_24744
  set h_eq_hyp_6482 := (finSuccEquiv ℤ 10).symm (χ.map matrixLinearDef_204) with h_step_hyp_40536
  have hff : finSuccEquiv ℤ 10 f = MatrixLinearNs2128 := AlgEquiv.apply_symm_apply _ _
  have h_step_hyp_32064 : finSuccEquiv ℤ 10 h_eq_hyp_6482 = χ.map matrixLinearDef_204 := AlgEquiv.apply_symm_apply _ _
  have hdvd : f ∣ h_eq_hyp_6482 := map_dvd (finSuccEquiv ℤ 10).symm (Polynomial.map_dvd matrixLinearDef_204 h_step_hyp_62264)
  have h_ne_zero_hyp_92 : h_eq_hyp_6482 ≠ 0 := by
    intro h
    apply h_le_hyp_8654
    apply Polynomial.map_injective matrixLinearDef_204 h_inj_hyp_162
    rw [Polynomial.map_zero, ← h_step_hyp_32064, h, map_zero]
  have h_step_hyp_17950 : ∀ n, (χ.map matrixLinearDef_204).coeff n =
      if h : n ≤ mvpolyPolyDef_1386 δ then b ⟨mvpolyPolyDef_1386 δ - n, by omega⟩ else 0 := by
    intro n
    rw [Polynomial.coeff_map, h_coeff_hyp_26]
    simp only [B']
    split_ifs with h
    · rw [hρ, hb']
    · exact map_zero matrixLinearDef_204
  have h_tot_deg_le_hyp_100 : h_eq_hyp_6482.totalDegree ≤ δ ^ 43 := by
    apply tot_deg_le_of_mvpoly_poly_lem_228 h_eq_hyp_6482
    intro i hi
    rw [h_step_hyp_32064, h_step_hyp_17950] at hi ⊢
    split_ifs at hi ⊢ with h
    · have := (hb ⟨mvpolyPolyDef_1386 δ - i, by omega⟩).2.1
      have := polynomial_rings_le_lem_76 δ hδ
      omega
    · exact absurd rfl hi
  have val_fld_5570 := AbelianHeightsNs446.G.polynomial_rings_eq_lem_998 (δ ^ 43) f h_eq_hyp_6482 h_ne_zero_hyp_92 hdvd h_tot_deg_le_hyp_100
  have h_step_hyp_43584 : ∀ n, mvpolyPolySuppDef_6 ((χ.map matrixLinearDef_204).coeff n) ≤
      (δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * IsWittSubspaceExistsPred74 z δ (3 * δ ^ 28 + 1) (δ ^ 31) := by
    intro n
    rw [h_step_hyp_17950]
    split_ifs with h
    · refine (card_supp_le_of_coeff_abs_lem _ _ (hb _).2.2).trans (Nat.mul_le_mul_right _ ?_)
      exact card_supp_le_of_mvpoly_poly_lem_30 _ _ (hb _).2.1
    · simp [mvpolyPolySuppDef_6]
  have h_nat_deg_le_hyp_82 : (χ.map matrixLinearDef_204).natDegree ≤ mvpolyPolyDef_1386 δ := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [h_step_hyp_17950, dif_neg (by omega)]
  have h_le_hyp_5320 : mvpolyPolySuppDef_6 h_eq_hyp_6482 ≤ (mvpolyPolyDef_1386 δ + 1) *
      ((δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * IsWittSubspaceExistsPred74 z δ (3 * δ ^ 28 + 1) (δ ^ 31)) := by
    rw [coeff_nat_deg_mem_of_mvpoly_poly_lem h_eq_hyp_6482, h_step_hyp_32064]
    calc _ ≤ ∑ _n ∈ Finset.range ((χ.map matrixLinearDef_204).natDegree + 1),
          (δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * IsWittSubspaceExistsPred74 z δ (3 * δ ^ 28 + 1) (δ ^ 31) :=
          Finset.sum_le_sum fun n _ => h_step_hyp_43584 n
      _ = ((χ.map matrixLinearDef_204).natDegree + 1) *
          ((δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * IsWittSubspaceExistsPred74 z δ (3 * δ ^ 28 + 1) (δ ^ 31)) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun h => h_ne_zero_hyp_92 (by obtain ⟨g, hg⟩ := hdvd; rw [hg, h, zero_mul])
  have h_tot_deg_le_hyp_14 : f.totalDegree ≤ δ ^ 43 := by
    obtain ⟨g, hg⟩ := hdvd
    have hg0 : g ≠ 0 := fun h => h_ne_zero_hyp_92 (by rw [hg, h, mul_zero])
    have := totalDegree_mul_of_isDomain core_arithmetic_eq_zero_lem_46 hg0
    rw [← hg] at this
    omega
  obtain ⟨h_ne_zero_hyp_38, h_ne_zero_hyp_1684⟩ := exists_rename_eq_of_vars_subset_range MatrixLinearNs996 (Subtype.val : LinearRecurrenceNs128 z → Fin 10)
    Subtype.val_injective (by
      intro j hj
      have h1 := h_step_hyp_43882.1.1 hj
      simp only [IsPolynomialRingsLePred, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      exact ⟨⟨j, by have : j.val ≤ w.val := h1; omega⟩, rfl⟩)
  have hN' : ∀ (v : AddValuation MvpolyPolyStruct378 (WithTop ℤ)) (π : MvpolyPolyStruct378),
      AbelianHeightsNs446.G.IsWittSubspacePropPred56 (κ := IsMvpolyPolyAbsLtPred2 z η) (η w) v π → 0 < v (artinGaloisDef_478 z η h_ne_zero_hyp_38) → 0 ≤ v (sumDef_606 / polynomial_rings_eq_lem_2610) := by
    intro v π hvp hpos
    have e : artinGaloisDef_478 z η h_ne_zero_hyp_38 = aeval η MatrixLinearNs996 := by rw [← h_ne_zero_hyp_1684, artinGaloisDef_478, aeval_rename]; rfl
    rw [e] at hpos
    exact polynomial_rings_le_lem_1274 v sumDef_606 polynomial_rings_eq_lem_2610 core_arithmetic_eq_lem_15176 (zmodDef_48 v π hvp hpos)
  have hcop := polynomial_rings_prop_of_mvpoly_poly_lem_938 z η w hw hAI hfin P hPirr h_eq_hyp_6742 (sumDef_606 / polynomial_rings_eq_lem_2610) h_eq_zero_hyp_102 h_ne_zero_hyp_38 hN'
  refine ⟨MatrixLinearNs2128, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i hi
    rw [h_coeff_hyp_22] at hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hi)
    simp [IsPolynomialRingsLtPred94, j.2]
  · intro n hn
    by_cases hc0 : MatrixLinearNs2128.coeff n = 0
    · rw [hc0, totalDegree_zero, zero_add]
      have h1 : MatrixLinearNs2128.natDegree ≤ f.totalDegree := by
        rw [← hff, natDegree_finSuccEquiv]; exact degreeOf_le_totalDegree f 0
      omega
    · have := totalDegree_coeff_finSuccEquiv_add_le f n (by rw [hff]; exact hc0)
      rw [hff] at this
      omega
  · rw [← hff, ← coeff_nat_deg_mem_of_mvpoly_poly_lem f]
    refine val_fld_5570.trans ((Nat.mul_le_mul_left _ h_le_hyp_5320).trans (polynomial_rings_le_lem_1894 δ z hδ hz))
  · unfold coeffNatDegSumDef_20
    rw [h_nat_deg_hyp_12]
    have h1 : polynomial_rings_eq_lem_2610 ^ P.natDegree * (P.map (artinGaloisDef_478 z η).toRingHom).eval (sumDef_606 / polynomial_rings_eq_lem_2610) =
        ∑ n ∈ Finset.range (P.natDegree + 1),
          ev η (MatrixLinearNs2128.coeff n) * sumDef_606 ^ n * polynomial_rings_eq_lem_2610 ^ (P.natDegree - n) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [polynomial_rings_eq_lem_5588 _ sumDef_606 polynomial_rings_eq_lem_2610 core_arithmetic_eq_lem_15176 n _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)), h_coeff_hyp_22]
      congr 2
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, artinGaloisDef_478, aeval_rename]
      rfl
    rw [← h1, h_eq_zero_hyp_102, mul_zero]
  · rw [← h_ne_zero_hyp_1684, h_step_hyp_20086, Polynomial.leadingCoeff_map_of_injective h_inj_hyp_162]
    exact hcop

end AbelianHeightsNs446.X

module

public import Proofs.CoreArithmetic.ConvexMeasureNs782CoprimeNeZero

@[expose] public section

namespace Corollaries.ConvexMeasureNs782

private theorem combinatorics_graph_lt_lem_550 {A : ℤ} (B : ℤ) (hA : A ≠ 0) : 0 < convexMeasureDef_674 A B :=
  Nat.gcd_pos_of_pos_left _ (by positivity)

private theorem combinatorics_graph_eq_lem_2156 (A B : ℤ) : convexMeasureDef_626 A B * convexMeasureDef_674 A B = 4 * A ^ 3 := by
  refine Int.ediv_mul_cancel (Int.natCast_dvd.mpr ?_)
  simpa [convexMeasureDef_674, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_left _ _

private theorem combinatorics_graph_eq_lem_5446 (A B : ℤ) :
    convexMeasureDef_720 A B * convexMeasureDef_674 A B = 27 * B ^ 2 := by
  refine Int.ediv_mul_cancel (Int.natCast_dvd.mpr ?_)
  simpa [convexMeasureDef_674, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_right _ _

private theorem combinatorics_graph_eq_lem_6044 {A B : ℤ} {a b : ℕ} (hA : A ≠ 0) (h : IsConvexMeasureLtPred52 A B = (a, b)) :
    (convexMeasureDef_626 A B = a ∧ convexMeasureDef_720 A B = b) ∨ (convexMeasureDef_626 A B = -b ∧ convexMeasureDef_720 A B = a + b) ∨
      (convexMeasureDef_626 A B = -(a + b) ∧ convexMeasureDef_720 A B = a) := by
  have core_arithmetic_eq_lem_15176 : 0 ≤ convexMeasureDef_720 A B := by
    have h1 := combinatorics_graph_eq_lem_5446 A B
    have h2 : (0 : ℤ) < convexMeasureDef_674 A B := by exact_mod_cast combinatorics_graph_lt_lem_550 B hA
    nlinarith [sq_nonneg B]
  unfold IsConvexMeasureLtPred52 convexMeasureDef_356 at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

private theorem combinatorics_graph_eq_lem_3726 {A : ℤ} (B : ℤ) (hA : A ≠ 0) (p : ℕ) :
    (4 : ℕ).factorization p + 3 * A.natAbs.factorization p =
      (convexMeasureDef_626 A B).natAbs.factorization p + (convexMeasureDef_674 A B).factorization p := by
  have h : (convexMeasureDef_626 A B).natAbs * convexMeasureDef_674 A B = 4 * A.natAbs ^ 3 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs (combinatorics_graph_eq_lem_2156 A B)
  have hA' : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  have hu : (convexMeasureDef_626 A B).natAbs ≠ 0 := by
    rintro hu; simp [hu, hA] at h
  have := congrArg (fun n => n.factorization p) h
  simp only [Nat.factorization_mul hu (combinatorics_graph_lt_lem_550 B hA).ne', Nat.factorization_mul
    (by norm_num : (4 : ℕ) ≠ 0) (pow_ne_zero 3 hA'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  omega

private theorem combinatorics_graph_eq_lem_1434 {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) (p : ℕ) :
    (27 : ℕ).factorization p + 2 * B.natAbs.factorization p =
      (convexMeasureDef_720 A B).natAbs.factorization p + (convexMeasureDef_674 A B).factorization p := by
  have h : (convexMeasureDef_720 A B).natAbs * convexMeasureDef_674 A B = 27 * B.natAbs ^ 2 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs (combinatorics_graph_eq_lem_5446 A B)
  have hB' : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have core_arithmetic_eq_lem_15176 : (convexMeasureDef_720 A B).natAbs ≠ 0 := by
    rintro core_arithmetic_eq_lem_15176; simp [core_arithmetic_eq_lem_15176, hB] at h
  have := congrArg (fun n => n.factorization p) h
  simp only [Nat.factorization_mul core_arithmetic_eq_lem_15176 (combinatorics_graph_lt_lem_550 B hA).ne', Nat.factorization_mul
    (by norm_num : (27 : ℕ) ≠ 0) (pow_ne_zero 2 hB'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  omega

private theorem combinatorics_graph_le_of_prime_lem_28 {A B : ℤ} (hr : IsPrimeDvdPred4 A B) (hA : A ≠ 0)
    (hB : B ≠ 0) {p : ℕ} (hp : p.Prime) :
    ¬ (4 ≤ A.natAbs.factorization p ∧ 6 ≤ B.natAbs.factorization p) := by
  rintro ⟨h4, core_arithmetic_eq_lem_23628⟩
  refine hr p hp ⟨?_, ?_⟩
  · rw [← Nat.cast_pow, Int.natCast_dvd]
    exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hA)).mpr h4
  · rw [← Nat.cast_pow, Int.natCast_dvd]
    exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hB)).mpr core_arithmetic_eq_lem_23628

private theorem combinatorics_graph_iff_of_prime_lem_4 {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) {p : ℕ} (hp : p.Prime)
    (h5 : 5 ≤ p) (h_step_hyp_52768 : ¬ (p : ℤ) ∣ convexMeasureDef_626 A B * convexMeasureDef_720 A B * convexMeasureDef_356 A B) :
    p ∣ IsProdLePred18 A B ↔ 2 ≤ A.natAbs.factorization p ∧ 3 ≤ B.natAbs.factorization p := by
  have hA' : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  have hB' : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have hu : (convexMeasureDef_626 A B).natAbs.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h =>
      h_step_hyp_52768 (((Int.natCast_dvd.mpr h).mul_right _).mul_right _)
  have core_arithmetic_eq_lem_15176 : (convexMeasureDef_720 A B).natAbs.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h =>
      h_step_hyp_52768 (((Int.natCast_dvd.mpr h).mul_left _).mul_right _)
  have h4 : (4 : ℕ).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h_eq_hyp_3496 : (27 : ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hp.dvd_of_dvd_pow (show p ∣ 3 ^ 3 by norm_num; exact h))
    omega
  have hc := combinatorics_graph_eq_lem_3726 B hA p
  have hs := combinatorics_graph_eq_lem_1434 hA hB p
  have hgcd : Nat.gcd A.natAbs B.natAbs ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by omega)).ne'
  unfold IsProdLePred18
  rw [Prime.dvd_finsetProd_iff hp.prime]
  constructor
  · rintro ⟨q, hq, hpq⟩
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hq
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq.1.1).mp hpq
    have h1 := (hp.dvd_iff_one_le_factorization hA').mp (hq.1.2.1.trans (Nat.gcd_dvd_left _ _))
    omega
  · rintro ⟨h2, -⟩
    refine ⟨p, ?_, dvd_rfl⟩
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    refine ⟨⟨hp, Nat.dvd_gcd ?_ ?_, hgcd⟩, h5, h_step_hyp_52768⟩
    · exact (hp.dvd_iff_one_le_factorization hA').mpr (by omega)
    · exact (hp.dvd_iff_one_le_factorization hB').mpr (by omega)

private theorem combinatorics_graph_eq_of_prime_lem_86 {A B A' B' : ℤ} (hr : IsPrimeDvdPred4 A B) (hr' : IsPrimeDvdPred4 A' B')
    (hA : A ≠ 0) (hB : B ≠ 0) (hA' : A' ≠ 0) (hB' : B' ≠ 0)
    (hu : convexMeasureDef_626 A B = convexMeasureDef_626 A' B') (core_arithmetic_eq_lem_15176 : convexMeasureDef_720 A B = convexMeasureDef_720 A' B')
    (h_step_hyp_63322 : 0 < B ↔ 0 < B')
    (h_mem_hyp_2062 : ∀ p : ℕ, p.Prime →
      (2 ≤ A.natAbs.factorization p ∧ 3 ≤ B.natAbs.factorization p ↔
        2 ≤ A'.natAbs.factorization p ∧ 3 ≤ B'.natAbs.factorization p)) :
    A = A' ∧ B = B' := by
  have hg : convexMeasureDef_674 A B = convexMeasureDef_674 A' B' := by
    refine Nat.eq_of_factorization_eq (combinatorics_graph_lt_lem_550 B hA).ne' (combinatorics_graph_lt_lem_550 B' hA').ne' fun p => ?_
    by_cases hp : p.Prime
    · have := combinatorics_graph_eq_lem_3726 B hA p
      have := combinatorics_graph_eq_lem_3726 B' hA' p
      have := combinatorics_graph_eq_lem_1434 hA hB p
      have := combinatorics_graph_eq_lem_1434 hA' hB' p
      have := combinatorics_graph_le_of_prime_lem_28 hr hA hB hp
      have := combinatorics_graph_le_of_prime_lem_28 hr' hA' hB' hp
      have := h_mem_hyp_2062 p hp
      rw [hu, core_arithmetic_eq_lem_15176] at *
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have h_step_hyp_36490 := combinatorics_graph_eq_lem_2156 A B
  have hsq := combinatorics_graph_eq_lem_5446 A B
  rw [hu, core_arithmetic_eq_lem_15176, hg, combinatorics_graph_eq_lem_2156] at *
  rw [hg, combinatorics_graph_eq_lem_5446] at hsq
  refine ⟨(Odd.strictMono_pow (by decide : Odd 3)).injective (by linarith), ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : B ^ 2 = B' ^ 2) with h | h <;> omega

theorem combinatorics_graph_eq_lem_5310 : IsCoreArithmeticEqPred966 := by
  classical
  intro h_step_hyp_40160 a b s F hF
  set P := (6 * a * b * (a + b)).primeFactors with h_step_hyp_50862
  set T : Finset (ℤ × ℤ) := {((a : ℤ), (b : ℤ)), (-(b : ℤ), (a : ℤ) + b), (-((a : ℤ) + b), (a : ℤ))}
  let key : ℤ × ℤ → (ℤ × ℤ) × Bool × Finset ℕ := fun q =>
    ((convexMeasureDef_626 q.1 q.2, convexMeasureDef_720 q.1 q.2), decide (0 < q.2),
      P.filter fun p => 2 ≤ q.1.natAbs.factorization p ∧ 3 ≤ q.2.natAbs.factorization p)
  have hmaps : Set.MapsTo key F
      ((T ×ˢ ((Finset.univ : Finset Bool) ×ˢ P.powerset) : Finset _) : Set _) := by
    intro q hq
    obtain ⟨-, hA, -, -, hab, -⟩ := hF q (Finset.mem_coe.mp hq)
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Finset.mem_powerset,
      Finset.filter_subset, and_true, key, T, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    exact combinatorics_graph_eq_lem_6044 hA hab
  have hinj : Set.InjOn key F := by
    intro q hq q' hq' h_eq_hyp_322
    obtain ⟨hr, hA, hB, hD, hab, hs⟩ := hF q (Finset.mem_coe.mp hq)
    obtain ⟨hr', hA', hB', -, hab', hs'⟩ := hF q' (Finset.mem_coe.mp hq')
    simp only [key, Prod.mk.injEq, decide_eq_decide] at h_eq_hyp_322
    obtain ⟨⟨hu, core_arithmetic_eq_lem_15176⟩, h_step_hyp_63322, h_lt_hyp_1820⟩ := h_eq_hyp_322
    have ha := (h_step_hyp_40160 q.1 q.2 hA hB hD).1
    have hb := (h_step_hyp_40160 q.1 q.2 hA hB hD).2.1
    rw [hab] at ha hb
    have hn : 6 * a * b * (a + b) ≠ 0 := by positivity
    refine Prod.ext_iff.mpr (combinatorics_graph_eq_of_prime_lem_86 hr hr' hA hB hA' hB' hu core_arithmetic_eq_lem_15176 h_step_hyp_63322 fun p hp => ?_)
    by_cases hpP : p ∈ P
    · have := congrArg (p ∈ ·) h_lt_hyp_1820
      simpa [hpP] using this
    have h_dvd_hyp_104 : ¬ p ∣ 6 * a * b * (a + b) := fun h => hpP (Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩)
    have h5 : 5 ≤ p := by
      have h2 : p ≠ 2 := by rintro rfl; exact h_dvd_hyp_104 ⟨3 * a * b * (a + b), by ring⟩
      have h3 : p ≠ 3 := by rintro rfl; exact h_dvd_hyp_104 ⟨2 * a * b * (a + b), by ring⟩
      have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
      have := hp.two_le
      omega
    have h_step_hyp_52768 : ¬ (p : ℤ) ∣ convexMeasureDef_626 q.1 q.2 * convexMeasureDef_720 q.1 q.2 * convexMeasureDef_356 q.1 q.2 := by
      intro h
      apply h_dvd_hyp_104
      have mvpoly_poly_tot_deg_le_lem_206 : convexMeasureDef_626 q.1 q.2 * convexMeasureDef_720 q.1 q.2 * convexMeasureDef_356 q.1 q.2 =
          ((a * b * (a + b) : ℕ) : ℤ) ∨
          convexMeasureDef_626 q.1 q.2 * convexMeasureDef_720 q.1 q.2 * convexMeasureDef_356 q.1 q.2 =
          -((a * b * (a + b) : ℕ) : ℤ) := by
        unfold convexMeasureDef_356
        rcases combinatorics_graph_eq_lem_6044 hA hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rw [h1, h2] <;> push_cast
        · left; ring
        · right; ring
        · left; ring
      have : p ∣ a * b * (a + b) := by
        rcases mvpoly_poly_tot_deg_le_lem_206 with h' | h' <;> rw [h'] at h
        · exact Int.natCast_dvd_natCast.mp h
        · exact Int.natCast_dvd_natCast.mp (dvd_neg.mp h)
      exact this.trans ⟨6, by ring⟩
    have h_not_hyp_14 : ¬ (p : ℤ) ∣ convexMeasureDef_626 q'.1 q'.2 * convexMeasureDef_720 q'.1 q'.2 * convexMeasureDef_356 q'.1 q'.2 := by
      simpa only [convexMeasureDef_356, hu, core_arithmetic_eq_lem_15176] using h_step_hyp_52768
    rw [← combinatorics_graph_iff_of_prime_lem_4 hA hB hp h5 h_step_hyp_52768, ← combinatorics_graph_iff_of_prime_lem_4 hA' hB' hp h5 h_not_hyp_14, hs, hs']
  calc F.card ≤ (T ×ˢ (Finset.univ ×ˢ P.powerset)).card :=
        Finset.card_le_card_of_injOn key hmaps hinj
    _ ≤ 3 * (2 * 2 ^ P.card) := by
        rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_bool,
          Finset.card_powerset]
        exact Nat.mul_le_mul_right _ Finset.card_le_three
    _ = 6 * 2 ^ P.card := by ring

end Corollaries.ConvexMeasureNs782

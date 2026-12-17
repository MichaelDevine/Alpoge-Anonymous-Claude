module

public import Proofs.Computability.CoprimeComputableFinset2

@[expose] public section

namespace AuxNs3019.AuxNs2509

private theorem aux_lt_lem_923 {A : ℤ} (B : ℤ) (hA : A ≠ 0) : 0 < auxDef_10842 A B :=
  Nat.gcd_pos_of_pos_left _ (by positivity)

private theorem aux_eq_lem_5901 (A B : ℤ) : auxDef_9697 A B * auxDef_10842 A B = 4 * A ^ 3 := by
  refine Int.ediv_mul_cancel (Int.natCast_dvd.mpr ?_)
  simpa [auxDef_10842, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_left _ _

private theorem aux_eq_lem_14237 (A B : ℤ) :
    auxDef_11545 A B * auxDef_10842 A B = 27 * B ^ 2 := by
  refine Int.ediv_mul_cancel (Int.natCast_dvd.mpr ?_)
  simpa [auxDef_10842, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_right _ _

private theorem aux_sym_10457 {A B : ℤ} {a b : ℕ} (hA : A ≠ 0) (h : aux_sym_9843 A B = (a, b)) :
    (auxDef_9697 A B = a ∧ auxDef_11545 A B = b) ∨ (auxDef_9697 A B = -b ∧ auxDef_11545 A B = a + b) ∨
      (auxDef_9697 A B = -(a + b) ∧ auxDef_11545 A B = a) := by
  have aux_sym_6589 : 0 ≤ auxDef_11545 A B := by
    have h1 := aux_eq_lem_14237 A B
    have h2 : (0 : ℤ) < auxDef_10842 A B := by exact_mod_cast aux_lt_lem_923 B hA
    nlinarith [sq_nonneg B]
  unfold aux_sym_9843 auxDef_5766 at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

private theorem aux_lem_19915 {A : ℤ} (B : ℤ) (hA : A ≠ 0) (p : ℕ) :
    (4 : ℕ).factorization p + 3 * A.natAbs.factorization p =
      (auxDef_9697 A B).natAbs.factorization p + (auxDef_10842 A B).factorization p := by
  have h : (auxDef_9697 A B).natAbs * auxDef_10842 A B = 4 * A.natAbs ^ 3 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs (aux_eq_lem_5901 A B)
  have hA' : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  have hu : (auxDef_9697 A B).natAbs ≠ 0 := by
    rintro hu; simp [hu, hA] at h
  have := congrArg (fun n => n.factorization p) h
  simp only [Nat.factorization_mul hu (aux_lt_lem_923 B hA).ne', Nat.factorization_mul
    (by norm_num : (4 : ℕ) ≠ 0) (pow_ne_zero 3 hA'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  omega

private theorem aux_lem_8121 {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) (p : ℕ) :
    (27 : ℕ).factorization p + 2 * B.natAbs.factorization p =
      (auxDef_11545 A B).natAbs.factorization p + (auxDef_10842 A B).factorization p := by
  have h : (auxDef_11545 A B).natAbs * auxDef_10842 A B = 27 * B.natAbs ^ 2 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs (aux_eq_lem_14237 A B)
  have hB' : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have aux_sym_6589 : (auxDef_11545 A B).natAbs ≠ 0 := by
    rintro aux_sym_6589; simp [aux_sym_6589, hB] at h
  have := congrArg (fun n => n.factorization p) h
  simp only [Nat.factorization_mul aux_sym_6589 (aux_lt_lem_923 B hA).ne', Nat.factorization_mul
    (by norm_num : (27 : ℕ) ≠ 0) (pow_ne_zero 2 hB'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  omega

private theorem le_of_prime_lem_42 {A B : ℤ} (hr : aux_sym_1463 A B) (hA : A ≠ 0)
    (hB : B ≠ 0) {p : ℕ} (hp : p.Prime) :
    ¬ (4 ≤ A.natAbs.factorization p ∧ 6 ≤ B.natAbs.factorization p) := by
  rintro ⟨h4, aux_sym_10106⟩
  refine hr p hp ⟨?_, ?_⟩
  · rw [← Nat.cast_pow, Int.natCast_dvd]
    exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hA)).mpr h4
  · rw [← Nat.cast_pow, Int.natCast_dvd]
    exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hB)).mpr aux_sym_10106

private theorem iff_of_prime_lem_13 {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) {p : ℕ} (hp : p.Prime)
    (h5 : 5 ≤ p) (h_step_46720 : ¬ (p : ℤ) ∣ auxDef_9697 A B * auxDef_11545 A B * auxDef_5766 A B) :
    p ∣ aux_sym_8484 A B ↔ 2 ≤ A.natAbs.factorization p ∧ 3 ≤ B.natAbs.factorization p := by
  have hA' : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  have hB' : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have hu : (auxDef_9697 A B).natAbs.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h =>
      h_step_46720 (((Int.natCast_dvd.mpr h).mul_right _).mul_right _)
  have aux_sym_6589 : (auxDef_11545 A B).natAbs.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h =>
      h_step_46720 (((Int.natCast_dvd.mpr h).mul_left _).mul_right _)
  have h4 : (4 : ℕ).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h_step_19903 : (27 : ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hp.dvd_of_dvd_pow (show p ∣ 3 ^ 3 by norm_num; exact h))
    omega
  have hc := aux_lem_19915 B hA p
  have hs := aux_lem_8121 hA hB p
  have hgcd : Nat.gcd A.natAbs B.natAbs ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by omega)).ne'
  unfold aux_sym_8484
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
    refine ⟨⟨hp, Nat.dvd_gcd ?_ ?_, hgcd⟩, h5, h_step_46720⟩
    · exact (hp.dvd_iff_one_le_factorization hA').mpr (by omega)
    · exact (hp.dvd_iff_one_le_factorization hB').mpr (by omega)

private theorem eq_of_prime_lem_113 {A B A' B' : ℤ} (hr : aux_sym_1463 A B) (hr' : aux_sym_1463 A' B')
    (hA : A ≠ 0) (hB : B ≠ 0) (hA' : A' ≠ 0) (hB' : B' ≠ 0)
    (hu : auxDef_9697 A B = auxDef_9697 A' B') (aux_sym_6589 : auxDef_11545 A B = auxDef_11545 A' B')
    (h_step_56076 : 0 < B ↔ 0 < B')
    (h_step_26685 : ∀ p : ℕ, p.Prime →
      (2 ≤ A.natAbs.factorization p ∧ 3 ≤ B.natAbs.factorization p ↔
        2 ≤ A'.natAbs.factorization p ∧ 3 ≤ B'.natAbs.factorization p)) :
    A = A' ∧ B = B' := by
  have hg : auxDef_10842 A B = auxDef_10842 A' B' := by
    refine Nat.eq_of_factorization_eq (aux_lt_lem_923 B hA).ne' (aux_lt_lem_923 B' hA').ne' fun p => ?_
    by_cases hp : p.Prime
    · have := aux_lem_19915 B hA p
      have := aux_lem_19915 B' hA' p
      have := aux_lem_8121 hA hB p
      have := aux_lem_8121 hA' hB' p
      have := le_of_prime_lem_42 hr hA hB hp
      have := le_of_prime_lem_42 hr' hA' hB' hp
      have := h_step_26685 p hp
      rw [hu, aux_sym_6589] at *
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have h_step_32201 := aux_eq_lem_5901 A B
  have hsq := aux_eq_lem_14237 A B
  rw [hu, aux_sym_6589, hg, aux_eq_lem_5901] at *
  rw [hg, aux_eq_lem_14237] at hsq
  refine ⟨(Odd.strictMono_pow (by decide : Odd 3)).injective (by linarith), ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : B ^ 2 = B' ^ 2) with h | h <;> omega

theorem aux_lem_27965 : auxDef_4584 := by
  classical
  intro h_step_35456 a b s F hF
  set P := (6 * a * b * (a + b)).primeFactors with h_step_45036
  set T : Finset (ℤ × ℤ) := {((a : ℤ), (b : ℤ)), (-(b : ℤ), (a : ℤ) + b), (-((a : ℤ) + b), (a : ℤ))}
  let key : ℤ × ℤ → (ℤ × ℤ) × Bool × Finset ℕ := fun q =>
    ((auxDef_9697 q.1 q.2, auxDef_11545 q.1 q.2), decide (0 < q.2),
      P.filter fun p => 2 ≤ q.1.natAbs.factorization p ∧ 3 ≤ q.2.natAbs.factorization p)
  have hmaps : Set.MapsTo key F
      ((T ×ˢ ((Finset.univ : Finset Bool) ×ˢ P.powerset) : Finset _) : Set _) := by
    intro q hq
    obtain ⟨-, hA, -, -, hab, -⟩ := hF q (Finset.mem_coe.mp hq)
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Finset.mem_powerset,
      Finset.filter_subset, and_true, key, T, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    exact aux_sym_10457 hA hab
  have hinj : Set.InjOn key F := by
    intro q hq q' hq' h_step_2030
    obtain ⟨hr, hA, hB, hD, hab, hs⟩ := hF q (Finset.mem_coe.mp hq)
    obtain ⟨hr', hA', hB', -, hab', hs'⟩ := hF q' (Finset.mem_coe.mp hq')
    simp only [key, Prod.mk.injEq, decide_eq_decide] at h_step_2030
    obtain ⟨⟨hu, aux_sym_6589⟩, h_step_56076, h_step_44008⟩ := h_step_2030
    have ha := (h_step_35456 q.1 q.2 hA hB hD).1
    have hb := (h_step_35456 q.1 q.2 hA hB hD).2.1
    rw [hab] at ha hb
    have hn : 6 * a * b * (a + b) ≠ 0 := by positivity
    refine Prod.ext_iff.mpr (eq_of_prime_lem_113 hr hr' hA hB hA' hB' hu aux_sym_6589 h_step_56076 fun p hp => ?_)
    by_cases hpP : p ∈ P
    · have := congrArg (p ∈ ·) h_step_44008
      simpa [hpP] using this
    have h_step_22107 : ¬ p ∣ 6 * a * b * (a + b) := fun h => hpP (Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩)
    have h5 : 5 ≤ p := by
      have h2 : p ≠ 2 := by rintro rfl; exact h_step_22107 ⟨3 * a * b * (a + b), by ring⟩
      have h3 : p ≠ 3 := by rintro rfl; exact h_step_22107 ⟨2 * a * b * (a + b), by ring⟩
      have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
      have := hp.two_le
      omega
    have h_step_46720 : ¬ (p : ℤ) ∣ auxDef_9697 q.1 q.2 * auxDef_11545 q.1 q.2 * auxDef_5766 q.1 q.2 := by
      intro h
      apply h_step_22107
      have aux_sym_8200 : auxDef_9697 q.1 q.2 * auxDef_11545 q.1 q.2 * auxDef_5766 q.1 q.2 =
          ((a * b * (a + b) : ℕ) : ℤ) ∨
          auxDef_9697 q.1 q.2 * auxDef_11545 q.1 q.2 * auxDef_5766 q.1 q.2 =
          -((a * b * (a + b) : ℕ) : ℤ) := by
        unfold auxDef_5766
        rcases aux_sym_10457 hA hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rw [h1, h2] <;> push_cast
        · left; ring
        · right; ring
        · left; ring
      have : p ∣ a * b * (a + b) := by
        rcases aux_sym_8200 with h' | h' <;> rw [h'] at h
        · exact Int.natCast_dvd_natCast.mp h
        · exact Int.natCast_dvd_natCast.mp (dvd_neg.mp h)
      exact this.trans ⟨6, by ring⟩
    have h_step_1858 : ¬ (p : ℤ) ∣ auxDef_9697 q'.1 q'.2 * auxDef_11545 q'.1 q'.2 * auxDef_5766 q'.1 q'.2 := by
      simpa only [auxDef_5766, hu, aux_sym_6589] using h_step_46720
    rw [← iff_of_prime_lem_13 hA hB hp h5 h_step_46720, ← iff_of_prime_lem_13 hA' hB' hp h5 h_step_1858, hs, hs']
  calc F.card ≤ (T ×ˢ (Finset.univ ×ˢ P.powerset)).card :=
        Finset.card_le_card_of_injOn key hmaps hinj
    _ ≤ 3 * (2 * 2 ^ P.card) := by
        rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_bool,
          Finset.card_powerset]
        exact Nat.mul_le_mul_right _ Finset.card_le_three
    _ = 6 * 2 ^ P.card := by ring

end AuxNs3019.AuxNs2509

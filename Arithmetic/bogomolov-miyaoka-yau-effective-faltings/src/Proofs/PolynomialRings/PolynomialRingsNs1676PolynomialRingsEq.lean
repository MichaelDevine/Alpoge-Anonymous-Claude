module
public import Proofs.PolynomialRings.PolynomialRingsNs832PolynomialRingsNs1386

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1676
open MvPolynomial PolynomialRingsNs832

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ}
  {V : Type} [AddCommGroup V]
  (c : MvpolyPolyStruct308 law V)

variable {c}

private theorem polynomial_rings_eq_lem_6920 {α β : V → V} {D : ℕ} (hα : PolynomialRingsNs1386 c α D)
    (hβ : PolynomialRingsNs1386 c β D) :
    PolynomialRingsNs1386 c (fun v => α v - β v) ((abelianHeightsDef_752 law + 2) * D) := by
  simpa using hα.core_arithmetic_prop_lem_12 hβ

private theorem polynomial_rings_eq_lem_914 {P : V → V} {d : ℕ} (hP : PolynomialRingsNs1386 c P d) :
    PolynomialRingsNs1386 c (fun _ => 0) ((abelianHeightsDef_752 law + 2) * d) := by
  simpa using polynomial_rings_eq_lem_6920 hP hP

private theorem polynomial_rings_lt_lem_268 {P : V → V} {d : ℕ} (hP : PolynomialRingsNs1386 c P d) :
    ∀ t m : ℕ, m < 2 ^ t →
      PolynomialRingsNs1386 c (fun v => m • P v) ((abelianHeightsDef_752 law + 2) ^ (4 * t + 1) * d) := by
  set E := abelianHeightsDef_752 law + 2
  have val_fld_2826 : 0 < E := by omega
  intro t
  induction t with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by simpa using hm
    simpa using polynomial_rings_eq_lem_914 hP
  | succ t ih =>
    intro m hm
    set A := E ^ (4 * t + 1) * d with hA
    have h_sum_le_hyp_20 : d ≤ A := Nat.le_mul_of_pos_left d (by positivity)
    have h_step_hyp_8266 : E * d ≤ A :=
      Nat.mul_le_mul_right d (by simpa using Nat.pow_le_pow_right val_fld_2826 (show 1 ≤ 4 * t + 1 by omega))
    have h_step_hyp_7626 : A ≤ E * A := Nat.le_mul_of_pos_left A val_fld_2826
    have deriv_coeff_nat_deg_le_lem_6 : E ^ (4 * (t + 1) + 1) * d = E ^ 4 * A := by
      rw [hA, show 4 * (t + 1) + 1 = 4 + (4 * t + 1) by ring, pow_add, mul_assoc]
    obtain ⟨k, hm'⟩ := Nat.even_or_odd' m
    have hk : k < 2 ^ t := by rcases hm' with rfl | rfl <;> (rw [pow_succ] at hm; omega)
    have hK := ih k hk
    have IsConvexMeasureExistsPred82 := (polynomial_rings_eq_lem_914 hP).mono h_step_hyp_8266
    have hneg : PolynomialRingsNs1386 c (fun v => -(k • P v)) (E * A) := by
      simpa using polynomial_rings_eq_lem_6920 IsConvexMeasureExistsPred82 hK
    have heven : PolynomialRingsNs1386 c (fun v => (2 * k) • P v) (E * (E * A)) := by
      have h := polynomial_rings_eq_lem_6920 (hK.mono h_step_hyp_7626) hneg
      have hf : (fun v => (2 * k) • P v) = fun v => k • P v - -(k • P v) := by
        funext v; rw [sub_neg_eq_add, two_mul, add_nsmul]
      rw [hf]; exact h
    have h_le_hyp_12202 : E * (E * A) ≤ E ^ 4 * A := by
      calc E * (E * A) = E ^ 2 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right val_fld_2826 (by norm_num))
    rcases hm' with rfl | rfl
    · rw [deriv_coeff_nat_deg_le_lem_6]; exact heven.mono h_le_hyp_12202
    · have h_step_hyp_5754 : PolynomialRingsNs1386 c (fun v => -P v) (E * A) := by
        simpa using polynomial_rings_eq_lem_6920 IsConvexMeasureExistsPred82 (hP.mono h_sum_le_hyp_20)
      have h := polynomial_rings_eq_lem_6920 heven (h_step_hyp_5754.mono (Nat.le_mul_of_pos_left _ val_fld_2826))
      have hf : (fun v => (2 * k + 1) • P v) = fun v => (2 * k) • P v - -P v := by
        funext v; rw [sub_neg_eq_add, add_nsmul, one_nsmul]
      rw [hf, deriv_coeff_nat_deg_le_lem_6]
      refine h.mono ?_
      calc E * (E * (E * A)) = E ^ 3 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right val_fld_2826 (by norm_num))

private theorem polynomial_rings_eq_of_abs_lem_20 {P : V → V} {d : ℕ} (hP : PolynomialRingsNs1386 c P d) {s : ℕ}
    {a : ℤ} (ha : |a| < 2 ^ s) :
    PolynomialRingsNs1386 c (fun v => a • P v) ((abelianHeightsDef_752 law + 2) ^ (4 * s + 2) * d) := by
  have val_fld_2826 : 0 < abelianHeightsDef_752 law + 2 := by omega
  have deriv_coeff_nat_deg_le_lem_6 : (abelianHeightsDef_752 law + 2) ^ (4 * s + 2) * d =
      (abelianHeightsDef_752 law + 2) * ((abelianHeightsDef_752 law + 2) ^ (4 * s + 1) * d) := by
    ring
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · have hm : m < 2 ^ s := by
      have h0 : (m : ℤ) < 2 ^ s := by simpa using ha
      exact_mod_cast h0
    have h := polynomial_rings_lt_lem_268 hP s m hm
    simp only [natCast_zsmul]
    rw [deriv_coeff_nat_deg_le_lem_6]
    exact h.mono (Nat.le_mul_of_pos_left _ val_fld_2826)
  · have hm : m < 2 ^ s := by
      have h0 : (m : ℤ) < 2 ^ s := by simpa using ha
      exact_mod_cast h0
    have h := polynomial_rings_lt_lem_268 hP s m hm
    have IsConvexMeasureExistsPred82 := (polynomial_rings_eq_lem_914 hP).mono (Nat.mul_le_mul_right d
      (show abelianHeightsDef_752 law + 2 ≤ (abelianHeightsDef_752 law + 2) ^ (4 * s + 1) by
        simpa using Nat.pow_le_pow_right val_fld_2826 (show 1 ≤ 4 * s + 1 by omega)))
    rw [deriv_coeff_nat_deg_le_lem_6]
    simpa using polynomial_rings_eq_lem_6920 IsConvexMeasureExistsPred82 h

private theorem sum_le_lem_778 {f : ℕ → V → V} {D : ℕ} :
    ∀ n, (∀ i ≤ n, PolynomialRingsNs1386 c (f i) D) →
      PolynomialRingsNs1386 c (fun v => ∑ i ∈ Finset.range (n + 1), f i v)
        ((abelianHeightsDef_752 law + 2) ^ (3 * n) * D) := by
  set E := abelianHeightsDef_752 law + 2
  have val_fld_2826 : 0 < E := by omega
  intro n
  induction n with
  | zero => intro hf; simpa using hf 0 le_rfl
  | succ n ih =>
    intro hf
    have hS := ih fun i hi => hf i (by omega)
    have IsConvexMeasureExistsPred82 := polynomial_rings_eq_lem_914 (hf 0 (by omega))
    have hneg : PolynomialRingsNs1386 c (fun v => -f (n + 1) v) (E * (E * D)) := by
      simpa using
        polynomial_rings_eq_lem_6920 IsConvexMeasureExistsPred82 ((hf (n + 1) le_rfl).mono (Nat.le_mul_of_pos_left D val_fld_2826))
    have hB1 : E ^ (3 * n) * D ≤ E ^ (3 * n + 2) * D :=
      Nat.mul_le_mul_right D (Nat.pow_le_pow_right val_fld_2826 (by omega))
    have val_fld_2436 : E * (E * D) ≤ E ^ (3 * n + 2) * D := by
      calc E * (E * D) = E ^ 2 * D := by ring
        _ ≤ E ^ (3 * n + 2) * D := Nat.mul_le_mul_right D (Nat.pow_le_pow_right val_fld_2826 (by omega))
    have h := polynomial_rings_eq_lem_6920 (hS.mono hB1) (hneg.mono val_fld_2436)
    have hf' : (fun v => ∑ i ∈ Finset.range (n + 1 + 1), f i v) =
        fun v => ∑ i ∈ Finset.range (n + 1), f i v - -f (n + 1) v := by
      funext v; rw [Finset.sum_range_succ, sub_neg_eq_add]
    rw [hf']
    refine h.mono (le_of_eq ?_)
    rw [show 3 * (n + 1) = 3 * n + 2 + 1 by ring, pow_succ]
    ring

variable (c)

theorem poly_prop_of_coeff_lem {q : ℕ} (hq : 1 ≤ q) (π : Module.End ℤ V)
    (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) (K s : ℕ) (φ : Polynomial ℤ)
    (hK : φ.natDegree ≤ K)
    (h_step_hyp_40776 : ∀ i, |φ.coeff i| < 2 ^ s) :
    PolynomialRingsNs1386 c ⇑(Polynomial.aeval π φ)
      ((abelianHeightsDef_752 law + 2) ^ (3 * K + 2) * q ^ K * ((abelianHeightsDef_752 law + 2) ^ 4) ^ s) := by
  have hQ : 0 < q := hq
  have h_abs_hyp_36 : ∀ i ≤ K, PolynomialRingsNs1386 c (fun v => φ.coeff i • (π ^ i) v)
      ((abelianHeightsDef_752 law + 2) ^ (4 * s + 2) * q ^ K) := fun i hi =>
    polynomial_rings_eq_of_abs_lem_20 ((polynomial_rings_prop_lem_636 c π hπ i).mono (Nat.pow_le_pow_right hQ hi))
      (h_step_hyp_40776 i)
  have hsum := sum_le_lem_778 (f := fun i v => φ.coeff i • (π ^ i) v) K h_abs_hyp_36
  have h_eq_hyp_9734 : ⇑(Polynomial.aeval π φ) =
      fun v => ∑ i ∈ Finset.range (K + 1), φ.coeff i • (π ^ i) v := by
    funext v
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hK)]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [h_eq_hyp_9734]
  refine hsum.mono (le_of_eq ?_)
  generalize abelianHeightsDef_752 law + 2 = E
  rw [← pow_mul]
  ring

end Corollaries.LogCotangent.PolynomialRingsNs1676

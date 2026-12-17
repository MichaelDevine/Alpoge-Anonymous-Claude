module
public import Proofs.MvPolynomial.MvpolyPolyLinearMap6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4923
open MvPolynomial AuxNs2587

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ}
  {V : Type} [AddCommGroup V]
  (c : MvpolyEvalStruct4 law V)

variable {c}

private theorem aux_lem_31075 {α β : V → V} {D : ℕ} (hα : AuxNs4031 c α D)
    (hβ : AuxNs4031 c β D) :
    AuxNs4031 c (fun v => α v - β v) ((auxDef_12550 law + 2) * D) := by
  simpa using hα.aux_sym_60 hβ

private theorem aux_lem_4408 {P : V → V} {d : ℕ} (hP : AuxNs4031 c P d) :
    AuxNs4031 c (fun _ => 0) ((auxDef_12550 law + 2) * d) := by
  simpa using aux_lem_31075 hP hP

private theorem aux_lt_lem_1330 {P : V → V} {d : ℕ} (hP : AuxNs4031 c P d) :
    ∀ t m : ℕ, m < 2 ^ t →
      AuxNs4031 c (fun v => m • P v) ((auxDef_12550 law + 2) ^ (4 * t + 1) * d) := by
  set E := auxDef_12550 law + 2
  have aux_sym_4735 : 0 < E := by omega
  intro t
  induction t with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by simpa using hm
    simpa using aux_lem_4408 hP
  | succ t ih =>
    intro m hm
    set A := E ^ (4 * t + 1) * d with hA
    have h_step_8017 : d ≤ A := Nat.le_mul_of_pos_left d (by positivity)
    have h_step_7257 : E * d ≤ A :=
      Nat.mul_le_mul_right d (by simpa using Nat.pow_le_pow_right aux_sym_4735 (show 1 ≤ 4 * t + 1 by omega))
    have h_step_6701 : A ≤ E * A := Nat.le_mul_of_pos_left A aux_sym_4735
    have aux_sym_5406 : E ^ (4 * (t + 1) + 1) * d = E ^ 4 * A := by
      rw [hA, show 4 * (t + 1) + 1 = 4 + (4 * t + 1) by ring, pow_add, mul_assoc]
    obtain ⟨k, hm'⟩ := Nat.even_or_odd' m
    have hk : k < 2 ^ t := by rcases hm' with rfl | rfl <;> (rw [pow_succ] at hm; omega)
    have hK := ih k hk
    have aux_sym_5944 := (aux_lem_4408 hP).mono h_step_7257
    have hneg : AuxNs4031 c (fun v => -(k • P v)) (E * A) := by
      simpa using aux_lem_31075 aux_sym_5944 hK
    have heven : AuxNs4031 c (fun v => (2 * k) • P v) (E * (E * A)) := by
      have h := aux_lem_31075 (hK.mono h_step_6701) hneg
      have hf : (fun v => (2 * k) • P v) = fun v => k • P v - -(k • P v) := by
        funext v; rw [sub_neg_eq_add, two_mul, add_nsmul]
      rw [hf]; exact h
    have h_step_43846 : E * (E * A) ≤ E ^ 4 * A := by
      calc E * (E * A) = E ^ 2 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right aux_sym_4735 (by norm_num))
    rcases hm' with rfl | rfl
    · rw [aux_sym_5406]; exact heven.mono h_step_43846
    · have h_step_5044 : AuxNs4031 c (fun v => -P v) (E * A) := by
        simpa using aux_lem_31075 aux_sym_5944 (hP.mono h_step_8017)
      have h := aux_lem_31075 heven (h_step_5044.mono (Nat.le_mul_of_pos_left _ aux_sym_4735))
      have hf : (fun v => (2 * k + 1) • P v) = fun v => (2 * k) • P v - -P v := by
        funext v; rw [sub_neg_eq_add, add_nsmul, one_nsmul]
      rw [hf, aux_sym_5406]
      refine h.mono ?_
      calc E * (E * (E * A)) = E ^ 3 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right aux_sym_4735 (by norm_num))

private theorem aux_lem_32813 {P : V → V} {d : ℕ} (hP : AuxNs4031 c P d) {s : ℕ}
    {a : ℤ} (ha : |a| < 2 ^ s) :
    AuxNs4031 c (fun v => a • P v) ((auxDef_12550 law + 2) ^ (4 * s + 2) * d) := by
  have aux_sym_4735 : 0 < auxDef_12550 law + 2 := by omega
  have aux_sym_5406 : (auxDef_12550 law + 2) ^ (4 * s + 2) * d =
      (auxDef_12550 law + 2) * ((auxDef_12550 law + 2) ^ (4 * s + 1) * d) := by
    ring
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · have hm : m < 2 ^ s := by
      have h0 : (m : ℤ) < 2 ^ s := by simpa using ha
      exact_mod_cast h0
    have h := aux_lt_lem_1330 hP s m hm
    simp only [natCast_zsmul]
    rw [aux_sym_5406]
    exact h.mono (Nat.le_mul_of_pos_left _ aux_sym_4735)
  · have hm : m < 2 ^ s := by
      have h0 : (m : ℤ) < 2 ^ s := by simpa using ha
      exact_mod_cast h0
    have h := aux_lt_lem_1330 hP s m hm
    have aux_sym_5944 := (aux_lem_4408 hP).mono (Nat.mul_le_mul_right d
      (show auxDef_12550 law + 2 ≤ (auxDef_12550 law + 2) ^ (4 * s + 1) by
        simpa using Nat.pow_le_pow_right aux_sym_4735 (show 1 ≤ 4 * s + 1 by omega)))
    rw [aux_sym_5406]
    simpa using aux_lem_31075 aux_sym_5944 h

private theorem finset_sum_le_lem_64 {f : ℕ → V → V} {D : ℕ} :
    ∀ n, (∀ i ≤ n, AuxNs4031 c (f i) D) →
      AuxNs4031 c (fun v => ∑ i ∈ Finset.range (n + 1), f i v)
        ((auxDef_12550 law + 2) ^ (3 * n) * D) := by
  set E := auxDef_12550 law + 2
  have aux_sym_4735 : 0 < E := by omega
  intro n
  induction n with
  | zero => intro hf; simpa using hf 0 le_rfl
  | succ n ih =>
    intro hf
    have hS := ih fun i hi => hf i (by omega)
    have aux_sym_5944 := aux_lem_4408 (hf 0 (by omega))
    have hneg : AuxNs4031 c (fun v => -f (n + 1) v) (E * (E * D)) := by
      simpa using
        aux_lem_31075 aux_sym_5944 ((hf (n + 1) le_rfl).mono (Nat.le_mul_of_pos_left D aux_sym_4735))
    have hB1 : E ^ (3 * n) * D ≤ E ^ (3 * n + 2) * D :=
      Nat.mul_le_mul_right D (Nat.pow_le_pow_right aux_sym_4735 (by omega))
    have aux_sym_4104 : E * (E * D) ≤ E ^ (3 * n + 2) * D := by
      calc E * (E * D) = E ^ 2 * D := by ring
        _ ≤ E ^ (3 * n + 2) * D := Nat.mul_le_mul_right D (Nat.pow_le_pow_right aux_sym_4735 (by omega))
    have h := aux_lem_31075 (hS.mono hB1) (hneg.mono aux_sym_4104)
    have hf' : (fun v => ∑ i ∈ Finset.range (n + 1 + 1), f i v) =
        fun v => ∑ i ∈ Finset.range (n + 1), f i v - -f (n + 1) v := by
      funext v; rw [Finset.sum_range_succ, sub_neg_eq_add]
    rw [hf']
    refine h.mono (le_of_eq ?_)
    rw [show 3 * (n + 1) = 3 * n + 2 + 1 by ring, pow_succ]
    ring

variable (c)

theorem poly_aeval_of_coeff_lem {q : ℕ} (hq : 1 ≤ q) (π : Module.End ℤ V)
    (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) (K s : ℕ) (φ : Polynomial ℤ)
    (hK : φ.natDegree ≤ K)
    (h_step_36023 : ∀ i, |φ.coeff i| < 2 ^ s) :
    AuxNs4031 c ⇑(Polynomial.aeval π φ)
      ((auxDef_12550 law + 2) ^ (3 * K + 2) * q ^ K * ((auxDef_12550 law + 2) ^ 4) ^ s) := by
  have hQ : 0 < q := hq
  have h_step_12338 : ∀ i ≤ K, AuxNs4031 c (fun v => φ.coeff i • (π ^ i) v)
      ((auxDef_12550 law + 2) ^ (4 * s + 2) * q ^ K) := fun i hi =>
    aux_lem_32813 ((aux_lem_10421 c π hπ i).mono (Nat.pow_le_pow_right hQ hi))
      (h_step_36023 i)
  have hsum := finset_sum_le_lem_64 (f := fun i v => φ.coeff i • (π ^ i) v) K h_step_12338
  have h_step_55675 : ⇑(Polynomial.aeval π φ) =
      fun v => ∑ i ∈ Finset.range (K + 1), φ.coeff i • (π ^ i) v := by
    funext v
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hK)]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [h_step_55675]
  refine hsum.mono (le_of_eq ?_)
  generalize auxDef_12550 law + 2 = E
  rw [← pow_mul]
  ring

end AuxNs3019.AuxNs3294.AuxNs4923

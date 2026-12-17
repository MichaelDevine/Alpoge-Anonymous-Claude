import Proofs.WittVector.WittMvpolyPoly53
import Proofs.Derivation.DerivationIdealAlgHomEq
import Proofs.MvPolynomial.MvpolySubmodulePrimeIff2
import Proofs.Derivation.DerivationMvpolySubmoduleEqZero
import Proofs.MvPolynomial.MvpolyIdealFinsetLe2

noncomputable section
namespace aux_sym_5167.AuxNs4750
open MvPolynomial D

namespace AuxNs2666
variable {K : Type} [Field K]

theorem aux_lem_18666 {p : ℕ} (hp : 1 ≤ p) (ω : Fin 3 → ℕ) {u : aux_sym_1455 K} {n : ℤ}
    (hu : u.IsWeightedHomogeneous (fun v => (aux_sym_5807 ω p v : ℤ)) n) :
    (derivationMvpolyDef_4 p K u).IsWeightedHomogeneous (fun v => (aux_sym_5807 ω p v : ℤ)) (n - ω 1) := by
  have e0 : ((aux_sym_5807 ω p ((1 : Fin 3), (0 : Fin 2)) : ℕ) : ℤ) = ω 1 := by simp [aux_sym_5807]
  have e1 : ((aux_sym_5807 ω p ((1 : Fin 3), (1 : Fin 2)) : ℕ) : ℤ) = p * ω 1 := by simp [aux_sym_5807]
  have h0 := mvpoly_lem_265 hu ((1 : Fin 3), (0 : Fin 2))
  have h1 := mvpoly_lem_265 hu ((1 : Fin 3), (1 : Fin 2))
  have hX := MvPolynomial.isWeightedHomogeneous_X K (fun v => (aux_sym_5807 ω p v : ℤ)) ((1 : Fin 3), (0 : Fin 2))
  have h2 := (hX.pow (p - 1)).mul h1
  rw [e0] at h0 h2
  rw [e1] at h2
  rw [mvpoly_eq_lem_45]
  refine of_mvpoly_lem_38 h0 ?_
  convert h2 using 1
  rw [nsmul_eq_mul, Nat.cast_sub hp]
  ring

theorem aux_lem_14376 {p : ℕ} (hp : 1 ≤ p) (ω : Fin 3 → ℕ) {g u : aux_sym_1455 K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (aux_sym_5807 ω p v : ℤ)) eg)
    (hu : u.IsWeightedHomogeneous (fun v => (aux_sym_5807 ω p v : ℤ)) e) (j : ℕ) :
    (aux_decl_188 (derivationMvpolyDef_4 p K) g u (j + 1)).IsWeightedHomogeneous (fun v => (aux_sym_5807 ω p v : ℤ))
      (e + (j : ℤ) * eg - ((j : ℤ) + 1) * (ω 1 : ℤ)) := by
  induction j with
  | zero =>
    have h := aux_lem_18666 (K := K) hp ω hu
    show (derivationMvpolyDef_4 p K u).IsWeightedHomogeneous _ _
    convert h using 1
    push_cast
    ring
  | succ j ih =>
    have hng := aux_lem_18666 hp ω hg
    have h1 := hg.mul (aux_lem_18666 hp ω ih)
    have h2 := (MvPolynomial.isWeightedHomogeneous_C (fun v => (aux_sym_5807 ω p v : ℤ)) ((2 * j + 1 : ℕ) : K)).mul (hng.mul ih)
    rw [map_natCast] at h2
    show (g * derivationMvpolyDef_4 p K (aux_decl_188 (derivationMvpolyDef_4 p K) g u (j + 1)) -
      ((2 * j + 1 : ℕ) : aux_sym_1455 K) * (derivationMvpolyDef_4 p K g * aux_decl_188 (derivationMvpolyDef_4 p K) g u (j + 1))).IsWeightedHomogeneous _ _
    refine of_mvpoly_lem_38 ?_ ?_
    · convert h1 using 1
      push_cast
      ring
    · convert h2 using 1
      push_cast
      ring

theorem aux_lem_930 {p : ℕ} (hp : 1 ≤ p) (ω : Fin 3 → ℕ) {g aux_sym_6643 u : aux_sym_1455 K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (aux_sym_5807 ω p v : ℤ)) eg)
    (hw : aux_sym_6643.IsWeightedHomogeneous (fun v => (aux_sym_5807 ω p v : ℤ)) (eg + ω 1))
    (hu : u.IsWeightedHomogeneous (fun v => (aux_sym_5807 ω p v : ℤ)) e) :
    (proj p (derivationMvpolyDef_4 p K) g aux_sym_6643 u).IsWeightedHomogeneous (fun v => (aux_sym_5807 ω p v : ℤ)) (e + 2 * p * eg) := by
  unfold proj
  refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
  · convert (hg.pow (2 * p)).mul hu using 1
    rw [nsmul_eq_mul]
    push_cast
    ring
  · refine sum_mem_of_mvpoly_finset_lem_13 _ _ fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have h := ((((of_mvpoly_lem_134 hw).pow (k + 1)).mul
      (MvPolynomial.isWeightedHomogeneous_C (fun v => (aux_sym_5807 ω p v : ℤ)) (((k + 1).factorial : K)⁻¹))).mul
      (hg.pow (2 * p + 1 - 2 * (k + 1)))).mul (aux_lem_14376 hp ω hg hu k)
    rw [MvPolynomial.algebraMap_eq]
    convert h using 1
    rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega : 2 * (k + 1) ≤ 2 * p + 1)]
    push_cast
    ring

end AuxNs2666

theorem aux_lem_4645 : AuxNs2666 := by
  intro p _ K _ _ ω eg D κ δ T e aux_sym_6643 aux_sym_3055 Q aux_sym_4818 hω hg hw1 h_step_41195 hw0 h_step_37415 hQ hΔ hmem hle
  obtain ⟨aux_sym_8385, aux_sym_1264, hdiff, h_step_30888⟩ := aux_decl_743 p K (aux_sym_1455 K) (derivationMvpolyDef_4 p K) (derivationMvpolyDef_4 p K aux_sym_6643) aux_sym_6643 aux_sym_3055 hg rfl hw1
  have hX : ∀ k : ℕ, derivationMvpolyDef_4 p K (X ((2 : Fin 3), (0 : Fin 2)) ^ k) = 0 := fun k => by
    rw [Derivation.leibniz_pow, aux_eq_zero_lem_1632 p K 2 (by decide), smul_zero, smul_zero]
  have h_step_5868 : (proj p (derivationMvpolyDef_4 p K) (derivationMvpolyDef_4 p K aux_sym_6643) aux_sym_6643 (Q ^ T)).IsWeightedHomogeneous (aux_sym_5807 ω p) (T * D + 2 * p * eg) := by
    have h_step_25692 := (iff_of_mvpoly_lem_26 (aux_sym_5807 ω p) _ _).2 h_step_41195
    have h_step_8710 := (iff_of_mvpoly_lem_26 (aux_sym_5807 ω p) _ _).2 hw0
    rw [Nat.cast_add] at h_step_8710
    have h_step_39029 := (iff_of_mvpoly_lem_26 (aux_sym_5807 ω p) _ _).2 (of_mvpoly_lem_138 hQ T)
    have h := AuxNs2666.aux_lem_930 (Fact.out : p.Prime).one_lt.le ω h_step_25692 h_step_8710 h_step_39029
    refine (iff_of_mvpoly_lem_26 (aux_sym_5807 ω p) _ _).1 ?_
    convert h using 1
    push_cast
    ring
  have aux_sym_398 : ∀ ξ : Fin 3 × Fin 2 → K, eval ξ aux_sym_6643 = 0 →
      eval ξ (proj p (derivationMvpolyDef_4 p K) (derivationMvpolyDef_4 p K aux_sym_6643) aux_sym_6643 (Q ^ T)) =
        eval ξ (derivationMvpolyDef_4 p K aux_sym_6643) ^ (2 * p) * eval ξ Q ^ T := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hdiff (Q ^ T))
    have h := congrArg (eval ξ) hr
    rw [map_mul, hξ, mul_zero, map_sub, map_mul, map_pow, map_pow] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, h_step_18328⟩ := Ideal.mem_span_insert.1 hmem
  have h_step_30350 : (aux_sym_4818 ^ p * Q) ^ T -
      (α * X ((2 : Fin 3), (0 : Fin 2)) ^ (D + κ)) ^ T ∈ Ideal.span {aux_sym_6643, aux_sym_3055} := by
    rw [← Ideal.Quotient.eq, h_step_18328]
    simp only [map_pow, map_add, (Ideal.Quotient.eq_zero_iff_mem).2 hz, add_zero]
  obtain ⟨E, E', h_step_40091⟩ := Ideal.mem_span_pair.1 h_step_30350
  have hc : derivationMvpolyDef_4 p K (aux_sym_4818 ^ (p * T)) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, Nat.cast_mul, CharP.cast_eq_zero (aux_sym_1455 K) p, zero_mul, zero_mul]
  have h_step_2030 : aux_sym_4818 ^ (p * T) * proj p (derivationMvpolyDef_4 p K) (derivationMvpolyDef_4 p K aux_sym_6643) aux_sym_6643 (Q ^ T) =
      X ((2 : Fin 3), (0 : Fin 2)) ^ ((D + κ) * T) * proj p (derivationMvpolyDef_4 p K) (derivationMvpolyDef_4 p K aux_sym_6643) aux_sym_6643 (α ^ T) +
        (proj p (derivationMvpolyDef_4 p K) (derivationMvpolyDef_4 p K aux_sym_6643) aux_sym_6643 (aux_sym_6643 * E) + proj p (derivationMvpolyDef_4 p K) (derivationMvpolyDef_4 p K aux_sym_6643) aux_sym_6643 (aux_sym_3055 * E')) := by
    rw [← aux_sym_8385 _ _ hc]
    have e' : aux_sym_4818 ^ (p * T) * Q ^ T =
        X ((2 : Fin 3), (0 : Fin 2)) ^ ((D + κ) * T) * α ^ T + (aux_sym_6643 * E + aux_sym_3055 * E') := by
      rw [pow_mul, ← mul_pow, pow_mul]
      linear_combination -h_step_40091
    rw [e', aux_sym_1264, aux_sym_1264, aux_sym_8385 _ _ (hX _)]
  rw [mul_comm] at hle
  have h_step_39648 : aux_sym_4818 ^ (p * T) * proj p (derivationMvpolyDef_4 p K) (derivationMvpolyDef_4 p K aux_sym_6643) aux_sym_6643 (Q ^ T) ∈
      Ideal.span (Set.range ![X ((2 : Fin 3), (0 : Fin 2)) ^ e, aux_sym_6643 ^ p, aux_sym_3055]) := by
    have hsub : Ideal.span {aux_sym_6643 ^ p, aux_sym_3055} ≤
        Ideal.span (Set.range ![X ((2 : Fin 3), (0 : Fin 2)) ^ e, aux_sym_6643 ^ p, aux_sym_3055]) := by
      refine Ideal.span_le.2 ?_
      rintro x (rfl | rfl)
      · exact Ideal.subset_span ⟨1, rfl⟩
      · exact Ideal.subset_span ⟨2, rfl⟩
    rw [h_step_2030]
    refine Ideal.add_mem _ ?_ (Ideal.add_mem _ (hsub (h_step_30888 E).1) (hsub (h_step_30888 E').2))
    rw [← Nat.add_sub_cancel' hle, pow_add, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
  have h_step_27057 : ∀ i, (![X ((2 : Fin 3), (0 : Fin 2)) ^ e, aux_sym_6643 ^ p, aux_sym_3055] i).IsWeightedHomogeneous (aux_sym_5807 ω p)
      (![e, p * (eg + ω 1), p * (eg + ω 1)] i) := by
    intro i
    fin_cases i
    · have h := of_mvpoly_lem_138 (isWeightedHomogeneous_X K (aux_sym_5807 ω p) ((2 : Fin 3), (0 : Fin 2)))
        e
      simpa [aux_sym_5807, hω] using h
    · exact of_mvpoly_lem_138 hw0 p
    · exact h_step_37415
  have hPe := (of_mvpoly_lem_138 hΔ (p * T)).mul h_step_5868
  obtain ⟨c, hc, h_step_19795⟩ := aux_lem_23032 K (aux_sym_5807 ω p) _ _ _ _ h_step_27057 hPe h_step_39648
  refine ⟨proj p (derivationMvpolyDef_4 p K) (derivationMvpolyDef_4 p K aux_sym_6643) aux_sym_6643 (Q ^ T), c 0, c 1, c 2, h_step_5868, aux_sym_398, ?_, (h_step_19795 0).1, (h_step_19795 1).1,
    (h_step_19795 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end aux_sym_5167.AuxNs4750

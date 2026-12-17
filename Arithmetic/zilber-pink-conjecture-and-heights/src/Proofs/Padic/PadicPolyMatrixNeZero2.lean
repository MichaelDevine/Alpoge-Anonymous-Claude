import Mathlib
import Proofs.Galois.GaloisIntermediateFieldNumberField56
import Proofs.Polynomial.PolyMatrixTraceEq9
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank9
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3065
open Matrix

section
open Polynomial

theorem poly_coeff_ne_zero_lem_10 (p : ℤ[X]) (hp : p.Monic) : ∃ (k : ℕ) (h : ℤ[X]), p = X ^ k * h ∧ h.Monic ∧ h.coeff 0 ≠ 0 := by
  obtain ⟨h, e, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp.ne_zero 0
  rw [map_zero, sub_zero] at e n
  exact ⟨_, h, e, (monic_X.pow _).of_mul_monic_left (e ▸ hp), fun z => n (X_dvd_iff.2 z)⟩

theorem complex_norm_le_of_poly_lem {p : ℤ[X]} {c C : ℕ} (hd : p.natDegree ≤ c) (hc : ∀ i, |p.coeff i| ≤ C) {μ : ℂ} {B : ℕ} (hμ : ‖μ‖ ≤ B) :
    ‖(p.map (Int.castRingHom ℂ)).eval μ‖ ≤ ((c : ℝ) + 1) * C * ((B : ℝ) + 1) ^ c := by
  rw [eval_map, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd) μ]
  refine (norm_sum_le _ _).trans ?_
  have aux_sym_3389 : (0 : ℝ) ≤ B := B.cast_nonneg
  have : ∀ i ∈ Finset.range (c + 1), ‖(Int.castRingHom ℂ) (p.coeff i) * μ ^ i‖ ≤ C * ((B : ℝ) + 1) ^ c := fun i hi => by
    rw [norm_mul, norm_pow, eq_intCast, Complex.norm_intCast]
    refine mul_le_mul (by exact_mod_cast hc i) ((pow_le_pow_left₀ (norm_nonneg _) (hμ.trans (by linarith)) i).trans
      (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))) (by positivity) (by positivity)
  refine (Finset.sum_le_sum this).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

theorem complex_eval_of_poly_lem (P : ℤ[X][X]) (q : ℤ[X]) (t : ℤ) (μ : ℂ) :
    ((P.map (evalRingHom t) - C (q.eval t)).map (Int.castRingHom ℂ)).eval μ =
      (aux_sym_2639.AuxNs3977.ev P μ).eval (t : ℂ) - (q.map (Int.castRingHom ℂ)).eval (t : ℂ) := by
  rw [Polynomial.map_sub, eval_sub, map_C, eval_C, eval_intCast_map, Int.cast_id]
  congr 1
  exact RingHom.congr_fun (f := (evalRingHom μ).comp ((mapRingHom (Int.castRingHom ℂ)).comp (mapRingHom (evalRingHom t))))
    (g := (evalRingHom (t : ℂ)).comp ((evalRingHom (C μ)).comp (mapRingHom (mapRingHom (Int.castRingHom ℂ)))))
    (ringHom_ext' (ringHom_ext' (RingHom.ext_int _ _) (by simp)) (by simp)) P

theorem ring_hom_eval_eq_of_poly_lem {R : Type} [CommRing R] (φ : ℤ →+* R) (P : ℤ[X][X]) (q : ℤ[X]) (t : ℤ) :
    (P.map (evalRingHom t) - C (q.eval t)).map φ = P.map (eval₂RingHom φ (φ t)) - C (q.eval₂ φ (φ t)) := by
  have e : φ.comp (evalRingHom t) = eval₂RingHom φ (φ t) := ringHom_ext (fun a => by simp) (by simp)
  rw [Polynomial.map_sub, map_C, Polynomial.map_map, e]
  exact congrArg (_ - C ·) (RingHom.congr_fun e q)
end

theorem norm_le_of_prime_lem_29 {n l : ℕ} [Fact l.Prime] {R : aux_sym_5046 n ℚ_[l]} (hR : ∀ i j, ‖R i j‖ ≤ 1) (z : aux_sym_3583 n ℚ_[l]) : ‖R *ᵥ z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i => by
    simp only [mulVec, dotProduct]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg z) fun j _ =>
      (norm_mul_le _ _).trans ((mul_le_mul (hR i j) (norm_le_pi_norm z j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem norm_le_of_det_prime_lem {n l : ℕ} [Fact l.Prime] (S aux_sym_7730 : aux_sym_5046 n ℚ_[l]) (K V aux_sym_2361 M : aux_sym_5046 n ℤ) (aux_sym_626 ρ : ℤ) (hq : aux_sym_626 ≠ 0) (hρ : ρ ≠ 0)
    (hS : (aux_sym_626 : ℚ_[l]) • (S - 1) = aux_sym_2361.map (Int.castRingHom ℚ_[l]))
    (hP : (ρ : ℚ_[l]) • (1 - aux_sym_7730) = M.map (Int.castRingHom ℚ_[l]))
    (hK : V * aux_sym_2361 * M = K * M) (aux_sym_6395 : ¬ (l : ℤ) ∣ K.det) (hSP : S * aux_sym_7730 = aux_sym_7730) (x : aux_sym_3583 n ℚ_[l]) :
    ‖x - aux_sym_7730 *ᵥ x‖ ≤ ‖S *ᵥ x - x‖ := by
  let ι : ℤ_[l] →+* ℚ_[l] := PadicInt.Coe.ringHom
  let aux_sym_7328 := K.map (Int.castRingHom ℤ_[l])
  have hu : IsUnit aux_sym_7328.det := by
    have e : aux_sym_7328.det = ((K.det : ℤ) : ℤ_[l]) := (RingHom.map_det (Int.castRingHom ℤ_[l]) K).symm
    rw [e, PadicInt.isUnit_iff]
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => aux_sym_6395 ((PadicInt.norm_int_lt_one_iff_dvd _).1 h))
  have aux_sym_2016 : ∀ Z : aux_sym_5046 n ℤ, (Z.map (Int.castRingHom ℤ_[l])).map ι = Z.map (Int.castRingHom ℚ_[l]) := fun Z =>
    Matrix.ext fun i j => by simp [ι]
  let R : aux_sym_5046 n ℚ_[l] := (aux_sym_626 : ℚ_[l]) • ((aux_sym_7328⁻¹ * V.map (Int.castRingHom ℤ_[l])).map ι)
  have hR : ∀ i j, ‖R i j‖ ≤ 1 := fun i j => by
    simp only [R, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, norm_mul]
    exact (mul_le_mul (Padic.norm_int_le_one aux_sym_626) (PadicInt.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have e1 : (S - 1) * (1 - aux_sym_7730) = S - 1 := by rw [mul_sub, mul_one, sub_mul, one_mul, hSP, sub_self, sub_zero]
  have aux_sym_9724 : (ρ : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.2 hρ
  have e2 : 1 - aux_sym_7730 = (ρ : ℚ_[l])⁻¹ • M.map (Int.castRingHom ℚ_[l]) := by rw [← hP, smul_smul, inv_mul_cancel₀ aux_sym_9724, one_smul]
  have aux_sym_7858 : (aux_sym_7328⁻¹).map ι * aux_sym_7328.map ι = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu, Matrix.map_one _ (map_zero ι) (map_one ι)]
  have q0 : (aux_sym_626 : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.2 hq
  have e0 : S - 1 = (aux_sym_626 : ℚ_[l])⁻¹ • aux_sym_2361.map (Int.castRingHom ℚ_[l]) := by rw [← hS, smul_smul, inv_mul_cancel₀ q0, one_smul]
  have key : R * (S - 1) = 1 - aux_sym_7730 := by
    calc R * (S - 1) = R * (S - 1) * (1 - aux_sym_7730) := by rw [mul_assoc, e1]
      _ = (ρ : ℚ_[l])⁻¹ • ((aux_sym_7328⁻¹).map ι * (V * aux_sym_2361 * M).map (Int.castRingHom ℚ_[l])) := by
          rw [e0, e2]
          simp only [R, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.map_mul, aux_sym_2016, mul_assoc]
          congr 1
          field_simp
      _ = 1 - aux_sym_7730 := by rw [hK, Matrix.map_mul, ← aux_sym_2016 K, ← mul_assoc, aux_sym_7858, one_mul, e2]
  have h1 : (S - 1) *ᵥ x = S *ᵥ x - x := by rw [sub_mulVec, one_mulVec]
  calc ‖x - aux_sym_7730 *ᵥ x‖ = ‖R *ᵥ (S *ᵥ x - x)‖ := by rw [← h1, mulVec_mulVec, key, sub_mulVec, one_mulVec]
    _ ≤ _ := norm_le_of_prime_lem_29 hR _

section
open Polynomial

theorem complex_norm_le_lem_74 {s : Multiset ℂ} {aux_sym_5701 : ℝ} (h1 : 0 ≤ aux_sym_5701) (h : ∀ a ∈ s, ‖a‖ ≤ aux_sym_5701) :
    ‖(s.map fun a => (0 : ℂ) - a).prod‖ ≤ aux_sym_5701 ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    calc _ ≤ aux_sym_5701 * aux_sym_5701 ^ Multiset.card s := mul_le_mul (by rw [zero_sub, norm_neg]; exact h a (Multiset.mem_cons_self a s))
          (ih fun b hb => h b (Multiset.mem_cons_of_mem hb)) (norm_nonneg _) h1
      _ = _ := by ring

theorem complex_norm_ne_zero_of_poly_lem_3 {n : ℕ} (A : aux_sym_5046 n ℤ) (S : Set ℂ) (hS : S.Finite)
    (ex : ∀ aux_sym_1090 M2 : aux_sym_5046 n ℂ, (∀ μ ∈ S, ∀ v, A.map (Int.castRingHom ℂ) *ᵥ v = μ • v → aux_sym_1090 *ᵥ v = M2 *ᵥ v) → aux_sym_1090 = M2)
    (y : ℤ[X]) (hy : ∀ μ ∈ S, (y.map (Int.castRingHom ℂ)).eval μ = 0 ↔ μ = 0) :
    ∃ (ρ : ℤ) (V : aux_sym_5046 n ℤ), ρ ≠ 0 ∧ (V * aeval A y) * (V * aeval A y) = ρ • (V * aeval A y) ∧
      A * (ρ • 1 - V * aeval A y) = 0 ∧ ∀ aux_sym_5701 : ℝ, 1 ≤ aux_sym_5701 → (∀ μ ∈ S, ‖(y.map (Int.castRingHom ℂ)).eval μ‖ ≤ aux_sym_5701) →
        |(ρ : ℝ)| ≤ aux_sym_5701 ^ n := by
  set ι := Int.castRingHom ℂ
  set Z := aeval A y
  have hZc : Z.map ι = aeval (A.map ι) (y.map ι) := aux_sym_2639.AuxNs3977.of_ring_hom_lem_48 ι A y
  obtain ⟨k, h, hχ, hm, h0⟩ := poly_coeff_ne_zero_lem_10 Z.charpoly (charpoly_monic Z)
  set ρ := h.coeff 0
  set V : aux_sym_5046 n ℤ := -aeval Z h.divX
  set aux_sym_3429 : ℂ → ℂ := fun μ => (y.map ι).eval μ
  have ev : ∀ μ v, A.map ι *ᵥ v = μ • v → Z.map ι *ᵥ v = aux_sym_3429 μ • v := fun μ v e => by
    rw [hZc]; exact aux_sym_2639.AuxNs3977.aux_lem_13016 e _
  have hc : (Z.map ι).charpoly = X ^ k * h.map ι := by rw [charpoly_map, hχ, Polynomial.map_mul, Polynomial.map_pow, map_X]
  have aux_sym_5102 : ∀ μ ∈ S, ∀ v, v ≠ 0 → A.map ι *ᵥ v = μ • v → μ ≠ 0 → (h.map ι).eval (aux_sym_3429 μ) = 0 := fun μ m v z e n => by
    have t := aux_sym_2639.AuxNs3977.aux_lem_13016 (ev μ v e) (Z.map ι).charpoly
    rw [aeval_self_charpoly, zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    rw [hc, eval_mul, eval_pow, eval_X] at t'
    exact (mul_eq_zero.1 t').resolve_left (pow_ne_zero _ (mt (hy μ m).1 n))
  have hd : ∀ w : ℂ, (h.map ι).eval w = w * (h.divX.map ι).eval w + ρ := fun w => by
    conv_lhs => rw [← X_mul_divX_add h]
    simp [ρ]
  have hM : ∀ μ v, A.map ι *ᵥ v = μ • v → (V * Z).map ι *ᵥ v = ((ρ : ℂ) - (h.map ι).eval (aux_sym_3429 μ)) • v := fun μ v e => by
    have aux_sym_10544 : V.map ι = -aeval (Z.map ι) (h.divX.map ι) := by
      rw [Matrix.map_neg _ (map_neg ι), aux_sym_2639.AuxNs3977.of_ring_hom_lem_48]
    rw [Matrix.map_mul, ← mulVec_mulVec, ev μ v e, mulVec_smul, aux_sym_10544, neg_mulVec, aux_sym_2639.AuxNs3977.aux_lem_13016 (ev μ v e), hd, smul_neg,
      smul_smul, ← neg_smul]
    congr 1; ring
  have mv : ∀ μ ∈ S, ∀ v, v ≠ 0 → A.map ι *ᵥ v = μ • v →
      ((ρ : ℂ) - (h.map ι).eval (aux_sym_3429 μ) = 0 ∧ μ = 0) ∨ ((ρ : ℂ) - (h.map ι).eval (aux_sym_3429 μ) = ρ ∧ μ ≠ 0) := fun μ m v z e => by
    by_cases n : μ = 0
    · left; refine ⟨?_, n⟩
      rw [show aux_sym_3429 μ = 0 from (hy μ m).2 n, hd, zero_mul, zero_add, sub_self]
    · right; exact ⟨by rw [aux_sym_5102 μ m v z e n, sub_zero], n⟩
  have inj : Function.Injective fun M : aux_sym_5046 n ℤ => M.map ι := Matrix.map_injective (Int.castRingHom ℂ).injective_int
  refine ⟨ρ, V, h0, inj (ex ((V * Z * (V * Z)).map ι) ((ρ • (V * Z)).map ι) fun μ m v e => ?_),
    inj (ex ((A * (ρ • 1 - V * Z)).map ι) ((0 : aux_sym_5046 n ℤ).map ι) fun μ m v e => ?_), fun aux_sym_5701 aux_sym_8407 hb => ?_⟩
  · obtain rfl | z := eq_or_ne v 0
    · simp
    rw [Matrix.map_mul, ← mulVec_mulVec, hM μ v e, mulVec_smul, hM μ v e, smul_smul,
      show (ρ • (V * Z)).map ι = (ρ : ℂ) • (V * Z).map ι from Matrix.ext fun i j => by
        rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, smul_eq_mul, map_mul, eq_intCast], smul_mulVec, hM μ v e, smul_smul]
    rcases mv μ m v z e with ⟨t, -⟩ | ⟨t, -⟩ <;> rw [t] <;> ring_nf
  · obtain rfl | z := eq_or_ne v 0
    · simp
    rw [Matrix.map_zero _ (map_zero ι), zero_mulVec, Matrix.map_mul, ← mulVec_mulVec,
      show (ρ • 1 - V * Z).map ι = (ρ : ℂ) • 1 - (V * Z).map ι from Matrix.ext fun i j => by
        rw [Matrix.map_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, map_sub,
          smul_eq_mul, smul_eq_mul, map_mul, eq_intCast, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp, sub_mulVec, smul_mulVec, one_mulVec, hM μ v e, ← sub_smul,
      mulVec_smul, e, smul_smul]
    rcases mv μ m v z e with ⟨t, t'⟩ | ⟨t, t'⟩
    · rw [t', mul_zero, zero_smul]
    · rw [t, sub_self, zero_mul, zero_smul]
  have aux_sym_2720 := IsAlgClosed.splits (h.map ι)
  have aux_sym_1417 : ∀ ν ∈ (h.map ι).roots, ‖ν‖ ≤ aux_sym_5701 := fun ν hν => by
    have aux_sym_6612 : (h.map ι).eval ν = 0 := (mem_roots (hm.map ι).ne_zero).1 hν
    have r1 : (Z.map ι).charpoly.eval ν = 0 := by rw [hc, eval_mul, aux_sym_6612, mul_zero]
    rw [eval_charpoly] at r1
    obtain ⟨v, z, aux_sym_6589⟩ := Matrix.exists_mulVec_eq_zero_iff.2 r1
    have e : Z.map ι *ᵥ v = ν • v := by
      rw [sub_mulVec, sub_eq_zero] at aux_sym_6589
      rw [← aux_sym_6589]; funext i; simp [mulVec_diagonal]
    let Φ : ℂ[X] := ∏ rr ∈ hS.toFinset, (X - C (aux_sym_3429 rr))
    have h1 : aeval (Z.map ι) Φ = 0 := ex _ _ fun μ m w e' => by
      rw [aux_sym_2639.AuxNs3977.aux_lem_13016 (ev μ w e'), zero_mulVec, eval_prod]
      rw [Finset.prod_eq_zero (hS.mem_toFinset.2 m) (by simp), zero_smul]
    have h2 := aux_sym_2639.AuxNs3977.aux_lem_13016 e Φ
    rw [h1, zero_mulVec] at h2
    have h3 := (smul_eq_zero.1 h2.symm).resolve_right z
    rw [eval_prod, Finset.prod_eq_zero_iff] at h3
    obtain ⟨rr, m, t⟩ := h3
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at t
    exact t ▸ hb rr (hS.mem_toFinset.1 m)
  have e0 : (ρ : ℂ) = ((h.map ι).roots.map fun a => (0 : ℂ) - a).prod := by
    rw [← aux_sym_2720.eval_eq_prod_roots_of_monic (hm.map ι) 0, ← coeff_zero_eq_eval_zero, coeff_map]
    rfl
  have c1 : Multiset.card (h.map ι).roots ≤ n := by
    rw [splits_iff_card_roots.1 aux_sym_2720, natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int]
    have := charpoly_natDegree_eq_dim Z
    rw [hχ, (monic_X.pow k).natDegree_mul hm, natDegree_X_pow, Fintype.card_fin] at this
    omega
  calc |(ρ : ℝ)| = ‖(ρ : ℂ)‖ := (Complex.norm_intCast ρ).symm
    _ ≤ aux_sym_5701 ^ Multiset.card (h.map ι).roots := e0 ▸ complex_norm_le_lem_74 (by linarith) aux_sym_1417
    _ ≤ aux_sym_5701 ^ n := pow_le_pow_right₀ aux_sym_8407 c1
end

section
open Polynomial aux_sym_2639.AuxNs3977 aux_sym_6671.L
open aux_sym_7836 (aux_sym_3395 aux_sym_10647)

theorem aux_le_lem_2846 (K B : ℕ) : K ≤ (B + 2) ^ K := K.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) K)

theorem eval_le_of_poly_coeff_lem {p : ℤ[X]} {c C : ℕ} (hd : p.natDegree ≤ c) (hc : ∀ i, |p.coeff i| ≤ C) {z c' : ℕ} (hz : z ≤ c') :
    |p.eval (z : ℤ)| ≤ ((c + 1) * C * (c' + 1) ^ c : ℕ) := by
  have t := complex_norm_le_of_poly_lem hd hc (μ := (z : ℂ)) (B := c') (by rw [Complex.norm_natCast]; exact_mod_cast hz)
  rw [show ((z : ℂ)) = (((z : ℤ) : ℤ) : ℂ) by push_cast; rfl, eval_intCast_map, eq_intCast, Complex.norm_intCast] at t
  exact_mod_cast t

theorem aeval_eval_eq_of_poly_lem (p : ℤ[X]) (t : ℤ) : aeval (t : ℚ) p = ((p.eval t : ℤ) : ℚ) := by
  rw [aeval_def, eval₂_at_intCast, eq_intCast, Int.cast_id]

theorem aeval_eval_exists_of_poly_lem {n : ℕ} (G : aux_sym_5046 n ℤ[X]) (aux_sym_9284 : ℤ) (hG : ∀ i j, (G i j).coeff 0 = if i = j then aux_sym_9284 else 0) (N w : ℤ)
    (q : ℤ[X]) (u' : ℤ) (hq : q.eval (aux_sym_9284 * N * w) = aux_sym_9284 * u') (hu : u' ≠ 0) (hQ : aux_sym_9284 ≠ 0) :
    ∃ H : aux_sym_5046 n ℤ, (((q.eval (aux_sym_9284 * N * w) : ℤ) : ℚ))⁻¹ • G.map (aeval ((aux_sym_9284 * N * w : ℤ) : ℚ)) =
      (u' : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • aux_sym_3395 H) := by
  have k : ∀ i j, ∃ h : ℤ, (G i j).eval (aux_sym_9284 * N * w) = (if i = j then aux_sym_9284 else 0) + aux_sym_9284 * N * w * h := fun i j => by
    obtain ⟨h, e⟩ := sub_dvd_eval_sub (aux_sym_9284 * N * w) 0 (G i j)
    exact ⟨h, by rw [← hG, coeff_zero_eq_eval_zero, ← sub_eq_iff_eq_add', e, sub_zero]⟩
  choose H hH using k
  refine ⟨Matrix.of H, Matrix.ext fun i j => ?_⟩
  have q0 : (aux_sym_9284 : ℚ) ≠ 0 := Int.cast_ne_zero.2 hQ
  have u0 : (u' : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, aux_sym_3395, Matrix.of_apply,
    aeval_eval_eq_of_poly_lem, hH, hq]
  split_ifs <;> push_cast <;> field_simp <;> ring


theorem eq_of_prime_lem_40 {n l : ℕ} [Fact l.Prime] {c : ℤ} {X W : aux_sym_5046 n ℚ} {Y : aux_sym_5046 n ℤ} (h : (c : ℚ) • (X - W) = aux_sym_3395 Y) :
    (c : ℚ_[l]) • (E.aux_sym_274 X - E.aux_sym_274 W) = Y.map (Int.castRingHom ℚ_[l]) := Matrix.ext fun i j => by
  have := congrArg (fun r : ℚ => (r : ℚ_[l])) (congrFun (congrFun h i) j)
  simpa [E.aux_sym_274, aux_sym_3395] using this

theorem eq_of_prime_lem_83 {n l : ℕ} [Fact l.Prime] : (E.aux_sym_274 (1 : aux_sym_5046 n ℚ) : aux_sym_5046 n ℚ_[l]) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem aux_lem_24869 : aux_sym_8900 := by
  intro D
  have a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3 := aux_sym_9078.F.aux_lem_26161 aux_sym_9078.F.aux_lem_3728
  obtain ⟨c, h_step_25378⟩ := aux_lem_31456 a2 (1 + D.n + D.n)
  obtain ⟨e1, he1⟩ : ∃ e, e = (c + 1) + c + (c + 1) * c := ⟨_, rfl⟩
  obtain ⟨e2, aux_sym_5187⟩ : ∃ e, e = (c + 1) + (1 + e1) + c := ⟨_, rfl⟩
  refine ⟨c + e1 + e2 * D.n, fun 𝔱 x B a f d aux_sym_1012 hT => ?_⟩
  set ι := Int.castRingHom ℂ
  set h_step_47922 := ad D.L ℤ a
  set aux_sym_8442 := h_step_47922.map ι
  have aux_sym_1323 : ad D.L ℚ (aux_sym_7755 a) = aux_sym_3395 h_step_47922 := (aux_sym_2962.AuxNs5446.aux_eq_lem_10227 (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (aux_sym_7755 a)).map (Rat.cast : ℚ → ℂ) = aux_sym_8442 := aux_sym_1323 ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  have hx : x ∈ D.X := aux_sym_1012.1
  have H : aux_sym_2902.aux_sym_8701 D x (aux_sym_7755 a) := by
    show ad D.L ℝ x *ᵥ aux_sym_8218 (aux_sym_7755 a) = 0
    refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ aux_sym_8218 (aux_sym_7755 a) = 0) ?_ ?_ ?_ ?_ aux_sym_1012.2.2
    · rintro _ ⟨b, hb, rfl⟩
      rw [aux_eq_lem_10312, aux_eq_lem_11692, eq_of_matrix_lem_481, show ad D.L ℚ (aux_sym_7755 a) *ᵥ b = 0 from ((hT.ker b).1.1 hb)]
      funext i; simp [aux_sym_8218]
    · rw [aux_eq_zero_lem_1359, zero_mulVec]
    · intro y z _ _ hy hz; rw [aux_sym_5935, add_mulVec, hy, hz, add_zero]
    · intro r y _ hy; rw [aux_sym_8511, smul_mulVec, hy, smul_zero]
  have aux_sym_7337 := @ex D x hx (aux_sym_7755 a) H aux_sym_8442 hA
  have ex' : ∀ aux_sym_1090 M2 : aux_sym_5046 D.n ℂ, (∀ μ ∈ aux_sym_5458 aux_sym_8442, ∀ v, aux_sym_8442 *ᵥ v = μ • v → aux_sym_1090 *ᵥ v = M2 *ᵥ v) → aux_sym_1090 = M2 :=
    fun aux_sym_1090 M2 hh => aux_sym_7337 fun μ m _ v k => hh μ m v k
  obtain ⟨s1, s2, aux_sym_7098⟩ := aux_sym_251 h_step_47922
  have hfr : ∀ (μ : ℂ) v, v ≠ 0 → aux_sym_8442 *ᵥ v = μ • v → ‖μ‖ ≤ B := fun μ v z e => by
    have t := aux_lem_13016 e (f.map ι)
    rw [← of_ring_hom_lem_48, hT.aux_sym_5331.2.2.2.1, Matrix.map_zero _ (map_zero ι), zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    refine hT.aux_sym_5331.2.2.2.2 μ (mem_rootSet.2 ⟨hT.aux_sym_5331.1.ne_zero, ?_⟩)
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]; exact t'
  have h_step_43592 : ∀ μ ∈ aux_sym_5458 aux_sym_8442, ‖μ‖ ≤ B := fun μ m => by
    rcases m with rfl | ⟨v, z, e | e⟩
    · simp
    · exact hfr μ v z e
    · exact norm_neg μ ▸ hfr (-μ) v z (by rw [neg_smul, ← e, neg_mulVec, neg_neg])
  obtain ⟨P, q, m, z₀, u⟩ := h_step_25378 (aux_sym_5458 aux_sym_8442) B s1 s2 fun μ hμ => ⟨(aux_sym_7098 μ hμ).1, h_step_43592 μ hμ, (aux_sym_7098 μ hμ).2⟩
  obtain ⟨h_step_28935, hPc, hqs, hm0, hz₀, aux_sym_2439, hqz⟩ := u.sz
  have hy0 : ∀ μ ∈ aux_sym_5458 aux_sym_8442, ((P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).map ι).eval μ = 0 ↔ μ = 0 := fun μ hμ => by
    rw [complex_eval_of_poly_lem, Int.cast_natCast, ← u.zero (.inl rfl), sub_eq_zero]
    exact ⟨fun t => u.inj hμ (.inl rfl) t, fun t => t ▸ rfl⟩
  obtain ⟨ρ, V, h_step_22640, h_step_24407, h_step_32240, h_step_46986⟩ := complex_norm_ne_zero_of_poly_lem_3 h_step_47922 (aux_sym_5458 aux_sym_8442) s1 ex' _ hy0
  obtain ⟨C1, h_step_19797⟩ : ∃ C1 : ℕ, C1 = (c + 1) * (B + 2) ^ c * (c + 1) ^ c := ⟨_, rfl⟩
  have hqc : ∀ i, |q.coeff i| ≤ ((B + 2) ^ c : ℕ) := hqs.2
  have hQz : |q.eval (z₀ : ℤ)| ≤ C1 := h_step_19797 ▸ eval_le_of_poly_coeff_lem hqs.1 hqc hz₀
  have hPz : ∀ k, |(P.coeff k).eval (z₀ : ℤ)| ≤ C1 := fun k => h_step_19797 ▸ eval_le_of_poly_coeff_lem (hPc k).1 (hPc k).2 hz₀
  have h_step_33282 : (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).natDegree ≤ c :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_map_le (f := evalRingHom (z₀ : ℤ)) (p := P)).trans h_step_28935) (by rw [natDegree_C]; exact Nat.zero_le _))
  have hyc : ∀ i, |(P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).coeff i| ≤ ((2 * C1 : ℕ) : ℤ) := fun i => by
    rw [coeff_sub, coeff_map, coeff_C, coe_evalRingHom, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    push_cast
    split_ifs
    · linarith [hPz i, hQz]
    · rw [abs_zero]; linarith [hPz i, abs_nonneg ((P.coeff i).eval (z₀ : ℤ))]
  obtain ⟨aux_sym_5701, h_step_36785⟩ : ∃ aux_sym_5701 : ℕ, aux_sym_5701 = (c + 1) * (2 * C1) * (B + 1) ^ c := ⟨_, rfl⟩
  have h_step_15403 : 0 < C1 := by rw [h_step_19797]; positivity
  have h_step_18076 : 0 < aux_sym_5701 := by rw [h_step_36785]; positivity
  have h_step_54782 : ρ.natAbs ≤ aux_sym_5701 ^ D.n := by
    have t := h_step_46986 aux_sym_5701 (by exact_mod_cast h_step_18076) fun μ hμ => (complex_norm_le_of_poly_lem h_step_33282 hyc (h_step_43592 μ hμ)).trans_eq (by rw [h_step_36785]; push_cast; ring)
    have : (ρ.natAbs : ℝ) ≤ (aux_sym_5701 : ℝ) ^ D.n := by rw [Nat.cast_natAbs]; push_cast; exact t
    exact_mod_cast this
  refine ⟨(q.eval 0 * q.eval (z₀ : ℤ) * ρ).natAbs, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero aux_sym_2439 hqz) h_step_22640), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    have aux_sym_6691 : 2 ≤ B + 2 := by omega
    have h1 : (q.eval 0).natAbs ≤ (B + 2) ^ c := by
      have := hqc 0
      rw [coeff_zero_eq_eval_zero] at this
      exact Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact_mod_cast this)
    have h2 : (q.eval (z₀ : ℤ)).natAbs ≤ C1 := Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact hQz)
    have aux_sym_9197 : C1 ≤ (B + 2) ^ e1 := by
      rw [h_step_19797, he1, pow_add, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (aux_le_lem_2846 _ _) le_rfl) (Nat.pow_le_pow_left (aux_le_lem_2846 _ _) _)
    have h_step_14542 : aux_sym_5701 ≤ (B + 2) ^ e2 := by
      calc aux_sym_5701 = (c + 1) * (2 * C1) * (B + 1) ^ c := h_step_36785
        _ ≤ (B + 2) ^ (c + 1) * ((B + 2) ^ 1 * (B + 2) ^ e1) * (B + 2) ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul (aux_le_lem_2846 _ _) (Nat.mul_le_mul (by rw [pow_one]; exact aux_sym_6691) aux_sym_9197)) (Nat.pow_le_pow_left (by omega) _)
        _ = (B + 2) ^ e2 := by rw [aux_sym_5187, pow_add, pow_add, pow_add]; ring
    calc _ ≤ (B + 2) ^ c * (B + 2) ^ e1 * ((B + 2) ^ e2) ^ D.n :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (h2.trans aux_sym_9197)) (h_step_54782.trans (Nat.pow_le_pow_left h_step_14542 _))
      _ = _ := by rw [pow_add, pow_add, pow_mul]
  · intro l _ N hl hN h_step_13391
    have hp : l.Prime := Fact.out
    have hz : ∀ z : ℤ, (z : ZMod l) = 0 ↔ (l : ℤ) ∣ z := fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z l
    have hl' : ¬ (l : ℤ) ∣ q.eval 0 * q.eval (z₀ : ℤ) * ρ := fun h => hl (Int.natCast_dvd.1 h)
    have h_step_55770 : ((q.eval 0 : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((hz _).1 h) _) _)
    have h_step_20305 : ((q.eval (z₀ : ℤ) : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((hz _).1 h) _) _)
    have h_step_30785 : ((ρ : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_right ((hz _).1 h) _)
    have h_step_18021 : ¬ l ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_comm.1 h_step_13391)
    have fN : (N : ZMod l) ≠ 0 := fun h => h_step_18021 ((ZMod.natCast_eq_zero_iff N l).1 h)
    obtain ⟨w, hw⟩ : ∃ w : ℤ, ((q.eval 0 * N * w : ℤ) : ZMod l) = ((z₀ : ℤ) : ZMod l) := by
      refine ⟨((((z₀ : ℤ) : ZMod l) * (((q.eval 0 : ℤ) : ZMod l) * (N : ZMod l))⁻¹ : ZMod l).val : ℤ), ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      field_simp
    set φ := Int.castRingHom (ZMod l)
    have hφt : φ (q.eval 0 * N * w) = φ (z₀ : ℤ) := hw
    have hqt : φ (q.eval (q.eval 0 * N * w)) = φ (q.eval (z₀ : ℤ)) := by rw [← eval₂_hom, hφt, eval₂_hom]
    have h_step_14006 : φ (q.eval (q.eval 0 * N * w)) ≠ 0 := hqt ▸ h_step_20305
    have h_step_10853 : q.eval (q.eval 0 * N * w) ≠ 0 := fun h => h_step_14006 (by rw [h, map_zero])
    obtain ⟨aux_sym_2730, h_step_3248⟩ := sub_dvd_eval_sub (q.eval 0 * N * w) 0 q
    have h_step_22354 : q.eval (q.eval 0 * N * w) = q.eval 0 * (1 + N * w * aux_sym_2730) := by linear_combination h_step_3248
    have hu0 : (1 + N * w * aux_sym_2730 : ℤ) ≠ 0 := fun h => h_step_10853 (by rw [h_step_22354, h, mul_zero])
    have ht' : aeval ((q.eval 0 * N * w : ℤ) : ℚ) q ≠ 0 := by rw [aeval_eval_eq_of_poly_lem]; exact Int.cast_ne_zero.2 h_step_10853
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 ht'
    have aux_sym_5270 : aeval (0 : ℂ) (aux_sym_2072 P q ((q.eval 0 * N * w : ℤ) : ℚ)) = 1 := by
      rw [(aux_sym_9077 P q _ 0).1, u.zero (.inl rfl), ← (aux_sym_9077 P q _ 0).2, inv_mul_cancel₀ n']
    obtain ⟨Is, inv, fix⟩ := aux_sym_369 hx H hA aux_sym_5270 fun μ m ν m' aux_sym_7560 => by
      have := congrArg (eval ((((q.eval 0 * N * w : ℤ) : ℚ)) : ℂ)) (u.mul μ m ν m' aux_sym_7560)
      rw [eval_mul, eval_mul, ← (aux_sym_9077 P q _ 0).2] at this
      rw [(aux_sym_9077 P q _ _).1, (aux_sym_9077 P q _ _).1, (aux_sym_9077 P q _ _).1, mul_mul_mul_comm, ← this]
      field_simp
    set s := aeval (ad D.L ℚ (aux_sym_7755 a)) (aux_sym_2072 P q ((q.eval 0 * N * w : ℤ) : ℚ))
    have aux_sym_5952 : ∀ (A' : aux_sym_5046 D.n ℤ) (sg : ℂ → ℂ), (∀ μ v, aux_sym_8442 *ᵥ v = μ • v → A'.map ι *ᵥ v = sg μ • v) →
        (∀ μ ∈ aux_sym_5458 aux_sym_8442, -μ ∈ aux_sym_5458 aux_sym_8442 → sg μ ∈ aux_sym_5458 aux_sym_8442) → ∀ i j, (aeval (A'.map C) P i j).coeff 0 = if i = j then q.eval 0 else 0 := by
      intro A' sg h_step_44587 h_step_21217 i j
      have := Matrix.map_injective (Int.castRingHom ℂ).injective_int (aux_sym_7337 (M := (((aeval (A'.map C) P).map (·.coeff 0))).map ι)
        (M' := (q.coeff 0 • (1 : aux_sym_5046 D.n ℤ)).map ι) fun μ m m' v k => (aux_sym_5930 P 0 (h_step_44587 μ v k)).trans (by
          rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.aux_sym_3864 _ (h_step_21217 μ m m')).1,
            Int.cast_smul_eq_zsmul]))
      have t := congrFun (congrFun this i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at t
      rw [t, coeff_zero_eq_eval_zero]; split_ifs <;> simp
    have aux_sym_10825 := aux_sym_5952 h_step_47922 id (fun μ v k => k) fun μ m _ => m
    have G2 := aux_sym_5952 (-h_step_47922) Neg.neg (fun μ v k => by rw [Matrix.map_neg _ (map_neg ι), neg_mulVec, k, neg_smul]) fun μ _ m' => m'
    obtain ⟨H1, h_step_6656⟩ := aeval_eval_exists_of_poly_lem _ _ aux_sym_10825 N w q _ h_step_22354 hu0 aux_sym_2439
    obtain ⟨H2, h_step_43708⟩ := aeval_eval_exists_of_poly_lem _ _ G2 N w q _ h_step_22354 hu0 aux_sym_2439
    have hs : s = ((1 + N * w * aux_sym_2730 : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • aux_sym_3395 H1) := by
      rw [← h_step_6656, ← aeval_eval_eq_of_poly_lem, ← aux_sym_7609, ← aux_sym_1323]
    have hs' : aeval (-ad D.L ℚ (aux_sym_7755 a)) (aux_sym_2072 P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        ((1 + N * w * aux_sym_2730 : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • aux_sym_3395 H2) := by
      rw [← h_step_43708, ← aeval_eval_eq_of_poly_lem, ← aux_sym_7609, aux_sym_1323, aux_sym_3395, aux_sym_3395, Matrix.map_neg _ Int.cast_neg]
    have hs0 : s = (aeval ((q.eval 0 * N * w : ℤ) : ℚ) q)⁻¹ • (aeval (h_step_47922.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) := by
      show aeval (ad D.L ℚ (aux_sym_7755 a)) _ = _
      rw [aux_sym_1323]; exact aux_sym_7609 P q _ h_step_47922
    generalize hu : (1 + N * w * aux_sym_2730 : ℤ) = u at hs hs' h_step_22354 hu0
    obtain ⟨ε, aux_sym_3785, hε2⟩ : ∃ ε : ℤ, ((u.natAbs : ℤ)) = ε * u ∧ ε * ε = 1 := by
      rcases Int.natAbs_eq u with h | h
      · exact ⟨1, by linarith, by norm_num⟩
      · exact ⟨-1, by linarith, by norm_num⟩
    have h_step_19954 : ((u.natAbs : ℕ) : ℚ) = ε * u := by
      rw [show ((u.natAbs : ℕ) : ℚ) = ((u.natAbs : ℤ) : ℚ) from (Int.cast_natCast _).symm, aux_sym_3785, Int.cast_mul]
    have aux_sym_1952 : (u : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu0
    have hsi : s⁻¹ = aeval (-ad D.L ℚ (aux_sym_7755 a)) (aux_sym_2072 P q ((q.eval 0 * N * w : ℤ) : ℚ)) := Matrix.inv_eq_right_inv inv
    refine ⟨s, u.natAbs, (ε * w) • (H1 - aux_sym_2730 • 1), Is.2.2, fun b hb => fix b ((hT.ker b).1.1 hb), ?_,
      ⟨Int.natAbs_pos.2 hu0, (isUnit_det_of_right_inverse inv).ne_zero, ε • (1 + (N * w) • H1), ε • (1 + (N * w) • H2), ?_, ?_⟩,
      ?_, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => h_step_14006 ?_)
        rw [h_step_22354, map_mul, show φ u = 0 from (hz u).2 (Int.natCast_dvd.2 h), mul_zero]
      · show Nat.gcd u.natAbs N = 1
        have h1 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ u := Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
        have h3 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ 1 := by
          have := dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 w) aux_sym_2730)
          rwa [show u - ↑N * w * aux_sym_2730 = 1 by rw [← hu]; ring] at this
        exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by simpa using h3))
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [aux_sym_3395, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_step_19954]
      split_ifs <;> push_cast <;> field_simp
    · rw [hsi, hs']
      refine Matrix.ext fun i j => ?_
      simp only [aux_sym_3395, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_step_19954]
      split_ifs <;> push_cast <;> field_simp
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [aux_sym_3395, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, h_step_19954]
      have hu' : (u : ℚ) = 1 + N * w * aux_sym_2730 := by rw [← hu]; push_cast; ring
      split_ifs <;> push_cast <;> field_simp <;> rw [hu'] <;> ring
    · intro aux_sym_1878 _
      set aux_sym_8455 := aeval h_step_47922 (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ)))
      set aux_sym_2361 := aeval h_step_47922 (P.map (evalRingHom (q.eval 0 * N * w)) - C (q.eval (q.eval 0 * N * w)))
      set aux_sym_3623 : aux_sym_5046 D.n ℚ := 1 - (ρ : ℚ)⁻¹ • aux_sym_3395 (V * aux_sym_8455)
      have h_step_25401 : (ρ : ℚ) ≠ 0 := Int.cast_ne_zero.2 h_step_22640
      have h_step_38187 : ∀ A X : aux_sym_5046 D.n ℤ, aux_sym_3395 A * aux_sym_3395 X = aux_sym_3395 (A * X) := fun A X => (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
      have h_step_14678 : aux_sym_3395 h_step_47922 * aux_sym_3623 = 0 := by
        have e : aux_sym_3623 = (ρ : ℚ)⁻¹ • aux_sym_3395 (ρ • 1 - V * aux_sym_8455) := Matrix.ext fun i j => by
          simp only [aux_sym_3623, aux_sym_3395, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> push_cast <;> field_simp
        rw [e, Matrix.mul_smul, h_step_38187, h_step_32240]
        ext i j; simp [aux_sym_3395]
      have hcol : ∀ j, ad D.L ℚ (aux_sym_7755 a) *ᵥ (fun k => aux_sym_3623 k j) = 0 := fun j => funext fun i => by
        have := congrFun (congrFun h_step_14678 i) j
        rw [aux_sym_1323]; simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hsP : s * aux_sym_3623 = aux_sym_3623 := Matrix.ext fun i j => by
        have := congrFun (fix _ (hcol j)) i
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hmem : (E.aux_sym_274 aux_sym_3623 : aux_sym_5046 D.n ℚ_[l]) *ᵥ aux_sym_1878 ∈ aux_sym_1211 l 𝔱 := by
        have e : (E.aux_sym_274 aux_sym_3623 : aux_sym_5046 D.n ℚ_[l]) *ᵥ aux_sym_1878 = ∑ j, aux_sym_1878 j • aux_sym_2639.aux_sym_9275 (fun k => aux_sym_3623 k j) := funext fun i => by
          simp [mulVec, dotProduct, E.aux_sym_274, aux_sym_2639.aux_sym_9275, Finset.sum_apply, mul_comm]
        rw [e]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hT.ker _).1.2 (hcol j), rfl⟩)
      have h_step_15310 : aux_sym_3395 aux_sym_2361 = (aeval (h_step_47922.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) -
          ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • 1 := by
        have h_step_44587 := of_ring_hom_lem_48 (evalRingHom (q.eval 0 * N * w)) (h_step_47922.map C) P
        rw [show (h_step_47922.map C).map (evalRingHom (q.eval 0 * N * w)) = h_step_47922 from Matrix.ext fun i j => by simp] at h_step_44587
        ext i j
        simp only [aux_sym_2361, map_sub, aeval_C, ← h_step_44587, Algebra.algebraMap_eq_smul_one, aux_sym_3395, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, aeval_eval_eq_of_poly_lem, smul_eq_mul, coe_evalRingHom]
        push_cast; split_ifs <;> simp
      have h_step_36126 : ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • (s - 1) = aux_sym_3395 aux_sym_2361 := by
        rw [h_step_15310, hs0, aeval_eval_eq_of_poly_lem, smul_sub, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 h_step_10853), one_smul]
      have hS := eq_of_prime_lem_40 (l := l) h_step_36126
      rw [eq_of_prime_lem_83] at hS
      have h_step_8840 : ((ρ : ℤ) : ℚ) • (1 - aux_sym_3623) = aux_sym_3395 (V * aux_sym_8455) := by
        simp only [aux_sym_3623, sub_sub_cancel, smul_smul, mul_inv_cancel₀ h_step_25401, one_smul]
      have hP := eq_of_prime_lem_40 (l := l) h_step_8840
      rw [eq_of_prime_lem_83] at hP
      have hK : V * aux_sym_2361 * (V * aux_sym_8455) = (ρ • 1 + V * (aux_sym_2361 - aux_sym_8455)) * (V * aux_sym_8455) := by
        calc V * aux_sym_2361 * (V * aux_sym_8455) = V * aux_sym_8455 * (V * aux_sym_8455) + V * (aux_sym_2361 - aux_sym_8455) * (V * aux_sym_8455) := by noncomm_ring
          _ = _ := by rw [h_step_24407, add_mul, smul_mul, one_mul]
      have h_step_24546 : aux_sym_2361.map φ = aux_sym_8455.map φ := by
        simp only [aux_sym_2361, aux_sym_8455]
        rw [of_ring_hom_lem_48, of_ring_hom_lem_48, ring_hom_eval_eq_of_poly_lem, ring_hom_eval_eq_of_poly_lem, hφt]
      have h_step_38958 : φ.mapMatrix (ρ • 1 + V * (aux_sym_2361 - aux_sym_8455)) = φ ρ • (1 : aux_sym_5046 D.n (ZMod l)) := by
        rw [map_add, map_mul, map_sub, RingHom.mapMatrix_apply φ aux_sym_2361, RingHom.mapMatrix_apply φ aux_sym_8455, h_step_24546, sub_self, mul_zero, add_zero]
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have aux_sym_6395 : ¬ (l : ℤ) ∣ (ρ • 1 + V * (aux_sym_2361 - aux_sym_8455)).det := fun hd => by
        have e := (hz _).2 hd
        rw [← eq_intCast φ, RingHom.map_det, h_step_38958, det_smul, det_one, mul_one, Fintype.card_fin] at e
        exact pow_ne_zero _ h_step_30785 e
      have hSP : (E.aux_sym_274 s : aux_sym_5046 D.n ℚ_[l]) * E.aux_sym_274 aux_sym_3623 = E.aux_sym_274 aux_sym_3623 :=
        (Matrix.map_mul (f := Rat.castHom ℚ_[l])).symm.trans (congrArg (·.map (Rat.castHom ℚ_[l])) hsP)
      refine ⟨E.aux_sym_274 aux_sym_3623 *ᵥ aux_sym_1878, ⟨Submodule.mem_top, hmem⟩, ?_⟩
      rw [pow_zero, one_mul]
      exact norm_le_of_det_prime_lem _ _ _ V aux_sym_2361 (V * aux_sym_8455) _ ρ h_step_10853 h_step_22640 hS hP hK aux_sym_6395 hSP aux_sym_1878
end

end aux_sym_6671.aux_sym_3065

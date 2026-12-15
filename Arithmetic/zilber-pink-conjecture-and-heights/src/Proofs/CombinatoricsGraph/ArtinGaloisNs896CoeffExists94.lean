import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs896LinearRecurrenceNs94
import Proofs.LinearRecurrence.MatrixLinearNs1606PolynomialRings392
import Proofs.ArtinGalois.FArtinGalois2266
import Proofs.PolynomialRings.PolynomialRingsEqPart7

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs896
open Matrix

section
open Polynomial

theorem coeff_exists_lem_94 (p : ℤ[X]) (hp : p.Monic) : ∃ (k : ℕ) (h : ℤ[X]), p = X ^ k * h ∧ h.Monic ∧ h.coeff 0 ≠ 0 := by
  obtain ⟨h, e, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp.ne_zero 0
  rw [map_zero, sub_zero] at e n
  exact ⟨_, h, e, (monic_X.pow _).of_mul_monic_left (e ▸ hp), fun z => n (X_dvd_iff.2 z)⟩

theorem norm_le_of_coeff_nat_deg_lem {p : ℤ[X]} {c C : ℕ} (hd : p.natDegree ≤ c) (hc : ∀ i, |p.coeff i| ≤ C) {μ : ℂ} {B : ℕ} (hμ : ‖μ‖ ≤ B) :
    ‖(p.map (Int.castRingHom ℂ)).eval μ‖ ≤ ((c : ℝ) + 1) * C * ((B : ℝ) + 1) ^ c := by
  rw [eval_map, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd) μ]
  refine (norm_sum_le _ _).trans ?_
  have matrix_linear_eq_lem_4104 : (0 : ℝ) ≤ B := B.cast_nonneg
  have : ∀ i ∈ Finset.range (c + 1), ‖(Int.castRingHom ℂ) (p.coeff i) * μ ^ i‖ ≤ C * ((B : ℝ) + 1) ^ c := fun i hi => by
    rw [norm_mul, norm_pow, eq_intCast, Complex.norm_intCast]
    refine mul_le_mul (by exact_mod_cast hc i) ((pow_le_pow_left₀ (norm_nonneg _) (hμ.trans (by linarith)) i).trans
      (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))) (by positivity) (by positivity)
  refine (Finset.sum_le_sum this).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

theorem combinatorics_graph_eq_lem_2010 (P : ℤ[X][X]) (q : ℤ[X]) (t : ℤ) (μ : ℂ) :
    ((P.map (evalRingHom t) - C (q.eval t)).map (Int.castRingHom ℂ)).eval μ =
      (PolynomialRingsNs606.MatrixLinearNs1606.ev P μ).eval (t : ℂ) - (q.map (Int.castRingHom ℂ)).eval (t : ℂ) := by
  rw [Polynomial.map_sub, eval_sub, map_C, eval_C, eval_intCast_map, Int.cast_id]
  congr 1
  exact RingHom.congr_fun (f := (evalRingHom μ).comp ((mapRingHom (Int.castRingHom ℂ)).comp (mapRingHom (evalRingHom t))))
    (g := (evalRingHom (t : ℂ)).comp ((evalRingHom (C μ)).comp (mapRingHom (mapRingHom (Int.castRingHom ℂ)))))
    (ringHom_ext' (ringHom_ext' (RingHom.ext_int _ _) (by simp)) (by simp)) P

theorem combinatorics_graph_eq_lem_5018 {R : Type} [CommRing R] (φ : ℤ →+* R) (P : ℤ[X][X]) (q : ℤ[X]) (t : ℤ) :
    (P.map (evalRingHom t) - C (q.eval t)).map φ = P.map (eval₂RingHom φ (φ t)) - C (q.eval₂ φ (φ t)) := by
  have e : φ.comp (evalRingHom t) = eval₂RingHom φ (φ t) := ringHom_ext (fun a => by simp) (by simp)
  rw [Polynomial.map_sub, map_C, Polynomial.map_map, e]
  exact congrArg (_ - C ·) (RingHom.congr_fun e q)
end

theorem prime_norm_le_lem_12 {n l : ℕ} [Fact l.Prime] {R : CoreArithmeticNs1920 n ℚ_[l]} (hR : ∀ i j, ‖R i j‖ ≤ 1) (z : IsPolynomialRingsEqPred490 n ℚ_[l]) : ‖R *ᵥ z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i => by
    simp only [mulVec, dotProduct]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg z) fun j _ =>
      (norm_mul_le _ _).trans ((mul_le_mul (hR i j) (norm_le_pi_norm z j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem norm_le_of_det_prime_lem {n l : ℕ} [Fact l.Prime] (S CoreArithmeticInjNs2 : CoreArithmeticNs1920 n ℚ_[l]) (K V IsArtinGaloisMemPred14 M : CoreArithmeticNs1920 n ℤ) (core_arithmetic_eq_lem_856 ρ : ℤ) (hq : core_arithmetic_eq_lem_856 ≠ 0) (hρ : ρ ≠ 0)
    (hS : (core_arithmetic_eq_lem_856 : ℚ_[l]) • (S - 1) = IsArtinGaloisMemPred14.map (Int.castRingHom ℚ_[l]))
    (hP : (ρ : ℚ_[l]) • (1 - CoreArithmeticInjNs2) = M.map (Int.castRingHom ℚ_[l]))
    (hK : V * IsArtinGaloisMemPred14 * M = K * M) (diff_det_eq_of_matrix_lem_6 : ¬ (l : ℤ) ∣ K.det) (hSP : S * CoreArithmeticInjNs2 = CoreArithmeticInjNs2) (x : IsPolynomialRingsEqPred490 n ℚ_[l]) :
    ‖x - CoreArithmeticInjNs2 *ᵥ x‖ ≤ ‖S *ᵥ x - x‖ := by
  let ι : ℤ_[l] →+* ℚ_[l] := PadicInt.Coe.ringHom
  let CoreArithmeticNs2718 := K.map (Int.castRingHom ℤ_[l])
  have hu : IsUnit CoreArithmeticNs2718.det := by
    have e : CoreArithmeticNs2718.det = ((K.det : ℤ) : ℤ_[l]) := (RingHom.map_det (Int.castRingHom ℤ_[l]) K).symm
    rw [e, PadicInt.isUnit_iff]
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => diff_det_eq_of_matrix_lem_6 ((PadicInt.norm_int_lt_one_iff_dvd _).1 h))
  have artinGaloisDef_324 : ∀ Z : CoreArithmeticNs1920 n ℤ, (Z.map (Int.castRingHom ℤ_[l])).map ι = Z.map (Int.castRingHom ℚ_[l]) := fun Z =>
    Matrix.ext fun i j => by simp [ι]
  let R : CoreArithmeticNs1920 n ℚ_[l] := (core_arithmetic_eq_lem_856 : ℚ_[l]) • ((CoreArithmeticNs2718⁻¹ * V.map (Int.castRingHom ℤ_[l])).map ι)
  have hR : ∀ i j, ‖R i j‖ ≤ 1 := fun i j => by
    simp only [R, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, norm_mul]
    exact (mul_le_mul (Padic.norm_int_le_one core_arithmetic_eq_lem_856) (PadicInt.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have e1 : (S - 1) * (1 - CoreArithmeticInjNs2) = S - 1 := by rw [mul_sub, mul_one, sub_mul, one_mul, hSP, sub_self, sub_zero]
  have IsCoreArithmeticExistsPred468 : (ρ : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.2 hρ
  have e2 : 1 - CoreArithmeticInjNs2 = (ρ : ℚ_[l])⁻¹ • M.map (Int.castRingHom ℚ_[l]) := by rw [← hP, smul_smul, inv_mul_cancel₀ IsCoreArithmeticExistsPred468, one_smul]
  have matrix_linear_eq_lem_9940 : (CoreArithmeticNs2718⁻¹).map ι * CoreArithmeticNs2718.map ι = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu, Matrix.map_one _ (map_zero ι) (map_one ι)]
  have q0 : (core_arithmetic_eq_lem_856 : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.2 hq
  have e0 : S - 1 = (core_arithmetic_eq_lem_856 : ℚ_[l])⁻¹ • IsArtinGaloisMemPred14.map (Int.castRingHom ℚ_[l]) := by rw [← hS, smul_smul, inv_mul_cancel₀ q0, one_smul]
  have key : R * (S - 1) = 1 - CoreArithmeticInjNs2 := by
    calc R * (S - 1) = R * (S - 1) * (1 - CoreArithmeticInjNs2) := by rw [mul_assoc, e1]
      _ = (ρ : ℚ_[l])⁻¹ • ((CoreArithmeticNs2718⁻¹).map ι * (V * IsArtinGaloisMemPred14 * M).map (Int.castRingHom ℚ_[l])) := by
          rw [e0, e2]
          simp only [R, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.map_mul, artinGaloisDef_324, mul_assoc]
          congr 1
          field_simp
      _ = 1 - CoreArithmeticInjNs2 := by rw [hK, Matrix.map_mul, ← artinGaloisDef_324 K, ← mul_assoc, matrix_linear_eq_lem_9940, one_mul, e2]
  have h1 : (S - 1) *ᵥ x = S *ᵥ x - x := by rw [sub_mulVec, one_mulVec]
  calc ‖x - CoreArithmeticInjNs2 *ᵥ x‖ = ‖R *ᵥ (S *ᵥ x - x)‖ := by rw [← h1, mulVec_mulVec, key, sub_mulVec, one_mulVec]
    _ ≤ _ := prime_norm_le_lem_12 hR _

section
open Polynomial

theorem card_norm_le_lem_24 {s : Multiset ℂ} {AbelianHeightsNs314 : ℝ} (h1 : 0 ≤ AbelianHeightsNs314) (h : ∀ a ∈ s, ‖a‖ ≤ AbelianHeightsNs314) :
    ‖(s.map fun a => (0 : ℂ) - a).prod‖ ≤ AbelianHeightsNs314 ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    calc _ ≤ AbelianHeightsNs314 * AbelianHeightsNs314 ^ Multiset.card s := mul_le_mul (by rw [zero_sub, norm_neg]; exact h a (Multiset.mem_cons_self a s))
          (ih fun b hb => h b (Multiset.mem_cons_of_mem hb)) (norm_nonneg _) h1
      _ = _ := by ring

theorem norm_le_lem_1202 {n : ℕ} (A : CoreArithmeticNs1920 n ℤ) (S : Set ℂ) (hS : S.Finite)
    (ex : ∀ MatrixLinearNs328 M2 : CoreArithmeticNs1920 n ℂ, (∀ μ ∈ S, ∀ v, A.map (Int.castRingHom ℂ) *ᵥ v = μ • v → MatrixLinearNs328 *ᵥ v = M2 *ᵥ v) → MatrixLinearNs328 = M2)
    (y : ℤ[X]) (hy : ∀ μ ∈ S, (y.map (Int.castRingHom ℂ)).eval μ = 0 ↔ μ = 0) :
    ∃ (ρ : ℤ) (V : CoreArithmeticNs1920 n ℤ), ρ ≠ 0 ∧ (V * aeval A y) * (V * aeval A y) = ρ • (V * aeval A y) ∧
      A * (ρ • 1 - V * aeval A y) = 0 ∧ ∀ AbelianHeightsNs314 : ℝ, 1 ≤ AbelianHeightsNs314 → (∀ μ ∈ S, ‖(y.map (Int.castRingHom ℂ)).eval μ‖ ≤ AbelianHeightsNs314) →
        |(ρ : ℝ)| ≤ AbelianHeightsNs314 ^ n := by
  set ι := Int.castRingHom ℂ
  set Z := aeval A y
  have hZc : Z.map ι = aeval (A.map ι) (y.map ι) := PolynomialRingsNs606.MatrixLinearNs1606.polynomial_rings_prop_lem_392 ι A y
  obtain ⟨k, h, hχ, hm, h0⟩ := coeff_exists_lem_94 Z.charpoly (charpoly_monic Z)
  set ρ := h.coeff 0
  set V : CoreArithmeticNs1920 n ℤ := -aeval Z h.divX
  set absDef_186 : ℂ → ℂ := fun μ => (y.map ι).eval μ
  have ev : ∀ μ v, A.map ι *ᵥ v = μ • v → Z.map ι *ᵥ v = absDef_186 μ • v := fun μ v e => by
    rw [hZc]; exact PolynomialRingsNs606.MatrixLinearNs1606.matrix_linear_eq_lem_5474 e _
  have hc : (Z.map ι).charpoly = X ^ k * h.map ι := by rw [charpoly_map, hχ, Polynomial.map_mul, Polynomial.map_pow, map_X]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ μ ∈ S, ∀ v, v ≠ 0 → A.map ι *ᵥ v = μ • v → μ ≠ 0 → (h.map ι).eval (absDef_186 μ) = 0 := fun μ m v z e n => by
    have t := PolynomialRingsNs606.MatrixLinearNs1606.matrix_linear_eq_lem_5474 (ev μ v e) (Z.map ι).charpoly
    rw [aeval_self_charpoly, zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    rw [hc, eval_mul, eval_pow, eval_X] at t'
    exact (mul_eq_zero.1 t').resolve_left (pow_ne_zero _ (mt (hy μ m).1 n))
  have hd : ∀ w : ℂ, (h.map ι).eval w = w * (h.divX.map ι).eval w + ρ := fun w => by
    conv_lhs => rw [← X_mul_divX_add h]
    simp [ρ]
  have hM : ∀ μ v, A.map ι *ᵥ v = μ • v → (V * Z).map ι *ᵥ v = ((ρ : ℂ) - (h.map ι).eval (absDef_186 μ)) • v := fun μ v e => by
    have coreArithmeticDef_2818 : V.map ι = -aeval (Z.map ι) (h.divX.map ι) := by
      rw [Matrix.map_neg _ (map_neg ι), PolynomialRingsNs606.MatrixLinearNs1606.polynomial_rings_prop_lem_392]
    rw [Matrix.map_mul, ← mulVec_mulVec, ev μ v e, mulVec_smul, coreArithmeticDef_2818, neg_mulVec, PolynomialRingsNs606.MatrixLinearNs1606.matrix_linear_eq_lem_5474 (ev μ v e), hd, smul_neg,
      smul_smul, ← neg_smul]
    congr 1; ring
  have mv : ∀ μ ∈ S, ∀ v, v ≠ 0 → A.map ι *ᵥ v = μ • v →
      ((ρ : ℂ) - (h.map ι).eval (absDef_186 μ) = 0 ∧ μ = 0) ∨ ((ρ : ℂ) - (h.map ι).eval (absDef_186 μ) = ρ ∧ μ ≠ 0) := fun μ m v z e => by
    by_cases n : μ = 0
    · left; refine ⟨?_, n⟩
      rw [show absDef_186 μ = 0 from (hy μ m).2 n, hd, zero_mul, zero_add, sub_self]
    · right; exact ⟨by rw [witt_subspace_prop_of_mvpoly_poly_lem_138 μ m v z e n, sub_zero], n⟩
  have inj : Function.Injective fun M : CoreArithmeticNs1920 n ℤ => M.map ι := Matrix.map_injective (Int.castRingHom ℂ).injective_int
  refine ⟨ρ, V, h0, inj (ex ((V * Z * (V * Z)).map ι) ((ρ • (V * Z)).map ι) fun μ m v e => ?_),
    inj (ex ((A * (ρ • 1 - V * Z)).map ι) ((0 : CoreArithmeticNs1920 n ℤ).map ι) fun μ m v e => ?_), fun AbelianHeightsNs314 mvpoly_poly_eq_lem_1986 hb => ?_⟩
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
  have mvpoly_poly_submodule_exists_lem_6 := IsAlgClosed.splits (h.map ι)
  have log_height_finrank_eq_zero_of_mvpoly_poly_lem : ∀ ν ∈ (h.map ι).roots, ‖ν‖ ≤ AbelianHeightsNs314 := fun ν hν => by
    have abelianHeightsDef_526 : (h.map ι).eval ν = 0 := (mem_roots (hm.map ι).ne_zero).1 hν
    have r1 : (Z.map ι).charpoly.eval ν = 0 := by rw [hc, eval_mul, abelianHeightsDef_526, mul_zero]
    rw [eval_charpoly] at r1
    obtain ⟨v, z, core_arithmetic_eq_lem_15176⟩ := Matrix.exists_mulVec_eq_zero_iff.2 r1
    have e : Z.map ι *ᵥ v = ν • v := by
      rw [sub_mulVec, sub_eq_zero] at core_arithmetic_eq_lem_15176
      rw [← core_arithmetic_eq_lem_15176]; funext i; simp [mulVec_diagonal]
    let Φ : ℂ[X] := ∏ rr ∈ hS.toFinset, (X - C (absDef_186 rr))
    have h1 : aeval (Z.map ι) Φ = 0 := ex _ _ fun μ m w e' => by
      rw [PolynomialRingsNs606.MatrixLinearNs1606.matrix_linear_eq_lem_5474 (ev μ w e'), zero_mulVec, eval_prod]
      rw [Finset.prod_eq_zero (hS.mem_toFinset.2 m) (by simp), zero_smul]
    have h2 := PolynomialRingsNs606.MatrixLinearNs1606.matrix_linear_eq_lem_5474 e Φ
    rw [h1, zero_mulVec] at h2
    have h3 := (smul_eq_zero.1 h2.symm).resolve_right z
    rw [eval_prod, Finset.prod_eq_zero_iff] at h3
    obtain ⟨rr, m, t⟩ := h3
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at t
    exact t ▸ hb rr (hS.mem_toFinset.1 m)
  have e0 : (ρ : ℂ) = ((h.map ι).roots.map fun a => (0 : ℂ) - a).prod := by
    rw [← mvpoly_poly_submodule_exists_lem_6.eval_eq_prod_roots_of_monic (hm.map ι) 0, ← coeff_zero_eq_eval_zero, coeff_map]
    rfl
  have c1 : Multiset.card (h.map ι).roots ≤ n := by
    rw [splits_iff_card_roots.1 mvpoly_poly_submodule_exists_lem_6, natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int]
    have := charpoly_natDegree_eq_dim Z
    rw [hχ, (monic_X.pow k).natDegree_mul hm, natDegree_X_pow, Fintype.card_fin] at this
    omega
  calc |(ρ : ℝ)| = ‖(ρ : ℂ)‖ := (Complex.norm_intCast ρ).symm
    _ ≤ AbelianHeightsNs314 ^ Multiset.card (h.map ι).roots := e0 ▸ card_norm_le_lem_24 (by linarith) log_height_finrank_eq_zero_of_mvpoly_poly_lem
    _ ≤ AbelianHeightsNs314 ^ n := pow_le_pow_right₀ mvpoly_poly_eq_lem_1986 c1
end

section
open Polynomial PolynomialRingsNs606.MatrixLinearNs1606 PureShimura.L
open PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878)

theorem coeff_nat_deg_abs_le_lem_8 (K B : ℕ) : K ≤ (B + 2) ^ K := K.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) K)

theorem abs_le_of_coeff_nat_deg_lem {p : ℤ[X]} {c C : ℕ} (hd : p.natDegree ≤ c) (hc : ∀ i, |p.coeff i| ≤ C) {z c' : ℕ} (hz : z ≤ c') :
    |p.eval (z : ℤ)| ≤ ((c + 1) * C * (c' + 1) ^ c : ℕ) := by
  have t := norm_le_of_coeff_nat_deg_lem hd hc (μ := (z : ℂ)) (B := c') (by rw [Complex.norm_natCast]; exact_mod_cast hz)
  rw [show ((z : ℂ)) = (((z : ℤ) : ℤ) : ℂ) by push_cast; rfl, eval_intCast_map, eq_intCast, Complex.norm_intCast] at t
  exact_mod_cast t

theorem coeff_exists_lem_6 (p : ℤ[X]) (t : ℤ) : aeval (t : ℚ) p = ((p.eval t : ℤ) : ℚ) := by
  rw [aeval_def, eval₂_at_intCast, eq_intCast, Int.cast_id]

theorem combinatorics_graph_eq_of_coeff_lem_2 {n : ℕ} (G : CoreArithmeticNs1920 n ℤ[X]) (CoreArithmeticNs3418 : ℤ) (hG : ∀ i j, (G i j).coeff 0 = if i = j then CoreArithmeticNs3418 else 0) (N w : ℤ)
    (q : ℤ[X]) (u' : ℤ) (hq : q.eval (CoreArithmeticNs3418 * N * w) = CoreArithmeticNs3418 * u') (hu : u' ≠ 0) (hQ : CoreArithmeticNs3418 ≠ 0) :
    ∃ H : CoreArithmeticNs1920 n ℤ, (((q.eval (CoreArithmeticNs3418 * N * w) : ℤ) : ℚ))⁻¹ • G.map (aeval ((CoreArithmeticNs3418 * N * w : ℤ) : ℚ)) =
      (u' : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • matrixMatrixDef_106 H) := by
  have k : ∀ i j, ∃ h : ℤ, (G i j).eval (CoreArithmeticNs3418 * N * w) = (if i = j then CoreArithmeticNs3418 else 0) + CoreArithmeticNs3418 * N * w * h := fun i j => by
    obtain ⟨h, e⟩ := sub_dvd_eval_sub (CoreArithmeticNs3418 * N * w) 0 (G i j)
    exact ⟨h, by rw [← hG, coeff_zero_eq_eval_zero, ← sub_eq_iff_eq_add', e, sub_zero]⟩
  choose H hH using k
  refine ⟨Matrix.of H, Matrix.ext fun i j => ?_⟩
  have q0 : (CoreArithmeticNs3418 : ℚ) ≠ 0 := Int.cast_ne_zero.2 hQ
  have u0 : (u' : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, matrixMatrixDef_106, Matrix.of_apply,
    coeff_exists_lem_6, hH, hq]
  split_ifs <;> push_cast <;> field_simp <;> ring


theorem combinatorics_graph_eq_of_prime_lem_30 {n l : ℕ} [Fact l.Prime] {c : ℤ} {X W : CoreArithmeticNs1920 n ℚ} {Y : CoreArithmeticNs1920 n ℤ} (h : (c : ℚ) • (X - W) = matrixMatrixDef_106 Y) :
    (c : ℚ_[l]) • (E.core_arithmetic_eq_lem_218 X - E.core_arithmetic_eq_lem_218 W) = Y.map (Int.castRingHom ℚ_[l]) := Matrix.ext fun i j => by
  have := congrArg (fun r : ℚ => (r : ℚ_[l])) (congrFun (congrFun h i) j)
  simpa [E.core_arithmetic_eq_lem_218, matrixMatrixDef_106] using this

theorem matrix_eq_of_prime_lem_20 {n l : ℕ} [Fact l.Prime] : (E.core_arithmetic_eq_lem_218 (1 : CoreArithmeticNs1920 n ℚ) : CoreArithmeticNs1920 n ℚ_[l]) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem combinatorics_graph_eq_lem_4676 : normSumDef_14 := by
  intro D
  have a2 : MatrixLinearNs2372.F.IsAbsExistsPred170 := MatrixLinearNs2372.F.artin_galois_eq_lem_8254 MatrixLinearNs2372.F.polynomial_rings_eq_lem_770
  obtain ⟨c, h_exists_hyp_226⟩ := polynomial_rings_eq_lem_6994 a2 (1 + D.n + D.n)
  obtain ⟨e1, he1⟩ : ∃ e, e = (c + 1) + c + (c + 1) * c := ⟨_, rfl⟩
  obtain ⟨e2, matrix_linear_eq_lem_6442⟩ : ∃ e, e = (c + 1) + (1 + e1) + c := ⟨_, rfl⟩
  refine ⟨c + e1 + e2 * D.n, fun 𝔱 x B a f d combinatoricsGraphDef_90 hT => ?_⟩
  set ι := Int.castRingHom ℂ
  set h_matrix_eq_hyp_28 := ad D.L ℤ a
  set MatrixLinearNs2194 := h_matrix_eq_hyp_28.map ι
  have witt_subspace_eq_lem_336 : ad D.L ℚ (submoduleDef_248 a) = matrixMatrixDef_106 h_matrix_eq_hyp_28 := (MatrixLinearNs826.ArtinGaloisNs2478.matrix_sum_eq_lem_132 (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (submoduleDef_248 a)).map (Rat.cast : ℚ → ℂ) = MatrixLinearNs2194 := witt_subspace_eq_lem_336 ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  have hx : x ∈ D.X := combinatoricsGraphDef_90.1
  have H : MatrixLinearNs806.CoreArithmeticNs3214 D x (submoduleDef_248 a) := by
    show ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) = 0
    refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) = 0) ?_ ?_ ?_ ?_ combinatoricsGraphDef_90.2.2
    · rintro _ ⟨b, hb, rfl⟩
      rw [matrix_eq_lem_1910, matrix_eq_lem_2154, matrix_eq_lem_1592, show ad D.L ℚ (submoduleDef_248 a) *ᵥ b = 0 from ((hT.ker b).1.1 hb)]
      funext i; simp [matrix_linear_prop_of_prime_lem_26]
    · rw [sum_eq_zero_lem_176, zero_mulVec]
    · intro y z _ _ hy hz; rw [matrix_linear_eq_lem_7480, add_mulVec, hy, hz, add_zero]
    · intro r y _ hy; rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, hy, smul_zero]
  have matrix_linear_prop_of_matrix_abs_lem_10 := @ex D x hx (submoduleDef_248 a) H MatrixLinearNs2194 hA
  have ex' : ∀ MatrixLinearNs328 M2 : CoreArithmeticNs1920 D.n ℂ, (∀ μ ∈ IsMultiplicativeSpectrumPoint MatrixLinearNs2194, ∀ v, MatrixLinearNs2194 *ᵥ v = μ • v → MatrixLinearNs328 *ᵥ v = M2 *ᵥ v) → MatrixLinearNs328 = M2 :=
    fun MatrixLinearNs328 M2 hh => matrix_linear_prop_of_matrix_abs_lem_10 fun μ m _ v k => hh μ m v k
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := coreArithmeticDef_62 h_matrix_eq_hyp_28
  have hfr : ∀ (μ : ℂ) v, v ≠ 0 → MatrixLinearNs2194 *ᵥ v = μ • v → ‖μ‖ ≤ B := fun μ v z e => by
    have t := matrix_linear_eq_lem_5474 e (f.map ι)
    rw [← polynomial_rings_prop_lem_392, hT.matrix_linear_eq_of_mvpoly_poly_lem_274.2.2.2.1, Matrix.map_zero _ (map_zero ι), zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    refine hT.matrix_linear_eq_of_mvpoly_poly_lem_274.2.2.2.2 μ (mem_rootSet.2 ⟨hT.matrix_linear_eq_of_mvpoly_poly_lem_274.1.ne_zero, ?_⟩)
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]; exact t'
  have h_nat_deg_hyp_62 : ∀ μ ∈ IsMultiplicativeSpectrumPoint MatrixLinearNs2194, ‖μ‖ ≤ B := fun μ m => by
    rcases m with rfl | ⟨v, z, e | e⟩
    · simp
    · exact hfr μ v z e
    · exact norm_neg μ ▸ hfr (-μ) v z (by rw [neg_smul, ← e, neg_mulVec, neg_neg])
  obtain ⟨P, q, m, z₀, u⟩ := h_exists_hyp_226 (IsMultiplicativeSpectrumPoint MatrixLinearNs2194) B s1 s2 fun μ hμ => ⟨(witt_subspace_eq_lem_2272 μ hμ).1, h_nat_deg_hyp_62 μ hμ, (witt_subspace_eq_lem_2272 μ hμ).2⟩
  obtain ⟨h_eq_hyp_4996, hPc, hqs, hm0, hz₀, polynomial_rings_eq_lem_1442, hqz⟩ := u.sz
  have hy0 : ∀ μ ∈ IsMultiplicativeSpectrumPoint MatrixLinearNs2194, ((P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).map ι).eval μ = 0 ↔ μ = 0 := fun μ hμ => by
    rw [combinatorics_graph_eq_lem_2010, Int.cast_natCast, ← u.zero (.inl rfl), sub_eq_zero]
    exact ⟨fun t => u.inj hμ (.inl rfl) t, fun t => t ▸ rfl⟩
  obtain ⟨ρ, V, h_lt_hyp_894, h_le_hyp_6800, h_mem_hyp_2498, h_step_hyp_53074⟩ := norm_le_lem_1202 h_matrix_eq_hyp_28 (IsMultiplicativeSpectrumPoint MatrixLinearNs2194) s1 ex' _ hy0
  obtain ⟨C1, h_step_hyp_22398⟩ : ∃ C1 : ℕ, C1 = (c + 1) * (B + 2) ^ c * (c + 1) ^ c := ⟨_, rfl⟩
  have hqc : ∀ i, |q.coeff i| ≤ ((B + 2) ^ c : ℕ) := hqs.2
  have hQz : |q.eval (z₀ : ℤ)| ≤ C1 := h_step_hyp_22398 ▸ abs_le_of_coeff_nat_deg_lem hqs.1 hqc hz₀
  have hPz : ∀ k, |(P.coeff k).eval (z₀ : ℤ)| ≤ C1 := fun k => h_step_hyp_22398 ▸ abs_le_of_coeff_nat_deg_lem (hPc k).1 (hPc k).2 hz₀
  have h_step_hyp_37684 : (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).natDegree ≤ c :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_map_le (f := evalRingHom (z₀ : ℤ)) (p := P)).trans h_eq_hyp_4996) (by rw [natDegree_C]; exact Nat.zero_le _))
  have hyc : ∀ i, |(P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).coeff i| ≤ ((2 * C1 : ℕ) : ℤ) := fun i => by
    rw [coeff_sub, coeff_map, coeff_C, coe_evalRingHom, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    push_cast
    split_ifs
    · linarith [hPz i, hQz]
    · rw [abs_zero]; linarith [hPz i, abs_nonneg ((P.coeff i).eval (z₀ : ℤ))]
  obtain ⟨AbelianHeightsNs314, h_step_hyp_41696⟩ : ∃ AbelianHeightsNs314 : ℕ, AbelianHeightsNs314 = (c + 1) * (2 * C1) * (B + 1) ^ c := ⟨_, rfl⟩
  have h_lt_hyp_590 : 0 < C1 := by rw [h_step_hyp_22398]; positivity
  have h_lt_hyp_706 : 0 < AbelianHeightsNs314 := by rw [h_step_hyp_41696]; positivity
  have h_norm_hyp_176 : ρ.natAbs ≤ AbelianHeightsNs314 ^ D.n := by
    have t := h_step_hyp_53074 AbelianHeightsNs314 (by exact_mod_cast h_lt_hyp_706) fun μ hμ => (norm_le_of_coeff_nat_deg_lem h_step_hyp_37684 hyc (h_nat_deg_hyp_62 μ hμ)).trans_eq (by rw [h_step_hyp_41696]; push_cast; ring)
    have : (ρ.natAbs : ℝ) ≤ (AbelianHeightsNs314 : ℝ) ^ D.n := by rw [Nat.cast_natAbs]; push_cast; exact t
    exact_mod_cast this
  refine ⟨(q.eval 0 * q.eval (z₀ : ℤ) * ρ).natAbs, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero polynomial_rings_eq_lem_1442 hqz) h_lt_hyp_894), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    have polynomial_rings_eq_lem_4406 : 2 ≤ B + 2 := by omega
    have h1 : (q.eval 0).natAbs ≤ (B + 2) ^ c := by
      have := hqc 0
      rw [coeff_zero_eq_eval_zero] at this
      exact Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact_mod_cast this)
    have h2 : (q.eval (z₀ : ℤ)).natAbs ≤ C1 := Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact hQz)
    have val_fld_5610 : C1 ≤ (B + 2) ^ e1 := by
      rw [h_step_hyp_22398, he1, pow_add, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (coeff_nat_deg_abs_le_lem_8 _ _) le_rfl) (Nat.pow_le_pow_left (coeff_nat_deg_abs_le_lem_8 _ _) _)
    have h_step_hyp_16512 : AbelianHeightsNs314 ≤ (B + 2) ^ e2 := by
      calc AbelianHeightsNs314 = (c + 1) * (2 * C1) * (B + 1) ^ c := h_step_hyp_41696
        _ ≤ (B + 2) ^ (c + 1) * ((B + 2) ^ 1 * (B + 2) ^ e1) * (B + 2) ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul (coeff_nat_deg_abs_le_lem_8 _ _) (Nat.mul_le_mul (by rw [pow_one]; exact polynomial_rings_eq_lem_4406) val_fld_5610)) (Nat.pow_le_pow_left (by omega) _)
        _ = (B + 2) ^ e2 := by rw [matrix_linear_eq_lem_6442, pow_add, pow_add, pow_add]; ring
    calc _ ≤ (B + 2) ^ c * (B + 2) ^ e1 * ((B + 2) ^ e2) ^ D.n :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (h2.trans val_fld_5610)) (h_norm_hyp_176.trans (Nat.pow_le_pow_left h_step_hyp_16512 _))
      _ = _ := by rw [pow_add, pow_add, pow_mul]
  · intro l _ N hl hN h_eq_hyp_2344
    have hp : l.Prime := Fact.out
    have hz : ∀ z : ℤ, (z : ZMod l) = 0 ↔ (l : ℤ) ∣ z := fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z l
    have hl' : ¬ (l : ℤ) ∣ q.eval 0 * q.eval (z₀ : ℤ) * ρ := fun h => hl (Int.natCast_dvd.1 h)
    have h_zmod_ne_zero_hyp_12 : ((q.eval 0 : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((hz _).1 h) _) _)
    have h_zmod_ne_zero_hyp_4 : ((q.eval (z₀ : ℤ) : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((hz _).1 h) _) _)
    have val_fld_3768 : ((ρ : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_right ((hz _).1 h) _)
    have h_dvd_hyp_84 : ¬ l ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_comm.1 h_eq_hyp_2344)
    have fN : (N : ZMod l) ≠ 0 := fun h => h_dvd_hyp_84 ((ZMod.natCast_eq_zero_iff N l).1 h)
    obtain ⟨w, hw⟩ : ∃ w : ℤ, ((q.eval 0 * N * w : ℤ) : ZMod l) = ((z₀ : ℤ) : ZMod l) := by
      refine ⟨((((z₀ : ℤ) : ZMod l) * (((q.eval 0 : ℤ) : ZMod l) * (N : ZMod l))⁻¹ : ZMod l).val : ℤ), ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      field_simp
    set φ := Int.castRingHom (ZMod l)
    have hφt : φ (q.eval 0 * N * w) = φ (z₀ : ℤ) := hw
    have hqt : φ (q.eval (q.eval 0 * N * w)) = φ (q.eval (z₀ : ℤ)) := by rw [← eval₂_hom, hφt, eval₂_hom]
    have h_step_hyp_15874 : φ (q.eval (q.eval 0 * N * w)) ≠ 0 := hqt ▸ h_zmod_ne_zero_hyp_4
    have h_step_hyp_12316 : q.eval (q.eval 0 * N * w) ≠ 0 := fun h => h_step_hyp_15874 (by rw [h, map_zero])
    obtain ⟨IsCoreArithmeticLePred110, h_le_hyp_916⟩ := sub_dvd_eval_sub (q.eval 0 * N * w) 0 q
    have h_eq_hyp_3954 : q.eval (q.eval 0 * N * w) = q.eval 0 * (1 + N * w * IsCoreArithmeticLePred110) := by linear_combination h_le_hyp_916
    have hu0 : (1 + N * w * IsCoreArithmeticLePred110 : ℤ) ≠ 0 := fun h => h_step_hyp_12316 (by rw [h_eq_hyp_3954, h, mul_zero])
    have ht' : aeval ((q.eval 0 * N * w : ℤ) : ℚ) q ≠ 0 := by rw [coeff_exists_lem_6]; exact Int.cast_ne_zero.2 h_step_hyp_12316
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 ht'
    have linear_recurrence_eq_lem_476 : aeval (0 : ℂ) (core_arithmetic_eq_lem_4396 P q ((q.eval 0 * N * w : ℤ) : ℚ)) = 1 := by
      rw [(polynomial_rings_eq_lem_6110 P q _ 0).1, u.zero (.inl rfl), ← (polynomial_rings_eq_lem_6110 P q _ 0).2, inv_mul_cancel₀ n']
    obtain ⟨Is, inv, fix⟩ := prime_spectrum_ideal_norm_ideal_le_lem_2 hx H hA linear_recurrence_eq_lem_476 fun μ m ν m' polynomial_rings_mem_of_mvpoly_poly_lem_170 => by
      have := congrArg (eval ((((q.eval 0 * N * w : ℤ) : ℚ)) : ℂ)) (u.mul μ m ν m' polynomial_rings_mem_of_mvpoly_poly_lem_170)
      rw [eval_mul, eval_mul, ← (polynomial_rings_eq_lem_6110 P q _ 0).2] at this
      rw [(polynomial_rings_eq_lem_6110 P q _ _).1, (polynomial_rings_eq_lem_6110 P q _ _).1, (polynomial_rings_eq_lem_6110 P q _ _).1, mul_mul_mul_comm, ← this]
      field_simp
    set s := aeval (ad D.L ℚ (submoduleDef_248 a)) (core_arithmetic_eq_lem_4396 P q ((q.eval 0 * N * w : ℤ) : ℚ))
    have matrix_eq_zero_lem_168 : ∀ (A' : CoreArithmeticNs1920 D.n ℤ) (sg : ℂ → ℂ), (∀ μ v, MatrixLinearNs2194 *ᵥ v = μ • v → A'.map ι *ᵥ v = sg μ • v) →
        (∀ μ ∈ IsMultiplicativeSpectrumPoint MatrixLinearNs2194, -μ ∈ IsMultiplicativeSpectrumPoint MatrixLinearNs2194 → sg μ ∈ IsMultiplicativeSpectrumPoint MatrixLinearNs2194) → ∀ i j, (aeval (A'.map C) P i j).coeff 0 = if i = j then q.eval 0 else 0 := by
      intro A' sg h_step_hyp_50370 h_finrank_eq_hyp_16 i j
      have := Matrix.map_injective (Int.castRingHom ℂ).injective_int (matrix_linear_prop_of_matrix_abs_lem_10 (M := (((aeval (A'.map C) P).map (·.coeff 0))).map ι)
        (M' := (q.coeff 0 • (1 : CoreArithmeticNs1920 D.n ℤ)).map ι) fun μ m m' v k => (coeff_eq_lem_556 P 0 (h_step_hyp_50370 μ v k)).trans (by
          rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.mvpoly_poly_ideal_eq_zero_lem_10 _ (h_finrank_eq_hyp_16 μ m m')).1,
            Int.cast_smul_eq_zsmul]))
      have t := congrFun (congrFun this i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at t
      rw [t, coeff_zero_eq_eval_zero]; split_ifs <;> simp
    have CoreArithmeticNs3954 := matrix_eq_zero_lem_168 h_matrix_eq_hyp_28 id (fun μ v k => k) fun μ m _ => m
    have G2 := matrix_eq_zero_lem_168 (-h_matrix_eq_hyp_28) Neg.neg (fun μ v k => by rw [Matrix.map_neg _ (map_neg ι), neg_mulVec, k, neg_smul]) fun μ _ m' => m'
    obtain ⟨H1, h_le_hyp_1782⟩ := combinatorics_graph_eq_of_coeff_lem_2 _ _ CoreArithmeticNs3954 N w q _ h_eq_hyp_3954 hu0 polynomial_rings_eq_lem_1442
    obtain ⟨H2, h_step_hyp_49376⟩ := combinatorics_graph_eq_of_coeff_lem_2 _ _ G2 N w q _ h_eq_hyp_3954 hu0 polynomial_rings_eq_lem_1442
    have hs : s = ((1 + N * w * IsCoreArithmeticLePred110 : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • matrixMatrixDef_106 H1) := by
      rw [← h_le_hyp_1782, ← coeff_exists_lem_6, ← linearRecurrenceDef_156, ← witt_subspace_eq_lem_336]
    have hs' : aeval (-ad D.L ℚ (submoduleDef_248 a)) (core_arithmetic_eq_lem_4396 P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        ((1 + N * w * IsCoreArithmeticLePred110 : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • matrixMatrixDef_106 H2) := by
      rw [← h_step_hyp_49376, ← coeff_exists_lem_6, ← linearRecurrenceDef_156, witt_subspace_eq_lem_336, matrixMatrixDef_106, matrixMatrixDef_106, Matrix.map_neg _ Int.cast_neg]
    have hs0 : s = (aeval ((q.eval 0 * N * w : ℤ) : ℚ) q)⁻¹ • (aeval (h_matrix_eq_hyp_28.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) := by
      show aeval (ad D.L ℚ (submoduleDef_248 a)) _ = _
      rw [witt_subspace_eq_lem_336]; exact linearRecurrenceDef_156 P q _ h_matrix_eq_hyp_28
    generalize hu : (1 + N * w * IsCoreArithmeticLePred110 : ℤ) = u at hs hs' h_eq_hyp_3954 hu0
    obtain ⟨ε, prop_fld_734, hε2⟩ : ∃ ε : ℤ, ((u.natAbs : ℤ)) = ε * u ∧ ε * ε = 1 := by
      rcases Int.natAbs_eq u with h | h
      · exact ⟨1, by linarith, by norm_num⟩
      · exact ⟨-1, by linarith, by norm_num⟩
    have h_step_hyp_22564 : ((u.natAbs : ℕ) : ℚ) = ε * u := by
      rw [show ((u.natAbs : ℕ) : ℚ) = ((u.natAbs : ℤ) : ℚ) from (Int.cast_natCast _).symm, prop_fld_734, Int.cast_mul]
    have cont_eq_zero_lem : (u : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu0
    have hsi : s⁻¹ = aeval (-ad D.L ℚ (submoduleDef_248 a)) (core_arithmetic_eq_lem_4396 P q ((q.eval 0 * N * w : ℤ) : ℚ)) := Matrix.inv_eq_right_inv inv
    refine ⟨s, u.natAbs, (ε * w) • (H1 - IsCoreArithmeticLePred110 • 1), Is.2.2, fun b hb => fix b ((hT.ker b).1.1 hb), ?_,
      ⟨Int.natAbs_pos.2 hu0, (isUnit_det_of_right_inverse inv).ne_zero, ε • (1 + (N * w) • H1), ε • (1 + (N * w) • H2), ?_, ?_⟩,
      ?_, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => h_step_hyp_15874 ?_)
        rw [h_eq_hyp_3954, map_mul, show φ u = 0 from (hz u).2 (Int.natCast_dvd.2 h), mul_zero]
      · show Nat.gcd u.natAbs N = 1
        have h1 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ u := Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
        have h3 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ 1 := by
          have := dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 w) IsCoreArithmeticLePred110)
          rwa [show u - ↑N * w * IsCoreArithmeticLePred110 = 1 by rw [← hu]; ring] at this
        exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by simpa using h3))
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [matrixMatrixDef_106, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_step_hyp_22564]
      split_ifs <;> push_cast <;> field_simp
    · rw [hsi, hs']
      refine Matrix.ext fun i j => ?_
      simp only [matrixMatrixDef_106, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_step_hyp_22564]
      split_ifs <;> push_cast <;> field_simp
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [matrixMatrixDef_106, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, h_step_hyp_22564]
      have hu' : (u : ℚ) = 1 + N * w * IsCoreArithmeticLePred110 := by rw [← hu]; push_cast; ring
      split_ifs <;> push_cast <;> field_simp <;> rw [hu'] <;> ring
    · intro convexMeasureDef_152 _
      set CoreArithmeticNs3124 := aeval h_matrix_eq_hyp_28 (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ)))
      set IsArtinGaloisMemPred14 := aeval h_matrix_eq_hyp_28 (P.map (evalRingHom (q.eval 0 * N * w)) - C (q.eval (q.eval 0 * N * w)))
      set PolynomialRingsNs782 : CoreArithmeticNs1920 D.n ℚ := 1 - (ρ : ℚ)⁻¹ • matrixMatrixDef_106 (V * CoreArithmeticNs3124)
      have h_step_hyp_28750 : (ρ : ℚ) ≠ 0 := Int.cast_ne_zero.2 h_lt_hyp_894
      have h_step_hyp_43242 : ∀ A X : CoreArithmeticNs1920 D.n ℤ, matrixMatrixDef_106 A * matrixMatrixDef_106 X = matrixMatrixDef_106 (A * X) := fun A X => (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
      have h_eq_hyp_2550 : matrixMatrixDef_106 h_matrix_eq_hyp_28 * PolynomialRingsNs782 = 0 := by
        have e : PolynomialRingsNs782 = (ρ : ℚ)⁻¹ • matrixMatrixDef_106 (ρ • 1 - V * CoreArithmeticNs3124) := Matrix.ext fun i j => by
          simp only [PolynomialRingsNs782, matrixMatrixDef_106, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> push_cast <;> field_simp
        rw [e, Matrix.mul_smul, h_step_hyp_43242, h_mem_hyp_2498]
        ext i j; simp [matrixMatrixDef_106]
      have hcol : ∀ j, ad D.L ℚ (submoduleDef_248 a) *ᵥ (fun k => PolynomialRingsNs782 k j) = 0 := fun j => funext fun i => by
        have := congrFun (congrFun h_eq_hyp_2550 i) j
        rw [witt_subspace_eq_lem_336]; simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hsP : s * PolynomialRingsNs782 = PolynomialRingsNs782 := Matrix.ext fun i j => by
        have := congrFun (fix _ (hcol j)) i
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hmem : (E.core_arithmetic_eq_lem_218 PolynomialRingsNs782 : CoreArithmeticNs1920 D.n ℚ_[l]) *ᵥ convexMeasureDef_152 ∈ sumDef_80 l 𝔱 := by
        have e : (E.core_arithmetic_eq_lem_218 PolynomialRingsNs782 : CoreArithmeticNs1920 D.n ℚ_[l]) *ᵥ convexMeasureDef_152 = ∑ j, convexMeasureDef_152 j • PolynomialRingsNs606.matrix_linear_eq_lem_11738 (fun k => PolynomialRingsNs782 k j) := funext fun i => by
          simp [mulVec, dotProduct, E.core_arithmetic_eq_lem_218, PolynomialRingsNs606.matrix_linear_eq_lem_11738, Finset.sum_apply, mul_comm]
        rw [e]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hT.ker _).1.2 (hcol j), rfl⟩)
      have h_eq_hyp_2662 : matrixMatrixDef_106 IsArtinGaloisMemPred14 = (aeval (h_matrix_eq_hyp_28.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) -
          ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • 1 := by
        have h_step_hyp_50370 := polynomial_rings_prop_lem_392 (evalRingHom (q.eval 0 * N * w)) (h_matrix_eq_hyp_28.map C) P
        rw [show (h_matrix_eq_hyp_28.map C).map (evalRingHom (q.eval 0 * N * w)) = h_matrix_eq_hyp_28 from Matrix.ext fun i j => by simp] at h_step_hyp_50370
        ext i j
        simp only [IsArtinGaloisMemPred14, map_sub, aeval_C, ← h_step_hyp_50370, Algebra.algebraMap_eq_smul_one, matrixMatrixDef_106, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, coeff_exists_lem_6, smul_eq_mul, coe_evalRingHom]
        push_cast; split_ifs <;> simp
      have h_ideal_hyp_96 : ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • (s - 1) = matrixMatrixDef_106 IsArtinGaloisMemPred14 := by
        rw [h_eq_hyp_2662, hs0, coeff_exists_lem_6, smul_sub, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 h_step_hyp_12316), one_smul]
      have hS := combinatorics_graph_eq_of_prime_lem_30 (l := l) h_ideal_hyp_96
      rw [matrix_eq_of_prime_lem_20] at hS
      have h_eq_hyp_1520 : ((ρ : ℤ) : ℚ) • (1 - PolynomialRingsNs782) = matrixMatrixDef_106 (V * CoreArithmeticNs3124) := by
        simp only [PolynomialRingsNs782, sub_sub_cancel, smul_smul, mul_inv_cancel₀ h_step_hyp_28750, one_smul]
      have hP := combinatorics_graph_eq_of_prime_lem_30 (l := l) h_eq_hyp_1520
      rw [matrix_eq_of_prime_lem_20] at hP
      have hK : V * IsArtinGaloisMemPred14 * (V * CoreArithmeticNs3124) = (ρ • 1 + V * (IsArtinGaloisMemPred14 - CoreArithmeticNs3124)) * (V * CoreArithmeticNs3124) := by
        calc V * IsArtinGaloisMemPred14 * (V * CoreArithmeticNs3124) = V * CoreArithmeticNs3124 * (V * CoreArithmeticNs3124) + V * (IsArtinGaloisMemPred14 - CoreArithmeticNs3124) * (V * CoreArithmeticNs3124) := by noncomm_ring
          _ = _ := by rw [h_le_hyp_6800, add_mul, smul_mul, one_mul]
      have h_exists_hyp_214 : IsArtinGaloisMemPred14.map φ = CoreArithmeticNs3124.map φ := by
        simp only [IsArtinGaloisMemPred14, CoreArithmeticNs3124]
        rw [polynomial_rings_prop_lem_392, polynomial_rings_prop_lem_392, combinatorics_graph_eq_lem_5018, combinatorics_graph_eq_lem_5018, hφt]
      have h_le_hyp_10896 : φ.mapMatrix (ρ • 1 + V * (IsArtinGaloisMemPred14 - CoreArithmeticNs3124)) = φ ρ • (1 : CoreArithmeticNs1920 D.n (ZMod l)) := by
        rw [map_add, map_mul, map_sub, RingHom.mapMatrix_apply φ IsArtinGaloisMemPred14, RingHom.mapMatrix_apply φ CoreArithmeticNs3124, h_exists_hyp_214, sub_self, mul_zero, add_zero]
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have diff_det_eq_of_matrix_lem_6 : ¬ (l : ℤ) ∣ (ρ • 1 + V * (IsArtinGaloisMemPred14 - CoreArithmeticNs3124)).det := fun hd => by
        have e := (hz _).2 hd
        rw [← eq_intCast φ, RingHom.map_det, h_le_hyp_10896, det_smul, det_one, mul_one, Fintype.card_fin] at e
        exact pow_ne_zero _ val_fld_3768 e
      have hSP : (E.core_arithmetic_eq_lem_218 s : CoreArithmeticNs1920 D.n ℚ_[l]) * E.core_arithmetic_eq_lem_218 PolynomialRingsNs782 = E.core_arithmetic_eq_lem_218 PolynomialRingsNs782 :=
        (Matrix.map_mul (f := Rat.castHom ℚ_[l])).symm.trans (congrArg (·.map (Rat.castHom ℚ_[l])) hsP)
      refine ⟨E.core_arithmetic_eq_lem_218 PolynomialRingsNs782 *ᵥ convexMeasureDef_152, ⟨Submodule.mem_top, hmem⟩, ?_⟩
      rw [pow_zero, one_mul]
      exact norm_le_of_det_prime_lem _ _ _ V IsArtinGaloisMemPred14 (V * CoreArithmeticNs3124) _ ρ h_step_hyp_12316 h_lt_hyp_894 hS hP hK diff_det_eq_of_matrix_lem_6 hSP convexMeasureDef_152
end

end PureShimura.ArtinGaloisNs896

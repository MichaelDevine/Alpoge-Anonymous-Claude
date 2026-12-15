import Proofs.PolynomialRings.ArtinGaloisNs2148Flat
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.ArtinGaloisNs2434

open Arithmetic2.CoreArithmeticNs3662

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

theorem polynomial_rings_eq_zero_of_coprime_sum_lem (hL : LinearRecurrenceNs64) (P : Place k F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    {m n : ℕ} (hmn : m.Coprime n) (hxm : P.nat_deg_exists_lem x = -m) (h_step_hyp_18182 : P.nat_deg_exists_lem y = -n) (e : ℕ × ℕ → k)
    (he : ∑ p ∈ IsPolynomialRingsLePred m n, algebraMap k F (e p) * x ^ p.1 * y ^ p.2 = 0) :
    ∀ p ∈ IsPolynomialRingsLePred m n, e p = 0 := by
  classical
  have hM := hL.val_eq_lem_308
  have hA := hL.artinGaloisDef_482
  have hC := hL.val_fld_270
  have hinj : ∀ p ∈ IsPolynomialRingsLePred m n, ∀ q ∈ IsPolynomialRingsLePred m n,
      m * p.1 + n * p.2 = m * q.1 + n * q.2 → p = q := by
    intro p hp q hq h
    simp only [IsPolynomialRingsLePred, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp hq
    have matrix_linear_eq_lem_10524 : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr hmn
    have h' : (m : ℤ) * p.1 + n * p.2 = m * q.1 + n * q.2 := by exact_mod_cast h
    have hd : (m : ℤ) ∣ (n : ℤ) * ((q.2 : ℤ) - p.2) := ⟨(p.1 : ℤ) - q.1, by linear_combination -h'⟩
    have hd' : (m : ℤ) ∣ (q.2 : ℤ) - p.2 := matrix_linear_eq_lem_10524.dvd_of_dvd_mul_left hd
    obtain ⟨t, ht⟩ := hd'
    have hp2 : p.2 < m := hp.1.2
    have norm_le_lem_540 : q.2 < m := hq.1.2
    have matrix_linear_exists_lem_1318 : t = 0 := by
      by_contra matrix_linear_exists_lem_1318
      rcases lt_or_gt_of_ne matrix_linear_exists_lem_1318 with hlt | hgt
      · have : (m : ℤ) * t ≤ -(m : ℤ) := by nlinarith
        omega
      · have : (m : ℤ) ≤ (m : ℤ) * t := by nlinarith
        omega
    subst matrix_linear_exists_lem_1318
    have h2 : q.2 = p.2 := by omega
    have hm : 0 < m := by omega
    have h1 : p.1 = q.1 := by
      rw [h2] at h
      exact Nat.eq_of_mul_eq_mul_left hm (by omega)
    exact Prod.ext h1 h2.symm
  have h_step_hyp_30152 : ∀ p ∈ IsPolynomialRingsLePred m n, e p ≠ 0 →
      P.nat_deg_exists_lem (algebraMap k F (e p) * x ^ p.1 * y ^ p.2) = -((m * p.1 + n * p.2 : ℕ) : ℤ) := by
    intro p _ hp
    rw [mul_assoc, P.matrix_linear_eq_lem_1704 hM hC hp, hM k F P _ _ (pow_ne_zero _ hx) (pow_ne_zero _ hy),
      P.artin_galois_eq_lem_18 hM hx, P.artin_galois_eq_lem_18 hM hy, hxm, h_step_hyp_18182]
    push_cast
    ring
  intro p hp
  by_contra coeff_ne_zero_of_val_lem
  have h_nonempty_hyp_44 : ((IsPolynomialRingsLePred m n).filter (fun q => e q ≠ 0)).Nonempty :=
    ⟨p, Finset.mem_filter.mpr ⟨hp, coeff_ne_zero_of_val_lem⟩⟩
  obtain ⟨p0, h_eq_hyp_1990, hmax⟩ :=
    ((IsPolynomialRingsLePred m n).filter (fun q => e q ≠ 0)).exists_max_image (fun q => m * q.1 + n * q.2) h_nonempty_hyp_44
  obtain ⟨hp0, h_step_hyp_11710⟩ := Finset.mem_filter.mp h_eq_hyp_1990
  have h_prod_mem_hyp_4 : P.suppSumProdDef (-((m * p0.1 + n * p0.2 : ℕ) : ℤ) + 1)
      (∑ q ∈ (IsPolynomialRingsLePred m n).erase p0, algebraMap k F (e q) * x ^ q.1 * y ^ q.2) := by
    apply P.sum_mem_lem_1008 hA
    intro q hq
    obtain ⟨h_step_hyp_11170, hq⟩ := Finset.mem_erase.mp hq
    by_cases polynomial_rings_eq_lem_1442 : e q = 0
    · left
      simp [polynomial_rings_eq_lem_1442]
    · right
      rw [h_step_hyp_30152 q hq polynomial_rings_eq_lem_1442]
      have hle := hmax q (Finset.mem_filter.mpr ⟨hq, polynomial_rings_eq_lem_1442⟩)
      have hne' : m * q.1 + n * q.2 ≠ m * p0.1 + n * p0.2 := fun h => h_step_hyp_11170 (hinj q hq p0 hp0 h)
      have hlt : m * q.1 + n * q.2 < m * p0.1 + n * p0.2 := lt_of_le_of_ne hle hne'
      push_cast at hlt ⊢
      omega
  rw [← Finset.add_sum_erase (IsPolynomialRingsLePred m n) _ hp0] at he
  have h_eq_hyp_1326 := eq_neg_of_add_eq_zero_left he
  have IsSumExistsPred28 := P.matrix_linear_eq_lem_9004 hM h_prod_mem_hyp_4
  rw [← h_eq_hyp_1326] at IsSumExistsPred28
  have core_arithmetic_eq_zero_lem_46 : algebraMap k F (e p0) * x ^ p0.1 * y ^ p0.2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr h_step_hyp_11710) (pow_ne_zero _ hx)) (pow_ne_zero _ hy)
  rcases IsSumExistsPred28 with h | h
  · exact core_arithmetic_eq_zero_lem_46 h
  · rw [h_step_hyp_30152 p0 hp0 h_step_hyp_11710] at h
    omega

omit [MatrixLinearNs232 k F] in
theorem sum_eq_zero_of_mvpoly_poly_lem_16 {d : Derivation ℤ k k} {a : Derivation ℤ F F} (hl : ConvexMeasureNs256 d a) {m n : ℕ}
    {c : ℕ × ℕ → k} {x y : F} (heq : MvPolynomial.aeval ![x, y] (CombinatoricsGraphNs350 m n c) = 0)
    (hax : a x = 0) (hay : a y = 0) :
    ∑ p ∈ IsPolynomialRingsLePred m n, algebraMap k F (d (c p)) * x ^ p.1 * y ^ p.2 = 0 := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ z : F, a z = 0 → ∀ r : ℕ, a (z ^ r) = 0 := by
    intro z hz r
    rw [Derivation.leibniz_pow, hz, smul_zero, smul_zero]
  have h0 : a (MvPolynomial.aeval ![x, y] (CombinatoricsGraphNs350 m n c)) = 0 := by rw [heq, map_zero]
  simp only [CombinatoricsGraphNs350, map_add, map_sum, map_mul, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C] at h0
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h0
  rw [deriv_coeff_nat_deg_le_lem_6 y hay, zero_add] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz, deriv_coeff_nat_deg_le_lem_6 x hax, deriv_coeff_nat_deg_le_lem_6 y hay, hl]
  simp only [smul_eq_mul]
  ring

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.ArtinGaloisNs2434

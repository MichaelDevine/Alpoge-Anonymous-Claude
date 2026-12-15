import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.CoreArithmetic.CoreArithmeticNs3470CoreArithmeticNe
import Proofs.CoreArithmetic.CoreArithmeticNs1484CoreArithmeticEq
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662CombinatoricsGraph410
import Proofs.CoreArithmetic.CoreArithmeticNs798CoeffSumMem

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical





open CoreArithmeticNs442.CoreArithmeticNs3470 CoreArithmeticNs442.MatrixLinearNs1502 CoreArithmeticNs442.CombinatoricsGraphNs412
  CoreArithmeticNs442.CoreArithmeticNs798 CoreArithmeticNs442.CoreArithmeticNs1484

variable {k F : Type} [Field k] [Field F] [Algebra k F] (P : Place k F)

private theorem coeff_eq_zero_lem_344 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    {n : ℕ} {h : F} (hh : z ^ n * h ∈ P.R) (j : ℕ) {l : ℤ} (hl : l < -(n : ℤ) + j) :
    (φ (h * z ^ j)).coeff l = 0 := by
  rw [mul_comm, coeff_eq_lem_100 φ hz]
  have := (hR _).1 hh (l - j + n) (by omega)
  rwa [coeff_eq_lem_100 φ hz, show l - j + n - n = l - j by ring] at this

private theorem sum_mem_of_coeff_lem_2 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (h_mem_hyp_2100 : z ∈ P.R) (π : F →ₗ[k] F) (h_mem_hyp_4190 : ∀ v, π v ∈ P.R) (hπ : ∀ v ∈ P.R, π v = v)
    (n : ℕ) {f g : F} (hf : z ^ n * f ∈ P.R) (hg : z ^ n * g ∈ P.R) :
    ∑ i ∈ Finset.range (2 * n), (φ ((π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
      π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i =
    ∑ i ∈ Finset.range (2 * n), (φ ((matrixMvpolyPolyDef φ z n ∘ₗ LinearMap.mulLeft k f ∘ₗ
      matrixMvpolyPolyDef φ z n ∘ₗ LinearMap.mulLeft k g - matrixMvpolyPolyDef φ z n ∘ₗ LinearMap.mulLeft k g ∘ₗ
      matrixMvpolyPolyDef φ z n ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i := by
  set T := matrixMvpolyPolyDef φ z n
  have h_mem_hyp_3560 : ∀ m : ℕ, z ^ m ∈ P.R := fun m => pow_mem h_mem_hyp_2100 m
  have hB : ∀ h, z ^ n * h ∈ P.R → ∀ j : ℕ, (T ∘ₗ LinearMap.mulLeft k h) (z ^ j) ∈ P.R :=
    fun h hh j => combinatorics_graph_mem_of_coeff_lem P φ hz hR n fun i hi =>
      coeff_eq_zero_lem_344 P φ hz hR hh j (by omega)
  have hE : ∀ h, z ^ n * h ∈ P.R → ∀ j : ℕ,
      (π ∘ₗ LinearMap.mulLeft k h - T ∘ₗ LinearMap.mulLeft k h) (z ^ j) ∈ P.R :=
    fun h hh j => sub_mem (h_mem_hyp_4190 _) (hB h hh j)
  have h_step_hyp_4904 : ∀ h, z ^ n * h ∈ P.R → ∀ r ∈ P.R,
      (π ∘ₗ LinearMap.mulLeft k h - T ∘ₗ LinearMap.mulLeft k h) (z ^ n * r) = 0 := by
    intro h hh r hr
    have hx : h * (z ^ n * r) ∈ P.R := by
      rw [← mul_assoc, mul_comm h]
      exact mul_mem hh hr
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hπ _ hx, combinatorics_graph_eq_of_coeff_lem_4 P φ z hR n hx, sub_self]
  have val_fld_1674 : ∀ h, z ^ n * h ∈ P.R → ∀ r ∈ P.R, ∀ i : ℕ, i < n →
      (φ ((π ∘ₗ LinearMap.mulLeft k h - T ∘ₗ LinearMap.mulLeft k h) (z ^ (2 * n) * r))).coeff i
        = 0 := by
    intro h hh r hr i _
    rw [show z ^ (2 * n) * r = z ^ n * (z ^ n * r) by ring, h_step_hyp_4904 h hh _ (mul_mem (h_mem_hyp_3560 n) hr),
      map_zero, HahnSeries.coeff_zero]
  have val_fld_2436 : ∀ h, z ^ n * h ∈ P.R → ∀ r ∈ P.R, ∀ i : ℕ, i < n →
      (φ ((T ∘ₗ LinearMap.mulLeft k h) (z ^ (2 * n) * r))).coeff i = 0 := by
    intro h hh r hr i hi
    have hx : h * (z ^ (2 * n) * r) = z ^ n * ((z ^ n * h) * r) := by ring
    have hy : (z ^ n * h) * r ∈ P.R := mul_mem hh hr
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hx, combinatorics_graph_eq_of_coeff_lem_4 P φ z hR n (mul_mem (h_mem_hyp_3560 n) hy), coeff_eq_lem_100 φ hz]
    exact (hR _).1 hy _ (by omega)
  have h1 := coeff_sum_mem_lem_38 P φ hz hR (T ∘ₗ LinearMap.mulLeft k f)
    (π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g) n (2 * n) (by omega)
    (hB f hf) (hE g hg) (h_step_hyp_4904 g hg) (val_fld_2436 f hf)
  have h2 := coeff_sum_mem_lem_38 P φ hz hR (T ∘ₗ LinearMap.mulLeft k g)
    (π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f) n (2 * n) (by omega)
    (hB g hg) (hE f hf) (h_step_hyp_4904 f hf) (val_fld_2436 g hg)
  have h3 := coeff_sum_mem_lem_38 P φ hz hR
    (π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f)
    (π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g) n (2 * n) (by omega)
    (hE f hf) (hE g hg) (h_step_hyp_4904 g hg) (val_fld_1674 f hf)
  have matrix_linear_exists_lem_288 : ∀ i : ℕ,
      (φ ((π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
        π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i =
      (φ ((T ∘ₗ LinearMap.mulLeft k f ∘ₗ T ∘ₗ LinearMap.mulLeft k g -
        T ∘ₗ LinearMap.mulLeft k g ∘ₗ T ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i +
      ((φ ((T ∘ₗ LinearMap.mulLeft k f) ((π ∘ₗ LinearMap.mulLeft k g -
          T ∘ₗ LinearMap.mulLeft k g) (z ^ i)))).coeff i -
        (φ ((π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g)
          ((T ∘ₗ LinearMap.mulLeft k f) (z ^ i)))).coeff i) -
      ((φ ((T ∘ₗ LinearMap.mulLeft k g) ((π ∘ₗ LinearMap.mulLeft k f -
          T ∘ₗ LinearMap.mulLeft k f) (z ^ i)))).coeff i -
        (φ ((π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f)
          ((T ∘ₗ LinearMap.mulLeft k g) (z ^ i)))).coeff i) +
      ((φ ((π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f)
          ((π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g) (z ^ i)))).coeff i -
        (φ ((π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g)
          ((π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f) (z ^ i)))).coeff i) := by
    intro i
    simp only [← HahnSeries.coeff_sub, ← HahnSeries.coeff_add, ← map_sub, ← map_add]
    congr 2
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    abel
  rw [Finset.sum_congr rfl fun i _ => matrix_linear_exists_lem_288 i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3]
  abel

theorem core_arithmetic_eq_lem_3776 : IsArtinGaloisEqPred894 := by
  intro hT hH hO hU hD h_step_hyp_19804 hM hA hC h_lt_hyp_276 hV hP k F _ _ _ _ Φ P f g π h_mem_hyp_4190 hπ
  have matrix_linear_eq_lem_13028 : P.nat_deg_exists_lem P.polynomial_rings_exists_lem_18 = 1 := P.matrix_linear_exists_lem_1188 hP
  obtain ⟨φ, hφ, h_step_hyp_53272⟩ := hH k F P P.polynomial_rings_exists_lem_18 matrix_linear_eq_lem_13028
  have hR := mvpoly_poly_weighted_homog_iff_lem P hO h_lt_hyp_276 matrix_linear_eq_lem_13028 φ hφ
  obtain ⟨δ, h_ne_zero_hyp_66, h_le_hyp_14022, hδ⟩ := artin_galois_eq_lem_6786 P hD matrix_linear_eq_lem_13028 φ hφ Φ
  have h_mem_hyp_2100 : P.polynomial_rings_exists_lem_18 ∈ P.R := (h_lt_hyp_276 k F P _).2 (Or.inr (by rw [matrix_linear_eq_lem_13028]; norm_num))
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (x : F) (m : ℕ), (-(P.nat_deg_exists_lem x)).toNat ≤ m → P.polynomial_rings_exists_lem_18 ^ m * x ∈ P.R := by
    intro x m hm
    rw [h_lt_hyp_276 k F P]
    have h1 : P.suppSumProdDef (m : ℤ) (P.polynomial_rings_exists_lem_18 ^ m) :=
      Or.inr (by rw [P.artin_galois_eq_lem_18 hM (P.matrix_linear_ne_zero_lem_230 hP), matrix_linear_eq_lem_13028]; simp)
    exact P.sum_mem_lem_1812 (by omega) (P.matrix_linear_le_lem_176 hM h1 (Or.inr le_rfl : P.suppSumProdDef (P.nat_deg_exists_lem x) x))
  set n := (-(P.nat_deg_exists_lem f)).toNat ⊔ (-(P.nat_deg_exists_lem g)).toNat
  have hf : P.polynomial_rings_exists_lem_18 ^ n * f ∈ P.R := deriv_coeff_nat_deg_le_lem_6 f n le_sup_left
  have hg : P.polynomial_rings_exists_lem_18 ^ n * g ∈ P.R := deriv_coeff_nat_deg_le_lem_6 g n le_sup_right
  have det_exists_lem_30 : ∀ r ∈ P.R, (π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
      π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) (P.polynomial_rings_exists_lem_18 ^ (2 * n) * r) = 0 := by
    intro r hr
    have hgr : g * (P.polynomial_rings_exists_lem_18 ^ (2 * n) * r) ∈ P.R := by
      rw [show g * (P.polynomial_rings_exists_lem_18 ^ (2 * n) * r) = (P.polynomial_rings_exists_lem_18 ^ n * g) * (P.polynomial_rings_exists_lem_18 ^ n * r) by ring]
      exact mul_mem hg (mul_mem (pow_mem h_mem_hyp_2100 n) hr)
    have hfr : f * (P.polynomial_rings_exists_lem_18 ^ (2 * n) * r) ∈ P.R := by
      rw [show f * (P.polynomial_rings_exists_lem_18 ^ (2 * n) * r) = (P.polynomial_rings_exists_lem_18 ^ n * f) * (P.polynomial_rings_exists_lem_18 ^ n * r) by ring]
      exact mul_mem hf (mul_mem (pow_mem h_mem_hyp_2100 n) hr)
    have h_step_hyp_39886 : f * (g * (P.polynomial_rings_exists_lem_18 ^ (2 * n) * r)) ∈ P.R := by
      rw [show f * (g * (P.polynomial_rings_exists_lem_18 ^ (2 * n) * r)) =
        (P.polynomial_rings_exists_lem_18 ^ n * f) * (P.polynomial_rings_exists_lem_18 ^ n * g) * r by ring]
      exact mul_mem (mul_mem hf hg) hr
    have h_step_hyp_4872 : g * (f * (P.polynomial_rings_exists_lem_18 ^ (2 * n) * r)) ∈ P.R := by
      rw [show g * (f * (P.polynomial_rings_exists_lem_18 ^ (2 * n) * r)) = f * (g * (P.polynomial_rings_exists_lem_18 ^ (2 * n) * r)) by ring]
      exact h_step_hyp_39886
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hπ _ hgr, hπ _ h_step_hyp_39886, hπ _ hfr, hπ _ h_step_hyp_4872, mul_left_comm, sub_self]
  obtain ⟨hfin, matrix_linear_mem_lem_1702⟩ := coeff_sum_mem_lem_28 P hT φ h_step_hyp_53272 hR _ (2 * n)
    (fun v => sub_mem (h_mem_hyp_4190 _) (h_mem_hyp_4190 _)) det_exists_lem_30
  refine ⟨hfin, ?_⟩
  have hres : Φ.tensor_liouville_le_lem_2 P (f * Φ.D g) = (φ (f * δ g)).coeff (-1) := by
    unfold Frame.tensor_liouville_le_lem_2
    rw [coeff_eq_lem_244 P φ hφ, mul_div_assoc, hδ]
  unfold artinGaloisDef_282
  rw [matrix_linear_mem_lem_1702, hres, coeff_sum_mem_lem_36 P φ h_step_hyp_53272 hR δ h_ne_zero_hyp_66 h_le_hyp_14022 n hf hg,
    ← coeff_sum_mem_lem_66 P φ h_step_hyp_53272 hR n hf hg]
  exact sum_mem_of_coeff_lem_2 P φ h_step_hyp_53272 hR h_mem_hyp_2100 π h_mem_hyp_4190 hπ n hf hg

end Arithmetic2.CoreArithmeticNs3662

import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearIff

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open Module
open scoped Classical

namespace CoreArithmeticNs1688

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

def coreArithmeticDef_368 (hC : IsMatrixLinearIffPred34) (X : Frame k F) (m : ℤ) {P : Place k F} {z : F} (hz : P.nat_deg_exists_lem z = 1) (i : ℤ) :
    F →ₗ[k] k where
  toFun := coeff_eq_lem_6 X m z P i
  map_add' f g := by
    obtain ⟨h1, -⟩ := hC k F X P z hz
    simp only [coeff_eq_lem_6, add_div]
    exact h1 i _ _
  map_smul' c f := by
    obtain ⟨-, h2, -⟩ := hC k F X P z hz
    simp only [coeff_eq_lem_6, smul_div_assoc, RingHom.id_apply, smul_eq_mul]
    exact h2 i c _

theorem core_arithmetic_eq_lem_11820 (hC : IsMatrixLinearIffPred34) (X : Frame k F) (m : ℤ) {P : Place k F} {z : F} (hz : P.nat_deg_exists_lem z = 1)
    (i : ℤ) (q : F) : coreArithmeticDef_368 hC X m hz i q = coeff_eq_lem_6 X m z P i q := rfl

theorem core_arithmetic_ne_zero_lem_238 (hC : IsMatrixLinearIffPred34) (X : Frame k F) {P : Place k F} {z : F} (hz : P.nat_deg_exists_lem z = 1) : X.D z ≠ 0 := by
  intro h
  obtain ⟨h1, -, h_coeff_eq_hyp_48, hcst, -, hd, -⟩ := hC k F X P z hz
  have e0 : P.mvpoly_poly_tot_deg_exists_lem z 0 (0 : F) = 0 := by
    have := h1 0 0 0
    rw [add_zero] at this
    linear_combination -this
  have e2 : P.mvpoly_poly_tot_deg_exists_lem z 1 z = 1 := by
    have h3 := h_coeff_eq_hyp_48 1 1 1
    have h4 := hcst 0 1
    simp only [zpow_one, mul_one, sub_self, map_one] at h3 h4
    rw [h3, h4]
    simp
  have e1 := hd 0 z
  rw [h, div_zero, e0] at e1
  norm_num [e2] at e1

theorem matrix_linear_eq_lem_12280 (hC : IsMatrixLinearIffPred34) (X : Frame k F) (m : ℤ) {P : Place k F} {z : F} (hz : P.nat_deg_exists_lem z = 1)
    (i j : ℤ) : coeff_eq_lem_6 X m z P i (z ^ j * X.D z ^ m) = if i = j then 1 else 0 := by
  obtain ⟨-, -, h_coeff_eq_hyp_48, hcst, -⟩ := hC k F X P z hz
  rw [coeff_eq_lem_6, mul_div_assoc, div_self (zpow_ne_zero m (core_arithmetic_ne_zero_lem_238 hC X hz)), ← map_one (algebraMap k F), h_coeff_eq_hyp_48, hcst]
  simp only [sub_eq_zero]

theorem core_arithmetic_eq_zero_lem_748 (hC : IsMatrixLinearIffPred34) (X : Frame k F) {P : Place k F} {z : F} (hz : P.nat_deg_exists_lem z = 1) (g : F)
    {l : ℤ} (hl : l < P.nat_deg_exists_lem g) : P.mvpoly_poly_tot_deg_exists_lem z l g = 0 :=
  ((hC k F X P z hz).2.2.2.2.1 _ g).1 (Or.inr le_rfl) l hl

theorem core_arithmetic_iff_lem_582 (hC : IsMatrixLinearIffPred34) (X : Frame k F) (m : ℤ) {P : Place k F} {z : F} (hz : P.nat_deg_exists_lem z = 1) (i : ℤ)
    (q : F) : (∀ l < i, coeff_eq_lem_6 X m z P l q = 0) ↔ P.suppSumProdDef (i - m * X.K P) q := by
  obtain ⟨-, -, -, -, IsSumExistsPred28, -, -, -, hK, -⟩ := hC k F X P z hz
  rw [hK m i q]
  exact (IsSumExistsPred28 i _).symm

theorem fin_place_ne_of_inj_lem (hL : LinearRecurrenceNs64) (hC : IsMatrixLinearIffPred34) (X : Frame k F) (z : Place k F → F)
    (hz : ∀ P : Place k F, P.nat_deg_exists_lem (z P) = 1) (m : ℤ) (q : F) :
    {P : Place k F | ¬ P.suppSumProdDef 0 (q / X.D (z P) ^ m)}.Finite := by
  by_cases hq : q = 0
  · convert Set.finite_empty
    ext P
    simp [hq, Place.suppSumProdDef]
  refine ((hL.val_fld_6160 k F q hq).union X.K.support.finite_toSet).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq] at hP
  rw [← (hC k F X P (z P) (hz P)).2.2.2.2.2.2.2.2.1 m 0 q] at hP
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
    not_not] at hc
  exact hP (Or.inr (by rw [hc.1, hc.2]; simp))

theorem supp_eq_lem_44 (hL : LinearRecurrenceNs64) (hC : IsMatrixLinearIffPred34) (X : Frame k F) (z : Place k F → F)
    (hz : ∀ P : Place k F, P.nat_deg_exists_lem (z P) = 1) (m : ℤ) (q : F) :
    (Function.support fun x : Place k F × ℕ => coeff_eq_lem_6 X m (z x.1) x.1 (matrix_linear_eq_lem_8260 x.2) q).Finite := by
  have hB := fin_place_ne_of_inj_lem hL hC X z hz m q
  refine (hB.prod (Set.finite_Iio
    (∑ P ∈ hB.toFinset, (-(P.nat_deg_exists_lem (q / X.D (z P) ^ m))).toNat))).subset fun x hx => ?_
  obtain ⟨P, j⟩ := x
  simp only [Function.mem_support, coeff_eq_lem_6] at hx
  have h_step_hyp_23802 : ¬ P.suppSumProdDef 0 (q / X.D (z P) ^ m) := fun h =>
    hx ((((hC k F X P (z P) (hz P)).2.2.2.2.1 0 _).1 h) _ (by simp only [matrix_linear_eq_lem_8260]; omega))
  refine Set.mem_prod.2 ⟨h_step_hyp_23802, ?_⟩
  have h1 : (-(P.nat_deg_exists_lem (q / X.D (z P) ^ m))).toNat ≤
      ∑ P ∈ hB.toFinset, (-(P.nat_deg_exists_lem (q / X.D (z P) ^ m))).toNat :=
    Finset.single_le_sum (f := fun P => (-(P.nat_deg_exists_lem (q / X.D (z P) ^ m))).toNat) (fun _ _ => Nat.zero_le _)
      (hB.mem_toFinset.2 h_step_hyp_23802)
  have h2 := Int.self_le_toNat (-(P.nat_deg_exists_lem (q / X.D (z P) ^ m)))
  rw [Set.mem_Iio]
  by_contra hj
  exact hx (core_arithmetic_eq_zero_lem_748 hC X (hz P) _ (by simp only [matrix_linear_eq_lem_8260]; omega))

theorem sum_mem_lem_1462 (hC : IsMatrixLinearIffPred34) (X : Frame k F) (m : ℤ) {P : Place k F} {z : F} (hz : P.nat_deg_exists_lem z = 1)
    (J : Finset ℕ) (w : ℕ → k) (j : ℕ) (hw : j ∉ J → w j = 0) :
    coeff_eq_lem_6 X m z P (matrix_linear_eq_lem_8260 j) (∑ j' ∈ J, w j' • (z ^ matrix_linear_eq_lem_8260 j' * X.D z ^ m)) = w j := by
  rw [← core_arithmetic_eq_lem_11820 hC X m hz, map_sum]
  simp only [map_smul, core_arithmetic_eq_lem_11820, matrix_linear_eq_lem_12280 hC X m hz, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hinj : ∀ j' : ℕ, matrix_linear_eq_lem_8260 j = matrix_linear_eq_lem_8260 j' ↔ j' = j := by
    intro j'
    simp only [matrix_linear_eq_lem_8260]
    constructor <;> intro h <;> omega
  simp only [hinj, Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · exact (hw hj).symm

theorem approx (hL : LinearRecurrenceNs64) (hC : IsMatrixLinearIffPred34) (X : Frame k F) (n : ℤ) (z : Place k F → F)
    (hz : ∀ P : Place k F, P.nat_deg_exists_lem (z P) = 1) (Q : Place k F) (v : Place k F × ℕ →₀ k) :
    ∃ q, ∀ y : Place k F × ℕ, y.1 ≠ Q → coeff_eq_lem_6 X n (z y.1) y.1 (matrix_linear_eq_lem_8260 y.2) q = v y := by
  obtain ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := hL.val_fld_5480 k F ((v.support.image Prod.fst ∪ X.K.support).erase Q) Q
    (fun P => ∑ j ∈ v.support.image Prod.snd, v (P, j) • (z P ^ matrix_linear_eq_lem_8260 j * X.D (z P) ^ n))
    (fun P => -(n * X.K P)) (Finset.notMem_erase Q _)
  refine ⟨q, fun y hPQ => ?_⟩
  obtain ⟨P, j⟩ := y
  have hw : ∀ j', j' ∉ v.support.image Prod.snd → v (P, j') = 0 := fun j' hj => by
    by_contra core_arithmetic_eq_lem_15176
    exact hj (Finset.mem_image.2 ⟨(P, j'), Finsupp.mem_support_iff.2 core_arithmetic_eq_lem_15176, rfl⟩)
  by_cases hS : P ∈ (v.support.image Prod.fst ∪ X.K.support).erase Q
  · have h1 := (core_arithmetic_iff_lem_582 hC X n (hz P) 0
      (q - ∑ j ∈ v.support.image Prod.snd, v (P, j) • (z P ^ matrix_linear_eq_lem_8260 j * X.D (z P) ^ n))).2
      (by simpa using polynomial_rings_eq_lem_774 P hS) (matrix_linear_eq_lem_8260 j) (by simp only [matrix_linear_eq_lem_8260]; omega)
    rw [← core_arithmetic_eq_lem_11820 hC X n (hz P), map_sub] at h1
    simp only [core_arithmetic_eq_lem_11820] at h1
    rw [sum_mem_lem_1462 hC X n (hz P) _ _ j (hw j), sub_eq_zero] at h1
    exact h1
  · have hS' := by simpa only [Finset.mem_erase, Finset.mem_union, not_and, not_or] using hS
    obtain ⟨hA, hKs⟩ := hS' hPQ
    have hK : X.K P = 0 := by simpa using hKs
    have core_arithmetic_eq_lem_15176 : v (P, j) = 0 := by
      by_contra core_arithmetic_eq_lem_15176
      exact hA (Finset.mem_image.2 ⟨(P, j), Finsupp.mem_support_iff.2 core_arithmetic_eq_lem_15176, rfl⟩)
    have h2 := (core_arithmetic_iff_lem_582 hC X n (hz P) 0 q).2 (by rw [hK]; simpa using norm_le_lem_540 P hS hPQ) (matrix_linear_eq_lem_8260 j)
      (by simp only [matrix_linear_eq_lem_8260]; omega)
    rw [h2, core_arithmetic_eq_lem_15176]

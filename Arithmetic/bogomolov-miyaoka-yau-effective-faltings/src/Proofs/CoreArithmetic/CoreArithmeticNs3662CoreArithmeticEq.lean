import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

namespace CoreArithmeticNs3656

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem core_arithmetic_eq_zero_lem_652 (P : Place k F) (z f : F) {i : ℤ} (h : i < P.nat_deg_exists_lem f) :
    P.mvpoly_poly_tot_deg_exists_lem z i f = 0 := by
  unfold Place.mvpoly_poly_tot_deg_exists_lem
  simp [h]

private theorem coeff_eq_lem_110 (P : Place k F) (z f : F) (i : ℤ) :
    (P.sum_exists_lem_8 z f).coeff i = P.mvpoly_poly_tot_deg_exists_lem z i f := by
  have hs : (Function.support fun i => P.mvpoly_poly_tot_deg_exists_lem z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.nat_deg_exists_lem f, ?_⟩).isPWO
    intro j hj
    by_contra hlt
    exact hj (core_arithmetic_eq_zero_lem_652 P z f (lt_of_not_ge hlt))
  unfold Place.sum_exists_lem_8
  simp only [hs, ↓reduceDIte]

variable [MatrixLinearNs232 k F]

private theorem artin_galois_eq_zero_lem_10 (hC : ArtinGaloisStruct412) (P : Place k F) : P.nat_deg_exists_lem 1 = 0 := by
  simpa using hC k F P 1 one_ne_zero

private theorem artin_galois_eq_lem_9850 (hC : ArtinGaloisStruct412) (hM : ArtinGaloisStruct316) (P : Place k F) {a : F} (ha : a ≠ 0) :
    P.nat_deg_exists_lem a⁻¹ = -P.nat_deg_exists_lem a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, artin_galois_eq_zero_lem_10 hC] at h
  omega

private theorem artin_galois_eq_lem_18 (hC : ArtinGaloisStruct412) (hM : ArtinGaloisStruct316) (P : Place k F) {a : F} (ha : a ≠ 0) :
    ∀ n : ℕ, P.nat_deg_exists_lem (a ^ n) = n * P.nat_deg_exists_lem a
  | 0 => by simp [artin_galois_eq_zero_lem_10 hC]
  | n + 1 => by
    rw [pow_succ, hM k F P _ _ (pow_ne_zero n ha) ha, artin_galois_eq_lem_18 hC hM P ha n]
    push_cast
    ring

private theorem artin_galois_eq_zero_lem_668 (hC : ArtinGaloisStruct412) (hM : ArtinGaloisStruct316) (P : Place k F) {a : F} (ha : a ≠ 0)
    (n : ℤ) : P.nat_deg_exists_lem (a ^ n) = n * P.nat_deg_exists_lem a := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, artin_galois_eq_lem_18 hC hM P ha]
  | negSucc n =>
    rw [zpow_negSucc, artin_galois_eq_lem_9850 hC hM P (pow_ne_zero _ ha), artin_galois_eq_lem_18 hC hM P ha, Int.negSucc_eq]
    push_cast
    ring

private theorem combinatorics_graph_ne_zero_lem_152 (hH : ArtinGaloisStruct354) (h_step_hyp_43102 : SumStruct90) (Φ : Frame k F)
    (P : Place k F) {z : F} (hz : P.nat_deg_exists_lem z = 1) : Φ.D z ≠ 0 := by
  intro h0
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  have h_step_hyp_40776 : ∀ (i : ℤ) (f : F), P.mvpoly_poly_tot_deg_exists_lem z i f = (φ f).coeff i := fun i f => by
    rw [hφ, coeff_eq_lem_110]
  have h1 := (h_step_hyp_43102 k F P z (Φ.D.restrictScalars ℤ) 0 hz (fun c => by simp)).2 Φ.x 0
  simp only [Derivation.restrictScalars_apply, Φ.hD, h0, Derivation.zero_apply] at h1
  simp [h_step_hyp_40776] at h1

end CoreArithmeticNs3656

open CoreArithmeticNs3656 in
theorem core_arithmetic_eq_lem_6176 : IsArtinGaloisEqPred2250 := by
  intro hH _ h_step_hyp_43102 _ _ hM hP _ hC hR k F _ _ _ _ Φ P g hg
  unfold Frame.tensor_liouville_le_lem_2
  have hz : P.nat_deg_exists_lem P.polynomial_rings_exists_lem_18 = 1 := by
    have h := hP k F P
    unfold Place.polynomial_rings_exists_lem_18
    simp only [h, ↓reduceDIte]
    exact Classical.choose_spec h
  set z := P.polynomial_rings_exists_lem_18
  have h_step_hyp_21172 : z ≠ 0 := fun h => by
    rw [h, P.artin_galois_eq_zero_lem_4] at hz
    exact absurd hz (by norm_num)
  have hDz : Φ.D z ≠ 0 := combinatorics_graph_ne_zero_lem_152 hH h_step_hyp_43102 Φ P hz
  obtain ⟨φ, hφ, h_step_hyp_53272⟩ := hH k F P z hz
  set m := P.nat_deg_exists_lem g
  have h_norm_sum_le_hyp_2 : z ^ m ≠ 0 := zpow_ne_zero m h_step_hyp_21172
  set u := g * (z ^ m)⁻¹ with hu
  have hu0 : u ≠ 0 := mul_ne_zero hg (inv_ne_zero h_norm_sum_le_hyp_2)
  have hgu : g = u * z ^ m := by rw [hu, mul_assoc, inv_mul_cancel₀ h_norm_sum_le_hyp_2, mul_one]
  have finrank_le_lem_38 : P.nat_deg_exists_lem u = 0 := by
    rw [hu, hM k F P _ _ hg (inv_ne_zero h_norm_sum_le_hyp_2), artin_galois_eq_lem_9850 hC hM P h_norm_sum_le_hyp_2, artin_galois_eq_zero_lem_668 hC hM P h_step_hyp_21172, hz]
    ring
  set Y := (Φ.D z)⁻¹ * Φ.D u / u with h_step_hyp_54166
  have hY : -1 < P.nat_deg_exists_lem Y := by
    let D' : Derivation ℤ F F := ((Φ.D z)⁻¹ • Φ.D).restrictScalars ℤ
    have hD' : ∀ f, D' f = (Φ.D z)⁻¹ * Φ.D f := fun f => rfl
    have h_mem_hyp_2100 : D' z ∈ P.R := by
      rw [hD', inv_mul_cancel₀ hDz]
      exact P.R.one_mem
    have h_mem_hyp_98 : u ∈ P.R := (hR k F P u).2 (Or.inr (by rw [finrank_le_lem_38]))
    have hdu : D' u ∈ P.R :=
      (h_step_hyp_43102 k F P z D' 0 hz (fun c => by simp [hD'])).1.2 h_mem_hyp_2100 u h_mem_hyp_98
    rw [hD'] at hdu
    by_cases h0 : (Φ.D z)⁻¹ * Φ.D u = 0
    · rw [h_step_hyp_54166, h0, zero_div, P.artin_galois_eq_zero_lem_4]
      norm_num
    · rcases (hR k F P _).1 hdu with h | h
      · exact absurd h h0
      · rw [h_step_hyp_54166, div_eq_mul_inv, hM k F P _ _ h0 (inv_ne_zero hu0), artin_galois_eq_lem_9850 hC hM P hu0, finrank_le_lem_38]
        omega
  have hX : Φ.D g / g / Φ.D z = Y + (m : F) * z⁻¹ := by
    rw [h_step_hyp_54166]
    conv_lhs => rw [hgu, Derivation.leibniz, Derivation.leibniz_zpow]
    simp only [smul_eq_mul, zsmul_eq_mul]
    rw [zpow_sub_one₀ h_step_hyp_21172]
    field_simp
    ring
  have h_step_hyp_40776 : ∀ (i : ℤ) (f : F), P.mvpoly_poly_tot_deg_exists_lem z i f = (φ f).coeff i := fun i f => by
    rw [hφ, coeff_eq_lem_110]
  have hinv : (HahnSeries.single (1 : ℤ) (1 : k))⁻¹ = HahnSeries.single (-1 : ℤ) (1 : k) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [HahnSeries.single_mul_single]
    simp
  rw [h_step_hyp_40776, hX, map_add, map_mul, map_inv₀, h_step_hyp_53272, hinv, map_intCast, HahnSeries.coeff_add,
    ← h_step_hyp_40776, core_arithmetic_eq_zero_lem_652 P z Y hY, zero_add,
    ← map_intCast (HahnSeries.C : k →+* HahnSeries ℤ k), HahnSeries.C_apply,
    HahnSeries.single_mul_single]
  simp

end Arithmetic2.CoreArithmeticNs3662

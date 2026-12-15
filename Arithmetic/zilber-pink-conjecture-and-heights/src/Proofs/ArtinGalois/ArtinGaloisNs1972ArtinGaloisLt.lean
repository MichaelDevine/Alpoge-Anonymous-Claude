import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.WittSubspace.GInfPlaceProd
import Proofs.PolynomialRings.PolynomialRingsNs360AlgebraicNumbers
import Proofs.ComplexAnalytic.TensorLiouvilleNs66MvpolyPolyMvpoly
import Proofs.MatrixLinear.TensorLiouvilleNs66MvpolyPolyIdeal
import Proofs.ArtinGalois.PolynomialRingsNs1996Zmod58

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.PolynomialRingsNs1996.ArtinGaloisNs1972

open TensorLiouvilleNs66 TensorLiouvilleNs66.PolynomialRingsNs1996

noncomputable section

theorem artin_galois_lt_lem_234 : TensorLiouvilleNs66.PolynomialRingsNs1996.IsAbsExistsPred106 := by
  intro k θ Q hQ
  have h_lt_hyp_742 : (0 : ℝ) < Q := by exact_mod_cast hQ
  let f : ℕ → (Fin k → ℤ) := fun u j => ⌊Int.fract ((u : ℝ) * θ j) * (Q : ℝ)⌋
  let s : Finset ℕ := Finset.range (Q ^ k + 1)
  let t : Finset (Fin k → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) (Q : ℤ)
  have ht : t.card = Q ^ k := by simp [t, Fintype.card_piFinset, Int.card_Ico]
  have hmaps : ∀ u ∈ s, f u ∈ t := by
    intro u _
    simp only [t, f, Fintype.mem_piFinset, Finset.mem_Ico]
    intro j
    refine ⟨Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) h_lt_hyp_742.le), ?_⟩
    rw [Int.floor_lt]
    push_cast
    calc Int.fract ((u : ℝ) * θ j) * (Q : ℝ) < 1 * (Q : ℝ) :=
          mul_lt_mul_of_pos_right (Int.fract_lt_one _) h_lt_hyp_742
      _ = (Q : ℝ) := one_mul _
  have hc : t.card < s.card := by rw [ht, Finset.card_range]; omega
  obtain ⟨u1, hu1, core_arithmetic_eq_lem_20322, hu2, coeff_ne_zero_of_val_lem, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hmaps
  have key : ∀ v w : ℕ, v ∈ s → w ∈ s → v < w → f v = f w →
      ∃ (u : ℕ) (b : Fin k → ℤ), 1 ≤ u ∧ u ≤ Q ^ k ∧
        ∀ j : Fin k, |(u : ℝ) * θ j - (b j : ℝ)| < 1 / (Q : ℝ) := by
    intro v w core_arithmetic_eq_lem_15176 hw hvw hf
    refine ⟨w - v, fun j => ⌊(w : ℝ) * θ j⌋ - ⌊(v : ℝ) * θ j⌋, by omega, ?_, ?_⟩
    · simp only [s, Finset.mem_range] at core_arithmetic_eq_lem_15176 hw; omega
    · intro j
      have h1 : ⌊Int.fract ((v : ℝ) * θ j) * (Q : ℝ)⌋ = ⌊Int.fract ((w : ℝ) * θ j) * (Q : ℝ)⌋ :=
        congrFun hf j
      have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h1
      have h3 : |Int.fract ((v : ℝ) * θ j) * (Q : ℝ) - Int.fract ((w : ℝ) * θ j) * (Q : ℝ)| =
          |Int.fract ((w : ℝ) * θ j) - Int.fract ((v : ℝ) * θ j)| * (Q : ℝ) := by
        rw [← sub_mul, abs_mul, abs_of_pos h_lt_hyp_742, abs_sub_comm]
      have e : ((w - v : ℕ) : ℝ) * θ j - (((⌊(w : ℝ) * θ j⌋ - ⌊(v : ℝ) * θ j⌋ : ℤ)) : ℝ) =
          Int.fract ((w : ℝ) * θ j) - Int.fract ((v : ℝ) * θ j) := by
        rw [Nat.cast_sub hvw.le]; push_cast; unfold Int.fract; ring
      rw [e, lt_div_iff₀ h_lt_hyp_742]
      linarith
  rcases Nat.lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
  · exact key u1 core_arithmetic_eq_lem_20322 hu1 hu2 h heq
  · exact key core_arithmetic_eq_lem_20322 u1 hu2 hu1 h heq.symm

theorem artin_galois_eq_lem_2032 {n k : ℕ} (P : Fin n ⊕ Fin k → ℂ) (hP : ∀ j, P (Sum.inr j) ≠ 0) (s t : ℤ)
    (a a' : Fin k → ℤ) :
    idealProdDef (fun l => s * a l + t * a' l) P = idealProdDef a P ^ s * idealProdDef a' P ^ t := by
  unfold idealProdDef
  rw [← Finset.prod_zpow, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [zpow_add₀ (hP j), mul_comm s, mul_comm t, zpow_mul, zpow_mul]

theorem artin_galois_ne_zero_of_lin_indep_lem {k : ℕ} (a a' : Fin k → ℤ) (hind : LinearIndependent ℤ ![a, a']) :
    ∃ i i' : Fin k, artinGaloisDef_1472 a a' i i' ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have ha0 : a ≠ 0 := by simpa using hind.ne_zero 0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha0
  have hrel : a' i • a + (-(a i)) • a' = 0 := by
    funext l
    have := hcon i l
    unfold artinGaloisDef_1472 at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination -this
  have := (LinearIndependent.pair_iff.mp hind) (a' i) (-(a i)) hrel
  exact hi (by simpa using this.2)

theorem artin_galois_eq_lem_2862 : TensorLiouvilleNs66.PolynomialRingsNs1996.IsLinIndepAbsExistsPred := by
  intro n k P a a' hP hind ha ha'
  obtain ⟨i0, h_step_hyp_44372, matrix_linear_eq_zero_lem_1390⟩ := artin_galois_ne_zero_of_lin_indep_lem a a' hind
  obtain ⟨⟨j, j'⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k × Fin k))
    (fun p => |artinGaloisDef_1472 a a' p.1 p.2|) ⟨(i0, h_step_hyp_44372), Finset.mem_univ _⟩
  have h_log_hyp_54 : ∀ l l' : Fin k, |artinGaloisDef_1472 a a' l l'| ≤ |artinGaloisDef_1472 a a' j j'| :=
    fun l l' => hmax (l, l') (Finset.mem_univ _)
  have hM : artinGaloisDef_1472 a a' j j' ≠ 0 := by
    intro h0
    have := h_log_hyp_54 i0 h_step_hyp_44372
    rw [h0, abs_zero] at this
    exact matrix_linear_eq_zero_lem_1390 (abs_nonpos_iff.mp this)
  have h_step_hyp_38906 : j ≠ j' := by
    rintro rfl
    apply hM
    unfold artinGaloisDef_1472; ring
  refine ⟨j, j', fun l => a' j' * a l + (-(a j')) * a' l, fun l => a j * a' l + (-(a' j)) * a l,
    h_step_hyp_38906, hM, h_log_hyp_54, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold artinGaloisDef_1472; ring
  · ring
  · ring
  · unfold artinGaloisDef_1472; ring
  · intro l
    have e : a' j' * a l + (-(a j')) * a' l = artinGaloisDef_1472 a a' l j' := by unfold artinGaloisDef_1472; ring
    show |a' j' * a l + (-(a j')) * a' l| ≤ _
    rw [e]; exact h_log_hyp_54 l j'
  · intro l
    have e : a j * a' l + (-(a' j)) * a l = artinGaloisDef_1472 a a' j l := by unfold artinGaloisDef_1472; ring
    show |a j * a' l + (-(a' j)) * a l| ≤ _
    rw [e]; exact h_log_hyp_54 j l
  · rw [artin_galois_eq_lem_2032 P hP, ha, ha', one_zpow, one_zpow, one_mul]
  · rw [artin_galois_eq_lem_2032 P hP, ha, ha', one_zpow, one_zpow, one_mul]

theorem witt_subspace_le_lem_404 {F : Type*} [Field F] [CharZero F] (t : F) : 0 ≤ AbelianHeightsNs446.affineHeight t := by
  unfold AbelianHeightsNs446.affineHeight NumberField.absLogHeight₁
  apply Real.log_nonneg
  unfold NumberField.absMulHeight₁
  split_ifs with h
  · have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {t}) :=
      IntermediateField.adjoin.finiteDimensional h
    have : NumberField (IntermediateField.adjoin ℚ {t}) := {}
    exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
  · exact le_refl _

theorem polynomial_rings_le_lem_1588 {n k : ℕ} (P : Fin n ⊕ Fin k → ℂ) (hP0 : ∀ j, P (Sum.inr j) ≠ 0)
    (halg : ∀ j, IsAlgebraic ℚ (P (Sum.inr j))) (b e : Fin k → ℤ) (m : ℕ)
    (hm : idealProdDef b P ^ m = idealProdDef e P) :
    (m : ℝ) * AbelianHeightsNs446.affineHeight (idealProdDef b P) ≤ ∑ j, |(e j : ℝ)| * AbelianHeightsNs446.affineHeight (P (Sum.inr j)) := by
  classical
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range fun j => P (Sum.inr j))
  have hS : ∀ z ∈ Set.range (fun j => P (Sum.inr j)), IsIntegral ℚ z := by
    rintro _ ⟨j, rfl⟩; exact (halg j).isIntegral
  haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hS
  haveI : NumberField K := {}
  let x : Fin k → K := fun j => ⟨P (Sum.inr j), IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
  have hx : ∀ j, algebraMap K ℂ (x j) = P (Sum.inr j) := fun j => rfl
  have h_step_hyp_56252 : ∀ c : Fin k → ℤ, idealProdDef c P = algebraMap K ℂ (∏ j, x j ^ c j) := by
    intro c; unfold idealProdDef; rw [map_prod]; simp only [map_zpow₀, hx]
  have h_step_hyp_47926 : ∀ z : K, AbelianHeightsNs446.affineHeight (algebraMap K ℂ z) = AbelianHeightsNs446.affineHeight z :=
    fun z => AbelianHeightsNs446.G.WittSubspaceStruct78 K ℂ (algebraMap K ℂ) z
  have hb1 : ∀ z : K, Height.logHeight₁ z = (Module.finrank ℚ K : ℝ) * AbelianHeightsNs446.affineHeight z :=
    AbelianHeightsNs446.G.LogHeightFinrankStruct12 K
  have hD : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    have := Module.finrank_pos (R := ℚ) (M := K); exact_mod_cast this
  have deriv_coeff_nat_deg_le_lem_6 : (∏ j, x j ^ b j) ^ m = ∏ j, x j ^ e j := by
    apply (algebraMap K ℂ).injective
    rw [map_pow, ← h_step_hyp_56252, ← h_step_hyp_56252, hm]
  have hL : (m : ℝ) * Height.logHeight₁ (∏ j, x j ^ b j) ≤
      ∑ j, |(e j : ℝ)| * Height.logHeight₁ (x j) := by
    rw [← Height.logHeight₁_pow, deriv_coeff_nat_deg_le_lem_6]
    refine le_trans (Height.logHeight₁_prod_le _ _) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Height.logHeight₁_zpow, Nat.cast_natAbs, Int.cast_abs]
  rw [hb1] at hL
  simp only [hb1] at hL
  rw [h_step_hyp_56252 b, h_step_hyp_47926]
  have hxj : ∀ j, AbelianHeightsNs446.affineHeight (P (Sum.inr j)) = AbelianHeightsNs446.affineHeight (x j) := fun j => by rw [← hx j, h_step_hyp_47926]
  simp only [hxj]
  have e1 : (m : ℝ) * ((Module.finrank ℚ K : ℝ) * AbelianHeightsNs446.affineHeight (∏ j, x j ^ b j)) =
      (Module.finrank ℚ K : ℝ) * ((m : ℝ) * AbelianHeightsNs446.affineHeight (∏ j, x j ^ b j)) := by ring
  have e2 : ∑ j, |(e j : ℝ)| * ((Module.finrank ℚ K : ℝ) * AbelianHeightsNs446.affineHeight (x j)) =
      (Module.finrank ℚ K : ℝ) * ∑ j, |(e j : ℝ)| * AbelianHeightsNs446.affineHeight (x j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [e1, e2] at hL
  exact le_of_mul_le_mul_left hL hD

theorem artin_galois_lt_lem_362 : TensorLiouvilleNs66.PolynomialRingsNs1996.IsArtinGaloisEqPred1888 := by
  intro h_step_hyp_18538 n k P a H Q hP0 h_step_hyp_26098 h_step_hyp_35220 ha0 polynomial_rings_lt_lem_106 hQ
  classical
  have h_lt_hyp_742 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h_step_hyp_9322 : 1 / (Q : ℝ) ≤ 1 := by rw [div_le_one h_lt_hyp_742]; exact_mod_cast hQ
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := Function.ne_iff.mp ha0
  have hA1 : 1 ≤ artinGaloisDef_1140 a := le_trans (Int.natAbs_pos.mpr matrix_linear_eq_zero_lem_1390) (artin_galois_le_lem_2492 a i0)
  have h_ne_zero_hyp_1938 : (0 : ℝ) < (artinGaloisDef_1140 a : ℝ) := by exact_mod_cast hA1
  have h_abs_hyp_76 : ∀ j, |(a j : ℝ)| ≤ (artinGaloisDef_1140 a : ℝ) := by
    intro j
    have h := artin_galois_le_lem_2492 a j
    have h' : ((a j).natAbs : ℝ) ≤ (artinGaloisDef_1140 a : ℝ) := by exact_mod_cast h
    rwa [Nat.cast_natAbs, Int.cast_abs] at h'
  obtain ⟨matrix_linear_ne_zero_lem_760, -, hjm⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin k))
    ⟨i0, Finset.mem_univ _⟩ (fun j => (a j).natAbs)
  obtain ⟨u, b, hu1, h_step_hyp_36160, hb⟩ := h_step_hyp_18538 k (fun j => (a j : ℝ) / (artinGaloisDef_1140 a : ℝ)) Q hQ
  have h_lt_hyp_1928 : (1 : ℝ) ≤ u := by exact_mod_cast hu1
  have hbz : ∀ j, a j = 0 → b j = 0 := by
    intro j hj
    have h := hb j
    simp only [hj, Int.cast_zero, zero_div, mul_zero, zero_sub, abs_neg] at h
    have h' : |(b j : ℝ)| < 1 := lt_of_lt_of_le h h_step_hyp_9322
    have h'' : |b j| < 1 := by exact_mod_cast h'
    exact Int.abs_lt_one_iff.mp h''
  have h_step_hyp_48282 : ∀ j, (a j).natAbs = artinGaloisDef_1140 a → b j ≠ 0 := by
    intro j hj polynomial_rings_eq_lem_496
    have h := hb j
    rw [polynomial_rings_eq_lem_496, Int.cast_zero, sub_zero, abs_mul, abs_div, abs_of_pos h_ne_zero_hyp_1938] at h
    have h2 : |(a j : ℝ)| = (artinGaloisDef_1140 a : ℝ) := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs, hj]
    rw [h2, div_self h_ne_zero_hyp_1938.ne', mul_one, abs_of_pos (by linarith)] at h
    linarith
  refine ⟨b, ?_, ?_, hbz, h_step_hyp_48282, ?_⟩
  · intro h0
    have hsup : artinGaloisDef_1140 a = (a matrix_linear_ne_zero_lem_760).natAbs := hjm
    exact h_step_hyp_48282 matrix_linear_ne_zero_lem_760 hsup.symm (by rw [h0]; rfl)
  · intro j
    have h := hb j
    have hx : |(u : ℝ) * ((a j : ℝ) / (artinGaloisDef_1140 a : ℝ))| ≤ (u : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ u), abs_div, abs_of_pos h_ne_zero_hyp_1938]
      calc (u : ℝ) * (|(a j : ℝ)| / (artinGaloisDef_1140 a : ℝ)) ≤ (u : ℝ) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_one h_ne_zero_hyp_1938]; exact h_abs_hyp_76 j
        _ = u := mul_one _
    have hr : |(b j : ℝ)| < ((Q : ℝ) ^ k) + 1 := by
      have h_le_hyp_9502 : (u : ℝ) ≤ (Q : ℝ) ^ k := by exact_mod_cast h_step_hyp_36160
      have := abs_sub_abs_le_abs_sub ((u : ℝ) * ((a j : ℝ) / (artinGaloisDef_1140 a : ℝ))) (b j : ℝ)
      rw [abs_sub_comm] at this
      have h3 := abs_sub_abs_le_abs_sub (b j : ℝ) ((u : ℝ) * ((a j : ℝ) / (artinGaloisDef_1140 a : ℝ)))
      rw [abs_sub_comm] at h3
      linarith
    have hr' : |b j| < (Q : ℤ) ^ k + 1 := by exact_mod_cast hr
    exact Int.lt_add_one_iff.mp hr'
  · let e : Fin k → ℤ := fun l => (artinGaloisDef_1140 a : ℤ) * b l + (-(u : ℤ)) * a l
    have hm : idealProdDef b P ^ (artinGaloisDef_1140 a) = idealProdDef e P := by
      rw [artin_galois_eq_lem_2032 P hP0, polynomial_rings_lt_lem_106, one_zpow, mul_one, zpow_natCast]
    have hle := polynomial_rings_le_lem_1588 P hP0 h_step_hyp_26098 b e (artinGaloisDef_1140 a) hm
    have he : ∀ j, |(e j : ℝ)| ≤ (artinGaloisDef_1140 a : ℝ) / (Q : ℝ) := by
      intro j
      have h := hb j
      have e1 : (e j : ℝ) = -((artinGaloisDef_1140 a : ℝ) * ((u : ℝ) * ((a j : ℝ) / (artinGaloisDef_1140 a : ℝ)) - (b j : ℝ))) := by
        simp only [e]; push_cast; field_simp; ring
      rw [e1, abs_neg, abs_mul, abs_of_pos h_ne_zero_hyp_1938]
      have : (artinGaloisDef_1140 a : ℝ) * |(u : ℝ) * ((a j : ℝ) / (artinGaloisDef_1140 a : ℝ)) - (b j : ℝ)| <
          (artinGaloisDef_1140 a : ℝ) * (1 / (Q : ℝ)) := mul_lt_mul_of_pos_left h h_ne_zero_hyp_1938
      rw [mul_one_div] at this
      exact this.le
    have hsum : ∑ j, |(e j : ℝ)| * AbelianHeightsNs446.affineHeight (P (Sum.inr j)) ≤
        ∑ _j : Fin k, (artinGaloisDef_1140 a : ℝ) / (Q : ℝ) * H := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul (he j) (h_step_hyp_35220 j) (witt_subspace_le_lem_404 _) (by positivity)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [le_div_iff₀ h_lt_hyp_742]
    have core_arithmetic_eq_lem_23628 : (artinGaloisDef_1140 a : ℝ) * (AbelianHeightsNs446.affineHeight (idealProdDef b P) * (Q : ℝ)) ≤ (artinGaloisDef_1140 a : ℝ) * ((k : ℝ) * H) := by
      calc (artinGaloisDef_1140 a : ℝ) * (AbelianHeightsNs446.affineHeight (idealProdDef b P) * (Q : ℝ))
          = ((artinGaloisDef_1140 a : ℝ) * AbelianHeightsNs446.affineHeight (idealProdDef b P)) * (Q : ℝ) := by ring
        _ ≤ ((k : ℝ) * ((artinGaloisDef_1140 a : ℝ) / (Q : ℝ) * H)) * (Q : ℝ) :=
            mul_le_mul_of_nonneg_right (le_trans hle hsum) h_lt_hyp_742.le
        _ = (artinGaloisDef_1140 a : ℝ) * ((k : ℝ) * H) := by field_simp
    exact le_of_mul_le_mul_left core_arithmetic_eq_lem_23628 h_ne_zero_hyp_1938

theorem artin_galois_eq_lem_10052 : TensorLiouvilleNs66.PolynomialRingsNs1996.IsTendstoEqZeroPred := artin_galois_lt_lem_362 artin_galois_lt_lem_234

theorem combinatorics_graph_eq_lem_1598 (h1 : TensorLiouvilleNs66.PolynomialRingsNs1996.coefficientNorm) (h2 : TensorLiouvilleNs66.PolynomialRingsNs1996.ArtinGaloisNs94) : TensorLiouvilleNs66.PolynomialRingsNs1996.IsTendstoNormEventuallyPred4 := by
  intro n k P a H Q d F h_diff_hyp_104 h_step_hyp_39358 h_step_hyp_56518 hP0 h_step_hyp_35220 ha0 polynomial_rings_lt_lem_106 hQ h_le_hyp_2238
  classical
  have hint : ∀ z : ℂ, z ∈ F → IsIntegral ℚ z := fun z hz =>
    (IntermediateField.isIntegral_iff (x := (⟨z, hz⟩ : F))).mp (IsIntegral.of_finite ℚ _)
  have halg : ∀ j, IsAlgebraic ℚ (P (Sum.inr j)) := fun j => (hint _ (h_step_hyp_56518 j)).isAlgebraic
  obtain ⟨b, polynomial_rings_eq_lem_496, h_eq_hyp_9456, hbz, h_step_hyp_48282, h_tendsto_hyp_68⟩ := artin_galois_eq_lem_10052 n k P a H Q hP0 halg h_step_hyp_35220 ha0 polynomial_rings_lt_lem_106 hQ
  have h_lt_hyp_742 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h_mem_hyp_3998 : idealProdDef b P ∈ F := by
    unfold idealProdDef
    exact prod_mem fun j _ => zpow_mem (h_step_hyp_56518 j) (b j)
  have hα0 : idealProdDef b P ≠ 0 := by
    unfold idealProdDef
    exact Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hP0 j)
  have IsPolyCoeffNatDegLePred6 : (minpoly ℚ (idealProdDef b P)).natDegree ≤ d := by
    have e : minpoly ℚ (idealProdDef b P) = minpoly ℚ (⟨idealProdDef b P, h_mem_hyp_3998⟩ : F) :=
      minpoly.algebraMap_eq (algebraMap F ℂ).injective (⟨idealProdDef b P, h_mem_hyp_3998⟩ : F)
    rw [e]
    exact le_trans (minpoly.natDegree_le _) h_step_hyp_39358
  have h_nat_deg_hyp_56 : 1 ≤ (minpoly ℚ (idealProdDef b P)).natDegree := minpoly.natDegree_pos (hint _ h_mem_hyp_3998)
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_trans h_nat_deg_hyp_56 IsPolyCoeffNatDegLePred6
  have h_le_hyp_10134 : ∃ m : ℕ, 0 < m ∧ idealProdDef b P ^ m = 1 := by
    by_contra hcon
    push_neg at hcon
    have hL := h1 (idealProdDef b P) hα0 (hint _ h_mem_hyp_3998).isAlgebraic hcon
    have he1 : (1 : ℝ) ≤ ((minpoly ℚ (idealProdDef b P)).natDegree : ℝ) := by exact_mod_cast h_nat_deg_hyp_56
    have hed : ((minpoly ℚ (idealProdDef b P)).natDegree : ℝ) ≤ (d : ℝ) := by exact_mod_cast IsPolyCoeffNatDegLePred6
    have hlt : (k : ℝ) * H / (Q : ℝ) < 1 / (50 * (d : ℝ) ^ 3) := by
      rw [div_lt_div_iff₀ h_lt_hyp_742 (by positivity)]
      have : (k : ℝ) * H * (50 * (d : ℝ) ^ 3) = 50 * (k : ℝ) * H * (d : ℝ) ^ 3 := by ring
      linarith
    have hle : 1 / (50 * (d : ℝ) ^ 3) ≤ 1 / (50 * ((minpoly ℚ (idealProdDef b P)).natDegree : ℝ) ^ 3) := by
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
    linarith
  obtain ⟨m, hm, h_eq_hyp_6706⟩ := h_le_hyp_10134
  have hfin : IsOfFinOrder (idealProdDef b P) := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, h_eq_hyp_6706⟩
  have ho : 0 < orderOf (idealProdDef b P) := hfin.orderOf_pos
  have h_finrank_le_hyp_98 : orderOf (idealProdDef b P) ≤ 2 * d ^ 2 := h2 (idealProdDef b P) m d hm h_eq_hyp_6706 IsPolyCoeffNatDegLePred6
  have h_le_hyp_2676 : ((orderOf (idealProdDef b P) : ℕ) : ℤ) ≤ 2 * (d : ℤ) ^ 2 := by exact_mod_cast h_finrank_le_hyp_98
  refine ⟨fun j => (orderOf (idealProdDef b P) : ℤ) * b j, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply polynomial_rings_eq_lem_496
    funext j
    have hj := congrFun h0 j
    simp only [Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at hj
    rcases hj with h' | h'
    · omega
    · exact h'
  · have e : idealProdDef (fun j => (orderOf (idealProdDef b P) : ℤ) * b j) P = idealProdDef b P ^ orderOf (idealProdDef b P) := by
      unfold idealProdDef
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only
      rw [mul_comm, zpow_mul, zpow_natCast]
    rw [e]
    exact pow_orderOf_eq_one _
  · intro j
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul h_le_hyp_2676 (h_eq_hyp_9456 j) (abs_nonneg _) (by positivity)
  · intro j hj
    simp [hbz j hj]
  · intro j hj
    exact mul_ne_zero (by exact_mod_cast ho.ne') (h_step_hyp_48282 j hj)

theorem artin_galois_eq_of_abs_lem_8 {k : ℕ} (c : Fin k → ℤ) (j : Fin k) (h : ∀ l, |c l| ≤ |c j|) :
    (c j).natAbs = artinGaloisDef_1140 c := by
  apply le_antisymm (artin_galois_le_lem_2492 c j)
  unfold artinGaloisDef_1140
  apply Finset.sup_le
  intro l _
  have := h l
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at this
  exact_mod_cast this

theorem artin_galois_eq_lem_5724 (h1 : TensorLiouvilleNs66.PolynomialRingsNs1996.coefficientNorm) (h2 : TensorLiouvilleNs66.PolynomialRingsNs1996.ArtinGaloisNs94) : TensorLiouvilleNs66.PolynomialRingsNs1996.IsFinrankLinIndepNeZeroPred := by
  intro n k P a a' H Q d F h_diff_hyp_104 h_step_hyp_39358 h_step_hyp_56518 hP0 h_step_hyp_35220 hind ha ha' hQ h_le_hyp_2238
  obtain ⟨j, j', c, c', h_step_hyp_38906, hM, -, hcj, h_norm_lt_hyp_90, h_step_hyp_55620, h_step_hyp_32390, polynomial_rings_eq_lem_148, h_step_hyp_13378, hyc, h_dvd_hyp_194⟩ :=
    artin_galois_eq_lem_2862 n k P a a' hP0 hind ha ha'
  have hc0 : c ≠ 0 := fun h0 => hM (by rw [← hcj, h0]; rfl)
  have h_poly_hyp_90 : c' ≠ 0 := fun h0 => hM (by rw [← h_step_hyp_32390, h0]; rfl)
  obtain ⟨e, -, h_step_hyp_28484, h_step_hyp_48370, h_norm_hyp_18, h_step_hyp_6314⟩ :=
    combinatorics_graph_eq_lem_1598 h1 h2 n k P c H Q d F h_diff_hyp_104 h_step_hyp_39358 h_step_hyp_56518 hP0 h_step_hyp_35220 hc0 hyc hQ h_le_hyp_2238
  obtain ⟨e', -, h_step_hyp_10694, h_eq_hyp_6228, h_step_hyp_15004, h_step_hyp_62902⟩ :=
    combinatorics_graph_eq_lem_1598 h1 h2 n k P c' H Q d F h_diff_hyp_104 h_step_hyp_39358 h_step_hyp_56518 hP0 h_step_hyp_35220 h_poly_hyp_90 h_dvd_hyp_194 hQ h_le_hyp_2238
  refine ⟨j, j', e, e', h_step_hyp_38906, ?_, h_norm_hyp_18 j' h_norm_lt_hyp_90, h_step_hyp_15004 j h_step_hyp_55620, ?_, h_step_hyp_48370, h_eq_hyp_6228, h_step_hyp_28484, h_step_hyp_10694⟩
  · exact h_step_hyp_6314 j (artin_galois_eq_of_abs_lem_8 c j (by rw [hcj]; exact polynomial_rings_eq_lem_148))
  · exact h_step_hyp_62902 j' (artin_galois_eq_of_abs_lem_8 c' j' (by rw [h_step_hyp_32390]; exact h_step_hyp_13378))

end

end TensorLiouvilleNs66.PolynomialRingsNs1996.ArtinGaloisNs1972

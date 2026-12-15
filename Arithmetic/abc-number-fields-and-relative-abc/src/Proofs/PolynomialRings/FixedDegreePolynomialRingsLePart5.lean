import Proofs.PolynomialRings.FixedDegreeMvpolyPolyAbsPart2
import Proofs.CoreArithmetic.FixedDegreeCoreArithmeticLePart6
import Proofs.PolynomialRings.FixedDegreePolynomialRingsLePart4
import Proofs.CoreArithmetic.FixedDegreeCoreArithmeticLe

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Arithmetic2.V.WittSubspaceNs60 (specialize)
open Arithmetic2.V.EffectiveForm (Bounded2)
open Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034 (mvpoly_poly_abs_lt_lem)
open Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10.WittSubspaceNs224 (witt_subspace_eq_lem_1854 finrank_le_lem_330)
open Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities.WittSubspaceNs1060 (polynomial_rings_eq_of_mvpoly_poly_lem_600 coeff_ne_zero_of_prime_lem_2)
open Fintype (card)

private theorem polynomial_rings_le_lem_1678 (core_arithmetic_eq_lem_16344 : IsCoreArithmeticLePred296) {b b' : ℕ} (h : b ≤ b') : artinGaloisDef_40 0 1 b ≤ artinGaloisDef_40 0 1 b' :=
  ((core_arithmetic_eq_lem_16344 0).2.2 _ (core_arithmetic_eq_lem_16344 0).1).1 _ _ _ _ le_rfl h

private theorem core_arithmetic_le_lem_6282 (core_arithmetic_eq_lem_16344 : IsCoreArithmeticLePred296) (b : ℕ) : b ≤ artinGaloisDef_40 0 1 b :=
  ((core_arithmetic_eq_lem_16344 0).2.2 _ (core_arithmetic_eq_lem_16344 0).1).1 0 (9 ^ 1) b b (Nat.zero_le _) le_rfl

private theorem polynomial_rings_le_lem_356 (core_arithmetic_eq_lem_16344 : IsCoreArithmeticLePred296) (b : ℕ) : artinGaloisDef_40 0 1 b ≤ (b + 2) ^ 11 ^ 18 := by
  have h := (core_arithmetic_eq_lem_16344 0).2.1 (9 ^ 1) b
  have he : (0 + 11) ^ (2 * 9 ^ 1) = 11 ^ 18 := by norm_num
  rw [he, zero_add] at h
  exact h

theorem polynomial_rings_le_lem_120 : IsWittSubspaceEqPred1314 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 core_arithmetic_eq_lem_16344 cancel bound wide algebra γ α β κ _ _ _ _ den num ρ u n len y g hn hy hyg hden hnum hρ F _ _ J
    γ' c z τ M hP h_step_hyp_61674 hγ' core_arithmetic_eq_lem_7230
  have hy1 : 1 ≤ y := by omega
  have hg1 : 1 ≤ g := le_trans hy1 hyg
  set T := artinGaloisDef_40 0 1 (2 * g + 4) with h_step_hyp_60652
  have hT : T ≤ (2 * g + 6) ^ 11 ^ 18 := polynomial_rings_le_lem_356 core_arithmetic_eq_lem_16344 _
  have h_step_hyp_8726 : artinGaloisDef_40 0 1 g ≤ T := polynomial_rings_le_lem_1678 core_arithmetic_eq_lem_16344 (by omega)
  have val_fld_5822 : 2 * g + 4 ≤ T := core_arithmetic_le_lem_6282 core_arithmetic_eq_lem_16344 _
  set t := coreArithmeticDef_1638 T g with h_step_hyp_45322
  set H := coreArithmeticDef_686 T g n with h_step_hyp_47006
  set cc := coreArithmeticDef_990 T g n len with h_step_hyp_51028
  set k' := IsCoreArithmeticLePred42 T g n len with h_step_hyp_1842
  have h_step_hyp_11950 : k' = cc ^ 3 + t + 2 * g + 4 := rfl
  have htT : t = T * (g + 1) + g + 4 := rfl
  have h_eq_hyp_7448 : H = g * (g + t * (n * g + g + 1) + 1) := rfl
  have h_step_hyp_12880 : cc = ((g + n + g + t + 2) * (H + 2) ^ len) ^ 10 := rfl
  have h_lt_hyp_710 : ∀ a < len, H * (H + 2) ^ a ≤ k' := fun a ha => core_arithmetic_le_lem_3106 T g n len ha
  have h_le_hyp_666 : cc + 1 ≤ k' := core_arithmetic_le_lem_4078 T g n len
  have h_eq_hyp_6186 := core_arithmetic_le_lem_4318 hT (n := n) (len := len) (by omega) (by omega) hyg hy1
  rw [← h_step_hyp_1842] at h_eq_hyp_6186
  clear_value k' cc H t
  have h_step_hyp_14776 : artinGaloisDef_40 0 1 g * (g + 1) ≤ T * (g + 1) := Nat.mul_le_mul_right _ h_step_hyp_8726
  have h_le_hyp_8430 : 2 * g + 4 ≤ k' := by omega
  have h_le_hyp_7916 : t ≤ k' := by omega
  have h_step_hyp_6380 : artinGaloisDef_40 0 1 g * (g + 1) + g ≤ k' := by omega
  have h_step_hyp_49350 : k' ≥ cc ^ 3 := by omega
  have h_lt_hyp_1866 : 0 < k' := by omega
  have h_eq_hyp_5290 := core_arithmetic_le_lem_2418 hy1
  have hB1 : 1 ≤ (y + 2) ^ (2 * 10 ^ 19) := Nat.one_le_pow _ _ (by omega)
  beta_reduce at hP
  generalize (y + 2) ^ (2 * 10 ^ 19) = B at hP h_eq_hyp_6186 h_eq_hyp_5290 hB1
  have h_step_hyp_41574 : card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len ≤ 3 * y + 3 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_bool]
    omega
  have hWY := Nat.pow_le_pow_left
    (show card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len + 2 ≤ 3 * y + 3 + 2 by omega) (6 * 10 ^ 18)
  obtain ⟨ρW, h_step_hyp_28018, h_eq_hyp_5490⟩ := wide ((α ⊕ β) ⊕ Bool) (Option (β ⊕ κ)) n (3 * len) k' hn h_lt_hyp_1866
  beta_reduce at h_step_hyp_28018 h_eq_hyp_5490
  generalize (card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len + 2) ^ (6 * 10 ^ 18) = h_ideal_le_hyp_10
    at h_step_hyp_28018 h_eq_hyp_5490 hWY
  generalize (3 * y + 3 + 2) ^ (6 * 10 ^ 18) = coreArithmeticDef_664 at h_eq_hyp_6186 h_eq_hyp_5290 hWY
  set ρ₀ : ℝ := 1 / ((g : ℝ) + 2) ^ B with h_step_hyp_24812
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hg2 : (1 : ℝ) ≤ (g : ℝ) + 2 := by linarith
  have h_lt_hyp_742 : (0 : ℝ) < ((g : ℝ) + 2) ^ B := pow_pos (by linarith) _
  have h_lt_hyp_894 : 0 < ρ₀ := one_div_pos.2 h_lt_hyp_742
  have h_le_hyp_3148 : ρ₀ ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have h2 : (g : ℝ) + 2 ≤ ((g : ℝ) + 2) ^ B := le_self_pow₀ hg2 (by omega)
    linarith
  obtain ⟨hJ1, h_le_hyp_4394, h_prod_le_hyp_10, a0, ha0, h_le_hyp_8544, hUle⟩ :=
    polynomial_rings_le_of_mvpoly_poly_lem witt_subspace_eq_of_mvpoly_poly_lem_350 cancel bound den num hden hB1 hP h_lt_hyp_894 h_le_hyp_3148
  have h_lt_hyp_1466 : 0 < J := by linarith
  have h_le_hyp_13564 : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
  have h_le_hyp_10986 : (1 : ℝ) ≤ (k' : ℝ) + 2 := by linarith
  have h_lt_hyp_200 : (0 : ℝ) < ((k' : ℝ) + 2) ^ h_ideal_le_hyp_10 := pow_pos (by linarith) _
  have h_lt_hyp_944 : 0 < ρW := pos_of_mul_pos_right (by linarith) h_lt_hyp_200.le
  have h_le_hyp_6052 : (T : ℝ) * ((k' : ℝ) + 2) ^ coreArithmeticDef_664 ≤ ((g : ℝ) + 2) ^ B := by exact_mod_cast h_eq_hyp_6186
  have h_eq_hyp_7050 : ((k' : ℝ) + 2) ^ h_ideal_le_hyp_10 ≤ ((k' : ℝ) + 2) ^ coreArithmeticDef_664 := pow_le_pow_right₀ h_le_hyp_10986 hWY
  have val_fld_2864 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have h_le_hyp_10918 : (T : ℝ) * ρ₀ ≤ ρW := by
    rw [h_step_hyp_24812, mul_one_div, div_le_iff₀ h_lt_hyp_742]
    have h1 : (T : ℝ) ≤ T * (((k' : ℝ) + 2) ^ h_ideal_le_hyp_10 * ρW) := le_mul_of_one_le_right val_fld_2864 h_step_hyp_28018
    have h2 : (T : ℝ) * (((k' : ℝ) + 2) ^ h_ideal_le_hyp_10 * ρW) ≤ T * ((k' : ℝ) + 2) ^ coreArithmeticDef_664 * ρW := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_eq_hyp_7050 val_fld_2864) h_lt_hyp_944.le
    have h3 := mul_le_mul_of_nonneg_right h_le_hyp_6052 h_lt_hyp_944.le
    linarith
  have h_le_hyp_4754 : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have h_le_hyp_648 : ρ₀ ≤ ρW := le_trans (le_mul_of_one_le_left h_lt_hyp_894.le h_le_hyp_4754) h_le_hyp_10918
  set D := abelianHeightsDef_36 c (z ∘ Sum.inl) den with h_step_hyp_8568
  set U := 1 + a0 * D with h_step_hyp_7584
  set polynomial_rings_eq_lem_7034 : (α ⊕ β) ⊕ Bool → 𝓞 F := Sum.elim z fun b => if b then U else a0 with h_step_hyp_15864
  set τ' : (α ⊕ β) ⊕ Bool → ℝ := Sum.elim τ fun b => logHeightFinrankDef_2 (polynomial_rings_eq_lem_7034 (.inr b)) / J with h_step_hyp_7552
  have h_le_hyp_8702 : ∀ l, 0 ≤ τ l := fun l =>
    (mul_nonneg_iff_of_pos_right h_lt_hyp_1466).1 ((log_height_ne_zero_lem_4 _).trans (hP.size l).1)
  have hgt : (g : ℝ) ≤ t := by exact_mod_cast (show g ≤ t by omega)
  have h_le_hyp_3172 : (t : ℝ) ≤ k' := by exact_mod_cast h_le_hyp_7916
  have h_le_hyp_4508 : (artinGaloisDef_40 0 1 g : ℝ) * (g + 1) + 4 ≤ t := by
    have h : artinGaloisDef_40 0 1 g * (g + 1) + 4 ≤ t := by omega
    exact_mod_cast h
  have h_le_hyp_10712 : ∀ l, 0 ≤ τ' l ∧ τ' l ≤ t := by
    rintro (l | _ | _)
    · exact ⟨h_le_hyp_8702 l, (hP.size l).2.trans hgt⟩
    · refine ⟨div_nonneg (log_height_ne_zero_lem_4 _) h_lt_hyp_1466.le, ?_⟩
      change logHeightFinrankDef_2 a0 / J ≤ t
      rw [div_le_iff₀ h_lt_hyp_1466]
      have h3 : (3 : ℝ) ≤ t := by exact_mod_cast (show 3 ≤ t by omega)
      have h4 := mul_le_mul_of_nonneg_right h3 h_lt_hyp_1466.le
      linarith
    · refine ⟨div_nonneg (log_height_ne_zero_lem_4 _) h_lt_hyp_1466.le, ?_⟩
      change logHeightFinrankDef_2 U / J ≤ t
      rw [div_le_iff₀ h_lt_hyp_1466]
      exact hUle.trans (mul_le_mul_of_nonneg_right h_le_hyp_4508 h_lt_hyp_1466.le)
  have h_step_hyp_29076 : ∀ l, logHeightFinrankDef_2 (polynomial_rings_eq_lem_7034 l) ≤ τ' l * J ∧ τ' l ≤ k' := by
    rintro (l | b)
    · exact ⟨(hP.size l).1, (h_le_hyp_10712 _).2.trans h_le_hyp_3172⟩
    · exact ⟨(div_mul_cancel₀ _ h_lt_hyp_1466.ne').symm.le, (h_le_hyp_10712 _).2.trans h_le_hyp_3172⟩
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ f, eval (z ∘ Sum.inl) (specialize c f) = abelianHeightsDef_36 c (z ∘ Sum.inl) f := fun f =>
    mvpoly_poly_abs_lt_lem γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) f
  have h_step_hyp_12212 : ∀ i, (specialize c (mvpolyPolyAbsDef_58 den num ρ i)).totalDegree ≤ k' ∧
      (∀ a, logHeightFinrankDef_2 ((specialize c (mvpolyPolyAbsDef_58 den num ρ i)).coeff a) ≤ ρW * J) ∧
      eval polynomial_rings_eq_lem_7034 (specialize c (mvpolyPolyAbsDef_58 den num ρ i)) = 0 := by
    intro i
    have hbq := bound γ ((α ⊕ β) ⊕ Bool) (mvpolyPolyAbsDef_58 den num ρ i) (2 * g + 4)
      (polynomial_rings_prop_of_mvpoly_poly_lem_726 den num ρ hden hnum hρ i)
    refine ⟨(hbq.1 _ c).trans h_le_hyp_8430, fun a => ((hbq.2 F c (ρ₀ * J) h_le_hyp_4394 hP.small).1 a).trans ?_, ?_⟩
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h_le_hyp_10918 h_lt_hyp_1466.le
    · rw [polynomial_rings_eq_of_mvpoly_poly_lem_1066]
      apply polynomial_rings_eq_zero_of_mvpoly_poly_lem_38
      · intro l
        change eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) = eval (z ∘ Sum.inl) (specialize c (num l))
        rw [matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12]
        exact hP.rel l
      · intro i
        change eval (z ∘ Sum.inl) (specialize c (ρ i)) = 0
        rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
        exact h_step_hyp_61674 i
      · change U = 1 + a0 * eval (z ∘ Sum.inl) (specialize c den)
        rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
  have h_le_hyp_6232 := core_arithmetic_le_lem_3898 (H := H) (c := cc) (t₀ := t * (n * g + g + 1)) h_lt_hyp_1466 hg1 h_eq_hyp_7448
    (by omega) h_lt_hyp_710 h_le_hyp_666 γ' (fun j => logNorm (polynomial_rings_eq_lem_7034 (if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)))
    (fun a ha => by
      have h1 : (3 * a + 1) % 3 = 1 := by omega
      have h2 : (3 * a + 1) / 3 = a := by omega
      simp only [h1, h2, ↓reduceIte]
      refine ⟨(hγ' a ha).1, (hγ' a ha).2, ?_⟩
      change logNorm (z (.inl (u a))) ≤ g * J
      exact (finrank_le_lem_330 _).trans ((hP.size _).1.trans (mul_le_mul_of_nonneg_right (hP.size _).2 h_lt_hyp_1466.le)))
    (fun j _ hj => by
      simp only [hj, ↓reduceIte]
      exact h_le_hyp_8544)
  have prop_fld_1538 : M * D ≠ 0 := mul_ne_zero hP.modulus.1 hP.artin_galois_ne_zero_of_matrix_det_lem
  have h_step_hyp_39898 : logNorm (M * D) ≤ k' * J := by
    rw [witt_subspace_eq_lem_1854 hP.modulus.1 hP.artin_galois_ne_zero_of_matrix_det_lem]
    have h1 := hP.modulus.2
    have h2 := (finrank_le_lem_330 D).trans h_prod_le_hyp_10
    have h3 : ((artinGaloisDef_40 0 1 g * (g + 1) + g : ℕ) : ℝ) ≤ k' := by exact_mod_cast h_step_hyp_6380
    push_cast at h3
    have h4 := mul_le_mul_of_nonneg_right h3 h_lt_hyp_1466.le
    have h5 : (artinGaloisDef_40 0 1 g : ℝ) * ((g + 1) * J) + g * J = ((artinGaloisDef_40 0 1 g : ℝ) * (g + 1) + g) * J := by ring
    linarith
  have h_step_hyp_22378 : mvpolyPolyIdealDef_30 h_ideal_le_hyp_10 F ≤ ρW * J :=
    (((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 h_ideal_le_hyp_10).2.2 B (hWY.trans h_eq_hyp_5290)).trans (hP.IsLogPrimeEqPred.trans (mul_le_mul_of_nonneg_right h_le_hyp_648 h_lt_hyp_1466.le))
  obtain ⟨p, hp, σ, hunit, hkp, h_step_hyp_46046⟩ := h_eq_hyp_5490 F J polynomial_rings_eq_lem_7034 (fun i => specialize c (mvpolyPolyAbsDef_58 den num ρ i))
    (fun j => if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)
    (fun j => if j % 3 = 1 then H * (H + 2) ^ (j / 3) else cc + 1) τ'
    (fun j => if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ' (j / 3) + (t * (n * g + g + 1) : ℕ) else cc)
    (M * D) h_step_hyp_22378 h_step_hyp_29076 h_step_hyp_12212 h_le_hyp_6232 prop_fld_1538 h_step_hyp_39898
  have := hp
  have h_step_hyp_36800 : IsUnit (σ D) := isUnit_of_dvd_unit (map_dvd σ (dvd_mul_left D M)) hunit
  have h_det_hyp_42 : IsUnit (σ M) := isUnit_of_dvd_unit (map_dvd σ (dvd_mul_right M D)) hunit
  have hL := core_arithmetic_eq_lem_7230 p σ (lt_of_le_of_lt (by omega) hkp) h_det_hyp_42
  have h_step_hyp_28460 : ∀ f, eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) f) = σ (abelianHeightsDef_36 c (z ∘ Sum.inl) f) := fun f =>
    mvpoly_poly_abs_lt_lem γ α _ _ σ c (z ∘ Sum.inl) f
  have h_mvpoly_poly_eq_hyp_10 : (fun i => MvPolynomial.map σ (specialize c (mvpolyPolyAbsDef_58 den num ρ i))) =
      IsMvpolyPolyPropPred212 (specialize (σ ∘ c) den) (fun l => specialize (σ ∘ c) (num l)) (fun i => specialize (σ ∘ c) (ρ i)) :=
    funext fun i => by rw [polynomial_rings_eq_of_mvpoly_poly_lem_600, polynomial_rings_eq_of_mvpoly_poly_lem_1066]
  rw [h_mvpoly_poly_eq_hyp_10] at h_step_hyp_46046
  have h_mem_hyp_1406 : ∀ i, eval (fun l => σ (polynomial_rings_eq_lem_7034 l))
      (IsMvpolyPolyPropPred212 (specialize (σ ∘ c) den) (fun l => specialize (σ ∘ c) (num l))
        (fun i => specialize (σ ∘ c) (ρ i)) i) = 0 := by
    apply polynomial_rings_eq_zero_of_mvpoly_poly_lem_38
    · intro l
      change eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) den) * σ (z (.inr l)) =
        eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) (num l))
      rw [h_step_hyp_28460, h_step_hyp_28460, ← map_mul, hP.rel l]
    · intro i
      change eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) (ρ i)) = 0
      rw [h_step_hyp_28460, h_step_hyp_61674 i, map_zero]
    · change σ U = 1 + σ a0 * eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) den)
      rw [h_step_hyp_28460, h_step_hyp_7584, map_add, map_one, map_mul]
  have witt_subspace_eq_zero_lem_174 := algebra g n g H len t cc hn h_step_hyp_12880 k' h_step_hyp_49350 p α β κ (specialize (σ ∘ c) den)
    (fun l => specialize (σ ∘ c) (num l)) (fun i => specialize (σ ∘ c) (ρ i)) u τ' γ'
    ((bound γ α den g hden).1 _ _) (fun l => (bound γ α (num l) g (hnum l)).1 _ _)
    (fun i => (bound γ α (ρ i) g (hρ i)).1 _ _) h_le_hyp_10712 hL (fun l => σ (polynomial_rings_eq_lem_7034 l)) h_mem_hyp_1406 h_step_hyp_46046
  have hD : eval (fun l => σ (polynomial_rings_eq_lem_7034 (.inl (.inl l)))) (specialize (σ ∘ c) den) = σ D := h_step_hyp_28460 den
  rw [hD] at witt_subspace_eq_zero_lem_174
  exact coeff_ne_zero_of_prime_lem_2 h_step_hyp_36800 witt_subspace_eq_zero_lem_174

end Arithmetic2.FixedDegree

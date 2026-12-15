module
public import Proofs.WittSubspace.PolynomialRingsNs264CoreArithmetic2072
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.AbelianHeightsNs224CardSumLe

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264

open NumberField Height Module Arithmetic2.V.EffectiveForm

namespace AbelianHeightsNs224

theorem log_height_le_lem_82 {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (y : Fin (n + 1) → F) (hy : y 0 = 1) (i : Fin (n + 1)) : logHeight₁ (y i) ≤ logHeight y := by
  rw [logHeight₁_eq_logHeight]
  have h : (![y i, 1] : Fin 2 → F) = y ∘ ![i, 0] := by
    ext j
    fin_cases j <;> simp [hy]
  rw [h]
  exact logHeight_comp_le _ _

theorem abelian_heights_le_lem_220 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g d b M : ℕ} (hd : d ≤ g) (hb : b ≤ g)
    (hM : M ≤ g) :
    (3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) * d) ^ (M + 1) ≤ G^[99] g := by
  obtain ⟨-, -, -, hmono, polynomial_rings_eq_lem_148, h_eq_hyp_32, -⟩ := core_arithmetic_eq_lem_4820 G hG
  have up : ∀ {x i j}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun h hij =>
    h.trans (hmono _ _ g g hij le_rfl)
  have base : ∀ {x}, x ≤ g → x ≤ G^[3] g := fun h => up (i := 0) h (by norm_num)
  have const : ∀ {x}, x ≤ 10 ^ 9 → x ≤ G^[3] g := fun h => h.trans (h_eq_hyp_32 g)
  have h_step_hyp_14808 : 3 ^ b ≤ G^[4] g := (polynomial_rings_eq_lem_148 3 g 3 b (const (by norm_num)) (base hb)).2.2.1
  have h_step_hyp_43548 : 2 ^ d ≤ G^[4] g := (polynomial_rings_eq_lem_148 3 g d d (base hd) (base hd)).2.2.2.1
  have supp_coeff_le_of_mvpoly_poly_lem_80 : b * d ≤ G^[4] g := (polynomial_rings_eq_lem_148 3 g b d (base hb) (base hd)).2.1
  have h_step_hyp_15264 : 9 ^ (b * d) ≤ G^[5] g :=
    (polynomial_rings_eq_lem_148 4 g 9 (b * d) (up (const (by norm_num)) (by norm_num)) supp_coeff_le_of_mvpoly_poly_lem_80).2.2.1
  have mvpoly_poly_tot_deg_le_lem_206 : 2 ^ d * 9 ^ (b * d) ≤ G^[6] g := (polynomial_rings_eq_lem_148 5 g _ _ (up h_step_hyp_43548 (by norm_num)) h_step_hyp_15264).2.1
  have htwo : 2 * (2 ^ d * 9 ^ (b * d)) ≤ G^[7] g :=
    (polynomial_rings_eq_lem_148 6 g 2 _ (up (const (by norm_num)) (by norm_num)) mvpoly_poly_tot_deg_le_lem_206).2.1
  have matrix_linear_le_lem_796 : 2 * (2 ^ d * 9 ^ (b * d)) + 1 ≤ G^[8] g :=
    (polynomial_rings_eq_lem_148 7 g _ 1 htwo (up (const (by norm_num)) (by norm_num))).1
  have core_arithmetic_eq_lem_3242 : d + 1 ≤ G^[8] g := up (polynomial_rings_eq_lem_148 3 g d 1 (base hd) (const (by norm_num))).1 (by norm_num)
  have deriv_coeff_nat_deg_le_lem_6 : (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) ≤ G^[9] g := (polynomial_rings_eq_lem_148 8 g _ _ matrix_linear_le_lem_796 core_arithmetic_eq_lem_3242).2.2.1
  have hmul : 3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) ≤ G^[10] g :=
    (polynomial_rings_eq_lem_148 9 g _ _ (up h_step_hyp_14808 (by norm_num)) deriv_coeff_nat_deg_le_lem_6).2.1
  have hN : 3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) * d ≤ G^[11] g :=
    (polynomial_rings_eq_lem_148 10 g _ _ hmul (up (base hd) (by norm_num))).2.1
  have hM1 : M + 1 ≤ G^[11] g := up (polynomial_rings_eq_lem_148 3 g M 1 (base hM) (const (by norm_num))).1 (by norm_num)
  exact up (polynomial_rings_eq_lem_148 11 g _ _ hN hM1).2.2.1 (by norm_num)

end AbelianHeightsNs224

open AbelianHeightsNs224 in
theorem abelian_heights_eq_lem_2736 : AbelianHeightsNs224 := by
  intro G G' hGG' g M F _ _ h_log_hyp_324
  classical
  obtain ⟨T, hT, hcard⟩ := log_height_finrank_card_le_lem_4 F g
  have hsub : {y : Fin (M + 1) → F | y 0 = 1 ∧ logHeight y ≤ g} ⊆
      ↑(Fintype.piFinset fun _ : Fin (M + 1) => T) :=
    fun y hy => Finset.mem_coe.2 <| Fintype.mem_piFinset.2 fun i =>
      hT ((log_height_le_lem_82 y hy.1 i).trans hy.2)
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hle := (Nat.pow_le_pow_left hcard (M + 1)).trans
    ((abelian_heights_le_lem_220 hGG'.1 (by omega) le_rfl (by omega)).trans (hGG'.2 g))
  exact_mod_cast hle

end Arithmetic2.PolynomialRingsNs264

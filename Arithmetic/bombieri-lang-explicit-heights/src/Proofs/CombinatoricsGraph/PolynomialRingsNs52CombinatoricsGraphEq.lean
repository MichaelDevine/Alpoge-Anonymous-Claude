import Proofs.WittSubspace.PolynomialRingsNs52PolynomialRingsNs1084
import Proofs.WittSubspace.PolynomialRingsNormsNs2WittSubspace498

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open Arithmetic2.V.WittSubspaceNs60 Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.PolynomialRingsNormsNs2

theorem combinatorics_graph_eq_lem_338 : IsWittSubspaceEqPred898 := by
  intro finrank_lt_lem_48 G G' h_step_hyp_46212 wide algebra short bound γ α β σ _ _ _ _ den num e u n k d a a' κ E g
    r₁ hn hsize hden hnum hr₁
  classical
  have hG : CoreArithmeticNs3170 G := h_step_hyp_46212.1
  have hg1 : 1 ≤ g := by omega
  set r : ℝ := min r₁ 1 with h_step_hyp_7974
  have h_eq_hyp_9244 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hr : 1 ≤ g * r := by
    rcases min_cases r₁ 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h_step_hyp_7974, h] <;> linarith
  have hr1 : r ≤ 1 := min_le_right _ _
  have hr0 : 0 < r := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg g : (0 : ℝ) ≤ g)
    linarith
  let _ : Fintype (CardDegStruct σ κ) :=
    @Fintype.ofFinite _ (Finsupp.finite_of_degree_eq κ).to_subtype
  set m : ℕ := Fintype.card (CardDegStruct σ κ) with hm
  have h_step_hyp_34698 : m ≤ (κ + 1) ^ Fintype.card σ := card_deg_le_lem_6 σ κ
  set c₀ := (algebra d g n k a a' κ E hn).choose with hc₀
  have h_le_hyp_8882 : c₀ ≤ G (d + g + n + k + a + a' + κ + E) :=
    (algebra d g n k a a' κ E hn).choose_spec.1
  set ArtinGaloisNs2926 : ℕ := G (d + m) with h_le_hyp_2696
  have h_le_hyp_9172 : (short d (CardDegStruct σ κ)).choose ≤ ArtinGaloisNs2926 :=
    (short d (CardDegStruct σ κ)).choose_spec.1
  set N₂ : ℕ := G (g + 1) with hN₂
  set W₀ : ℕ := κ * k + ArtinGaloisNs2926 + 2 with h_step_hyp_49882
  set MatrixLinearNs1132 : ℕ := G g * (k + 1) + 2 * d with h_mem_hyp_3346
  set T : ℕ := k + a * k + (d + 1 + E) * MatrixLinearNs1132 + 2 * W₀ with hT
  set A : ℕ := c₀ * T + 1 + a' * W₀ + d * a' * W₀ with hA
  set Γ : ℕ → ℕ := fun j => 4 * A * g * (4 * W₀ * d * g + 1) ^ j with hΓ
  have h_step_hyp_60140 : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j :=
    sum_le_lem_1278 A W₀ d g hr
  set h_step_hyp_8606 : ℕ := ∑ j ∈ Finset.range d, Γ j with h_le_hyp_496
  set K₁ : ℕ := k + d * (2 * MatrixLinearNs1132 + W₀ + m * W₀ + m.factorial) with hK₁
  set k₀ : ℕ := G (d + g + n + k + a + a' + κ + E + h_step_hyp_8606) with hk₀
  set k' : ℕ := k₀ + k + 2 + T + h_step_hyp_8606 + N₂ + K₁ with hk'
  have h_lt_hyp_1530 : 0 < k' := by omega
  set ρ' := (wide d (MvpolyPolyAbsStruct α β (CardDegStruct σ κ))
    (β ⊕ Bool ⊕ (CardDegStruct σ κ) × (CardDegStruct σ κ)) n (d + 1) k' hn h_lt_hyp_1530).choose with h_le_hyp_10960
  have h_eq_hyp_8320 := (wide d (MvpolyPolyAbsStruct α β (CardDegStruct σ κ))
    (β ⊕ Bool ⊕ (CardDegStruct σ κ) × (CardDegStruct σ κ)) n (d + 1) k' hn h_lt_hyp_1530).choose_spec.1
  set X : ℕ := d + Fintype.card (MvpolyPolyAbsStruct α β (CardDegStruct σ κ)) +
    Fintype.card (β ⊕ Bool ⊕ (CardDegStruct σ κ) × (CardDegStruct σ κ)) + n +
    (d + 1) + k' with hX
  set R : ℕ := 4 * g * (ArtinGaloisNs2926 + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * G X with hR
  have h_eq_hyp_8782 : R ≤ G' g := by
    have h0 : ∀ x, x ≤ g → x ≤ G^[0] g := fun x h => h
    have core_arithmetic_exists_lem_828 := h0 d (by omega)
    have core_arithmetic_le_lem_1142 := h0 n (by omega)
    have core_arithmetic_exists_lem_758 := h0 k (by omega)
    have ha0 := h0 a (by omega)
    have h_lt_hyp_2124 := h0 a' (by omega)
    have h_le_hyp_5262 := h0 κ (by omega)
    have h_step_hyp_4904 := h0 E (by omega)
    have hα0 := h0 (Fintype.card α) (by omega)
    have h_ne_zero_hyp_1696 := h0 (Fintype.card β) (by omega)
    have h_le_hyp_11494 := h0 (Fintype.card σ) (by omega)
    have h1 := core_arithmetic_le_lem_262 hG 1 g
    have h2 := core_arithmetic_le_lem_262 hG 2 g
    have h4 := core_arithmetic_le_lem_262 hG 4 g
    have h_dvd_hyp_98 := core_arithmetic_le_lem_262 hG 8 g
    have prop_fld_212 : m ≤ G^[3] g := h_step_hyp_34698.trans (artin_galois_le_of_nat_deg_lem hG (log_le_lem_14 hG h_le_hyp_5262 h1) h_le_hyp_11494)
    have h_le_hyp_10036 : ArtinGaloisNs2926 ≤ G^[5] g := abelian_heights_le_lem_2 hG (abelian_heights_le_lem_4 hG (log_le_lem_14 hG core_arithmetic_exists_lem_828 prop_fld_212) le_rfl)
    have h_le_hyp_13524 : N₂ ≤ G^[3] g := abelian_heights_le_lem_2 hG (log_le_lem_14 hG (h0 g le_rfl) h1)
    have h_le_hyp_11702 : c₀ ≤ G^[2] g :=
      h_le_hyp_8882.trans (abelian_heights_le_lem_2 hG (abelian_heights_le_lem_4 hG (log_le_lem_14 hG (h0 g le_rfl) (h0 g le_rfl))
        le_rfl |>.trans' (by omega)))
    have h_le_hyp_1280 : W₀ ≤ G^[7] g := log_le_lem_14 hG (log_le_lem_14 hG (tensor_liouville_le_lem_8 hG h_le_hyp_5262 core_arithmetic_exists_lem_758) h_le_hyp_10036) h2 |>.trans
      (combinatorics_graph_le_lem_1586 hG (by norm_num) g)
    have h_le_hyp_12314 : MatrixLinearNs1132 ≤ G^[4] g := (log_le_lem_14 hG (tensor_liouville_le_lem_8 hG (abelian_heights_le_lem_2 hG (h0 g le_rfl))
      (log_le_lem_14 hG core_arithmetic_exists_lem_758 h1)) (tensor_liouville_le_lem_8 hG h2 core_arithmetic_exists_lem_828)).trans (combinatorics_graph_le_lem_1586 hG (by norm_num) g)
    have h_le_hyp_1528 : T ≤ G^[9] g := (log_le_lem_14 hG (log_le_lem_14 hG (log_le_lem_14 hG core_arithmetic_exists_lem_758 (tensor_liouville_le_lem_8 hG ha0 core_arithmetic_exists_lem_758))
      (tensor_liouville_le_lem_8 hG (log_le_lem_14 hG (log_le_lem_14 hG core_arithmetic_exists_lem_828 h1) h_step_hyp_4904) h_le_hyp_12314)) (tensor_liouville_le_lem_8 hG h2 h_le_hyp_1280)).trans
      (combinatorics_graph_le_lem_1586 hG (by norm_num) g)
    have h_le_hyp_5386 : A ≤ G^[13] g := (log_le_lem_14 hG (log_le_lem_14 hG (log_le_lem_14 hG (tensor_liouville_le_lem_8 hG h_le_hyp_11702 h_le_hyp_1528) h1)
      (tensor_liouville_le_lem_8 hG h_lt_hyp_2124 h_le_hyp_1280)) (tensor_liouville_le_lem_8 hG (tensor_liouville_le_lem_8 hG core_arithmetic_exists_lem_828 h_lt_hyp_2124) h_le_hyp_1280)).trans
      (combinatorics_graph_le_lem_1586 hG (by norm_num) g)
    have h_le_hyp_14522 : 4 * W₀ * d * g + 1 ≤ G^[11] g := (log_le_lem_14 hG (tensor_liouville_le_lem_8 hG (tensor_liouville_le_lem_8 hG
      (tensor_liouville_le_lem_8 hG h4 h_le_hyp_1280) core_arithmetic_exists_lem_828) (h0 g le_rfl)) h1).trans (combinatorics_graph_le_lem_1586 hG (by norm_num) g)
    have h_le_hyp_496 : h_step_hyp_8606 ≤ G^[17] g := by
      have hle : h_step_hyp_8606 ≤ d * (4 * A * g * (4 * W₀ * d * g + 1) ^ d) := by
        refine (Finset.sum_le_card_nsmul (Finset.range d) Γ (4 * A * g * (4 * W₀ * d * g + 1) ^ d)
          fun j hj => ?_).trans_eq (by rw [Finset.card_range, smul_eq_mul])
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
          (Finset.mem_range.mp hj).le)
      exact hle.trans ((tensor_liouville_le_lem_8 hG core_arithmetic_exists_lem_828 (tensor_liouville_le_lem_8 hG (tensor_liouville_le_lem_8 hG (tensor_liouville_le_lem_8 hG h4 h_le_hyp_5386) (h0 g le_rfl))
        (artin_galois_le_of_nat_deg_lem hG h_le_hyp_14522 core_arithmetic_exists_lem_828))).trans (combinatorics_graph_le_lem_1586 hG (by norm_num) g))
    have h_le_hyp_6516 : k₀ ≤ G^[19] g := abelian_heights_le_lem_2 hG ((log_le_lem_14 hG (abelian_heights_le_lem_4 hG
      (log_le_lem_14 hG (h0 g le_rfl) (h0 g le_rfl)) (by norm_num : 1 ≤ 1) |>.trans' (by omega)) h_le_hyp_496).trans
      (combinatorics_graph_le_lem_1586 hG (by norm_num) g))
    have h_le_hyp_4564 : K₁ ≤ G^[12] g := (log_le_lem_14 hG core_arithmetic_exists_lem_758 (tensor_liouville_le_lem_8 hG core_arithmetic_exists_lem_828 (log_le_lem_14 hG (log_le_lem_14 hG (log_le_lem_14 hG
      (tensor_liouville_le_lem_8 hG h2 h_le_hyp_12314) h_le_hyp_1280) (tensor_liouville_le_lem_8 hG prop_fld_212 h_le_hyp_1280)) (core_arithmetic_le_lem_62 hG prop_fld_212)))).trans
      (combinatorics_graph_le_lem_1586 hG (by norm_num) g)
    have h_le_hyp_15408 : k' ≤ G^[25] g := (log_le_lem_14 hG (log_le_lem_14 hG (log_le_lem_14 hG (log_le_lem_14 hG (log_le_lem_14 hG
      (log_le_lem_14 hG h_le_hyp_6516 core_arithmetic_exists_lem_758) h2) h_le_hyp_1528) h_le_hyp_496) h_le_hyp_13524) h_le_hyp_4564).trans
      (combinatorics_graph_le_lem_1586 hG (by norm_num) g)
    have h_card_hyp_100 : Fintype.card (MvpolyPolyAbsStruct α β (CardDegStruct σ κ)) ≤ G^[8] g := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      exact (log_le_lem_14 hG (log_le_lem_14 hG hα0 h_ne_zero_hyp_1696) (log_le_lem_14 hG h4 (log_le_lem_14 hG prop_fld_212
        (tensor_liouville_le_lem_8 hG prop_fld_212 (tensor_liouville_le_lem_8 hG prop_fld_212 h2))))).trans (combinatorics_graph_le_lem_1586 hG (by norm_num) g)
    have h_step_hyp_8424 : Fintype.card (β ⊕ Bool ⊕ (CardDegStruct σ κ) ×
        (CardDegStruct σ κ)) ≤ G^[6] g := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
      exact (log_le_lem_14 hG h_ne_zero_hyp_1696 (log_le_lem_14 hG h2 (tensor_liouville_le_lem_8 hG prop_fld_212 prop_fld_212))).trans
        (combinatorics_graph_le_lem_1586 hG (by norm_num) g)
    have h_le_hyp_2262 : X ≤ G^[30] g := (log_le_lem_14 hG (log_le_lem_14 hG (log_le_lem_14 hG (log_le_lem_14 hG (log_le_lem_14 hG core_arithmetic_exists_lem_828
      h_card_hyp_100) h_step_hyp_8424) core_arithmetic_le_lem_1142) (log_le_lem_14 hG core_arithmetic_exists_lem_828 h1)) h_le_hyp_15408).trans (combinatorics_graph_le_lem_1586 hG (by norm_num) g)
    have hR : R ≤ G^[40] g := (log_le_lem_14 hG (log_le_lem_14 hG (tensor_liouville_le_lem_8 hG (tensor_liouville_le_lem_8 hG h4 (h0 g le_rfl))
      (log_le_lem_14 hG h_le_hyp_10036 h1)) (log_le_lem_14 hG (tensor_liouville_le_lem_8 hG (tensor_liouville_le_lem_8 hG h_dvd_hyp_98 h_step_hyp_4904) (artin_galois_le_of_nat_deg_lem hG core_arithmetic_exists_lem_828 h2)) h1))
      (tensor_liouville_le_lem_8 hG (log_le_lem_14 hG h_le_hyp_13524 h1) (abelian_heights_le_lem_2 hG h_le_hyp_2262))).trans
      (combinatorics_graph_le_lem_1586 hG (by norm_num) g)
    have hj := h_step_hyp_46212.2 g
    rw [Function.iterate_one] at hj
    exact hR.trans ((core_arithmetic_le_lem_3712 hG (by norm_num) g).trans hj)
  have h_lt_hyp_346 : (0 : ℝ) < R := by positivity
  have h_eq_hyp_1778 : (R : ℝ) = 4 * g * (ArtinGaloisNs2926 + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * G X := by
    rw [hR]
    push_cast
    ring
  have h_lt_hyp_2194 : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le h_eq_hyp_8320) (Nat.cast_nonneg _)
  set ρ : ℝ := 1 / R with hρ
  have h_lt_hyp_894 : 0 < ρ := by positivity
  have hR₁ : (0 : ℝ) ≤ 4 * g * (ArtinGaloisNs2926 + 1) := by positivity
  have hR₂ : (0 : ℝ) ≤ 8 * E * d ^ 2 := by positivity
  have h_le_hyp_12424 : (0 : ℝ) ≤ (N₂ + 1) * G X := by positivity
  have h_le_hyp_10326 : ρ ≤ 1 := by
    rw [hρ, div_le_one h_lt_hyp_346, h_eq_hyp_1778]
    linarith
  have h_step_hyp_53540 : (4 * g * (ArtinGaloisNs2926 + 1) : ℝ) ≤ R := by
    rw [h_eq_hyp_1778]
    linarith
  have h_step_hyp_47754 : ρ ≤ r / (4 * (ArtinGaloisNs2926 + 1)) := by
    rw [hρ, div_le_div_iff₀ h_lt_hyp_346 (by positivity), one_mul]
    have h1 : r * (4 * g * (ArtinGaloisNs2926 + 1)) ≤ r * R := mul_le_mul_of_nonneg_left h_step_hyp_53540 hr0.le
    have h2 := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 4 * (ArtinGaloisNs2926 + 1))
    linarith
  have h_step_hyp_31890 : ρ ≤ 1 / (8 * E * d ^ 2 + 1) := by
    rw [hρ]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [h_eq_hyp_1778]
    linarith
  have h_le_hyp_12874 : ρ ≤ ρ' / (N₂ + 1) := by
    rw [hρ, div_le_div_iff₀ h_lt_hyp_346 (by positivity), one_mul]
    have h1 : ((N₂ + 1) * G X : ℝ) ≤ R := by
      rw [h_eq_hyp_1778]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 h_lt_hyp_2194.le
    have h3 := mul_le_mul_of_nonneg_left h_eq_hyp_8320 (by positivity : (0 : ℝ) ≤ N₂ + 1)
    linarith
  refine ⟨ρ, ?_, witt_subspace_prop_of_mvpoly_poly_lem_124 finrank_lt_lem_48 hG wide algebra short bound den num e u hn hg1
    (by omega) (by omega) hden hnum hr0 hr1 (min_le_left _ _) h_le_hyp_9172 h_step_hyp_49882 h_mem_hyp_3346 hT hA h_step_hyp_60140 hK₁ le_rfl
    h_lt_hyp_1530 h_lt_hyp_894 h_le_hyp_10326 h_step_hyp_47754 h_step_hyp_31890 h_le_hyp_12874⟩
  rw [hρ, mul_one_div, le_div_iff₀ h_lt_hyp_346, one_mul]
  exact_mod_cast h_eq_hyp_8782

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52

module
public import Proofs.WittSubspace.PolynomialRingsNs52CoversWittTeichmullerDeriv

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville NumberField Module AbcStatement Height Arithmetic2.V.CoreArithmeticNs174
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)

variable {G : ℕ → ℕ}

private theorem combinatorics_graph_le_lem_1332 (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem combinatorics_graph_le_lem_1586 (hG : CoreArithmeticNs3170 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (Function.monotone_iterate_of_id_le (fun b => combinatorics_graph_le_lem_1332 hG b) hij b).trans (hG.1.iterate j hb)

private theorem abelian_heights_le_lem_4 (hG : CoreArithmeticNs3170 G) {i j b b' x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j)
    (hb : b ≤ b') : x ≤ G^[j] b' :=
  hx.trans (combinatorics_graph_le_lem_1586 hG hij hb)

private theorem witt_subspace_le_lem_748 (hG : CoreArithmeticNs3170 G) (i b : ℕ) : (G^[i] b + 2) ^ 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)

private theorem artin_galois_le_lem_3310 (hG : CoreArithmeticNs3170 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b := by
  have hx' := abelian_heights_le_lem_4 hG hx (le_max_left i j) le_rfl
  have hy' := abelian_heights_le_lem_4 hG hy (le_max_right i j) le_rfl
  have := witt_subspace_le_lem_748 hG (max i j) b
  nlinarith

private theorem artin_galois_le_lem_1806 (hG : CoreArithmeticNs3170 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b := by
  have hx' := abelian_heights_le_lem_4 hG hx (le_max_left i j) le_rfl
  have hy' := abelian_heights_le_lem_4 hG hy (le_max_right i j) le_rfl
  have := witt_subspace_le_lem_748 hG (max i j) b
  nlinarith [Nat.mul_le_mul hx' hy']

private theorem artin_galois_le_lem_438 (hG : CoreArithmeticNs3170 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem abelian_heights_le_lem_564 (hG : CoreArithmeticNs3170 G) (b : ℕ) : 3 ≤ G^[2] b := by
  have h4 : 4 ≤ G b :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact (by omega : 3 ≤ 4).trans (h4.trans (combinatorics_graph_le_lem_1332 hG _))

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {a b : ℕ} (h : a ≤ b) {P : MvPolynomial σ ℤ}
    (hP : Bounded2 a P) : Bounded2 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {σ : Type} {a b : ℕ} (h : a ≤ b)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : PolynomialRingsNs1488 a q) : PolynomialRingsNs1488 b q :=
  ⟨hq.1.trans h, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hq.2 k)⟩

private theorem witt_subspace_prop_lem_1018 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s a b : ℕ}
    (h : a ≤ b) {𝓜 : ArtinGaloisNs80 γ s Φ B} (hM : PolynomialRingsNs1628 a 𝓜) : PolynomialRingsNs1628 b 𝓜 :=
  ⟨hM.1.trans h, witt_subspace_prop_of_mvpoly_poly_lem_190 h hM.2.1, witt_subspace_prop_of_mvpoly_poly_lem_18 h hM.2.2.1,
    fun f => witt_subspace_prop_of_mvpoly_poly_lem_18 h (hM.2.2.2.1 f), fun β => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hM.2.2.2.2 β)⟩

private theorem abelian_heights_prop_lem_494 {Φ B : Type} {s l c W A b : ℕ} {κ : WittSubspaceNs76 Φ B s}
    (hκ : κ.MatrixLinearNs106 l c W A) (hA : A ≤ b) (hW : W + 1 ≤ b) : IsWittSubspaceLePred56 b κ := by
  refine ⟨fun i => (hκ.1 i).trans hA, ?_⟩
  obtain ⟨-, ⟨-, hε, hN⟩ | ⟨-, hε, hN⟩ | ⟨hε, hN⟩⟩ := hκ
  · omega
  · have := min_le_right (l + c + ∑ i, (κ.e i).natAbs) W
    omega
  · omega

theorem abelian_heights_eq_lem_1386 : IsWittSubspaceEqPred1428 := by
  intro h_step_hyp_13276 G G' hGG' h_eq_hyp_862 h_step_hyp_56570 γ Φ B _ _ _ s 𝓜 I g δ C hs h_step_hyp_908 h_step_hyp_51684 h_step_hyp_62824 h_le_hyp_2484 h_mem_hyp_1704
  have hG := hGG'.1
  obtain ⟨D, c₀, h_step_hyp_3686, h_step_hyp_46646⟩ := h_eq_hyp_862 γ Φ B s 𝓜 g hs h_step_hyp_62824
  obtain ⟨l, h_step_hyp_316⟩ : ∃ l, l = g * ((D + c₀ + s + 3) * Fintype.card Φ * g + 2) := ⟨_, rfl⟩
  obtain ⟨n, W, k, h_eq_hyp_7320, hn, h_step_hyp_5132⟩ := h_step_hyp_46646 l
  obtain ⟨g₁, h_step_hyp_25180⟩ : ∃ g₁, g₁ = g + G (g + l) := ⟨_, rfl⟩
  have h_step_hyp_6272 : PolynomialRingsNs1628 g₁ 𝓜 := witt_subspace_prop_lem_1018 (by omega) h_step_hyp_62824
  have h_le_hyp_14348 : C ≤ g₁ := h_mem_hyp_1704.trans (by rw [h_step_hyp_25180]; exact_mod_cast Nat.le_add_right g _)
  obtain ⟨e, he, h_step_hyp_29670⟩ := h_step_hyp_56570 γ Φ B s 𝓜 I n k g₁ C h_step_hyp_908 h_step_hyp_51684 h_step_hyp_6272 hn (by omega) h_le_hyp_14348
  have hsg : s ≤ G^[0] g := by have := h_step_hyp_62824.1; simp only [Function.iterate_zero_apply]; omega
  have h_step_hyp_30718 : Fintype.card Φ ≤ G^[0] g := by
    have := h_step_hyp_62824.1; simp only [Function.iterate_zero_apply]; omega
  have hgg : g ≤ G^[0] g := le_rfl
  have h_eq_hyp_986 : D ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have hcg : c₀ ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have hl : l ≤ G^[8] g := h_step_hyp_316 ▸ abelian_heights_le_lem_4 hG (artin_galois_le_lem_1806 hG hgg (artin_galois_le_lem_3310 hG
    (artin_galois_le_lem_1806 hG (artin_galois_le_lem_1806 hG (artin_galois_le_lem_3310 hG (artin_galois_le_lem_3310 hG
      (artin_galois_le_lem_3310 hG h_eq_hyp_986 hcg) hsg) (abelian_heights_le_lem_564 hG g)) h_step_hyp_30718) hgg)
    ((by omega : 2 ≤ 3).trans (abelian_heights_le_lem_564 hG g)))) (by norm_num) le_rfl
  have h_has_deriv_hyp_10 : G (g + l) ≤ G^[10] g :=
    abelian_heights_le_lem_4 hG (artin_galois_le_lem_438 hG (artin_galois_le_lem_3310 hG hgg hl)) (by norm_num) le_rfl
  have hg₁ : g₁ ≤ G^[11] g :=
    h_step_hyp_25180 ▸ abelian_heights_le_lem_4 hG (artin_galois_le_lem_3310 hG hgg h_has_deriv_hyp_10) (by norm_num) le_rfl
  refine ⟨e, he.trans ((abelian_heights_le_lem_4 hG (artin_galois_le_lem_438 hG hg₁) (by norm_num)
    le_rfl).trans (hGG'.2 g)), fun d g' r hgd hr => ?_⟩
  have hgg' : g ≤ g' := by omega
  have h_le_hyp_3794 : d ≤ G^[0] g' := by simp only [Function.iterate_zero_apply]; omega
  have h_le_hyp_5078 : g' ≤ G^[0] g' := le_rfl
  have h_ne_zero_hyp_436 : g ≤ G^[0] g' := hgg'
  have h3 := abelian_heights_le_lem_564 hG g'
  have hW' : W ≤ G^[10] g' :=
    abelian_heights_le_lem_4 hG (((by omega : W ≤ n + W + k).trans h_eq_hyp_7320).trans h_has_deriv_hyp_10) le_rfl hgg'
  have hk' : k ≤ G^[10] g' :=
    abelian_heights_le_lem_4 hG (((by omega : k ≤ n + W + k).trans h_eq_hyp_7320).trans h_has_deriv_hyp_10) le_rfl hgg'
  have hA' : W * d + 1 ≤ G^[12] g' := abelian_heights_le_lem_4 hG (artin_galois_le_lem_3310 hG
    (artin_galois_le_lem_1806 hG hW' h_le_hyp_3794) ((by omega : 1 ≤ 3).trans h3)) (by norm_num) le_rfl
  have hC' : 2 * g * d * g + 1 ≤ G^[6] g' := abelian_heights_le_lem_4 hG (artin_galois_le_lem_3310 hG
    (artin_galois_le_lem_1806 hG (artin_galois_le_lem_1806 hG (artin_galois_le_lem_1806 hG ((by omega : 2 ≤ 3).trans h3) h_ne_zero_hyp_436)
      h_le_hyp_3794) h_ne_zero_hyp_436) ((by omega : 1 ≤ 3).trans h3)) (by norm_num) le_rfl
  obtain ⟨g₂, h_step_hyp_10514⟩ :
      ∃ g₂, g₂ = g₁ + l + D + (k + (W * d + 1)) + d + (W + 1) + (2 * g * d * g + 1) + g' :=
    ⟨_, rfl⟩
  have hg₂ : g₂ ≤ G^[18] g' := h_step_hyp_10514 ▸ abelian_heights_le_lem_4 hG (artin_galois_le_lem_3310 hG (artin_galois_le_lem_3310 hG
    (artin_galois_le_lem_3310 hG (artin_galois_le_lem_3310 hG (artin_galois_le_lem_3310 hG (artin_galois_le_lem_3310 hG
      (artin_galois_le_lem_3310 hG (abelian_heights_le_lem_4 hG hg₁ le_rfl hgg') (abelian_heights_le_lem_4 hG hl le_rfl hgg'))
      (abelian_heights_le_lem_4 hG h_eq_hyp_986 le_rfl hgg')) (artin_galois_le_lem_3310 hG hk' hA')) h_le_hyp_3794)
      (artin_galois_le_lem_3310 hG hW' ((by omega : 1 ≤ 3).trans h3))) hC') h_le_hyp_5078) (by norm_num) le_rfl
  have h_le_hyp_10748 : G g₂ ≤ G' g' :=
    (abelian_heights_le_lem_4 hG (artin_galois_le_lem_438 hG hg₂) (by norm_num) le_rfl).trans (hGG'.2 g')
  have h_subset_hyp_140 : W * d + 1 ≤ G' g' :=
    (abelian_heights_le_lem_4 hG hA' (by norm_num) le_rfl).trans (hGG'.2 g')
  have hr0 : 0 < r := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.1 h)
    linarith
  have h_step_hyp_22746 : max C 0 ≤ g := max_le h_mem_hyp_1704 (Nat.cast_nonneg g)
  have hΦ : (Fintype.card Φ : ℝ) ≤ g := by exact_mod_cast h_step_hyp_62824.1.trans' (by omega)
  have hl' : ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2 ≤ l * δ := by
    have hX : ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 ≤
        ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g :=
      mul_le_mul_of_nonneg_left h_step_hyp_22746 (by positivity)
    have h_card_eq_hyp_40 : (l : ℝ) * δ = (((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2) * (g * δ) := by
      rw [h_step_hyp_316]; push_cast; ring
    rw [h_card_eq_hyp_40]
    exact (by linarith : _ ≤ ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2).trans
      (le_mul_of_one_le_right (by positivity) h_le_hyp_2484)
  have h_le_hyp_6648 : 2 * Fintype.card Φ * d * max C 0 + 1 ≤ ((2 * g * d * g + 1 : ℕ) : ℝ) := by
    push_cast
    have h1 : (Fintype.card Φ : ℝ) * max C 0 ≤ g * g :=
      mul_le_mul hΦ h_step_hyp_22746 (le_max_right C 0) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * d)
    linarith
  obtain ⟨ρ', h_le_hyp_10960, h_step_hyp_60498⟩ := h_step_hyp_29670 {κ | κ.MatrixLinearNs106 l c₀ W (W * d + 1)} l D (max k (W * d + 1)) d g₂
    (2 * Fintype.card Φ * d * max C 0 + 1) r (by omega)
    (h_le_hyp_6648.trans (by exact_mod_cast (by omega : 2 * g * d * g + 1 ≤ g₂)))
    (hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : g' ≤ g₂)) hr0.le))
    (fun κ hκ => abelian_heights_prop_lem_494 hκ (by omega) (by omega)) (h_step_hyp_5132 (W * d + 1) I h_step_hyp_908)
  have h_ne_zero_hyp_1938 : (0 : ℝ) < ((W * d + 1 : ℕ) : ℝ) := by positivity
  have h_ne_zero_hyp_712 : (0 : ℝ) ≤ G' g' := Nat.cast_nonneg _
  have h_lt_hyp_2194 : 0 < ρ' := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G g₂) : (0 : ℝ) ≤ G g₂) (not_lt.1 h)
    linarith
  refine ⟨min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)), ?_, ?_⟩
  · rw [mul_min_of_nonneg _ _ h_ne_zero_hyp_712]
    refine le_min ?_ ?_
    · exact h_le_hyp_10960.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_10748) h_lt_hyp_2194.le)
    · rw [mul_one_div, le_div_iff₀ h_ne_zero_hyp_1938, one_mul]
      exact_mod_cast h_subset_hyp_140
  intro F _ _ hd J c t ϑ v h_step_hyp_53560 h_step_hyp_34274 hc val_fld_2606 core_arithmetic_eq_lem_15176 h_discr_eq_hyp_4 hW h_step_hyp_4898 a b h_step_hyp_6654
  have h_step_hyp_20774 : IsUnit (abelianHeightsDef_36 c t 𝓜.dl) := isUnit_iff_ne_zero.2 h_discr_eq_hyp_4
  have hInv : ∀ g, v g * v (𝓜.inv g) = 1 := fun g =>
    (h_step_hyp_908 F c t ϑ v h_step_hyp_34274 h_step_hyp_20774 hW h_step_hyp_4898).2.1 g
  obtain ⟨u, a', b', hu, ha', hb', h_eq_hyp_2228⟩ :=
    h_step_hyp_13276 γ Φ B s 𝓜 l D c₀ W (W * d + 1) (Nat.succ_pos _) F v a b hInv
  rw [hd] at h_eq_hyp_2228
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    rw [hd] at this
    exact_mod_cast this
  have hm0 : 0 < min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) := lt_min h_lt_hyp_2194 (by positivity)
  have h_le_hyp_14552 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) ≤ 1 / ((W * d + 1 : ℕ) : ℝ) := min_le_right _ _
  have hA1 : 1 / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one h_ne_zero_hyp_1938]; exact_mod_cast Nat.succ_pos _
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have h_card_le_hyp_190 : 1 ≤ min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J := by linarith
  have matrix_eq_zero_lem_168 : 1 ≤ J := by
    by_contra h
    have := mul_lt_of_lt_one_right hm0 (not_le.mp h)
    linarith
  have h_le_hyp_1782 : ∀ f, logHeight₁ (v f) ≤ d * max C 0 * J := by
    intro f
    have h := core_arithmetic_eq_lem_15176 f
    simp only [AbcStatement.ht, hd] at h
    have core_arithmetic_exists_lem_828 : (0 : ℝ) < d := by linarith
    rw [div_le_iff₀ core_arithmetic_exists_lem_828] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0)
      (mul_nonneg (by linarith : (0 : ℝ) ≤ J) core_arithmetic_exists_lem_828.le)
    linarith
  have hH : ∑ f, logHeight₁ (v f) ≤ Fintype.card Φ * d * max C 0 * J := by
    calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * max C 0 * J :=
          Finset.sum_le_sum fun f _ => h_le_hyp_1782 f
      _ = Fintype.card Φ * d * max C 0 * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) := by positivity
  have polynomial_rings_eq_lem_774 : (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one h_ne_zero_hyp_1938]; push_cast; linarith
  have val_fld_5822 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) ≤
      3 * (Fintype.card Φ * d * max C 0 * J) := by
    have e1 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) =
        3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) := by ring
    rw [e1]
    calc 3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) ≤
        3 * (Fintype.card Φ * d * max C 0 * J) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) polynomial_rings_eq_lem_1442
      _ ≤ 3 * (Fintype.card Φ * d * max C 0 * J) := mul_le_of_le_one_right (by positivity) polynomial_rings_eq_lem_774
  have val_fld_6406 : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
    have h_nat_deg_eq_hyp : (0 : ℝ) ≤ W * d := by positivity
    have h1 : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤
        W * d * (min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J) := mul_le_mul_of_nonneg_left h_step_hyp_53560 h_nat_deg_eq_hyp
    have h2 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J ≤ 1 / ((W * d + 1 : ℕ) : ℝ) * J :=
      mul_le_mul_of_nonneg_right h_le_hyp_14552 (by linarith)
    have h3 : (W : ℝ) * d * (1 / ((W * d + 1 : ℕ) : ℝ) * J) =
        (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) * J := by ring
    have h4 := mul_le_mul_of_nonneg_left h2 h_nat_deg_eq_hyp
    have h5 := mul_le_of_le_one_left (by linarith : (0 : ℝ) ≤ J) polynomial_rings_eq_lem_774
    linarith
  have h_le_hyp_3272 : (0 : ℝ) ≤ d * J := by positivity
  have hS1 := mul_le_mul_of_nonneg_left h_step_hyp_6654 (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  have hS2 := mul_le_mul_of_nonneg_right hl' h_le_hyp_3272
  have val_fld_3972 := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (D : ℝ) + c₀ + s)
  refine h_step_hyp_60498 F hd J c t ϑ v u a' b' (h_step_hyp_53560.trans ?_) h_step_hyp_34274 (fun g => (hc g).trans ?_) val_fld_2606 core_arithmetic_eq_lem_15176 ?_
    h_discr_eq_hyp_4 hW h_step_hyp_4898 (fun w => ⟨(ha' w).1, (ha' w).2⟩) (fun w => ⟨(hb' w).1, (hb' w).2⟩) ?_
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · intro j
    refine (hu j).trans ?_
    linarith
  · have hsplit : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ) +
        (1 + Real.log |(discr F : ℝ)|)) =
        (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) +
        (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) := by ring
    rw [hsplit] at h_eq_hyp_2228
    have h_le_hyp_3798 : J ≤ d * J := le_mul_of_one_le_left (by linarith) core_arithmetic_eq_lem_3242
    linarith

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52

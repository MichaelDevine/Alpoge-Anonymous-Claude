module
public import Proofs.AbelianHeights.CombinatoricsGraphNs610DataMvpolyPolyNat

@[expose] public section

noncomputable section
namespace Corollaries.CombinatoricsGraphNs610
open NumberField Height Real Arithmetic2.V.EffectiveForm Arithmetic2.AbelianHeightsRootsNs Corollaries.Curves

private theorem log_height_log_le_of_inf_place_lem_2 {L : Type} [Field L] [NumberField L] (w : InfinitePlace L) (y : L) :
    |log (w y)| ≤ logHeight₁ y := by
  have key : ∀ u : L, log (w u) ≤ logHeight₁ u := by
    intro u
    rw [NumberField.logHeight₁_eq]
    have h₁ : log (w u) ≤ (w.mult : ℝ) * log⁺ (w u) := by
      have h₀ : log (w u) ≤ log⁺ (w u) := le_max_right _ _
      have hm : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
      nlinarith [posLog_nonneg (x := w u)]
    have h₂ : (w.mult : ℝ) * log⁺ (w u) ≤ ∑ v : InfinitePlace L, (v.mult : ℝ) * log⁺ (v u) :=
      Finset.single_le_sum (f := fun v : InfinitePlace L => (v.mult : ℝ) * log⁺ (v u))
        (fun v _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
    have h₃ : 0 ≤ ∑ᶠ v : FinitePlace L, log⁺ (v u) := finsum_nonneg fun _ => posLog_nonneg
    linarith
  rw [abs_le]
  refine ⟨?_, key y⟩
  have := key y⁻¹
  rw [map_inv₀, log_inv, logHeight₁_inv] at this
  linarith

private theorem abelian_heights_le_lem_6 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) (n : ℕ) :
    (n + 2) * (n + 2) * (2 * (n + 1)) * 10 ^ 4 * 9 ^ (n + G (4 * (n + 1) * (n + 4) ^ 3) + 1) *
      (G (4 * (n + 1) * (n + 4) ^ 3) + 1) ≤ G^[12] n := by
  have c : ∀ m ≤ 10 ^ 9, m ≤ G^[3] n := fun m hm => hm.trans (h.core_arithmetic_le_lem_134 n)
  have n₃ : n ≤ G^[3] n := h.core_arithmetic_le_lem_262 3 n
  have n₁ : n + 1 ≤ G^[4] n := h.log_le_lem_14 n₃ (c 1 (by norm_num))
  have n₂ : n + 2 ≤ G^[4] n := h.log_le_lem_14 n₃ (c 2 (by norm_num))
  have n₄ : n + 4 ≤ G^[4] n := h.log_le_lem_14 n₃ (c 4 (by norm_num))
  have p₃ : (n + 4) ^ 3 ≤ G^[5] n := h.artin_galois_le_of_nat_deg_lem n₄ (h.up (c 3 (by norm_num)) (by norm_num))
  have m₄ : 4 * (n + 1) ≤ G^[5] n := h.tensor_liouville_le_lem_8 (h.up (c 4 (by norm_num)) (by norm_num)) n₁
  have hg : 4 * (n + 1) * (n + 4) ^ 3 ≤ G^[6] n := h.tensor_liouville_le_lem_8 m₄ p₃
  have h_le_hyp_724 : G (4 * (n + 1) * (n + 4) ^ 3) ≤ G^[7] n := h.abelian_heights_le_lem_2 hg
  have hC : n + G (4 * (n + 1) * (n + 4) ^ 3) + 1 ≤ G^[9] n :=
    h.log_le_lem_14 (h.log_le_lem_14 (h.up n₃ (by norm_num)) h_le_hyp_724) (h.up (c 1 (by norm_num)) (by norm_num))
  have h₉ : 9 ^ (n + G (4 * (n + 1) * (n + 4) ^ 3) + 1) ≤ G^[10] n :=
    h.artin_galois_le_of_nat_deg_lem (h.up (c 9 (by norm_num)) (by norm_num)) hC
  have hM : G (4 * (n + 1) * (n + 4) ^ 3) + 1 ≤ G^[8] n := h.log_le_lem_14 h_le_hyp_724 (h.up (c 1 (by norm_num)) (by norm_num))
  have a₁ : (n + 2) * (n + 2) ≤ G^[5] n := h.tensor_liouville_le_lem_8 n₂ n₂
  have a₂ : (n + 2) * (n + 2) * (2 * (n + 1)) ≤ G^[6] n :=
    h.tensor_liouville_le_lem_8 a₁ (h.tensor_liouville_le_lem_8 (h.up (c 2 (by norm_num)) (by norm_num)) n₁)
  have a₃ : (n + 2) * (n + 2) * (2 * (n + 1)) * 10 ^ 4 ≤ G^[7] n :=
    h.tensor_liouville_le_lem_8 a₂ (h.up (c (10 ^ 4) (by norm_num)) (by norm_num))
  have a₄ := h.tensor_liouville_le_lem_8 (h.up a₃ (by norm_num : 7 ≤ 10)) h₉
  exact h.tensor_liouville_le_lem_8 (h.up a₄ le_rfl) (h.up hM (by norm_num : 8 ≤ 11))


theorem witt_subspace_prop_lem_102 (cells : ConvexMeasureNs20) (G G' : ℕ → ℕ) (hG : Lift G G') (h_step_hyp_51072 : DiscrFinrankLogStruct6 G)
    (cell : WittSubspaceNs98 G) : IsLogHeightCardNeZeroPred G' := by
  intro k n J L _ _ ρ z X hk hL matrix_eq_zero_lem_168 hρ h_le_hyp_4602 hzJ hX
  classical
  have hK := (abelian_heights_le_lem_6 hG.1 n).trans ((hG.1.core_arithmetic_le_lem_2330 (by norm_num : 12 ≤ 99) le_rfl).trans (hG.2 n))
  set g : ℕ := 4 * (n + 1) * (n + 4) ^ 3 with hg
  set C : ℕ := n + G g + 1 with hC
  set θ : ℝ := exp (-(C + J / (4 * (n + 1)))) with hθ
  set R : ℝ := (n + 2) * J with hR
  set E : ℝ := exp (J / (2 * (n + 1))) with hE
  have h_lt_hyp_1696 : 0 < θ := exp_pos _
  have h_step_hyp_34214 : θ ≤ 1 := exp_le_one_iff.mpr (by
    have : 0 ≤ J / (4 * (n + 1)) := by positivity
    have : (0 : ℝ) ≤ C := Nat.cast_nonneg _
    linarith)
  have h_log_hyp_344 : log θ = -(C + J / (4 * (n + 1))) := log_exp _
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace L))
  choose sum_ne_zero_of_abs_lem h_step_hyp_47996 using fun x : L => Finite.exists_min fun a => w (x - InjMvpolyPolyStruct ρ a)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ a, logHeight₁ (InjMvpolyPolyStruct ρ a) ≤ J := by
    intro a
    cases a using Fin.cases with
    | zero => simp only [InjMvpolyPolyStruct, Fin.cons_zero, logHeight₁_zero]; linarith
    | succ j => simpa only [InjMvpolyPolyStruct, Fin.cons_succ] using h_le_hyp_4602 j
  have h_step_hyp_26934 : ∀ a, (({x ∈ X | sum_ne_zero_of_abs_lem x = a}.card : ℕ) : ℝ) ≤ 10 ^ 4 * R / θ ^ 2 * ((G g + 1 : ℕ) : ℝ) := by
    intro a
    refine cells L _ (fun x => w.embedding (x - InjMvpolyPolyStruct ρ a)) R θ (G g + 1) ?_ h_lt_hyp_1696 h_step_hyp_34214 ?_ ?_
    · have : (1 : ℝ) ≤ n + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact one_le_mul_of_one_le_of_one_le this matrix_eq_zero_lem_168
    · intro x hx
      obtain ⟨h_step_hyp_58126, -⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxr, hxJ, -⟩ := hX x h_step_hyp_58126
      have coeff_ne_zero_of_val_lem : x - InjMvpolyPolyStruct ρ a ≠ 0 := Finset.prod_ne_zero_iff.mp hxr a (Finset.mem_univ a)
      refine ⟨(map_ne_zero _).mpr coeff_ne_zero_of_val_lem, ?_⟩
      rw [InfinitePlace.norm_embedding_eq]
      have h₁ := log_height_log_le_of_inf_place_lem_2 w (x - InjMvpolyPolyStruct ρ a)
      have h₂ := logHeight₁_sub_le x (InjMvpolyPolyStruct ρ a)
      have h₃ : (totalWeight L : ℝ) ≤ n := by rw [totalWeight_eq_finrank]; exact_mod_cast hL.1
      have h₄ : log 2 ≤ J := by linarith [log_two_lt_d9]
      have h₅ : (totalWeight L : ℝ) * log 2 ≤ n * J :=
        mul_le_mul h₃ h₄ (log_nonneg (by norm_num)) (Nat.cast_nonneg _)
      linarith [witt_subspace_prop_of_mvpoly_poly_lem_138 a]
    · intro T' hT' polynomial_rings_eq_lem_148
      by_contra hlt'
      have hlt := not_le.mp hlt'
      obtain ⟨x₀, hx₀⟩ : T'.Nonempty := Finset.card_pos.mp (by omega)
      have h_mem_hyp_328 : x₀ ∈ X := (Finset.mem_filter.mp (hT' hx₀)).1
      obtain ⟨h_lt_hyp_848, h_step_hyp_15518, -⟩ := hX x₀ h_mem_hyp_328
      have hcard : G g < (T'.erase x₀).card := by rw [Finset.card_erase_of_mem hx₀]; omega
      obtain ⟨x, hx, hxc⟩ := cell k n g J θ L ρ z w x₀ (T'.erase x₀) hk hL (by
        rw [hg]; nlinarith [Nat.zero_le n]) matrix_eq_zero_lem_168 h_lt_hyp_1696 h_step_hyp_34214 hρ h_le_hyp_4602 hzJ h_step_hyp_15518 h_lt_hyp_848 (by
          intro x hx
          obtain ⟨hxx₀, h_step_hyp_16180⟩ := Finset.mem_erase.mp hx
          obtain ⟨h_step_hyp_58126, hxa⟩ := Finset.mem_filter.mp (hT' h_step_hyp_16180)
          obtain ⟨hxr, hxJ, -⟩ := hX x h_step_hyp_58126
          refine ⟨hxr, hxx₀, hxJ, fun b => ?_⟩
          have h₁ := polynomial_rings_eq_lem_148 x h_step_hyp_16180 x₀ hx₀
          rw [← map_sub, show x - InjMvpolyPolyStruct ρ a - (x₀ - InjMvpolyPolyStruct ρ a) = x - x₀ by ring,
            InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq] at h₁
          have h₂ := h_step_hyp_47996 x b
          rw [hxa] at h₂
          exact h₁.trans (mul_le_mul_of_nonneg_left h₂ h_lt_hyp_1696.le)) hcard
      have h_step_hyp_58126 : x ∈ X := (Finset.mem_filter.mp (hT' (Finset.mem_of_mem_erase hx))).1
      have hxS := (hX x h_step_hyp_58126).2.2 x₀ h_mem_hyp_328
      have h_step_hyp_36114 : ((n + 4) ^ 3 * J / g : ℝ) = J / (4 * (n + 1)) := by
        rw [hg]; push_cast; field_simp
      rw [h_log_hyp_344, h_step_hyp_36114, hC] at hxc
      push_cast at hxc
      linarith
  have hB : 0 ≤ 10 ^ 4 * R / θ ^ 2 * ((G g + 1 : ℕ) : ℝ) := by
    have : 0 ≤ R := by rw [hR]; positivity
    positivity
  have hsum : (X.card : ℝ) ≤ (n + 2) * (10 ^ 4 * R / θ ^ 2 * ((G g + 1 : ℕ) : ℝ)) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := sum_ne_zero_of_abs_lem) (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Nat.cast_sum]
    refine (Finset.sum_le_sum fun a _ => h_step_hyp_26934 a).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (by push_cast at hB; exact hB)
    have : (k : ℝ) ≤ n := by exact_mod_cast hk
    linarith
  have val_fld_1674 : E * E = exp (J / (n + 1)) := by
    rw [hE, ← exp_add]
    congr 1
    field_simp
    ring
  have h_le_hyp_14504 : J ≤ 2 * (n + 1) * E := by
    have h₁ := add_one_le_exp (J / (2 * (n + 1)))
    rw [← hE] at h₁
    have h₂ : J / (2 * (n + 1)) ≤ E := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at h₂
  have h₉ : exp (2 * C) ≤ 9 ^ C := by
    rw [show (2 : ℝ) * C = C * 2 by ring, exp_nat_mul]
    have : exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      nlinarith [exp_one_lt_d9, exp_pos 1]
    exact pow_le_pow_left₀ (exp_pos 2).le this C
  have h_step_hyp_8320 : θ ^ 2 * (exp (2 * C) * E) = 1 := by
    rw [hθ, hE, sq, ← exp_add, ← exp_add, ← exp_add, exp_eq_one_iff]
    field_simp
    ring
  have log_height_le_lem_26 : 10 ^ 4 * R / θ ^ 2 = 10 ^ 4 * R * (exp (2 * C) * E) := by
    rw [div_eq_iff (by positivity)]
    linear_combination (-(10 ^ 4 * R)) * h_step_hyp_8320
  have h_step_hyp_4904 : 0 ≤ E := (exp_pos _).le
  calc (X.card : ℝ) ≤ (n + 2) * (10 ^ 4 * R / θ ^ 2 * ((G g + 1 : ℕ) : ℝ)) := hsum
    _ = (n + 2) * (10 ^ 4 * ((n + 2) * J) * (exp (2 * C) * E) * ((G g + 1 : ℕ) : ℝ)) := by rw [log_height_le_lem_26, hR]
    _ ≤ (n + 2) * (10 ^ 4 * ((n + 2) * (2 * (n + 1) * E)) * (9 ^ C * E) * ((G g + 1 : ℕ) : ℝ)) := by gcongr
    _ = (((n + 2) * (n + 2) * (2 * (n + 1)) * 10 ^ 4 * 9 ^ C * (G g + 1) : ℕ) : ℝ) * (E * E) := by
      push_cast
      ring
    _ ≤ G' n * exp (J / (n + 1)) := by
      rw [val_fld_1674]
      gcongr

end Corollaries.CombinatoricsGraphNs610

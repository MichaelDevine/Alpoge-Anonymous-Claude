import Proofs.CombinatoricsGraph.LevelSevenIdealSumIdeal

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070
open Classical Arithmetic2.ArtinGaloisNs304 Equiv

namespace CombinatoricsGraphNs864

def combinatoricsGraphDef_464 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (u : Fin 4 → F) : Γ :=
  max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k))

theorem combinatorics_graph_eq_lem_4110 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun j => w ((u ∘ σ) j)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem combinatorics_graph_eq_lem_924 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : artinGaloisDef_26 D x⁻¹ = -artinGaloisDef_26 D x := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_inv, smul_eq_mul]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · field_simp

theorem combinatorics_graph_eq_lem_702 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold pp
  have e : u j / u i = (u i / u j)⁻¹ := (inv_div _ _).symm
  have e2 : u j * u i * (-artinGaloisDef_26 D (u i / u j)) ^ 7 = -(u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7) := by ring
  rw [e, combinatorics_graph_eq_lem_924, e2, Valuation.map_neg]

theorem combinatorics_graph_eq_lem_1762 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [combinatorics_graph_eq_lem_4110]
  rfl

theorem combinatorics_graph_eq_lem_6128 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    tensor_liouville_eq_lem D w (u ∘ σ) = tensor_liouville_eq_lem D w u := by
  unfold tensor_liouville_eq_lem
  simp only [combinatorics_graph_eq_lem_1762]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem combinatorics_graph_eq_lem_982 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (a b x y : Fin 4)
    (h : a = x ∧ b = y ∨ a = y ∧ b = x) : pp D w u a b = pp D w u x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact combinatorics_graph_eq_lem_702 D w u _ _

theorem combinatorics_graph_eq_lem_3226 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 3) (a b c d : Fin 4)
    (hT : ∀ j, Equiv.swap (1 : Fin 4) i.succ j = ![a, b, c, d] j) :
    polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i u) = max (pp D w u a b) (pp D w u c d) := by
  unfold polynomial_rings_eq_lem_2
  rw [show coreArithmeticDef_2112 i u = u ∘ (Equiv.swap (1 : Fin 4) i.succ : Equiv.Perm (Fin 4)) from rfl,
    combinatorics_graph_eq_lem_1762, combinatorics_graph_eq_lem_1762, hT, hT, hT, hT]
  rfl

theorem combinatorics_graph_eq_zero_lem_544 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (((a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) ∧ (c = 2 ∧ d = 3 ∨ c = 3 ∧ d = 2)) ∨
      ((a = 2 ∧ b = 3 ∨ a = 3 ∧ b = 2) ∧ (c = 0 ∧ d = 1 ∨ c = 1 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0) ∧ (c = 1 ∧ d = 3 ∨ c = 3 ∧ d = 1)) ∨
      ((a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1) ∧ (c = 0 ∧ d = 2 ∨ c = 2 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 3 ∨ a = 3 ∧ b = 0) ∧ (c = 2 ∧ d = 1 ∨ c = 1 ∧ d = 2)) ∨
      ((a = 2 ∧ b = 1 ∨ a = 1 ∧ b = 2) ∧ (c = 0 ∧ d = 3 ∨ c = 3 ∧ d = 0))) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

theorem combinatorics_graph_not_lem_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (IsConvexMeasureExistsPred82 : ¬ IsCombinatoricsGraphExistsPred20 D w u) (σ : Equiv.Perm (Fin 4)) :
    ¬ MatrixLinearExpansionNs D w (u ∘ σ) := by
  intro hN
  apply IsConvexMeasureExistsPred82
  have hlt : polynomial_rings_eq_lem_2 D w (u ∘ σ) < tensor_liouville_eq_lem D w u := by
    have := hN.1
    rwa [combinatorics_graph_eq_lem_6128] at this
  unfold polynomial_rings_eq_lem_2 at hlt
  simp only [combinatorics_graph_eq_lem_1762] at hlt
  have h := combinatorics_graph_eq_zero_lem_544 (σ 0) (σ 1) (σ 2) (σ 3) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  all_goals
    rw [combinatorics_graph_eq_lem_982 D w u _ _ _ _ h1, combinatorics_graph_eq_lem_982 D w u _ _ _ _ h2] at hlt
  · refine ⟨0, ?_⟩
    rw [combinatorics_graph_eq_lem_3226 D w u 0 0 1 2 3 (fun j => by fin_cases j <;> simp)]
    exact hlt
  · refine ⟨0, ?_⟩
    rw [combinatorics_graph_eq_lem_3226 D w u 0 0 1 2 3 (fun j => by fin_cases j <;> simp),
      max_comm]
    exact hlt
  · refine ⟨1, ?_⟩
    rw [combinatorics_graph_eq_lem_3226 D w u 1 0 2 1 3 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def])]
    exact hlt
  · refine ⟨1, ?_⟩
    rw [combinatorics_graph_eq_lem_3226 D w u 1 0 2 1 3 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def]),
      max_comm]
    exact hlt
  · refine ⟨2, ?_⟩
    rw [combinatorics_graph_eq_lem_3226 D w u 2 0 3 2 1 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def])]
    exact hlt
  · refine ⟨2, ?_⟩
    rw [combinatorics_graph_eq_lem_3226 D w u 2 0 3 2 1 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def]),
      max_comm]
    exact hlt

theorem combinatorics_graph_prop_lem_1200 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (σ : Equiv.Perm (Fin 4)) :
    Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ σ) where
  eq := by
    have h := hu.eq
    rw [← Equiv.sum_comp σ u] at h
    exact h
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_iff_lem_58 {a b : Γ} : a ^ 7 ≤ b ^ 7 ↔ a ≤ b :=
  pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)

theorem prod_iff_lem_10 {a b : Γ} : a ^ 7 < b ^ 7 ↔ a < b :=
  pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)

theorem prod_eq_lem_420 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) (E : F) :
    nu_2 w (u ∘ σ) E = w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ^ 7 := by
  unfold nu_2
  rw [show (∏ i, (u ∘ σ) i) = ∏ i, u i from Equiv.prod_comp σ u]
  rfl

theorem combinatorics_graph_eq_lem_846 {F : Type} [Field F] (w : Valuation F Γ) (P x y : F) :
    w (P * x ^ 7 / y) = w P / w y * w x ^ 7 := by
  rw [map_div₀, map_mul, map_pow, mul_div_right_comm]

theorem prod_ne_zero_lem_42 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (hF : CombinatoricsGraphStruct30 w δ q) (h_le_hyp_1094 : IsPrimeSpectrumIdealNormIdealExistsPred34) (h_step_hyp_3070 : IsMatrixLinearEqPred)
    (IsConvexMeasureExistsPred82 : ¬ IsCombinatoricsGraphExistsPred20 D w u) :
    combinatoricsGraphDef_464 D w δ u ≠ 0 ∧ ∀ (σ : Equiv.Perm (Fin 4)) (E : F), IsCombinatoricsGraphLtPred2 D w δ q (u ∘ σ) E →
      w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ≤ combinatoricsGraphDef_464 D w δ u ^ 2 ∧
      (IsIdealSumIdealFrequentlyPred D w δ q u (σ 0) → w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) = combinatoricsGraphDef_464 D w δ u ^ 2) ∧
      (¬ IsIdealSumIdealFrequentlyPred D w δ q u (σ 0) → w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) < combinatoricsGraphDef_464 D w δ u ^ 2) := by
  have hS : ∀ σ : Equiv.Perm (Fin 4), Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ σ) := combinatorics_graph_prop_lem_1200 D u hu
  have h_eq_hyp_256 := h_step_hyp_3070 K F D u hu w δ q h2 hA hF
  have h_eq_hyp_1778 : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u = combinatoricsGraphDef_464 D w δ u ^ 14 := by
    unfold Arithmetic2.LevelSeven.PolynomialRingsNs1248
    simp only [IsConvexMeasureExistsPred82, ↓reduceDIte]
    rfl
  have h_step_hyp_27294 : combinatoricsGraphDef_464 D w δ u ^ 14 = (combinatoricsGraphDef_464 D w δ u ^ 2) ^ 7 := by rw [← pow_mul]
  have hM : combinatoricsGraphDef_464 D w δ u ≠ 0 := by
    intro h
    apply h_eq_hyp_256.1
    rw [h_eq_hyp_1778, h]
    exact zero_pow (by norm_num)
  have hM2 : combinatoricsGraphDef_464 D w δ u ^ 2 ≠ 0 := pow_ne_zero _ hM
  have hR : ∀ τ : Equiv.Perm (Fin 4), Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ (u ∘ τ) = (combinatoricsGraphDef_464 D w δ u ^ 2) ^ 7 := by
    intro τ
    rw [h_eq_hyp_256.2.1 τ, h_eq_hyp_1778, h_step_hyp_27294]
  have hle : ∀ (σ : Equiv.Perm (Fin 4)) (E : F), IsCombinatoricsGraphLtPred2 D w δ q (u ∘ σ) E →
      w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ≤ combinatoricsGraphDef_464 D w δ u ^ 2 := by
    intro σ E hE
    have h := ((h_le_hyp_1094 K F D (u ∘ σ) (hS σ) w δ q h2 hA hF).2 E hE).1
    rw [prod_eq_lem_420, hR] at h
    exact combinatorics_graph_iff_lem_58.1 h
  refine ⟨hM, fun σ E hE => ⟨hle σ E hE, fun hr => ?_, fun hr => ?_⟩⟩
  · obtain ⟨τ, E', hτ, h_exp_le_hyp_114, h_eq_hyp_2426⟩ := hr
    have hT' : w ((∏ i, u i) ^ 2 * E' ^ 7 / u (τ 0)) = combinatoricsGraphDef_464 D w δ u ^ 2 := by
      rw [prod_eq_lem_420, h_eq_hyp_1778, h_step_hyp_27294] at h_eq_hyp_2426
      exact le_antisymm (combinatorics_graph_iff_lem_58.1 h_eq_hyp_2426.le) (combinatorics_graph_iff_lem_58.1 h_eq_hyp_2426.ge)
    have h_lt_hyp_894 : (τ⁻¹ * σ : Equiv.Perm (Fin 4)) 0 = 0 := by
      simp [Equiv.Perm.mul_apply, ← hτ]
    have hcomp : (u ∘ τ) ∘ (τ⁻¹ * σ : Equiv.Perm (Fin 4)) = u ∘ σ := by
      funext x
      simp
    have val_fld_1674 : IsCombinatoricsGraphLtPred2 D w δ q ((u ∘ τ) ∘ (τ⁻¹ * σ : Equiv.Perm (Fin 4))) E := hcomp ▸ hE
    have hd := ((h_le_hyp_1094 K F D (u ∘ τ) (hS τ) w δ q h2 hA hF).2 E' h_exp_le_hyp_114).2 _ E h_lt_hyp_894 val_fld_1674
    rw [prod_eq_lem_420, hR, show w 2 ^ 49 = (w 2 ^ 7) ^ 7 by rw [← pow_mul], ← mul_pow] at hd
    have hd' := combinatorics_graph_iff_lem_58.1 hd
    rw [hτ] at hT' hd'
    set C := w ((∏ i, u i) ^ 2) / w (u (σ 0)) with hC
    rw [combinatorics_graph_eq_lem_846] at hT' hd' ⊢
    have h_eq_hyp_3496 : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    have hlt : C * w (E' - E) ^ 7 < C * w E' ^ 7 := by
      rw [hT']
      refine lt_of_le_of_lt hd' (mul_lt_of_lt_one_left ?_ h_eq_hyp_3496)
      exact lt_of_le_of_ne zero_le (Ne.symm hM2)
    have hlt' : w (E' - E) < w E' := by
      refine prod_iff_lem_10.1 (lt_of_not_ge fun IsSumExistsPred28 => ?_)
      exact absurd (mul_le_mul_right IsSumExistsPred28 C) (not_le.2 hlt)
    have hw : w E = w E' := by
      have := Valuation.map_sub_eq_of_lt_left w hlt'
      rwa [sub_sub_cancel] at this
    rw [hw, hT']
  · refine lt_of_le_of_ne (hle σ E hE) fun h => hr ⟨σ, E, rfl, hE, ?_⟩
    rw [prod_eq_lem_420, h, h_eq_hyp_1778, h_step_hyp_27294]

theorem combinatorics_graph_eq_lem_3216 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) : artinGaloisDef_26 D (g * h) = artinGaloisDef_26 D g + artinGaloisDef_26 D h := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_lt_lem_146 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (i j : Fin 4) (hij : i ≠ j)
    (hi : w (u i) < norm_le_lem w u) (hj : w (u j) < norm_le_lem w u) : pp D w u i j < tensor_liouville_eq_lem D w u := by
  classical
  have coeff_ne_zero_of_val_lem : ∀ m, u m ≠ 0 := hu.ne
  have val_fld_4070 : norm_le_lem w u ≠ 0 := by
    intro h0
    have := hi
    rw [h0] at this
    exact (not_lt_of_ge zero_le) this
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun m => w (u m)
  have h_le_hyp_13218 : w (u k) = norm_le_lem w u := hk.symm
  have hom : artinGaloisDef_26 D (u i / u j) = artinGaloisDef_26 D (u i / u k) - artinGaloisDef_26 D (u j / u k) := by
    have hq : u i / u k = (u i / u j) * (u j / u k) := by
      field_simp [coeff_ne_zero_of_val_lem i, coeff_ne_zero_of_val_lem j, coeff_ne_zero_of_val_lem k]
    have := combinatorics_graph_eq_lem_3216 D (u i / u j) (u j / u k) (div_ne_zero (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j))
      (div_ne_zero (coeff_ne_zero_of_val_lem j) (coeff_ne_zero_of_val_lem k))
    rw [← hq] at this
    rw [this]
    ring
  have hle : ∀ c : Fin 4 × Fin 4, pp D w u c.1 c.2 ≤ tensor_liouville_eq_lem D w u := fun c =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ c)
  have hN2 : (0 : Γ) < norm_le_lem w u ^ 2 := lt_of_le_of_ne zero_le (pow_ne_zero 2 val_fld_4070).symm
  rcases eq_or_ne (w (artinGaloisDef_26 D (u i / u j))) 0 with h0 | h0
  ·
    have h_eq_hyp_2822 : pp D w u i j = 0 := by
      unfold pp
      rw [map_mul, map_pow, h0, zero_pow (by norm_num), mul_zero, zero_div]
    rw [h_eq_hyp_2822]
    obtain ⟨a, b, hab⟩ := hu.core_arithmetic_exists_lem_1016
    have hpab : pp D w u a b ≠ 0 := by
      unfold pp
      refine div_ne_zero ?_ (pow_ne_zero 2 val_fld_4070)
      rw [map_ne_zero]
      refine mul_ne_zero (mul_ne_zero (coeff_ne_zero_of_val_lem a) (coeff_ne_zero_of_val_lem b)) (pow_ne_zero 7 ?_)
      unfold artinGaloisDef_26
      exact div_ne_zero hab (div_ne_zero (coeff_ne_zero_of_val_lem a) (coeff_ne_zero_of_val_lem b))
    exact lt_of_lt_of_le (lt_of_le_of_ne zero_le hpab.symm) (hle (a, b))
  · have h_val_hyp_170 : w (artinGaloisDef_26 D (u i / u j)) ≤ max (w (artinGaloisDef_26 D (u i / u k))) (w (artinGaloisDef_26 D (u j / u k))) := by
      rw [hom]; exact Valuation.map_sub _ _ _
    have key : ∀ a b : Fin 4, w (u b) < norm_le_lem w u →
        w (artinGaloisDef_26 D (u i / u j)) ≤ w (artinGaloisDef_26 D (u a / u k)) →
        w (u a) * w (u b) = w (u i) * w (u j) → pp D w u i j < pp D w u a k := by
      intro a b hb hx hab
      unfold pp
      rw [div_lt_div_iff_of_pos_right hN2, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
        ← hab, h_le_hyp_13218]
      have hx0 : (0 : Γ) < w (artinGaloisDef_26 D (u i / u j)) ^ 7 :=
        lt_of_le_of_ne zero_le (pow_ne_zero 7 h0).symm
      have h_eq_hyp_9676 : w (artinGaloisDef_26 D (u i / u j)) ^ 7 ≤ w (artinGaloisDef_26 D (u a / u k)) ^ 7 :=
        pow_le_pow_left₀ zero_le hx 7
      have ha0 : (0 : Γ) < w (u a) := lt_of_le_of_ne zero_le ((map_ne_zero w).2 (coeff_ne_zero_of_val_lem a)).symm
      calc w (u a) * w (u b) * w (artinGaloisDef_26 D (u i / u j)) ^ 7
          < w (u a) * norm_le_lem w u * w (artinGaloisDef_26 D (u i / u j)) ^ 7 :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hb ha0) hx0
        _ ≤ w (u a) * norm_le_lem w u * w (artinGaloisDef_26 D (u a / u k)) ^ 7 := mul_le_mul_of_nonneg_left h_eq_hyp_9676 zero_le
    rcases le_total (w (artinGaloisDef_26 D (u j / u k))) (w (artinGaloisDef_26 D (u i / u k))) with hxy | hxy
    · have hx : w (artinGaloisDef_26 D (u i / u j)) ≤ w (artinGaloisDef_26 D (u i / u k)) := by
        simpa [max_eq_left hxy] using h_val_hyp_170
      exact lt_of_lt_of_le (key i j hj hx rfl) (hle (i, k))
    · have hx : w (artinGaloisDef_26 D (u i / u j)) ≤ w (artinGaloisDef_26 D (u j / u k)) := by
        simpa [max_eq_right hxy] using h_val_hyp_170
      exact lt_of_lt_of_le (key j i hi hx (mul_comm _ _)) (hle (j, k))

theorem prod_eq_lem_512 {F : Type} [Field F] (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    ∏ i, u i = u (σ 0) * u (σ 1) * u (σ 2) * u (σ 3) := by
  rw [← Equiv.prod_comp σ u, Fin.prod_univ_four]

theorem combinatorics_graph_prop_of_prod_lem_16 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (σ : Equiv.Perm (Fin 4))
    (h0 : w (u (σ 0)) < norm_le_lem w u) (h2 : w (u (σ 2)) = norm_le_lem w u) (h3 : w (u (σ 3)) = norm_le_lem w u)
    (hE : w ((∏ i, u i) ^ 2 * ((u ∘ σ) 0 * complexAnalyticDef_2 D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      artinGaloisDef_26 D ((u ∘ σ) 1 / (u ∘ σ) 3) * artinGaloisDef_1432 D (u ∘ σ) / (u ∘ σ) 2) ^ 7 / u (σ 0)) = M ^ 2)
    (h_exp_le_hyp_114 : w ((∏ i, u i) ^ 2 * (complexAnalyticDef_2 D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / u (σ 2)) ^ 7 / u (σ 2)) ≤
      M ^ 2) :
    pp D w u (σ 0) (σ 1) = M ∧ w ((∏ i, u i) * artinGaloisDef_1432 D (u ∘ σ) ^ 7) / norm_le_lem w u ^ 4 = M := by
  have hP := prod_eq_lem_512 u σ
  have hle : ∀ i, w (u i) ≤ norm_le_lem w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hg : artinGaloisDef_1432 D (u ∘ σ) = artinGaloisDef_26 D (u (σ 0) / u (σ 1)) + artinGaloisDef_26 D (u (σ 2) / u (σ 3)) := rfl
  generalize hH : complexAnalyticDef_2 D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) = H at hE h_exp_le_hyp_114
  simp only [Function.comp_apply] at hE
  rw [hg] at hE ⊢
  have hk := hu (σ 0); have hs := hu (σ 1); have hr := hu (σ 2); have ht := hu (σ 3)
  have hN : norm_le_lem w u ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).2 hr
  have hN' : (0 : Γ) < norm_le_lem w u := zero_lt_iff.2 hN
  have hM' : (0 : Γ) < M := zero_lt_iff.2 hM
  set P := ∏ i, u i with h_step_hyp_50862
  set o := artinGaloisDef_26 D (u (σ 1) / u (σ 3)) with ho
  set matrix_linear_le_lem_2040 := artinGaloisDef_26 D (u (σ 0) / u (σ 1)) with h_le_hyp_1830
  set polynomial_rings_le_lem_1078 := artinGaloisDef_26 D (u (σ 2) / u (σ 3)) with h_step_hyp_43854
  set N := norm_le_lem w u with h_step_hyp_57466
  set C : F := P ^ 2 / (u (σ 0) * u (σ 2)) with hC
  have val_fld_5594 : w C ≠ 0 := by
    rw [Valuation.ne_zero_iff, hC, hP]
    exact div_ne_zero (pow_ne_zero _ (by simp [hk, hs, hr, ht])) (mul_ne_zero hk hr)
  set X : F := u (σ 2) * (u (σ 0) * H / u (σ 2) ^ 2 + o * (matrix_linear_le_lem_2040 + polynomial_rings_le_lem_1078) / u (σ 2)) with hX
  set Y : F := u (σ 0) * (H / u (σ 2)) with hY
  set Z : F := o * (matrix_linear_le_lem_2040 + polynomial_rings_le_lem_1078) with IsConvexMeasureExistsPred82
  have h_step_hyp_21006 : X - Y = Z := by
    rw [hX, hY, IsConvexMeasureExistsPred82]; field_simp; ring
  have zmodDef_180 : C * X ^ 7 =
      P ^ 2 * (u (σ 0) * H / u (σ 2) ^ 2 + o * (matrix_linear_le_lem_2040 + polynomial_rings_le_lem_1078) / u (σ 2)) ^ 7 / u (σ 0) *
        u (σ 2) ^ 6 := by
    rw [hC, hX]; field_simp; ring
  have zmodDef_270 : C * Y ^ 7 = P ^ 2 * (H / u (σ 2)) ^ 7 / u (σ 2) * u (σ 0) ^ 6 := by
    rw [hC, hY]; field_simp
  have eZ : C * Z ^ 7 = (u (σ 1) * u (σ 3) * o ^ 7) * (P * (matrix_linear_le_lem_2040 + polynomial_rings_le_lem_1078) ^ 7) := by
    rw [hC, IsConvexMeasureExistsPred82, hP]; field_simp
  have h_eq_hyp_9278 : w (C * X ^ 7) = M ^ 2 * N ^ 6 := by
    rw [zmodDef_180, map_mul, hE, map_pow, h2]
  have h_step_hyp_28614 : w (C * Y ^ 7) < M ^ 2 * N ^ 6 := by
    rw [zmodDef_270, map_mul, map_pow]
    calc _ ≤ M ^ 2 * w (u (σ 0)) ^ 6 := mul_le_mul_of_nonneg_right h_exp_le_hyp_114 zero_le
      _ < M ^ 2 * N ^ 6 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h0 zero_le (by norm_num))
          (pow_pos hM' _)
  have hYX : w Y < w X := by
    have h := h_step_hyp_28614
    rw [← h_eq_hyp_9278, map_mul, map_mul, map_pow, map_pow] at h
    exact lt_of_pow_lt_pow_left₀ 7 zero_le (lt_of_mul_lt_mul_left h zero_le)
  have IsClosedAbsExistsPred2 : w (u (σ 1) * u (σ 3) * o ^ 7) * w (P * (matrix_linear_le_lem_2040 + polynomial_rings_le_lem_1078) ^ 7) = M ^ 2 * N ^ 6 := by
    rw [← map_mul, ← eZ, ← h_step_hyp_21006, map_mul, map_pow, Valuation.map_sub_eq_of_lt_left w hYX, ← map_pow,
      ← map_mul, h_eq_hyp_9278]
  have h_le_hyp_4510 : pp D w u (σ 1) (σ 3) * (w (P * (matrix_linear_le_lem_2040 + polynomial_rings_le_lem_1078) ^ 7) / N ^ 4) = M ^ 2 := by
    unfold pp
    rw [div_mul_div_comm, IsClosedAbsExistsPred2, ← pow_add, mul_div_assoc, div_self (pow_ne_zero _ hN), mul_one]
  have h_step_hyp_13306 : M ≤ w (P * (matrix_linear_le_lem_2040 + polynomial_rings_le_lem_1078) ^ 7) / N ^ 4 := by
    refine le_of_mul_le_mul_left ?_ hM'
    calc M * M = M ^ 2 := (sq M).symm
      _ = _ := h_le_hyp_4510.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hpp _ _) zero_le
  have hN2 : (0 : Γ) < N ^ 2 := pow_pos hN' _
  have val_fld_5996 : (0 : Γ) < N ^ 4 := pow_pos hN' _
  have h_le_hyp_5664 : N ^ 4 = N ^ 2 * N ^ 2 := by rw [← pow_add]
  have e1 : w (P * matrix_linear_le_lem_2040 ^ 7) / N ^ 4 = pp D w u (σ 0) (σ 1) := by
    unfold pp
    rw [← h_step_hyp_57466, hP, show u (σ 0) * u (σ 1) * u (σ 2) * u (σ 3) * matrix_linear_le_lem_2040 ^ 7 =
      u (σ 0) * u (σ 1) * matrix_linear_le_lem_2040 ^ 7 * (u (σ 2) * u (σ 3)) by ring, map_mul, map_mul w (u (σ 2)),
      h2, h3,
      ← sq, h_le_hyp_5664, mul_div_mul_right _ _ (pow_ne_zero 2 hN)]
  have e2 : w (P * polynomial_rings_le_lem_1078 ^ 7) / N ^ 4 =
      pp D w u (σ 2) (σ 3) * (w (u (σ 0)) * w (u (σ 1)) / N ^ 2) := by
    unfold pp
    rw [← h_step_hyp_57466, div_mul_div_comm, ← h_le_hyp_5664, ← map_mul, ← map_mul, hP]
    congr 2
    ring
  have hx : w (u (σ 0)) * w (u (σ 1)) / N ^ 2 < 1 := by
    rw [div_lt_one₀ hN2]
    calc _ ≤ w (u (σ 0)) * N := mul_le_mul_of_nonneg_left (hle _) zero_le
      _ < N * N := mul_lt_mul_of_pos_right h0 hN'
      _ = N ^ 2 := (sq N).symm
  have hlt : w (P * polynomial_rings_le_lem_1078 ^ 7) / N ^ 4 < M := by
    rw [e2]
    calc _ ≤ M * (w (u (σ 0)) * w (u (σ 1)) / N ^ 2) := mul_le_mul_of_nonneg_right (hpp _ _) zero_le
      _ < M := mul_lt_of_lt_one_right hM' hx
  have hsum := w.map_add matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078
  rcases le_total (w polynomial_rings_le_lem_1078) (w matrix_linear_le_lem_2040) with h | h
  · rw [max_eq_left h] at hsum
    have h_val_hyp_138 : w (P * (matrix_linear_le_lem_2040 + polynomial_rings_le_lem_1078) ^ 7) / N ^ 4 ≤ pp D w u (σ 0) (σ 1) := by
      rw [← e1, div_le_div_iff_of_pos_right val_fld_5996, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hsum 7) zero_le
    exact ⟨le_antisymm (hpp _ _) (h_step_hyp_13306.trans h_val_hyp_138), le_antisymm (h_val_hyp_138.trans (hpp _ _)) h_step_hyp_13306⟩
  · rw [max_eq_right h] at hsum
    have h_sum_hyp_116 : w (P * (matrix_linear_le_lem_2040 + polynomial_rings_le_lem_1078) ^ 7) / N ^ 4 ≤ w (P * polynomial_rings_le_lem_1078 ^ 7) / N ^ 4 := by
      rw [div_le_div_iff_of_pos_right val_fld_5996, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hsum 7) zero_le
    exact absurd (h_step_hyp_13306.trans_lt (h_sum_hyp_116.trans_lt hlt)) (lt_irrefl _)

theorem combinatorics_graph_le_lem_936 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul]
  have hgh : w g * w h ≠ 0 := mul_ne_zero ((map_ne_zero w).2 hg) ((map_ne_zero w).2 hh)
  calc w (δ (g * h) - g * δ h - h * δ g) / (w g * w h)
      ≤ w 2 * (w g * w h) / (w g * w h) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_left (hA.mul g h) _
    _ = w 2 := by rw [mul_div_assoc, div_self hgh, mul_one]

theorem combinatorics_graph_le_lem_1374 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have := hA.mul 1 1
  simp only [mul_one, one_mul, map_one] at this
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at this

theorem combinatorics_graph_le_lem_2086 {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0) (e : F)
    (he : w e ≤ w 2) : w (e / 2) ≤ 1 := by
  rw [map_div₀, div_eq_mul_inv]
  calc w e * (w 2)⁻¹ ≤ w 2 * (w 2)⁻¹ := mul_le_mul_left he _
    _ = 1 := mul_inv_cancel₀ ((map_ne_zero w).2 h2)

theorem combinatorics_graph_le_lem_2666 {F : Type} [Field F] (w : Valuation F Γ) (a b : F) (ha : w a ≤ 1) :
    w (a * b) ≤ w b := by
  rw [map_mul]
  calc w a * w b ≤ 1 * w b := mul_le_mul_left ha _
    _ = w b := one_mul _

theorem combinatorics_graph_le_lem_2864 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (x y : F) (hx : x ≠ 0)
    (hy : y ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (1 / y) (x / y)) ≤ max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D (x / y))) (w (artinGaloisDef_26 D y))) := by
  by_cases h_eq_hyp_3140 : (2 : F) = 0
  · have : combinatoricsGraphDef_306 D δ (1 / y) (x / y) = 0 := by simp [combinatoricsGraphDef_306, h_eq_hyp_3140]
    rw [this, map_zero]
    exact zero_le
  have h_eq_hyp_8248 := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h_eq_hyp_8248
  have h_step_hyp_52604 := D.leibniz (1 / y) y
  rw [one_div_mul_cancel hy, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h_step_hyp_52604
  have h_eq_hyp_1258 : D (x / y) = (D x - x / y * D y) / y := by
    rw [eq_div_iff hy]
    linear_combination -h_eq_hyp_8248
  have h_step_hyp_34684 : D (1 / y) = -(1 / y * D y) / y := by
    rw [eq_div_iff hy]
    linear_combination -h_step_hyp_52604
  set e2 := δ (1 / y) / (1 / y) + δ y / y with matrix_linear_eq_lem_6442
  set matrix_linear_eq_lem_9940 := δ (x / y) / (x / y) - δ x / x + δ y / y with h_eq_hyp_1590
  have coreArithmeticDef_2274 : combinatoricsGraphDef_306 D δ (1 / y) (x / y) =
      combinatoricsGraphDef_306 D δ x y + e2 / 2 * artinGaloisDef_26 D (x / y) + matrix_linear_eq_lem_9940 / 2 * artinGaloisDef_26 D y := by
    simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, matrix_linear_eq_lem_6442, h_eq_hyp_1590]
    rw [h_eq_hyp_1258, h_step_hyp_34684]
    field_simp
    ring
  have polynomial_rings_eq_lem_4406 : w e2 ≤ w 2 := by
    have h1 := combinatorics_graph_le_lem_936 w δ hA (1 / y) y (one_div_ne_zero hy) hy
    rw [one_div_mul_cancel hy, div_one] at h1
    have e : e2 = δ 1 - (δ 1 - δ (1 / y) / (1 / y) - δ y / y) := by rw [matrix_linear_eq_lem_6442]; ring
    rw [e]
    exact Valuation.map_sub_le w (combinatorics_graph_le_lem_1374 w δ hA) h1
  have polynomial_rings_eq_lem_3516 : w matrix_linear_eq_lem_9940 ≤ w 2 := by
    have h1 := combinatorics_graph_le_lem_936 w δ hA (x / y) y (div_ne_zero hx hy) hy
    rw [div_mul_cancel₀ x hy] at h1
    have e : matrix_linear_eq_lem_9940 = -(δ x / x - δ (x / y) / (x / y) - δ y / y) := by rw [h_eq_hyp_1590]; ring
    rw [e, Valuation.map_neg]
    exact h1
  rw [coreArithmeticDef_2274]
  refine Valuation.map_add_le w (Valuation.map_add_le w (le_max_left _ _) ?_) ?_
  · exact (combinatorics_graph_le_lem_2666 w _ _ (combinatorics_graph_le_lem_2086 w h_eq_hyp_3140 e2 polynomial_rings_eq_lem_4406)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (combinatorics_graph_le_lem_2666 w _ _ (combinatorics_graph_le_lem_2086 w h_eq_hyp_3140 matrix_linear_eq_lem_9940 polynomial_rings_eq_lem_3516)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

theorem combinatorics_graph_le_lem_978 (c X A B E M : Γ) (hX : X ≤ max A (max B E)) (hA : c * A ^ 7 ≤ M)
    (hB : c * B ^ 7 ≤ M) (hE : c * E ^ 7 ≤ M) : c * X ^ 7 ≤ M := by
  refine le_trans (mul_le_mul_right (pow_le_pow_left' hX 7) c) ?_
  rcases max_choice A (max B E) with h | h <;> rw [h]
  · exact hA
  · rcases max_choice B E with h' | h' <;> rw [h']
    · exact hB
    · exact hE

theorem combinatorics_graph_eq_lem_1700 (a X N : Γ) (hN : N ≠ 0) (k m : ℕ) (hm : m = k + 1) :
    a * N ^ k * X / N ^ m = a / N * X := by
  subst hm
  rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  rw [show a * N ^ k * X * ((N ^ k)⁻¹ * N⁻¹) = N ^ k * (N ^ k)⁻¹ * (a * N⁻¹ * X) by ac_rfl,
    mul_inv_cancel₀ (pow_ne_zero _ hN), one_mul]

theorem combinatorics_graph_eq_lem_4300 (a X N : Γ) (hN : N ≠ 0) : a * N * X / N ^ 2 = a / N * X := by
  have h := combinatorics_graph_eq_lem_1700 a X N hN 1 2 rfl
  rwa [pow_one] at h

theorem combinatorics_graph_eq_lem_6228 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (g h : F) : w (combinatoricsGraphDef_306 D δ g h) = w (combinatoricsGraphDef_306 D δ h g) := by
  have e : combinatoricsGraphDef_306 D δ g h = - combinatoricsGraphDef_306 D δ h g := by unfold combinatoricsGraphDef_306 symbol; ring
  rw [e, Valuation.map_neg]

theorem combinatorics_graph_le_lem_2164 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (h2 : w 2 < 1)
    (hA : ConvexMeasureNs14 2 w δ) (M : Γ) (hpp : ∀ i j, pp D w u i j ≤ M)
    (hjk : ∀ k, det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k) ≤ M) (i j l : Fin 4) (hij : i ≠ j) (artin_galois_eq_lem_4524 : i ≠ l)
    (hjl : j ≠ l) (hN : ∀ m, m ≠ i → w (u m) = norm_le_lem w u) :
    w (u i) / norm_le_lem w u * w (combinatoricsGraphDef_306 D δ (u l / u j) (u i / u j)) ^ 7 ≤ M := by
  have val_fld_4070 : norm_le_lem w u ≠ 0 := by
    rw [← hN j (Ne.symm hij)]
    exact (Valuation.ne_zero_iff w).2 (hu j)
  have hle : w (u i) ≤ norm_le_lem w u := Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)
  have hc : w (u i) / norm_le_lem w u ≤ 1 := by
    rw [div_eq_mul_inv]
    calc w (u i) * (norm_le_lem w u)⁻¹ ≤ norm_le_lem w u * (norm_le_lem w u)⁻¹ := mul_le_mul_left hle _
      _ = 1 := mul_inv_cancel₀ val_fld_4070
  have mvpoly_poly_tot_deg_le_lem_206 : w (∏ k, u k) = w (u i) * norm_le_lem w u ^ 3 := by
    have e : ∏ k ∈ Finset.univ.erase i, w (u k) = ∏ _k ∈ Finset.univ.erase i, norm_le_lem w u :=
      Finset.prod_congr rfl fun k hk => hN k (Finset.ne_of_mem_erase hk)
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), e, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have h_step_hyp_11146 : ∀ p q, p ≠ q → w (u i) / norm_le_lem w u * w (artinGaloisDef_26 D (u p / u q)) ^ 7 ≤ M := by
    intro p q hpq
    have h := hpp p q
    unfold pp at h
    rw [map_mul, map_mul, map_pow] at h
    by_cases hp : p = i
    · rw [hp] at h ⊢
      rw [hN q (fun hq => hpq (hp.trans hq.symm)), combinatorics_graph_eq_lem_4300 _ _ _ val_fld_4070] at h
      exact h
    · rw [hN p hp] at h
      by_cases hq : q = i
      · rw [hq] at h ⊢
        rw [mul_comm (norm_le_lem w u) (w (u i)), combinatorics_graph_eq_lem_4300 _ _ _ val_fld_4070] at h
        exact h
      · rw [hN q hq, ← pow_two (norm_le_lem w u), mul_div_right_comm, div_self (pow_ne_zero 2 val_fld_4070),
          one_mul] at h
        exact le_trans (mul_le_of_le_one_left' hc) h
  have base : ∀ m a b d : Fin 4, Equiv.swap 0 m 1 = a → Equiv.swap 0 m 2 = b →
      Equiv.swap 0 m 3 = d → w (u i) / norm_le_lem w u * w (combinatoricsGraphDef_306 D δ (u a / u d) (u b / u d)) ^ 7 ≤ M := by
    intro m a b d ha hb hd
    have h := hjk m
    unfold det_deriv_eq_lem_6 at h
    rw [combinatorics_graph_eq_lem_4110] at h
    simp only [Function.comp_apply] at h
    rw [Equiv.prod_comp (Equiv.swap 0 m) u, map_mul, map_pow, mvpoly_poly_tot_deg_le_lem_206,
      combinatorics_graph_eq_lem_1700 _ _ _ val_fld_4070 3 4 rfl, ha, hb, hd] at h
    exact h
  have matrix_linear_eq_lem_2540 : ∀ a b d : Fin 4, w (u i) / norm_le_lem w u * w (combinatoricsGraphDef_306 D δ (u a / u d) (u b / u d)) ^ 7 ≤ M →
      w (u i) / norm_le_lem w u * w (combinatoricsGraphDef_306 D δ (u b / u d) (u a / u d)) ^ 7 ≤ M := by
    intro a b d h
    rwa [combinatorics_graph_eq_lem_6228]
  have IsAbsExistsPred256 : ∀ a b d : Fin 4, a ≠ b → b ≠ d →
      w (u i) / norm_le_lem w u * w (combinatoricsGraphDef_306 D δ (u a / u d) (u b / u d)) ^ 7 ≤ M →
      w (u i) / norm_le_lem w u * w (combinatoricsGraphDef_306 D δ (u d / u b) (u a / u b)) ^ 7 ≤ M := by
    intro a b d hab supp_coeff_le_of_mvpoly_poly_lem_80 h
    have e := combinatorics_graph_le_lem_2864 D w δ h2 hA (u a / u d) (u b / u d) (div_ne_zero (hu a) (hu d))
      (div_ne_zero (hu b) (hu d))
    rw [one_div_div, div_div_div_cancel_right₀ (hu d)] at e
    exact combinatorics_graph_le_lem_978 _ _ _ _ _ _ e h (h_step_hyp_11146 a b hab) (h_step_hyp_11146 b d supp_coeff_le_of_mvpoly_poly_lem_80)
  clear hpp hjk mvpoly_poly_tot_deg_le_lem_206 hc hle
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first
      | exact absurd rfl hij
      | exact absurd rfl artin_galois_eq_lem_4524
      | exact absurd rfl hjl
      | exact base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact matrix_linear_eq_lem_2540 _ _ _ <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact IsAbsExistsPred256 _ _ _ (by decide) (by decide) <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact IsAbsExistsPred256 _ _ _ (by decide) (by decide) <| IsAbsExistsPred256 _ _ _ (by decide) (by decide) <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact matrix_linear_eq_lem_2540 _ _ _ <| IsAbsExistsPred256 _ _ _ (by decide) (by decide) <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact IsAbsExistsPred256 _ _ _ (by decide) (by decide) <| matrix_linear_eq_lem_2540 _ _ _ <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact matrix_linear_eq_lem_2540 _ _ _ <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact IsAbsExistsPred256 _ _ _ (by decide) (by decide) <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact IsAbsExistsPred256 _ _ _ (by decide) (by decide) <| IsAbsExistsPred256 _ _ _ (by decide) (by decide) <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact matrix_linear_eq_lem_2540 _ _ _ <| IsAbsExistsPred256 _ _ _ (by decide) (by decide) <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact IsAbsExistsPred256 _ _ _ (by decide) (by decide) <| matrix_linear_eq_lem_2540 _ _ _ <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact matrix_linear_eq_lem_2540 _ _ _ <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact IsAbsExistsPred256 _ _ _ (by decide) (by decide) <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact IsAbsExistsPred256 _ _ _ (by decide) (by decide) <| IsAbsExistsPred256 _ _ _ (by decide) (by decide) <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact matrix_linear_eq_lem_2540 _ _ _ <| IsAbsExistsPred256 _ _ _ (by decide) (by decide) <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact IsAbsExistsPred256 _ _ _ (by decide) (by decide) <| matrix_linear_eq_lem_2540 _ _ _ <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact matrix_linear_eq_lem_2540 _ _ _ <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact IsAbsExistsPred256 _ _ _ (by decide) (by decide) <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact IsAbsExistsPred256 _ _ _ (by decide) (by decide) <| IsAbsExistsPred256 _ _ _ (by decide) (by decide) <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact matrix_linear_eq_lem_2540 _ _ _ <| IsAbsExistsPred256 _ _ _ (by decide) (by decide) <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact IsAbsExistsPred256 _ _ _ (by decide) (by decide) <| matrix_linear_eq_lem_2540 _ _ _ <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)

theorem combinatorics_graph_prop_lem_1582 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (σ : Equiv.Perm (Fin 4)) : CoreArithmeticOneNs D (u ∘ σ) where
  eq := by
    show ∑ i, u (σ i) = 0
    rw [Equiv.sum_comp σ u]
    exact hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_le_lem_44 {c B a b : Γ} (ha : c * a ^ 7 ≤ B) (hb : c * b ^ 7 ≤ B) :
    c * max a b ^ 7 ≤ B := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem combinatorics_graph_prop_lem_1574 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (hF : CombinatoricsGraphStruct30 w δ q) (h_step_hyp_25218 : SchemesCurvesNs38) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (hjk : ∀ k, det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k) ≤ M)
    (hu1 : w (u 1) = norm_le_lem w u) (hu2 : w (u 2) = norm_le_lem w u) (hu3 : w (u 3) = norm_le_lem w u)
    (val_fld_6406 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, u i) ^ 2 * (complexAnalyticDef_2 D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2)
    (val_fld_5644 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 3 →
      w ((∏ i, u i) ^ 2 * (complexAnalyticDef_2 D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2) :
    pp D w u 0 1 * (w ((∏ i, u i) * artinGaloisDef_1432 D u ^ 7) / norm_le_lem w u ^ 4) < M ^ 2 := by
  have coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0 := hu.ne
  have hw0 : ∀ x : F, x ≠ 0 → 0 < w x := fun x hx =>
    zero_lt_iff.mpr fun h => hx ((Valuation.zero_iff w).mp h)
  have h_le_hyp_1950 : 0 < norm_le_lem w u := hu1 ▸ hw0 _ (coeff_ne_zero_of_val_lem 1)
  have h_lt_hyp_2154 : 0 < M := zero_lt_iff.mpr hM
  have ha0 : w (u 0) ≤ norm_le_lem w u := by
    unfold norm_le_lem
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  have h_step_hyp_28792 : ∀ m, m ≠ (0 : Fin 4) → w (u m) = norm_le_lem w u := by
    intro m hm
    fin_cases m
    · exact absurd rfl hm
    · exact hu1
    · exact hu2
    · exact hu3
  have h_step_hyp_38906 : ∀ l : Fin 4, l ≠ 0 → l ≠ 1 →
      w (u 0) * w (combinatoricsGraphDef_306 D δ (u l / u 1) (u 0 / u 1)) ^ 7 ≤ M * norm_le_lem w u := by
    intro l h_ne_zero_hyp_608 val_fld_1682
    have h := combinatorics_graph_le_lem_2164 D w δ u coeff_ne_zero_of_val_lem h2 hA M hpp hjk 0 1 l (by decide) (Ne.symm h_ne_zero_hyp_608)
      (Ne.symm val_fld_1682) h_step_hyp_28792
    rwa [div_mul_eq_mul_div, div_le_iff₀ h_le_hyp_1950] at h
  have hom : ∀ l : Fin 4, l ≠ 0 → l ≠ 1 →
      w (u 0) * w (artinGaloisDef_26 D (u l / u 1)) ^ 7 ≤ M * norm_le_lem w u := by
    intro l h_ne_zero_hyp_608 val_fld_1682
    have h := hpp l 1
    unfold pp at h
    rw [div_le_iff₀ (pow_pos h_le_hyp_1950 2), map_mul, map_mul, map_pow, h_step_hyp_28792 l h_ne_zero_hyp_608, hu1] at h
    refine (mul_le_mul_iff_of_pos_right h_le_hyp_1950).mp ?_
    calc w (u 0) * w (artinGaloisDef_26 D (u l / u 1)) ^ 7 * norm_le_lem w u
        ≤ norm_le_lem w u * w (artinGaloisDef_26 D (u l / u 1)) ^ 7 * norm_le_lem w u := by
          gcongr
      _ = norm_le_lem w u * norm_le_lem w u * w (artinGaloisDef_26 D (u l / u 1)) ^ 7 := by rw [mul_right_comm]
      _ ≤ M * norm_le_lem w u ^ 2 := h
      _ = M * norm_le_lem w u * norm_le_lem w u := by rw [pow_two, mul_assoc]
  have h_step_hyp_6402 : w (u 0) * w (artinGaloisDef_26 D (u 0 / u 1)) ^ 7 ≤ M * norm_le_lem w u := by
    have h := hpp 0 1
    unfold pp at h
    rw [div_le_iff₀ (pow_pos h_le_hyp_1950 2), map_mul, map_mul, map_pow, hu1] at h
    refine (mul_le_mul_iff_of_pos_right h_le_hyp_1950).mp ?_
    calc w (u 0) * w (artinGaloisDef_26 D (u 0 / u 1)) ^ 7 * norm_le_lem w u
        = w (u 0) * norm_le_lem w u * w (artinGaloisDef_26 D (u 0 / u 1)) ^ 7 := by rw [mul_right_comm]
      _ ≤ M * norm_le_lem w u ^ 2 := h
      _ = M * norm_le_lem w u * norm_le_lem w u := by rw [pow_two, mul_assoc]
  set m : Γ := max (max (size D w δ (u 3 / u 1) (u 0 / u 1)) (size D w δ (u 2 / u 1) (u 0 / u 1)))
    (w (artinGaloisDef_26 D (u 0 / u 1))) with hm
  have hmM : w (u 0) * m ^ 7 ≤ M * norm_le_lem w u := by
    refine combinatorics_graph_le_lem_44 (combinatorics_graph_le_lem_44 ?_ ?_) h_step_hyp_6402
    · exact combinatorics_graph_le_lem_44 (h_step_hyp_38906 3 (by decide) (by decide))
        (combinatorics_graph_le_lem_44 (hom 3 (by decide) (by decide)) h_step_hyp_6402)
    · exact combinatorics_graph_le_lem_44 (h_step_hyp_38906 2 (by decide) (by decide))
        (combinatorics_graph_le_lem_44 (hom 2 (by decide) (by decide)) h_step_hyp_6402)
  set σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3 with hσ
  have s0 : σ 0 = 2 := by rw [hσ]; decide
  have s1 : σ 1 = 3 := by rw [hσ]; decide
  have s2 : σ 2 = 0 := by rw [hσ]; decide
  have witt_subspace_eq_lem_2272 : σ 3 = 1 := by rw [hσ]; decide
  have h_eq_hyp_9190 : (σ * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) 0 = 3 := by rw [hσ]; decide
  have v0 : (u ∘ σ) 0 = u 2 := by simp only [Function.comp_apply, s0]
  have v1 : (u ∘ σ) 1 = u 3 := by simp only [Function.comp_apply, s1]
  have v2 : (u ∘ σ) 2 = u 0 := by simp only [Function.comp_apply, s2]
  have v3 : (u ∘ σ) 3 = u 1 := by simp only [Function.comp_apply, witt_subspace_eq_lem_2272]
  have hK := (h_step_hyp_25218 K F D (u ∘ σ) (combinatorics_graph_prop_lem_1582 D u hu σ) w δ q h2 hA hF
    (by rw [combinatorics_graph_eq_lem_4110, v3]; exact hu1)).2
  simp only [artinGaloisDef_1432, v0, v1, v2, v3] at hK
  set A := complexAnalyticDef_2 D δ q (u ∘ σ) with h_step_hyp_60346
  set B := complexAnalyticDef_2 D δ q ((u ∘ σ) ∘ Equiv.swap 0 1) with h_step_hyp_21066
  have h_step_hyp_55402 := val_fld_6406 σ s0
  rw [s0] at h_step_hyp_55402
  have h_step_hyp_38248 := val_fld_5644 (σ * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) h_eq_hyp_9190
  have hc : u ∘ ⇑(σ * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) = (u ∘ σ) ∘ Equiv.swap 0 1 := rfl
  rw [hc, h_eq_hyp_9190] at h_step_hyp_38248
  set K0 := u 3 ^ 2 * A + u 2 ^ 2 * B -
    u 2 * u 3 * artinGaloisDef_26 D (u 0 / u 1) * (artinGaloisDef_26 D (u 2 / u 3) + artinGaloisDef_26 D (u 0 / u 1)) with hK0
  have hS : w K0 ≤ w 2 * (norm_le_lem w u * m) ^ 2 := by
    refine hK.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le ?_ 2))
    rw [hu3, hu2, map_mul, hu1]
    refine max_le (max_le ?_ ?_) ?_ <;> refine mul_le_mul' le_rfl ?_ <;> rw [hm]
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_right _ _
  set T := artinGaloisDef_26 D (u 0 / u 1) * artinGaloisDef_1432 D u with hT
  have h_step_hyp_45116 : T = u 3 * (A / u 2) + u 2 * (B / u 3) - K0 / (u 2 * u 3) := by
    rw [hT, hK0, artinGaloisDef_1432]
    field_simp [coeff_ne_zero_of_val_lem 2, coeff_ne_zero_of_val_lem 3]
    ring
  have h_le_hyp_6890 : w T ≤
      max (max (w (u 3 * (A / u 2))) (w (u 2 * (B / u 3)))) (w (K0 / (u 2 * u 3))) := by
    rw [h_step_hyp_45116]
    exact (w.map_sub _ _).trans (max_le_max (w.map_add _ _) le_rfl)
  set C := u 0 ^ 2 * u 1 ^ 2 * u 2 * u 3 with hC
  unfold pp
  rw [div_mul_div_comm, div_lt_iff₀ (mul_pos (pow_pos h_le_hyp_1950 2) (pow_pos h_le_hyp_1950 4)), ← map_mul]
  have IsConvexMeasureExistsPred82 : u 0 * u 1 * artinGaloisDef_26 D (u 0 / u 1) ^ 7 * ((∏ i, u i) * artinGaloisDef_1432 D u ^ 7) = C * T ^ 7 := by
    rw [hC, hT, Fin.prod_univ_four]
    ring
  rw [IsConvexMeasureExistsPred82]
  have hY : ∀ Y, w T ≤ w Y → w (C * Y ^ 7) < M ^ 2 * (norm_le_lem w u ^ 2 * norm_le_lem w u ^ 4) →
      w (C * T ^ 7) < M ^ 2 * (norm_le_lem w u ^ 2 * norm_le_lem w u ^ 4) := by
    intro Y hTY h
    refine lt_of_le_of_lt ?_ h
    rw [map_mul w C (T ^ 7), map_mul w C (Y ^ 7), map_pow, map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hTY 7)
  have h_le_hyp_9180 : norm_le_lem w u ^ 2 * norm_le_lem w u ^ 4 = norm_le_lem w u ^ 6 := by rw [← pow_add]
  rw [h_le_hyp_9180] at hY ⊢
  rcases le_max_iff.mp h_le_hyp_6890 with h | h
  · rcases le_max_iff.mp h with h | h
    · refine hY _ h ?_
      have e : C * (u 3 * (A / u 2)) ^ 7 = (∏ i, u i) ^ 2 * (A / u 2) ^ 7 / u 2 * u 3 ^ 6 := by
        rw [hC, Fin.prod_univ_four]
        field_simp [coeff_ne_zero_of_val_lem 2]
      rw [e, map_mul, map_pow, hu3]
      exact (mul_lt_mul_iff_of_pos_right (pow_pos h_le_hyp_1950 6)).mpr h_step_hyp_55402
    · refine hY _ h ?_
      have e : C * (u 2 * (B / u 3)) ^ 7 = (∏ i, u i) ^ 2 * (B / u 3) ^ 7 / u 3 * u 2 ^ 6 := by
        rw [hC, Fin.prod_univ_four]
        field_simp [coeff_ne_zero_of_val_lem 3]
      rw [e, map_mul, map_pow, hu2]
      exact (mul_lt_mul_iff_of_pos_right (pow_pos h_le_hyp_1950 6)).mpr h_step_hyp_38248
  · refine hY _ h ?_
    have e : C * (K0 / (u 2 * u 3)) ^ 7 * (u 2 ^ 6 * u 3 ^ 6) = u 0 ^ 2 * u 1 ^ 2 * K0 ^ 7 := by
      rw [hC]
      field_simp [coeff_ne_zero_of_val_lem 2, coeff_ne_zero_of_val_lem 3]
    have hw : w (u 2 ^ 6 * u 3 ^ 6) = norm_le_lem w u ^ 6 * norm_le_lem w u ^ 6 := by
      rw [map_mul, map_pow, map_pow, hu2, hu3]
    have e' : w (C * (K0 / (u 2 * u 3)) ^ 7) * (norm_le_lem w u ^ 6 * norm_le_lem w u ^ 6) =
        w (u 0 ^ 2 * u 1 ^ 2 * K0 ^ 7) := by
      rw [← hw, ← map_mul, e]
    refine (mul_lt_mul_iff_of_pos_right (mul_pos (pow_pos h_le_hyp_1950 6) (pow_pos h_le_hyp_1950 6))).mp ?_
    rw [e']
    have h7 : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    calc w (u 0 ^ 2 * u 1 ^ 2 * K0 ^ 7) = w (u 0) ^ 2 * norm_le_lem w u ^ 2 * w K0 ^ 7 := by
          rw [map_mul, map_mul, map_pow, map_pow, map_pow, hu1]
      _ ≤ w (u 0) ^ 2 * norm_le_lem w u ^ 2 * (w 2 * (norm_le_lem w u * m) ^ 2) ^ 7 := by
          gcongr
      _ = w 2 ^ 7 * ((w (u 0) * m ^ 7) ^ 2 * norm_le_lem w u ^ 16) := by
          simp only [mul_pow, ← pow_mul]
          rw [show norm_le_lem w u ^ 16 = norm_le_lem w u ^ 2 * norm_le_lem w u ^ (2 * 7) by rw [← pow_add]]
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ w 2 ^ 7 * ((M * norm_le_lem w u) ^ 2 * norm_le_lem w u ^ 16) := by
          gcongr
      _ < (M * norm_le_lem w u) ^ 2 * norm_le_lem w u ^ 16 :=
          mul_lt_of_lt_one_left (mul_pos (pow_pos (mul_pos h_lt_hyp_2154 h_le_hyp_1950) 2)
            (pow_pos h_le_hyp_1950 16)) h7
      _ = M ^ 2 * norm_le_lem w u ^ 6 * (norm_le_lem w u ^ 6 * norm_le_lem w u ^ 6) := by
          have e1 : (M * norm_le_lem w u) ^ 2 * norm_le_lem w u ^ 16 = M ^ 2 * norm_le_lem w u ^ 18 := by
            rw [mul_pow, mul_assoc, ← pow_add]
          have e2 : M ^ 2 * norm_le_lem w u ^ 6 * (norm_le_lem w u ^ 6 * norm_le_lem w u ^ 6) = M ^ 2 * norm_le_lem w u ^ 18 := by
            rw [mul_assoc, ← pow_add, ← pow_add]
          rw [e1, e2]

theorem combinatorics_graph_prop_lem_1364 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (τ : Equiv.Perm (Fin 4)) : CoreArithmeticOneNs D (u ∘ τ) where
  eq := by
    show ∑ i, u (τ i) = 0
    rw [Equiv.sum_comp τ u]
    exact hu.eq
  ne i := hu.ne _
  off i j hij := hu.off _ _ (τ.injective.ne hij)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨τ.symm i, τ.symm j, by simpa using h⟩

theorem prod_eq_lem_552 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (ρ : Equiv.Perm (Fin 4)) :
    det_deriv_eq_lem_6 D w δ (u ∘ ρ) =
      w ((∏ i, u i) * combinatoricsGraphDef_306 D δ (u (ρ 1) / u (ρ 3)) (u (ρ 2) / u (ρ 3)) ^ 7) / norm_le_lem w u ^ 4 := by
  unfold det_deriv_eq_lem_6
  rw [combinatorics_graph_eq_lem_4110, show ∏ i, (u ∘ ρ) i = ∏ i, u i from Equiv.prod_comp ρ u]
  rfl

theorem prod_le_lem_232 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b c e : Fin 4)
    (hP : ∏ i, u i = u a * u b * (u c * u e)) :
    w ((∏ i, u i) * artinGaloisDef_26 D (u a / u b) ^ 7) / norm_le_lem w u ^ 4 ≤ pp D w u a b := by
  have hle : ∀ i, w (u i) ≤ norm_le_lem w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : 0 < norm_le_lem w u :=
    lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu a))) (hle a)
  unfold pp
  rw [hP, show norm_le_lem w u ^ 4 = norm_le_lem w u ^ 2 * norm_le_lem w u ^ 2 by rw [← pow_add],
    show u a * u b * (u c * u e) * artinGaloisDef_26 D (u a / u b) ^ 7 =
      u a * u b * artinGaloisDef_26 D (u a / u b) ^ 7 * (u c * u e) by ring, map_mul, mul_div_mul_comm]
  refine mul_le_of_le_one_right' ?_
  rw [div_le_one₀ (pow_pos hN 2), map_mul, sq]
  exact mul_le_mul' (hle c) (hle e)

theorem combinatorics_graph_eq_lem_1728 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (P : F) (N : Γ) (g h : F) :
    w (P * combinatoricsGraphDef_306 D δ g h ^ 7) / N = w (P * combinatoricsGraphDef_306 D δ h g ^ 7) / N := by
  have e : combinatoricsGraphDef_306 D δ g h = -combinatoricsGraphDef_306 D δ h g := by
    unfold combinatoricsGraphDef_306 symbol
    ring
  rw [e, map_mul, map_mul, map_pow, map_pow, Valuation.map_neg]

theorem combinatorics_graph_le_lem_2240 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (P : F) (N M : Γ) (a b c : Fin 4)
    (h1 : w (P * combinatoricsGraphDef_306 D δ (u a / u c) (u b / u c) ^ 7) / N ≤ M)
    (h3 : w (P * artinGaloisDef_26 D (u a / u b) ^ 7) / N ≤ M) (h4 : w (P * artinGaloisDef_26 D (u b / u c) ^ 7) / N ≤ M) :
    w (P * combinatoricsGraphDef_306 D δ (u c / u b) (u a / u b) ^ 7) / N ≤ M := by
  rw [← one_div_div (u b) (u c), ← div_div_div_cancel_right₀ (hu c) (u a) (u b)]
  rw [← div_div_div_cancel_right₀ (hu c) (u a) (u b)] at h3
  have hE := combinatorics_graph_le_lem_2864 D w δ h2 hA (u a / u c) (u b / u c) (div_ne_zero (hu a) (hu c))
    (div_ne_zero (hu b) (hu c))
  have key : ∀ z : F, w (combinatoricsGraphDef_306 D δ (1 / (u b / u c)) (u a / u c / (u b / u c))) ≤ w z →
      w (P * combinatoricsGraphDef_306 D δ (1 / (u b / u c)) (u a / u c / (u b / u c)) ^ 7) / N ≤
        w (P * z ^ 7) / N := by
    intro z hz
    have hmono : ∀ A B : Γ, A ≤ B → w P * A ^ 7 / N ≤ w P * B ^ 7 / N := fun A B h => by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
    simp only [map_mul, map_pow]
    exact hmono _ _ hz
  rcases le_max_iff.1 hE with h | h
  · exact (key _ h).trans h1
  rcases le_max_iff.1 h with h | h
  · exact (key _ h).trans h3
  · exact (key _ h).trans h4

theorem combinatorics_graph_prop_lem_1152 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (hF : CombinatoricsGraphStruct30 w δ q) (h_step_hyp_25218 : SchemesCurvesNs38) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (hjk : ∀ k, det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k) ≤ M)
    (hu0 : w (u 0) = norm_le_lem w u) (hu2 : w (u 2) = norm_le_lem w u) (hu3 : w (u 3) = norm_le_lem w u)
    (val_fld_6406 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, u i) ^ 2 * (complexAnalyticDef_2 D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2)
    (val_fld_5644 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 3 →
      w ((∏ i, u i) ^ 2 * (complexAnalyticDef_2 D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2) :
    pp D w u 1 0 * (w ((∏ i, u i) * artinGaloisDef_1432 D (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4))) ^ 7) /
      norm_le_lem w u ^ 4) < M ^ 2 := by
  set τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3 with hτ
  have e0 : τ 0 = 1 := by rw [hτ]; decide
  have e1 : τ 1 = 0 := by rw [hτ]; decide
  have e2 : τ 2 = 3 := by rw [hτ]; decide
  have matrix_linear_eq_lem_9940 : τ 3 = 2 := by rw [hτ]; decide
  have coeff_ne_zero_of_val_lem := hu.ne
  have hP : ∏ i, (u ∘ τ) i = ∏ i, u i := Equiv.prod_comp τ u
  have hN : norm_le_lem w (u ∘ τ) = norm_le_lem w u := combinatorics_graph_eq_lem_4110 w u τ
  have hpp' : ∀ i j, pp D w (u ∘ τ) i j ≤ M := fun i j => by
    have := hpp (τ i) (τ j)
    unfold pp at this ⊢
    rw [hN]
    exact this
  have CoreArithmeticNs1156 : ∀ a b c e : Fin 4, ∏ i, u i = u a * u b * (u c * u e) →
      w ((∏ i, u i) * artinGaloisDef_26 D (u a / u b) ^ 7) / norm_le_lem w u ^ 4 ≤ M := fun a b c e h =>
    (prod_le_lem_232 D w u coeff_ne_zero_of_val_lem a b c e h).trans (hpp a b)
  have linear_recurrence_eq_lem_476 : w ((∏ i, u i) * combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3) ^ 7) / norm_le_lem w u ^ 4 ≤ M := by
    have := hjk 0
    rw [prod_eq_lem_552] at this
    exact this
  have linear_recurrence_eq_lem_486 : w ((∏ i, u i) * combinatoricsGraphDef_306 D δ (u 0 / u 3) (u 2 / u 3) ^ 7) / norm_le_lem w u ^ 4 ≤ M := by
    have := hjk 1
    rw [prod_eq_lem_552] at this
    exact this
  have linear_recurrence_eq_lem_500 : w ((∏ i, u i) * combinatoricsGraphDef_306 D δ (u 0 / u 3) (u 1 / u 3) ^ 7) / norm_le_lem w u ^ 4 ≤ M := by
    have := hjk 2
    rw [prod_eq_lem_552, combinatorics_graph_eq_lem_1728] at this
    exact this
  have linear_recurrence_eq_lem_320 : w ((∏ i, u i) * combinatoricsGraphDef_306 D δ (u 1 / u 0) (u 2 / u 0) ^ 7) / norm_le_lem w u ^ 4 ≤ M := by
    have := hjk 3
    rw [prod_eq_lem_552] at this
    exact this
  have h_lt_hyp_428 : ∀ k, det_deriv_eq_lem_6 D w δ ((u ∘ τ) ∘ Equiv.swap 0 k) ≤ M := by
    intro k
    rw [show (u ∘ ⇑τ) ∘ ⇑(Equiv.swap 0 k) = u ∘ ⇑(τ * Equiv.swap 0 k) from rfl, prod_eq_lem_552]
    fin_cases k
    · show w ((∏ i, u i) * combinatoricsGraphDef_306 D δ (u 0 / u 2) (u 3 / u 2) ^ 7) / norm_le_lem w u ^ 4 ≤ M
      rw [combinatorics_graph_eq_lem_1728]
      exact combinatorics_graph_le_lem_2240 D w δ h2 hA u coeff_ne_zero_of_val_lem _ _ M 0 2 3 linear_recurrence_eq_lem_486
        (CoreArithmeticNs1156 0 2 1 3 (by rw [Fin.prod_univ_four]; ring))
        (CoreArithmeticNs1156 2 3 0 1 (by rw [Fin.prod_univ_four]; ring))
    · show w ((∏ i, u i) * combinatoricsGraphDef_306 D δ (u 1 / u 2) (u 3 / u 2) ^ 7) / norm_le_lem w u ^ 4 ≤ M
      rw [combinatorics_graph_eq_lem_1728]
      exact combinatorics_graph_le_lem_2240 D w δ h2 hA u coeff_ne_zero_of_val_lem _ _ M 1 2 3 linear_recurrence_eq_lem_476
        (CoreArithmeticNs1156 1 2 0 3 (by rw [Fin.prod_univ_four]; ring))
        (CoreArithmeticNs1156 2 3 0 1 (by rw [Fin.prod_univ_four]; ring))
    · show w ((∏ i, u i) * combinatoricsGraphDef_306 D δ (u 0 / u 2) (u 1 / u 2) ^ 7) / norm_le_lem w u ^ 4 ≤ M
      exact combinatorics_graph_le_lem_2240 D w δ h2 hA u coeff_ne_zero_of_val_lem _ _ M 1 2 0 linear_recurrence_eq_lem_320
        (CoreArithmeticNs1156 1 2 0 3 (by rw [Fin.prod_univ_four]; ring))
        (CoreArithmeticNs1156 2 0 1 3 (by rw [Fin.prod_univ_four]; ring))
    · show w ((∏ i, u i) * combinatoricsGraphDef_306 D δ (u 0 / u 1) (u 3 / u 1) ^ 7) / norm_le_lem w u ^ 4 ≤ M
      rw [combinatorics_graph_eq_lem_1728]
      exact combinatorics_graph_le_lem_2240 D w δ h2 hA u coeff_ne_zero_of_val_lem _ _ M 0 1 3 linear_recurrence_eq_lem_500
        (CoreArithmeticNs1156 0 1 2 3 (by rw [Fin.prod_univ_four]; ring))
        (CoreArithmeticNs1156 1 3 0 2 (by rw [Fin.prod_univ_four]; ring))
  have h_step_hyp_55402 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, (u ∘ τ) i) ^ 2 * (complexAnalyticDef_2 D δ q ((u ∘ τ) ∘ σ) / (u ∘ τ) (σ 0)) ^ 7 / (u ∘ τ) (σ 0)) <
        M ^ 2 := by
    intro σ hσ
    have := val_fld_5644 (τ * σ) (by rw [Equiv.Perm.mul_apply, hσ, e2])
    rw [hP]
    exact this
  have h_step_hyp_38248 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 3 →
      w ((∏ i, (u ∘ τ) i) ^ 2 * (complexAnalyticDef_2 D δ q ((u ∘ τ) ∘ σ) / (u ∘ τ) (σ 0)) ^ 7 / (u ∘ τ) (σ 0)) <
        M ^ 2 := by
    intro σ hσ
    have := val_fld_6406 (τ * σ) (by rw [Equiv.Perm.mul_apply, hσ, matrix_linear_eq_lem_9940])
    rw [hP]
    exact this
  have hv1 : w ((u ∘ τ) 1) = norm_le_lem w (u ∘ τ) := by
    rw [hN, Function.comp_apply, e1]; exact hu0
  have matrix_linear_eq_lem_4296 : w ((u ∘ τ) 2) = norm_le_lem w (u ∘ τ) := by
    rw [hN, Function.comp_apply, e2]; exact hu3
  have h_log_le_hyp_782 : w ((u ∘ τ) 3) = norm_le_lem w (u ∘ τ) := by
    rw [hN, Function.comp_apply, matrix_linear_eq_lem_9940]; exact hu2
  have f := combinatorics_graph_prop_lem_1574 D (u ∘ τ) (combinatorics_graph_prop_lem_1364 D u hu τ) w δ q h2 hA hF h_step_hyp_25218 M hM hpp' h_lt_hyp_428 hv1 matrix_linear_eq_lem_4296
    h_log_le_hyp_782 h_step_hyp_55402 h_step_hyp_38248
  have hp : pp D w (u ∘ τ) 0 1 = pp D w u 1 0 := by
    unfold pp
    rw [hN, Function.comp_apply, Function.comp_apply, e0, e1]
  rw [hp, hP, hN] at f
  exact f

theorem combinatorics_graph_eq_lem_3984 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) : artinGaloisDef_26 D (a / b) = artinGaloisDef_26 D a - artinGaloisDef_26 D b := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem combinatorics_graph_prop_lem_362 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (σ : Equiv.Perm (Fin 4)) : CoreArithmeticOneNs D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem prod_eq_lem_208 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (hN : ∀ i, w (u i) = norm_le_lem w u) (k : Fin 4) (E : F) :
    w ((∏ i, u i) ^ 2 * (E / u k) ^ 7 / u k) = w E ^ 7 := by
  have core_arithmetic_exists_lem_758 : w (u k) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu k)
  have h1 : ∀ i, w (u i / u k) = 1 := fun i => by
    rw [map_div₀, hN i, ← hN k, div_self core_arithmetic_exists_lem_758]
  have h2 : (∏ i, u i) ^ 2 * (E / u k) ^ 7 / u k = E ^ 7 * (∏ i, (u i / u k)) ^ 2 := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have := hu k
    field_simp
  rw [h2, map_mul, map_pow, map_pow, map_prod]
  simp [h1]

theorem abs_ne_zero_lem_300 (a b c : Γ) (ha : a ^ 7 ≤ c) (hb : b ^ 7 ≤ c) : max a b ^ 7 ≤ c := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem combinatorics_graph_prop_of_prod_lem_14 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (hF : CombinatoricsGraphStruct30 w δ q) (h_step_hyp_25218 : SchemesCurvesNs38) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (hjk : ∀ k, det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k) ≤ M)
    (hN : ∀ i, w (u i) = norm_le_lem w u)
    (val_fld_5822 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 1 →
      w ((∏ i, u i) ^ 2 * (complexAnalyticDef_2 D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) = M ^ 2)
    (val_fld_6406 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, u i) ^ 2 * (complexAnalyticDef_2 D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2) :
    pp D w u 0 3 * (w ((∏ i, u i) * artinGaloisDef_1432 D u ^ 7) / norm_le_lem w u ^ 4) = M ^ 2 := by
  have coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0 := hu.ne
  have val_fld_4070 : norm_le_lem w u ≠ 0 := by rw [← hN 0]; exact (Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem 0)
  have prop_fld_1538 : 0 < M := zero_lt_iff.2 hM
  have h_step_hyp_27732 : ∀ i j, pp D w u i j = w (artinGaloisDef_26 D (u i / u j)) ^ 7 := fun i j => by
    unfold pp
    rw [map_mul, map_mul, map_pow, hN i, hN j, ← sq, mul_comm]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 val_fld_4070)
  have hom : ∀ i j, w (artinGaloisDef_26 D (u i / u j)) ^ 7 ≤ M := fun i j => by rw [← h_step_hyp_27732]; exact hpp i j
  have h_step_hyp_38906 : ∀ l : Fin 4, l ≠ 0 → l ≠ 3 → w (combinatoricsGraphDef_306 D δ (u l / u 3) (u 0 / u 3)) ^ 7 ≤ M := by
    intro l h_ne_zero_hyp_608 h_log_le_hyp_540
    have := combinatorics_graph_le_lem_2164 D w δ u coeff_ne_zero_of_val_lem h2 hA M hpp hjk 0 3 l (by decide) (Ne.symm h_ne_zero_hyp_608) (Ne.symm h_log_le_hyp_540)
      (fun m _ => hN m)
    rwa [hN 0, div_self val_fld_4070, one_mul] at this
  have log_height_finrank_log_le_lem_8 : ∀ l : Fin 4, l ≠ 0 → l ≠ 3 → size D w δ (u l / u 3) (u 0 / u 3) ^ 7 ≤ M :=
    fun l h_ne_zero_hyp_608 h_log_le_hyp_540 => abs_ne_zero_lem_300 _ _ _ (h_step_hyp_38906 l h_ne_zero_hyp_608 h_log_le_hyp_540) (abs_ne_zero_lem_300 _ _ _ (hom _ _) (hom _ _))
  have hs0 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 0 = 1 := by decide
  have hs1 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 1 = 2 := by decide
  have det_eq_lem_132 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 2 = 0 := by decide
  have h_le_hyp_13608 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 3 = 3 := by decide
  have matrix_linear_exists_lem_1318 : (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) 0 = 2 := by
    decide
  have hK := (h_step_hyp_25218 K F D (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)))
    (combinatorics_graph_prop_lem_362 D u hu _) w δ q h2 hA hF (by rw [combinatorics_graph_eq_lem_4110]; exact hN _)).2
  have h_le_hyp_14072 := val_fld_5822 (Equiv.swap 0 1 * Equiv.swap 1 2) hs0
  have h_step_hyp_55402 := val_fld_6406 (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1) matrix_linear_exists_lem_1318
  rw [hs0, prod_eq_lem_208 w u coeff_ne_zero_of_val_lem hN] at h_le_hyp_14072
  rw [matrix_linear_exists_lem_1318, prod_eq_lem_208 w u coeff_ne_zero_of_val_lem hN] at h_step_hyp_55402
  have e2 : complexAnalyticDef_2 D δ q (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 :
      Equiv.Perm (Fin 4))) =
      complexAnalyticDef_2 D δ q ((u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))) ∘
        ⇑(Equiv.swap 0 1)) :=
    rfl
  rw [e2] at h_step_hyp_55402
  simp only [Function.comp_apply, hs0, hs1, det_eq_lem_132, h_le_hyp_13608, artinGaloisDef_1432] at hK
  generalize complexAnalyticDef_2 D δ q (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))) = A1 at hK h_le_hyp_14072
  generalize complexAnalyticDef_2 D δ q ((u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))) ∘
    ⇑(Equiv.swap 0 1)) = A2 at hK h_step_hyp_55402
  have hT : max (max (w (u 2) * size D w δ (u 2 / u 3) (u 0 / u 3))
      (w (u 1) * size D w δ (u 1 / u 3) (u 0 / u 3))) (w (u 3 * artinGaloisDef_26 D (u 0 / u 3))) ^ 7 ≤
      norm_le_lem w u ^ 7 * M := by
    refine abs_ne_zero_lem_300 _ _ _ (abs_ne_zero_lem_300 _ _ _ ?_ ?_) ?_
    · rw [mul_pow, hN]; exact mul_le_mul_right (log_height_finrank_log_le_lem_8 2 (by decide) (by decide)) _
    · rw [mul_pow, hN]; exact mul_le_mul_right (log_height_finrank_log_le_lem_8 1 (by decide) (by decide)) _
    · rw [map_mul, mul_pow, hN]; exact mul_le_mul_right (hom 0 3) _
  have core_arithmetic_exists_lem_718 : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
  have hNM : 0 < norm_le_lem w u ^ 7 * M := mul_pos (pow_pos (zero_lt_iff.2 val_fld_4070) 7) prop_fld_1538
  have hX : w (u 2 ^ 2 * A1 + u 1 ^ 2 * A2 -
      u 1 * u 2 * artinGaloisDef_26 D (u 0 / u 3) * (artinGaloisDef_26 D (u 1 / u 2) + artinGaloisDef_26 D (u 0 / u 3))) <
      norm_le_lem w u ^ 2 * w A1 := by
    refine lt_of_pow_lt_pow_left' 7 (lt_of_le_of_lt (pow_le_pow_left' hK 7) ?_)
    rw [mul_pow, ← pow_mul, mul_comm 2 7, pow_mul]
    calc _ ≤ w 2 ^ 7 * (norm_le_lem w u ^ 7 * M) ^ 2 := mul_le_mul_right (pow_le_pow_left' hT 2) _
      _ < (norm_le_lem w u ^ 7 * M) ^ 2 := mul_lt_of_lt_one_left (pow_pos hNM 2) core_arithmetic_exists_lem_718
      _ = (norm_le_lem w u ^ 2 * w A1) ^ 7 := by rw [mul_pow, mul_pow, h_le_hyp_14072, ← pow_mul, ← pow_mul]
  have h_step_hyp_9524 : w (u 1 ^ 2 * A2) < norm_le_lem w u ^ 2 * w A1 := by
    rw [map_mul, map_pow, hN]
    exact mul_lt_mul_of_pos_left (lt_of_pow_lt_pow_left' 7 (h_le_hyp_14072 ▸ h_step_hyp_55402))
      (pow_pos (zero_lt_iff.2 val_fld_4070) 2)
  have hsplit : u 1 * u 2 * artinGaloisDef_26 D (u 0 / u 3) * (artinGaloisDef_26 D (u 1 / u 2) + artinGaloisDef_26 D (u 0 / u 3)) =
      u 2 ^ 2 * A1 + (u 1 ^ 2 * A2 - (u 2 ^ 2 * A1 + u 1 ^ 2 * A2 -
        u 1 * u 2 * artinGaloisDef_26 D (u 0 / u 3) * (artinGaloisDef_26 D (u 1 / u 2) + artinGaloisDef_26 D (u 0 / u 3)))) := by ring
  have h_step_hyp_14954 := congrArg w hsplit
  rw [Valuation.map_add_eq_of_lt_left]
    at h_step_hyp_14954
  swap
  · rw [map_mul, map_pow, hN]; exact Valuation.map_sub_lt w h_step_hyp_9524 hX
  simp only [map_mul, map_pow, hN] at h_step_hyp_14954
  rw [← sq, mul_assoc] at h_step_hyp_14954
  have h_step_hyp_46588 : w (artinGaloisDef_26 D (u 0 / u 3)) * w (artinGaloisDef_26 D (u 1 / u 2) + artinGaloisDef_26 D (u 0 / u 3)) = w A1 :=
    mul_left_cancel₀ (pow_ne_zero 2 val_fld_4070) h_step_hyp_14954
  have h_step_hyp_21092 : w (artinGaloisDef_26 D (u 0 / u 3)) ^ 7 * w (artinGaloisDef_26 D (u 1 / u 2) + artinGaloisDef_26 D (u 0 / u 3)) ^ 7 = M ^ 2 := by
    rw [← mul_pow, h_step_hyp_46588, h_le_hyp_14072]
  have hg' : M ≤ w (artinGaloisDef_26 D (u 1 / u 2) + artinGaloisDef_26 D (u 0 / u 3)) ^ 7 := by
    by_contra hlt
    rw [not_le] at hlt
    have := lt_of_le_of_lt (mul_le_mul_left (hom 0 3) _) (mul_lt_mul_of_pos_left hlt prop_fld_1538)
    rw [h_step_hyp_21092, ← sq] at this
    exact lt_irrefl _ this
  have val_fld_1074 : artinGaloisDef_1432 D u = (artinGaloisDef_26 D (u 1 / u 2) + artinGaloisDef_26 D (u 0 / u 3)) - 2 * artinGaloisDef_26 D (u 1 / u 2) := by
    unfold artinGaloisDef_1432
    rw [combinatorics_graph_eq_lem_3984 D _ _ (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1), combinatorics_graph_eq_lem_3984 D _ _ (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3),
      combinatorics_graph_eq_lem_3984 D _ _ (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 2), combinatorics_graph_eq_lem_3984 D _ _ (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 3)]
    ring
  have h_step_hyp_47216 : w (2 * artinGaloisDef_26 D (u 1 / u 2)) < w (artinGaloisDef_26 D (u 1 / u 2) + artinGaloisDef_26 D (u 0 / u 3)) := by
    refine lt_of_pow_lt_pow_left' 7 (lt_of_lt_of_le ?_ hg')
    rw [map_mul, mul_pow]
    exact lt_of_le_of_lt (mul_le_mul_right (hom 1 2) _) (mul_lt_of_lt_one_left prop_fld_1538 core_arithmetic_exists_lem_718)
  have h_step_hyp_20044 : w (artinGaloisDef_1432 D u) = w (artinGaloisDef_26 D (u 1 / u 2) + artinGaloisDef_26 D (u 0 / u 3)) := by
    rw [val_fld_1074]; exact Valuation.map_sub_eq_of_lt_left w h_step_hyp_47216
  have hP : w (∏ i, u i) = norm_le_lem w u ^ 4 := by
    rw [map_prod]; simp [hN]
  rw [h_step_hyp_27732 0 3, map_mul, map_pow, hP, h_step_hyp_20044, mul_div_cancel_left₀ _ (pow_ne_zero 4 val_fld_4070)]
  exact h_step_hyp_21092

theorem combinatorics_graph_lt_lem_564 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hN : ∀ i, w (u i) = norm_le_lem w u) (hu : ∀ i, u i ≠ 0)
    (G : Γ) (h : pp D w u 0 1 * G < pp D w u 0 3 * G) :
    w (artinGaloisDef_26 D (u 0 / u 1)) < w (artinGaloisDef_26 D (u 0 / u 3)) := by
  have hn : norm_le_lem w u ≠ 0 := by
    rw [← hN 0]
    exact (map_ne_zero w).2 (hu 0)
  have key : ∀ j, pp D w u 0 j = w (artinGaloisDef_26 D (u 0 / u j)) ^ 7 := by
    intro j
    unfold pp
    rw [map_mul, map_mul, map_pow, hN 0, hN j]
    rw [show norm_le_lem w u * norm_le_lem w u * w (artinGaloisDef_26 D (u 0 / u j)) ^ 7 =
        w (artinGaloisDef_26 D (u 0 / u j)) ^ 7 * norm_le_lem w u ^ 2 by rw [sq]; exact mul_comm _ _]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)
  have h' := lt_of_mul_lt_mul_right' h
  rw [key, key] at h'
  exact lt_of_pow_lt_pow_left₀ 7 zero_le h'

end CombinatoricsGraphNs864

theorem combinatorics_graph_eq_lem_1634 : IsCombinatoricsGraphLtPred32 := by
  intro h_step_hyp_52250 K F _ _ _ _ _ D u hu w δ q core_arithmetic_exists_lem_718 hA hF IsConvexMeasureExistsPred82 abelianHeightsDef_526 r1 h_step_hyp_36074 h_step_hyp_8188
  obtain ⟨⟨_, _, h_step_hyp_25218, _⟩, h_step_hyp_3070, _, h_le_hyp_1094, _, _⟩ := h_step_hyp_52250
  have log_le_fld_16 := CombinatoricsGraphNs864.combinatorics_graph_not_lem_6 D w u IsConvexMeasureExistsPred82
  obtain ⟨hM, hB⟩ := CombinatoricsGraphNs864.prod_ne_zero_lem_42 D u hu w δ q core_arithmetic_exists_lem_718 hA hF h_le_hyp_1094 h_step_hyp_3070 IsConvexMeasureExistsPred82
  have coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0 := hu.ne
  have hle : ∀ i, w (u i) ≤ norm_le_lem w u := fun i => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hep : tensor_liouville_eq_lem D w u ≤ CombinatoricsGraphNs864.combinatoricsGraphDef_464 D w δ u := le_max_left _ _
  have hpp : ∀ i j, pp D w u i j ≤ CombinatoricsGraphNs864.combinatoricsGraphDef_464 D w δ u := fun i j =>
    le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))) hep
  have hjk : ∀ k, det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k) ≤ CombinatoricsGraphNs864.combinatoricsGraphDef_464 D w δ u := fun k =>
    le_trans (Finset.le_sup (f := fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k))
      (le_max_right _ _)
  have h_mem_hyp_2742 := CombinatoricsGraphNs864.combinatorics_graph_eq_lem_4110 w u
  have ty1 : ∀ σ : Equiv.Perm (Fin 4), w (u (σ 0)) = norm_le_lem w u →
      IsCombinatoricsGraphLtPred2 D w δ q (u ∘ σ) (complexAnalyticDef_2 D δ q (u ∘ σ) / u (σ 0)) := fun σ h =>
    Or.inr ⟨fun i => log_le_fld_16 (σ * Equiv.swap 1 i.succ : Equiv.Perm (Fin 4)), Or.inl ⟨by rw [h_mem_hyp_2742]; exact h, rfl⟩⟩
  have lo : ∀ k : Fin 4, w (u k) = norm_le_lem w u → ¬ IsIdealSumIdealFrequentlyPred D w δ q u k → ∀ σ : Equiv.Perm (Fin 4), σ 0 = k →
      w ((∏ i, u i) ^ 2 * (complexAnalyticDef_2 D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < CombinatoricsGraphNs864.combinatoricsGraphDef_464 D w δ u ^ 2 := by
    intro k hk hr σ hσ
    subst hσ
    exact ((hB σ _ (ty1 σ hk)).2.2) hr
  have h_exists_hyp_370 : ∀ σ : Equiv.Perm (Fin 4), w (u (σ 0)) < norm_le_lem w u → w (u (σ 2)) = norm_le_lem w u →
      w (u (σ 3)) = norm_le_lem w u → IsIdealSumIdealFrequentlyPred D w δ q u (σ 0) →
      pp D w u (σ 0) (σ 1) = CombinatoricsGraphNs864.combinatoricsGraphDef_464 D w δ u ∧
        w ((∏ i, u i) * artinGaloisDef_1432 D (u ∘ σ) ^ 7) / norm_le_lem w u ^ 4 = CombinatoricsGraphNs864.combinatoricsGraphDef_464 D w δ u := by
    intro σ h0 h2 h3 hr
    have hIs : IsCombinatoricsGraphLtPred2 D w δ q (u ∘ σ) ((u ∘ σ) 0 * complexAnalyticDef_2 D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
        artinGaloisDef_26 D ((u ∘ σ) 1 / (u ∘ σ) 3) * artinGaloisDef_1432 D (u ∘ σ) / (u ∘ σ) 2) :=
      Or.inr ⟨fun i => log_le_fld_16 (σ * Equiv.swap 1 i.succ : Equiv.Perm (Fin 4)), Or.inr ⟨by rw [h_mem_hyp_2742]; exact h0,
        by rw [h_mem_hyp_2742]; exact h2, by rw [h_mem_hyp_2742]; exact h3, rfl⟩⟩
    have e2 : (σ * Equiv.swap 0 2 : Equiv.Perm (Fin 4)) 0 = σ 2 := by simp [Equiv.Perm.mul_apply]
    have h_exp_le_hyp_114 := (hB (σ * Equiv.swap 0 2 : Equiv.Perm (Fin 4)) _ (ty1 (σ * Equiv.swap 0 2 : Equiv.Perm (Fin 4)) (by rw [e2]; exact h2))).1
    rw [e2] at h_exp_le_hyp_114
    exact CombinatoricsGraphNs864.combinatorics_graph_prop_of_prod_lem_16 D w δ q u coeff_ne_zero_of_val_lem _ hM hpp σ h0 h2 h3 ((hB σ _ hIs).2.1 hr) h_exp_le_hyp_114
  have prop_fld_2 : ∀ σ : Equiv.Perm (Fin 4), ∀ j, j ≠ σ 0 → j = σ 1 ∨ j = σ 2 ∨ j = σ 3 := by
    intro σ j hj
    obtain ⟨i, rfl⟩ := σ.surjective j
    fin_cases i
    · exact absurd rfl hj
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ k : Fin 4, w (u k) < norm_le_lem w u → IsIdealSumIdealFrequentlyPred D w δ q u k → ∀ j, j ≠ k → w (u j) = norm_le_lem w u := by
    intro k hk hr j hj
    obtain ⟨σ, E, hσ, hIs, h_eq_hyp_2426⟩ := hr
    subst hσ
    have hr' : IsIdealSumIdealFrequentlyPred D w δ q u (σ 0) := ⟨σ, E, rfl, hIs, h_eq_hyp_2426⟩
    rcases hIs with ⟨hn, -⟩ | ⟨-, ⟨h1, -⟩ | ⟨-, h2, h3, -⟩⟩
    · exact absurd hn (log_le_fld_16 σ)
    · rw [h_mem_hyp_2742] at h1; exact absurd h1 hk.ne
    · rw [h_mem_hyp_2742] at h2 h3
      have hp := (h_exists_hyp_370 σ hk h2 h3 hr').1
      have h1 : w (u (σ 1)) = norm_le_lem w u := by
        refine le_antisymm (hle _) (not_lt.1 fun hlt => ?_)
        have hc := CombinatoricsGraphNs864.combinatorics_graph_lt_lem_146 D w u hu (σ 0) (σ 1) (σ.injective.ne (by decide)) hk hlt
        rw [hp] at hc
        exact absurd hc (not_lt.2 hep)
      rcases prop_fld_2 σ j hj with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
  have hu0 : w (u 0) = norm_le_lem w u := by
    refine le_antisymm (hle 0) (not_lt.1 fun h0 => ?_)
    have hb := matrix_linear_mem_of_mvpoly_poly_lem_134 0 h0 abelianHeightsDef_526
    have p := h_exists_hyp_370 1 h0 (hb 2 (by decide)) (hb 3 (by decide)) abelianHeightsDef_526
    have p1 : pp D w u 0 1 = CombinatoricsGraphNs864.combinatoricsGraphDef_464 D w δ u := p.1
    have p2 : w ((∏ i, u i) * artinGaloisDef_1432 D u ^ 7) / norm_le_lem w u ^ 4 = CombinatoricsGraphNs864.combinatoricsGraphDef_464 D w δ u := p.2
    have f := CombinatoricsGraphNs864.combinatorics_graph_prop_lem_1574 D u hu w δ q core_arithmetic_exists_lem_718 hA hF h_step_hyp_25218 _ hM hpp hjk (hb 1 (by decide))
      (hb 2 (by decide)) (hb 3 (by decide)) (lo 2 (hb 2 (by decide)) h_step_hyp_36074) (lo 3 (hb 3 (by decide)) h_step_hyp_8188)
    rw [p1, p2, ← sq] at f
    exact lt_irrefl _ f
  have hu1 : w (u 1) = norm_le_lem w u := by
    refine le_antisymm (hle 1) (not_lt.1 fun h1 => ?_)
    have hb := matrix_linear_mem_of_mvpoly_poly_lem_134 1 h1 r1
    have t0 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 0 = 1 := by decide
    have t1 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 0 := by decide
    have t2 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 := by decide
    have matrix_linear_le_lem_2088 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 := by decide
    have p := h_exists_hyp_370 (Equiv.swap 0 1 * Equiv.swap 2 3) (by rw [t0]; exact h1) (by rw [t2]; exact hb 3 (by decide))
      (by rw [matrix_linear_le_lem_2088]; exact hb 2 (by decide)) (by rw [t0]; exact r1)
    obtain ⟨p1, p2⟩ := p
    rw [t0, t1] at p1
    have g := CombinatoricsGraphNs864.combinatorics_graph_prop_lem_1152 D u hu w δ q core_arithmetic_exists_lem_718 hA hF h_step_hyp_25218 _ hM hpp hjk hu0
      (hb 2 (by decide)) (hb 3 (by decide)) (lo 2 (hb 2 (by decide)) h_step_hyp_36074) (lo 3 (hb 3 (by decide)) h_step_hyp_8188)
    rw [p1, p2, ← sq] at g
    exact lt_irrefl _ g
  refine ⟨hu0, hu1, fun hu2 hu3 => ?_⟩
  have hN : ∀ i, w (u i) = norm_le_lem w u := by
    intro i; fin_cases i
    · exact hu0
    · exact hu1
    · exact hu2
    · exact hu3
  have f := CombinatoricsGraphNs864.combinatorics_graph_prop_lem_1574 D u hu w δ q core_arithmetic_exists_lem_718 hA hF h_step_hyp_25218 _ hM hpp hjk hu1 hu2 hu3 (lo 2 hu2 h_step_hyp_36074)
    (lo 3 hu3 h_step_hyp_8188)
  have h := CombinatoricsGraphNs864.combinatorics_graph_prop_of_prod_lem_14 D u hu w δ q core_arithmetic_exists_lem_718 hA hF h_step_hyp_25218 _ hM hpp hjk hN
    (fun σ hσ => (hB σ _ (ty1 σ (by rw [hσ]; exact hu1))).2.1 (by rw [hσ]; exact r1)) (lo 2 hu2 h_step_hyp_36074)
  exact CombinatoricsGraphNs864.combinatorics_graph_lt_lem_564 D w u hN coeff_ne_zero_of_val_lem _ (by rw [h]; exact f)

end Arithmetic2.LevelSeven

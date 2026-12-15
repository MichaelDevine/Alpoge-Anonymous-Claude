import Proofs.CombinatoricsGraph.LevelSevenIdealSumIdeal

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070
open Classical Arithmetic2.ArtinGaloisNs304 Equiv

namespace CombinatoricsGraphNs748

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem combinatorics_graph_prop_lem_428 {u : Fin 4 → F} (h : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (σ : Equiv.Perm (Fin 4)) :
    Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (fun e => hij (σ.injective e))
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, hij⟩ := h.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem prod_eq_lem_504 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E : F) :
    nu_2 w (u ∘ σ) E = w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ^ 7 := by
  unfold nu_2
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ u]

theorem convex_measure_eq_lem_2820 (w : Valuation F Γ) (v : Fin 4 → F) (E E' : F)
    (h : nu_2 w v (E - E') < nu_2 w v E) : nu_2 w v E' = nu_2 w v E := by
  have key : ∀ X, nu_2 w v X = (w ((∏ i, v i) ^ 2 / v 0) * w X ^ 7) ^ 7 := by
    intro X
    unfold nu_2
    simp only [map_pow, map_mul, div_eq_mul_inv, mul_pow]
    ac_rfl
  have hlt : w (E - E') < w E := by
    by_contra hc
    push Not at hc
    rw [key, key] at h
    exact absurd h (not_lt.2 (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hc 7)) 7))
  have hE : w E' = w E := by
    have := Valuation.map_sub_eq_of_lt_left w hlt
    rwa [sub_sub_cancel] at this
  rw [key, key, hE]

theorem combinatorics_graph_eq_lem_1668 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (hF : CombinatoricsGraphStruct30 w δ q) (hN : IsPrimeSpectrumIdealNormIdealExistsPred34) (hS : IsMatrixLinearEqPred)
    (k : Fin 4) (hr : IsIdealSumIdealFrequentlyPred D w δ q u k) (σ : Equiv.Perm (Fin 4)) (E : F) (hσ : σ 0 = k)
    (hE : IsCombinatoricsGraphLtPred2 D w δ q (u ∘ σ) E) : nu_2 w (u ∘ σ) E = PolynomialRingsNs1248 D w δ u := by
  obtain ⟨τ, PolynomialRingsNs1206, hτ, h_step_hyp_4904, h_eq_hyp_2426⟩ := hr
  have core_arithmetic_eq_lem_15176 := combinatorics_graph_prop_lem_428 hu τ
  obtain ⟨-, hN2⟩ := hN K F D (u ∘ τ) core_arithmetic_eq_lem_15176 w δ q h2 hA hF
  obtain ⟨h_step_hyp_14068, h_lt_hyp_638, -⟩ := hS K F D u hu w δ q h2 hA hF
  have hcomp : (u ∘ τ) ∘ (τ⁻¹ * σ) = u ∘ σ := by
    funext i
    simp
  have h0 : (τ⁻¹ * σ) 0 = 0 := by
    simp [Equiv.Perm.mul_apply, hσ, ← hτ]
  have hle := (hN2 PolynomialRingsNs1206 h_step_hyp_4904).2 (τ⁻¹ * σ) E h0 (by rwa [hcomp])
  rw [h_lt_hyp_638 τ] at hle
  have h_lt_hyp_346 : 0 < PolynomialRingsNs1248 D w δ u := zero_lt_iff.2 h_step_hyp_14068
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : w 2 ^ 49 * PolynomialRingsNs1248 D w δ u < PolynomialRingsNs1248 D w δ u :=
    mul_lt_of_lt_one_left h_lt_hyp_346 (pow_lt_one₀ zero_le h2 (by norm_num))
  have heq := convex_measure_eq_lem_2820 w (u ∘ τ) PolynomialRingsNs1206 E (lt_of_le_of_lt hle (by rw [h_eq_hyp_2426]; exact polynomial_rings_eq_of_mvpoly_poly_lem_560))
  calc nu_2 w (u ∘ σ) E = nu_2 w (u ∘ τ) E := by rw [prod_eq_lem_504, prod_eq_lem_504, hσ, hτ]
    _ = PolynomialRingsNs1248 D w δ u := heq.trans h_eq_hyp_2426

theorem combinatorics_graph_eq_lem_2350 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : artinGaloisDef_26 D (a / b) = D a / a - D b / b := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem combinatorics_graph_le_lem_640 {N X Y m c m' : Γ} (hN : N ≠ 0) (h : N * X ≤ c * Y)
    (hm : m * c ^ 7 ≤ m' * N ^ 7) : m * X ^ 7 ≤ m' * Y ^ 7 := by
  have h7 : (N * X) ^ 7 ≤ (c * Y) ^ 7 := pow_le_pow_left' h 7
  have key : m * X ^ 7 * N ^ 7 ≤ m' * Y ^ 7 * N ^ 7 := by
    calc m * X ^ 7 * N ^ 7 = m * (N * X) ^ 7 := by rw [mul_pow]; ac_rfl
      _ ≤ m * (c * Y) ^ 7 := mul_le_mul_right h7 m
      _ = m * c ^ 7 * Y ^ 7 := by rw [mul_pow, mul_assoc]
      _ ≤ m' * N ^ 7 * Y ^ 7 := mul_le_mul_left hm _
      _ = m' * Y ^ 7 * N ^ 7 := by rw [mul_right_comm]
  have val_fld_5110 : N ^ 7 ≠ 0 := pow_ne_zero _ hN
  have := mul_le_mul_left key (N ^ 7)⁻¹
  rwa [mul_inv_cancel_right₀ val_fld_5110, mul_inv_cancel_right₀ val_fld_5110] at this

theorem combinatorics_graph_le_lem_228 {N X MatrixLinearNs1718 WittSubspaceNs1126 m c1 c2 m1 log_sum_prod_exists_lem : Γ} (hN : N ≠ 0)
    (h : N * X ≤ max (c1 * MatrixLinearNs1718) (c2 * WittSubspaceNs1126)) (hm1 : m * c1 ^ 7 ≤ m1 * N ^ 7)
    (matrix_linear_eq_zero_lem_508 : m * c2 ^ 7 ≤ log_sum_prod_exists_lem * N ^ 7) : m * X ^ 7 ≤ max (m1 * MatrixLinearNs1718 ^ 7) (log_sum_prod_exists_lem * WittSubspaceNs1126 ^ 7) := by
  rcases le_max_iff.1 h with h | h
  · exact le_max_of_le_left (combinatorics_graph_le_lem_640 hN h hm1)
  · exact le_max_of_le_right (combinatorics_graph_le_lem_640 hN h matrix_linear_eq_zero_lem_508)

theorem combinatorics_graph_le_lem_960 {p a c N : Γ} (ha : a ≤ N) (hc : c ≤ N) :
    p * a * c ^ 7 ≤ p * c * N ^ 7 := by
  calc p * a * c ^ 7 = p * c * (a * c ^ 6) := by
        rw [show (7 : ℕ) = 6 + 1 from rfl, pow_succ]; ac_rfl
    _ ≤ p * c * (N * N ^ 6) := mul_le_mul_right (mul_le_mul' ha (pow_le_pow_left' hc 6)) _
    _ = p * c * N ^ 7 := by rw [← pow_succ']

theorem combinatorics_graph_le_lem_2286 {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} (hN : N ≠ 0)
    {s tensor_liouville_eq_lem_620 complex_analytic_eq_of_nat_deg_lem matrixLinearDef_96 ub X P Q : F} (e : s * X = -(matrixLinearDef_96 * P + ub * Q)) (hs : N ≤ w s)
    (hi : w tensor_liouville_eq_lem_620 ≤ N) (hj : w complex_analytic_eq_of_nat_deg_lem ≤ N) (ha : w matrixLinearDef_96 ≤ N) (hb : w ub ≤ N) :
    w tensor_liouville_eq_lem_620 * w complex_analytic_eq_of_nat_deg_lem * w X ^ 7 ≤ max (w tensor_liouville_eq_lem_620 * w matrixLinearDef_96 * w P ^ 7) (w complex_analytic_eq_of_nat_deg_lem * w ub * w Q ^ 7) := by
  have h1 : N * w X ≤ max (w matrixLinearDef_96 * w P) (w ub * w Q) := by
    calc N * w X ≤ w s * w X := mul_le_mul_left hs _
      _ = w (matrixLinearDef_96 * P + ub * Q) := by rw [← map_mul, e, Valuation.map_neg]
      _ ≤ max (w (matrixLinearDef_96 * P)) (w (ub * Q)) := Valuation.map_add _ _ _
      _ = max (w matrixLinearDef_96 * w P) (w ub * w Q) := by rw [map_mul, map_mul]
  exact combinatorics_graph_le_lem_228 hN h1 (combinatorics_graph_le_lem_960 hj ha)
    (by rw [mul_comm (w tensor_liouville_eq_lem_620) (w complex_analytic_eq_of_nat_deg_lem)]; exact combinatorics_graph_le_lem_960 hi hb)

theorem combinatorics_graph_lt_lem_258 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ)
    (hn : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) (h0 : w (u 0) = norm_le_lem w u) :
    w (u 0 + u 1) < norm_le_lem w u := by
  by_contra hc
  rw [not_lt] at hc
  have hW : ∀ k, w (u k) ≤ norm_le_lem w u := fun k =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  have hN : norm_le_lem w u ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff w).2 (hu.ne 0)
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → F, ∀ i, x i = D (u i) / u i := ⟨_, fun _ => rfl⟩
  have hom : ∀ i j, artinGaloisDef_26 D (u i / u j) = x i - x j := fun i j => by
    rw [hx, hx]
    exact combinatorics_graph_eq_lem_2350 D (hu.ne i) (hu.ne j)
  have h_step_hyp_61118 : ∀ i, u i * x i = D (u i) := fun i => by
    rw [hx]
    exact mul_div_cancel₀ _ (hu.ne i)
  have h_eq_hyp_7192 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hsum : u 0 * x 0 + u 1 * x 1 + u 2 * x 2 + u 3 * x 3 = 0 := by
    rw [h_step_hyp_61118 0, h_step_hyp_61118 1, h_step_hyp_61118 2, h_step_hyp_61118 3]
    simpa using congrArg D h_eq_hyp_7192
  obtain ⟨T, hT⟩ : ∃ T : Fin 4 → Fin 4 → Γ,
      ∀ i j, T i j = w (u i) * w (u j) * w (x i - x j) ^ 7 := ⟨_, fun _ _ => rfl⟩
  have hTs : ∀ i j, T j i = T i j := fun i j => by
    rw [hT, hT, mul_comm (w (u j)), Valuation.map_sub_swap]
  have hpp : ∀ i j, Arithmetic2.LevelSeven.pp D w u i j = T i j / norm_le_lem w u ^ 2 := fun i j => by
    rw [Arithmetic2.LevelSeven.pp, hom, map_mul, map_mul, map_pow, hT]
  have h_eq_hyp_8098 : (u 0 + u 1) * (x 1 - x 2) = -(u 0 * (x 0 - x 1) + u 3 * (x 3 - x 2)) := by
    linear_combination hsum - x 2 * h_eq_hyp_7192
  have h_step_hyp_31906 : (u 0 + u 1) * (x 1 - x 3) = -(u 0 * (x 0 - x 1) + u 2 * (x 2 - x 3)) := by
    linear_combination hsum - x 3 * h_eq_hyp_7192
  have h_step_hyp_17738 : (u 0 + u 1) * (x 0 - x 2) = -(u 1 * (x 1 - x 0) + u 3 * (x 3 - x 2)) := by
    linear_combination hsum - x 2 * h_eq_hyp_7192
  have h_step_hyp_61866 : (u 0 + u 1) * (x 0 - x 3) = -(u 1 * (x 1 - x 0) + u 2 * (x 2 - x 3)) := by
    linear_combination hsum - x 3 * h_eq_hyp_7192
  have h12 : T 1 2 ≤ max (T 0 1) (T 2 3) := by
    have := combinatorics_graph_le_lem_2286 w hN h_eq_hyp_8098 hc (hW 1) (hW 2) (hW 0) (hW 3)
    rw [mul_comm (w (u 1)) (w (u 0)), Valuation.map_sub_swap w (x 3) (x 2)] at this
    simpa only [hT] using this
  have h13 : T 1 3 ≤ max (T 0 1) (T 2 3) := by
    have := combinatorics_graph_le_lem_2286 w hN h_step_hyp_31906 hc (hW 1) (hW 3) (hW 0) (hW 2)
    rw [mul_comm (w (u 1)) (w (u 0)), mul_comm (w (u 3)) (w (u 2))] at this
    simpa only [hT] using this
  have h_ne_hyp_266 : T 0 2 ≤ max (T 0 1) (T 2 3) := by
    have := combinatorics_graph_le_lem_2286 w hN h_step_hyp_17738 hc (hW 0) (hW 2) (hW 1) (hW 3)
    rw [Valuation.map_sub_swap w (x 1) (x 0), Valuation.map_sub_swap w (x 3) (x 2)] at this
    simpa only [hT] using this
  have h_ne_zero_hyp_410 : T 0 3 ≤ max (T 0 1) (T 2 3) := by
    have := combinatorics_graph_le_lem_2286 w hN h_step_hyp_61866 hc (hW 0) (hW 3) (hW 1) (hW 2)
    rw [Valuation.map_sub_swap w (x 1) (x 0), mul_comm (w (u 3)) (w (u 2))] at this
    simpa only [hT] using this
  have hd : ∀ i, T i i ≤ max (T 0 1) (T 2 3) := fun i => by simp [hT]
  have key : ∀ i j, T i j ≤ max (T 0 1) (T 2 3) := by
    intro i j
    have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases h4 i with rfl | rfl | rfl | rfl <;> rcases h4 j with rfl | rfl | rfl | rfl
    all_goals first
      | exact hd _
      | exact le_max_left _ _
      | exact le_max_right _ _
      | exact h12 | exact h13 | exact h_ne_hyp_266 | exact h_ne_zero_hyp_410
      | (rw [hTs 0 1]; exact le_max_left _ _)
      | (rw [hTs 2 3]; exact le_max_right _ _)
      | (rw [hTs 1 2]; exact h12) | (rw [hTs 1 3]; exact h13)
      | (rw [hTs 0 2]; exact h_ne_hyp_266) | (rw [hTs 0 3]; exact h_ne_zero_hyp_410)
  have log_height_le_lem_26 : ∀ a b : Γ, a ≤ b → a / norm_le_lem w u ^ 2 ≤ b / norm_le_lem w u ^ 2 := fun a b h => by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left h _
  have hle : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
    refine Finset.sup_le fun c _ => ?_
    simp only [Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2, hpp]
    rcases le_max_iff.1 (key c.1 c.2) with h | h
    · exact le_max_of_le_left (log_height_le_lem_26 _ _ h)
    · exact le_max_of_le_right (log_height_le_lem_26 _ _ h)
  exact absurd hn (not_lt.2 hle)

theorem combinatorics_graph_eq_lem_6306 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem combinatorics_graph_eq_lem_138 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) (hx : x ≠ 0) : artinGaloisDef_26 D x⁻¹ = -artinGaloisDef_26 D x := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_954 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    Arithmetic2.LevelSeven.pp D w u j i = Arithmetic2.LevelSeven.pp D w u i j := by
  unfold Arithmetic2.LevelSeven.pp
  rw [show u j / u i = (u i / u j)⁻¹ from (inv_div _ _).symm,
    combinatorics_graph_eq_lem_138 D _ (div_ne_zero hi hj), Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (u j) (u i)]

theorem combinatorics_graph_eq_lem_1210 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    Arithmetic2.LevelSeven.pp D w (u ∘ σ) i j = Arithmetic2.LevelSeven.pp D w u (σ i) (σ j) := by
  unfold Arithmetic2.LevelSeven.pp
  rw [combinatorics_graph_eq_lem_6306]
  rfl

theorem combinatorics_graph_eq_lem_4168 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (u ∘ σ) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := by
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [combinatorics_graph_eq_lem_1210]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [combinatorics_graph_eq_lem_1210] using this

theorem combinatorics_graph_not_lem_54 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (h : w (v 1) < w (v 0)) : ¬ MatrixLinearExpansionNs D w v := by
  intro hN
  have := hN.2.1
  rw [Valuation.map_add_eq_of_lt_left w h] at this
  exact absurd h (not_lt.2 this.le)

theorem combinatorics_graph_not_lem_58 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (hN : ¬ MatrixLinearExpansionNs D w v) (h2 : w (v 2) < w (v 0))
    (h3 : w (v 3) < w (v 0)) : ∀ i, ¬ MatrixLinearExpansionNs D w (coreArithmeticDef_2112 i v) := by
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl
  · have e : coreArithmeticDef_2112 0 v = v := by
      funext k
      simp [coreArithmeticDef_2112]
    rwa [e]
  · exact combinatorics_graph_not_lem_54 D w _ (by simpa [coreArithmeticDef_2112, Equiv.swap_apply_of_ne_of_ne] using h2)
  · exact combinatorics_graph_not_lem_54 D w _ (by simpa [coreArithmeticDef_2112, Equiv.swap_apply_of_ne_of_ne] using h3)

theorem combinatorics_graph_eq_lem_3952 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ)
    (hn : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) (h0 : w (u 0) = norm_le_lem w u)
    (matrix_linear_le_lem_662 : w (u 0 + u 1) < norm_le_lem w u) (δ q : F → F) :
    w (u 1) = norm_le_lem w u ∧
    ((MatrixLinearExpansionNs D w u ∧ w (u 2) = w (u 3) ∧ IsCombinatoricsGraphLtPred2 D w δ q u (combinatoricsGraphDef_90 D δ q u / u 0) ∧
        IsCombinatoricsGraphLtPred2 D w δ q (u ∘ swap 0 1) (combinatoricsGraphDef_90 D δ q (u ∘ swap 0 1) / u 1)) ∨
      (¬ MatrixLinearExpansionNs D w u ∧ w (u 2) < norm_le_lem w u ∧ w (u 3) < norm_le_lem w u ∧ w (u 0 + u 1) = matrix_linear_eq_of_mvpoly_poly_lem_4 w u * norm_le_lem w u ∧
        IsCombinatoricsGraphLtPred2 D w δ q u (complexAnalyticDef_2 D δ q u / u 0) ∧
        IsCombinatoricsGraphLtPred2 D w δ q (u ∘ swap 0 1) (complexAnalyticDef_2 D δ q (u ∘ swap 0 1) / u 1))) := by
  have coeff_ne_zero_of_val_lem := hu.ne
  have hle : ∀ i, w (u i) ≤ norm_le_lem w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have h_ne_zero_hyp_1368 : norm_le_lem w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem 0)
  have h1 : w (u 1) = norm_le_lem w u := by
    refine le_antisymm (hle 1) ?_
    by_contra hc
    push Not at hc
    have e := Valuation.map_add_eq_of_lt_left w (show w (u 1) < w (u 0) by rwa [h0])
    rw [e, h0] at matrix_linear_le_lem_662
    exact lt_irrefl _ matrix_linear_le_lem_662
  have hsum : u 2 = -(u 0 + u 1) - u 3 := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    linear_combination e
  have hsum' : u 0 + u 1 = -(u 2 + u 3) := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    linear_combination e
  have abs_sum_le_lem_246 : (u ∘ swap 0 1) 0 = u 1 := by simp
  have hv1 : (u ∘ swap 0 1) 1 = u 0 := by simp
  have matrix_linear_eq_lem_4296 : (u ∘ swap 0 1) 2 = u 2 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have h_log_le_hyp_782 : (u ∘ swap 0 1) 3 = u 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have hnA : norm_le_lem w (u ∘ swap 0 1) = norm_le_lem w u := combinatorics_graph_eq_lem_6306 w u _
  have hep : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (u ∘ swap 0 1) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := combinatorics_graph_eq_lem_4168 D w u _
  have hnn : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (u ∘ swap 0 1) = Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
    unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
    have e2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
    have matrix_linear_eq_lem_9940 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
    rw [combinatorics_graph_eq_lem_1210, combinatorics_graph_eq_lem_1210, swap_apply_left, swap_apply_right, e2, matrix_linear_eq_lem_9940,
      combinatorics_graph_eq_lem_954 D w u 0 1 (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1)]
  refine ⟨h1, ?_⟩
  rcases lt_or_ge (w (u 0 + u 1)) (w (u 3)) with h3 | h3
  · left
    have hN : MatrixLinearExpansionNs D w u := ⟨hn, by rwa [h1], h3⟩
    have h_step_hyp_38658 : MatrixLinearExpansionNs D w (u ∘ swap 0 1) := by
      refine ⟨by rw [hnn, hep]; exact hn, ?_, ?_⟩
      · rw [abs_sum_le_lem_246, hv1, add_comm, h0]; exact matrix_linear_le_lem_662
      · rw [abs_sum_le_lem_246, hv1, h_log_le_hyp_782, add_comm]; exact h3
    refine ⟨hN, ?_, Or.inl ⟨hN, rfl⟩, Or.inl ⟨h_step_hyp_38658, by rw [abs_sum_le_lem_246]⟩⟩
    rw [hsum, sub_eq_add_neg, Valuation.map_add_eq_of_lt_right w
      (by rwa [Valuation.map_neg, Valuation.map_neg]), Valuation.map_neg]
  · right
    have hN : ¬ MatrixLinearExpansionNs D w u := fun h => absurd h.2.2 (not_lt.2 h3)
    have h_eq_hyp_9622 : w (u 3) < norm_le_lem w u := lt_of_le_of_lt h3 matrix_linear_le_lem_662
    have h_val_le_hyp_16 : w (u 2) ≤ w (u 0 + u 1) := by
      rw [hsum]
      refine (Valuation.map_sub w _ _).trans ?_
      rw [Valuation.map_neg]
      exact max_le le_rfl h3
    have h2' : w (u 2) < norm_le_lem w u := lt_of_le_of_lt h_val_le_hyp_16 matrix_linear_le_lem_662
    have hM : w (u 0 + u 1) = max (w (u 2)) (w (u 3)) := by
      refine le_antisymm ?_ (max_le h_val_le_hyp_16 h3)
      rw [hsum', Valuation.map_neg]
      exact Valuation.map_add w _ _
    have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u * norm_le_lem w u = max (w (u 2)) (w (u 3)) := by
      unfold matrix_linear_eq_of_mvpoly_poly_lem_4
      rw [h0, h1, max_self, min_eq_right (max_le h2'.le h_eq_hyp_9622.le), div_mul_cancel₀ _ h_ne_zero_hyp_1368]
    have h_step_hyp_38658 : ¬ MatrixLinearExpansionNs D w (u ∘ swap 0 1) := fun h => by
      have := h.2.2
      rw [abs_sum_le_lem_246, hv1, h_log_le_hyp_782, add_comm] at this
      exact absurd this (not_lt.2 h3)
    refine ⟨hN, h2', h_eq_hyp_9622, by rw [mvpoly_poly_supp_mem_lem_114, hM], Or.inr ⟨?_, Or.inl ⟨h0, rfl⟩⟩,
      Or.inr ⟨?_, Or.inl ⟨by rw [abs_sum_le_lem_246, hnA, h1], by rw [abs_sum_le_lem_246]⟩⟩⟩
    · exact combinatorics_graph_not_lem_58 D w u hN (by rwa [h0]) (by rwa [h0])
    · exact combinatorics_graph_not_lem_58 D w _ h_step_hyp_38658 (by rwa [abs_sum_le_lem_246, matrix_linear_eq_lem_4296, h1]) (by rwa [abs_sum_le_lem_246, h_log_le_hyp_782, h1])

theorem combinatorics_graph_le_lem_2284 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (y : Γ)
    (h : w x ≤ w 2 * y) : w (x / 2) ≤ y := by
  by_cases h2 : (2 : F) = 0
  · rw [h2, div_zero, map_zero]
    exact zero_le
  · have hw : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
    rw [map_div₀, div_le_iff₀ hw, mul_comm]
    exact h

theorem combinatorics_graph_eq_zero_lem_294 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : ConvexMeasureNs14 2 w δ) : δ 0 = 0 := by
  have h := hA.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem combinatorics_graph_le_lem_1242 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : ConvexMeasureNs14 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hA.mul 1 1
  simp only [mul_one, one_mul, sub_self, zero_sub, Valuation.map_neg, map_one, Nat.cast_ofNat] at h
  exact h

theorem combinatorics_graph_le_lem_310 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : ConvexMeasureNs14 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hA.add 1 (-1)
  simp only [add_neg_cancel, combinatorics_graph_eq_zero_lem_294 hA, Valuation.map_neg, map_one, max_self,
    mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) (combinatorics_graph_le_lem_1242 hA)

theorem combinatorics_graph_eq_lem_3432 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : symbol D δ g h = δ g / g * artinGaloisDef_26 D h - δ h / h * artinGaloisDef_26 D g := by
  simp only [symbol, artinGaloisDef_26]
  ring

theorem combinatorics_graph_ne_zero_lem_230 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ) :
    (∀ g g' h : F, g ≠ 0 → g' ≠ 0 → h ≠ 0 →
      w (combinatoricsGraphDef_306 D δ (g * g') h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g' h) ≤ w (artinGaloisDef_26 D h)) ∧
    (∀ g h : F, combinatoricsGraphDef_306 D δ g h = -combinatoricsGraphDef_306 D δ h g) ∧
    (∀ g : F, w (combinatoricsGraphDef_306 D δ g 1) ≤ w (artinGaloisDef_26 D g) ∧ w (combinatoricsGraphDef_306 D δ g (-1)) ≤ w (artinGaloisDef_26 D g)) ∧
    (∀ g h : F, g ≠ 0 → h ≠ 0 → 1 + h ≠ 0 →
      w ((1 + h) * combinatoricsGraphDef_306 D δ g (1 + h) - h * combinatoricsGraphDef_306 D δ g h) ≤ max 1 (w h) * w (artinGaloisDef_26 D g)) ∧
    (∀ g : F, g ≠ 0 → g ≠ 1 → w (g - 1) * w (combinatoricsGraphDef_306 D δ g (g - 1)) ≤ max (w g) 1 * w (artinGaloisDef_26 D g)) := by
  have core_arithmetic_exists_lem_718 : w ((2 : ℕ) : F) = w 2 := by rw [Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g g' h hg hg' hh
    have e : combinatoricsGraphDef_306 D δ (g * g') h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g' h =
        ((δ (g * g') - g * δ g' - g' * δ g) / (g * g') * artinGaloisDef_26 D h) / 2 := by
      simp only [combinatoricsGraphDef_306, combinatorics_graph_eq_lem_3432, artinGaloisDef_26, Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e]
    apply combinatorics_graph_le_lem_2284
    have hm := hA.mul g g'
    rw [core_arithmetic_exists_lem_718] at hm
    have hpos : (0 : Γ) < w (g * g') :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (mul_ne_zero hg hg'))
    rw [map_mul]
    refine mul_le_mul_left ?_ _
    rw [map_div₀, div_le_iff₀ hpos, map_mul]
    exact hm
  · intro g h
    simp only [combinatoricsGraphDef_306, symbol]
    ring
  · intro g
    constructor
    · have e : combinatoricsGraphDef_306 D δ g 1 = (-(δ 1) * artinGaloisDef_26 D g) / 2 := by
        simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, Derivation.map_one_eq_zero, mul_zero, zero_sub, mul_one]
        ring
      rw [e]
      apply combinatorics_graph_le_lem_2284
      rw [map_mul, Valuation.map_neg]
      exact mul_le_mul_left (combinatorics_graph_le_lem_1242 hA) _
    · have e : combinatoricsGraphDef_306 D δ g (-1) = (δ (-1) * artinGaloisDef_26 D g) / 2 := by
        simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, map_neg, Derivation.map_one_eq_zero, neg_zero, mul_zero,
          zero_sub, mul_neg, mul_one]
        ring
      rw [e]
      apply combinatorics_graph_le_lem_2284
      rw [map_mul]
      exact mul_le_mul_left (combinatorics_graph_le_lem_310 hA) _
  · intro g h hg hh h1
    have e : (1 + h) * combinatoricsGraphDef_306 D δ g (1 + h) - h * combinatoricsGraphDef_306 D δ g h = (-(δ (1 + h) - δ h) * artinGaloisDef_26 D g) / 2 := by
      simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, map_add, Derivation.map_one_eq_zero, zero_add]
      field_simp
      ring
    rw [e]
    apply combinatorics_graph_le_lem_2284
    have ha := hA.add 1 h
    rw [core_arithmetic_exists_lem_718, map_one] at ha
    have hb : w (δ (1 + h) - δ h) ≤ w 2 * max 1 (w h) := by
      have e2 : δ (1 + h) - δ h = (δ (1 + h) - δ 1 - δ h) + δ 1 := by ring
      rw [e2]
      exact Valuation.map_add_le w ha
        ((combinatorics_graph_le_lem_1242 hA).trans (le_mul_of_one_le_right zero_le (le_max_left _ _)))
    rw [map_mul, Valuation.map_neg, ← mul_assoc]
    exact mul_le_mul_left hb _
  · intro g hg hg1
    have h_step_hyp_16280 : g - 1 ≠ 0 := sub_ne_zero.2 hg1
    have e : (g - 1) * combinatoricsGraphDef_306 D δ g (g - 1) = ((δ g - δ (g - 1)) * artinGaloisDef_26 D g) / 2 := by
      simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, map_sub, Derivation.map_one_eq_zero, sub_zero]
      field_simp
    rw [← map_mul, e]
    apply combinatorics_graph_le_lem_2284
    have ha := hA.add (g - 1) 1
    rw [core_arithmetic_exists_lem_718, map_one, sub_add_cancel] at ha
    have hm : max (w (g - 1)) 1 ≤ max (w g) 1 := by
      refine max_le ?_ (le_max_right _ _)
      have := Valuation.map_sub w g 1
      rwa [map_one] at this
    have hb : w (δ g - δ (g - 1)) ≤ w 2 * max (w g) 1 := by
      have e2 : δ g - δ (g - 1) = (δ g - δ (g - 1) - δ 1) + δ 1 := by ring
      rw [e2]
      exact Valuation.map_add_le w (ha.trans (mul_le_mul_right hm _))
        ((combinatorics_graph_le_lem_1242 hA).trans (le_mul_of_one_le_right zero_le (le_max_right _ _)))
    rw [map_mul, ← mul_assoc]
    exact mul_le_mul_left hb _

theorem combinatorics_graph_le_lem_2222 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (h0 : w (u 0) = norm_le_lem w u) :
    nu_2 w u (artinGaloisDef_26 D (u 2 / u 3) ^ 2 / u 0) ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u ^ 14 := by
  unfold nu_2
  rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul]
  apply pow_le_pow_left' _ 7
  by_cases hu0 : u 0 = 0
  · simp [hu0]
  have hX : (∏ i, u i) ^ 2 * (artinGaloisDef_26 D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
      (u 1 / u 0) ^ 2 * ((u 2 * u 3 * artinGaloisDef_26 D (u 2 / u 3) ^ 7) ^ 2 / u 0 ^ 4) := by
    rw [Fin.prod_univ_four]
    field_simp
  have hb : w (u 1) ≤ norm_le_lem w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 1)
  have hA : norm_le_lem w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 hu0
  have h23 : Arithmetic2.LevelSeven.pp D w u 2 3 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := le_max_right _ _
  rw [hX]
  simp only [map_mul, map_div₀, map_pow, h0]
  calc (w (u 1) / norm_le_lem w u) ^ 2 * ((w (u 2) * w (u 3) * w (artinGaloisDef_26 D (u 2 / u 3)) ^ 7) ^ 2 / norm_le_lem w u ^ 4)
      ≤ 1 * ((w (u 2) * w (u 3) * w (artinGaloisDef_26 D (u 2 / u 3)) ^ 7) ^ 2 / norm_le_lem w u ^ 4) := by
        gcongr ?_ * _
        exact pow_le_one' ((div_le_one₀ (zero_lt_iff.2 hA)).2 hb) 2
    _ = Arithmetic2.LevelSeven.pp D w u 2 3 ^ 2 := by
        unfold Arithmetic2.LevelSeven.pp
        rw [one_mul, div_pow, ← pow_mul, map_mul, map_mul, map_pow]
    _ ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u ^ 2 := pow_le_pow_left' h23 2

theorem combinatorics_graph_lt_lem_510 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (δ : F → F)
    (hn : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) (h0 : w (u 0) = norm_le_lem w u)
    (IsConvexMeasureExistsPred82 : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u = Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ u) (hR : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u ≠ 0) :
    nu_2 w u (artinGaloisDef_26 D (u 2 / u 3) ^ 2 / u 0) < Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u := by
  have hle := combinatorics_graph_le_lem_2222 D u w h0
  rw [IsConvexMeasureExistsPred82] at hR ⊢
  by_cases core_arithmetic_le_lem_1142 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u = 0
  · rw [core_arithmetic_le_lem_1142, zero_pow (by norm_num)] at hle
    exact lt_of_le_of_lt hle (zero_lt_iff.2 hR)
  · refine lt_of_le_of_lt hle (lt_of_lt_of_le ?_ (le_max_of_le_left (le_max_left _ _)))
    rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul, sq]
    exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hn (zero_lt_iff.2 core_arithmetic_le_lem_1142)) zero_le
      (by norm_num)

theorem combinatorics_graph_prop_lem_140 {F : Type} [Field F]
    (b h h_step_hyp_43746 fU coreArithmeticDef_1330 f1 h_step_hyp_53460 h_step_hyp_52686 j coreArithmeticDef_426 h_step_hyp_42044 IsNormAbsLtPred h_step_hyp_15438 h_step_hyp_26716 : F) (hb1 : 1 + b ≠ 0) (h_step_hyp_26740 : 1 + h ≠ 0)
    (ho : h_step_hyp_26716 ^ 2 = b ^ 2 * IsNormAbsLtPred ^ 2 / (1 + b) ^ 2) :
    (b ^ 2 * h_step_hyp_43746 + b * (coreArithmeticDef_426 + h_step_hyp_42044) * (IsNormAbsLtPred - (coreArithmeticDef_426 + h_step_hyp_42044))) / (1 + b) ^ 2
        - (b ^ 2 * fU + b * coreArithmeticDef_426 * (IsNormAbsLtPred - coreArithmeticDef_426)) / (1 + b) ^ 2 - h_step_hyp_26716 ^ 2
        - (b * h_step_hyp_42044 * (IsNormAbsLtPred - 2 * coreArithmeticDef_426 - h_step_hyp_42044)
          + b ^ 2 * (h ^ 2 * (h_step_hyp_52686 - j ^ 2) + h * IsNormAbsLtPred * (h_step_hyp_15438 - IsNormAbsLtPred)) / (1 + h) ^ 2) / (1 + b) ^ 2
        - b ^ 2 * h ^ 2 * j ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) =
      b ^ 2 / (1 + b) ^ 2 * ((h_step_hyp_43746 - fU - coreArithmeticDef_1330) + (coreArithmeticDef_1330 - f1 - h_step_hyp_53460) + (f1 - IsNormAbsLtPred ^ 2)
        + ((1 + h) ^ 2 * h_step_hyp_53460 - h ^ 2 * h_step_hyp_52686 - h * IsNormAbsLtPred * (h_step_hyp_15438 - IsNormAbsLtPred)) / (1 + h) ^ 2) := by
  rw [ho]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_6298 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : sum_eq_lem_32 D δ q g h = sum_eq_lem_32 D δ q h g := by
  unfold sum_eq_lem_32 combinatoricsGraphDef_306 symbol
  ring

theorem combinatorics_graph_eq_lem_766 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g g' : F) (hg : g ≠ 0) (hg' : g' ≠ 0) : artinGaloisDef_26 D (g * g') = artinGaloisDef_26 D g + artinGaloisDef_26 D g' := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_3374 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : artinGaloisDef_26 D (-g) = artinGaloisDef_26 D g := by
  unfold artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_eq_lem_1528 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b : F) (hx : x ≠ 0) (hb : b ≠ 0) (hbx : 1 + b = -x) :
    artinGaloisDef_26 D x ^ 2 = b ^ 2 * artinGaloisDef_26 D b ^ 2 / (1 + b) ^ 2 := by
  have hb' : b = -x - 1 := by linear_combination hbx
  have hD : D b = -D x := by rw [hb', map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  unfold artinGaloisDef_26
  rw [hbx, hD]
  field_simp


theorem combinatorics_graph_prop_lem_448 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (hF : CombinatoricsGraphStruct30 w δ q) (hL : CoreArithmeticNs134)
    (hN : MatrixLinearExpansionNs D w u) (h0 : w (u 0) = norm_le_lem w u) (h1 : w (u 1) = norm_le_lem w u)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    w (combinatoricsGraphDef_90 D δ q (u ∘ swap 0 1) - combinatoricsGraphDef_90 D δ q u - artinGaloisDef_26 D (u 2 / u 3) ^ 2
        - (b * artinGaloisDef_26 D (u 0 / u 1) * (artinGaloisDef_26 D b - 2 * artinGaloisDef_26 D U - artinGaloisDef_26 D (u 0 / u 1))
          + b ^ 2 * (h ^ 2 * (sum_eq_lem_32 D δ q b h - combinatoricsGraphDef_306 D δ b h ^ 2) + h * artinGaloisDef_26 D b * (artinGaloisDef_26 D h - artinGaloisDef_26 D b))
            / (1 + h) ^ 2) / (1 + b) ^ 2
        - b ^ 2 * h ^ 2 * combinatoricsGraphDef_306 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2)) ≤
      w 2 * w b ^ 2 * max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
        (max (size D w δ (-1) b) (max (w (combinatoricsGraphDef_306 D δ b (1 + h))) (w (artinGaloisDef_26 D b)))) ^ 2 := by
  obtain ⟨-, hN1, prop_fld_854⟩ := hN
  have coeff_ne_zero_of_val_lem := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have matrix_linear_le_lem_662 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hu0 := coeff_ne_zero_of_val_lem 0
  have hu1 := coeff_ne_zero_of_val_lem 1
  have hu2 := coeff_ne_zero_of_val_lem 2
  have hu3 := coeff_ne_zero_of_val_lem 3
  have hp : ∀ i, 0 < w (u i) := fun i => zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem i))
  set A := u 0 / u 1 with h_step_hyp_60346
  have h_ne_zero_hyp_1368 : A ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1)
  have h_le_hyp_6554 : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.2 (coeff_ne_zero_of_val_lem 1)) (coeff_ne_zero_of_val_lem 3)
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by rw [hb]; exact div_ne_zero matrix_linear_le_lem_662 (coeff_ne_zero_of_val_lem 3)
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 matrix_linear_le_lem_662) (coeff_ne_zero_of_val_lem 1)
  have hA1 : 1 + h = -A := by rw [hH, h_step_hyp_60346]; field_simp; ring
  have h_step_hyp_3576 : w A = 1 := by
    rw [h_step_hyp_60346, map_div₀, h0, h1]; exact div_self (by rw [← h1]; exact (hp 1).ne')
  have h_step_hyp_41682 : w (1 + h) = 1 := by rw [hA1, Valuation.map_neg, h_step_hyp_3576]
  have h_step_hyp_18508 : w h < 1 := by
    rw [hH, map_div₀, Valuation.map_neg, div_lt_one₀ (hp 1)]; exact hN1
  have hwb : w b < 1 := by
    rw [hb, map_div₀, div_lt_one₀ (hp 3)]; exact prop_fld_854
  have h_step_hyp_17862 : w (1 + b) = 1 := Valuation.map_one_add_of_lt w hwb
  have hb1 : 1 + b ≠ 0 := fun e => by rw [e, map_zero] at h_step_hyp_17862; exact zero_ne_one h_step_hyp_17862
  have h_step_hyp_26740 : 1 + h ≠ 0 := fun e => by rw [e, map_zero] at h_step_hyp_41682; exact zero_ne_one h_step_hyp_41682
  have hbx : 1 + b = -(u 2 / u 3) := by
    have e : u 0 + u 1 = -u 2 - u 3 := by linear_combination hsum
    rw [hb, e]; field_simp; ring
  have h_mem_hyp_3324 : -u 0 / u 3 = U * A := by
    rw [hU, h_step_hyp_60346]; field_simp
  have hAn : (-1) * (1 + h) = A := by rw [hA1]; ring
  have h_step_hyp_1356 := combinatorics_graph_eq_lem_1528 D (u 2 / u 3) b (div_ne_zero (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)) polynomial_rings_eq_lem_496 hbx
  have hom := combinatorics_graph_eq_lem_766 D U A h_le_hyp_6554 h_ne_zero_hyp_1368
  have h_step_hyp_4904 : combinatoricsGraphDef_90 D δ q u =
      (b ^ 2 * sum_eq_lem_32 D δ q U b + b * artinGaloisDef_26 D U * (artinGaloisDef_26 D b - artinGaloisDef_26 D U)) / (1 + b) ^ 2 := by
    rw [hb, hU]; rfl
  have val_fld_2826 : combinatoricsGraphDef_90 D δ q (u ∘ swap 0 1) =
      (b ^ 2 * sum_eq_lem_32 D δ q (U * A) b + b * artinGaloisDef_26 D (U * A) * (artinGaloisDef_26 D b - artinGaloisDef_26 D (U * A)))
        / (1 + b) ^ 2 := by
    rw [← h_mem_hyp_3324, hb, add_comm (u 0)]; rfl
  obtain h_eq_hyp_7568 := hL K F D u hu w δ q h2 hA hF
  have L1 := (h_eq_hyp_7568 U b A h_le_hyp_6554 polynomial_rings_eq_lem_496 h_ne_zero_hyp_1368).1
  have L2 := (h_eq_hyp_7568 (-1) b (1 + h) (by norm_num) polynomial_rings_eq_lem_496 h_step_hyp_26740).1
  rw [hAn] at L2
  have ArtinGaloisNs1838 := (h_eq_hyp_7568 U b U h_le_hyp_6554 polynomial_rings_eq_lem_496 h_le_hyp_6554).2.1
  have ConvexMeasureNs386 := (h_eq_hyp_7568 b h b polynomial_rings_eq_lem_496 infPlaceFinPlaceDiscrDef polynomial_rings_eq_lem_496).2.2.2 h_step_hyp_18508.le h_step_hyp_41682
  have key : combinatoricsGraphDef_90 D δ q (u ∘ swap 0 1) - combinatoricsGraphDef_90 D δ q u - artinGaloisDef_26 D (u 2 / u 3) ^ 2
        - (b * artinGaloisDef_26 D (u 0 / u 1) * (artinGaloisDef_26 D b - 2 * artinGaloisDef_26 D U - artinGaloisDef_26 D (u 0 / u 1))
          + b ^ 2 * (h ^ 2 * (sum_eq_lem_32 D δ q b h - combinatoricsGraphDef_306 D δ b h ^ 2) + h * artinGaloisDef_26 D b * (artinGaloisDef_26 D h - artinGaloisDef_26 D b))
            / (1 + h) ^ 2) / (1 + b) ^ 2
        - b ^ 2 * h ^ 2 * combinatoricsGraphDef_306 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) =
      b ^ 2 / (1 + b) ^ 2 * ((sum_eq_lem_32 D δ q (U * A) b - sum_eq_lem_32 D δ q U b - sum_eq_lem_32 D δ q A b)
        + (sum_eq_lem_32 D δ q A b - sum_eq_lem_32 D δ q (-1) b - sum_eq_lem_32 D δ q (1 + h) b)
        + (sum_eq_lem_32 D δ q (-1) b - artinGaloisDef_26 D b ^ 2)
        + ((1 + h) ^ 2 * sum_eq_lem_32 D δ q b (1 + h) - h ^ 2 * sum_eq_lem_32 D δ q b h
          - h * artinGaloisDef_26 D b * (artinGaloisDef_26 D h - artinGaloisDef_26 D b)) / (1 + h) ^ 2) := by
    rw [val_fld_2826, h_step_hyp_4904, hom, combinatorics_graph_eq_lem_6298 D δ q (1 + h) b]
    exact combinatorics_graph_prop_lem_140 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb1 h_step_hyp_26740 h_step_hyp_1356
  set M := max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
    (max (size D w δ (-1) b) (max (w (combinatoricsGraphDef_306 D δ b (1 + h))) (w (artinGaloisDef_26 D b)))) with hM
  have sU : size D w δ U b ≤ M := le_max_of_le_left (le_max_left _ _)
  have coreArithmeticDef_2880 : size D w δ A b ≤ M := le_max_of_le_left (le_max_right _ _)
  have s1 : size D w δ (-1) b ≤ M := le_max_of_le_right (le_max_left _ _)
  have sj : w (combinatoricsGraphDef_306 D δ b (1 + h)) ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have matrix_linear_le_lem_1054 : w (artinGaloisDef_26 D b) ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have h_step_hyp_41132 : size D w δ (1 + h) b ≤ M := by
    have hj : combinatoricsGraphDef_306 D δ (1 + h) b = -combinatoricsGraphDef_306 D δ b (1 + h) := by unfold combinatoricsGraphDef_306 symbol; ring
    have ho : artinGaloisDef_26 D (1 + h) = artinGaloisDef_26 D A := by rw [hA1, combinatorics_graph_eq_lem_3374]
    unfold size
    rw [hj, Valuation.map_neg, ho]
    refine max_le sj (max_le ?_ matrix_linear_le_lem_1054)
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) coreArithmeticDef_2880
  have CoreArithmeticNs3744 : w (sum_eq_lem_32 D δ q (U * A) b - sum_eq_lem_32 D δ q U b - sum_eq_lem_32 D δ q A b) ≤ w 2 * M ^ 2 :=
    L1.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le sU coreArithmeticDef_2880) 2))
  have E2 : w (sum_eq_lem_32 D δ q A b - sum_eq_lem_32 D δ q (-1) b - sum_eq_lem_32 D δ q (1 + h) b) ≤ w 2 * M ^ 2 :=
    L2.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le s1 h_step_hyp_41132) 2))
  have PolynomialRingsNs606 : w (sum_eq_lem_32 D δ q (-1) b - artinGaloisDef_26 D b ^ 2) ≤ w 2 * M ^ 2 :=
    ArtinGaloisNs1838.trans (mul_le_mul' le_rfl (pow_le_pow_left' matrix_linear_le_lem_1054 2))
  have CoreArithmeticNs2568 : w (((1 + h) ^ 2 * sum_eq_lem_32 D δ q b (1 + h) - h ^ 2 * sum_eq_lem_32 D δ q b h
      - h * artinGaloisDef_26 D b * (artinGaloisDef_26 D h - artinGaloisDef_26 D b)) / (1 + h) ^ 2) ≤ w 2 * M ^ 2 := by
    rw [map_div₀, map_pow, h_step_hyp_41682, one_pow, div_one]
    refine ConvexMeasureNs386.trans ?_
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl (max_le sj matrix_linear_le_lem_1054)) matrix_linear_le_lem_1054
  rw [key, map_mul, map_div₀, map_pow, map_pow, h_step_hyp_17862, one_pow, div_one]
  have hS := Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w CoreArithmeticNs3744 E2) PolynomialRingsNs606) CoreArithmeticNs2568
  calc w b ^ 2 * _ ≤ w b ^ 2 * (w 2 * M ^ 2) := mul_le_mul' le_rfl hS
    _ = w 2 * w b ^ 2 * M ^ 2 := by rw [mul_left_comm, mul_assoc]

theorem prod_eq_lem_338 (w : Valuation F Γ) (u : Fin 4 → F) (X : F) :
    nu_2 w u (X / u 0) = (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w X ^ 7) ^ 7 := by
  unfold nu_2
  congr 1
  rw [← map_pow, ← map_mul]
  congr 1
  ring

theorem combinatorics_graph_le_lem_2426 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ) (g b h : F) (hg : g ≠ 0) (hb : b ≠ 0)
    (hh : h ≠ 0) (e : g * h = -1 * b) :
    w (combinatoricsGraphDef_306 D δ b h) ≤ max (w (combinatoricsGraphDef_306 D δ g b)) (w (artinGaloisDef_26 D b)) := by
  obtain ⟨C1, ArtinGaloisNs674, MatrixLinearNs1582, -, -⟩ := combinatorics_graph_ne_zero_lem_230 D w δ hA
  have e1 := C1 g h b hg hh hb
  have e2 := C1 (-1) b b (neg_ne_zero.2 one_ne_zero) hb hb
  have matrix_linear_eq_lem_9940 := (MatrixLinearNs1582 b).2
  have h_ne_zero_hyp_1932 : combinatoricsGraphDef_306 D δ b b = 0 := by
    unfold combinatoricsGraphDef_306 symbol
    simp
  rw [e] at e1
  have key : combinatoricsGraphDef_306 D δ b h = -(-combinatoricsGraphDef_306 D δ g b + (combinatoricsGraphDef_306 D δ (-1 * b) b - combinatoricsGraphDef_306 D δ (-1) b - combinatoricsGraphDef_306 D δ b b)
      + combinatoricsGraphDef_306 D δ (-1) b + combinatoricsGraphDef_306 D δ b b - (combinatoricsGraphDef_306 D δ (-1 * b) b - combinatoricsGraphDef_306 D δ g b - combinatoricsGraphDef_306 D δ h b)) := by
    rw [ArtinGaloisNs674 b h]
    ring
  have hm : w (artinGaloisDef_26 D b) ≤ max (w (combinatoricsGraphDef_306 D δ g b)) (w (artinGaloisDef_26 D b)) := le_max_right _ _
  rw [key, Valuation.map_neg]
  refine w.map_sub_le (w.map_add_le (w.map_add_le
    (w.map_add_le ?_ (e2.trans hm)) ?_) ?_) (e1.trans hm)
  · rw [Valuation.map_neg]
    exact le_max_left _ _
  · rw [ArtinGaloisNs674 (-1) b, Valuation.map_neg]
    exact matrix_linear_eq_lem_9940.trans hm
  · rw [h_ne_zero_hyp_1932, Valuation.map_zero]
    exact zero_le

theorem combinatorics_graph_prop_lem_1146 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ : F → F)
    (hA : ConvexMeasureNs14 2 w δ) (hN : MatrixLinearExpansionNs D w u) (h0 : w (u 0) = norm_le_lem w u) (h1 : w (u 1) = norm_le_lem w u)
    (IsConvexMeasureExistsPred82 : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u = Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ u) (hR : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u ≠ 0)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    nu_2 w u (b ^ 2 * h ^ 2 * combinatoricsGraphDef_306 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) / u 0) <
      Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u := by
  obtain ⟨hn, val_fld_1682, h_log_le_hyp_540⟩ := hN
  have h_eq_hyp_9768 : MatrixLinearExpansionNs D w u := ⟨hn, val_fld_1682, h_log_le_hyp_540⟩
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have matrix_linear_le_lem_662 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hsum : u 0 + u 1 = -(u 2 + u 3) := by
    have := hu.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  have hw0 : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).2 hu0
  have hw1 : w (u 1) ≠ 0 := (Valuation.ne_zero_iff w).2 hu1
  have h_le_hyp_7358 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hu3
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by rw [hb]; exact div_ne_zero matrix_linear_le_lem_662 hu3
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 matrix_linear_le_lem_662) hu1
  have he : u 1 / u 3 * h = -1 * b := by
    rw [hH, hb]
    field_simp
  have matrix_eq_zero_lem_168 := combinatorics_graph_le_lem_2426 D w δ hA (u 1 / u 3) b h (div_ne_zero hu1 hu3) polynomial_rings_eq_lem_496 infPlaceFinPlaceDiscrDef he
  have h23 : w (u 2) = w (u 3) := by
    have hlt : w (u 2 + u 3) < w (u 3) := by
      rw [← Valuation.map_neg, ← hsum]
      exact h_log_le_hyp_540
    have := Valuation.map_sub_eq_of_lt_left w hlt
    rwa [show u 3 - (u 2 + u 3) = -u 2 by ring, Valuation.map_neg] at this
  have h_step_hyp_41682 : w (1 + h) = 1 := by
    rw [show 1 + h = -(u 0 / u 1) by rw [hH]; field_simp; ring, Valuation.map_neg, map_div₀,
      h0, h1, div_self (by rw [← h1]; exact hw1)]
  have h_step_hyp_17862 : w (1 + b) = 1 := by
    rw [show 1 + b = -(u 2 / u 3) by rw [hb, hsum]; field_simp; ring, Valuation.map_neg,
      map_div₀, h23, div_self h_le_hyp_7358]
  have h_ideal_mem_hyp_12 : w (b ^ 2 * h ^ 2 * combinatoricsGraphDef_306 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2)) =
      w (b * h * combinatoricsGraphDef_306 D δ b h) ^ 2 := by
    rw [show b ^ 2 * h ^ 2 * combinatoricsGraphDef_306 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) =
      (b * h * combinatoricsGraphDef_306 D δ b h) ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) by ring, map_div₀, map_mul,
      map_pow, map_pow, map_pow, h_step_hyp_41682, h_step_hyp_17862, one_pow, one_mul, div_one]
  rw [prod_eq_lem_338]
  rcases le_max_iff.1 matrix_eq_zero_lem_168 with matrix_eq_zero_lem_168 | matrix_eq_zero_lem_168
  ·
    have h_step_hyp_20240 : w (b * h * combinatoricsGraphDef_306 D δ (u 1 / u 3) b) = w ((u 0 + u 1) * combinatoricsGraphDef_558 D δ u) := by
      have e : ∀ J : F, (u 0 + u 1) / u 3 * (-(u 0 + u 1) / u 1) * J =
          -((u 0 + u 1) * ((u 0 + u 1) * J / (u 1 * u 3))) := by
        intro J
        field_simp
      unfold combinatoricsGraphDef_558
      rw [hb, hH, e, Valuation.map_neg]
    have hX : w (b * h * combinatoricsGraphDef_306 D δ b h) ^ 2 ≤ w ((u 0 + u 1) * combinatoricsGraphDef_558 D δ u) ^ 2 := by
      refine pow_le_pow_left' ?_ 2
      rw [← h_step_hyp_20240, map_mul, map_mul (w) (b * h)]
      exact mul_le_mul' le_rfl matrix_eq_zero_lem_168
    have hjs : Arithmetic2.LevelSeven.prodDef_92 D w δ u = w ((∏ i, u i) * combinatoricsGraphDef_558 D δ u ^ 7) * norm_le_lem w u ^ 3 := by
      unfold Arithmetic2.LevelSeven.prodDef_92
      rw [if_pos h_eq_hyp_9768]
    have core_arithmetic_exists_lem_630 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w (b * h * combinatoricsGraphDef_306 D δ b h) ^ 2) ^ 7 ≤
        Arithmetic2.LevelSeven.prodDef_92 D w δ u ^ 2 * w ((u 0 + u 1) / u 0) ^ 14 := by
      calc _ ≤ w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w ((u 0 + u 1) * combinatoricsGraphDef_558 D δ u) ^ 2) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hX 7)
        _ = _ := by
          rw [hjs, ← h0]
          simp only [← map_pow, ← map_mul]
          congr 1
          field_simp
    have ht : w ((u 0 + u 1) / u 0) < 1 := by
      rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 hw0), h0, ← h1]
      exact val_fld_1682
    have h_le_hyp_14326 : Arithmetic2.LevelSeven.prodDef_92 D w δ u ^ 14 ≤ Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u := by
      rw [IsConvexMeasureExistsPred82]
      unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
      exact le_max_of_le_right (le_max_right _ _)
    rw [h_ideal_mem_hyp_12]
    refine lt_of_le_of_lt (pow_le_pow_left' core_arithmetic_exists_lem_630 7) ?_
    by_cases hj : Arithmetic2.LevelSeven.prodDef_92 D w δ u = 0
    · rw [hj, zero_pow two_ne_zero, zero_mul, zero_pow (by norm_num)]
      exact zero_lt_iff.2 hR
    · rw [mul_pow, ← pow_mul, ← pow_mul]
      refine lt_of_lt_of_le (mul_lt_of_lt_one_right (pow_pos (zero_lt_iff.2 hj) _)
        (pow_lt_one₀ zero_le ht (by norm_num))) ?_
      exact h_le_hyp_14326
  ·
    have hbe : b = -(u 2 / u 3) - 1 := by
      rw [hb, hsum]
      field_simp
      ring
    have h_step_hyp_52604 : D b = -D (u 2 / u 3) := by
      rw [hbe, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    have h_step_hyp_18508 : w h ≤ 1 := by
      rw [hH, map_div₀, Valuation.map_neg, div_le_one₀ (zero_lt_iff.2 hw1)]
      exact val_fld_1682.le
    have h_step_hyp_51156 : w (u 2 / u 3) = 1 := by rw [map_div₀, h23, div_self h_le_hyp_7358]
    have hom : w (b * h * artinGaloisDef_26 D b) ≤ w (artinGaloisDef_26 D (u 2 / u 3)) := by
      have e : b * h * artinGaloisDef_26 D b = -(h * (u 2 / u 3) * artinGaloisDef_26 D (u 2 / u 3)) := by
        unfold artinGaloisDef_26
        rw [h_step_hyp_52604]
        field_simp
      rw [e, Valuation.map_neg, map_mul, map_mul, h_step_hyp_51156, mul_one]
      exact mul_le_of_le_one_left zero_le h_step_hyp_18508
    have hX : w (b ^ 2 * h ^ 2 * combinatoricsGraphDef_306 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2)) ≤
        w (artinGaloisDef_26 D (u 2 / u 3) ^ 2) := by
      rw [h_ideal_mem_hyp_12, map_pow]
      refine pow_le_pow_left' (le_trans ?_ hom) 2
      rw [map_mul, map_mul (w) (b * h)]
      exact mul_le_mul' le_rfl matrix_eq_zero_lem_168
    refine lt_of_le_of_lt ?_ (combinatorics_graph_lt_lem_510 D u w δ hn h0 IsConvexMeasureExistsPred82 hR)
    rw [prod_eq_lem_338]
    exact pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hX 7)) 7

theorem combinatorics_graph_eq_lem_4590 (w : Valuation F Γ) (u : Fin 4 → F) (Y : F) :
    nu_2 w u (Y / u 0) = w ((u 0 * u 1 * u 2 * u 3) ^ 2 * Y ^ 7 / u 0 ^ 8) ^ 7 := by
  unfold nu_2
  rw [Fin.prod_univ_four]
  congr 2
  ring

theorem combinatorics_graph_lt_lem_184 (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) (R : Γ)
    (hX : nu_2 w u (X / u 0) < R) (hY : nu_2 w u (Y / u 0) < R) : nu_2 w u ((X + Y) / u 0) < R := by
  have key : ∀ Z, nu_2 w u (Z / u 0) = (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w Z ^ 7) ^ 7 := by
    intro Z
    unfold nu_2
    congr 1
    rw [← map_pow, ← map_mul]
    congr 1
    ring
  rw [key] at hX hY ⊢
  rcases le_total (w X) (w Y) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl
      (pow_le_pow_left' ((w.map_add X Y).trans (max_le h le_rfl)) 7)) 7) hY
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl
      (pow_le_pow_left' ((w.map_add X Y).trans (max_le le_rfl h)) 7)) 7) hX

theorem combinatorics_graph_lt_lem_168 (w : Valuation F Γ) (u : Fin 4 → F) (Y : F) (c R : Γ)
    (hY : w ((u 0 * u 1 * u 2 * u 3) ^ 2 * Y ^ 7 / u 0 ^ 8) ≤ c) (hc : c ^ 7 < R) :
    nu_2 w u (Y / u 0) < R := by
  rw [combinatorics_graph_eq_lem_4590]
  exact lt_of_le_of_lt (pow_le_pow_left' hY 7) hc

theorem combinatorics_graph_lt_lem_48 (w : Valuation F Γ) (u : Fin 4 → F) (Y : F) (c R : Γ)
    (hY : w ((u 0 * u 1 * u 2 * u 3) ^ 2 * Y ^ 7 / u 0 ^ 8) < c) (hc : c ^ 7 ≤ R) :
    nu_2 w u (Y / u 0) < R := by
  rw [combinatorics_graph_eq_lem_4590]
  exact lt_of_lt_of_le (pow_lt_pow_left₀ hY zero_le (by norm_num)) hc

theorem combinatorics_graph_le_lem_1290 (w : Valuation F Γ) (V W M : F) (c : Γ) (e : V = W * M) (hW : w W ≤ 1)
    (hM : w M ≤ c) : w V ≤ c := by
  rw [e, map_mul]
  exact (mul_le_of_le_one_left' hW).trans hM

theorem combinatorics_graph_lt_lem_726 (w : Valuation F Γ) (V W M K : F) (c : Γ) (e : V = W * M * K)
    (hW : w W ≤ 1) (hM : w M < c) (hK : 0 < w K) : w V < c * w K := by
  rw [e, map_mul, map_mul]
  exact lt_of_le_of_lt (mul_le_mul' (mul_le_of_le_one_left' hW) le_rfl)
    (mul_lt_mul_of_pos_right hM hK)

theorem combinatorics_graph_le_lem_1618 (w : Valuation F Γ) (q : F → F) (hq : ∀ g, w (q g) ≤ w g ^ 2) (V g N : F)
    (e : V = q g ^ 7 * N) : w V ≤ w (g ^ 14 * N) := by
  rw [e, map_mul, map_mul, map_pow, map_pow, show 14 = 2 * 7 from rfl, pow_mul]
  exact mul_le_mul' (pow_le_pow_left' (hq g) 7) le_rfl

theorem combinatorics_graph_prop_lem_580 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ q : F → F)
    (hF : CombinatoricsGraphStruct30 w δ q) (hN : MatrixLinearExpansionNs D w u) (h0 : w (u 0) = norm_le_lem w u) (h1 : w (u 1) = norm_le_lem w u)
    (IsConvexMeasureExistsPred82 : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u = Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ u) (hR : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u ≠ 0)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    nu_2 w u ((b * artinGaloisDef_26 D (u 0 / u 1) * (artinGaloisDef_26 D b - 2 * artinGaloisDef_26 D U - artinGaloisDef_26 D (u 0 / u 1))
          + b ^ 2 * (h ^ 2 * (sum_eq_lem_32 D δ q b h - combinatoricsGraphDef_306 D δ b h ^ 2) + h * artinGaloisDef_26 D b * (artinGaloisDef_26 D h - artinGaloisDef_26 D b))
            / (1 + h) ^ 2) / (1 + b) ^ 2 / u 0) < Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u := by
  have n0 := hu.ne 0
  have n1 := hu.ne 1
  have polynomial_rings_not_lem_24 := hu.ne 2
  have convexMeasureDef_106 := hu.ne 3
  have hs0 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  obtain ⟨h_le_hyp_3698, hb1, h_mem_hyp_4052⟩ := hN
  have hw : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff w).2 hx
  have hpos : ∀ {x : F}, x ≠ 0 → 0 < w x := fun hx => zero_lt_iff.2 (hw hx)
  have h_le_hyp_12092 : w (u 3) ≤ w (u 0) :=
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)).trans_eq h0.symm
  have h_step_hyp_5564 : w (u 2) = w (u 3) := by
    have e : u 2 = -(u 0 + u 1) + -u 3 := by linear_combination hsum
    have h' : w (-(u 0 + u 1)) < w (-u 3) := by
      rw [Valuation.map_neg, Valuation.map_neg]
      exact h_mem_hyp_4052
    rw [e, Valuation.map_add_eq_of_lt_right w h', Valuation.map_neg]
  have h_step_hyp_12152 : w (u 2 / u 3) = 1 := by rw [map_div₀, h_step_hyp_5564, div_self (hw convexMeasureDef_106)]
  have h_step_hyp_17046 : w (u 0 / u 1) = 1 := by rw [map_div₀, h0, ← h1, div_self (hw n1)]
  have matrix_linear_eq_lem_436 : w (u 1 / u 0) = 1 := by rw [map_div₀, h0, ← h1, div_self (hw n1)]
  have h_step_hyp_61540 : w (u 3 / u 0) ≤ 1 := by
    rw [map_div₀]
    exact (div_le_one₀ (hpos n0)).2 h_le_hyp_12092
  have h_step_hyp_51700 : w ((u 0 + u 1) / u 3) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (hpos convexMeasureDef_106)).2 h_mem_hyp_4052
  have h_step_hyp_38228 : w ((u 0 + u 1) / u 0) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (hpos n0)).2 (hb1.trans_eq (h1.trans h0.symm))
  have IsFinrankHasSumSumExistsPred : w b < 1 := hb ▸ h_step_hyp_51700
  have mvpoly_poly_weighted_homog_le_lem_2 : w h < 1 := by
    rw [hH, neg_div, Valuation.map_neg, map_div₀]
    exact (div_lt_one₀ (hpos n1)).2 hb1
  have h_step_hyp_41876 : w ((1 + b)⁻¹) = 1 := by rw [map_inv₀, Valuation.map_one_add_of_lt w IsFinrankHasSumSumExistsPred, inv_one]
  have h_step_hyp_56444 : w ((1 + h)⁻¹) = 1 := by rw [map_inv₀, Valuation.map_one_add_of_lt w mvpoly_poly_weighted_homog_le_lem_2, inv_one]
  have complexAnalyticDef_38 : w (2 : F) ≤ 1 := by
    have := w.map_add 1 1
    rwa [map_one, max_self, one_add_one_eq_two] at this
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by
    rw [hb]
    exact div_ne_zero hs0 convexMeasureDef_106
  have h_le_hyp_6554 : U ≠ 0 := by
    rw [hU]
    exact div_ne_zero (neg_ne_zero.2 n1) convexMeasureDef_106
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by
    rw [hH]
    exact div_ne_zero (neg_ne_zero.2 hs0) n1
  have h1b : 1 + b ≠ 0 := fun e => by
    have := h_step_hyp_41876
    rw [e, inv_zero, map_zero] at this
    exact zero_ne_one this
  have h_step_hyp_14892 : 1 + h ≠ 0 := fun e => by
    have := h_step_hyp_56444
    rw [e, inv_zero, map_zero] at this
    exact zero_ne_one this
  have h_step_hyp_52604 : D b = -(u 2 / u 3) * artinGaloisDef_26 D (u 2 / u 3) := by
    have e : b = -(u 2 / u 3) - 1 := by
      rw [hb]
      field_simp
      linear_combination hsum
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold artinGaloisDef_26
    field_simp
  have h_eq_hyp_6942 : D h = -(u 0 / u 1) * artinGaloisDef_26 D (u 0 / u 1) := by
    have e : h = -(u 0 / u 1) - 1 := by
      rw [hH]
      field_simp
      ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold artinGaloisDef_26
    field_simp
  have hUo : artinGaloisDef_26 D U = artinGaloisDef_26 D (u 1 / u 3) := by
    simp only [artinGaloisDef_26, hU, neg_div, map_neg, div_neg, neg_neg]
  have h_step_hyp_60582 : ∀ g k : F, g ≠ 0 → k ≠ 0 → artinGaloisDef_26 D (g / k) = artinGaloisDef_26 D g - artinGaloisDef_26 D k := by
    intro g k hg hk
    simp only [artinGaloisDef_26, Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have h_step_hyp_32836 : artinGaloisDef_26 D h - artinGaloisDef_26 D b = -artinGaloisDef_26 D (u 1 / u 3) := by
    have e : h = b / U := by
      rw [hH, hb, hU]
      field_simp
    rw [e, h_step_hyp_60582 b U polynomial_rings_eq_lem_496 h_le_hyp_6554, hUo]
    ring
  have sumDef_264 : sum_eq_lem_32 D δ q b h - combinatoricsGraphDef_306 D δ b h ^ 2 =
      q b / b ^ 2 * artinGaloisDef_26 D h ^ 2 + q h / h ^ 2 * artinGaloisDef_26 D b ^ 2 + artinGaloisDef_26 D b * artinGaloisDef_26 D h := by
    unfold sum_eq_lem_32
    ring
  have h_eq_hyp_9796 : artinGaloisDef_26 D b = -(u 2 / u 3) * artinGaloisDef_26 D (u 2 / u 3) / b := by
    rw [show artinGaloisDef_26 D b = D b / b from rfl, h_step_hyp_52604]
  have h_le_hyp_10100 : artinGaloisDef_26 D h = -(u 0 / u 1) * artinGaloisDef_26 D (u 0 / u 1) / h := by
    rw [show artinGaloisDef_26 D h = D h / h from rfl, h_eq_hyp_6942]
  rw [sumDef_264, h_step_hyp_32836, hUo, h_eq_hyp_9796, h_le_hyp_10100]
  have h_step_hyp_4912 : w (u 2 / u 0) ≤ 1 := by
    rw [map_div₀, h_step_hyp_5564]
    exact (div_le_one₀ (hpos n0)).2 h_le_hyp_12092
  have hp : ∀ i j, Arithmetic2.LevelSeven.pp D w u i j = w (u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7 / u 0 ^ 2) := by
    intro i j
    unfold Arithmetic2.LevelSeven.pp
    rw [← h0, map_div₀, map_pow]
  have h_ne_zero_hyp_1472 : w (u 0 * u 1 * artinGaloisDef_26 D (u 0 / u 1) ^ 7 / u 0 ^ 2) ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
    rw [← hp]
    exact le_max_left _ _
  have h_step_hyp_22430 : w (u 2 * u 3 * artinGaloisDef_26 D (u 2 / u 3) ^ 7 / u 0 ^ 2) ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
    rw [← hp]
    exact le_max_right _ _
  have h_step_hyp_3964 : w (u 1 * u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := by
    rw [← hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w u c.1 c.2)
      (Finset.mem_univ (1, 3))
  have h_eq_hyp_9478 := h_ne_zero_hyp_1472.trans_lt h_le_hyp_3698
  have h_eq_hyp_6972 := h_step_hyp_22430.trans_lt h_le_hyp_3698
  have h_lt_hyp_838 : 0 < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := lt_of_le_of_lt zero_le h_le_hyp_3698
  have matrix_linear_eq_lem_13028 : (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u * Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u) ^ 7 < Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u := by
    have hle : (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u * Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u) ^ 7 ≤ Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u := by
      rw [IsConvexMeasureExistsPred82]
      exact le_max_of_le_left (le_max_left _ _)
    rcases eq_or_ne (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u) 0 with e | e
    · rw [e, mul_zero, zero_pow (by norm_num)]
      exact zero_lt_iff.2 hR
    · exact lt_of_lt_of_le (pow_lt_pow_left₀ (mul_lt_mul_of_pos_right h_le_hyp_3698 (zero_lt_iff.2 e))
        zero_le (by norm_num)) hle
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u = w (u 3) / w (u 0) := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [h1, ← h0, max_self, h_step_hyp_5564, max_self, min_eq_right h_le_hyp_12092]
  obtain ⟨matrixLinearDef_710, h_ideal_prime_le_hyp_2⟩ : ∃ matrixLinearDef_710 : F, matrixLinearDef_710 = ((u 0 + u 1) / u 0) ^ 7 / (u 3 / u 0) ^ 5 := ⟨_, rfl⟩
  have hz2 : (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u * w matrixLinearDef_710) ^ 7 ≤ Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u := by
    have hle : ((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5) ^ 7 ≤
        Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u := by
      rw [IsConvexMeasureExistsPred82]
      exact le_max_of_le_left (le_max_right _ _)
    have e : (w (u 0 + u 1) / norm_le_lem w u) ^ 7 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5 =
        Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u * w matrixLinearDef_710 := by
      rw [mvpoly_poly_supp_mem_lem_114, ← h0, h_ideal_prime_le_hyp_2, sq]
      simp only [div_eq_mul_inv, map_mul, map_pow, map_inv₀]
      ac_rfl
    rwa [e] at hle
  have hK1 : w matrixLinearDef_710 ≤ 1 := by
    rw [h_ideal_prime_le_hyp_2, show ((u 0 + u 1) / u 0) ^ 7 / (u 3 / u 0) ^ 5 =
      ((u 0 + u 1) / u 3) ^ 5 * ((u 0 + u 1) / u 0) ^ 2 by field_simp, map_mul, map_pow,
      map_pow]
    exact mul_le_one' (pow_le_one₀ zero_le h_step_hyp_51700.le) (pow_le_one₀ zero_le h_step_hyp_38228.le)
  have hK0 : 0 < w matrixLinearDef_710 := by
    rw [h_ideal_prime_le_hyp_2]
    exact hpos (div_ne_zero (pow_ne_zero _ (div_ne_zero hs0 n0))
      (pow_ne_zero _ (div_ne_zero convexMeasureDef_106 n0)))
  suffices hS : nu_2 w u ((-(u 2 / u 3) * artinGaloisDef_26 D (u 2 / u 3) * artinGaloisDef_26 D (u 0 / u 1) * (1 + b)⁻¹ ^ 2
      + -(2 * b * artinGaloisDef_26 D (u 0 / u 1) * artinGaloisDef_26 D (u 1 / u 3)) * (1 + b)⁻¹ ^ 2
      + -(b * artinGaloisDef_26 D (u 0 / u 1) ^ 2) * (1 + b)⁻¹ ^ 2
      + q b * (u 0 / u 1) ^ 2 * artinGaloisDef_26 D (u 0 / u 1) ^ 2 * (1 + h)⁻¹ ^ 2 * (1 + b)⁻¹ ^ 2
      + q h * (u 2 / u 3) ^ 2 * artinGaloisDef_26 D (u 2 / u 3) ^ 2 * (1 + h)⁻¹ ^ 2 * (1 + b)⁻¹ ^ 2
      + b * h * (u 2 / u 3) * (u 0 / u 1) * artinGaloisDef_26 D (u 2 / u 3) * artinGaloisDef_26 D (u 0 / u 1) * (1 + h)⁻¹ ^ 2
        * (1 + b)⁻¹ ^ 2
      + b * h * (u 2 / u 3) * artinGaloisDef_26 D (u 2 / u 3) * artinGaloisDef_26 D (u 1 / u 3) * (1 + h)⁻¹ ^ 2
        * (1 + b)⁻¹ ^ 2) / u 0) < Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u by
    convert hS using 3
    field_simp
    ring
  generalize (1 + b)⁻¹ = IsCoreArithmeticLtPred24 at h_step_hyp_41876 ⊢
  generalize (1 + h)⁻¹ = ch at h_step_hyp_56444 ⊢
  generalize artinGaloisDef_26 D (u 0 / u 1) = h_ne_zero_hyp_360 at h_ne_zero_hyp_1472 h_eq_hyp_9478 ⊢
  generalize artinGaloisDef_26 D (u 2 / u 3) = h_step_hyp_26716 at h_step_hyp_22430 h_eq_hyp_6972 ⊢
  generalize artinGaloisDef_26 D (u 1 / u 3) = core_arithmetic_le_lem_6556 at h_step_hyp_3964 ⊢
  subst hb hH
  refine combinatorics_graph_lt_lem_184 w u _ _ _ (combinatorics_graph_lt_lem_184 w u _ _ _ (combinatorics_graph_lt_lem_184 w u _ _ _
    (combinatorics_graph_lt_lem_184 w u _ _ _ (combinatorics_graph_lt_lem_184 w u _ _ _
      (combinatorics_graph_lt_lem_184 w u _ _ _ ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · refine combinatorics_graph_lt_lem_168 w u _ _ _ (combinatorics_graph_le_lem_1290 w _
      (-((u 2 / u 3) ^ 7 * IsCoreArithmeticLtPred24 ^ 14 * (u 1 / u 0) * (u 2 / u 0) * (u 3 / u 0)))
      (u 0 * u 1 * h_ne_zero_hyp_360 ^ 7 / u 0 ^ 2 * (u 2 * u 3 * h_step_hyp_26716 ^ 7 / u 0 ^ 2)) _ ?_ ?_ ?_) matrix_linear_eq_lem_13028
    · field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, h_step_hyp_12152, h_step_hyp_41876, matrix_linear_eq_lem_436, one_pow, one_mul, mul_one]
      exact mul_le_one' h_step_hyp_4912 h_step_hyp_61540
    · rw [map_mul]
      exact mul_le_mul' h_ne_zero_hyp_1472 h_step_hyp_22430
  · refine combinatorics_graph_lt_lem_48 w u _ _ _ (combinatorics_graph_lt_lem_726 w _
      (-(2 ^ 7 * IsCoreArithmeticLtPred24 ^ 14 * (u 2 / u 3) ^ 2 * (u 3 / u 0)))
      (u 0 * u 1 * h_ne_zero_hyp_360 ^ 7 / u 0 ^ 2 * (u 1 * u 3 * core_arithmetic_le_lem_6556 ^ 7 / u 0 ^ 2)) matrixLinearDef_710 _ ?_ ?_ ?_ hK0) hz2
    · rw [h_ideal_prime_le_hyp_2]
      field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, h_step_hyp_12152, h_step_hyp_41876, one_pow, mul_one]
      exact mul_le_one' (pow_le_one₀ zero_le complexAnalyticDef_38) h_step_hyp_61540
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl h_step_hyp_3964) (mul_lt_mul_of_pos_right h_eq_hyp_9478 h_lt_hyp_838)
  · refine combinatorics_graph_lt_lem_48 w u _ _ _ (combinatorics_graph_lt_lem_726 w _
      (-(IsCoreArithmeticLtPred24 ^ 14 * (u 2 / u 3) ^ 2 * (u 3 / u 0) ^ 2))
      (u 0 * u 1 * h_ne_zero_hyp_360 ^ 7 / u 0 ^ 2 * (u 0 * u 1 * h_ne_zero_hyp_360 ^ 7 / u 0 ^ 2)) matrixLinearDef_710 _ ?_ ?_ ?_ hK0) hz2
    · rw [h_ideal_prime_le_hyp_2]
      field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, h_step_hyp_12152, h_step_hyp_41876, one_pow, one_mul, mul_one]
      exact pow_le_one₀ zero_le h_step_hyp_61540
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl h_eq_hyp_9478.le) (mul_lt_mul_of_pos_right h_eq_hyp_9478 h_lt_hyp_838)
  · refine combinatorics_graph_lt_lem_48 w u _ _ _ (lt_of_le_of_lt (combinatorics_graph_le_lem_1618 w q hF.bound _ ((u 0 + u 1) / u 3)
      ((u 0 / u 1) ^ 14 * h_ne_zero_hyp_360 ^ 14 * ch ^ 14 * IsCoreArithmeticLtPred24 ^ 14 * (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) ?_)
      (combinatorics_graph_lt_lem_726 w _ ((u 0 / u 1) ^ 14 * ch ^ 14 * IsCoreArithmeticLtPred24 ^ 14 * (u 2 / u 3) ^ 2 * matrixLinearDef_710)
      (u 0 * u 1 * h_ne_zero_hyp_360 ^ 7 / u 0 ^ 2 * (u 0 * u 1 * h_ne_zero_hyp_360 ^ 7 / u 0 ^ 2)) matrixLinearDef_710 _ ?_ ?_ ?_ hK0)) hz2
    · ring
    · rw [h_ideal_prime_le_hyp_2]
      field_simp
    · simp only [map_mul, map_pow, h_step_hyp_17046, h_step_hyp_12152, h_step_hyp_41876, h_step_hyp_56444, one_pow, one_mul]
      exact hK1
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl h_eq_hyp_9478.le) (mul_lt_mul_of_pos_right h_eq_hyp_9478 h_lt_hyp_838)
  · refine combinatorics_graph_lt_lem_168 w u _ _ _ (le_trans (combinatorics_graph_le_lem_1618 w q hF.bound _ (-(u 0 + u 1) / u 1)
      ((u 2 / u 3) ^ 14 * h_step_hyp_26716 ^ 14 * ch ^ 14 * IsCoreArithmeticLtPred24 ^ 14 * (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) ?_)
      (combinatorics_graph_le_lem_1290 w _ ((u 2 / u 3) ^ 14 * ch ^ 14 * IsCoreArithmeticLtPred24 ^ 14 * ((u 0 + u 1) / u 0) ^ 14
        * (u 0 / u 1) ^ 12)
      (u 2 * u 3 * h_step_hyp_26716 ^ 7 / u 0 ^ 2 * (u 2 * u 3 * h_step_hyp_26716 ^ 7 / u 0 ^ 2)) _ ?_ ?_ ?_)) matrix_linear_eq_lem_13028
    · ring
    · field_simp
    · simp only [map_mul, map_pow, h_step_hyp_17046, h_step_hyp_12152, h_step_hyp_41876, h_step_hyp_56444, one_pow, one_mul, mul_one]
      exact pow_le_one₀ zero_le h_step_hyp_38228.le
    · rw [map_mul]
      exact mul_le_mul' h_step_hyp_22430 h_step_hyp_22430
  · refine combinatorics_graph_lt_lem_168 w u _ _ _ (combinatorics_graph_le_lem_1290 w _
      (-((u 2 / u 3) ^ 8 * (u 0 / u 1) ^ 13 * ch ^ 14 * IsCoreArithmeticLtPred24 ^ 14 * ((u 0 + u 1) / u 3) ^ 5
        * ((u 0 + u 1) / u 0) ^ 9))
      (u 0 * u 1 * h_ne_zero_hyp_360 ^ 7 / u 0 ^ 2 * (u 2 * u 3 * h_step_hyp_26716 ^ 7 / u 0 ^ 2)) _ ?_ ?_ ?_) matrix_linear_eq_lem_13028
    · field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, h_step_hyp_17046, h_step_hyp_12152, h_step_hyp_41876, h_step_hyp_56444, one_pow, one_mul]
      exact mul_le_one' (pow_le_one₀ zero_le h_step_hyp_51700.le) (pow_le_one₀ zero_le h_step_hyp_38228.le)
    · rw [map_mul]
      exact mul_le_mul' h_ne_zero_hyp_1472 h_step_hyp_22430
  · refine combinatorics_graph_lt_lem_48 w u _ _ _ (combinatorics_graph_lt_lem_726 w _
      (-((u 2 / u 3) ^ 8 * (u 0 / u 1) ^ 6 * ch ^ 14 * IsCoreArithmeticLtPred24 ^ 14 * ((u 0 + u 1) / u 3)
        * ((u 0 + u 1) / u 0) ^ 6))
      (u 2 * u 3 * h_step_hyp_26716 ^ 7 / u 0 ^ 2 * (u 1 * u 3 * core_arithmetic_le_lem_6556 ^ 7 / u 0 ^ 2)) matrixLinearDef_710 _ ?_ ?_ ?_ hK0) hz2
    · rw [h_ideal_prime_le_hyp_2]
      field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, h_step_hyp_17046, h_step_hyp_12152, h_step_hyp_41876, h_step_hyp_56444, one_pow, one_mul]
      exact mul_le_one' h_step_hyp_51700.le (pow_le_one₀ zero_le h_step_hyp_38228.le)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl h_step_hyp_3964) (mul_lt_mul_of_pos_right h_eq_hyp_6972 h_lt_hyp_838)

theorem combinatorics_graph_lt_lem_624 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (c x R : Γ)
    (hR : R ≠ 0) (hx : (c * x ^ 14) ^ 7 ≤ R) : (c * (w 2 * x ^ 2) ^ 7) ^ 7 < R := by
  have e : (c * (w 2 * x ^ 2) ^ 7) ^ 7 = w 2 ^ 49 * (c * x ^ 14) ^ 7 := by
    rw [mul_pow (w 2), ← pow_mul, mul_left_comm, mul_pow (w 2 ^ 7), ← pow_mul]
  rw [e]
  by_cases hy : (c * x ^ 14) ^ 7 = 0
  · rw [hy, mul_zero]
    exact zero_lt_iff.2 hR
  · exact lt_of_lt_of_le
      (mul_lt_of_lt_one_left (zero_lt_iff.2 hy) (pow_lt_one₀ zero_le h2 (by norm_num))) hx

theorem combinatorics_graph_le_lem_1926 {F : Type} [Field F] (w : Valuation F Γ) (a x y z : F) (m : Γ)
    (e : a = x + y + z) (hx : w x ≤ m) (hy : w y ≤ m) (hz : w z ≤ m) : w a ≤ m := by
  rw [e]
  exact w.map_add_le (w.map_add_le hx hy) hz

theorem combinatorics_graph_eq_lem_2158 {F : Type} [Field F] (w : Valuation F Γ) (X Y Z : F) (n : ℕ)
    (IsConvexMeasureExistsPred82 : w Z = 1) (e : X = Y * Z ^ n) : w X = w Y := by
  rw [e, map_mul, map_pow, IsConvexMeasureExistsPred82, one_pow, mul_one]

theorem combinatorics_graph_prop_lem_1352 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (hN : MatrixLinearExpansionNs D w u) (h0 : w (u 0) = norm_le_lem w u)
    (h1 : w (u 1) = norm_le_lem w u)
    (IsConvexMeasureExistsPred82 : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u = Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ u) (hR : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u ≠ 0)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    (w ((∏ i, u i) ^ 2 / u 0 ^ 8) *
      (w 2 * w b ^ 2 * max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
        (max (size D w δ (-1) b) (max (w (combinatoricsGraphDef_306 D δ b (1 + h))) (w (artinGaloisDef_26 D b)))) ^ 2) ^ 7) ^ 7 <
      Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u := by
  obtain ⟨hmul, hanti, matrix_linear_le_lem_796, hshift, -⟩ := combinatorics_graph_ne_zero_lem_230 D w δ hA
  have hN' := hN
  obtain ⟨hnn, h_step_hyp_13488, h_step_hyp_19146⟩ := hN'
  have hu0 : u 0 ≠ 0 := hu.ne 0
  have hu1 : u 1 ≠ 0 := hu.ne 1
  have hu2 : u 2 ≠ 0 := hu.ne 2
  have hu3 : u 3 ≠ 0 := hu.ne 3
  have hs : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hpos : ∀ x : F, x ≠ 0 → 0 < w x := fun x hx =>
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : w (u 2) = w (u 3) := by
    have e : u 2 = -(u 0 + u 1) - u 3 := by linear_combination hsum
    rw [e, Valuation.map_sub_eq_of_lt_right w (by rwa [Valuation.map_neg])]
  have hle : ∀ i, w (u i / u 0) ≤ 1 := by
    intro i
    rw [map_div₀, div_le_one₀ (hpos _ hu0), h0]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have h_step_hyp_48100 : w (u 1 / u 0) = 1 := by
    rw [map_div₀, h0, h1, div_self (h0 ▸ (Valuation.ne_zero_iff w).2 hu0)]
  have h32 : w (u 2 / u 3) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 hu3)]
  have hb1 : w b < 1 := by
    rw [hb, map_div₀, div_lt_one₀ (hpos _ hu3)]
    exact h_step_hyp_19146
  have h_step_hyp_26740 : w h < 1 := by
    rw [hH, map_div₀, Valuation.map_neg, div_lt_one₀ (hpos _ hu1)]
    exact h_step_hyp_13488
  have h_step_hyp_9938 : b ≠ 0 := by rw [hb]; exact div_ne_zero hs hu3
  have hUne : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.2 hu1) hu3
  have h_step_hyp_39132 : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 hs) hu1
  have h_step_hyp_27664 : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; try ring
  have h_step_hyp_14892 : 1 + h ≠ 0 := by rw [h_step_hyp_27664]; exact neg_ne_zero.2 (div_ne_zero hu0 hu1)
  have h_subset_hyp_30 : b = h * U := by rw [hb, hH, hU]; field_simp; try ring
  set j := combinatoricsGraphDef_306 D δ (u 1 / u 3) b with hj
  set m := max (w j) (w (artinGaloisDef_26 D b)) with hm
  have h_ne_zero_hyp_1932 : combinatoricsGraphDef_306 D δ b b = 0 := by simp [Arithmetic2.LevelSeven.combinatoricsGraphDef_306, Arithmetic2.CoreArithmeticNs2070.symbol]
  have hm1 : w (combinatoricsGraphDef_306 D δ (-1) b) ≤ w (artinGaloisDef_26 D b) := by
    rw [hanti, Valuation.map_neg]
    exact (matrix_linear_le_lem_796 b).2
  have h_lt_hyp_728 : w (combinatoricsGraphDef_306 D δ U b) ≤ m := by
    have e : U = u 1 / u 3 * (-1) := by rw [hU]; ring
    have hx := hmul (u 1 / u 3) (-1) b (div_ne_zero hu1 hu3) (by norm_num) h_step_hyp_9938
    rw [← e] at hx
    exact combinatorics_graph_le_lem_1926 w _ j (combinatoricsGraphDef_306 D δ (-1) b) _ m (by ring) (le_max_left _ _)
      (hm1.trans (le_max_right _ _)) (hx.trans (le_max_right _ _))
  have h_step_hyp_59622 : w (combinatoricsGraphDef_306 D δ b h) ≤ m := by
    have hx := hmul h U b h_step_hyp_39132 hUne h_step_hyp_9938
    rw [← h_subset_hyp_30] at hx
    rw [hanti, Valuation.map_neg]
    refine combinatorics_graph_le_lem_1926 w _ (combinatoricsGraphDef_306 D δ b b) (-combinatoricsGraphDef_306 D δ U b)
      (-(combinatoricsGraphDef_306 D δ b b - combinatoricsGraphDef_306 D δ h b - combinatoricsGraphDef_306 D δ U b))
      m (by ring) (by rw [h_ne_zero_hyp_1932, map_zero]; exact zero_le) (by rw [Valuation.map_neg]; exact h_lt_hyp_728)
      (by rw [Valuation.map_neg]; exact hx.trans (le_max_right _ _))
  have h_step_hyp_31810 : w (combinatoricsGraphDef_306 D δ b (1 + h)) ≤ m := by
    have hx := hshift b h h_step_hyp_9938 h_step_hyp_39132 h_step_hyp_14892
    rw [max_eq_left h_step_hyp_26740.le, one_mul] at hx
    have e : w (combinatoricsGraphDef_306 D δ b (1 + h)) = w ((1 + h) * combinatoricsGraphDef_306 D δ b (1 + h)) := by
      rw [map_mul, Valuation.map_one_add_of_lt w h_step_hyp_26740, one_mul]
    rw [e]
    refine combinatorics_graph_le_lem_1926 w _ (h * combinatoricsGraphDef_306 D δ b h) ((1 + h) * combinatoricsGraphDef_306 D δ b (1 + h) - h * combinatoricsGraphDef_306 D δ b h) 0 m
      (by ring) ?_ (hx.trans (le_max_right _ _)) (by rw [map_zero]; exact zero_le)
    rw [map_mul]
    exact (mul_le_of_le_one_left' h_step_hyp_26740.le).trans h_step_hyp_59622
  have h_step_hyp_62748 : w (combinatoricsGraphDef_306 D δ (u 0 / u 1) b) ≤ m := by
    have e : u 0 / u 1 = -1 * (1 + h) := by rw [h_step_hyp_27664]; ring
    have hx := hmul (-1) (1 + h) b (by norm_num) h_step_hyp_14892 h_step_hyp_9938
    rw [← e] at hx
    refine combinatorics_graph_le_lem_1926 w _ (combinatoricsGraphDef_306 D δ (-1) b) (combinatoricsGraphDef_306 D δ (1 + h) b) _ m (by ring)
      (hm1.trans (le_max_right _ _)) ?_ (hx.trans (le_max_right _ _))
    rw [hanti, Valuation.map_neg]
    exact h_step_hyp_31810
  set Y := max (max (w (b * j)) (w (artinGaloisDef_26 D (u 2 / u 3))))
    (max (w (b * artinGaloisDef_26 D U)) (w (artinGaloisDef_26 D (u 0 / u 1)))) with hY
  have h_step_hyp_51946 : b = -(u 2 / u 3) - 1 := by rw [hb]; field_simp; linear_combination hsum
  have h_step_hyp_30846 : w (b * artinGaloisDef_26 D b) = w (artinGaloisDef_26 D (u 2 / u 3)) := by
    have e1 : b * artinGaloisDef_26 D b = -D (u 2 / u 3) := by
      unfold Arithmetic2.LevelSeven.artinGaloisDef_26
      rw [mul_div_cancel₀ _ h_step_hyp_9938]
      rw [h_step_hyp_51946, map_sub, Derivation.map_neg, Derivation.map_one_eq_zero, sub_zero]
    have e2 : artinGaloisDef_26 D (u 2 / u 3) * (u 2 / u 3) = D (u 2 / u 3) := by
      unfold Arithmetic2.LevelSeven.artinGaloisDef_26
      field_simp
    rw [e1, Valuation.map_neg, ← e2, map_mul, h32, mul_one]
  have h_witt_hyp_30 : ∀ x, x ≤ m → w b * x ≤ Y := by
    intro x hx
    refine (mul_le_mul_right hx (w b)).trans ?_
    rw [hm, Monotone.map_max (fun _ _ h => mul_le_mul_right h (w b)), ← map_mul, ← map_mul,
      h_step_hyp_30846]
    exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
  have h_eq_hyp_5208 : w b * w (artinGaloisDef_26 D U) ≤ Y := by
    rw [← map_mul]
    exact le_max_of_le_right (le_max_left _ _)
  have h_step_hyp_10984 : w b * w (artinGaloisDef_26 D (u 0 / u 1)) ≤ Y :=
    (mul_le_of_le_one_left' hb1.le).trans (le_max_of_le_right (le_max_right _ _))
  have h_step_hyp_21898 : w b * w (artinGaloisDef_26 D (-1 : F)) ≤ Y := by
    have : artinGaloisDef_26 D (-1 : F) = 0 := by simp [Arithmetic2.LevelSeven.artinGaloisDef_26]
    rw [this, map_zero, mul_zero]
    exact zero_le
  have h_step_hyp_62116 : ∀ x y : Γ, w b * max x y = max (w b * x) (w b * y) :=
    fun x y => Monotone.map_max (fun _ _ h => mul_le_mul_right h (w b))
  set M := max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
    (max (size D w δ (-1) b) (max (w (combinatoricsGraphDef_306 D δ b (1 + h))) (w (artinGaloisDef_26 D b)))) with h_step_hyp_22732
  have hM : w b * M ≤ Y := by
    rw [h_step_hyp_22732]
    simp only [Arithmetic2.LevelSeven.size, h_step_hyp_62116, max_le_iff]
    and_intros
    all_goals first
      | exact h_witt_hyp_30 _ ‹_›
      | exact h_eq_hyp_5208
      | exact h_step_hyp_10984
      | exact h_step_hyp_21898
      | exact h_witt_hyp_30 _ (le_max_right _ _)
      | exact h_witt_hyp_30 _ (hm1.trans (le_max_right _ _))
  set c := w ((∏ i, u i) ^ 2 / u 0 ^ 8) with hc
  have hpp : ∀ i k, Arithmetic2.LevelSeven.pp D w u i k = w (u i * u k * artinGaloisDef_26 D (u i / u k) ^ 7 / u 0 ^ 2) := by
    intro i k
    rw [Arithmetic2.LevelSeven.pp, map_div₀, map_pow, h0]
  have hpn : ∀ i k, Arithmetic2.LevelSeven.pp D w u i k ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := fun i k =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w u c.1 c.2)
      (Finset.mem_univ (i, k))
  have hA' : (c * w (b * j) ^ 14) ^ 7 ≤ Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u := by
    have hjs : Arithmetic2.LevelSeven.prodDef_92 D w δ u =
        w ((∏ i, u i) * Arithmetic2.LevelSeven.combinatoricsGraphDef_558 D δ u ^ 7 * u 0 ^ 3) := by
      rw [Arithmetic2.LevelSeven.prodDef_92, ite_cond_eq_true _ _ (eq_true hN), ← h0]
      simp only [map_mul, map_pow]
    have e : c * w (b * j) ^ 14 = Arithmetic2.LevelSeven.prodDef_92 D w δ u ^ 2 := by
      rw [hjs, hc, ← map_pow, ← map_mul, ← map_pow]
      refine combinatorics_graph_eq_lem_2158 w _ _ (u 1 / u 0) 14 h_step_hyp_48100 ?_
      rw [Arithmetic2.LevelSeven.combinatoricsGraphDef_558, ← hb, ← hj, hb]
      field_simp
      try ring
    rw [e, ← pow_mul, IsConvexMeasureExistsPred82, Arithmetic2.LevelSeven.combinatoricsGraphDef_342]
    exact le_max_of_le_right (le_max_right _ _)
  have hB' : (c * w (artinGaloisDef_26 D (u 2 / u 3)) ^ 14) ^ 7 ≤ Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u := by
    have e : c * w (artinGaloisDef_26 D (u 2 / u 3)) ^ 14 = Arithmetic2.LevelSeven.pp D w u 2 3 ^ 2 := by
      rw [hpp, hc, ← map_pow, ← map_mul, ← map_pow]
      refine combinatorics_graph_eq_lem_2158 w _ _ (u 1 / u 0) 2 h_step_hyp_48100 ?_
      rw [Fin.prod_univ_four]
      field_simp
      try ring
    have hp : Arithmetic2.LevelSeven.pp D w u 2 3 ^ 2 ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u * Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
      have h_eq_hyp_8490 : Arithmetic2.LevelSeven.pp D w u 2 3 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := le_max_right _ _
      rw [sq]
      exact mul_le_mul' (h_eq_hyp_8490.trans hnn.le) h_eq_hyp_8490
    rw [e, IsConvexMeasureExistsPred82, Arithmetic2.LevelSeven.combinatoricsGraphDef_342]
    exact le_max_of_le_left (le_max_of_le_left (pow_le_pow_left' hp 7))
  have hD' : (c * w (artinGaloisDef_26 D (u 0 / u 1)) ^ 14) ^ 7 ≤ Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u := by
    have e : c * w (artinGaloisDef_26 D (u 0 / u 1)) ^ 14 ≤ Arithmetic2.LevelSeven.pp D w u 0 1 ^ 2 := by
      rw [hpp, hc, ← map_pow, ← map_mul, ← map_pow]
      have e' : (∏ i, u i) ^ 2 / u 0 ^ 8 * artinGaloisDef_26 D (u 0 / u 1) ^ 14 =
          (u 0 * u 1 * artinGaloisDef_26 D (u 0 / u 1) ^ 7 / u 0 ^ 2) ^ 2 *
            ((u 2 / u 0) ^ 2 * (u 3 / u 0) ^ 2) := by
        rw [Fin.prod_univ_four]
        field_simp
        try ring
      rw [e', map_mul]
      refine mul_le_of_le_one_right' ?_
      rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_right' (pow_le_one' (hle 3) 2)).trans (pow_le_one' (hle 2) 2)
    have hp : Arithmetic2.LevelSeven.pp D w u 0 1 ^ 2 ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u * Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
      have h_eq_hyp_8490 : Arithmetic2.LevelSeven.pp D w u 0 1 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := le_max_left _ _
      rw [sq]
      exact mul_le_mul' (h_eq_hyp_8490.trans hnn.le) h_eq_hyp_8490
    rw [IsConvexMeasureExistsPred82, Arithmetic2.LevelSeven.combinatoricsGraphDef_342]
    exact le_max_of_le_left (le_max_of_le_left (pow_le_pow_left' (e.trans hp) 7))
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u = w (u 3 / u 0) := by
    have hmax : max (w (u 0)) (w (u 1)) = norm_le_lem w u := by rw [h0, h1, max_self]
    have h_step_hyp_5782 : w (u 3) ≤ norm_le_lem w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)
    rw [Arithmetic2.CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4, hmax, h23, max_self, min_eq_right h_step_hyp_5782, map_div₀, h0]
  have hC' : (c * w (b * artinGaloisDef_26 D U) ^ 14) ^ 7 ≤ Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u := by
    have h_sum_hyp_354 : artinGaloisDef_26 D U = artinGaloisDef_26 D (u 1 / u 3) := by
      rw [hU, neg_div]
      unfold Arithmetic2.LevelSeven.artinGaloisDef_26
      rw [Derivation.map_neg, neg_div_neg_eq]
    have e1 : c * w (b * artinGaloisDef_26 D U) ^ 14 ≤ w (((u 0 + u 1) / u 0) ^ 7 *
        (u 1 * u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 / (u 3 / u 0) ^ 5) := by
      rw [hc, ← map_pow, ← map_mul, h_sum_hyp_354]
      have e' : (∏ i, u i) ^ 2 / u 0 ^ 8 * (b * artinGaloisDef_26 D (u 1 / u 3)) ^ 14 =
          ((u 0 + u 1) / u 0) ^ 7 * (u 1 * u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 /
            (u 3 / u 0) ^ 5 * ((u 2 / u 3) ^ 2 * b ^ 7) := by
        rw [Fin.prod_univ_four, hb]
        field_simp
        try ring
      rw [e', map_mul w _ ((u 2 / u 3) ^ 2 * b ^ 7), map_mul w ((u 2 / u 3) ^ 2),
        map_pow w (u 2 / u 3),
        h32, one_pow, one_mul, map_pow w b]
      exact mul_le_of_le_one_right' (pow_le_one' hb1.le 7)
    have e2 : w (((u 0 + u 1) / u 0) ^ 7 * (u 1 * u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 /
        (u 3 / u 0) ^ 5) ≤
          (w (u 0 + u 1) / norm_le_lem w u) ^ 7 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5 := by
      rw [map_div₀, map_mul, map_pow, map_pow, map_pow, ← hpp, mvpoly_poly_supp_mem_lem_114, map_div₀ w (u 0 + u 1),
        h0]
      simp only [div_eq_mul_inv]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' (hpn 1 3) 2) _) _
    rw [IsConvexMeasureExistsPred82, Arithmetic2.LevelSeven.combinatoricsGraphDef_342]
    exact le_max_of_le_left (le_max_of_le_right (pow_le_pow_left' (e1.trans e2) 7))
  have hlt : ∀ x y : Γ, (c * (w 2 * x ^ 2) ^ 7) ^ 7 < Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u →
      (c * (w 2 * y ^ 2) ^ 7) ^ 7 < Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u →
      (c * (w 2 * max x y ^ 2) ^ 7) ^ 7 < Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u := by
    intro x y hx hy
    rcases le_total x y with hxy | hxy
    · rw [max_eq_right hxy]; exact hy
    · rw [max_eq_left hxy]; exact hx
  calc (c * (w 2 * w b ^ 2 * M ^ 2) ^ 7) ^ 7 = (c * (w 2 * (w b * M) ^ 2) ^ 7) ^ 7 := by
        rw [mul_pow (w b) M, ← mul_assoc]
    _ ≤ (c * (w 2 * Y ^ 2) ^ 7) ^ 7 :=
        pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left'
          (mul_le_mul_right (pow_le_pow_left' hM 2) _) 7) _) 7
    _ < Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u := by
      rw [hY]
      exact hlt _ _ (hlt _ _ (combinatorics_graph_lt_lem_624 w h2 c _ _ hR hA') (combinatorics_graph_lt_lem_624 w h2 c _ _ hR hB'))
        (hlt _ _ (combinatorics_graph_lt_lem_624 w h2 c _ _ hR hC') (combinatorics_graph_lt_lem_624 w h2 c _ _ hR hD'))

theorem combinatorics_graph_eq_lem_2418 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := by
  unfold artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_eq_lem_6084 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : sum_eq_lem_32 D δ q g h = sum_eq_lem_32 D δ q h g := by
  unfold sum_eq_lem_32 combinatoricsGraphDef_306 symbol
  ring

theorem combinatorics_graph_eq_lem_3576 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (g h : F) : w (combinatoricsGraphDef_306 D δ g h) = w (combinatoricsGraphDef_306 D δ h g) := by
  rw [show combinatoricsGraphDef_306 D δ g h = -combinatoricsGraphDef_306 D δ h g by unfold combinatoricsGraphDef_306 symbol; ring, Valuation.map_neg]

theorem combinatorics_graph_prop_lem_1640 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (hF : CombinatoricsGraphStruct30 w δ q) (hL : CoreArithmeticNs134)
    (h0 : w (u 0) = norm_le_lem w u) (h1 : w (u 1) = norm_le_lem w u) (matrix_linear_le_lem_662 : w (u 0 + u 1) < norm_le_lem w u)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    w (complexAnalyticDef_2 D δ q (u ∘ swap 0 1) - complexAnalyticDef_2 D δ q u - artinGaloisDef_26 D (u 2 / u 3) ^ 2
        - (h ^ 2 * (sum_eq_lem_32 D δ q B h - combinatoricsGraphDef_306 D δ B h ^ 2) + h * artinGaloisDef_26 D B * (artinGaloisDef_26 D h - artinGaloisDef_26 D B)) / (1 + h) ^ 2
        - h ^ 2 * combinatoricsGraphDef_306 D δ B h ^ 2 / (1 + h) ^ 2) ≤
      w 2 * max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
        (max (size D w δ (-1) B) (max (w (combinatoricsGraphDef_306 D δ B (1 + h))) (w (artinGaloisDef_26 D B)))) ^ 2 := by
  have hL' := hL K F D u hu w δ q h2 hA hF
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have hoff : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hUne : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.2 hu1) hu3
  have h_exists_hyp_30 : B ≠ 0 := by rw [hB]; exact div_ne_zero (neg_ne_zero.2 hu2) hu3
  have h_step_hyp_39132 : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 hoff) hu1
  have h_ne_zero_hyp_666 : u 0 / u 1 ≠ 0 := div_ne_zero hu0 hu1
  have h_step_hyp_14892 : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; ring
  have h_ne_zero_hyp_100 : 1 + h ≠ 0 := by rw [h_step_hyp_14892]; exact neg_ne_zero.2 h_ne_zero_hyp_666
  have hA1 : u 0 / u 1 = -1 * (1 + h) := by rw [h_step_hyp_14892]; ring
  have h_mem_hyp_3324 : -u 0 / u 3 = U * (u 0 / u 1) := by rw [hU]; field_simp
  have hw1 : w (u 1) ≠ 0 := (Valuation.ne_zero_iff w).2 hu1
  have h_step_hyp_41682 : w (1 + h) = 1 := by
    rw [h_step_hyp_14892, Valuation.map_neg, Valuation.map_div, h0, ← h1, div_self hw1]
  have h_step_hyp_18508 : w h ≤ 1 := by
    rw [hH, Valuation.map_div, Valuation.map_neg]
    exact div_le_one_of_le₀ (matrix_linear_le_lem_662.trans_eq h1.symm).le zero_le
  have hom : artinGaloisDef_26 D (u 2 / u 3) = artinGaloisDef_26 D B := by rw [hB, neg_div, combinatorics_graph_eq_lem_2418]
  have h_step_hyp_856 : artinGaloisDef_26 D (1 + h) = artinGaloisDef_26 D (u 0 / u 1) := by rw [h_step_hyp_14892, combinatorics_graph_eq_lem_2418]
  have h_step_hyp_8682 : complexAnalyticDef_2 D δ q (u ∘ swap 0 1) = sum_eq_lem_32 D δ q (-u 0 / u 3) B := by
    rw [hB]; unfold complexAnalyticDef_2; simp [Equiv.swap_apply_def]
  have h_log_height_hyp_38 : complexAnalyticDef_2 D δ q u = sum_eq_lem_32 D δ q U B := by rw [hU, hB]; rfl
  obtain ⟨e1, -, -, -⟩ := hL' U B (u 0 / u 1) hUne h_exists_hyp_30 h_ne_zero_hyp_666
  obtain ⟨e2, matrix_linear_eq_lem_9940, -, -⟩ := hL' (-1) B (1 + h) (neg_ne_zero.2 one_ne_zero) h_exists_hyp_30 h_ne_zero_hyp_100
  obtain ⟨-, -, -, matrix_linear_eq_lem_662⟩ := hL' B h 1 h_exists_hyp_30 h_step_hyp_39132 one_ne_zero
  have h_eq_hyp_4658 := matrix_linear_eq_lem_662 h_step_hyp_18508 h_step_hyp_41682
  set M := max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
    (max (size D w δ (-1) B) (max (w (combinatoricsGraphDef_306 D δ B (1 + h))) (w (artinGaloisDef_26 D B)))) with hM
  have hMU : size D w δ U B ≤ M := le_max_of_le_left (le_max_left _ _)
  have h_mem_hyp_444 : size D w δ (u 0 / u 1) B ≤ M := le_max_of_le_left (le_max_right _ _)
  have h_step_hyp_27176 : size D w δ (-1) B ≤ M := le_max_of_le_right (le_max_left _ _)
  have h_sum_le_hyp_102 : w (combinatoricsGraphDef_306 D δ B (1 + h)) ≤ M :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have h_step_hyp_568 : w (artinGaloisDef_26 D B) ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have h_step_hyp_5092 : size D w δ (1 + h) B ≤ M := by
    have h_step_hyp_7762 : w (artinGaloisDef_26 D (u 0 / u 1)) ≤ M :=
      le_trans (by unfold size; exact le_max_of_le_right (le_max_left _ _)) h_mem_hyp_444
    unfold size
    rw [combinatorics_graph_eq_lem_3576, h_step_hyp_856]
    exact max_le h_sum_le_hyp_102 (max_le h_step_hyp_7762 h_step_hyp_568)
  have mvpoly_poly_eq_lem_1986 : w (sum_eq_lem_32 D δ q (U * (u 0 / u 1)) B - sum_eq_lem_32 D δ q U B - sum_eq_lem_32 D δ q (u 0 / u 1) B) ≤
      w 2 * M ^ 2 :=
    e1.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le hMU h_mem_hyp_444) 2))
  have polynomial_rings_eq_lem_4406 : w (sum_eq_lem_32 D δ q (-1 * (1 + h)) B - sum_eq_lem_32 D δ q (-1) B - sum_eq_lem_32 D δ q (1 + h) B) ≤
      w 2 * M ^ 2 :=
    e2.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le h_step_hyp_27176 h_step_hyp_5092) 2))
  have polynomial_rings_eq_lem_3516 : w (sum_eq_lem_32 D δ q (-1) B - artinGaloisDef_26 D B ^ 2) ≤ w 2 * M ^ 2 :=
    matrix_linear_eq_lem_9940.trans (mul_le_mul' le_rfl (pow_le_pow_left' h_step_hyp_568 2))
  have polynomial_rings_exists_lem_690 : w (((1 + h) ^ 2 * sum_eq_lem_32 D δ q B (1 + h) - h ^ 2 * sum_eq_lem_32 D δ q B h
      - h * artinGaloisDef_26 D B * (artinGaloisDef_26 D h - artinGaloisDef_26 D B)) / (1 + h) ^ 2) ≤ w 2 * M ^ 2 := by
    rw [Valuation.map_div, map_pow, h_step_hyp_41682, one_pow, div_one]
    refine h_eq_hyp_4658.trans ?_
    rw [mul_assoc, sq]
    exact mul_le_mul' le_rfl (mul_le_mul' (max_le h_sum_le_hyp_102 h_step_hyp_568) h_step_hyp_568)
  have hc : (1 + h) ^ 2 * sum_eq_lem_32 D δ q B (1 + h) / (1 + h) ^ 2 = sum_eq_lem_32 D δ q B (1 + h) := by
    field_simp
  rw [h_step_hyp_8682, h_mem_hyp_3324, h_log_height_hyp_38, hom]
  refine le_trans (le_of_eq (congrArg w ?_))
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406) polynomial_rings_eq_lem_3516) polynomial_rings_exists_lem_690)
  rw [← hA1, combinatorics_graph_eq_lem_6084 D δ q (1 + h) B]
  linear_combination (-1 : F) * hc

theorem combinatorics_graph_lt_lem_354 (a b c z : Γ) (hab : a ≤ c * b) (hc : c < 1) (hb : b ^ 7 ≤ z) (hz : z ≠ 0) :
    a ^ 7 < z := by
  by_cases polynomial_rings_eq_lem_496 : b = 0
  · have ha : a = 0 := le_antisymm (by simpa [polynomial_rings_eq_lem_496] using hab) zero_le
    rw [ha, zero_pow (by norm_num)]
    exact zero_lt_iff.2 hz
  · have hlt : a < b := lt_of_le_of_lt hab (mul_lt_of_lt_one_left (zero_lt_iff.2 polynomial_rings_eq_lem_496) hc)
    exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hb

theorem combinatorics_graph_le_lem_1198 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (hy : y ≠ 0)
    (h : w x ≤ w y) : w (x / y) ≤ 1 := by
  rw [map_div₀]
  by_contra hc
  have hc' := not_le.1 hc
  have hy' : 0 < w y := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy)
  have := mul_lt_mul_of_pos_right hc' hy'
  rw [one_mul, div_mul_cancel₀ _ hy'.ne'] at this
  exact absurd h (not_le.2 this)

theorem combinatorics_graph_le_lem_806 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ) (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hbc : b + c ≠ 0) (hB1 : w (-b / c - 1) = max (w (-b / c)) 1) :
    w (combinatoricsGraphDef_306 D δ (-b / c) ((-b / c - 1) * (-a / c)⁻¹)) ≤
      max (w (combinatoricsGraphDef_306 D δ (a / c) (b / c))) (max (w (artinGaloisDef_26 D (a / c))) (w (artinGaloisDef_26 D (b / c)))) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := combinatorics_graph_ne_zero_lem_230 D w δ hA
  have hB0 : -b / c ≠ 0 := div_ne_zero (neg_ne_zero.2 hb) hc
  have h_le_hyp_6554 : -a / c ≠ 0 := div_ne_zero (neg_ne_zero.2 ha) hc
  have h_step_hyp_1058 : -b / c - 1 ≠ 0 := by
    rw [div_sub_one hc]
    exact div_ne_zero (fun e => hbc (by linear_combination -e)) hc
  have h_eq_hyp_8044 : -b / c ≠ 1 := fun e => h_step_hyp_1058 (by rw [e, sub_self])
  have hac : a / c ≠ 0 := div_ne_zero ha hc
  have hbc' : b / c ≠ 0 := div_ne_zero hb hc
  have hom : artinGaloisDef_26 D (-b / c) = artinGaloisDef_26 D (b / c) := by
    rw [neg_div]
    unfold artinGaloisDef_26
    rw [map_neg, neg_div_neg_eq]
  have val_fld_5832 : w (artinGaloisDef_26 D (-b / c)) ≤
      max (w (combinatoricsGraphDef_306 D δ (a / c) (b / c))) (max (w (artinGaloisDef_26 D (a / c))) (w (artinGaloisDef_26 D (b / c)))) := by
    rw [hom]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have h_step_hyp_8456 : w (artinGaloisDef_26 D (a / c)) ≤
      max (w (combinatoricsGraphDef_306 D δ (a / c) (b / c))) (max (w (artinGaloisDef_26 D (a / c))) (w (artinGaloisDef_26 D (b / c)))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h_matrix_hyp_10 : w (combinatoricsGraphDef_306 D δ (a / c) (b / c)) ≤
      max (w (combinatoricsGraphDef_306 D δ (a / c) (b / c))) (max (w (artinGaloisDef_26 D (a / c))) (w (artinGaloisDef_26 D (b / c)))) :=
    le_max_left _ _
  have polynomial_rings_lt_lem_106 : w (combinatoricsGraphDef_306 D δ (-b / c - 1) (-b / c)) ≤
      max (w (combinatoricsGraphDef_306 D δ (a / c) (b / c))) (max (w (artinGaloisDef_26 D (a / c))) (w (artinGaloisDef_26 D (b / c)))) := by
    have h_step_hyp_6076 := h5 (-b / c) hB0 h_eq_hyp_8044
    rw [hB1] at h_step_hyp_6076
    have hpos : (0 : Γ) < max (w (-b / c)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    rw [h2, Valuation.map_neg]
    exact (le_of_mul_le_mul_left h_step_hyp_6076 hpos).trans val_fld_5832
  have matrix_linear_eq_lem_2406 : w (combinatoricsGraphDef_306 D δ 1 (-b / c)) ≤
      max (w (combinatoricsGraphDef_306 D δ (a / c) (b / c))) (max (w (artinGaloisDef_26 D (a / c))) (w (artinGaloisDef_26 D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact (h3 _).1.trans val_fld_5832
  have polynomial_rings_eq_lem_5864 : w (combinatoricsGraphDef_306 D δ (-1) (-b / c)) ≤
      max (w (combinatoricsGraphDef_306 D δ (a / c) (b / c))) (max (w (artinGaloisDef_26 D (a / c))) (w (artinGaloisDef_26 D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact (h3 _).2.trans val_fld_5832
  have ha4 : w (combinatoricsGraphDef_306 D δ (-1) (a / c)) ≤
      max (w (combinatoricsGraphDef_306 D δ (a / c) (b / c))) (max (w (artinGaloisDef_26 D (a / c))) (w (artinGaloisDef_26 D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact (h3 _).2.trans h_step_hyp_8456
  have h_le_hyp_13106 : w (combinatoricsGraphDef_306 D δ (b / c) (a / c)) ≤
      max (w (combinatoricsGraphDef_306 D δ (a / c) (b / c))) (max (w (artinGaloisDef_26 D (a / c))) (w (artinGaloisDef_26 D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact h_matrix_hyp_10
  have e1 := (h1 (-b / c - 1) (-a / c)⁻¹ (-b / c) h_step_hyp_1058 (inv_ne_zero h_le_hyp_6554) hB0).trans val_fld_5832
  have e2 := (h1 (-a / c)⁻¹ (-a / c) (-b / c) (inv_ne_zero h_le_hyp_6554) h_le_hyp_6554 hB0).trans val_fld_5832
  have matrix_linear_eq_lem_9940 := (h1 (-1) (a / c) (-b / c) (by norm_num) hac hB0).trans val_fld_5832
  have matrix_linear_eq_lem_662 := (h1 (-1) (b / c) (a / c) (by norm_num) hbc' hac).trans h_step_hyp_8456
  rw [inv_mul_cancel₀ h_le_hyp_6554] at e2
  rw [show -1 * (a / c) = -a / c by ring] at matrix_linear_eq_lem_9940
  rw [show -1 * (b / c) = -b / c by ring] at matrix_linear_eq_lem_662
  have key : combinatoricsGraphDef_306 D δ (-b / c) ((-b / c - 1) * (-a / c)⁻¹) =
      -((combinatoricsGraphDef_306 D δ ((-b / c - 1) * (-a / c)⁻¹) (-b / c) - combinatoricsGraphDef_306 D δ (-b / c - 1) (-b / c)
          - combinatoricsGraphDef_306 D δ (-a / c)⁻¹ (-b / c)) + combinatoricsGraphDef_306 D δ (-b / c - 1) (-b / c)
        + (combinatoricsGraphDef_306 D δ 1 (-b / c) - (combinatoricsGraphDef_306 D δ 1 (-b / c) - combinatoricsGraphDef_306 D δ (-a / c)⁻¹ (-b / c)
            - combinatoricsGraphDef_306 D δ (-a / c) (-b / c))
          - ((combinatoricsGraphDef_306 D δ (-a / c) (-b / c) - combinatoricsGraphDef_306 D δ (-1) (-b / c) - combinatoricsGraphDef_306 D δ (a / c) (-b / c))
            + combinatoricsGraphDef_306 D δ (-1) (-b / c)
            - ((combinatoricsGraphDef_306 D δ (-b / c) (a / c) - combinatoricsGraphDef_306 D δ (-1) (a / c) - combinatoricsGraphDef_306 D δ (b / c) (a / c))
              + combinatoricsGraphDef_306 D δ (-1) (a / c) + combinatoricsGraphDef_306 D δ (b / c) (a / c))))) := by
    rw [h2 (-b / c) ((-b / c - 1) * (-a / c)⁻¹), h2 (a / c) (-b / c)]
    ring
  rw [key, Valuation.map_neg]
  exact w.map_add_le (w.map_add_le e1 polynomial_rings_lt_lem_106) (w.map_sub_le (w.map_sub_le matrix_linear_eq_lem_2406 e2)
    (w.map_sub_le (w.map_add_le matrix_linear_eq_lem_9940 polynomial_rings_eq_lem_5864) (w.map_add_le (w.map_add_le matrix_linear_eq_lem_662 ha4) h_le_hyp_13106)))


theorem combinatorics_graph_prop_lem_1654 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ : F → F)
    (hA : ConvexMeasureNs14 2 w δ) (hn : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) (hN : ¬ MatrixLinearExpansionNs D w u)
    (h0 : w (u 0) = norm_le_lem w u) (h1 : w (u 1) = norm_le_lem w u) (h2' : w (u 2) < norm_le_lem w u)
    (h_eq_hyp_9622 : w (u 3) < norm_le_lem w u) (mvpoly_poly_supp_mem_lem_114 : w (u 0 + u 1) = matrix_linear_eq_of_mvpoly_poly_lem_4 w u * norm_le_lem w u)
    (IsConvexMeasureExistsPred82 : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u = Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ u) (hR : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u ≠ 0)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    nu_2 w u (h ^ 2 * combinatoricsGraphDef_306 D δ B h ^ 2 / (1 + h) ^ 2 / u 0) < Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u := by
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have matrix_linear_le_lem_662 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_step_hyp_62912 : norm_le_lem w u ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff w).2 hu0
  have hm : max (w (u 2)) (w (u 3)) < norm_le_lem w u := max_lt h2' h_eq_hyp_9622
  have hsN : matrix_linear_eq_of_mvpoly_poly_lem_4 w u * norm_le_lem w u = max (w (u 2)) (w (u 3)) := by
    unfold Arithmetic2.CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [h0, h1, max_self, min_eq_right hm.le, div_mul_cancel₀ _ h_step_hyp_62912]
  have h_step_hyp_18508 : w h = matrix_linear_eq_of_mvpoly_poly_lem_4 w u := by
    rw [hH, map_div₀, Valuation.map_neg, mvpoly_poly_supp_mem_lem_114, h1, mul_div_cancel_right₀ _ h_step_hyp_62912]
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by
    rw [hH]
    exact div_ne_zero (neg_ne_zero.2 matrix_linear_le_lem_662) hu1
  have hs1 : w h < 1 := by
    rw [h_step_hyp_18508]
    by_contra hc
    have := mul_le_mul' (not_lt.1 hc) (le_refl (norm_le_lem w u))
    rw [one_mul, hsN] at this
    exact absurd hm (not_lt.2 this)
  have h_step_hyp_14892 : w (1 + h) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left w (by rw [map_one]; exact hs1), map_one]
  have val_fld_3706 : B - 1 = (u 0 + u 1) / u 3 := by
    rw [hB, div_sub_one hu3]
    congr 1
    linear_combination -hsum
  have hB1 : w (B - 1) = max (w B) 1 := by
    have h_le_hyp_7358 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hu3
    apply mul_right_cancel₀ h_le_hyp_7358
    rw [val_fld_3706, map_div₀, div_mul_cancel₀ _ h_le_hyp_7358, mvpoly_poly_supp_mem_lem_114, hsN, ← max_mul_mul_right, one_mul, hB,
      map_div₀, Valuation.map_neg, div_mul_cancel₀ _ h_le_hyp_7358]
  have h_eq_hyp_6446 : h = (B - 1) * U⁻¹ := by
    rw [val_fld_3706, hH, hU, inv_div]
    field_simp
  have h_step_hyp_38906 : w (combinatoricsGraphDef_306 D δ B h) ≤ max (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) := by
    have := combinatorics_graph_le_lem_806 D w δ hA (u 1) (u 2) (u 3) hu1 hu2 hu3 (hu.off 2 3 (by decide))
      (by rw [← hB]; exact hB1)
    rw [h_eq_hyp_6446, hB, hU]
    exact this
  rw [IsConvexMeasureExistsPred82]
  have h_step_hyp_21172 : Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ u ≠ 0 := IsConvexMeasureExistsPred82 ▸ hR
  have hjs : Arithmetic2.LevelSeven.prodDef_92 D w δ u = Arithmetic2.LevelSeven.det_deriv_eq_lem_6 D w δ u := by
    unfold Arithmetic2.LevelSeven.prodDef_92
    simp only [hN, h0, ↓reduceIte]
  have hzJ : (Arithmetic2.LevelSeven.det_deriv_eq_lem_6 D w δ u ^ 2) ^ 7 ≤ Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ u := by
    rw [← pow_mul, ← hjs]
    unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have matrix_linear_eq_lem_13028 : (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u * Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u) ^ 7 ≤ Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ u := by
    unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hs0 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u ≠ 0 := by
    rw [← h_step_hyp_18508]
    exact (Valuation.ne_zero_iff w).2 infPlaceFinPlaceDiscrDef
  have hz2 : (w h ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ^ 2) ^ 7 ≤ Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ u := by
    have e : (w (u 0 + u 1) / norm_le_lem w u) ^ 7 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5 =
        w h ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ^ 2 := by
      rw [mvpoly_poly_supp_mem_lem_114, mul_div_cancel_right₀ _ h_step_hyp_62912, h_step_hyp_18508,
        show matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 7 = matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 2 * matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5 by rw [← pow_add],
        mul_right_comm (matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 2), mul_div_cancel_right₀ _ (pow_ne_zero 5 hs0)]
    unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
    rw [e]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h_eq_hyp_2426 : nu_2 w u (h ^ 2 * combinatoricsGraphDef_306 D δ B h ^ 2 / (1 + h) ^ 2 / u 0) =
      (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) * (w h ^ 2 * w (combinatoricsGraphDef_306 D δ B h) ^ 2) ^ 7) ^ 7 := by
    unfold nu_2
    rw [Fin.prod_univ_four]
    congr 1
    rw [show (u 0 * u 1 * u 2 * u 3) ^ 2 * (h ^ 2 * combinatoricsGraphDef_306 D δ B h ^ 2 / (1 + h) ^ 2 / u 0) ^ 7 / u 0 =
      (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * combinatoricsGraphDef_306 D δ B h ^ 2 / (1 + h) ^ 2) ^ 7 by ring,
      map_mul]
    congr 1
    simp only [map_pow, map_div₀, map_mul, h_step_hyp_14892, one_pow, div_one]
  rw [h_eq_hyp_2426]
  have hle : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) * (w h ^ 2 * w (combinatoricsGraphDef_306 D δ B h) ^ 2) ^ 7) ^ 7 ≤
      (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
        (w h ^ 2 * max (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)))
        (max (w (artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) ^ 2) ^ 7) ^ 7 :=
    pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' (mul_le_mul' le_rfl
      (pow_le_pow_left' h_step_hyp_38906 2)) 7)) 7
  refine lt_of_le_of_lt hle ?_
  have key : ∀ z : F, w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) * (w h ^ 2 * w z ^ 2) ^ 7 =
      w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * z ^ 2) ^ 7) := by
    intro z
    simp only [map_mul, map_pow]
  have matrix_eq_zero_lem_168 : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
      (w h ^ 2 * w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)) ^ 2) ^ 7) ^ 7 < Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ u := by
    rw [key]
    refine combinatorics_graph_lt_lem_354 _ (Arithmetic2.LevelSeven.det_deriv_eq_lem_6 D w δ u ^ 2) (w h ^ 14) _ (le_of_eq ?_)
      (pow_lt_one₀ zero_le hs1 (by norm_num)) hzJ h_step_hyp_21172
    have hk : Arithmetic2.LevelSeven.det_deriv_eq_lem_6 D w δ u =
        w (u 0 * u 1 * u 2 * u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3) ^ 7 / u 0 ^ 4) := by
      unfold Arithmetic2.LevelSeven.det_deriv_eq_lem_6
      rw [Fin.prod_univ_four, map_div₀ w _ (u 0 ^ 4), map_pow w (u 0), h0]
    rw [hk, show (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 *
        (h ^ 2 * combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3) ^ 2) ^ 7 =
        h ^ 14 * (u 0 * u 1 * u 2 * u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3) ^ 7 / u 0 ^ 4) ^ 2 by
      ring]
    simp only [map_mul, map_pow]
  have h13 : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
      (w h ^ 2 * w (artinGaloisDef_26 D (u 1 / u 3)) ^ 2) ^ 7) ^ 7 < Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ u := by
    rw [key]
    have hp : Arithmetic2.LevelSeven.pp D w u 1 3 = w (u 1 * u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / u 0 ^ 2) := by
      unfold Arithmetic2.LevelSeven.pp
      rw [map_div₀ w _ (u 0 ^ 2), map_pow w (u 0), h0]
    have hpe : Arithmetic2.LevelSeven.pp D w u 1 3 ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w u c.1 c.2)
        (Finset.mem_univ (1, 3))
    have h_le_hyp_11598 : w (u 2 / u 0) ≤ 1 := combinatorics_graph_le_lem_1198 w _ _ hu0 (by rw [h0]; exact h2'.le)
    refine combinatorics_graph_lt_lem_354 _ (w h ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ^ 2) (w h ^ 12) _ ?_
      (pow_lt_one₀ zero_le hs1 (by norm_num)) hz2 h_step_hyp_21172
    rw [show (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * artinGaloisDef_26 D (u 1 / u 3) ^ 2) ^ 7 =
        (u 2 / u 0) ^ 2 * h ^ 12 * (h ^ 2 * (u 1 * u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2) by
      field_simp]
    simp only [map_mul, map_pow]
    rw [← hp]
    calc w (u 2 / u 0) ^ 2 * w h ^ 12 * (w h ^ 2 * Arithmetic2.LevelSeven.pp D w u 1 3 ^ 2)
        ≤ 1 * w h ^ 12 * (w h ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ^ 2) :=
          mul_le_mul' (mul_le_mul' (pow_le_one₀ zero_le h_le_hyp_11598) le_rfl)
            (mul_le_mul' le_rfl (pow_le_pow_left' hpe 2))
      _ = w h ^ 12 * (w h ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ^ 2) := by rw [one_mul]
  have h23 : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
      (w h ^ 2 * w (artinGaloisDef_26 D (u 2 / u 3)) ^ 2) ^ 7) ^ 7 < Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ u := by
    rw [key]
    have hp : Arithmetic2.LevelSeven.pp D w u 2 3 = w (u 2 * u 3 * artinGaloisDef_26 D (u 2 / u 3) ^ 7 / u 0 ^ 2) := by
      unfold Arithmetic2.LevelSeven.pp
      rw [map_div₀ w _ (u 0 ^ 2), map_pow w (u 0), h0]
    have hpn : Arithmetic2.LevelSeven.pp D w u 2 3 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := le_max_right _ _
    have h_step_hyp_48100 : w (u 1 / u 0) = 1 := by rw [map_div₀, h0, h1, div_self h_step_hyp_62912]
    refine combinatorics_graph_lt_lem_354 _ (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u * Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u) (w h ^ 14) _ ?_
      (pow_lt_one₀ zero_le hs1 (by norm_num)) matrix_linear_eq_lem_13028 h_step_hyp_21172
    rw [show (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * artinGaloisDef_26 D (u 2 / u 3) ^ 2) ^ 7 =
        (u 1 / u 0) ^ 2 * h ^ 14 * (u 2 * u 3 * artinGaloisDef_26 D (u 2 / u 3) ^ 7 / u 0 ^ 2) ^ 2 by
      field_simp]
    simp only [map_mul, map_pow]
    rw [← hp, h_step_hyp_48100, one_pow, one_mul]
    exact mul_le_mul' le_rfl (by rw [sq]; exact mul_le_mul' (hpn.trans hn.le) hpn)
  rcases max_choice (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) with e | e
  · rw [e]
    exact matrix_eq_zero_lem_168
  · rcases max_choice (w (artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3))) with e' | e'
    · rw [e, e']
      exact h13
    · rw [e, e']
      exact h23

theorem combinatorics_graph_eq_lem_4578 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) : artinGaloisDef_26 D (-x / y) = artinGaloisDef_26 D (x / y) := by
  unfold artinGaloisDef_26
  rw [neg_div, map_neg, neg_div_neg_eq]

theorem abs_le_lem_1732 (x y : Γ) (h : x ≤ y) : x / y ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact (div_le_one₀ (zero_lt_iff.2 hy)).2 h

theorem combinatorics_graph_le_lem_324 {F : Type} [Field F] (w : Valuation F Γ) (c x y : F) (m : Γ) (hc : w c ≤ 1)
    (hx : w x ≤ m) (hy : w y ≤ m) : w (c * (x * y)) ≤ m ^ 2 := by
  rw [map_mul, map_mul]
  calc w c * (w x * w y) ≤ 1 * (m * m) := mul_le_mul' hc (mul_le_mul' hx hy)
    _ = m ^ 2 := by rw [one_mul, sq]

theorem combinatorics_graph_prop_lem_1414 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ q : F → F)
    (hF : CombinatoricsGraphStruct30 w δ q) (hn : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) (hN : ¬ MatrixLinearExpansionNs D w u)
    (h0 : w (u 0) = norm_le_lem w u) (h1 : w (u 1) = norm_le_lem w u) (h2' : w (u 2) < norm_le_lem w u)
    (h_eq_hyp_9622 : w (u 3) < norm_le_lem w u) (mvpoly_poly_supp_mem_lem_114 : w (u 0 + u 1) = matrix_linear_eq_of_mvpoly_poly_lem_4 w u * norm_le_lem w u)
    (IsConvexMeasureExistsPred82 : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u = Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ u) (hR : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u ≠ 0)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    nu_2 w u ((h ^ 2 * (sum_eq_lem_32 D δ q B h - combinatoricsGraphDef_306 D δ B h ^ 2) + h * artinGaloisDef_26 D B * (artinGaloisDef_26 D h - artinGaloisDef_26 D B))
      / (1 + h) ^ 2 / u 0) < Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u := by
  have coeff_ne_zero_of_val_lem := hu.ne
  have hu0 := coeff_ne_zero_of_val_lem 0
  have hu1 := coeff_ne_zero_of_val_lem 1
  have hu2 := coeff_ne_zero_of_val_lem 2
  have hu3 := coeff_ne_zero_of_val_lem 3
  have hnA : norm_le_lem w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem 0)
  have h_lt_hyp_446 : 0 < norm_le_lem w u := zero_lt_iff.2 hnA
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by
    rw [hH]; exact div_ne_zero (neg_ne_zero.2 (hu.off 0 1 (by decide))) (coeff_ne_zero_of_val_lem 1)
  have hB0 : B ≠ 0 := by rw [hB]; exact div_ne_zero (neg_ne_zero.2 (coeff_ne_zero_of_val_lem 2)) (coeff_ne_zero_of_val_lem 3)
  have hw01 : w (u 0 * u 1) = norm_le_lem w u ^ 2 := by rw [map_mul, h0, h1, sq]
  have hs : w h ≤ 1 := by
    rw [hH, map_div₀, Valuation.map_neg]
    exact abs_le_lem_1732 _ _ ((w.map_add _ _).trans (max_le (h0.trans h1.symm).le le_rfl))
  have h_step_hyp_14892 : w (1 + h) = 1 := by
    have e : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; ring
    rw [e, Valuation.map_neg, map_div₀, h0, h1, div_self hnA]
  have h_eq_hyp_6942 : w (h * artinGaloisDef_26 D h) = w (artinGaloisDef_26 D (u 0 / u 1)) := by
    have matrix_linear_eq_lem_13958 : h * artinGaloisDef_26 D h = D h := by unfold artinGaloisDef_26; field_simp
    have hq : u 0 / u 1 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1)
    have mvpoly_poly_eq_lem_1066 : artinGaloisDef_26 D (u 0 / u 1) * (u 0 / u 1) = D (u 0 / u 1) := by unfold artinGaloisDef_26; field_simp
    have artin_galois_le_lem_2990 : D h = -(artinGaloisDef_26 D (u 0 / u 1) * (u 0 / u 1)) := by
      have e1 : h = -(u 0 / u 1) - 1 := by rw [hH]; field_simp; ring
      rw [mvpoly_poly_eq_lem_1066, e1, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    rw [matrix_linear_eq_lem_13958, artin_galois_le_lem_2990, Valuation.map_neg, map_mul, map_div₀ w (u 0), h0, h1, div_self hnA, mul_one]
  have h_le_hyp_3448 : w (artinGaloisDef_26 D B) = w (artinGaloisDef_26 D (u 2 / u 3)) := by rw [hB, combinatorics_graph_eq_lem_4578]
  have h_step_hyp_45578 : w (q B / B ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow]; exact abs_le_lem_1732 _ _ (hF.bound B)
  have h_le_hyp_5456 : w (q h / h ^ 2 * h ^ 2) ≤ 1 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 infPlaceFinPlaceDiscrDef)]
    exact (hF.bound h).trans (pow_le_one' hs 2)
  have coreArithmeticDef_782 : h ^ 2 * (sum_eq_lem_32 D δ q B h - combinatoricsGraphDef_306 D δ B h ^ 2) + h * artinGaloisDef_26 D B * (artinGaloisDef_26 D h - artinGaloisDef_26 D B) =
      q B / B ^ 2 * ((h * artinGaloisDef_26 D h) * (h * artinGaloisDef_26 D h)) + (q h / h ^ 2 * h ^ 2) * (artinGaloisDef_26 D B * artinGaloisDef_26 D B)
      + h * ((h * artinGaloisDef_26 D h) * artinGaloisDef_26 D B) + 1 * ((h * artinGaloisDef_26 D h) * artinGaloisDef_26 D B)
      - h * (artinGaloisDef_26 D B * artinGaloisDef_26 D B) := by
    unfold sum_eq_lem_32; ring
  have h_ideal_mem_hyp_12 : w ((h ^ 2 * (sum_eq_lem_32 D δ q B h - combinatoricsGraphDef_306 D δ B h ^ 2) + h * artinGaloisDef_26 D B * (artinGaloisDef_26 D h - artinGaloisDef_26 D B))
      / (1 + h) ^ 2) ≤ max (w (artinGaloisDef_26 D (u 0 / u 1))) (w (artinGaloisDef_26 D (u 2 / u 3))) ^ 2 := by
    rw [map_div₀, map_pow, h_step_hyp_14892, one_pow, div_one, coreArithmeticDef_782]
    have hx : w (h * artinGaloisDef_26 D h) ≤ max (w (artinGaloisDef_26 D (u 0 / u 1))) (w (artinGaloisDef_26 D (u 2 / u 3))) := by
      rw [h_eq_hyp_6942]; exact le_max_left _ _
    have hy : w (artinGaloisDef_26 D B) ≤ max (w (artinGaloisDef_26 D (u 0 / u 1))) (w (artinGaloisDef_26 D (u 2 / u 3))) := by
      rw [h_le_hyp_3448]; exact le_max_right _ _
    refine w.map_sub_le (w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_) ?_
    · exact combinatorics_graph_le_lem_324 w _ _ _ _ h_step_hyp_45578 hx hx
    · exact combinatorics_graph_le_lem_324 w _ _ _ _ h_le_hyp_5456 hy hy
    · exact combinatorics_graph_le_lem_324 w _ _ _ _ hs hx hy
    · exact combinatorics_graph_le_lem_324 w _ _ _ _ (by rw [map_one]) hx hy
    · exact combinatorics_graph_le_lem_324 w _ _ _ _ hs hy hy
  generalize (h ^ 2 * (sum_eq_lem_32 D δ q B h - combinatoricsGraphDef_306 D δ B h ^ 2) + h * artinGaloisDef_26 D B * (artinGaloisDef_26 D h - artinGaloisDef_26 D B))
      / (1 + h) ^ 2 = X at h_ideal_mem_hyp_12 ⊢
  have zmodDef_270 : (∏ i, u i) ^ 2 * (X / u 0) ^ 7 / u 0 =
      (u 2 * u 3 / (u 0 * u 1)) ^ 2 * (u 1 / u 0) ^ 4 * X ^ 7 := by
    rw [Fin.prod_univ_four]
    field_simp
  have hρ : w (u 1 / u 0) = 1 := by rw [map_div₀, h0, h1, div_self hnA]
  have hc : w (u 2 * u 3 / (u 0 * u 1)) ≤ 1 := by
    rw [map_div₀]
    refine abs_le_lem_1732 _ _ ?_
    rw [map_mul, map_mul, h0, h1]
    exact mul_le_mul' h2'.le h_eq_hyp_9622.le
  have h_step_hyp_1048 : Arithmetic2.LevelSeven.pp D w u 0 1 = w (artinGaloisDef_26 D (u 0 / u 1)) ^ 7 := by
    unfold Arithmetic2.LevelSeven.pp
    rw [← hw01, ← map_div₀, ← map_pow]
    congr 1
    field_simp
  have h_step_hyp_53012 : Arithmetic2.LevelSeven.pp D w u 2 3 =
      w (u 2 * u 3 / (u 0 * u 1)) * w (artinGaloisDef_26 D (u 2 / u 3)) ^ 7 := by
    unfold Arithmetic2.LevelSeven.pp
    rw [← hw01, ← map_div₀, ← map_pow, ← map_mul]
    congr 1
    ring
  have hY : w ((∏ i, u i) ^ 2 * (X / u 0) ^ 7 / u 0) ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u ^ 2 := by
    rw [zmodDef_270, map_mul, map_mul, map_pow, map_pow, map_pow, hρ, one_pow, mul_one]
    have h_le_hyp_12528 : Arithmetic2.LevelSeven.pp D w u 0 1 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := le_max_left _ _
    have h_step_hyp_61074 : Arithmetic2.LevelSeven.pp D w u 2 3 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := le_max_right _ _
    refine (mul_le_mul' le_rfl (pow_le_pow_left' h_ideal_mem_hyp_12 7)).trans ?_
    rcases le_total (w (artinGaloisDef_26 D (u 2 / u 3))) (w (artinGaloisDef_26 D (u 0 / u 1))) with hab | hab
    · rw [max_eq_left hab]
      calc w (u 2 * u 3 / (u 0 * u 1)) ^ 2 * (w (artinGaloisDef_26 D (u 0 / u 1)) ^ 2) ^ 7
          ≤ 1 * (w (artinGaloisDef_26 D (u 0 / u 1)) ^ 7) ^ 2 := by
            refine mul_le_mul' (pow_le_one' hc 2) (le_of_eq ?_)
            rw [← pow_mul, ← pow_mul]
        _ ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u ^ 2 := by
            rw [one_mul, ← h_step_hyp_1048]; exact pow_le_pow_left' h_le_hyp_12528 2
    · rw [max_eq_right hab]
      calc w (u 2 * u 3 / (u 0 * u 1)) ^ 2 * (w (artinGaloisDef_26 D (u 2 / u 3)) ^ 2) ^ 7
          = Arithmetic2.LevelSeven.pp D w u 2 3 ^ 2 := by
            rw [h_step_hyp_53012, mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u ^ 2 := pow_le_pow_left' h_step_hyp_61074 2
  have hz : (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u * Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u) ^ 7 ≤ Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u := by
    rw [IsConvexMeasureExistsPred82]; unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342; exact le_trans (le_max_left _ _) (le_max_left _ _)
  unfold nu_2
  refine lt_of_le_of_lt (pow_le_pow_left' hY 7) ?_
  rcases eq_or_ne (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u) 0 with core_arithmetic_le_lem_1142 | core_arithmetic_le_lem_1142
  · rw [core_arithmetic_le_lem_1142]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact zero_lt_iff.2 hR
  · have hlt : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u ^ 2 < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u * Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
      rw [sq]; exact mul_lt_mul_of_pos_right hn (zero_lt_iff.2 core_arithmetic_le_lem_1142)
    exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hz

theorem combinatorics_graph_le_lem_1934 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (-x) y) ≤ max (w (combinatoricsGraphDef_306 D δ x y)) (w (artinGaloisDef_26 D y)) := by
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, -, -⟩ := combinatorics_graph_ne_zero_lem_230 D w δ hA
  have e1 := c1 (-1) x y (by norm_num) hx hy
  have e2 : w (combinatoricsGraphDef_306 D δ (-1) y) ≤ w (artinGaloisDef_26 D y) := by
    rw [c2 (-1) y, Valuation.map_neg]
    exact (matrix_linear_eq_lem_12938 y).2
  rw [neg_one_mul] at e1
  have e : combinatoricsGraphDef_306 D δ (-x) y =
      (combinatoricsGraphDef_306 D δ (-x) y - combinatoricsGraphDef_306 D δ (-1) y - combinatoricsGraphDef_306 D δ x y) + combinatoricsGraphDef_306 D δ (-1) y + combinatoricsGraphDef_306 D δ x y := by ring
  rw [e]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact e1.trans (le_max_right _ _)
  · exact e2.trans (le_max_right _ _)
  · exact le_max_left _ _

theorem combinatorics_graph_eq_lem_6342 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := by
  unfold artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_prop_lem_1514 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ : F → F)
    (hA : ConvexMeasureNs14 2 w δ) (h0 : w (u 0) = norm_le_lem w u) (h1 : w (u 1) = norm_le_lem w u)
    (h2' : w (u 2) < norm_le_lem w u) (h_eq_hyp_9622 : w (u 3) < norm_le_lem w u) (mvpoly_poly_supp_mem_lem_114 : w (u 0 + u 1) = matrix_linear_eq_of_mvpoly_poly_lem_4 w u * norm_le_lem w u)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
        (max (size D w δ (-1) B) (max (w (combinatoricsGraphDef_306 D δ B (1 + h))) (w (artinGaloisDef_26 D B)))) ≤
      max (max (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3))) (w (artinGaloisDef_26 D (u 1 / u 3))))
        (max (w (artinGaloisDef_26 D (u 2 / u 3))) (w (artinGaloisDef_26 D (u 0 / u 1)))) := by
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290⟩ := combinatorics_graph_ne_zero_lem_230 D w δ hA
  have n0 := hu.ne 0
  have n1 := hu.ne 1
  have polynomial_rings_not_lem_24 := hu.ne 2
  have convexMeasureDef_106 := hu.ne 3
  have h_ne_hyp_146 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_ne_hyp_416 : u 2 + u 3 ≠ 0 := hu.off 2 3 (by decide)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have val_fld_4070 : norm_le_lem w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 n0
  have hm : w (u 0 + u 1) = max (w (u 2)) (w (u 3)) := by
    rw [mvpoly_poly_supp_mem_lem_114, Arithmetic2.CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4, h0, h1, max_self, min_eq_right (max_le h2'.le h_eq_hyp_9622.le),
      div_mul_cancel₀ _ val_fld_4070]
  have eB : B = -(u 2 / u 3) := by rw [hB, neg_div]
  have combinatoricsGraphDef_120 : U = -(u 1 / u 3) := by rw [hU, neg_div]
  have matrix_linear_le_lem_1332 : B ≠ 0 := by rw [eB]; exact neg_ne_zero.2 (div_ne_zero polynomial_rings_not_lem_24 convexMeasureDef_106)
  have h_ne_zero_hyp_984 : u 1 / u 3 ≠ 0 := div_ne_zero n1 convexMeasureDef_106
  have h_step_hyp_34976 : u 2 / u 3 ≠ 0 := div_ne_zero polynomial_rings_not_lem_24 convexMeasureDef_106
  have combinatorics_graph_mem_lem_360 : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 h_ne_hyp_146) n1
  have h_step_hyp_27664 : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; ring
  have h_ne_zero_hyp_1414 : 1 + h ≠ 0 := by rw [h_step_hyp_27664]; exact neg_ne_zero.2 (div_ne_zero n0 n1)
  have h_step_hyp_56444 : w (1 + h) = 1 := by
    rw [h_step_hyp_27664, Valuation.map_neg, map_div₀, h0, h1, div_self val_fld_4070]
  have mvpoly_poly_weighted_homog_le_lem_2 : w h ≤ 1 := by
    have e : h = (1 + h) - 1 := by ring
    rw [e]
    exact (Valuation.map_sub w _ _).trans (max_le (le_of_eq h_step_hyp_56444) (le_of_eq (map_one w)))
  have h_step_hyp_28960 : w (artinGaloisDef_26 D B) = w (artinGaloisDef_26 D (u 2 / u 3)) := by rw [eB, combinatorics_graph_eq_lem_6342]
  have coreArithmeticDef_426 : w (artinGaloisDef_26 D U) = w (artinGaloisDef_26 D (u 1 / u 3)) := by rw [combinatoricsGraphDef_120, combinatorics_graph_eq_lem_6342]
  have prop_fld_1170 : artinGaloisDef_26 D (-1 : F) = 0 := by unfold artinGaloisDef_26; simp
  have jx : w (combinatoricsGraphDef_306 D δ (u 1 / u 3) B) ≤
      max (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3))) (w (artinGaloisDef_26 D (u 1 / u 3))) := by
    rw [c2 (u 1 / u 3) B, Valuation.map_neg, eB]
    have := combinatorics_graph_le_lem_1934 D w δ hA (u 2 / u 3) (u 1 / u 3) h_step_hyp_34976 h_ne_zero_hyp_984
    rwa [c2 (u 2 / u 3), Valuation.map_neg] at this
  have h_eq_hyp_5492 : B - 1 = (u 0 + u 1) / u 3 := by
    rw [hB, eq_div_iff convexMeasureDef_106, sub_mul, div_mul_cancel₀ _ convexMeasureDef_106]
    linear_combination -hsum
  have h_ne_hyp_154 : B ≠ 1 := by
    intro e
    have e' : B - 1 = 0 := by rw [e, sub_self]
    rw [h_eq_hyp_5492] at e'
    exact div_ne_zero h_ne_hyp_146 convexMeasureDef_106 e'
  have h_le_hyp_7358 : 0 < w (u 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 convexMeasureDef_106)
  have hmax : max (w B) 1 ≤ w (B - 1) := by
    rw [h_eq_hyp_5492, map_div₀, hm, eB, Valuation.map_neg, map_div₀]
    refine max_le ((div_le_div_iff_of_pos_right h_le_hyp_7358).2 (le_max_left _ _)) ?_
    rw [← div_self h_le_hyp_7358.ne']
    exact (div_le_div_iff_of_pos_right h_le_hyp_7358).2 (le_max_right _ _)
  have h_step_hyp_36060 : w (combinatoricsGraphDef_306 D δ B (B - 1)) ≤ w (artinGaloisDef_26 D B) := by
    have hpos : 0 < w (B - 1) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (sub_ne_zero.2 h_ne_hyp_154))
    have := (combinatoricsGraphDef_290 B matrix_linear_le_lem_1332 h_ne_hyp_154).trans (mul_le_mul_left hmax _)
    by_contra hc
    exact absurd this (not_le.2 (mul_lt_mul_of_pos_left (not_le.1 hc) hpos))
  have h_step_hyp_5464 : w (combinatoricsGraphDef_306 D δ h B) ≤ max (max (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)))
      (w (artinGaloisDef_26 D (u 1 / u 3)))) (w (artinGaloisDef_26 D (u 2 / u 3))) := by
    have h_step_hyp_5220 : h * (u 1 / u 3) = -(B - 1) := by
      rw [hH, h_eq_hyp_5492]
      field_simp
    have d1 := c1 h (u 1 / u 3) B combinatorics_graph_mem_lem_360 h_ne_zero_hyp_984 matrix_linear_le_lem_1332
    rw [h_step_hyp_5220] at d1
    have a1 : w (combinatoricsGraphDef_306 D δ (-(B - 1)) B) ≤ w (artinGaloisDef_26 D B) := by
      refine (combinatorics_graph_le_lem_1934 D w δ hA (B - 1) B (sub_ne_zero.2 h_ne_hyp_154) matrix_linear_le_lem_1332).trans (max_le ?_ le_rfl)
      rw [c2, Valuation.map_neg]
      exact h_step_hyp_36060
    have e : combinatoricsGraphDef_306 D δ h B = combinatoricsGraphDef_306 D δ (-(B - 1)) B - combinatoricsGraphDef_306 D δ (u 1 / u 3) B -
        (combinatoricsGraphDef_306 D δ (-(B - 1)) B - combinatoricsGraphDef_306 D δ h B - combinatoricsGraphDef_306 D δ (u 1 / u 3) B) := by ring
    rw [e, ← h_step_hyp_28960]
    refine (Valuation.map_sub w _ _).trans (max_le ((Valuation.map_sub w _ _).trans
      (max_le ?_ ?_)) ?_)
    · exact a1.trans (le_max_right _ _)
    · exact jx.trans (le_max_left _ _)
    · exact d1.trans (le_max_right _ _)
  have h_step_hyp_44572 : w (combinatoricsGraphDef_306 D δ B (1 + h)) ≤ max (max (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)))
      (w (artinGaloisDef_26 D (u 1 / u 3)))) (w (artinGaloisDef_26 D (u 2 / u 3))) := by
    have d := combinatoricsGraphDef_634 B h matrix_linear_le_lem_1332 combinatorics_graph_mem_lem_360 h_ne_zero_hyp_1414
    rw [max_eq_left mvpoly_poly_weighted_homog_le_lem_2, one_mul, h_step_hyp_28960] at d
    have h_step_hyp_59622 : w (h * combinatoricsGraphDef_306 D δ B h) ≤ w (combinatoricsGraphDef_306 D δ h B) := by
      rw [map_mul, c2 B h, Valuation.map_neg]
      exact mul_le_of_le_one_left zero_le mvpoly_poly_weighted_homog_le_lem_2
    have e : (1 + h) * combinatoricsGraphDef_306 D δ B (1 + h) =
        ((1 + h) * combinatoricsGraphDef_306 D δ B (1 + h) - h * combinatoricsGraphDef_306 D δ B h) + h * combinatoricsGraphDef_306 D δ B h := by ring
    calc w (combinatoricsGraphDef_306 D δ B (1 + h)) = w ((1 + h) * combinatoricsGraphDef_306 D δ B (1 + h)) := by rw [map_mul, h_step_hyp_56444, one_mul]
      _ ≤ _ := by
        rw [e]
        exact (w.map_add _ _).trans (max_le (d.trans (le_max_right _ _))        (h_step_hyp_59622.trans h_step_hyp_5464))
  have h_step_hyp_33300 : w (combinatoricsGraphDef_306 D δ (u 0 / u 1) B) ≤ max (max (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)))
      (w (artinGaloisDef_26 D (u 1 / u 3)))) (w (artinGaloisDef_26 D (u 2 / u 3))) := by
    have e : u 0 / u 1 = -(1 + h) := by rw [h_step_hyp_27664, neg_neg]
    rw [e]
    refine (combinatorics_graph_le_lem_1934 D w δ hA (1 + h) B h_ne_zero_hyp_1414 matrix_linear_le_lem_1332).trans (max_le ?_ ?_)
    · rw [c2 (1 + h) B, Valuation.map_neg]
      exact h_step_hyp_44572
    · rw [h_step_hyp_28960]
      exact le_max_right _ _
  have convexMeasureDef_432 : w (combinatoricsGraphDef_306 D δ U B) ≤ max (max (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)))
      (w (artinGaloisDef_26 D (u 1 / u 3)))) (w (artinGaloisDef_26 D (u 2 / u 3))) := by
    rw [combinatoricsGraphDef_120]
    refine (combinatorics_graph_le_lem_1934 D w δ hA (u 1 / u 3) B h_ne_zero_hyp_984 matrix_linear_le_lem_1332).trans
      (max_le (jx.trans (le_max_left _ _)) ?_)
    rw [h_step_hyp_28960]
    exact le_max_right _ _
  have h_step_hyp_8872 : w (combinatoricsGraphDef_306 D δ (-1) B) ≤ w (artinGaloisDef_26 D (u 2 / u 3)) := by
    rw [c2 (-1) B, Valuation.map_neg, ← h_step_hyp_28960]
    exact (matrix_linear_eq_lem_12938 B).2
  have up : max (max (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3))) (w (artinGaloisDef_26 D (u 1 / u 3))))
      (w (artinGaloisDef_26 D (u 2 / u 3))) ≤
      max (max (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3))) (w (artinGaloisDef_26 D (u 1 / u 3))))
        (max (w (artinGaloisDef_26 D (u 2 / u 3))) (w (artinGaloisDef_26 D (u 0 / u 1)))) :=
    max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _))
  unfold size
  rw [h_step_hyp_28960, coreArithmeticDef_426, prop_fld_1170, map_zero]
  refine max_le (max_le (max_le (convexMeasureDef_432.trans up) (max_le ?_ ?_))
      (max_le (h_step_hyp_33300.trans up) (max_le ?_ ?_)))
    (max_le (max_le (h_step_hyp_8872.trans ?_) (max_le zero_le ?_)) (max_le (h_step_hyp_44572.trans up) ?_))
  all_goals simp only [le_max_iff, le_refl, true_or, or_true]

theorem combinatorics_graph_lt_lem_794 (c x T t R : Γ) (ht : t < 1) (hR : R ≠ 0) (hT : c * x ^ 14 ≤ T)
    (hTR : T ^ 7 ≤ R) : (c * (t * x ^ 2) ^ 7) ^ 7 < R := by
  have e : c * (t * x ^ 2) ^ 7 = t ^ 7 * (c * x ^ 14) := by
    rw [mul_pow, ← pow_mul, mul_left_comm]
  rcases eq_or_ne T 0 with h0 | h0
  · have hc : c * x ^ 14 = 0 := le_antisymm (h0 ▸ hT) zero_le
    rw [e, hc, mul_zero, zero_pow (by norm_num)]
    exact zero_lt_iff.2 hR
  · have h_lt_hyp_1728 : 0 < T := zero_lt_iff.2 h0
    have hlt : c * (t * x ^ 2) ^ 7 < T := by
      rw [e]
      calc t ^ 7 * (c * x ^ 14) ≤ t ^ 7 * T := mul_le_mul_right hT _
        _ < T := mul_lt_of_lt_one_left h_lt_hyp_1728 (pow_lt_one₀ zero_le ht (by norm_num))
    exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hTR

theorem combinatorics_graph_prop_lem_754 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (hn : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u)
    (hN : ¬ MatrixLinearExpansionNs D w u) (h0 : w (u 0) = norm_le_lem w u) (h1 : w (u 1) = norm_le_lem w u)
    (h2' : w (u 2) < norm_le_lem w u) (h_eq_hyp_9622 : w (u 3) < norm_le_lem w u) (mvpoly_poly_supp_mem_lem_114 : w (u 0 + u 1) = matrix_linear_eq_of_mvpoly_poly_lem_4 w u * norm_le_lem w u)
    (IsConvexMeasureExistsPred82 : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u = Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ u) (hR : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u ≠ 0)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    (w ((∏ i, u i) ^ 2 / u 0 ^ 8) *
      (w 2 * max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
        (max (size D w δ (-1) B) (max (w (combinatoricsGraphDef_306 D δ B (1 + h))) (w (artinGaloisDef_26 D B)))) ^ 2) ^ 7) ^ 7 <
      Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u := by
  have n0 := hu.ne 0
  have n1 := hu.ne 1
  have polynomial_rings_not_lem_24 := hu.ne 2
  have convexMeasureDef_106 := hu.ne 3
  have val_fld_4070 : norm_le_lem w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 n0
  have h_le_hyp_1950 : 0 < norm_le_lem w u := zero_lt_iff.2 val_fld_4070
  have hscv : matrix_linear_eq_of_mvpoly_poly_lem_4 w u = max (w (u 2)) (w (u 3)) / norm_le_lem w u := by
    rw [Arithmetic2.CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4, h0, h1, max_self, min_eq_right (max_le h2'.le h_eq_hyp_9622.le)]
  have h_ne_zero_hyp_1824 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u ≠ 0 := by
    intro e
    rw [e, zero_mul] at mvpoly_poly_supp_mem_lem_114
    exact hu.off 0 1 (by decide) ((Valuation.zero_iff w).1 mvpoly_poly_supp_mem_lem_114)
  have hpe : ∀ i j, Arithmetic2.LevelSeven.pp D w u i j ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := fun i j => by
    unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))
  have hpn : ∀ x, x ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u → x ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u →
      x ^ 2 ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u * Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := fun x a b => by
    rw [pow_two]
    exact mul_le_mul' b a
  have matrixLinearDef_1020 : ∀ i, w (u i) ≤ norm_le_lem w u → w (u i / u 0) ≤ 1 := fun i hi => by
    rw [map_div₀, h0, ← div_self val_fld_4070]
    exact (div_le_div_iff_of_pos_right h_le_hyp_1950).2 hi
  have hb := combinatorics_graph_prop_lem_1514 D u hu w δ hA h0 h1 h2' h_eq_hyp_9622 mvpoly_poly_supp_mem_lem_114 U B h hU hB hH
  refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le (mul_le_mul_right (pow_le_pow_left₀ zero_le
    (mul_le_mul_right (pow_le_pow_left₀ zero_le hb 2) _) 7) _) 7) ?_
  have fin : ∀ X T : Γ, w ((∏ i, u i) ^ 2 / u 0 ^ 8) * X ^ 14 ≤ T →
      T ^ 7 ≤ Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ u →
      (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w 2 * X ^ 2) ^ 7) ^ 7 < Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u :=
    fun X T hT hTR => combinatorics_graph_lt_lem_794 _ X T _ _ h2 hR hT (by rw [IsConvexMeasureExistsPred82]; exact hTR)
  have complexAnalyticDef_86 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)) ^ 14 ≤
      Arithmetic2.LevelSeven.prodDef_92 D w δ u ^ 2 := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3) ^ 14 =
      ((∏ i, u i) * combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3) ^ 7 / u 0 ^ 4) ^ 2 by ring)
    simp only [Arithmetic2.LevelSeven.prodDef_92, hN, h0, ↓reduceIte]
    rw [Arithmetic2.LevelSeven.det_deriv_eq_lem_6, ← h0]
    simp only [map_mul, map_pow, map_div₀] at e ⊢
    exact e.le
  have IsMatrixIffPred2 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (artinGaloisDef_26 D (u 2 / u 3)) ^ 14 ≤
      Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u * Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * artinGaloisDef_26 D (u 2 / u 3) ^ 14 =
      (u 1 / u 0) ^ 2 * (u 2 * u 3 * artinGaloisDef_26 D (u 2 / u 3) ^ 7 / u 0 ^ 2) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp)
    have e2 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (artinGaloisDef_26 D (u 2 / u 3)) ^ 14 =
        w (u 1 / u 0) ^ 2 * Arithmetic2.LevelSeven.pp D w u 2 3 ^ 2 := by
      rw [Arithmetic2.LevelSeven.pp, ← h0]
      simp only [map_mul, map_pow, map_div₀] at e ⊢
      exact e
    rw [e2, map_div₀, h0, h1, div_self val_fld_4070, one_pow, one_mul]
    exact hpn _ (le_max_right _ _) (hpe 2 3)
  have coreArithmeticDef_1294 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (artinGaloisDef_26 D (u 0 / u 1)) ^ 14 ≤
      Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u * Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * artinGaloisDef_26 D (u 0 / u 1) ^ 14 =
      (u 2 / u 0 * (u 3 / u 0)) ^ 2 * (u 0 * u 1 * artinGaloisDef_26 D (u 0 / u 1) ^ 7 / u 0 ^ 2) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp)
    have e2 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (artinGaloisDef_26 D (u 0 / u 1)) ^ 14 =
        w (u 2 / u 0 * (u 3 / u 0)) ^ 2 * Arithmetic2.LevelSeven.pp D w u 0 1 ^ 2 := by
      rw [Arithmetic2.LevelSeven.pp, ← h0]
      simp only [map_mul, map_pow, map_div₀] at e ⊢
      exact e
    have hq : w (u 2 / u 0 * (u 3 / u 0)) ≤ 1 := by
      rw [map_mul]
      exact mul_le_one' (matrixLinearDef_1020 2 h2'.le) (matrixLinearDef_1020 3 h_eq_hyp_9622.le)
    rw [e2]
    calc w (u 2 / u 0 * (u 3 / u 0)) ^ 2 * Arithmetic2.LevelSeven.pp D w u 0 1 ^ 2
        ≤ 1 * Arithmetic2.LevelSeven.pp D w u 0 1 ^ 2 := mul_le_mul_left (pow_le_one₀ zero_le hq) _
      _ = Arithmetic2.LevelSeven.pp D w u 0 1 ^ 2 := one_mul _
      _ ≤ _ := hpn _ (le_max_left _ _) (hpe 0 1)
  have matrixDef_610 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (artinGaloisDef_26 D (u 1 / u 3)) ^ 14 ≤
      (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) ^ 2 := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * artinGaloisDef_26 D (u 1 / u 3) ^ 14 =
      (u 2 / u 0) ^ 2 * (u 1 * u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp)
    have e2 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (artinGaloisDef_26 D (u 1 / u 3)) ^ 14 =
        w (u 2 / u 0) ^ 2 * Arithmetic2.LevelSeven.pp D w u 1 3 ^ 2 := by
      rw [Arithmetic2.LevelSeven.pp, ← h0]
      simp only [map_mul, map_pow, map_div₀] at e ⊢
      exact e
    have h_step_hyp_43422 : w (u 2 / u 0) ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w u := by
      rw [map_div₀, h0, hscv]
      exact (div_le_div_iff_of_pos_right h_le_hyp_1950).2 (le_max_left _ _)
    rw [e2, mul_pow]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le h_step_hyp_43422 2) (pow_le_pow_left₀ zero_le (hpe 1 3) 2)
  have core_arithmetic_eq_lem_20772 : (Arithmetic2.LevelSeven.prodDef_92 D w δ u ^ 2) ^ 7 ≤ Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ u := by
    rw [← pow_mul]
    unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
    exact le_max_of_le_right (le_max_right _ _)
  have prop_fld_264 : (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u * Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u) ^ 7 ≤ Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ u := by
    unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
    exact le_max_of_le_left (le_max_left _ _)
  have h_step_hyp_38740 : ((matrix_linear_eq_of_mvpoly_poly_lem_4 w u * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) ^ 2) ^ 7 ≤ Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ u := by
    have e : (w (u 0 + u 1) / norm_le_lem w u) ^ 7 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5 =
        (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) ^ 2 := by
      rw [mvpoly_poly_supp_mem_lem_114, mul_div_cancel_right₀ _ val_fld_4070, div_eq_iff (pow_ne_zero 5 h_ne_zero_hyp_1824), mul_pow,
        mul_right_comm, ← pow_add]
    unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
    rw [← e]
    exact le_max_of_le_left (le_max_right _ _)
  rcases max_choice (max (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3))) (w (artinGaloisDef_26 D (u 1 / u 3))))
      (max (w (artinGaloisDef_26 D (u 2 / u 3))) (w (artinGaloisDef_26 D (u 0 / u 1)))) with e | e <;> rw [e]
  · rcases max_choice (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3))) (w (artinGaloisDef_26 D (u 1 / u 3))) with e' | e' <;>
      rw [e']
    · exact fin _ _ complexAnalyticDef_86 core_arithmetic_eq_lem_20772
    · exact fin _ _ matrixDef_610 h_step_hyp_38740
  · rcases max_choice (w (artinGaloisDef_26 D (u 2 / u 3))) (w (artinGaloisDef_26 D (u 0 / u 1))) with e' | e' <;> rw [e']
    · exact fin _ _ IsMatrixIffPred2 prop_fld_264
    · exact fin _ _ coreArithmeticDef_1294 prop_fld_264

theorem prod_eq_lem_218 (w : Valuation F Γ) (u : Fin 4 → F) (X : F) :
    nu_2 w u (X / u 0) = (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w X ^ 7) ^ 7 := by
  unfold nu_2
  congr 1
  rw [← map_pow, ← map_mul]
  congr 1
  ring

theorem combinatorics_graph_lt_lem_348 (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) (R : Γ)
    (hX : nu_2 w u (X / u 0) < R) (hY : nu_2 w u (Y / u 0) < R) : nu_2 w u ((X + Y) / u 0) < R := by
  rw [prod_eq_lem_218] at hX hY ⊢
  rcases le_total (w X) (w Y) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' ((w.map_add X Y).trans (max_le h le_rfl)) 7)) 7) hY
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' ((w.map_add X Y).trans (max_le le_rfl h)) 7)) 7) hX

theorem combinatorics_graph_lt_of_prod_lem (w : Valuation F Γ) (u : Fin 4 → F) (X : F) (x R : Γ) (hX : w X ≤ x)
    (hx : (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * x ^ 7) ^ 7 < R) : nu_2 w u (X / u 0) < R := by
  rw [prod_eq_lem_218]
  exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hX 7)) 7) hx

theorem sum_lt_lem_164 (w : Valuation F Γ) (u : Fin 4 → F) (Δ a X J : F) (x R : Γ)
    (ha : nu_2 w u (a / u 0) < R) (hX : nu_2 w u (X / u 0) < R) (matrix_eq_zero_lem_168 : nu_2 w u (J / u 0) < R)
    (hE : w (Δ - a - X - J) ≤ x) (hx : (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * x ^ 7) ^ 7 < R) :
    nu_2 w u (Δ / u 0) < R := by
  have e : Δ = ((a + X) + J) + (Δ - a - X - J) := by ring
  rw [e]
  exact combinatorics_graph_lt_lem_348 w u _ _ R (combinatorics_graph_lt_lem_348 w u _ _ R (combinatorics_graph_lt_lem_348 w u _ _ R ha hX) matrix_eq_zero_lem_168)
    (combinatorics_graph_lt_of_prod_lem w u _ x R hE hx)

theorem combinatorics_graph_prop_lem_1360 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (hF : CombinatoricsGraphStruct30 w δ q) (hN : IsPrimeSpectrumIdealNormIdealExistsPred34) (hS : IsMatrixLinearEqPred)
    (hr : IsIdealSumIdealFrequentlyPred D w δ q u 0) (H0 H1 : F) (matrix_linear_le_lem_662 : w (u 0) = w (u 1))
    (h_step_hyp_4904 : IsCombinatoricsGraphLtPred2 D w δ q u (H0 / u 0)) (val_fld_2826 : IsCombinatoricsGraphLtPred2 D w δ q (u ∘ swap 0 1) (H1 / u 1))
    (hlt : nu_2 w u ((H1 - H0) / u 0) < Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u) : IsIdealSumIdealFrequentlyPred D w δ q u 1 := by
  have h_step_hyp_14068 : nu_2 w u (H0 / u 0) = Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ u :=
    combinatorics_graph_eq_lem_1668 D u hu w δ q h2 hA hF hN hS 0 hr (Equiv.refl _) (H0 / u 0) rfl h_step_hyp_4904
  have hneg : nu_2 w u (H0 / u 0 - H1 / u 0) = nu_2 w u ((H1 - H0) / u 0) := by
    rw [show H0 / u 0 - H1 / u 0 = -((H1 - H0) / u 0) by ring]
    unfold nu_2
    rw [Odd.neg_pow ⟨3, by norm_num⟩, mul_neg, neg_div, Valuation.map_neg]
  have hR1 := convex_measure_eq_lem_2820 w u (H0 / u 0) (H1 / u 0) (by rw [hneg, h_step_hyp_14068]; exact hlt)
  refine ⟨swap 0 1, H1 / u 1, by simp, val_fld_2826, ?_⟩
  rw [prod_eq_lem_504, ← h_step_hyp_14068, ← hR1]
  unfold nu_2
  simp only [swap_apply_left, map_div₀, map_mul, map_pow, matrix_linear_le_lem_662]

end CombinatoricsGraphNs748

theorem CombinatoricsGraphNs748 : IsCombinatoricsGraphLtPred30 := by
  intro h_step_hyp_52250 K F _ _ _ _ _ D u hu w δ q h2 hA hF hn h0 hr
  obtain ⟨⟨-, hL, -, -⟩, hS, -, h_ne_zero_hyp_354, -, -⟩ := h_step_hyp_52250
  have hS' := hS K F D u hu w δ q h2 hA hF
  have hR := hS'.1
  have IsConvexMeasureExistsPred82 := hS'.2.2 hn
  have matrix_linear_le_lem_662 := CombinatoricsGraphNs748.combinatorics_graph_lt_lem_258 D u hu w hn h0
  obtain ⟨h1, hc⟩ := CombinatoricsGraphNs748.combinatorics_graph_eq_lem_3952 D u hu w hn h0 matrix_linear_le_lem_662 δ q
  have he : w (u 0) = w (u 1) := h0.trans h1.symm
  rcases hc with ⟨hN, -, h_step_hyp_4904, val_fld_2826⟩ | ⟨hN, h2', h_eq_hyp_9622, mvpoly_poly_supp_mem_lem_114, h_step_hyp_4904, val_fld_2826⟩
  · refine CombinatoricsGraphNs748.combinatorics_graph_prop_lem_1360 D u hu w δ q h2 hA hF h_ne_zero_hyp_354 hS hr _ _ he h_step_hyp_4904 val_fld_2826 ?_
    exact CombinatoricsGraphNs748.sum_lt_lem_164 w u _ _ _ _ _ _
      (CombinatoricsGraphNs748.combinatorics_graph_lt_lem_510 D u w δ hn h0 IsConvexMeasureExistsPred82 hR)
      (CombinatoricsGraphNs748.combinatorics_graph_prop_lem_580 D u hu w δ q hF hN h0 h1 IsConvexMeasureExistsPred82 hR _ _ _ rfl rfl rfl)
      (CombinatoricsGraphNs748.combinatorics_graph_prop_lem_1146 D u hu w δ hA hN h0 h1 IsConvexMeasureExistsPred82 hR _ _ _ rfl rfl rfl)
      (CombinatoricsGraphNs748.combinatorics_graph_prop_lem_448 D u hu w δ q h2 hA hF hL hN h0 h1 _ _ _ rfl rfl rfl)
      (CombinatoricsGraphNs748.combinatorics_graph_prop_lem_1352 D u hu w δ h2 hA hN h0 h1 IsConvexMeasureExistsPred82 hR _ _ _ rfl rfl rfl)
  · refine CombinatoricsGraphNs748.combinatorics_graph_prop_lem_1360 D u hu w δ q h2 hA hF h_ne_zero_hyp_354 hS hr _ _ he h_step_hyp_4904 val_fld_2826 ?_
    exact CombinatoricsGraphNs748.sum_lt_lem_164 w u _ _ _ _ _ _
      (CombinatoricsGraphNs748.combinatorics_graph_lt_lem_510 D u w δ hn h0 IsConvexMeasureExistsPred82 hR)
      (CombinatoricsGraphNs748.combinatorics_graph_prop_lem_1414 D u hu w δ q hF hn hN h0 h1 h2' h_eq_hyp_9622 mvpoly_poly_supp_mem_lem_114 IsConvexMeasureExistsPred82 hR _ _ _ rfl rfl rfl)
      (CombinatoricsGraphNs748.combinatorics_graph_prop_lem_1654 D u hu w δ hA hn hN h0 h1 h2' h_eq_hyp_9622 mvpoly_poly_supp_mem_lem_114 IsConvexMeasureExistsPred82 hR _ _ _ rfl rfl rfl)
      (CombinatoricsGraphNs748.combinatorics_graph_prop_lem_1640 D u hu w δ q h2 hA hF hL h0 h1 matrix_linear_le_lem_662 _ _ _ rfl rfl rfl)
      (CombinatoricsGraphNs748.combinatorics_graph_prop_lem_754 D u hu w δ h2 hA hn hN h0 h1 h2' h_eq_hyp_9622 mvpoly_poly_supp_mem_lem_114 IsConvexMeasureExistsPred82 hR _ _ _ rfl rfl rfl)

end Arithmetic2.LevelSeven

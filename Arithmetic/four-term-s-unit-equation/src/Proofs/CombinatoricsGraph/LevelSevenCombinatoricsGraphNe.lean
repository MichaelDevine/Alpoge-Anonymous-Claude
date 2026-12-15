import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical


namespace CombinatoricsGraphNs174

theorem combinatorics_graph_ne_zero_lem_6 {F : Type} [Field F] (w : Valuation F Γ)
    (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : ∀ k, v k ≠ 0) : norm_le_lem w v ≠ 0 := by
  have hle : w (v 0) ≤ norm_le_lem w v :=
    Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 0)
  intro h0
  rw [h0] at hle
  exact (w.ne_zero_iff.mpr (core_arithmetic_eq_lem_15176 0)) (le_antisymm hle zero_le)

theorem combinatorics_graph_ne_zero_lem_20 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4)
    (hi : v i ≠ 0) (hj : v j ≠ 0) (hD : D (v i / v j) ≠ 0) (hn : norm_le_lem w v ≠ 0) :
    tensor_liouville_eq_lem D w v ≠ 0 := by
  have hom : artinGaloisDef_26 D (v i / v j) ≠ 0 := div_ne_zero hD (div_ne_zero hi hj)
  have hp : pp D w v i j ≠ 0 :=
    div_ne_zero (w.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hi hj) (pow_ne_zero _ hom)))
      (pow_ne_zero _ hn)
  have hle : pp D w v i j ≤ tensor_liouville_eq_lem D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hp) hle)

theorem combinatorics_graph_ne_zero_lem_486 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F)
    (core_arithmetic_eq_lem_15176 : ∀ k, v k ≠ 0) (matrix_linear_le_lem_662 : v 0 + v 1 ≠ 0) (he : tensor_liouville_eq_lem D w v ≠ 0) : combinatoricsGraphDef_342 D w δ v ≠ 0 := by
  have hn := combinatorics_graph_ne_zero_lem_6 w v core_arithmetic_eq_lem_15176
  have hpos : ∀ k, 0 < w (v k) := fun k => zero_lt_iff.mpr (w.ne_zero_iff.mpr (core_arithmetic_eq_lem_15176 k))
  have hm : min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≠ 0 :=
    ne_of_gt (lt_min (lt_of_lt_of_le (hpos 0) (le_max_left _ _))
      (lt_of_lt_of_le (hpos 2) (le_max_left _ _)))
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w v ≠ 0 := div_ne_zero hm hn
  have hB : ((w (v 0 + v 1) / norm_le_lem w v) ^ 7 * tensor_liouville_eq_lem D w v ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 5) ^ 7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero
      (w.ne_zero_iff.mpr matrix_linear_le_lem_662) hn)) (pow_ne_zero _ he)) (pow_ne_zero _ mvpoly_poly_supp_mem_lem_114))
  have hle : ((w (v 0 + v 1) / norm_le_lem w v) ^ 7 * tensor_liouville_eq_lem D w v ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 5) ^ 7 ≤ combinatoricsGraphDef_342 D w δ v :=
    le_max_of_le_left (le_max_right _ _)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hB) hle)

theorem combinatorics_graph_ne_zero_lem_14 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u)
    (hB : ∀ i j : Fin 3, polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i u) < tensor_liouville_eq_lem D w u → polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 j u) < tensor_liouville_eq_lem D w u → i = j) :
    PolynomialRingsNs1248 D w δ u ≠ 0 ∧ (polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u → PolynomialRingsNs1248 D w δ u = combinatoricsGraphDef_342 D w δ u) := by
  obtain ⟨i, j, hij⟩ := hu.core_arithmetic_exists_lem_1016
  have coeff_ne_zero_of_val_lem := hu.ne
  have hu0 := combinatorics_graph_ne_zero_lem_6 w u coeff_ne_zero_of_val_lem
  have hep : tensor_liouville_eq_lem D w u ≠ 0 := combinatorics_graph_ne_zero_lem_20 D w u i j (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j) hij hu0
  have t0 : coreArithmeticDef_2112 0 u = u := by
    funext k
    simp [coreArithmeticDef_2112]
  refine ⟨?_, ?_⟩
  · unfold PolynomialRingsNs1248
    split_ifs with hz
    · set c := hz.choose
      set σ := Equiv.swap (1 : Fin 4) c.succ
      have hσ : ∀ k, coreArithmeticDef_2112 c u (σ k) = u k := by
        intro k
        simp [coreArithmeticDef_2112, σ]
      have core_arithmetic_eq_lem_15176 : ∀ k, coreArithmeticDef_2112 c u k ≠ 0 := fun k => by
        simp only [coreArithmeticDef_2112, Function.comp_apply]
        exact coeff_ne_zero_of_val_lem _
      have h0 : coreArithmeticDef_2112 c u 0 = u 0 := by
        simp only [coreArithmeticDef_2112, Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero c).symm]
      have h1 : coreArithmeticDef_2112 c u 1 = u c.succ := by
        simp only [coreArithmeticDef_2112, Function.comp_apply, Equiv.swap_apply_left]
      have matrix_linear_le_lem_662 : coreArithmeticDef_2112 c u 0 + coreArithmeticDef_2112 c u 1 ≠ 0 := by
        rw [h0, h1]
        exact hu.off 0 c.succ (Fin.succ_ne_zero c).symm
      have matrix_linear_eq_of_mvpoly_poly_lem_12 : tensor_liouville_eq_lem D w (coreArithmeticDef_2112 c u) ≠ 0 := by
        apply combinatorics_graph_ne_zero_lem_20 D w (coreArithmeticDef_2112 c u) (σ i) (σ j) (core_arithmetic_eq_lem_15176 _) (core_arithmetic_eq_lem_15176 _)
        · rw [hσ, hσ]
          exact hij
        · exact combinatorics_graph_ne_zero_lem_6 w _ core_arithmetic_eq_lem_15176
      exact combinatorics_graph_ne_zero_lem_486 D w δ (coreArithmeticDef_2112 c u) core_arithmetic_eq_lem_15176 matrix_linear_le_lem_662 matrix_linear_eq_of_mvpoly_poly_lem_12
    · exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hep) (le_max_left _ _)))
  · intro hn
    have core_arithmetic_le_lem_1142 : polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 0 u) < tensor_liouville_eq_lem D w u := by
      rw [t0]
      exact hn
    have hz : IsCombinatoricsGraphExistsPred20 D w u := ⟨0, core_arithmetic_le_lem_1142⟩
    have hc : hz.choose = 0 := hB _ _ hz.choose_spec core_arithmetic_le_lem_1142
    unfold PolynomialRingsNs1248
    split_ifs
    rw [hc, t0]

theorem combinatorics_graph_eq_lem_2824 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    artinGaloisDef_26 D (g / h) = artinGaloisDef_26 D g - artinGaloisDef_26 D h := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_1244 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  unfold norm_le_lem
  conv_rhs => rw [← Finset.map_univ_equiv σ, Finset.sup_map]
  rfl

theorem combinatorics_graph_eq_lem_2778 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (i j : Fin 4) : pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [combinatorics_graph_eq_lem_1244]
  rfl

theorem combinatorics_graph_eq_lem_2862 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4)
    (hi : u i ≠ 0) (hj : u j ≠ 0) :
    pp D w u i j = w (u i * u j * (artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u j)) ^ 7) / norm_le_lem w u ^ 2 := by
  unfold pp
  rw [combinatorics_graph_eq_lem_2824 D _ _ hi hj]

theorem combinatorics_graph_eq_lem_6020 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  by_cases hi : u i = 0
  · simp [pp, hi]
  by_cases hj : u j = 0
  · simp [pp, hj]
  rw [combinatorics_graph_eq_lem_2862 D w u i j hi hj, combinatorics_graph_eq_lem_2862 D w u j i hj hi]
  congr 1
  rw [show u j * u i * (artinGaloisDef_26 D (u j) - artinGaloisDef_26 D (u i)) ^ 7 =
    -(u i * u j * (artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u j)) ^ 7) by ring, Valuation.map_neg]

theorem combinatorics_graph_eq_zero_lem_336 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    pp D w u i i = 0 := by
  by_cases hi : u i = 0
  · simp [pp, hi]
  · simp [pp, artinGaloisDef_26, div_self hi]

theorem combinatorics_graph_prop_lem_662 (CoreArithmeticNs2152 CoreArithmeticNs1616 CoreArithmeticNs3740 MatrixLinearNs1676 h_ne_zero_hyp_360 h_step_hyp_32348 h_eq_hyp_5018 core_arithmetic_le_lem_6556 h_step_hyp_26716 : Γ)
    (h0 : CoreArithmeticNs2152 ≠ 0) (h3 : MatrixLinearNs1676 ≠ 0)
    (t1 : h_eq_hyp_5018 ≤ max h_ne_zero_hyp_360 core_arithmetic_le_lem_6556) (t2 : h_eq_hyp_5018 ≤ max h_step_hyp_32348 h_step_hyp_26716)
    (witt_subspace_eq_lem_2272 : CoreArithmeticNs2152 * h_eq_hyp_5018 ≤ max (CoreArithmeticNs1616 * core_arithmetic_le_lem_6556) (CoreArithmeticNs3740 * h_step_hyp_26716)) (s0 : MatrixLinearNs1676 * h_eq_hyp_5018 ≤ max (CoreArithmeticNs1616 * h_ne_zero_hyp_360) (CoreArithmeticNs3740 * h_step_hyp_32348))
    (matrix_linear_le_lem_662 : CoreArithmeticNs2152 * CoreArithmeticNs1616 * h_ne_zero_hyp_360 ^ 7 < CoreArithmeticNs2152 * MatrixLinearNs1676 * h_eq_hyp_5018 ^ 7) (h_ne_hyp_266 : CoreArithmeticNs2152 * CoreArithmeticNs3740 * h_step_hyp_32348 ^ 7 < CoreArithmeticNs2152 * MatrixLinearNs1676 * h_eq_hyp_5018 ^ 7)
    (h13 : CoreArithmeticNs1616 * MatrixLinearNs1676 * core_arithmetic_le_lem_6556 ^ 7 < CoreArithmeticNs2152 * MatrixLinearNs1676 * h_eq_hyp_5018 ^ 7) (h23 : CoreArithmeticNs3740 * MatrixLinearNs1676 * h_step_hyp_26716 ^ 7 < CoreArithmeticNs2152 * MatrixLinearNs1676 * h_eq_hyp_5018 ^ 7) :
    False := by
  have p0 : 0 < CoreArithmeticNs2152 ^ 6 := zero_lt_iff.mpr (pow_ne_zero _ h0)
  have core_arithmetic_ne_zero_lem_70 : 0 < MatrixLinearNs1676 ^ 6 := zero_lt_iff.mpr (pow_ne_zero _ h3)
  have e1 : CoreArithmeticNs1616 < MatrixLinearNs1676 ∨ CoreArithmeticNs1616 < CoreArithmeticNs2152 := by
    rcases le_max_iff.mp t1 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      exact absurd matrix_linear_le_lem_662 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' le_rfl hc) (pow_le_pow_left₀ zero_le h 7)))
    · right; refine lt_of_not_ge fun hc => ?_
      exact absurd h13 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' hc le_rfl) (pow_le_pow_left₀ zero_le h 7)))
  have e2 : CoreArithmeticNs3740 < MatrixLinearNs1676 ∨ CoreArithmeticNs3740 < CoreArithmeticNs2152 := by
    rcases le_max_iff.mp t2 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      exact absurd h_ne_hyp_266 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' le_rfl hc) (pow_le_pow_left₀ zero_le h 7)))
    · right; refine lt_of_not_ge fun hc => ?_
      exact absurd h23 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' hc le_rfl) (pow_le_pow_left₀ zero_le h 7)))
  have e0 : CoreArithmeticNs2152 < CoreArithmeticNs1616 ∨ CoreArithmeticNs2152 < CoreArithmeticNs3740 := by
    rcases le_max_iff.mp witt_subspace_eq_lem_2272 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      refine absurd h13 (not_lt.mpr ((mul_le_mul_iff_right₀ p0).mp ?_))
      calc CoreArithmeticNs2152 ^ 6 * (CoreArithmeticNs2152 * MatrixLinearNs1676 * h_eq_hyp_5018 ^ 7) = MatrixLinearNs1676 * (CoreArithmeticNs2152 * h_eq_hyp_5018) ^ 7 := by
            rw [mul_pow, pow_succ CoreArithmeticNs2152 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ MatrixLinearNs1676 * (CoreArithmeticNs1616 * core_arithmetic_le_lem_6556) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = CoreArithmeticNs1616 ^ 6 * (CoreArithmeticNs1616 * MatrixLinearNs1676 * core_arithmetic_le_lem_6556 ^ 7) := by
            rw [mul_pow, pow_succ CoreArithmeticNs1616 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ CoreArithmeticNs2152 ^ 6 * (CoreArithmeticNs1616 * MatrixLinearNs1676 * core_arithmetic_le_lem_6556 ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
    · right; refine lt_of_not_ge fun hc => ?_
      refine absurd h23 (not_lt.mpr ((mul_le_mul_iff_right₀ p0).mp ?_))
      calc CoreArithmeticNs2152 ^ 6 * (CoreArithmeticNs2152 * MatrixLinearNs1676 * h_eq_hyp_5018 ^ 7) = MatrixLinearNs1676 * (CoreArithmeticNs2152 * h_eq_hyp_5018) ^ 7 := by
            rw [mul_pow, pow_succ CoreArithmeticNs2152 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ MatrixLinearNs1676 * (CoreArithmeticNs3740 * h_step_hyp_26716) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = CoreArithmeticNs3740 ^ 6 * (CoreArithmeticNs3740 * MatrixLinearNs1676 * h_step_hyp_26716 ^ 7) := by
            rw [mul_pow, pow_succ CoreArithmeticNs3740 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ CoreArithmeticNs2152 ^ 6 * (CoreArithmeticNs3740 * MatrixLinearNs1676 * h_step_hyp_26716 ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
  have matrix_linear_eq_lem_9940 : MatrixLinearNs1676 < CoreArithmeticNs1616 ∨ MatrixLinearNs1676 < CoreArithmeticNs3740 := by
    rcases le_max_iff.mp s0 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      refine absurd matrix_linear_le_lem_662 (not_lt.mpr ((mul_le_mul_iff_right₀ core_arithmetic_ne_zero_lem_70).mp ?_))
      calc MatrixLinearNs1676 ^ 6 * (CoreArithmeticNs2152 * MatrixLinearNs1676 * h_eq_hyp_5018 ^ 7) = CoreArithmeticNs2152 * (MatrixLinearNs1676 * h_eq_hyp_5018) ^ 7 := by
            rw [mul_pow, pow_succ MatrixLinearNs1676 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ CoreArithmeticNs2152 * (CoreArithmeticNs1616 * h_ne_zero_hyp_360) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = CoreArithmeticNs1616 ^ 6 * (CoreArithmeticNs2152 * CoreArithmeticNs1616 * h_ne_zero_hyp_360 ^ 7) := by
            rw [mul_pow, pow_succ CoreArithmeticNs1616 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ MatrixLinearNs1676 ^ 6 * (CoreArithmeticNs2152 * CoreArithmeticNs1616 * h_ne_zero_hyp_360 ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
    · right; refine lt_of_not_ge fun hc => ?_
      refine absurd h_ne_hyp_266 (not_lt.mpr ((mul_le_mul_iff_right₀ core_arithmetic_ne_zero_lem_70).mp ?_))
      calc MatrixLinearNs1676 ^ 6 * (CoreArithmeticNs2152 * MatrixLinearNs1676 * h_eq_hyp_5018 ^ 7) = CoreArithmeticNs2152 * (MatrixLinearNs1676 * h_eq_hyp_5018) ^ 7 := by
            rw [mul_pow, pow_succ MatrixLinearNs1676 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ CoreArithmeticNs2152 * (CoreArithmeticNs3740 * h_step_hyp_32348) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = CoreArithmeticNs3740 ^ 6 * (CoreArithmeticNs2152 * CoreArithmeticNs3740 * h_step_hyp_32348 ^ 7) := by
            rw [mul_pow, pow_succ CoreArithmeticNs3740 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ MatrixLinearNs1676 ^ 6 * (CoreArithmeticNs2152 * CoreArithmeticNs3740 * h_step_hyp_32348 ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
  rcases e0 with a | a <;> rcases e1 with b | b <;> rcases e2 with c | c <;>
    rcases matrix_linear_eq_lem_9940 with d | d <;> order

theorem combinatorics_graph_eq_lem_1566 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (k : Fin 3) :
    polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 k u) = max (pp D w u (swap 1 k.succ 0) (swap 1 k.succ 1))
      (pp D w u (swap 1 k.succ 2) (swap 1 k.succ 3)) := by
  unfold polynomial_rings_eq_lem_2 coreArithmeticDef_2112
  rw [combinatorics_graph_eq_lem_2778, combinatorics_graph_eq_lem_2778]

theorem combinatorics_graph_not_lem {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (a b c d : Fin 4)
    (h1 : pp D w u a b < pp D w u a d) (h2 : pp D w u a c < pp D w u a d)
    (h3 : pp D w u b d < pp D w u a d) (h4 : pp D w u c d < pp D w u a d)
    (hs : u a + u b + u c + u d = 0) : False := by
  have coeff_ne_zero_of_val_lem := hu.ne
  have hN : 0 < norm_le_lem w u ^ 2 := by
    refine zero_lt_iff.mpr (pow_ne_zero _ fun h => coeff_ne_zero_of_val_lem a ?_)
    have hle : w (u a) ≤ norm_le_lem w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ a)
    rw [h] at hle
    exact (Valuation.zero_iff w).mp (le_antisymm hle zero_le)
  have q : ∀ i j, pp D w u i j =
      w (u i) * w (u j) * w (artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u j)) ^ 7 / norm_le_lem w u ^ 2 := fun i j => by
    rw [combinatorics_graph_eq_lem_2862 D w u i j (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j)]
    simp only [map_mul, map_pow]
  rw [q, q, div_lt_div_iff_of_pos_right hN] at h1 h2 h3 h4
  have hx : ∀ i, D (u i) = u i * artinGaloisDef_26 D (u i) := fun i => by
    unfold artinGaloisDef_26
    field_simp [coeff_ne_zero_of_val_lem i]
  have hD : u a * artinGaloisDef_26 D (u a) + u b * artinGaloisDef_26 D (u b) + u c * artinGaloisDef_26 D (u c) + u d * artinGaloisDef_26 D (u d) = 0 := by
    rw [← hx, ← hx, ← hx, ← hx, ← map_add, ← map_add, ← map_add, hs, map_zero]
  have t1 : w (artinGaloisDef_26 D (u a) - artinGaloisDef_26 D (u d)) ≤
      max (w (artinGaloisDef_26 D (u a) - artinGaloisDef_26 D (u b))) (w (artinGaloisDef_26 D (u b) - artinGaloisDef_26 D (u d))) := by
    rw [show artinGaloisDef_26 D (u a) - artinGaloisDef_26 D (u d) = (artinGaloisDef_26 D (u a) - artinGaloisDef_26 D (u b)) + (artinGaloisDef_26 D (u b) - artinGaloisDef_26 D (u d)) by
      ring]
    exact Valuation.map_add _ _ _
  have t2 : w (artinGaloisDef_26 D (u a) - artinGaloisDef_26 D (u d)) ≤
      max (w (artinGaloisDef_26 D (u a) - artinGaloisDef_26 D (u c))) (w (artinGaloisDef_26 D (u c) - artinGaloisDef_26 D (u d))) := by
    rw [show artinGaloisDef_26 D (u a) - artinGaloisDef_26 D (u d) = (artinGaloisDef_26 D (u a) - artinGaloisDef_26 D (u c)) + (artinGaloisDef_26 D (u c) - artinGaloisDef_26 D (u d)) by
      ring]
    exact Valuation.map_add _ _ _
  have witt_subspace_eq_lem_2272 : w (u a) * w (artinGaloisDef_26 D (u a) - artinGaloisDef_26 D (u d)) ≤
      max (w (u b) * w (artinGaloisDef_26 D (u b) - artinGaloisDef_26 D (u d))) (w (u c) * w (artinGaloisDef_26 D (u c) - artinGaloisDef_26 D (u d))) := by
    have e : u a * (artinGaloisDef_26 D (u a) - artinGaloisDef_26 D (u d)) =
        -(u b * (artinGaloisDef_26 D (u b) - artinGaloisDef_26 D (u d))) + -(u c * (artinGaloisDef_26 D (u c) - artinGaloisDef_26 D (u d))) := by
      linear_combination hD - artinGaloisDef_26 D (u d) * hs
    rw [← map_mul, ← map_mul, ← map_mul, e]
    refine le_trans (Valuation.map_add _ _ _) ?_
    rw [Valuation.map_neg, Valuation.map_neg]
  have s0 : w (u d) * w (artinGaloisDef_26 D (u a) - artinGaloisDef_26 D (u d)) ≤
      max (w (u b) * w (artinGaloisDef_26 D (u a) - artinGaloisDef_26 D (u b))) (w (u c) * w (artinGaloisDef_26 D (u a) - artinGaloisDef_26 D (u c))) := by
    have e : u d * (artinGaloisDef_26 D (u a) - artinGaloisDef_26 D (u d)) =
        -(u b * (artinGaloisDef_26 D (u a) - artinGaloisDef_26 D (u b))) + -(u c * (artinGaloisDef_26 D (u a) - artinGaloisDef_26 D (u c))) := by
      linear_combination artinGaloisDef_26 D (u a) * hs - hD
    rw [← map_mul, ← map_mul, ← map_mul, e]
    refine le_trans (Valuation.map_add _ _ _) ?_
    rw [Valuation.map_neg, Valuation.map_neg]
  exact combinatorics_graph_prop_lem_662 (w (u a)) (w (u b)) (w (u c)) (w (u d)) _ _ _ _ _
    ((Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem a)) ((Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem d))
    t1 t2 witt_subspace_eq_lem_2272 s0 h1 h2 h3 h4

theorem combinatorics_graph_not_lem_80 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (a b c d : Fin 4)
    (core_arithmetic_eq_lem_7230 : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d) (hs : u a + u b + u c + u d = 0)
    (c1 c2 : Fin 4) (h1 : pp D w u a c < pp D w u c1 c2) (h2 : pp D w u a d < pp D w u c1 c2)
    (h3 : pp D w u b c < pp D w u c1 c2) (h4 : pp D w u b d < pp D w u c1 c2) : False := by
  rcases core_arithmetic_eq_lem_7230 c1 with e | e | e | e <;> rcases core_arithmetic_eq_lem_7230 c2 with e' | e' | e' | e' <;>
    rw [e, e'] at h1 h2 h3 h4 <;>
    first
      | (rw [combinatorics_graph_eq_zero_lem_336] at h1; exact absurd h1 (not_lt.mpr zero_le))
      | exact absurd h1 (lt_irrefl _)
      | exact absurd h2 (lt_irrefl _)
      | exact absurd h3 (lt_irrefl _)
      | exact absurd h4 (lt_irrefl _)
      | exact absurd h1 (by rw [combinatorics_graph_eq_lem_6020 D w u]; exact lt_irrefl _)
      | exact absurd h2 (by rw [combinatorics_graph_eq_lem_6020 D w u]; exact lt_irrefl _)
      | exact absurd h3 (by rw [combinatorics_graph_eq_lem_6020 D w u]; exact lt_irrefl _)
      | exact absurd h4 (by rw [combinatorics_graph_eq_lem_6020 D w u]; exact lt_irrefl _)
      | exact combinatorics_graph_not_lem D w u hu a c d b h1 h2 (by rw [combinatorics_graph_eq_lem_6020 D w u c b]; exact h3)
          (by rw [combinatorics_graph_eq_lem_6020 D w u d b]; exact h4) (by linear_combination hs)
      | exact combinatorics_graph_not_lem D w u hu b c d a h3 h4 (by rw [combinatorics_graph_eq_lem_6020 D w u c a]; exact h1)
          (by rw [combinatorics_graph_eq_lem_6020 D w u d a]; exact h2) (by linear_combination hs)
      | exact combinatorics_graph_not_lem D w u hu c a b d (by rw [combinatorics_graph_eq_lem_6020 D w u c a]; exact h1)
          (by rw [combinatorics_graph_eq_lem_6020 D w u c b]; exact h3) h2 h4 (by linear_combination hs)
      | exact combinatorics_graph_not_lem D w u hu d a b c (by rw [combinatorics_graph_eq_lem_6020 D w u d a]; exact h2)
          (by rw [combinatorics_graph_eq_lem_6020 D w u d b]; exact h4) h1 h3 (by linear_combination hs)

theorem combinatorics_graph_eq_lem_2698 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (i j : Fin 3)
    (hi : polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i u) < tensor_liouville_eq_lem D w u) (hj : polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 j u) < tensor_liouville_eq_lem D w u) : i = j := by
  by_contra hij
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hep : tensor_liouville_eq_lem D w u = pp D w u c.1 c.2 := hc
  rw [hep, combinatorics_graph_eq_lem_1566, max_lt_iff] at hi hj
  obtain ⟨hi1, norm_le_lem_352⟩ := hi
  obtain ⟨hj1, hj2⟩ := hj
  fin_cases i <;> fin_cases j <;> simp at hij <;> simp [Equiv.swap_apply_def] at hi1 norm_le_lem_352 hj1 hj2
  · exact combinatorics_graph_not_lem_80 D w u hu 0 3 2 1 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      (by rw [combinatorics_graph_eq_lem_6020 D w u 3 2]; exact norm_le_lem_352)
      (by rw [combinatorics_graph_eq_lem_6020 D w u 3 1]; exact hj2)
  · exact combinatorics_graph_not_lem_80 D w u hu 0 2 1 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      hj2
      norm_le_lem_352
  · exact combinatorics_graph_not_lem_80 D w u hu 0 3 2 1 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      (by rw [combinatorics_graph_eq_lem_6020 D w u 3 2]; exact hj2)
      (by rw [combinatorics_graph_eq_lem_6020 D w u 3 1]; exact norm_le_lem_352)
  · exact combinatorics_graph_not_lem_80 D w u hu 0 1 2 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      (by rw [combinatorics_graph_eq_lem_6020 D w u 1 2]; exact hj2)
      norm_le_lem_352
  · exact combinatorics_graph_not_lem_80 D w u hu 0 2 1 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      norm_le_lem_352
      hj2
  · exact combinatorics_graph_not_lem_80 D w u hu 0 1 2 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      (by rw [combinatorics_graph_eq_lem_6020 D w u 1 2]; exact norm_le_lem_352)
      hj2

theorem combinatorics_graph_eq_lem_68 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : artinGaloisDef_26 D g⁻¹ = -artinGaloisDef_26 D g := by
  by_cases hg : g = 0
  · simp [artinGaloisDef_26, hg]
  · unfold artinGaloisDef_26
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem combinatorics_graph_eq_lem_4896 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    Arithmetic2.LevelSeven.pp D w u i j = Arithmetic2.LevelSeven.pp D w u j i := by
  unfold Arithmetic2.LevelSeven.pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], combinatorics_graph_eq_lem_68, neg_pow,
    show (-1 : F) ^ 7 = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg, mul_comm (u j)]

theorem combinatorics_graph_eq_lem_2480 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : Arithmetic2.CoreArithmeticNs2070.norm_le_lem w (u ∘ σ) = Arithmetic2.CoreArithmeticNs2070.norm_le_lem w u := by
  unfold Arithmetic2.CoreArithmeticNs2070.norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem combinatorics_graph_eq_lem_5212 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (i j : Fin 4) : Arithmetic2.LevelSeven.pp D w (u ∘ σ) i j = Arithmetic2.LevelSeven.pp D w u (σ i) (σ j) := by
  unfold Arithmetic2.LevelSeven.pp
  rw [combinatorics_graph_eq_lem_2480]
  rfl

theorem combinatorics_graph_eq_lem_2654 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (u ∘ σ) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := by
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  simp only [combinatorics_graph_eq_lem_5212]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using h

def IsCombinatoricsGraphEqPred34 (a b c d a' b' c' d' : Fin 4) : Prop :=
  (((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) ∧ ((c = c' ∧ d = d') ∨ (c = d' ∧ d = c'))) ∨
  (((a = c' ∧ b = d') ∨ (a = d' ∧ b = c')) ∧ ((c = a' ∧ d = b') ∨ (c = b' ∧ d = a')))

theorem combinatorics_graph_eq_lem_6348 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (a b c d a' b' c' d' : Fin 4)
    (h : IsCombinatoricsGraphEqPred34 a b c d a' b' c' d') :
    max (Arithmetic2.LevelSeven.pp D w u a b) (Arithmetic2.LevelSeven.pp D w u c d) =
      max (Arithmetic2.LevelSeven.pp D w u a' b') (Arithmetic2.LevelSeven.pp D w u c' d') := by
  rcases h with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [combinatorics_graph_eq_lem_4896 D w u, max_comm]

theorem combinatorics_graph_prop_lem_732 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ i : Fin 3, ∃ j : Fin 3, IsCombinatoricsGraphEqPred34
      (![a, b, c, d] (Equiv.swap 1 i.succ 0)) (![a, b, c, d] (Equiv.swap 1 i.succ 1))
      (![a, b, c, d] (Equiv.swap 1 i.succ 2)) (![a, b, c, d] (Equiv.swap 1 i.succ 3))
      (Equiv.swap 1 j.succ 0) (Equiv.swap 1 j.succ 1) (Equiv.swap 1 j.succ 2)
      (Equiv.swap 1 j.succ 3) := by
  unfold IsCombinatoricsGraphEqPred34
  decide

theorem combinatorics_graph_eq_lem_6168 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (i : Fin 3) : ∃ j : Fin 3,
      Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (Arithmetic2.CoreArithmeticNs2070.coreArithmeticDef_2112 i (u ∘ σ)) =
        Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (Arithmetic2.CoreArithmeticNs2070.coreArithmeticDef_2112 j u) := by
  have hf : (σ : Fin 4 → Fin 4) = ![σ 0, σ 1, σ 2, σ 3] := by
    funext k
    fin_cases k <;> rfl
  have hd : ∀ k l : Fin 4, k ≠ l → σ k ≠ σ l := fun k l h => σ.injective.ne h
  obtain ⟨j, hj⟩ := combinatorics_graph_prop_lem_732 (σ 0) (σ 1) (σ 2) (σ 3) (hd 0 1 (by decide))
    (hd 0 2 (by decide)) (hd 0 3 (by decide)) (hd 1 2 (by decide)) (hd 1 3 (by decide))
    (hd 2 3 (by decide)) i
  refine ⟨j, ?_⟩
  rw [← hf] at hj
  unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 Arithmetic2.CoreArithmeticNs2070.coreArithmeticDef_2112
  rw [combinatorics_graph_eq_lem_5212 D w (u ∘ σ) (Equiv.swap 1 i.succ) 0 1,
    combinatorics_graph_eq_lem_5212 D w (u ∘ σ) (Equiv.swap 1 i.succ) 2 3, combinatorics_graph_eq_lem_5212 D w u σ,
    combinatorics_graph_eq_lem_5212 D w u σ, combinatorics_graph_eq_lem_5212 D w u (Equiv.swap 1 j.succ) 0 1,
    combinatorics_graph_eq_lem_5212 D w u (Equiv.swap 1 j.succ) 2 3]
  exact combinatorics_graph_eq_lem_6348 D w u _ _ _ _ _ _ _ _ hj

theorem combinatorics_graph_iff_lem_360 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    tensor_liouville_eq_lem D w (u ∘ σ) = tensor_liouville_eq_lem D w u ∧ (IsCombinatoricsGraphExistsPred20 D w (u ∘ σ) ↔ IsCombinatoricsGraphExistsPred20 D w u) ∧ (CoreArithmeticOneNs D u → CoreArithmeticOneNs D (u ∘ σ)) := by
  refine ⟨combinatorics_graph_eq_lem_2654 D w u σ, ?_, ?_⟩
  · constructor
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := combinatorics_graph_eq_lem_6168 D w u σ i
      refine ⟨j, ?_⟩
      rw [← hj, ← combinatorics_graph_eq_lem_2654 D w u σ]
      exact hi
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := combinatorics_graph_eq_lem_6168 D w (u ∘ σ) σ⁻¹ i
      have h_step_hyp_16948 : (u ∘ σ) ∘ ⇑σ⁻¹ = u := by
        funext k
        simp
      rw [h_step_hyp_16948] at hj
      refine ⟨j, ?_⟩
      rw [← hj, combinatorics_graph_eq_lem_2654 D w u σ]
      exact hi
  · intro hu
    refine ⟨?_, fun i => hu.ne (σ i), fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij), ?_⟩
    · rw [← hu.eq]
      exact Equiv.sum_comp σ u
    · obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
      exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_eq_lem_254 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h = δ g / g * artinGaloisDef_26 D h - δ h / h * artinGaloisDef_26 D g := by
  unfold symbol artinGaloisDef_26
  field_simp

theorem combinatorics_graph_eq_lem_3398 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D x - artinGaloisDef_26 D y := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem combinatorics_graph_le_lem_582 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have hgh : g * h ≠ 0 := mul_ne_zero hg hh
  have key : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  have hw0 : w (g * h) ≠ 0 := (Valuation.ne_zero_iff w).mpr hgh
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw0), map_mul]
  simpa only [Nat.cast_ofNat] using hap.mul g h

theorem combinatorics_graph_le_lem_672 {F : Type} [Field F] (w : Valuation F Γ) (e : F) (he : w e ≤ w 2) :
    w (e / 2) ≤ 1 := by
  rw [map_div₀]
  exact div_le_of_le_mul₀ zero_le zero_le (by rwa [one_mul])


theorem combinatorics_graph_le_lem_1492 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (a b c : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (a / c) (b / c) - combinatoricsGraphDef_306 D δ (b / a) (c / a)) ≤
      max (w (artinGaloisDef_26 D (a / b))) (max (w (artinGaloisDef_26 D (b / c))) (w (artinGaloisDef_26 D (c / a)))) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have E : ∀ g h : F, g ≠ 0 → h ≠ 0 → w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 :=
    fun g h hg hh => combinatorics_graph_le_lem_582 w δ hap g h hg hh
  have e1 := E (a / c) c (div_ne_zero ha hc) hc
  have e2 := E (b / c) c (div_ne_zero hb hc) hc
  have matrix_linear_eq_lem_9940 := E (b / a) a (div_ne_zero hb ha) ha
  have matrix_linear_eq_lem_662 := E (c / a) a (div_ne_zero hc ha) ha
  have witt_subspace_eq_lem_336 : a / c * c = a := by field_simp
  have core_arithmetic_exists_lem_182 : b / c * c = b := by field_simp
  have matrix_linear_ne_zero_lem_334 : b / a * a = b := by field_simp
  have core_arithmetic_exists_lem_1208 : c / a * a = c := by field_simp
  rw [witt_subspace_eq_lem_336] at e1
  rw [core_arithmetic_exists_lem_182] at e2
  rw [matrix_linear_ne_zero_lem_334] at matrix_linear_eq_lem_9940
  rw [core_arithmetic_exists_lem_1208] at matrix_linear_eq_lem_662
  obtain ⟨CoreArithmeticNs3744, val_fld_2826, e1⟩ : ∃ x, x = δ a / a - δ (a / c) / (a / c) - δ c / c ∧ w x ≤ w 2 :=
    ⟨_, rfl, e1⟩
  obtain ⟨E2, val_fld_1674, e2⟩ : ∃ x, x = δ b / b - δ (b / c) / (b / c) - δ c / c ∧ w x ≤ w 2 :=
    ⟨_, rfl, e2⟩
  obtain ⟨PolynomialRingsNs606, val_fld_2138, matrix_linear_eq_lem_9940⟩ : ∃ x, x = δ b / b - δ (b / a) / (b / a) - δ a / a ∧ w x ≤ w 2 :=
    ⟨_, rfl, matrix_linear_eq_lem_9940⟩
  obtain ⟨CoreArithmeticNs2568, val_fld_2596, matrix_linear_eq_lem_662⟩ : ∃ x, x = δ c / c - δ (c / a) / (c / a) - δ a / a ∧ w x ≤ w 2 :=
    ⟨_, rfl, matrix_linear_eq_lem_662⟩
  have key : combinatoricsGraphDef_306 D δ (a / c) (b / c) - combinatoricsGraphDef_306 D δ (b / a) (c / a) =
      -CoreArithmeticNs3744 / 2 * artinGaloisDef_26 D (b / c) + (PolynomialRingsNs606 - E2) / 2 * artinGaloisDef_26 D (c / a) + CoreArithmeticNs2568 / 2 * artinGaloisDef_26 D (a / b) := by
    unfold combinatoricsGraphDef_306
    rw [combinatorics_graph_eq_lem_254 D δ _ _ (div_ne_zero ha hc) (div_ne_zero hb hc),
      combinatorics_graph_eq_lem_254 D δ _ _ (div_ne_zero hb ha) (div_ne_zero hc ha),
      combinatorics_graph_eq_lem_3398 D a c ha hc, combinatorics_graph_eq_lem_3398 D b c hb hc,
      combinatorics_graph_eq_lem_3398 D b a hb ha, combinatorics_graph_eq_lem_3398 D c a hc ha,
      combinatorics_graph_eq_lem_3398 D a b ha hb, val_fld_2826, val_fld_1674, val_fld_2138, val_fld_2596]
    ring
  have hb1 : w (-CoreArithmeticNs3744 / 2) ≤ 1 := by
    rw [neg_div, Valuation.map_neg]
    exact combinatorics_graph_le_lem_672 w CoreArithmeticNs3744 e1
  have hb2 : w ((PolynomialRingsNs606 - E2) / 2) ≤ 1 :=
    combinatorics_graph_le_lem_672 w _ ((Valuation.map_sub w _ _).trans (max_le matrix_linear_eq_lem_9940 e2))
  have h_mem_hyp_4052 : w (CoreArithmeticNs2568 / 2) ≤ 1 := combinatorics_graph_le_lem_672 w CoreArithmeticNs2568 matrix_linear_eq_lem_662
  rw [key]
  refine (Valuation.map_add w _ _).trans
    (max_le ((Valuation.map_add w _ _).trans (max_le ?_ ?_)) ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hb1).trans (le_max_of_le_right (le_max_left _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hb2).trans (le_max_of_le_right (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' h_mem_hyp_4052).trans (le_max_left _ _)

theorem combinatorics_graph_eq_lem_6230 (E A B X Y m : Γ) (hX : X ≤ max Y m) (hY : Y ≤ max X m)
    (hm : A * m ^ 7 / B ≤ E) : max E (A * X ^ 7 / B) = max E (A * Y ^ 7 / B) := by
  have mono : ∀ s t : Γ, s ≤ t → A * s ^ 7 / B ≤ A * t ^ 7 / B := by
    intro s t h
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) le_rfl
  have key : ∀ s t : Γ, s ≤ max t m → A * s ^ 7 / B ≤ max E (A * t ^ 7 / B) := by
    intro s t h
    have h' := mono _ _ h
    rcases max_choice t m with hc | hc <;> rw [hc] at h'
    · exact le_trans h' (le_max_right _ _)
    · exact le_trans h' (le_trans hm (le_max_left _ _))
  exact le_antisymm (max_le (le_max_left _ _) (key X Y hX)) (max_le (le_max_left _ _) (key Y X hY))

theorem combinatorics_graph_eq_lem_372 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : combinatoricsGraphDef_306 D δ g h = -combinatoricsGraphDef_306 D δ h g := by
  unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_306 Arithmetic2.CoreArithmeticNs2070.symbol
  ring

theorem combinatorics_graph_eq_lem_4910 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : norm_le_lem w (u ∘ π) = norm_le_lem w u := by
  unfold Arithmetic2.CoreArithmeticNs2070.norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h

theorem prod_eq_lem_126 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : det_deriv_eq_lem_6 D w δ (u ∘ π) =
      w ((∏ i, u i) * combinatoricsGraphDef_306 D δ (u (π 1) / u (π 3)) (u (π 2) / u (π 3)) ^ 7) / norm_le_lem w u ^ 4 := by
  unfold Arithmetic2.LevelSeven.det_deriv_eq_lem_6
  rw [combinatorics_graph_eq_lem_4910]
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp π u]

theorem prod_le_lem_248 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (a b : Fin 4) (hab : a ≠ b) :
    w (∏ i, u i) * w (artinGaloisDef_26 D (u a / u b)) ^ 7 / norm_le_lem w u ^ 4 ≤ tensor_liouville_eq_lem D w u := by
  have hle : ∀ i, w (u i) ≤ norm_le_lem w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : norm_le_lem w u ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact hu 0 ((Valuation.zero_iff w).mp (le_antisymm h0 zero_le))
  have hP : w (∏ i, u i) ≤ w (u a) * w (u b) * norm_le_lem w u ^ 2 := by
    rw [map_prod]
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun i => w (u i)) (Finset.mem_univ a),
      ← Finset.mul_prod_erase (Finset.univ.erase a) (fun i => w (u i)) hb, ← mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have hc : ((Finset.univ.erase a).erase b).card = 2 := by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => hle i
  calc w (∏ i, u i) * w (artinGaloisDef_26 D (u a / u b)) ^ 7 / norm_le_lem w u ^ 4
      ≤ w (u a) * w (u b) * norm_le_lem w u ^ 2 * w (artinGaloisDef_26 D (u a / u b)) ^ 7 / norm_le_lem w u ^ 4 := by
        rw [div_eq_mul_inv _ (norm_le_lem w u ^ 4), div_eq_mul_inv _ (norm_le_lem w u ^ 4)]
        exact mul_le_mul' (mul_le_mul' hP le_rfl) le_rfl
    _ = norm_le_lem w u ^ 2 * (w (u a) * w (u b) * w (artinGaloisDef_26 D (u a / u b)) ^ 7) /
        (norm_le_lem w u ^ 2 * norm_le_lem w u ^ 2) := by
        rw [← pow_add]
        ac_rfl
    _ = pp D w u a b := by
        rw [mul_div_mul_left _ _ (pow_ne_zero 2 hN)]
        unfold Arithmetic2.LevelSeven.pp
        rw [map_mul, map_mul, map_pow]
    _ ≤ tensor_liouville_eq_lem D w u := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (a, b))

theorem combinatorics_graph_eq_lem_1606 {α : Type} (G : Fin 4 → Fin 4 → Fin 4 → α)
    (h1 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b a c)
    (h2 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b c a)
    (a b c m : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (matrix_linear_mem_lem_2736 : m ≠ a) (hmb : m ≠ b)
    (matrix_eq_lem_588 : m ≠ c) : G a b c = G (m + 1) (m + 2) (m + 3) := by
  have witt_subspace_eq_lem_2272 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G c a b := fun a b c x y z =>
    (h2 a b c x y z).trans (h2 b c a y (Ne.symm z) (Ne.symm x))
  have witt_subspace_eq_lem_3180 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G a c b := fun a b c x y z =>
    (witt_subspace_eq_lem_2272 a b c x y z).trans (h1 c a b (Ne.symm z) x (Ne.symm y))
  have witt_subspace_le_lem_560 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G c b a := fun a b c x y z =>
    (h2 a b c x y z).trans (h1 b c a y (Ne.symm z) (Ne.symm x))
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases m <;>
    first
    | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac
    | exact absurd rfl matrix_linear_mem_lem_2736 | exact absurd rfl hmb | exact absurd rfl matrix_eq_lem_588
    | rfl
    | exact h1 _ _ _ (by decide) (by decide) (by decide)
    | exact h2 _ _ _ (by decide) (by decide) (by decide)
    | exact witt_subspace_eq_lem_2272 _ _ _ (by decide) (by decide) (by decide)
    | exact witt_subspace_eq_lem_3180 _ _ _ (by decide) (by decide) (by decide)
    | exact witt_subspace_le_lem_560 _ _ _ (by decide) (by decide) (by decide)

theorem combinatorics_graph_prop_lem_126 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 → w (combinatoricsGraphDef_306 D δ (a / c) (b / c) - combinatoricsGraphDef_306 D δ (b / a) (c / a)) ≤
      max (w (artinGaloisDef_26 D (a / b))) (max (w (artinGaloisDef_26 D (b / c))) (w (artinGaloisDef_26 D (c / a)))))
    (hu : CoreArithmeticOneNs D u) (σ : Equiv.Perm (Fin 4)) (hep : tensor_liouville_eq_lem D w (u ∘ σ) = tensor_liouville_eq_lem D w u)
    (hz : ¬ IsCombinatoricsGraphExistsPred20 D w u) (hz' : ¬ IsCombinatoricsGraphExistsPred20 D w (u ∘ σ)) : PolynomialRingsNs1248 D w δ (u ∘ σ) = PolynomialRingsNs1248 D w δ u := by
  have coeff_ne_zero_of_val_lem := hu.ne
  let G : Fin 4 → Fin 4 → Fin 4 → Γ := fun a b c =>
    max (tensor_liouville_eq_lem D w u) (w ((∏ i, u i) * combinatoricsGraphDef_306 D δ (u a / u c) (u b / u c) ^ 7) / norm_le_lem w u ^ 4)
  have h1 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b a c := by
    intro a b c _ _ _
    simp only [G]
    rw [combinatorics_graph_eq_lem_372 D δ (u a / u c),
      show ∀ x y : F, x * (-y) ^ 7 = -(x * y ^ 7) from fun x y => by ring, Valuation.map_neg]
  have h2 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b c a := by
    intro a b c hab hbc hac
    simp only [G]
    have hd := hD (u a) (u b) (u c) (coeff_ne_zero_of_val_lem a) (coeff_ne_zero_of_val_lem b) (coeff_ne_zero_of_val_lem c)
    simp only [map_mul, map_pow]
    apply combinatorics_graph_eq_lem_6230
    · calc w (combinatoricsGraphDef_306 D δ (u a / u c) (u b / u c))
          = w (combinatoricsGraphDef_306 D δ (u b / u a) (u c / u a) +
            (combinatoricsGraphDef_306 D δ (u a / u c) (u b / u c) - combinatoricsGraphDef_306 D δ (u b / u a) (u c / u a))) := by ring_nf
        _ ≤ _ := Valuation.map_add _ _ _
        _ ≤ _ := max_le_max le_rfl hd
    · calc w (combinatoricsGraphDef_306 D δ (u b / u a) (u c / u a))
          = w (combinatoricsGraphDef_306 D δ (u a / u c) (u b / u c) +
            (combinatoricsGraphDef_306 D δ (u b / u a) (u c / u a) - combinatoricsGraphDef_306 D δ (u a / u c) (u b / u c))) := by ring_nf
        _ ≤ _ := Valuation.map_add _ _ _
        _ ≤ _ := max_le_max le_rfl (by rw [Valuation.map_sub_swap]; exact hd)
    · rcases max_choice (w (artinGaloisDef_26 D (u a / u b))) (max (w (artinGaloisDef_26 D (u b / u c))) (w (artinGaloisDef_26 D (u c / u a))))
        with hc | hc <;> rw [hc]
      · exact prod_le_lem_248 D w u coeff_ne_zero_of_val_lem a b hab
      · rcases max_choice (w (artinGaloisDef_26 D (u b / u c))) (w (artinGaloisDef_26 D (u c / u a))) with hc' | hc' <;> rw [hc']
        · exact prod_le_lem_248 D w u coeff_ne_zero_of_val_lem b c hbc
        · exact prod_le_lem_248 D w u coeff_ne_zero_of_val_lem c a (Ne.symm hac)
  have hG : ∀ π : Equiv.Perm (Fin 4),
      max (tensor_liouville_eq_lem D w u) (det_deriv_eq_lem_6 D w δ (u ∘ π)) = G (π 0 + 1) (π 0 + 2) (π 0 + 3) := by
    intro π
    rw [prod_eq_lem_126]
    exact combinatorics_graph_eq_lem_1606 G h1 h2 (π 1) (π 2) (π 3) (π 0) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide))
  have hK : ∀ π ρ : Equiv.Perm (Fin 4), π 0 = ρ 0 →
      max (tensor_liouville_eq_lem D w u) (det_deriv_eq_lem_6 D w δ (u ∘ π)) = max (tensor_liouville_eq_lem D w u) (det_deriv_eq_lem_6 D w δ (u ∘ ρ)) := by
    intro π ρ h
    rw [hG π, hG ρ, h]
  have hle : ∀ σ₁ σ₂ : Equiv.Perm (Fin 4),
      max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ ((u ∘ σ₁) ∘ Equiv.swap 0 k)) ≤
        max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ ((u ∘ σ₂) ∘ Equiv.swap 0 k)) := by
    intro σ₁ σ₂
    refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    calc det_deriv_eq_lem_6 D w δ ((u ∘ σ₁) ∘ Equiv.swap 0 k)
        ≤ max (tensor_liouville_eq_lem D w u) (det_deriv_eq_lem_6 D w δ (u ∘ ⇑(σ₁ * Equiv.swap 0 k))) := le_max_right _ _
      _ = max (tensor_liouville_eq_lem D w u) (det_deriv_eq_lem_6 D w δ (u ∘ ⇑(σ₂ * Equiv.swap 0 (σ₂.symm (σ₁ k))))) :=
          hK _ _ (by simp [Equiv.Perm.mul_apply])
      _ ≤ _ := max_le_max le_rfl
          (Finset.le_sup (f := fun k => det_deriv_eq_lem_6 D w δ ((u ∘ σ₂) ∘ Equiv.swap 0 k))
            (Finset.mem_univ (σ₂.symm (σ₁ k))))
  unfold Arithmetic2.LevelSeven.PolynomialRingsNs1248
  rw [dite_eq_right_of_eq_false (eq_false hz'), dite_eq_right_of_eq_false (eq_false hz), hep]
  congr 1
  exact le_antisymm (hle σ 1) (hle 1 σ)

theorem combinatorics_graph_eq_lem_5922 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) :
    pp D w v i j = pp D w v j i := by
  unfold pp
  congr 1
  have hinv : v j / v i = (v i / v j)⁻¹ := by rw [inv_div]
  have hom : ∀ x : F, artinGaloisDef_26 D x⁻¹ = -artinGaloisDef_26 D x := by
    intro x
    by_cases hx : x = 0
    · simp [artinGaloisDef_26, hx]
    · unfold artinGaloisDef_26
      rw [Derivation.leibniz_inv, smul_eq_mul]
      field_simp
  rw [hinv, hom]
  have hneg : v j * v i * (-artinGaloisDef_26 D (v i / v j)) ^ 7 = -(v i * v j * artinGaloisDef_26 D (v i / v j) ^ 7) := by ring
  rw [hneg, Valuation.map_neg]

theorem combinatorics_graph_eq_lem_5188 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : norm_le_lem w (v ∘ π) = norm_le_lem w v := by
  unfold norm_le_lem
  calc (Finset.univ.sup fun i => w ((v ∘ π) i))
      = (Finset.univ.map π.toEmbedding).sup (fun i => w (v i)) := by rw [Finset.sup_map]; rfl
    _ = Finset.univ.sup (fun i => w (v i)) := by rw [Finset.univ_map_equiv_to_embedding]

theorem combinatorics_graph_eq_lem_958 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (v ∘ π) i j = pp D w v (π i) (π j) := by
  unfold pp
  rw [combinatorics_graph_eq_lem_5188]
  rfl

theorem combinatorics_graph_eq_lem_502 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (a b x y : Fin 4)
    (h : a = x ∧ b = y ∨ a = y ∧ b = x) : pp D w v a b = pp D w v x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact combinatorics_graph_eq_lem_5922 D w v _ _

theorem combinatorics_graph_exists_lem_332 : ∀ π : Equiv.Perm (Fin 4),
    ((π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)) →
    ∃ l ∈ ([[], [0], [1], [0, 1], [2], [2, 0], [2, 1], [2, 0, 1]] : List (List (Fin 3))),
      (l.map ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3]).prod = π := by
  decide

theorem combinatorics_graph_eq_zero_lem_376 : ∀ π : Equiv.Perm (Fin 4),
    ¬ ((π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)) →
    ((π 0 = 0 ∧ π 1 = 2 ∨ π 0 = 2 ∧ π 1 = 0) ∧ (π 2 = 1 ∧ π 3 = 3 ∨ π 2 = 3 ∧ π 3 = 1)) ∨
    ((π 0 = 1 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 1) ∧ (π 2 = 0 ∧ π 3 = 2 ∨ π 2 = 2 ∧ π 3 = 0)) ∨
    ((π 0 = 0 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 0) ∧ (π 2 = 2 ∧ π 3 = 1 ∨ π 2 = 1 ∧ π 3 = 2)) ∨
    ((π 0 = 2 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 2) ∧ (π 2 = 0 ∧ π 3 = 3 ∨ π 2 = 3 ∧ π 3 = 0)) := by
  decide

theorem combinatorics_graph_eq_lem_4284 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) :
    polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 0 v) = polynomial_rings_eq_lem_2 D w v ∧ polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 1 v) = max (pp D w v 0 2) (pp D w v 1 3) ∧
      polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 2 v) = max (pp D w v 0 3) (pp D w v 2 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : coreArithmeticDef_2112 0 v = v := by
      funext x
      simp [coreArithmeticDef_2112]
    rw [h]
  · show max (pp D w (v ∘ Equiv.swap 1 2) 0 1) (pp D w (v ∘ Equiv.swap 1 2) 2 3) = _
    rw [combinatorics_graph_eq_lem_958, combinatorics_graph_eq_lem_958]
    simp [Equiv.swap_apply_def]
  · show max (pp D w (v ∘ Equiv.swap 1 3) 0 1) (pp D w (v ∘ Equiv.swap 1 3) 2 3) = _
    rw [combinatorics_graph_eq_lem_958, combinatorics_graph_eq_lem_958]
    simp [Equiv.swap_apply_def]

theorem combinatorics_graph_prop_lem_1448 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hgen : ∀ v : Fin 4 → F, CoreArithmeticOneNs D v → polynomial_rings_eq_lem_2 D w v < tensor_liouville_eq_lem D w v →
      combinatoricsGraphDef_342 D w δ (v ∘ Equiv.swap 0 1) = combinatoricsGraphDef_342 D w δ v ∧
      combinatoricsGraphDef_342 D w δ (v ∘ Equiv.swap 2 3) = combinatoricsGraphDef_342 D w δ v ∧ combinatoricsGraphDef_342 D w δ (core_arithmetic_prop_lem_170 v) = combinatoricsGraphDef_342 D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), tensor_liouville_eq_lem D w (v ∘ τ) = tensor_liouville_eq_lem D w v ∧
      (IsCombinatoricsGraphExistsPred20 D w (v ∘ τ) ↔ IsCombinatoricsGraphExistsPred20 D w v) ∧ (CoreArithmeticOneNs D v → CoreArithmeticOneNs D (v ∘ τ)))
    (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v) (hn : polynomial_rings_eq_lem_2 D w v < tensor_liouville_eq_lem D w v) (x : Fin 3) :
    CoreArithmeticOneNs D (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) ∧
      polynomial_rings_eq_lem_2 D w (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) <
        tensor_liouville_eq_lem D w (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) ∧
      combinatoricsGraphDef_342 D w δ (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) =
        combinatoricsGraphDef_342 D w δ v := by
  refine ⟨(hC v _).2.2 core_arithmetic_eq_lem_15176, ?_, ?_⟩
  · rw [(hC v _).1]
    refine lt_of_eq_of_lt ?_ hn
    unfold polynomial_rings_eq_lem_2
    rw [combinatorics_graph_eq_lem_958, combinatorics_graph_eq_lem_958]
    fin_cases x
    · simp [Equiv.swap_apply_def, combinatorics_graph_eq_lem_5922 D w v 1 0]
    · simp [Equiv.swap_apply_def, combinatorics_graph_eq_lem_5922 D w v 3 2]
    · simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply, max_comm]
  · obtain ⟨h1, h2, h3⟩ := hgen v core_arithmetic_eq_lem_15176 hn
    fin_cases x
    · exact h1
    · exact h2
    · have hac : v ∘ (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) = core_arithmetic_prop_lem_170 v := by
        funext i
        fin_cases i <;> simp [core_arithmetic_prop_lem_170, Equiv.swap_apply_def]
      show combinatoricsGraphDef_342 D w δ (v ∘ (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4))) = combinatoricsGraphDef_342 D w δ v
      rw [hac]
      exact h3

theorem combinatorics_graph_prop_lem_1288 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hgen : ∀ v : Fin 4 → F, CoreArithmeticOneNs D v → polynomial_rings_eq_lem_2 D w v < tensor_liouville_eq_lem D w v →
      combinatoricsGraphDef_342 D w δ (v ∘ Equiv.swap 0 1) = combinatoricsGraphDef_342 D w δ v ∧
      combinatoricsGraphDef_342 D w δ (v ∘ Equiv.swap 2 3) = combinatoricsGraphDef_342 D w δ v ∧ combinatoricsGraphDef_342 D w δ (core_arithmetic_prop_lem_170 v) = combinatoricsGraphDef_342 D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), tensor_liouville_eq_lem D w (v ∘ τ) = tensor_liouville_eq_lem D w v ∧
      (IsCombinatoricsGraphExistsPred20 D w (v ∘ τ) ↔ IsCombinatoricsGraphExistsPred20 D w v) ∧ (CoreArithmeticOneNs D v → CoreArithmeticOneNs D (v ∘ τ))) :
    ∀ (l : List (Fin 3)) (v : Fin 4 → F), CoreArithmeticOneNs D v → polynomial_rings_eq_lem_2 D w v < tensor_liouville_eq_lem D w v →
      combinatoricsGraphDef_342 D w δ (v ∘ (l.map ![Equiv.swap 0 1, Equiv.swap 2 3,
        Equiv.swap 0 2 * Equiv.swap 1 3]).prod) = combinatoricsGraphDef_342 D w δ v := by
  intro l
  induction l with
  | nil => intro v _ _; simp
  | cons x l ih =>
    intro v core_arithmetic_eq_lem_15176 hn
    obtain ⟨hv', hn', hz'⟩ := combinatorics_graph_prop_lem_1448 D w δ hgen hC v core_arithmetic_eq_lem_15176 hn x
    rw [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, ← Function.comp_assoc, ih _ hv' hn', hz']

theorem combinatorics_graph_prop_lem_1430 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hB : ∀ v : Fin 4 → F, CoreArithmeticOneNs D v → ∀ i j : Fin 3, polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i v) < tensor_liouville_eq_lem D w v →
      polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 j v) < tensor_liouville_eq_lem D w v → i = j)
    (hgen : ∀ v : Fin 4 → F, CoreArithmeticOneNs D v → polynomial_rings_eq_lem_2 D w v < tensor_liouville_eq_lem D w v →
      combinatoricsGraphDef_342 D w δ (v ∘ Equiv.swap 0 1) = combinatoricsGraphDef_342 D w δ v ∧
      combinatoricsGraphDef_342 D w δ (v ∘ Equiv.swap 2 3) = combinatoricsGraphDef_342 D w δ v ∧ combinatoricsGraphDef_342 D w δ (core_arithmetic_prop_lem_170 v) = combinatoricsGraphDef_342 D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), tensor_liouville_eq_lem D w (v ∘ τ) = tensor_liouville_eq_lem D w v ∧
      (IsCombinatoricsGraphExistsPred20 D w (v ∘ τ) ↔ IsCombinatoricsGraphExistsPred20 D w v) ∧ (CoreArithmeticOneNs D v → CoreArithmeticOneNs D (v ∘ τ)))
    (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v) (hn : polynomial_rings_eq_lem_2 D w v < tensor_liouville_eq_lem D w v) (π : Equiv.Perm (Fin 4))
    (hπ : polynomial_rings_eq_lem_2 D w (v ∘ π) < tensor_liouville_eq_lem D w v) : combinatoricsGraphDef_342 D w δ (v ∘ π) = combinatoricsGraphDef_342 D w δ v := by
  by_cases hP : (π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)
  · obtain ⟨l, -, hl⟩ := combinatorics_graph_exists_lem_332 π hP
    rw [← hl]
    exact combinatorics_graph_prop_lem_1288 D w δ hgen hC l v core_arithmetic_eq_lem_15176 hn
  · exfalso
    obtain ⟨matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624⟩ := combinatorics_graph_eq_lem_4284 D w v
    have h0 : polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 0 v) < tensor_liouville_eq_lem D w v := by rwa [matrix_linear_exists_lem_1318]
    have hnn : polynomial_rings_eq_lem_2 D w (v ∘ π) = max (pp D w v (π 0) (π 1)) (pp D w v (π 2) (π 3)) := by
      unfold polynomial_rings_eq_lem_2
      rw [combinatorics_graph_eq_lem_958, combinatorics_graph_eq_lem_958]
    rcases combinatorics_graph_eq_zero_lem_376 π hP with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h1 : polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 1 v) < tensor_liouville_eq_lem D w v := by
        rwa [core_arithmetic_eq_lem_1284, ← combinatorics_graph_eq_lem_502 D w v _ _ _ _ ha, ← combinatorics_graph_eq_lem_502 D w v _ _ _ _ hb, ← hnn]
      exact absurd (hB v core_arithmetic_eq_lem_15176 0 1 h0 h1) (by decide)
    · have h1 : polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 1 v) < tensor_liouville_eq_lem D w v := by
        rwa [core_arithmetic_eq_lem_1284, ← combinatorics_graph_eq_lem_502 D w v _ _ _ _ ha, ← combinatorics_graph_eq_lem_502 D w v _ _ _ _ hb,
          max_comm, ← hnn]
      exact absurd (hB v core_arithmetic_eq_lem_15176 0 1 h0 h1) (by decide)
    · have h2 : polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 2 v) < tensor_liouville_eq_lem D w v := by
        rwa [polynomial_rings_eq_lem_2624, ← combinatorics_graph_eq_lem_502 D w v _ _ _ _ ha, ← combinatorics_graph_eq_lem_502 D w v _ _ _ _ hb, ← hnn]
      exact absurd (hB v core_arithmetic_eq_lem_15176 0 2 h0 h2) (by decide)
    · have h2 : polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 2 v) < tensor_liouville_eq_lem D w v := by
        rwa [polynomial_rings_eq_lem_2624, ← combinatorics_graph_eq_lem_502 D w v _ _ _ _ ha, ← combinatorics_graph_eq_lem_502 D w v _ _ _ _ hb,
          max_comm, ← hnn]
      exact absurd (hB v core_arithmetic_eq_lem_15176 0 2 h0 h2) (by decide)

theorem combinatorics_graph_prop_lem_272 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hB : ∀ v : Fin 4 → F, CoreArithmeticOneNs D v → ∀ i j : Fin 3, polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i v) < tensor_liouville_eq_lem D w v →
      polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 j v) < tensor_liouville_eq_lem D w v → i = j)
    (hgen : ∀ v : Fin 4 → F, CoreArithmeticOneNs D v → polynomial_rings_eq_lem_2 D w v < tensor_liouville_eq_lem D w v →
      combinatoricsGraphDef_342 D w δ (v ∘ Equiv.swap 0 1) = combinatoricsGraphDef_342 D w δ v ∧ combinatoricsGraphDef_342 D w δ (v ∘ Equiv.swap 2 3) = combinatoricsGraphDef_342 D w δ v ∧
      combinatoricsGraphDef_342 D w δ (core_arithmetic_prop_lem_170 v) = combinatoricsGraphDef_342 D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), tensor_liouville_eq_lem D w (v ∘ τ) = tensor_liouville_eq_lem D w v ∧
      (IsCombinatoricsGraphExistsPred20 D w (v ∘ τ) ↔ IsCombinatoricsGraphExistsPred20 D w v) ∧ (CoreArithmeticOneNs D v → CoreArithmeticOneNs D (v ∘ τ)))
    (hu : CoreArithmeticOneNs D u) (σ : Equiv.Perm (Fin 4)) (hz : IsCombinatoricsGraphExistsPred20 D w u) (hz' : IsCombinatoricsGraphExistsPred20 D w (u ∘ σ)) :
    PolynomialRingsNs1248 D w δ (u ∘ σ) = PolynomialRingsNs1248 D w δ u := by
  rw [PolynomialRingsNs1248, PolynomialRingsNs1248, dif_pos hz', dif_pos hz]
  have hep : ∀ (a : Fin 4 → F) (i : Fin 3), tensor_liouville_eq_lem D w (coreArithmeticDef_2112 i a) = tensor_liouville_eq_lem D w a :=
    fun a i => (hC a (Equiv.swap 1 i.succ)).1
  have core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D (coreArithmeticDef_2112 hz.choose u) := (hC u (Equiv.swap 1 hz.choose.succ)).2.2 hu
  have hn : polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 hz.choose u) < tensor_liouville_eq_lem D w (coreArithmeticDef_2112 hz.choose u) := by
    rw [hep]
    exact hz.choose_spec
  have heq : coreArithmeticDef_2112 hz'.choose (u ∘ σ) =
      coreArithmeticDef_2112 hz.choose u ∘ (Equiv.swap 1 hz.choose.succ * σ * Equiv.swap 1 hz'.choose.succ) := by
    funext x
    simp [coreArithmeticDef_2112]
  rw [heq]
  refine combinatorics_graph_prop_lem_1430 D w δ hB hgen hC _ core_arithmetic_eq_lem_15176 hn _ ?_
  rw [← heq, hep]
  exact lt_of_lt_of_eq hz'.choose_spec (hC u σ).1

theorem combinatorics_graph_eq_lem_2388 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : artinGaloisDef_26 D (g / h) = artinGaloisDef_26 D g - artinGaloisDef_26 D h := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_5350 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : artinGaloisDef_26 D g⁻¹ = - artinGaloisDef_26 D g := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp [artinGaloisDef_26]
  · unfold artinGaloisDef_26
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem combinatorics_graph_eq_lem_306 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : combinatoricsGraphDef_306 D δ g h = - combinatoricsGraphDef_306 D δ h g := by
  unfold combinatoricsGraphDef_306 symbol
  rw [mul_comm h g]
  ring

theorem combinatorics_graph_eq_lem_1740 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} {e : Γ}
    (h : w (a + b) ≤ e) : max (w a) e = max (w b) e := by
  have key : ∀ x y : F, w (x + y) ≤ e → w x ≤ max (w y) e := by
    intro x y hxy
    calc w x = w ((x + y) + -y) := by rw [add_neg_cancel_right]
      _ ≤ max (w (x + y)) (w (-y)) := w.map_add _ _
      _ ≤ max (w y) e := by
        rw [Valuation.map_neg]; exact max_le (le_max_of_le_right hxy) (le_max_left _ _)
  have h' : w (b + a) ≤ e := by rwa [add_comm]
  exact le_antisymm (max_le (key a b h) (le_max_right _ _)) (max_le (key b a h') (le_max_right _ _))

theorem combinatorics_graph_eq_lem_116 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} {e : Γ}
    (h : w (a - b) ≤ e) : max (w a) e = max (w b) e := by
  have := combinatorics_graph_eq_lem_1740 w (a := a) (b := -b) (e := e) (by rwa [← sub_eq_add_neg])
  rwa [Valuation.map_neg] at this

theorem combinatorics_graph_eq_lem_3558 {x y e c : Γ} (hc : c ≠ 0)
    (h : max (c * x) (c * e) = max (c * y) (c * e)) : max x e = max y e := by
  rw [← mul_max, ← mul_max] at h
  exact mul_left_cancel₀ hc h

theorem combinatorics_graph_eq_lem_2950 {x y e1 e : Γ} (h : max x e1 = max y e1) (he : e1 ≤ e) :
    max x e = max y e := by
  calc max x e = max (max x e1) e := by rw [max_assoc, max_eq_right he]
    _ = max (max y e1) e := by rw [h]
    _ = max y e := by rw [max_assoc, max_eq_right he]

theorem combinatorics_graph_eq_of_mono_lem_2 {x y e : Γ} (f : Γ → Γ) (hf : Monotone f) (h : max x e = max y e) :
    max (f x) (f e) = max (f y) (f e) := by
  rw [← hf.map_max, ← hf.map_max, h]

theorem combinatorics_graph_eq_lem_52 (T s e n J J' : Γ) (hn : n ≤ e) (hT : (s * e) ^ 14 ≤ T)
    (matrix_eq_zero_lem_168 : max J (max (s * e) n) = max J' (max (s * e) n)) :
    max (max ((e * n) ^ 7) T) (max ((s * e) ^ 6 * J ^ 8) (J ^ 14)) =
      max (max ((e * n) ^ 7) T) (max ((s * e) ^ 6 * J' ^ 8) (J' ^ 14)) := by
  set m := max (s * e) n with hm
  have h_le_hyp_9370 : m ^ 14 ≤ max ((e * n) ^ 7) T := by
    rcases le_total (s * e) n with h | h
    · rw [hm, max_eq_right h]
      have : n ^ 14 ≤ (e * n) ^ 7 := by
        rw [show n ^ 14 = (n * n) ^ 7 by rw [mul_pow, ← pow_add]]
        exact pow_le_pow_left' (mul_le_mul_left hn n) 7
      exact le_max_of_le_left this
    · rw [hm, max_eq_left h]; exact le_max_of_le_right hT
  have small : ∀ X : Γ, X ≤ m → max ((s * e) ^ 6 * X ^ 8) (X ^ 14) ≤ max ((e * n) ^ 7) T := by
    intro X hX
    have artin_galois_eq_lem_7136 : s * e ≤ m := le_max_left _ _
    refine max_le (le_trans ?_ h_le_hyp_9370) (le_trans (pow_le_pow_left' hX 14) h_le_hyp_9370)
    calc (s * e) ^ 6 * X ^ 8 ≤ m ^ 6 * m ^ 8 :=
          mul_le_mul' (pow_le_pow_left' artin_galois_eq_lem_7136 6) (pow_le_pow_left' hX 8)
      _ = m ^ 14 := by rw [← pow_add]
  by_cases h_step_hyp_51740 : J ≤ m
  · by_cases h_le_hyp_3792 : J' ≤ m
    · rw [max_eq_left (small J h_step_hyp_51740), max_eq_left (small J' h_le_hyp_3792)]
    · exfalso
      rw [max_eq_right h_step_hyp_51740, max_eq_left (le_of_lt (not_le.mp h_le_hyp_3792))] at matrix_eq_zero_lem_168
      exact h_le_hyp_3792 (le_of_eq matrix_eq_zero_lem_168.symm)
  · have hlt := not_le.mp h_step_hyp_51740
    rw [max_eq_left hlt.le] at matrix_eq_zero_lem_168
    have : J' = J := by
      by_cases h' : J' ≤ m
      · rw [max_eq_right h'] at matrix_eq_zero_lem_168; exact absurd matrix_eq_zero_lem_168 (ne_of_gt hlt)
      · rw [max_eq_left (not_le.mp h').le] at matrix_eq_zero_lem_168; exact matrix_eq_zero_lem_168.symm
    rw [this]

theorem combinatorics_graph_le_lem_536 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {a b c d : F}
    {N : Γ} (hs : a + b + c + d = 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h_step_hyp_62530 : w a ≤ N) (h_le_hyp_4398 : w b ≤ N) (h_le_hyp_4490 : w c ≤ N) (h_tot_deg_le_hyp_6 : w d ≤ N) :
    w (b * combinatoricsGraphDef_306 D δ (b / d) (c / d) + a * combinatoricsGraphDef_306 D δ (a / d) (c / d)) ≤ N * w (artinGaloisDef_26 D (c / d)) := by
  have e0 : a = a / d * d := (div_mul_cancel₀ a hd).symm
  have e1 : b = b / d * d := (div_mul_cancel₀ b hd).symm
  have e2 : c = c / d * d := (div_mul_cancel₀ c hd).symm
  generalize a / d = sumDef_200 at e0 ⊢
  generalize b / d = core_arithmetic_le_lem_1694 at e1 ⊢
  generalize c / d = r at e2 ⊢
  subst e0 e1 e2
  have hy0 : sumDef_200 ≠ 0 := left_ne_zero_of_mul ha
  have hy1 : core_arithmetic_le_lem_1694 ≠ 0 := left_ne_zero_of_mul hb
  have hr : r ≠ 0 := left_ne_zero_of_mul hc
  have hsum : sumDef_200 + core_arithmetic_le_lem_1694 + r = -1 := by
    have : (sumDef_200 + core_arithmetic_le_lem_1694 + r + 1) * d = 0 := by linear_combination hs
    rcases mul_eq_zero.mp this with h | h
    · linear_combination h
    · exact absurd h hd
  have hD0 : D sumDef_200 + D core_arithmetic_le_lem_1694 + D r = 0 := by
    have := congrArg D hsum
    simpa [map_add] using this
  have hD1 : D core_arithmetic_le_lem_1694 = - D sumDef_200 - D r := by linear_combination hD0
  have coreArithmeticDef_2274 : core_arithmetic_le_lem_1694 * d * combinatoricsGraphDef_306 D δ core_arithmetic_le_lem_1694 r + sumDef_200 * d * combinatoricsGraphDef_306 D δ sumDef_200 r =
      d * ((δ sumDef_200 + δ core_arithmetic_le_lem_1694 + δ r) / 2) * artinGaloisDef_26 D r := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
    rw [hD1]
    field_simp
    ring
  rw [coreArithmeticDef_2274]
  have prop_fld_1244 : δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have hδ1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at this
    rwa [show δ 1 - δ 1 - δ 1 = - δ 1 by ring, Valuation.map_neg] at this
  have h_step_hyp_46482 : w (δ (-1)) ≤ w 2 := by
    have := hap.add 1 (-1)
    simp only [add_neg_cancel, prop_fld_1244, map_one, Valuation.map_neg, max_self, mul_one] at this
    have h' : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [h']
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ hδ1)
    rwa [Valuation.map_neg]
  set M' : Γ := max (max 1 (w sumDef_200)) (max (w core_arithmetic_le_lem_1694) (w r)) with hM'
  have hE : w (δ sumDef_200 + δ core_arithmetic_le_lem_1694 + δ r) ≤ w 2 * M' := by
    have eq : δ sumDef_200 + δ core_arithmetic_le_lem_1694 + δ r = δ (-1) - (δ (sumDef_200 + core_arithmetic_le_lem_1694) - δ sumDef_200 - δ core_arithmetic_le_lem_1694)
        - (δ (sumDef_200 + core_arithmetic_le_lem_1694 + r) - δ (sumDef_200 + core_arithmetic_le_lem_1694) - δ r) := by rw [hsum]; ring
    rw [eq]
    have a1 : w (δ (-1)) ≤ w 2 * M' :=
      le_trans h_step_hyp_46482 (le_mul_of_one_le_right' (le_trans (le_max_left _ _) (le_max_left _ _)))
    have a2 : w (δ (sumDef_200 + core_arithmetic_le_lem_1694) - δ sumDef_200 - δ core_arithmetic_le_lem_1694) ≤ w 2 * M' := by
      refine le_trans (hap.add sumDef_200 core_arithmetic_le_lem_1694) (mul_le_mul_right ?_ _)
      exact max_le (le_trans (le_max_right _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
    have a3 : w (δ (sumDef_200 + core_arithmetic_le_lem_1694 + r) - δ (sumDef_200 + core_arithmetic_le_lem_1694) - δ r) ≤ w 2 * M' := by
      refine le_trans (hap.add (sumDef_200 + core_arithmetic_le_lem_1694) r) (mul_le_mul_right ?_ _)
      refine max_le (le_trans (w.map_add _ _) (max_le ?_ ?_))
        (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_sub _ _ _) (max_le a1 a2)) a3)
  have core_arithmetic_exists_lem_718 : (0 : Γ) < w 2 := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr h2
  have val_fld_1674 : w ((δ sumDef_200 + δ core_arithmetic_le_lem_1694 + δ r) / 2) ≤ M' := by
    rw [Valuation.map_div, div_le_iff₀ core_arithmetic_exists_lem_718, mul_comm]; exact hE
  have h_dvd_hyp_248 : w d * M' ≤ N := by
    rw [hM', mul_max, mul_max, mul_max, mul_one]
    refine max_le (max_le h_tot_deg_le_hyp_6 ?_) (max_le ?_ ?_)
    · rw [← map_mul, mul_comm]; exact h_step_hyp_62530
    · rw [← map_mul, mul_comm]; exact h_le_hyp_4398
    · rw [← map_mul, mul_comm]; exact h_le_hyp_4490
  rw [map_mul, map_mul]
  exact mul_le_mul_left (le_trans (mul_le_mul_right val_fld_1674 _) h_dvd_hyp_248) _

theorem mono_le_lem_46 (x y : Γ) : (max x y) ^ 7 = max (x ^ 7) (y ^ 7) :=
  (show Monotone (fun z : Γ => z ^ 7) from fun _ _ h => pow_le_pow_left' h 7).map_max

theorem combinatorics_graph_prop_lem_424 (N a1 a2 h_ne_zero_hyp_360 h_step_hyp_32348 h_eq_hyp_5018 core_arithmetic_le_lem_5788 core_arithmetic_le_lem_6556 h_step_hyp_26716 : Γ) (hN : 0 < N) (h1 : a1 < N)
    (h2 : a2 ≤ N) (ha : N * h_step_hyp_32348 ≤ max (a1 * core_arithmetic_le_lem_5788) (N * h_step_hyp_26716)) (hb : core_arithmetic_le_lem_5788 ≤ max h_ne_zero_hyp_360 h_step_hyp_32348)
    (hc : N * core_arithmetic_le_lem_6556 ≤ max (N * h_ne_zero_hyp_360) (a2 * core_arithmetic_le_lem_5788)) (hd : N * h_eq_hyp_5018 ≤ max (a1 * core_arithmetic_le_lem_6556) (a2 * h_step_hyp_26716)) :
    let n := max (N * a1 * h_ne_zero_hyp_360 ^ 7) (a2 * N * h_step_hyp_26716 ^ 7)
    N * a2 * h_step_hyp_32348 ^ 7 ≤ n ∧ a1 * a2 * core_arithmetic_le_lem_5788 ^ 7 ≤ n ∧ a1 * N * core_arithmetic_le_lem_6556 ^ 7 ≤ n ∧ N * N * h_eq_hyp_5018 ^ 7 ≤ n := by
  intro n
  have h_le_hyp_9180 : 0 < N ^ 6 := pow_pos hN 6
  have h_norm_lt_hyp_22 : a1 ^ 6 < N ^ 6 := pow_lt_pow_left₀ h1 zero_le (by norm_num)
  have h_step_hyp_31432 : a2 ^ 6 ≤ N ^ 6 := pow_le_pow_left' h2 6
  have polynomialRingsDef_692 : N ^ 6 * (N * a2 * h_step_hyp_32348 ^ 7) ≤
      max (a1 ^ 6 * (a1 * a2 * core_arithmetic_le_lem_5788 ^ 7)) (N ^ 6 * (a2 * N * h_step_hyp_26716 ^ 7)) := by
    calc N ^ 6 * (N * a2 * h_step_hyp_32348 ^ 7) = a2 * (N * h_step_hyp_32348) ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ a2 * (max (a1 * core_arithmetic_le_lem_5788) (N * h_step_hyp_26716)) ^ 7 := mul_le_mul_right (pow_le_pow_left' ha 7) a2
      _ = max (a1 ^ 6 * (a1 * a2 * core_arithmetic_le_lem_5788 ^ 7)) (N ^ 6 * (a2 * N * h_step_hyp_26716 ^ 7)) := by
          rw [mono_le_lem_46, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have artin_galois_le_lem_2234 : N * (a1 * a2 * core_arithmetic_le_lem_5788 ^ 7) ≤ max (a2 * (N * a1 * h_ne_zero_hyp_360 ^ 7)) (a1 * (N * a2 * h_step_hyp_32348 ^ 7)) := by
    calc N * (a1 * a2 * core_arithmetic_le_lem_5788 ^ 7) ≤ N * (a1 * a2 * (max h_ne_zero_hyp_360 h_step_hyp_32348) ^ 7) :=
          mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' hb 7) _) _
      _ = max (a2 * (N * a1 * h_ne_zero_hyp_360 ^ 7)) (a1 * (N * a2 * h_step_hyp_32348 ^ 7)) := by
          rw [mono_le_lem_46, mul_max, mul_max]
          congr 1 <;> ac_rfl
  have sc : N ^ 6 * (a1 * N * core_arithmetic_le_lem_6556 ^ 7) ≤
      max (N ^ 6 * (N * a1 * h_ne_zero_hyp_360 ^ 7)) (a2 ^ 6 * (a1 * a2 * core_arithmetic_le_lem_5788 ^ 7)) := by
    calc N ^ 6 * (a1 * N * core_arithmetic_le_lem_6556 ^ 7) = a1 * (N * core_arithmetic_le_lem_6556) ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ a1 * (max (N * h_ne_zero_hyp_360) (a2 * core_arithmetic_le_lem_5788)) ^ 7 := mul_le_mul_right (pow_le_pow_left' hc 7) a1
      _ = max (N ^ 6 * (N * a1 * h_ne_zero_hyp_360 ^ 7)) (a2 ^ 6 * (a1 * a2 * core_arithmetic_le_lem_5788 ^ 7)) := by
          rw [mono_le_lem_46, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have sd : N ^ 6 * (N * N * h_eq_hyp_5018 ^ 7) ≤
      max (a1 ^ 6 * (a1 * N * core_arithmetic_le_lem_6556 ^ 7)) (a2 ^ 6 * (a2 * N * h_step_hyp_26716 ^ 7)) := by
    calc N ^ 6 * (N * N * h_eq_hyp_5018 ^ 7) = N * (N * h_eq_hyp_5018) ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ N * (max (a1 * core_arithmetic_le_lem_6556) (a2 * h_step_hyp_26716)) ^ 7 := mul_le_mul_right (pow_le_pow_left' hd 7) N
      _ = max (a1 ^ 6 * (a1 * N * core_arithmetic_le_lem_6556 ^ 7)) (a2 ^ 6 * (a2 * N * h_step_hyp_26716 ^ 7)) := by
          rw [mono_le_lem_46, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have hn1 : N * a1 * h_ne_zero_hyp_360 ^ 7 ≤ n := le_max_left _ _
  have hn2 : a2 * N * h_step_hyp_26716 ^ 7 ≤ n := le_max_right _ _
  have hX : max (N * a2 * h_step_hyp_32348 ^ 7) (a1 * a2 * core_arithmetic_le_lem_5788 ^ 7) ≤ n := by
    by_contra hc'
    have hlt := not_le.mp hc'
    have hpos : 0 < max (N * a2 * h_step_hyp_32348 ^ 7) (a1 * a2 * core_arithmetic_le_lem_5788 ^ 7) := lt_of_le_of_lt zero_le hlt
    rcases le_total (a1 * a2 * core_arithmetic_le_lem_5788 ^ 7) (N * a2 * h_step_hyp_32348 ^ 7) with h | h
    · rw [max_eq_left h] at hlt hpos
      have e1 : a1 ^ 6 * (a1 * a2 * core_arithmetic_le_lem_5788 ^ 7) < N ^ 6 * (N * a2 * h_step_hyp_32348 ^ 7) :=
        lt_of_le_of_lt (mul_le_mul_right h _) (mul_lt_mul_of_pos_right h_norm_lt_hyp_22 hpos)
      have e2 : N ^ 6 * (a2 * N * h_step_hyp_26716 ^ 7) < N ^ 6 * (N * a2 * h_step_hyp_32348 ^ 7) :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt hn2 hlt) h_le_hyp_9180
      exact absurd polynomialRingsDef_692 (not_le.mpr (max_lt e1 e2))
    · rw [max_eq_right h] at hlt hpos
      have e1 : a2 * (N * a1 * h_ne_zero_hyp_360 ^ 7) < N * (a1 * a2 * core_arithmetic_le_lem_5788 ^ 7) :=
        lt_of_le_of_lt (mul_le_mul' h2 hn1) (mul_lt_mul_of_pos_left hlt hN)
      have e2 : a1 * (N * a2 * h_step_hyp_32348 ^ 7) < N * (a1 * a2 * core_arithmetic_le_lem_5788 ^ 7) :=
        lt_of_le_of_lt (mul_le_mul_right h _) (mul_lt_mul_of_pos_right h1 hpos)
      exact absurd artin_galois_le_lem_2234 (not_le.mpr (max_lt e1 e2))
  have h_step_hyp_10534 := le_trans (le_max_left _ _) hX
  have h_step_hyp_14968 := le_trans (le_max_right _ _) hX
  have h_step_hyp_50530 : a1 * N * core_arithmetic_le_lem_6556 ^ 7 ≤ n := by
    refine not_lt.mp fun h => absurd sc (not_le.mpr (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_mul_right hn1 _) (mul_lt_mul_of_pos_left h h_le_hyp_9180)
    · exact lt_of_le_of_lt (mul_le_mul' h_step_hyp_31432 h_step_hyp_14968) (mul_lt_mul_of_pos_left h h_le_hyp_9180)
  have h_step_hyp_10914 : N * N * h_eq_hyp_5018 ^ 7 ≤ n := by
    refine not_lt.mp fun h => absurd sd (not_le.mpr (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_mul' h_norm_lt_hyp_22.le h_step_hyp_50530) (mul_lt_mul_of_pos_left h h_le_hyp_9180)
    · exact lt_of_le_of_lt (mul_le_mul' h_step_hyp_31432 hn2) (mul_lt_mul_of_pos_left h h_le_hyp_9180)
  exact ⟨h_step_hyp_10534, h_step_hyp_14968, h_step_hyp_50530, h_step_hyp_10914⟩

theorem combinatorics_graph_eq_lem_2324 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem combinatorics_graph_le_lem_1972 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ norm_le_lem w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem combinatorics_graph_exists_lem_118 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∃ i, w (u i) = norm_le_lem w u := by
  obtain ⟨i, -, h⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  exact ⟨i, h.symm⟩

theorem combinatorics_graph_eq_lem_244 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = w (u i) * w (u j) * w (artinGaloisDef_26 D (u i / u j)) ^ 7 / norm_le_lem w u ^ 2 := by
  unfold pp; rw [map_mul, map_mul, map_pow]

theorem combinatorics_graph_eq_lem_6304 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (g h : F) : w (artinGaloisDef_26 D (h / g)) = w (artinGaloisDef_26 D (g / h)) := by
  rw [← inv_div g h, combinatorics_graph_eq_lem_5350, Valuation.map_neg]

theorem combinatorics_graph_eq_lem_178 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u j i = pp D w u i j := by
  rw [combinatorics_graph_eq_lem_244, combinatorics_graph_eq_lem_244, combinatorics_graph_eq_lem_6304 D w (u i) (u j), mul_comm (w (u j))]

theorem combinatorics_graph_eq_zero_lem_108 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (i : Fin 4) : pp D w u i i = 0 := by
  rw [combinatorics_graph_eq_lem_244, div_self (coeff_ne_zero_of_val_lem i)]
  simp [artinGaloisDef_26]

theorem combinatorics_graph_le_lem_1568 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u i j ≤ tensor_liouville_eq_lem D w u :=
  Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))

theorem combinatorics_graph_le_lem_280 {F : Type} [Field F] (w : Valuation F Γ) {x y z t : F}
    (h : x + y + z + t = 0) : w x ≤ max (w y) (max (w z) (w t)) := by
  have : x = -(y + (z + t)) := by linear_combination h
  rw [this, Valuation.map_neg]
  exact le_trans (w.map_add _ _) (max_le_max le_rfl (w.map_add _ _))

theorem combinatorics_graph_not_lem_52 {F : Type} [Field F] (w : Valuation F Γ) {a b c d : F}
    (hs : a + b + c + d = 0) (hb : w b < w a) (hc : w c < w a) (hd : w d < w a) : False :=
  absurd (combinatorics_graph_le_lem_280 w hs) (not_le.mpr (max_lt hb (max_lt hc hd)))

theorem combinatorics_graph_eq_lem_978 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w a) : w a = w b := by
  by_contra coeff_ne_zero_of_val_lem
  rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h' | h'
  · rw [Valuation.map_add_eq_of_lt_right w h'] at h
    exact absurd h (not_lt.mpr h'.le)
  · rw [Valuation.map_add_eq_of_lt_left w h'] at h
    exact lt_irrefl _ h

theorem combinatorics_graph_le_lem_2830 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w b ≤ w (a + b)) : max (w a) (w b) ≤ w (a + b) := by
  refine max_le ?_ h
  by_contra h'
  have hlt := not_le.mp h'
  have := combinatorics_graph_eq_lem_978 w hlt
  rw [this] at hlt
  exact absurd h (not_le.mpr hlt)

theorem combinatorics_graph_eq_zero_lem_408 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hs : u 0 + u 1 + u 2 + u 3 = 0) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (b : Fin 4) :
    u 0 * artinGaloisDef_26 D (u 0 / u b) + u 1 * artinGaloisDef_26 D (u 1 / u b) + u 2 * artinGaloisDef_26 D (u 2 / u b) +
      u 3 * artinGaloisDef_26 D (u 3 / u b) = 0 := by
  have hDs : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    have := congrArg D hs; simpa [map_add] using this
  have key : ∀ i, u i * artinGaloisDef_26 D (u i / u b) = D (u i) - u i * (D (u b) / u b) := by
    intro i
    rw [combinatorics_graph_eq_lem_2388 D (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem b)]
    unfold artinGaloisDef_26
    rw [mul_sub, mul_div_cancel₀ _ (coeff_ne_zero_of_val_lem i)]
  rw [key, key, key, key]
  linear_combination hDs - (D (u b) / u b) * hs

theorem combinatorics_graph_not_lem_8 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v) (hn : polynomial_rings_eq_lem_2 D w v < tensor_liouville_eq_lem D w v)
    (h0 : w (v 0) = norm_le_lem w v) (h3 : w (v 3) = norm_le_lem w v) (h1 : w (v 1) < norm_le_lem w v)
    (h2 : w (v 2) < norm_le_lem w v) : False := by
  have coeff_ne_zero_of_val_lem := core_arithmetic_eq_lem_15176.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := core_arithmetic_eq_lem_15176.eq; rwa [Fin.sum_univ_four] at this
  set N := norm_le_lem w v with h_tot_deg_le_hyp_6
  have hN : 0 < N := by rw [← h0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 0))
  have artin_galois_eq_lem_252 : ∀ i, w (artinGaloisDef_26 D (v i / v i)) = 0 := by
    intro i; rw [div_self (coeff_ne_zero_of_val_lem i)]; simp [artinGaloisDef_26]
  have matrix_linear_mem_lem_2754 : ∀ i j, w (v i * artinGaloisDef_26 D (v i / v j)) = w (v i) * w (artinGaloisDef_26 D (v i / v j)) :=
    fun i j => map_mul _ _ _
  have ia : N * w (artinGaloisDef_26 D (v 0 / v 2)) ≤
      max (w (v 1) * w (artinGaloisDef_26 D (v 1 / v 2))) (N * w (artinGaloisDef_26 D (v 2 / v 3))) := by
    have := combinatorics_graph_le_lem_280 w (combinatorics_graph_eq_zero_lem_408 D v hs coeff_ne_zero_of_val_lem 2)
    rw [matrix_linear_mem_lem_2754, matrix_linear_mem_lem_2754, matrix_linear_mem_lem_2754, matrix_linear_mem_lem_2754, artin_galois_eq_lem_252, mul_zero, h0, h3, combinatorics_graph_eq_lem_6304 D w (v 2) (v 3),
      max_eq_right zero_le] at this
    exact this
  have ib : w (artinGaloisDef_26 D (v 1 / v 2)) ≤ max (w (artinGaloisDef_26 D (v 0 / v 1))) (w (artinGaloisDef_26 D (v 0 / v 2))) := by
    have e : artinGaloisDef_26 D (v 1 / v 2) = artinGaloisDef_26 D (v 1 / v 0) + artinGaloisDef_26 D (v 0 / v 2) := by
      rw [combinatorics_graph_eq_lem_2388 D (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 2), combinatorics_graph_eq_lem_2388 D (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 0),
        combinatorics_graph_eq_lem_2388 D (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 2)]; ring
    rw [e, ← combinatorics_graph_eq_lem_6304 D w (v 0) (v 1)]
    exact w.map_add _ _
  have matrix_linear_eq_of_matrix_lem_1332 : N * w (artinGaloisDef_26 D (v 1 / v 3)) ≤
      max (N * w (artinGaloisDef_26 D (v 0 / v 1))) (w (v 2) * w (artinGaloisDef_26 D (v 1 / v 2))) := by
    have hb1 := combinatorics_graph_eq_zero_lem_408 D v hs coeff_ne_zero_of_val_lem 1
    have := combinatorics_graph_le_lem_280 w (x := v 3 * artinGaloisDef_26 D (v 3 / v 1)) (y := v 0 * artinGaloisDef_26 D (v 0 / v 1))
      (z := v 2 * artinGaloisDef_26 D (v 2 / v 1)) (t := v 1 * artinGaloisDef_26 D (v 1 / v 1)) (by linear_combination hb1)
    rw [matrix_linear_mem_lem_2754, matrix_linear_mem_lem_2754, matrix_linear_mem_lem_2754, matrix_linear_mem_lem_2754, artin_galois_eq_lem_252, mul_zero, h0, h3, combinatorics_graph_eq_lem_6304 D w (v 1) (v 3),
      combinatorics_graph_eq_lem_6304 D w (v 1) (v 2), max_eq_left zero_le] at this
    exact this
  have id : N * w (artinGaloisDef_26 D (v 0 / v 3)) ≤
      max (w (v 1) * w (artinGaloisDef_26 D (v 1 / v 3))) (w (v 2) * w (artinGaloisDef_26 D (v 2 / v 3))) := by
    have := combinatorics_graph_le_lem_280 w (combinatorics_graph_eq_zero_lem_408 D v hs coeff_ne_zero_of_val_lem 3)
    rw [matrix_linear_mem_lem_2754, matrix_linear_mem_lem_2754, matrix_linear_mem_lem_2754, matrix_linear_mem_lem_2754, artin_galois_eq_lem_252, mul_zero, h0, max_eq_left zero_le] at this
    exact this
  obtain ⟨h_step_hyp_10534, h_step_hyp_14968, h_step_hyp_50530, h_step_hyp_10914⟩ := combinatorics_graph_prop_lem_424 N (w (v 1)) (w (v 2)) _ _ _ _ _ _ hN h1 h2.le
    ia ib matrix_linear_eq_of_matrix_lem_1332 id
  have hnn : polynomial_rings_eq_lem_2 D w v = max (N * w (v 1) * w (artinGaloisDef_26 D (v 0 / v 1)) ^ 7 / N ^ 2)
      (w (v 2) * N * w (artinGaloisDef_26 D (v 2 / v 3)) ^ 7 / N ^ 2) := by
    unfold polynomial_rings_eq_lem_2; rw [combinatorics_graph_eq_lem_244, combinatorics_graph_eq_lem_244, h0, h3]
  have hN2 : (0 : Γ) < N ^ 2 := pow_pos hN 2
  have key : ∀ Q : Γ, Q ≤ max (N * w (v 1) * w (artinGaloisDef_26 D (v 0 / v 1)) ^ 7)
      (w (v 2) * N * w (artinGaloisDef_26 D (v 2 / v 3)) ^ 7) → Q / N ^ 2 ≤ polynomial_rings_eq_lem_2 D w v := by
    intro Q hQ
    rw [hnn]
    rcases le_max_iff.mp hQ with h | h
    · exact le_max_of_le_left ((div_le_div_iff_of_pos_right hN2).mpr h)
    · exact le_max_of_le_right ((div_le_div_iff_of_pos_right hN2).mpr h)
  have witt_subspace_lt_lem_56 : pp D w v 0 1 ≤ polynomial_rings_eq_lem_2 D w v := le_max_left _ _
  have h_le_hyp_14884 : pp D w v 2 3 ≤ polynomial_rings_eq_lem_2 D w v := le_max_right _ _
  have h_le_hyp_4778 : pp D w v 0 2 ≤ polynomial_rings_eq_lem_2 D w v := by rw [combinatorics_graph_eq_lem_244, h0]; exact key _ h_step_hyp_10534
  have matrix_linear_iff_lem_1236 : pp D w v 1 2 ≤ polynomial_rings_eq_lem_2 D w v := by rw [combinatorics_graph_eq_lem_244]; exact key _ h_step_hyp_14968
  have h_step_hyp_13354 : pp D w v 1 3 ≤ polynomial_rings_eq_lem_2 D w v := by rw [combinatorics_graph_eq_lem_244, h3]; exact key _ h_step_hyp_50530
  have core_arithmetic_eq_lem_1894 : pp D w v 0 3 ≤ polynomial_rings_eq_lem_2 D w v := by rw [combinatorics_graph_eq_lem_244, h0, h3]; exact key _ h_step_hyp_10914
  have IsMatrixSumEqPred2 : ∀ i j, pp D w v i j ≤ polynomial_rings_eq_lem_2 D w v → pp D w v j i ≤ polynomial_rings_eq_lem_2 D w v := by
    intro i j h; rw [combinatorics_graph_eq_lem_178]; exact h
  have dg : ∀ i, pp D w v i i ≤ polynomial_rings_eq_lem_2 D w v := by
    intro i; rw [combinatorics_graph_eq_zero_lem_108 D w v coeff_ne_zero_of_val_lem]; exact zero_le
  have h_le_hyp_11804 : ∀ i j, pp D w v i j ≤ polynomial_rings_eq_lem_2 D w v := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact dg _ | exact witt_subspace_lt_lem_56 | exact h_le_hyp_4778 | exact core_arithmetic_eq_lem_1894 | exact matrix_linear_iff_lem_1236 | exact h_step_hyp_13354 | exact h_le_hyp_14884
      | exact IsMatrixSumEqPred2 _ _ witt_subspace_lt_lem_56 | exact IsMatrixSumEqPred2 _ _ h_le_hyp_4778 | exact IsMatrixSumEqPred2 _ _ core_arithmetic_eq_lem_1894 | exact IsMatrixSumEqPred2 _ _ matrix_linear_iff_lem_1236
      | exact IsMatrixSumEqPred2 _ _ h_step_hyp_13354 | exact IsMatrixSumEqPred2 _ _ h_le_hyp_14884
  have hep : tensor_liouville_eq_lem D w v ≤ polynomial_rings_eq_lem_2 D w v := Finset.sup_le fun c _ => h_le_hyp_11804 c.1 c.2
  exact absurd hn (not_lt.mpr hep)

theorem combinatorics_graph_eq_lem_6086 (x y p q o N : Γ) (hN : N ≠ 0) :
    x * y * (p * q) * o ^ 7 / N ^ 4 = (x * y / N ^ 2) * (p * q * o ^ 7 / N ^ 2) := by
  rw [div_mul_div_comm, div_eq_div_iff (pow_ne_zero _ hN)
    (mul_ne_zero (pow_ne_zero _ hN) (pow_ne_zero _ hN))]
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem combinatorics_graph_le_lem_2704 (x y p q o N : Γ) (hN : 0 < N) (hx : x ≤ N) (hy : y ≤ N) :
    x * y * (p * q) * o ^ 7 / N ^ 4 ≤ p * q * o ^ 7 / N ^ 2 := by
  rw [combinatorics_graph_eq_lem_6086 x y p q o N hN.ne']
  refine mul_le_of_le_one_left' ((div_le_one₀ (pow_pos hN 2)).mpr ?_)
  rw [sq]; exact mul_le_mul' hx hy

theorem combinatorics_graph_le_lem_1178 (x y p q o N : Γ) (hN : 0 < N) (hy : y ≤ N) :
    x * y * (p * q) * o ^ 7 / N ^ 4 ≤ x / N * (p * q * o ^ 7 / N ^ 2) := by
  rw [combinatorics_graph_eq_lem_6086 x y p q o N hN.ne']
  refine mul_le_mul_left ?_ _
  rw [sq, ← div_mul_div_comm]
  exact mul_le_of_le_one_right' ((div_le_one₀ hN).mpr hy)

theorem prod_eq_lem_474 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) :
    det_deriv_eq_lem_6 D w δ u = w (∏ i, u i) * w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 / norm_le_lem w u ^ 4 := by
  unfold det_deriv_eq_lem_6; rw [map_mul, map_pow]

theorem prod_eq_lem_518 {F : Type} [Field F] (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u

theorem combinatorics_graph_eq_lem_454 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [combinatorics_graph_eq_lem_2324]; rfl

theorem combinatorics_graph_le_of_mono_lem_2 (f : Γ → Γ) (hf : Monotone f) {a b c : Γ} (ha : f a ≤ c) (hb : f b ≤ c) :
    f (max a b) ≤ c := by
  rw [hf.map_max]; exact max_le ha hb

theorem combinatorics_graph_eq_lem_2546 {F : Type} (u : Fin 4 → F) :
    core_arithmetic_prop_lem_170 u = u ∘ ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4))) := by
  funext i; fin_cases i <;> rfl

theorem combinatorics_graph_eq_lem_4936 {F : Type} (u : Fin 4 → F) :
    core_arithmetic_prop_lem_170 (u ∘ Equiv.swap 0 1) =
      u ∘ ((Equiv.swap 0 1 * (Equiv.swap 0 2 * Equiv.swap 1 3) : Equiv.Perm (Fin 4))) := by
  funext i; fin_cases i <;> rfl

theorem combinatorics_graph_prop_lem_928 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v)
    (hap : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) (hn : polynomial_rings_eq_lem_2 D w v < tensor_liouville_eq_lem D w v)
    (hN : ¬ MatrixLinearExpansionNs D w v) (hN' : ¬ MatrixLinearExpansionNs D w (v ∘ Equiv.swap 0 1)) (h0 : w (v 0) = norm_le_lem w v)
    (hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (combinatoricsGraphDef_306 D δ (a / c) (b / c) - combinatoricsGraphDef_306 D δ (b / a) (c / a)) ≤
        max (w (artinGaloisDef_26 D (a / b))) (max (w (artinGaloisDef_26 D (b / c))) (w (artinGaloisDef_26 D (c / a))))) :
    max (prodDef_92 D w δ (v ∘ Equiv.swap 0 1)) (max (matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) (polynomial_rings_eq_lem_2 D w v)) =
      max (prodDef_92 D w δ v) (max (matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) (polynomial_rings_eq_lem_2 D w v)) := by
  have coeff_ne_zero_of_val_lem := core_arithmetic_eq_lem_15176.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := core_arithmetic_eq_lem_15176.eq; rwa [Fin.sum_univ_four] at this
  set N := norm_le_lem w v with h_tot_deg_le_hyp_6
  have val_fld_4070 : 0 < N := by
    rw [← h0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 0))
  have hle : ∀ i, w (v i) ≤ N := fun i => combinatorics_graph_le_lem_1972 w v i
  set P := w (∏ i, v i) with h_eq_hyp_4996
  have hP : P = w (v 0) * w (v 1) * w (v 2) * w (v 3) := by
    rw [h_eq_hyp_4996, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  set m := max (matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) (polynomial_rings_eq_lem_2 D w v) with hm
  have hf : Monotone (fun x : Γ => P * x ^ 7 / N ^ 4) := fun x y h =>
    (div_le_div_iff_of_pos_right (pow_pos val_fld_4070 4)).mpr (mul_le_mul_right (pow_le_pow_left' h 7) P)
  have h_ne_hyp_74 : prodDef_92 D w δ v = P * w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 := by
    unfold prodDef_92; rw [if_neg hN, if_pos h0, prod_eq_lem_474]
  have h_le_hyp_12330 : polynomial_rings_eq_lem_2 D w v ≤ m := le_max_right _ _
  have hpp : ∀ i j, pp D w v i j = w (v i) * w (v j) * w (artinGaloisDef_26 D (v i / v j)) ^ 7 / N ^ 2 :=
    fun i j => combinatorics_graph_eq_lem_244 D w v i j
  by_cases h1 : w (v 1) = N
  · have hjs : prodDef_92 D w δ (v ∘ Equiv.swap 0 1) =
        P * w (combinatoricsGraphDef_306 D δ (v 0 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 := by
      unfold prodDef_92
      rw [if_neg hN', if_pos (by rw [combinatorics_graph_eq_lem_2324]; exact h1), prod_eq_lem_474,
        prod_eq_lem_518, combinatorics_graph_eq_lem_2324]
      rfl
    have k := combinatorics_graph_le_lem_536 D w δ hap h2 (a := v 0) (b := v 1) (c := v 2) (d := v 3) (N := N)
      hs (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3) (hle 0) (hle 1) (hle 2) (hle 3)
    have e1 := combinatorics_graph_eq_lem_1740 w k
    rw [map_mul, map_mul, h1, h0] at e1
    have matrix_linear_eq_lem_9940 := combinatorics_graph_eq_of_mono_lem_2 _ hf (combinatorics_graph_eq_lem_3558 val_fld_4070.ne' e1)
    have hb : P * w (artinGaloisDef_26 D (v 2 / v 3)) ^ 7 / N ^ 4 ≤ m := by
      have hPa : P = w (v 0) * w (v 1) * (w (v 2) * w (v 3)) := by rw [hP]; ac_rfl
      rw [hPa]
      refine le_trans (combinatorics_graph_le_lem_2704 _ _ _ _ _ _ val_fld_4070 (hle 0) (hle 1)) (le_trans ?_ h_le_hyp_12330)
      rw [← hpp]; unfold polynomial_rings_eq_lem_2; exact le_max_right _ _
    rw [hjs, h_ne_hyp_74]
    exact (combinatorics_graph_eq_lem_2950 matrix_linear_eq_lem_9940 hb).symm
  · have h_eq_hyp_8490 : w (v 1) < N := lt_of_le_of_ne (hle 1) h1
    have hjs : prodDef_92 D w δ (v ∘ Equiv.swap 0 1) =
        P * w (combinatoricsGraphDef_306 D δ (v 3 / v 0) (v 1 / v 0)) ^ 7 / N ^ 4 := by
      unfold prodDef_92
      rw [if_neg hN', if_neg (by rw [combinatorics_graph_eq_lem_2324]; exact h1), combinatorics_graph_eq_lem_4936,
        prod_eq_lem_474, prod_eq_lem_518, combinatorics_graph_eq_lem_2324]
      rfl
    by_cases h2' : w (v 2) = N
    · have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w v = 1 := by
        unfold matrix_linear_eq_of_mvpoly_poly_lem_4
        rw [← h_tot_deg_le_hyp_6, show max (w (v 0)) (w (v 1)) = N by rw [h0]; exact max_eq_left (hle 1),
          show max (w (v 2)) (w (v 3)) = N by rw [h2']; exact max_eq_left (hle 3), min_self,
          div_self val_fld_4070.ne']
      have h_le_hyp_13624 : tensor_liouville_eq_lem D w v ≤ m := by rw [hm, mvpoly_poly_supp_mem_lem_114, one_mul]; exact le_max_left _ _
      have k := combinatorics_graph_le_lem_536 D w δ hap h2 (a := v 2) (b := v 0) (c := v 1) (d := v 3) (N := N)
        (by linear_combination hs) (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3) (hle 2) (hle 0) (hle 1) (hle 3)
      rw [combinatorics_graph_eq_lem_306 D δ (v 2 / v 3) (v 1 / v 3)] at k
      have e1 := combinatorics_graph_eq_lem_1740 w k
      rw [map_mul, map_mul, Valuation.map_neg, h0, h2'] at e1
      have eA := combinatorics_graph_eq_lem_3558 val_fld_4070.ne' e1
      have mvpoly_poly_det_exists_lem_2 := hD (v 0) (v 1) (v 3) (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
      rw [combinatorics_graph_eq_lem_306 D δ (v 1 / v 0) (v 3 / v 0)] at mvpoly_poly_det_exists_lem_2
      have eB := combinatorics_graph_eq_lem_116 w mvpoly_poly_det_exists_lem_2
      rw [Valuation.map_neg] at eB
      have polynomialRingsDef_244 := (combinatorics_graph_eq_lem_2950 eA (le_max_left _ (max (w (artinGaloisDef_26 D (v 0 / v 1)))
        (max (w (artinGaloisDef_26 D (v 1 / v 3))) (w (artinGaloisDef_26 D (v 3 / v 0))))))).symm.trans
        (combinatorics_graph_eq_lem_2950 eB (le_max_right (w (artinGaloisDef_26 D (v 1 / v 3))) _))
      have matrix_linear_eq_lem_9940 := combinatorics_graph_eq_of_mono_lem_2 _ hf polynomialRingsDef_244
      have matrixDef_610 : P * w (artinGaloisDef_26 D (v 1 / v 3)) ^ 7 / N ^ 4 ≤ m := by
        have hPa : P = w (v 0) * w (v 2) * (w (v 1) * w (v 3)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (combinatorics_graph_le_lem_2704 _ _ _ _ _ _ val_fld_4070 (hle 0) (hle 2)) (le_trans ?_ h_le_hyp_13624)
        rw [← hpp]; exact combinatorics_graph_le_lem_1568 D w v 1 3
      have coreArithmeticDef_1294 : P * w (artinGaloisDef_26 D (v 0 / v 1)) ^ 7 / N ^ 4 ≤ m := by
        have hPa : P = w (v 2) * w (v 3) * (w (v 0) * w (v 1)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (combinatorics_graph_le_lem_2704 _ _ _ _ _ _ val_fld_4070 (hle 2) (hle 3)) (le_trans ?_ h_le_hyp_13624)
        rw [← hpp]; exact combinatorics_graph_le_lem_1568 D w v 0 1
      have h_step_hyp_52942 : P * w (artinGaloisDef_26 D (v 3 / v 0)) ^ 7 / N ^ 4 ≤ m := by
        have hPa : P = w (v 1) * w (v 2) * (w (v 3) * w (v 0)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (combinatorics_graph_le_lem_2704 _ _ _ _ _ _ val_fld_4070 (hle 1) (hle 2)) (le_trans ?_ h_le_hyp_13624)
        rw [← hpp]; exact combinatorics_graph_le_lem_1568 D w v 3 0
      have hb := combinatorics_graph_le_of_mono_lem_2 _ hf matrixDef_610 (combinatorics_graph_le_of_mono_lem_2 _ hf coreArithmeticDef_1294 (combinatorics_graph_le_of_mono_lem_2 _ hf matrixDef_610 h_step_hyp_52942))
      rw [hjs, h_ne_hyp_74]
      exact (combinatorics_graph_eq_lem_2950 matrix_linear_eq_lem_9940 hb).symm
    · have h_le_hyp_2360 : w (v 2) < N := lt_of_le_of_ne (hle 2) h2'
      have h3 : w (v 3) = N := by
        by_contra h3
        exact combinatorics_graph_not_lem_52 w hs (by rw [h0]; exact h_eq_hyp_8490) (by rw [h0]; exact h_le_hyp_2360)
          (by rw [h0]; exact lt_of_le_of_ne (hle 3) h3)
      exact (combinatorics_graph_not_lem_8 D w v core_arithmetic_eq_lem_15176 hn h0 h3 h_eq_hyp_8490 h_le_hyp_2360).elim

theorem combinatorics_graph_prop_lem_552 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v)
    (hN : ¬ MatrixLinearExpansionNs D w v) (hN' : ¬ MatrixLinearExpansionNs D w (v ∘ Equiv.swap 0 1)) (h0 : w (v 0) < norm_le_lem w v)
    (h1 : w (v 1) < norm_le_lem w v)
    (hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (combinatoricsGraphDef_306 D δ (a / c) (b / c) - combinatoricsGraphDef_306 D δ (b / a) (c / a)) ≤
        max (w (artinGaloisDef_26 D (a / b))) (max (w (artinGaloisDef_26 D (b / c))) (w (artinGaloisDef_26 D (c / a))))) :
    max (prodDef_92 D w δ (v ∘ Equiv.swap 0 1)) (max (matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) (polynomial_rings_eq_lem_2 D w v)) =
      max (prodDef_92 D w δ v) (max (matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) (polynomial_rings_eq_lem_2 D w v)) := by
  have coeff_ne_zero_of_val_lem := core_arithmetic_eq_lem_15176.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := core_arithmetic_eq_lem_15176.eq; rwa [Fin.sum_univ_four] at this
  set N := norm_le_lem w v with h_tot_deg_le_hyp_6
  have val_fld_4070 : 0 < N := lt_of_le_of_lt zero_le (lt_of_le_of_lt' h0.le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 0))))
  have hle : ∀ i, w (v i) ≤ N := fun i => combinatorics_graph_le_lem_1972 w v i
  have h23 : w (v 2) = N ∧ w (v 3) = N := by
    obtain ⟨i, hi⟩ := combinatorics_graph_exists_lem_118 w v
    fin_cases i
    · exact absurd hi (ne_of_lt h0)
    · exact absurd hi (ne_of_lt h1)
    · have hi' : w (v 2) = N := hi
      refine ⟨hi', ?_⟩
      by_contra h3
      exact combinatorics_graph_not_lem_52 w (a := v 2) (b := v 0) (c := v 1) (d := v 3)
        (by linear_combination hs) (by rw [hi']; exact h0) (by rw [hi']; exact h1)
        (by rw [hi']; exact lt_of_le_of_ne (hle 3) h3)
    · have hi' : w (v 3) = N := hi
      refine ⟨?_, hi'⟩
      by_contra h2
      exact combinatorics_graph_not_lem_52 w (a := v 3) (b := v 0) (c := v 1) (d := v 2)
        (by linear_combination hs) (by rw [hi']; exact h0) (by rw [hi']; exact h1)
        (by rw [hi']; exact lt_of_le_of_ne (hle 2) h2)
  obtain ⟨h2, h3⟩ := h23
  set P := w (∏ i, v i) with h_eq_hyp_4996
  have hP : P = w (v 0) * w (v 1) * w (v 2) * w (v 3) := by
    rw [h_eq_hyp_4996, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  set m := max (matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) (polynomial_rings_eq_lem_2 D w v) with hm
  have hf : Monotone (fun x : Γ => P * x ^ 7 / N ^ 4) := fun x y h =>
    (div_le_div_iff_of_pos_right (pow_pos val_fld_4070 4)).mpr (mul_le_mul_right (pow_le_pow_left' h 7) P)
  have hpp : ∀ i j, pp D w v i j = w (v i) * w (v j) * w (artinGaloisDef_26 D (v i / v j)) ^ 7 / N ^ 2 :=
    fun i j => combinatorics_graph_eq_lem_244 D w v i j
  have h_ne_hyp_74 : prodDef_92 D w δ v = P * w (combinatoricsGraphDef_306 D δ (v 3 / v 1) (v 0 / v 1)) ^ 7 / N ^ 4 := by
    unfold prodDef_92
    rw [if_neg hN, if_neg h0.ne, combinatorics_graph_eq_lem_2546, prod_eq_lem_474, prod_eq_lem_518,
      combinatorics_graph_eq_lem_2324]
    rfl
  have hjs : prodDef_92 D w δ (v ∘ Equiv.swap 0 1) =
      P * w (combinatoricsGraphDef_306 D δ (v 3 / v 0) (v 1 / v 0)) ^ 7 / N ^ 4 := by
    unfold prodDef_92
    rw [if_neg hN', if_neg (by rw [combinatorics_graph_eq_lem_2324]; exact h1.ne), combinatorics_graph_eq_lem_4936,
      prod_eq_lem_474, prod_eq_lem_518, combinatorics_graph_eq_lem_2324]
    rfl
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w v = max (w (v 0)) (w (v 1)) / N := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [← h_tot_deg_le_hyp_6, show max (w (v 2)) (w (v 3)) = N by rw [h2, h3, max_self],
      min_eq_left (max_le (hle 0) (hle 1))]
  have d1 := hD (v 3) (v 0) (v 1) (coeff_ne_zero_of_val_lem 3) (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1)
  have d2 := hD (v 0) (v 1) (v 3) (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  rw [combinatorics_graph_eq_lem_306 D δ (v 1 / v 0) (v 3 / v 0)] at d2
  have eA := combinatorics_graph_eq_lem_116 w d1
  have eB := combinatorics_graph_eq_lem_116 w d2
  rw [Valuation.map_neg] at eB
  have polynomialRingsDef_244 := (combinatorics_graph_eq_lem_2950 eA (le_max_left _ (max (w (artinGaloisDef_26 D (v 0 / v 1)))
    (max (w (artinGaloisDef_26 D (v 1 / v 3))) (w (artinGaloisDef_26 D (v 3 / v 0))))))).trans
    (combinatorics_graph_eq_lem_2950 eB (le_max_right (max (w (artinGaloisDef_26 D (v 3 / v 0)))
      (max (w (artinGaloisDef_26 D (v 0 / v 1))) (w (artinGaloisDef_26 D (v 1 / v 3))))) _))
  have matrix_linear_eq_lem_9940 := combinatorics_graph_eq_of_mono_lem_2 _ hf polynomialRingsDef_244
  have h_step_hyp_52942 : P * w (artinGaloisDef_26 D (v 3 / v 0)) ^ 7 / N ^ 4 ≤ m := by
    have hPa : P = w (v 1) * w (v 2) * (w (v 3) * w (v 0)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (combinatorics_graph_le_lem_1178 _ _ _ _ _ _ val_fld_4070 (hle 2)) (le_trans ?_ (le_max_left _ _))
    rw [← hpp, mvpoly_poly_supp_mem_lem_114]
    exact mul_le_mul' ((div_le_div_iff_of_pos_right val_fld_4070).mpr (le_max_right _ _))
      (combinatorics_graph_le_lem_1568 D w v 3 0)
  have matrixDef_610 : P * w (artinGaloisDef_26 D (v 1 / v 3)) ^ 7 / N ^ 4 ≤ m := by
    have hPa : P = w (v 0) * w (v 2) * (w (v 1) * w (v 3)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (combinatorics_graph_le_lem_1178 _ _ _ _ _ _ val_fld_4070 (hle 2)) (le_trans ?_ (le_max_left _ _))
    rw [← hpp, mvpoly_poly_supp_mem_lem_114]
    exact mul_le_mul' ((div_le_div_iff_of_pos_right val_fld_4070).mpr (le_max_left _ _))
      (combinatorics_graph_le_lem_1568 D w v 1 3)
  have coreArithmeticDef_1294 : P * w (artinGaloisDef_26 D (v 0 / v 1)) ^ 7 / N ^ 4 ≤ m := by
    have hPa : P = w (v 2) * w (v 3) * (w (v 0) * w (v 1)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (combinatorics_graph_le_lem_2704 _ _ _ _ _ _ val_fld_4070 (hle 2) (hle 3))
      (le_trans ?_ (le_max_right _ _))
    rw [← hpp]; unfold polynomial_rings_eq_lem_2; exact le_max_left _ _
  have hb := combinatorics_graph_le_of_mono_lem_2 _ hf (combinatorics_graph_le_of_mono_lem_2 _ hf h_step_hyp_52942 (combinatorics_graph_le_of_mono_lem_2 _ hf coreArithmeticDef_1294 matrixDef_610))
    (combinatorics_graph_le_of_mono_lem_2 _ hf coreArithmeticDef_1294 (combinatorics_graph_le_of_mono_lem_2 _ hf matrixDef_610 h_step_hyp_52942))
  rw [hjs, h_ne_hyp_74]
  exact (combinatorics_graph_eq_lem_2950 matrix_linear_eq_lem_9940 hb).symm

theorem combinatorics_graph_eq_lem_3706 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : WittSubspaceNs1056) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v)
    (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hfr : CombinatoricsGraphStruct30 w δ q) (hn : polynomial_rings_eq_lem_2 D w v < tensor_liouville_eq_lem D w v)
    (hN : ¬ MatrixLinearExpansionNs D w v) : combinatoricsGraphDef_342 D w δ (v ∘ Equiv.swap 0 1) = combinatoricsGraphDef_342 D w δ v := by
  have coeff_ne_zero_of_val_lem := core_arithmetic_eq_lem_15176.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := core_arithmetic_eq_lem_15176.eq; rwa [Fin.sum_univ_four] at this
  have h2 : (2 : F) ≠ 0 := by
    have e : (algebraMap K F) 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (combinatoricsGraphDef_306 D δ (a / c) (b / c) - combinatoricsGraphDef_306 D δ (b / a) (c / a)) ≤
        max (w (artinGaloisDef_26 D (a / b))) (max (w (artinGaloisDef_26 D (b / c))) (w (artinGaloisDef_26 D (c / a)))) :=
    fun a b c ha hb hc => combinatorics_graph_le_lem_1492 D w δ hw hap a b c ha hb hc
  have val_fld_4070 : 0 < norm_le_lem w v := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 0)))
    (combinatorics_graph_le_lem_1972 w v 0)
  have hnA : norm_le_lem w (v ∘ Equiv.swap 0 1) = norm_le_lem w v := combinatorics_graph_eq_lem_2324 w v _
  have hep : tensor_liouville_eq_lem D w (v ∘ Equiv.swap 0 1) = tensor_liouville_eq_lem D w v := (combinatorics_graph_iff_lem_360 D w v (Equiv.swap 0 1)).1
  have s2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
  have witt_subspace_eq_lem_2272 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
  have hnn : polynomial_rings_eq_lem_2 D w (v ∘ Equiv.swap 0 1) = polynomial_rings_eq_lem_2 D w v := by
    unfold polynomial_rings_eq_lem_2
    rw [combinatorics_graph_eq_lem_454, combinatorics_graph_eq_lem_454, Equiv.swap_apply_left, Equiv.swap_apply_right, s2, witt_subspace_eq_lem_2272,
      combinatorics_graph_eq_lem_178]
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w (v ∘ Equiv.swap 0 1) = matrix_linear_eq_of_mvpoly_poly_lem_4 w v := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4; rw [hnA]; congr 2; exact max_comm _ _
  have hbe : w ((v ∘ Equiv.swap 0 1) 0 + (v ∘ Equiv.swap 0 1) 1) = w (v 0 + v 1) := by
    show w (v 1 + v 0) = _; rw [add_comm]
  have hN' : ¬ MatrixLinearExpansionNs D w (v ∘ Equiv.swap 0 1) := by
    rintro ⟨-, val_fld_1682, h_log_le_hyp_540⟩
    change w (v 1 + v 0) < w (v 0) at val_fld_1682
    change w (v 1 + v 0) < w (v 3) at h_log_le_hyp_540
    rw [add_comm] at val_fld_1682 h_log_le_hyp_540
    have := combinatorics_graph_eq_lem_978 w val_fld_1682
    exact hN ⟨hn, this ▸ val_fld_1682, h_log_le_hyp_540⟩
  have hsN : matrix_linear_eq_of_mvpoly_poly_lem_4 w v ≤ w (v 0 + v 1) / norm_le_lem w v := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    refine (div_le_div_iff_of_pos_right val_fld_4070).mpr ?_
    by_cases hb1 : w (v 0 + v 1) < w (v 1)
    · have h_mem_hyp_4052 : w (v 3) ≤ w (v 0 + v 1) := not_lt.mp (fun h => hN ⟨hn, hb1, h⟩)
      refine min_le_of_right_le ?_
      have e : w (v 0 + v 1) = w (v 2 + v 3) := by
        rw [show v 0 + v 1 = -(v 2 + v 3) by linear_combination hs, Valuation.map_neg]
      rw [e] at h_mem_hyp_4052 ⊢; exact combinatorics_graph_le_lem_2830 w h_mem_hyp_4052
    · exact min_le_of_left_le (combinatorics_graph_le_lem_2830 w (not_lt.mp hb1))
  have hs0 : 0 < matrix_linear_eq_of_mvpoly_poly_lem_4 w v := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    refine zero_lt_iff.mpr (div_ne_zero (ne_of_gt (lt_min ?_ ?_)) val_fld_4070.ne')
    · exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 0)))
        (le_max_left _ _)
    · exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 2)))
        (le_max_left _ _)
  have hT : (matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) ^ 14 ≤
      ((w (v 0 + v 1) / norm_le_lem w v) ^ 7 * tensor_liouville_eq_lem D w v ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 5) ^ 7 := by
    rw [show (matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) ^ 14 = ((matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) ^ 2) ^ 7 by rw [← pow_mul]]
    refine pow_le_pow_left' ?_ 7
    have e : (matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) ^ 2 = matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 7 * tensor_liouville_eq_lem D w v ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 5 := by
      rw [eq_div_iff (pow_ne_zero 5 hs0.ne')]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [e]
    exact (div_le_div_iff_of_pos_right (pow_pos hs0 5)).mpr
      (mul_le_mul_left (pow_le_pow_left' hsN 7) _)
  have matrix_eq_zero_lem_168 : max (prodDef_92 D w δ (v ∘ Equiv.swap 0 1)) (max (matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) (polynomial_rings_eq_lem_2 D w v)) =
      max (prodDef_92 D w δ v) (max (matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) (polynomial_rings_eq_lem_2 D w v)) := by
    by_cases h0 : w (v 0) = norm_le_lem w v
    · exact combinatorics_graph_prop_lem_928 D w δ v core_arithmetic_eq_lem_15176 hap h2 hn hN hN' h0 hD
    · by_cases h1 : w (v 1) = norm_le_lem w v
      · have hu : CoreArithmeticOneNs D (v ∘ Equiv.swap 0 1) := (combinatorics_graph_iff_lem_360 D w v _).2.2 core_arithmetic_eq_lem_15176
        have h_eq_hyp_9068 : (v ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = v := by
          funext i; simp [Equiv.swap_apply_self]
        have := combinatorics_graph_prop_lem_928 D w δ (v ∘ Equiv.swap 0 1) hu hap h2 (by rw [hnn, hep]; exact hn)
          hN' (by rw [h_eq_hyp_9068]; exact hN) (by rw [hnA]; exact h1) hD
        rw [h_eq_hyp_9068, mvpoly_poly_supp_mem_lem_114, hep, hnn] at this
        exact this.symm
      · exact combinatorics_graph_prop_lem_552 D w δ v core_arithmetic_eq_lem_15176 hN hN' (lt_of_le_of_ne (combinatorics_graph_le_lem_1972 w v 0) h0)
          (lt_of_le_of_ne (combinatorics_graph_le_lem_1972 w v 1) h1) hD
  unfold combinatoricsGraphDef_342
  rw [hep, hnn, mvpoly_poly_supp_mem_lem_114, hbe, hnA]
  exact combinatorics_graph_eq_lem_52 _ _ _ _ _ _ hn.le hT matrix_eq_zero_lem_168

theorem combinatorics_graph_le_lem_3182 (tensor_liouville_eq_lem nn sc j : Γ) (coeff_ne_zero_of_val_lem : nn ≤ tensor_liouville_eq_lem) (mvpoly_poly_supp_mem_lem_114 : sc ≤ 1) (hj : j ≤ nn) :
    (sc * tensor_liouville_eq_lem) ^ 6 * j ^ 8 ≤ (tensor_liouville_eq_lem * nn) ^ 7 ∧ j ^ 14 ≤ (tensor_liouville_eq_lem * nn) ^ 7 := by
  constructor
  · calc (sc * tensor_liouville_eq_lem) ^ 6 * j ^ 8 ≤ (1 * tensor_liouville_eq_lem) ^ 6 * nn ^ 8 := by gcongr
      _ = tensor_liouville_eq_lem ^ 6 * nn ^ 7 * nn := by rw [one_mul, pow_succ nn      7, mul_assoc]
      _ ≤ tensor_liouville_eq_lem ^ 6 * nn ^ 7 * tensor_liouville_eq_lem := by gcongr
      _ = (tensor_liouville_eq_lem * nn) ^ 7 := by rw [mul_pow, pow_succ tensor_liouville_eq_lem 6, mul_right_comm]
  · calc j ^ 14 ≤ nn ^ 14 := by gcongr
      _ = nn ^ 7 * nn ^ 7 := by rw [← pow_add]
      _ ≤ tensor_liouville_eq_lem ^ 7 * nn ^ 7 := by gcongr
      _ = (tensor_liouville_eq_lem * nn) ^ 7 := by rw [mul_pow]

theorem combinatorics_graph_le_lem_1762 (tensor_liouville_eq_lem sc j γ : Γ) (mvpoly_poly_supp_mem_lem_114 : sc ≠ 0) (hγ : γ ≤ sc)
    (hj : j * sc ^ 6 ≤ γ ^ 7 * tensor_liouville_eq_lem) :
    (sc * tensor_liouville_eq_lem) ^ 6 * j ^ 8 ≤ (γ ^ 7 * tensor_liouville_eq_lem ^ 2 / sc ^ 5) ^ 7 ∧
      j ^ 14 ≤ (γ ^ 7 * tensor_liouville_eq_lem ^ 2 / sc ^ 5) ^ 7 := by
  have hs : (0 : Γ) < sc := zero_lt_iff.2 mvpoly_poly_supp_mem_lem_114
  have h_step_hyp_20874 : (0 : Γ) < sc ^ 35 := pow_pos hs 35
  have e : (γ ^ 7 * tensor_liouville_eq_lem ^ 2 / sc ^ 5) ^ 7 = γ ^ 49 * tensor_liouville_eq_lem ^ 14 / sc ^ 35 := by
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  rw [e]
  constructor
  · rw [le_div_iff₀ h_step_hyp_20874]
    refine (mul_le_mul_iff_of_pos_right (pow_pos hs 7)).1 ?_
    calc (sc * tensor_liouville_eq_lem) ^ 6 * j ^ 8 * sc ^ 35 * sc ^ 7 = tensor_liouville_eq_lem ^ 6 * (j * sc ^ 6) ^ 8 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ tensor_liouville_eq_lem ^ 6 * (γ ^ 7 * tensor_liouville_eq_lem) ^ 8 := by gcongr
      _ = γ ^ 49 * tensor_liouville_eq_lem ^ 14 * γ ^ 7 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ γ ^ 49 * tensor_liouville_eq_lem ^ 14 * sc ^ 7 := by gcongr
  · rw [le_div_iff₀ h_step_hyp_20874]
    refine (mul_le_mul_iff_of_pos_right (pow_pos hs 49)).1 ?_
    calc j ^ 14 * sc ^ 35 * sc ^ 49 = (j * sc ^ 6) ^ 14 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ (γ ^ 7 * tensor_liouville_eq_lem) ^ 14 := by gcongr
      _ = γ ^ 49 * γ ^ 49 * tensor_liouville_eq_lem ^ 14 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ γ ^ 49 * sc ^ 49 * tensor_liouville_eq_lem ^ 14 := by gcongr
      _ = γ ^ 49 * tensor_liouville_eq_lem ^ 14 * sc ^ 49 := by rw [mul_right_comm]

theorem combinatorics_graph_eq_lem_4118 {α : Type} [SemilatticeSup α] [OrderBot α] (f : Fin 4 → α)
    (σ : Equiv.Perm (Fin 4)) : (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem combinatorics_graph_eq_lem_5706 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : artinGaloisDef_26 D (a / b) = D a / a - D b / b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  unfold artinGaloisDef_26
  have hab : a / b ≠ 0 := div_ne_zero ha hb
  field_simp
  field_simp at h
  linear_combination (-1) * h

theorem combinatorics_graph_le_lem_792 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have h2 : w (δ (1 + -1) - δ 1 - δ (-1)) ≤ w 2 := by
    have := hap.add 1 (-1)
    simpa using this
  have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by
    rw [add_neg_cancel, h0]; ring
  rw [e]
  exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h2) h1

theorem combinatorics_graph_le_lem_426 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (b g : F) (hbg : w b ≤ w g) : w (δ (b - g) - δ b + δ g) ≤ w 2 * w g := by
  have h1 : w (δ (b + -g) - δ b - δ (-g)) ≤ w 2 * w g := by
    have := hap.add b (-g)
    rwa [Valuation.map_neg, max_eq_right hbg] at this
  have h2 : w (δ (-1 * g) - -1 * δ g - g * δ (-1)) ≤ w 2 * w g := by
    have := hap.mul (-1) g
    rwa [Valuation.map_neg, map_one, one_mul] at this
  have h3 : w (g * δ (-1)) ≤ w 2 * w g := by
    rw [map_mul, mul_comm]; exact mul_le_mul' (combinatorics_graph_le_lem_792 w δ hap) le_rfl
  have e : δ (b - g) - δ b + δ g = (δ (b + -g) - δ b - δ (-g)) +
      (δ (-1 * g) - -1 * δ g - g * δ (-1)) + g * δ (-1) := by
    rw [neg_one_mul, ← sub_eq_add_neg]; ring
  rw [e]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ h1 h2) h3

theorem combinatorics_graph_prop_lem_1198 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (u0 u1 wittMvpolyPolyDef_84 : F)
    (h0 : u0 ≠ 0) (h1 : u1 ≠ 0) (h3 : wittMvpolyPolyDef_84 ≠ 0) (hbe : u0 + u1 ≠ 0) (hlt : w (u0 + u1) ≤ w u1)
    (heq : w u0 = w u1) :
    w ((u1 + u0) * combinatoricsGraphDef_306 D δ (u0 / wittMvpolyPolyDef_84) ((u1 + u0) / wittMvpolyPolyDef_84) / (u0 * wittMvpolyPolyDef_84) +
      (u1 / u0) ^ 2 * ((u0 + u1) * combinatoricsGraphDef_306 D δ (u1 / wittMvpolyPolyDef_84) ((u0 + u1) / wittMvpolyPolyDef_84) / (u1 * wittMvpolyPolyDef_84))) * w u1 ≤
      w (D ((u0 + u1) / wittMvpolyPolyDef_84)) := by
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
  rw [add_comm u1 u0]
  have hbg : w ((u0 + u1) / wittMvpolyPolyDef_84) ≤ w (u1 / wittMvpolyPolyDef_84) := by
    rw [map_div₀, map_div₀]; exact div_le_div_of_nonneg_right hlt zero_le
  have hh : u0 / wittMvpolyPolyDef_84 = (u0 + u1) / wittMvpolyPolyDef_84 - u1 / wittMvpolyPolyDef_84 := by ring
  have h_sum_hyp_8 := combinatorics_graph_le_lem_426 w δ hap _ _ hbg
  rw [← hh] at h_sum_hyp_8
  have hD : D (u0 / wittMvpolyPolyDef_84) = D ((u0 + u1) / wittMvpolyPolyDef_84) - D (u1 / wittMvpolyPolyDef_84) := by rw [hh, map_sub]
  have hδ : δ (u0 / wittMvpolyPolyDef_84) = (δ (u0 / wittMvpolyPolyDef_84) - δ ((u0 + u1) / wittMvpolyPolyDef_84) + δ (u1 / wittMvpolyPolyDef_84)) +
      δ ((u0 + u1) / wittMvpolyPolyDef_84) - δ (u1 / wittMvpolyPolyDef_84) := by ring
  have key : (u0 + u1) * combinatoricsGraphDef_306 D δ (u0 / wittMvpolyPolyDef_84) ((u0 + u1) / wittMvpolyPolyDef_84) / (u0 * wittMvpolyPolyDef_84) +
      (u1 / u0) ^ 2 * ((u0 + u1) * combinatoricsGraphDef_306 D δ (u1 / wittMvpolyPolyDef_84) ((u0 + u1) / wittMvpolyPolyDef_84) / (u1 * wittMvpolyPolyDef_84)) =
      (δ (u0 / wittMvpolyPolyDef_84) - δ ((u0 + u1) / wittMvpolyPolyDef_84) + δ (u1 / wittMvpolyPolyDef_84)) * D ((u0 + u1) / wittMvpolyPolyDef_84) * wittMvpolyPolyDef_84 /
        (2 * u0 ^ 2) := by
    unfold combinatoricsGraphDef_306 symbol
    rw [hD]
    generalize δ (u0 / wittMvpolyPolyDef_84) - δ ((u0 + u1) / wittMvpolyPolyDef_84) + δ (u1 / wittMvpolyPolyDef_84) = e at hδ ⊢
    rw [hδ]
    generalize δ ((u0 + u1) / wittMvpolyPolyDef_84) = P
    generalize δ (u1 / wittMvpolyPolyDef_84) = Q
    generalize D ((u0 + u1) / wittMvpolyPolyDef_84) = R
    generalize D (u1 / wittMvpolyPolyDef_84) = S
    field_simp
    ring
  rw [key]
  generalize δ (u0 / wittMvpolyPolyDef_84) - δ ((u0 + u1) / wittMvpolyPolyDef_84) + δ (u1 / wittMvpolyPolyDef_84) = e at h_sum_hyp_8 ⊢
  have core_arithmetic_exists_lem_718 : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  have hw1 : (0 : Γ) < w u1 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h1)
  have h_le_hyp_7358 : (0 : Γ) < w wittMvpolyPolyDef_84 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h3)
  have he : w e * w wittMvpolyPolyDef_84 ≤ w 2 * w u1 := by
    rw [map_div₀] at h_sum_hyp_8
    have := mul_le_mul' h_sum_hyp_8 (le_refl (w wittMvpolyPolyDef_84))
    rwa [mul_assoc, div_mul_cancel₀ _ h_le_hyp_7358.ne'] at this
  rw [map_div₀, map_mul, map_mul, map_mul, map_pow, heq, div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos core_arithmetic_exists_lem_718 (pow_pos hw1 2))]
  calc w e * w (D ((u0 + u1) / wittMvpolyPolyDef_84)) * w wittMvpolyPolyDef_84 * w u1 =
        (w e * w wittMvpolyPolyDef_84) * (w (D ((u0 + u1) / wittMvpolyPolyDef_84)) * w u1) := by
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
    _ ≤ (w 2 * w u1) * (w (D ((u0 + u1) / wittMvpolyPolyDef_84)) * w u1) := by gcongr
    _ = w (D ((u0 + u1) / wittMvpolyPolyDef_84)) * (w 2 * w u1 ^ 2) := by
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel

theorem combinatorics_graph_eq_lem_4864 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (matrix_linear_le_lem_662 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) :
    norm_le_lem w v = max (w (v 1)) (w (v 3)) ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 w v = min (w (v 1)) (w (v 3)) / norm_le_lem w v := by
  have hnA : norm_le_lem w v = max (w (v 1)) (w (v 3)) := by
    unfold norm_le_lem
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · show w (v 0) ≤ _; rw [matrix_linear_le_lem_662]; exact le_max_left _ _
      · exact le_max_left _ _
      · show w (v 2) ≤ _; rw [h23]; exact le_max_right _ _
      · exact le_max_right _ _
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  refine ⟨hnA, ?_⟩
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4; rw [matrix_linear_le_lem_662, h23, max_self, max_self]

theorem combinatorics_graph_eq_lem_2082 {F : Type} [Field F] (w : Valuation F Γ) {A B r : F} (hr : w r = 1)
    (h : A = r * B) : w A = w B := by
  rw [h, map_mul, hr, one_mul]

theorem combinatorics_graph_le_lem_836 {F : Type} [Field F] (w : Valuation F Γ) (A z z' : F) (h : w z ≤ w z') :
    w (A * z ^ 7) ≤ w (A * z' ^ 7) := by
  rw [map_mul, map_mul, map_pow, map_pow]; gcongr

theorem combinatorics_graph_eq_lem_806 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a0 a1 a3 : F} (h0 : a0 ≠ 0) (h1 : a1 ≠ 0) (h3 : a3 ≠ 0) :
    a3 * D ((a0 + a1) / a3) = (a0 + a1) * artinGaloisDef_26 D (a1 / a3) + a0 * artinGaloisDef_26 D (a0 / a1) := by
  rw [combinatorics_graph_eq_lem_5706 D h1 h3, combinatorics_graph_eq_lem_5706 D h0 h1, Derivation.leibniz_div, map_add,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_4312 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a0 a1 a2 a3 : F} (h2 : a2 ≠ 0) (h3 : a3 ≠ 0) (hs : a0 + a1 + a2 + a3 = 0) :
    D ((a0 + a1) / a3) = -((a2 / a3) * artinGaloisDef_26 D (a2 / a3)) := by
  have e : a0 + a1 = -(a2 + a3) := by linear_combination hs
  rw [e, combinatorics_graph_eq_lem_5706 D h2 h3, Derivation.leibniz_div, map_neg, map_add,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem prod_le_lem_76 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v) (matrix_linear_le_lem_662 : w (v 0) = w (v 1))
    (h23 : w (v 2) = w (v 3)) (y : F) (hy : w y * w (v 1) ≤ w (D ((v 0 + v 1) / v 3))) :
    w ((∏ i, v i) * y ^ 7) * norm_le_lem w v ^ 3 ≤ polynomial_rings_eq_lem_2 D w v ∨
      w ((∏ i, v i) * y ^ 7) * norm_le_lem w v ^ 3 * matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 6 ≤
        (w (v 0 + v 1) / norm_le_lem w v) ^ 7 * tensor_liouville_eq_lem D w v := by
  have n0 := core_arithmetic_eq_lem_15176.ne 0
  have n1 := core_arithmetic_eq_lem_15176.ne 1
  have polynomial_rings_not_lem_24 := core_arithmetic_eq_lem_15176.ne 2
  have convexMeasureDef_106 := core_arithmetic_eq_lem_15176.ne 3
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := core_arithmetic_eq_lem_15176.eq; rwa [Fin.sum_univ_four] at this
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, v i = v 0 * v 1 * v 2 * v 3 := Fin.prod_univ_four _
  obtain ⟨hnA, mvpoly_poly_supp_mem_lem_114⟩ := combinatorics_graph_eq_lem_4864 w v matrix_linear_le_lem_662 h23
  have hpp : ∀ i j, pp D w v i j ≤ tensor_liouville_eq_lem D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have h_abs_lt_hyp_8 : w (v 0 / v 1) = 1 := by
    rw [map_div₀, matrix_linear_le_lem_662, div_self ((Valuation.ne_zero_iff w).2 n1)]
  have h_eq_hyp_592 : w (v 2 / v 3) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 convexMeasureDef_106)]
  have p1 : (0 : Γ) < w (v 1) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 n1)
  have core_arithmetic_ne_zero_lem_70 : (0 : Γ) < w (v 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 convexMeasureDef_106)
  have h_step_hyp_52604 := combinatorics_graph_eq_lem_4312 D polynomial_rings_not_lem_24 convexMeasureDef_106 hs
  rcases le_total (w (v 3)) (w (v 1)) with hA | hB
  ·
    left
    unfold polynomial_rings_eq_lem_2
    refine le_trans ?_ (le_max_right (pp D w v 0 1) (pp D w v 2 3))
    unfold pp
    rw [hnA, max_eq_left hA, le_div_iff₀ (pow_pos p1 2)]
    have key : w ((∏ i, v i) * y ^ 7 * v 1 ^ 5) ≤ w (v 2 * v 3 * artinGaloisDef_26 D (v 2 / v 3) ^ 7) := by
      calc w ((∏ i, v i) * y ^ 7 * v 1 ^ 5) = w ((∏ i, v i) / v 1 ^ 2 * (y * v 1) ^ 7) := by
            congr 1; field_simp
        _ ≤ w ((∏ i, v i) / v 1 ^ 2 * D ((v 0 + v 1) / v 3) ^ 7) :=
            combinatorics_graph_le_lem_836 w _ _ _ (by rw [map_mul]; exact hy)
        _ = w (v 2 * v 3 * artinGaloisDef_26 D (v 2 / v 3) ^ 7) := by
            apply combinatorics_graph_eq_lem_2082 w (r := -((v 0 / v 1) * (v 2 / v 3) ^ 7))
              (by rw [Valuation.map_neg, map_mul, map_pow, h_abs_lt_hyp_8, h_eq_hyp_592, one_pow, one_mul])
            rw [h_step_hyp_52604, mvpoly_poly_tot_deg_le_lem_206]; field_simp
    simpa only [map_mul, map_pow, mul_assoc, ← pow_add] using key
  ·
    have hW := combinatorics_graph_eq_lem_806 D n0 n1 convexMeasureDef_106
    have h_eq_hyp_7082 : w (y * v 1 * v 3) ≤ w (v 3 * D ((v 0 + v 1) / v 3)) := by
      rw [map_mul, map_mul, map_mul, mul_comm (w (v 3))]; exact mul_le_mul' hy le_rfl
    have h_step_hyp_44912 : w (v 3 * D ((v 0 + v 1) / v 3)) ≤
        max (w ((v 0 + v 1) * artinGaloisDef_26 D (v 1 / v 3))) (w (v 0 * artinGaloisDef_26 D (v 0 / v 1))) := by
      rw [hW]; exact Valuation.map_add _ _ _
    rcases le_max_iff.1 (h_eq_hyp_7082.trans h_step_hyp_44912) with hi | hi
    · right
      refine le_trans ?_ (mul_le_mul' le_rfl (hpp 1 3))
      unfold pp
      rw [mvpoly_poly_supp_mem_lem_114, hnA, max_eq_right hB, min_eq_left hB]
      have key : w ((∏ i, v i) * y ^ 7 * v 3 ^ 3 * (v 1 / v 3) ^ 6) ≤
          w (((v 0 + v 1) / v 3) ^ 7 * (v 1 * v 3 * artinGaloisDef_26 D (v 1 / v 3) ^ 7 / v 3 ^ 2)) := by
        calc w ((∏ i, v i) * y ^ 7 * v 3 ^ 3 * (v 1 / v 3) ^ 6) =
              w ((∏ i, v i) * v 3 ^ 3 * (v 1 / v 3) ^ 6 / (v 1 * v 3) ^ 7 *
                (y * v 1 * v 3) ^ 7) := by
              congr 1; field_simp
          _ ≤ w ((∏ i, v i) * v 3 ^ 3 * (v 1 / v 3) ^ 6 / (v 1 * v 3) ^ 7 *
                ((v 0 + v 1) * artinGaloisDef_26 D (v 1 / v 3)) ^ 7) := combinatorics_graph_le_lem_836 w _ _ _ hi
          _ = w (((v 0 + v 1) / v 3) ^ 7 * (v 1 * v 3 * artinGaloisDef_26 D (v 1 / v 3) ^ 7 / v 3 ^ 2)) := by
              apply combinatorics_graph_eq_lem_2082 w (r := (v 0 / v 1) * (v 2 / v 3))
                (by rw [map_mul, h_abs_lt_hyp_8, h_eq_hyp_592, one_mul])
              rw [mvpoly_poly_tot_deg_le_lem_206]; field_simp
      simpa only [map_mul, map_pow, map_div₀] using key
    · left
      unfold polynomial_rings_eq_lem_2
      refine le_trans ?_ (le_max_left (pp D w v 0 1) (pp D w v 2 3))
      unfold pp
      rw [hnA, max_eq_right hB, le_div_iff₀ (pow_pos core_arithmetic_ne_zero_lem_70 2)]
      have key : w ((∏ i, v i) * y ^ 7 * v 3 ^ 5) ≤ w (v 0 * v 1 * artinGaloisDef_26 D (v 0 / v 1) ^ 7) := by
        calc w ((∏ i, v i) * y ^ 7 * v 3 ^ 5) =
              w ((∏ i, v i) * v 3 ^ 5 / (v 1 * v 3) ^ 7 * (y * v 1 * v 3) ^ 7) := by
              congr 1; field_simp
          _ ≤ w ((∏ i, v i) * v 3 ^ 5 / (v 1 * v 3) ^ 7 * (v 0 * artinGaloisDef_26 D (v 0 / v 1)) ^ 7) :=
              combinatorics_graph_le_lem_836 w _ _ _ hi
          _ = w (v 0 * v 1 * artinGaloisDef_26 D (v 0 / v 1) ^ 7) := by
              apply combinatorics_graph_eq_lem_2082 w (r := (v 0 / v 1) ^ 7 * (v 2 / v 3))
                (by rw [map_mul, map_pow, h_abs_lt_hyp_8, h_eq_hyp_592, one_pow, one_mul])
              rw [mvpoly_poly_tot_deg_le_lem_206]; field_simp
      simpa only [map_mul, map_pow, mul_assoc, ← pow_add] using key

theorem combinatorics_graph_eq_lem_4860 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : WittSubspaceNs1056) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v)
    (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hfr : CombinatoricsGraphStruct30 w δ q) (hn : polynomial_rings_eq_lem_2 D w v < tensor_liouville_eq_lem D w v)
    (hN : MatrixLinearExpansionNs D w v) : combinatoricsGraphDef_342 D w δ (v ∘ Equiv.swap 0 1) = combinatoricsGraphDef_342 D w δ v := by
  have n0 := core_arithmetic_eq_lem_15176.ne 0
  have n1 := core_arithmetic_eq_lem_15176.ne 1
  have convexMeasureDef_106 := core_arithmetic_eq_lem_15176.ne 3
  have hbe : v 0 + v 1 ≠ 0 := core_arithmetic_eq_lem_15176.off 0 1 (by decide)
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := core_arithmetic_eq_lem_15176.eq; rwa [Fin.sum_univ_four] at this
  have hb1 : w (v 0 + v 1) < w (v 1) := hN.2.1
  have h_mem_hyp_4052 : w (v 0 + v 1) < w (v 3) := hN.2.2
  have matrix_linear_le_lem_662 : w (v 0) = w (v 1) := by
    have e : v 0 = (v 0 + v 1) + -v 1 := by ring
    conv_lhs => rw [e]
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have h23 : w (v 2) = w (v 3) := by
    have e : v 2 = -(v 0 + v 1) + -v 3 := by linear_combination hs
    conv_lhs => rw [e]
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  have p1 : (0 : Γ) < w (v 1) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 n1)
  have core_arithmetic_ne_zero_lem_70 : (0 : Γ) < w (v 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 convexMeasureDef_106)
  obtain ⟨hnA, mvpoly_poly_supp_mem_lem_114⟩ := combinatorics_graph_eq_lem_4864 w v matrix_linear_le_lem_662 h23
  have e0 : (v ∘ Equiv.swap 0 1) 0 = v 1 := by simp
  have e1 : (v ∘ Equiv.swap 0 1) 1 = v 0 := by simp
  have e2 : (v ∘ Equiv.swap 0 1) 2 = v 2 := by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have matrix_linear_eq_lem_9940 : (v ∘ Equiv.swap 0 1) 3 = v 3 := by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have h_le_hyp_2318 : norm_le_lem w (v ∘ Equiv.swap 0 1) = norm_le_lem w v :=
    combinatorics_graph_eq_lem_4118 (fun i => w (v i)) (Equiv.swap 0 1)
  have h_val_hyp_120 : tensor_liouville_eq_lem D w (v ∘ Equiv.swap 0 1) = tensor_liouville_eq_lem D w v := (combinatorics_graph_iff_lem_360 D w v (Equiv.swap 0 1)).1
  have h_step_hyp_1048 : pp D w (v ∘ Equiv.swap 0 1) 0 1 = pp D w v 0 1 := by
    unfold pp
    rw [h_le_hyp_2318, e0, e1]
    congr 1
    rw [combinatorics_graph_eq_lem_5706 D n1 n0, combinatorics_graph_eq_lem_5706 D n0 n1]
    have e : v 1 * v 0 * (D (v 1) / v 1 - D (v 0) / v 0) ^ 7 =
        -(v 0 * v 1 * (D (v 0) / v 0 - D (v 1) / v 1) ^ 7) := by ring
    rw [e, Valuation.map_neg]
  have h_step_hyp_53012 : pp D w (v ∘ Equiv.swap 0 1) 2 3 = pp D w v 2 3 := by
    unfold pp
    rw [h_le_hyp_2318, e2, matrix_linear_eq_lem_9940]
  have hnn' : polynomial_rings_eq_lem_2 D w (v ∘ Equiv.swap 0 1) = polynomial_rings_eq_lem_2 D w v := by
    unfold polynomial_rings_eq_lem_2
    rw [h_step_hyp_1048, h_step_hyp_53012]
  have h_step_hyp_35390 : matrix_linear_eq_of_mvpoly_poly_lem_4 w (v ∘ Equiv.swap 0 1) = matrix_linear_eq_of_mvpoly_poly_lem_4 w v := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [h_le_hyp_2318, e0, e1, e2, matrix_linear_eq_lem_9940, max_comm (w (v 1))]
  have h_step_hyp_46502 : (v ∘ Equiv.swap 0 1) 0 + (v ∘ Equiv.swap 0 1) 1 = v 0 + v 1 := by
    rw [e0, e1, add_comm]
  have hN' : MatrixLinearExpansionNs D w (v ∘ Equiv.swap 0 1) := by
    refine ⟨by rw [hnn', h_val_hyp_120]; exact hn, ?_, ?_⟩
    · rw [h_step_hyp_46502, e1, matrix_linear_le_lem_662]; exact hb1
    · rw [h_step_hyp_46502, matrix_linear_eq_lem_9940]; exact h_mem_hyp_4052
  have h_step_hyp_43992 : ∏ i, (v ∘ Equiv.swap 0 1) i = ∏ i, v i := Equiv.prod_comp (Equiv.swap 0 1) v
  have hjs : prodDef_92 D w δ v = w ((∏ i, v i) * combinatoricsGraphDef_558 D δ v ^ 7) * norm_le_lem w v ^ 3 := by
    unfold prodDef_92; rw [if_pos hN]
  have h_eq_hyp_6412 : prodDef_92 D w δ (v ∘ Equiv.swap 0 1) =
      w ((∏ i, v i) * combinatoricsGraphDef_558 D δ (v ∘ Equiv.swap 0 1) ^ 7) * norm_le_lem w v ^ 3 := by
    unfold prodDef_92; rw [if_pos hN', h_step_hyp_43992, h_le_hyp_2318]
  have h_step_hyp_51922 : matrix_linear_eq_of_mvpoly_poly_lem_4 w v ≤ 1 := by
    rw [mvpoly_poly_supp_mem_lem_114, div_le_one₀ (by rw [hnA]; exact lt_max_of_lt_left p1), hnA]; exact min_le_max
  have h_ne_zero_hyp_1824 : matrix_linear_eq_of_mvpoly_poly_lem_4 w v ≠ 0 := by
    rw [mvpoly_poly_supp_mem_lem_114]
    exact div_ne_zero (lt_min p1 core_arithmetic_ne_zero_lem_70).ne' (by rw [hnA]; exact (lt_max_of_lt_left p1).ne')
  have hγ : w (v 0 + v 1) / norm_le_lem w v ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w v := by
    rw [mvpoly_poly_supp_mem_lem_114]; exact div_le_div_of_nonneg_right (le_min hb1.le h_mem_hyp_4052.le) zero_le
  have witt_subspace_le_lem_306 : ∀ y, w y * w (v 1) ≤ w (D ((v 0 + v 1) / v 3)) →
      max ((matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) ^ 6 * (w ((∏ i, v i) * y ^ 7) * norm_le_lem w v ^ 3) ^ 8)
        ((w ((∏ i, v i) * y ^ 7) * norm_le_lem w v ^ 3) ^ 14) ≤
      max ((tensor_liouville_eq_lem D w v * polynomial_rings_eq_lem_2 D w v) ^ 7)
        (((w (v 0 + v 1) / norm_le_lem w v) ^ 7 * tensor_liouville_eq_lem D w v ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 5) ^ 7) := by
    intro y hy
    rcases prod_le_lem_76 D w v core_arithmetic_eq_lem_15176 matrix_linear_le_lem_662 h23 y hy with h | h
    · have := combinatorics_graph_le_lem_3182 (tensor_liouville_eq_lem D w v) (polynomial_rings_eq_lem_2 D w v) (matrix_linear_eq_of_mvpoly_poly_lem_4 w v) _ hn.le h_step_hyp_51922 h
      exact max_le (this.1.trans (le_max_left _ _)) (this.2.trans (le_max_left _ _))
    · have := combinatorics_graph_le_lem_1762 (tensor_liouville_eq_lem D w v) (matrix_linear_eq_of_mvpoly_poly_lem_4 w v) _ _ h_ne_zero_hyp_1824 hγ h
      exact max_le (this.1.trans (le_max_right _ _)) (this.2.trans (le_max_right _ _))
  have hz : combinatoricsGraphDef_342 D w δ v = max (max ((tensor_liouville_eq_lem D w v * polynomial_rings_eq_lem_2 D w v) ^ 7)
      (((w (v 0 + v 1) / norm_le_lem w v) ^ 7 * tensor_liouville_eq_lem D w v ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 5) ^ 7))
      (max ((matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) ^ 6 * (w ((∏ i, v i) * combinatoricsGraphDef_558 D δ v ^ 7) * norm_le_lem w v ^ 3) ^ 8)
        ((w ((∏ i, v i) * combinatoricsGraphDef_558 D δ v ^ 7) * norm_le_lem w v ^ 3) ^ 14)) := by
    unfold combinatoricsGraphDef_342; rw [hjs]
  have hz' : combinatoricsGraphDef_342 D w δ (v ∘ Equiv.swap 0 1) = max (max ((tensor_liouville_eq_lem D w v * polynomial_rings_eq_lem_2 D w v) ^ 7)
      (((w (v 0 + v 1) / norm_le_lem w v) ^ 7 * tensor_liouville_eq_lem D w v ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 5) ^ 7))
      (max ((matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) ^ 6 *
          (w ((∏ i, v i) * combinatoricsGraphDef_558 D δ (v ∘ Equiv.swap 0 1) ^ 7) * norm_le_lem w v ^ 3) ^ 8)
        ((w ((∏ i, v i) * combinatoricsGraphDef_558 D δ (v ∘ Equiv.swap 0 1) ^ 7) * norm_le_lem w v ^ 3) ^ 14)) := by
    unfold combinatoricsGraphDef_342; rw [h_eq_hyp_6412, h_val_hyp_120, hnn', h_step_hyp_35390, h_step_hyp_46502, h_le_hyp_2318]
  by_cases hX : w (combinatoricsGraphDef_558 D δ (v ∘ Equiv.swap 0 1)) = w (combinatoricsGraphDef_558 D δ v)
  · rw [hz, hz']
    simp only [map_mul, map_pow, hX]
  · have hk : w (combinatoricsGraphDef_558 D δ (v ∘ Equiv.swap 0 1) + (v 1 / v 0) ^ 2 * combinatoricsGraphDef_558 D δ v) * w (v 1) ≤
        w (D ((v 0 + v 1) / v 3)) := by
      have hX' : combinatoricsGraphDef_558 D δ (v ∘ Equiv.swap 0 1) =
          (v 1 + v 0) * combinatoricsGraphDef_306 D δ (v 0 / v 3) ((v 1 + v 0) / v 3) / (v 0 * v 3) := by
        unfold combinatoricsGraphDef_558; rw [e0, e1, matrix_linear_eq_lem_9940]
      rw [hX']
      exact combinatorics_graph_prop_lem_1198 D w δ hap (v 0) (v 1) (v 3) n0 n1 convexMeasureDef_106 hbe hb1.le matrix_linear_le_lem_662
    have h_step_hyp_24250 : w ((v 1 / v 0) ^ 2 * combinatoricsGraphDef_558 D δ v) = w (combinatoricsGraphDef_558 D δ v) := by
      rw [map_mul, map_pow, map_div₀, matrix_linear_le_lem_662, div_self p1.ne', one_pow, one_mul]
    rw [Valuation.map_add_of_distinct_val _ (by rw [h_step_hyp_24250]; exact hX)] at hk
    have hy' : w (combinatoricsGraphDef_558 D δ (v ∘ Equiv.swap 0 1)) * w (v 1) ≤ w (D ((v 0 + v 1) / v 3)) :=
      le_trans (mul_le_mul' (le_max_left _ _) le_rfl) hk
    have hy : w (combinatoricsGraphDef_558 D δ v) * w (v 1) ≤ w (D ((v 0 + v 1) / v 3)) := by
      rw [← h_step_hyp_24250]; exact le_trans (mul_le_mul' (le_max_right _ _) le_rfl) hk
    rw [hz, hz', max_eq_left (witt_subspace_le_lem_306 _ hy), max_eq_left (witt_subspace_le_lem_306 _ hy')]

theorem combinatorics_graph_ne_zero_lem_10 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
  rwa [map_ofNat, map_zero] at h

theorem combinatorics_graph_eq_lem_398 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : artinGaloisDef_26 D (a / b) = artinGaloisDef_26 D a - artinGaloisDef_26 D b := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_zero_lem_602 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a : F} (ha : a ≠ 0) : artinGaloisDef_26 D (a / a) = 0 := by
  simp [artinGaloisDef_26, div_self ha]

theorem combinatorics_graph_eq_lem_3988 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [combinatorics_graph_eq_lem_398 D (hu i) (hu j), combinatorics_graph_eq_lem_398 D (hu j) (hu i),
    show u j * u i * (artinGaloisDef_26 D (u j) - artinGaloisDef_26 D (u i)) ^ 7 =
      -(u i * u j * (artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u j)) ^ 7) by ring,
    Valuation.map_neg]

theorem combinatorics_graph_le_lem_1976 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) {a b c : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (a / c) (b / c) - ((δ a / a - δ c / c) * (artinGaloisDef_26 D b - artinGaloisDef_26 D c) -
      (δ b / b - δ c / c) * (artinGaloisDef_26 D a - artinGaloisDef_26 D c)) / 2) ≤
      max (w (artinGaloisDef_26 D (a / c))) (w (artinGaloisDef_26 D (b / c))) := by
  have h2 : (2 : F) ≠ 0 := combinatorics_graph_ne_zero_lem_10 (K := K)
  have core_arithmetic_exists_lem_718 : 0 < w 2 := (Valuation.pos_iff w).mpr h2
  have h_dvd_hyp_70 : w (δ a - a / c * δ c - c * δ (a / c)) ≤ w 2 * w a := by
    have := hap.mul (a / c) c
    rwa [← Valuation.map_mul, div_mul_cancel₀ a hc] at this
  have h_step_hyp_48370 : w (δ b - b / c * δ c - c * δ (b / c)) ≤ w 2 * w b := by
    have := hap.mul (b / c) c
    rwa [← Valuation.map_mul, div_mul_cancel₀ b hc] at this
  have key : combinatoricsGraphDef_306 D δ (a / c) (b / c) - ((δ a / a - δ c / c) * artinGaloisDef_26 D (b / c) -
      (δ b / b - δ c / c) * artinGaloisDef_26 D (a / c)) / 2 =
      ((δ b - b / c * δ c - c * δ (b / c)) / b * artinGaloisDef_26 D (a / c) -
        (δ a - a / c * δ c - c * δ (a / c)) / a * artinGaloisDef_26 D (b / c)) / 2 := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
    field_simp
    ring
  rw [← combinatorics_graph_eq_lem_398 D hb hc, ← combinatorics_graph_eq_lem_398 D ha hc, key, map_div₀,
    div_le_iff₀ core_arithmetic_exists_lem_718]
  refine (w.map_sub _ _).trans ?_
  have hb' : w ((δ b - b / c * δ c - c * δ (b / c)) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).mpr hb)]; exact h_step_hyp_48370
  have ha' : w ((δ a - a / c * δ c - c * δ (a / c)) / a) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).mpr ha)]; exact h_dvd_hyp_70
  rw [Valuation.map_mul, Valuation.map_mul]
  apply max_le
  · calc _ ≤ w 2 * w (artinGaloisDef_26 D (a / c)) := mul_le_mul' hb' le_rfl
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul' (le_max_left _ _) le_rfl
  · calc _ ≤ w 2 * w (artinGaloisDef_26 D (b / c)) := mul_le_mul' ha' le_rfl
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul' (le_max_right _ _) le_rfl

theorem combinatorics_graph_lt_lem_306 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (i : Fin 4) : 0 < norm_le_lem w u := by
  exact lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hu i))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i))

theorem combinatorics_graph_le_lem_1906 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ norm_le_lem w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem combinatorics_graph_eq_lem_3600 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => combinatorics_graph_le_lem_1906 w u (σ i)
  · refine Finset.sup_le fun i _ => ?_
    have := combinatorics_graph_le_lem_1906 w (u ∘ σ) (σ.symm i)
    simpa using this

theorem prod_eq_lem_360 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u i * u j * (u k * u l)) :
    w ((∏ m, u m) * artinGaloisDef_26 D (u i / u j) ^ 7) / norm_le_lem w u ^ 4 =
      pp D w u i j * (w (u k * u l) / norm_le_lem w u ^ 2) := by
  unfold pp
  rw [hP, show u i * u j * (u k * u l) * artinGaloisDef_26 D (u i / u j) ^ 7 =
      u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7 * (u k * u l) by ring, Valuation.map_mul,
    show norm_le_lem w u ^ 4 = norm_le_lem w u ^ 2 * norm_le_lem w u ^ 2 by rw [← pow_add], mul_div_mul_comm]

theorem combinatorics_graph_le_lem_2238 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (k l : Fin 4) (hk : k = 0 ∨ k = 1) (hl : l = 2 ∨ l = 3) :
    w (u k * u l) / norm_le_lem w u ^ 2 ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w u := by
  have hn := combinatorics_graph_lt_lem_306 w u hu 0
  have hA : w (u k) ≤ max (w (u 0)) (w (u 1)) := by
    rcases hk with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hB : w (u l) ≤ max (w (u 2)) (w (u 3)) := by
    rcases hl with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hM : max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ norm_le_lem w u :=
    max_le (max_le (combinatorics_graph_le_lem_1906 w u 0) (combinatorics_graph_le_lem_1906 w u 1))
      (max_le (combinatorics_graph_le_lem_1906 w u 2) (combinatorics_graph_le_lem_1906 w u 3))
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  rw [div_le_iff₀ (pow_pos hn 2), Valuation.map_mul]
  calc w (u k) * w (u l) ≤ max (w (u 0)) (w (u 1)) * max (w (u 2)) (w (u 3)) := mul_le_mul' hA hB
    _ = min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) *
        max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := (min_mul_max _ _).symm
    _ ≤ min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) * norm_le_lem w u := mul_le_mul' le_rfl hM
    _ = _ := by rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hn.ne']

theorem prod_le_lem_200 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u i * u j * (u k * u l)) (hr : w (u k * u l) / norm_le_lem w u ^ 2 ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w u) :
    w ((∏ m, u m) * artinGaloisDef_26 D (u i / u j) ^ 7) / norm_le_lem w u ^ 4 ≤
      max (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) (polynomial_rings_eq_lem_2 D w u) := by
  rw [prod_eq_lem_360 D w u i j k l hP, mul_comm (matrix_linear_eq_of_mvpoly_poly_lem_4 w u)]
  exact le_max_of_le_left (mul_le_mul'
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))) hr)

theorem prod_le_lem_256 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u i * u j * (u k * u l)) (hpp : pp D w u i j ≤ polynomial_rings_eq_lem_2 D w u)
    (hu : ∀ i, u i ≠ 0) :
    w ((∏ m, u m) * artinGaloisDef_26 D (u i / u j) ^ 7) / norm_le_lem w u ^ 4 ≤
      max (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) (polynomial_rings_eq_lem_2 D w u) := by
  rw [prod_eq_lem_360 D w u i j k l hP]
  have hn := combinatorics_graph_lt_lem_306 w u hu 0
  have hr : w (u k * u l) / norm_le_lem w u ^ 2 ≤ 1 := by
    rw [div_le_one₀ (pow_pos hn 2), Valuation.map_mul, pow_two]
    exact mul_le_mul' (combinatorics_graph_le_lem_1906 w u k) (combinatorics_graph_le_lem_1906 w u l)
  exact le_max_of_le_right (by simpa using mul_le_mul' hpp hr)

theorem prod_le_lem_186 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i j : Fin 4) :
    w ((∏ m, u m) * artinGaloisDef_26 D (u i / u j) ^ 7) / norm_le_lem w u ^ 4 ≤
      max (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) (polynomial_rings_eq_lem_2 D w u) := by
  have matrix_linear_le_lem_662 : pp D w u 0 1 ≤ polynomial_rings_eq_lem_2 D w u := le_max_left _ _
  have h_step_hyp_48100 : pp D w u 1 0 ≤ polynomial_rings_eq_lem_2 D w u := (combinatorics_graph_eq_lem_3988 D w u hu 1 0).trans_le matrix_linear_le_lem_662
  have h23 : pp D w u 2 3 ≤ polynomial_rings_eq_lem_2 D w u := le_max_right _ _
  have h32 : pp D w u 3 2 ≤ polynomial_rings_eq_lem_2 D w u := (combinatorics_graph_eq_lem_3988 D w u hu 3 2).trans_le h23
  have h_eq_hyp_528 := combinatorics_graph_le_lem_2238 w u hu 0 2 (by simp) (by simp)
  have h_eq_hyp_1728 := combinatorics_graph_le_lem_2238 w u hu 0 3 (by simp) (by simp)
  have h_le_hyp_14082 := combinatorics_graph_le_lem_2238 w u hu 1 2 (by simp) (by simp)
  have h_eq_hyp_2200 := combinatorics_graph_le_lem_2238 w u hu 1 3 (by simp) (by simp)
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue]
  all_goals first
    | (rw [div_self (hu _)]; simp [artinGaloisDef_26])
    | (refine prod_le_lem_256 D w u _ _ 2 3 ?_ matrix_linear_le_lem_662 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine prod_le_lem_256 D w u _ _ 2 3 ?_ h_step_hyp_48100 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine prod_le_lem_256 D w u _ _ 0 1 ?_ h23 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine prod_le_lem_256 D w u _ _ 0 1 ?_ h32 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine prod_le_lem_200 D w u _ _ 0 2 ?_ h_eq_hyp_528; simp only [Fin.prod_univ_four]; ring1)
    | (refine prod_le_lem_200 D w u _ _ 0 3 ?_ h_eq_hyp_1728; simp only [Fin.prod_univ_four]; ring1)
    | (refine prod_le_lem_200 D w u _ _ 1 2 ?_ h_le_hyp_14082; simp only [Fin.prod_univ_four]; ring1)
    | (refine prod_le_lem_200 D w u _ _ 1 3 ?_ h_eq_hyp_2200; simp only [Fin.prod_univ_four]; ring1)

theorem prod_le_lem_140 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) :
    w (∏ m, u m) * (Finset.univ.sup fun c : Fin 4 × Fin 4 => w (artinGaloisDef_26 D (u c.1 / u c.2))) ^ 7 /
      norm_le_lem w u ^ 4 ≤ max (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) (polynomial_rings_eq_lem_2 D w u) := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => w (artinGaloisDef_26 D (u c.1 / u c.2)))
  rw [hc]
  have := prod_le_lem_186 D w u hu c.1 c.2
  rwa [Valuation.map_mul, Valuation.map_pow] at this

theorem combinatorics_graph_eq_lem_3692 {F : Type} [Field F] (w : Valuation F Γ) (P : F) (N T E : Γ) (x y ζ : F)
    (hζ : w ζ = 1) (h : w (x + ζ * y) ≤ E) (hE : w P * E ^ 7 / N ≤ T) :
    max (w (P * x ^ 7) / N) T = max (w (P * y ^ 7) / N) T := by
  rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
  by_cases hxy : w x = w y
  · rw [hxy]
  · have hy' : w (ζ * y) = w y := by rw [Valuation.map_mul, hζ, one_mul]
    have hmax : w (x + ζ * y) = max (w x) (w y) := by
      rw [← hy']; exact w.map_add_of_distinct_val (by rwa [hy'])
    have hx : w x ≤ E := (le_max_left _ _).trans (hmax ▸ h)
    have hy : w y ≤ E := (le_max_right _ _).trans (hmax ▸ h)
    have mono : ∀ t, t ≤ E → w P * t ^ 7 / N ≤ T := fun t ht => le_trans (by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' ht 7)) le_rfl) hE
    rw [max_eq_right (mono _ hx), max_eq_right (mono _ hy)]

theorem combinatorics_graph_eq_lem_6232 (e n s j t : Γ) (hn : n ≤ e) (ht : s ^ 14 ≤ t) :
    max (max ((e * n) ^ 7) t) (max (s ^ 6 * j ^ 8) (j ^ 14)) =
      max (max ((e * n) ^ 7) t) (max j (max s n) ^ 14) := by
  have hp : ∀ a b : Γ, max a b ^ 14 = max (a ^ 14) (b ^ 14) := fun a b =>
    (pow_left_mono 14).map_max
  rw [hp, hp]
  have hnn : n ^ 14 ≤ (e * n) ^ 7 := by
    rw [mul_pow, show n ^ 14 = n ^ 7 * n ^ 7 by rw [← pow_add]]
    exact mul_le_mul' (pow_le_pow_left' hn 7) le_rfl
  have hsj : s ^ 6 * j ^ 8 ≤ max (s ^ 14) (j ^ 14) := by
    rcases le_total s j with h | h
    · calc s ^ 6 * j ^ 8 ≤ j ^ 6 * j ^ 8 := mul_le_mul' (pow_le_pow_left' h 6) le_rfl
        _ = j ^ 14 := by rw [← pow_add]
        _ ≤ _ := le_max_right _ _
    · calc s ^ 6 * j ^ 8 ≤ s ^ 6 * s ^ 8 := mul_le_mul' le_rfl (pow_le_pow_left' h 8)
        _ = s ^ 14 := by rw [← pow_add]
        _ ≤ _ := le_max_left _ _
  apply le_antisymm
  · apply max_le (le_max_left _ _)
    apply max_le
    · refine hsj.trans (max_le ?_ ?_)
      · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left le_rfl))
      · exact le_max_of_le_right (le_max_of_le_left le_rfl)
    · exact le_max_of_le_right (le_max_of_le_left le_rfl)
  · apply max_le (le_max_left _ _)
    apply max_le
    · exact le_max_of_le_right (le_max_right _ _)
    · apply max_le
      · exact le_max_of_le_left (le_max_of_le_right ht)
      · exact le_max_of_le_left (le_max_of_le_left hnn)

theorem combinatorics_graph_lt_lem_228 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) : 0 < matrix_linear_eq_of_mvpoly_poly_lem_4 w u := by
  have h0 := (Valuation.pos_iff w).mpr (hu 0)
  have h2 := (Valuation.pos_iff w).mpr (hu 2)
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  exact zero_lt_iff.mpr (div_ne_zero
    (lt_min (lt_max_of_lt_left h0) (lt_max_of_lt_left h2)).ne'
    (combinatorics_graph_lt_lem_306 w u hu 0).ne')

theorem combinatorics_graph_le_lem_1680 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (hs : min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ w (u 0 + u 1)) :
    (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) ^ 14 ≤
      ((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5) ^ 7 := by
  have mvpoly_poly_supp_mem_lem_114 := combinatorics_graph_lt_lem_228 w u hu
  have h1 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u ≤ w (u 0 + u 1) / norm_le_lem w u := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4; rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' hs le_rfl
  have e1 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 7 * tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5 = (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) ^ 2 := by
    rw [show matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 7 = matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5 * matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 2 by rw [← pow_add], mul_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero 5 mvpoly_poly_supp_mem_lem_114.ne'), mul_pow]
  calc (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) ^ 14 = ((matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) ^ 2) ^ 7 := by rw [← pow_mul]
    _ = (matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 7 * tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5) ^ 7 := by rw [e1]
    _ ≤ _ := pow_le_pow_left' (by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' h1 7) le_rfl)                     le_rfl) 7

theorem combinatorics_graph_le_lem_122 {F : Type} [Field F] (w : Valuation F Γ) (a b : F)
    (h : w b ≤ w (a + b)) : max (w a) (w b) ≤ w (a + b) := by
  refine max_le ?_ h
  have := w.map_sub (a + b) b
  rw [add_sub_cancel_right] at this
  exact this.trans (max_le le_rfl h)

theorem combinatorics_graph_eq_lem_1114 {F : Type} [Field F] (w : Valuation F Γ) (a b : F)
    (h : w (a + b) < w a) : w b = w a := by
  by_contra coeff_ne_zero_of_val_lem
  rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hlt | hgt
  · rw [w.map_add_eq_of_lt_left hlt] at h; exact lt_irrefl _ h
  · rw [w.map_add_eq_of_lt_right hgt] at h; exact lt_irrefl _ (h.trans hgt)

theorem combinatorics_graph_le_lem_2148 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (hn : polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u)
    (hN : ¬ MatrixLinearExpansionNs D w u) :
    min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ w (u 0 + u 1) := by
  have heq : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination heq
  unfold MatrixLinearExpansionNs at hN
  push Not at hN
  by_cases h1 : w (u 0 + u 1) < w (u 1)
  · have h3 := hN hn h1
    refine min_le_of_right_le ?_
    have := combinatorics_graph_le_lem_122 w (u 2) (u 3) (by rw [h23, Valuation.map_neg]; exact h3)
    rwa [h23, Valuation.map_neg] at this
  · exact min_le_of_left_le (combinatorics_graph_le_lem_122 w (u 0) (u 1) (not_lt.mp h1))

theorem combinatorics_graph_eq_lem_5578 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hab : a + b ≠ 0)
    (hsum : a + b + c + d = 0) :
    artinGaloisDef_26 D (a / c) = artinGaloisDef_26 D (a / b) * (b / (a + b)) - artinGaloisDef_26 D (c / d) * (d / (c + d)) := by
  rw [combinatorics_graph_eq_lem_398 D ha hc, combinatorics_graph_eq_lem_398 D ha hb, combinatorics_graph_eq_lem_398 D hc hd]
  obtain rfl : d = -(a + b + c) := by linear_combination hsum
  rw [show c + -(a + b + c) = -(a + b) by ring]
  have hab' : -(a + b) ≠ 0 := neg_ne_zero.mpr hab
  have habc : a + b + c ≠ 0 := fun h => hd (by rw [h, neg_zero])
  have hcab : c + a + b ≠ 0 := fun h => habc (by linear_combination h)
  unfold artinGaloisDef_26
  simp only [map_neg, map_add]
  field_simp
  ring

theorem combinatorics_graph_le_lem_2008 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (x s : F)
    (hx : w x ≤ norm_le_lem w u) (hs : norm_le_lem w u ≤ w s) (hs0 : s ≠ 0) : w (x / s) ≤ 1 := by
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).mpr hs0)]
  exact hx.trans hs

theorem combinatorics_graph_le_lem_2738 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i i' j j' : Fin 4)
    (hsum : u i + u i' + u j + u j' = 0) (hs : norm_le_lem w u ≤ w (u i + u i')) :
    pp D w u i j ≤ max (pp D w u i i') (pp D w u j j') := by
  have hn := combinatorics_graph_lt_lem_306 w u hu 0
  have hab : u i + u i' ≠ 0 := fun h => by
    rw [h, Valuation.map_zero] at hs; exact (not_le.mpr hn) hs
  have hcd : u j + u j' = -(u i + u i') := by linear_combination hsum
  have h_le_hyp_1804 : u j + u j' ≠ 0 := by rw [hcd]; exact neg_ne_zero.mpr hab
  have hs' : norm_le_lem w u ≤ w (u j + u j') := by rwa [hcd, Valuation.map_neg]
  have hX : w (u i * u j * (artinGaloisDef_26 D (u i / u i') * (u i' / (u i + u i'))) ^ 7) ≤
      w (u i * u i' * artinGaloisDef_26 D (u i / u i') ^ 7) := by
    have e : u i * u j * (artinGaloisDef_26 D (u i / u i') * (u i' / (u i + u i'))) ^ 7 =
        u i * u i' * artinGaloisDef_26 D (u i / u i') ^ 7 * (u j / (u i + u i') * (u i' / (u i + u i')) ^ 6) := by
      field_simp
    rw [e, Valuation.map_mul]
    refine mul_le_of_le_one_right' ?_
    rw [Valuation.map_mul, Valuation.map_pow]
    exact mul_le_one' (combinatorics_graph_le_lem_2008 w u _ _ (combinatorics_graph_le_lem_1906 w u j) hs hab)
      (pow_le_one' (combinatorics_graph_le_lem_2008 w u _ _ (combinatorics_graph_le_lem_1906 w u i') hs hab) 6)
  have hY : w (u i * u j * (artinGaloisDef_26 D (u j / u j') * (u j' / (u j + u j'))) ^ 7) ≤
      w (u j * u j' * artinGaloisDef_26 D (u j / u j') ^ 7) := by
    have e : u i * u j * (artinGaloisDef_26 D (u j / u j') * (u j' / (u j + u j'))) ^ 7 =
        u j * u j' * artinGaloisDef_26 D (u j / u j') ^ 7 * (u i / (u j + u j') * (u j' / (u j + u j')) ^ 6) := by
      field_simp
    rw [e, Valuation.map_mul]
    refine mul_le_of_le_one_right' ?_
    rw [Valuation.map_mul, Valuation.map_pow]
    exact mul_le_one' (combinatorics_graph_le_lem_2008 w u _ _ (combinatorics_graph_le_lem_1906 w u i) hs' h_le_hyp_1804)
      (pow_le_one' (combinatorics_graph_le_lem_2008 w u _ _ (combinatorics_graph_le_lem_1906 w u j') hs' h_le_hyp_1804) 6)
  have key : ∀ X Y : F, w (u i * u j * (X - Y) ^ 7) ≤
      max (w (u i * u j * X ^ 7)) (w (u i * u j * Y ^ 7)) := by
    intro X Y
    simp only [Valuation.map_mul, Valuation.map_pow]
    rcases le_total (w X) (w Y) with h | h
    · exact le_max_of_le_right (mul_le_mul' le_rfl
        (pow_le_pow_left' ((w.map_sub X Y).trans (max_le h le_rfl)) 7))
    · exact le_max_of_le_left (mul_le_mul' le_rfl
        (pow_le_pow_left' ((w.map_sub X Y).trans (max_le le_rfl h)) 7))
  have mono : Monotone fun x : Γ => x / norm_le_lem w u ^ 2 := fun a b h => by
    simp only [div_eq_mul_inv]; exact mul_le_mul' h le_rfl
  unfold pp
  rw [combinatorics_graph_eq_lem_5578 D (hu i) (hu i') (hu j) (hu j') hab hsum, ← mono.map_max]
  exact mono ((key _ _).trans (max_le_max hX hY))

theorem combinatorics_graph_le_lem_206 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (hs : norm_le_lem w u ≤ w (u 0 + u 1)) :
    tensor_liouville_eq_lem D w u ≤ polynomial_rings_eq_lem_2 D w u := by
  have coeff_ne_zero_of_val_lem := hu.ne
  have heq : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : norm_le_lem w u ≤ w (u 2 + u 3) := by
    rwa [show u 2 + u 3 = -(u 0 + u 1) by linear_combination heq, Valuation.map_neg]
  have h_step_hyp_48100 : norm_le_lem w u ≤ w (u 1 + u 0) := by rwa [add_comm]
  have h32 : norm_le_lem w u ≤ w (u 3 + u 2) := by rwa [add_comm]
  have witt_subspace_lt_lem_56 : pp D w u 0 1 ≤ polynomial_rings_eq_lem_2 D w u := le_max_left _ _
  have h_eq_hyp_1038 : pp D w u 1 0 ≤ polynomial_rings_eq_lem_2 D w u := (combinatorics_graph_eq_lem_3988 D w u coeff_ne_zero_of_val_lem 1 0).trans_le witt_subspace_lt_lem_56
  have h_le_hyp_14884 : pp D w u 2 3 ≤ polynomial_rings_eq_lem_2 D w u := le_max_right _ _
  have h_le_hyp_15220 : pp D w u 3 2 ≤ polynomial_rings_eq_lem_2 D w u := (combinatorics_graph_eq_lem_3988 D w u coeff_ne_zero_of_val_lem 3 2).trans_le h_le_hyp_14884
  unfold tensor_liouville_eq_lem
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue]
  all_goals first
    | (unfold pp; rw [div_self (coeff_ne_zero_of_val_lem _)]; simp [artinGaloisDef_26])
    | exact witt_subspace_lt_lem_56 | exact h_eq_hyp_1038 | exact h_le_hyp_14884 | exact h_le_hyp_15220
    | exact (combinatorics_graph_le_lem_2738 D w u coeff_ne_zero_of_val_lem 0 1 2 3 (by linear_combination heq) hs).trans
        (max_le witt_subspace_lt_lem_56 h_le_hyp_14884)
    | exact (combinatorics_graph_le_lem_2738 D w u coeff_ne_zero_of_val_lem 0 1 3 2 (by linear_combination heq) hs).trans
        (max_le witt_subspace_lt_lem_56 h_le_hyp_15220)
    | exact (combinatorics_graph_le_lem_2738 D w u coeff_ne_zero_of_val_lem 1 0 2 3 (by linear_combination heq) h_step_hyp_48100).trans
        (max_le h_eq_hyp_1038 h_le_hyp_14884)
    | exact (combinatorics_graph_le_lem_2738 D w u coeff_ne_zero_of_val_lem 1 0 3 2 (by linear_combination heq) h_step_hyp_48100).trans
        (max_le h_eq_hyp_1038 h_le_hyp_15220)
    | exact (combinatorics_graph_le_lem_2738 D w u coeff_ne_zero_of_val_lem 2 3 0 1 (by linear_combination heq) h23).trans
        (max_le h_le_hyp_14884 witt_subspace_lt_lem_56)
    | exact (combinatorics_graph_le_lem_2738 D w u coeff_ne_zero_of_val_lem 2 3 1 0 (by linear_combination heq) h23).trans
        (max_le h_le_hyp_14884 h_eq_hyp_1038)
    | exact (combinatorics_graph_le_lem_2738 D w u coeff_ne_zero_of_val_lem 3 2 0 1 (by linear_combination heq) h32).trans
        (max_le h_le_hyp_15220 witt_subspace_lt_lem_56)
    | exact (combinatorics_graph_le_lem_2738 D w u coeff_ne_zero_of_val_lem 3 2 1 0 (by linear_combination heq) h32).trans
        (max_le h_le_hyp_15220 h_eq_hyp_1038)

theorem combinatorics_graph_eq_lem_6322 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    w (artinGaloisDef_26 D (u i / u j)) ≤ Finset.univ.sup fun c : Fin 4 × Fin 4 => w (artinGaloisDef_26 D (u c.1 / u c.2)) :=
  Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (artinGaloisDef_26 D (u c.1 / u c.2))) (Finset.mem_univ (i, j))

theorem combinatorics_graph_le_lem_576 {F : Type} [Field F] (w : Valuation F Γ) (t e : F) (N E : Γ)
    (ht : w t ≤ N) (he : w e ≤ E) : w (t * e) ≤ E * N := by
  rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' he ht

theorem combinatorics_graph_eq_lem_4384 {F : Type} [Field F] (a0 a1 a2 a3 h_eq_hyp_7516 L1 L2 ArtinGaloisNs1838 M0 MatrixLinearNs328 M2 LinearRecurrenceNs110 : F)
    (h : a0 + a1 + a2 + a3 = 0) (h3 : a3 ≠ 0) :
    ((ArtinGaloisNs1838 - L1) * (M0 - MatrixLinearNs328) - (h_eq_hyp_7516 - L1) * (LinearRecurrenceNs110 - MatrixLinearNs328)) / 2 + a2 / a3 * (((L2 - L1) * (M0 - MatrixLinearNs328) - (h_eq_hyp_7516 -
        L1) * (M2 - MatrixLinearNs328)) / 2) =
      (a1 * ((L1 - ArtinGaloisNs1838) * (M0 - LinearRecurrenceNs110) - (h_eq_hyp_7516 - ArtinGaloisNs1838) * (MatrixLinearNs328 - LinearRecurrenceNs110)) / 2 + a2 * ((L2 - ArtinGaloisNs1838) * (M0 - LinearRecurrenceNs110) -
          (h_eq_hyp_7516 - ArtinGaloisNs1838) * (M2 - LinearRecurrenceNs110)) / 2 -
        a0 * ((h_eq_hyp_7516 - ArtinGaloisNs1838) * (MatrixLinearNs328 - LinearRecurrenceNs110) - (L1 - ArtinGaloisNs1838) * (M0 - LinearRecurrenceNs110)) / 2 - a2 * ((L2 - ArtinGaloisNs1838) * (MatrixLinearNs328 - LinearRecurrenceNs110) -
            (L1 - ArtinGaloisNs1838) * (M2 - LinearRecurrenceNs110)) / 2) / a3 := by
  obtain rfl : a0 = -(a1 + a2 + a3) := by linear_combination h
  field_simp
  ring

theorem combinatorics_graph_eq_lem_3312 {F : Type} [Field F] (u : Fin 4 → F) :
    core_arithmetic_prop_lem_170 u = u ∘ (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 :
      Equiv.Perm (Fin 4)) := by
  funext i
  fin_cases i <;> simp [core_arithmetic_prop_lem_170, Equiv.swap_apply_of_ne_of_ne]

theorem combinatorics_graph_eq_lem_4272 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    norm_le_lem w (core_arithmetic_prop_lem_170 u) = norm_le_lem w u := by
  rw [combinatorics_graph_eq_lem_3312, combinatorics_graph_eq_lem_3600]

theorem prod_eq_lem_300 {F : Type} [Field F] (u : Fin 4 → F) :
    ∏ m, core_arithmetic_prop_lem_170 u m = ∏ m, u m := by
  simp [core_arithmetic_prop_lem_170, Fin.prod_univ_four]; ring

theorem combinatorics_graph_eq_lem_4510 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (hn : polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u)
    (hN : ¬ MatrixLinearExpansionNs D w u) :
    combinatoricsGraphDef_342 D w δ u = max (max ((tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7)
      (((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5) ^ 7))
      (max (prodDef_92 D w δ u) (max (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) (polynomial_rings_eq_lem_2 D w u)) ^ 14) := by
  unfold combinatoricsGraphDef_342
  exact combinatorics_graph_eq_lem_6232 _ _ _ _ _ hn.le
    (combinatorics_graph_le_lem_1680 D w u hu.ne (combinatorics_graph_le_lem_2148 D w u hu hn hN))

theorem combinatorics_graph_le_lem_1006 {F : Type} [Field F] (w : Valuation F Γ) (x y L1 L2 ArtinGaloisNs1838 MatrixLinearNs328 M2 LinearRecurrenceNs110 : F)
    (E : Γ) (hx : w (x - ((L1 - ArtinGaloisNs1838) * (M2 - LinearRecurrenceNs110) - (L2 - ArtinGaloisNs1838) * (MatrixLinearNs328 - LinearRecurrenceNs110)) / 2) ≤ E)
    (hy : w (y - ((L1 - L2) * (LinearRecurrenceNs110 - M2) - (ArtinGaloisNs1838 - L2) * (MatrixLinearNs328 - M2)) / 2) ≤ E) :
    w (x + 1 * y) ≤ E := by
  rw [show x + 1 * y = (x - ((L1 - ArtinGaloisNs1838) * (M2 - LinearRecurrenceNs110) - (L2 - ArtinGaloisNs1838) * (MatrixLinearNs328 - LinearRecurrenceNs110)) / 2) +
    (y - ((L1 - L2) * (LinearRecurrenceNs110 - M2) - (ArtinGaloisNs1838 - L2) * (MatrixLinearNs328 - M2)) / 2) by ring]
  exact Valuation.map_add_le w hx hy

theorem combinatorics_graph_prop_lem_1348 {F : Type} [Field F] (w : Valuation F Γ)
    (x y p1 p2 r1 r2 a0 a1 a2 a3 h_eq_hyp_7516 L1 L2 ArtinGaloisNs1838 M0 MatrixLinearNs328 M2 LinearRecurrenceNs110 : F) (E : Γ)
    (h : a0 + a1 + a2 + a3 = 0) (h3 : a3 ≠ 0) (hζ : w (a2 / a3) = 1)
    (ha0 : w a0 ≤ w a3) (polynomial_rings_lt_lem_106 : w a1 ≤ w a3) (matrix_linear_eq_lem_2406 : w a2 ≤ w a3)
    (hx : w (x - ((ArtinGaloisNs1838 - L1) * (M0 - MatrixLinearNs328) - (h_eq_hyp_7516 - L1) * (LinearRecurrenceNs110 - MatrixLinearNs328)) / 2) ≤ E)
    (hy : w (y - ((L2 - L1) * (M0 - MatrixLinearNs328) - (h_eq_hyp_7516 - L1) * (M2 - MatrixLinearNs328)) / 2) ≤ E)
    (hp1 : w (p1 - ((L1 - ArtinGaloisNs1838) * (M0 - LinearRecurrenceNs110) - (h_eq_hyp_7516 - ArtinGaloisNs1838) * (MatrixLinearNs328 - LinearRecurrenceNs110)) / 2) ≤ E)
    (hp2 : w (p2 - ((L2 - ArtinGaloisNs1838) * (M0 - LinearRecurrenceNs110) - (h_eq_hyp_7516 - ArtinGaloisNs1838) * (M2 - LinearRecurrenceNs110)) / 2) ≤ E)
    (hr1 : w (r1 - ((h_eq_hyp_7516 - ArtinGaloisNs1838) * (MatrixLinearNs328 - LinearRecurrenceNs110) - (L1 - ArtinGaloisNs1838) * (M0 - LinearRecurrenceNs110)) / 2) ≤ E)
    (norm_le_lem_480 : w (r2 - ((L2 - ArtinGaloisNs1838) * (MatrixLinearNs328 - LinearRecurrenceNs110) - (L1 - ArtinGaloisNs1838) * (M2 - LinearRecurrenceNs110)) / 2) ≤ E)
    (schemes_curves_mem_lem_272 : w (a1 * p1 + a2 * p2) ≤ E * w a3) (core_arithmetic_eq_lem_1694 : w (a0 * r1 + a2 * r2) ≤ E * w a3) :
    w (x + a2 / a3 * y) ≤ E := by
  have coreArithmeticDef_2274 := combinatorics_graph_eq_lem_4384 a0 a1 a2 a3 h_eq_hyp_7516 L1 L2 ArtinGaloisNs1838 M0 MatrixLinearNs328 M2 LinearRecurrenceNs110 h h3
  rw [show x + a2 / a3 * y = (x - ((ArtinGaloisNs1838 - L1) * (M0 - MatrixLinearNs328) - (h_eq_hyp_7516 - L1) * (LinearRecurrenceNs110 - MatrixLinearNs328)) / 2) +
      a2 / a3 * (y - ((L2 - L1) * (M0 - MatrixLinearNs328) - (h_eq_hyp_7516 - L1) * (M2 - MatrixLinearNs328)) / 2) +
      ((a1 * p1 + a2 * p2) - a1 * (p1 - ((L1 - ArtinGaloisNs1838) * (M0 - LinearRecurrenceNs110) - (h_eq_hyp_7516 - ArtinGaloisNs1838) * (MatrixLinearNs328 - LinearRecurrenceNs110)) / 2) -
        a2 * (p2 - ((L2 - ArtinGaloisNs1838) * (M0 - LinearRecurrenceNs110) - (h_eq_hyp_7516 - ArtinGaloisNs1838) * (M2 - LinearRecurrenceNs110)) / 2) - (a0 * r1 + a2 * r2) +
        a0 * (r1 - ((h_eq_hyp_7516 - ArtinGaloisNs1838) * (MatrixLinearNs328 - LinearRecurrenceNs110) - (L1 - ArtinGaloisNs1838) * (M0 - LinearRecurrenceNs110)) / 2) +
        a2 * (r2 - ((L2 - ArtinGaloisNs1838) * (MatrixLinearNs328 - LinearRecurrenceNs110) - (L1 - ArtinGaloisNs1838) * (M2 - LinearRecurrenceNs110)) / 2)) / a3 by
      linear_combination coreArithmeticDef_2274]
  have hpos : 0 < w a3 := (Valuation.pos_iff w).mpr h3
  refine Valuation.map_add_le w (Valuation.map_add_le w hx ?_) ?_
  · rw [Valuation.map_mul, hζ, one_mul]; exact hy
  · rw [map_div₀, div_le_iff₀ hpos]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_sub_le w
      (Valuation.map_sub_le w (Valuation.map_sub_le w schemes_curves_mem_lem_272 ?_) ?_) core_arithmetic_eq_lem_1694) ?_) ?_
    · exact combinatorics_graph_le_lem_576 w _ _ _ _ polynomial_rings_lt_lem_106 hp1
    · exact combinatorics_graph_le_lem_576 w _ _ _ _ matrix_linear_eq_lem_2406 hp2
    · exact combinatorics_graph_le_lem_576 w _ _ _ _ ha0 hr1
    · exact combinatorics_graph_le_lem_576 w _ _ _ _ matrix_linear_eq_lem_2406 norm_le_lem_480

theorem combinatorics_graph_eq_lem_1120 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : WittSubspaceNs1056) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v)
    (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hfr : CombinatoricsGraphStruct30 w δ q) (hn : polynomial_rings_eq_lem_2 D w v < tensor_liouville_eq_lem D w v)
    (hN : ¬ MatrixLinearExpansionNs D w v) : combinatoricsGraphDef_342 D w δ (v ∘ Equiv.swap 2 3) = combinatoricsGraphDef_342 D w δ v := by
  have coeff_ne_zero_of_val_lem := core_arithmetic_eq_lem_15176.ne
  have heq : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using core_arithmetic_eq_lem_15176.eq
  have e0 : (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e1 : (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : (v ∘ Equiv.swap 2 3) 2 = v 3 := by simp
  have matrix_linear_eq_lem_9940 : (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  have hv' : CoreArithmeticOneNs D (v ∘ Equiv.swap 2 3) := (combinatorics_graph_iff_lem_360 D w v (Equiv.swap 2 3)).2.2 core_arithmetic_eq_lem_15176
  have hnA : norm_le_lem w (v ∘ Equiv.swap 2 3) = norm_le_lem w v := combinatorics_graph_eq_lem_3600 w v _
  have hep : tensor_liouville_eq_lem D w (v ∘ Equiv.swap 2 3) = tensor_liouville_eq_lem D w v := (combinatorics_graph_iff_lem_360 D w v (Equiv.swap 2 3)).1
  have h_step_hyp_18944 : pp D w (v ∘ Equiv.swap 2 3) 0 1 = pp D w v 0 1 := by unfold pp; rw [e0, e1, hnA]
  have h_step_hyp_15068 : pp D w (v ∘ Equiv.swap 2 3) 2 3 = pp D w v 2 3 := by
    rw [← combinatorics_graph_eq_lem_3988 D w v coeff_ne_zero_of_val_lem 3 2]; unfold pp; rw [e2, matrix_linear_eq_lem_9940, hnA]
  have hnn : polynomial_rings_eq_lem_2 D w (v ∘ Equiv.swap 2 3) = polynomial_rings_eq_lem_2 D w v := by unfold polynomial_rings_eq_lem_2; rw [h_step_hyp_18944, h_step_hyp_15068]
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w (v ∘ Equiv.swap 2 3) = matrix_linear_eq_of_mvpoly_poly_lem_4 w v := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4; rw [e0, e1, e2, matrix_linear_eq_lem_9940, hnA, max_comm (w (v 3))]
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ m, (v ∘ Equiv.swap 2 3) m = ∏ m, v m := by
    rw [Fin.prod_univ_four, Fin.prod_univ_four, e0, e1, e2, matrix_linear_eq_lem_9940]; ring
  have h23 : v 2 + v 3 = -(v 0 + v 1) := by linear_combination heq
  have hN' : ¬ MatrixLinearExpansionNs D w (v ∘ Equiv.swap 2 3) := by
    intro h
    apply hN
    unfold MatrixLinearExpansionNs at h ⊢
    rw [hnn, hep, e0, e1, matrix_linear_eq_lem_9940] at h
    refine ⟨h.1, h.2.1, ?_⟩
    have : w (v 2 + v 3) < w (v 2) := by rw [h23, Valuation.map_neg]; exact h.2.2
    rw [combinatorics_graph_eq_lem_1114 w (v 2) (v 3) this]; exact h.2.2
  have hn' : polynomial_rings_eq_lem_2 D w (v ∘ Equiv.swap 2 3) < tensor_liouville_eq_lem D w (v ∘ Equiv.swap 2 3) := by
    rw [hnn, hep]; exact hn
  rw [combinatorics_graph_eq_lem_4510 D w δ _ hv' hn' hN', combinatorics_graph_eq_lem_4510 D w δ v core_arithmetic_eq_lem_15176 hn hN,
    hep, hnn, mvpoly_poly_supp_mem_lem_114, hnA, e0, e1]
  suffices hjs : max (prodDef_92 D w δ (v ∘ Equiv.swap 2 3)) (max (matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) (polynomial_rings_eq_lem_2 D w v)) =
      max (prodDef_92 D w δ v) (max (matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) (polynomial_rings_eq_lem_2 D w v)) by rw [hjs]
  have h_step_hyp_61992 := prod_le_lem_140 D w v coeff_ne_zero_of_val_lem
  unfold prodDef_92
  rw [if_neg hN', if_neg hN, e0, hnA]
  by_cases h0 : w (v 0) = norm_le_lem w v
  · rw [if_pos h0, if_pos h0]
    unfold det_deriv_eq_lem_6
    rw [mvpoly_poly_tot_deg_le_lem_206, hnA, e1, e2, matrix_linear_eq_lem_9940]
    refine (combinatorics_graph_eq_lem_3692 w _ _ _ _ _ _ 1 (by simp) ?_ h_step_hyp_61992).symm
    have h1 := combinatorics_graph_le_lem_1976 D w δ hap (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)
    have h2 := combinatorics_graph_le_lem_1976 D w δ hap (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3) (coeff_ne_zero_of_val_lem 2)
    exact combinatorics_graph_le_lem_1006 w _ _ _ _ _ _ _ _ _
      (h1.trans (max_le (combinatorics_graph_eq_lem_6322 D w v 1 3) (combinatorics_graph_eq_lem_6322 D w v 2 3)))
      (h2.trans (max_le (combinatorics_graph_eq_lem_6322 D w v 1 2) (combinatorics_graph_eq_lem_6322 D w v 3 2)))
  · rw [if_neg h0, if_neg h0]
    have h_eq_hyp_2556 : w (v 0) < norm_le_lem w v := lt_of_le_of_ne (combinatorics_graph_le_lem_1906 w v 0) h0
    have hlt : w (v 0 + v 1) < norm_le_lem w v := by
      by_contra hc
      exact (not_le.mpr hn) (combinatorics_graph_le_lem_206 D w v core_arithmetic_eq_lem_15176 (not_lt.mp hc))
    have h_lt_hyp_516 : w (v 1) < norm_le_lem w v := by
      refine lt_of_le_of_ne (combinatorics_graph_le_lem_1906 w v 1) fun h1 => ?_
      rw [w.map_add_eq_of_lt_right (h1 ▸ h_eq_hyp_2556)] at hlt
      exact lt_irrefl _ (h1 ▸ hlt)
    have h_step_hyp_52230 : w (v 2 + v 3) < norm_le_lem w v := by rw [h23, Valuation.map_neg]; exact hlt
    have h_step_hyp_51156 : w (v 2) = norm_le_lem w v ∧ w (v 3) = norm_le_lem w v := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
        Finset.univ_nonempty (fun i => w (v i))
      change norm_le_lem w v = w (v i) at hi
      fin_cases i <;> simp only [Fin.reduceFinMk, Fin.isValue] at hi
      · exact absurd hi.symm (ne_of_lt h_eq_hyp_2556)
      · exact absurd hi.symm (ne_of_lt h_lt_hyp_516)
      · refine ⟨hi.symm, ?_⟩
        by_contra h3
        have h_eq_hyp_9622 : w (v 3) < w (v 2) := hi ▸ lt_of_le_of_ne (combinatorics_graph_le_lem_1906 w v 3) h3
        rw [w.map_add_eq_of_lt_left h_eq_hyp_9622, ← hi] at h_step_hyp_52230
        exact lt_irrefl _ h_step_hyp_52230
      · refine ⟨?_, hi.symm⟩
        by_contra h2
        have h2' : w (v 2) < w (v 3) := hi ▸ lt_of_le_of_ne (combinatorics_graph_le_lem_1906 w v 2) h2
        rw [w.map_add_eq_of_lt_right h2', ← hi] at h_step_hyp_52230
        exact lt_irrefl _ h_step_hyp_52230
    have h_lt_hyp_1300 : 0 < w (v 3) := (Valuation.pos_iff w).mpr (coeff_ne_zero_of_val_lem 3)
    have matrix_linear_eq_lem_13958 : det_deriv_eq_lem_6 D w δ (core_arithmetic_prop_lem_170 v) =
        w ((∏ m, v m) * combinatoricsGraphDef_306 D δ (v 3 / v 1) (v 0 / v 1) ^ 7) / norm_le_lem w v ^ 4 := by
      unfold det_deriv_eq_lem_6; rw [prod_eq_lem_300, combinatorics_graph_eq_lem_4272]; rfl
    have ea' : det_deriv_eq_lem_6 D w δ (core_arithmetic_prop_lem_170 (v ∘ Equiv.swap 2 3)) =
        w ((∏ m, v m) * combinatoricsGraphDef_306 D δ (v 2 / v 1) (v 0 / v 1) ^ 7) / norm_le_lem w v ^ 4 := by
      unfold det_deriv_eq_lem_6; rw [prod_eq_lem_300, combinatorics_graph_eq_lem_4272, mvpoly_poly_tot_deg_le_lem_206, hnA]; rfl
    rw [matrix_linear_eq_lem_13958, ea']
    have hζ : w (v 2 / v 3) = 1 := by
      rw [map_div₀, h_step_hyp_51156.1, h_step_hyp_51156.2, div_self (combinatorics_graph_lt_lem_306 w v coeff_ne_zero_of_val_lem 0).ne']
    refine (combinatorics_graph_eq_lem_3692 w _ _ _ _ _ _ (v 2 / v 3) hζ ?_ h_step_hyp_61992).symm
    have linear_recurrence_eq_lem_486 : w (v 1 * combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 3) + v 2 * combinatoricsGraphDef_306 D δ (v 2 / v 3) (v 0 / v 3)) ≤
        w (v 3 * artinGaloisDef_26 D (v 0 / v 3)) := by
      have := hA.2.2.1 K F D (v ∘ Equiv.swap 0 2) ((combinatorics_graph_iff_lem_360 D w v _).2.2 core_arithmetic_eq_lem_15176) w δ q hw hap hfr
        (by rw [combinatorics_graph_eq_lem_3600]; simpa [Equiv.swap_apply_of_ne_of_ne] using h_step_hyp_51156.2)
      simpa [Equiv.swap_apply_of_ne_of_ne] using this.1
    have linear_recurrence_eq_lem_500 : w (v 0 * combinatoricsGraphDef_306 D δ (v 0 / v 3) (v 1 / v 3) + v 2 * combinatoricsGraphDef_306 D δ (v 2 / v 3) (v 1 / v 3)) ≤
        w (v 3 * artinGaloisDef_26 D (v 1 / v 3)) := by
      have := hA.2.2.1 K F D
        (v ∘ (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2 : Equiv.Perm (Fin 4)))
        ((combinatorics_graph_iff_lem_360 D w v _).2.2 core_arithmetic_eq_lem_15176) w δ q hw hap hfr
        (by rw [combinatorics_graph_eq_lem_3600]; simpa [Equiv.swap_apply_of_ne_of_ne] using h_step_hyp_51156.2)
      simpa [Equiv.swap_apply_of_ne_of_ne] using this.1
    have hx := combinatorics_graph_le_lem_1976 D w δ hap (coeff_ne_zero_of_val_lem 3) (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1)
    have hy := combinatorics_graph_le_lem_1976 D w δ hap (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1)
    have mvpoly_poly_eq_lem_1986 := combinatorics_graph_le_lem_1976 D w δ hap (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 3)
    have polynomial_rings_eq_lem_4406 := combinatorics_graph_le_lem_1976 D w δ hap (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 3)
    have c1 := combinatorics_graph_le_lem_1976 D w δ hap (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
    have c2 := combinatorics_graph_le_lem_1976 D w δ hap (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
    have prop_fld_854 : ∀ i, w (v i) ≤ w (v 3) := fun i => h_step_hyp_51156.2 ▸ combinatorics_graph_le_lem_1906 w v i
    have lo := combinatorics_graph_eq_lem_6322 D w v
    exact combinatorics_graph_prop_lem_1348 w _ _ _ _ _ _ (v 0) (v 1) (v 2) (v 3) _ _ _ _ _ _ _ _ _ heq (coeff_ne_zero_of_val_lem 3) hζ
      (prop_fld_854 0) (prop_fld_854 1) (prop_fld_854 2) (hx.trans (max_le (lo 3 1) (lo 0 1)))
      (hy.trans (max_le (lo 2 1) (lo 0 1))) (mvpoly_poly_eq_lem_1986.trans (max_le (lo 1 3) (lo 0 3)))
      (polynomial_rings_eq_lem_4406.trans (max_le (lo 2 3) (lo 0 3))) (c1.trans (max_le (lo 0 3) (lo 1 3)))
      (c2.trans (max_le (lo 2 3) (lo 1 3)))
      (linear_recurrence_eq_lem_486.trans (by rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' (lo 0 3) le_rfl))
      (linear_recurrence_eq_lem_500.trans (by rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' (lo 1 3) le_rfl))

theorem combinatorics_graph_le_lem_882 (tensor_liouville_eq_lem matrixDef_726 schemesCurvesDef_666 τ j : Γ) (coeff_ne_zero_of_val_lem : matrixDef_726 ≤ tensor_liouville_eq_lem) (hs1 : schemesCurvesDef_666 ≤ 1) (hτ : τ ≤ schemesCurvesDef_666)
    (hs0 : schemesCurvesDef_666 ≠ 0) (hj : j ≤ max matrixDef_726 ((τ / schemesCurvesDef_666) ^ 7 * (schemesCurvesDef_666 * tensor_liouville_eq_lem))) :
    max ((schemesCurvesDef_666 * tensor_liouville_eq_lem) ^ 6 * j ^ 8) (j ^ 14) ≤ max ((tensor_liouville_eq_lem * matrixDef_726) ^ 7) ((τ ^ 7 * tensor_liouville_eq_lem ^ 2 / schemesCurvesDef_666 ^ 5) ^ 7) := by
  have h0 : 0 < schemesCurvesDef_666 := zero_lt_iff.2 hs0
  obtain ⟨ρ, rfl⟩ : ∃ ρ, τ = ρ * schemesCurvesDef_666 := ⟨τ / schemesCurvesDef_666, (div_mul_cancel₀ τ hs0).symm⟩
  have h_le_hyp_10326 : ρ ≤ 1 := by
    have : ρ * schemesCurvesDef_666 ≤ 1 * schemesCurvesDef_666 := by rwa [one_mul]
    exact (mul_le_mul_iff_of_pos_right h0).1 this
  have hq : ρ * schemesCurvesDef_666 / schemesCurvesDef_666 = ρ := by field_simp
  have hT : ((ρ * schemesCurvesDef_666) ^ 7 * tensor_liouville_eq_lem ^ 2 / schemesCurvesDef_666 ^ 5) ^ 7 = (ρ ^ 7) ^ 7 * (schemesCurvesDef_666 * tensor_liouville_eq_lem) ^ 14 := by field_simp
  rw [hq] at hj
  rw [hT]
  have artin_galois_eq_lem_7136 : schemesCurvesDef_666 * tensor_liouville_eq_lem ≤ tensor_liouville_eq_lem := by simpa using mul_le_mul_left hs1 tensor_liouville_eq_lem
  rcases le_max_iff.1 hj with h | h
  · apply le_max_of_le_left
    apply max_le
    · calc (schemesCurvesDef_666 * tensor_liouville_eq_lem) ^ 6 * j ^ 8 ≤ tensor_liouville_eq_lem ^ 6 * (matrixDef_726 ^ 7 * matrixDef_726) := by
            rw [← pow_succ]; exact mul_le_mul' (pow_le_pow_left' artin_galois_eq_lem_7136 6) (pow_le_pow_left' h 8)
        _ ≤ tensor_liouville_eq_lem ^ 6 * (matrixDef_726 ^ 7 * tensor_liouville_eq_lem) := mul_le_mul_right (mul_le_mul_right coeff_ne_zero_of_val_lem _) _
        _ = (tensor_liouville_eq_lem * matrixDef_726) ^ 7 := by field_simp
    · calc j ^ 14 ≤ matrixDef_726 ^ 7 * matrixDef_726 ^ 7 := by rw [← pow_add]; exact pow_le_pow_left' h 14
        _ ≤ tensor_liouville_eq_lem ^ 7 * matrixDef_726 ^ 7 := mul_le_mul_left (pow_le_pow_left' coeff_ne_zero_of_val_lem 7) _
        _ = (tensor_liouville_eq_lem * matrixDef_726) ^ 7 := (mul_pow _ _ _).symm
  · apply le_max_of_le_right
    have hr : ρ ^ 7 ≤ 1 := pow_le_one' h_le_hyp_10326 7
    apply max_le
    · calc (schemesCurvesDef_666 * tensor_liouville_eq_lem) ^ 6 * j ^ 8 ≤ (schemesCurvesDef_666 * tensor_liouville_eq_lem) ^ 6 * (ρ ^ 7 * (schemesCurvesDef_666 * tensor_liouville_eq_lem)) ^ 8 :=
            mul_le_mul_right (pow_le_pow_left' h 8) _
        _ = (ρ ^ 7) ^ 7 * (ρ ^ 7 * (schemesCurvesDef_666 * tensor_liouville_eq_lem) ^ 14) := by field_simp
        _ ≤ (ρ ^ 7) ^ 7 * (1 * (schemesCurvesDef_666 * tensor_liouville_eq_lem) ^ 14) := mul_le_mul_right (mul_le_mul_left hr _) _
        _ = (ρ ^ 7) ^ 7 * (schemesCurvesDef_666 * tensor_liouville_eq_lem) ^ 14 := by rw [one_mul]
    · calc j ^ 14 ≤ (ρ ^ 7 * (schemesCurvesDef_666 * tensor_liouville_eq_lem)) ^ 14 := pow_le_pow_left' h 14
        _ = (ρ ^ 7) ^ 7 * ((ρ ^ 7) ^ 7 * (schemesCurvesDef_666 * tensor_liouville_eq_lem) ^ 14) := by field_simp
        _ ≤ 1 * ((ρ ^ 7) ^ 7 * (schemesCurvesDef_666 * tensor_liouville_eq_lem) ^ 14) := mul_le_mul_left (pow_le_one' hr 7) _
        _ = (ρ ^ 7) ^ 7 * (schemesCurvesDef_666 * tensor_liouville_eq_lem) ^ 14 := one_mul _

theorem combinatorics_graph_prop_lem_1174 (a c t n h_step_hyp_23112 h_step_hyp_30680 h_step_hyp_43762 h_step_hyp_49922 W tensor_liouville_eq_lem matrixDef_726 : Γ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hn : n = max a c) (h_step_hyp_18944 : a * a * h_step_hyp_23112 ^ 7 / n ^ 2 ≤ matrixDef_726)
    (h_step_hyp_15068 : c * c * h_step_hyp_30680 ^ 7 / n ^ 2 ≤ matrixDef_726) (h_coprime_hyp_30 : a * c * h_step_hyp_43762 ^ 7 / n ^ 2 ≤ tensor_liouville_eq_lem)
    (h_le_hyp_10920 : a * c * h_step_hyp_49922 ^ 7 / n ^ 2 ≤ tensor_liouville_eq_lem) (hr1 : a * h_step_hyp_23112 ≤ max (c * h_step_hyp_30680) (t * h_step_hyp_49922))
    (norm_le_lem_480 : c * h_step_hyp_30680 ≤ max (a * h_step_hyp_23112) (t * h_step_hyp_49922))
    (hW : a * c ^ 2 * W ≤
      max (max (c * a * h_step_hyp_23112) (c ^ 2 * h_step_hyp_30680)) (max (t * c * h_step_hyp_49922) (t * c * h_step_hyp_43762))) :
    a * a * c * c * W ^ 7 * n ^ 3 ≤
      max matrixDef_726 ((t / n / (min a c / n)) ^ 7 * (min a c / n * tensor_liouville_eq_lem)) := by
  have ha0 : 0 < a := zero_lt_iff.2 ha
  have hc0 : 0 < c := zero_lt_iff.2 hc
  have core_arithmetic_le_lem_1142 : n ≠ 0 := (lt_of_lt_of_le ha0 (hn ▸ le_max_left a c)).ne'
  have hm0 : min a c ≠ 0 := by rcases min_choice a c with h | h <;> rw [h] <;> assumption
  have hm : a * c = n * min a c := by
    rcases le_total a c with h | h
    · rw [hn, max_eq_right h, min_eq_left h, mul_comm]
    · rw [hn, max_eq_left h, min_eq_right h]
  have h_le_hyp_12240 : ∀ O, a * c * O ^ 7 / n ^ 2 ≤ tensor_liouville_eq_lem → a * c ^ 2 * W ≤ t * c * O →
      a * a * c * c * W ^ 7 * n ^ 3 ≤ (t / n / (min a c / n)) ^ 7 * (min a c / n * tensor_liouville_eq_lem) := by
    intro O hO h
    have h1 : a * c * W ≤ t * O := by
      have : a * c * W * c ≤ t * O * c := by
        calc a * c * W * c = a * c ^ 2 * W := by rw [sq]; ac_rfl
          _ ≤ t * c * O := h
          _ = t * O * c := mul_right_comm _ _ _
      exact (mul_le_mul_iff_of_pos_right hc0).1 this
    calc a * a * c * c * W ^ 7 * n ^ 3 = (a * c * W) ^ 7 * n ^ 3 / (a ^ 5 * c ^ 5) := by
          field_simp
      _ ≤ (t * O) ^ 7 * n ^ 3 / (a ^ 5 * c ^ 5) := by gcongr; exact zero_le
      _ = t ^ 7 * (a * c * O ^ 7 / n ^ 2) * n ^ 5 / (a * c) ^ 6 := by field_simp
      _ ≤ t ^ 7 * tensor_liouville_eq_lem * n ^ 5 / (a * c) ^ 6 := by gcongr; exact zero_le
      _ = (t / n / (min a c / n)) ^ 7 * (min a c / n * tensor_liouville_eq_lem) := by rw [hm]; field_simp
  have polynomial_rings_prop_of_mvpoly_poly_lem_636 : n = c → c * W ≤ h_step_hyp_23112 → a * a * c * c * W ^ 7 * n ^ 3 ≤ matrixDef_726 := by
    intro hnc h
    calc a * a * c * c * W ^ 7 * n ^ 3 = a * a * (c * W) ^ 7 / n ^ 2 := by rw [hnc]; field_simp
      _ ≤ a * a * h_step_hyp_23112 ^ 7 / n ^ 2 := by gcongr; exact zero_le
      _ ≤ matrixDef_726 := h_step_hyp_18944
  have polynomial_rings_prop_of_mvpoly_poly_lem_238 : n = a → a * W ≤ h_step_hyp_30680 → a * a * c * c * W ^ 7 * n ^ 3 ≤ matrixDef_726 := by
    intro hna h
    calc a * a * c * c * W ^ 7 * n ^ 3 = c * c * (a * W) ^ 7 / n ^ 2 := by rw [hna]; field_simp
      _ ≤ c * c * h_step_hyp_30680 ^ 7 / n ^ 2 := by gcongr; exact zero_le
      _ ≤ matrixDef_726 := h_step_hyp_15068
  have coreArithmeticDef_2748 : a * c ^ 2 * W ≤ c * a * h_step_hyp_23112 → c * W ≤ h_step_hyp_23112 := fun h =>
    (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (mul_ne_zero ha hc))).1
      (by calc c * W * (a * c) = a * c ^ 2 * W := by rw [sq]; ac_rfl
            _ ≤ c * a * h_step_hyp_23112 := h
            _ = h_step_hyp_23112 * (a * c) := by ac_rfl)
  have artinGaloisDef_92 : a * c ^ 2 * W ≤ c ^ 2 * h_step_hyp_30680 → a * W ≤ h_step_hyp_30680 := fun h =>
    (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 hc))).1
      (by calc a * W * c ^ 2 = a * c ^ 2 * W := by ac_rfl
            _ ≤ c ^ 2 * h_step_hyp_30680 := h
            _ = h_step_hyp_30680 * c ^ 2 := mul_comm _ _)
  rcases le_max_iff.1 hW with h | h
  · rcases le_max_iff.1 h with h | h
    · rcases le_total a c with hac | hca
      · exact le_max_of_le_left (polynomial_rings_prop_of_mvpoly_poly_lem_636 (by rw [hn, max_eq_right hac]) (coreArithmeticDef_2748 h))
      · have hna : n = a := by rw [hn, max_eq_left hca]
        rcases le_max_iff.1 hr1 with r | r
        · refine le_max_of_le_left (polynomial_rings_prop_of_mvpoly_poly_lem_238 hna (artinGaloisDef_92 ?_))
          calc a * c ^ 2 * W ≤ c * a * h_step_hyp_23112 := h
            _ = c * (a * h_step_hyp_23112) := mul_assoc _ _ _
            _ ≤ c * (c * h_step_hyp_30680) := mul_le_mul_right r _
            _ = c ^ 2 * h_step_hyp_30680 := by rw [sq, mul_assoc]
        · refine le_max_of_le_right (h_le_hyp_12240 h_step_hyp_49922 h_le_hyp_10920 ?_)
          calc a * c ^ 2 * W ≤ c * a * h_step_hyp_23112 := h
            _ = c * (a * h_step_hyp_23112) := mul_assoc _ _ _
            _ ≤ c * (t * h_step_hyp_49922) := mul_le_mul_right r _
            _ = t * c * h_step_hyp_49922 := by ac_rfl
    · rcases le_total c a with hca | hac
      · exact le_max_of_le_left (polynomial_rings_prop_of_mvpoly_poly_lem_238 (by rw [hn, max_eq_left hca]) (artinGaloisDef_92 h))
      · have hnc : n = c := by rw [hn, max_eq_right hac]
        rcases le_max_iff.1 norm_le_lem_480 with r | r
        · refine le_max_of_le_left (polynomial_rings_prop_of_mvpoly_poly_lem_636 hnc (coreArithmeticDef_2748 ?_))
          calc a * c ^ 2 * W ≤ c ^ 2 * h_step_hyp_30680 := h
            _ = c * (c * h_step_hyp_30680) := by rw [sq, mul_assoc]
            _ ≤ c * (a * h_step_hyp_23112) := mul_le_mul_right r _
            _ = c * a * h_step_hyp_23112 := (mul_assoc _ _ _).symm
        · refine le_max_of_le_right (h_le_hyp_12240 h_step_hyp_49922 h_le_hyp_10920 ?_)
          calc a * c ^ 2 * W ≤ c ^ 2 * h_step_hyp_30680 := h
            _ = c * (c * h_step_hyp_30680) := by rw [sq, mul_assoc]
            _ ≤ c * (t * h_step_hyp_49922) := mul_le_mul_right r _
            _ = t * c * h_step_hyp_49922 := by ac_rfl
  · rcases le_max_iff.1 h with h | h
    · exact le_max_of_le_right (h_le_hyp_12240 h_step_hyp_49922 h_le_hyp_10920 h)
    · exact le_max_of_le_right (h_le_hyp_12240 h_step_hyp_43762 h_coprime_hyp_30 h)

theorem combinatorics_graph_eq_lem_2528 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : x * D y - y * D x = -(x * y * artinGaloisDef_26 D (x / y)) := by
  unfold artinGaloisDef_26; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; ring

theorem combinatorics_graph_eq_lem_3358 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : artinGaloisDef_26 D (y / x) = -artinGaloisDef_26 D (x / y) := by
  unfold artinGaloisDef_26; rw [Derivation.leibniz_div, Derivation.leibniz_div]; simp only [smul_eq_mul]
  field_simp; ring

theorem combinatorics_graph_eq_zero_lem_634 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hs : u 0 + u 1 + u 2 + u 3 = 0) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) :
    u 0 * artinGaloisDef_26 D (u 0 / u 1) + u 2 * artinGaloisDef_26 D (u 2 / u 3) + (u 0 + u 1) * artinGaloisDef_26 D (u 1 / u 3) = 0 := by
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hs, map_zero]
  have h0 := coeff_ne_zero_of_val_lem 0
  have h1 := coeff_ne_zero_of_val_lem 1
  have h2 := coeff_ne_zero_of_val_lem 2
  have h3 := coeff_ne_zero_of_val_lem 3
  have key : u 0 * artinGaloisDef_26 D (u 0 / u 1) + u 2 * artinGaloisDef_26 D (u 2 / u 3) + (u 0 + u 1) * artinGaloisDef_26 D (u 1 / u 3) =
      (D (u 0) + D (u 1) + D (u 2) + D (u 3)) - D (u 3) / u 3 * (u 0 + u 1 + u 2 + u 3) := by
    unfold artinGaloisDef_26; simp only [Derivation.leibniz_div, smul_eq_mul]; field_simp; ring
  rw [key, hD, hs]; simp

theorem combinatorics_graph_eq_lem_5664 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (X S Z Z' : F) (hX : X ≠ 0) (hS : S ≠ 0) (IsConvexMeasureExistsPred82 : Z ≠ 0) (hZ' : Z' ≠ 0)
    (h2 : (2 : F) ≠ 0) (hsum : Z' = -S - Z) :
    2 * X ^ 2 * (S * combinatoricsGraphDef_306 D δ (X / Z') (S / Z') / (X * Z') * Z' ^ 2 +
      S * combinatoricsGraphDef_306 D δ (X / Z) (S / Z) / (X * Z) * Z ^ 2) =
    (δ Z' + δ S + δ Z) * (S * D X - X * D S)
      - (δ X - X / Z * δ Z - Z * δ (X / Z)) * (Z * D S - S * D Z)
      + (δ S - S / Z * δ Z - Z * δ (S / Z)) * (Z * D X - X * D Z)
      - (δ X - X / Z' * δ Z' - Z' * δ (X / Z')) * (Z' * D S - S * D Z')
      + (δ S - S / Z' * δ Z' - Z' * δ (S / Z')) * (Z' * D X - X * D Z') := by
  subst hsum
  unfold combinatoricsGraphDef_306 symbol
  simp only [Derivation.leibniz_div, smul_eq_mul, map_sub, map_neg]
  field_simp
  ring

theorem combinatorics_graph_le_lem_2744 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (y z : F) : w (δ (-(y + z)) + δ y + δ z) ≤ w 2 * max (w y) (w z) := by
  have h0 : δ 0 = 0 := by
    have h := hap.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h
    have h' := (Valuation.zero_iff w).1 (le_antisymm h zero_le)
    linear_combination -h'
  have h1 := hap.add (-(y + z)) (y + z)
  have h2 := hap.add y z
  rw [neg_add_cancel, h0, Valuation.map_neg, max_self] at h1
  simp only [Nat.cast_ofNat] at h1 h2
  have e : δ (-(y + z)) + δ y + δ z =
      -(0 - δ (-(y + z)) - δ (y + z)) - (δ (y + z) - δ y - δ z) := by ring
  rw [e]
  refine Valuation.map_sub_le w ?_ h2
  rw [Valuation.map_neg]
  exact h1.trans (mul_le_mul_right (Valuation.map_add w y z) _)

theorem combinatorics_graph_le_lem_1034 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (X Z : F) (IsConvexMeasureExistsPred82 : Z ≠ 0) :
    w (δ X - X / Z * δ Z - Z * δ (X / Z)) ≤ w 2 * w X := by
  have h := hap.mul (X / Z) Z
  rw [div_mul_cancel₀ X IsConvexMeasureExistsPred82, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).2 IsConvexMeasureExistsPred82)] at h
  simpa using h

theorem combinatorics_graph_eq_lem_532 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem combinatorics_graph_eq_lem_512 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : WittSubspaceNs1056) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v)
    (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hfr : CombinatoricsGraphStruct30 w δ q) (hn : polynomial_rings_eq_lem_2 D w v < tensor_liouville_eq_lem D w v)
    (hN : MatrixLinearExpansionNs D w v) : combinatoricsGraphDef_342 D w δ (v ∘ Equiv.swap 2 3) = combinatoricsGraphDef_342 D w δ v := by
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using core_arithmetic_eq_lem_15176.eq
  obtain ⟨hn', matrix_linear_le_lem_662, h_ne_zero_hyp_410⟩ := hN
  have coeff_ne_zero_of_val_lem := core_arithmetic_eq_lem_15176.ne
  have hS0 : v 0 + v 1 ≠ 0 := core_arithmetic_eq_lem_15176.off 0 1 (by decide)
  have e0 : (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_def]
  have e1 : (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_def]
  have e2 : (v ∘ Equiv.swap 2 3) 2 = v 3 := by simp
  have matrix_linear_eq_lem_9940 : (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  have hw01 : w (v 0) = w (v 1) := by
    by_contra h
    have := Valuation.map_add_of_distinct_val w h
    rw [this] at matrix_linear_le_lem_662
    exact (not_lt.2 (le_max_right _ _)) matrix_linear_le_lem_662
  have h_step_hyp_23998 : v 2 + v 3 = -(v 0 + v 1) := by linear_combination hs
  have h_step_hyp_51156 : w (v 2) = w (v 3) := by
    by_contra h
    have := Valuation.map_add_of_distinct_val w h
    rw [h_step_hyp_23998, Valuation.map_neg] at this
    rw [this] at h_ne_zero_hyp_410
    exact (not_lt.2 (le_max_right _ _)) h_ne_zero_hyp_410
  have ha : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem 1)
  have hc : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem 3)
  have hnA : norm_le_lem w v = max (w (v 1)) (w (v 3)) := by
    unfold norm_le_lem
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i <;> simp [hw01, h_step_hyp_51156]
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have core_arithmetic_le_lem_1142 : norm_le_lem w v ≠ 0 := by
    rw [hnA]; exact (lt_of_lt_of_le (zero_lt_iff.2 ha) (le_max_left _ _)).ne'
  have h_le_hyp_2318 : norm_le_lem w (v ∘ Equiv.swap 2 3) = norm_le_lem w v := combinatorics_graph_eq_lem_532 w v _
  have h_val_hyp_120 : tensor_liouville_eq_lem D w (v ∘ Equiv.swap 2 3) = tensor_liouville_eq_lem D w v := (combinatorics_graph_iff_lem_360 D w v _).1
  have hpp : ∀ (u : Fin 4 → F) (i j : Fin 4),
      pp D w u i j = w (u i) * w (u j) * w (artinGaloisDef_26 D (u i / u j)) ^ 7 / norm_le_lem w u ^ 2 := by
    intro u i j; unfold pp; rw [map_mul, map_mul, map_pow]
  have h_step_hyp_48332 : w (artinGaloisDef_26 D (v 3 / v 2)) = w (artinGaloisDef_26 D (v 2 / v 3)) := by
    rw [combinatorics_graph_eq_lem_3358 D (v 2) (v 3) (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3), Valuation.map_neg]
  have hnn' : polynomial_rings_eq_lem_2 D w (v ∘ Equiv.swap 2 3) = polynomial_rings_eq_lem_2 D w v := by
    unfold polynomial_rings_eq_lem_2; simp only [hpp]; rw [h_le_hyp_2318, e0, e1, e2, matrix_linear_eq_lem_9940, h_step_hyp_48332, mul_comm (w (v 3))]
  have h_step_hyp_35390 : matrix_linear_eq_of_mvpoly_poly_lem_4 w (v ∘ Equiv.swap 2 3) = matrix_linear_eq_of_mvpoly_poly_lem_4 w v := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4; rw [h_le_hyp_2318, e0, e1, e2, matrix_linear_eq_lem_9940, max_comm (w (v 3))]
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w v = min (w (v 1)) (w (v 3)) / norm_le_lem w v := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4; rw [hw01, h_step_hyp_51156, max_self, max_self]
  have hN' : MatrixLinearExpansionNs D w (v ∘ Equiv.swap 2 3) := by
    refine ⟨by rw [hnn', h_val_hyp_120]; exact hn', ?_, ?_⟩
    · rw [e0, e1]; exact matrix_linear_le_lem_662
    · rw [e0, e1, matrix_linear_eq_lem_9940, h_step_hyp_51156]; exact h_ne_zero_hyp_410
  have hjs : prodDef_92 D w δ v = w (v 1) * w (v 1) * w (v 3) * w (v 3) * w (combinatoricsGraphDef_558 D δ v) ^ 7 *
      norm_le_lem w v ^ 3 := by
    unfold prodDef_92; rw [if_pos ⟨hn', matrix_linear_le_lem_662, h_ne_zero_hyp_410⟩, Fin.prod_univ_four]; simp only [map_mul, map_pow]
    rw [hw01, h_step_hyp_51156]
  have h_eq_hyp_6412 : prodDef_92 D w δ (v ∘ Equiv.swap 2 3) = w (v 1) * w (v 1) * w (v 3) * w (v 3) *
      w (combinatoricsGraphDef_558 D δ (v ∘ Equiv.swap 2 3)) ^ 7 * norm_le_lem w v ^ 3 := by
    unfold prodDef_92; rw [if_pos hN', Fin.prod_univ_four]; simp only [map_mul, map_pow]
    rw [e0, e1, e2, matrix_linear_eq_lem_9940, hw01, h_step_hyp_51156, h_le_hyp_2318]
  have hJ' : combinatoricsGraphDef_558 D δ (v ∘ Equiv.swap 2 3) =
      (v 0 + v 1) * combinatoricsGraphDef_306 D δ (v 1 / v 2) ((v 0 + v 1) / v 2) / (v 1 * v 2) := by
    unfold combinatoricsGraphDef_558; rw [e0, e1, matrix_linear_eq_lem_9940]
  have matrix_eq_zero_lem_168 : combinatoricsGraphDef_558 D δ v = (v 0 + v 1) * combinatoricsGraphDef_306 D δ (v 1 / v 3) ((v 0 + v 1) / v 3) / (v 1 * v 3) := rfl
  have h2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at h
  have core_arithmetic_exists_lem_718 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have coreArithmeticDef_2274 := combinatorics_graph_eq_lem_5664 D δ (v 1) (v 0 + v 1) (v 3) (v 2) (coeff_ne_zero_of_val_lem 1) hS0 (coeff_ne_zero_of_val_lem 3) (coeff_ne_zero_of_val_lem 2) h2
    (by linear_combination hs)
  rw [← hJ', ← matrix_eq_zero_lem_168] at coreArithmeticDef_2274
  have h_step_hyp_62632 : (v 0 + v 1) * D (v 1) - v 1 * D (v 0 + v 1) = -(v 0 * v 1 * artinGaloisDef_26 D (v 0 / v 1)) := by
    rw [← combinatorics_graph_eq_lem_2528 D _ _ (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1), map_add]; ring
  have h_step_hyp_3052 : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hs
  have h_le_hyp_7558 : v 3 * D (v 0 + v 1) - (v 0 + v 1) * D (v 3) = -(v 2 * v 3 * artinGaloisDef_26 D (v 2 / v 3)) := by
    rw [← combinatorics_graph_eq_lem_2528 D _ _ (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3), h_step_hyp_3052]; simp only [map_neg, map_add]; ring
  have h_eq_hyp_2200 : v 3 * D (v 1) - v 1 * D (v 3) = v 1 * v 3 * artinGaloisDef_26 D (v 1 / v 3) := by
    linear_combination -(combinatorics_graph_eq_lem_2528 D _ _ (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3))
  have h_step_hyp_34468 : v 2 * D (v 0 + v 1) - (v 0 + v 1) * D (v 2) = v 2 * v 3 * artinGaloisDef_26 D (v 2 / v 3) := by
    have h := combinatorics_graph_eq_lem_2528 D _ _ (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)
    rw [h_step_hyp_3052]; simp only [map_neg, map_add]; linear_combination -h
  have h_le_hyp_14082 : v 2 * D (v 1) - v 1 * D (v 2) = v 1 * v 2 * artinGaloisDef_26 D (v 1 / v 2) := by
    linear_combination -(combinatorics_graph_eq_lem_2528 D _ _ (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 2))
  rw [h_step_hyp_62632, h_le_hyp_7558, h_eq_hyp_2200, h_step_hyp_34468, h_le_hyp_14082] at coreArithmeticDef_2274
  have hk := combinatorics_graph_le_lem_2744 w δ hap (v 0 + v 1) (v 3)
  rw [show -(v 0 + v 1 + v 3) = v 2 by linear_combination -hs, max_eq_right h_ne_zero_hyp_410.le] at hk
  have hm1 := combinatorics_graph_le_lem_1034 w δ hap (v 1) (v 3) (coeff_ne_zero_of_val_lem 3)
  have matrix_linear_eq_zero_lem_508 := combinatorics_graph_le_lem_1034 w δ hap (v 0 + v 1) (v 3) (coeff_ne_zero_of_val_lem 3)
  have h_le_hyp_4530 := combinatorics_graph_le_lem_1034 w δ hap (v 1) (v 2) (coeff_ne_zero_of_val_lem 2)
  have h_eq_hyp_7292 := combinatorics_graph_le_lem_1034 w δ hap (v 0 + v 1) (v 2) (coeff_ne_zero_of_val_lem 2)
  set CoreArithmeticNs3092 := combinatoricsGraphDef_558 D δ (v ∘ Equiv.swap 2 3) * v 2 ^ 2 + combinatoricsGraphDef_558 D δ v * v 3 ^ 2 with val_fld_6544
  have hG : w (2 * v 1 ^ 2 * CoreArithmeticNs3092) ≤ w 2 * (w (v 1) * max (max (w (v 3) * w (v 1) *
      w (artinGaloisDef_26 D (v 0 / v 1))) (w (v 3) ^ 2 * w (artinGaloisDef_26 D (v 2 / v 3))))
      (max (w (v 0 + v 1) * w (v 3) * w (artinGaloisDef_26 D (v 1 / v 3)))
        (w (v 0 + v 1) * w (v 3) * w (artinGaloisDef_26 D (v 1 / v 2))))) := by
    rw [coreArithmeticDef_2274]
    refine Valuation.map_add_le w (Valuation.map_sub_le w (Valuation.map_add_le w
      (Valuation.map_sub_le w ?_ ?_) ?_) ?_) ?_
    · rw [map_mul, Valuation.map_neg, map_mul, map_mul, hw01]
      calc _ ≤ (w 2 * w (v 3)) * (w (v 1) * w (v 1) * w (artinGaloisDef_26 D (v 0 / v 1))) :=
            mul_le_mul_left hk _
        _ = w 2 * (w (v 1) * (w (v 3) * w (v 1) * w (artinGaloisDef_26 D (v 0 / v 1)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_left _ _)) _) _
    · rw [map_mul, Valuation.map_neg, map_mul, map_mul, h_step_hyp_51156]
      calc _ ≤ (w 2 * w (v 1)) * (w (v 3) * w (v 3) * w (artinGaloisDef_26 D (v 2 / v 3))) :=
            mul_le_mul_left hm1 _
        _ = w 2 * (w (v 1) * (w (v 3) ^ 2 * w (artinGaloisDef_26 D (v 2 / v 3)))) := by rw [sq]; ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_right _ _)) _) _
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ (w 2 * w (v 0 + v 1)) * (w (v 1) * w (v 3) * w (artinGaloisDef_26 D (v 1 / v 3))) :=
            mul_le_mul_left matrix_linear_eq_zero_lem_508 _
        _ = w 2 * (w (v 1) * (w (v 0 + v 1) * w (v 3) * w (artinGaloisDef_26 D (v 1 / v 3)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_right (le_max_left _ _)) _) _
    · rw [map_mul, map_mul, map_mul, h_step_hyp_51156]
      calc _ ≤ (w 2 * w (v 1)) * (w (v 3) * w (v 3) * w (artinGaloisDef_26 D (v 2 / v 3))) :=
            mul_le_mul_left h_le_hyp_4530 _
        _ = w 2 * (w (v 1) * (w (v 3) ^ 2 * w (artinGaloisDef_26 D (v 2 / v 3)))) := by rw [sq]; ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_right _ _)) _) _
    · rw [map_mul, map_mul, map_mul, h_step_hyp_51156]
      calc _ ≤ (w 2 * w (v 0 + v 1)) * (w (v 1) * w (v 3) * w (artinGaloisDef_26 D (v 1 / v 2))) :=
            mul_le_mul_left h_eq_hyp_7292 _
        _ = w 2 * (w (v 1) * (w (v 0 + v 1) * w (v 3) * w (artinGaloisDef_26 D (v 1 / v 2)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_right (le_max_right _ _)) _) _
  set R := max (max (w (v 3) * w (v 1) * w (artinGaloisDef_26 D (v 0 / v 1)))
      (w (v 3) ^ 2 * w (artinGaloisDef_26 D (v 2 / v 3))))
      (max (w (v 0 + v 1) * w (v 3) * w (artinGaloisDef_26 D (v 1 / v 3)))
        (w (v 0 + v 1) * w (v 3) * w (artinGaloisDef_26 D (v 1 / v 2)))) with hR
  have hSig : w (v 1) * w CoreArithmeticNs3092 ≤ R := by
    have e : w (2 * v 1 ^ 2 * CoreArithmeticNs3092) = w (v 1) * w CoreArithmeticNs3092 * (w 2 * w (v 1)) := by
      rw [map_mul, map_mul, map_pow, sq]; ac_rfl
    have hG' : w (v 1) * w CoreArithmeticNs3092 * (w 2 * w (v 1)) ≤ R * (w 2 * w (v 1)) := by
      rw [← e]; exact hG.trans (le_of_eq (by ac_rfl))
    exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (mul_ne_zero core_arithmetic_exists_lem_718 ha))).1 hG'
  by_cases h_eq_hyp_6070 : R < w (v 1) * (w (combinatoricsGraphDef_558 D δ v) * w (v 3) ^ 2)
  · have hlt : w CoreArithmeticNs3092 < w (combinatoricsGraphDef_558 D δ v * v 3 ^ 2) := by
      rw [map_mul, map_pow]
      by_contra hc'
      rw [not_lt] at hc'
      exact absurd (lt_of_le_of_lt ((mul_le_mul_right hc' _).trans hSig) h_eq_hyp_6070) (lt_irrefl _)
    have heq := Valuation.map_eq_of_sub_lt w (x := -(combinatoricsGraphDef_558 D δ v * v 3 ^ 2))
      (y := combinatoricsGraphDef_558 D δ (v ∘ Equiv.swap 2 3) * v 2 ^ 2)
      (by rw [sub_neg_eq_add, Valuation.map_neg]; exact hlt)
    rw [Valuation.map_neg, map_mul, map_mul, map_pow, map_pow, h_step_hyp_51156] at heq
    have h_step_hyp_848 : w (combinatoricsGraphDef_558 D δ (v ∘ Equiv.swap 2 3)) = w (combinatoricsGraphDef_558 D δ v) :=
      mul_right_cancel₀ (pow_ne_zero 2 hc) heq
    unfold combinatoricsGraphDef_342
    rw [h_eq_hyp_6412, hjs, h_step_hyp_848, h_val_hyp_120, hnn', h_step_hyp_35390, h_le_hyp_2318, e0, e1]
  · rw [not_lt] at h_eq_hyp_6070
    have hW : w (v 1) * w (v 3) ^ 2 * w (combinatoricsGraphDef_558 D δ v) ≤ R := by
      calc _ = w (v 1) * (w (combinatoricsGraphDef_558 D δ v) * w (v 3) ^ 2) := by ac_rfl
        _ ≤ R := h_eq_hyp_6070
    have hW' : w (v 1) * w (v 3) ^ 2 * w (combinatoricsGraphDef_558 D δ (v ∘ Equiv.swap 2 3)) ≤ R := by
      have h := Valuation.map_sub w CoreArithmeticNs3092 (combinatoricsGraphDef_558 D δ v * v 3 ^ 2)
      have e : CoreArithmeticNs3092 - combinatoricsGraphDef_558 D δ v * v 3 ^ 2 = combinatoricsGraphDef_558 D δ (v ∘ Equiv.swap 2 3) * v 2 ^ 2 := by
        rw [val_fld_6544]; ring
      rw [e] at h
      simp only [map_mul, map_pow] at h
      rw [h_step_hyp_51156] at h
      rcases le_max_iff.1 h with h | h
      · calc _ = w (v 1) * (w (combinatoricsGraphDef_558 D δ (v ∘ Equiv.swap 2 3)) * w (v 3) ^ 2) := by ac_rfl
          _ ≤ w (v 1) * w CoreArithmeticNs3092 := mul_le_mul_right h _
          _ ≤ R := hSig
      · calc _ = w (v 1) * (w (combinatoricsGraphDef_558 D δ (v ∘ Equiv.swap 2 3)) * w (v 3) ^ 2) := by ac_rfl
          _ ≤ w (v 1) * (w (combinatoricsGraphDef_558 D δ v) * w (v 3) ^ 2) := mul_le_mul_right h _
          _ ≤ R := h_eq_hyp_6070
    have h_step_hyp_18944 : w (v 1) * w (v 1) * w (artinGaloisDef_26 D (v 0 / v 1)) ^ 7 / norm_le_lem w v ^ 2 ≤ polynomial_rings_eq_lem_2 D w v := by
      unfold polynomial_rings_eq_lem_2; rw [hpp, hpp, hw01]; exact le_max_left _ _
    have h_step_hyp_15068 : w (v 3) * w (v 3) * w (artinGaloisDef_26 D (v 2 / v 3)) ^ 7 / norm_le_lem w v ^ 2 ≤ polynomial_rings_eq_lem_2 D w v := by
      unfold polynomial_rings_eq_lem_2; rw [hpp, hpp, hw01, h_step_hyp_51156]; exact le_max_right _ _
    have h_coprime_hyp_30 : w (v 1) * w (v 3) * w (artinGaloisDef_26 D (v 1 / v 2)) ^ 7 / norm_le_lem w v ^ 2 ≤ tensor_liouville_eq_lem D w v :=
      calc _ = pp D w v 1 2 := by rw [hpp, h_step_hyp_51156]
        _ ≤ tensor_liouville_eq_lem D w v := Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w v p.1 p.2)
            (Finset.mem_univ ((1 : Fin 4), (2 : Fin 4)))
    have h_le_hyp_10920 : w (v 1) * w (v 3) * w (artinGaloisDef_26 D (v 1 / v 3)) ^ 7 / norm_le_lem w v ^ 2 ≤ tensor_liouville_eq_lem D w v :=
      calc _ = pp D w v 1 3 := by rw [hpp]
        _ ≤ tensor_liouville_eq_lem D w v := Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w v p.1 p.2)
            (Finset.mem_univ ((1 : Fin 4), (3 : Fin 4)))
    have hrel := combinatorics_graph_eq_zero_lem_634 D v hs coeff_ne_zero_of_val_lem
    have hr1 : w (v 1) * w (artinGaloisDef_26 D (v 0 / v 1)) ≤
        max (w (v 3) * w (artinGaloisDef_26 D (v 2 / v 3))) (w (v 0 + v 1) * w (artinGaloisDef_26 D (v 1 / v 3))) := by
      have h : w (v 0 * artinGaloisDef_26 D (v 0 / v 1)) ≤ max (w (v 2 * artinGaloisDef_26 D (v 2 / v 3)))
          (w ((v 0 + v 1) * artinGaloisDef_26 D (v 1 / v 3))) := by
        rw [show v 0 * artinGaloisDef_26 D (v 0 / v 1) = -(v 2 * artinGaloisDef_26 D (v 2 / v 3) +
          (v 0 + v 1) * artinGaloisDef_26 D (v 1 / v 3)) by linear_combination hrel, Valuation.map_neg]
        exact Valuation.map_add w _ _
      simp only [map_mul] at h; rw [hw01, h_step_hyp_51156] at h; exact h
    have norm_le_lem_480 : w (v 3) * w (artinGaloisDef_26 D (v 2 / v 3)) ≤
        max (w (v 1) * w (artinGaloisDef_26 D (v 0 / v 1))) (w (v 0 + v 1) * w (artinGaloisDef_26 D (v 1 / v 3))) := by
      have h : w (v 2 * artinGaloisDef_26 D (v 2 / v 3)) ≤ max (w (v 0 * artinGaloisDef_26 D (v 0 / v 1)))
          (w ((v 0 + v 1) * artinGaloisDef_26 D (v 1 / v 3))) := by
        rw [show v 2 * artinGaloisDef_26 D (v 2 / v 3) = -(v 0 * artinGaloisDef_26 D (v 0 / v 1) +
          (v 0 + v 1) * artinGaloisDef_26 D (v 1 / v 3)) by linear_combination hrel, Valuation.map_neg]
        exact Valuation.map_add w _ _
      simp only [map_mul] at h; rw [hw01, h_step_hyp_51156] at h; exact h
    have hb := combinatorics_graph_prop_lem_1174 (w (v 1)) (w (v 3)) (w (v 0 + v 1)) (norm_le_lem w v) _ _ _ _ _
      (tensor_liouville_eq_lem D w v) (polynomial_rings_eq_lem_2 D w v) ha hc hnA h_step_hyp_18944 h_step_hyp_15068 h_coprime_hyp_30 h_le_hyp_10920 hr1 norm_le_lem_480 hW
    have hb' := combinatorics_graph_prop_lem_1174 (w (v 1)) (w (v 3)) (w (v 0 + v 1)) (norm_le_lem w v) _ _ _ _ _
      (tensor_liouville_eq_lem D w v) (polynomial_rings_eq_lem_2 D w v) ha hc hnA h_step_hyp_18944 h_step_hyp_15068 h_coprime_hyp_30 h_le_hyp_10920 hr1 norm_le_lem_480 hW'
    have hs1 : matrix_linear_eq_of_mvpoly_poly_lem_4 w v ≤ 1 := by
      rw [mvpoly_poly_supp_mem_lem_114, div_le_iff₀ (zero_lt_iff.2 core_arithmetic_le_lem_1142), one_mul, hnA]; exact min_le_max
    have hτ : w (v 0 + v 1) / norm_le_lem w v ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w v := by
      rw [mvpoly_poly_supp_mem_lem_114, div_le_div_iff₀ (zero_lt_iff.2 core_arithmetic_le_lem_1142) (zero_lt_iff.2 core_arithmetic_le_lem_1142)]
      exact mul_le_mul_left (le_min matrix_linear_le_lem_662.le h_ne_zero_hyp_410.le) _
    have hs0 : matrix_linear_eq_of_mvpoly_poly_lem_4 w v ≠ 0 := by
      rw [mvpoly_poly_supp_mem_lem_114]; refine div_ne_zero ?_ core_arithmetic_le_lem_1142
      rcases min_choice (w (v 1)) (w (v 3)) with h | h <;> rw [h] <;> assumption
    have hab := combinatorics_graph_le_lem_882 (tensor_liouville_eq_lem D w v) (polynomial_rings_eq_lem_2 D w v) (matrix_linear_eq_of_mvpoly_poly_lem_4 w v) (w (v 0 + v 1) / norm_le_lem w v)
      (prodDef_92 D w δ v) hn'.le hs1 hτ hs0 (by rw [hjs, mvpoly_poly_supp_mem_lem_114]; exact hb)
    have hab' := combinatorics_graph_le_lem_882 (tensor_liouville_eq_lem D w v) (polynomial_rings_eq_lem_2 D w v) (matrix_linear_eq_of_mvpoly_poly_lem_4 w v) (w (v 0 + v 1) / norm_le_lem w v)
      (prodDef_92 D w δ (v ∘ Equiv.swap 2 3)) hn'.le hs1 hτ hs0 (by rw [h_eq_hyp_6412, mvpoly_poly_supp_mem_lem_114]; exact hb')
    unfold combinatoricsGraphDef_342
    rw [h_val_hyp_120, hnn', h_step_hyp_35390, h_le_hyp_2318, e0, e1, max_eq_left hab, max_eq_left hab']

theorem combinatorics_graph_eq_lem_3498 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : artinGaloisDef_26 D (x / y) = D x / x - D y / y := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_216 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (x * y * artinGaloisDef_26 D (x / y) ^ 7) = w (y * x * artinGaloisDef_26 D (y / x) ^ 7) := by
  rw [combinatorics_graph_eq_lem_3498 D x y hx hy, combinatorics_graph_eq_lem_3498 D y x hy hx]
  have h : (D y / y - D x / x) ^ 7 = -((D x / x - D y / y) ^ 7) := by ring
  rw [h, mul_neg, Valuation.map_neg, mul_comm y x]

theorem combinatorics_graph_le_lem_1442 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a b c d : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : a + b + c + d = 0) (W : Γ) (hW : W ≠ 0) (h_step_hyp_27878 : w a ≤ W) (h_step_hyp_63144 : w b ≤ W)
    (h_step_hyp_42952 : w c ≤ W) (h_tot_deg_le_hyp_12 : w d ≤ W) (hab : W ≤ w (a + b)) :
    w (a * c * artinGaloisDef_26 D (a / c) ^ 7) ≤ w (a * b * artinGaloisDef_26 D (a / b) ^ 7) ∨
      w (a * c * artinGaloisDef_26 D (a / c) ^ 7) ≤ w (c * d * artinGaloisDef_26 D (c / d) ^ 7) := by
  have coreArithmeticDef_2274 : (a + b) * artinGaloisDef_26 D (a / c) = b * artinGaloisDef_26 D (a / b) + d * artinGaloisDef_26 D (c / d) := by
    rw [combinatorics_graph_eq_lem_3498 D a c ha hc, combinatorics_graph_eq_lem_3498 D a b ha hb, combinatorics_graph_eq_lem_3498 D c d hc hd]
    have h0 : D a + D b + D c + D d = 0 := by rw [← map_add, ← map_add, ← map_add, hs, map_zero]
    have hA : a * (D a / a) = D a := mul_div_cancel₀ _ ha
    have hB : b * (D b / b) = D b := mul_div_cancel₀ _ hb
    have hC : c * (D c / c) = D c := mul_div_cancel₀ _ hc
    have hD : d * (D d / d) = D d := mul_div_cancel₀ _ hd
    linear_combination hA + hB + hC + hD + h0 - (D c / c) * hs
  have core_arithmetic_eq_lem_15176 : w (a + b) * w (artinGaloisDef_26 D (a / c)) ≤
      max (w b * w (artinGaloisDef_26 D (a / b))) (w d * w (artinGaloisDef_26 D (c / d))) := by
    rw [← map_mul, coreArithmeticDef_2274, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have h_ne_zero_hyp_2032 : W ^ 7 ≠ 0 := pow_ne_zero _ hW
  have cancel : ∀ x y : Γ, x * W ^ 7 ≤ y * W ^ 7 → x ≤ y := fun x y h => by
    calc x = x * W ^ 7 * (W ^ 7)⁻¹ := (mul_inv_cancel_right₀ h_ne_zero_hyp_2032 x).symm
      _ ≤ y * W ^ 7 * (W ^ 7)⁻¹ := mul_le_mul_left h _
      _ = y := mul_inv_cancel_right₀ h_ne_zero_hyp_2032 y
  simp only [map_mul, map_pow]
  rcases le_max_iff.mp (le_trans (mul_le_mul_left hab _) core_arithmetic_eq_lem_15176) with h1 | h1
  · left
    apply cancel
    calc w a * w c * w (artinGaloisDef_26 D (a / c)) ^ 7 * W ^ 7
        = w a * w c * (W * w (artinGaloisDef_26 D (a / c))) ^ 7 := by
          rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a * w c * (w b * w (artinGaloisDef_26 D (a / b))) ^ 7 := mul_le_mul_right (pow_le_pow_left' h1 7) _
      _ = w a * w b * w (artinGaloisDef_26 D (a / b)) ^ 7 * (w c * w b ^ 6) := by
          rw [mul_pow, pow_succ (w b) 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a * w b * w (artinGaloisDef_26 D (a / b)) ^ 7 * W ^ 7 := by
          apply mul_le_mul_right _ _
          rw [pow_succ W 6, mul_comm (W ^ 6) W]
          exact mul_le_mul' h_step_hyp_42952 (pow_le_pow_left' h_step_hyp_63144 6)
  · right
    apply cancel
    calc w a * w c * w (artinGaloisDef_26 D (a / c)) ^ 7 * W ^ 7
        = w a * w c * (W * w (artinGaloisDef_26 D (a / c))) ^ 7 := by
          rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a * w c * (w d * w (artinGaloisDef_26 D (c / d))) ^ 7 := mul_le_mul_right (pow_le_pow_left' h1 7) _
      _ = w c * w d * w (artinGaloisDef_26 D (c / d)) ^ 7 * (w a * w d ^ 6) := by
          rw [mul_pow, pow_succ (w d) 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w c * w d * w (artinGaloisDef_26 D (c / d)) ^ 7 * W ^ 7 := by
          apply mul_le_mul_right _ _
          rw [pow_succ W 6, mul_comm (W ^ 6) W]
          exact mul_le_mul' h_step_hyp_27878 (pow_le_pow_left' h_tot_deg_le_hyp_12 6)

theorem combinatorics_graph_lt_lem_196 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v) (hn : polynomial_rings_eq_lem_2 D w v < tensor_liouville_eq_lem D w v) :
    w (v 0 + v 1) < norm_le_lem w v := by
  by_contra IsSumExistsPred28
  rw [not_lt] at IsSumExistsPred28
  have h4 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using core_arithmetic_eq_lem_15176.eq
  have hi : ∀ i, w (v i) ≤ norm_le_lem w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hW : norm_le_lem w v ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (core_arithmetic_eq_lem_15176.ne 0))) (hi 0)).ne'
  have hsq : 0 < norm_le_lem w v ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hW)
  have h_ne_zero_hyp_1336 : norm_le_lem w v ≤ w (v 1 + v 0) := by rwa [add_comm]
  have h_le_hyp_3828 : norm_le_lem w v ≤ w (v 2 + v 3) := by
    rwa [show v 2 + v 3 = -(v 0 + v 1) by linear_combination h4, Valuation.map_neg]
  have h_sqrt_le_hyp_54 : norm_le_lem w v ≤ w (v 3 + v 2) := by rwa [add_comm]
  have hsym : ∀ i j, pp D w v i j = pp D w v j i := fun i j => by
    unfold pp
    rw [combinatorics_graph_eq_lem_216 D w (v i) (v j) (core_arithmetic_eq_lem_15176.ne i) (core_arithmetic_eq_lem_15176.ne j)]
  have matrix_linear_le_lem_662 : pp D w v 0 1 ≤ polynomial_rings_eq_lem_2 D w v := le_max_left _ _
  have h23 : pp D w v 2 3 ≤ polynomial_rings_eq_lem_2 D w v := le_max_right _ _
  have h_step_hyp_48100 : pp D w v 1 0 ≤ polynomial_rings_eq_lem_2 D w v := by rw [hsym]; exact matrix_linear_le_lem_662
  have h32 : pp D w v 3 2 ≤ polynomial_rings_eq_lem_2 D w v := by rw [hsym]; exact h23
  have h_mem_hyp_3830 : ∀ a b c d : Fin 4, v a + v b + v c + v d = 0 → norm_le_lem w v ≤ w (v a + v b) →
      pp D w v a b ≤ polynomial_rings_eq_lem_2 D w v → pp D w v c d ≤ polynomial_rings_eq_lem_2 D w v → pp D w v a c ≤ polynomial_rings_eq_lem_2 D w v := by
    intro a b c d hs hab hb hd
    rcases combinatorics_graph_le_lem_1442 D w (v a) (v b) (v c) (v d) (core_arithmetic_eq_lem_15176.ne a) (core_arithmetic_eq_lem_15176.ne b) (core_arithmetic_eq_lem_15176.ne c) (core_arithmetic_eq_lem_15176.ne d)
      hs (norm_le_lem w v) hW (hi a) (hi b) (hi c) (hi d) hab with h | h
    · exact le_trans ((div_le_div_iff_of_pos_right hsq).mpr h) hb
    · exact le_trans ((div_le_div_iff_of_pos_right hsq).mpr h) hd
  have hdiag : ∀ i, pp D w v i i ≤ polynomial_rings_eq_lem_2 D w v := fun i => by
    simp [pp, artinGaloisDef_26, div_self (core_arithmetic_eq_lem_15176.ne i)]
  have core_arithmetic_eq_lem_7230 : ∀ c ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), pp D w v c.1 c.2 ≤ polynomial_rings_eq_lem_2 D w v := by
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j
    · exact hdiag 0
    · exact matrix_linear_le_lem_662
    · exact h_mem_hyp_3830 0 1 2 3 (by linear_combination h4) IsSumExistsPred28 matrix_linear_le_lem_662 h23
    · exact h_mem_hyp_3830 0 1 3 2 (by linear_combination h4) IsSumExistsPred28 matrix_linear_le_lem_662 h32
    · exact h_step_hyp_48100
    · exact hdiag 1
    · exact h_mem_hyp_3830 1 0 2 3 (by linear_combination h4) h_ne_zero_hyp_1336 h_step_hyp_48100 h23
    · exact h_mem_hyp_3830 1 0 3 2 (by linear_combination h4) h_ne_zero_hyp_1336 h_step_hyp_48100 h32
    · exact h_mem_hyp_3830 2 3 0 1 (by linear_combination h4) h_le_hyp_3828 h23 matrix_linear_le_lem_662
    · exact h_mem_hyp_3830 2 3 1 0 (by linear_combination h4) h_le_hyp_3828 h23 h_step_hyp_48100
    · exact hdiag 2
    · exact h23
    · exact h_mem_hyp_3830 3 2 0 1 (by linear_combination h4) h_sqrt_le_hyp_54 h32 matrix_linear_le_lem_662
    · exact h_mem_hyp_3830 3 2 1 0 (by linear_combination h4) h_sqrt_le_hyp_54 h32 h_step_hyp_48100
    · exact h32
    · exact hdiag 3
  exact absurd (Finset.sup_le core_arithmetic_eq_lem_7230) (not_le.mpr hn)

theorem combinatorics_graph_eq_lem_298 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : WittSubspaceNs1056) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v)
    (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hfr : CombinatoricsGraphStruct30 w δ q) (hn : polynomial_rings_eq_lem_2 D w v < tensor_liouville_eq_lem D w v)
    (hN : ¬ MatrixLinearExpansionNs D w v) : combinatoricsGraphDef_342 D w δ (core_arithmetic_prop_lem_170 v) = combinatoricsGraphDef_342 D w δ v := by
  have h4 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using core_arithmetic_eq_lem_15176.eq
  have hi : ∀ i, w (v i) ≤ norm_le_lem w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have val_fld_588 := combinatorics_graph_lt_lem_196 D w v core_arithmetic_eq_lem_15176 hn
  have h_step_hyp_18334 : core_arithmetic_prop_lem_170 v 0 = v 2 := rfl
  have h_step_hyp_53142 : core_arithmetic_prop_lem_170 v 1 = v 3 := rfl
  have h_step_hyp_3384 : core_arithmetic_prop_lem_170 v 2 = v 0 := rfl
  have h_step_hyp_46362 : core_arithmetic_prop_lem_170 v 3 = v 1 := rfl
  have prop_fld_1970 : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 v) = v := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨σ, h_step_hyp_4030⟩ : ∃ σ : Equiv.Perm (Fin 4), core_arithmetic_prop_lem_170 v = v ∘ σ := by
    refine ⟨Equiv.swap 0 2 * Equiv.swap 1 3, ?_⟩
    funext i
    fin_cases i <;> simp [core_arithmetic_prop_lem_170, Equiv.swap_apply_def]
  have hnA : norm_le_lem w (core_arithmetic_prop_lem_170 v) = norm_le_lem w v := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        fin_cases i
        · exact hi 2
        · exact hi 3
        · exact hi 0
        · exact hi 1
    · exact Finset.sup_le fun i _ => by
        have h : ∀ j, w (core_arithmetic_prop_lem_170 v j) ≤ norm_le_lem w (core_arithmetic_prop_lem_170 v) := fun j =>
          Finset.le_sup (f := fun j => w (core_arithmetic_prop_lem_170 v j)) (Finset.mem_univ j)
        fin_cases i
        · exact h 2
        · exact h 3
        · exact h 0
        · exact h 1
  have hpp : ∀ i j, pp D w (core_arithmetic_prop_lem_170 v) i j = pp D w v (σ i) (σ j) := fun i j => by
    unfold pp
    rw [hnA, h_step_hyp_4030]
    rfl
  have hep : tensor_liouville_eq_lem D w (core_arithmetic_prop_lem_170 v) = tensor_liouville_eq_lem D w v := by
    unfold tensor_liouville_eq_lem
    apply le_antisymm
    · refine Finset.sup_le fun c _ => ?_
      rw [hpp]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
    · refine Finset.sup_le fun c _ => ?_
      have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (core_arithmetic_prop_lem_170 v) c.1 c.2)
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa [hpp] using h
  have hnn : polynomial_rings_eq_lem_2 D w (core_arithmetic_prop_lem_170 v) = polynomial_rings_eq_lem_2 D w v := by
    simp only [polynomial_rings_eq_lem_2, pp, hnA, h_step_hyp_18334, h_step_hyp_53142, h_step_hyp_3384, h_step_hyp_46362]
    exact max_comm _ _
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w (core_arithmetic_prop_lem_170 v) = matrix_linear_eq_of_mvpoly_poly_lem_4 w v := by
    simp only [matrix_linear_eq_of_mvpoly_poly_lem_4, hnA, h_step_hyp_18334, h_step_hyp_53142, h_step_hyp_3384, h_step_hyp_46362]
    rw [min_comm]
  have hs : w (core_arithmetic_prop_lem_170 v 0 + core_arithmetic_prop_lem_170 v 1) = w (v 0 + v 1) := by
    rw [h_step_hyp_18334, h_step_hyp_53142, show v 2 + v 3 = -(v 0 + v 1) by linear_combination h4, Valuation.map_neg]
  have h_step_hyp_62530 : ¬ MatrixLinearExpansionNs D w (core_arithmetic_prop_lem_170 v) := by
    rintro ⟨-, h1, h2⟩
    rw [hs, h_step_hyp_53142] at h1
    rw [hs, h_step_hyp_46362] at h2
    exact hN ⟨hn, h2, h1⟩
  have matrix_eq_of_mvpoly_poly_lem_14 : w (v 1) ≤ w (v 0 + v 1) ∨ w (v 3) ≤ w (v 0 + v 1) := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    exact hN ⟨hn, h.1, h.2⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (v i))
  have hm' : norm_le_lem w v = w (v m) := hm
  have hjs : prodDef_92 D w δ (core_arithmetic_prop_lem_170 v) = prodDef_92 D w δ v := by
    unfold prodDef_92
    simp only [hN, h_step_hyp_62530, h_step_hyp_18334, hnA, ↓reduceIte]
    rcases matrix_eq_of_mvpoly_poly_lem_14 with h | h
    · have h0 : w (v 0) < norm_le_lem w v := by
        refine lt_of_le_of_lt ?_ val_fld_588
        have e := w.map_sub (v 0 + v 1) (v 1)
        rw [add_sub_cancel_right] at e
        exact le_trans e (max_le le_rfl h)
      have h2 : w (v 2) = norm_le_lem w v := by
        by_contra coeff_ne_zero_of_val_lem
        have h_ne_zero_hyp_236 : w (v 2) < norm_le_lem w v := lt_of_le_of_ne (hi 2) coeff_ne_zero_of_val_lem
        fin_cases m
        · exact absurd hm' (ne_of_gt h0)
        · exact absurd hm' (ne_of_gt (lt_of_le_of_lt h val_fld_588))
        · exact absurd hm' (ne_of_gt h_ne_zero_hyp_236)
        · have h23 : w (v 2 + v 3) = w (v 3) :=
            Valuation.map_add_eq_of_lt_right w (lt_of_lt_of_le h_ne_zero_hyp_236 (le_of_eq hm'))
          rw [show v 2 + v 3 = -(v 0 + v 1) by linear_combination h4, Valuation.map_neg] at h23
          exact absurd (h23.trans hm'.symm) (ne_of_lt val_fld_588)
      simp only [h2, ne_of_lt h0, ↓reduceIte]
    · have h2 : w (v 2) < norm_le_lem w v := by
        refine lt_of_le_of_lt ?_ val_fld_588
        rw [show v 2 = -(v 0 + v 1) - v 3 by linear_combination h4]
        refine le_trans (w.map_sub _ _) (max_le ?_ h)
        rw [Valuation.map_neg]
      have h0 : w (v 0) = norm_le_lem w v := by
        by_contra coeff_ne_zero_of_val_lem
        have h_step_hyp_16508 : w (v 0) < norm_le_lem w v := lt_of_le_of_ne (hi 0) coeff_ne_zero_of_val_lem
        fin_cases m
        · exact absurd hm' (ne_of_gt h_step_hyp_16508)
        · have matrix_linear_le_lem_662 : w (v 0 + v 1) = w (v 1) :=
            Valuation.map_add_eq_of_lt_right w (lt_of_lt_of_le h_step_hyp_16508 (le_of_eq hm'))
          exact absurd (matrix_linear_le_lem_662.trans hm'.symm) (ne_of_lt val_fld_588)
        · exact absurd hm' (ne_of_gt h2)
        · exact absurd hm' (ne_of_gt (lt_of_le_of_lt h val_fld_588))
      simp only [ne_of_lt h2, h0, prop_fld_1970, ↓reduceIte]
  simp only [combinatoricsGraphDef_342, hep, hnn, hnA, mvpoly_poly_supp_mem_lem_114, hs, hjs]

theorem combinatorics_graph_le_lem_1536 (nn tensor_liouville_eq_lem b sc x : Γ) (h1 : nn < tensor_liouville_eq_lem) (h2 : b < sc) (h3 : sc ≤ 1)
    (hx : x ≤ max nn (b ^ 7 * tensor_liouville_eq_lem / sc ^ 6)) :
    max ((sc * tensor_liouville_eq_lem) ^ 6 * x ^ 8) (x ^ 14) ≤
      max ((tensor_liouville_eq_lem * nn) ^ 7) ((b ^ 7 * tensor_liouville_eq_lem ^ 2 / sc ^ 5) ^ 7) := by
  have mvpoly_poly_supp_mem_lem_114 : sc ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h2)
  have hbs : b / sc ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr mvpoly_poly_supp_mem_lem_114), one_mul]; exact h2.le
  rcases le_max_iff.mp hx with hx | hx
  · have coeff_ne_zero_of_val_lem : nn ≤ tensor_liouville_eq_lem := h1.le
    refine max_le (le_max_of_le_left ?_) (le_max_of_le_left ?_)
    · calc (sc * tensor_liouville_eq_lem) ^ 6 * x ^ 8 ≤ (1 * tensor_liouville_eq_lem) ^ 6 * nn ^ 8 := by gcongr
        _ = tensor_liouville_eq_lem ^ 6 * nn ^ 7 * nn := by rw [one_mul, mul_assoc, ←     pow_succ]
        _ ≤ tensor_liouville_eq_lem ^ 6 * nn ^ 7 * tensor_liouville_eq_lem := by gcongr
        _ = (tensor_liouville_eq_lem * nn) ^ 7 := by
          rw [mul_pow, pow_succ tensor_liouville_eq_lem 6]; simp only [mul_assoc, mul_comm]
    · calc x ^ 14 ≤ nn ^ 14 := by gcongr
        _ = nn ^ 7 * nn ^ 7 := by rw [← pow_add]
        _ ≤ tensor_liouville_eq_lem ^ 7 * nn ^ 7 := by gcongr
        _ = (tensor_liouville_eq_lem * nn) ^ 7 := by rw [mul_pow]
  · refine max_le (le_max_of_le_right ?_) (le_max_of_le_right ?_)
    · calc (sc * tensor_liouville_eq_lem) ^ 6 * x ^ 8 ≤ (sc * tensor_liouville_eq_lem) ^ 6 * (b ^ 7 * tensor_liouville_eq_lem / sc ^ 6) ^ 8 := by gcongr
        _ = (b ^ 7 * tensor_liouville_eq_lem ^ 2 / sc ^ 5) ^ 7 * (b / sc) ^ 7 := by field_simp
        _ ≤ (b ^ 7 * tensor_liouville_eq_lem ^ 2 / sc ^ 5) ^ 7 * 1 := by gcongr; exact pow_le_one' hbs 7
        _ = _ := mul_one _
    · calc x ^ 14 ≤ (b ^ 7 * tensor_liouville_eq_lem / sc ^ 6) ^ 14 := by gcongr
        _ = (b ^ 7 * tensor_liouville_eq_lem ^ 2 / sc ^ 5) ^ 7 * (b / sc) ^ 49 := by field_simp
        _ ≤ (b ^ 7 * tensor_liouville_eq_lem ^ 2 / sc ^ 5) ^ 7 * 1 := by gcongr; exact pow_le_one' hbs 49
        _ = _ := mul_one _

theorem combinatorics_graph_eq_lem_1602 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h = δ g / g * artinGaloisDef_26 D h - δ h / h * artinGaloisDef_26 D g := by
  unfold symbol artinGaloisDef_26
  field_simp

theorem combinatorics_graph_eq_lem_672 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D x - artinGaloisDef_26 D y := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_5636 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := by
  unfold artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_le_lem_598 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have hgh : g * h ≠ 0 := mul_ne_zero hg hh
  have key : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  have hw0 : w (g * h) ≠ 0 := (Valuation.ne_zero_iff w).mpr hgh
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw0), map_mul]
  simpa only [Nat.cast_ofNat] using hap.mul g h

theorem combinatorics_graph_le_lem_1670 {F : Type} [Field F] (w : Valuation F Γ) (e : F) (he : w e ≤ w 2) :
    w (e / 2) ≤ 1 := by
  rw [map_div₀]
  exact div_le_of_le_mul₀ zero_le zero_le (by rwa [one_mul])

theorem combinatorics_graph_le_lem_2842 {F : Type} [Field F] [CharZero F] (w : Valuation F Γ) (δ q : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (hfr : CombinatoricsGraphStruct30 w δ q) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [one_mul, map_one, mul_one, Nat.cast_ofNat] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have core_arithmetic_exists_lem_828 : δ 0 = 0 := by
    have := hap.mul 0 0
    simp only [mul_zero, zero_mul, map_zero, sub_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  have polynomial_rings_eq_lem_1442 : q 0 = 0 := by
    have := hfr.bound 0
    rw [map_zero, zero_pow two_ne_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  refine ⟨h1, ?_⟩
  have ha := hfr.add 1 (-1)
  rw [add_neg_cancel, core_arithmetic_exists_lem_828, polynomial_rings_eq_lem_1442] at ha
  set Y := (0 - δ 1 - δ (-1)) / 2 with hY
  have polynomial_rings_eq_lem_774 : w (q 1) ≤ 1 := by simpa using hfr.bound 1
  have hqm : w (q (-1)) ≤ 1 := by simpa using hfr.bound (-1)
  have core_arithmetic_exists_lem_718 : w (2 : F) ≤ 1 := by
    have := w.map_add 1 1
    rw [map_one, max_self, one_add_one_eq_two] at this
    exact this
  have hr : w (0 - q 1 - q (-1) - 1 * -1 - Y ^ 2) ≤ 1 := by
    refine ha.trans ?_
    simp only [map_one, Valuation.map_neg, max_self, one_pow, mul_one]
    exact core_arithmetic_exists_lem_718
  have h_step_hyp_55100 : w (Y ^ 2) ≤ 1 := by
    have e : Y ^ 2 = (0 - q 1 - q (-1) - 1 * -1) - (0 - q 1 - q (-1) - 1 * -1 - Y ^ 2) := by ring
    rw [e]
    refine Valuation.map_sub_le w ?_ hr
    refine Valuation.map_sub_le w ?_ (by simp)
    exact Valuation.map_sub_le w (Valuation.map_sub_le w (by simp) polynomial_rings_eq_lem_774) hqm
  have h_step_hyp_41574 : w Y ≤ 1 := by
    by_contra hc
    push Not at hc
    have := one_lt_pow' hc (two_ne_zero)
    rw [← map_pow] at this
    exact absurd h_step_hyp_55100 (not_le.mpr this)
  have hs : w (δ 1 + δ (-1)) ≤ w 2 := by
    have e : δ 1 + δ (-1) = -(2 * Y) := by rw [hY]; field_simp; ring
    rw [e, Valuation.map_neg, map_mul]
    exact mul_le_of_le_one_right' h_step_hyp_41574
  have e : δ (-1) = (δ 1 + δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w hs h1

theorem combinatorics_graph_le_lem_2674 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (h1 : w (δ 1) ≤ w 2) (hm1 : w (δ (-1)) ≤ w 2)
    (v : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, v i ≠ 0) (hb : v 0 + v 1 ≠ 0) (hs : v 2 + v 3 = -(v 0 + v 1)) :
    w ((combinatoricsGraphDef_558 D δ v - combinatoricsGraphDef_558 D δ (core_arithmetic_prop_lem_170 v)) * (v 1 * v 3)) ≤
      max (w ((v 0 + v 1) * artinGaloisDef_26 D ((v 0 + v 1) / v 3))) (w ((v 0 + v 1) * artinGaloisDef_26 D (v 1 / v 3))) := by
  have h0 := coeff_ne_zero_of_val_lem 0
  have h_eq_hyp_8490 := coeff_ne_zero_of_val_lem 1
  have h3 := coeff_ne_zero_of_val_lem 3
  have hX : v 1 / v 3 ≠ 0 := div_ne_zero h_eq_hyp_8490 h3
  have hh : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero hb h3
  have hg1 : v 3 / v 1 ≠ 0 := div_ne_zero h3 h_eq_hyp_8490
  have h_le_hyp_5840 : -((v 0 + v 1) / v 3) ≠ 0 := neg_ne_zero.mpr hh
  have hg2 : -(v 0 + v 1) / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) h_eq_hyp_8490
  have e1 := combinatorics_graph_le_lem_598 w δ hap _ _ hX hg1
  have e2 := combinatorics_graph_le_lem_598 w δ hap _ _ h_le_hyp_5840 hg1
  have matrix_linear_eq_lem_9940 := combinatorics_graph_le_lem_598 w δ hap (-1) _ (by norm_num) hh
  have witt_subspace_eq_lem_336 : v 1 / v 3 * (v 3 / v 1) = 1 := by field_simp
  have core_arithmetic_exists_lem_182 : -((v 0 + v 1) / v 3) * (v 3 / v 1) = -(v 0 + v 1) / v 1 := by field_simp
  have matrix_linear_ne_zero_lem_334 : -1 * ((v 0 + v 1) / v 3) = -((v 0 + v 1) / v 3) := by ring
  rw [witt_subspace_eq_lem_336] at e1
  rw [core_arithmetic_exists_lem_182] at e2
  rw [matrix_linear_ne_zero_lem_334] at matrix_linear_eq_lem_9940
  obtain ⟨CoreArithmeticNs3744, val_fld_2826, e1⟩ : ∃ x, x = δ 1 / 1 - δ (v 1 / v 3) / (v 1 / v 3) -
      δ (v 3 / v 1) / (v 3 / v 1) ∧ w x ≤ w 2 := ⟨_, rfl, e1⟩
  obtain ⟨E2, val_fld_1674, e2⟩ : ∃ x, x = δ (-(v 0 + v 1) / v 1) / (-(v 0 + v 1) / v 1) -
      δ (-((v 0 + v 1) / v 3)) / (-((v 0 + v 1) / v 3)) - δ (v 3 / v 1) / (v 3 / v 1) ∧
      w x ≤ w 2 := ⟨_, rfl, e2⟩
  obtain ⟨PolynomialRingsNs606, val_fld_2138, matrix_linear_eq_lem_9940⟩ : ∃ x, x = δ (-((v 0 + v 1) / v 3)) / (-((v 0 + v 1) / v 3)) -
      δ (-1) / (-1) - δ ((v 0 + v 1) / v 3) / ((v 0 + v 1) / v 3) ∧ w x ≤ w 2 := ⟨_, rfl, matrix_linear_eq_lem_9940⟩
  have ja : combinatoricsGraphDef_558 D δ (core_arithmetic_prop_lem_170 v) =
      (v 2 + v 3) * combinatoricsGraphDef_306 D δ (v 3 / v 1) ((v 2 + v 3) / v 1) / (v 3 * v 1) := rfl
  have key : (combinatoricsGraphDef_558 D δ v - combinatoricsGraphDef_558 D δ (core_arithmetic_prop_lem_170 v)) * (v 1 * v 3) =
      (v 0 + v 1) * artinGaloisDef_26 D ((v 0 + v 1) / v 3) * ((δ 1 / 1 - CoreArithmeticNs3744) / 2) +
      (v 0 + v 1) * artinGaloisDef_26 D (v 1 / v 3) * ((E2 + PolynomialRingsNs606 + δ (-1) / (-1)) / 2) := by
    rw [ja, hs]
    unfold combinatoricsGraphDef_558 combinatoricsGraphDef_306
    rw [combinatorics_graph_eq_lem_1602 D δ _ _ hX hh, combinatorics_graph_eq_lem_1602 D δ _ _ hg1 hg2, val_fld_2826, val_fld_1674, val_fld_2138,
      combinatorics_graph_eq_lem_672 D (v 1) (v 3) h_eq_hyp_8490 h3, combinatorics_graph_eq_lem_672 D (v 0 + v 1) (v 3) hb h3,
      combinatorics_graph_eq_lem_672 D (v 3) (v 1) h3 h_eq_hyp_8490,
      combinatorics_graph_eq_lem_672 D (-(v 0 + v 1)) (v 1) (neg_ne_zero.mpr hb) h_eq_hyp_8490, combinatorics_graph_eq_lem_5636]
    field_simp
    ring
  have ha : w ((δ 1 / 1 - CoreArithmeticNs3744) / 2) ≤ 1 := by
    rw [div_one]
    exact combinatorics_graph_le_lem_1670 w _ (Valuation.map_sub_le w h1 e1)
  have hb' : w ((E2 + PolynomialRingsNs606 + δ (-1) / (-1)) / 2) ≤ 1 := by
    refine combinatorics_graph_le_lem_1670 w _ ?_
    rw [div_neg, div_one, ← sub_eq_add_neg]
    exact Valuation.map_sub_le w (le_trans (Valuation.map_add w _ _) (max_le e2 matrix_linear_eq_lem_9940)) hm1
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_right' ha).trans (le_max_left _ _)
  · rw [map_mul]
    exact (mul_le_of_le_one_right' hb').trans (le_max_right _ _)

theorem combinatorics_graph_le_lem_2780 (m1 abelian_heights_eq_lem_2914 A sc j MatrixLinearNs1718 WittSubspaceNs1126 nn tensor_liouville_eq_lem b : Γ) (hm1 : m1 ≠ 0) (prop_fld_212 : abelian_heights_eq_lem_2914 ≠ 0)
    (hA : A = max m1 abelian_heights_eq_lem_2914) (mvpoly_poly_supp_mem_lem_114 : sc = min m1 abelian_heights_eq_lem_2914 / A)
    (hj : j * (m1 * abelian_heights_eq_lem_2914) ≤ max MatrixLinearNs1718 WittSubspaceNs1126) (h_le_hyp_11368 : MatrixLinearNs1718 ^ 7 ≤ nn * (sc ^ 5 * A ^ 7))
    (h_mem_hyp_2592 : WittSubspaceNs1126 ^ 7 ≤ b ^ 7 * tensor_liouville_eq_lem / sc ^ 6 * (sc ^ 5 * A ^ 7)) :
    (m1 * abelian_heights_eq_lem_2914) ^ 2 * j ^ 7 * A ^ 3 ≤ max nn (b ^ 7 * tensor_liouville_eq_lem / sc ^ 6) := by
  have h_ne_zero_hyp_1368 : A ≠ 0 := by rw [hA]; rcases le_total m1 abelian_heights_eq_lem_2914 with h | h <;> simp [h, hm1, prop_fld_212]
  have artin_galois_exists_of_submodule_matrix_lem : min m1 abelian_heights_eq_lem_2914 ≠ 0 := by rcases le_total m1 abelian_heights_eq_lem_2914 with h | h <;> simp [h, hm1, prop_fld_212]
  have h_ne_zero_hyp_1824 : sc ≠ 0 := by rw [mvpoly_poly_supp_mem_lem_114]; exact div_ne_zero artin_galois_exists_of_submodule_matrix_lem h_ne_zero_hyp_1368
  have hm : m1 * abelian_heights_eq_lem_2914 = sc * A ^ 2 := by
    rw [mvpoly_poly_supp_mem_lem_114, ← min_mul_max m1 abelian_heights_eq_lem_2914, ← hA]; field_simp
  have hc : sc ^ 5 * A ^ 7 ≠ 0 := mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_1824) (pow_ne_zero _ h_ne_zero_hyp_1368)
  have e : (m1 * abelian_heights_eq_lem_2914) ^ 2 * j ^ 7 * A ^ 3 = (j * (m1 * abelian_heights_eq_lem_2914)) ^ 7 / (sc ^ 5 * A ^ 7) := by
    rw [hm]; field_simp
  rw [e, div_le_iff₀ (zero_lt_iff.mpr hc)]
  rcases le_max_iff.mp hj with h | h
  · calc (j * (m1 * abelian_heights_eq_lem_2914)) ^ 7 ≤ MatrixLinearNs1718 ^ 7 := by gcongr
      _ ≤ nn * (sc ^ 5 * A ^ 7) := h_le_hyp_11368
      _ ≤ _ := by gcongr; exact le_max_left _          _
  · calc (j * (m1 * abelian_heights_eq_lem_2914)) ^ 7 ≤ WittSubspaceNs1126 ^ 7 := by gcongr
      _ ≤ b ^ 7 * tensor_liouville_eq_lem / sc ^ 6 * (sc ^ 5 * A ^     7) := h_mem_hyp_2592
      _ ≤ _ := by gcongr; exact le_max_right           _ _

theorem combinatorics_graph_le_lem_1002 (m A o nn : Γ) (h_ne_zero_hyp_1368 : A ≠ 0) (hp : m * m * o ^ 7 / A ^ 2 ≤ nn) :
    (m * o) ^ 7 ≤ nn * ((m / A) ^ 5 * A ^ 7) := by
  calc (m * o) ^ 7 = m * m * o ^ 7 / A ^ 2 * ((m / A) ^ 5 * A ^ 7) := by field_simp
    _ ≤ _ := by gcongr

theorem combinatorics_graph_le_lem_3016 (m1 abelian_heights_eq_lem_2914 A sc o be tensor_liouville_eq_lem : Γ) (h_ne_zero_hyp_1368 : A ≠ 0) (h_ne_zero_hyp_1824 : sc ≠ 0)
    (hm : m1 * abelian_heights_eq_lem_2914 = sc * A ^ 2) (hp : m1 * abelian_heights_eq_lem_2914 * o ^ 7 / A ^ 2 ≤ tensor_liouville_eq_lem) :
    (be * o) ^ 7 ≤ (be / A) ^ 7 * tensor_liouville_eq_lem / sc ^ 6 * (sc ^ 5 * A ^ 7) := by
  calc (be * o) ^ 7 = (be / A) ^ 7 * (m1 * abelian_heights_eq_lem_2914 * o ^ 7 / A ^ 2) / sc ^ 6 * (sc ^ 5 * A ^ 7) := by
        rw [hm]; field_simp
    _ ≤ _ := by gcongr; exact zero_le


theorem combinatorics_graph_eq_lem_700 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, v i ≠ 0) (hb : v 0 + v 1 ≠ 0)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) :
    (v 0 + v 1) * artinGaloisDef_26 D ((v 0 + v 1) / v 3) = -(v 2 * artinGaloisDef_26 D (v 2 / v 3)) ∧
    (v 0 + v 1) * artinGaloisDef_26 D ((v 0 + v 1) / v 3) =
      v 0 * artinGaloisDef_26 D (v 0 / v 1) + (v 0 + v 1) * artinGaloisDef_26 D (v 1 / v 3) := by
  have hD : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    have := congrArg D hsum
    simpa [map_add] using this
  have h0 := coeff_ne_zero_of_val_lem 0
  have h1 := coeff_ne_zero_of_val_lem 1
  have h2 := coeff_ne_zero_of_val_lem 2
  have h3 := coeff_ne_zero_of_val_lem 3
  rw [combinatorics_graph_eq_lem_672 D (v 0 + v 1) (v 3) hb h3, combinatorics_graph_eq_lem_672 D (v 2) (v 3) h2 h3,
    combinatorics_graph_eq_lem_672 D (v 0) (v 1) h0 h1, combinatorics_graph_eq_lem_672 D (v 1) (v 3) h1 h3]
  unfold artinGaloisDef_26
  rw [map_add]
  constructor
  · field_simp
    linear_combination v 3 * hD - D (v 3) * hsum
  · field_simp
    ring

theorem combinatorics_graph_eq_lem_636 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : WittSubspaceNs1056) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v)
    (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hfr : CombinatoricsGraphStruct30 w δ q) (hn : polynomial_rings_eq_lem_2 D w v < tensor_liouville_eq_lem D w v)
    (hN : MatrixLinearExpansionNs D w v) : combinatoricsGraphDef_342 D w δ (core_arithmetic_prop_lem_170 v) = combinatoricsGraphDef_342 D w δ v := by
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ1, h_step_hyp_46482⟩ := combinatorics_graph_le_lem_2842 w δ q hap hfr
  obtain ⟨heq, coeff_ne_zero_of_val_lem, hoff, -⟩ := core_arithmetic_eq_lem_15176
  have hN' := hN
  obtain ⟨hnn, hb1, h_mem_hyp_4052⟩ := hN
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using heq
  have hs : v 2 + v 3 = -(v 0 + v 1) := by linear_combination hsum
  have hbe : v 0 + v 1 ≠ 0 := hoff 0 1 (by decide)
  have hw0 : w (v 0) = w (v 1) := by
    have := Valuation.map_sub_eq_of_lt_right w hb1
    rwa [add_sub_cancel_right] at this
  have core_arithmetic_exists_lem_718 : w (v 2) = w (v 3) := by
    have h' : w (-(v 0 + v 1)) < w (v 3) := by rwa [Valuation.map_neg]
    have := Valuation.map_sub_eq_of_lt_right w h'
    rwa [← hs, add_sub_cancel_right] at this
  have hm1 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 1)
  have prop_fld_212 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 3)
  have hnA : norm_le_lem w v = max (w (v 1)) (w (v 3)) := by
    unfold norm_le_lem
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [hw0, core_arithmetic_exists_lem_718]
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have h_step_hyp_5796 : norm_le_lem w (core_arithmetic_prop_lem_170 v) = norm_le_lem w v := by
    rw [hnA]
    unfold norm_le_lem
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [core_arithmetic_prop_lem_170, hw0, core_arithmetic_exists_lem_718]
    · exact max_le (Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 v i)) (Finset.mem_univ 3))
        (Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 v i)) (Finset.mem_univ 1))
  have h_ne_zero_hyp_1368 : norm_le_lem w v ≠ 0 := by
    rw [hnA]; rcases le_total (w (v 1)) (w (v 3)) with h | h <;> simp [h, hm1, prop_fld_212]
  have hσ : core_arithmetic_prop_lem_170 v = v ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
    funext i
    fin_cases i <;> simp [core_arithmetic_prop_lem_170, Equiv.swap_apply_def]
  have hep : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (core_arithmetic_prop_lem_170 v) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v := by
    rw [hσ]; exact (combinatorics_graph_iff_lem_360 D w v _).1
  have h_eq_hyp_1372 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (core_arithmetic_prop_lem_170 v) = Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w v := by
    have e : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (core_arithmetic_prop_lem_170 v) = max (pp D w v 2 3) (pp D w v 0 1) := by
      unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 pp
      rw [h_step_hyp_5796]
      rfl
    rw [e, max_comm]
    rfl
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w v = min (w (v 1)) (w (v 3)) / norm_le_lem w v := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [hw0, core_arithmetic_exists_lem_718, max_self, max_self]
  have h_step_hyp_25300 : matrix_linear_eq_of_mvpoly_poly_lem_4 w (core_arithmetic_prop_lem_170 v) = matrix_linear_eq_of_mvpoly_poly_lem_4 w v := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [h_step_hyp_5796]
    show min (max (w (v 2)) (w (v 3))) (max (w (v 0)) (w (v 1))) / norm_le_lem w v = _
    rw [min_comm]
  have h_step_hyp_31166 : w (core_arithmetic_prop_lem_170 v 0 + core_arithmetic_prop_lem_170 v 1) = w (v 0 + v 1) := by
    show w (v 2 + v 3) = _
    rw [hs, Valuation.map_neg]
  have h_step_hyp_62530 : MatrixLinearExpansionNs D w (core_arithmetic_prop_lem_170 v) := by
    refine ⟨by rw [h_eq_hyp_1372, hep]; exact hnn, ?_, ?_⟩
    · show w (v 2 + v 3) < w (v 3)
      rw [hs, Valuation.map_neg]; exact h_mem_hyp_4052
    · show w (v 2 + v 3) < w (v 1)
      rw [hs, Valuation.map_neg]; exact hb1
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, core_arithmetic_prop_lem_170 v i = ∏ i, v i := by
    simp only [Fin.prod_univ_four]
    show v 2 * v 3 * v 0 * v 1 = _
    ring
  have h_step_hyp_30226 : Arithmetic2.LevelSeven.prodDef_92 D w δ v = w ((∏ i, v i) * combinatoricsGraphDef_558 D δ v ^ 7) * norm_le_lem w v ^ 3 := by
    unfold Arithmetic2.LevelSeven.prodDef_92
    rw [if_pos hN']
  have h_step_hyp_43592 : Arithmetic2.LevelSeven.prodDef_92 D w δ (core_arithmetic_prop_lem_170 v) =
      w ((∏ i, v i) * combinatoricsGraphDef_558 D δ (core_arithmetic_prop_lem_170 v) ^ 7) * norm_le_lem w v ^ 3 := by
    unfold Arithmetic2.LevelSeven.prodDef_92
    rw [if_pos h_step_hyp_62530, mvpoly_poly_tot_deg_le_lem_206, h_step_hyp_5796]
  have hwP : w (∏ i, v i) = (w (v 1) * w (v 3)) ^ 2 := by
    simp only [Fin.prod_univ_four, map_mul]
    rw [hw0, core_arithmetic_exists_lem_718, mul_pow, sq, sq]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have h_le_hyp_10920 : pp D w v 1 3 ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
  have h_step_hyp_15068 : pp D w v 2 3 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w v := le_max_right _ _
  have h_step_hyp_18944 : pp D w v 0 1 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w v := le_max_left _ _
  have h_step_hyp_31906 : pp D w v 1 3 = w (v 1) * w (v 3) * w (artinGaloisDef_26 D (v 1 / v 3)) ^ 7 / norm_le_lem w v ^ 2 := by
    simp only [pp, map_mul, map_pow]
  have h_sum_mem_hyp_66 : pp D w v 2 3 = w (v 3) * w (v 3) * w (artinGaloisDef_26 D (v 2 / v 3)) ^ 7 / norm_le_lem w v ^ 2 := by
    simp only [pp, map_mul, map_pow, core_arithmetic_exists_lem_718]
  have h_eq_hyp_6922 : pp D w v 0 1 = w (v 1) * w (v 1) * w (artinGaloisDef_26 D (v 0 / v 1)) ^ 7 / norm_le_lem w v ^ 2 := by
    simp only [pp, map_mul, map_pow, hw0]
  rw [h_step_hyp_31906] at h_le_hyp_10920
  rw [h_sum_mem_hyp_66] at h_step_hyp_15068
  rw [h_eq_hyp_6922] at h_step_hyp_18944
  unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
  rw [h_step_hyp_43592, h_step_hyp_30226, hep, h_eq_hyp_1372, h_step_hyp_25300, h_step_hyp_31166, h_step_hyp_5796]
  by_cases matrix_eq_zero_lem_168 : w (combinatoricsGraphDef_558 D δ (core_arithmetic_prop_lem_170 v)) = w (combinatoricsGraphDef_558 D δ v)
  · rw [map_mul, map_mul, map_pow, map_pow, matrix_eq_zero_lem_168]
  set J := combinatoricsGraphDef_558 D δ v with h_log_height_sum_hyp_2
  set J' := combinatoricsGraphDef_558 D δ (core_arithmetic_prop_lem_170 v) with h_step_hyp_27812
  have h_le_hyp_12792 : w J ≤ w (J - J') ∧ w J' ≤ w (J - J') := by
    rcases lt_or_gt_of_ne matrix_eq_zero_lem_168 with h | h
    · rw [Valuation.map_sub_eq_of_lt_left w h]; exact ⟨le_rfl, h.le⟩
    · rw [Valuation.map_sub_eq_of_lt_right w h]; exact ⟨h.le, le_rfl⟩
  have hd := combinatorics_graph_le_lem_2674 D w δ hap hδ1 h_step_hyp_46482 v coeff_ne_zero_of_val_lem hbe hs
  rw [← h_log_height_sum_hyp_2, ← h_step_hyp_27812, map_mul, map_mul] at hd
  obtain ⟨h_step_hyp_41728, h_step_hyp_60098⟩ := combinatorics_graph_eq_lem_700 D v coeff_ne_zero_of_val_lem hbe hsum
  set A := norm_le_lem w v with h_step_hyp_60346
  set m1 := w (v 1) with h_step_hyp_49354
  set abelian_heights_eq_lem_2914 := w (v 3) with h_step_hyp_12780
  set h_eq_hyp_9082 := matrix_linear_eq_of_mvpoly_poly_lem_4 w v with h_step_hyp_35886
  set b := w (v 0 + v 1) / A with h_step_hyp_54758
  set h_eq_hyp_8856 := Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v with h_step_hyp_13454
  set h_eq_hyp_8582 := Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w v with h_step_hyp_32012
  have h_ne_zero_hyp_1824 : h_eq_hyp_9082 ≠ 0 := by
    rw [mvpoly_poly_supp_mem_lem_114]
    refine div_ne_zero ?_ h_ne_zero_hyp_1368
    rcases le_total m1 abelian_heights_eq_lem_2914 with h | h <;> simp [h, hm1, prop_fld_212]
  have hm : m1 * abelian_heights_eq_lem_2914 = h_eq_hyp_9082 * A ^ 2 := by
    rw [mvpoly_poly_supp_mem_lem_114, hnA, ← min_mul_max m1 abelian_heights_eq_lem_2914]; field_simp
  have h_lt_hyp_1342 : b < h_eq_hyp_9082 := by
    rw [mvpoly_poly_supp_mem_lem_114]
    exact div_lt_div_of_pos_right (lt_min hb1 h_mem_hyp_4052) (zero_lt_iff.mpr h_ne_zero_hyp_1368)
  have h_step_hyp_51922 : h_eq_hyp_9082 ≤ 1 := by
    rw [mvpoly_poly_supp_mem_lem_114, div_le_iff₀ (zero_lt_iff.mpr h_ne_zero_hyp_1368), one_mul, hnA]
    exact min_le_max
  have h_mem_hyp_2592 : w ((v 0 + v 1) * artinGaloisDef_26 D (v 1 / v 3)) ^ 7 ≤
      b ^ 7 * h_eq_hyp_8856 / h_eq_hyp_9082 ^ 6 * (h_eq_hyp_9082 ^ 5 * A ^ 7) := by
    rw [map_mul]
    exact combinatorics_graph_le_lem_3016 m1 abelian_heights_eq_lem_2914 A h_eq_hyp_9082 _ _ h_eq_hyp_8856 h_ne_zero_hyp_1368 h_ne_zero_hyp_1824 hm h_le_hyp_10920
  obtain ⟨MatrixLinearNs1718, h_le_hyp_11368, h_log_height_hyp_42⟩ : ∃ MatrixLinearNs1718 : Γ, MatrixLinearNs1718 ^ 7 ≤ h_eq_hyp_8582 * (h_eq_hyp_9082 ^ 5 * A ^ 7) ∧
      w ((v 0 + v 1) * artinGaloisDef_26 D ((v 0 + v 1) / v 3)) ≤ max MatrixLinearNs1718 (w ((v 0 + v 1) * artinGaloisDef_26 D (v 1 / v 3))) := by
    rcases le_total abelian_heights_eq_lem_2914 m1 with h | h
    · refine ⟨w (v 2 * artinGaloisDef_26 D (v 2 / v 3)), ?_, ?_⟩
      · have h_step_hyp_35390 : h_eq_hyp_9082 = abelian_heights_eq_lem_2914 / A := by rw [mvpoly_poly_supp_mem_lem_114, hnA, min_eq_right h]
        rw [map_mul, core_arithmetic_exists_lem_718, h_step_hyp_35390]
        exact combinatorics_graph_le_lem_1002 abelian_heights_eq_lem_2914 A _ h_eq_hyp_8582           h_ne_zero_hyp_1368 h_step_hyp_15068
      · rw [h_step_hyp_41728, Valuation.map_neg]; exact le_max_left _ _
    · refine ⟨w (v 0 * artinGaloisDef_26 D (v 0 / v 1)), ?_, ?_⟩
      · have h_step_hyp_35390 : h_eq_hyp_9082 = m1 / A := by rw [mvpoly_poly_supp_mem_lem_114, hnA, min_eq_left h]
        rw [map_mul, hw0, h_step_hyp_35390]
        exact combinatorics_graph_le_lem_1002 m1 A _ h_eq_hyp_8582           h_ne_zero_hyp_1368 h_step_hyp_18944
      · rw [h_step_hyp_60098]; exact Valuation.map_add w _ _
  have h_step_hyp_24042 : ∀ j : Γ, j ≤ w (J - J') →
      (m1 * abelian_heights_eq_lem_2914) ^ 2 * j ^ 7 * A ^ 3 ≤ max h_eq_hyp_8582 (b ^ 7 * h_eq_hyp_8856 / h_eq_hyp_9082 ^ 6) := by
    intro j hj
    refine combinatorics_graph_le_lem_2780 m1 abelian_heights_eq_lem_2914 A h_eq_hyp_9082 j MatrixLinearNs1718 _ h_eq_hyp_8582 h_eq_hyp_8856 b hm1 prop_fld_212 hnA mvpoly_poly_supp_mem_lem_114 ?_ h_le_hyp_11368 h_mem_hyp_2592
    calc j * (m1 * abelian_heights_eq_lem_2914) ≤ w (J - J') * (m1 * abelian_heights_eq_lem_2914) := by gcongr
      _ ≤ max (w ((v 0 + v 1) * artinGaloisDef_26 D ((v 0 + v 1) / v 3)))
          (w ((v 0 + v 1) * artinGaloisDef_26 D (v 1 / v 3))) := by exact  hd
      _ ≤ _ := max_le h_log_height_hyp_42 (le_max_right _ _)
  have habs := fun x hx => combinatorics_graph_le_lem_1536 h_eq_hyp_8582 h_eq_hyp_8856 b h_eq_hyp_9082 x hnn h_lt_hyp_1342 h_step_hyp_51922 hx
  rw [map_mul, map_mul, map_pow, map_pow, hwP]
  rw [max_eq_left (habs _ (h_step_hyp_24042 _ h_le_hyp_12792.2)), max_eq_left (habs _ (h_step_hyp_24042 _ h_le_hyp_12792.1))]

end CombinatoricsGraphNs174

theorem combinatorics_graph_lt_lem_444 : IsMatrixLinearEqPred930 := by
  unfold IsMatrixLinearEqPred930 IsMatrixLinearEqPred Val ConvexMeasureNs1758
  intro hA K F _ _ _ _ _ D u hu w δ q hw hap hfr
  have hB : ∀ v : Fin 4 → F, CoreArithmeticOneNs D v → ∀ i j : Fin 3, polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i v) < tensor_liouville_eq_lem D w v →
      polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 j v) < tensor_liouville_eq_lem D w v → i = j := fun v core_arithmetic_eq_lem_15176 => CombinatoricsGraphNs174.combinatorics_graph_eq_lem_2698 D w v core_arithmetic_eq_lem_15176
  have hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), tensor_liouville_eq_lem D w (v ∘ τ) = tensor_liouville_eq_lem D w v ∧
      (IsCombinatoricsGraphExistsPred20 D w (v ∘ τ) ↔ IsCombinatoricsGraphExistsPred20 D w v) ∧ (CoreArithmeticOneNs D v → CoreArithmeticOneNs D (v ∘ τ)) :=
    fun v τ => CombinatoricsGraphNs174.combinatorics_graph_iff_lem_360 D w v τ
  have hgen : ∀ v : Fin 4 → F, CoreArithmeticOneNs D v → polynomial_rings_eq_lem_2 D w v < tensor_liouville_eq_lem D w v →
      combinatoricsGraphDef_342 D w δ (v ∘ Equiv.swap 0 1) = combinatoricsGraphDef_342 D w δ v ∧ combinatoricsGraphDef_342 D w δ (v ∘ Equiv.swap 2 3) = combinatoricsGraphDef_342 D w δ v ∧
      combinatoricsGraphDef_342 D w δ (core_arithmetic_prop_lem_170 v) = combinatoricsGraphDef_342 D w δ v := by
    intro v core_arithmetic_eq_lem_15176 hn
    by_cases hN : MatrixLinearExpansionNs D w v
    · exact ⟨CombinatoricsGraphNs174.combinatorics_graph_eq_lem_4860 D w δ q v hA core_arithmetic_eq_lem_15176 hw hap hfr hn hN,
        CombinatoricsGraphNs174.combinatorics_graph_eq_lem_512 D w δ q v hA core_arithmetic_eq_lem_15176 hw hap hfr hn hN,
        CombinatoricsGraphNs174.combinatorics_graph_eq_lem_636 D w δ q v hA core_arithmetic_eq_lem_15176 hw hap hfr hn hN⟩
    · exact ⟨CombinatoricsGraphNs174.combinatorics_graph_eq_lem_3706 D w δ q v hA core_arithmetic_eq_lem_15176 hw hap hfr hn hN,
        CombinatoricsGraphNs174.combinatorics_graph_eq_lem_1120 D w δ q v hA core_arithmetic_eq_lem_15176 hw hap hfr hn hN,
        CombinatoricsGraphNs174.combinatorics_graph_eq_lem_298 D w δ q v hA core_arithmetic_eq_lem_15176 hw hap hfr hn hN⟩
  have hA' := CombinatoricsGraphNs174.combinatorics_graph_ne_zero_lem_14 D w δ u hu (hB u hu)
  refine ⟨hA'.1, fun σ => ?_, hA'.2⟩
  by_cases hz : IsCombinatoricsGraphExistsPred20 D w u
  · exact CombinatoricsGraphNs174.combinatorics_graph_prop_lem_272 D w δ u hB hgen hC hu σ hz ((hC u σ).2.1.mpr hz)
  · exact CombinatoricsGraphNs174.combinatorics_graph_prop_lem_126 D w δ u (CombinatoricsGraphNs174.combinatorics_graph_le_lem_1492 D w δ hw hap) hu σ (hC u σ).1 hz
      (fun h => hz ((hC u σ).2.1.mp h))

end Arithmetic2.LevelSeven

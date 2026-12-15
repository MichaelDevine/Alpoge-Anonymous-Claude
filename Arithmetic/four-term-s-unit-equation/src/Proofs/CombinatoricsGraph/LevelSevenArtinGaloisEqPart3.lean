import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical

namespace CombinatoricsGraphNs158

def mk (x : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem artin_galois_eq_lem_122 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem artin_galois_eq_lem_9110 (x : ℝ) (k : ℤ) : matrixLinearDef_900 (mk x k) = x := by
  simp [matrixLinearDef_900, mk]

theorem artin_galois_ne_zero_lem_282 (x : ℝ) (k : ℤ) : IsPolynomialRingsIffPred48 (mk x k) = -k := by
  simp [IsPolynomialRingsIffPred48, mk]

theorem submodule_inj_eq_lem (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = mk x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [mk]⟩

theorem artin_galois_iff_lem_486 (x y : ℝ) (k j : ℤ) :
    mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk; rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; exact Prod.Lex.toLex_le_toLex

theorem exp_norm_eq_lem : (1 : Γ) = mk 0 0 := rfl

theorem combinatorics_graph_ne_zero_lem_250 : matrixLinearDef_900 (1 : Γ) = 0 := by rw [exp_norm_eq_lem, artin_galois_eq_lem_9110]

theorem artin_galois_le_lem_1172 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a * b) = matrixLinearDef_900 a + matrixLinearDef_900 b := by
  obtain ⟨x, k, rfl⟩ := submodule_inj_eq_lem a ha
  obtain ⟨y, j, rfl⟩ := submodule_inj_eq_lem b hb
  rw [artin_galois_eq_lem_122]; simp only [artin_galois_eq_lem_9110]

theorem card_eq_lem_550 {a : Γ} (ha : a ≠ 0) (n : ℕ) : matrixLinearDef_900 (a ^ n) = n * matrixLinearDef_900 a := by
  induction n with
  | zero => simp [combinatorics_graph_ne_zero_lem_250]
  | succ n ih => rw [pow_succ, artin_galois_le_lem_1172 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem log_le_lem_1164 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : matrixLinearDef_900 a ≤ matrixLinearDef_900 b := by
  obtain ⟨x, k, rfl⟩ := submodule_inj_eq_lem a ha
  obtain ⟨y, j, rfl⟩ := submodule_inj_eq_lem b hb
  rw [artin_galois_iff_lem_486] at h; simp only [artin_galois_eq_lem_9110]
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem combinatorics_graph_le_lem_2172 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) (hl : matrixLinearDef_900 a = matrixLinearDef_900 b) :
    IsPolynomialRingsIffPred48 b ≤ IsPolynomialRingsIffPred48 a := by
  obtain ⟨x, k, rfl⟩ := submodule_inj_eq_lem a ha
  obtain ⟨y, j, rfl⟩ := submodule_inj_eq_lem b hb
  rw [artin_galois_iff_lem_486] at h; simp only [artin_galois_eq_lem_9110, artin_galois_ne_zero_lem_282] at hl ⊢
  rcases h with h | ⟨-, h⟩
  · exact absurd hl h.ne
  · omega

theorem abs_eq_zero_lem_464 {a b : Γ} (hb : b ≠ 0) (h : matrixLinearDef_900 a < matrixLinearDef_900 b) : a < b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_iff.mpr hb
  obtain ⟨x, k, rfl⟩ := submodule_inj_eq_lem a ha
  obtain ⟨y, j, rfl⟩ := submodule_inj_eq_lem b hb
  simp only [artin_galois_eq_lem_9110] at h
  refine not_le.mp fun h' => ?_
  rw [artin_galois_iff_lem_486] at h'
  rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem artin_galois_lt_lem_738 {a : Γ} (ha : a ≠ 0) (h : a < 1) (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 a = 0) : matrixLinearDef_900 a < 0 := by
  obtain ⟨x, k, rfl⟩ := submodule_inj_eq_lem a ha
  simp only [artin_galois_eq_lem_9110]; simp only [artin_galois_ne_zero_lem_282] at matrix_linear_eq_lem_1488
  have hk : k = 0 := by omega
  subst hk
  rw [exp_norm_eq_lem] at h
  have h2 : ¬ mk 0 0 ≤ mk x 0 := not_le.mpr h
  rw [artin_galois_iff_lem_486] at h2
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact hx
  · exact absurd (Or.inr ⟨rfl, le_refl _⟩) h2
  · exact absurd (Or.inl hx) h2

theorem combinatorics_graph_prop_lem_428 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) : CoreArithmeticOneNs D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_lt_lem_696 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) : S.polynomial_rings_lt_lem_158 2 < 1 ∧ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) < 0 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have coeff_ne_zero_of_val_lem : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have h0 : S.polynomial_rings_lt_lem_158 2 < 1 := by exact_mod_cast S.small
  exact ⟨h0, artin_galois_lt_lem_738 ((Valuation.ne_zero_iff _).mpr coeff_ne_zero_of_val_lem) h0 (S.prop_fld_810 2)⟩

theorem core_arithmetic_lt_lem_238 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  apply abs_eq_zero_lem_464 one_ne_zero
  rw [S.size, combinatorics_graph_ne_zero_lem_250]; exact (combinatorics_graph_lt_lem_696 S).2

theorem abs_lt_lem_2 (x : ℝ) (k : ℤ) (n : ℕ) : mk x k ^ n = mk (n * x) (n * k) := by
  induction n with
  | zero => simp [exp_norm_eq_lem]
  | succ n ih => rw [pow_succ, ih, artin_galois_eq_lem_122]; congr 1 <;> push_cast <;> ring

theorem abs_ne_zero_lem_230 (a : Γ) (n : ℕ) : IsPolynomialRingsIffPred48 (a ^ n) = n * IsPolynomialRingsIffPred48 a := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, exp_norm_eq_lem, artin_galois_ne_zero_lem_282]; simp [IsPolynomialRingsIffPred48]
    · rw [zero_pow hn.ne']; simp [IsPolynomialRingsIffPred48]
  obtain ⟨x, k, rfl⟩ := submodule_inj_eq_lem a ha
  rw [abs_lt_lem_2, artin_galois_ne_zero_lem_282, artin_galois_ne_zero_lem_282]; ring

theorem combinatorics_graph_lt_lem_30 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : CoreArithmeticNs212 2 K F D) (X : F) (h_step_hyp_14068 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u ≠ 0)
    (h_step_hyp_61424 : S.polynomial_rings_lt_lem_158 X = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u)
    (hcont : ∀ d, matrixLinearDef_900 (PolynomialRingsNs1248 D (S.w d) (S.δ d) u) = matrixLinearDef_900 (PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u))
    (hdom : ∀ d, S.w d X ≤ PolynomialRingsNs1248 D (S.w d) (S.δ d) u) :
    Sub u S ∧ (Flat u S → ∀ d, IsPolynomialRingsIffPred48 (S.w d X) = 0) := by
  have hX : X ≠ 0 := by rintro rfl; rw [map_zero] at h_step_hyp_61424; exact h_step_hyp_14068 h_step_hyp_61424.symm
  have h_mem_hyp_2866 : ∀ d, S.w d X ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hX
  have polynomial_rings_eq_lem_5442 : ∀ d, MatrixLinearNs108 u S d ≤ IsPolynomialRingsIffPred48 (S.w d X) := by
    intro d
    have h_step_hyp_33862 : PolynomialRingsNs1248 D (S.w d) (S.δ d) u ≠ 0 := fun h => h_mem_hyp_2866 d (le_zero_iff.mp (h ▸ hdom d))
    exact combinatorics_graph_le_lem_2172 (h_mem_hyp_2866 d) h_step_hyp_33862 (hdom d) (by rw [S.size, h_step_hyp_61424, hcont])
  refine ⟨⟨fun d => IsPolynomialRingsIffPred48 (S.w d X), S.fin X, polynomial_rings_eq_lem_5442, (S.sum X).le⟩, fun hfl d => ?_⟩
  have hnn : ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (S.w d X) := fun d => (hfl d) ▸ polynomial_rings_eq_lem_5442 d
  by_contra coeff_ne_zero_of_val_lem
  have hs := S.sum X
  rw [finsum_eq_sum _ (S.fin X)] at hs
  have hm : d ∈ (S.fin X).toFinset := by simpa using coeff_ne_zero_of_val_lem
  exact coeff_ne_zero_of_val_lem ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hs d hm)

theorem combinatorics_graph_lt_lem_166 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {p : ℕ} (S : CoreArithmeticNs212 p K F D) (d : S.Dir) (g h : F) (hgh : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) :
    S.w d g < S.w d h := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [map_zero] at hgh; exact absurd hgh (not_lt_zero (a := S.polynomial_rings_lt_lem_158 g))
  have h_nat_deg_le_hyp_12 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero]; exact zero_lt_iff.mpr h_nat_deg_le_hyp_12
  have hg0 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have infPlaceFinPlaceDiscrDef : S.polynomial_rings_lt_lem_158 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hlt : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g) < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 h) := by
    obtain ⟨x, k, hx⟩ := submodule_inj_eq_lem _ hg0
    obtain ⟨y, j, hy⟩ := submodule_inj_eq_lem _ infPlaceFinPlaceDiscrDef
    have hk := S.prop_fld_810 g
    have hj := S.prop_fld_810 h
    rw [hx, artin_galois_ne_zero_lem_282] at hk
    rw [hy, artin_galois_ne_zero_lem_282] at hj
    rw [hx, hy] at hgh
    rw [hx, hy, artin_galois_eq_lem_9110, artin_galois_eq_lem_9110]
    by_contra hc
    rw [not_lt] at hc
    refine not_le.mpr hgh ((artin_galois_iff_lem_486 y x j k).mpr ?_)
    rcases hc.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  apply abs_eq_zero_lem_464 h_nat_deg_le_hyp_12
  rw [S.size, S.size]; exact hlt

theorem combinatorics_graph_lt_lem_18 {a b c : Γ} (hc : c ≠ 0) (h : a < b) : a / c < b / c := by
  refine not_le.mp fun h' => (not_le.mpr h) ?_
  have h2 := mul_le_mul_left h' c
  rwa [div_mul_cancel₀ _ hc, div_mul_cancel₀ _ hc] at h2

theorem combinatorics_graph_ne_zero_lem_122 {a b c : Γ} (h : a / c < b / c) : a < b := by
  refine not_le.mp fun h' => (not_le.mpr h) ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left h' c⁻¹

theorem combinatorics_graph_ne_zero_lem_278 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) :
    norm_le_lem w u ≠ 0 := by
  intro h0
  have h1 : w (u 0) ≤ norm_le_lem w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  rw [h0] at h1
  exact (Valuation.ne_zero_iff w).mpr (hu.ne 0) (le_zero_iff.mp h1)

theorem combinatorics_graph_lt_lem_8 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (hF0 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0)
    (hF : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d))
    (hnn : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) :
    ∀ d, PolynomialRingsNs1248 D (S.w d) (S.δ d) u = combinatoricsGraphDef_342 D (S.w d) (S.δ d) u ∧ polynomial_rings_eq_lem_2 D (S.w d) u < tensor_liouville_eq_lem D (S.w d) u ∧
      (MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 u → MatrixLinearExpansionNs D (S.w d) u) := by
  intro d
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 u c.1 c.2)
  have h_lt_hyp_838 : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u = Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 u c.1 c.2 := hc
  have matrix_linear_mem_of_ideal_lem_42 : ∀ i j, Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 u i j < Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 u c.1 c.2 →
      Arithmetic2.LevelSeven.pp D (S.w d) u i j < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (S.w d) u := by
    intro i j h
    unfold Arithmetic2.LevelSeven.pp at h
    have h1 := combinatorics_graph_lt_lem_166 S d _ _ (combinatorics_graph_ne_zero_lem_122 h)
    have h2 : Arithmetic2.LevelSeven.pp D (S.w d) u c.1 c.2 ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (S.w d) u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ c)
    refine lt_of_lt_of_le ?_ h2
    unfold Arithmetic2.LevelSeven.pp
    exact combinatorics_graph_lt_lem_18 (pow_ne_zero _ (combinatorics_graph_ne_zero_lem_278 hu _)) h1
  have h_eq_hyp_9094 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (S.w d) u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (S.w d) u := by
    have h0 := hnn
    unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 at h0 ⊢
    rw [h_lt_hyp_838, max_lt_iff] at h0
    exact max_lt (matrix_linear_mem_of_ideal_lem_42 0 1 h0.1) (matrix_linear_mem_of_ideal_lem_42 2 3 h0.2)
  refine ⟨(hL.2.1 K F D u hu (S.w d) (S.δ d) (q d) (core_arithmetic_lt_lem_238 S d) (S.ap d) (hF d)).2.2 h_eq_hyp_9094,
    h_eq_hyp_9094, fun hN => ⟨h_eq_hyp_9094, combinatorics_graph_lt_lem_166 S d _ _ hN.2.1, combinatorics_graph_lt_lem_166 S d _ _ hN.2.2⟩⟩

theorem combinatorics_graph_lt_lem_470 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (hF0 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0)
    (hF : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d))
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u) (hnn : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (hN : ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 u) :
    max (S.polynomial_rings_lt_lem_158 (u 0)) (S.polynomial_rings_lt_lem_158 (u 1)) < norm_le_lem S.polynomial_rings_lt_lem_158 u ∨ max (S.polynomial_rings_lt_lem_158 (u 2)) (S.polynomial_rings_lt_lem_158 (u 3)) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by
  have hT := hL.2.2.2.2.2 K F D u hu S.polynomial_rings_lt_lem_158 S.δ0 q0 (combinatorics_graph_lt_lem_696 S).1 S.matrix_linear_eq_lem_1908 hF0 polynomial_rings_le_of_mvpoly_poly_lem_152 hnn
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u < 1 := (hT.2.1 hN).1
  have hA : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    have h0 : 0 < S.polynomial_rings_lt_lem_158 (u 0) := zero_lt_iff.mpr ((Valuation.ne_zero_iff S.polynomial_rings_lt_lem_158).mpr (hu.ne 0))
    exact lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ 0))
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4 at mvpoly_poly_supp_mem_lem_114
  rw [div_lt_one₀ hA] at mvpoly_poly_supp_mem_lem_114
  exact min_lt_iff.mp mvpoly_poly_supp_mem_lem_114

theorem combinatorics_graph_eq_zero_lem_154 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := by
  apply inv_eq_of_mul_eq_one_right
  rw [artin_galois_eq_lem_122, exp_norm_eq_lem]; congr 1 <;> ring

theorem abs_eq_zero_lem_182 {a b : Γ} (ha : IsPolynomialRingsIffPred48 a = 0) (hb : IsPolynomialRingsIffPred48 b = 0) : IsPolynomialRingsIffPred48 (a * b) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [IsPolynomialRingsIffPred48]
  rcases eq_or_ne b 0 with rfl | polynomial_rings_eq_lem_496
  · simp [IsPolynomialRingsIffPred48]
  obtain ⟨x, k, rfl⟩ := submodule_inj_eq_lem a ha0
  obtain ⟨y, j, rfl⟩ := submodule_inj_eq_lem b polynomial_rings_eq_lem_496
  rw [artin_galois_ne_zero_lem_282] at ha hb; rw [artin_galois_eq_lem_122, artin_galois_ne_zero_lem_282]; omega

theorem abs_eq_zero_lem_118 {a : Γ} (ha : IsPolynomialRingsIffPred48 a = 0) : IsPolynomialRingsIffPred48 a⁻¹ = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [IsPolynomialRingsIffPred48]
  obtain ⟨x, k, rfl⟩ := submodule_inj_eq_lem a ha0
  rw [artin_galois_ne_zero_lem_282] at ha; rw [combinatorics_graph_eq_zero_lem_154, artin_galois_ne_zero_lem_282]; omega

theorem combinatorics_graph_eq_zero_lem_542 {a b : Γ} (ha : IsPolynomialRingsIffPred48 a = 0) (hb : IsPolynomialRingsIffPred48 b = 0) : IsPolynomialRingsIffPred48 (a / b) = 0 := by
  rw [div_eq_mul_inv]; exact abs_eq_zero_lem_182 ha (abs_eq_zero_lem_118 hb)

theorem combinatorics_graph_eq_zero_lem_474 {a : Γ} (ha : IsPolynomialRingsIffPred48 a = 0) (n : ℕ) : IsPolynomialRingsIffPred48 (a ^ n) = 0 := by
  rw [abs_ne_zero_lem_230, ha, mul_zero]

theorem abs_eq_zero_lem_212 {a b : Γ} (ha : IsPolynomialRingsIffPred48 a = 0) (hb : IsPolynomialRingsIffPred48 b = 0) : IsPolynomialRingsIffPred48 (max a b) = 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem abs_eq_zero_lem_296 {a b : Γ} (ha : IsPolynomialRingsIffPred48 a = 0) (hb : IsPolynomialRingsIffPred48 b = 0) : IsPolynomialRingsIffPred48 (min a b) = 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem combinatorics_graph_eq_zero_lem_196 {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i ∈ s, IsPolynomialRingsIffPred48 (f i) = 0) :
    IsPolynomialRingsIffPred48 (s.sup f) = 0 := by
  refine Finset.sup_induction (p := fun a => IsPolynomialRingsIffPred48 a = 0) ?_ ?_ hf
  · show IsPolynomialRingsIffPred48 ⊥ = 0
    rw [show (⊥ : Γ) = 0 from le_antisymm bot_le zero_le]; simp [IsPolynomialRingsIffPred48]
  · intro a ha b hb
    rcases le_total a b with h | h
    · rw [sup_eq_right.mpr h]; exact hb
    · rw [sup_eq_left.mpr h]; exact ha

theorem combinatorics_graph_eq_lem_1824 {a : Γ} (ha : a ≠ 0) : matrixLinearDef_900 a⁻¹ = -matrixLinearDef_900 a := by
  obtain ⟨x, k, rfl⟩ := submodule_inj_eq_lem a ha
  rw [combinatorics_graph_eq_zero_lem_154, artin_galois_eq_lem_9110, artin_galois_eq_lem_9110]

theorem combinatorics_graph_ne_zero_lem_66 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a / b) = matrixLinearDef_900 a - matrixLinearDef_900 b := by
  rw [div_eq_mul_inv, artin_galois_le_lem_1172 ha (inv_ne_zero hb), combinatorics_graph_eq_lem_1824 hb]; ring

theorem combinatorics_graph_lt_lem_264 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : IsPolynomialRingsIffPred48 a = IsPolynomialRingsIffPred48 b)
    (h : a < b) : matrixLinearDef_900 a < matrixLinearDef_900 b := by
  obtain ⟨x, k, rfl⟩ := submodule_inj_eq_lem a ha
  obtain ⟨y, j, rfl⟩ := submodule_inj_eq_lem b hb
  rw [artin_galois_ne_zero_lem_282, artin_galois_ne_zero_lem_282] at ho; simp only [artin_galois_eq_lem_9110]
  have hkj : k = j := by omega
  subst hkj
  by_contra hc; replace hc := not_lt.mp hc
  refine absurd h (not_lt.mpr ((artin_galois_iff_lem_486 _ _ _ _).mpr ?_))
  rcases hc.lt_or_eq with h' | h'
  · exact Or.inl h'
  · exact Or.inr ⟨h', le_refl _⟩

theorem combinatorics_graph_le_lem_2234 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ)
    (hN : MatrixLinearExpansionNs D w u) :
    w (u 0) = w (u 1) ∧ w (u 2) = w (u 3) ∧ (norm_le_lem w u = w (u 1) ∨ norm_le_lem w u = w (u 3)) ∧
      w (u 1) ≤ norm_le_lem w u ∧ w (u 3) ≤ norm_le_lem w u ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 w u = w (u 1) * w (u 3) / norm_le_lem w u ^ 2 := by
  have h1 := hN.2.1
  have h3 := hN.2.2
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have e0 : w (u 0) = w (u 1) := by
    have : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right _ h1]
  have e2 : w (u 2) = w (u 3) := by
    have : u 2 = -(u 0 + u 1) - u 3 := by linear_combination hs
    rw [this, Valuation.map_sub_eq_of_lt_right _ (by rwa [Valuation.map_neg])]
  have hle : ∀ i, w (u i) ≤ norm_le_lem w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hA : norm_le_lem w u = w (u 1) ∨ norm_le_lem w u = w (u 3) := by
    unfold norm_le_lem; rw [hk]; fin_cases k
    · exact Or.inl e0
    · exact Or.inl rfl
    · exact Or.inr e2
    · exact Or.inr rfl
  refine ⟨e0, e2, hA, hle 1, hle 3, ?_⟩
  have h_le_hyp_10858 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have h_step_hyp_48100 : w (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 1)
  have l1 := hle 1
  have core_arithmetic_le_lem_1308 := hle 3
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4; rw [e0, e2, max_self, max_self]
  rcases hA with hA | hA <;> rw [hA, pow_two] <;> rw [hA] at l1 core_arithmetic_le_lem_1308
  · rw [min_eq_right core_arithmetic_le_lem_1308, mul_comm (w (u 1)) (w (u 3)), mul_div_mul_right _ _ h_step_hyp_48100]
  · rw [min_eq_left l1, mul_div_mul_right _ _ h_le_hyp_10858]

theorem combinatorics_graph_le_lem_2154 {F : Type} [Field F] (u : Fin 4 → F) (w : Valuation F Γ) :
    w (u 1) * w (u 3) / norm_le_lem w u ^ 2 ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w u := by
  have hle : ∀ i, w (u i) ≤ norm_le_lem w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  rcases eq_or_ne (norm_le_lem w u) 0 with h0 | h0
  · rw [h0]; simp
  have hp : 0 < norm_le_lem w u := zero_lt_iff.mpr h0
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  rw [pow_two, ← div_mul_div_comm]
  have h1 : w (u 1) / norm_le_lem w u ≤ 1 := (div_le_one₀ hp).mpr (hle 1)
  have h3 : w (u 3) / norm_le_lem w u ≤ 1 := (div_le_one₀ hp).mpr (hle 3)
  rcases le_total (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) with h | h
  · rw [min_eq_left h]
    calc w (u 1) / norm_le_lem w u * (w (u 3) / norm_le_lem w u) ≤ w (u 1) / norm_le_lem w u := mul_le_of_le_one_right' h3
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) zero_le
  · rw [min_eq_right h]
    calc w (u 1) / norm_le_lem w u * (w (u 3) / norm_le_lem w u) ≤ w (u 3) / norm_le_lem w u := mul_le_of_le_one_left' h1
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) zero_le

theorem combinatorics_graph_eq_lem_5616 {a b c n : Γ} (hn : n ≠ 0) :
    (a / n ^ 2 * (b / n ^ 2)) ^ 6 * (c * n ^ 3) ^ 8 = (a * b) ^ 6 * c ^ 8 := by
  have h : (n ^ 2 * n ^ 2) ^ 6 = n ^ 24 := by rw [← pow_add, ← pow_mul]
  have h' : (n ^ 3) ^ 8 = n ^ 24 := by rw [← pow_mul]
  rw [div_mul_div_comm, div_pow, h, mul_pow c, h', div_mul_eq_mul_div, ← mul_assoc,
    mul_div_assoc, div_self (pow_ne_zero _ hn), mul_one]

theorem combinatorics_graph_le_lem_2602 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ δ' : F → F)
    (φ : F) (h2 : (2 : F) ≠ 0) (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) :
    w (combinatoricsGraphDef_558 D δ' u - combinatoricsGraphDef_558 D δ u) ≤ max (w ((u 0 + u 1) / (u 1 * u 3) * artinGaloisDef_26 D (u 1 / u 3)))
      (w ((u 0 + u 1) / (u 1 * u 3) * artinGaloisDef_26 D ((u 0 + u 1) / u 3))) := by
  obtain ⟨g, hgd⟩ : ∃ g, g = u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨h, h_nat_deg_le_hyp_12⟩ : ∃ h, h = (u 0 + u 1) / u 3 := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = (u 0 + u 1) / (u 1 * u 3) := ⟨_, rfl⟩
  have hg : g ≠ 0 := hgd ▸ div_ne_zero (hu.ne 1) (hu.ne 3)
  have hh : h ≠ 0 := h_nat_deg_le_hyp_12 ▸ div_ne_zero (hu.off 0 1 (by decide)) (hu.ne 3)
  have e1 : ∀ δ₁ : F → F, combinatoricsGraphDef_558 D δ₁ u = c * ((δ₁ g * D h - δ₁ h * D g) / (g * h) / 2) := by
    intro δ₁; simp only [combinatoricsGraphDef_558, combinatoricsGraphDef_306, symbol]; rw [← hgd, ← h_nat_deg_le_hyp_12, hcd]; ring
  have key : combinatoricsGraphDef_558 D δ' u - combinatoricsGraphDef_558 D δ u =
      c * ((δ' g - δ g - φ * D g) / (2 * g)) * artinGaloisDef_26 D h -
        c * ((δ' h - δ h - φ * D h) / (2 * h)) * artinGaloisDef_26 D g := by
    rw [e1, e1]; unfold artinGaloisDef_26; field_simp; ring
  have hq : ∀ z, z ≠ 0 → w ((δ' z - δ z - φ * D z) / (2 * z)) ≤ 1 := by
    intro z hz
    rw [Valuation.map_div, Valuation.map_mul]
    exact (div_le_one₀ (zero_lt_iff.mpr (mul_ne_zero ((Valuation.ne_zero_iff _).mpr h2)
      ((Valuation.ne_zero_iff _).mpr hz)))).mpr (hc z)
  rw [key, ← hgd, ← h_nat_deg_le_hyp_12, ← hcd]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [mul_comm c, mul_assoc, Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hq g hg)).trans (le_max_right _ _)
  · rw [mul_comm c, mul_assoc, Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hq h hh)).trans (le_max_left _ _)

theorem combinatorics_graph_prop_lem_1192 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ : F → F)
    (matrix_linear_eq_lem_1488 : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0) (hN : MatrixLinearExpansionNs D w u)
    (hT : (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) ^ 6 * prodDef_92 D w δ u ^ 8 ≠ 0)
    (hjs : prodDef_92 D w δ u < matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u)
    (hR : (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7 < (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) ^ 6 * prodDef_92 D w δ u ^ 8)
    (core_arithmetic_eq_lem_1284 : ((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5) ^ 7 <
      (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) ^ 6 * prodDef_92 D w δ u ^ 8) :
    w ((u 0 + u 1) / (u 1 * u 3) * artinGaloisDef_26 D (u 1 / u 3)) < w (combinatoricsGraphDef_558 D δ u) ∧
      w ((u 0 + u 1) / (u 1 * u 3) * artinGaloisDef_26 D ((u 0 + u 1) / u 3)) < w (combinatoricsGraphDef_558 D δ u) := by
  obtain ⟨e0, e2, hA, h_le_hyp_9114, h_exp_le_hyp_68, mvpoly_poly_supp_mem_lem_114⟩ := combinatorics_graph_le_lem_2234 u hu w hN
  have hb1 := hN.2.1
  have h_mem_hyp_4052 := hN.2.2
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have nz : ∀ g : F, g ≠ 0 → w g ≠ 0 := fun g hg => (Valuation.ne_zero_iff _).mpr hg
  have hx := nz _ (hu.ne 1)
  have hy := nz _ (hu.ne 3)
  have hb := nz _ (hu.off 0 1 (by decide))
  have h_step_hyp_62912 : norm_le_lem w u ≠ 0 := by rcases hA with h | h <;> rw [h] <;> assumption
  have h_step_hyp_3364 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u ≠ 0 := ne_zero_pow (by norm_num) (left_ne_zero_of_mul hT)
  have h_ne_zero_hyp_1824 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u ≠ 0 := left_ne_zero_of_mul h_step_hyp_3364
  have h_lt_hyp_838 : tensor_liouville_eq_lem D w u ≠ 0 := right_ne_zero_of_mul h_step_hyp_3364
  have h_step_hyp_50964 : prodDef_92 D w δ u ≠ 0 := ne_zero_pow (by norm_num) (right_ne_zero_of_mul hT)
  have h_step_hyp_57382 : prodDef_92 D w δ u = w ((∏ i, u i) * combinatoricsGraphDef_558 D δ u ^ 7) * norm_le_lem w u ^ 3 := by
    simp only [Arithmetic2.LevelSeven.prodDef_92, hN, ↓reduceIte]
  have matrix_eq_zero_lem_168 : w (combinatoricsGraphDef_558 D δ u) ≠ 0 := by
    intro h0; apply h_step_hyp_50964; rw [h_step_hyp_57382, map_mul, map_pow, h0]; simp
  have mvpoly_poly_tot_deg_le_lem_206 : w (∏ i, u i) = w (u 1) ^ 2 * w (u 3) ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, e0, e2, pow_two, pow_two]; ac_rfl
  have matrix_linear_eventually_lem_52 : matrixLinearDef_900 (matrix_linear_eq_of_mvpoly_poly_lem_4 w u) = matrixLinearDef_900 (w (u 1)) + matrixLinearDef_900 (w (u 3)) - 2 * matrixLinearDef_900 (norm_le_lem w u) := by
    rw [mvpoly_poly_supp_mem_lem_114, combinatorics_graph_ne_zero_lem_66 (mul_ne_zero hx hy) (pow_ne_zero _ h_step_hyp_62912), artin_galois_le_lem_1172 hx hy,
      card_eq_lem_550 h_step_hyp_62912]; push_cast; ring
  have h_step_hyp_54642 : matrixLinearDef_900 (prodDef_92 D w δ u) = 2 * matrixLinearDef_900 (w (u 1)) + 2 * matrixLinearDef_900 (w (u 3)) +
      7 * matrixLinearDef_900 (w (combinatoricsGraphDef_558 D δ u)) + 3 * matrixLinearDef_900 (norm_le_lem w u) := by
    rw [h_step_hyp_57382, map_mul, mvpoly_poly_tot_deg_le_lem_206, map_pow,
      artin_galois_le_lem_1172 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)) (pow_ne_zero _ matrix_eq_zero_lem_168))
        (pow_ne_zero _ h_step_hyp_62912),
      artin_galois_le_lem_1172 (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)) (pow_ne_zero _ matrix_eq_zero_lem_168),
      artin_galois_le_lem_1172 (pow_ne_zero _ hx) (pow_ne_zero _ hy), card_eq_lem_550 hx, card_eq_lem_550 hy, card_eq_lem_550 matrix_eq_zero_lem_168, card_eq_lem_550 h_step_hyp_62912]
    push_cast; ring
  have h_le_hyp_13528 : matrixLinearDef_900 ((matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) ^ 6 * prodDef_92 D w δ u ^ 8) =
      6 * matrixLinearDef_900 (matrix_linear_eq_of_mvpoly_poly_lem_4 w u) + 6 * matrixLinearDef_900 (tensor_liouville_eq_lem D w u) + 8 * matrixLinearDef_900 (prodDef_92 D w δ u) := by
    rw [artin_galois_le_lem_1172 (pow_ne_zero _ h_step_hyp_3364) (pow_ne_zero _ h_step_hyp_50964), card_eq_lem_550 h_step_hyp_3364, card_eq_lem_550 h_step_hyp_50964,
      artin_galois_le_lem_1172 h_ne_zero_hyp_1824 h_lt_hyp_838]; push_cast; ring
  have h_step_hyp_39164 : matrixLinearDef_900 (prodDef_92 D w δ u) ≤ matrixLinearDef_900 (matrix_linear_eq_of_mvpoly_poly_lem_4 w u) + matrixLinearDef_900 (tensor_liouville_eq_lem D w u) := by
    rw [← artin_galois_le_lem_1172 h_ne_zero_hyp_1824 h_lt_hyp_838]; exact log_le_lem_1164 h_step_hyp_50964 h_step_hyp_3364 hjs.le
  have h_eq_hyp_566 : matrixLinearDef_900 (w (u 0 + u 1)) < matrixLinearDef_900 (w (u 1)) :=
    combinatorics_graph_lt_lem_264 hb hx (by rw [matrix_linear_eq_lem_1488, matrix_linear_eq_lem_1488]) hb1
  have h_step_hyp_19834 : matrixLinearDef_900 (w (u 0 + u 1)) < matrixLinearDef_900 (w (u 3)) :=
    combinatorics_graph_lt_lem_264 hb hy (by rw [matrix_linear_eq_lem_1488, matrix_linear_eq_lem_1488]) h_mem_hyp_4052
  have h_step_hyp_25724 : matrixLinearDef_900 (norm_le_lem w u) = matrixLinearDef_900 (w (u 1)) ∨ matrixLinearDef_900 (norm_le_lem w u) = matrixLinearDef_900 (w (u 3)) := by
    rcases hA with h | h <;> rw [h] <;> simp
  have h_step_hyp_41854 : matrixLinearDef_900 (w (u 1)) ≤ matrixLinearDef_900 (norm_le_lem w u) := log_le_lem_1164 hx h_step_hyp_62912 h_le_hyp_9114
  have h_step_hyp_24382 : matrixLinearDef_900 (w (u 3)) ≤ matrixLinearDef_900 (norm_le_lem w u) := log_le_lem_1164 hy h_step_hyp_62912 h_exp_le_hyp_68
  have finrank_card_le_lem_54 : w ((u 0 + u 1) / (u 1 * u 3) * artinGaloisDef_26 D (u 1 / u 3)) < w (combinatoricsGraphDef_558 D δ u) := by
    by_contra hc; replace hc := not_lt.mp hc
    have ho : w (artinGaloisDef_26 D (u 1 / u 3)) ≠ 0 := by
      intro h0; apply matrix_eq_zero_lem_168; rw [map_mul, h0, mul_zero] at hc; exact le_zero_iff.mp hc
    have hpp : pp D w u 1 3 ≤ tensor_liouville_eq_lem D w u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3))
    have h_eq_hyp_2822 : w (u 1 * u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 7) ≠ 0 := by
      rw [map_mul, map_mul, map_pow]
      exact mul_ne_zero (mul_ne_zero hx hy) (pow_ne_zero _ ho)
    have h_step_hyp_34062 : matrixLinearDef_900 (pp D w u 1 3) = matrixLinearDef_900 (w (u 1)) + matrixLinearDef_900 (w (u 3)) +
        7 * matrixLinearDef_900 (w (artinGaloisDef_26 D (u 1 / u 3))) - 2 * matrixLinearDef_900 (norm_le_lem w u) := by
      unfold pp
      rw [combinatorics_graph_ne_zero_lem_66 h_eq_hyp_2822 (pow_ne_zero _ h_step_hyp_62912), map_mul, map_mul, map_pow,
        artin_galois_le_lem_1172 (mul_ne_zero hx hy) (pow_ne_zero _ ho), artin_galois_le_lem_1172 hx hy, card_eq_lem_550 ho, card_eq_lem_550 h_step_hyp_62912]
      push_cast; ring
    have l1 := log_le_lem_1164 (by unfold pp; exact div_ne_zero h_eq_hyp_2822 (pow_ne_zero _ h_step_hyp_62912)) h_lt_hyp_838 hpp
    have hM : w ((u 0 + u 1) / (u 1 * u 3) * artinGaloisDef_26 D (u 1 / u 3)) ≠ 0 := by
      rw [map_mul, Valuation.map_div, map_mul]
      exact mul_ne_zero (div_ne_zero hb (mul_ne_zero hx hy)) ho
    have MvpolyPolyCardStruct14 : matrixLinearDef_900 (w ((u 0 + u 1) / (u 1 * u 3) * artinGaloisDef_26 D (u 1 / u 3))) =
        matrixLinearDef_900 (w (u 0 + u 1)) - matrixLinearDef_900 (w (u 1)) - matrixLinearDef_900 (w (u 3)) + matrixLinearDef_900 (w (artinGaloisDef_26 D (u 1 / u 3))) := by
      rw [map_mul, Valuation.map_div, map_mul, artin_galois_le_lem_1172 (div_ne_zero hb (mul_ne_zero hx hy)) ho,
        combinatorics_graph_ne_zero_lem_66 hb (mul_ne_zero hx hy), artin_galois_le_lem_1172 hx hy]; ring
    have sqrtNormIntegralDef := log_le_lem_1164 matrix_eq_zero_lem_168 hM hc
    have matrix_linear_exists_lem_1318 : (w (u 0 + u 1) / norm_le_lem w u) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5 ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero hb h_step_hyp_62912)) (pow_ne_zero _ h_lt_hyp_838))
        (pow_ne_zero _ h_ne_zero_hyp_1824)
    have mvpoly_poly_val_lt_lem_4 : matrixLinearDef_900 (((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5) ^ 7) =
        7 * (7 * (matrixLinearDef_900 (w (u 0 + u 1)) - matrixLinearDef_900 (norm_le_lem w u)) + 2 * matrixLinearDef_900 (tensor_liouville_eq_lem D w u) - 5 * matrixLinearDef_900 (matrix_linear_eq_of_mvpoly_poly_lem_4 w u)) := by
      rw [card_eq_lem_550 matrix_linear_exists_lem_1318, combinatorics_graph_ne_zero_lem_66 (mul_ne_zero (pow_ne_zero _ (div_ne_zero hb h_step_hyp_62912))
        (pow_ne_zero _ h_lt_hyp_838)) (pow_ne_zero _ h_ne_zero_hyp_1824),
        artin_galois_le_lem_1172 (pow_ne_zero _ (div_ne_zero hb h_step_hyp_62912)) (pow_ne_zero _ h_lt_hyp_838),
        card_eq_lem_550 (div_ne_zero hb h_step_hyp_62912), card_eq_lem_550 h_lt_hyp_838, card_eq_lem_550 h_ne_zero_hyp_1824, combinatorics_graph_ne_zero_lem_66 hb h_step_hyp_62912]
      push_cast; ring
    have hlt : (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) ^ 6 * prodDef_92 D w δ u ^ 8 <
        ((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5) ^ 7 := by
      apply abs_eq_zero_lem_464 (pow_ne_zero _ matrix_linear_exists_lem_1318)
      rw [h_le_hyp_13528, mvpoly_poly_val_lt_lem_4, h_step_hyp_54642, matrix_linear_eventually_lem_52]
      rw [matrix_linear_eventually_lem_52] at h_step_hyp_39164
      rcases h_step_hyp_25724 with h | h <;> linarith
    exact absurd core_arithmetic_eq_lem_1284 (not_lt.mpr hlt.le)
  refine ⟨finrank_card_le_lem_54, ?_⟩
  by_contra hc; replace hc := not_lt.mp hc
  have h3 := hu.ne 3
  have h1 := hu.ne 1
  have matrix_linear_le_lem_662 := hu.off 0 1 (by decide)
  have h_eq_hyp_6942 : D ((u 0 + u 1) / u 3) = -D (u 2 / u 3) := by
    rw [show (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 by field_simp; linear_combination hs]
    rw [map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have h_step_hyp_28032 : D ((u 0 + u 1) / u 3) =
      D (u 1 / u 3) * (u 0 / u 1 + 1) + u 1 / u 3 * D (u 0 / u 1) := by
    rw [show (u 0 + u 1) / u 3 = u 1 / u 3 * (u 0 / u 1 + 1) by field_simp]
    rw [Derivation.leibniz, map_add, Derivation.map_one_eq_zero, add_zero, smul_eq_mul,
      smul_eq_mul]; ring
  have h_step_hyp_47514 : (u 0 + u 1) / (u 1 * u 3) * artinGaloisDef_26 D ((u 0 + u 1) / u 3) = -(D (u 2 / u 3) / u 1) := by
    unfold artinGaloisDef_26; rw [h_eq_hyp_6942]; field_simp
  have h_eq_hyp_8998 : (u 0 + u 1) / (u 1 * u 3) * artinGaloisDef_26 D ((u 0 + u 1) / u 3) =
      (u 0 + u 1) / (u 1 * u 3) * artinGaloisDef_26 D (u 1 / u 3) + D (u 0 / u 1) / u 3 := by
    unfold artinGaloisDef_26; rw [h_step_hyp_28032]; field_simp
  have hM3 : w ((u 0 + u 1) / (u 1 * u 3) * artinGaloisDef_26 D ((u 0 + u 1) / u 3)) ≤
      w (D (u 0 / u 1) / u 3) := by
    have hle := Valuation.map_add w ((u 0 + u 1) / (u 1 * u 3) * artinGaloisDef_26 D (u 1 / u 3))
      (D (u 0 / u 1) / u 3)
    rw [← h_eq_hyp_8998] at hle
    rcases max_choice (w ((u 0 + u 1) / (u 1 * u 3) * artinGaloisDef_26 D (u 1 / u 3)))
      (w (D (u 0 / u 1) / u 3)) with h | h
    · rw [h] at hle; exact absurd (lt_of_lt_of_le finrank_card_le_lem_54 (hc.trans hle)) (lt_irrefl _)
    · rwa [h] at hle
  have hc3 := hc.trans hM3
  rw [h_step_hyp_47514, Valuation.map_neg, Valuation.map_div] at hc
  rw [Valuation.map_div] at hc3
  have h_dvd_hyp_76 : w (D (u 2 / u 3)) ≠ 0 := by
    intro h0; apply matrix_eq_zero_lem_168; rw [h0, zero_div] at hc; exact le_zero_iff.mp hc
  have h_ne_hyp_312 : w (D (u 0 / u 1)) ≠ 0 := by
    intro h0; apply matrix_eq_zero_lem_168; rw [h0, zero_div] at hc3; exact le_zero_iff.mp hc3
  have h_ne_zero_hyp_360 : w (artinGaloisDef_26 D (u 0 / u 1)) = w (D (u 0 / u 1)) := by
    unfold artinGaloisDef_26; rw [Valuation.map_div, Valuation.map_div, e0, div_self hx, div_one]
  have h_step_hyp_26716 : w (artinGaloisDef_26 D (u 2 / u 3)) = w (D (u 2 / u 3)) := by
    unfold artinGaloisDef_26; rw [Valuation.map_div, Valuation.map_div, e2, div_self hy, div_one]
  have h_step_hyp_40050 : w (u 0 * u 1 * artinGaloisDef_26 D (u 0 / u 1) ^ 7) = w (u 1) ^ 2 * w (D (u 0 / u 1)) ^ 7 := by
    rw [map_mul, map_mul, map_pow, h_ne_zero_hyp_360, e0, pow_two]
  have h_step_hyp_8356 : w (u 2 * u 3 * artinGaloisDef_26 D (u 2 / u 3) ^ 7) = w (u 3) ^ 2 * w (D (u 2 / u 3)) ^ 7 := by
    rw [map_mul, map_mul, map_pow, h_step_hyp_26716, e2, pow_two]
  have witt_subspace_lt_lem_56 : pp D w u 0 1 = w (u 1) ^ 2 * w (D (u 0 / u 1)) ^ 7 / norm_le_lem w u ^ 2 := by
    unfold pp; rw [h_step_hyp_40050]
  have h_le_hyp_14884 : pp D w u 2 3 = w (u 3) ^ 2 * w (D (u 2 / u 3)) ^ 7 / norm_le_lem w u ^ 2 := by
    unfold pp; rw [h_step_hyp_8356]
  have h_ne_zero_hyp_972 : pp D w u 0 1 ≠ 0 := by
    rw [witt_subspace_lt_lem_56]; exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ h_ne_hyp_312))
      (pow_ne_zero _ h_step_hyp_62912)
  have h_ne_zero_hyp_530 : pp D w u 2 3 ≠ 0 := by
    rw [h_le_hyp_14884]; exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ h_dvd_hyp_76))
      (pow_ne_zero _ h_step_hyp_62912)
  have h_step_hyp_5976 : matrixLinearDef_900 (pp D w u 0 1) =
      2 * matrixLinearDef_900 (w (u 1)) + 7 * matrixLinearDef_900 (w (D (u 0 / u 1))) - 2 * matrixLinearDef_900 (norm_le_lem w u) := by
    rw [witt_subspace_lt_lem_56, combinatorics_graph_ne_zero_lem_66 (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ h_ne_hyp_312))
      (pow_ne_zero _ h_step_hyp_62912), artin_galois_le_lem_1172 (pow_ne_zero _ hx) (pow_ne_zero _ h_ne_hyp_312), card_eq_lem_550 hx,
      card_eq_lem_550 h_ne_hyp_312, card_eq_lem_550 h_step_hyp_62912]; push_cast; ring
  have h_step_hyp_16874 : matrixLinearDef_900 (pp D w u 2 3) =
      2 * matrixLinearDef_900 (w (u 3)) + 7 * matrixLinearDef_900 (w (D (u 2 / u 3))) - 2 * matrixLinearDef_900 (norm_le_lem w u) := by
    rw [h_le_hyp_14884, combinatorics_graph_ne_zero_lem_66 (mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ h_dvd_hyp_76))
      (pow_ne_zero _ h_step_hyp_62912), artin_galois_le_lem_1172 (pow_ne_zero _ hy) (pow_ne_zero _ h_dvd_hyp_76), card_eq_lem_550 hy,
      card_eq_lem_550 h_dvd_hyp_76, card_eq_lem_550 h_step_hyp_62912]; push_cast; ring
  have h_le_hyp_306 : pp D w u 0 1 ≤ polynomial_rings_eq_lem_2 D w u := le_max_left _ _
  have h_le_hyp_3810 : pp D w u 2 3 ≤ polynomial_rings_eq_lem_2 D w u := le_max_right _ _
  have h_ne_zero_hyp_352 : polynomial_rings_eq_lem_2 D w u ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h_ne_zero_hyp_972) h_le_hyp_306)
  have h_eq_hyp_5068 := log_le_lem_1164 h_ne_zero_hyp_972 h_ne_zero_hyp_352 h_le_hyp_306
  have h_eq_hyp_1802 := log_le_lem_1164 h_ne_zero_hyp_530 h_ne_zero_hyp_352 h_le_hyp_3810
  have lc := log_le_lem_1164 matrix_eq_zero_lem_168 (div_ne_zero h_dvd_hyp_76 hx) hc
  have h_eq_hyp_2456 := log_le_lem_1164 matrix_eq_zero_lem_168 (div_ne_zero h_ne_hyp_312 hy) hc3
  rw [combinatorics_graph_ne_zero_lem_66 h_dvd_hyp_76 hx] at lc
  rw [combinatorics_graph_ne_zero_lem_66 h_ne_hyp_312 hy] at h_eq_hyp_2456
  have h_step_hyp_14068 : tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u ≠ 0 := mul_ne_zero h_lt_hyp_838 h_ne_zero_hyp_352
  have lR : matrixLinearDef_900 ((tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7) = 7 * (matrixLinearDef_900 (tensor_liouville_eq_lem D w u) + matrixLinearDef_900 (polynomial_rings_eq_lem_2 D w u)) := by
    rw [card_eq_lem_550 h_step_hyp_14068, artin_galois_le_lem_1172 h_lt_hyp_838 h_ne_zero_hyp_352]; push_cast; ring
  have h_step_hyp_58254 : IsPolynomialRingsIffPred48 (norm_le_lem w u) = 0 := combinatorics_graph_eq_zero_lem_196 _ _ (fun i _ => matrix_linear_eq_lem_1488 _)
  have h_step_hyp_25018 : ∀ i j, IsPolynomialRingsIffPred48 (pp D w u i j) = 0 := fun i j =>
    combinatorics_graph_eq_zero_lem_542 (matrix_linear_eq_lem_1488 _) (combinatorics_graph_eq_zero_lem_474 h_step_hyp_58254 2)
  have h_step_hyp_42552 : IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D w u) = 0 := combinatorics_graph_eq_zero_lem_196 _ _ (fun c _ => h_step_hyp_25018 c.1 c.2)
  have h_step_hyp_19104 : IsPolynomialRingsIffPred48 (polynomial_rings_eq_lem_2 D w u) = 0 := abs_eq_zero_lem_212 (h_step_hyp_25018 0 1) (h_step_hyp_25018 2 3)
  have h_step_hyp_56682 : IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 w u) = 0 := combinatorics_graph_eq_zero_lem_542 (abs_eq_zero_lem_296
    (abs_eq_zero_lem_212 (matrix_linear_eq_lem_1488 _) (matrix_linear_eq_lem_1488 _)) (abs_eq_zero_lem_212 (matrix_linear_eq_lem_1488 _) (matrix_linear_eq_lem_1488 _))) h_step_hyp_58254
  have h_step_hyp_35796 : IsPolynomialRingsIffPred48 (prodDef_92 D w δ u) = 0 := by
    rw [h_step_hyp_57382]; exact abs_eq_zero_lem_182 (matrix_linear_eq_lem_1488 _) (combinatorics_graph_eq_zero_lem_474 h_step_hyp_58254 3)
  have hlt := combinatorics_graph_lt_lem_264 (pow_ne_zero _ h_step_hyp_14068) hT
    (by rw [combinatorics_graph_eq_zero_lem_474 (abs_eq_zero_lem_182 h_step_hyp_42552 h_step_hyp_19104),
      abs_eq_zero_lem_182 (combinatorics_graph_eq_zero_lem_474 (abs_eq_zero_lem_182 h_step_hyp_56682 h_step_hyp_42552) 6)
        (combinatorics_graph_eq_zero_lem_474 h_step_hyp_35796 8)]) hR
  rw [lR, h_le_hyp_13528] at hlt
  rw [matrix_linear_eventually_lem_52] at h_step_hyp_39164
  have h_step_hyp_51922 : matrixLinearDef_900 (w (u 1)) + matrixLinearDef_900 (w (u 3)) - 2 * matrixLinearDef_900 (norm_le_lem w u) ≤ 0 := by linarith
  have hjn : matrixLinearDef_900 (prodDef_92 D w δ u) ≤ matrixLinearDef_900 (polynomial_rings_eq_lem_2 D w u) := by
    rw [h_step_hyp_54642]; rcases h_step_hyp_25724 with h | h <;> linarith
  rw [matrix_linear_eventually_lem_52] at hlt
  nlinarith

theorem combinatorics_graph_eq_lem_4408 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (hF0 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0)
    (hF : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d))
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u) (hnn : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (hN : MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 u) :
    ∃ X : F, S.polynomial_rings_lt_lem_158 X = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u ∧ ∀ d, S.w d X ≤ PolynomialRingsNs1248 D (S.w d) (S.δ d) u := by
  have h_step_hyp_44336 : S.polynomial_rings_lt_lem_158 2 < 1 := (combinatorics_graph_lt_lem_696 S).1
  obtain ⟨h_eq_hyp_1778, hjs, hR, core_arithmetic_eq_lem_1284⟩ :=
    (hL.2.2.2.2.2 K F D u hu S.polynomial_rings_lt_lem_158 S.δ0 q0 h_step_hyp_44336 S.matrix_linear_eq_lem_1908 hF0 polynomial_rings_le_of_mvpoly_poly_lem_152 hnn).2.2 hN
  have h_step_hyp_14068 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u ≠ 0 := (hL.2.1 K F D u hu S.polynomial_rings_lt_lem_158 S.δ0 q0 h_step_hyp_44336 S.matrix_linear_eq_lem_1908 hF0).1
  rw [h_eq_hyp_1778] at h_step_hyp_14068 hR core_arithmetic_eq_lem_1284
  obtain ⟨hs1, det_eq_lem_132⟩ := combinatorics_graph_prop_lem_1192 u hu S.polynomial_rings_lt_lem_158 S.δ0 S.prop_fld_810 hN h_step_hyp_14068 hjs hR core_arithmetic_eq_lem_1284
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D S.polynomial_rings_lt_lem_158 u c.1 c.2)
  have hep : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u = pp D S.polynomial_rings_lt_lem_158 u c.1 c.2 := hc
  have h_step_hyp_62912 : ∀ w : Valuation F Γ, norm_le_lem w u ≠ 0 := fun w h0 =>
    (Valuation.ne_zero_iff w).mpr (hu.ne 0)
      (le_zero_iff.mp (h0 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)))
  refine ⟨(u 1 * u 3 * (u c.1 * u c.2 * artinGaloisDef_26 D (u c.1 / u c.2) ^ 7)) ^ 6 *
    ((∏ i, u i) * combinatoricsGraphDef_558 D S.δ0 u ^ 7) ^ 8, ?_, fun d => ?_⟩
  · rw [h_eq_hyp_1778]
    obtain ⟨-, -, -, -, -, mvpoly_poly_supp_mem_lem_114⟩ := combinatorics_graph_le_lem_2234 u hu S.polynomial_rings_lt_lem_158 hN
    have h_step_hyp_57382 : prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 u =
        S.polynomial_rings_lt_lem_158 ((∏ i, u i) * combinatoricsGraphDef_558 D S.δ0 u ^ 7) * norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 3 := by
      simp only [Arithmetic2.LevelSeven.prodDef_92, hN, ↓reduceIte]
    rw [mvpoly_poly_supp_mem_lem_114, hep, h_step_hyp_57382]
    unfold pp
    rw [combinatorics_graph_eq_lem_5616 (h_step_hyp_62912 _)]
    simp only [map_mul, map_pow]
  · obtain ⟨φ, hφ⟩ := S.compat d
    have h2 : (2 : F) ≠ 0 := by
      rw [show (2 : F) = algebraMap K F 2 from (map_ofNat (algebraMap K F) 2).symm]
      exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
    have h_eq_hyp_7552 := combinatorics_graph_le_lem_2602 u hu S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ h2
      (fun g => by have := hφ g; rwa [Nat.cast_ofNat] at this)
    have h_eq_hyp_2556 : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_558 D (S.δ d) u - combinatoricsGraphDef_558 D S.δ0 u) < S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_558 D S.δ0 u) :=
      lt_of_le_of_lt h_eq_hyp_7552 (max_lt hs1 det_eq_lem_132)
    have h_lt_hyp_1466 : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_558 D S.δ0 u) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h_eq_hyp_2556)
    have h_step_hyp_19250 : S.w d (combinatoricsGraphDef_558 D S.δ0 u) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((Valuation.ne_zero_iff _).mp h_lt_hyp_1466)
    have h_step_hyp_24064 : S.w d (combinatoricsGraphDef_558 D (S.δ d) u - combinatoricsGraphDef_558 D S.δ0 u) < S.w d (combinatoricsGraphDef_558 D S.δ0 u) := by
      rcases eq_or_ne (combinatoricsGraphDef_558 D (S.δ d) u - combinatoricsGraphDef_558 D S.δ0 u) 0 with h | h
      · rw [h, map_zero]; exact zero_lt_iff.mpr h_step_hyp_19250
      apply abs_eq_zero_lem_464 h_step_hyp_19250
      rw [S.size, S.size]
      exact combinatorics_graph_lt_lem_264 ((Valuation.ne_zero_iff _).mpr h) h_lt_hyp_1466
        (by rw [S.prop_fld_810, S.prop_fld_810]) h_eq_hyp_2556
    have h_step_hyp_38426 : S.w d (combinatoricsGraphDef_558 D (S.δ d) u) = S.w d (combinatoricsGraphDef_558 D S.δ0 u) := by
      have : combinatoricsGraphDef_558 D (S.δ d) u = combinatoricsGraphDef_558 D S.δ0 u + (combinatoricsGraphDef_558 D (S.δ d) u - combinatoricsGraphDef_558 D S.δ0 u) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left _ h_step_hyp_24064]
    obtain ⟨h_step_hyp_33862, -, h_tot_deg_le_hyp_6⟩ := combinatorics_graph_lt_lem_8 hL u hu S q0 q hB hF0 hF hnn d
    have h_step_hyp_57382 : prodDef_92 D (S.w d) (S.δ d) u =
        S.w d ((∏ i, u i) * combinatoricsGraphDef_558 D (S.δ d) u ^ 7) * norm_le_lem (S.w d) u ^ 3 := by
      simp only [Arithmetic2.LevelSeven.prodDef_92, h_tot_deg_le_hyp_6 hN, ↓reduceIte]
    rw [h_step_hyp_33862]
    refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
    rw [h_step_hyp_57382]
    calc S.w d ((u 1 * u 3 * (u c.1 * u c.2 * artinGaloisDef_26 D (u c.1 / u c.2) ^ 7)) ^ 6 *
          ((∏ i, u i) * combinatoricsGraphDef_558 D S.δ0 u ^ 7) ^ 8)
        = (S.w d (u 1) * S.w d (u 3) / norm_le_lem (S.w d) u ^ 2 * pp D (S.w d) u c.1 c.2) ^ 6 *
          (S.w d ((∏ i, u i) * combinatoricsGraphDef_558 D (S.δ d) u ^ 7) * norm_le_lem (S.w d) u ^ 3) ^ 8 := by
          unfold pp
          rw [combinatorics_graph_eq_lem_5616 (h_step_hyp_62912 _)]
          simp only [map_mul, map_pow, h_step_hyp_38426]
      _ ≤ (matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) u * tensor_liouville_eq_lem D (S.w d) u) ^ 6 *
          (S.w d ((∏ i, u i) * combinatoricsGraphDef_558 D (S.δ d) u ^ 7) * norm_le_lem (S.w d) u ^ 3) ^ 8 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (combinatorics_graph_le_lem_2154 u (S.w d))
            (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
              (Finset.mem_univ c))) 6) le_rfl

theorem combinatorics_graph_eq_lem_1548 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : CoreArithmeticNs212 p K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.polynomial_rings_lt_lem_158 (algebraMap K F c) := by
  rcases eq_or_ne (algebraMap K F c) 0 with h | h
  · rw [h, map_zero, map_zero]
  obtain ⟨x, k, hx⟩ := submodule_inj_eq_lem _ ((Valuation.ne_zero_iff (S.w d)).mpr h)
  obtain ⟨y, j, hy⟩ := submodule_inj_eq_lem _ ((Valuation.ne_zero_iff S.polynomial_rings_lt_lem_158).mpr h)
  have h1 := S.const d c
  have h2 := S.prop_fld_810 (algebraMap K F c)
  have h3 := S.size d (algebraMap K F c)
  rw [hx, artin_galois_ne_zero_lem_282] at h1
  rw [hy, artin_galois_ne_zero_lem_282] at h2
  rw [hx, hy, artin_galois_eq_lem_9110, artin_galois_eq_lem_9110] at h3
  rw [hx, hy, h3]
  congr 1
  omega

theorem combinatorics_graph_lt_of_sum_lem_14 {F : Type} [Field F] (v : Valuation F Γ) (u : Fin 4 → F)
    (hs : ∑ i, u i = 0) (h0 : v (u 0) < norm_le_lem v u) (h1 : v (u 1) < norm_le_lem v u) :
    v (u 3) = norm_le_lem v u ∧ v (u 2) = norm_le_lem v u ∧ v (u 0 + u 1) < norm_le_lem v u := by
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by
    rw [Fin.sum_univ_four] at hs; linear_combination hs
  have hm : v (u 0 + u 1) < norm_le_lem v u := lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h0 h1)
  have hm' : v (u 2 + u 3) < norm_le_lem v u := by rw [h23, Valuation.map_neg]; exact hm
  have hle : ∀ i, v (u i) ≤ norm_le_lem v u := fun i =>
    Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ i)
  have h3 : v (u 3) = norm_le_lem v u := by
    by_contra h3
    have h_eq_hyp_9622 : v (u 3) < norm_le_lem v u := lt_of_le_of_ne (hle 3) h3
    have h2' : v (u 2) < norm_le_lem v u := by
      have e : u 2 = (u 2 + u 3) - u 3 := by ring
      rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hm' h_eq_hyp_9622)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (u i))
    have hlt : v (u k) < norm_le_lem v u := by
      fin_cases k
      exacts [h0, h1, h2', h_eq_hyp_9622]
    exact hlt.ne hk.symm
  refine ⟨h3, ?_, hm⟩
  have e : u 2 = -u 3 + (u 2 + u 3) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, h3]; exact hm'),
    Valuation.map_neg, h3]

theorem combinatorics_graph_eq_lem_5576 {F : Type} [Field F] (v : Valuation F Γ) (u : Fin 4 → F)
    (h3 : v (u 3) = norm_le_lem v u) (matrix_linear_le_lem_662 : max (v (u 0)) (v (u 1)) < norm_le_lem v u) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 v u = max (v (u 0)) (v (u 1)) / norm_le_lem v u := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  rw [min_eq_left (matrix_linear_le_lem_662.le.trans ((le_of_eq h3.symm).trans (le_max_right _ _)))]

theorem combinatorics_graph_eq_lem_2354 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (i j : Fin 4)
    (h3 : v (u 3) = norm_le_lem v u) (matrix_linear_le_lem_662 : max (v (u 0)) (v (u 1)) < norm_le_lem v u)
    (hs : v (u 0 + u 1) = max (v (u 0)) (v (u 1))) :
    v (((u 0 + u 1) * (u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7)) ^ 14 / u 3 ^ 42) =
      (matrix_linear_eq_of_mvpoly_poly_lem_4 v u * pp D v u i j) ^ 14 ∧
    ((v (u 0 + u 1) / norm_le_lem v u) ^ 7 * tensor_liouville_eq_lem D v u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 v u ^ 5) ^ 7 =
      (matrix_linear_eq_of_mvpoly_poly_lem_4 v u * tensor_liouville_eq_lem D v u) ^ 14 := by
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 v u = v (u 0 + u 1) / norm_le_lem v u := by rw [combinatorics_graph_eq_lem_5576 v u h3 matrix_linear_le_lem_662, hs]
  have hN : norm_le_lem v u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have ha : v (u 0 + u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.off 0 1 (by decide))
  have hx : v (u 0 + u 1) / norm_le_lem v u ≠ 0 := div_ne_zero ha hN
  constructor
  · rw [map_div₀, map_pow, map_pow, map_mul, h3, mvpoly_poly_supp_mem_lem_114]
    unfold pp
    rw [div_mul_div_comm, div_pow]
    have h42 : (norm_le_lem v u * norm_le_lem v u ^ 2) ^ 14 = norm_le_lem v u ^ 42 := by
      rw [← pow_succ', ← pow_mul]
    rw [h42]
  · rw [mvpoly_poly_supp_mem_lem_114]
    have h7 : (v (u 0 + u 1) / norm_le_lem v u) ^ 7 =
        (v (u 0 + u 1) / norm_le_lem v u) ^ 2 * (v (u 0 + u 1) / norm_le_lem v u) ^ 5 := pow_add _ 2 5
    rw [h7, mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hx), ← mul_pow, ← pow_mul]

theorem combinatorics_graph_eq_lem_5878 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : CoreArithmeticNs212 p K F D) (d : S.Dir) (u : Fin 4 → F)
    (hu1 : u 1 ≠ 0) (c : K) (hc : S.polynomial_rings_lt_lem_158 (u 0 / u 1 - algebraMap K F c) < 1)
    (matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (u 0) = S.polynomial_rings_lt_lem_158 (u 1)) (IsSumExistsPred28 : S.polynomial_rings_lt_lem_158 (u 1) ≤ S.polynomial_rings_lt_lem_158 (u 0 + u 1)) :
    S.w d (u 0 + u 1) = max (S.w d (u 0)) (S.w d (u 1)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = algebraMap K F c := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = u 0 - a * u 1 := ⟨_, rfl⟩
  have polynomial_rings_lt_lem_106 : a + 1 = algebraMap K F (c + 1) := by rw [ha, map_add, map_one]
  have hp0 : 0 < S.polynomial_rings_lt_lem_158 (u 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu1)
  have he0 : S.polynomial_rings_lt_lem_158 e < S.polynomial_rings_lt_lem_158 (u 1) := by
    have h : e = (u 0 / u 1 - a) * u 1 := by rw [he, sub_mul, div_mul_cancel₀ _ hu1]
    rw [h, map_mul, ha]; exact mul_lt_of_lt_one_left hp0 hc
  have hed : S.w d e < S.w d (u 1) := combinatorics_graph_lt_lem_166 S d _ _ he0
  have ha0 : S.polynomial_rings_lt_lem_158 a = 1 := by
    have h1 : a * u 1 = u 0 - e := by rw [he]; ring
    have h2 : S.polynomial_rings_lt_lem_158 (a * u 1) = S.polynomial_rings_lt_lem_158 (u 1) := by
      rw [h1, Valuation.map_sub_eq_of_lt_left _ (he0.trans_eq matrix_linear_le_lem_662.symm), matrix_linear_le_lem_662]
    rw [map_mul] at h2
    exact mul_right_cancel₀ hp0.ne' (h2.trans (one_mul _).symm)
  have polynomial_rings_eq_lem_496 : 1 ≤ S.polynomial_rings_lt_lem_158 (a + 1) := by
    have h1 : (a + 1) * u 1 = (u 0 + u 1) - e := by rw [he]; ring
    have h2 : S.polynomial_rings_lt_lem_158 ((a + 1) * u 1) = S.polynomial_rings_lt_lem_158 (u 0 + u 1) := by
      rw [h1, Valuation.map_sub_eq_of_lt_left _ (he0.trans_le IsSumExistsPred28)]
    rw [map_mul] at h2
    rw [← mul_le_mul_iff_left₀ hp0, one_mul, h2]; exact IsSumExistsPred28
  have matrix_det_le_of_cont_lem : S.w d a = 1 := by rw [ha, combinatorics_graph_eq_lem_1548 S d c, ← ha, ha0]
  have supp_coeff_le_of_mvpoly_poly_lem_80 : 1 ≤ S.w d (a + 1) := by rw [polynomial_rings_lt_lem_106, combinatorics_graph_eq_lem_1548 S d, ← polynomial_rings_lt_lem_106]; exact polynomial_rings_eq_lem_496
  have h_ne_hyp_312 : S.w d (u 0) = S.w d (u 1) := by
    have h1 : u 0 = a * u 1 + e := by rw [he]; ring
    rw [h1, Valuation.map_add_eq_of_lt_left _ (by rw [map_mul, matrix_det_le_of_cont_lem, one_mul]; exact hed),
      map_mul, matrix_det_le_of_cont_lem, one_mul]
  have hsum : S.w d (u 0 + u 1) = S.w d ((a + 1) * u 1) := by
    have h1 : u 0 + u 1 = (a + 1) * u 1 + e := by rw [he]; ring
    rw [h1, Valuation.map_add_eq_of_lt_left _ (by
      rw [map_mul]; exact hed.trans_le ((one_mul _).symm.le.trans (mul_le_mul_left supp_coeff_le_of_mvpoly_poly_lem_80 _)))]
  apply le_antisymm (Valuation.map_add _ _ _)
  rw [h_ne_hyp_312, max_self, hsum, map_mul]
  exact (one_mul _).symm.le.trans (mul_le_mul_left supp_coeff_le_of_mvpoly_poly_lem_80 _)

theorem combinatorics_graph_prop_lem_262 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (hF0 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0)
    (hF : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d))
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u) (hnn : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (hN : ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 u)
    (h12 : max (S.polynomial_rings_lt_lem_158 (u 0)) (S.polynomial_rings_lt_lem_158 (u 1)) < norm_le_lem S.polynomial_rings_lt_lem_158 u)
    (hnb : ¬ (S.polynomial_rings_lt_lem_158 (u 0) = S.polynomial_rings_lt_lem_158 (u 1) ∧ S.polynomial_rings_lt_lem_158 (u 0) < norm_le_lem S.polynomial_rings_lt_lem_158 u ∧
      ∀ c : K, ¬ S.polynomial_rings_lt_lem_158 (u 0 / u 1 - algebraMap K F c) < 1)) :
    ∃ X : F, S.polynomial_rings_lt_lem_158 X = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u ∧ ∀ d, S.w d X ≤ PolynomialRingsNs1248 D (S.w d) (S.δ d) u := by
  have h_step_hyp_23740 : S.polynomial_rings_lt_lem_158 (u 0) < norm_le_lem S.polynomial_rings_lt_lem_158 u := lt_of_le_of_lt (le_max_left _ _) h12
  have h_le_hyp_9114 : S.polynomial_rings_lt_lem_158 (u 1) < norm_le_lem S.polynomial_rings_lt_lem_158 u := lt_of_le_of_lt (le_max_right _ _) h12
  obtain ⟨h3, -, hm0⟩ := combinatorics_graph_lt_of_sum_lem_14 S.polynomial_rings_lt_lem_158 u hu.eq h_step_hyp_23740 h_le_hyp_9114
  have h_ne_zero_hyp_410 : S.polynomial_rings_lt_lem_158 (u 0) < S.polynomial_rings_lt_lem_158 (u 3) := h_step_hyp_23740.trans_eq h3.symm
  have h13 : S.polynomial_rings_lt_lem_158 (u 1) < S.polynomial_rings_lt_lem_158 (u 3) := h_le_hyp_9114.trans_eq h3.symm
  have IsSumExistsPred28 : S.polynomial_rings_lt_lem_158 (u 1) ≤ S.polynomial_rings_lt_lem_158 (u 0 + u 1) :=
    not_lt.mp fun h => hN ⟨hnn, h, hm0.trans_eq h3.symm⟩
  have hs0 : S.polynomial_rings_lt_lem_158 (u 0 + u 1) = max (S.polynomial_rings_lt_lem_158 (u 0)) (S.polynomial_rings_lt_lem_158 (u 1)) := by
    rcases lt_or_ge (S.polynomial_rings_lt_lem_158 (u 1)) (S.polynomial_rings_lt_lem_158 (u 0)) with h | h
    · rw [Valuation.map_add_eq_of_lt_left _ h, max_eq_left h.le]
    · rw [max_eq_right h]
      exact le_antisymm ((Valuation.map_add _ _ _).trans (max_eq_right h).le) IsSumExistsPred28
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D S.polynomial_rings_lt_lem_158 u c.1 c.2)
  have hep : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u = pp D S.polynomial_rings_lt_lem_158 u c.1 c.2 := hc
  have hT := (hL.2.2.2.2.2 K F D u hu S.polynomial_rings_lt_lem_158 S.δ0 q0 (combinatorics_graph_lt_lem_696 S).1 S.matrix_linear_eq_lem_1908 hF0 polynomial_rings_le_of_mvpoly_poly_lem_152 hnn).2.1 hN
  obtain ⟨abs_sum_le_lem_246, -⟩ := combinatorics_graph_eq_lem_2354 D S.polynomial_rings_lt_lem_158 u hu c.1 c.2 h3 h12 hs0
  refine ⟨((u 0 + u 1) * (u c.1 * u c.2 * artinGaloisDef_26 D (u c.1 / u c.2) ^ 7)) ^ 14 / u 3 ^ 42,
    ?_, fun d => ?_⟩
  · rw [abs_sum_le_lem_246, hT.2, hep]
  have h_eq_hyp_6772 : S.w d (u 3) ≤ norm_le_lem (S.w d) u :=
    Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have core_arithmetic_exists_lem_828 := combinatorics_graph_lt_lem_166 S d _ _ h_ne_zero_hyp_410
  have core_arithmetic_eq_lem_3242 := combinatorics_graph_lt_lem_166 S d _ _ h13
  obtain ⟨h_step_hyp_42088, -, -⟩ :=
    combinatorics_graph_lt_of_sum_lem_14 (S.w d) u hu.eq (core_arithmetic_exists_lem_828.trans_le h_eq_hyp_6772) (core_arithmetic_eq_lem_3242.trans_le h_eq_hyp_6772)
  have h_step_hyp_25670 : max (S.w d (u 0)) (S.w d (u 1)) < norm_le_lem (S.w d) u := (max_lt core_arithmetic_exists_lem_828 core_arithmetic_eq_lem_3242).trans_eq h_step_hyp_42088
  have artin_galois_eq_lem_3870 : S.w d (u 0 + u 1) = max (S.w d (u 0)) (S.w d (u 1)) := by
    rcases lt_trichotomy (S.polynomial_rings_lt_lem_158 (u 0)) (S.polynomial_rings_lt_lem_158 (u 1)) with h | h | h
    · have h' := combinatorics_graph_lt_lem_166 S d _ _ h
      rw [Valuation.map_add_eq_of_lt_right _ h', max_eq_right h'.le]
    · obtain ⟨c0, hc0⟩ : ∃ c : K, S.polynomial_rings_lt_lem_158 (u 0 / u 1 - algebraMap K F c) < 1 := by
        by_contra coeff_ne_zero_of_val_lem
        push Not at coeff_ne_zero_of_val_lem
        exact hnb ⟨h, h_step_hyp_23740, fun c => not_lt.mpr (coeff_ne_zero_of_val_lem c)⟩
      exact combinatorics_graph_eq_lem_5878 S d u (hu.ne 1) c0 hc0 h IsSumExistsPred28
    · have h' := combinatorics_graph_lt_lem_166 S d _ _ h
      rw [Valuation.map_add_eq_of_lt_left _ h', max_eq_left h'.le]
  obtain ⟨h_eq_hyp_6104, core_arithmetic_eq_lem_1284⟩ := combinatorics_graph_eq_lem_2354 D (S.w d) u hu c.1 c.2 h_step_hyp_42088 h_step_hyp_25670 artin_galois_eq_lem_3870
  obtain ⟨h_step_hyp_33862, -, -⟩ := combinatorics_graph_lt_lem_8 hL u hu S q0 q hB hF0 hF hnn d
  have hpp : pp D (S.w d) u c.1 c.2 ≤ tensor_liouville_eq_lem D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ c)
  rw [h_eq_hyp_6104, h_step_hyp_33862]
  unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
  refine le_max_of_le_left (le_max_of_le_right (le_of_le_of_eq ?_ core_arithmetic_eq_lem_1284.symm))
  exact pow_le_pow_left' (mul_le_mul_right hpp _) 14

theorem combinatorics_graph_eq_lem_5824 {ι : Type} [Fintype ι] (f : ι → Γ) (σ : Perm ι) :
    Finset.univ.sup (f ∘ σ) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := f ∘ σ) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem combinatorics_graph_eq_lem_5032 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_le_lem w (u ∘ σ) = norm_le_lem w u :=
  combinatorics_graph_eq_lem_5824 (fun i => w (u i)) σ

theorem combinatorics_graph_eq_lem_1336 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [combinatorics_graph_eq_lem_5032]; rfl

theorem combinatorics_graph_eq_lem_5166 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : tensor_liouville_eq_lem D w (u ∘ σ) = tensor_liouville_eq_lem D w u := by
  unfold tensor_liouville_eq_lem
  simp only [combinatorics_graph_eq_lem_1336]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using h

theorem combinatorics_graph_eq_lem_1952 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) :
    polynomial_rings_eq_lem_2 D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = polynomial_rings_eq_lem_2 D w u := by
  unfold polynomial_rings_eq_lem_2
  rw [combinatorics_graph_eq_lem_1336, combinatorics_graph_eq_lem_1336]
  have s0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have s1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have s2 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 2 = 0 := by decide
  have witt_subspace_eq_lem_2272 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  rw [s0, s1, s2, witt_subspace_eq_lem_2272]
  exact max_comm _ _

theorem combinatorics_graph_iff_lem_158 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) :
    MatrixLinearExpansionNs D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) ↔ MatrixLinearExpansionNs D w u := by
  have hs : u 2 + u 3 = -(u 0 + u 1) := by
    have h := hu.eq
    simp only [Fin.sum_univ_four] at h
    linear_combination h
  have s0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have s1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have witt_subspace_eq_lem_2272 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  unfold MatrixLinearExpansionNs
  rw [combinatorics_graph_eq_lem_1952, combinatorics_graph_eq_lem_5166]
  simp only [Function.comp_apply, s0, s1, witt_subspace_eq_lem_2272]
  rw [hs, Valuation.map_neg]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨a, c, b⟩
  · rintro ⟨a, b, c⟩; exact ⟨a, c, b⟩

theorem combinatorics_graph_eq_lem_4238 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D)
    (q0 : F → F) (hF0 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0) :
    (AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u → AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)))) ∧
    ∀ w : Valuation F Γ, norm_le_lem w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = norm_le_lem w u ∧
      polynomial_rings_eq_lem_2 D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = polynomial_rings_eq_lem_2 D w u ∧ tensor_liouville_eq_lem D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = tensor_liouville_eq_lem D w u ∧
      (MatrixLinearExpansionNs D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) ↔ MatrixLinearExpansionNs D w u) := by
  refine ⟨fun polynomial_rings_le_of_mvpoly_poly_lem_152 => ?_, fun w => ⟨combinatorics_graph_eq_lem_5032 w u _, combinatorics_graph_eq_lem_1952 D w u,
    combinatorics_graph_eq_lem_5166 D w u _, combinatorics_graph_iff_lem_158 u hu w⟩⟩
  have hR : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u :=
    (hL.2.1 K F D u hu S.polynomial_rings_lt_lem_158 S.δ0 q0 (combinatorics_graph_lt_lem_696 S).1 S.matrix_linear_eq_lem_1908 hF0).2.1 _
  unfold AbelianHeightsNs112 at polynomial_rings_le_of_mvpoly_poly_lem_152 ⊢
  intro τ E hE
  have hc : (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) ∘ ⇑τ = u ∘ ⇑((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) * τ) := by
    rw [Equiv.Perm.coe_mul]; rfl
  rw [hc] at hE ⊢
  rw [hR]
  exact polynomial_rings_le_of_mvpoly_poly_lem_152 _ E hE

theorem combinatorics_graph_eq_lem_4800 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    artinGaloisDef_26 D (g / h) = artinGaloisDef_26 D g - artinGaloisDef_26 D h := by
  have e := D.leibniz (g / h) h
  rw [div_mul_cancel₀ g hh] at e
  simp only [smul_eq_mul] at e
  unfold artinGaloisDef_26
  rw [e]
  field_simp
  ring

theorem combinatorics_graph_prop_lem_426 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (hF0 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0)
    (hF : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d))
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u) (hnn : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u)
    (matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (u 0) = S.polynomial_rings_lt_lem_158 (u 1)) (h_step_hyp_23740 : S.polynomial_rings_lt_lem_158 (u 0) < norm_le_lem S.polynomial_rings_lt_lem_158 u)
    (hres : ∀ c : K, ¬ S.polynomial_rings_lt_lem_158 (u 0 / u 1 - algebraMap K F c) < 1) :
    ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 u ∧ S.polynomial_rings_lt_lem_158 (u 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u ∧ S.polynomial_rings_lt_lem_158 (u 2) = norm_le_lem S.polynomial_rings_lt_lem_158 u ∧
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 0 / u 1)) < S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ∧ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u = pp D S.polynomial_rings_lt_lem_158 u 1 3 ∧
      S.polynomial_rings_lt_lem_158 ((artinGaloisDef_26 D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2) ^ 14) = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
  have coeff_ne_zero_of_val_lem := hu.ne
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := (combinatorics_graph_lt_lem_696 S).1
  obtain ⟨val_fld_5822, val_fld_6406, -⟩ := hL.2.2.2.2.2 K F D u hu S.polynomial_rings_lt_lem_158 S.δ0 q0 h2 S.matrix_linear_eq_lem_1908 hF0 polynomial_rings_le_of_mvpoly_poly_lem_152 hnn
  have h_step_hyp_44948 : S.polynomial_rings_lt_lem_158 (u 0 + u 1) = S.polynomial_rings_lt_lem_158 (u 1) := by
    have hc := hres (-1)
    rw [map_neg, map_one, sub_neg_eq_add] at hc
    have e : u 0 / u 1 + 1 = (u 0 + u 1) / u 1 := by field_simp [coeff_ne_zero_of_val_lem 1]
    rw [e, map_div₀] at hc
    refine le_antisymm ((S.polynomial_rings_lt_lem_158.map_add _ _).trans (by rw [matrix_linear_le_lem_662, max_self])) (not_lt.mp fun h => hc ?_)
    have h1 : S.polynomial_rings_lt_lem_158 (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem 1)
    calc S.polynomial_rings_lt_lem_158 (u 0 + u 1) / S.polynomial_rings_lt_lem_158 (u 1) < S.polynomial_rings_lt_lem_158 (u 1) / S.polynomial_rings_lt_lem_158 (u 1) :=
          div_lt_div_of_pos_right h (zero_lt_iff.mpr h1)
      _ = 1 := div_self h1
  have hN : ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 u := fun h => (lt_irrefl _ (h_step_hyp_44948 ▸ h.2.1))
  obtain ⟨h_step_hyp_51922, h_eq_hyp_1778⟩ := val_fld_6406 hN
  obtain ⟨i0, -, matrix_linear_eq_zero_lem_1390⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.polynomial_rings_lt_lem_158 (u i))
  have h_le_hyp_9114 : S.polynomial_rings_lt_lem_158 (u 1) < norm_le_lem S.polynomial_rings_lt_lem_158 u := matrix_linear_le_lem_662 ▸ h_step_hyp_23740
  have h23 : S.polynomial_rings_lt_lem_158 (u 2 + u 3) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    have e : u 2 + u 3 = -(u 0 + u 1) := by
      have := hu.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
    rw [e, Valuation.map_neg, h_step_hyp_44948]; exact h_le_hyp_9114
  have h_mem_hyp_2742 : (Finset.univ.sup fun i => S.polynomial_rings_lt_lem_158 (u i)) = norm_le_lem S.polynomial_rings_lt_lem_158 u := rfl
  rw [h_mem_hyp_2742] at matrix_linear_eq_zero_lem_1390
  have h_le_hyp_4616 : S.polynomial_rings_lt_lem_158 (u 2) = norm_le_lem S.polynomial_rings_lt_lem_158 u ∧ S.polynomial_rings_lt_lem_158 (u 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    fin_cases i0 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at matrix_linear_eq_zero_lem_1390
    · exact absurd matrix_linear_eq_zero_lem_1390 (ne_of_gt h_step_hyp_23740)
    · exact absurd matrix_linear_eq_zero_lem_1390 (ne_of_gt h_le_hyp_9114)
    · refine ⟨matrix_linear_eq_zero_lem_1390.symm, ?_⟩
      have e : u 3 = -u 2 + (u 2 + u 3) := by ring
      rw [e, S.polynomial_rings_lt_lem_158.map_add_eq_of_lt_left (by rw [Valuation.map_neg, ← matrix_linear_eq_zero_lem_1390]; exact h23),
        Valuation.map_neg, ← matrix_linear_eq_zero_lem_1390]
    · refine ⟨?_, matrix_linear_eq_zero_lem_1390.symm⟩
      have e : u 2 = -u 3 + (u 2 + u 3) := by ring
      rw [e, S.polynomial_rings_lt_lem_158.map_add_eq_of_lt_left (by rw [Valuation.map_neg, ← matrix_linear_eq_zero_lem_1390]; exact h23),
        Valuation.map_neg, ← matrix_linear_eq_zero_lem_1390]
  obtain ⟨hu2, hu3⟩ := h_le_hyp_4616
  have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := by rw [← hu3]; exact (Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem 3)
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u = S.polynomial_rings_lt_lem_158 (u 1) / norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4; rw [matrix_linear_le_lem_662, max_self, hu2, hu3, max_self, min_eq_left h_le_hyp_9114.le]
  have hom : ∀ i j, artinGaloisDef_26 D (u i / u j) = artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u j) := fun i j =>
    combinatorics_graph_eq_lem_4800 D (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j)
  have hpp : ∀ i j, pp D S.polynomial_rings_lt_lem_158 u i j =
      S.polynomial_rings_lt_lem_158 (u i) * S.polynomial_rings_lt_lem_158 (u j) * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u j)) ^ 7 / norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 2 := by
    intro i j; unfold pp; rw [hom, map_mul, map_mul, map_pow]
  set x := S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 0) - artinGaloisDef_26 D (u 1)) with hx
  set y := S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2) - artinGaloisDef_26 D (u 3)) with hy
  set m := S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3)) with hm
  set Q := max m (max x y) with hQ
  have val_fld_4420 : ∀ i, S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u 3)) ≤ Q := by
    intro i
    fin_cases i
    · have e : artinGaloisDef_26 D (u 0) - artinGaloisDef_26 D (u 3) = (artinGaloisDef_26 D (u 0) - artinGaloisDef_26 D (u 1)) + (artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3)) := by
        ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e]
      exact S.polynomial_rings_lt_lem_158.map_add_le ((le_max_left x y).trans (le_max_right _ _)) (le_max_left _ _)
    · exact le_max_left _ _
    · exact (le_max_right x y).trans (le_max_right _ _)
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, map_zero]; exact zero_le
  have h_step_hyp_33026 : ∀ i j, S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u j)) ≤ Q := by
    intro i j
    have e : artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u j) =
        (artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u 3)) - (artinGaloisDef_26 D (u j) - artinGaloisDef_26 D (u 3)) := by ring
    rw [e]; exact S.polynomial_rings_lt_lem_158.map_sub_le (val_fld_4420 i) (val_fld_4420 j)
  have h_step_hyp_10702 : ∀ i j, S.polynomial_rings_lt_lem_158 (u i) * S.polynomial_rings_lt_lem_158 (u j) = S.polynomial_rings_lt_lem_158 (u 1) * norm_le_lem S.polynomial_rings_lt_lem_158 u →
      pp D S.polynomial_rings_lt_lem_158 u i j = matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u j)) ^ 7 := by
    intro i j h
    rw [hpp, h, mvpoly_poly_supp_mem_lem_114, mul_div_right_comm, sq, mul_div_mul_right _ _ val_fld_4070]
  have hdiag : ∀ i, pp D S.polynomial_rings_lt_lem_158 u i i = 0 := by
    intro i; rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero, zero_div]
  have hswap : ∀ i j, pp D S.polynomial_rings_lt_lem_158 u i j = pp D S.polynomial_rings_lt_lem_158 u j i := by
    intro i j; rw [hpp, hpp, S.polynomial_rings_lt_lem_158.map_sub_swap, mul_comm (S.polynomial_rings_lt_lem_158 (u i))]
  have hb01 : pp D S.polynomial_rings_lt_lem_158 u 0 1 ≤ max (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u) (matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u * Q ^ 7) :=
    le_max_of_le_left (le_max_left _ _)
  have h_step_hyp_55124 : pp D S.polynomial_rings_lt_lem_158 u 2 3 ≤ max (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u) (matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u * Q ^ 7) :=
    le_max_of_le_left (le_max_right _ _)
  have hbc : ∀ i j, S.polynomial_rings_lt_lem_158 (u i) * S.polynomial_rings_lt_lem_158 (u j) = S.polynomial_rings_lt_lem_158 (u 1) * norm_le_lem S.polynomial_rings_lt_lem_158 u →
      pp D S.polynomial_rings_lt_lem_158 u i j ≤ max (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u) (matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u * Q ^ 7) := by
    intro i j h
    rw [h_step_hyp_10702 i j h]
    exact le_max_of_le_right (mul_le_mul_right (pow_le_pow_left₀ zero_le (h_step_hyp_33026 i j) 7) _)
  have hbound : ∀ i j, pp D S.polynomial_rings_lt_lem_158 u i j ≤ max (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u) (matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u * Q ^ 7) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    all_goals first
      | (rw [hdiag]; exact zero_le)
      | exact hb01
      | exact h_step_hyp_55124
      | (rw [hswap]; exact hb01)
      | (rw [hswap]; exact h_step_hyp_55124)
      | exact hbc _ _ (by simp only [matrix_linear_le_lem_662, hu2, hu3, mul_comm])
  have h_step_hyp_61830 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u * Q ^ 7 := by
    have h' : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ≤ max (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u) (matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u * Q ^ 7) :=
      Finset.sup_le (s := Finset.univ) (f := fun c : Fin 4 × Fin 4 => pp D S.polynomial_rings_lt_lem_158 u c.1 c.2)
        (fun c _ => hbound c.1 c.2)
    rcases le_max_iff.mp h' with h'' | h''
    · exact absurd h'' (not_le.mpr hnn)
    · exact h''
  have h_le_hyp_5540 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u ^ 2 ≤ 1 := by rw [sq]; exact mul_le_one' h_step_hyp_51922.le h_step_hyp_51922.le
  have h_eq_hyp_9676 : x ^ 7 < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u := by
    by_contra h; rw [not_lt] at h
    have h_step_hyp_40084 : pp D S.polynomial_rings_lt_lem_158 u 0 1 = matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u ^ 2 * x ^ 7 := by
      rw [hx, hpp, matrix_linear_le_lem_662, mvpoly_poly_supp_mem_lem_114, div_pow, ← sq, mul_div_right_comm]
    have : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u ^ 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ≤ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u :=
      (mul_le_mul_right h _).trans (h_step_hyp_40084 ▸ le_max_left _ _)
    exact absurd val_fld_5822 (not_lt.mpr this)
  have h_le_hyp_7354 : y ^ 7 < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u := by
    have h_step_hyp_38508 : pp D S.polynomial_rings_lt_lem_158 u 2 3 = y ^ 7 := by
      rw [hy, hpp, hu2, hu3, ← sq, mul_div_right_comm, div_self (pow_ne_zero 2 val_fld_4070), one_mul]
    calc y ^ 7 = pp D S.polynomial_rings_lt_lem_158 u 2 3 := h_step_hyp_38508.symm
      _ ≤ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u := le_max_right _ _
      _ < matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u ^ 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u := val_fld_5822
      _ ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u := mul_le_of_le_one_left' h_le_hyp_5540
  have h_le_hyp_12574 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u * Q ^ 7 ≤ Q ^ 7 := mul_le_of_le_one_left' h_step_hyp_51922.le
  have h_lt_hyp_1004 : max x y < m := by
    by_contra h; rw [not_lt] at h
    have hQ' : Q ≤ max x y := max_le h le_rfl
    rcases le_max_iff.mp hQ' with h' | h'
    · exact absurd (h_step_hyp_61830.trans (h_le_hyp_12574.trans (pow_le_pow_left₀ zero_le h' 7))) (not_le.mpr h_eq_hyp_9676)
    · exact absurd (h_step_hyp_61830.trans (h_le_hyp_12574.trans (pow_le_pow_left₀ zero_le h' 7))) (not_le.mpr h_le_hyp_7354)
  have h_eq_hyp_5318 : Q = m := max_eq_left h_lt_hyp_1004.le
  have h_step_hyp_58690 : pp D S.polynomial_rings_lt_lem_158 u 1 3 = matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u * m ^ 7 := h_step_hyp_10702 1 3 (by rw [hu3])
  have hep : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u = pp D S.polynomial_rings_lt_lem_158 u 1 3 := by
    refine le_antisymm ?_ ?_
    · rw [h_step_hyp_58690, ← h_eq_hyp_5318]; exact h_step_hyp_61830
    · exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.polynomial_rings_lt_lem_158 u c.1 c.2)
        (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
  refine ⟨hN, hu3, hu2, ?_, hep, ?_⟩
  · rw [hom, hom, ← hx, ← hm]; exact (le_max_left x y).trans_lt h_lt_hyp_1004
  · rw [h_eq_hyp_1778, hep, h_step_hyp_58690, map_pow, map_mul, map_pow, map_pow, map_div₀, h_step_hyp_44948, hu3, ← mvpoly_poly_supp_mem_lem_114, hom,
      ← hm]
    congr 1
    rw [sq]
    ac_rfl

theorem combinatorics_graph_eq_lem_4104 (A m o : Γ) (hA : A ≠ 0) :
    m * A * o ^ 7 / A ^ 2 = m / A * o ^ 7 := by
  rw [div_eq_iff (pow_ne_zero 2 hA), eq_comm]
  have h : m / A * o ^ 7 * A ^ 2 = m * A * o ^ 7 * (A⁻¹ * A) := by
    rw [div_eq_mul_inv, pow_two]; ac_rfl
  rw [h, inv_mul_cancel₀ hA, mul_one]

theorem combinatorics_graph_ne_zero_lem_118 (o r : Γ) : (o ^ 7 * r ^ 2) ^ 2 * r ^ 5 = (r * o ^ 7) ^ 2 * r ^ 7 := by
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem combinatorics_graph_le_lem_1814 (o r e c : Γ) (hc : c ≠ 0) (he : r * o ^ 7 ≤ e) (h_step_hyp_41694 : c ≤ r) :
    (o ^ 7 * r ^ 2) ^ 14 ≤ (r ^ 7 * e ^ 2 / c ^ 5) ^ 7 := by
  have h : (o ^ 7 * r ^ 2) ^ 2 ≤ r ^ 7 * e ^ 2 / c ^ 5 := by
    rw [le_div_iff₀ (pow_pos (zero_lt_iff.mpr hc) 5)]
    calc (o ^ 7 * r ^ 2) ^ 2 * c ^ 5 ≤ (o ^ 7 * r ^ 2) ^ 2 * r ^ 5 :=
          mul_le_mul_right (pow_le_pow_left' h_step_hyp_41694 5) _
      _ = (r * o ^ 7) ^ 2 * r ^ 7 := combinatorics_graph_ne_zero_lem_118 o r
      _ ≤ e ^ 2 * r ^ 7 := mul_le_mul_left (pow_le_pow_left' he 2) _
      _ = r ^ 7 * e ^ 2 := mul_comm _ _
  calc (o ^ 7 * r ^ 2) ^ 14 = ((o ^ 7 * r ^ 2) ^ 2) ^ 7 := by rw [← pow_mul]
    _ ≤ (r ^ 7 * e ^ 2 / c ^ 5) ^ 7 := pow_le_pow_left' h 7

theorem combinatorics_graph_eq_lem_2364 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    artinGaloisDef_26 D (a / c) = artinGaloisDef_26 D (a / b) + artinGaloisDef_26 D (b / c) := by
  have hab : a / c = a / b * (b / c) := by field_simp
  have h1 : a / b ≠ 0 := div_ne_zero ha hb
  have h2 : b / c ≠ 0 := div_ne_zero hb hc
  unfold artinGaloisDef_26
  rw [hab, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring


theorem combinatorics_graph_prop_lem_718 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (hF0 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0)
    (hF : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d))
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u) (hnn : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u)
    (matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (u 0) = S.polynomial_rings_lt_lem_158 (u 1)) (h_step_hyp_23740 : S.polynomial_rings_lt_lem_158 (u 0) < norm_le_lem S.polynomial_rings_lt_lem_158 u)
    (hres : ∀ c : K, ¬ S.polynomial_rings_lt_lem_158 (u 0 / u 1 - algebraMap K F c) < 1) (d : S.Dir) (hd : ¬ S.w d (u 0 + u 1) < S.w d (u 1)) :
    S.w d ((artinGaloisDef_26 D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2) ^ 14) ≤ PolynomialRingsNs1248 D (S.w d) (S.δ d) u := by
  obtain ⟨-, h3, h2, hom, -, -⟩ :=
    combinatorics_graph_prop_lem_426 hL u hu S q0 q hB hF0 hF polynomial_rings_le_of_mvpoly_poly_lem_152 hnn matrix_linear_le_lem_662 h_step_hyp_23740 hres
  rw [(combinatorics_graph_lt_lem_8 hL u hu S q0 q hB hF0 hF hnn d).1]
  have coeff_ne_zero_of_val_lem := hu.ne
  have hs0 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_ne_zero_hyp_410 : S.w d (u 0) < S.w d (u 3) := combinatorics_graph_lt_lem_166 S d _ _ (by rw [h3]; exact h_step_hyp_23740)
  have h13 : S.w d (u 1) < S.w d (u 3) :=
    combinatorics_graph_lt_lem_166 S d _ _ (by rw [h3, ← matrix_linear_le_lem_662]; exact h_step_hyp_23740)
  have h_ne_hyp_266 : S.w d (u 0) < S.w d (u 2) := combinatorics_graph_lt_lem_166 S d _ _ (by rw [h2]; exact h_step_hyp_23740)
  have h12 : S.w d (u 1) < S.w d (u 2) :=
    combinatorics_graph_lt_lem_166 S d _ _ (by rw [h2, ← matrix_linear_le_lem_662]; exact h_step_hyp_23740)
  have h_step_hyp_40234 : S.w d (u 0 + u 1) = max (S.w d (u 0)) (S.w d (u 1)) := by
    rcases lt_trichotomy (S.w d (u 0)) (S.w d (u 1)) with h | h | h
    · rw [(S.w d).map_add_eq_of_lt_right h, max_eq_right h.le]
    · exact le_antisymm ((S.w d).map_add _ _) (by rw [max_eq_right h.le]; exact not_lt.mp hd)
    · rw [(S.w d).map_add_eq_of_lt_left h, max_eq_left h.le]
  have h_le_hyp_13608 : S.w d (u 0 + u 1) < S.w d (u 3) := by rw [h_step_hyp_40234]; exact max_lt h_ne_zero_hyp_410 h13
  have det_eq_lem_132 : S.w d (u 0 + u 1) < S.w d (u 2) := by rw [h_step_hyp_40234]; exact max_lt h_ne_hyp_266 h12
  have h23 : S.w d (u 2) = S.w d (u 3) := by
    have he : u 2 + u 3 = -(u 0 + u 1) := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    by_contra h23
    rcases lt_or_gt_of_ne h23 with h | h
    · have h' := (S.w d).map_add_eq_of_lt_right h
      rw [he, Valuation.map_neg] at h'
      exact h_le_hyp_13608.ne h'
    · have h' := (S.w d).map_add_eq_of_lt_left h
      rw [he, Valuation.map_neg] at h'
      exact det_eq_lem_132.ne h'
  have hA : norm_le_lem (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact h_ne_zero_hyp_410.le
      · exact h13.le
      · exact h23.le
      · exact le_rfl
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hu3 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem 3)
  have h_step_hyp_27262 : S.w d (artinGaloisDef_26 D (u 0 / u 3)) = S.w d (artinGaloisDef_26 D (u 1 / u 3)) := by
    rw [combinatorics_graph_eq_lem_2364 D (u 0) (u 1) (u 3) (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)]
    exact (S.w d).map_add_eq_of_lt_right (combinatorics_graph_lt_lem_166 S d _ _ hom)
  have hpp : ∃ i, S.w d (u i) = S.w d (u 0 + u 1) ∧
      S.w d (artinGaloisDef_26 D (u i / u 3)) = S.w d (artinGaloisDef_26 D (u 1 / u 3)) := by
    rcases le_or_gt (S.w d (u 0)) (S.w d (u 1)) with h | h
    · exact ⟨1, by rw [h_step_hyp_40234, max_eq_right h], rfl⟩
    · exact ⟨0, by rw [h_step_hyp_40234, max_eq_left h.le], h_step_hyp_27262⟩
  have hep : S.w d (u 0 + u 1) / S.w d (u 3) * S.w d (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 ≤
      tensor_liouville_eq_lem D (S.w d) u := by
    obtain ⟨i, hi1, norm_le_lem_352⟩ := hpp
    have hle : pp D (S.w d) u i 3 ≤ tensor_liouville_eq_lem D (S.w d) u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ (i, 3))
    refine le_of_eq_of_le ?_ hle
    rw [← combinatorics_graph_eq_lem_4104 _ _ _ hu3]
    simp only [pp, map_mul, map_pow, hi1, norm_le_lem_352, hA]
  have hpos : 0 < min (max (S.w d (u 0)) (S.w d (u 1))) (max (S.w d (u 2)) (S.w d (u 3))) :=
    lt_min (lt_of_le_of_lt' (le_max_right _ _)
        (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem 1))))
      (lt_of_le_of_lt' (le_max_right _ _) (zero_lt_iff.mpr hu3))
  have h_ne_zero_hyp_1824 : matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) u ≠ 0 := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [hA]
    exact div_ne_zero hpos.ne' hu3
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) u ≤ S.w d (u 0 + u 1) / S.w d (u 3) := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [hA, ← h_step_hyp_40234]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.mpr hu3)).mpr (min_le_left _ _)
  rw [Arithmetic2.LevelSeven.combinatoricsGraphDef_342]
  refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
  simp only [map_pow, map_mul, map_div₀]
  rw [hA]
  exact combinatorics_graph_le_lem_1814 _ _ _ _ h_ne_zero_hyp_1824 hep mvpoly_poly_supp_mem_lem_114

theorem combinatorics_graph_lt_lem_566 {a b c : Γ} (hc : c ≠ 0) (h : a < b) : c * a < c * b := by
  by_contra hh
  push Not at hh
  have := mul_le_mul_right hh c⁻¹
  rw [inv_mul_cancel_left₀ hc, inv_mul_cancel_left₀ hc] at this
  exact absurd this (not_le.mpr h)

theorem combinatorics_graph_lt_lem_230 {a b c : Γ} (h : a * c < b * c) : a < b := by
  by_contra hh
  push Not at hh
  exact absurd (mul_le_mul_left hh c) (not_le.mpr h)

theorem combinatorics_graph_ne_zero_lem_40 {a b : Γ} (h : a < b) : a ^ 2 < b ^ 2 := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rw [pow_two, pow_two]
  exact lt_of_le_of_lt (mul_le_mul_left h.le a) (combinatorics_graph_lt_lem_566 hb h)

theorem combinatorics_graph_ne_zero_lem_364 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) :=
  inv_eq_of_mul_eq_one_right (by rw [artin_galois_eq_lem_122, exp_norm_eq_lem]; congr 1 <;> ring)

theorem combinatorics_graph_lt_lem_530 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a < b) (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 a = IsPolynomialRingsIffPred48 b) :
    matrixLinearDef_900 a < matrixLinearDef_900 b := by
  obtain ⟨x, k, rfl⟩ := submodule_inj_eq_lem a ha
  obtain ⟨y, j, rfl⟩ := submodule_inj_eq_lem b hb
  simp only [artin_galois_ne_zero_lem_282, neg_inj] at matrix_linear_eq_lem_1488
  subst matrix_linear_eq_lem_1488
  simp only [artin_galois_eq_lem_9110]
  by_contra hc
  push Not at hc
  exact absurd ((artin_galois_iff_lem_486 y x k k).mpr (hc.lt_or_eq.imp id fun e => ⟨e, le_rfl⟩)) (not_le.mpr h)

theorem combinatorics_graph_eq_lem_3060 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (x y : F) : sum_eq_lem_32 D δ q x y = sum_eq_lem_32 D δ q y x := by
  simp only [sum_eq_lem_32, combinatoricsGraphDef_306, symbol]; ring

theorem combinatorics_graph_eq_lem_420 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := by
  simp only [artinGaloisDef_26, map_neg, neg_div_neg_eq]

theorem combinatorics_graph_eq_lem_4668 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    artinGaloisDef_26 D (x * y) = artinGaloisDef_26 D x + artinGaloisDef_26 D y := by
  simp only [artinGaloisDef_26, Derivation.leibniz, smul_eq_mul]; field_simp; ring

theorem combinatorics_graph_eq_lem_1988 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    combinatoricsGraphDef_306 D δ x y = δ x / (2 * x) * artinGaloisDef_26 D y - δ y / (2 * y) * artinGaloisDef_26 D x := by
  simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26]; field_simp

theorem combinatorics_graph_eq_zero_lem_472 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (ha : ConvexMeasureNs14 2 w δ) :
    δ 0 = 0 := by
  have := ha.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
  exact (Valuation.zero_iff _).mp (le_antisymm this zero_le)

theorem combinatorics_graph_le_lem_2472 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (ha : ConvexMeasureNs14 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have := ha.mul 1 1
  simp only [mul_one, one_mul, map_one] at this
  rwa [sub_self, zero_sub, Valuation.map_neg] at this

theorem combinatorics_graph_le_lem_1350 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : ConvexMeasureNs14 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 := combinatorics_graph_eq_zero_lem_472 ha
  have h1 := combinatorics_graph_le_lem_2472 ha
  have := ha.add 1 (-1)
  rw [add_neg_cancel, h0, map_one, Valuation.map_neg, map_one, max_self, mul_one] at this
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le _ (by rwa [Valuation.map_neg]) h1

theorem combinatorics_graph_le_lem_3188 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : ConvexMeasureNs14 2 w δ) (h : F) (hh : w h ≤ 1) : w (δ (1 + h) - δ h) ≤ w 2 := by
  have := ha.add 1 h
  rw [map_one, max_eq_left hh, mul_one] at this
  have e : δ (1 + h) - δ h = (δ (1 + h) - δ 1 - δ h) + δ 1 := by ring
  rw [e]
  exact Valuation.map_add_le _ this (combinatorics_graph_le_lem_2472 ha)

theorem combinatorics_graph_le_lem_718 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (2 * (x * y)) - δ x / (2 * x) - δ y / (2 * y)) ≤ 1 := by
  have e : δ (x * y) / (2 * (x * y)) - δ x / (2 * x) - δ y / (2 * y) =
      (δ (x * y) - x * δ y - y * δ x) / (2 * (x * y)) := by field_simp; ring
  have hd : w (2 * (x * y)) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (mul_ne_zero h2 (mul_ne_zero hx hy))
  rw [e, map_div₀, div_le_one₀ (zero_lt_iff.mpr hd), map_mul, map_mul]
  exact ha.mul x y

theorem combinatorics_graph_prop_lem_1324 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ q : F → F) (hap : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q)
    (h_eq_hyp_7568 : ∀ x y z : F, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      w (sum_eq_lem_32 D δ q (x * z) y - sum_eq_lem_32 D δ q x y - sum_eq_lem_32 D δ q z y) ≤
        w 2 * max (size D w δ x y) (size D w δ z y) ^ 2 ∧
      w (sum_eq_lem_32 D δ q (-1) y - artinGaloisDef_26 D y ^ 2) ≤ w 2 * w (artinGaloisDef_26 D y) ^ 2 ∧
      w (sum_eq_lem_32 D δ q y y - artinGaloisDef_26 D y ^ 2) ≤ w 2 * w (artinGaloisDef_26 D y) ^ 2 ∧ (w y ≤ 1 → w (1 + y) = 1 →
        w ((1 + y) ^ 2 * sum_eq_lem_32 D δ q x (1 + y) - y ^ 2 * sum_eq_lem_32 D δ q x y -
          y * artinGaloisDef_26 D x * (artinGaloisDef_26 D y - artinGaloisDef_26 D x)) ≤
          w 2 * max (w (combinatoricsGraphDef_306 D δ x (1 + y))) (w (artinGaloisDef_26 D x)) * w (artinGaloisDef_26 D x)))
    (U h : F) (hU : U ≠ 0) (hh : h ≠ 0) (h2 : (2 : F) ≠ 0) (h_step_hyp_26740 : w h < 1)
    (h_step_hyp_14892 : w (1 + h) = 1) (hla : artinGaloisDef_26 D U ≠ 0) (h2h : w 2 < w h)
    (hD1 : w (D h) * w (artinGaloisDef_26 D U) < w h * w (artinGaloisDef_26 D U) ^ 2)
    (val_fld_5152 : w (D h) ^ 2 < w h * w (artinGaloisDef_26 D U) ^ 2)
    (hneg : w h * w (combinatoricsGraphDef_306 D δ U (h * -U)) ^ 2 < w (artinGaloisDef_26 D U) ^ 2) :
    w (sum_eq_lem_32 D δ q (-U) (U * (1 + h))) = w h * w (artinGaloisDef_26 D U) ^ 2 := by
  have h_step_hyp_18508 : w h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have h_step_hyp_60230 : w (artinGaloisDef_26 D U) ≠ 0 := (Valuation.ne_zero_iff _).mpr hla
  have h_ne_zero_hyp_1464 : (1 + h) ≠ 0 := by
    intro e; rw [e, map_zero] at h_step_hyp_14892; exact zero_ne_one h_step_hyp_14892
  have h_ne_zero_hyp_902 : -U ≠ 0 := neg_ne_zero.mpr hU
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h_le_hyp_13760 : w h ≤ 1 := h_step_hyp_26740.le
  have core_arithmetic_exists_lem_718 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : w h * w (artinGaloisDef_26 D U) ^ 2 ≤ w (artinGaloisDef_26 D U) ^ 2 := mul_le_of_le_one_left' h_le_hyp_13760
  have h_discr_eq_hyp_4 : w (D h) ≤ w (artinGaloisDef_26 D U) :=
    (lt_of_pow_lt_pow_left' 2 (val_fld_5152.trans_le polynomial_rings_mem_of_mvpoly_poly_lem_170)).le
  have h_ne_zero_hyp_236 : w 2 * w (artinGaloisDef_26 D U) ^ 2 < w h * w (artinGaloisDef_26 D U) ^ 2 := by
    have := combinatorics_graph_lt_lem_566 (pow_ne_zero 2 h_step_hyp_60230) h2h
    rwa [mul_comm _ (w 2), mul_comm _ (w h)] at this
  have h_step_hyp_32114 : w h ^ 2 * w (artinGaloisDef_26 D U) ^ 2 < w h * w (artinGaloisDef_26 D U) ^ 2 := by
    have := combinatorics_graph_lt_lem_566 (mul_ne_zero h_step_hyp_18508 (pow_ne_zero 2 h_step_hyp_60230)) h_step_hyp_26740
    rw [mul_one] at this
    calc w h ^ 2 * w (artinGaloisDef_26 D U) ^ 2 = w h * w (artinGaloisDef_26 D U) ^ 2 * w h := by rw [pow_two (w h)]; ac_rfl
      _ < _ := this
  have hj : w (h * combinatoricsGraphDef_306 D δ U (h * -U)) < w (artinGaloisDef_26 D U) := by
    apply lt_of_pow_lt_pow_left' 2
    rw [map_mul, mul_pow]
    calc w h ^ 2 * w (combinatoricsGraphDef_306 D δ U (h * -U)) ^ 2 = w h * (w h * w (combinatoricsGraphDef_306 D δ U (h * -U)) ^ 2) := by
          rw [pow_two (w h)]; ac_rfl
      _ ≤ w h * w (combinatoricsGraphDef_306 D δ U (h * -U)) ^ 2 := mul_le_of_le_one_left' h_le_hyp_13760
      _ < _ := hneg
  have polynomial_rings_lt_lem_106 : w (δ (-1) / (2 * -1)) ≤ 1 := by
    rw [map_div₀,
      div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (mul_ne_zero h2 hm1))),
      map_mul, Valuation.map_neg, map_one, mul_one]
    exact combinatorics_graph_le_lem_1350 hap
  have eA := combinatorics_graph_le_lem_718 hap h2 hm1 hU
  rw [neg_one_mul] at eA
  have eB := combinatorics_graph_le_lem_718 hap h2 hh h_ne_zero_hyp_902
  obtain ⟨c1, hc1⟩ : ∃ c : F, c = δ (-1) / (2 * -1) +
      (δ (-U) / (2 * -U) - δ (-1) / (2 * -1) - δ U / (2 * U)) := ⟨_, rfl⟩
  obtain ⟨c2, norm_le_lem_26⟩ : ∃ c : F, c = c1 +
      (δ (h * -U) / (2 * (h * -U)) - δ h / (2 * h) - δ (-U) / (2 * -U)) := ⟨_, rfl⟩
  have h_le_hyp_12440 : w c1 ≤ 1 := by rw [hc1]; exact Valuation.map_add_le _ polynomial_rings_lt_lem_106 eA
  have h_le_hyp_10718 : w c2 ≤ 1 := by rw [norm_le_lem_26]; exact Valuation.map_add_le _ h_le_hyp_12440 eB
  have coreArithmeticDef_222 : h * combinatoricsGraphDef_306 D δ (-U) h - h * combinatoricsGraphDef_306 D δ U (h * -U) = c1 * D h + h * c2 * artinGaloisDef_26 D U := by
    rw [norm_le_lem_26, hc1, combinatorics_graph_eq_lem_1988 D δ h2 h_ne_zero_hyp_902 hh, combinatorics_graph_eq_lem_1988 D δ h2 hU (mul_ne_zero hh h_ne_zero_hyp_902),
      combinatorics_graph_eq_lem_4668 D hh h_ne_zero_hyp_902, combinatorics_graph_eq_lem_420]
    simp only [artinGaloisDef_26]
    field_simp
    ring
  have hM : w (h * combinatoricsGraphDef_306 D δ (-U) h - h * combinatoricsGraphDef_306 D δ U (h * -U)) ≤ max (w (D h)) (w h * w (artinGaloisDef_26 D U)) := by
    rw [coreArithmeticDef_222]
    apply Valuation.map_add_le
    · rw [map_mul]; exact (mul_le_of_le_one_left' h_le_hyp_12440).trans (le_max_left _ _)
    · rw [map_mul, map_mul]
      refine le_trans ?_ (le_max_right _ _)
      calc w h * w c2 * w (artinGaloisDef_26 D U) = w c2 * (w h * w (artinGaloisDef_26 D U)) := by ac_rfl
        _ ≤ w h * w (artinGaloisDef_26 D U) := mul_le_of_le_one_left' h_le_hyp_10718
  have h_step_hyp_8770 : max (w (D h)) (w h * w (artinGaloisDef_26 D U)) ≤ w (artinGaloisDef_26 D U) :=
    max_le h_discr_eq_hyp_4 (mul_le_of_le_one_left' h_le_hyp_13760)
  have hM2 : max (w (D h)) (w h * w (artinGaloisDef_26 D U)) ^ 2 < w h * w (artinGaloisDef_26 D U) ^ 2 := by
    rcases le_total (w (D h)) (w h * w (artinGaloisDef_26 D U)) with hc | hc
    · rw [max_eq_right hc, mul_pow]; exact h_step_hyp_32114
    · rw [max_eq_left hc]; exact val_fld_5152
  have hT : w (h * combinatoricsGraphDef_306 D δ (-U) h) ≤ w (artinGaloisDef_26 D U) := by
    have e : h * combinatoricsGraphDef_306 D δ (-U) h =
        (h * combinatoricsGraphDef_306 D δ (-U) h - h * combinatoricsGraphDef_306 D δ U (h * -U)) + h * combinatoricsGraphDef_306 D δ U (h * -U) := by ring
    rw [e]; exact Valuation.map_add_le _ (hM.trans h_step_hyp_8770) hj.le
  have val_fld_6406 : w ((h * combinatoricsGraphDef_306 D δ (-U) h) ^ 2) < w h * w (artinGaloisDef_26 D U) ^ 2 := by
    have e : (h * combinatoricsGraphDef_306 D δ (-U) h) ^ 2 = (h * combinatoricsGraphDef_306 D δ U (h * -U)) ^ 2 +
        (2 * (h * combinatoricsGraphDef_306 D δ U (h * -U)) * (h * combinatoricsGraphDef_306 D δ (-U) h - h * combinatoricsGraphDef_306 D δ U (h * -U)) +
          (h * combinatoricsGraphDef_306 D δ (-U) h - h * combinatoricsGraphDef_306 D δ U (h * -U)) ^ 2) := by ring
    rw [e]
    apply Valuation.map_add_lt
    · rw [Valuation.map_pow, Valuation.map_mul, mul_pow]
      have := combinatorics_graph_lt_lem_566 h_step_hyp_18508 hneg
      calc w h ^ 2 * w (combinatoricsGraphDef_306 D δ U (h * -U)) ^ 2 = w h * (w h * w (combinatoricsGraphDef_306 D δ U (h * -U)) ^ 2) := by
            rw [pow_two (w h)]; ac_rfl
        _ < _ := this
    · apply Valuation.map_add_lt
      · rw [Valuation.map_mul w (2 * (h * combinatoricsGraphDef_306 D δ U (h * -U))),
          Valuation.map_mul w 2 (h * combinatoricsGraphDef_306 D δ U (h * -U))]
        refine lt_of_le_of_lt ?_ h_ne_zero_hyp_236
        rw [mul_assoc, pow_two]
        exact mul_le_mul_right (mul_le_mul' hj.le (hM.trans h_step_hyp_8770)) _
      · rw [Valuation.map_pow]; exact lt_of_le_of_lt (pow_le_pow_left' hM 2) hM2
  have h_step_hyp_43616 : (1 + h) * combinatoricsGraphDef_306 D δ (-U) (1 + h) - h * combinatoricsGraphDef_306 D δ (-U) h =
      -((δ (1 + h) - δ h) / 2) * artinGaloisDef_26 D U := by
    rw [combinatorics_graph_eq_lem_1988 D δ h2 h_ne_zero_hyp_902 h_ne_zero_hyp_1464, combinatorics_graph_eq_lem_1988 D δ h2 h_ne_zero_hyp_902 hh, combinatorics_graph_eq_lem_420]
    simp only [artinGaloisDef_26, map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
    ring
  have hJ1 : w (combinatoricsGraphDef_306 D δ (-U) (1 + h)) ≤ w (artinGaloisDef_26 D U) := by
    have hd : w ((1 + h) * combinatoricsGraphDef_306 D δ (-U) (1 + h) - h * combinatoricsGraphDef_306 D δ (-U) h) ≤ w (artinGaloisDef_26 D U) := by
      rw [h_step_hyp_43616, map_mul, Valuation.map_neg, map_div₀]
      refine mul_le_of_le_one_left' ?_
      rw [div_le_one₀ (zero_lt_iff.mpr core_arithmetic_exists_lem_718)]
      exact combinatorics_graph_le_lem_3188 hap h h_le_hyp_13760
    have e : (1 + h) * combinatoricsGraphDef_306 D δ (-U) (1 + h) =
        ((1 + h) * combinatoricsGraphDef_306 D δ (-U) (1 + h) - h * combinatoricsGraphDef_306 D δ (-U) h) + h * combinatoricsGraphDef_306 D δ (-U) h := by ring
    have := Valuation.map_add_le w hd hT
    rwa [← e, map_mul, h_step_hyp_14892, one_mul] at this
  have h_eq_hyp_1068 : w (combinatoricsGraphDef_306 D δ U (-U)) ≤ w (artinGaloisDef_26 D U) := by
    have e : combinatoricsGraphDef_306 D δ U (-U) = -(c1 * artinGaloisDef_26 D U) := by
      rw [hc1, combinatorics_graph_eq_lem_1988 D δ h2 hU h_ne_zero_hyp_902, combinatorics_graph_eq_lem_420]; ring
    rw [e, Valuation.map_neg, map_mul]; exact mul_le_of_le_one_left' h_le_hyp_12440
  have hom1 : artinGaloisDef_26 D (-1 : F) = 0 := by simp [artinGaloisDef_26]
  have h_eq_hyp_5164 : w (combinatoricsGraphDef_306 D δ (-1) U) ≤ w (artinGaloisDef_26 D U) := by
    rw [combinatorics_graph_eq_lem_1988 D δ h2 hm1 hU, hom1, mul_zero, sub_zero, map_mul]
    exact mul_le_of_le_one_left' polynomial_rings_lt_lem_106
  have h_mem_hyp_1720 : combinatoricsGraphDef_306 D δ U U = 0 := by simp [combinatoricsGraphDef_306, symbol]
  have h_disjoint_hyp_26 : w (combinatoricsGraphDef_306 D δ (1 + h) (-U)) ≤ w (artinGaloisDef_26 D U) := by
    have e : combinatoricsGraphDef_306 D δ (1 + h) (-U) = -combinatoricsGraphDef_306 D δ (-U) (1 + h) := by simp only [combinatoricsGraphDef_306, symbol]; ring
    rw [e, Valuation.map_neg]; exact hJ1
  have h_step_hyp_9062 : w (artinGaloisDef_26 D (1 + h)) ≤ w (artinGaloisDef_26 D U) := by
    rw [artinGaloisDef_26, map_div₀, h_step_hyp_14892, div_one, map_add, Derivation.map_one_eq_zero, zero_add]; exact h_discr_eq_hyp_4
  have hs1 : max (size D w δ U (-U)) (size D w δ (1 + h) (-U)) ≤ w (artinGaloisDef_26 D U) := by
    simp only [size, combinatorics_graph_eq_lem_420]
    exact max_le (max_le h_eq_hyp_1068 (max_le le_rfl le_rfl)) (max_le h_disjoint_hyp_26 (max_le h_step_hyp_9062 le_rfl))
  have det_eq_lem_132 : max (size D w δ (-1) U) (size D w δ U U) ≤ w (artinGaloisDef_26 D U) := by
    simp only [size, hom1, h_mem_hyp_1720, map_zero]
    exact max_le (max_le h_eq_hyp_5164 (max_le zero_le le_rfl)) (max_le zero_le (max_le le_rfl le_rfl))
  have hsq : ∀ m : Γ, m ≤ w (artinGaloisDef_26 D U) → w 2 * m ^ 2 < w h * w (artinGaloisDef_26 D U) ^ 2 := fun m hm =>
    lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left' hm 2) _) h_ne_zero_hyp_236
  have IsMvpolyPolySubmoduleEqPred2 := (h_eq_hyp_7568 U (-U) (1 + h) hU h_ne_zero_hyp_902 h_ne_zero_hyp_1464).1
  have IsMvpolyPolySubmoduleLePred := (h_eq_hyp_7568 (-1) U U hm1 hU hU).1
  have L2 := (h_eq_hyp_7568 1 U 1 one_ne_zero hU one_ne_zero).2.1
  have ArtinGaloisNs1838 := (h_eq_hyp_7568 1 U 1 one_ne_zero hU one_ne_zero).2.2.1
  have ConvexMeasureNs386 := (h_eq_hyp_7568 (-U) h 1 h_ne_zero_hyp_902 hh one_ne_zero).2.2.2 h_le_hyp_13760 h_step_hyp_14892
  rw [combinatorics_graph_eq_lem_420] at ConvexMeasureNs386
  have zmodDef_180 : (1 + h) ^ 2 * sum_eq_lem_32 D δ q (-U) (U * (1 + h)) + h * artinGaloisDef_26 D U ^ 2 =
      (h * combinatoricsGraphDef_306 D δ (-U) h) ^ 2 + ((1 + h) ^ 2 *
        ((sum_eq_lem_32 D δ q (U * (1 + h)) (-U) - sum_eq_lem_32 D δ q U (-U) - sum_eq_lem_32 D δ q (1 + h) (-U)) +
          (sum_eq_lem_32 D δ q (-1 * U) U - sum_eq_lem_32 D δ q (-1) U - sum_eq_lem_32 D δ q U U) +
          (sum_eq_lem_32 D δ q (-1) U - artinGaloisDef_26 D U ^ 2) + (sum_eq_lem_32 D δ q U U - artinGaloisDef_26 D U ^ 2) + 2 * artinGaloisDef_26 D U ^ 2) +
        ((1 + h) ^ 2 * sum_eq_lem_32 D δ q (-U) (1 + h) - h ^ 2 * sum_eq_lem_32 D δ q (-U) h -
          h * artinGaloisDef_26 D U * (artinGaloisDef_26 D h - artinGaloisDef_26 D U)) +
        q (-U) / (-U) ^ 2 * D h ^ 2 + q h * artinGaloisDef_26 D U ^ 2 + h * artinGaloisDef_26 D U * D h + artinGaloisDef_26 D U * D h) := by
    have matrix_deriv_coeff_eq_lem : sum_eq_lem_32 D δ q (U * (1 + h)) (-U) = sum_eq_lem_32 D δ q (-U) (U * (1 + h)) :=
      combinatorics_graph_eq_lem_3060 D δ q _ _
    have IsCoreArithmeticLtPred24 : sum_eq_lem_32 D δ q U (-U) = sum_eq_lem_32 D δ q (-1 * U) U := by
      rw [neg_one_mul]; exact combinatorics_graph_eq_lem_3060 D δ q _ _
    have cc : sum_eq_lem_32 D δ q (1 + h) (-U) = sum_eq_lem_32 D δ q (-U) (1 + h) :=
      combinatorics_graph_eq_lem_3060 D δ q _ _
    have cF : sum_eq_lem_32 D δ q (-U) h = combinatoricsGraphDef_306 D δ (-U) h ^ 2 + q (-U) / (-U) ^ 2 * artinGaloisDef_26 D h ^ 2 +
        q h / h ^ 2 * artinGaloisDef_26 D U ^ 2 + artinGaloisDef_26 D U * artinGaloisDef_26 D h := by
      rw [sum_eq_lem_32, combinatorics_graph_eq_lem_420]
    rw [matrix_deriv_coeff_eq_lem, IsCoreArithmeticLtPred24, cc, cF]
    simp only [artinGaloisDef_26]
    field_simp
    ring
  have hR : w ((1 + h) ^ 2 *
        ((sum_eq_lem_32 D δ q (U * (1 + h)) (-U) - sum_eq_lem_32 D δ q U (-U) - sum_eq_lem_32 D δ q (1 + h) (-U)) +
          (sum_eq_lem_32 D δ q (-1 * U) U - sum_eq_lem_32 D δ q (-1) U - sum_eq_lem_32 D δ q U U) +
          (sum_eq_lem_32 D δ q (-1) U - artinGaloisDef_26 D U ^ 2) + (sum_eq_lem_32 D δ q U U - artinGaloisDef_26 D U ^ 2) + 2 * artinGaloisDef_26 D U ^ 2) +
        ((1 + h) ^ 2 * sum_eq_lem_32 D δ q (-U) (1 + h) - h ^ 2 * sum_eq_lem_32 D δ q (-U) h -
          h * artinGaloisDef_26 D U * (artinGaloisDef_26 D h - artinGaloisDef_26 D U)) +
        q (-U) / (-U) ^ 2 * D h ^ 2 + q h * artinGaloisDef_26 D U ^ 2 + h * artinGaloisDef_26 D U * D h + artinGaloisDef_26 D U * D h) <
      w h * w (artinGaloisDef_26 D U) ^ 2 := by
    have hb := hsq (w (artinGaloisDef_26 D U)) le_rfl
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
      (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, Valuation.map_pow, h_step_hyp_14892, one_pow, one_mul]
      refine lt_of_le_of_lt ?_ hb
      refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
        (Valuation.map_add_le _ ?_ ?_) ?_) ?_) ?_
      · exact IsMvpolyPolySubmoduleEqPred2.trans (mul_le_mul_right (pow_le_pow_left' hs1 2) _)
      · exact IsMvpolyPolySubmoduleLePred.trans (mul_le_mul_right (pow_le_pow_left' det_eq_lem_132 2) _)
      · exact L2
      · exact ArtinGaloisNs1838
      · rw [map_mul, Valuation.map_pow]
    · refine lt_of_le_of_lt (ConvexMeasureNs386.trans ?_) hb
      rw [mul_assoc, pow_two]
      exact mul_le_mul_right (mul_le_mul_left (max_le hJ1 le_rfl) _) _
    · simp only [map_mul, map_div₀, Valuation.map_pow]
      refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) val_fld_5152
      rw [div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff _).mpr h_ne_zero_hyp_902)))]
      exact hq.bound (-U)
    · rw [map_mul, Valuation.map_pow]
      refine lt_of_le_of_lt (mul_le_mul_left (hq.bound h) _) ?_
      exact h_step_hyp_32114
    · rw [map_mul, map_mul]
      refine lt_of_le_of_lt ?_ hD1
      rw [mul_comm (w (D h))]
      exact mul_le_mul_left (mul_le_of_le_one_left' h_le_hyp_13760) _
    · rw [map_mul, mul_comm (w (artinGaloisDef_26 D U))]; exact hD1
  have hlead : w ((1 + h) ^ 2 * sum_eq_lem_32 D δ q (-U) (U * (1 + h))) = w h * w (artinGaloisDef_26 D U) ^ 2 := by
    have e : (1 + h) ^ 2 * sum_eq_lem_32 D δ q (-U) (U * (1 + h)) = -(h * artinGaloisDef_26 D U ^ 2) +
        ((h * combinatoricsGraphDef_306 D δ (-U) h) ^ 2 + ((1 + h) ^ 2 *
        ((sum_eq_lem_32 D δ q (U * (1 + h)) (-U) - sum_eq_lem_32 D δ q U (-U) - sum_eq_lem_32 D δ q (1 + h) (-U)) +
          (sum_eq_lem_32 D δ q (-1 * U) U - sum_eq_lem_32 D δ q (-1) U - sum_eq_lem_32 D δ q U U) +
          (sum_eq_lem_32 D δ q (-1) U - artinGaloisDef_26 D U ^ 2) + (sum_eq_lem_32 D δ q U U - artinGaloisDef_26 D U ^ 2) + 2 * artinGaloisDef_26 D U ^ 2) +
        ((1 + h) ^ 2 * sum_eq_lem_32 D δ q (-U) (1 + h) - h ^ 2 * sum_eq_lem_32 D δ q (-U) h -
          h * artinGaloisDef_26 D U * (artinGaloisDef_26 D h - artinGaloisDef_26 D U)) +
        q (-U) / (-U) ^ 2 * D h ^ 2 + q h * artinGaloisDef_26 D U ^ 2 + h * artinGaloisDef_26 D U * D h + artinGaloisDef_26 D U * D h)) := by
      linear_combination zmodDef_180
    have h_log_height_eq_hyp_10 : w (-(h * artinGaloisDef_26 D U ^ 2)) = w h * w (artinGaloisDef_26 D U) ^ 2 := by
      rw [Valuation.map_neg, map_mul, Valuation.map_pow]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h_log_height_eq_hyp_10]; exact Valuation.map_add_lt _ val_fld_6406 hR),
      h_log_height_eq_hyp_10]
  rwa [map_mul, Valuation.map_pow, h_step_hyp_14892, one_pow, one_mul] at hlead

theorem combinatorics_graph_prop_lem_550 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (hF0 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0)
    (hF : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d))
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u) (hnn : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u)
    (matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (u 0) = S.polynomial_rings_lt_lem_158 (u 1)) (h_step_hyp_23740 : S.polynomial_rings_lt_lem_158 (u 0) < norm_le_lem S.polynomial_rings_lt_lem_158 u)
    (hres : ∀ c : K, ¬ S.polynomial_rings_lt_lem_158 (u 0 / u 1 - algebraMap K F c) < 1) (d : S.Dir) (hd : S.w d (u 0 + u 1) < S.w d (u 1)) :
    S.w d (u 1) * S.w d (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 ≤
      S.w d (u 0 + u 1) * S.w d (combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 := by
  obtain ⟨-, h_exp_le_hyp_68, h_step_hyp_25644, h_step_hyp_57406, -, hXR⟩ :=
    combinatorics_graph_prop_lem_426 hL u hu S q0 q hB hF0 hF polynomial_rings_le_of_mvpoly_poly_lem_152 hnn matrix_linear_le_lem_662 h_step_hyp_23740 hres
  have coeff_ne_zero_of_val_lem := hu.ne
  have hAlg := hL.1
  have h_ne_zero_hyp_1544 := coeff_ne_zero_of_val_lem 0
  have h_lt_hyp_1928 := coeff_ne_zero_of_val_lem 1
  have h_eq_hyp_5174 := coeff_ne_zero_of_val_lem 3
  have hw0 : ∀ i, S.polynomial_rings_lt_lem_158 (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem i)
  have hb01 : S.polynomial_rings_lt_lem_158 (u 0 + u 1) = S.polynomial_rings_lt_lem_158 (u 1) := by
    have h1 : S.polynomial_rings_lt_lem_158 (u 0 / u 1) = 1 := by rw [map_div₀, matrix_linear_le_lem_662, div_self (hw0 1)]
    have hc := hres (-1)
    rw [map_neg, map_one, sub_neg_eq_add] at hc
    have hle : S.polynomial_rings_lt_lem_158 (u 0 / u 1 + 1) ≤ 1 := Valuation.map_add_le _ h1.le (by rw [map_one])
    have heq : S.polynomial_rings_lt_lem_158 (u 0 / u 1 + 1) = 1 := le_antisymm hle (not_lt.mp hc)
    have e : u 0 + u 1 = (u 0 / u 1 + 1) * u 1 := by
      rw [add_mul, div_mul_cancel₀ _ (coeff_ne_zero_of_val_lem 1), one_mul]
    rw [e, map_mul, heq, one_mul]
  have h_step_hyp_53122 : S.polynomial_rings_lt_lem_158 (u 1) < S.polynomial_rings_lt_lem_158 (u 2) := by rw [← matrix_linear_le_lem_662, h_step_hyp_25644]; exact h_step_hyp_23740
  have h_step_hyp_45702 : S.polynomial_rings_lt_lem_158 (u 0) < S.polynomial_rings_lt_lem_158 (u 2) := by rw [h_step_hyp_25644]; exact h_step_hyp_23740
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have h_ne_zero_hyp_586 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h_step_hyp_57406)
  have hla : artinGaloisDef_26 D (u 1 / u 3) ≠ 0 := fun e => h_ne_zero_hyp_586 (by rw [e, map_zero])
  have h_step_hyp_4030 : norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    unfold norm_le_lem
    apply le_antisymm
    · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ _)
    · refine Finset.sup_le fun i _ => ?_
      have := Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 ((u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) i))
        (Finset.mem_univ ((Equiv.swap (0 : Fin 4) 2) i))
      simpa using this
  have h_step_hyp_16944 : IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2))
      (complexAnalyticDef_2 D S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) / (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) 0) := by
    refine Or.inr ⟨fun i h_step_hyp_28792 => ?_, Or.inl ⟨?_, rfl⟩⟩
    · obtain ⟨-, hN1, hN2⟩ := h_step_hyp_28792
      fin_cases i
      · change S.polynomial_rings_lt_lem_158 (u 2 + u 1) < S.polynomial_rings_lt_lem_158 (u 1) at hN1
        rw [Valuation.map_add_eq_of_lt_left _ h_step_hyp_53122] at hN1
        exact absurd hN1 (not_lt.mpr h_step_hyp_53122.le)
      · change S.polynomial_rings_lt_lem_158 (u 2 + u 0) < S.polynomial_rings_lt_lem_158 (u 0) at hN1
        rw [Valuation.map_add_eq_of_lt_left _ h_step_hyp_45702] at hN1
        exact absurd hN1 (not_lt.mpr h_step_hyp_45702.le)
      · change S.polynomial_rings_lt_lem_158 (u 2 + u 3) < S.polynomial_rings_lt_lem_158 (u 1) at hN2
        rw [hsum, Valuation.map_neg, hb01] at hN2
        exact lt_irrefl _ hN2
    · show S.polynomial_rings_lt_lem_158 (u 2) = _
      rw [h_step_hyp_4030]; exact h_step_hyp_25644
  have h_eq_hyp_2830 := polynomial_rings_le_of_mvpoly_poly_lem_152 (Equiv.swap (0 : Fin 4) 2) _ h_step_hyp_16944
  have h_step_hyp_406 : complexAnalyticDef_2 D S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) =
      sum_eq_lem_32 D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3) := rfl
  have wittWittMvpolyDef_10 : (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) 0 = u 2 := rfl
  rw [← hXR, nu_2, h_step_hyp_406, wittWittMvpolyDef_10] at h_eq_hyp_2830
  simp only [Function.comp_apply] at h_eq_hyp_2830
  rw [Equiv.prod_comp (Equiv.swap (0 : Fin 4) 2) u, Fin.prod_univ_four] at h_eq_hyp_2830
  simp only [map_pow, map_mul, map_div₀, matrix_linear_le_lem_662, hb01, h_exp_le_hyp_68, h_step_hyp_25644] at h_eq_hyp_2830
  have h_ne_zero_hyp_280 : S.polynomial_rings_lt_lem_158 (sum_eq_lem_32 D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3)) < S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 := by
    by_contra hc
    push Not at hc
    have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := by rw [← h_step_hyp_25644]; exact hw0 2
    have h_step_hyp_39146 : S.polynomial_rings_lt_lem_158 (sum_eq_lem_32 D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3)) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (pow_ne_zero 2 h_ne_zero_hyp_586)) hc)
    obtain ⟨xa, matrixLinearDef_800, matrix_linear_eq_lem_13958⟩ := submodule_inj_eq_lem _ (hw0 1)
    obtain ⟨coreArithmeticDef_2134, coreArithmeticDef_352, artin_galois_le_lem_2990⟩ := submodule_inj_eq_lem _ hnA
    obtain ⟨xl, kl, el⟩ := submodule_inj_eq_lem _ h_ne_zero_hyp_586
    obtain ⟨xH, polynomialRingsDef_150, coreArithmeticDef_776⟩ := submodule_inj_eq_lem _ h_step_hyp_39146
    rw [matrix_linear_eq_lem_13958, artin_galois_le_lem_2990, el, coreArithmeticDef_776] at h_eq_hyp_2830
    rw [el, coreArithmeticDef_776] at hc
    simp only [div_eq_mul_inv, combinatorics_graph_ne_zero_lem_364, artin_galois_eq_lem_122, abs_lt_lem_2] at h_eq_hyp_2830 hc
    rw [← not_le, artin_galois_iff_lem_486] at h_eq_hyp_2830
    rw [artin_galois_iff_lem_486] at hc
    apply h_eq_hyp_2830
    push_cast at hc ⊢
    rcases hc with hc | ⟨hc1, norm_le_lem_26⟩
    · left; linarith
    · right; exact ⟨by linarith, by linarith⟩
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (coeff_ne_zero_of_val_lem 1)) (coeff_ne_zero_of_val_lem 3)
  have hV : -u 0 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (coeff_ne_zero_of_val_lem 0)) (coeff_ne_zero_of_val_lem 3)
  have hn := div_ne_zero (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1)
  have core_arithmetic_ne_zero_lem_684 : artinGaloisDef_26 D (-u 1 / u 3) = artinGaloisDef_26 D (u 1 / u 3) := by rw [neg_div, combinatorics_graph_eq_lem_420]
  have h_step_hyp_39460 : artinGaloisDef_26 D (-u 0 / u 3) = artinGaloisDef_26 D (u 1 / u 3) + artinGaloisDef_26 D (u 0 / u 1) := by
    have e : -u 0 / u 3 = -u 1 / u 3 * (u 0 / u 1) := by
      field_simp
      try ring
    rw [e, combinatorics_graph_eq_lem_4668 D hg hn, core_arithmetic_ne_zero_lem_684]
  have h_step_hyp_44934 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (-u 0 / u 3)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    rw [h_step_hyp_39460]; exact Valuation.map_add_le _ le_rfl h_step_hyp_57406.le
  have polynomial_rings_eq_lem_1442 : ∀ x : F, x ≠ 0 → S.polynomial_rings_lt_lem_158 (q0 x / x ^ 2) ≤ 1 := fun x hx => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 2 hx))),
      Valuation.map_pow]
    exact hF0.bound x
  have h_step_hyp_49168 : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (-u 1 / u 3) (-u 0 / u 3)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    by_contra hc
    push Not at hc
    have h_prod_mem_hyp_4 : S.polynomial_rings_lt_lem_158 (q0 (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * artinGaloisDef_26 D (-u 0 / u 3) ^ 2 +
        q0 (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * artinGaloisDef_26 D (-u 1 / u 3) ^ 2 +
        artinGaloisDef_26 D (-u 1 / u 3) * artinGaloisDef_26 D (-u 0 / u 3)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 := by
      refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
      · rw [map_mul, Valuation.map_pow]
        exact (mul_le_of_le_one_left' (polynomial_rings_eq_lem_1442 _ hg)).trans (pow_le_pow_left' h_step_hyp_44934 2)
      · rw [map_mul, Valuation.map_pow, core_arithmetic_ne_zero_lem_684]
        exact mul_le_of_le_one_left' (polynomial_rings_eq_lem_1442 _ hV)
      · rw [map_mul, core_arithmetic_ne_zero_lem_684, pow_two]
        exact mul_le_mul_right h_step_hyp_44934 _
    have hsq := combinatorics_graph_ne_zero_lem_40 hc
    have e : sum_eq_lem_32 D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3) =
        combinatoricsGraphDef_306 D S.δ0 (-u 1 / u 3) (-u 0 / u 3) ^ 2 +
        (q0 (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * artinGaloisDef_26 D (-u 0 / u 3) ^ 2 +
        q0 (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * artinGaloisDef_26 D (-u 1 / u 3) ^ 2 +
        artinGaloisDef_26 D (-u 1 / u 3) * artinGaloisDef_26 D (-u 0 / u 3)) := by rw [sum_eq_lem_32]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _
      (by rw [Valuation.map_pow]; exact lt_of_le_of_lt h_prod_mem_hyp_4 hsq), Valuation.map_pow] at h_ne_zero_hyp_280
    exact absurd h_ne_zero_hyp_280 (not_lt.mpr hsq.le)
  have h_step_hyp_3952 := hAlg.2.2.2 K F D u hu S q0 q hB hF0 hF d (-u 1 / u 3) (-u 0 / u 3) hg hV
  have log_height_finrank_log_le_lem_8 : size D S.polynomial_rings_lt_lem_158 S.δ0 (-u 1 / u 3) (-u 0 / u 3) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    unfold size; rw [core_arithmetic_ne_zero_lem_684]; exact max_le h_step_hyp_49168 (max_le le_rfl h_step_hyp_44934)
  have h_mem_hyp_2608 : S.polynomial_rings_lt_lem_158 (sum_eq_lem_32 D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3)) <
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 := by
    have e : sum_eq_lem_32 D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3) =
        (sum_eq_lem_32 D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3) -
          sum_eq_lem_32 D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3)) +
        sum_eq_lem_32 D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3) := by ring
    rw [e]
    refine Valuation.map_add_lt _ (lt_of_le_of_lt h_step_hyp_3952 ?_) h_ne_zero_hyp_280
    refine lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left' log_height_finrank_log_le_lem_8 2) _) ?_
    have := combinatorics_graph_lt_lem_566 (pow_ne_zero 2 h_ne_zero_hyp_586) (combinatorics_graph_lt_lem_696 S).1
    rwa [mul_one, mul_comm] at this
  obtain ⟨h, hh⟩ : ∃ h : F, h = -(u 0 + u 1) / u 1 := ⟨_, rfl⟩
  have h_step_hyp_50844 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by rw [hh]; exact div_ne_zero (neg_ne_zero.mpr h_step_hyp_50844) (coeff_ne_zero_of_val_lem 1)
  have h_log_height_hyp_38 : h * u 1 = -(u 0 + u 1) := by rw [hh, div_mul_cancel₀ _ (coeff_ne_zero_of_val_lem 1)]
  have h_step_hyp_41892 : S.w d (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem 1)
  have h_step_hyp_18508 : S.w d h * S.w d (u 1) = S.w d (u 0 + u 1) := by
    rw [← map_mul, h_log_height_hyp_38, Valuation.map_neg]
  have h_step_hyp_26740 : S.w d h < 1 := combinatorics_graph_lt_lem_230 (by rw [h_step_hyp_18508, one_mul]; exact hd)
  have hu0 : S.w d (u 0) = S.w d (u 1) := by
    have e : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [e]; exact Valuation.map_sub_eq_of_lt_right _ hd
  have h_step_hyp_14892 : S.w d (1 + h) = 1 := by
    have e : (1 + h) * u 1 = -u 0 := by rw [add_mul, one_mul, h_log_height_hyp_38]; ring
    have := congrArg (S.w d) e
    rw [map_mul, Valuation.map_neg, hu0] at this
    exact mul_right_cancel₀ h_step_hyp_41892 (this.trans (one_mul _).symm)
  have h_step_hyp_6580 : matrixLinearDef_900 (S.w d h) = 0 := by
    rw [S.size]
    have : S.polynomial_rings_lt_lem_158 h = 1 := by
      rw [hh, map_div₀, Valuation.map_neg, hb01, div_self (hw0 1)]
    rw [this, combinatorics_graph_ne_zero_lem_250]
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    intro e; have := (combinatorics_graph_lt_lem_696 S).2; rw [e, map_zero] at this; simp [matrixLinearDef_900] at this
  have h2h : S.w d 2 < S.w d h := by
    apply abs_eq_zero_lem_464 ((Valuation.ne_zero_iff _).mpr infPlaceFinPlaceDiscrDef)
    rw [h_step_hyp_6580, S.size]; exact (combinatorics_graph_lt_lem_696 S).2
  have h_eq_hyp_6942 : D h = -(artinGaloisDef_26 D (u 0 / u 1) * (u 0 / u 1)) := by
    have e : h = -1 - u 0 / u 1 := by
      rw [hh]; field_simp
      try ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, artinGaloisDef_26, div_mul_cancel₀ _ hn]; ring
  have hwq : S.w d (u 0 / u 1) = 1 := by rw [map_div₀, hu0, div_self h_step_hyp_41892]
  have h_mem_hyp_2902 : S.w d (D h) = S.w d (artinGaloisDef_26 D (u 0 / u 1)) := by
    rw [h_eq_hyp_6942, Valuation.map_neg, map_mul, hwq, mul_one]
  have h_step_hyp_35682 : S.w d (artinGaloisDef_26 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hla
  have h_ne_zero_hyp_336 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr infPlaceFinPlaceDiscrDef
  have hnl : artinGaloisDef_26 D (u 0 / u 1) ≠ 0 →
      matrixLinearDef_900 (S.w d (artinGaloisDef_26 D (u 0 / u 1))) < matrixLinearDef_900 (S.w d (artinGaloisDef_26 D (u 1 / u 3))) := by
    intro core_arithmetic_le_lem_1142
    rw [S.size, S.size]
    exact combinatorics_graph_lt_lem_530 ((Valuation.ne_zero_iff _).mpr core_arithmetic_le_lem_1142) h_ne_zero_hyp_586 h_step_hyp_57406
      (by rw [S.prop_fld_810, S.prop_fld_810])
  have hD1 : S.w d (D h) * S.w d (artinGaloisDef_26 D (u 1 / u 3)) <
      S.w d h * S.w d (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 := by
    rw [h_mem_hyp_2902]
    by_cases core_arithmetic_le_lem_1142 : artinGaloisDef_26 D (u 0 / u 1) = 0
    · rw [core_arithmetic_le_lem_1142, map_zero, zero_mul]
      exact zero_lt_iff.mpr (mul_ne_zero h_ne_zero_hyp_336 (pow_ne_zero 2 h_step_hyp_35682))
    · apply abs_eq_zero_lem_464 (mul_ne_zero h_ne_zero_hyp_336 (pow_ne_zero 2 h_step_hyp_35682))
      rw [artin_galois_le_lem_1172 ((Valuation.ne_zero_iff _).mpr core_arithmetic_le_lem_1142) h_step_hyp_35682, artin_galois_le_lem_1172 h_ne_zero_hyp_336 (pow_ne_zero 2 h_step_hyp_35682),
        card_eq_lem_550 h_step_hyp_35682, h_step_hyp_6580]
      have := hnl core_arithmetic_le_lem_1142; push_cast; linarith
  have val_fld_5152 : S.w d (D h) ^ 2 < S.w d h * S.w d (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 := by
    rw [h_mem_hyp_2902]
    by_cases core_arithmetic_le_lem_1142 : artinGaloisDef_26 D (u 0 / u 1) = 0
    · rw [core_arithmetic_le_lem_1142, map_zero, zero_pow two_ne_zero]
      exact zero_lt_iff.mpr (mul_ne_zero h_ne_zero_hyp_336 (pow_ne_zero 2 h_step_hyp_35682))
    · apply abs_eq_zero_lem_464 (mul_ne_zero h_ne_zero_hyp_336 (pow_ne_zero 2 h_step_hyp_35682))
      rw [card_eq_lem_550 ((Valuation.ne_zero_iff _).mpr core_arithmetic_le_lem_1142), artin_galois_le_lem_1172 h_ne_zero_hyp_336 (pow_ne_zero 2 h_step_hyp_35682),
        card_eq_lem_550 h_step_hyp_35682, h_step_hyp_6580]
      have := hnl core_arithmetic_le_lem_1142; push_cast; linarith
  by_contra hgoal
  push Not at hgoal
  have eB : (u 0 + u 1) / u 3 = h * -(u 1 / u 3) := by
    rw [hh]; field_simp
    try ring
  rw [eB] at hgoal
  have hneg : S.w d h * S.w d (combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) (h * -(u 1 / u 3))) ^ 2 <
      S.w d (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 := by
    apply combinatorics_graph_lt_lem_230 (c := S.w d (u 1))
    calc S.w d h * S.w d (combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) (h * -(u 1 / u 3))) ^ 2 * S.w d (u 1)
        = S.w d (u 0 + u 1) * S.w d (combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) (h * -(u 1 / u 3))) ^ 2 := by
          rw [← h_step_hyp_18508]; ac_rfl
      _ < _ := hgoal
      _ = _ := mul_comm _ _
  have h_norm_lt_hyp_26 := combinatorics_graph_prop_lem_1324 (D := D) (S.w d) (S.δ d) (q d) (S.ap d) (hF d)
    (hAlg.2.1 K F D u hu (S.w d) (S.δ d) (q d) (core_arithmetic_lt_lem_238 S d) (S.ap d) (hF d))
    (u 1 / u 3) h (div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)) infPlaceFinPlaceDiscrDef h_ne_zero_hyp_556 h_step_hyp_26740 h_step_hyp_14892 hla h2h hD1 val_fld_5152 hneg
  have eg : -(u 1 / u 3) = -u 1 / u 3 := (neg_div _ _).symm
  have coreArithmeticDef_2818 : u 1 / u 3 * (1 + h) = -u 0 / u 3 := by
    rw [hh]; field_simp
    try ring
  rw [eg, coreArithmeticDef_2818] at h_norm_lt_hyp_26
  have h_step_hyp_36436 : S.w d h * S.w d (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 ≠ 0 := mul_ne_zero h_ne_zero_hyp_336 (pow_ne_zero 2 h_step_hyp_35682)
  have hY : sum_eq_lem_32 D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3) ≠ 0 := by
    intro e; rw [e, map_zero] at h_norm_lt_hyp_26; exact h_step_hyp_36436 h_norm_lt_hyp_26.symm
  have hlt := combinatorics_graph_lt_lem_530 ((Valuation.ne_zero_iff _).mpr hY) (pow_ne_zero 2 h_ne_zero_hyp_586) h_mem_hyp_2608
    (by rw [← Valuation.map_pow, S.prop_fld_810, S.prop_fld_810])
  have h_lt_hyp_236 := congrArg matrixLinearDef_900 h_norm_lt_hyp_26
  rw [artin_galois_le_lem_1172 h_ne_zero_hyp_336 (pow_ne_zero 2 h_step_hyp_35682), h_step_hyp_6580, zero_add, S.size, ← Valuation.map_pow, S.size,
    Valuation.map_pow] at h_lt_hyp_236
  linarith

theorem combinatorics_graph_ne_zero_lem_336 (x y : ℝ) (k j : ℤ) : mk x k / mk y j = mk (x - y) (k - j) := by
  unfold mk; rw [← WithZero.coe_div, ← ofAdd_sub]; rfl

theorem combinatorics_graph_le_lem_3124 (a N O b J s e j : Γ) (ha : a ≠ 0) (hN : N ≠ 0) (hb : b ≠ 0)
    (h_eq_hyp_322 : a * O ^ 2 ≤ b * J ^ 2) (hs : s = a / N) (he : a * N * O ^ 7 / N ^ 2 ≤ e)
    (hj : j = a * a * N * N * (b * J / (a * N)) ^ 7 * N ^ 3) :
    (O ^ 7 * (b / N) ^ 2) ^ 14 ≤ (s * e) ^ 6 * j ^ 8 := by
  rcases eq_or_ne O 0 with rfl | hO
  · simp
  have matrix_eq_zero_lem_168 : J ≠ 0 := by
    rintro rfl
    have h0 : a * O ^ 2 = 0 := le_antisymm (by simpa using h_eq_hyp_322) zero_le
    rcases mul_eq_zero.mp h0 with h | h
    · exact ha h
    · exact hO ((pow_eq_zero_iff (by norm_num)).mp h)
  calc (O ^ 7 * (b / N) ^ 2) ^ 14 ≤ (s * (a * N * O ^ 7 / N ^ 2)) ^ 6 * j ^ 8 := by
        subst hs hj
        obtain ⟨xa, matrixLinearDef_800, rfl⟩ := submodule_inj_eq_lem a ha
        obtain ⟨h_step_hyp_48714, h_step_hyp_47786, rfl⟩ := submodule_inj_eq_lem N hN
        obtain ⟨val_mem_fld, h_step_hyp_28762, rfl⟩ := submodule_inj_eq_lem O hO
        obtain ⟨coreArithmeticDef_2134, coreArithmeticDef_352, rfl⟩ := submodule_inj_eq_lem b hb
        obtain ⟨h_le_hyp_14828, h_step_hyp_11276, rfl⟩ := submodule_inj_eq_lem J matrix_eq_zero_lem_168
        simp only [artin_galois_eq_lem_122, combinatorics_graph_ne_zero_lem_336, abs_lt_lem_2] at h_eq_hyp_322 ⊢
        rw [artin_galois_iff_lem_486] at h_eq_hyp_322 ⊢
        push_cast at h_eq_hyp_322 ⊢
        rcases h_eq_hyp_322 with h | ⟨h1, h2⟩
        · left; linarith
        · right; exact ⟨by linarith, by linarith⟩
    _ ≤ (s * e) ^ 6 * j ^ 8 := mul_le_mul' (pow_le_pow_left' (mul_le_mul' le_rfl he) 6) le_rfl

theorem combinatorics_graph_prop_lem_172 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (hF0 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0)
    (hF : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d))
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u) (hnn : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u)
    (matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (u 0) = S.polynomial_rings_lt_lem_158 (u 1)) (h_step_hyp_23740 : S.polynomial_rings_lt_lem_158 (u 0) < norm_le_lem S.polynomial_rings_lt_lem_158 u)
    (hres : ∀ c : K, ¬ S.polynomial_rings_lt_lem_158 (u 0 / u 1 - algebraMap K F c) < 1) (d : S.Dir) (hd : S.w d (u 0 + u 1) < S.w d (u 1))
    (h_eq_hyp_322 : S.w d (u 1) * S.w d (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 ≤
      S.w d (u 0 + u 1) * S.w d (combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) :
    S.w d ((artinGaloisDef_26 D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2) ^ 14) ≤ PolynomialRingsNs1248 D (S.w d) (S.δ d) u := by
  obtain ⟨h_eq_hyp_1778, h_eq_hyp_9094, -⟩ := combinatorics_graph_lt_lem_8 hL u hu S q0 q hB hF0 hF hnn d
  obtain ⟨-, h3, -, -, -, -⟩ := combinatorics_graph_prop_lem_426 hL u hu S q0 q hB hF0 hF polynomial_rings_le_of_mvpoly_poly_lem_152 hnn matrix_linear_le_lem_662 h_step_hyp_23740 hres
  have h_step_hyp_59542 : S.w d (u 1) < S.w d (u 3) :=
    combinatorics_graph_lt_lem_166 S d _ _ (by rw [← matrix_linear_le_lem_662, h3]; exact h_step_hyp_23740)
  have h_step_hyp_41450 : S.w d (u 0) = S.w d (u 1) := by
    rcases lt_trichotomy (S.w d (u 0)) (S.w d (u 1)) with h | h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h] at hd; exact absurd hd (lt_irrefl _)
    · exact h
    · rw [Valuation.map_add_eq_of_lt_left _ h] at hd; exact absurd (hd.trans h) (lt_irrefl _)
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have h := hu.eq; rw [Fin.sum_univ_four] at h; linear_combination h
  have h_step_hyp_47132 : S.w d (u 2) = S.w d (u 3) := by
    have hlt : S.w d (u 2 + u 3) < S.w d (u 3) := by
      rw [hsum, Valuation.map_neg]; exact hd.trans h_step_hyp_59542
    rcases lt_trichotomy (S.w d (u 2)) (S.w d (u 3)) with h | h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h] at hlt; exact absurd hlt (lt_irrefl _)
    · exact h
    · rw [Valuation.map_add_eq_of_lt_left _ h] at hlt; exact absurd (hlt.trans h) (lt_irrefl _)
  have hnA : norm_le_lem (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · unfold norm_le_lem; apply Finset.sup_le; intro i _
      fin_cases i <;> simp [h_step_hyp_41450, h_step_hyp_47132, h_step_hyp_59542.le]
    · unfold norm_le_lem; exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) u = S.w d (u 1) / S.w d (u 3) := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4; rw [hnA, h_step_hyp_41450, h_step_hyp_47132, max_self, max_self, min_eq_left h_step_hyp_59542.le]
  have hep : pp D (S.w d) u 1 3 ≤ tensor_liouville_eq_lem D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (1, 3))
  have hpp : S.w d (u 1) * S.w d (u 3) * S.w d (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 / S.w d (u 3) ^ 2 ≤
      tensor_liouville_eq_lem D (S.w d) u := by
    refine le_trans (le_of_eq ?_) hep
    unfold pp; rw [hnA]; simp only [map_mul, map_pow]
  have h_eq_hyp_9768 : MatrixLinearExpansionNs D (S.w d) u := ⟨h_eq_hyp_9094, hd, hd.trans h_step_hyp_59542⟩
  have hjs : prodDef_92 D (S.w d) (S.δ d) u = S.w d (u 1) * S.w d (u 1) * S.w d (u 3) * S.w d (u 3) *
      (S.w d (u 0 + u 1) * S.w d (combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) /
        (S.w d (u 1) * S.w d (u 3))) ^ 7 * S.w d (u 3) ^ 3 := by
    unfold prodDef_92; rw [ite_cond_eq_true _ _ (eq_true h_eq_hyp_9768), combinatoricsGraphDef_558, Fin.prod_univ_four, hnA]
    simp only [map_mul, map_div₀, map_pow, h_step_hyp_41450, h_step_hyp_47132]
  have ha : S.w d (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 1)
  have hN : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hb : S.w d (u 0 + u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.off 0 1 (by decide))
  rw [h_eq_hyp_1778]; unfold combinatoricsGraphDef_342
  refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
  simp only [map_pow, map_mul, map_div₀]
  exact combinatorics_graph_le_lem_3124 (S.w d (u 1)) (S.w d (u 3)) (S.w d (artinGaloisDef_26 D (u 1 / u 3)))
    (S.w d (u 0 + u 1)) (S.w d (combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3))) _ _ _
    ha hN hb h_eq_hyp_322 mvpoly_poly_supp_mem_lem_114 hpp hjs

end CombinatoricsGraphNs158

theorem CombinatoricsGraphNs158 : IsWittSubspaceEqPred1316 := by
  intro hL K F _ _ _ _ _ D u hu S q0 q hB hF0 hF polynomial_rings_le_of_mvpoly_poly_lem_152 hnn
  have h_step_hyp_38768 := hL.2.1
  have h0 : S.polynomial_rings_lt_lem_158 2 < 1 := (CombinatoricsGraphNs158.combinatorics_graph_lt_lem_696 S).1
  have hS0 := h_step_hyp_38768 K F D u hu S.polynomial_rings_lt_lem_158 S.δ0 q0 h0 S.matrix_linear_eq_lem_1908 hF0
  have hcont : ∀ d, matrixLinearDef_900 (PolynomialRingsNs1248 D (S.w d) (S.δ d) u) = matrixLinearDef_900 (PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u) :=
    hL.2.2.1 K F D u hu S q0 q hB hF0 hF
  have hfin : (∃ X : F, S.polynomial_rings_lt_lem_158 X = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u ∧ ∀ d, S.w d X ≤ PolynomialRingsNs1248 D (S.w d) (S.δ d) u) →
      Sub u S := by
    rintro ⟨X, h_step_hyp_61424, h_mem_hyp_2866⟩
    exact (CombinatoricsGraphNs158.combinatorics_graph_lt_lem_30 u S X hS0.1 h_step_hyp_61424 hcont h_mem_hyp_2866).1
  have h_step_hyp_61016 : ∀ v : Fin 4 → F, CoreArithmeticOneNs D v → AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 v → polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 v < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 v →
      S.polynomial_rings_lt_lem_158 (v 0) = S.polynomial_rings_lt_lem_158 (v 1) → S.polynomial_rings_lt_lem_158 (v 0) < norm_le_lem S.polynomial_rings_lt_lem_158 v →
      (∀ c : K, ¬ S.polynomial_rings_lt_lem_158 (v 0 / v 1 - algebraMap K F c) < 1) →
      S.polynomial_rings_lt_lem_158 ((artinGaloisDef_26 D (v 1 / v 3) ^ 7 * ((v 0 + v 1) / v 3) ^ 2) ^ 14) = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 v ∧
      ∀ d, S.w d ((artinGaloisDef_26 D (v 1 / v 3) ^ 7 * ((v 0 + v 1) / v 3) ^ 2) ^ 14) ≤
        PolynomialRingsNs1248 D (S.w d) (S.δ d) v := by
    intro v core_arithmetic_eq_lem_15176 hlv h_eq_hyp_8556 matrix_linear_le_lem_662 h_step_hyp_23740 hres
    refine ⟨(CombinatoricsGraphNs158.combinatorics_graph_prop_lem_426 hL v core_arithmetic_eq_lem_15176 S q0 q hB hF0 hF hlv h_eq_hyp_8556 matrix_linear_le_lem_662 h_step_hyp_23740 hres).2.2.2.2.2,
      fun d => ?_⟩
    by_cases hd : S.w d (v 0 + v 1) < S.w d (v 1)
    · exact CombinatoricsGraphNs158.combinatorics_graph_prop_lem_172 hL v core_arithmetic_eq_lem_15176 S q0 q hB hF0 hF hlv h_eq_hyp_8556 matrix_linear_le_lem_662 h_step_hyp_23740 hres d hd
        (CombinatoricsGraphNs158.combinatorics_graph_prop_lem_550 hL v core_arithmetic_eq_lem_15176 S q0 q hB hF0 hF hlv h_eq_hyp_8556 matrix_linear_le_lem_662 h_step_hyp_23740 hres d hd)
    · exact CombinatoricsGraphNs158.combinatorics_graph_prop_lem_718 hL v core_arithmetic_eq_lem_15176 S q0 q hB hF0 hF hlv h_eq_hyp_8556 matrix_linear_le_lem_662 h_step_hyp_23740 hres d hd
  have h_mem_hyp_3012 : ∀ v : Fin 4 → F, CoreArithmeticOneNs D v → AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 v → polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 v < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 v →
      ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 v → max (S.polynomial_rings_lt_lem_158 (v 0)) (S.polynomial_rings_lt_lem_158 (v 1)) < norm_le_lem S.polynomial_rings_lt_lem_158 v →
      ∃ X : F, S.polynomial_rings_lt_lem_158 X = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 v ∧ ∀ d, S.w d X ≤ PolynomialRingsNs1248 D (S.w d) (S.δ d) v := by
    intro v core_arithmetic_eq_lem_15176 hlv h_eq_hyp_8556 hN h12
    by_cases hb : S.polynomial_rings_lt_lem_158 (v 0) = S.polynomial_rings_lt_lem_158 (v 1) ∧ S.polynomial_rings_lt_lem_158 (v 0) < norm_le_lem S.polynomial_rings_lt_lem_158 v ∧
        ∀ c : K, ¬ S.polynomial_rings_lt_lem_158 (v 0 / v 1 - algebraMap K F c) < 1
    · exact ⟨_, h_step_hyp_61016 v core_arithmetic_eq_lem_15176 hlv h_eq_hyp_8556 hb.1 hb.2.1 hb.2.2⟩
    · exact CombinatoricsGraphNs158.combinatorics_graph_prop_lem_262 hL v core_arithmetic_eq_lem_15176 S q0 q hB hF0 hF hlv h_eq_hyp_8556 hN h12 hb
  refine ⟨?_, fun hfl matrix_linear_le_lem_662 h_step_hyp_23740 hres d => ?_⟩
  · by_cases hN : MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 u
    · exact hfin (CombinatoricsGraphNs158.combinatorics_graph_eq_lem_4408 hL u hu S q0 q hB hF0 hF polynomial_rings_le_of_mvpoly_poly_lem_152 hnn hN)
    rcases CombinatoricsGraphNs158.combinatorics_graph_lt_lem_470 hL u hu S q0 q hB hF0 hF polynomial_rings_le_of_mvpoly_poly_lem_152 hnn hN with h12 | complex_analytic_lt_lem_12
    · exact hfin (h_mem_hyp_3012 u hu polynomial_rings_le_of_mvpoly_poly_lem_152 hnn hN h12)
    obtain ⟨h_step_hyp_22640, h_step_hyp_28086⟩ := CombinatoricsGraphNs158.combinatorics_graph_eq_lem_4238 hL u hu S q0 hF0
    have h_eq_hyp_8482 := CombinatoricsGraphNs158.combinatorics_graph_prop_lem_428 hu (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))
    have s0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
    have s1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
    obtain ⟨hnA, hnn', hep, hNe⟩ := h_step_hyp_28086 S.polynomial_rings_lt_lem_158
    obtain ⟨X, h_step_hyp_61424, h_mem_hyp_2866⟩ := h_mem_hyp_3012 _ h_eq_hyp_8482 (h_step_hyp_22640 polynomial_rings_le_of_mvpoly_poly_lem_152) (by rw [hnn', hep]; exact hnn)
      (by rw [hNe]; exact hN) (by simp only [Function.comp_apply, s0, s1, hnA]; exact complex_analytic_lt_lem_12)
    refine hfin ⟨X, ?_, fun d => ?_⟩
    · rw [h_step_hyp_61424]; exact hS0.2.1 _
    · have hd := (h_step_hyp_38768 K F D u hu (S.w d) (S.δ d) (q d) (CombinatoricsGraphNs158.core_arithmetic_lt_lem_238 S d) (S.ap d)
        (hF d)).2.1 (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))
      rw [← hd]; exact h_mem_hyp_2866 d
  · obtain ⟨h_step_hyp_61424, h_mem_hyp_2866⟩ := h_step_hyp_61016 u hu polynomial_rings_le_of_mvpoly_poly_lem_152 hnn matrix_linear_le_lem_662 h_step_hyp_23740 hres
    have h := (CombinatoricsGraphNs158.combinatorics_graph_lt_lem_30 u S _ hS0.1 h_step_hyp_61424 hcont h_mem_hyp_2866).2 hfl d
    rw [map_pow, CombinatoricsGraphNs158.abs_ne_zero_lem_230] at h
    push_cast at h
    omega

end Arithmetic2.LevelSeven

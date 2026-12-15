import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical

namespace CombinatoricsGraphNs816

theorem combinatorics_graph_le_lem_2486 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (x y : F) :
    nu_2 w u (x + y) ≤ max (nu_2 w u x) (nu_2 w u y) := by
  have key : ∀ a b : F, w a ≤ w b → nu_2 w u a ≤ nu_2 w u b := by
    intro a b h
    simp only [nu_2, map_pow, map_div₀, map_mul]
    gcongr
    all_goals exact zero_le
  rcases le_total (w x) (w y) with h | h
  · exact (key _ _ ((w.map_add x y).trans (max_le h le_rfl))).trans (le_max_right _ _)
  · exact (key _ _ ((w.map_add x y).trans (max_le le_rfl h))).trans (le_max_left _ _)

def combinatoricsGraphDef_146 : ℝ ×ₗ ℤ →+ ℝ ×ₗ ℤ where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    apply ofLex.injective
    ext <;> simp

theorem combinatorics_graph_eq_lem_1756 (x : ℝ ×ₗ ℤ) : combinatoricsGraphDef_146 x = toLex ((ofLex x).1, 0) := rfl

def monoDef_16 : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative combinatoricsGraphDef_146)

theorem mono_abs_le_lem : Monotone monoDef_16 := by
  intro x y h
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe b =>
      rw [monoDef_16, WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_le_coe]
      rw [WithZero.coe_le_coe] at h
      have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := h
      show combinatoricsGraphDef_146 (Multiplicative.toAdd a) ≤ combinatoricsGraphDef_146 (Multiplicative.toAdd b)
      rw [Prod.Lex.le_iff] at h' ⊢
      simp only [combinatorics_graph_eq_lem_1756, ofLex_toLex]
      rcases h' with h' | ⟨h', -⟩
      · exact Or.inl h'
      · exact Or.inr ⟨h', le_rfl⟩

theorem combinatorics_graph_eq_lem_4048 (x y : Γ) (h0 : x = 0 ↔ y = 0) (hl : matrixLinearDef_900 x = matrixLinearDef_900 y) (ho : IsPolynomialRingsIffPred48 y = 0) :
    monoDef_16 x = y := by
  induction x using WithZero.recZeroCoe with
  | zero => rw [map_zero]; exact (h0.mp rfl).symm
  | coe a =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (h0.mpr rfl) (by simp)
    | coe b =>
      rw [monoDef_16, WithZero.map'_coe, WithZero.coe_inj]
      simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
        neg_eq_zero] at hl ho
      apply Multiplicative.toAdd.injective
      apply ofLex.injective
      show ofLex (combinatoricsGraphDef_146 (Multiplicative.toAdd a)) = ofLex (Multiplicative.toAdd b)
      rw [combinatorics_graph_eq_lem_1756, ofLex_toLex]
      ext
      · exact hl
      · exact ho.symm

theorem combinatorics_graph_eq_lem_1504 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (g : F) : monoDef_16 (S.w d g) = S.polynomial_rings_lt_lem_158 g :=
  combinatorics_graph_eq_lem_4048 _ _ (by simp) (S.size d g) (S.prop_fld_810 g)

theorem combinatorics_graph_prop_lem_1524 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D)
    (d : S.Dir) (v : Fin 4 → F) : MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 v → MatrixLinearExpansionNs D (S.w d) v := by
  have core_arithmetic_eq_lem_15176 : ∀ g, monoDef_16 (S.w d g) = S.polynomial_rings_lt_lem_158 g := combinatorics_graph_eq_lem_1504 S d
  have hm : Monotone monoDef_16 := mono_abs_le_lem
  have hA : monoDef_16 (norm_le_lem (S.w d) v) = norm_le_lem S.polynomial_rings_lt_lem_158 v := by
    unfold norm_le_lem
    rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ hm (map_zero _)]
    simp only [Function.comp_def, core_arithmetic_eq_lem_15176]
  have hp : ∀ i j, monoDef_16 (Arithmetic2.LevelSeven.pp D (S.w d) v i j) =
      Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 v i j := by
    intro i j
    simp only [Arithmetic2.LevelSeven.pp, map_div₀, map_pow, core_arithmetic_eq_lem_15176, hA]
  have he : monoDef_16 (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (S.w d) v) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 v := by
    unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ hm (map_zero _)]
    simp only [Function.comp_def, hp]
  have hn : monoDef_16 (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (S.w d) v) = Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 v := by
    simp only [Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2, hm.map_max, hp]
  have lt : ∀ a b : Γ, monoDef_16 a < monoDef_16 b → a < b :=
    fun a b h => lt_of_not_ge fun h' => h.not_ge (hm h')
  rintro ⟨h1, h2, h3⟩
  refine ⟨lt _ _ ?_, lt _ _ ?_, lt _ _ ?_⟩
  · rw [hn, he]; exact h1
  · rw [core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176]; exact h2
  · rw [core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176]; exact h3

theorem combinatorics_graph_eq_lem_2894 (γ : Γ) (hγ : γ ≠ 0) :
    ∃ x : Multiplicative (ℝ ×ₗ ℤ), γ = (x : Γ) ∧ matrixLinearDef_900 γ = (ofLex (Multiplicative.toAdd x)).1 ∧
      IsPolynomialRingsIffPred48 γ = -(ofLex (Multiplicative.toAdd x)).2 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  refine ⟨x, rfl, ?_, ?_⟩
  · simp [matrixLinearDef_900, WithZero.coe_ne_zero]
  · simp [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero]

theorem combinatorics_graph_le_lem_2270 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h : γ ≤ δ) : matrixLinearDef_900 γ ≤ matrixLinearDef_900 δ := by
  obtain ⟨x, rfl, hx, -⟩ := combinatorics_graph_eq_lem_2894 γ hγ
  obtain ⟨y, rfl, hy, -⟩ := combinatorics_graph_eq_lem_2894 δ hδ
  rw [hx, hy]
  have h1 : x ≤ y := WithZero.coe_le_coe.mp h
  have h2 : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := Multiplicative.toAdd_le.mpr h1
  rcases Prod.Lex.le_iff.mp h2 with h3 | ⟨h3, -⟩
  · exact h3.le
  · exact h3.le

theorem combinatorics_graph_le_lem_2820 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h : matrixLinearDef_900 γ ≤ matrixLinearDef_900 δ)
    (h_step_hyp_54420 : IsPolynomialRingsIffPred48 γ = 0) (h_step_hyp_14932 : IsPolynomialRingsIffPred48 δ = 0) : γ ≤ δ := by
  obtain ⟨x, rfl, hx, hxo⟩ := combinatorics_graph_eq_lem_2894 γ hγ
  obtain ⟨y, rfl, hy, hyo⟩ := combinatorics_graph_eq_lem_2894 δ hδ
  rw [hx, hy] at h
  rw [hxo] at h_step_hyp_54420
  rw [hyo] at h_step_hyp_14932
  apply WithZero.coe_le_coe.mpr
  apply Multiplicative.toAdd_le.mp
  apply Prod.Lex.le_iff.mpr
  rcases h.lt_or_eq with h3 | h3
  · exact Or.inl h3
  · exact Or.inr ⟨h3, by omega⟩

theorem combinatorics_graph_eq_lem_2750 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D)
    (d : S.Dir) (v : Fin 4 → F) (i : Fin 4) : S.w d (v i) = norm_le_lem (S.w d) v → S.polynomial_rings_lt_lem_158 (v i) = norm_le_lem S.polynomial_rings_lt_lem_158 v := by
  intro h
  apply le_antisymm
  · exact Finset.le_sup (f := fun j => S.polynomial_rings_lt_lem_158 (v j)) (Finset.mem_univ i)
  · apply Finset.sup_le
    intro j _
    have hj : S.w d (v j) ≤ norm_le_lem (S.w d) v :=
      Finset.le_sup (f := fun j => S.w d (v j)) (Finset.mem_univ j)
    rw [← h] at hj
    by_cases h_eq_zero_hyp_56 : v j = 0
    · simp [h_eq_zero_hyp_56]
    have h_eq_hyp_7176 : v i ≠ 0 := by
      intro h0
      apply h_eq_zero_hyp_56
      rw [h0, map_zero] at hj
      exact (S.w d).zero_iff.mp (le_antisymm hj zero_le)
    have hdj : S.w d (v j) ≠ 0 := (S.w d).ne_zero_iff.mpr h_eq_zero_hyp_56
    have hdi : S.w d (v i) ≠ 0 := (S.w d).ne_zero_iff.mpr h_eq_hyp_7176
    have hl := combinatorics_graph_le_lem_2270 hdj hdi hj
    rw [S.size, S.size] at hl
    exact combinatorics_graph_le_lem_2820 ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr h_eq_zero_hyp_56) ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr h_eq_hyp_7176) hl
      (S.prop_fld_810 _) (S.prop_fld_810 _)

theorem combinatorics_graph_eq_lem_3742 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : norm_le_lem w (u ∘ τ) = norm_le_lem w u := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem combinatorics_graph_eq_lem_5788 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  simp only [pp, combinatorics_graph_eq_lem_3742, Function.comp]

theorem combinatorics_graph_eq_lem_816 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (u ∘ τ) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := by
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [combinatorics_graph_eq_lem_5788]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [combinatorics_graph_eq_lem_5788] using this

theorem combinatorics_graph_eq_lem_4868 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : artinGaloisDef_26 D x⁻¹ = -artinGaloisDef_26 D x := by
  by_cases hx : x = 0
  · simp [artinGaloisDef_26, hx]
  · simp only [artinGaloisDef_26, Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem combinatorics_graph_eq_lem_1814 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], combinatorics_graph_eq_lem_4868,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]

theorem combinatorics_graph_eq_lem_4728 (a b c : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (b = swap 1 a 2 ∧ c = swap 1 a 3) ∨ (b = swap 1 a 3 ∧ c = swap 1 a 2) := by
  revert a b c
  decide

theorem combinatorics_graph_prop_lem_546 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (hτ : τ 0 = 0) :
    IsCombinatoricsGraphExistsPred20 D w (u ∘ τ) → IsCombinatoricsGraphExistsPred20 D w u := by
  rintro ⟨i, hi⟩
  set ρ : Perm (Fin 4) := (swap 1 i.succ).trans τ with h_step_hyp_49854
  have hρ : coreArithmeticDef_2112 i (u ∘ τ) = u ∘ ρ := by
    ext k; simp [coreArithmeticDef_2112, ρ]
  have h_lt_hyp_894 : ρ 0 = 0 := by
    simp only [h_step_hyp_49854, Equiv.trans_apply]
    rw [swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hτ]
  have coeff_ne_zero_of_val_lem : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have h1 : ρ 1 ≠ 0 := h_lt_hyp_894 ▸ coeff_ne_zero_of_val_lem 1 0 (by decide)
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j.succ = ρ 1 := ⟨(ρ 1).pred h1, Fin.succ_pred _ _⟩
  refine ⟨j, ?_⟩
  rw [hρ, combinatorics_graph_eq_lem_816] at hi
  have e1 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (u ∘ ρ) = max (pp D w u 0 (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
    simp only [Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2, combinatorics_graph_eq_lem_5788, h_lt_hyp_894]
  have e2 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 j u) =
      max (pp D w u 0 (ρ 1)) (pp D w u (swap 1 (ρ 1) 2) (swap 1 (ρ 1) 3)) := by
    have : coreArithmeticDef_2112 j u = u ∘ (swap 1 j.succ : Perm (Fin 4)) := rfl
    rw [this]
    simp only [Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2, combinatorics_graph_eq_lem_5788, hj]
    rw [swap_apply_of_ne_of_ne (by decide) (hj ▸ Fin.succ_ne_zero j).symm, swap_apply_left]
  have matrix_linear_eq_lem_9940 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 j u) = Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (u ∘ ρ) := by
    rw [e1, e2]
    rcases combinatorics_graph_eq_lem_4728 (ρ 1) (ρ 2) (ρ 3) h1 (h_lt_hyp_894 ▸ coeff_ne_zero_of_val_lem 2 0 (by decide))
      (h_lt_hyp_894 ▸ coeff_ne_zero_of_val_lem 3 0 (by decide)) (coeff_ne_zero_of_val_lem 1 2 (by decide)) (coeff_ne_zero_of_val_lem 1 3 (by decide))
      (coeff_ne_zero_of_val_lem 2 3 (by decide)) with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · rw [hb, hc]
    · rw [hb, hc, combinatorics_graph_eq_lem_1814 D w u (swap 1 (ρ 1) 3)]
  rw [matrix_linear_eq_lem_9940]
  exact hi

theorem combinatorics_graph_le_lem_1316 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ) (two : (2 : F) ≠ 0)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (-x) (-y)) ≤ max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) := by
  have h2 : w 2 ≠ 0 := by simpa using two
  have prop_fld_1244 : δ 0 = 0 := by
    have := hδ.add 0 0
    simpa using this
  have hneg : ∀ z : F, w (δ (-z) + δ z) ≤ w 2 * w z := by
    intro z
    have := hδ.add z (-z)
    rw [add_neg_cancel, prop_fld_1244, Valuation.map_neg, max_self, ← Valuation.map_neg] at this
    simpa [add_comm] using this
  set e1 := δ (-x) + δ x with he1
  set e2 := δ (-y) + δ y with matrix_linear_eq_lem_6442
  have key : combinatoricsGraphDef_306 D δ (-x) (-y) = combinatoricsGraphDef_306 D δ x y + ((e2 / y) * artinGaloisDef_26 D x - (e1 / x) * artinGaloisDef_26 D y) / 2 := by
    have a1 : δ (-x) = e1 - δ x := by rw [he1]; ring
    have a2 : δ (-y) = e2 - δ y := by rw [matrix_linear_eq_lem_6442]; ring
    simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, map_neg, a1, a2]
    field_simp
    ring
  have b : ∀ (e z t : F), z ≠ 0 → w e ≤ w 2 * w z → w (e / z * t) ≤ w 2 * w t := by
    intro e z t hz he
    have hz' : w z ≠ 0 := by simpa using hz
    rw [map_mul, Valuation.map_div, div_eq_mul_inv]
    calc w e * (w z)⁻¹ * w t ≤ w 2 * w z * (w z)⁻¹ * w t := by gcongr
      _ = w 2 * w t := by rw [mul_assoc (w 2), mul_inv_cancel₀ hz', mul_one]
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr h2)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · calc _ ≤ w 2 * w (artinGaloisDef_26 D x) := b _ _ _ hy (hneg y)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_left _ _
  · calc _ ≤ w 2 * w (artinGaloisDef_26 D y) := b _ _ _ hx (hneg x)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_right _ _

theorem combinatorics_graph_prop_lem_1636 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (hN : IsPrimeSpectrumIdealNormIdealExistsPred34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (polynomial_rings_eq_lem_1442 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0) (hq : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ MatrixLinearExpansionNs D (S.w d) (coreArithmeticDef_2112 i (u ∘ σ)))) (h2 : (S.w d) ((u ∘ σ) 0) = norm_le_lem (S.w d) (u ∘ σ))
    (h_eq_hyp_8490 : (∀ i, ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i (u ∘ σ)))) (h2' : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 0) = norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ))
    (hz : ¬ IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u) :
    nu_2 S.polynomial_rings_lt_lem_158 u ((complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (complexAnalyticDef_2 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.polynomial_rings_lt_lem_158 2 ^ 49 * PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have two : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rw [map_ofNat, map_zero] at h
    exact h
  have h_step_hyp_3070 := hS K F D u hu S.polynomial_rings_lt_lem_158 S.δ0 q0 h2 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442
  have h_step_hyp_38658 : norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ) = norm_le_lem S.polynomial_rings_lt_lem_158 u := combinatorics_graph_eq_lem_3742 _ _ _
  have witt_subspace_prop_lem_538 : ¬ IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 (u ∘ σ) := fun h => hz (combinatorics_graph_prop_lem_546 D S.polynomial_rings_lt_lem_158 u σ hσ h)
  have h_eq_hyp_1778 : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u = (max (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (u ∘ σ))
      (Finset.univ.sup fun k => det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 ((u ∘ σ) ∘ swap 0 k))) ^ 14 := by
    rw [← h_step_hyp_3070.2.1 σ]
    simp only [Arithmetic2.LevelSeven.PolynomialRingsNs1248, witt_subspace_prop_lem_538, ↓reduceDIte]
  set v := u ∘ σ with core_arithmetic_eq_lem_15176
  set M := max (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 v) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 (v ∘ swap 0 k))
    with hM
  set w := S.polynomial_rings_lt_lem_158 with hw
  set N := norm_le_lem w u with hN
  have h_ne_zero_hyp_1860 : ∀ i, v i ≠ 0 := fun i => hu.ne (σ i)
  have abs_sum_le_lem_246 : v 0 = u 0 := by simp [core_arithmetic_eq_lem_15176, hσ]
  have hw0 : w (v 0) = N := h2'.trans h_step_hyp_38658
  have val_fld_4070 : N ≠ 0 := by rw [← hw0]; simpa using h_ne_zero_hyp_1860 0
  have h_le_hyp_1950 : 0 < N := zero_lt_iff.mpr val_fld_4070
  have hle : ∀ i, w (v i) ≤ N := fun i =>
    h_step_hyp_38658 ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, u i = ∏ i, v i := (Equiv.prod_comp σ u).symm
  set P := w (∏ i, v i) with hP
  have h_step_hyp_23492 : P = N * w (v 1) * w (v 2) * w (v 3) := by
    rw [hP, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw0]
  set x := v 1 / v 3 with hx
  set y := v 2 / v 3 with hy
  have hx0 : x ≠ 0 := div_ne_zero (h_ne_zero_hyp_1860 1) (h_ne_zero_hyp_1860 3)
  have hy0 : y ≠ 0 := div_ne_zero (h_ne_zero_hyp_1860 2) (h_ne_zero_hyp_1860 3)
  set s := max (w (combinatoricsGraphDef_306 D S.δ0 x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) with hs
  have norm_abs_exists_lem_4 : P * w (combinatoricsGraphDef_306 D S.δ0 x y) ^ 7 / N ^ 4 ≤ M := by
    have e : det_deriv_eq_lem_6 D w S.δ0 v = P * w (combinatoricsGraphDef_306 D S.δ0 x y) ^ 7 / N ^ 4 := by
      simp only [det_deriv_eq_lem_6, map_mul, map_pow, h_step_hyp_38658, hP, hx, hy]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    have := Finset.le_sup (f := fun k => det_deriv_eq_lem_6 D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 0)
    simpa using this
  have tom : ∀ a b : Fin 4, (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) →
      P * w (artinGaloisDef_26 D (v a / v 3)) ^ 7 / N ^ 4 ≤ M := by
    intro a b hab
    have hep : pp D w v a 3 ≤ M := by
      refine le_trans ?_ (le_max_left _ _)
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, 3))
    refine le_trans ?_ hep
    have h_step_hyp_10014 : pp D w v a 3 = w (v a) * w (v 3) * w (artinGaloisDef_26 D (v a / v 3)) ^ 7 / N ^ 2 := by
      simp only [pp, map_mul, map_pow, h_step_hyp_38658]
    rw [h_step_hyp_10014, h_step_hyp_23492]
    have e : N * w (v 1) * w (v 2) * w (v 3) = N * w (v a) * w (v b) * w (v 3) := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [mul_assoc N, mul_comm (w (v 1)), ← mul_assoc N]
    rw [e]
    have e2 : N * w (v a) * w (v b) * w (v 3) * w (artinGaloisDef_26 D (v a / v 3)) ^ 7 / N ^ 4 =
        w (v a) * w (v 3) * w (artinGaloisDef_26 D (v a / v 3)) ^ 7 / N ^ 2 * (w (v b) / N) := by
      field_simp
    rw [e2]
    calc _ ≤ w (v a) * w (v 3) * w (artinGaloisDef_26 D (v a / v 3)) ^ 7 / N ^ 2 * 1 := by
          gcongr
          exact (div_le_iff₀ h_le_hyp_1950).2 (by simpa using hle b)
      _ = _ := mul_one _
  have core_arithmetic_eq_lem_9912 : P * w (artinGaloisDef_26 D x) ^ 7 / N ^ 4 ≤ M := tom 1 2 (Or.inl ⟨rfl, rfl⟩)
  have ty : P * w (artinGaloisDef_26 D y) ^ 7 / N ^ 4 ≤ M := tom 2 1 (Or.inr ⟨rfl, rfl⟩)
  have core_arithmetic_eq_lem_17954 : P * s ^ 7 / N ^ 4 ≤ M := by
    have hc : s = w (combinatoricsGraphDef_306 D S.δ0 x y) ∨ s = w (artinGaloisDef_26 D x) ∨ s = w (artinGaloisDef_26 D y) := by
      rcases max_choice (w (combinatoricsGraphDef_306 D S.δ0 x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) with h | h
      · exact Or.inl (hs.trans h)
      · rcases max_choice (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y)) with h' | h'
        · exact Or.inr (Or.inl ((hs.trans h).trans h'))
        · exact Or.inr (Or.inr ((hs.trans h).trans h'))
    rcases hc with e | e | e <;> rw [e] <;> assumption
  have log_height_finrank_log_le_lem_8 : size D w S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤ s := by
    have h_step_hyp_58042 : ∀ z : F, artinGaloisDef_26 D (-z) = artinGaloisDef_26 D z := fun z => by simp [artinGaloisDef_26, neg_div_neg_eq]
    rw [neg_div, neg_div]
    unfold size
    rw [h_step_hyp_58042, h_step_hyp_58042]
    exact max_le (combinatorics_graph_le_lem_1316 D w S.δ0 (by simpa using S.matrix_linear_eq_lem_1908) two x y hx0 hy0)
      (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)))
  have hU := hA.2.2.2 K F D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d (-v 1 / v 3) (-v 2 / v 3)
    (div_ne_zero (neg_ne_zero.mpr (h_ne_zero_hyp_1860 1)) (h_ne_zero_hyp_1860 3))
    (div_ne_zero (neg_ne_zero.mpr (h_ne_zero_hyp_1860 2)) (h_ne_zero_hyp_1860 3))
  have hXY : w (complexAnalyticDef_2 D S.δ0 q0 v - complexAnalyticDef_2 D (S.δ d) (q d) v) ≤ w 2 * s ^ 2 := by
    rw [Valuation.map_sub_swap]
    exact hU.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le log_height_finrank_log_le_lem_8 2))
  rw [h_eq_hyp_1778]
  unfold nu_2
  rw [← sub_div, abs_sum_le_lem_246, mvpoly_poly_tot_deg_le_lem_206]
  have matrix_linear_eq_lem_9940 : w ((∏ i, v i) ^ 2 * ((complexAnalyticDef_2 D S.δ0 q0 v - complexAnalyticDef_2 D (S.δ d) (q d) v) / u 0) ^ 7 / u 0) =
      P ^ 2 * w (complexAnalyticDef_2 D S.δ0 q0 v - complexAnalyticDef_2 D (S.δ d) (q d) v) ^ 7 / N ^ 8 := by
    rw [← abs_sum_le_lem_246]
    simp only [map_mul, map_pow, Valuation.map_div, hw0, hP]
    field_simp
  rw [matrix_linear_eq_lem_9940]
  have matrix_linear_eq_lem_662 : P ^ 2 * (w 2 * s ^ 2) ^ 7 / N ^ 8 = w 2 ^ 7 * (P * s ^ 7 / N ^ 4) ^ 2 := by
    field_simp
  calc (P ^ 2 * w (complexAnalyticDef_2 D S.δ0 q0 v - complexAnalyticDef_2 D (S.δ d) (q d) v) ^ 7 / N ^ 8) ^ 7
      ≤ (P ^ 2 * (w 2 * s ^ 2) ^ 7 / N ^ 8) ^ 7 :=
        pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
          (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hXY 7)) zero_le) 7
    _ = w 2 ^ 49 * (P * s ^ 7 / N ^ 4) ^ 14 := by rw [matrix_linear_eq_lem_662, mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ w 2 ^ 49 * M ^ 14 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le core_arithmetic_eq_lem_17954 14)

theorem combinatorics_graph_eq_lem_2572 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : artinGaloisDef_26 D (g * h) = artinGaloisDef_26 D g + artinGaloisDef_26 D h := by
  simp only [artinGaloisDef_26, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_890 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : artinGaloisDef_26 D (-g) = artinGaloisDef_26 D g := by
  simp only [artinGaloisDef_26, Derivation.map_neg, neg_div_neg_eq]

theorem combinatorics_graph_eq_lem_2190 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    w (artinGaloisDef_26 D (b / a)) = w (artinGaloisDef_26 D (a / b)) := by
  have e := combinatorics_graph_eq_lem_2572 D (div_ne_zero ha hb) (div_ne_zero hb ha)
  rw [show a / b * (b / a) = 1 by field_simp] at e
  have e1 : artinGaloisDef_26 D (1 : F) = 0 := by simp [artinGaloisDef_26]
  rw [e1] at e
  have : artinGaloisDef_26 D (b / a) = - artinGaloisDef_26 D (a / b) := by linear_combination -e
  rw [this, Valuation.map_neg]

theorem combinatorics_graph_eq_lem_4290 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D (x / z) - artinGaloisDef_26 D (y / z) := by
  have e := combinatorics_graph_eq_lem_2572 D (div_ne_zero hx hy) (div_ne_zero hy hz)
  rw [show x / y * (y / z) = x / z by field_simp] at e
  rw [e]; ring

theorem combinatorics_graph_le_lem_666 {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0)
    (a b c d : F) (ha : w a ≤ w 2) (hb : w b ≤ w 2) :
    w ((a * c + b * d) / 2) ≤ max (w c) (w d) := by
  have core_arithmetic_exists_lem_718 : 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  rw [map_div₀, div_le_iff₀ core_arithmetic_exists_lem_718]
  refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) ha
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) hb

theorem combinatorics_graph_eq_zero_lem_450 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) : δ 0 = 0 := by
  have h := hap.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff] at h
  linear_combination -h

theorem combinatorics_graph_le_lem_224 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) {A : F} (hA : A ≠ 0) : w ((δ (-A) + δ A) / A) ≤ w 2 := by
  have h := hap.add A (-A)
  rw [add_neg_cancel, combinatorics_graph_eq_zero_lem_450 w δ hap, Valuation.map_neg, max_self,
    Nat.cast_ofNat] at h
  have hA' : 0 < w A := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hA)
  rw [map_div₀, div_le_iff₀ hA']
  rw [show (0 : F) - δ A - δ (-A) = -(δ (-A) + δ A) by ring, Valuation.map_neg] at h
  exact h

theorem combinatorics_graph_le_lem_564 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {A B : F}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (-A) (-B)) ≤ max (w (combinatoricsGraphDef_306 D δ A B)) (max (w (artinGaloisDef_26 D A)) (w (artinGaloisDef_26 D B))) := by
  have key : combinatoricsGraphDef_306 D δ (-A) (-B) = combinatoricsGraphDef_306 D δ A B +
      ((-((δ (-A) + δ A) / A)) * artinGaloisDef_26 D B + ((δ (-B) + δ B) / B) * artinGaloisDef_26 D A) / 2 := by
    simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, Derivation.map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le_max le_rfl ?_)
  refine (combinatorics_graph_le_lem_666 w h2 _ _ _ _ ?_ (combinatorics_graph_le_lem_224 w δ hap hB)).trans ?_
  · rw [Valuation.map_neg]; exact combinatorics_graph_le_lem_224 w δ hap hA
  · rw [max_comm]

theorem combinatorics_graph_eq_lem_5892 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (A B : F) : combinatoricsGraphDef_306 D δ B A = - combinatoricsGraphDef_306 D δ A B := by
  simp only [combinatoricsGraphDef_306, symbol]
  ring

theorem combinatorics_graph_le_lem_1982 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0)
    {A B : F} (hA : A ≠ 0) (hB : B ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (A / B) B⁻¹ + combinatoricsGraphDef_306 D δ A B) ≤ max (w (artinGaloisDef_26 D B)) (w (artinGaloisDef_26 D (A / B))) := by
  have key : combinatoricsGraphDef_306 D δ (A / B) B⁻¹ + combinatoricsGraphDef_306 D δ A B =
      (((δ A - A / B * δ B - B * δ (A / B)) / A) * artinGaloisDef_26 D B +
        (-(B * δ B⁻¹ + B⁻¹ * δ B)) * artinGaloisDef_26 D (A / B)) / 2 := by
    simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, Derivation.leibniz_div, Derivation.leibniz_inv, smul_eq_mul]
    field_simp
    ring
  rw [key]
  have hA' : 0 < w A := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hA)
  refine combinatorics_graph_le_lem_666 w h2 _ _ _ _ ?_ ?_
  · have h := hap.mul (A / B) B
    rw [div_mul_cancel₀ A hB, Nat.cast_ofNat, ← Valuation.map_mul, div_mul_cancel₀ A hB] at h
    rw [map_div₀, div_le_iff₀ hA']
    exact h
  · have h := hap.mul B B⁻¹
    rw [mul_inv_cancel₀ hB, Nat.cast_ofNat, ← Valuation.map_mul, mul_inv_cancel₀ hB,
      Valuation.map_one, mul_one] at h
    have h1 := hap.mul 1 1
    rw [mul_one, Nat.cast_ofNat, Valuation.map_one, mul_one, mul_one, one_mul] at h1
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h1
    rw [Valuation.map_neg, show B * δ B⁻¹ + B⁻¹ * δ B = δ 1 - (δ 1 - B * δ B⁻¹ - B⁻¹ * δ B) by ring]
    exact (Valuation.map_sub w _ _).trans (max_le h1 h)

theorem combinatorics_graph_le_lem_1362 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (x / y) (z / y)) ≤
      max (w (combinatoricsGraphDef_306 D δ (x / z) (y / z))) (max (w (artinGaloisDef_26 D (y / z))) (w (artinGaloisDef_26 D (x / y)))) := by
  have h := combinatorics_graph_le_lem_1982 D w δ hap h2 (div_ne_zero hx hz) (div_ne_zero hy hz)
  rw [show x / z / (y / z) = x / y by field_simp, inv_div] at h
  rw [show combinatoricsGraphDef_306 D δ (x / y) (z / y) = (combinatoricsGraphDef_306 D δ (x / y) (z / y) + combinatoricsGraphDef_306 D δ (x / z) (y / z)) -
    combinatoricsGraphDef_306 D δ (x / z) (y / z) by ring]
  refine (Valuation.map_sub w _ _).trans ?_
  rw [max_comm]
  exact max_le_max le_rfl h

theorem combinatorics_graph_ne_zero_lem_68 : ∀ a b c : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
    (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 2) ∨
    (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1) := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp

theorem combinatorics_graph_le_lem_694 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0)
    (t : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, t i ≠ 0) (a b c : Fin 4)
    (habc : (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 2) ∨
      (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1)) :
    size D w δ (-t a / t c) (-t b / t c) ≤ max (w (combinatoricsGraphDef_306 D δ (t 1 / t 3) (t 2 / t 3)))
      (max (max (w (artinGaloisDef_26 D (t 1 / t 2))) (w (artinGaloisDef_26 D (t 1 / t 3)))) (w (artinGaloisDef_26 D (t 2 / t 3)))) := by
  have hn := combinatorics_graph_le_lem_564 D w δ hap h2 (div_ne_zero (coeff_ne_zero_of_val_lem a) (coeff_ne_zero_of_val_lem c))
    (div_ne_zero (coeff_ne_zero_of_val_lem b) (coeff_ne_zero_of_val_lem c))
  have hs : size D w δ (-t a / t c) (-t b / t c) ≤ max (w (combinatoricsGraphDef_306 D δ (t a / t c) (t b / t c)))
      (max (w (artinGaloisDef_26 D (t a / t c))) (w (artinGaloisDef_26 D (t b / t c)))) := by
    unfold size
    rw [neg_div, neg_div, combinatorics_graph_eq_lem_890, combinatorics_graph_eq_lem_890]
    exact max_le hn (le_max_right _ _)
  refine hs.trans ?_
  have h_eq_hyp_8740 := combinatorics_graph_eq_lem_2190 D w (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 2)
  have h_step_hyp_46870 := combinatorics_graph_eq_lem_2190 D w (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have h_step_hyp_56090 := combinatorics_graph_eq_lem_2190 D w (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)
  have s := fun i j => congrArg w (combinatorics_graph_eq_lem_5892 D δ (t i / t 3) (t j / t 3))
  have s2 := fun i j => congrArg w (combinatorics_graph_eq_lem_5892 D δ (t i / t 2) (t j / t 2))
  have s1 := fun i j => congrArg w (combinatorics_graph_eq_lem_5892 D δ (t i / t 1) (t j / t 1))
  have h_eq_hyp_5622 := combinatorics_graph_le_lem_1362 D w δ hap h2 (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)
  have h_eq_hyp_1486 := combinatorics_graph_le_lem_1362 D w δ hap h2 (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  simp only [Valuation.map_neg] at s s2 s1
  rcases habc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · (try simp only [max_le_iff]); (repeat' apply And.intro)
    all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2]
    (try simp only [max_le_iff]); (repeat' apply And.intro)
    all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [h_step_hyp_56090]
    refine max_le (h_eq_hyp_5622.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s2 1 3, h_step_hyp_56090]
    refine max_le (h_eq_hyp_5622.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2] at h_eq_hyp_1486
    rw [h_eq_hyp_8740] at h_eq_hyp_1486
    rw [h_eq_hyp_8740, h_step_hyp_46870]
    refine max_le (h_eq_hyp_1486.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2] at h_eq_hyp_1486
    rw [h_eq_hyp_8740] at h_eq_hyp_1486
    rw [s1 2 3, h_eq_hyp_8740, h_step_hyp_46870]
    refine max_le (h_eq_hyp_1486.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]

theorem combinatorics_graph_eq_lem_1442 {F : Type} [Field F] (w : Valuation F Γ) (t : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : norm_le_lem w (t ∘ π) = norm_le_lem w t := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((t ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using this

theorem combinatorics_graph_eq_lem_350 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (π : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (t ∘ π) i j = pp D w t (π i) (π j) := by
  unfold pp
  rw [combinatorics_graph_eq_lem_1442]
  rfl

theorem combinatorics_graph_eq_lem_2552 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (π : Equiv.Perm (Fin 4)) :
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (t ∘ π) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w t := by
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  simp only [combinatorics_graph_eq_lem_350]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w t c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w t (π c.1) (π c.2))
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa using this

theorem combinatorics_graph_eq_lem_1292 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) {i j : Fin 4} (hi : t i ≠ 0) (hj : t j ≠ 0) :
    pp D w t i j = pp D w t j i := by
  unfold pp
  rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_mul,
    Valuation.map_mul, Valuation.map_pow, combinatorics_graph_eq_lem_2190 D w hj hi, mul_comm (w (t i))]

theorem combinatorics_graph_prop_of_sum_lem_70 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (hs : ∑ i, t i = 0) (coeff_ne_zero_of_val_lem : ∀ i, t i ≠ 0)
    (π : Equiv.Perm (Fin 4)) (h0 : π 0 = 0) (h1 : π 1 = 1)
    (h23 : (π 2 = 2 ∧ π 3 = 3) ∨ (π 2 = 3 ∧ π 3 = 2)) : MatrixLinearExpansionNs D w t → MatrixLinearExpansionNs D w (t ∘ π) := by
  rintro ⟨hn, hb1, h_mem_hyp_4052⟩
  have hnn : polynomial_rings_eq_lem_2 D w (t ∘ π) = polynomial_rings_eq_lem_2 D w t := by
    unfold polynomial_rings_eq_lem_2
    rw [combinatorics_graph_eq_lem_350, combinatorics_graph_eq_lem_350, h0, h1]
    rcases h23 with ⟨e2, matrix_linear_eq_lem_9940⟩ | ⟨e2, matrix_linear_eq_lem_9940⟩
    · rw [e2, matrix_linear_eq_lem_9940]
    · rw [e2, matrix_linear_eq_lem_9940, combinatorics_graph_eq_lem_1292 D w t (coeff_ne_zero_of_val_lem 3) (coeff_ne_zero_of_val_lem 2)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hnn, combinatorics_graph_eq_lem_2552]; exact hn
  · simp only [Function.comp_apply, h0, h1]; exact hb1
  · simp only [Function.comp_apply, h0, h1]
    rcases h23 with ⟨_, matrix_linear_eq_lem_9940⟩ | ⟨_, matrix_linear_eq_lem_9940⟩
    · rw [matrix_linear_eq_lem_9940]; exact h_mem_hyp_4052
    · rw [matrix_linear_eq_lem_9940]
      rw [Fin.sum_univ_four] at hs
      have e : t 2 = -((t 0 + t 1) + t 3) := by linear_combination hs
      rw [e, Valuation.map_neg, Valuation.map_add_eq_of_lt_right w h_mem_hyp_4052]
      exact h_mem_hyp_4052

theorem combinatorics_graph_ne_zero_of_sum_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (hs : ∑ i, t i = 0) (coeff_ne_zero_of_val_lem : ∀ i, t i ≠ 0)
    (h0 : w (t 0) = norm_le_lem w t) (h_step_hyp_47996 : ¬ MatrixLinearExpansionNs D w t) (h_mem_hyp_3560 : polynomial_rings_eq_lem_2 D w t < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w t) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 w t ≤ w (t 0 + t 1) / norm_le_lem w t ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 w t ≠ 0 := by
  have pos : ∀ i, 0 < w (t i) := fun i => (Valuation.pos_iff w).2 (coeff_ne_zero_of_val_lem i)
  have hn : 0 < norm_le_lem w t := h0 ▸ pos 0
  have le : ∀ i, w (t i) ≤ norm_le_lem w t := fun i =>
    Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ i)
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  refine ⟨?_, div_ne_zero ?_ hn.ne'⟩
  · apply div_le_div_of_nonneg_right _ zero_le
    have hc : w (t 1) ≤ w (t 0 + t 1) ∨ w (t 3) ≤ w (t 0 + t 1) := by
      by_contra hc
      simp only [not_or, not_le] at hc
      exact h_step_hyp_47996 ⟨h_mem_hyp_3560, hc.1, hc.2⟩
    rcases hc with hc | hc
    · refine (min_le_left _ _).trans ((max_le (le 0) (le 1)).trans ?_)
      rw [← h0]
      have e : t 0 = (t 0 + t 1) - t 1 := by ring
      rw [e]
      exact (Valuation.map_sub w _ _).trans (max_le le_rfl hc) |>.trans_eq (by rw [← e])
    · refine (min_le_right _ _).trans (max_le ?_ hc)
      rw [Fin.sum_univ_four] at hs
      have e : t 2 = -((t 0 + t 1) + t 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact (Valuation.map_add w _ _).trans (max_le le_rfl hc)
  · exact (lt_min (lt_max_of_lt_left (pos 0)) (lt_max_of_lt_left (pos 2))).ne'

theorem prod_prop_of_sum_lem_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (t : Fin 4 → F) (X : F) (hs : ∑ i, t i = 0)
    (coeff_ne_zero_of_val_lem : ∀ i, t i ≠ 0) (h0 : w (t 0) = norm_le_lem w t) (h_step_hyp_47996 : ¬ MatrixLinearExpansionNs D w t)
    (h_mem_hyp_3560 : polynomial_rings_eq_lem_2 D w t < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w t)
    (hX : w X ≤ w 2 * max (w (combinatoricsGraphDef_306 D δ (t 1 / t 3) (t 2 / t 3)))
      (max (max (w (artinGaloisDef_26 D (t 1 / t 2))) (w (artinGaloisDef_26 D (t 1 / t 3)))) (w (artinGaloisDef_26 D (t 2 / t 3)))) ^ 2) :
    w ((∏ i, t i) ^ 2 * (X / t 0) ^ 7 / t 0) ^ 7 ≤ w 2 ^ 49 * Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ t := by
  have hT : t 0 ≠ 0 := coeff_ne_zero_of_val_lem 0
  have hn : 0 < w (t 0) := (Valuation.pos_iff w).2 hT
  have le : ∀ i, w (t i) ≤ w (t 0) := fun i =>
    (Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ i)).trans_eq h0.symm
  have gen : ∀ f : F, w X ≤ w 2 * w f ^ 2 →
      w ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0) ^ 7 ≤ Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ t →
      w ((∏ i, t i) ^ 2 * (X / t 0) ^ 7 / t 0) ^ 7 ≤ w 2 ^ 49 * Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ t := by
    intro f hf hz
    have e : w ((∏ i, t i) ^ 2 * (X / t 0) ^ 7 / t 0) ≤
        w (2 ^ 7 * ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0)) := by
      rw [show (2 : F) ^ 7 * ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0) =
        (∏ i, t i) ^ 2 * (2 * f ^ 2 / t 0) ^ 7 / t 0 by ring]
      simp only [map_mul, map_div₀, map_pow]
      gcongr
    calc _ ≤ w (2 ^ 7 * ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0)) ^ 7 :=
          pow_le_pow_left₀ zero_le e 7
      _ = w 2 ^ 49 * w ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0) ^ 7 := by
          rw [map_mul, map_pow, mul_pow, ← pow_mul]
      _ ≤ _ := mul_le_mul' le_rfl hz
  obtain ⟨mvpoly_poly_supp_mem_lem_114, h_ne_zero_hyp_1824⟩ := combinatorics_graph_ne_zero_of_sum_lem_10 D w t hs coeff_ne_zero_of_val_lem h0 h_step_hyp_47996 h_mem_hyp_3560
  have h_lt_hyp_1884 : 0 < matrix_linear_eq_of_mvpoly_poly_lem_4 w t ^ 5 := pow_pos (zero_lt_iff.2 h_ne_zero_hyp_1824) 5
  have MatrixLinearSysNs : (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w t * polynomial_rings_eq_lem_2 D w t) ^ 7 ≤ Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ t := by
    unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342; exact le_max_of_le_left (le_max_left _ _)
  have ArtinGaloisNs2428 : ((w (t 0 + t 1) / norm_le_lem w t) ^ 7 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w t ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w t ^ 5) ^ 7 ≤
      Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ t := by
    unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342; exact le_max_of_le_left (le_max_right _ _)
  have CoreArithmeticNs2932 : Arithmetic2.LevelSeven.prodDef_92 D w δ t ^ 14 ≤ Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ t := by
    unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342; exact le_max_of_le_right (le_max_right _ _)
  have A2 : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w t ^ 2 * matrix_linear_eq_of_mvpoly_poly_lem_4 w t ^ 2 ≤
      (w (t 0 + t 1) / norm_le_lem w t) ^ 7 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w t ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w t ^ 5 := by
    rw [le_div_iff₀ h_lt_hyp_1884]
    calc Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w t ^ 2 * matrix_linear_eq_of_mvpoly_poly_lem_4 w t ^ 2 * matrix_linear_eq_of_mvpoly_poly_lem_4 w t ^ 5
        = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w t ^ 2 * matrix_linear_eq_of_mvpoly_poly_lem_4 w t ^ 7 := by rw [mul_assoc, ← pow_add]
      _ ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w t ^ 2 * (w (t 0 + t 1) / norm_le_lem w t) ^ 7 :=
          mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le mvpoly_poly_supp_mem_lem_114 7)
      _ = _ := mul_comm _ _
  have h_step_hyp_36000 : ∀ i j, pp D w t i j = w (t i * t j * artinGaloisDef_26 D (t i / t j) ^ 7 / t 0 ^ 2) := by
    intro i j
    unfold pp
    rw [← h0, map_div₀, map_pow]
  have hpp : ∀ i j, w (t i * t j * artinGaloisDef_26 D (t i / t j) ^ 7 / t 0 ^ 2) ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w t := by
    intro i j
    rw [← h_step_hyp_36000]
    unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w t c.1 c.2) (Finset.mem_univ (i, j))
  have h_step_hyp_55776 : ∀ i, i = 2 ∨ i = 3 → w (t i) / w (t 0) ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w t := by
    intro i hi
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [← h0]
    refine div_le_div_of_nonneg_right (le_min ((le i).trans (le_max_left _ _)) ?_) zero_le
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have cross : ∀ i j k, i ≠ 0 → (k = 2 ∨ k = 3) →
      (∏ i, t i) ^ 2 * (artinGaloisDef_26 D (t i / t j) ^ 2 / t 0) ^ 7 / t 0 =
        (t i * t j * artinGaloisDef_26 D (t i / t j) ^ 7 / t 0 ^ 2) ^ 2 * (t k / t 0) ^ 2 →
      w ((∏ i, t i) ^ 2 * (artinGaloisDef_26 D (t i / t j) ^ 2 / t 0) ^ 7 / t 0) ^ 7 ≤
        Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ t := by
    intro i j k _ hk e
    refine le_trans ?_ ArtinGaloisNs2428
    apply pow_le_pow_left₀ zero_le _ 7
    rw [e, map_mul, map_pow, map_pow, map_div₀ w (t k)]
    exact (mul_le_mul' (pow_le_pow_left₀ zero_le (hpp i j) 2)
      (pow_le_pow_left₀ zero_le (h_step_hyp_55776 k hk) 2)).trans A2
  rcases max_choice (w (combinatoricsGraphDef_306 D δ (t 1 / t 3) (t 2 / t 3)))
    (max (max (w (artinGaloisDef_26 D (t 1 / t 2))) (w (artinGaloisDef_26 D (t 1 / t 3)))) (w (artinGaloisDef_26 D (t 2 / t 3))))
    with hm | hm <;> rw [hm] at hX
  · refine gen _ hX (le_trans (le_of_eq ?_) CoreArithmeticNs2932)
    unfold Arithmetic2.LevelSeven.prodDef_92 at ⊢
    simp only [h_step_hyp_47996, h0, ↓reduceIte]
    unfold det_deriv_eq_lem_6
    rw [← h0, show (∏ i, t i) ^ 2 * (combinatoricsGraphDef_306 D δ (t 1 / t 3) (t 2 / t 3) ^ 2 / t 0) ^ 7 / t 0 =
      ((∏ i, t i) * combinatoricsGraphDef_306 D δ (t 1 / t 3) (t 2 / t 3) ^ 7 / t 0 ^ 4) ^ 2 by field_simp]
    simp only [map_pow, map_div₀, map_mul, ← pow_mul, Nat.reduceMul]
  rcases max_choice (max (w (artinGaloisDef_26 D (t 1 / t 2))) (w (artinGaloisDef_26 D (t 1 / t 3)))) (w (artinGaloisDef_26 D (t 2 / t 3)))
    with matrix_linear_eq_zero_lem_508 | matrix_linear_eq_zero_lem_508 <;> rw [matrix_linear_eq_zero_lem_508] at hX
  · rcases max_choice (w (artinGaloisDef_26 D (t 1 / t 2))) (w (artinGaloisDef_26 D (t 1 / t 3))) with prop_fld_212 | prop_fld_212 <;>
      rw [prop_fld_212] at hX
    · refine gen _ hX (cross 1 2 3 (by decide) (Or.inr rfl) ?_)
      rw [Fin.prod_univ_four]; field_simp
    · refine gen _ hX (cross 1 3 2 (by decide) (Or.inl rfl) ?_)
      rw [Fin.prod_univ_four]; field_simp
  · refine gen _ hX (le_trans ?_ MatrixLinearSysNs)
    apply pow_le_pow_left₀ zero_le _ 7
    rw [show (∏ i, t i) ^ 2 * (artinGaloisDef_26 D (t 2 / t 3) ^ 2 / t 0) ^ 7 / t 0 =
      (t 2 * t 3 * artinGaloisDef_26 D (t 2 / t 3) ^ 7 / t 0 ^ 2) ^ 2 * (t 1 / t 0) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp]
    rw [map_mul, map_pow, map_pow, map_div₀ w (t 1)]
    have h1 : (w (t 1) / w (t 0)) ^ 2 ≤ 1 := pow_le_one₀ zero_le ((div_le_one₀ hn).2 (le 1))
    have hnn : w (t 2 * t 3 * artinGaloisDef_26 D (t 2 / t 3) ^ 7 / t 0 ^ 2) ≤ polynomial_rings_eq_lem_2 D w t := by
      rw [← h_step_hyp_36000]
      unfold polynomial_rings_eq_lem_2
      exact le_max_right _ _
    calc _ ≤ w (t 2 * t 3 * artinGaloisDef_26 D (t 2 / t 3) ^ 7 / t 0 ^ 2) ^ 2 * 1 := mul_le_mul' le_rfl h1
      _ = w (t 2 * t 3 * artinGaloisDef_26 D (t 2 / t 3) ^ 7 / t 0 ^ 2) *
          w (t 2 * t 3 * artinGaloisDef_26 D (t 2 / t 3) ^ 7 / t 0 ^ 2) := by rw [mul_one, sq]
      _ ≤ _ := mul_le_mul' (hpp 2 3) hnn

theorem combinatorics_graph_prop_lem_568 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (hN : IsPrimeSpectrumIdealNormIdealExistsPred34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (polynomial_rings_eq_lem_1442 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0) (hq : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ MatrixLinearExpansionNs D (S.w d) (coreArithmeticDef_2112 i (u ∘ σ)))) (h2 : (S.w d) ((u ∘ σ) 0) = norm_le_lem (S.w d) (u ∘ σ))
    (h_eq_hyp_8490 : (∀ i, ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i (u ∘ σ)))) (h2' : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 0) = norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ))
    (hz : IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u) :
    nu_2 S.polynomial_rings_lt_lem_158 u ((complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (complexAnalyticDef_2 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.polynomial_rings_lt_lem_158 2 ^ 49 * PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have e : (algebraMap K F) 2 = 2 := map_ofNat _ 2
    rw [← e]
    exact (map_ne_zero (algebraMap K F)).2 two_ne_zero
  have hap := S.matrix_linear_eq_lem_1908
  unfold Arithmetic2.LevelSeven.PolynomialRingsNs1248
  rw [dite_cond_eq_true (eq_true hz)]
  obtain ⟨t, ht⟩ : ∃ t, t = coreArithmeticDef_2112 hz.choose u := ⟨_, rfl⟩
  have hspec : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 t < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u := ht ▸ hz.choose_spec
  rw [← ht]
  set τ := Equiv.swap (1 : Fin 4) hz.choose.succ with hτ
  have htu : t = u ∘ τ := ht
  have h_le_hyp_8702 : τ 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero hz.choose).symm
  have matrix_linear_exists_lem_1318 : t 0 = u 0 := by rw [htu, Function.comp_apply, h_le_hyp_8702]
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, t i = ∏ i, u i := by rw [htu]; exact Equiv.prod_comp τ u
  have hsum : ∑ i, t i = 0 := by
    rw [htu]
    exact (Equiv.sum_comp τ u).trans hu.eq
  have htne : ∀ j, t j ≠ 0 := fun j => by rw [htu]; exact hu.ne _
  have h0t : S.polynomial_rings_lt_lem_158 (t 0) = norm_le_lem S.polynomial_rings_lt_lem_158 t := by
    rw [htu, combinatorics_graph_eq_lem_1442, Function.comp_apply, h_le_hyp_8702]
    simpa [hσ, combinatorics_graph_eq_lem_1442] using h2'
  have h_mem_hyp_3560 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 t < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 t := by
    rw [htu, combinatorics_graph_eq_lem_2552]
    rw [htu] at hspec
    exact hspec
  set ρ := σ.trans τ with hρ
  have core_arithmetic_eq_lem_15176 : u ∘ σ = t ∘ ρ := by
    funext k
    simp [htu, hρ, hτ, Equiv.swap_apply_self]
  have h_lt_hyp_894 : ρ 0 = 0 := by simp [hρ, hσ, h_le_hyp_8702]
  have hinj : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have hcases := combinatorics_graph_ne_zero_lem_68 (ρ 1) (ρ 2) (ρ 3)
    (fun e => absurd (h_lt_hyp_894.trans e.symm) (hinj 0 1 (by decide)))
    (fun e => absurd (h_lt_hyp_894.trans e.symm) (hinj 0 2 (by decide)))
    (fun e => absurd (h_lt_hyp_894.trans e.symm) (hinj 0 3 (by decide)))
    (hinj 1 2 (by decide)) (hinj 1 3 (by decide)) (hinj 2 3 (by decide))
  have h_step_hyp_47996 : ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 t := by
    intro hN
    have key : ∀ j : Fin 3, (ρ (Equiv.swap 1 j.succ 1) = 1) →
        ((ρ (Equiv.swap 1 j.succ 2) = 2 ∧ ρ (Equiv.swap 1 j.succ 3) = 3) ∨
          (ρ (Equiv.swap 1 j.succ 2) = 3 ∧ ρ (Equiv.swap 1 j.succ 3) = 2)) → False := by
      intro j e1 h_sum_mem_hyp_66
      apply h_eq_hyp_8490 j
      have e : coreArithmeticDef_2112 j (u ∘ σ) = t ∘ ((Equiv.swap 1 j.succ).trans ρ) := by
        rw [core_arithmetic_eq_lem_15176]; rfl
      rw [e]
      refine combinatorics_graph_prop_of_sum_lem_70 D S.polynomial_rings_lt_lem_158 t hsum htne _ ?_ e1 h_sum_mem_hyp_66 hN
      show ρ (Equiv.swap 1 j.succ 0) = 0
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm, h_lt_hyp_894]
    rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact key 0 (by simpa using a) (Or.inl ⟨by simpa using b, by simpa using c⟩)
    · exact key 1 (by simpa [Equiv.swap_apply_left] using b)
        (Or.inl ⟨by simpa [Equiv.swap_apply_right] using a,
          by simpa [Equiv.swap_apply_of_ne_of_ne] using c⟩)
    · exact key 0 (by simpa using a) (Or.inr ⟨by simpa using b, by simpa using c⟩)
    · exact key 1 (by simpa [Equiv.swap_apply_left] using b)
        (Or.inr ⟨by simpa [Equiv.swap_apply_right] using a,
          by simpa [Equiv.swap_apply_of_ne_of_ne] using c⟩)
    · exact key 2 (by simpa [Equiv.swap_apply_left] using c)
        (Or.inr ⟨by simpa [Equiv.swap_apply_of_ne_of_ne] using b,
          by simpa [Equiv.swap_apply_right] using a⟩)
    · exact key 2 (by simpa [Equiv.swap_apply_left] using c)
        (Or.inl ⟨by simpa [Equiv.swap_apply_of_ne_of_ne] using b,
          by simpa [Equiv.swap_apply_right] using a⟩)
  have hsize := combinatorics_graph_le_lem_694 D S.polynomial_rings_lt_lem_158 S.δ0 hap h_ne_zero_hyp_556 t htne (ρ 1) (ρ 2) (ρ 3) hcases
  have hg : -(u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne _)) (hu.ne _)
  have hh' : -(u ∘ σ) 2 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne _)) (hu.ne _)
  have hU := hA.2.2.2 K F D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d _ _ hg hh'
  have hX : S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) - complexAnalyticDef_2 D (S.δ d) (q d) (u ∘ σ)) ≤ S.polynomial_rings_lt_lem_158 2 *
      max (S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (t 1 / t 3) (t 2 / t 3))) (max (max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (t 1 / t 2)))
        (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (t 1 / t 3)))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (t 2 / t 3)))) ^ 2 := by
    unfold complexAnalyticDef_2
    rw [Valuation.map_sub_swap]
    refine hU.trans ?_
    rw [core_arithmetic_eq_lem_15176]
    gcongr
    exact hsize
  have hs := prod_prop_of_sum_lem_12 D S.polynomial_rings_lt_lem_158 S.δ0 t _ hsum htne h0t h_step_hyp_47996 h_mem_hyp_3560 hX
  rw [mvpoly_poly_tot_deg_le_lem_206, matrix_linear_exists_lem_1318] at hs
  have e : (u ∘ σ) 0 = u 0 := by simp [hσ]
  unfold nu_2
  rw [e, ← sub_div]
  exact hs

theorem combinatorics_graph_eq_lem_5728 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (τ : Perm (Fin 4)) : norm_le_lem w (a ∘ τ) = norm_le_lem w a := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((a ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem combinatorics_graph_eq_lem_3620 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    artinGaloisDef_26 D (b / a) = -artinGaloisDef_26 D (a / b) := by
  have hx : a / b ≠ 0 := div_ne_zero ha hb
  have hy : b / a ≠ 0 := div_ne_zero hb ha
  have hxy : a / b * (b / a) = 1 := by field_simp
  have h := D.leibniz (a / b) (b / a)
  rw [hxy, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  unfold artinGaloisDef_26
  generalize a / b = x at *
  generalize b / a = y at *
  calc D y / y = x * D y := by rw [div_eq_iff hy]; linear_combination (-D y) * hxy
    _ = -(y * D x) := by linear_combination -h
    _ = -(D x / x) := by rw [neg_inj, eq_div_iff hx]; linear_combination (D x) * hxy

theorem combinatorics_graph_eq_lem_1144 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (i j : Fin 4) : pp D w a i j = pp D w a j i := by
  unfold pp
  rw [combinatorics_graph_eq_lem_3620 D (a i) (a j) (ha i) (ha j), Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (a j) (a i)]

theorem combinatorics_graph_eq_lem_4514 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (τ : Perm (Fin 4))
    (i j : Fin 4) : pp D w (a ∘ τ) i j = pp D w a (τ i) (τ j) := by
  simp only [pp, Function.comp_apply, combinatorics_graph_eq_lem_5728]

theorem combinatorics_graph_eq_lem_4134 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (τ : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (a ∘ τ) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w a := by
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [combinatorics_graph_eq_lem_4514]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w a c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (a ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [combinatorics_graph_eq_lem_4514] using this

theorem combinatorics_graph_eq_lem_228 :
    ∀ a b c : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
    ∀ i : Fin 3,
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (0 : Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (0 : Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (0 : Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (0 : Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (0 : Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (0 : Fin 3).succ 2))) ∨
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (1 : Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (1 : Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (1 : Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (1 : Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (1 : Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (1 : Fin 3).succ 2))) ∨
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (2 : Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (2 : Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (2 : Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (2 : Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (2 : Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (2 : Fin 3).succ 2))) := by
  decide

theorem combinatorics_graph_not_lem_64 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu0 : ∀ i, u i ≠ 0)
    (σ : Perm (Fin 4)) (hσ : σ 0 = 0) (hz : ¬ IsCombinatoricsGraphExistsPred20 D w u) : ¬ IsCombinatoricsGraphExistsPred20 D w (u ∘ σ) := by
  rintro ⟨i, hi⟩
  apply hz
  have h_le_hyp_8620 : ∀ k, σ k = ![0, σ 1, σ 2, σ 3] k := by
    intro k; fin_cases k <;> simp [hσ]
  have coeff_ne_zero_of_val_lem : ∀ k, k ≠ 0 → σ k ≠ 0 := fun k hk h => hk (σ.injective (h.trans hσ.symm))
  have hdi : ∀ k l : Fin 4, k ≠ l → σ k ≠ σ l := fun k l artin_galois_exists_lem_838 h => artin_galois_exists_lem_838 (σ.injective h)
  rw [combinatorics_graph_eq_lem_4134] at hi
  have key := combinatorics_graph_eq_lem_228 (σ 1) (σ 2) (σ 3) (coeff_ne_zero_of_val_lem 1 (by decide)) (coeff_ne_zero_of_val_lem 2 (by decide))
    (coeff_ne_zero_of_val_lem 3 (by decide)) (hdi 1 2 (by decide)) (hdi 1 3 (by decide)) (hdi 2 3 (by decide)) i
  simp only [← h_le_hyp_8620] at key
  rcases key with ⟨⟨e0, e1⟩, he⟩ | ⟨⟨e0, e1⟩, he⟩ | ⟨⟨e0, e1⟩, he⟩ <;>
  [refine ⟨0, lt_of_eq_of_lt ?_ hi⟩; refine ⟨1, lt_of_eq_of_lt ?_ hi⟩;
    refine ⟨2, lt_of_eq_of_lt ?_ hi⟩] <;>
  · simp only [Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2, coreArithmeticDef_2112]
    rw [combinatorics_graph_eq_lem_4514 D w (u ∘ σ), combinatorics_graph_eq_lem_4514 D w (u ∘ σ),
      combinatorics_graph_eq_lem_4514 D w u σ, combinatorics_graph_eq_lem_4514 D w u σ, combinatorics_graph_eq_lem_4514 D w u,
      combinatorics_graph_eq_lem_4514 D w u]
    rw [e0, e1]
    rcases he with ⟨e2, matrix_linear_eq_lem_9940⟩ | ⟨e2, matrix_linear_eq_lem_9940⟩
    · rw [e2, matrix_linear_eq_lem_9940]
    · rw [e2, matrix_linear_eq_lem_9940]
      congr 1
      exact combinatorics_graph_eq_lem_1144 D w u hu0 _ _

theorem combinatorics_graph_le_lem_1188 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ) (a b : F)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    size D w δ (-a) (-b) ≤ max (w (combinatoricsGraphDef_306 D δ a b)) (max (w (artinGaloisDef_26 D a)) (w (artinGaloisDef_26 D b))) := by
  have hom : ∀ x : F, artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := fun x => by simp [artinGaloisDef_26, neg_div_neg_eq]
  have h0 : δ 0 = 0 := by
    have := hδ.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have he : ∀ x : F, x ≠ 0 → w ((δ (-x) + δ x) / x) ≤ w 2 := fun x hx => by
    have := hδ.add x (-x)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx))]
    have e : δ (-x) + δ x = -(0 - δ x - δ (-x)) := by ring
    rwa [e, Valuation.map_neg]
  unfold size
  rw [hom, hom]
  refine max_le ?_ (le_max_right _ _)
  by_cases h2 : (2 : F) = 0
  · simp [combinatoricsGraphDef_306, h2]
  have key : combinatoricsGraphDef_306 D δ (-a) (-b) = combinatoricsGraphDef_306 D δ a b +
      ((δ (-b) + δ b) / b * artinGaloisDef_26 D a - (δ (-a) + δ a) / a * artinGaloisDef_26 D b) / 2 := by
    simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le_max le_rfl ?_)
  have core_arithmetic_exists_lem_718 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 core_arithmetic_exists_lem_718)]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w 2 * w (artinGaloisDef_26 D a) := by gcongr; exact he b hb
      _ ≤ _ := by rw [mul_comm]; gcongr;  exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ w 2 * w (artinGaloisDef_26 D b) := by gcongr; exact he a ha
      _ ≤ _ := by rw [mul_comm]; gcongr;  exact le_max_right _ _

theorem combinatorics_graph_prop_lem_170 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (hN : IsPrimeSpectrumIdealNormIdealExistsPred34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (polynomial_rings_eq_lem_1442 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0) (hq : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ MatrixLinearExpansionNs D (S.w d) (coreArithmeticDef_2112 i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < norm_le_lem (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = norm_le_lem (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = norm_le_lem (S.w d) (u ∘ σ))
    (h_eq_hyp_8490 : (∀ i, ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i (u ∘ σ)))) (h_deriv_hyp_28 : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 0) < norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ)) (h2' : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 2) = norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ)) (h_eq_hyp_9622 : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 3) = norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ))
    (hz : ¬ IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u) :
    nu_2 S.polynomial_rings_lt_lem_158 u (((u ∘ σ) 0 * complexAnalyticDef_2 D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      artinGaloisDef_26 D ((u ∘ σ) 1 / (u ∘ σ) 3) * artinGaloisDef_1432 D (u ∘ σ) / (u ∘ σ) 2) -
      ((u ∘ σ) 0 * complexAnalyticDef_2 D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      artinGaloisDef_26 D ((u ∘ σ) 1 / (u ∘ σ) 3) * artinGaloisDef_1432 D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.polynomial_rings_lt_lem_158 2 ^ 49 * PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0 := hu.ne
  have abs_sum_le_lem_246 : (u ∘ σ) 0 = u 0 := by simp [hσ]
  have h_step_hyp_1484 : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 0) = S.polynomial_rings_lt_lem_158 (u 0) := by rw [abs_sum_le_lem_246]
  have hN : norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ) = norm_le_lem S.polynomial_rings_lt_lem_158 u := combinatorics_graph_eq_lem_5728 _ _ _
  rw [hN] at h_deriv_hyp_28 h2' h_eq_hyp_9622
  have h_ne_zero_hyp_1368 : S.polynomial_rings_lt_lem_158 (u 0) ≠ 0 := (Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem 0)
  have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := by rw [← h_eq_hyp_9622]; exact (Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem _)
  have hAN : S.polynomial_rings_lt_lem_158 (u 0) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 u := by rw [← h_step_hyp_1484]; exact h_deriv_hyp_28.le
  have hV1 : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 1) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    rw [← hN]; exact Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 ((u ∘ σ) i)) (Finset.mem_univ 1)
  have hx1 : (u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem _) (coeff_ne_zero_of_val_lem _)
  have hx0 : (u ∘ σ) 0 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem _) (coeff_ne_zero_of_val_lem _)
  have c1 : ((u ∘ σ) ∘ Equiv.swap 0 2) 1 = (u ∘ σ) 1 := by
    simp [swap_apply_of_ne_of_ne]
  have c2 : ((u ∘ σ) ∘ Equiv.swap 0 2) 2 = (u ∘ σ) 0 := by simp
  have matrix_linear_eq_lem_12938 : ((u ∘ σ) ∘ Equiv.swap 0 2) 3 = (u ∘ σ) 3 := by
    simp [swap_apply_of_ne_of_ne]
  have h_step_hyp_32114 : ∀ δ qq : F → F, complexAnalyticDef_2 D δ qq ((u ∘ σ) ∘ Equiv.swap 0 2) =
      sum_eq_lem_32 D δ qq (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 0 / (u ∘ σ) 3)) := by
    intro δ qq
    simp only [complexAnalyticDef_2]
    rw [c1, c2, matrix_linear_eq_lem_12938, neg_div, neg_div]
  have hU := hA.2.2.2 K F D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d (-((u ∘ σ) 1 / (u ∘ σ) 3))
    (-((u ∘ σ) 0 / (u ∘ σ) 3)) (neg_ne_zero.2 hx1) (neg_ne_zero.2 hx0)
  have log_height_finrank_log_le_lem_8 := combinatorics_graph_le_lem_1188 D S.polynomial_rings_lt_lem_158 S.δ0 S.matrix_linear_eq_lem_1908 _ _ hx1 hx0
  rw [h_step_hyp_32114, h_step_hyp_32114]
  have e : ∀ X Y C : F,
      ((u ∘ σ) 0 * X / (u ∘ σ) 2 ^ 2 + C) - ((u ∘ σ) 0 * Y / (u ∘ σ) 2 ^ 2 + C)
      = (u ∘ σ) 0 * (-(Y - X)) / (u ∘ σ) 2 ^ 2 := by intros; ring
  rw [e]
  have h_eq_hyp_1778 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ σ) :=
    ((hS K F D u hu S.polynomial_rings_lt_lem_158 S.δ0 q0 h2 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442).2.1 σ).symm
  have witt_subspace_prop_lem_538 := combinatorics_graph_not_lem_64 D S.polynomial_rings_lt_lem_158 u coeff_ne_zero_of_val_lem σ hσ hz
  rw [h_eq_hyp_1778]
  unfold Arithmetic2.LevelSeven.PolynomialRingsNs1248
  simp only [witt_subspace_prop_lem_538, ↓reduceDIte]
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, u i = ∏ i, (u ∘ σ) i := (Equiv.prod_comp σ u).symm
  have hP : S.polynomial_rings_lt_lem_158 (∏ i, u i) = S.polynomial_rings_lt_lem_158 (u 0) * S.polynomial_rings_lt_lem_158 ((u ∘ σ) 1) * norm_le_lem S.polynomial_rings_lt_lem_158 u * norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    rw [mvpoly_poly_tot_deg_le_lem_206, map_prod]
    simp only [Fin.prod_univ_four]
    rw [h_step_hyp_1484, h2', h_eq_hyp_9622]
  have hjk : det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 2) = S.polynomial_rings_lt_lem_158 (∏ i, u i) *
      S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 /
      norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 4 := by
    unfold det_deriv_eq_lem_6
    have hp2 : ∏ i, ((u ∘ σ) ∘ Equiv.swap 0 2) i = ∏ i, u i :=
      (Equiv.prod_comp _ _).trans (Equiv.prod_comp _ _)
    rw [hp2, combinatorics_graph_eq_lem_5728, hN, map_mul, map_pow, c1, c2, matrix_linear_eq_lem_12938]
  have h_step_hyp_11570 : pp D S.polynomial_rings_lt_lem_158 (u ∘ σ) 1 3 = S.polynomial_rings_lt_lem_158 ((u ∘ σ) 1) * norm_le_lem S.polynomial_rings_lt_lem_158 u *
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 2 := by
    unfold pp
    rw [map_mul, map_mul, map_pow, h_eq_hyp_9622, hN]
  have h_eq_hyp_2822 : pp D S.polynomial_rings_lt_lem_158 (u ∘ σ) 0 3 = S.polynomial_rings_lt_lem_158 (u 0) * norm_le_lem S.polynomial_rings_lt_lem_158 u *
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 2 := by
    unfold pp
    rw [map_mul, map_mul, map_pow, h_eq_hyp_9622, hN, h_step_hyp_1484]
  unfold nu_2
  simp only [map_pow, map_mul, map_div₀, Valuation.map_neg]
  rw [h_step_hyp_1484, h2']
  set M := max (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (u ∘ σ))
    (Finset.univ.sup fun k => det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 k)) with hM
  set A := S.polynomial_rings_lt_lem_158 (u 0) with hA'
  set N := norm_le_lem S.polynomial_rings_lt_lem_158 u with hN'
  set P := S.polynomial_rings_lt_lem_158 (∏ i, u i) with hP'
  set s := size D S.polynomial_rings_lt_lem_158 S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 0 / (u ∘ σ) 3))
    with hs'
  set PolynomialRingsNs1990 := S.polynomial_rings_lt_lem_158 ((u ∘ σ) 1) with hV1'
  have h_le_hyp_1950 : (0 : Γ) < N := zero_lt_iff.2 val_fld_4070
  have h_le_hyp_8360 : A / N ≤ 1 := (div_le_one₀ h_le_hyp_1950).2 hAN
  have h_le_hyp_14590 : PolynomialRingsNs1990 / N ≤ 1 := (div_le_one₀ h_le_hyp_1950).2 hV1
  have hK : P * A ^ 3 * s ^ 7 / N ^ 7 ≤ M := by
    rcases le_max_iff.1 log_height_finrank_log_le_lem_8 with hs | hs
    · calc P * A ^ 3 * s ^ 7 / N ^ 7
          ≤ P * A ^ 3 * S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7
            / N ^ 7 := by
            gcongr; all_goals exact zero_le
        _ = (P * S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 4)
            * (A / N) ^ 3 := by field_simp
        _ ≤ P * S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 4 :=
            mul_le_of_le_one_right' (pow_le_one₀ zero_le h_le_hyp_8360)
        _ = det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 2) := hjk.symm
        _ ≤ M := le_max_of_le_right (Finset.le_sup
            (f := fun k => det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 k)) (Finset.mem_univ 2))
    rcases le_max_iff.1 hs with hs | hs
    · calc P * A ^ 3 * s ^ 7 / N ^ 7
          ≤ P * A ^ 3 * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / N ^ 7 := by
            gcongr; all_goals exact zero_le
        _ = (PolynomialRingsNs1990 * N * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / N ^ 2) * (A / N) ^ 4 := by
            rw [hP]; field_simp
        _ ≤ PolynomialRingsNs1990 * N * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / N ^ 2 :=
            mul_le_of_le_one_right' (pow_le_one₀ zero_le h_le_hyp_8360)
        _ = pp D S.polynomial_rings_lt_lem_158 (u ∘ σ) 1 3 := h_step_hyp_11570.symm
        _ ≤ M := le_max_of_le_left (Finset.le_sup
            (f := fun c : Fin 4 × Fin 4 => pp D S.polynomial_rings_lt_lem_158 (u ∘ σ) c.1 c.2) (Finset.mem_univ (1, 3)))
    · calc P * A ^ 3 * s ^ 7 / N ^ 7
          ≤ P * A ^ 3 * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 7 := by
            gcongr; all_goals exact zero_le
        _ = (A * N * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 2) *
            ((A / N) ^ 3 * (PolynomialRingsNs1990 / N)) := by
            rw [hP]; field_simp
        _ ≤ A * N * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 2 :=
            mul_le_of_le_one_right' (mul_le_one' (pow_le_one₀ zero_le h_le_hyp_8360) h_le_hyp_14590)
        _ = pp D S.polynomial_rings_lt_lem_158 (u ∘ σ) 0 3 := h_eq_hyp_2822.symm
        _ ≤ M := le_max_of_le_left (Finset.le_sup
            (f := fun c : Fin 4 × Fin 4 => pp D S.polynomial_rings_lt_lem_158 (u ∘ σ) c.1 c.2) (Finset.mem_univ (0, 3)))
  calc (P ^ 2 * (A * S.polynomial_rings_lt_lem_158 (sum_eq_lem_32 D (S.δ d) (q d) (-((u ∘ σ) 1 / (u ∘ σ) 3))
          (-((u ∘ σ) 0 / (u ∘ σ) 3)) - sum_eq_lem_32 D S.δ0 q0 (-((u ∘ σ) 1 / (u ∘ σ) 3))
          (-((u ∘ σ) 0 / (u ∘ σ) 3))) / N ^ 2) ^ 7 / A) ^ 7
      ≤ (P ^ 2 * (A * (S.polynomial_rings_lt_lem_158 2 * s ^ 2) / N ^ 2) ^ 7 / A) ^ 7 := by
            gcongr; all_goals exact zero_le
    _ = (S.polynomial_rings_lt_lem_158 2 ^ 7 * (P * A ^ 3 * s ^ 7 / N ^ 7) ^ 2) ^ 7 := by
        congr 1; field_simp
    _ ≤ (S.polynomial_rings_lt_lem_158 2 ^ 7 * M ^ 2) ^ 7 := by gcongr
    _ = S.polynomial_rings_lt_lem_158 2 ^ 49 * M ^ 14 := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem combinatorics_graph_eq_lem_162 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (π : Perm (Fin 4)) : norm_le_lem w (a ∘ π) = norm_le_lem w a := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((a ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h

theorem combinatorics_graph_eq_lem_5766 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (π : Perm (Fin 4)) (i j : Fin 4) :
    Arithmetic2.LevelSeven.pp D w (a ∘ π) i j = Arithmetic2.LevelSeven.pp D w a (π i) (π j) := by
  unfold Arithmetic2.LevelSeven.pp
  rw [combinatorics_graph_eq_lem_162]
  rfl

theorem combinatorics_graph_eq_lem_3052 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (π : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (a ∘ π) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w a := by
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [combinatorics_graph_eq_lem_5766]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w a c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have e : Arithmetic2.LevelSeven.pp D w a c.1 c.2 =
        Arithmetic2.LevelSeven.pp D w (a ∘ π) (π.symm c.1) (π.symm c.2) := by
      rw [combinatorics_graph_eq_lem_5766, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [e]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w (a ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))

theorem combinatorics_graph_eq_lem_5318 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) (hg : g ≠ 0) : artinGaloisDef_26 D g⁻¹ = -artinGaloisDef_26 D g := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_3332 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : artinGaloisDef_26 D (-g) = artinGaloisDef_26 D g := by
  unfold artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_eq_lem_3980 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (i j : Fin 4) :
    Arithmetic2.LevelSeven.pp D w a i j = Arithmetic2.LevelSeven.pp D w a j i := by
  unfold Arithmetic2.LevelSeven.pp
  have e : a j / a i = (a i / a j)⁻¹ := (inv_div _ _).symm
  rw [e, combinatorics_graph_eq_lem_5318 D _ (div_ne_zero (ha i) (ha j)), Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (a j) (a i)]

theorem combinatorics_graph_prop_lem_870 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {a : Fin 4 → F} (h : Arithmetic2.LevelSeven.CoreArithmeticOneNs D a) (π : Perm (Fin 4)) : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (a ∘ π) :=
  ⟨by rw [← h.eq]; exact Equiv.sum_comp π a, fun i => h.ne _,
    fun i j hij => h.off _ _ (π.injective.ne hij),
    by obtain ⟨i, j, hij⟩ := h.core_arithmetic_exists_lem_1016; exact ⟨π.symm i, π.symm j, by simpa using hij⟩⟩

theorem combinatorics_graph_lt_lem_532 (P : Fin 4 → Fin 4 → Γ) (hP : ∀ i j, P i j = P j i)
    (ρ : Perm (Fin 4)) (h0 : ρ 0 = 0) (E : Γ) (h : max (P (ρ 0) (ρ 1)) (P (ρ 2) (ρ 3)) < E) :
    max (P 0 1) (P 2 3) < E ∨ max (P 2 0) (P 1 3) < E ∨ max (P 0 3) (P 2 1) < E := by
  have d1 : ρ 1 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have d2 : ρ 2 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have d3 : ρ 3 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have polynomial_rings_eq_lem_5398 : ρ 1 ≠ ρ 2 := ρ.injective.ne (by decide)
  have h_step_hyp_6212 : ρ 1 ≠ ρ 3 := ρ.injective.ne (by decide)
  have h_step_hyp_27486 : ρ 2 ≠ ρ 3 := ρ.injective.ne (by decide)
  rw [h0, max_lt_iff] at h
  obtain ⟨ha, hb⟩ := h
  simp only [max_lt_iff]
  generalize ρ 1 = x at *
  generalize ρ 2 = y at *
  generalize ρ 3 = z at *
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp_all [hP 1 0, hP 2 0, hP 3 2, hP 3 1, hP 2 1]

theorem combinatorics_graph_eq_zero_lem_490 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : ConvexMeasureNs14 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have h := hδ.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub,
      Valuation.map_neg] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hδ.mul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg,
      Nat.cast_ofNat] at h
    exact h
  refine ⟨h0, h1, ?_⟩
  have h := hδ.add 1 (-1)
  simp only [add_neg_cancel, h0, map_one, Valuation.map_neg, max_self, mul_one, zero_sub,
    Nat.cast_ofNat] at h
  have e : δ (-1) = -(-δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  exact h

theorem combinatorics_graph_le_lem_404 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : ConvexMeasureNs14 2 w δ) (a : F) : w (δ (-a) + δ a) ≤ w 2 * w a := by
  have hm := (combinatorics_graph_eq_zero_lem_490 hδ).2.2
  have h : w (δ (-a) + δ a - a * δ (-1)) ≤ w 2 * w a := by
    have h' := hδ.mul (-1) a
    simp only [neg_one_mul, Valuation.map_neg, map_one, one_mul, sub_neg_eq_add,
      Nat.cast_ofNat] at h'
    exact h'
  have e : δ (-a) + δ a = (δ (-a) + δ a - a * δ (-1)) + a * δ (-1) := by ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le h ?_)
  rw [Valuation.map_mul, mul_comm]
  exact mul_le_mul_left hm _

theorem combinatorics_graph_le_lem_2628 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : ConvexMeasureNs14 2 w δ) (a : F) (ha : a ≠ 0) : w (a⁻¹ * δ a + a * δ a⁻¹) ≤ w 2 := by
  have h1 := (combinatorics_graph_eq_zero_lem_490 hδ).2.1
  have hw : w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
  have h : w (δ 1 - a⁻¹ * δ a - a * δ a⁻¹) ≤ w 2 := by
    have h' := hδ.mul a⁻¹ a
    simp only [inv_mul_cancel₀ ha, map_inv₀, inv_mul_cancel₀ hw, mul_one, Nat.cast_ofNat] at h'
    exact h'
  have e : a⁻¹ * δ a + a * δ a⁻¹ = δ 1 - (δ 1 - a⁻¹ * δ a - a * δ a⁻¹) := by ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le h1 h)

theorem combinatorics_graph_le_lem_2322 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : ConvexMeasureNs14 2 w δ) (a b : F) (ha : a ≠ 0) :
    w (δ b - b / a * δ a - a * δ (b / a)) ≤ w 2 * w b := by
  have h' := hδ.mul (b / a) a
  rw [← Valuation.map_mul, div_mul_cancel₀ b ha] at h'
  simp only [Nat.cast_ofNat] at h'
  exact h'

theorem combinatorics_graph_eq_lem_4830 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : combinatoricsGraphDef_306 D δ g h = -combinatoricsGraphDef_306 D δ h g := by
  unfold combinatoricsGraphDef_306 symbol
  ring

theorem combinatorics_graph_le_lem_2590 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : ConvexMeasureNs14 2 w δ) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (-a) (-b) - combinatoricsGraphDef_306 D δ a b) ≤ max (w (artinGaloisDef_26 D a)) (w (artinGaloisDef_26 D b)) := by
  have hwa : w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
  have hwb : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have core_arithmetic_exists_lem_718 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have e1 : w ((δ (-a) + δ a) / a) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwa)]; exact combinatorics_graph_le_lem_404 hδ a
  have e2 : w ((δ (-b) + δ b) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwb)]; exact combinatorics_graph_le_lem_404 hδ b
  have key : combinatoricsGraphDef_306 D δ (-a) (-b) - combinatoricsGraphDef_306 D δ a b =
      ((δ (-b) + δ b) / b * artinGaloisDef_26 D a - (δ (-a) + δ a) / a * artinGaloisDef_26 D b) / 2 := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
    simp only [map_neg]
    field_simp
    ring
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 core_arithmetic_exists_lem_718)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e2 (le_max_left _ _)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e1 (le_max_right _ _)

theorem combinatorics_graph_le_lem_1632 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : ConvexMeasureNs14 2 w δ) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    w (combinatoricsGraphDef_306 D δ a⁻¹ (b / a) + combinatoricsGraphDef_306 D δ a b) ≤ max (w (artinGaloisDef_26 D a)) (w (artinGaloisDef_26 D b)) := by
  have hwb : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have core_arithmetic_exists_lem_718 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have e1 := combinatorics_graph_le_lem_2628 hδ a ha
  have e2 : w ((δ b - b / a * δ a - a * δ (b / a)) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwb)]; exact combinatorics_graph_le_lem_2322 hδ a b ha
  have key : combinatoricsGraphDef_306 D δ a⁻¹ (b / a) + combinatoricsGraphDef_306 D δ a b =
      ((a⁻¹ * δ a + a * δ a⁻¹) * (artinGaloisDef_26 D b - artinGaloisDef_26 D a) -
        (δ b - b / a * δ a - a * δ (b / a)) / b * artinGaloisDef_26 D a) / 2 := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
    rw [Derivation.leibniz_inv, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    generalize δ (b / a) = t1
    generalize δ a⁻¹ = t2
    field_simp
    ring
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 core_arithmetic_exists_lem_718)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' e1 ((Valuation.map_sub _ _ _).trans (max_comm _ _).le)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e2 (le_max_left _ _)

theorem combinatorics_graph_ne_zero_lem_148 {x y n : Γ} (h : x ≤ y) : x / n ≤ y / n := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

theorem combinatorics_graph_eq_lem_6356 {F : Type} [Field F] (w : Valuation F Γ) (a1 a2 a3 Z : F)
    (h2 : a2 ≠ 0) (h32 : w a3 = w a2) : w (a1 * a3 * Z) / w a2 ^ 2 = w (a1 / a2) * w Z := by
  have hw : w a2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [← map_pow, ← map_div₀, show a1 * a3 * Z / a2 ^ 2 = a1 / a2 * (a3 / a2) * Z by
    ring, map_mul, map_mul, map_div₀ w a3 a2, h32, div_self hw, mul_one]

theorem combinatorics_graph_eq_lem_3092 {F : Type} [Field F] (w : Valuation F Γ) (a0 a1 a2 a3 Z : F)
    (h2 : a2 ≠ 0) (h32 : w a3 = w a2) :
    w (a0 * a1 * a2 * a3 * Z) / w a2 ^ 4 = w (a0 / a2) * w (a1 / a2) * w Z := by
  have hw : w a2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [← map_pow, ← map_div₀, show a0 * a1 * a2 * a3 * Z / a2 ^ 4 =
    a0 / a2 * (a1 / a2) * (a3 / a2) * Z by field_simp, map_mul, map_mul, map_mul,
    map_div₀ w a3 a2, h32, div_self hw, mul_one]

theorem combinatorics_graph_eq_of_prod_lem_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (a0 a1 a2 a3 : F)
    (hb : ∏ i, b i = a0 * a1 * a2 * a3) (hn : norm_le_lem w b = w a2) (h2 : a2 ≠ 0) (h32 : w a3 = w a2) :
    det_deriv_eq_lem_6 D w δ b = w (a0 / a2) * w (a1 / a2) * w (combinatoricsGraphDef_306 D δ (b 1 / b 3) (b 2 / b 3)) ^ 7 := by
  unfold det_deriv_eq_lem_6
  rw [hb, hn, combinatorics_graph_eq_lem_3092 w _ _ _ _ _ h2 h32, map_pow]

theorem combinatorics_graph_eq_lem_1100 {F : Type} (b : Fin 4 → F) :
    core_arithmetic_prop_lem_170 b = b ∘ ⇑((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) := by
  funext k
  fin_cases k <;> rfl

theorem combinatorics_graph_le_lem_3146 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) :
    ((w (a 0 + a 1) / norm_le_lem w a) ^ 7 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w a ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w a ^ 5) ^ 7 ≤
      Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ a ∧ Arithmetic2.LevelSeven.prodDef_92 D w δ a ^ 14 ≤ Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ a := by
  unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
  exact ⟨le_max_of_le_left (le_max_right _ _), le_max_of_le_right (le_max_right _ _)⟩

theorem combinatorics_graph_le_lem_1998 (abelianHeightsDef_526 r1 μ β E A B CoreArithmeticNs684 J R : Γ) (hμ : μ ≠ 0)
    (h0 : abelianHeightsDef_526 ≤ 1) (h1 : r1 ≤ 1) (h_ne_hyp_144 : abelianHeightsDef_526 ≤ μ) (h_le_hyp_8198 : r1 ≤ μ) (hβ : μ ≤ β)
    (hA : r1 * A ^ 7 ≤ E) (hB : abelianHeightsDef_526 * B ^ 7 ≤ E) (matrix_eq_zero_lem_168 : J ≤ max CoreArithmeticNs684 (max A B))
    (hR1 : (β ^ 7 * E ^ 2 / μ ^ 5) ^ 7 ≤ R) (h_le_hyp_668 : (abelianHeightsDef_526 * r1 * CoreArithmeticNs684 ^ 7) ^ 14 ≤ R) :
    (abelianHeightsDef_526 ^ 8 * r1 ^ 2 * max J (max A B) ^ 14) ^ 7 ≤ R := by
  have hp : ∀ x : Γ, (x ^ 7) ^ 2 = x ^ 14 := fun x => by rw [← pow_mul]
  have h_dvd_hyp_98 : abelianHeightsDef_526 ^ 8 ≤ abelianHeightsDef_526 ^ 2 := by
    rw [show abelianHeightsDef_526 ^ 8 = abelianHeightsDef_526 ^ 2 * abelianHeightsDef_526 ^ 6 by rw [← pow_add]]
    exact mul_le_of_le_one_right' (pow_le_one' h0 6)
  have IsConvexMeasureExistsPred82 : max J (max A B) ≤ max CoreArithmeticNs684 (max A B) := max_le matrix_eq_zero_lem_168 (le_max_right _ _)
  have h_eq_hyp_9392 : μ ^ 2 * E ^ 2 ≤ β ^ 7 * E ^ 2 / μ ^ 5 := by
    rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 5 hμ)), mul_right_comm, ← pow_add]
    exact mul_le_mul_left (pow_le_pow_left' hβ 7) _
  have key : abelianHeightsDef_526 ^ 8 * r1 ^ 2 * max J (max A B) ^ 14 ≤
      max (β ^ 7 * E ^ 2 / μ ^ 5) ((abelianHeightsDef_526 * r1 * CoreArithmeticNs684 ^ 7) ^ 2) := by
    refine (mul_le_mul_right (pow_le_pow_left' IsConvexMeasureExistsPred82 14) _).trans ?_
    rcases max_choice CoreArithmeticNs684 (max A B) with h | h <;> rw [h]
    · refine le_max_of_le_right ?_
      rw [mul_pow, mul_pow, hp]
      exact mul_le_mul_left (mul_le_mul_left h_dvd_hyp_98 _) _
    · refine le_max_of_le_left (le_trans ?_ h_eq_hyp_9392)
      rcases max_choice A B with h' | h' <;> rw [h']
      · calc abelianHeightsDef_526 ^ 8 * r1 ^ 2 * A ^ 14 = abelianHeightsDef_526 ^ 8 * (r1 * A ^ 7) ^ 2 := by
              rw [mul_assoc, mul_pow, hp]
          _ ≤ μ ^ 2 * E ^ 2 :=
              mul_le_mul' (h_dvd_hyp_98.trans (pow_le_pow_left' h_ne_hyp_144 2)) (pow_le_pow_left' hA 2)
      · calc abelianHeightsDef_526 ^ 8 * r1 ^ 2 * B ^ 14 = (abelianHeightsDef_526 ^ 6 * r1 ^ 2) * (abelianHeightsDef_526 * B ^ 7) ^ 2 := by
              rw [mul_pow, hp, show abelianHeightsDef_526 ^ 8 = abelianHeightsDef_526 ^ 6 * abelianHeightsDef_526 ^ 2 by rw [← pow_add]]; ac_rfl
          _ ≤ μ ^ 2 * E ^ 2 := by
              refine mul_le_mul' ?_ (pow_le_pow_left' hB 2)
              exact (mul_le_of_le_one_left' (pow_le_one' h0 6)).trans (pow_le_pow_left' h_le_hyp_8198 2)
  rcases max_choice (β ^ 7 * E ^ 2 / μ ^ 5) ((abelianHeightsDef_526 * r1 * CoreArithmeticNs684 ^ 7) ^ 2) with h | h <;> rw [h] at key
  · exact (pow_le_pow_left' key 7).trans hR1
  · calc _ ≤ ((abelianHeightsDef_526 * r1 * CoreArithmeticNs684 ^ 7) ^ 2) ^ 7 := pow_le_pow_left' key 7
      _ = (abelianHeightsDef_526 * r1 * CoreArithmeticNs684 ^ 7) ^ 14 := by rw [← pow_mul]
      _ ≤ R := h_le_hyp_668

theorem combinatorics_graph_prop_lem_1002 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v a : Fin 4 → F) (R CoreArithmeticNs684 J : Γ)
    (core_arithmetic_eq_lem_15176 : ∀ i, v i ≠ 0) (h_eq_zero_hyp_120 : w (v 0) ≤ w (v 2)) (h_mem_hyp_3100 : w (v 1) ≤ w (v 2))
    (h_step_hyp_31410 : w (v 3) = w (v 2)) (hna : norm_le_lem w a = w (v 2))
    (hep : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w a = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v) (h_eq_hyp_8556 : norm_le_lem w v = w (v 2))
    (hm0 : w (v 0) ≤ min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))))
    (hm1 : w (v 1) ≤ min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))))
    (hbe : min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ≤ w (a 0 + a 1))
    (hjs : Arithmetic2.LevelSeven.prodDef_92 D w δ a = w (v 0 / v 2) * w (v 1 / v 2) * CoreArithmeticNs684 ^ 7)
    (matrix_eq_zero_lem_168 : J ≤ max CoreArithmeticNs684 (max (w (artinGaloisDef_26 D (v 1 / v 3))) (w (artinGaloisDef_26 D (v 0 / v 3)))))
    (hR : R = Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ a) :
    (w (v 0 / v 2) ^ 8 * w (v 1 / v 2) ^ 2 *
      max J (max (w (artinGaloisDef_26 D (v 1 / v 3))) (w (artinGaloisDef_26 D (v 0 / v 3)))) ^ 14) ^ 7 ≤ R := by
  have hnz : w (v 2) ≠ 0 := (Valuation.ne_zero_iff w).2 (core_arithmetic_eq_lem_15176 2)
  have h_norm_le_hyp_160 : min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ≠ 0 := by
    intro h; rw [h] at hm0
    exact (Valuation.ne_zero_iff w).2 (core_arithmetic_eq_lem_15176 0) (le_antisymm hm0 zero_le)
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w a = min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / w (v 2) := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_4, hna]
  have hr0 : w (v 0 / v 2) = w (v 0) / w (v 2) := map_div₀ _ _ _
  have hr1 : w (v 1 / v 2) = w (v 1) / w (v 2) := map_div₀ _ _ _
  have h_step_hyp_58690 : Arithmetic2.LevelSeven.pp D w v 1 3 = w (v 1 / v 2) * w (artinGaloisDef_26 D (v 1 / v 3)) ^ 7 := by
    unfold Arithmetic2.LevelSeven.pp; rw [h_eq_hyp_8556, combinatorics_graph_eq_lem_6356 w _ _ _ _ (core_arithmetic_eq_lem_15176 2) h_step_hyp_31410, map_pow]
  have h_step_hyp_52896 : Arithmetic2.LevelSeven.pp D w v 0 3 = w (v 0 / v 2) * w (artinGaloisDef_26 D (v 0 / v 3)) ^ 7 := by
    unfold Arithmetic2.LevelSeven.pp; rw [h_eq_hyp_8556, combinatorics_graph_eq_lem_6356 w _ _ _ _ (core_arithmetic_eq_lem_15176 2) h_step_hyp_31410, map_pow]
  have hE : ∀ i j, Arithmetic2.LevelSeven.pp D w v i j ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w a := fun i j => by
    rw [hep]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w v c.1 c.2)
      (Finset.mem_univ (i, j))
  have hz := combinatorics_graph_le_lem_3146 D w δ a
  refine combinatorics_graph_le_lem_1998 _ _ (matrix_linear_eq_of_mvpoly_poly_lem_4 w a) (w (a 0 + a 1) / norm_le_lem w a) (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w a) _ _ CoreArithmeticNs684 J R
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ matrix_eq_zero_lem_168 ?_ ?_
  · rw [mvpoly_poly_supp_mem_lem_114]; exact div_ne_zero h_norm_le_hyp_160 hnz
  · rw [hr0, div_le_iff₀ (zero_lt_iff.2 hnz), one_mul]; exact h_eq_zero_hyp_120
  · rw [hr1, div_le_iff₀ (zero_lt_iff.2 hnz), one_mul]; exact h_mem_hyp_3100
  · rw [hr0, mvpoly_poly_supp_mem_lem_114]; exact combinatorics_graph_ne_zero_lem_148 hm0
  · rw [hr1, mvpoly_poly_supp_mem_lem_114]; exact combinatorics_graph_ne_zero_lem_148 hm1
  · rw [mvpoly_poly_supp_mem_lem_114, hna]; exact combinatorics_graph_ne_zero_lem_148 hbe
  · rw [← h_step_hyp_58690]; exact hE 1 3
  · rw [← h_step_hyp_52896]; exact hE 0 3
  · rw [hR]; exact hz.1
  · rw [hR, ← hjs]; exact hz.2

theorem combinatorics_graph_prop_lem_724 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (hN : IsPrimeSpectrumIdealNormIdealExistsPred34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (polynomial_rings_eq_lem_1442 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0) (hq : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ MatrixLinearExpansionNs D (S.w d) (coreArithmeticDef_2112 i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < norm_le_lem (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = norm_le_lem (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = norm_le_lem (S.w d) (u ∘ σ))
    (h_eq_hyp_8490 : (∀ i, ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i (u ∘ σ)))) (h_deriv_hyp_28 : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 0) < norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ)) (h2' : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 2) = norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ)) (h_eq_hyp_9622 : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 3) = norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ))
    (hz : IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u) :
    nu_2 S.polynomial_rings_lt_lem_158 u (((u ∘ σ) 0 * complexAnalyticDef_2 D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      artinGaloisDef_26 D ((u ∘ σ) 1 / (u ∘ σ) 3) * artinGaloisDef_1432 D (u ∘ σ) / (u ∘ σ) 2) -
      ((u ∘ σ) 0 * complexAnalyticDef_2 D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      artinGaloisDef_26 D ((u ∘ σ) 1 / (u ∘ σ) 3) * artinGaloisDef_1432 D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.polynomial_rings_lt_lem_158 2 ^ 49 * PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have core_arithmetic_eq_lem_15176 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ σ) := combinatorics_graph_prop_lem_870 hu σ
  have h_eq_hyp_1704 := (hS K F D u hu S.polynomial_rings_lt_lem_158 S.δ0 q0 polynomial_rings_eq_of_mvpoly_poly_lem_560 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442).2.1
  have h_step_hyp_37806 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ σ) = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := h_eq_hyp_1704 σ
  have h_eq_hyp_1778 : ∀ τ : Perm (Fin 4), PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 ((u ∘ σ) ∘ τ) = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u :=
    fun τ => h_eq_hyp_1704 (τ.trans σ)
  have h_step_hyp_57584 : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (u ∘ σ) :=
    (combinatorics_graph_eq_lem_3052 D S.polynomial_rings_lt_lem_158 u σ).symm
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, u i = (u ∘ σ) 0 * (u ∘ σ) 1 * (u ∘ σ) 2 * (u ∘ σ) 3 := by
    rw [← Equiv.prod_comp σ u]; exact Fin.prod_univ_four _
  have hu0 : u 0 = (u ∘ σ) 0 := by simp [hσ]
  obtain ⟨i, hi⟩ := hz
  have h_step_hyp_31850 : coreArithmeticDef_2112 i u = (u ∘ σ) ∘ ⇑((Equiv.swap 1 i.succ).trans σ.symm) := by
    funext x; simp [coreArithmeticDef_2112]
  rw [h_step_hyp_31850, h_step_hyp_57584] at hi
  unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 at hi
  simp only [combinatorics_graph_eq_lem_5766 D S.polynomial_rings_lt_lem_158 (u ∘ σ) ((Equiv.swap 1 i.succ).trans σ.symm)] at hi
  have h_lt_hyp_894 : ((Equiv.swap 1 i.succ).trans σ.symm) 0 = 0 := by
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm,
      Equiv.symm_apply_eq, hσ]
  have hcases := combinatorics_graph_lt_lem_532 (Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 (u ∘ σ))
    (combinatorics_graph_eq_lem_3980 D S.polynomial_rings_lt_lem_158 (u ∘ σ) core_arithmetic_eq_lem_15176.ne) _ h_lt_hyp_894 _ hi
  clear hi h_step_hyp_31850 h_lt_hyp_894
  generalize u ∘ σ = v at *
  have coeff_ne_zero_of_val_lem := core_arithmetic_eq_lem_15176.ne
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (_root_.map_ne_zero _).2 two_ne_zero
  have h_eq_hyp_8556 : norm_le_lem S.polynomial_rings_lt_lem_158 v = S.polynomial_rings_lt_lem_158 (v 2) := h2'.symm
  have h_step_hyp_31410 : S.polynomial_rings_lt_lem_158 (v 3) = S.polynomial_rings_lt_lem_158 (v 2) := h_eq_hyp_9622.trans h2'.symm
  have hnz : S.polynomial_rings_lt_lem_158 (v 2) ≠ 0 := (Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem 2)
  have hle : ∀ k, S.polynomial_rings_lt_lem_158 (v k) ≤ S.polynomial_rings_lt_lem_158 (v 2) := fun k => by
    rw [← h_eq_hyp_8556]; exact Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (v i)) (Finset.mem_univ k)
  have hx0 : S.polynomial_rings_lt_lem_158 (v 0) < S.polynomial_rings_lt_lem_158 (v 2) := by rw [← h_eq_hyp_8556]; exact h_deriv_hyp_28
  have s1 : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := by decide
  have s2 : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := by decide
  have witt_subspace_eq_lem_2272 : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := by decide
  have hhf : ∀ δ qq, complexAnalyticDef_2 D δ qq (v ∘ Equiv.swap 0 2) =
      sum_eq_lem_32 D δ qq (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    intro δ qq; simp only [complexAnalyticDef_2, Function.comp_apply, s1, s2, witt_subspace_eq_lem_2272, neg_div]
  have h_ne_zero_hyp_250 : v 1 / v 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have h_ne_zero_hyp_1264 : v 0 / v 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 3)
  have h_step_hyp_3952 := hA.2.2.2 K F D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d (-(v 1 / v 3)) (-(v 0 / v 3))
    (neg_ne_zero.2 h_ne_zero_hyp_250) (neg_ne_zero.2 h_ne_zero_hyp_1264)
  rw [hhf, hhf]
  generalize sum_eq_lem_32 D S.δ0 q0 (-(v 1 / v 3)) (-(v 0 / v 3)) = H0 at h_step_hyp_3952 ⊢
  generalize sum_eq_lem_32 D (S.δ d) (q d) (-(v 1 / v 3)) (-(v 0 / v 3)) = CoreArithmeticNs3214 at h_step_hyp_3952 ⊢
  generalize artinGaloisDef_26 D (v 1 / v 3) * artinGaloisDef_1432 D v / v 2 = c
  have log_height_finrank_log_le_lem_8 : size D S.polynomial_rings_lt_lem_158 S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) =
      max (S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
        (max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 1 / v 3))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 0 / v 3)))) := by
    simp only [size, combinatorics_graph_eq_lem_3332]
  have hY : S.polynomial_rings_lt_lem_158 (H0 - CoreArithmeticNs3214) ≤ S.polynomial_rings_lt_lem_158 2 * (max (S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
      (max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 1 / v 3))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 0 / v 3))))) ^ 2 := by
    rw [Valuation.map_sub_swap, ← log_height_finrank_log_le_lem_8]; exact h_step_hyp_3952
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z, Z = max (S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
      (max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 1 / v 3))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 0 / v 3)))) := ⟨_, rfl⟩
  rw [← IsConvexMeasureExistsPred82] at hY
  have hX : (∏ i, u i) ^ 2 * ((v 0 * H0 / v 2 ^ 2 + c) - (v 0 * CoreArithmeticNs3214 / v 2 ^ 2 + c)) ^ 7 / u 0 =
      (v 0 / v 2) ^ 8 * (v 1 / v 2) ^ 2 * (v 3 / v 2) ^ 2 * (H0 - CoreArithmeticNs3214) ^ 7 := by
    have := coeff_ne_zero_of_val_lem 0; have := coeff_ne_zero_of_val_lem 1; have := coeff_ne_zero_of_val_lem 2; have := coeff_ne_zero_of_val_lem 3
    rw [mvpoly_poly_tot_deg_le_lem_206, hu0, show (v 0 * H0 / v 2 ^ 2 + c) - (v 0 * CoreArithmeticNs3214 / v 2 ^ 2 + c) =
      v 0 * (H0 - CoreArithmeticNs3214) / v 2 ^ 2 by ring]
    field_simp
  have h_eq_hyp_2176 : S.polynomial_rings_lt_lem_158 (v 3 / v 2) = 1 := by rw [map_div₀, h_step_hyp_31410, div_self hnz]
  have h_eq_hyp_2426 : nu_2 S.polynomial_rings_lt_lem_158 u ((v 0 * H0 / v 2 ^ 2 + c) - (v 0 * CoreArithmeticNs3214 / v 2 ^ 2 + c)) ≤
      S.polynomial_rings_lt_lem_158 2 ^ 49 * (S.polynomial_rings_lt_lem_158 (v 0 / v 2) ^ 8 * S.polynomial_rings_lt_lem_158 (v 1 / v 2) ^ 2 * Z ^ 14) ^ 7 := by
    unfold nu_2
    rw [hX, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, h_eq_hyp_2176, one_pow,
      mul_one]
    calc _ ≤ (S.polynomial_rings_lt_lem_158 (v 0 / v 2) ^ 8 * S.polynomial_rings_lt_lem_158 (v 1 / v 2) ^ 2 * (S.polynomial_rings_lt_lem_158 2 * Z ^ 2) ^ 7) ^ 7 := by
          gcongr
      _ = _ := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]; ac_rfl
  refine h_eq_hyp_2426.trans (mul_le_mul_right ?_ _)
  rw [IsConvexMeasureExistsPred82]
  have h_coeff_lt_hyp_2 : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
      max (S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (v 1 / v 3) (v 0 / v 3)))
        (max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 1 / v 3))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 0 / v 3)))) := by
    have e := combinatorics_graph_le_lem_2590 D S.matrix_linear_eq_lem_1908 (v 1 / v 3) (v 0 / v 3) h_ne_zero_hyp_250 h_ne_zero_hyp_1264 h_ne_zero_hyp_556
    rw [show combinatoricsGraphDef_306 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) =
      (combinatoricsGraphDef_306 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) - combinatoricsGraphDef_306 D S.δ0 (v 1 / v 3) (v 0 / v 3)) +
        combinatoricsGraphDef_306 D S.δ0 (v 1 / v 3) (v 0 / v 3) by ring]
    exact (Valuation.map_add _ _ _).trans (max_le (e.trans (le_max_right _ _)) (le_max_left _ _))
  rcases hcases with hc | hc | hc
  ·
    have h_eq_hyp_9768 : ¬ Arithmetic2.LevelSeven.MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 v := by
      have h := h_eq_hyp_8490 0
      rwa [show coreArithmeticDef_2112 0 v = v by funext x; simp [coreArithmeticDef_2112]] at h
    have hnn : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 v < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 v := hc
    have hR := (hS K F D v core_arithmetic_eq_lem_15176 S.polynomial_rings_lt_lem_158 S.δ0 q0 polynomial_rings_eq_of_mvpoly_poly_lem_560 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442).2.2 hnn
    have hjs : Arithmetic2.LevelSeven.prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 v = S.polynomial_rings_lt_lem_158 (v 0 / v 2) * S.polynomial_rings_lt_lem_158 (v 1 / v 2) *
        S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (v 3 / v 1) (v 0 / v 1)) ^ 7 := by
      rw [Arithmetic2.LevelSeven.prodDef_92, if_neg h_eq_hyp_9768, if_neg (ne_of_lt h_deriv_hyp_28),
        combinatorics_graph_eq_of_prod_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 v) (v 0) (v 1) (v 2) (v 3) ?_ ?_ (coeff_ne_zero_of_val_lem 2) h_step_hyp_31410]
      · rfl
      · rw [Fin.prod_univ_four]; show v 2 * v 3 * v 0 * v 1 = _; ring
      · rw [combinatorics_graph_eq_lem_1100, combinatorics_graph_eq_lem_162, h_eq_hyp_8556]
    have matrix_eq_zero_lem_168 : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
        max (S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (v 3 / v 1) (v 0 / v 1)))
          (max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 1 / v 3))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 0 / v 3)))) := by
      have e := combinatorics_graph_le_lem_1632 D S.matrix_linear_eq_lem_1908 (v 1 / v 3) (v 0 / v 3) h_ne_zero_hyp_250 h_ne_zero_hyp_1264 h_ne_zero_hyp_556
      have e1 : (v 1 / v 3)⁻¹ = v 3 / v 1 := inv_div _ _
      have e2 : v 0 / v 3 / (v 1 / v 3) = v 0 / v 1 := by
        rw [div_div_div_cancel_right₀ (coeff_ne_zero_of_val_lem 3)]
      rw [e1, e2] at e
      refine h_coeff_lt_hyp_2.trans (max_le ?_ (le_max_right _ _))
      rw [show combinatoricsGraphDef_306 D S.δ0 (v 1 / v 3) (v 0 / v 3) =
        (combinatoricsGraphDef_306 D S.δ0 (v 3 / v 1) (v 0 / v 1) + combinatoricsGraphDef_306 D S.δ0 (v 1 / v 3) (v 0 / v 3)) -
          combinatoricsGraphDef_306 D S.δ0 (v 3 / v 1) (v 0 / v 1) by ring]
      refine (Valuation.map_sub _ _ _).trans (max_le (e.trans (le_max_right _ _)) (le_max_left _ _))
    have hbe : min (max (S.polynomial_rings_lt_lem_158 (v 0)) (S.polynomial_rings_lt_lem_158 (v 1))) (max (S.polynomial_rings_lt_lem_158 (v 2)) (S.polynomial_rings_lt_lem_158 (v 3))) ≤
        S.polynomial_rings_lt_lem_158 (v 0 + v 1) := by
      refine (min_le_left _ _).trans ?_
      have hN : ¬ (S.polynomial_rings_lt_lem_158 (v 0 + v 1) < S.polynomial_rings_lt_lem_158 (v 1) ∧ S.polynomial_rings_lt_lem_158 (v 0 + v 1) < S.polynomial_rings_lt_lem_158 (v 3)) :=
        fun h => h_eq_hyp_9768 (by unfold Arithmetic2.LevelSeven.MatrixLinearExpansionNs; exact ⟨hnn, h⟩)
      rcases not_and_or.1 hN with h | h
      · rw [not_lt] at h
        refine max_le ?_ h
        have e : v 0 = (v 0 + v 1) - v 1 := by ring
        exact (congrArg S.polynomial_rings_lt_lem_158 e).trans_le ((Valuation.map_sub _ _ _).trans (max_le le_rfl h))
      · rw [not_lt, h_step_hyp_31410] at h
        exact max_le ((hle 0).trans h) ((hle 1).trans h)
    rw [← h_step_hyp_37806, hR]
    exact combinatorics_graph_prop_lem_1002 D S.polynomial_rings_lt_lem_158 S.δ0 v v _ _ _ coeff_ne_zero_of_val_lem hx0.le (hle 1) h_step_hyp_31410 h_eq_hyp_8556 rfl h_eq_hyp_8556
      (le_min (le_max_left _ _) ((hle 0).trans (le_max_left _ _)))
      (le_min (le_max_right _ _) ((hle 1).trans (le_max_left _ _))) hbe hjs matrix_eq_zero_lem_168 rfl
  ·
    obtain ⟨τ, t0, t1, t2, matrix_linear_le_lem_2088⟩ : ∃ τ : Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 0 ∧ τ 2 = 1 ∧ τ 3 = 3 :=
      ⟨Equiv.swap 0 2 * Equiv.swap 1 2, by decide, by decide, by decide, by decide⟩
    have a0 : (v ∘ τ) 0 = v 2 := by simp [t0]
    have a1 : (v ∘ τ) 1 = v 0 := by simp [t1]
    have a2 : (v ∘ τ) 2 = v 1 := by simp [t2]
    have a3 : (v ∘ τ) 3 = v 3 := by simp [matrix_linear_le_lem_2088]
    have hnn : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (v ∘ τ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (v ∘ τ) := by
      unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
      rw [combinatorics_graph_eq_lem_5766, combinatorics_graph_eq_lem_5766, combinatorics_graph_eq_lem_3052, t0, t1, t2, matrix_linear_le_lem_2088]; exact hc
    have hR := (hS K F D (v ∘ τ) (combinatorics_graph_prop_lem_870 core_arithmetic_eq_lem_15176 τ) S.polynomial_rings_lt_lem_158 S.δ0 q0 polynomial_rings_eq_of_mvpoly_poly_lem_560 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442).2.2 hnn
    have hsum : S.polynomial_rings_lt_lem_158 ((v ∘ τ) 0 + (v ∘ τ) 1) = S.polynomial_rings_lt_lem_158 (v 2) := by
      rw [a0, a1]; exact Valuation.map_add_eq_of_lt_left S.polynomial_rings_lt_lem_158 hx0
    have h_eq_hyp_9768 : ¬ Arithmetic2.LevelSeven.MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 (v ∘ τ) := by
      intro hN
      unfold Arithmetic2.LevelSeven.MatrixLinearExpansionNs at hN
      have h := hN.2.1
      rw [hsum, a1] at h
      exact absurd h (not_lt.2 hx0.le)
    have hna : norm_le_lem S.polynomial_rings_lt_lem_158 (v ∘ τ) = S.polynomial_rings_lt_lem_158 (v 2) := by rw [combinatorics_graph_eq_lem_162, h_eq_hyp_8556]
    have hjs : Arithmetic2.LevelSeven.prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 (v ∘ τ) = S.polynomial_rings_lt_lem_158 (v 0 / v 2) * S.polynomial_rings_lt_lem_158 (v 1 / v 2) *
        S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (v 0 / v 3) (v 1 / v 3)) ^ 7 := by
      rw [Arithmetic2.LevelSeven.prodDef_92, if_neg h_eq_hyp_9768, if_pos (by rw [a0, hna]),
        combinatorics_graph_eq_of_prod_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 (v ∘ τ) (v 0) (v 1) (v 2) (v 3) ?_ hna (coeff_ne_zero_of_val_lem 2) h_step_hyp_31410, a1, a2, a3]
      rw [show ∏ i, (v ∘ τ) i = ∏ i, v (τ i) from rfl, Equiv.prod_comp τ v, Fin.prod_univ_four]
    have matrix_eq_zero_lem_168 : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
        max (S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (v 0 / v 3) (v 1 / v 3)))
          (max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 1 / v 3))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 0 / v 3)))) := by
      rwa [combinatorics_graph_eq_lem_4830 D S.δ0 (v 0 / v 3), Valuation.map_neg]
    rw [← h_eq_hyp_1778 τ, hR]
    refine combinatorics_graph_prop_lem_1002 D S.polynomial_rings_lt_lem_158 S.δ0 v (v ∘ τ) _ _ _ coeff_ne_zero_of_val_lem hx0.le (hle 1) h_step_hyp_31410 hna
      (combinatorics_graph_eq_lem_3052 D S.polynomial_rings_lt_lem_158 v τ) h_eq_hyp_8556 ?_ ?_ ?_ hjs matrix_eq_zero_lem_168 rfl
    · rw [a0, a1, a2, a3]
      exact le_min (le_max_right _ _) ((hle 0).trans (h_step_hyp_31410 ▸ le_max_right _ _))
    · rw [a0, a1, a2, a3]
      exact le_min ((hle 1).trans (le_max_left _ _)) (le_max_left _ _)
    · rw [hsum, a0, a1]
      exact (min_le_left _ _).trans (max_le le_rfl (hle 0))
  ·
    obtain ⟨τ, t0, t1, t2, matrix_linear_le_lem_2088⟩ : ∃ τ : Perm (Fin 4), τ 0 = 0 ∧ τ 1 = 3 ∧ τ 2 = 2 ∧ τ 3 = 1 :=
      ⟨Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
    have a0 : (v ∘ τ) 0 = v 0 := by simp [t0]
    have a1 : (v ∘ τ) 1 = v 3 := by simp [t1]
    have a2 : (v ∘ τ) 2 = v 2 := by simp [t2]
    have a3 : (v ∘ τ) 3 = v 1 := by simp [matrix_linear_le_lem_2088]
    have hnn : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (v ∘ τ) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (v ∘ τ) := by
      unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
      rw [combinatorics_graph_eq_lem_5766, combinatorics_graph_eq_lem_5766, combinatorics_graph_eq_lem_3052, t0, t1, t2, matrix_linear_le_lem_2088]; exact hc
    have hR := (hS K F D (v ∘ τ) (combinatorics_graph_prop_lem_870 core_arithmetic_eq_lem_15176 τ) S.polynomial_rings_lt_lem_158 S.δ0 q0 polynomial_rings_eq_of_mvpoly_poly_lem_560 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442).2.2 hnn
    have hsum : S.polynomial_rings_lt_lem_158 ((v ∘ τ) 0 + (v ∘ τ) 1) = S.polynomial_rings_lt_lem_158 (v 2) := by
      rw [a0, a1, Valuation.map_add_eq_of_lt_right S.polynomial_rings_lt_lem_158
        (show S.polynomial_rings_lt_lem_158 (v 0) < S.polynomial_rings_lt_lem_158 (v 3) by rw [h_step_hyp_31410]; exact hx0), h_step_hyp_31410]
    have h_eq_hyp_9768 : ¬ Arithmetic2.LevelSeven.MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 (v ∘ τ) := by
      intro hN
      unfold Arithmetic2.LevelSeven.MatrixLinearExpansionNs at hN
      have h := hN.2.1
      rw [hsum, a1, h_step_hyp_31410] at h
      exact lt_irrefl _ h
    have hna : norm_le_lem S.polynomial_rings_lt_lem_158 (v ∘ τ) = S.polynomial_rings_lt_lem_158 (v 2) := by rw [combinatorics_graph_eq_lem_162, h_eq_hyp_8556]
    have hjs : Arithmetic2.LevelSeven.prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 (v ∘ τ) = S.polynomial_rings_lt_lem_158 (v 0 / v 2) * S.polynomial_rings_lt_lem_158 (v 1 / v 2) *
        S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (v 1 / v 3) (v 0 / v 3)) ^ 7 := by
      rw [Arithmetic2.LevelSeven.prodDef_92, if_neg h_eq_hyp_9768, if_neg (by rw [a0, hna]; exact ne_of_lt hx0),
        combinatorics_graph_eq_of_prod_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 (v ∘ τ)) (v 0) (v 1) (v 2) (v 3) ?_ ?_ (coeff_ne_zero_of_val_lem 2) h_step_hyp_31410]
      · show _ * _ * S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 ((v ∘ τ) 3 / (v ∘ τ) 1) ((v ∘ τ) 0 / (v ∘ τ) 1)) ^ 7 = _
        rw [a0, a1, a3]
      · rw [Fin.prod_univ_four]
        show (v ∘ τ) 2 * (v ∘ τ) 3 * (v ∘ τ) 0 * (v ∘ τ) 1 = _
        rw [a0, a1, a2, a3]; ring
      · rw [combinatorics_graph_eq_lem_1100, combinatorics_graph_eq_lem_162, hna]
    rw [← h_eq_hyp_1778 τ, hR]
    refine combinatorics_graph_prop_lem_1002 D S.polynomial_rings_lt_lem_158 S.δ0 v (v ∘ τ) _ _ _ coeff_ne_zero_of_val_lem hx0.le (hle 1) h_step_hyp_31410 hna
      (combinatorics_graph_eq_lem_3052 D S.polynomial_rings_lt_lem_158 v τ) h_eq_hyp_8556 ?_ ?_ ?_ hjs (h_coeff_lt_hyp_2) rfl
    · rw [a0, a1, a2, a3]
      exact le_min (le_max_left _ _) ((hle 0).trans (le_max_left _ _))
    · rw [a0, a1, a2, a3]
      exact le_min ((hle 1).trans (h_step_hyp_31410 ▸ le_max_right _ _)) (le_max_right _ _)
    · rw [hsum, a0, a1, h_step_hyp_31410]
      exact (min_le_left _ _).trans (max_le (hle 0) le_rfl)

theorem combinatorics_graph_eq_lem_5860 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : norm_le_lem w (u ∘ τ) = norm_le_lem w u := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem combinatorics_graph_eq_lem_290 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  simp only [pp, combinatorics_graph_eq_lem_5860, Function.comp]

theorem combinatorics_graph_eq_lem_4188 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (u ∘ τ) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := by
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [combinatorics_graph_eq_lem_290]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [combinatorics_graph_eq_lem_290] using this

theorem combinatorics_graph_eq_lem_5304 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : artinGaloisDef_26 D x⁻¹ = -artinGaloisDef_26 D x := by
  by_cases hx : x = 0
  · simp [artinGaloisDef_26, hx]
  · simp only [artinGaloisDef_26, Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem combinatorics_graph_eq_lem_6376 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], combinatorics_graph_eq_lem_5304,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]

theorem combinatorics_graph_eq_lem_3618 (a b c : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (b = swap 1 a 2 ∧ c = swap 1 a 3) ∨ (b = swap 1 a 3 ∧ c = swap 1 a 2) := by
  revert a b c
  decide

theorem combinatorics_graph_prop_lem_456 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (hτ : τ 0 = 0) :
    IsCombinatoricsGraphExistsPred20 D w (u ∘ τ) → IsCombinatoricsGraphExistsPred20 D w u := by
  rintro ⟨i, hi⟩
  set ρ : Perm (Fin 4) := (swap 1 i.succ).trans τ with h_step_hyp_49854
  have hρ : coreArithmeticDef_2112 i (u ∘ τ) = u ∘ ρ := by
    ext k; simp [coreArithmeticDef_2112, ρ]
  have h_lt_hyp_894 : ρ 0 = 0 := by
    simp only [h_step_hyp_49854, Equiv.trans_apply]
    rw [swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hτ]
  have coeff_ne_zero_of_val_lem : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have h1 : ρ 1 ≠ 0 := h_lt_hyp_894 ▸ coeff_ne_zero_of_val_lem 1 0 (by decide)
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j.succ = ρ 1 := ⟨(ρ 1).pred h1, Fin.succ_pred _ _⟩
  refine ⟨j, ?_⟩
  rw [hρ, combinatorics_graph_eq_lem_4188] at hi
  have e1 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (u ∘ ρ) = max (pp D w u 0 (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
    simp only [Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2, combinatorics_graph_eq_lem_290, h_lt_hyp_894]
  have e2 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 j u) =
      max (pp D w u 0 (ρ 1)) (pp D w u (swap 1 (ρ 1) 2) (swap 1 (ρ 1) 3)) := by
    have : coreArithmeticDef_2112 j u = u ∘ (swap 1 j.succ : Perm (Fin 4)) := rfl
    rw [this]
    simp only [Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2, combinatorics_graph_eq_lem_290, hj]
    rw [swap_apply_of_ne_of_ne (by decide) (hj ▸ Fin.succ_ne_zero j).symm, swap_apply_left]
  have matrix_linear_eq_lem_9940 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 j u) = Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (u ∘ ρ) := by
    rw [e1, e2]
    rcases combinatorics_graph_eq_lem_3618 (ρ 1) (ρ 2) (ρ 3) h1 (h_lt_hyp_894 ▸ coeff_ne_zero_of_val_lem 2 0 (by decide))
      (h_lt_hyp_894 ▸ coeff_ne_zero_of_val_lem 3 0 (by decide)) (coeff_ne_zero_of_val_lem 1 2 (by decide)) (coeff_ne_zero_of_val_lem 1 3 (by decide))
      (coeff_ne_zero_of_val_lem 2 3 (by decide)) with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · rw [hb, hc]
    · rw [hb, hc, combinatorics_graph_eq_lem_6376 D w u (swap 1 (ρ 1) 3)]
  rw [matrix_linear_eq_lem_9940]
  exact hi

theorem combinatorics_graph_le_lem_2404 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ) (two : (2 : F) ≠ 0)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (-x) (-y)) ≤ max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) := by
  have h2 : w 2 ≠ 0 := by simpa using two
  have prop_fld_1244 : δ 0 = 0 := by
    have := hδ.add 0 0
    simpa using this
  have hneg : ∀ z : F, w (δ (-z) + δ z) ≤ w 2 * w z := by
    intro z
    have := hδ.add z (-z)
    rw [add_neg_cancel, prop_fld_1244, Valuation.map_neg, max_self, ← Valuation.map_neg] at this
    simpa [add_comm] using this
  set e1 := δ (-x) + δ x with he1
  set e2 := δ (-y) + δ y with matrix_linear_eq_lem_6442
  have key : combinatoricsGraphDef_306 D δ (-x) (-y) = combinatoricsGraphDef_306 D δ x y + ((e2 / y) * artinGaloisDef_26 D x - (e1 / x) * artinGaloisDef_26 D y) / 2 := by
    have a1 : δ (-x) = e1 - δ x := by rw [he1]; ring
    have a2 : δ (-y) = e2 - δ y := by rw [matrix_linear_eq_lem_6442]; ring
    simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, map_neg, a1, a2]
    field_simp
    ring
  have b : ∀ (e z t : F), z ≠ 0 → w e ≤ w 2 * w z → w (e / z * t) ≤ w 2 * w t := by
    intro e z t hz he
    have hz' : w z ≠ 0 := by simpa using hz
    rw [map_mul, Valuation.map_div, div_eq_mul_inv]
    calc w e * (w z)⁻¹ * w t ≤ w 2 * w z * (w z)⁻¹ * w t := by gcongr
      _ = w 2 * w t := by rw [mul_assoc (w 2), mul_inv_cancel₀ hz', mul_one]
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr h2)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · calc _ ≤ w 2 * w (artinGaloisDef_26 D x) := b _ _ _ hy (hneg y)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_left _ _
  · calc _ ≤ w 2 * w (artinGaloisDef_26 D y) := b _ _ _ hx (hneg x)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_right _ _

theorem combinatorics_graph_prop_lem_328 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (π : Perm (Fin 4)) : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ π) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp π u
  ne i := hu.ne (π i)
  off i j hij := hu.off (π i) (π j) (π.injective.ne hij)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨π.symm i, π.symm j, by simpa using h⟩

theorem combinatorics_graph_eq_lem_1214 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : sum_eq_lem_32 D δ q g h = sum_eq_lem_32 D δ q h g := by
  unfold sum_eq_lem_32 combinatoricsGraphDef_306 symbol
  ring

theorem combinatorics_graph_eq_lem_3906 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : combinatoricsGraphDef_306 D δ g h = -combinatoricsGraphDef_306 D δ h g := by
  unfold combinatoricsGraphDef_306 symbol
  ring

theorem combinatorics_graph_eq_lem_2200 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D x - artinGaloisDef_26 D y := by
  simp only [artinGaloisDef_26, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_le_lem_1872 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : ∀ g, w (q g) ≤ w g ^ 2)
    (g h : F) : w (sum_eq_lem_32 D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hr : ∀ z : F, w (q z / z ^ 2) ≤ 1 := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · have hz' : 0 < w z ^ 2 := by
        have : w z ≠ 0 := by simpa using hz
        exact pow_pos (zero_lt_iff.mpr this) 2
      rw [Valuation.map_div, map_pow, div_le_iff₀ hz', one_mul]
      exact hq z
  have sj : w (combinatoricsGraphDef_306 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have sg : w (artinGaloisDef_26 D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have sh : w (artinGaloisDef_26 D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  have t1 : w (combinatoricsGraphDef_306 D δ g h ^ 2) ≤ size D w δ g h ^ 2 := by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le sj 2
  have t2 : ∀ a b : F, w (artinGaloisDef_26 D b) ≤ size D w δ g h →
      w (q a / a ^ 2 * artinGaloisDef_26 D b ^ 2) ≤ size D w δ g h ^ 2 := by
    intro a b hb
    rw [map_mul, map_pow]
    calc _ ≤ 1 * size D w δ g h ^ 2 := mul_le_mul' (hr a) (pow_le_pow_left₀ zero_le hb 2)
      _ = _ := one_mul _
  have matrix_linear_lt_lem_352 : w (artinGaloisDef_26 D g * artinGaloisDef_26 D h) ≤ size D w δ g h ^ 2 := by
    rw [map_mul, sq]; exact mul_le_mul' sg sh
  unfold sum_eq_lem_32
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans
    (max_le ((Valuation.map_add _ _ _).trans (max_le t1 (t2 g h sh))) (t2 h g sg))) matrix_linear_lt_lem_352)


theorem combinatorics_graph_prop_lem_92 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (hN : IsPrimeSpectrumIdealNormIdealExistsPred34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (polynomial_rings_eq_lem_1442 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0) (hq : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ MatrixLinearExpansionNs D (S.w d) (coreArithmeticDef_2112 i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < norm_le_lem (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = norm_le_lem (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = norm_le_lem (S.w d) (u ∘ σ))
    (h_eq_hyp_8490 : (∀ i, ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i (u ∘ σ)))) (h_deriv_hyp_28 : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 0) = norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ)) (h2' : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 2) = norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ)) (h_eq_hyp_9622 : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 3) = norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ))
    (hz : ¬ IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u) :
    nu_2 S.polynomial_rings_lt_lem_158 u ((complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) -
      ((u ∘ σ) 0 * complexAnalyticDef_2 D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      artinGaloisDef_26 D ((u ∘ σ) 1 / (u ∘ σ) 3) * artinGaloisDef_1432 D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.polynomial_rings_lt_lem_158 2 ^ 49 * PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have two : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rw [map_ofNat, map_zero] at h
    exact h
  have h_step_hyp_3070 := hS K F D u hu S.polynomial_rings_lt_lem_158 S.δ0 q0 h2 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442
  have h_step_hyp_38658 : norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ) = norm_le_lem S.polynomial_rings_lt_lem_158 u := combinatorics_graph_eq_lem_5860 _ _ _
  have witt_subspace_prop_lem_538 : ¬ IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 (u ∘ σ) := fun h => hz (combinatorics_graph_prop_lem_456 D S.polynomial_rings_lt_lem_158 u σ hσ h)
  have h_eq_hyp_1778 : Arithmetic2.LevelSeven.PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u = (max (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (u ∘ σ))
      (Finset.univ.sup fun k => det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 ((u ∘ σ) ∘ swap 0 k))) ^ 14 := by
    rw [← h_step_hyp_3070.2.1 σ]
    simp only [Arithmetic2.LevelSeven.PolynomialRingsNs1248, witt_subspace_prop_lem_538, ↓reduceDIte]
  set τ : Perm (Fin 4) := (swap 0 2).trans ((swap 0 1).trans σ) with hτ
  have h_lt_hyp_1890 : norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ τ) = norm_le_lem S.polynomial_rings_lt_lem_158 u := combinatorics_graph_eq_lem_5860 _ _ _
  set v := u ∘ σ with core_arithmetic_eq_lem_15176
  have c0 : (u ∘ τ) 0 = v 2 := by simp [hτ, core_arithmetic_eq_lem_15176, swap_apply_def]
  have c1 : (u ∘ τ) 1 = v 0 := by simp [hτ, core_arithmetic_eq_lem_15176, swap_apply_def]
  have c2 : (u ∘ τ) 2 = v 1 := by simp [hτ, core_arithmetic_eq_lem_15176, swap_apply_def]
  have matrix_linear_eq_lem_12938 : (u ∘ τ) 3 = v 3 := by simp [hτ, core_arithmetic_eq_lem_15176, swap_apply_def]
  set w := S.polynomial_rings_lt_lem_158 with hw
  set N := norm_le_lem w u with hN
  have h_ne_zero_hyp_1860 : ∀ i, v i ≠ 0 := fun i => hu.ne (σ i)
  have abs_sum_le_lem_246 : v 0 = u 0 := by simp [core_arithmetic_eq_lem_15176, hσ]
  have hw0 : w (v 0) = N := h_deriv_hyp_28.trans h_step_hyp_38658
  have core_arithmetic_exists_lem_718 : w (v 2) = N := h2'.trans h_step_hyp_38658
  have h_le_hyp_7358 : w (v 3) = N := h_eq_hyp_9622.trans h_step_hyp_38658
  have val_fld_4070 : N ≠ 0 := by rw [← hw0]; simpa using h_ne_zero_hyp_1860 0
  have h_le_hyp_1950 : 0 < N := zero_lt_iff.mpr val_fld_4070
  have hle : ∀ i, w (v i) ≤ N := fun i =>
    h_step_hyp_38658 ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, u i = ∏ i, v i := (Equiv.prod_comp σ u).symm
  set P := w (∏ i, v i) with hP
  have coreArithmeticDef_660 : P = N * w (v 1) * N * N := by
    rw [hP, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw0, core_arithmetic_exists_lem_718, h_le_hyp_7358]
  have ha0 : v 1 / v 3 ≠ 0 := div_ne_zero (h_ne_zero_hyp_1860 1) (h_ne_zero_hyp_1860 3)
  have polynomial_rings_eq_lem_496 : v 0 / v 3 ≠ 0 := div_ne_zero (h_ne_zero_hyp_1860 0) (h_ne_zero_hyp_1860 3)
  set s := max (max (w (combinatoricsGraphDef_306 D S.δ0 (v 1 / v 3) (v 0 / v 3))) (w (combinatoricsGraphDef_306 D S.δ0 (v 1 / v 3) (v 2 / v 3))))
    (max (w (artinGaloisDef_26 D (v 1 / v 3))) (max (w (artinGaloisDef_26 D (v 0 / v 3))) (w (artinGaloisDef_26 D (v 2 / v 3))))) with hs
  set M := max (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w S.δ0 (v ∘ swap 0 k))
    with hM
  have h_step_hyp_63112 : w (combinatoricsGraphDef_306 D S.δ0 (v 1 / v 3) (v 0 / v 3)) ≤ s := le_max_of_le_left (le_max_left _ _)
  have h_step_hyp_13300 : w (combinatoricsGraphDef_306 D S.δ0 (v 1 / v 3) (v 2 / v 3)) ≤ s := le_max_of_le_left (le_max_right _ _)
  have polynomialRingsDef_692 : w (artinGaloisDef_26 D (v 1 / v 3)) ≤ s := le_max_of_le_right (le_max_left _ _)
  have artin_galois_le_lem_2234 : w (artinGaloisDef_26 D (v 0 / v 3)) ≤ s := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have sc : w (artinGaloisDef_26 D (v 2 / v 3)) ≤ s := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have h_step_hyp_60414 : w (v 1) / N ≤ 1 := (div_le_iff₀ h_le_hyp_1950).2 (by simpa using hle 1)
  have artin_galois_mem_lem_590 : ∀ i j, pp D w v i j ≤ M := fun i j => le_trans
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j)))
    (le_max_left _ _)
  have ta : P * w (artinGaloisDef_26 D (v 1 / v 3)) ^ 7 / N ^ 4 ≤ M := by
    have e : pp D w v 1 3 = P * w (artinGaloisDef_26 D (v 1 / v 3)) ^ 7 / N ^ 4 := by
      simp only [pp, map_mul, map_pow, h_step_hyp_38658, h_le_hyp_7358, coreArithmeticDef_660]
      field_simp
    exact e ▸ artin_galois_mem_lem_590 1 3
  have core_arithmetic_eq_lem_25240 : ∀ i : Fin 4, w (v i) = N → P * w (artinGaloisDef_26 D (v i / v 3)) ^ 7 / N ^ 4 ≤ M := by
    intro i hi
    have e : P * w (artinGaloisDef_26 D (v i / v 3)) ^ 7 / N ^ 4 = pp D w v i 3 * (w (v 1) / N) := by
      simp only [pp, map_mul, map_pow, h_step_hyp_38658, h_le_hyp_7358, hi, coreArithmeticDef_660]
      field_simp
    rw [e]
    calc _ ≤ pp D w v i 3 * 1 := mul_le_mul' le_rfl h_step_hyp_60414
      _ ≤ M := by rw [mul_one]; exact artin_galois_mem_lem_590 i 3
  have tb := core_arithmetic_eq_lem_25240 0 hw0
  have prod_eq_of_matrix_sum_lem := core_arithmetic_eq_lem_25240 2 core_arithmetic_exists_lem_718
  have s1 : (swap 0 2 : Perm (Fin 4)) 1 = 1 := by decide
  have s2 : (swap 0 2 : Perm (Fin 4)) 2 = 0 := by decide
  have witt_subspace_eq_lem_2272 : (swap 0 2 : Perm (Fin 4)) 3 = 3 := by decide
  have h_step_hyp_22902 : P * w (combinatoricsGraphDef_306 D S.δ0 (v 1 / v 3) (v 0 / v 3)) ^ 7 / N ^ 4 ≤ M := by
    have e : det_deriv_eq_lem_6 D w S.δ0 (v ∘ swap 0 2) =
        P * w (combinatoricsGraphDef_306 D S.δ0 (v 1 / v 3) (v 0 / v 3)) ^ 7 / N ^ 4 := by
      simp only [det_deriv_eq_lem_6, map_mul, map_pow, combinatorics_graph_eq_lem_5860, h_step_hyp_38658, Function.comp_apply, s1, s2, witt_subspace_eq_lem_2272,
        Equiv.prod_comp, hP]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    exact Finset.le_sup (f := fun k => det_deriv_eq_lem_6 D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 2)
  have h_step_hyp_21420 : P * w (combinatoricsGraphDef_306 D S.δ0 (v 1 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 ≤ M := by
    have e : det_deriv_eq_lem_6 D w S.δ0 v = P * w (combinatoricsGraphDef_306 D S.δ0 (v 1 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 := by
      simp only [det_deriv_eq_lem_6, map_mul, map_pow, h_step_hyp_38658, hP]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    have := Finset.le_sup (f := fun k => det_deriv_eq_lem_6 D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 0)
    simpa using this
  have hmax : ∀ x y : Γ, P * x ^ 7 / N ^ 4 ≤ M → P * y ^ 7 / N ^ 4 ≤ M →
      P * (max x y) ^ 7 / N ^ 4 ≤ M := by
    intro x y hx hy
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have core_arithmetic_eq_lem_17954 : P * s ^ 7 / N ^ 4 ≤ M :=
    hmax _ _ (hmax _ _ h_step_hyp_22902 h_step_hyp_21420) (hmax _ _ ta (hmax _ _ tb prod_eq_of_matrix_sum_lem))
  have h_step_hyp_58042 : ∀ z : F, artinGaloisDef_26 D (-z) = artinGaloisDef_26 D z := fun z => by simp [artinGaloisDef_26, neg_div_neg_eq]
  have h_step_hyp_52830 : size D w S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) ≤ s := by
    unfold size
    rw [h_step_hyp_58042, h_step_hyp_58042]
    exact max_le ((combinatorics_graph_le_lem_2404 D w S.δ0 (by simpa using S.matrix_linear_eq_lem_1908) two _ _ ha0 polynomial_rings_eq_lem_496).trans
      (max_le h_step_hyp_63112 (max_le polynomialRingsDef_692 artin_galois_le_lem_2234))) (max_le polynomialRingsDef_692 artin_galois_le_lem_2234)
  have h_lt_hyp_1910 : ∀ δ q, complexAnalyticDef_2 D δ q v = sum_eq_lem_32 D δ q (-(v 1 / v 3)) (-(v 2 / v 3)) := by
    intro δ q
    simp only [complexAnalyticDef_2, neg_div]
  have h_step_hyp_32836 : ∀ δ q, complexAnalyticDef_2 D δ q (v ∘ swap 0 2) = sum_eq_lem_32 D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    intro δ q
    simp only [complexAnalyticDef_2, Function.comp_apply, s1, s2, witt_subspace_eq_lem_2272, neg_div]
  have hU := hA.2.2.2 K F D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d (-(v 1 / v 3)) (-(v 0 / v 3))
    (neg_ne_zero.mpr ha0) (neg_ne_zero.mpr polynomial_rings_eq_lem_496)
  have h_step_hyp_16512 : w (complexAnalyticDef_2 D (S.δ d) (q d) (v ∘ swap 0 2) - complexAnalyticDef_2 D S.δ0 q0 (v ∘ swap 0 2)) ≤ w 2 * s ^ 2 := by
    rw [h_step_hyp_32836, h_step_hyp_32836]
    exact hU.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h_step_hyp_52830 2))
  have hB0 : w (complexAnalyticDef_2 D S.δ0 q0 (v ∘ swap 0 2)) ≤ s ^ 2 := by
    rw [h_step_hyp_32836]
    exact (combinatorics_graph_le_lem_1872 D w S.δ0 q0 polynomial_rings_eq_lem_1442.bound _ _).trans (pow_le_pow_left₀ zero_le h_step_hyp_52830 2)
  have t1 : ((swap 0 1 : Perm (Fin 4))) 1 = 0 := by decide
  have t2 : ((swap 0 1 : Perm (Fin 4))) 2 = 2 := by decide
  have matrix_linear_le_lem_2088 : ((swap 0 1 : Perm (Fin 4))) 3 = 3 := by decide
  have polynomial_rings_eq_lem_3802 : complexAnalyticDef_2 D S.δ0 q0 (u ∘ τ) = complexAnalyticDef_2 D S.δ0 q0 (v ∘ swap 0 2) := by
    rw [h_step_hyp_32836]
    unfold complexAnalyticDef_2
    rw [c1, c2, matrix_linear_eq_lem_12938, neg_div, neg_div]
    exact combinatorics_graph_eq_lem_1214 D _ _ _ _
  have polynomial_rings_eq_lem_418 : complexAnalyticDef_2 D S.δ0 q0 ((u ∘ τ) ∘ swap 0 1) = complexAnalyticDef_2 D S.δ0 q0 v := by
    rw [h_lt_hyp_1910]
    unfold complexAnalyticDef_2
    simp only [Function.comp_apply, t1, t2, matrix_linear_le_lem_2088]
    rw [← Function.comp_apply (f := u) (g := τ), ← Function.comp_apply (f := u) (g := τ),
      ← Function.comp_apply (f := u) (g := τ), c0, c2, matrix_linear_eq_lem_12938, neg_div, neg_div]
    exact combinatorics_graph_eq_lem_1214 D _ _ _ _
  have hK := hA.2.2.1 K F D (u ∘ τ) (combinatorics_graph_prop_lem_328 D u hu τ) w S.δ0 q0 h2 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442
  have h_step_hyp_15266 : w ((u ∘ τ) 3) = norm_le_lem w (u ∘ τ) := by rw [matrix_linear_eq_lem_12938, h_lt_hyp_1890, h_le_hyp_7358]
  have hK' := (hK h_step_hyp_15266).2
  rw [polynomial_rings_eq_lem_3802, polynomial_rings_eq_lem_418, c0, c1, c2, matrix_linear_eq_lem_12938] at hK'
  have h_step_hyp_42826 : size D w S.δ0 (v 0 / v 3) (v 1 / v 3) ≤ s := by
    unfold size
    rw [combinatorics_graph_eq_lem_3906, Valuation.map_neg]
    exact max_le h_step_hyp_63112 (max_le artin_galois_le_lem_2234 polynomialRingsDef_692)
  have h_step_hyp_26748 : size D w S.δ0 (v 2 / v 3) (v 1 / v 3) ≤ s := by
    unfold size
    rw [combinatorics_graph_eq_lem_3906, Valuation.map_neg]
    exact max_le h_step_hyp_13300 (max_le sc polynomialRingsDef_692)
  have hKs : max (max (w (v 0) * size D w S.δ0 (v 0 / v 3) (v 1 / v 3))
      (w (v 2) * size D w S.δ0 (v 2 / v 3) (v 1 / v 3))) (w (v 3 * artinGaloisDef_26 D (v 1 / v 3))) ≤ N * s := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [hw0]; exact mul_le_mul' le_rfl h_step_hyp_42826
    · rw [core_arithmetic_exists_lem_718]; exact mul_le_mul' le_rfl h_step_hyp_26748
    · rw [map_mul, h_le_hyp_7358]; exact mul_le_mul' le_rfl polynomialRingsDef_692
  have h_le_hyp_9416 := hK'.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hKs 2))
  have hG : artinGaloisDef_1432 D (u ∘ τ) - artinGaloisDef_1432 D v = 2 * (artinGaloisDef_26 D (v 1) - artinGaloisDef_26 D (v 0)) := by
    unfold artinGaloisDef_1432
    rw [c0, c1, c2, matrix_linear_eq_lem_12938, combinatorics_graph_eq_lem_2200 D _ _ (h_ne_zero_hyp_1860 2) (h_ne_zero_hyp_1860 0),
      combinatorics_graph_eq_lem_2200 D _ _ (h_ne_zero_hyp_1860 1) (h_ne_zero_hyp_1860 3), combinatorics_graph_eq_lem_2200 D _ _ (h_ne_zero_hyp_1860 0) (h_ne_zero_hyp_1860 1),
      combinatorics_graph_eq_lem_2200 D _ _ (h_ne_zero_hyp_1860 2) (h_ne_zero_hyp_1860 3)]
    ring
  have hL : w (artinGaloisDef_26 D (v 1) - artinGaloisDef_26 D (v 0)) ≤ s := by
    have e : artinGaloisDef_26 D (v 1) - artinGaloisDef_26 D (v 0) = artinGaloisDef_26 D (v 1 / v 3) - artinGaloisDef_26 D (v 0 / v 3) := by
      rw [combinatorics_graph_eq_lem_2200 D _ _ (h_ne_zero_hyp_1860 1) (h_ne_zero_hyp_1860 3), combinatorics_graph_eq_lem_2200 D _ _ (h_ne_zero_hyp_1860 0) (h_ne_zero_hyp_1860 3)]
      ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le polynomialRingsDef_692 artin_galois_le_lem_2234)
  have final : ∀ Y : F, w Y ≤ w 2 * s ^ 2 / N → nu_2 w u Y ≤ w 2 ^ 49 * Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w S.δ0 u := by
    intro Y hY
    rw [h_eq_hyp_1778]
    unfold nu_2
    rw [mvpoly_poly_tot_deg_le_lem_206, ← abs_sum_le_lem_246]
    have matrix_linear_eq_lem_9940 : w ((∏ i, v i) ^ 2 * Y ^ 7 / v 0) = P ^ 2 * w Y ^ 7 / N := by
      simp only [map_mul, map_pow, Valuation.map_div, hw0, hP]
    rw [matrix_linear_eq_lem_9940]
    have matrix_linear_eq_lem_662 : P ^ 2 * (w 2 * s ^ 2 / N) ^ 7 / N = w 2 ^ 7 * (P * s ^ 7 / N ^ 4) ^ 2 := by
      field_simp
    calc (P ^ 2 * w Y ^ 7 / N) ^ 7 ≤ (P ^ 2 * (w 2 * s ^ 2 / N) ^ 7 / N) ^ 7 :=
          pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
            (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hY 7)) zero_le) 7
      _ = w 2 ^ 49 * (P * s ^ 7 / N ^ 4) ^ 14 := by rw [matrix_linear_eq_lem_662, mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ w 2 ^ 49 * M ^ 14 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le core_arithmetic_eq_lem_17954 14)
  refine final _ ?_
  have coreArithmeticDef_2274 : complexAnalyticDef_2 D S.δ0 q0 v / v 0 - (v 0 * complexAnalyticDef_2 D (S.δ d) (q d) (v ∘ swap 0 2) / v 2 ^ 2 +
      artinGaloisDef_26 D (v 1 / v 3) * artinGaloisDef_1432 D v / v 2) =
      (v 0 ^ 2 * complexAnalyticDef_2 D S.δ0 q0 (v ∘ swap 0 2) + v 2 ^ 2 * complexAnalyticDef_2 D S.δ0 q0 v -
        v 2 * v 0 * artinGaloisDef_26 D (v 1 / v 3) * artinGaloisDef_1432 D (u ∘ τ)) / (v 0 * v 2 ^ 2) -
      (complexAnalyticDef_2 D (S.δ d) (q d) (v ∘ swap 0 2) - complexAnalyticDef_2 D S.δ0 q0 (v ∘ swap 0 2)) * v 0 / v 2 ^ 2 -
      2 * v 0 * complexAnalyticDef_2 D S.δ0 q0 (v ∘ swap 0 2) / v 2 ^ 2 +
      artinGaloisDef_26 D (v 1 / v 3) * (artinGaloisDef_1432 D (u ∘ τ) - artinGaloisDef_1432 D v) / v 2 := by
    have := h_ne_zero_hyp_1860 0
    have := h_ne_zero_hyp_1860 2
    field_simp
    ring
  rw [coreArithmeticDef_2274]
  have linear_recurrence_eq_lem_486 : w ((v 0 ^ 2 * complexAnalyticDef_2 D S.δ0 q0 (v ∘ swap 0 2) + v 2 ^ 2 * complexAnalyticDef_2 D S.δ0 q0 v -
      v 2 * v 0 * artinGaloisDef_26 D (v 1 / v 3) * artinGaloisDef_1432 D (u ∘ τ)) / (v 0 * v 2 ^ 2)) ≤ w 2 * s ^ 2 / N := by
    rw [Valuation.map_div, map_mul, map_pow, hw0, core_arithmetic_exists_lem_718]
    calc _ ≤ w 2 * (N * s) ^ 2 / (N * N ^ 2) := div_le_div_of_nonneg_right h_le_hyp_9416 zero_le
      _ = _ := by field_simp
  have linear_recurrence_eq_lem_500 : w ((complexAnalyticDef_2 D (S.δ d) (q d) (v ∘ swap 0 2) - complexAnalyticDef_2 D S.δ0 q0 (v ∘ swap 0 2)) * v 0 / v 2 ^ 2)
      ≤ w 2 * s ^ 2 / N := by
    rw [Valuation.map_div, map_mul, map_pow, hw0, core_arithmetic_exists_lem_718]
    calc _ ≤ w 2 * s ^ 2 * N / N ^ 2 := div_le_div_of_nonneg_right (mul_le_mul' h_step_hyp_16512 le_rfl) zero_le
      _ = _ := by field_simp
  have linear_recurrence_eq_lem_320 : w (2 * v 0 * complexAnalyticDef_2 D S.δ0 q0 (v ∘ swap 0 2) / v 2 ^ 2) ≤ w 2 * s ^ 2 / N := by
    rw [Valuation.map_div, map_mul, map_mul, map_pow, hw0, core_arithmetic_exists_lem_718]
    calc _ ≤ w 2 * N * s ^ 2 / N ^ 2 := div_le_div_of_nonneg_right (mul_le_mul' le_rfl hB0) zero_le
      _ = _ := by field_simp
  have linear_recurrence_eq_lem_844 : w (artinGaloisDef_26 D (v 1 / v 3) * (artinGaloisDef_1432 D (u ∘ τ) - artinGaloisDef_1432 D v) / v 2) ≤ w 2 * s ^ 2 / N := by
    rw [hG, Valuation.map_div, map_mul, map_mul, core_arithmetic_exists_lem_718]
    calc _ ≤ s * (w 2 * s) / N :=
          div_le_div_of_nonneg_right (mul_le_mul' polynomialRingsDef_692 (mul_le_mul' le_rfl hL)) zero_le
      _ = _ := by field_simp
  exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le ((Valuation.map_sub _ _ _).trans (max_le linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500)) linear_recurrence_eq_lem_320)) linear_recurrence_eq_lem_844)

theorem combinatorics_graph_eq_lem_310 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D x - artinGaloisDef_26 D y := by
  obtain ⟨z, rfl⟩ : ∃ z, x = z * y := ⟨x / y, by field_simp⟩
  have hz : z ≠ 0 := by rintro rfl; simp at hx
  rw [mul_div_cancel_right₀ z hy]
  unfold artinGaloisDef_26
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_4060 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := by
  unfold artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_eq_lem_4448 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : sum_eq_lem_32 D δ q g h = sum_eq_lem_32 D δ q h g := by
  unfold sum_eq_lem_32 combinatoricsGraphDef_306 symbol
  ring

theorem combinatorics_graph_eq_lem_594 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : combinatoricsGraphDef_306 D δ h g = -combinatoricsGraphDef_306 D δ g h := by
  unfold combinatoricsGraphDef_306 symbol
  ring

theorem combinatorics_graph_le_lem_1714 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ)
    (h2 : w 2 ≠ 0) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (-x) (-y)) ≤ max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) := by
  have h0 : δ 0 = 0 := by
    have h := hδ.add 0 0
    rw [add_zero, map_zero, max_self, mul_zero] at h
    have h' := (Valuation.zero_iff w).mp (le_antisymm h zero_le)
    linear_combination -h'
  have hex : ∀ g : F, g ≠ 0 → w ((δ (-g) + δ g) / (2 * g)) ≤ 1 := by
    intro g hg
    have h := hδ.add g (-g)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at h
    have hw : 0 < w 2 * w g :=
      lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero h2 ((Valuation.ne_zero_iff w).mpr hg)))
    rw [map_div₀, map_mul, div_le_one₀ hw]
    calc w (δ (-g) + δ g) = w (0 - δ g - δ (-g)) := by
          rw [← Valuation.map_neg]; congr 1; ring
      _ ≤ _ := by simpa using h
  have coreArithmeticDef_2274 : combinatoricsGraphDef_306 D δ (-x) (-y) = combinatoricsGraphDef_306 D δ x y - (δ (-x) + δ x) / (2 * x) * artinGaloisDef_26 D y +
      (δ (-y) + δ y) / (2 * y) * artinGaloisDef_26 D x := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
    rw [map_neg D x, map_neg D y]
    field_simp
    ring
  rw [coreArithmeticDef_2274]
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le (le_max_left _ _) ?_)) ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (hex x hx)).trans (le_max_of_le_right (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (hex y hy)).trans (le_max_of_le_right (le_max_left _ _))

theorem combinatorics_graph_le_lem_730 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : ∀ g, w (q g) ≤ w g ^ 2)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : w (sum_eq_lem_32 D δ q g h) ≤ size D w δ g h ^ 2 := by
  have polynomial_rings_eq_lem_774 : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := fun x hx => by
    rw [map_div₀, map_pow, div_le_one₀ (lt_of_le_of_ne zero_le
      (Ne.symm (pow_ne_zero 2 ((Valuation.ne_zero_iff w).mpr hx))))]
    exact hq x
  have a1 : w (combinatoricsGraphDef_306 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have a2 : w (artinGaloisDef_26 D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have a3 : w (artinGaloisDef_26 D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  unfold sum_eq_lem_32
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le a1 2
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (polynomial_rings_eq_lem_774 g hg)).trans (pow_le_pow_left₀ zero_le a3 2)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (polynomial_rings_eq_lem_774 h hh)).trans (pow_le_pow_left₀ zero_le a2 2)
  · rw [map_mul, sq]; exact mul_le_mul' a2 a3

theorem combinatorics_graph_eq_lem_2904 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (π : Perm (Fin 4)) : norm_le_lem w (u ∘ π) = norm_le_lem w u := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using this

theorem combinatorics_graph_eq_lem_3544 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4))
    (i j : Fin 4) : pp D w (u ∘ π) i j = pp D w u (π i) (π j) := by
  unfold pp
  rw [combinatorics_graph_eq_lem_2904]
  rfl

theorem combinatorics_graph_eq_lem_6216 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    tensor_liouville_eq_lem D w (u ∘ π) = tensor_liouville_eq_lem D w u := by
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [combinatorics_graph_eq_lem_3544]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [combinatorics_graph_eq_lem_3544] using this

theorem combinatorics_graph_eq_lem_668 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold pp
  rw [combinatorics_graph_eq_lem_310 D (hu i) (hu j), combinatorics_graph_eq_lem_310 D (hu j) (hu i),
    show u j * u i * (artinGaloisDef_26 D (u j) - artinGaloisDef_26 D (u i)) ^ 7 =
      -(u i * u j * (artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u j)) ^ 7) by ring, Valuation.map_neg]

theorem combinatorics_graph_prop_lem_342 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {u : Fin 4 → F} (hu : CoreArithmeticOneNs D u) (π : Perm (Fin 4)) :
    CoreArithmeticOneNs D (u ∘ π) where
  eq := (Equiv.sum_comp π u).trans hu.eq
  ne i := hu.ne _
  off i j h := hu.off _ _ (π.injective.ne h)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨π.symm i, π.symm j, by simpa using h⟩

theorem combinatorics_graph_lt_lem_570 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : ∀ i, v i ≠ 0)
    (ρ : Perm (Fin 4)) (hρ : ρ 0 = 0) (X : Γ) (h : polynomial_rings_eq_lem_2 D w (v ∘ ρ) < X) :
    (pp D w v 0 1 < X ∧ pp D w v 2 3 < X) ∨ (pp D w v 0 2 < X ∧ pp D w v 1 3 < X) ∨
      (pp D w v 0 3 < X ∧ pp D w v 1 2 < X) := by
  unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 at h
  rw [max_lt_iff, combinatorics_graph_eq_lem_3544, combinatorics_graph_eq_lem_3544, hρ] at h
  have key : ∀ x y z : Fin 4, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → x ≠ z → y ≠ z →
      (x = 1 ∧ (y = 2 ∧ z = 3 ∨ y = 3 ∧ z = 2)) ∨ (x = 2 ∧ (y = 1 ∧ z = 3 ∨ y = 3 ∧ z = 1)) ∨
      (x = 3 ∧ (y = 1 ∧ z = 2 ∨ y = 2 ∧ z = 1)) := by
    intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp
  have hi : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b hab => ρ.injective.ne hab
  have n0 : ∀ a : Fin 4, a ≠ 0 → ρ a ≠ 0 := fun a ha => by rw [← hρ]; exact hi a 0 ha
  have s := combinatorics_graph_eq_lem_668 D w v core_arithmetic_eq_lem_15176
  rcases key (ρ 1) (ρ 2) (ρ 3) (n0 1 (by simp)) (n0 2 (by simp)) (n0 3 (by simp))
    (hi 1 2 (by simp)) (hi 1 3 (by simp)) (hi 2 3 (by simp)) with
    ⟨e1, ⟨e2, matrix_linear_eq_lem_9940⟩ | ⟨e2, matrix_linear_eq_lem_9940⟩⟩ | ⟨e1, ⟨e2, matrix_linear_eq_lem_9940⟩ | ⟨e2, matrix_linear_eq_lem_9940⟩⟩ | ⟨e1, ⟨e2, matrix_linear_eq_lem_9940⟩ | ⟨e2, matrix_linear_eq_lem_9940⟩⟩ <;>
    rw [e1, e2, matrix_linear_eq_lem_9940] at h
  · exact Or.inl h
  · exact Or.inl ⟨h.1, by rw [s]; exact h.2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inl ⟨h.1, by rw [s]; exact h.2⟩)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inr ⟨h.1, by rw [s]; exact h.2⟩)

theorem combinatorics_graph_le_lem_160 (hS : IsMatrixLinearEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (b : Fin 4 → F) (hb : CoreArithmeticOneNs D b)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hδ : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q)
    (hz : polynomial_rings_eq_lem_2 D w b < tensor_liouville_eq_lem D w b) (h0 : w (b 0) = norm_le_lem w b) (matrix_linear_le_lem_662 : w (b 0 + b 1) = norm_le_lem w b)
    (h23 : max (w (b 2)) (w (b 3)) = norm_le_lem w b) :
    tensor_liouville_eq_lem D w b ^ 14 ≤ PolynomialRingsNs1248 D w δ b ∧ det_deriv_eq_lem_6 D w δ b ^ 14 ≤ PolynomialRingsNs1248 D w δ b := by
  have coeff_ne_zero_of_val_lem : norm_le_lem w b ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hb.ne 0)
  have h1 : w (b 1) ≤ norm_le_lem w b := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w b = 1 := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4; rw [h0, max_eq_left h1, h23, min_self, div_self coeff_ne_zero_of_val_lem]
  have h_step_hyp_47996 : ¬ MatrixLinearExpansionNs D w b := fun h => absurd h.2.1 (by rw [matrix_linear_le_lem_662]; exact not_lt.mpr h1)
  have hjs : Arithmetic2.LevelSeven.prodDef_92 D w δ b = det_deriv_eq_lem_6 D w δ b := by
    unfold Arithmetic2.LevelSeven.prodDef_92; rw [if_neg h_step_hyp_47996, if_pos h0]
  rw [(hS K F D b hb w δ q h2 hδ hq).2.2 hz]
  unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
  rw [hjs, mvpoly_poly_supp_mem_lem_114, matrix_linear_le_lem_662, div_self coeff_ne_zero_of_val_lem]
  simp only [one_pow, one_mul, div_one]
  constructor
  · refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
    rw [← pow_mul]
  · exact le_max_of_le_right (le_max_right _ _)

theorem prod_le_lem_96 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (abs_sum_le_lem_246 : v 0 ≠ 0) (T : Γ) (hT : w (v 0) = T) (i j : Fin 4) (e c : F) (R : Γ)
    (mvpoly_poly_tot_deg_le_lem_206 : (∏ k, v k) ^ 2 = (v i * v j) ^ 2 * v 0 ^ 4 * c) (hc : w c ≤ 1)
    (hR : (w (v i * v j * e ^ 7) / T ^ 2) ^ 14 ≤ R) :
    (w (∏ k, v k) ^ 2 * (w e ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  rw [← hT] at hR ⊢
  have h1 : w (∏ k, v k) ^ 2 * (w e ^ 2 / w (v 0)) ^ 7 / w (v 0) =
      (w (v i * v j * e ^ 7) / w (v 0) ^ 2) ^ 2 * w c := by
    have : (∏ k, v k) ^ 2 * (e ^ 2 / v 0) ^ 7 / v 0 = (v i * v j * e ^ 7 / v 0 ^ 2) ^ 2 * c := by
      rw [mvpoly_poly_tot_deg_le_lem_206]; field_simp; try ring
    simpa only [map_mul, map_pow, map_div₀] using congrArg w this
  rw [h1]
  refine le_trans ?_ hR
  rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul]
  exact pow_le_pow_left₀ zero_le (mul_le_of_le_one_right' hc) 7

theorem prod_le_lem_16 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (abs_sum_le_lem_246 : v 0 ≠ 0) (T : Γ) (hT : w (v 0) = T) (e : F) (R : Γ)
    (hR : (w ((∏ k, v k) * e ^ 7) / T ^ 4) ^ 14 ≤ R) :
    (w (∏ k, v k) ^ 2 * (w e ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  rw [← hT] at hR ⊢
  have h1 : w (∏ k, v k) ^ 2 * (w e ^ 2 / w (v 0)) ^ 7 / w (v 0) =
      (w ((∏ k, v k) * e ^ 7) / w (v 0) ^ 4) ^ 2 := by
    have : (∏ k, v k) ^ 2 * (e ^ 2 / v 0) ^ 7 / v 0 = ((∏ k, v k) * e ^ 7 / v 0 ^ 4) ^ 2 := by
      field_simp; try ring
    simpa only [map_mul, map_pow, map_div₀] using congrArg w this
  rw [h1, ← pow_mul]
  exact hR

theorem combinatorics_graph_le_lem_3048 (W T R a b : Γ) (hab : a ≤ b)
    (hb : (W ^ 2 * (b ^ 2 / T) ^ 7 / T) ^ 7 ≤ R) : (W ^ 2 * (a ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  refine le_trans ?_ hb
  refine pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right (mul_le_mul_right
    (pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right (pow_le_pow_left₀ zero_le hab 2)
    zero_le) 7) _) zero_le) 7

theorem combinatorics_graph_le_lem_2432 (W T R a b : Γ) (ha : (W ^ 2 * (a ^ 2 / T) ^ 7 / T) ^ 7 ≤ R)
    (hb : (W ^ 2 * (b ^ 2 / T) ^ 7 / T) ^ 7 ≤ R) :
    (W ^ 2 * (max a b ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

theorem combinatorics_graph_prop_lem_1350 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (hN : IsPrimeSpectrumIdealNormIdealExistsPred34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (polynomial_rings_eq_lem_1442 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0) (hq : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ MatrixLinearExpansionNs D (S.w d) (coreArithmeticDef_2112 i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < norm_le_lem (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = norm_le_lem (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = norm_le_lem (S.w d) (u ∘ σ))
    (h_eq_hyp_8490 : (∀ i, ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i (u ∘ σ)))) (h_deriv_hyp_28 : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 0) = norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ)) (h2' : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 2) = norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ)) (h_eq_hyp_9622 : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 3) = norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ))
    (hz : IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u) :
    nu_2 S.polynomial_rings_lt_lem_158 u ((complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) -
      ((u ∘ σ) 0 * complexAnalyticDef_2 D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      artinGaloisDef_26 D ((u ∘ σ) 1 / (u ∘ σ) 3) * artinGaloisDef_1432 D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.polynomial_rings_lt_lem_158 2 ^ 49 * PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have h_ne_zero_hyp_740 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D (u ∘ σ) := combinatorics_graph_prop_lem_342 D hu σ
  have h_mvpoly_poly_hyp_42 := hS K F D u hu S.polynomial_rings_lt_lem_158 S.δ0 q0 core_arithmetic_exists_lem_718 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442
  have h_step_hyp_37806 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ σ) = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := h_mvpoly_poly_hyp_42.2.1 σ
  have h_step_hyp_52362 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (u ∘ σ) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u := combinatorics_graph_eq_lem_6216 D S.polynomial_rings_lt_lem_158 u σ
  have h_eq_hyp_2426 : ∀ E, nu_2 S.polynomial_rings_lt_lem_158 u E =
      (S.polynomial_rings_lt_lem_158 (∏ i, (u ∘ σ) i) ^ 2 * S.polynomial_rings_lt_lem_158 E ^ 7 / S.polynomial_rings_lt_lem_158 ((u ∘ σ) 0)) ^ 7 := by
    intro E
    have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
    have h0 : (u ∘ σ) 0 = u 0 := by simp [hσ]
    unfold nu_2
    rw [hp, h0, map_div₀, map_mul, map_pow, map_pow]
  have h_le_hyp_11024 : ∃ ρ : Perm (Fin 4), ρ 0 = 0 ∧ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 ((u ∘ σ) ∘ ρ) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (u ∘ σ) := by
    obtain ⟨i, hi⟩ := hz
    refine ⟨σ.symm * Equiv.swap 1 i.succ, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp)
        (Fin.succ_ne_zero i).symm, Equiv.symm_apply_eq, hσ]
    · have e : (u ∘ σ) ∘ ⇑(σ.symm * Equiv.swap 1 i.succ) = coreArithmeticDef_2112 i u := by
        funext j; simp [coreArithmeticDef_2112]
      rw [e, h_step_hyp_52362]; exact hi
  rw [h_eq_hyp_2426, ← h_step_hyp_37806]
  clear h_eq_hyp_2426 h_step_hyp_37806 h_step_hyp_52362 hz
  set v := u ∘ σ with h_eq_hyp_6104
  clear_value v
  have h_ne_zero_hyp_1860 := core_arithmetic_eq_lem_15176.ne
  have h_eq_hyp_9568 := hS K F D v core_arithmetic_eq_lem_15176 S.polynomial_rings_lt_lem_158 S.δ0 q0 core_arithmetic_exists_lem_718 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442
  have h_step_hyp_22082 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by
    simp only [Equiv.swap_apply_def]; try simp
  have polynomial_rings_prop_lem_1110 : Equiv.swap (0 : Fin 4) 2 2 = 0 := by
    simp only [Equiv.swap_apply_def]; try simp
  have h_step_hyp_15624 : Equiv.swap (0 : Fin 4) 2 3 = 3 := by
    simp only [Equiv.swap_apply_def]; try simp
  have h_le_hyp_1798 : Equiv.swap (0 : Fin 4) 2 0 = 2 := by
    simp only [Equiv.swap_apply_def]; try simp
  simp only [complexAnalyticDef_2, artinGaloisDef_1432, Function.comp_apply, h_step_hyp_22082, polynomial_rings_prop_lem_1110, h_step_hyp_15624]
  set T := norm_le_lem S.polynomial_rings_lt_lem_158 v with hT
  have h_ne_zero_hyp_318 : T ≠ 0 := by rw [← h_deriv_hyp_28]; exact (Valuation.ne_zero_iff _).mpr (h_ne_zero_hyp_1860 0)
  have h_lt_hyp_1728 : 0 < T := lt_of_le_of_ne zero_le (Ne.symm h_ne_zero_hyp_318)
  have hv1 : S.polynomial_rings_lt_lem_158 (v 1) ≤ T := Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (v i)) (Finset.mem_univ 1)
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by have := core_arithmetic_eq_lem_15176.eq; rwa [Fin.sum_univ_four] at this
  set π : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 0 2 with hπ
  have p0 : π 0 = 2 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have p1 : π 1 = 0 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have p2 : π 2 = 1 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have core_arithmetic_ne_zero_lem_70 : π 3 = 3 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have ha : CoreArithmeticOneNs D (v ∘ π) := combinatorics_graph_prop_lem_342 D core_arithmetic_eq_lem_15176 π
  have polynomial_rings_eq_lem_5864 : S.polynomial_rings_lt_lem_158 ((v ∘ π) 3) = norm_le_lem S.polynomial_rings_lt_lem_158 (v ∘ π) := by
    rw [combinatorics_graph_eq_lem_2904, Function.comp_apply, core_arithmetic_ne_zero_lem_70]; exact h_eq_hyp_9622
  have h_step_hyp_44800 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by
    simp only [Equiv.swap_apply_def]; try simp
  have h_step_hyp_52036 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by
    simp only [Equiv.swap_apply_def]; try simp
  have h_step_hyp_41108 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by
    simp only [Equiv.swap_apply_def]; try simp
  have h_step_hyp_62990 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by
    simp only [Equiv.swap_apply_def]; try simp
  obtain ⟨hK0, hK1⟩ := hA.2.2.1 K F D (v ∘ π) ha S.polynomial_rings_lt_lem_158 S.δ0 q0 core_arithmetic_exists_lem_718 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_5864
  simp only [complexAnalyticDef_2, artinGaloisDef_1432, Function.comp_apply, p0, p1, p2, core_arithmetic_ne_zero_lem_70, h_step_hyp_44800, h_step_hyp_52036, h_step_hyp_41108, h_step_hyp_62990] at hK0 hK1
  rw [combinatorics_graph_eq_lem_4448 D S.δ0 q0 (-v 0 / v 3),
    combinatorics_graph_eq_lem_4448 D S.δ0 q0 (-v 2 / v 3)] at hK1
  have h_ne_hyp_386 : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (h_ne_zero_hyp_1860 1)) (h_ne_zero_hyp_1860 3)
  have h_ne_hyp_248 : -v 0 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (h_ne_zero_hyp_1860 0)) (h_ne_zero_hyp_1860 3)
  have hU := hA.2.2.2 K F D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d (-v 1 / v 3) (-v 0 / v 3) h_ne_hyp_386 h_ne_hyp_248
  have hBs := combinatorics_graph_le_lem_730 D S.polynomial_rings_lt_lem_158 S.δ0 q0 polynomial_rings_eq_lem_1442.bound h_ne_hyp_386 h_ne_hyp_248
  have coreArithmeticDef_2274 : sum_eq_lem_32 D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) / v 0 -
      (v 0 * sum_eq_lem_32 D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) / v 2 ^ 2 +
        artinGaloisDef_26 D (v 1 / v 3) * (artinGaloisDef_26 D (v 0 / v 1) + artinGaloisDef_26 D (v 2 / v 3)) / v 2) =
      (v 0 ^ 2 * sum_eq_lem_32 D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) +
          v 2 ^ 2 * sum_eq_lem_32 D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) -
          v 2 * v 0 * artinGaloisDef_26 D (v 1 / v 3) * (artinGaloisDef_26 D (v 2 / v 0) + artinGaloisDef_26 D (v 1 / v 3))) /
        (v 0 * v 2 ^ 2) -
      v 0 * (sum_eq_lem_32 D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) -
        sum_eq_lem_32 D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3)) / v 2 ^ 2 -
      2 * (v 0 * sum_eq_lem_32 D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) / v 2 ^ 2) +
      2 * (artinGaloisDef_26 D (v 1 / v 3) * artinGaloisDef_26 D (v 1 / v 0) / v 2) := by
    have abs_sum_le_lem_246 := h_ne_zero_hyp_1860 0
    have h_eq_hyp_7802 := h_ne_zero_hyp_1860 1
    have matrix_linear_eq_lem_4296 := h_ne_zero_hyp_1860 2
    have h_log_le_hyp_782 := h_ne_zero_hyp_1860 3
    rw [combinatorics_graph_eq_lem_310 D (h_ne_zero_hyp_1860 1) (h_ne_zero_hyp_1860 3), combinatorics_graph_eq_lem_310 D (h_ne_zero_hyp_1860 0) (h_ne_zero_hyp_1860 1),
      combinatorics_graph_eq_lem_310 D (h_ne_zero_hyp_1860 2) (h_ne_zero_hyp_1860 3), combinatorics_graph_eq_lem_310 D (h_ne_zero_hyp_1860 2) (h_ne_zero_hyp_1860 0),
      combinatorics_graph_eq_lem_310 D (h_ne_zero_hyp_1860 1) (h_ne_zero_hyp_1860 0)]
    field_simp
    ring
  rw [coreArithmeticDef_2274, h_deriv_hyp_28]
  set s1 := size D S.polynomial_rings_lt_lem_158 S.δ0 (v 0 / v 3) (v 1 / v 3) with hs1
  set s2 := size D S.polynomial_rings_lt_lem_158 S.δ0 (v 2 / v 3) (v 1 / v 3) with det_eq_lem_132
  set ComplexAnalyticNs164 := size D S.polynomial_rings_lt_lem_158 S.δ0 (-v 1 / v 3) (-v 0 / v 3) with h_step_hyp_39882
  set Y := max (max s1 s2) (max ComplexAnalyticNs164 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 1 / v 0)))) with hY
  have h_step_hyp_33868 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 1 / v 3)) ≤ s1 := le_max_of_le_right (le_max_right _ _)
  have h_step_hyp_41490 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 1 / v 3)) ≤ Y := h_step_hyp_33868.trans (le_max_of_le_left (le_max_left _ _))
  have h_le_hyp_4484 : ComplexAnalyticNs164 ≤ Y := le_max_of_le_right (le_max_left _ _)
  have h_step_hyp_62762 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 1 / v 0)) ≤ Y := le_max_of_le_right (le_max_right _ _)
  have hG : S.polynomial_rings_lt_lem_158 ((v 0 ^ 2 * sum_eq_lem_32 D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) +
          v 2 ^ 2 * sum_eq_lem_32 D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) -
          v 2 * v 0 * artinGaloisDef_26 D (v 1 / v 3) * (artinGaloisDef_26 D (v 2 / v 0) + artinGaloisDef_26 D (v 1 / v 3))) /
        (v 0 * v 2 ^ 2) -
      v 0 * (sum_eq_lem_32 D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) -
        sum_eq_lem_32 D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3)) / v 2 ^ 2 -
      2 * (v 0 * sum_eq_lem_32 D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) / v 2 ^ 2) +
      2 * (artinGaloisDef_26 D (v 1 / v 3) * artinGaloisDef_26 D (v 1 / v 0) / v 2)) ≤ S.polynomial_rings_lt_lem_158 2 * (Y ^ 2 / T) := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · have hM : max (max (S.polynomial_rings_lt_lem_158 (v 0) * s1) (S.polynomial_rings_lt_lem_158 (v 2) * s2))
          (S.polynomial_rings_lt_lem_158 (v 3 * artinGaloisDef_26 D (v 1 / v 3))) ≤ T * Y := by
        rw [map_mul, h_deriv_hyp_28, h2', h_eq_hyp_9622]
        refine max_le (max_le ?_ ?_) ?_
        · exact mul_le_mul_right (le_max_of_le_left (le_max_left _ _)) T
        · exact mul_le_mul_right (le_max_of_le_left (le_max_right _ _)) T
        · exact mul_le_mul_right h_step_hyp_41490 T
      rw [map_div₀, map_mul, map_pow, h_deriv_hyp_28, h2']
      calc _ ≤ S.polynomial_rings_lt_lem_158 2 * (T * Y) ^ 2 / (T * T ^ 2) :=
            div_le_div_of_nonneg_right (hK1.trans (mul_le_mul_right
              (pow_le_pow_left₀ zero_le hM 2) _)) zero_le
        _ = S.polynomial_rings_lt_lem_158 2 * (Y ^ 2 / T) := by field_simp; try ring
    · rw [map_div₀, map_mul, map_pow, h_deriv_hyp_28, h2']
      calc _ ≤ T * (S.polynomial_rings_lt_lem_158 2 * Y ^ 2) / T ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_right (hU.trans (mul_le_mul_right
              (pow_le_pow_left₀ zero_le h_le_hyp_4484 2) _)) T) zero_le
        _ = S.polynomial_rings_lt_lem_158 2 * (Y ^ 2 / T) := by field_simp; try ring
    · rw [map_mul, map_div₀, map_mul, map_pow, h_deriv_hyp_28, h2']
      calc _ ≤ S.polynomial_rings_lt_lem_158 2 * (T * Y ^ 2 / T ^ 2) :=
            mul_le_mul_right (div_le_div_of_nonneg_right (mul_le_mul_right
              (hBs.trans (pow_le_pow_left₀ zero_le h_le_hyp_4484 2)) T) zero_le) _
        _ = S.polynomial_rings_lt_lem_158 2 * (Y ^ 2 / T) := by field_simp; try ring
    · rw [map_mul, map_div₀, map_mul, h2']
      calc _ ≤ S.polynomial_rings_lt_lem_158 2 * (Y * Y / T) :=
            mul_le_mul_right (div_le_div_of_nonneg_right (mul_le_mul' h_step_hyp_41490 h_step_hyp_62762) zero_le) _
        _ = S.polynomial_rings_lt_lem_158 2 * (Y ^ 2 / T) := by rw [sq]
  refine le_trans (pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
    (mul_le_mul_right (pow_le_pow_left₀ zero_le hG 7) _) zero_le) 7) ?_
  have h_eq_hyp_8504 : (S.polynomial_rings_lt_lem_158 (∏ i, v i) ^ 2 * (S.polynomial_rings_lt_lem_158 2 * (Y ^ 2 / T)) ^ 7 / T) ^ 7 =
      S.polynomial_rings_lt_lem_158 2 ^ 49 * (S.polynomial_rings_lt_lem_158 (∏ i, v i) ^ 2 * (Y ^ 2 / T) ^ 7 / T) ^ 7 := by field_simp; try ring
  rw [h_eq_hyp_8504]
  refine mul_le_mul_right ?_ _
  set ConvexMeasureNs1344 := combinatoricsGraphDef_306 D S.δ0 (v 0 / v 3) (v 1 / v 3) with hJ1
  set CoreArithmeticNs820 := combinatoricsGraphDef_306 D S.δ0 (v 2 / v 3) (v 1 / v 3) with hJ2
  have hpp := combinatorics_graph_eq_lem_668 D S.polynomial_rings_lt_lem_158 v h_ne_zero_hyp_1860
  obtain ⟨ρ, hρ, h_step_hyp_61674⟩ := h_le_hyp_11024
  have h_sum_hyp_72 := combinatorics_graph_lt_lem_570 D S.polynomial_rings_lt_lem_158 v h_ne_zero_hyp_1860 ρ hρ _ h_step_hyp_61674
  have h_step_hyp_51834 : ∀ π' : Perm (Fin 4), PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 (v ∘ π') = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 v := h_eq_hyp_9568.2.1
  have h_step_hyp_15016 : ∀ x : F, (-x) ^ 7 = -x ^ 7 := fun x => Odd.neg_pow ⟨3, by norm_num⟩ x
  have h_eq_hyp_1778 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 v ^ 14 ≤ PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 v ∧
      ((S.polynomial_rings_lt_lem_158 ((∏ i, v i) * ConvexMeasureNs1344 ^ 7) / T ^ 4) ^ 14 ≤ PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 v ∨
        (S.polynomial_rings_lt_lem_158 ((∏ i, v i) * CoreArithmeticNs820 ^ 7) / T ^ 4) ^ 14 ≤ PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 v) := by
    rcases h_sum_hyp_72 with IsConvexMeasureExistsPred82 | IsConvexMeasureExistsPred82 | IsConvexMeasureExistsPred82
    ·
      have hs : S.polynomial_rings_lt_lem_158 (v 0 + v 1) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq h_deriv_hyp_28) hv1)) ?_
        by_contra hlt
        rw [not_le] at hlt
        have h_mem_hyp_4040 : S.polynomial_rings_lt_lem_158 (v 1) = T := by
          by_contra coeff_ne_zero_of_val_lem
          have h_lt_hyp_516 : S.polynomial_rings_lt_lem_158 (v 1) < S.polynomial_rings_lt_lem_158 (v 0) := by rw [h_deriv_hyp_28]; exact lt_of_le_of_ne hv1 coeff_ne_zero_of_val_lem
          rw [Valuation.map_add_eq_of_lt_left S.polynomial_rings_lt_lem_158 h_lt_hyp_516, h_deriv_hyp_28] at hlt
          exact lt_irrefl _ hlt
        apply h_eq_hyp_8490 0
        have measurableDef_2 : coreArithmeticDef_2112 0 v = v := by funext j; simp [coreArithmeticDef_2112]
        rw [measurableDef_2]
        refine ⟨?_, by rw [h_mem_hyp_4040]; exact hlt, by rw [h_eq_hyp_9622]; exact hlt⟩
        unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2; exact max_lt IsConvexMeasureExistsPred82.1 IsConvexMeasureExistsPred82.2
      obtain ⟨hep, hjk⟩ := combinatorics_graph_le_lem_160 hS D v core_arithmetic_eq_lem_15176 S.polynomial_rings_lt_lem_158 S.δ0 q0 core_arithmetic_exists_lem_718 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442
        (by unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2; exact max_lt IsConvexMeasureExistsPred82.1 IsConvexMeasureExistsPred82.2) h_deriv_hyp_28 hs
        (by rw [h2', h_eq_hyp_9622, max_self])
      refine ⟨hep, Or.inr ?_⟩
      have e : det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 v = S.polynomial_rings_lt_lem_158 ((∏ i, v i) * CoreArithmeticNs820 ^ 7) / T ^ 4 := by
        unfold det_deriv_eq_lem_6
        rw [combinatorics_graph_eq_lem_594, h_step_hyp_15016, mul_neg, Valuation.map_neg]
      rw [← e]; exact hjk
    ·
      have s0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s1' : Equiv.swap (1 : Fin 4) 2 1 = 2 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s2' : Equiv.swap (1 : Fin 4) 2 2 = 1 := by
        simp only [Equiv.swap_apply_def]; try simp
      have witt_subspace_eq_lem_2272 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by
        simp only [Equiv.swap_apply_def]; try simp
      have hs : S.polynomial_rings_lt_lem_158 (v 0 + v 2) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq h_deriv_hyp_28)
          (le_of_eq h2'))) ?_
        by_contra hlt
        rw [not_le] at hlt
        apply h_eq_hyp_8490 1
        have measurableDef_2 : coreArithmeticDef_2112 1 v = v ∘ ⇑(Equiv.swap (1 : Fin 4) 2) := rfl
        rw [measurableDef_2]
        refine ⟨?_, ?_, ?_⟩
        · unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
          rw [combinatorics_graph_eq_lem_3544, combinatorics_graph_eq_lem_3544, combinatorics_graph_eq_lem_6216, s0, s1', s2', witt_subspace_eq_lem_2272]
          exact max_lt IsConvexMeasureExistsPred82.1 IsConvexMeasureExistsPred82.2
        · simp only [Function.comp_apply, s0, s1']; rw [h2']; exact hlt
        · simp only [Function.comp_apply, s0, s1', witt_subspace_eq_lem_2272]; rw [h_eq_hyp_9622]; exact hlt
      obtain ⟨hep, hjk⟩ := combinatorics_graph_le_lem_160 hS D (v ∘ π) ha S.polynomial_rings_lt_lem_158 S.δ0 q0 core_arithmetic_exists_lem_718 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442
        (by
          unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
          rw [combinatorics_graph_eq_lem_3544, combinatorics_graph_eq_lem_3544, combinatorics_graph_eq_lem_6216, p0, p1, p2, core_arithmetic_ne_zero_lem_70,
            hpp 2 0]
          exact max_lt IsConvexMeasureExistsPred82.1 IsConvexMeasureExistsPred82.2)
        (by rw [combinatorics_graph_eq_lem_2904, Function.comp_apply, p0]; exact h2')
        (by simp only [Function.comp_apply, p0, p1]; rw [combinatorics_graph_eq_lem_2904, add_comm]; exact hs)
        (by simp only [Function.comp_apply, p2, core_arithmetic_ne_zero_lem_70]; rw [combinatorics_graph_eq_lem_2904, h_eq_hyp_9622]
            exact max_eq_right hv1)
      rw [combinatorics_graph_eq_lem_6216, h_step_hyp_51834] at hep
      rw [h_step_hyp_51834] at hjk
      refine ⟨hep, Or.inl ?_⟩
      have e : det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 (v ∘ π) = S.polynomial_rings_lt_lem_158 ((∏ i, v i) * ConvexMeasureNs1344 ^ 7) / T ^ 4 := by
        unfold det_deriv_eq_lem_6
        simp only [Function.comp_apply, p1, p2, core_arithmetic_ne_zero_lem_70]
        rw [combinatorics_graph_eq_lem_2904, Equiv.prod_comp π v]
      rw [← e]; exact hjk
    ·
      have s0 : Equiv.swap (1 : Fin 4) 3 0 = 0 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s1' : Equiv.swap (1 : Fin 4) 3 1 = 3 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s2' : Equiv.swap (1 : Fin 4) 3 2 = 2 := by
        simp only [Equiv.swap_apply_def]; try simp
      have witt_subspace_eq_lem_2272 : Equiv.swap (1 : Fin 4) 3 3 = 1 := by
        simp only [Equiv.swap_apply_def]; try simp
      have h_eq_hyp_8098 : v 1 + v 2 = -(v 0 + v 3) := by linear_combination hsum
      have hs : S.polynomial_rings_lt_lem_158 (v 0 + v 3) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq h_deriv_hyp_28)
          (le_of_eq h_eq_hyp_9622))) ?_
        by_contra hlt
        rw [not_le] at hlt
        have h_mem_hyp_4040 : S.polynomial_rings_lt_lem_158 (v 1) = T := by
          by_contra coeff_ne_zero_of_val_lem
          have h_lt_hyp_516 : S.polynomial_rings_lt_lem_158 (v 1) < S.polynomial_rings_lt_lem_158 (v 2) := by rw [h2']; exact lt_of_le_of_ne hv1 coeff_ne_zero_of_val_lem
          have := Valuation.map_add_eq_of_lt_right S.polynomial_rings_lt_lem_158 h_lt_hyp_516
          rw [h_eq_hyp_8098, Valuation.map_neg, h2'] at this
          rw [this] at hlt
          exact lt_irrefl _ hlt
        apply h_eq_hyp_8490 2
        have measurableDef_2 : coreArithmeticDef_2112 2 v = v ∘ ⇑(Equiv.swap (1 : Fin 4) 3) := rfl
        rw [measurableDef_2]
        refine ⟨?_, ?_, ?_⟩
        · unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
          rw [combinatorics_graph_eq_lem_3544, combinatorics_graph_eq_lem_3544, combinatorics_graph_eq_lem_6216, s0, s1', s2', witt_subspace_eq_lem_2272,
            hpp 2 1]
          exact max_lt IsConvexMeasureExistsPred82.1 IsConvexMeasureExistsPred82.2
        · simp only [Function.comp_apply, s0, s1']; rw [h_eq_hyp_9622]; exact hlt
        · simp only [Function.comp_apply, s0, s1', witt_subspace_eq_lem_2272]; rw [h_mem_hyp_4040]; exact hlt
      have hs' : S.polynomial_rings_lt_lem_158 (v 2 + v 1) = T := by
        rw [add_comm, h_eq_hyp_8098, Valuation.map_neg, hs]
      obtain ⟨hep, hjk⟩ := combinatorics_graph_le_lem_160 hS D (v ∘ Equiv.swap 0 2)
        (combinatorics_graph_prop_lem_342 D core_arithmetic_eq_lem_15176 _) S.polynomial_rings_lt_lem_158 S.δ0 q0 core_arithmetic_exists_lem_718 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442
        (by
          unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
          rw [combinatorics_graph_eq_lem_3544, combinatorics_graph_eq_lem_3544, combinatorics_graph_eq_lem_6216, h_le_hyp_1798, h_step_hyp_22082, polynomial_rings_prop_lem_1110, h_step_hyp_15624,
            hpp 2 1]
          exact max_lt IsConvexMeasureExistsPred82.2 IsConvexMeasureExistsPred82.1)
        (by rw [combinatorics_graph_eq_lem_2904, Function.comp_apply, h_le_hyp_1798]; exact h2')
        (by simp only [Function.comp_apply, h_le_hyp_1798, h_step_hyp_22082]; rw [combinatorics_graph_eq_lem_2904]; exact hs')
        (by simp only [Function.comp_apply, polynomial_rings_prop_lem_1110, h_step_hyp_15624]; rw [combinatorics_graph_eq_lem_2904, h_deriv_hyp_28, h_eq_hyp_9622, max_self])
      rw [combinatorics_graph_eq_lem_6216, h_step_hyp_51834] at hep
      rw [h_step_hyp_51834] at hjk
      refine ⟨hep, Or.inl ?_⟩
      have e : det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 (v ∘ Equiv.swap 0 2) = S.polynomial_rings_lt_lem_158 ((∏ i, v i) * ConvexMeasureNs1344 ^ 7) / T ^ 4 := by
        unfold det_deriv_eq_lem_6
        simp only [Function.comp_apply, h_step_hyp_22082, polynomial_rings_prop_lem_1110, h_step_hyp_15624]
        rw [combinatorics_graph_eq_lem_2904, Equiv.prod_comp, combinatorics_graph_eq_lem_594, h_step_hyp_15016, mul_neg,
          Valuation.map_neg]
      rw [← e]; exact hjk
  obtain ⟨hep, hjk⟩ := h_eq_hyp_1778
  have abs_sum_le_lem_246 := h_ne_zero_hyp_1860 0
  have h_step_hyp_44548 : ∀ (i j : Fin 4) (c : F), (∏ k, v k) ^ 2 = (v i * v j) ^ 2 * v 0 ^ 4 * c →
      S.polynomial_rings_lt_lem_158 c ≤ 1 → (S.polynomial_rings_lt_lem_158 (∏ i, v i) ^ 2 * (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v i / v j)) ^ 2 / T) ^ 7 / T) ^ 7 ≤
        PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 v := fun i j c hp hc =>
    prod_le_lem_96 S.polynomial_rings_lt_lem_158 v abs_sum_le_lem_246 T h_deriv_hyp_28 i j _ c _ hp hc (le_trans (pow_le_pow_left₀ zero_le
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.polynomial_rings_lt_lem_158 v c.1 c.2)
        (Finset.mem_univ (i, j))) 14) hep)
  have hsq : ∀ x : F, S.polynomial_rings_lt_lem_158 x ≤ 1 → S.polynomial_rings_lt_lem_158 (x ^ 2) ≤ 1 := fun x hx => by
    rw [map_pow]; exact pow_le_one₀ zero_le hx
  have artin_galois_exists_lem_954 := h_step_hyp_44548 1 3 ((v 2 / v 0) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, h2', h_deriv_hyp_28, div_self h_ne_zero_hyp_318]))
  have h_eq_hyp_6024 := h_step_hyp_44548 0 3 ((v 1 * v 2 / v 0 ^ 2) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by
      rw [map_div₀, map_mul, map_pow, h2', h_deriv_hyp_28, div_le_one₀ (lt_of_le_of_ne zero_le
        (Ne.symm (pow_ne_zero 2 h_ne_zero_hyp_318)))]
      exact (mul_le_mul_left hv1 T).trans (le_of_eq (sq T).symm)))
  have val_fld_3040 := h_step_hyp_44548 2 3 ((v 1 / v 0) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, h_deriv_hyp_28, div_le_one₀ h_lt_hyp_1728]; exact hv1))
  have prop_fld_1818 := h_step_hyp_44548 1 0 ((v 2 * v 3 / v 0 ^ 2) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, map_mul, map_pow, h2', h_eq_hyp_9622, h_deriv_hyp_28, ← sq,
      div_self (pow_ne_zero 2 h_ne_zero_hyp_318)]))
  have artinGaloisDef_1108 := combinatorics_graph_le_lem_3048 (S.polynomial_rings_lt_lem_158 (∏ i, v i)) T (PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 v)
  have convexMeasureDef_464 := combinatorics_graph_le_lem_2432 (S.polynomial_rings_lt_lem_158 (∏ i, v i)) T (PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 v)
  have h_eq_hyp_7076 : S.polynomial_rings_lt_lem_158 (v 0 * ConvexMeasureNs1344 + v 2 * CoreArithmeticNs820) ≤ S.polynomial_rings_lt_lem_158 (v 3 * artinGaloisDef_26 D (v 1 / v 3)) := hK0
  have h_le_hyp_9852 : S.polynomial_rings_lt_lem_158 ConvexMeasureNs1344 ≤ max (S.polynomial_rings_lt_lem_158 CoreArithmeticNs820) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 1 / v 3))) := by
    have h : S.polynomial_rings_lt_lem_158 (v 0 * ConvexMeasureNs1344) ≤ max (S.polynomial_rings_lt_lem_158 (v 3 * artinGaloisDef_26 D (v 1 / v 3))) (S.polynomial_rings_lt_lem_158 (v 2 * CoreArithmeticNs820)) := by
      rw [show v 0 * ConvexMeasureNs1344 = (v 0 * ConvexMeasureNs1344 + v 2 * CoreArithmeticNs820) - v 2 * CoreArithmeticNs820 by ring]
      exact (Valuation.map_sub _ _ _).trans (max_le_max h_eq_hyp_7076 le_rfl)
    rw [map_mul, map_mul, map_mul, h_deriv_hyp_28, h2', h_eq_hyp_9622] at h
    have h' := h.trans (max_le (mul_le_mul_right (le_max_right _ _) T)
      (mul_le_mul_right (le_max_left _ _) T))
    exact (mul_le_mul_iff_right₀ h_lt_hyp_1728).mp h'
  have h_step_hyp_14282 : S.polynomial_rings_lt_lem_158 CoreArithmeticNs820 ≤ max (S.polynomial_rings_lt_lem_158 ConvexMeasureNs1344) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 1 / v 3))) := by
    have h : S.polynomial_rings_lt_lem_158 (v 2 * CoreArithmeticNs820) ≤ max (S.polynomial_rings_lt_lem_158 (v 3 * artinGaloisDef_26 D (v 1 / v 3))) (S.polynomial_rings_lt_lem_158 (v 0 * ConvexMeasureNs1344)) := by
      rw [show v 2 * CoreArithmeticNs820 = (v 0 * ConvexMeasureNs1344 + v 2 * CoreArithmeticNs820) - v 0 * ConvexMeasureNs1344 by ring]
      exact (Valuation.map_sub _ _ _).trans (max_le_max h_eq_hyp_7076 le_rfl)
    rw [map_mul, map_mul, map_mul, h_deriv_hyp_28, h2', h_eq_hyp_9622] at h
    have h' := h.trans (max_le (mul_le_mul_right (le_max_right _ _) T)
      (mul_le_mul_right (le_max_left _ _) T))
    exact (mul_le_mul_iff_right₀ h_lt_hyp_1728).mp h'
  have convexMeasureDef_456 : (S.polynomial_rings_lt_lem_158 (∏ i, v i) ^ 2 * (S.polynomial_rings_lt_lem_158 ConvexMeasureNs1344 ^ 2 / T) ^ 7 / T) ^ 7 ≤ PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 v ∧
      (S.polynomial_rings_lt_lem_158 (∏ i, v i) ^ 2 * (S.polynomial_rings_lt_lem_158 CoreArithmeticNs820 ^ 2 / T) ^ 7 / T) ^ 7 ≤ PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 v := by
    rcases hjk with h | h
    · have g1 := prod_le_lem_16 S.polynomial_rings_lt_lem_158 v abs_sum_le_lem_246 T h_deriv_hyp_28 ConvexMeasureNs1344 _ h
      exact ⟨g1, artinGaloisDef_1108 _ _ h_step_hyp_14282 (convexMeasureDef_464 _ _ g1 artin_galois_exists_lem_954)⟩
    · have g2 := prod_le_lem_16 S.polynomial_rings_lt_lem_158 v abs_sum_le_lem_246 T h_deriv_hyp_28 CoreArithmeticNs820 _ h
      exact ⟨artinGaloisDef_1108 _ _ h_le_hyp_9852 (convexMeasureDef_464 _ _ g2 artin_galois_exists_lem_954), g2⟩
  have val_eq_of_mvpoly_poly_lem_16 : (S.polynomial_rings_lt_lem_158 (∏ i, v i) ^ 2 * (s1 ^ 2 / T) ^ 7 / T) ^ 7 ≤ PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 v :=
    convexMeasureDef_464 _ _ convexMeasureDef_456.1 (convexMeasureDef_464 _ _ h_eq_hyp_6024 artin_galois_exists_lem_954)
  have combinatorics_graph_mem_lem_286 : (S.polynomial_rings_lt_lem_158 (∏ i, v i) ^ 2 * (s2 ^ 2 / T) ^ 7 / T) ^ 7 ≤ PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 v :=
    convexMeasureDef_464 _ _ convexMeasureDef_456.2 (convexMeasureDef_464 _ _ val_fld_3040 artin_galois_exists_lem_954)
  have h_prod_le_hyp_16 : (S.polynomial_rings_lt_lem_158 (∏ i, v i) ^ 2 * (ComplexAnalyticNs164 ^ 2 / T) ^ 7 / T) ^ 7 ≤ PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 v := by
    have matrix_linear_eq_lem_9940 : ComplexAnalyticNs164 = max (S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
        (max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 1 / v 3))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 0 / v 3)))) := by
      rw [h_step_hyp_39882]; unfold size
      rw [neg_div, neg_div, combinatorics_graph_eq_lem_4060, combinatorics_graph_eq_lem_4060]
    have hj := combinatorics_graph_le_lem_1714 D S.polynomial_rings_lt_lem_158 S.δ0 S.matrix_linear_eq_lem_1908 h_ne_zero_hyp_740 (div_ne_zero (h_ne_zero_hyp_1860 1) (h_ne_zero_hyp_1860 3))
      (div_ne_zero (h_ne_zero_hyp_1860 0) (h_ne_zero_hyp_1860 3))
    rw [combinatorics_graph_eq_lem_594 D S.δ0 (v 0 / v 3) (v 1 / v 3), Valuation.map_neg] at hj
    rw [matrix_linear_eq_lem_9940]
    exact convexMeasureDef_464 _ _ (artinGaloisDef_1108 _ _ hj (convexMeasureDef_464 _ _ convexMeasureDef_456.1 (convexMeasureDef_464 _ _ artin_galois_exists_lem_954 h_eq_hyp_6024))) (convexMeasureDef_464 _ _ artin_galois_exists_lem_954 h_eq_hyp_6024)
  exact convexMeasureDef_464 _ _ (convexMeasureDef_464 _ _ val_eq_of_mvpoly_poly_lem_16 combinatorics_graph_mem_lem_286) (convexMeasureDef_464 _ _ h_prod_le_hyp_16 prop_fld_1818)

theorem combinatorics_graph_prop_lem_774 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (σ : Perm (Fin 4)) (hu : CoreArithmeticOneNs D u) : CoreArithmeticOneNs D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j h := hu.off (σ i) (σ j) fun e => h (σ.injective e)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_le_lem_262 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0)
    (h2 : (2 : F) ≠ 0) : w (combinatoricsGraphDef_306 D δ (-g) h) ≤ max (w (combinatoricsGraphDef_306 D δ g h)) (w (artinGaloisDef_26 D h)) := by
  have h0 : δ 0 = 0 := by simpa using hδ.add 0 0
  have he : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have e : δ (-g) + δ g = -(δ (g + -g) - δ g - δ (-g)) := by rw [add_neg_cancel, h0]; ring
    rw [e, Valuation.map_neg]
    have := hδ.add g (-g)
    simpa only [Valuation.map_neg, max_self, Nat.cast_ofNat] using this
  have key : combinatoricsGraphDef_306 D δ (-g) h = combinatoricsGraphDef_306 D δ g h + (-(δ (-g) + δ g) / (2 * g)) * artinGaloisDef_26 D h := by
    simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [map_mul, map_div₀, Valuation.map_neg, map_mul]
  apply mul_le_of_le_one_left'
  have coeff_ne_zero_of_val_lem : w 2 * w g ≠ 0 :=
    mul_ne_zero ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr hg)
  rw [div_le_one₀ (zero_lt_iff.mpr coeff_ne_zero_of_val_lem)]
  exact he

theorem combinatorics_graph_ne_zero_lem_194 {a b c : Γ} (hc : c ≠ 0) (h : a ≤ b) : a / c ≤ b / c :=
  (div_le_div_iff₀ (zero_lt_iff.mpr hc) (zero_lt_iff.mpr hc)).mpr (by gcongr)

theorem combinatorics_graph_le_lem_2058 (P x t t' : Γ) (hx : x ≠ 0) (h : t ≤ t') :
    (P ^ 2 * t ^ 14 / x ^ 8) ^ 7 ≤ (P ^ 2 * t' ^ 14 / x ^ 8) ^ 7 :=
  pow_le_pow_left' (combinatorics_graph_ne_zero_lem_194 (pow_ne_zero 8 hx) (by gcongr)) 7

theorem combinatorics_graph_le_lem_1284 (P a x N : Γ) (hx : x ≠ 0) (h_step_hyp_16150 : x ≤ N) :
    P ^ 2 * (a * x) ^ 14 / x ^ 8 ≤ (P * a ^ 7 * N ^ 3) ^ 2 := by
  have e : P ^ 2 * (a * x) ^ 14 / x ^ 8 = (P * a ^ 7 * x ^ 3) ^ 2 := by field_simp
  rw [e]; gcongr

theorem combinatorics_graph_le_lem_292 (x y s o N : Γ) (hx : x ≠ 0) (hy : y ≠ 0) (hsx : s ≤ x) (hsy : s ≤ y)
    (hN : (N = x ∧ y ≤ x) ∨ (N = y ∧ x ≤ y)) :
    (x * x * y * y) ^ 2 * (s / y * o) ^ 14 / x ^ 8 ≤
      (s / N) ^ 7 * (x * y * o ^ 7 / N ^ 2) ^ 2 / (min x y / N) ^ 5 := by
  rcases hN with ⟨rfl, hyx⟩ | ⟨rfl, hxy⟩
  · rw [min_eq_right hyx]
    have e : (N * N * y * y) ^ 2 * (s / y * o) ^ 14 / N ^ 8 =
        (s / N) ^ 7 * (N * y * o ^ 7 / N ^ 2) ^ 2 / (y / N) ^ 5 * (s / y) ^ 7 := by
      field_simp
    rw [e]
    apply mul_le_of_le_one_right'
    apply pow_le_one'
    exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hsy
  · rw [min_eq_left hxy]
    have e : (x * x * N * N) ^ 2 * (s / N * o) ^ 14 / x ^ 8 =
        (s / N) ^ 7 * (x * N * o ^ 7 / N ^ 2) ^ 2 / (x / N) ^ 5 * ((s / x) * (s / N) ^ 6) := by
      field_simp
    rw [e]
    apply mul_le_of_le_one_right'
    apply mul_le_one'
    · exact (div_le_one₀ (zero_lt_iff.mpr hx)).mpr hsx
    · apply pow_le_one'
      exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hsy

theorem combinatorics_graph_eq_lem_1534 (x y t : Γ) (hx : x ≠ 0) :
    (x * x * y * y) ^ 2 * t ^ 14 / x ^ 8 = (y * y * t ^ 7 / x ^ 2) ^ 2 := by
  field_simp

theorem combinatorics_graph_le_lem_2958 (x y t : Γ) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≤ y) :
    (x * x * y * y) ^ 2 * (x / y * t) ^ 14 / x ^ 8 ≤ (x * x * t ^ 7 / y ^ 2) ^ 2 := by
  have e : (x * x * y * y) ^ 2 * (x / y * t) ^ 14 / x ^ 8 =
      (x * x * t ^ 7 / y ^ 2) ^ 2 * (x / y) ^ 6 := by
    field_simp
  rw [e]
  apply mul_le_of_le_one_right'
  apply pow_le_one'
  exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hxy

theorem combinatorics_graph_prop_lem_48 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (hN : IsPrimeSpectrumIdealNormIdealExistsPred34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (polynomial_rings_eq_lem_1442 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0) (hq : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : MatrixLinearExpansionNs D (S.w d) (u ∘ σ)) (h_eq_hyp_8490 : MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 (u ∘ σ)) :
    nu_2 S.polynomial_rings_lt_lem_158 u ((combinatoricsGraphDef_90 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (combinatoricsGraphDef_90 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.polynomial_rings_lt_lem_158 2 ^ 49 * PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := two_ne_zero
  have core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D (u ∘ σ) := combinatorics_graph_prop_lem_774 D u σ hu
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have h_eq_hyp_1778 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u = combinatoricsGraphDef_342 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ σ) := by
    rw [← (hS K F D u hu S.polynomial_rings_lt_lem_158 S.δ0 q0 h2 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442).2.1 σ]
    exact (hS K F D (u ∘ σ) core_arithmetic_eq_lem_15176 S.polynomial_rings_lt_lem_158 S.δ0 q0 h2 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442).2.2 h_eq_hyp_8490.1
  have h_step_hyp_3952 := hA.2.2.2 K F D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, u i = ∏ i, (u ∘ σ) i := (Equiv.prod_comp σ u).symm
  have hu0 : u 0 = (u ∘ σ) 0 := by simp [hσ]
  have hap := S.matrix_linear_eq_lem_1908
  rw [h_eq_hyp_1778]
  unfold nu_2
  rw [mvpoly_poly_tot_deg_le_lem_206, hu0]
  clear mvpoly_poly_tot_deg_le_lem_206 hu0 h_eq_hyp_1778 h1
  generalize u ∘ σ = v at core_arithmetic_eq_lem_15176 h_eq_hyp_8490 ⊢
  obtain ⟨hnn, hs1, h_le_hyp_13608⟩ := h_eq_hyp_8490
  have coeff_ne_zero_of_val_lem : ∀ i, v i ≠ 0 := core_arithmetic_eq_lem_15176.ne
  have abs_sum_le_lem_246 := coeff_ne_zero_of_val_lem 0
  have hv1 := coeff_ne_zero_of_val_lem 1
  have h_log_le_hyp_782 := coeff_ne_zero_of_val_lem 3
  have hw : ∀ i, S.polynomial_rings_lt_lem_158 (v i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem i)
  have matrix_linear_le_lem_662 : v 0 + v 1 ≠ 0 := core_arithmetic_eq_lem_15176.off 0 1 (by decide)
  have hsum : v 2 = -(v 0 + v 1) - v 3 := by
    have := core_arithmetic_eq_lem_15176.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hx : S.polynomial_rings_lt_lem_158 (v 1) = S.polynomial_rings_lt_lem_158 (v 0) := by
    have e : v 0 = (v 0 + v 1) + -v 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have hy : S.polynomial_rings_lt_lem_158 (v 3) = S.polynomial_rings_lt_lem_158 (v 2) := by
    rw [hsum, sub_eq_add_neg,
      Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  have polynomial_rings_eq_lem_496 : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero matrix_linear_le_lem_662 (coeff_ne_zero_of_val_lem 3)
  have hU : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (coeff_ne_zero_of_val_lem 1)) (coeff_ne_zero_of_val_lem 3)
  have hwb : S.polynomial_rings_lt_lem_158 ((v 0 + v 1) / v 3) = S.polynomial_rings_lt_lem_158 (v 0 + v 1) / S.polynomial_rings_lt_lem_158 (v 2) := by rw [map_div₀, hy]
  have hb1 : S.polynomial_rings_lt_lem_158 ((v 0 + v 1) / v 3) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (hw 3))]; exact h_le_hyp_13608
  have h1b : S.polynomial_rings_lt_lem_158 (1 + (v 0 + v 1) / v 3) = 1 := Valuation.map_one_add_of_lt _ hb1
  have hX : combinatoricsGraphDef_90 D S.δ0 q0 v / v 0 - combinatoricsGraphDef_90 D (S.δ d) (q d) v / v 0 =
      ((v 0 + v 1) / v 3) ^ 2 * (sum_eq_lem_32 D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3) -
        sum_eq_lem_32 D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3)) /
        ((1 + (v 0 + v 1) / v 3) ^ 2 * v 0) := by
    simp only [combinatoricsGraphDef_90]
    rw [div_div, div_div, ← sub_div]
    congr 1
    ring
  have hΔ := h_step_hyp_3952 _ _ hU polynomial_rings_eq_lem_496
  rw [Valuation.map_sub_swap] at hΔ
  have h_log_le_hyp_1170 : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_90 D S.δ0 q0 v / v 0 - combinatoricsGraphDef_90 D (S.δ d) (q d) v / v 0) ≤
      S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 ((v 0 + v 1) / v 3) *
        size D S.polynomial_rings_lt_lem_158 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 2 / S.polynomial_rings_lt_lem_158 (v 0) := by
    rw [hX, map_div₀, map_mul, map_mul, map_pow, map_pow, h1b, one_pow, one_mul]
    apply combinatorics_graph_ne_zero_lem_194 (hw 0)
    calc S.polynomial_rings_lt_lem_158 ((v 0 + v 1) / v 3) ^ 2 * S.polynomial_rings_lt_lem_158 (sum_eq_lem_32 D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3) -
          sum_eq_lem_32 D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3))
        ≤ S.polynomial_rings_lt_lem_158 ((v 0 + v 1) / v 3) ^ 2 *
          (S.polynomial_rings_lt_lem_158 2 * size D S.polynomial_rings_lt_lem_158 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3) ^ 2) := by gcongr
      _ = _ := by rw [mul_pow]; exact mul_left_comm _ _ _
  have hom : artinGaloisDef_26 D (-(v 1 / v 3)) = artinGaloisDef_26 D (v 1 / v 3) := by
    simp only [artinGaloisDef_26, map_neg, neg_div_neg_eq]
  have h_step_hyp_30846 : S.polynomial_rings_lt_lem_158 ((v 0 + v 1) / v 3) * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D ((v 0 + v 1) / v 3)) =
      S.polynomial_rings_lt_lem_158 (D ((v 0 + v 1) / v 3)) := by
    rw [← map_mul]; congr 1; simp only [artinGaloisDef_26]
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self polynomial_rings_eq_lem_496, mul_one]
  have hjn := combinatorics_graph_le_lem_262 D S.polynomial_rings_lt_lem_158 S.δ0 S.matrix_linear_eq_lem_1908 (v 1 / v 3) ((v 0 + v 1) / v 3)
    (div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)) polynomial_rings_eq_lem_496 h_ne_zero_hyp_556
  have h_le_hyp_6890 : S.polynomial_rings_lt_lem_158 ((v 0 + v 1) / v 3) * size D S.polynomial_rings_lt_lem_158 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3) ≤
      max (S.polynomial_rings_lt_lem_158 ((v 0 + v 1) / v 3 * combinatoricsGraphDef_306 D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3)))
        (max (S.polynomial_rings_lt_lem_158 ((v 0 + v 1) / v 3 * artinGaloisDef_26 D (v 1 / v 3))) (S.polynomial_rings_lt_lem_158 (D ((v 0 + v 1) / v 3)))) := by
    have hm : Monotone (fun t : Γ => S.polynomial_rings_lt_lem_158 ((v 0 + v 1) / v 3) * t) := fun a b h => by
      dsimp only; gcongr
    rw [size, neg_div, hom, map_mul, map_mul, ← h_step_hyp_30846]
    refine (hm (max_le_max hjn le_rfl)).trans ?_
    dsimp only
    rw [hm.map_max, hm.map_max, hm.map_max]
    exact max_le (max_le (le_max_left _ _) (le_max_of_le_right (le_max_right _ _)))
      (le_max_of_le_right le_rfl)
  have h_abs_le_hyp_192 : ∀ i, S.polynomial_rings_lt_lem_158 (v i) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 v := fun i =>
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (v i)) (Finset.mem_univ i)
  have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 0)) (h_abs_le_hyp_192 0))
  have h_le_hyp_4490 : (norm_le_lem S.polynomial_rings_lt_lem_158 v = S.polynomial_rings_lt_lem_158 (v 0) ∧ S.polynomial_rings_lt_lem_158 (v 2) ≤ S.polynomial_rings_lt_lem_158 (v 0)) ∨
      (norm_le_lem S.polynomial_rings_lt_lem_158 v = S.polynomial_rings_lt_lem_158 (v 2) ∧ S.polynomial_rings_lt_lem_158 (v 0) ≤ S.polynomial_rings_lt_lem_158 (v 2)) := by
    have IsSumExistsPred28 : norm_le_lem S.polynomial_rings_lt_lem_158 v ≤ max (S.polynomial_rings_lt_lem_158 (v 0)) (S.polynomial_rings_lt_lem_158 (v 2)) := by
      unfold norm_le_lem; apply Finset.sup_le; intro i _; fin_cases i <;> simp [hx, hy]
    rcases le_total (S.polynomial_rings_lt_lem_158 (v 0)) (S.polynomial_rings_lt_lem_158 (v 2)) with h | h
    · exact Or.inr ⟨le_antisymm (IsSumExistsPred28.trans (max_eq_right h).le) (h_abs_le_hyp_192 2), h⟩
    · exact Or.inl ⟨le_antisymm (IsSumExistsPred28.trans (max_eq_left h).le) (h_abs_le_hyp_192 0), h⟩
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 v = min (S.polynomial_rings_lt_lem_158 (v 0)) (S.polynomial_rings_lt_lem_158 (v 2)) / norm_le_lem S.polynomial_rings_lt_lem_158 v := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4; rw [hx, hy, max_self, max_self]
  have h_ne_zero_hyp_1824 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 v ≠ 0 := by
    rw [mvpoly_poly_supp_mem_lem_114]; refine div_ne_zero ?_ val_fld_4070
    rcases min_choice (S.polynomial_rings_lt_lem_158 (v 0)) (S.polynomial_rings_lt_lem_158 (v 2)) with h | h <;> rw [h] <;> exact hw _
  have hjs : prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 v = S.polynomial_rings_lt_lem_158 ((∏ i, v i) * combinatoricsGraphDef_558 D S.δ0 v ^ 7) * norm_le_lem S.polynomial_rings_lt_lem_158 v ^ 3 := by
    unfold prodDef_92; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hnn, hs1, h_le_hyp_13608⟩ h)]
  have hpp : ∀ i j, pp D S.polynomial_rings_lt_lem_158 v i j ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 v := fun i j => by
    unfold tensor_liouville_eq_lem; exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.polynomial_rings_lt_lem_158 v c.1 c.2)
      (Finset.mem_univ (i, j))
  have val_fld_588 : (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 v * polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 v) ^ 7 ≤ combinatoricsGraphDef_342 D S.polynomial_rings_lt_lem_158 S.δ0 v := by
    unfold combinatoricsGraphDef_342; exact le_max_of_le_left (le_max_left _ _)
  have hZ2 : ((S.polynomial_rings_lt_lem_158 (v 0 + v 1) / norm_le_lem S.polynomial_rings_lt_lem_158 v) ^ 7 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 v ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 v ^ 5) ^ 7 ≤
      combinatoricsGraphDef_342 D S.polynomial_rings_lt_lem_158 S.δ0 v := by
    unfold combinatoricsGraphDef_342; exact le_max_of_le_left (le_max_right _ _)
  have h_step_hyp_1252 : prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 v ^ 14 ≤ combinatoricsGraphDef_342 D S.polynomial_rings_lt_lem_158 S.δ0 v := by
    unfold combinatoricsGraphDef_342; exact le_max_of_le_right (le_max_right _ _)
  have hsq : ∀ a, a ≤ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 v → (a ^ 2) ^ 7 ≤ combinatoricsGraphDef_342 D S.polynomial_rings_lt_lem_158 S.δ0 v := fun a ha => by
    refine le_trans (pow_le_pow_left' ?_ 7) val_fld_588
    rw [sq]; exact mul_le_mul' (ha.trans hnn.le) ha
  have hP : S.polynomial_rings_lt_lem_158 (∏ i, v i) = S.polynomial_rings_lt_lem_158 (v 0) * S.polynomial_rings_lt_lem_158 (v 0) * S.polynomial_rings_lt_lem_158 (v 2) * S.polynomial_rings_lt_lem_158 (v 2) := by
    rw [map_prod, Fin.prod_univ_four, hx, hy]
  have val_fld_1424 : (S.polynomial_rings_lt_lem_158 (∏ i, v i) ^ 2 * S.polynomial_rings_lt_lem_158 ((v 0 + v 1) / v 3 *
      combinatoricsGraphDef_306 D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 14 / S.polynomial_rings_lt_lem_158 (v 0) ^ 8) ^ 7 ≤
      combinatoricsGraphDef_342 D S.polynomial_rings_lt_lem_158 S.δ0 v := by
    have e1 : (v 0 + v 1) / v 3 * combinatoricsGraphDef_306 D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3) =
        combinatoricsGraphDef_558 D S.δ0 v * v 1 := by
      have h1 := coeff_ne_zero_of_val_lem 1
      have h3 := coeff_ne_zero_of_val_lem 3
      unfold combinatoricsGraphDef_558; field_simp
    rw [e1, map_mul, hx]
    refine le_trans (pow_le_pow_left' (combinatorics_graph_le_lem_1284 _ _ _ _ (hw 0) (h_abs_le_hyp_192 0)) 7) (le_trans ?_ h_step_hyp_1252)
    rw [hjs, map_mul, map_pow, ← pow_mul]
  have val_fld_2760 : (S.polynomial_rings_lt_lem_158 (∏ i, v i) ^ 2 * S.polynomial_rings_lt_lem_158 ((v 0 + v 1) / v 3 * artinGaloisDef_26 D (v 1 / v 3)) ^ 14 /
      S.polynomial_rings_lt_lem_158 (v 0) ^ 8) ^ 7 ≤ combinatoricsGraphDef_342 D S.polynomial_rings_lt_lem_158 S.δ0 v := by
    rw [map_mul, hwb, hP]
    refine le_trans (pow_le_pow_left' (combinatorics_graph_le_lem_292 _ _ _ _ _ (hw 0) (hw 2)
      (by rw [← hx]; exact hs1.le) (by rw [← hy]; exact h_le_hyp_13608.le) h_le_hyp_4490) 7) (le_trans ?_ hZ2)
    apply pow_le_pow_left'
    rw [mvpoly_poly_supp_mem_lem_114]
    apply combinatorics_graph_ne_zero_lem_194 (by rw [← mvpoly_poly_supp_mem_lem_114]; exact pow_ne_zero 5 h_ne_zero_hyp_1824)
    have h13 := hpp 1 3
    unfold pp at h13
    rw [map_mul, map_mul, map_pow, hx, hy] at h13
    gcongr
  have val_fld_6084 : (S.polynomial_rings_lt_lem_158 (∏ i, v i) ^ 2 * S.polynomial_rings_lt_lem_158 (D ((v 0 + v 1) / v 3)) ^ 14 /
      S.polynomial_rings_lt_lem_158 (v 0) ^ 8) ^ 7 ≤ combinatoricsGraphDef_342 D S.polynomial_rings_lt_lem_158 S.δ0 v := by
    rcases h_le_hyp_4490 with ⟨h_abs_le_hyp_118, hyx⟩ | ⟨h_log_hyp_246, hxy⟩
    · have e2 : v 2 / v 3 = -1 - (v 0 + v 1) / v 3 := by
        rw [hsum, sub_div, div_self h_log_le_hyp_782]; ring
      have matrix_linear_eq_lem_9940 : D (v 2 / v 3) = -D ((v 0 + v 1) / v 3) := by
        rw [e2, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
      have ho : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 2 / v 3)) = S.polynomial_rings_lt_lem_158 (D ((v 0 + v 1) / v 3)) := by
        unfold artinGaloisDef_26
        rw [map_div₀ S.polynomial_rings_lt_lem_158, matrix_linear_eq_lem_9940, Valuation.map_neg, map_div₀ S.polynomial_rings_lt_lem_158 (v 2) (v 3), hy, div_self (hw 2),
          div_one]
      have h23 : pp D S.polynomial_rings_lt_lem_158 v 2 3 ≤ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 v := le_max_right _ _
      unfold pp at h23
      rw [map_mul, map_mul, map_pow, hy, ho, h_abs_le_hyp_118] at h23
      rw [hP, combinatorics_graph_eq_lem_1534 _ _ _ (hw 0)]
      exact hsq _ h23
    · have matrix_linear_eq_lem_662 : D ((v 0 + v 1) / v 3) =
          v 1 / v 3 * D (v 0 / v 1) + (v 0 + v 1) / v 3 * artinGaloisDef_26 D (v 1 / v 3) := by
        have e : (v 0 + v 1) / v 3 = v 1 / v 3 * (1 + v 0 / v 1) := by
          field_simp; ring
        rw [e, Derivation.leibniz, map_add, Derivation.map_one_eq_zero, zero_add,
          smul_eq_mul, smul_eq_mul]
        unfold artinGaloisDef_26; field_simp
      have hle := Valuation.map_add S.polynomial_rings_lt_lem_158 (v 1 / v 3 * D (v 0 / v 1))
        ((v 0 + v 1) / v 3 * artinGaloisDef_26 D (v 1 / v 3))
      rw [← matrix_linear_eq_lem_662] at hle
      refine le_trans (combinatorics_graph_le_lem_2058 _ _ _ _ (hw 0) hle) ?_
      rcases max_choice (S.polynomial_rings_lt_lem_158 (v 1 / v 3 * D (v 0 / v 1)))
        (S.polynomial_rings_lt_lem_158 ((v 0 + v 1) / v 3 * artinGaloisDef_26 D (v 1 / v 3))) with hc | hc <;> rw [hc]
      · have ho : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 0 / v 1)) = S.polynomial_rings_lt_lem_158 (D (v 0 / v 1)) := by
          unfold artinGaloisDef_26
          rw [map_div₀ S.polynomial_rings_lt_lem_158 (D (v 0 / v 1)) (v 0 / v 1), map_div₀ S.polynomial_rings_lt_lem_158 (v 0) (v 1), hx,
            div_self (hw 0), div_one]
        have h_step_hyp_50438 : pp D S.polynomial_rings_lt_lem_158 v 0 1 ≤ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 v := le_max_left _ _
        unfold pp at h_step_hyp_50438
        rw [map_mul, map_mul, map_pow, hx, ho, h_log_hyp_246] at h_step_hyp_50438
        rw [map_mul, map_div₀ S.polynomial_rings_lt_lem_158 (v 1) (v 3), hx, hy, hP]
        exact le_trans (pow_le_pow_left' (combinatorics_graph_le_lem_2958 _ _ _ (hw 0) (hw 2) hxy) 7) (hsq _ h_step_hyp_50438)
      · exact val_fld_2760
  calc _ = (S.polynomial_rings_lt_lem_158 (∏ i, v i) ^ 2 * S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_90 D S.δ0 q0 v / v 0 - combinatoricsGraphDef_90 D (S.δ d) (q d) v / v 0) ^ 7 /
        S.polynomial_rings_lt_lem_158 (v 0)) ^ 7 := by rw [map_div₀, map_mul, map_pow, map_pow]
    _ ≤ (S.polynomial_rings_lt_lem_158 (∏ i, v i) ^ 2 * (S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 ((v 0 + v 1) / v 3) *
        size D S.polynomial_rings_lt_lem_158 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 2 / S.polynomial_rings_lt_lem_158 (v 0)) ^ 7 /
        S.polynomial_rings_lt_lem_158 (v 0)) ^ 7 := by
      apply pow_le_pow_left'
      apply combinatorics_graph_ne_zero_lem_194 (hw 0)
      gcongr
    _ = S.polynomial_rings_lt_lem_158 2 ^ 49 * (S.polynomial_rings_lt_lem_158 (∏ i, v i) ^ 2 * (S.polynomial_rings_lt_lem_158 ((v 0 + v 1) / v 3) *
        size D S.polynomial_rings_lt_lem_158 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 14 / S.polynomial_rings_lt_lem_158 (v 0) ^ 8) ^ 7 := by
      field_simp
    _ ≤ S.polynomial_rings_lt_lem_158 2 ^ 49 * combinatoricsGraphDef_342 D S.polynomial_rings_lt_lem_158 S.δ0 v := by
      gcongr
      refine le_trans (combinatorics_graph_le_lem_2058 _ _ _ _ (hw 0) h_le_hyp_6890) ?_
      rcases max_choice (S.polynomial_rings_lt_lem_158 ((v 0 + v 1) / v 3 * combinatoricsGraphDef_306 D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3)))
        (max (S.polynomial_rings_lt_lem_158 ((v 0 + v 1) / v 3 * artinGaloisDef_26 D (v 1 / v 3))) (S.polynomial_rings_lt_lem_158 (D ((v 0 + v 1) / v 3))))
        with hc | hc <;> rw [hc]
      · exact val_fld_1424
      · rcases max_choice (S.polynomial_rings_lt_lem_158 ((v 0 + v 1) / v 3 * artinGaloisDef_26 D (v 1 / v 3)))
          (S.polynomial_rings_lt_lem_158 (D ((v 0 + v 1) / v 3))) with hc' | hc' <;> rw [hc']
        · exact val_fld_2760
        · exact val_fld_6084

theorem combinatorics_graph_le_lem_2550 {x y : Γ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : IsPolynomialRingsIffPred48 x = 0) (hy : IsPolynomialRingsIffPred48 y = 0)
    (h : matrixLinearDef_900 x ≤ matrixLinearDef_900 y) : x ≤ y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy0
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, dif_neg hx0, dif_neg hy0, WithZero.unzero_coe] at h hx hy
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, ← toLex_ofLex (Multiplicative.toAdd a),
    ← toLex_ofLex (Multiplicative.toAdd b), Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

theorem combinatorics_graph_le_lem_260 {x y : Γ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : x ≤ y) : matrixLinearDef_900 x ≤ matrixLinearDef_900 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy0
  simp only [matrixLinearDef_900, dif_neg hx0, dif_neg hy0, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, ← toLex_ofLex (Multiplicative.toAdd a),
    ← toLex_ofLex (Multiplicative.toAdd b), Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem combinatorics_graph_le_lem_2702 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : S.w d x < S.w d y) :
    S.polynomial_rings_lt_lem_158 x ≤ S.polynomial_rings_lt_lem_158 y := by
  apply combinatorics_graph_le_lem_2550 ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hx) ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hy) (S.prop_fld_810 x)
      (S.prop_fld_810 y)
  rw [← S.size d x, ← S.size d y]
  exact combinatorics_graph_le_lem_260 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h.le

theorem combinatorics_graph_eq_lem_304 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : S.w d x = S.w d y) :
    S.polynomial_rings_lt_lem_158 x = S.polynomial_rings_lt_lem_158 y := by
  have hx0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hx
  have hy0 := (S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hy
  have hl : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 x) = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 y) := by rw [← S.size d x, ← S.size d y, h]
  exact le_antisymm (combinatorics_graph_le_lem_2550 hx0 hy0 (S.prop_fld_810 x) (S.prop_fld_810 y) hl.le)
    (combinatorics_graph_le_lem_2550 hy0 hx0 (S.prop_fld_810 y) (S.prop_fld_810 x) hl.ge)

theorem combinatorics_graph_prop_lem_1240 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) : CoreArithmeticOneNs D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (fun h => hij (σ.injective h))
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_le_lem_1880 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {v : Fin 4 → F} (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v) (h : MatrixLinearExpansionNs D (S.w d) v) :
    S.polynomial_rings_lt_lem_158 (v 0 + v 1) ≤ S.polynomial_rings_lt_lem_158 (v 3) ∧ S.polynomial_rings_lt_lem_158 (v 2) = S.polynomial_rings_lt_lem_158 (v 3) ∧ S.polynomial_rings_lt_lem_158 (v 0) = S.polynomial_rings_lt_lem_158 (v 1) := by
  obtain ⟨_, matrix_linear_le_lem_662, h_ne_zero_hyp_410⟩ := h
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using core_arithmetic_eq_lem_15176.eq
  have h_step_hyp_50438 : v 0 + v 1 ≠ 0 := core_arithmetic_eq_lem_15176.off 0 1 (by decide)
  refine ⟨combinatorics_graph_le_lem_2702 S d h_step_hyp_50438 (core_arithmetic_eq_lem_15176.ne 3) h_ne_zero_hyp_410, ?_, ?_⟩
  · apply combinatorics_graph_eq_lem_304 S d (core_arithmetic_eq_lem_15176.ne 2) (core_arithmetic_eq_lem_15176.ne 3)
    have e : v 2 = -(v 0 + v 1) - v 3 := by linear_combination hs
    rw [e, (S.w d).map_sub_eq_of_lt_right (by rwa [Valuation.map_neg])]
  · apply combinatorics_graph_eq_lem_304 S d (core_arithmetic_eq_lem_15176.ne 0) (core_arithmetic_eq_lem_15176.ne 1)
    have e : v 0 = (v 0 + v 1) - v 1 := by ring
    rw [e, (S.w d).map_sub_eq_of_lt_right matrix_linear_le_lem_662]

theorem combinatorics_graph_le_lem_1186 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {x y : F} (h : S.w d x ≤ S.w d y) : S.polynomial_rings_lt_lem_158 x ≤ S.polynomial_rings_lt_lem_158 y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · exfalso; rw [hy, Valuation.map_zero] at h
    exact hx ((S.w d).zero_iff.mp (le_antisymm h zero_le'))
  apply combinatorics_graph_le_lem_2550 ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hx) ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hy) (S.prop_fld_810 x)
      (S.prop_fld_810 y)
  rw [← S.size d x, ← S.size d y]
  exact combinatorics_graph_le_lem_260 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h

theorem combinatorics_graph_le_lem_968 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (ap : ConvexMeasureNs14 2
    w δ) :
    w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1 := ap.mul 1 1
  have h0 := ap.add 0 0
  have hm := ap.add 1 (-1)
  simp only [Nat.cast_ofNat, mul_one, one_mul, map_one, add_zero, map_zero, max_self, mul_zero]
      at h1 h0 hm
  have e1 : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rw [e1, Valuation.map_neg] at h1
  have e0 : δ 0 - δ 0 - δ 0 = -δ 0 := by ring
  rw [e0, Valuation.map_neg] at h0
  have core_arithmetic_exists_lem_828 : δ 0 = 0 := (w.zero_iff).mp (le_antisymm h0 zero_le')
  refine ⟨h1, ?_⟩
  have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by
    rw [add_neg_cancel, core_arithmetic_exists_lem_828]; ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  simpa [Valuation.map_neg] using hm

theorem combinatorics_graph_eq_lem_2592 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : combinatoricsGraphDef_306 D δ g h = -combinatoricsGraphDef_306 D δ h g := by
  unfold combinatoricsGraphDef_306 symbol; ring

theorem combinatorics_graph_le_lem_384 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {g g' h : F} (hg : g ≠ 0)
    (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (g * g') h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g' h) ≤ w (artinGaloisDef_26 D h) := by
  have e : combinatoricsGraphDef_306 D δ (g * g') h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * artinGaloisDef_26 D h / 2 := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hm := ap.mul g g'
  simp only [Nat.cast_ofNat] at hm
  have core_arithmetic_exists_lem_718 : (0 : Γ) < w 2 := zero_lt_iff.mpr ((w.ne_zero_iff).mpr h2)
  have h_step_hyp_20044 : (0 : Γ) < w (g * g') := zero_lt_iff.mpr ((w.ne_zero_iff).mpr (mul_ne_zero hg hg'))
  rw [e, Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ core_arithmetic_exists_lem_718,
    div_mul_eq_mul_div, div_le_iff₀ h_step_hyp_20044, Valuation.map_mul]
  calc w (δ (g * g') - g * δ g' - g' * δ g) * w (artinGaloisDef_26 D h) ≤ w 2 * (w g * w g') * w (artinGaloisDef_26 D h) := by
        gcongr
    _ = _ := by ac_rfl

theorem combinatorics_graph_le_lem_2558 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) (h : F) :
    w (combinatoricsGraphDef_306 D δ 1 h) ≤ w (artinGaloisDef_26 D h) ∧ w (combinatoricsGraphDef_306 D δ (-1) h) ≤ w (artinGaloisDef_26 D h) := by
  have core_arithmetic_exists_lem_718 : (0 : Γ) < w 2 := zero_lt_iff.mpr ((w.ne_zero_iff).mpr h2)
  obtain ⟨h1, hm1⟩ := combinatorics_graph_le_lem_968 ap
  have e1 : combinatoricsGraphDef_306 D δ 1 h = δ 1 * artinGaloisDef_26 D h / 2 := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26; rw [Derivation.map_one_eq_zero]; ring
  have em : combinatoricsGraphDef_306 D δ (-1) h = -(δ (-1) * artinGaloisDef_26 D h / 2) := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26; rw [map_neg, Derivation.map_one_eq_zero]; ring
  rw [e1, em, Valuation.map_neg, Valuation.map_div, Valuation.map_mul, Valuation.map_div,
    Valuation.map_mul]
  constructor
  · rw [div_le_iff₀ core_arithmetic_exists_lem_718]
    calc w (δ 1) * w (artinGaloisDef_26 D h) ≤ w 2 * w (artinGaloisDef_26 D h) := by gcongr
      _ = _ := by ac_rfl
  · rw [div_le_iff₀ core_arithmetic_exists_lem_718]
    calc w (δ (-1)) * w (artinGaloisDef_26 D h) ≤ w 2 * w (artinGaloisDef_26 D h) := by gcongr
      _ = _ := by ac_rfl

theorem combinatorics_graph_eq_lem_1038 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) :
    artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := by
  unfold artinGaloisDef_26; rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_le_lem_860 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w (combinatoricsGraphDef_306 D δ (-x) (-y) - combinatoricsGraphDef_306 D δ x y) ≤ max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y)) := by
  have hny : -y ≠ 0 := neg_ne_zero.mpr hy
  have a1 := combinatorics_graph_le_lem_384 D ap h2 (neg_ne_zero.mpr one_ne_zero) hx hny
  have a2 := (combinatorics_graph_le_lem_2558 D ap h2 (-y)).2
  have a3 := combinatorics_graph_le_lem_384 D ap h2 (neg_ne_zero.mpr one_ne_zero) hy hx
  have polynomial_rings_le_lem_1128 := (combinatorics_graph_le_lem_2558 D ap h2 x).2
  rw [combinatorics_graph_eq_lem_1038] at a1 a2
  have e : combinatoricsGraphDef_306 D δ (-x) (-y) - combinatoricsGraphDef_306 D δ x y = (combinatoricsGraphDef_306 D δ (-1 * x) (-y) - combinatoricsGraphDef_306 D δ (-1) (-y) - combinatoricsGraphDef_306 D δ x
      (-y)) +
      combinatoricsGraphDef_306 D δ (-1) (-y) - (combinatoricsGraphDef_306 D δ (-1 * y) x - combinatoricsGraphDef_306 D δ (-1) x - combinatoricsGraphDef_306 D δ y x) - combinatoricsGraphDef_306 D δ (-1) x := by
    rw [combinatorics_graph_eq_lem_2592 D δ x (-y), combinatorics_graph_eq_lem_2592 D δ x y]
    simp only [neg_one_mul]; ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (polynomial_rings_le_lem_1128.trans (le_max_left _ _)))
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (a3.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a2.trans (le_max_right _ _)))
  exact a1.trans (le_max_right _ _)

theorem combinatorics_graph_le_lem_1406 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w (combinatoricsGraphDef_306 D δ x⁻¹ (y * x⁻¹) + combinatoricsGraphDef_306 D δ x y) ≤ max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D (y * x⁻¹)))
        := by
  have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx
  have hz : y * x⁻¹ ≠ 0 := mul_ne_zero hy hxi
  have a1 := combinatorics_graph_le_lem_384 D ap h2 hx hxi hz
  have a2 := (combinatorics_graph_le_lem_2558 D ap h2 (y * x⁻¹)).1
  have a3 := combinatorics_graph_le_lem_384 D ap h2 hy hxi hx
  have polynomial_rings_le_lem_1128 := combinatorics_graph_le_lem_384 D ap h2 hx hxi hx
  have polynomial_rings_le_lem_1056 := (combinatorics_graph_le_lem_2558 D ap h2 x).1
  rw [mul_inv_cancel₀ hx] at a1 polynomial_rings_le_lem_1128
  have hs : combinatoricsGraphDef_306 D δ x x = 0 := by unfold combinatoricsGraphDef_306 symbol; ring
  have e : combinatoricsGraphDef_306 D δ x⁻¹ (y * x⁻¹) + combinatoricsGraphDef_306 D δ x y = -(combinatoricsGraphDef_306 D δ 1 (y * x⁻¹) - combinatoricsGraphDef_306 D δ x (y * x⁻¹) - combinatoricsGraphDef_306 D δ
      x⁻¹ (y * x⁻¹))
      + combinatoricsGraphDef_306 D δ 1 (y * x⁻¹) + (combinatoricsGraphDef_306 D δ (y * x⁻¹) x - combinatoricsGraphDef_306 D δ y x - combinatoricsGraphDef_306 D δ x⁻¹ x)
      - (combinatoricsGraphDef_306 D δ 1 x - combinatoricsGraphDef_306 D δ x x - combinatoricsGraphDef_306 D δ x⁻¹ x) + combinatoricsGraphDef_306 D δ 1 x := by
    rw [combinatorics_graph_eq_lem_2592 D δ x (y * x⁻¹), combinatorics_graph_eq_lem_2592 D δ x y, hs]; ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (polynomial_rings_le_lem_1056.trans (le_max_left _ _)))
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (polynomial_rings_le_lem_1128.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a3.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a2.trans (le_max_right _ _)))
  rw [Valuation.map_neg]; exact a1.trans (le_max_right _ _)

theorem combinatorics_graph_le_lem_2254 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D (S.δ d) g h - combinatoricsGraphDef_306 D S.δ0 g h) ≤ max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D g)) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have eg := hφ g
  have artin_galois_eq_lem_8148 := hφ h
  simp only [Nat.cast_ofNat] at eg artin_galois_eq_lem_8148
  have e : combinatoricsGraphDef_306 D (S.δ d) g h - combinatoricsGraphDef_306 D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / g * artinGaloisDef_26 D h / 2 - (S.δ d h - S.δ0 h - φ * D h) / h * artinGaloisDef_26 D g /
          2 := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26; field_simp; ring
  have core_arithmetic_exists_lem_718 : (0 : Γ) < S.polynomial_rings_lt_lem_158 2 := zero_lt_iff.mpr ((S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr h2)
  have h_step_hyp_20044 : (0 : Γ) < S.polynomial_rings_lt_lem_158 g := zero_lt_iff.mpr ((S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr hg)
  have h_step_hyp_18508 : (0 : Γ) < S.polynomial_rings_lt_lem_158 h := zero_lt_iff.mpr ((S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr hh)
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · refine le_trans ?_ (le_max_right _ _)
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ core_arithmetic_exists_lem_718,
        div_mul_eq_mul_div,
      div_le_iff₀ h_step_hyp_20044]
    calc S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D h) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D h) :=
        by gcongr
      _ = _ := by ac_rfl
  · refine le_trans ?_ (le_max_left _ _)
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ core_arithmetic_exists_lem_718,
        div_mul_eq_mul_div,
      div_le_iff₀ h_step_hyp_18508]
    calc S.polynomial_rings_lt_lem_158 (S.δ d h - S.δ0 h - φ * D h) * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 h * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D g) :=
        by gcongr
      _ = _ := by ac_rfl

theorem combinatorics_graph_prop_lem_1102 (hA : WittSubspaceNs1056) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (q0 :
        F → F)
    (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (polynomial_rings_eq_lem_1442 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0)
    (hq : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d)) (d : S.Dir) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v)
    (hn : MatrixLinearExpansionNs D (S.w d) v) (h_ne_zero_hyp_556 : (2 : F) ≠ 0) :
    S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D S.δ0 q0 v - combinatoricsGraphDef_90 D (S.δ d) (q d) v) ≤
      S.polynomial_rings_lt_lem_158 2 * size D S.polynomial_rings_lt_lem_158 S.δ0 (-v 1 / v 3) (-v 2 / v 3) ^ 2 := by
  have h_step_hyp_47996 := combinatorics_graph_le_lem_1880 S d core_arithmetic_eq_lem_15176 hn
  set b := (v 0 + v 1) / v 3 with h_step_hyp_54758
  set U := -v 1 / v 3 with hU
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using core_arithmetic_eq_lem_15176.eq
  have h3 := core_arithmetic_eq_lem_15176.ne 3
  have e1 : -v 2 / v 3 = 1 + b := by
    rw [h_step_hyp_54758]; field_simp; linear_combination -hs
  have h_le_hyp_6554 : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.mpr (core_arithmetic_eq_lem_15176.ne 1)) h3
  have polynomial_rings_eq_lem_496 : b ≠ 0 := div_ne_zero (core_arithmetic_eq_lem_15176.off 0 1 (by decide)) h3
  have h_ne_zero_hyp_1276 : (1 + b) ≠ 0 := by rw [← e1]; exact div_ne_zero (neg_ne_zero.mpr (core_arithmetic_eq_lem_15176.ne 2)) h3
  obtain ⟨_, matrix_linear_le_lem_662, h_ne_zero_hyp_410⟩ := hn
  have h_lt_hyp_422 : (0 : Γ) < S.w d (v 3) := zero_lt_iff.mpr (((S.w d).ne_zero_iff).mpr h3)
  have supp_coeff_le_of_mvpoly_poly_lem_80 : S.w d b ≤ 1 := by
    rw [h_step_hyp_54758, Valuation.map_div, div_le_iff₀ h_lt_hyp_422, one_mul]; exact h_ne_zero_hyp_410.le
  have h_step_hyp_47132 : S.w d (v 2) = S.w d (v 3) := by
    have e : v 2 = -(v 0 + v 1) - v 3 := by linear_combination hs
    rw [e, (S.w d).map_sub_eq_of_lt_right (by rwa [Valuation.map_neg])]
  have h_step_hyp_32940 : S.w d (1 + b) = 1 := by
    rw [← e1, Valuation.map_div, Valuation.map_neg, h_step_hyp_47132, div_self h_lt_hyp_422.ne']
  have h1b : S.polynomial_rings_lt_lem_158 (1 + b) = 1 := by
    have h_step_hyp_9180 : S.polynomial_rings_lt_lem_158 (v 3) ≠ 0 := (S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr h3
    rw [← e1, Valuation.map_div, Valuation.map_neg, h_step_hyp_47996.2.1, div_self h_step_hyp_9180]
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have h_step_hyp_43548 : S.w d 2 < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have := combinatorics_graph_le_lem_1186 S d (x := 1) (y := 2) (by rwa [Valuation.map_one])
    rw [Valuation.map_one] at this
    exact absurd h2 (not_lt.mpr this)
  have hL := (hA.2.1 K F D u hu (S.w d) (S.δ d) (q d) h_step_hyp_43548 (S.ap d) (hq d) U b U h_le_hyp_6554 polynomial_rings_eq_lem_496
      h_le_hyp_6554).2.2.2 supp_coeff_le_of_mvpoly_poly_lem_80 h_step_hyp_32940
  have h_step_hyp_3952 := hA.2.2.2 K F D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d U (1 + b) h_le_hyp_6554 h_ne_zero_hyp_1276
  rw [e1]
  set s := size D S.polynomial_rings_lt_lem_158 S.δ0 U (1 + b) with h_step_hyp_2560
  have h_sum_hyp_354 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D U) ≤ s := le_max_of_le_right (le_max_left _ _)
  set N := (1 + b) ^ 2 * sum_eq_lem_32 D (S.δ d) (q d) U (1 + b) - b ^ 2 * sum_eq_lem_32 D (S.δ d) (q d) U b -
    b * artinGaloisDef_26 D U * (artinGaloisDef_26 D b - artinGaloisDef_26 D U) with h_step_hyp_57466
  have hN : S.polynomial_rings_lt_lem_158 N ≤ S.polynomial_rings_lt_lem_158 2 * s ^ 2 := by
    by_cases hM : S.w d (combinatoricsGraphDef_306 D (S.δ d) U (1 + b)) ≤ S.w d (artinGaloisDef_26 D U)
    · rw [max_eq_right hM] at hL
      have ht := combinatorics_graph_le_lem_1186 S d (x := N) (y := 2 * artinGaloisDef_26 D U * artinGaloisDef_26 D U)
        (by rw [Valuation.map_mul, Valuation.map_mul]; exact hL)
      rw [Valuation.map_mul, Valuation.map_mul, mul_assoc] at ht
      refine ht.trans ?_
      rw [sq]; gcongr
    · rw [max_eq_left (not_le.mp hM).le] at hL
      have ht := combinatorics_graph_le_lem_1186 S d (x := N) (y := 2 * combinatoricsGraphDef_306 D (S.δ d) U (1 + b) * artinGaloisDef_26 D U)
        (by rw [Valuation.map_mul, Valuation.map_mul]; exact hL)
      rw [Valuation.map_mul, Valuation.map_mul, mul_assoc] at ht
      refine ht.trans ?_
      have hj : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D (S.δ d) U (1 + b)) ≤ s := by
        have e : combinatoricsGraphDef_306 D (S.δ d) U (1 + b) = (combinatoricsGraphDef_306 D (S.δ d) U (1 + b) - combinatoricsGraphDef_306 D S.δ0 U (1 + b)) + combinatoricsGraphDef_306 D
            S.δ0 U (1 + b) := by
          ring
        rw [e]
        refine (Valuation.map_add _ _ _).trans (max_le ?_ (le_max_left _ _))
        exact (combinatorics_graph_le_lem_2254 S d h_ne_zero_hyp_556 h_le_hyp_6554 h_ne_zero_hyp_1276).trans (le_max_right _ _)
      rw [sq]; gcongr
  have key : complexAnalyticDef_2 D S.δ0 q0 v - combinatoricsGraphDef_90 D (S.δ d) (q d) v =
      -(sum_eq_lem_32 D (S.δ d) (q d) U (1 + b) - sum_eq_lem_32 D S.δ0 q0 U (1 + b)) + N / (1 + b) ^ 2 := by
    have h_step_hyp_406 : complexAnalyticDef_2 D S.δ0 q0 v = sum_eq_lem_32 D S.δ0 q0 U (1 + b) := by unfold complexAnalyticDef_2; rw [e1]
    have h_step_hyp_4646 : combinatoricsGraphDef_90 D (S.δ d) (q d) v =
        (b ^ 2 * sum_eq_lem_32 D (S.δ d) (q d) U b + b * artinGaloisDef_26 D U * (artinGaloisDef_26 D b - artinGaloisDef_26 D U)) / (1 + b) ^ 2 := rfl
    rw [h_step_hyp_406, h_step_hyp_4646, h_step_hyp_57466]; field_simp; ring
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_neg]; exact h_step_hyp_3952
  · rw [Valuation.map_div, map_pow, h1b, one_pow, div_one]; exact hN

theorem combinatorics_graph_eq_lem_744 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (τ : Perm
    (Fin 4)) :
    norm_le_lem w (v ∘ τ) = norm_le_lem w v := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem combinatorics_graph_eq_lem_2392 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (τ : Perm (Fin 4)) : tensor_liouville_eq_lem D w (v ∘ τ) = tensor_liouville_eq_lem D w v := by
  unfold tensor_liouville_eq_lem pp
  rw [combinatorics_graph_eq_lem_744]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w (v c.1 * v c.2 * artinGaloisDef_26 D (v c.1 / v c.2) ^ 7) / norm_le_lem w v ^ 2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w ((v ∘ τ) c.1 * (v ∘ τ) c.2 * artinGaloisDef_26 D ((v ∘ τ) c.1 / (v ∘ τ)
          c.2) ^ 7) /
        norm_le_lem w v ^ 2) (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa using this

theorem prod_eq_lem_246 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {v : Fin 4 → F} (core_arithmetic_eq_lem_15176 : ∀ i, v i ≠ 0) (h0 : w (v 0) = norm_le_lem w v) (i j k : Fin 4)
    (hp : (∏ i, v i) = v 0 * v i * v j * v k) :
    w ((∏ i, v i) ^ 2 * artinGaloisDef_26 D (v i / v j) ^ 14 / v 0 ^ 8) = pp D w v i j ^ 2 * w (v k / v 0) ^ 2
        := by
  unfold pp
  rw [← h0, hp]
  have h_step_hyp_49946 := core_arithmetic_eq_lem_15176 0
  have e : (v 0 * v i * v j * v k) ^ 2 * artinGaloisDef_26 D (v i / v j) ^ 14 / v 0 ^ 8 =
      (v i * v j * artinGaloisDef_26 D (v i / v j) ^ 7 / v 0 ^ 2) ^ 2 * (v k / v 0) ^ 2 := by
    field_simp
  rw [e]
  simp only [map_mul, map_pow, map_div₀]

theorem prod_eq_lem_550 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) {v : Fin 4 → F} (core_arithmetic_eq_lem_15176 : ∀ i, v i ≠ 0) (h0 : w (v 0) = norm_le_lem w v) :
    w ((∏ i, v i) ^ 2 * combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 2 / v 3) ^ 14 / v 0 ^ 8) = det_deriv_eq_lem_6 D w δ v ^ 2 := by
  unfold det_deriv_eq_lem_6
  rw [← h0]
  have h_step_hyp_49946 := core_arithmetic_eq_lem_15176 0
  have e : (∏ i, v i) ^ 2 * combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 2 / v 3) ^ 14 / v 0 ^ 8 =
      ((∏ i, v i) * combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 2 / v 3) ^ 7 / v 0 ^ 4) ^ 2 := by
    field_simp
  rw [e]
  simp only [map_mul, map_pow, map_div₀]

theorem combinatorics_graph_eq_lem_5216 (hS : IsMatrixLinearEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (ap : ConvexMeasureNs14 2 w δ) (fr : CombinatoricsGraphStruct30 w δ q) {v : Fin 4 → F} (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v) (τ : Perm (Fin 4))
    (hz : polynomial_rings_eq_lem_2 D w (v ∘ τ) < tensor_liouville_eq_lem D w v) : PolynomialRingsNs1248 D w δ v = combinatoricsGraphDef_342 D w δ (v ∘ τ) := by
  rw [← (hS K F D v core_arithmetic_eq_lem_15176 w δ q h2 ap fr).2.1 τ]
  exact (hS K F D (v ∘ τ) (combinatorics_graph_prop_lem_1240 core_arithmetic_eq_lem_15176 τ) w δ q h2 ap fr).2.2 (by rwa [combinatorics_graph_eq_lem_2392])

theorem combinatorics_graph_eq_lem_1430 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (t : Fin 4 → F) (hn : ¬ MatrixLinearExpansionNs D w t) (h0 : w (t 0) = norm_le_lem w t) :
    prodDef_92 D w δ t = det_deriv_eq_lem_6 D w δ t := by
  unfold prodDef_92; rw [if_neg hn, if_pos h0]

theorem combinatorics_graph_eq_lem_4138 {F : Type} [Field F] (w : Valuation F Γ) (t : Fin 4 → F) (e : Γ)
    (matrix_linear_le_lem_662 : w (t 0 + t 1) = norm_le_lem w t) (mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w t = 1) (hA : norm_le_lem w t ≠ 0) :
    ((w (t 0 + t 1) / norm_le_lem w t) ^ 7 * e ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w t ^ 5) ^ 7 = e ^ 14 := by
  rw [matrix_linear_le_lem_662, div_self hA, mvpoly_poly_supp_mem_lem_114]; simp only [one_pow, one_mul, div_one]; rw [← pow_mul]

theorem combinatorics_graph_ne_zero_lem_308 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (t : Fin 4 → F) :
    prodDef_92 D w δ t ^ 14 ≤ combinatoricsGraphDef_342 D w δ t ∧ (w (t 0 + t 1) = norm_le_lem w t → matrix_linear_eq_of_mvpoly_poly_lem_4 w t = 1 → norm_le_lem w t ≠ 0 →
      tensor_liouville_eq_lem D w t ^ 14 ≤ combinatoricsGraphDef_342 D w δ t) := by
  refine ⟨le_max_of_le_right (le_max_right _ _), fun matrix_linear_le_lem_662 mvpoly_poly_supp_mem_lem_114 hA => ?_⟩
  unfold combinatoricsGraphDef_342
  rw [combinatorics_graph_eq_lem_4138 w t _ matrix_linear_le_lem_662 mvpoly_poly_supp_mem_lem_114 hA]
  exact le_max_of_le_left (le_max_right _ _)

theorem combinatorics_graph_le_lem_2998 {y e : Γ} (h : y ≤ e ^ 2) : y ^ 7 ≤ e ^ 14 :=
  (pow_le_pow_left' h 7).trans_eq (by rw [← pow_mul])

theorem combinatorics_graph_le_lem_514 {F : Type} [Field F] (w : Valuation F Γ) (P a : F) {z z' : F}
    (h : w z ≤ w z') : w (P ^ 2 * z ^ 14 / a ^ 8) ≤ w (P ^ 2 * z' ^ 14 / a ^ 8) := by
  simp only [map_div₀, map_mul, map_pow]
  gcongr
  all_goals exact zero_le'

theorem prod_prop_lem_2 (hS : IsMatrixLinearEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (ap : ConvexMeasureNs14 2 w δ) (fr : CombinatoricsGraphStruct30 w δ q) {v : Fin 4 → F} (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v) (h_ne_zero_hyp_556 : (2 : F) ≠ 0)
    (h0 : w (v 0) = norm_le_lem w v) (matrix_linear_le_lem_662 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3))
    (hb : w (v 0 + v 1) ≤ w (v 3)) (core_arithmetic_eq_lem_7230 : ∀ i, ¬ MatrixLinearExpansionNs D w (coreArithmeticDef_2112 i v)) :
    w ((∏ i, v i) ^ 2 * artinGaloisDef_26 D (v 1 / v 3) ^ 14 / v 0 ^ 8) ^ 7 ≤ PolynomialRingsNs1248 D w δ v ∧
    w ((∏ i, v i) ^ 2 * artinGaloisDef_26 D (v 2 / v 3) ^ 14 / v 0 ^ 8) ^ 7 ≤ PolynomialRingsNs1248 D w δ v ∧
    w ((∏ i, v i) ^ 2 * combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 2 / v 3) ^ 14 / v 0 ^ 8) ^ 7 ≤ PolynomialRingsNs1248 D w δ v := by
  have coeff_ne_zero_of_val_lem := core_arithmetic_eq_lem_15176.ne
  have h_le_hyp_6776 : (∏ i, v i) = v 0 * v 1 * v 2 * v 3 := Fin.prod_univ_four _
  have h_le_hyp_12564 := prod_eq_lem_246 D w coeff_ne_zero_of_val_lem h0 1 3 2 (by rw [h_le_hyp_6776]; ring)
  have h_step_hyp_34226 := prod_eq_lem_246 D w coeff_ne_zero_of_val_lem h0 2 3 1 (by rw [h_le_hyp_6776]; ring)
  have h_eq_hyp_1450 := prod_eq_lem_246 D w coeff_ne_zero_of_val_lem h0 2 1 3 (by rw [h_le_hyp_6776]; ring)
  have h_sum_le_hyp_66 := prod_eq_lem_550 D w δ coeff_ne_zero_of_val_lem h0
  have h_ne_zero_hyp_1368 : w (v 0) ≠ 0 := (w.ne_zero_iff).mpr (coeff_ne_zero_of_val_lem 0)
  have hle : ∀ i, w (v i) ≤ w (v 0) := fun i => h0 ▸ Finset.le_sup (f := fun i => w (v i))
      (Finset.mem_univ i)
  have hr : ∀ i, w (v i / v 0) ≤ 1 := fun i => by
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr h_ne_zero_hyp_1368), one_mul]; exact hle i
  have hr1 : w (v 1 / v 0) = 1 := by rw [Valuation.map_div, ← matrix_linear_le_lem_662, div_self h_ne_zero_hyp_1368]
  have hpp : ∀ i j, pp D w v i j ≤ tensor_liouville_eq_lem D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have h_le_hyp_170 : pp D w v 1 3 ^ 2 * w (v 2 / v 0) ^ 2 ≤ tensor_liouville_eq_lem D w v ^ 2 := by
    calc pp D w v 1 3 ^ 2 * w (v 2 / v 0) ^ 2 ≤ tensor_liouville_eq_lem D w v ^ 2 * 1 ^ 2 := by
          gcongr
          · exact hpp 1 3
          · exact hr 2
      _ = _ := by rw [one_pow, mul_one]
  have h_le_hyp_5974 : pp D w v 2 3 ^ 2 * w (v 1 / v 0) ^ 2 ≤ tensor_liouville_eq_lem D w v ^ 2 := by
    rw [hr1, one_pow, mul_one]; gcongr; exact hpp 2 3
  have h_le_hyp_12764 : pp D w v 2 1 ^ 2 * w (v 3 / v 0) ^ 2 ≤ tensor_liouville_eq_lem D w v ^ 2 := by
    calc pp D w v 2 1 ^ 2 * w (v 3 / v 0) ^ 2 ≤ tensor_liouville_eq_lem D w v ^ 2 * 1 ^ 2 := by
          gcongr
          · exact hpp 2 1
          · exact hr 3
      _ = _ := by rw [one_pow, mul_one]

  have h_step_hyp_13240 : ∀ t : Fin 4 → F, (det_deriv_eq_lem_6 D w δ t ^ 2) ^ 7 = det_deriv_eq_lem_6 D w δ t ^ 14 := fun t => by rw [←
      pow_mul]
  have h_step_hyp_26544 : w (v 2 / v 0) = w (v 3 / v 0) := by rw [Valuation.map_div, Valuation.map_div, h23]
  have hρ : w (v 3 / v 0) ≠ 0 := (w.ne_zero_iff).mpr (div_ne_zero (coeff_ne_zero_of_val_lem 3) (coeff_ne_zero_of_val_lem 0))
  rw [h_le_hyp_12564, h_step_hyp_34226]
  by_cases hz : IsCombinatoricsGraphExistsPred20 D w v
  swap
  · have hR : PolynomialRingsNs1248 D w δ v =
        max (tensor_liouville_eq_lem D w v) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (v ∘ Equiv.swap 0 k)) ^ 14 := by
      unfold PolynomialRingsNs1248; rw [dif_neg hz]
    rw [hR, h_sum_le_hyp_66, h_step_hyp_13240]
    have hjk : det_deriv_eq_lem_6 D w δ v ≤ Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (v ∘ Equiv.swap 0 k) := by
      have := Finset.le_sup (f := fun k => det_deriv_eq_lem_6 D w δ (v ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
      simpa [Equiv.swap_self] using this
    refine ⟨combinatorics_graph_le_lem_2998 (h_le_hyp_170.trans ?_), combinatorics_graph_le_lem_2998 (h_le_hyp_5974.trans ?_), ?_⟩
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_left _ _
    · gcongr; exact hjk.trans (le_max_right _ _)
  obtain ⟨i, hi⟩ := hz
  fin_cases i
  ·
    have ht : coreArithmeticDef_2112 0 v = v := by funext j; simp [coreArithmeticDef_2112]
    change polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 0 v) < tensor_liouville_eq_lem D w v at hi
    rw [ht] at hi
    have core_arithmetic_le_lem_1142 := core_arithmetic_eq_lem_7230 0
    rw [ht] at core_arithmetic_le_lem_1142
    rw [(hS K F D v core_arithmetic_eq_lem_15176 w δ q h2 ap fr).2.2 hi, h_sum_le_hyp_66, h_step_hyp_13240]
    have he : w (v 0 + v 1) = w (v 3) :=
      le_antisymm hb (not_lt.mp fun hlt => core_arithmetic_le_lem_1142 ⟨hi, lt_of_lt_of_le hlt ((hle 3).trans matrix_linear_le_lem_662.le), hlt⟩)
    have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w v = w (v 3 / v 0) := by
      unfold matrix_linear_eq_of_mvpoly_poly_lem_4
      rw [← matrix_linear_le_lem_662, max_self, h23, max_self, min_eq_right (hle 3), ← h0, Valuation.map_div]
    have val_fld_6406 : (w (v 3 / v 0) ^ 2 * tensor_liouville_eq_lem D w v ^ 2) ^ 7 ≤ combinatoricsGraphDef_342 D w δ v := by
      calc (w (v 3 / v 0) ^ 2 * tensor_liouville_eq_lem D w v ^ 2) ^ 7 =
            ((w (v 0 + v 1) / norm_le_lem w v) ^ 7 * tensor_liouville_eq_lem D w v ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 5) ^ 7 := by
            rw [he, mvpoly_poly_supp_mem_lem_114, ← h0, ← Valuation.map_div]
            congr 1
            symm
            rw [div_eq_iff (pow_ne_zero 5 hρ), mul_right_comm, ← pow_add]
        _ ≤ combinatoricsGraphDef_342 D w δ v := by unfold combinatoricsGraphDef_342; exact le_max_of_le_left (le_max_right _ _)
    refine ⟨(pow_le_pow_left' ?_ 7).trans val_fld_6406, ?_, ?_⟩
    · rw [h_step_hyp_26544, mul_comm]; gcongr; exact hpp 1 3
    · refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _ : _ ≤ combinatoricsGraphDef_342 D w δ v))
      rw [hr1, one_pow, mul_one, sq]
      exact pow_le_pow_left' (mul_le_mul' (hpp 2 3) (le_max_right _ _)) 7
    · have h := (combinatorics_graph_ne_zero_lem_308 D w δ v).1
      rwa [combinatorics_graph_eq_lem_1430 D w δ v core_arithmetic_le_lem_1142 h0] at h
  ·
    change polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 1 v) < tensor_liouville_eq_lem D w v at hi
    have hR := combinatorics_graph_eq_lem_5216 hS D w δ q h2 ap fr core_arithmetic_eq_lem_15176 (Equiv.swap 1 (Fin.succ 1)) hi
    change PolynomialRingsNs1248 D w δ v = combinatoricsGraphDef_342 D w δ (coreArithmeticDef_2112 1 v) at hR
    have hnt := core_arithmetic_eq_lem_7230 1
    set t := coreArithmeticDef_2112 1 v with h_step_hyp_45322
    have t0 : t 0 = v 0 := by simp [h_step_hyp_45322, coreArithmeticDef_2112, Equiv.swap_apply_of_ne_of_ne]
    have t1 : t 1 = v 2 := by simp [h_step_hyp_45322, coreArithmeticDef_2112]
    have t2 : t 2 = v 1 := by simp [h_step_hyp_45322, coreArithmeticDef_2112]
    have matrix_linear_le_lem_2088 : t 3 = v 3 := by simp [h_step_hyp_45322, coreArithmeticDef_2112, Equiv.swap_apply_of_ne_of_ne]
    have hnA : norm_le_lem w t = norm_le_lem w v := combinatorics_graph_eq_lem_744 w v _
    have h_step_hyp_46726 : tensor_liouville_eq_lem D w t = tensor_liouville_eq_lem D w v := combinatorics_graph_eq_lem_2392 D w v _
    have core_arithmetic_le_of_exp_norm_lem : polynomial_rings_eq_lem_2 D w t < tensor_liouville_eq_lem D w t := by rw [h_step_hyp_46726]; exact hi
    have he : w (t 0 + t 1) = norm_le_lem w t := by
      rw [t0, t1, hnA, ← h0]
      rcases (hle 2).lt_or_eq with hlt | heq
      · exact w.map_add_eq_of_lt_left hlt
      · refine le_antisymm ((w.map_add _ _).trans (max_le le_rfl (hle 2))) ?_
        by_contra hc
        rw [not_le] at hc
        refine hnt ⟨core_arithmetic_le_of_exp_norm_lem, ?_, ?_⟩
        · rw [t0, t1, heq]; exact hc
        · rw [t0, t1, matrix_linear_le_lem_2088, ← h23, heq]; exact hc
    have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w t = 1 := by
      unfold matrix_linear_eq_of_mvpoly_poly_lem_4
      rw [t0, t1, t2, matrix_linear_le_lem_2088, hnA, ← h0, ← matrix_linear_le_lem_662, max_eq_left (hle 2), max_eq_left (hle 3), min_self,
          div_self h_ne_zero_hyp_1368]
    have hT := (combinatorics_graph_ne_zero_lem_308 D w δ t).2 he mvpoly_poly_supp_mem_lem_114 (by rw [hnA, ← h0]; exact h_ne_zero_hyp_1368)
    rw [h_step_hyp_46726] at hT
    have matrix_linear_exists_lem_288 : (∏ i, t i) = ∏ i, v i := by
      simp only [h_step_hyp_45322, coreArithmeticDef_2112, Function.comp]; exact Equiv.prod_comp _ v
    have hjk : det_deriv_eq_lem_6 D w δ t = det_deriv_eq_lem_6 D w δ v := by
      unfold det_deriv_eq_lem_6
      rw [hnA, matrix_linear_exists_lem_288, t1, t2, matrix_linear_le_lem_2088, combinatorics_graph_eq_lem_2592 D δ (v 2 / v 3), Odd.neg_pow (by decide),
          mul_neg,
        Valuation.map_neg]
    have hjs := (combinatorics_graph_ne_zero_lem_308 D w δ t).1
    rw [combinatorics_graph_eq_lem_1430 D w δ t hnt (by rw [t0, hnA, h0]), hjk] at hjs
    rw [hR, h_sum_le_hyp_66, h_step_hyp_13240]
    exact ⟨(combinatorics_graph_le_lem_2998 h_le_hyp_170).trans hT, (combinatorics_graph_le_lem_2998 h_le_hyp_5974).trans hT, hjs⟩
  ·
    change polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 2 v) < tensor_liouville_eq_lem D w v at hi
    have hR := combinatorics_graph_eq_lem_5216 hS D w δ q h2 ap fr core_arithmetic_eq_lem_15176 (Equiv.swap 1 (Fin.succ 2)) hi
    change PolynomialRingsNs1248 D w δ v = combinatoricsGraphDef_342 D w δ (coreArithmeticDef_2112 2 v) at hR
    have hnt := core_arithmetic_eq_lem_7230 2
    set t := coreArithmeticDef_2112 2 v with h_step_hyp_45322
    have t0 : t 0 = v 0 := by simp [h_step_hyp_45322, coreArithmeticDef_2112, Equiv.swap_apply_of_ne_of_ne]
    have t1 : t 1 = v 3 := by simp [h_step_hyp_45322, coreArithmeticDef_2112]
    have t2 : t 2 = v 2 := by simp [h_step_hyp_45322, coreArithmeticDef_2112, Equiv.swap_apply_of_ne_of_ne]
    have matrix_linear_le_lem_2088 : t 3 = v 1 := by simp [h_step_hyp_45322, coreArithmeticDef_2112]
    have hnA : norm_le_lem w t = norm_le_lem w v := combinatorics_graph_eq_lem_744 w v _
    have h_step_hyp_46726 : tensor_liouville_eq_lem D w t = tensor_liouville_eq_lem D w v := combinatorics_graph_eq_lem_2392 D w v _
    have core_arithmetic_le_of_exp_norm_lem : polynomial_rings_eq_lem_2 D w t < tensor_liouville_eq_lem D w t := by rw [h_step_hyp_46726]; exact hi
    have he : w (t 0 + t 1) = norm_le_lem w t := by
      rw [t0, t1, hnA, ← h0]
      rcases (hle 3).lt_or_eq with hlt | heq
      · exact w.map_add_eq_of_lt_left hlt
      · refine le_antisymm ((w.map_add _ _).trans (max_le le_rfl (hle 3))) ?_
        by_contra hc
        rw [not_le] at hc
        refine hnt ⟨core_arithmetic_le_of_exp_norm_lem, ?_, ?_⟩
        · rw [t0, t1, heq]; exact hc
        · rw [t0, t1, matrix_linear_le_lem_2088, ← matrix_linear_le_lem_662]; exact hc
    have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w t = 1 := by
      unfold matrix_linear_eq_of_mvpoly_poly_lem_4
      rw [t0, t1, t2, matrix_linear_le_lem_2088, hnA, ← h0, ← matrix_linear_le_lem_662, max_eq_left (hle 3), max_eq_right (hle 2), min_self,
          div_self h_ne_zero_hyp_1368]
    have hT := (combinatorics_graph_ne_zero_lem_308 D w δ t).2 he mvpoly_poly_supp_mem_lem_114 (by rw [hnA, ← h0]; exact h_ne_zero_hyp_1368)
    rw [h_step_hyp_46726] at hT
    have matrix_linear_exists_lem_288 : (∏ i, t i) = ∏ i, v i := by
      simp only [h_step_hyp_45322, coreArithmeticDef_2112, Function.comp]; exact Equiv.prod_comp _ v
    have hjs := (combinatorics_graph_ne_zero_lem_308 D w δ t).1
    rw [combinatorics_graph_eq_lem_1430 D w δ t hnt (by rw [t0, hnA, h0])] at hjs
    have h_le_hyp_1668 := prod_eq_lem_550 D w δ (v := t)
      (fun i => by simp only [h_step_hyp_45322, coreArithmeticDef_2112, Function.comp]; exact coeff_ne_zero_of_val_lem _)
      (by rw [t0, hnA, h0])
    rw [matrix_linear_exists_lem_288, t0, t1, t2, matrix_linear_le_lem_2088] at h_le_hyp_1668
    have hx : v 1 / v 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
    have hy : v 2 / v 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)
    have hinv := combinatorics_graph_le_lem_1406 D ap h_ne_zero_hyp_556 hx hy
    have e1 : (v 1 / v 3)⁻¹ = v 3 / v 1 := inv_div _ _
    have e2 : v 2 / v 3 * (v 3 / v 1) = v 2 / v 1 := by
      have := coeff_ne_zero_of_val_lem 3; field_simp
    rw [e1, e2] at hinv
    have h_le_hyp_950 : w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 2 / v 3)) ≤
        max (w (combinatoricsGraphDef_306 D δ (v 3 / v 1) (v 2 / v 1))) (max (w (artinGaloisDef_26 D (v 1 / v 3))) (w (artinGaloisDef_26 D (v 2 / v
            1)))) := by
      have e : combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 2 / v 3) =
          (combinatoricsGraphDef_306 D δ (v 3 / v 1) (v 2 / v 1) + combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 2 / v 3)) - combinatoricsGraphDef_306 D δ (v 3 / v 1)
                   (v 2 / v 1) := by
        ring
      rw [e]
      exact (w.map_sub _ _).trans (max_le (hinv.trans (le_max_right _ _)) (le_max_left _ _))
    rw [hR]
    refine ⟨(combinatorics_graph_le_lem_2998 h_le_hyp_170).trans hT, (combinatorics_graph_le_lem_2998 h_le_hyp_5974).trans hT, ?_⟩
    rcases le_max_iff.mp h_le_hyp_950 with h | h
    · refine (pow_le_pow_left' (combinatorics_graph_le_lem_514 w _ _ h) 7).trans ?_
      rw [h_le_hyp_1668, h_step_hyp_13240]; exact hjs
    rcases le_max_iff.mp h with h | h
    · refine (pow_le_pow_left' (combinatorics_graph_le_lem_514 w _ _ h) 7).trans ?_
      rw [h_le_hyp_12564]; exact (combinatorics_graph_le_lem_2998 h_le_hyp_170).trans hT
    · refine (pow_le_pow_left' (combinatorics_graph_le_lem_514 w _ _ h) 7).trans ?_
      rw [h_eq_hyp_1450]; exact (combinatorics_graph_le_lem_2998 h_le_hyp_12764).trans hT

theorem combinatorics_graph_le_lem_2420 {F : Type} [Field F] (w : Valuation F Γ) {X z P a : F} (ha : a ≠ 0)
    (h : w X ≤ w 2 * w z ^ 2) :
    w (P ^ 2 * (X / a) ^ 7 / a) ≤ w 2 ^ 7 * w (P ^ 2 * z ^ 14 / a ^ 8) := by
  have e : P ^ 2 * (X / a) ^ 7 / a = P ^ 2 * X ^ 7 / a ^ 8 := by field_simp
  rw [e]
  simp only [map_div₀, map_mul, map_pow]
  calc w P ^ 2 * w X ^ 7 / w a ^ 8 ≤ w P ^ 2 * (w 2 * w z ^ 2) ^ 7 / w a ^ 8 := by
        gcongr
        all_goals exact zero_le'
    _ = w 2 ^ 7 * (w P ^ 2 * w z ^ 14 / w a ^ 8) := by
        rw [mul_pow, ← pow_mul, show 2 * 7 = 14 from rfl, mul_div_assoc, mul_div_assoc,
            mul_div_assoc,
          mul_left_comm]

theorem combinatorics_graph_prop_lem_454 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (hN : IsPrimeSpectrumIdealNormIdealExistsPred34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (polynomial_rings_eq_lem_1442 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0) (hq : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : MatrixLinearExpansionNs D (S.w d) (u ∘ σ)) (h_eq_hyp_8490 : ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 (u ∘ σ)) (core_arithmetic_eq_lem_7230 : (∀ i, ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i (u ∘ σ))))
    (h_deriv_hyp_28 : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 0) = norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ)) :
    nu_2 S.polynomial_rings_lt_lem_158 u ((complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (combinatoricsGraphDef_90 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.polynomial_rings_lt_lem_158 2 ^ 49 * PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
  have core_arithmetic_eq_lem_15176 := combinatorics_graph_prop_lem_1240 hu σ
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    intro h0; apply h; rw [map_ofNat, map_zero]; exact h0
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have h_step_hyp_47996 := combinatorics_graph_le_lem_1880 S d core_arithmetic_eq_lem_15176 h1
  have h_norm_lt_hyp_26 := combinatorics_graph_prop_lem_1102 hA D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d (u ∘ σ) core_arithmetic_eq_lem_15176 h1 h_ne_zero_hyp_556
  have supp_coeff_le_of_mvpoly_poly_lem_80 := prod_prop_lem_2 hS D S.polynomial_rings_lt_lem_158 S.δ0 q0 h2 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442 core_arithmetic_eq_lem_15176 h_ne_zero_hyp_556 h_deriv_hyp_28 h_step_hyp_47996.2.2 h_step_hyp_47996.2.1
      h_step_hyp_47996.1 core_arithmetic_eq_lem_7230
  have h_eq_hyp_1778 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ σ) :=
    ((hS K F D u hu S.polynomial_rings_lt_lem_158 S.δ0 q0 h2 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442).2.1 σ).symm
  set v := u ∘ σ with h_step_hyp_52626
  have coeff_ne_zero_of_val_lem := core_arithmetic_eq_lem_15176.ne
  have hx : v 1 / v 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have hy : v 2 / v 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)
  have log_height_finrank_log_le_lem_8 : size D S.polynomial_rings_lt_lem_158 S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤
      max (S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (v 1 / v 3) (v 2 / v 3))) (max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 1 / v 3))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D
          (v 2 / v 3)))) := by
    unfold size
    rw [neg_div, neg_div, combinatorics_graph_eq_lem_1038, combinatorics_graph_eq_lem_1038]
    refine max_le ?_ (le_max_right _ _)
    have hj := combinatorics_graph_le_lem_860 D S.matrix_linear_eq_lem_1908 h_ne_zero_hyp_556 hx hy
    have e : combinatoricsGraphDef_306 D S.δ0 (-(v 1 / v 3)) (-(v 2 / v 3)) =
        (combinatoricsGraphDef_306 D S.δ0 (-(v 1 / v 3)) (-(v 2 / v 3)) - combinatoricsGraphDef_306 D S.δ0 (v 1 / v 3) (v 2 / v 3)) +
          combinatoricsGraphDef_306 D S.δ0 (v 1 / v 3) (v 2 / v 3) := by ring
    rw [e]
    exact (S.polynomial_rings_lt_lem_158.map_add _ _).trans (max_le (hj.trans (le_max_right _ _)) (le_max_left _ _))
  have hpu : (∏ i, u i) = ∏ i, v i := (Equiv.prod_comp σ u).symm
  have hu0 : u 0 = v 0 := by rw [h_step_hyp_52626, Function.comp, hσ]
  have hfin : ∀ z : F, size D S.polynomial_rings_lt_lem_158 S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤ S.polynomial_rings_lt_lem_158 z →
      S.polynomial_rings_lt_lem_158 ((∏ i, v i) ^ 2 * z ^ 14 / v 0 ^ 8) ^ 7 ≤ PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 v →
      nu_2 S.polynomial_rings_lt_lem_158 u ((complexAnalyticDef_2 D S.δ0 q0 v / v 0) - (combinatoricsGraphDef_90 D (S.δ d) (q d) v / v 0)) ≤
        S.polynomial_rings_lt_lem_158 2 ^ 49 * PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    intro z hz hG
    unfold nu_2
    rw [hpu, hu0, ← sub_div, h_eq_hyp_1778]
    have hX : S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D S.δ0 q0 v - combinatoricsGraphDef_90 D (S.δ d) (q d) v) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 z ^ 2 :=
      h_norm_lt_hyp_26.trans (by gcongr)
    calc S.polynomial_rings_lt_lem_158 ((∏ i, v i) ^ 2 * ((complexAnalyticDef_2 D S.δ0 q0 v - combinatoricsGraphDef_90 D (S.δ d) (q d) v) / v 0) ^ 7 / v 0) ^ 7
        ≤ (S.polynomial_rings_lt_lem_158 2 ^ 7 * S.polynomial_rings_lt_lem_158 ((∏ i, v i) ^ 2 * z ^ 14 / v 0 ^ 8)) ^ 7 :=
          pow_le_pow_left' (combinatorics_graph_le_lem_2420 S.polynomial_rings_lt_lem_158 (coeff_ne_zero_of_val_lem 0) hX) 7
      _ = S.polynomial_rings_lt_lem_158 2 ^ 49 * S.polynomial_rings_lt_lem_158 ((∏ i, v i) ^ 2 * z ^ 14 / v 0 ^ 8) ^ 7 := by rw [mul_pow, ← pow_mul]
      _ ≤ S.polynomial_rings_lt_lem_158 2 ^ 49 * PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 v := by gcongr
  rcases le_max_iff.mp log_height_finrank_log_le_lem_8 with h | h
  · exact hfin _ h supp_coeff_le_of_mvpoly_poly_lem_80.2.2
  rcases le_max_iff.mp h with h | h
  · exact hfin _ h supp_coeff_le_of_mvpoly_poly_lem_80.1
  · exact hfin _ h supp_coeff_le_of_mvpoly_poly_lem_80.2.1

namespace CombinatoricsGraphNs1034

def PolynomialRingsNs606 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  v 0 * complexAnalyticDef_2 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + artinGaloisDef_26 D (v 1 / v 3) * artinGaloisDef_1432 D v / v 2

def P {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (v : Fin 4 → F) : Γ :=
  max (w (artinGaloisDef_26 D (v 1 / v 3)) * max (w (v 0) / w (v 3) * w (artinGaloisDef_26 D (v 1 / v 3))) (w (artinGaloisDef_26 D (v 0 / v 1))))
    (w (v 0) / w (v 3) * max (w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 1))) (max (w (artinGaloisDef_26 D (v 0 / v 1))) (w (artinGaloisDef_26 D (v 1 / v 3)))) ^ 2)

def B {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F)
    (v : Fin 4 → F) : Γ :=
  max (max (w (artinGaloisDef_26 D (v 1 / v 3)) * w (artinGaloisDef_26 D (v 0 / v 1))) (w (artinGaloisDef_26 D (v 1 / v 3)) * w (artinGaloisDef_26 D (v 2 / v 3))))
    (max (w (v 0) / w (v 3) * max (w (artinGaloisDef_26 D (v 0 / v 1))) (w (artinGaloisDef_26 D (v 1 / v 3))) ^ 2) (w (v 3 * PolynomialRingsNs606 D δ q v)))

def abelian_heights_eq_lem_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  sum_eq_lem_32 D δ q (-v 1 / v 3) (-v 0 / v 3) - 2 * artinGaloisDef_26 D (-v 1 / v 3) ^ 2 - sum_eq_lem_32 D δ q (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1)

def e2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  (1 + -(v 0 + v 1) / v 1) ^ 2 * sum_eq_lem_32 D δ q (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1) -
    (-(v 0 + v 1) / v 1) ^ 2 * sum_eq_lem_32 D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) -
    -(v 0 + v 1) / v 1 * artinGaloisDef_26 D (-v 1 / v 3) * (artinGaloisDef_26 D (-(v 0 + v 1) / v 1) - artinGaloisDef_26 D (-v 1 / v 3))

def matrix_linear_eq_lem_9940 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  sum_eq_lem_32 D δ q (-v 1 / v 3) ((v 0 + v 1) / v 3) - sum_eq_lem_32 D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) - artinGaloisDef_26 D (-v 1 / v 3) ^ 2

def ideal_exists_of_prime_lem {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Fin 4 → F) : F :=
  2 * artinGaloisDef_26 D (v 1 / v 3) * (-v 1 / v 3 * artinGaloisDef_26 D (v 1 / v 3) - (1 + (v 0 + v 1) / v 3) * artinGaloisDef_26 D (v 0 / v 1))

theorem combinatorics_graph_prop_lem_522 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F}
    (hu : CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) : CoreArithmeticOneNs D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_eq_lem_4244 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (E : F) : nu_2 w (u ∘ σ) E = nu_2 w u E := by
  unfold nu_2
  rw [show (∏ i, (u ∘ σ) i) = ∏ i, u i from Equiv.prod_comp σ u]
  simp [hσ]

theorem combinatorics_graph_eq_of_sum_lem_32 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (hs : ∑ i, v i = 0)
    (h3 : v 3 ≠ 0) (h23 : w (v 2) = w (v 3)) : w (1 + (v 0 + v 1) / v 3) = 1 := by
  have hs' : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hs
  have e : 1 + (v 0 + v 1) / v 3 = -(v 2 / v 3) := by
    field_simp
    linear_combination hs'
  rw [e, Valuation.map_neg, map_div₀, h23, div_self]
  exact (Valuation.ne_zero_iff w).2 h3

theorem combinatorics_graph_le_lem_3116 {F : Type} [Field F] (w : Valuation F Γ) (X Y c : F) (hc : c ≠ 0)
    (hX : w X ≤ w c) : w (X * Y / c) ≤ w Y := by
  rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc)),
    mul_comm (w Y)]
  gcongr

theorem combinatorics_graph_eq_zero_lem_66 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have hm := hap.mul
  have ha := hap.add
  simp only [Nat.cast_ofNat] at hm ha
  have h0 : δ 0 = 0 := by
    have := hm 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have := hm 1 1
    simp only [mul_one, one_mul, map_one] at this
    have e : δ 1 = -(δ 1 - δ 1 - δ 1) := by ring
    rw [e, Valuation.map_neg]
    exact this
  refine ⟨h0, h1, ?_⟩
  have := ha 1 (-1)
  simp only [add_neg_cancel, h0, map_one, Valuation.map_neg, max_self, mul_one] at this
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  exact this

theorem combinatorics_graph_ne_zero_lem_94 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) :
    (∀ g h : F, g ≠ 0 → h ≠ 0 → w (combinatoricsGraphDef_306 D δ (-g) h - combinatoricsGraphDef_306 D δ g h) ≤ w (artinGaloisDef_26 D h)) ∧
    (∀ g g' h : F, g ≠ 0 → g' ≠ 0 → h ≠ 0 → w (combinatoricsGraphDef_306 D δ (g * g') h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g' h) ≤ w (artinGaloisDef_26 D h)) ∧
    (∀ g h : F, g ≠ 0 → 1 + g ≠ 0 → h ≠ 0 → w g ≤ 1 →
      w ((1 + g) * combinatoricsGraphDef_306 D δ (1 + g) h - g * combinatoricsGraphDef_306 D δ g h) ≤ w (artinGaloisDef_26 D h)) ∧
    (∀ g h : F, combinatoricsGraphDef_306 D δ g h = -combinatoricsGraphDef_306 D δ h g) := by
  obtain ⟨_, h1, hm1⟩ := combinatorics_graph_eq_zero_lem_66 w δ hap
  have hm := hap.mul
  have ha := hap.add
  simp only [Nat.cast_ofNat] at hm ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g h hg hh
    by_cases h_eq_hyp_3140 : (2 : F) = 0
    · simp [combinatoricsGraphDef_306, h_eq_hyp_3140]
    have e : combinatoricsGraphDef_306 D δ (-g) h - combinatoricsGraphDef_306 D δ g h = -(δ (-g) + δ g) * artinGaloisDef_26 D h / (2 * g) := by
      unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
      rw [map_neg]
      field_simp
      ring
    rw [e]
    refine combinatorics_graph_le_lem_3116 w _ _ _ (mul_ne_zero h_eq_hyp_3140 hg) ?_
    have e2 : -(δ (-g) + δ g) = -((δ (-1 * g) - -1 * δ g - g * δ (-1)) + g * δ (-1)) := by
      rw [neg_one_mul]
      ring
    rw [e2, Valuation.map_neg, map_mul]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · exact (hm (-1) g).trans_eq (by simp)
    · rw [map_mul, mul_comm]
      gcongr
  · intro g g' h hg hg' hh
    by_cases h_eq_hyp_3140 : (2 : F) = 0
    · simp [combinatoricsGraphDef_306, h_eq_hyp_3140]
    have e : combinatoricsGraphDef_306 D δ (g * g') h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g' h =
        (δ (g * g') - g * δ g' - g' * δ g) * artinGaloisDef_26 D h / (2 * g * g') := by
      unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
      simp only [Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e]
    refine combinatorics_graph_le_lem_3116 w _ _ _ (mul_ne_zero (mul_ne_zero h_eq_hyp_3140 hg) hg') ?_
    rw [map_mul, map_mul, mul_assoc]
    exact hm g g'
  · intro g h hg hg1 hh h_step_hyp_20044
    by_cases h_eq_hyp_3140 : (2 : F) = 0
    · simp [combinatoricsGraphDef_306, h_eq_hyp_3140]
    have e : (1 + g) * combinatoricsGraphDef_306 D δ (1 + g) h - g * combinatoricsGraphDef_306 D δ g h = (δ (1 + g) - δ g) * artinGaloisDef_26 D h / 2 := by
      unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
      simp only [map_add, Derivation.map_one_eq_zero, zero_add]
      field_simp
      ring
    rw [e]
    refine combinatorics_graph_le_lem_3116 w _ _ _ h_eq_hyp_3140 ?_
    have e2 : δ (1 + g) - δ g = (δ (1 + g) - δ 1 - δ g) + δ 1 := by ring
    rw [e2]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ h1)
    have := ha 1 g
    rw [map_one, max_eq_left h_step_hyp_20044, mul_one] at this
    exact this
  · intro g h
    unfold combinatoricsGraphDef_306 symbol
    ring

theorem combinatorics_graph_eq_lem_546 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (hl : matrixLinearDef_900 a = matrixLinearDef_900 b) (h_abs_le_hyp_136 : IsPolynomialRingsIffPred48 a = 0)
    (h_eq_hyp_9796 : IsPolynomialRingsIffPred48 b = 0) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl h_abs_le_hyp_136 h_eq_hyp_9796
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)

theorem combinatorics_graph_eq_lem_4288 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D)
    (d : S.Dir) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : ∀ i, v i ≠ 0) (h1 : MatrixLinearExpansionNs D (S.w d) v) : S.polynomial_rings_lt_lem_158 (v 0) = S.polynomial_rings_lt_lem_158 (v 1) := by
  unfold MatrixLinearExpansionNs at h1
  have hd : S.w d (v 0) = S.w d (v 1) := by
    by_contra coeff_ne_zero_of_val_lem
    have h := h1.2.1
    rw [Valuation.map_add_of_distinct_val (S.w d) coeff_ne_zero_of_val_lem] at h
    exact absurd h (not_lt.2 (le_max_right _ _))
  apply combinatorics_graph_eq_lem_546
  · exact (Valuation.ne_zero_iff _).2 (core_arithmetic_eq_lem_15176 0)
  · exact (Valuation.ne_zero_iff _).2 (core_arithmetic_eq_lem_15176 1)
  · rw [← S.size d, ← S.size d, hd]
  · exact S.prop_fld_810 _
  · exact S.prop_fld_810 _

theorem combinatorics_graph_eq_lem_4996 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    artinGaloisDef_26 D (x / y) = D x / x - D y / y := by
  unfold artinGaloisDef_26
  rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_5654 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F)
    (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v) :
    v 3 * (PolynomialRingsNs606 D δ q v - combinatoricsGraphDef_90 D δ q v / v 0) * (1 + (v 0 + v 1) / v 3) ^ 2 =
      ideal_exists_of_prime_lem D v + -v 0 / v 1 * (-v 1 / v 3) * abelian_heights_eq_lem_14 D δ q v + -v 1 / v 3 * e2 D δ q v / (-v 0 / v 1) -
        (-(v 0 + v 1) / v 1) ^ 2 * (-v 1 / v 3) * matrix_linear_eq_lem_9940 D δ q v / (-v 0 / v 1) := by
  obtain ⟨heq, coeff_ne_zero_of_val_lem, hoff, -⟩ := core_arithmetic_eq_lem_15176
  have h0 := coeff_ne_zero_of_val_lem 0
  have h1 := coeff_ne_zero_of_val_lem 1
  have h2 := coeff_ne_zero_of_val_lem 2
  have h3 := coeff_ne_zero_of_val_lem 3
  have matrix_linear_le_lem_662 : v 0 + v 1 ≠ 0 := hoff 0 1 (by decide)
  have hs : v 2 = -(v 0 + v 1 + v 3) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  unfold PolynomialRingsNs606 complexAnalyticDef_2 combinatoricsGraphDef_90 artinGaloisDef_1432 abelian_heights_eq_lem_14 e2 matrix_linear_eq_lem_9940 ideal_exists_of_prime_lem
  simp only [Function.comp_apply, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2),
    Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 2)]
  generalize sum_eq_lem_32 D δ q (-v 1 / v 3) (-v 0 / v 3) = f1
  generalize sum_eq_lem_32 D δ q (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1) = f2
  generalize sum_eq_lem_32 D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) = linear_recurrence_eq_lem_228
  generalize sum_eq_lem_32 D δ q (-v 1 / v 3) ((v 0 + v 1) / v 3) = linear_recurrence_eq_lem_836
  rw [combinatorics_graph_eq_lem_4996 D h1 h3, combinatorics_graph_eq_lem_4996 D (neg_ne_zero.2 h1) h3,
    combinatorics_graph_eq_lem_4996 D h0 h1, combinatorics_graph_eq_lem_4996 D h2 h3, combinatorics_graph_eq_lem_4996 D matrix_linear_le_lem_662 h3,
    combinatorics_graph_eq_lem_4996 D (neg_ne_zero.2 matrix_linear_le_lem_662) h1]
  have h_ne_zero_hyp_786 : v 0 + v 1 + v 3 ≠ 0 := by
    intro h
    exact h2 (by rw [hs, h, neg_zero])
  rw [hs]
  simp only [map_neg, map_add]
  generalize D (v 0) = d0
  generalize D (v 1) = d1
  generalize D (v 3) = d3
  generalize v 0 = a at *
  generalize v 1 = b at *
  generalize v 3 = c at *
  have hbc : c + (a + b) ≠ 0 := by rwa [add_comm]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_5944 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : sum_eq_lem_32 D δ q g h = sum_eq_lem_32 D δ q h g := by
  unfold sum_eq_lem_32 combinatoricsGraphDef_306 symbol
  ring

theorem combinatorics_graph_eq_lem_4832 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : artinGaloisDef_26 D (-g) = artinGaloisDef_26 D g := by
  simp [artinGaloisDef_26, neg_div_neg_eq]

theorem combinatorics_graph_eq_lem_534 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g g' : F) (hg : g ≠ 0) (hg' : g' ≠ 0) : artinGaloisDef_26 D (g * g') = artinGaloisDef_26 D g + artinGaloisDef_26 D g' := by
  simp only [artinGaloisDef_26, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_le_lem_508 {F : Type} [Field F] (w : Valuation F Γ) (a b c d : F) (m : Γ)
    (ha : w a ≤ m) (hb : w b ≤ m) (hc : w c ≤ m) (hd : w d ≤ m) : w (a + b + c + d) ≤ m :=
  (w.map_add _ _).trans (max_le ((w.map_add _ _).trans
    (max_le ((w.map_add _ _).trans (max_le ha hb)) hc)) hd)

theorem combinatorics_graph_le_lem_1226 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ)
    (U : F) (hU : U ≠ 0) : w (combinatoricsGraphDef_306 D δ (-1) U) ≤ w (artinGaloisDef_26 D U) := by
  have matrix_eq_zero_lem_168 := (combinatorics_graph_ne_zero_lem_94 D w δ h2 hap).1 1 U one_ne_zero hU
  have e : combinatoricsGraphDef_306 D δ 1 U = δ 1 / 2 * artinGaloisDef_26 D U := by
    simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, Derivation.map_one_eq_zero]
    ring
  have h1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one, Nat.cast_ofNat] at this
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
  have h3 : w (combinatoricsGraphDef_306 D δ 1 U) ≤ w (artinGaloisDef_26 D U) := by
    rw [e, map_mul, map_div₀]
    calc w (δ 1) / w 2 * w (artinGaloisDef_26 D U) ≤ 1 * w (artinGaloisDef_26 D U) := by
          gcongr
          exact div_le_one_of_le₀ h1 zero_le
      _ = w (artinGaloisDef_26 D U) := one_mul _
  calc w (combinatoricsGraphDef_306 D δ (-1) U) = w ((combinatoricsGraphDef_306 D δ (-1) U - combinatoricsGraphDef_306 D δ 1 U) + combinatoricsGraphDef_306 D δ 1 U) := by ring_nf
    _ ≤ max _ _ := w.map_add _ _
    _ ≤ w (artinGaloisDef_26 D U) := max_le matrix_eq_zero_lem_168 h3

theorem combinatorics_graph_le_lem_2232 (hL : CoreArithmeticNs134) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q)
    (matrix_linear_le_lem_662 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (h_ne_zero_hyp_410 : w (v 0) < w (v 3)) :
    w (-v 0 / v 1 * (-v 1 / v 3) * abelian_heights_eq_lem_14 D δ q v) ≤ w 2 * P D w δ v := by
  have hl := hL K F D v core_arithmetic_eq_lem_15176 w δ q h2 hap hq
  have matrix_eq_zero_lem_168 := combinatorics_graph_ne_zero_lem_94 D w δ h2 hap
  have h0 := core_arithmetic_eq_lem_15176.ne 0
  have h1 := core_arithmetic_eq_lem_15176.ne 1
  have h3 := core_arithmetic_eq_lem_15176.ne 3
  have hU : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hA : -v 0 / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h0) h1
  have hAU : -v 0 / v 1 * (-v 1 / v 3) ≠ 0 := mul_ne_zero hA hU
  have eA : 1 + -(v 0 + v 1) / v 1 = -v 0 / v 1 := by
    field_simp
    ring
  have eB : -v 0 / v 3 = -1 * (-v 0 / v 1 * (-v 1 / v 3)) := by
    field_simp
  have hcU : artinGaloisDef_26 D (-v 1 / v 3) = artinGaloisDef_26 D (v 1 / v 3) := by
    rw [neg_div, combinatorics_graph_eq_lem_4832]
  have h_step_hyp_61688 : artinGaloisDef_26 D (-v 0 / v 1) = artinGaloisDef_26 D (v 0 / v 1) := by
    rw [neg_div, combinatorics_graph_eq_lem_4832]
  obtain ⟨M, hM⟩ : ∃ M : Γ, M = max (w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 1)))
      (max (w (artinGaloisDef_26 D (v 0 / v 1))) (w (artinGaloisDef_26 D (v 1 / v 3)))) := ⟨_, rfl⟩
  have val_fld_5000 : w (artinGaloisDef_26 D (-v 1 / v 3)) ≤ M := by
    rw [hcU, hM]
    exact le_max_of_le_right (le_max_right _ _)
  have h_mem_hyp_2498 : w (artinGaloisDef_26 D (-v 0 / v 1)) ≤ M := by
    rw [h_step_hyp_61688, hM]
    exact le_max_of_le_right (le_max_left _ _)
  have h_step_hyp_31540 : w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 1)) ≤ M := by
    rw [hM]
    exact le_max_left _ _
  have h_step_hyp_8858 : w (combinatoricsGraphDef_306 D δ (-v 0 / v 1) (-v 1 / v 3)) ≤ M := by
    have s1 := matrix_eq_zero_lem_168.1 (v 1 / v 3) (-v 0 / v 1) (div_ne_zero h1 h3) hA
    have s2 := matrix_eq_zero_lem_168.1 (v 0 / v 1) (v 1 / v 3) (div_ne_zero h0 h1) (div_ne_zero h1 h3)
    have s2' : w (combinatoricsGraphDef_306 D δ (-v 0 / v 1) (v 1 / v 3) - combinatoricsGraphDef_306 D δ (v 0 / v 1) (v 1 / v 3)) ≤ M := by
      rw [neg_div]
      refine s2.trans ?_
      rw [hM]
      exact le_max_of_le_right (le_max_right _ _)
    have s1' : w (combinatoricsGraphDef_306 D δ (-v 1 / v 3) (-v 0 / v 1) - combinatoricsGraphDef_306 D δ (v 1 / v 3) (-v 0 / v 1)) ≤ M := by
      rw [neg_div (v 3) (v 1)]
      exact s1.trans h_mem_hyp_2498
    rw [matrix_eq_zero_lem_168.2.2.2, Valuation.map_neg]
    calc w (combinatoricsGraphDef_306 D δ (-v 1 / v 3) (-v 0 / v 1))
        = w ((combinatoricsGraphDef_306 D δ (-v 1 / v 3) (-v 0 / v 1) - combinatoricsGraphDef_306 D δ (v 1 / v 3) (-v 0 / v 1)) +
            combinatoricsGraphDef_306 D δ (v 1 / v 3) (-v 0 / v 1)) := by rw [sub_add_cancel]
      _ ≤ max _ _ := w.map_add _ _
      _ ≤ M := by
        refine max_le s1' ?_
        rw [matrix_eq_zero_lem_168.2.2.2, Valuation.map_neg]
        calc w (combinatoricsGraphDef_306 D δ (-v 0 / v 1) (v 1 / v 3))
            = w ((combinatoricsGraphDef_306 D δ (-v 0 / v 1) (v 1 / v 3) - combinatoricsGraphDef_306 D δ (v 0 / v 1) (v 1 / v 3)) +
                combinatoricsGraphDef_306 D δ (v 0 / v 1) (v 1 / v 3)) := by rw [sub_add_cancel]
          _ ≤ max _ _ := w.map_add _ _
          _ ≤ M := by
            refine max_le s2' ?_
            rw [matrix_eq_zero_lem_168.2.2.2, Valuation.map_neg]
            exact h_step_hyp_31540
  have hom1 : artinGaloisDef_26 D (-1 : F) = 0 := by simp [artinGaloisDef_26]
  have h_step_hyp_31472 : combinatoricsGraphDef_306 D δ (-v 1 / v 3) (-v 1 / v 3) = 0 := by simp [combinatoricsGraphDef_306, symbol]
  have hs1 : size D w δ (-1) (-v 1 / v 3) ≤ M := by
    unfold size
    rw [hom1, map_zero]
    exact max_le ((combinatorics_graph_le_lem_1226 D w δ h2 hap _ hU).trans val_fld_5000) (max_le zero_le val_fld_5000)
  have det_eq_lem_132 : size D w δ (-v 0 / v 1) (-v 1 / v 3) ≤ M :=
    max_le h_step_hyp_8858 (max_le h_mem_hyp_2498 val_fld_5000)
  have h_le_hyp_13608 : size D w δ (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3) ≤ M := by
    unfold size
    have t := matrix_eq_zero_lem_168.2.1 (-v 0 / v 1) (-v 1 / v 3) (-v 1 / v 3) hA hU hU
    rw [h_step_hyp_31472, sub_zero] at t
    refine max_le ?_ (max_le ?_ val_fld_5000)
    · calc w (combinatoricsGraphDef_306 D δ (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3))
          = w ((combinatoricsGraphDef_306 D δ (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3) -
                combinatoricsGraphDef_306 D δ (-v 0 / v 1) (-v 1 / v 3)) +
              combinatoricsGraphDef_306 D δ (-v 0 / v 1) (-v 1 / v 3)) := by rw [sub_add_cancel]
        _ ≤ max _ _ := w.map_add _ _
        _ ≤ M := max_le (t.trans val_fld_5000) h_step_hyp_8858
    · rw [combinatorics_graph_eq_lem_534 D _ _ hA hU]
      exact (w.map_add _ _).trans (max_le h_mem_hyp_2498 val_fld_5000)
  have h_le_hyp_1842 : size D w δ (-v 1 / v 3) (-v 1 / v 3) ≤ M := by
    unfold size
    rw [h_step_hyp_31472, map_zero]
    exact max_le zero_le (max_le val_fld_5000 val_fld_5000)
  have T1 := (hl (-1) (-v 1 / v 3) (-v 0 / v 1 * (-v 1 / v 3)) (neg_ne_zero.2 one_ne_zero) hU hAU).1
  have MatrixLinearNs352 := (hl (-v 0 / v 1) (-v 1 / v 3) (-v 1 / v 3) hA hU hU).1
  have h_eq_hyp_7850 := (hl 1 (-v 1 / v 3) 1 one_ne_zero hU one_ne_zero).2
  have mono : ∀ a : Γ, a ≤ M → w 2 * a ^ 2 ≤ w 2 * M ^ 2 :=
    fun a ha => mul_le_mul_right (pow_le_pow_left' ha 2) _
  have he1 : abelian_heights_eq_lem_14 D δ q v =
      (sum_eq_lem_32 D δ q (-1 * (-v 0 / v 1 * (-v 1 / v 3))) (-v 1 / v 3) - sum_eq_lem_32 D δ q (-1) (-v 1 / v 3) -
          sum_eq_lem_32 D δ q (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3)) +
        (sum_eq_lem_32 D δ q (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3) -
          sum_eq_lem_32 D δ q (-v 0 / v 1) (-v 1 / v 3) -
          sum_eq_lem_32 D δ q (-v 1 / v 3) (-v 1 / v 3)) +
        (sum_eq_lem_32 D δ q (-1) (-v 1 / v 3) - artinGaloisDef_26 D (-v 1 / v 3) ^ 2) +
        (sum_eq_lem_32 D δ q (-v 1 / v 3) (-v 1 / v 3) - artinGaloisDef_26 D (-v 1 / v 3) ^ 2) := by
    unfold abelian_heights_eq_lem_14
    rw [eA, eB, combinatorics_graph_eq_lem_5944 D δ q (-v 1 / v 3) (-1 * (-v 0 / v 1 * (-v 1 / v 3))),
      combinatorics_graph_eq_lem_5944 D δ q (-v 1 / v 3) (-v 0 / v 1)]
    ring
  have he : w (abelian_heights_eq_lem_14 D δ q v) ≤ w 2 * M ^ 2 := by
    rw [he1]
    exact combinatorics_graph_le_lem_508 w _ _ _ _ _ (T1.trans (mono _ (max_le hs1 h_le_hyp_13608)))
      (MatrixLinearNs352.trans (mono _ (max_le det_eq_lem_132 h_le_hyp_1842))) (h_eq_hyp_7850.1.trans (mono _ val_fld_5000)) (h_eq_hyp_7850.2.1.trans (mono _ val_fld_5000))
  have hρ : w (-v 0 / v 1 * (-v 1 / v 3)) = w (v 0) / w (v 3) := by
    rw [map_mul, map_div₀, map_div₀, Valuation.map_neg, Valuation.map_neg, matrix_linear_le_lem_662,
      div_self ((Valuation.ne_zero_iff w).2 h1), one_mul]
  rw [Valuation.map_mul w (-v 0 / v 1 * (-v 1 / v 3)), hρ]
  unfold P
  rw [← hM]
  calc w (v 0) / w (v 3) * w (abelian_heights_eq_lem_14 D δ q v) ≤ w (v 0) / w (v 3) * (w 2 * M ^ 2) :=
        mul_le_mul_right he _
    _ = w 2 * (w (v 0) / w (v 3) * M ^ 2) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_right (le_max_right _ _) _

theorem combinatorics_graph_eq_lem_5972 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : artinGaloisDef_26 D (-g) = artinGaloisDef_26 D g := by
  simp [artinGaloisDef_26, neg_div_neg_eq]

theorem combinatorics_graph_le_lem_1652 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (g h : F) (hg : g ≠ 0)
    (hh : h ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (-g) (-h)) ≤ max (w (combinatoricsGraphDef_306 D δ g h)) (max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h))) := by
  obtain ⟨hJs, -, -, h_eq_hyp_1068⟩ := combinatorics_graph_ne_zero_lem_94 D w δ h2 hap
  have e1 := hJs g (-h) hg (neg_ne_zero.2 hh)
  have e2 := hJs h g hh hg
  rw [combinatorics_graph_eq_lem_5972] at e1
  have hsplit : combinatoricsGraphDef_306 D δ (-g) (-h) = (combinatoricsGraphDef_306 D δ (-g) (-h) - combinatoricsGraphDef_306 D δ g (-h))
      + (-(combinatoricsGraphDef_306 D δ (-h) g - combinatoricsGraphDef_306 D δ h g)) + combinatoricsGraphDef_306 D δ g h := by
    linear_combination h_eq_hyp_1068 g (-h) - h_eq_hyp_1068 g h
  rw [hsplit]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) (le_max_left _ _))
  · exact e1.trans ((le_max_right _ _).trans (le_max_right _ _))
  · rw [Valuation.map_neg]
    exact e2.trans ((le_max_left _ _).trans (le_max_right _ _))

theorem combinatorics_graph_le_lem_1560 (hL : CoreArithmeticNs134) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q)
    (matrix_linear_le_lem_662 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (h_ne_zero_hyp_410 : w (v 0) < w (v 3)) :
    w (ideal_exists_of_prime_lem D v) ≤ w 2 * P D w δ v ∧ w (-v 1 / v 3 * e2 D δ q v / (-v 0 / v 1)) ≤ w 2 * P D w δ v := by
  have coeff_ne_zero_of_val_lem := core_arithmetic_eq_lem_15176.ne
  have hv1 : v 1 ≠ 0 := coeff_ne_zero_of_val_lem 1
  have h_eq_hyp_8490 : v 1 / v 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have h_deriv_hyp_28 : v 0 / v 1 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1)
  have hw1 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem 1)
  have hU : w (-v 1 / v 3) = w (v 0) / w (v 3) := by rw [map_div₀, Valuation.map_neg, ← matrix_linear_le_lem_662]
  have hA1 : w (v 0 / v 1) = 1 := by rw [map_div₀, matrix_linear_le_lem_662, div_self hw1]
  have hA : w (-v 0 / v 1) = 1 := by rw [neg_div, Valuation.map_neg, hA1]
  have hunit := combinatorics_graph_eq_of_sum_lem_32 w v core_arithmetic_eq_lem_15176.eq (coeff_ne_zero_of_val_lem 3) h23
  have h_step_hyp_50862 : P D w δ v = max (w (artinGaloisDef_26 D (v 1 / v 3)) *
      max (w (v 0) / w (v 3) * w (artinGaloisDef_26 D (v 1 / v 3))) (w (artinGaloisDef_26 D (v 0 / v 1))))
      (w (v 0) / w (v 3) * max (w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (artinGaloisDef_26 D (v 0 / v 1))) (w (artinGaloisDef_26 D (v 1 / v 3)))) ^ 2) := rfl
  constructor
  · unfold ideal_exists_of_prime_lem
    rw [map_mul, map_mul, mul_assoc]
    refine mul_le_mul_right ?_ _
    have hx : w (-v 1 / v 3 * artinGaloisDef_26 D (v 1 / v 3)) = w (v 0) / w (v 3) * w (artinGaloisDef_26 D (v 1 / v 3)) := by
      rw [map_mul, hU]
    have hy : w ((1 + (v 0 + v 1) / v 3) * artinGaloisDef_26 D (v 0 / v 1)) = w (artinGaloisDef_26 D (v 0 / v 1)) := by
      rw [map_mul, hunit, one_mul]
    have hsub : w (-v 1 / v 3 * artinGaloisDef_26 D (v 1 / v 3) - (1 + (v 0 + v 1) / v 3) * artinGaloisDef_26 D (v 0 / v 1)) ≤
        max (w (v 0) / w (v 3) * w (artinGaloisDef_26 D (v 1 / v 3))) (w (artinGaloisDef_26 D (v 0 / v 1))) :=
      (w.map_sub _ _).trans (le_of_eq (by rw [hx, hy]))
    refine (mul_le_mul_right hsub _).trans ?_
    rw [h_step_hyp_50862]
    exact le_max_left _ _
  · have hg : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (coeff_ne_zero_of_val_lem 1)) (coeff_ne_zero_of_val_lem 3)
    have hh : -(v 0 + v 1) / v 1 ≠ 0 :=
      div_ne_zero (neg_ne_zero.2 (core_arithmetic_eq_lem_15176.off 0 1 (by decide))) (coeff_ne_zero_of_val_lem 1)
    have matrix_linear_le_lem_796 : 1 + -(v 0 + v 1) / v 1 = -(v 0 / v 1) := by
      field_simp
      ring
    have h_step_hyp_270 : w (-(v 0 + v 1) / v 1) ≤ 1 := by
      rw [show -(v 0 + v 1) / v 1 = -(v 0 / v 1) - 1 by field_simp; ring]
      refine (w.map_sub _ _).trans (max_le ?_ ?_)
      · rw [Valuation.map_neg, hA1]
      · rw [map_one]
    have hS := (hL K F D v core_arithmetic_eq_lem_15176 w δ q h2 hap hq (-v 1 / v 3) (-(v 0 + v 1) / v 1) (-v 1 / v 3)
      hg hh hg).2.2.2 h_step_hyp_270 (by rw [matrix_linear_le_lem_796, Valuation.map_neg, hA1])
    have hS' : w (e2 D δ q v) ≤ w 2 * max (w (combinatoricsGraphDef_306 D δ (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1)))
        (w (artinGaloisDef_26 D (-v 1 / v 3))) * w (artinGaloisDef_26 D (-v 1 / v 3)) := hS
    rw [matrix_linear_le_lem_796, neg_div, combinatorics_graph_eq_lem_5972] at hS'
    have matrix_eq_zero_lem_168 := combinatorics_graph_le_lem_1652 D w δ h2 hap (v 1 / v 3) (v 0 / v 1) h_eq_hyp_8490 h_deriv_hyp_28
    have zmodDef_48 : w (-v 1 / v 3 * e2 D δ q v / (-v 0 / v 1)) =
        w (v 0) / w (v 3) * w (e2 D δ q v) := by
      rw [map_div₀, map_mul, hU, hA, div_one]
    have hM1 : max (w (combinatoricsGraphDef_306 D δ (-(v 1 / v 3)) (-(v 0 / v 1)))) (w (artinGaloisDef_26 D (v 1 / v 3))) ≤
        max (w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 1)))
          (max (w (artinGaloisDef_26 D (v 0 / v 1))) (w (artinGaloisDef_26 D (v 1 / v 3)))) :=
      max_le (matrix_eq_zero_lem_168.trans (max_le (le_max_left _ _)
        (max_le ((le_max_right _ _).trans (le_max_right _ _))
          ((le_max_left _ _).trans (le_max_right _ _)))))
        ((le_max_right _ _).trans (le_max_right _ _))
    have hM2 : w (artinGaloisDef_26 D (v 1 / v 3)) ≤
        max (w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 1)))
          (max (w (artinGaloisDef_26 D (v 0 / v 1))) (w (artinGaloisDef_26 D (v 1 / v 3)))) :=
      (le_max_right _ _).trans (le_max_right _ _)
    rw [zmodDef_48, h_step_hyp_50862]
    refine (mul_le_mul_right (hS'.trans (mul_le_mul' (mul_le_mul_right hM1 _) hM2)) _).trans ?_
    refine le_of_eq_of_le ?_ (mul_le_mul_right (le_max_right _ _) _)
    rw [sq]
    ac_rfl

theorem combinatorics_graph_eq_lem_1640 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : sum_eq_lem_32 D δ q g h = sum_eq_lem_32 D δ q h g := by
  unfold sum_eq_lem_32 combinatoricsGraphDef_306 symbol
  ring

theorem combinatorics_graph_eq_lem_880 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : artinGaloisDef_26 D (-g) = artinGaloisDef_26 D g := by
  unfold artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_le_lem_3032 {F : Type} [Field F] (w : Valuation F Γ) (a b : F) :
    w a ≤ max (w (a - b)) (w b) := by
  simpa using w.map_add (a - b) b

theorem combinatorics_graph_le_lem_1152 (a b c X : Γ) (hb : a * b ≤ X) (hc : a * c ≤ X) :
    a * max b c ≤ X := by
  rcases max_choice b c with e | e <;> rw [e] <;> assumption

theorem combinatorics_graph_le_lem_3100 (hL : CoreArithmeticNs134) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q)
    (g U : F) (hg : g ≠ 0) (hU : U ≠ 0) :
    w (sum_eq_lem_32 D δ q U (g * U) - sum_eq_lem_32 D δ q U g - artinGaloisDef_26 D U ^ 2) ≤
      w 2 * max (size D w δ g U) (w (artinGaloisDef_26 D U)) ^ 2 := by
  obtain ⟨c1, -, matrix_linear_eq_lem_12938, -⟩ := hL K F D v core_arithmetic_eq_lem_15176 w δ q h2 hap hq g U U hg hU hU
  have h_step_hyp_31472 : size D w δ U U = w (artinGaloisDef_26 D U) := by
    simp only [size, combinatoricsGraphDef_306, symbol, sub_self, zero_div, map_zero, max_self]
    exact max_eq_right zero_le
  rw [h_step_hyp_31472] at c1
  have e : sum_eq_lem_32 D δ q U (g * U) - sum_eq_lem_32 D δ q U g - artinGaloisDef_26 D U ^ 2 =
      (sum_eq_lem_32 D δ q (g * U) U - sum_eq_lem_32 D δ q g U - sum_eq_lem_32 D δ q U U) +
        (sum_eq_lem_32 D δ q U U - artinGaloisDef_26 D U ^ 2) := by
    rw [combinatorics_graph_eq_lem_1640 D δ q U (g * U), combinatorics_graph_eq_lem_1640 D δ q U g]
    ring
  rw [e]
  refine (Valuation.map_add w _ _).trans (max_le c1 (matrix_linear_eq_lem_12938.trans ?_))
  gcongr
  exact le_max_right _ _

theorem combinatorics_graph_le_lem_1112 (hL : CoreArithmeticNs134) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q)
    (matrix_linear_le_lem_662 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (h_ne_zero_hyp_410 : w (v 0) < w (v 3)) :
    w ((-(v 0 + v 1) / v 1) ^ 2 * (-v 1 / v 3) * matrix_linear_eq_lem_9940 D δ q v / (-v 0 / v 1)) ≤ w 2 * P D w δ v := by
  have n0 := core_arithmetic_eq_lem_15176.ne 0
  have n1 := core_arithmetic_eq_lem_15176.ne 1
  have convexMeasureDef_106 := core_arithmetic_eq_lem_15176.ne 3
  have h_ne_hyp_146 : v 0 + v 1 ≠ 0 := core_arithmetic_eq_lem_15176.off 0 1 (by decide)
  obtain ⟨ConvexMeasureNs1344, -, CoreArithmeticNs2978, IsComplexAnalyticMemPred12⟩ := combinatorics_graph_ne_zero_lem_94 D w δ h2 hap
  have hb : (v 0 + v 1) / v 3 = (-(v 0 + v 1) / v 1) * (-v 1 / v 3) := by
    field_simp
  have hA1 : 1 + -(v 0 + v 1) / v 1 = -v 0 / v 1 := by
    field_simp
    ring
  have abelianHeightsDef_168 : -(v 0 + v 1) / v 1 = -v 0 / v 1 - 1 := by
    field_simp
    ring
  have combinatorics_graph_mem_lem_360 : -(v 0 + v 1) / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h_ne_hyp_146) n1
  have norm_le_lem : -v 0 / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 n0) n1
  have wittSubspaceDef_592 : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) convexMeasureDef_106
  have h_le_hyp_20 : v 0 / v 1 ≠ 0 := div_ne_zero n0 n1
  have h_ne_hyp_386 : v 1 / v 3 ≠ 0 := div_ne_zero n1 convexMeasureDef_106
  have abelianHeightsDef_260 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 n1
  have h_step_hyp_23128 : w (-v 0 / v 1) = 1 := by
    rw [map_div₀, Valuation.map_neg, matrix_linear_le_lem_662, div_self abelianHeightsDef_260]
  have abs_exists_lem_394 : w (-v 1 / v 3) = w (v 0) / w (v 3) := by
    rw [map_div₀, Valuation.map_neg, matrix_linear_le_lem_662]
  have mvpoly_poly_weighted_homog_le_lem_2 : w (-(v 0 + v 1) / v 1) ≤ 1 := by
    rw [abelianHeightsDef_168]
    refine (Valuation.map_sub w _ _).trans ?_
    rw [h_step_hyp_23128, map_one, max_self]
  have h_step_hyp_55954 : artinGaloisDef_26 D (-v 1 / v 3) = artinGaloisDef_26 D (v 1 / v 3) := by
    rw [neg_div, combinatorics_graph_eq_lem_880]
  have h_step_hyp_60324 : artinGaloisDef_26 D (-v 0 / v 1) = artinGaloisDef_26 D (v 0 / v 1) := by
    rw [neg_div, combinatorics_graph_eq_lem_880]
  have h_step_hyp_62096 : w (combinatoricsGraphDef_306 D δ (-v 0 / v 1) (-v 1 / v 3)) ≤ max (w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 1)))
      (max (w (artinGaloisDef_26 D (v 0 / v 1))) (w (artinGaloisDef_26 D (v 1 / v 3)))) := by
    rw [IsComplexAnalyticMemPred12, Valuation.map_neg, neg_div, neg_div]
    have a1 := ConvexMeasureNs1344 (v 1 / v 3) (-(v 0 / v 1)) h_ne_hyp_386 (neg_ne_zero.2 h_le_hyp_20)
    have a2 := ConvexMeasureNs1344 (v 0 / v 1) (v 1 / v 3) h_le_hyp_20 h_ne_hyp_386
    rw [combinatorics_graph_eq_lem_880] at a1
    have mvpoly_poly_eq_lem_1986 : w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (-(v 0 / v 1))) = w (combinatoricsGraphDef_306 D δ (-(v 0 / v 1)) (v 1 / v 3)) := by
      rw [IsComplexAnalyticMemPred12, Valuation.map_neg]
    have polynomial_rings_eq_lem_4406 : w (combinatoricsGraphDef_306 D δ (v 0 / v 1) (v 1 / v 3)) = w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 1)) := by
      rw [IsComplexAnalyticMemPred12, Valuation.map_neg]
    refine (combinatorics_graph_le_lem_3032 w _ (combinatoricsGraphDef_306 D δ (v 1 / v 3) (-(v 0 / v 1)))).trans (max_le ?_ ?_)
    · exact a1.trans (le_max_of_le_right (le_max_left _ _))
    · rw [mvpoly_poly_eq_lem_1986]
      refine (combinatorics_graph_le_lem_3032 w _ (combinatoricsGraphDef_306 D δ (v 0 / v 1) (v 1 / v 3))).trans (max_le ?_ ?_)
      · exact a2.trans (le_max_of_le_right (le_max_right _ _))
      · rw [polynomial_rings_eq_lem_4406]
        exact le_max_left _ _
  have h_step_hyp_27776 : w (-(v 0 + v 1) / v 1) * w (artinGaloisDef_26 D (-v 1 / v 3)) ≤
      max (w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (artinGaloisDef_26 D (v 0 / v 1))) (w (artinGaloisDef_26 D (v 1 / v 3)))) := by
    rw [h_step_hyp_55954]
    exact (mul_le_of_le_one_left' mvpoly_poly_weighted_homog_le_lem_2).trans (le_max_of_le_right (le_max_right _ _))
  have val_fld_1420 : w (-(v 0 + v 1) / v 1) * w (artinGaloisDef_26 D (-(v 0 + v 1) / v 1)) ≤
      max (w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (artinGaloisDef_26 D (v 0 / v 1))) (w (artinGaloisDef_26 D (v 1 / v 3)))) := by
    have e : -(v 0 + v 1) / v 1 * artinGaloisDef_26 D (-(v 0 + v 1) / v 1) = -v 0 / v 1 * artinGaloisDef_26 D (-v 0 / v 1) := by
      unfold artinGaloisDef_26
      rw [mul_div_cancel₀ _ combinatorics_graph_mem_lem_360, mul_div_cancel₀ _ norm_le_lem, abelianHeightsDef_168, map_sub, Derivation.map_one_eq_zero,
        sub_zero]
    rw [← map_mul, e, map_mul, h_step_hyp_23128, one_mul, h_step_hyp_60324]
    exact le_max_of_le_right (le_max_left _ _)
  have polynomial_rings_le_lem_1506 : w (-(v 0 + v 1) / v 1) * w (combinatoricsGraphDef_306 D δ (-(v 0 + v 1) / v 1) (-v 1 / v 3)) ≤
      max (w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (artinGaloisDef_26 D (v 0 / v 1))) (w (artinGaloisDef_26 D (v 1 / v 3)))) := by
    have t := CoreArithmeticNs2978 (-(v 0 + v 1) / v 1) (-v 1 / v 3) combinatorics_graph_mem_lem_360 (by rw [hA1]; exact norm_le_lem) wittSubspaceDef_592 mvpoly_poly_weighted_homog_le_lem_2
    rw [hA1, h_step_hyp_55954] at t
    rw [← map_mul]
    refine (combinatorics_graph_le_lem_3032 w _ (-v 0 / v 1 * combinatoricsGraphDef_306 D δ (-v 0 / v 1) (-v 1 / v 3))).trans
      (max_le ?_ ?_)
    · rw [← Valuation.map_neg, neg_sub]
      exact t.trans (le_max_of_le_right (le_max_right _ _))
    · rw [map_mul, h_step_hyp_23128, one_mul]
      exact h_step_hyp_62096
  have polynomialRingsDef_1050 : w (-(v 0 + v 1) / v 1) * max (size D w δ (-(v 0 + v 1) / v 1) (-v 1 / v 3))
      (w (artinGaloisDef_26 D (-v 1 / v 3))) ≤
      max (w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (artinGaloisDef_26 D (v 0 / v 1))) (w (artinGaloisDef_26 D (v 1 / v 3)))) := by
    refine combinatorics_graph_le_lem_1152 _ _ _ _ ?_ h_step_hyp_27776
    exact combinatorics_graph_le_lem_1152 _ _ _ _ polynomial_rings_le_lem_1506 (combinatorics_graph_le_lem_1152 _ _ _ _ val_fld_1420 h_step_hyp_27776)
  have E := combinatorics_graph_le_lem_3100 hL D v core_arithmetic_eq_lem_15176 w δ q h2 hap hq _ _ combinatorics_graph_mem_lem_360 wittSubspaceDef_592
  unfold matrix_linear_eq_lem_9940
  rw [hb, map_div₀, h_step_hyp_23128, div_one, map_mul, map_mul, map_pow, abs_exists_lem_394]
  calc w (-(v 0 + v 1) / v 1) ^ 2 * (w (v 0) / w (v 3)) *
        w (sum_eq_lem_32 D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1 * (-v 1 / v 3)) -
          sum_eq_lem_32 D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) - artinGaloisDef_26 D (-v 1 / v 3) ^ 2)
      ≤ w (-(v 0 + v 1) / v 1) ^ 2 * (w (v 0) / w (v 3)) *
        (w 2 * max (size D w δ (-(v 0 + v 1) / v 1) (-v 1 / v 3)) (w (artinGaloisDef_26 D (-v 1 / v 3))) ^ 2) := by
        gcongr
    _ = w 2 * (w (v 0) / w (v 3) * (w (-(v 0 + v 1) / v 1) *
        max (size D w δ (-(v 0 + v 1) / v 1) (-v 1 / v 3)) (w (artinGaloisDef_26 D (-v 1 / v 3)))) ^ 2) := by
        rw [mul_pow]
        ac_rfl
    _ ≤ w 2 * (w (v 0) / w (v 3) * max (w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (artinGaloisDef_26 D (v 0 / v 1))) (w (artinGaloisDef_26 D (v 1 / v 3)))) ^ 2) := by
        gcongr
    _ ≤ w 2 * P D w δ v := by
        gcongr
        exact le_max_right _ _

theorem combinatorics_graph_le_lem_662 {F : Type} [Field F] (w : Valuation F Γ) (a c : F) :
    w a ≤ max (w c) (w (a - c)) := by
  have := w.map_add c (a - c)
  rwa [add_sub_cancel] at this

theorem combinatorics_graph_eq_lem_4900 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : artinGaloisDef_26 D (-g) = artinGaloisDef_26 D g := by
  simp only [artinGaloisDef_26, map_neg, neg_div_neg_eq]

theorem combinatorics_graph_eq_lem_5600 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g g' : F) (hg : g ≠ 0) (hg' : g' ≠ 0) : artinGaloisDef_26 D (g * g') = artinGaloisDef_26 D g + artinGaloisDef_26 D g' := by
  simp only [artinGaloisDef_26, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_eq_zero_lem_164 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) (h4 : ∀ g h : F, combinatoricsGraphDef_306 D δ g h = -combinatoricsGraphDef_306 D δ h g) : combinatoricsGraphDef_306 D δ g g = 0 := by
  by_cases h : (2 : F) = 0
  · simp [combinatoricsGraphDef_306, h]
  · have e := h4 g g
    have : 2 * combinatoricsGraphDef_306 D δ g g = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left h

theorem combinatorics_graph_le_lem_2498 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (x y : F) (hx : x ≠ 0)
    (hy : y ≠ 0) (hy1 : -y - 1 ≠ 0) (hwy : w y = 1) :
    w (-y - 1) * size D w δ (-x) ((-y - 1) * -x) ≤
      max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D y)) (w (artinGaloisDef_26 D x))) := by
  obtain ⟨ConvexMeasureNs1344, CoreArithmeticNs820, CoreArithmeticNs2978, IsComplexAnalyticMemPred12⟩ := combinatorics_graph_ne_zero_lem_94 D w δ h2 hap
  have hU : -x ≠ 0 := neg_ne_zero.2 hx
  have hA : -y ≠ 0 := neg_ne_zero.2 hy
  have h_step_hyp_26740 : w (-y - 1) ≤ 1 := by
    refine (w.map_sub _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_neg, hwy]
    · rw [w.map_one]
  set M := max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D y)) (w (artinGaloisDef_26 D x))) with hM
  have h_le_hyp_6934 : w (artinGaloisDef_26 D (-x)) ≤ M := by
    rw [combinatorics_graph_eq_lem_4900]; exact le_max_of_le_right (le_max_right _ _)
  have coreArithmeticDef_2748 : w (artinGaloisDef_26 D (-y)) ≤ M := by
    rw [combinatorics_graph_eq_lem_4900]; exact le_max_of_le_right (le_max_left _ _)
  have hcU : w (-y - 1) * w (artinGaloisDef_26 D (-x)) ≤ M := (mul_le_of_le_one_left' h_step_hyp_26740).trans h_le_hyp_6934
  have mvpolyPolyDef_1070 : w (combinatoricsGraphDef_306 D δ (-y) (-x)) ≤ M := by
    have e1 : combinatoricsGraphDef_306 D δ (-y) (-x) = -combinatoricsGraphDef_306 D δ (-x) (-y) := IsComplexAnalyticMemPred12 _ _
    have linear_recurrence_eq_lem_486 := ConvexMeasureNs1344 x (-y) hx hA
    have linear_recurrence_eq_lem_500 := ConvexMeasureNs1344 y x hy hx
    have e2 : combinatoricsGraphDef_306 D δ x (-y) = -combinatoricsGraphDef_306 D δ (-y) x := IsComplexAnalyticMemPred12 _ _
    have matrix_linear_eq_lem_9940 : combinatoricsGraphDef_306 D δ y x = -combinatoricsGraphDef_306 D δ x y := IsComplexAnalyticMemPred12 _ _
    rw [e1, Valuation.map_neg]
    refine (combinatorics_graph_le_lem_662 w _ (combinatoricsGraphDef_306 D δ x (-y))).trans (max_le ?_ (linear_recurrence_eq_lem_486.trans coreArithmeticDef_2748))
    rw [e2, Valuation.map_neg]
    refine (combinatorics_graph_le_lem_662 w _ (combinatoricsGraphDef_306 D δ y x)).trans (max_le ?_ (linear_recurrence_eq_lem_500.trans ?_))
    · rw [matrix_linear_eq_lem_9940, Valuation.map_neg]; exact le_max_left _ _
    · exact le_max_of_le_right (le_max_right _ _)
  have sh : w ((-y - 1) * combinatoricsGraphDef_306 D δ (-y - 1) (-x)) ≤ M := by
    have k := CoreArithmeticNs2978 (-y - 1) (-x) hy1 (by rw [show 1 + (-y - 1) = -y by ring]; exact hA) hU h_step_hyp_26740
    rw [show 1 + (-y - 1) = -y by ring] at k
    refine (combinatorics_graph_le_lem_662 w _ (-y * combinatoricsGraphDef_306 D δ (-y) (-x))).trans (max_le ?_ ?_)
    · rw [w.map_mul, Valuation.map_neg, hwy, one_mul]; exact mvpolyPolyDef_1070
    · rw [Valuation.map_sub_swap]; exact k.trans h_le_hyp_6934
  have hj : w (-y - 1) * w (combinatoricsGraphDef_306 D δ (-x) ((-y - 1) * -x)) ≤ M := by
    rw [← w.map_mul, IsComplexAnalyticMemPred12, mul_neg, Valuation.map_neg]
    have k := CoreArithmeticNs820 (-y - 1) (-x) (-x) hy1 hU hU
    rw [combinatorics_graph_eq_zero_lem_164 D δ (-x) IsComplexAnalyticMemPred12, sub_zero] at k
    refine (combinatorics_graph_le_lem_662 w _ ((-y - 1) * combinatoricsGraphDef_306 D δ (-y - 1) (-x))).trans (max_le sh ?_)
    rw [← mul_sub, w.map_mul]
    exact (mul_le_mul' le_rfl k).trans hcU
  have hb : w (-y - 1) * w (artinGaloisDef_26 D ((-y - 1) * -x)) ≤ M := by
    rw [← w.map_mul, combinatorics_graph_eq_lem_5600 D _ _ hy1 hU, mul_add]
    refine w.map_add_le ?_ (by rw [w.map_mul]; exact hcU)
    have e : (-y - 1) * artinGaloisDef_26 D (-y - 1) = -y * artinGaloisDef_26 D (-y) := by
      simp only [artinGaloisDef_26, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
      field_simp
    rw [e, w.map_mul, Valuation.map_neg, hwy, one_mul]
    exact coreArithmeticDef_2748
  unfold size
  rw [mul_max, mul_max]
  exact max_le hj (max_le hcU hb)

theorem combinatorics_graph_prop_lem_218 (hA : WittSubspaceNs1056) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v) (S : CoreArithmeticNs212 2 K F D) (q0 : F → F) (q : S.Dir → F → F)
    (hB : ∃ t, ArtinGaloisNs758 S t) (polynomial_rings_eq_lem_1442 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0) (hq : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (v 0) = S.polynomial_rings_lt_lem_158 (v 1)) (h23 : S.polynomial_rings_lt_lem_158 (v 2) = S.polynomial_rings_lt_lem_158 (v 3)) (h_ne_zero_hyp_410 : S.polynomial_rings_lt_lem_158 (v 0) < S.polynomial_rings_lt_lem_158 (v 3)) :
    S.polynomial_rings_lt_lem_158 (v 3 * (combinatoricsGraphDef_90 D S.δ0 q0 v / v 0 - combinatoricsGraphDef_90 D (S.δ d) (q d) v / v 0)) ≤ S.polynomial_rings_lt_lem_158 2 * P D S.polynomial_rings_lt_lem_158 S.δ0 v := by
  have n0 := core_arithmetic_eq_lem_15176.ne 0
  have n1 := core_arithmetic_eq_lem_15176.ne 1
  have convexMeasureDef_106 := core_arithmetic_eq_lem_15176.ne 3
  have h_ne_hyp_146 : v 0 + v 1 ≠ 0 := core_arithmetic_eq_lem_15176.off 0 1 (by decide)
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have hap : ConvexMeasureNs14 2 S.polynomial_rings_lt_lem_158 S.δ0 := S.matrix_linear_eq_lem_1908
  have h_le_hyp_6554 : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) convexMeasureDef_106
  have polynomial_rings_eq_lem_496 : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero h_ne_hyp_146 convexMeasureDef_106
  have huniq := hA.2.2.2 K F D v core_arithmetic_eq_lem_15176 S q0 q hB polynomial_rings_eq_lem_1442 hq d (-v 1 / v 3) ((v 0 + v 1) / v 3) h_le_hyp_6554 polynomial_rings_eq_lem_496
  have hunit : S.polynomial_rings_lt_lem_158 (1 + (v 0 + v 1) / v 3) = 1 := combinatorics_graph_eq_of_sum_lem_32 S.polynomial_rings_lt_lem_158 v core_arithmetic_eq_lem_15176.eq convexMeasureDef_106 h23
  have e1 : v 3 * (combinatoricsGraphDef_90 D S.δ0 q0 v / v 0 - combinatoricsGraphDef_90 D (S.δ d) (q d) v / v 0) =
      v 3 / v 0 * ((v 0 + v 1) / v 3) ^ 2 *
        (sum_eq_lem_32 D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3) -
          sum_eq_lem_32 D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3)) / (1 + (v 0 + v 1) / v 3) ^ 2 := by
    simp only [combinatoricsGraphDef_90]
    ring
  have e2 : v 3 / v 0 * ((v 0 + v 1) / v 3) ^ 2 =
      v 1 / v 0 * (v 1 / v 3) * (-(v 0 + v 1) / v 1) ^ 2 := by
    field_simp
  have hy : v 0 / v 1 ≠ 0 := div_ne_zero n0 n1
  have hx : v 1 / v 3 ≠ 0 := div_ne_zero n1 convexMeasureDef_106
  have artin_galois_eq_lem_8148 : -(v 0 + v 1) / v 1 = -(v 0 / v 1) - 1 := by field_simp; ring
  have combinatoricsGraphDef_120 : -v 1 / v 3 = -(v 1 / v 3) := neg_div _ _
  have artin_galois_le_lem_2990 : (v 0 + v 1) / v 3 = (-(v 0 / v 1) - 1) * -(v 1 / v 3) := by field_simp; ring
  have hy1 : -(v 0 / v 1) - 1 ≠ 0 := by rw [← artin_galois_eq_lem_8148]; exact div_ne_zero (neg_ne_zero.2 h_ne_hyp_146) n1
  have hwy : S.polynomial_rings_lt_lem_158 (v 0 / v 1) = 1 := by
    rw [map_div₀, matrix_linear_le_lem_662, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have log_height_finrank_log_le_lem_8 := combinatorics_graph_le_lem_2498 D S.polynomial_rings_lt_lem_158 S.δ0 h2 hap (v 1 / v 3) (v 0 / v 1) hx hy hy1 hwy
  rw [← artin_galois_le_lem_2990, ← artin_galois_eq_lem_8148, ← combinatoricsGraphDef_120] at log_height_finrank_log_le_lem_8
  rw [e1, e2, map_div₀, map_pow, hunit, one_pow, div_one, map_mul, map_mul, map_mul, map_pow]
  have r1 : S.polynomial_rings_lt_lem_158 (v 1 / v 0) = 1 := by
    rw [map_div₀, matrix_linear_le_lem_662, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have r2 : S.polynomial_rings_lt_lem_158 (v 1 / v 3) = S.polynomial_rings_lt_lem_158 (v 0) / S.polynomial_rings_lt_lem_158 (v 3) := by rw [map_div₀, matrix_linear_le_lem_662]
  rw [r1, r2, one_mul, Valuation.map_sub_swap]
  set M := max (S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (v 1 / v 3) (v 0 / v 1)))
    (max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 0 / v 1))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 1 / v 3)))) with hM
  set ρ := S.polynomial_rings_lt_lem_158 (v 0) / S.polynomial_rings_lt_lem_158 (v 3)
  set hw := S.polynomial_rings_lt_lem_158 (-(v 0 + v 1) / v 1)
  set sz := size D S.polynomial_rings_lt_lem_158 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)
  calc ρ * hw ^ 2 * S.polynomial_rings_lt_lem_158 (sum_eq_lem_32 D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3) -
          sum_eq_lem_32 D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3))
      ≤ ρ * hw ^ 2 * (S.polynomial_rings_lt_lem_158 2 * sz ^ 2) := mul_le_mul' le_rfl huniq
    _ = S.polynomial_rings_lt_lem_158 2 * (ρ * (hw * sz) * (hw * sz)) := by rw [sq, sq]; ac_rfl
    _ ≤ S.polynomial_rings_lt_lem_158 2 * (ρ * M * M) := mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl log_height_finrank_log_le_lem_8) log_height_finrank_log_le_lem_8)
    _ = S.polynomial_rings_lt_lem_158 2 * (ρ * M ^ 2) := by rw [sq, mul_assoc]
    _ ≤ S.polynomial_rings_lt_lem_158 2 * P D S.polynomial_rings_lt_lem_158 S.δ0 v := mul_le_mul' le_rfl (le_max_right _ _)

theorem combinatorics_graph_eq_lem_1410 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := by
  unfold artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_eq_lem_6074 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    artinGaloisDef_26 D (x * y) = artinGaloisDef_26 D x + artinGaloisDef_26 D y := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_eq_zero_lem_612 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : combinatoricsGraphDef_306 D δ g g = 0 := by
  simp [combinatoricsGraphDef_306, symbol]

theorem abs_eq_lem_1442 (a b c : Γ) : a * max b c = max (a * b) (a * c) := by
  rcases le_total b c with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_right h a)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_right h a)]

theorem abs_ne_zero_lem_236 (a b : Γ) : max a b ^ 2 = max (a ^ 2) (b ^ 2) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left' h 2)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left' h 2)]

theorem combinatorics_graph_le_lem_3064 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (matrixLinearDef_936 g1 : F)
    (hg0 : matrixLinearDef_936 ≠ 0) (hg1 : g1 ≠ 0) :
    w (combinatoricsGraphDef_306 D δ g1 matrixLinearDef_936) ≤
      max (w (combinatoricsGraphDef_306 D δ (-g1) (-(matrixLinearDef_936 * g1)))) (max (w (artinGaloisDef_26 D matrixLinearDef_936)) (w (artinGaloisDef_26 D g1))) := by
  obtain ⟨hJ1, hJ2, -, val_fld_6672⟩ := combinatorics_graph_ne_zero_lem_94 D w δ h2 hap
  have hP : matrixLinearDef_936 * g1 ≠ 0 := mul_ne_zero hg0 hg1
  have h_mem_hyp_204 : -(matrixLinearDef_936 * g1) ≠ 0 := neg_ne_zero.2 hP
  have hW : w (artinGaloisDef_26 D (-(matrixLinearDef_936 * g1))) ≤ max (w (artinGaloisDef_26 D matrixLinearDef_936)) (w (artinGaloisDef_26 D g1)) := by
    rw [combinatorics_graph_eq_lem_1410, combinatorics_graph_eq_lem_6074 D _ _ hg0 hg1]
    exact w.map_add _ _
  have e : combinatoricsGraphDef_306 D δ g1 matrixLinearDef_936 = combinatoricsGraphDef_306 D δ (-g1) (-(matrixLinearDef_936 * g1)) -
      (combinatoricsGraphDef_306 D δ (-g1) (-(matrixLinearDef_936 * g1)) - combinatoricsGraphDef_306 D δ g1 (-(matrixLinearDef_936 * g1))) +
      (combinatoricsGraphDef_306 D δ (-(matrixLinearDef_936 * g1)) g1 - combinatoricsGraphDef_306 D δ (matrixLinearDef_936 * g1) g1) +
      (combinatoricsGraphDef_306 D δ (matrixLinearDef_936 * g1) g1 - combinatoricsGraphDef_306 D δ matrixLinearDef_936 g1 - combinatoricsGraphDef_306 D δ g1 g1) := by
    rw [val_fld_6672 g1 matrixLinearDef_936, val_fld_6672 (-(matrixLinearDef_936 * g1)) g1, combinatorics_graph_eq_zero_lem_612]
    ring
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_sub_le (le_max_left _ _) ?_) ?_) ?_
  · exact le_max_of_le_right ((hJ1 g1 _ hg1 h_mem_hyp_204).trans hW)
  · exact le_max_of_le_right ((hJ1 _ g1 hP hg1).trans (le_max_right _ _))
  · exact le_max_of_le_right ((hJ2 matrixLinearDef_936 g1 g1 hg0 hg1 hg1).trans (le_max_right _ _))

theorem combinatorics_graph_le_lem_1802 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hq : CombinatoricsGraphStruct30 w δ q) (U W : F) (M : Γ)
    (val_fld_5000 : w (artinGaloisDef_26 D U) ≤ M) (val_fld_3796 : w (artinGaloisDef_26 D W) ≤ M) :
    w (combinatoricsGraphDef_306 D δ U W) ^ 2 ≤ max (w (sum_eq_lem_32 D δ q U W)) (M ^ 2) := by
  have hb : ∀ g : F, w (q g / g ^ 2) ≤ 1 := by
    intro g
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ (hq.bound g) zero_le
  have e : combinatoricsGraphDef_306 D δ U W ^ 2 = sum_eq_lem_32 D δ q U W -
      (q U / U ^ 2 * artinGaloisDef_26 D W ^ 2 + q W / W ^ 2 * artinGaloisDef_26 D U ^ 2 + artinGaloisDef_26 D U * artinGaloisDef_26 D W) := by
    unfold sum_eq_lem_32
    ring
  rw [← map_pow, e]
  refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
  refine w.map_add_le (w.map_add_le ?_ ?_) ?_
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * M ^ 2 := mul_le_mul' (hb U) (pow_le_pow_left' val_fld_3796 2)
      _ = M ^ 2 := one_mul _
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * M ^ 2 := mul_le_mul' (hb W) (pow_le_pow_left' val_fld_5000 2)
      _ = M ^ 2 := one_mul _
  · rw [map_mul, pow_two]
    exact mul_le_mul' val_fld_5000 val_fld_3796

theorem combinatorics_graph_le_lem_2210 (h_le_hyp_6934 coreArithmeticDef_2748 coreArithmeticDef_800 ρ mvpolyPolyDef_1070 t f X : Γ) (h_inj_hyp_84 : mvpolyPolyDef_1070 ≤ max t (max coreArithmeticDef_2748 h_le_hyp_6934))
    (hsq : t ^ 2 ≤ max f (max coreArithmeticDef_2748 h_le_hyp_6934 ^ 2)) (hf : ρ * f ≤ max X (h_le_hyp_6934 * max coreArithmeticDef_2748 coreArithmeticDef_800)) :
    max (h_le_hyp_6934 * max (ρ * h_le_hyp_6934) coreArithmeticDef_2748) (ρ * max mvpolyPolyDef_1070 (max coreArithmeticDef_2748 h_le_hyp_6934) ^ 2) ≤
      max (max (h_le_hyp_6934 * coreArithmeticDef_2748) (h_le_hyp_6934 * coreArithmeticDef_800)) (max (ρ * max coreArithmeticDef_2748 h_le_hyp_6934 ^ 2) X) := by
  have hM : ρ * max coreArithmeticDef_2748 h_le_hyp_6934 ^ 2 ≤ max (max (h_le_hyp_6934 * coreArithmeticDef_2748) (h_le_hyp_6934 * coreArithmeticDef_800)) (max (ρ * max coreArithmeticDef_2748 h_le_hyp_6934 ^ 2) X) :=
    le_max_of_le_right (le_max_left _ _)
  have hF : ρ * f ≤ max (max (h_le_hyp_6934 * coreArithmeticDef_2748) (h_le_hyp_6934 * coreArithmeticDef_800)) (max (ρ * max coreArithmeticDef_2748 h_le_hyp_6934 ^ 2) X) := by
    refine hf.trans (max_le (le_max_of_le_right (le_max_right _ _)) ?_)
    rw [abs_eq_lem_1442]
    exact le_max_left _ _
  apply max_le
  · rw [abs_eq_lem_1442]
    apply max_le
    · rw [mul_left_comm, ← pow_two]
      exact (mul_le_mul_right (pow_le_pow_left' (le_max_right _ _) 2) ρ).trans hM
    · exact le_max_of_le_left (le_max_left _ _)
  · have h1 : max mvpolyPolyDef_1070 (max coreArithmeticDef_2748 h_le_hyp_6934) ^ 2 ≤ max f (max coreArithmeticDef_2748 h_le_hyp_6934 ^ 2) := by
      refine (pow_le_pow_left' (max_le h_inj_hyp_84 (le_max_right _ _)) 2).trans ?_
      rw [abs_ne_zero_lem_236]
      exact max_le hsq (le_max_right _ _)
    refine (mul_le_mul_right h1 ρ).trans ?_
    rw [abs_eq_lem_1442]
    exact max_le hF hM

theorem combinatorics_graph_le_lem_2470 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q)
    (h23 : w (v 2) = w (v 3)) : P D w δ v ≤ B D w δ q v := by
  have coeff_ne_zero_of_val_lem := core_arithmetic_eq_lem_15176.ne
  have h0 := coeff_ne_zero_of_val_lem 0
  have h1 := coeff_ne_zero_of_val_lem 1
  have h2n := coeff_ne_zero_of_val_lem 2
  have h3 := coeff_ne_zero_of_val_lem 3
  have hg0 : v 0 / v 1 ≠ 0 := div_ne_zero h0 h1
  have hg1 : v 1 / v 3 ≠ 0 := div_ne_zero h1 h3
  have h_eq_hyp_1750 : -v 0 / v 3 = -(v 0 / v 1 * (v 1 / v 3)) := by field_simp
  have h_mem_hyp_2146 : -v 1 / v 3 = -(v 1 / v 3) := neg_div _ _
  have h_step_hyp_32114 : complexAnalyticDef_2 D δ q (v ∘ Equiv.swap 0 2) =
      sum_eq_lem_32 D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) := by
    simp only [complexAnalyticDef_2, Function.comp, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (show (1 : Fin 4) ≠ 0 by decide)
        (show (1 : Fin 4) ≠ 2 by decide),
      Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
        (show (3 : Fin 4) ≠ 2 by decide)]
    rw [h_mem_hyp_2146, h_eq_hyp_1750]
  have hW : w (artinGaloisDef_26 D (-(v 0 / v 1 * (v 1 / v 3)))) ≤
      max (w (artinGaloisDef_26 D (v 0 / v 1))) (w (artinGaloisDef_26 D (v 1 / v 3))) := by
    rw [combinatorics_graph_eq_lem_1410, combinatorics_graph_eq_lem_6074 D _ _ hg0 hg1]
    exact w.map_add _ _
  have val_fld_5000 : w (artinGaloisDef_26 D (-(v 1 / v 3))) ≤ max (w (artinGaloisDef_26 D (v 0 / v 1))) (w (artinGaloisDef_26 D (v 1 / v 3))) := by
    rw [combinatorics_graph_eq_lem_1410]
    exact le_max_right _ _
  have h_inj_hyp_84 := combinatorics_graph_le_lem_3064 D w δ h2 hap _ _ hg0 hg1
  have hsq := combinatorics_graph_le_lem_1802 D w δ q hq _ _ _ val_fld_5000 hW
  have hE : v 3 * PolynomialRingsNs606 D δ q v =
      v 0 / v 3 * sum_eq_lem_32 D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) * (v 3 / v 2) ^ 2 +
        artinGaloisDef_26 D (v 1 / v 3) * artinGaloisDef_1432 D v * (v 3 / v 2) := by
    unfold PolynomialRingsNs606
    rw [h_step_hyp_32114]
    field_simp
  have h32 : w (v 3 / v 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 h3)]
  have val_fld_1074 : w (artinGaloisDef_1432 D v) ≤ max (w (artinGaloisDef_26 D (v 0 / v 1))) (w (artinGaloisDef_26 D (v 2 / v 3))) := by
    unfold artinGaloisDef_1432
    exact w.map_add _ _
  have hf : w (v 0) / w (v 3) * w (sum_eq_lem_32 D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3)))) ≤
      max (w (v 3 * PolynomialRingsNs606 D δ q v))
        (w (artinGaloisDef_26 D (v 1 / v 3)) * max (w (artinGaloisDef_26 D (v 0 / v 1))) (w (artinGaloisDef_26 D (v 2 / v 3)))) := by
    have e2 : v 0 / v 3 * sum_eq_lem_32 D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) * (v 3 / v 2) ^ 2 =
        v 3 * PolynomialRingsNs606 D δ q v - artinGaloisDef_26 D (v 1 / v 3) * artinGaloisDef_1432 D v * (v 3 / v 2) := by
      rw [hE]
      ring
    rw [← map_div₀]
    calc _ = w (v 0 / v 3 * sum_eq_lem_32 D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) *
          (v 3 / v 2) ^ 2) := by rw [map_mul, map_mul, map_pow, h32, one_pow, mul_one]
      _ ≤ _ := by
        rw [e2]
        refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
        rw [map_mul, map_mul, h32, mul_one]
        exact mul_le_mul_right val_fld_1074 _
  unfold P B
  exact combinatorics_graph_le_lem_2210 _ _ _ _ _ _ _ _ h_inj_hyp_84 hsq hf

theorem combinatorics_graph_le_lem_3148 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : ∀ i, v i ≠ 0)
    (matrix_linear_le_lem_662 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (X : F) (AbelianHeightsNs314 : Γ) (hX : w (v 3 * X) ≤ w 2 * AbelianHeightsNs314) :
    nu_2 w v X ≤ w 2 ^ 49 * ((w (v 0) / w (v 3)) ^ 3 * AbelianHeightsNs314 ^ 7) ^ 7 := by
  have hx : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (core_arithmetic_eq_lem_15176 0)
  have hn : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (core_arithmetic_eq_lem_15176 3)
  have key : w ((∏ i, v i) ^ 2 * X ^ 7 / v 0) = (w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7 := by
    simp only [map_mul, map_pow, map_div₀, Fin.prod_univ_four, ← matrix_linear_le_lem_662, h23]
    have e1 : (w (v 0) * w (v 0) * w (v 3) * w (v 3)) ^ 2 * w X ^ 7 / w (v 0) =
        w (v 0) ^ 3 * w (v 3) ^ 4 * w X ^ 7 := by
      rw [div_eq_iff hx]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    have e2 : (w (v 0) / w (v 3)) ^ 3 * (w (v 3) * w X) ^ 7 =
        w (v 0) ^ 3 * w (v 3) ^ 4 * w X ^ 7 := by
      rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hn)]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [e1, e2]
  have step : (w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7 ≤
      w 2 ^ 7 * ((w (v 0) / w (v 3)) ^ 3 * AbelianHeightsNs314 ^ 7) := by
    calc (w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7
        ≤ (w (v 0) / w (v 3)) ^ 3 * (w 2 * AbelianHeightsNs314) ^ 7 := by gcongr
      _ = w 2 ^ 7 * ((w (v 0) / w (v 3)) ^ 3 * AbelianHeightsNs314 ^ 7) := by
        rw [mul_pow]; exact mul_left_comm _ _ _
  unfold nu_2
  rw [key]
  calc ((w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7) ^ 7
      ≤ (w 2 ^ 7 * ((w (v 0) / w (v 3)) ^ 3 * AbelianHeightsNs314 ^ 7)) ^ 7 := by gcongr
    _ = w 2 ^ 49 * ((w (v 0) / w (v 3)) ^ 3 * AbelianHeightsNs314 ^ 7) ^ 7 := by rw [mul_pow, ← pow_mul]

theorem combinatorics_graph_eq_lem_4622 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (matrix_linear_le_lem_662 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (h_ne_zero_hyp_410 : w (v 0) < w (v 3)) :
    norm_le_lem w v = w (v 3) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [← matrix_linear_le_lem_662, h23, h_ne_zero_hyp_410.le]
  · exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3)

theorem combinatorics_graph_le_lem_2902 (r x y R : Γ) (hx : (r ^ 3 * x ^ 7) ^ 7 ≤ R)
    (hy : (r ^ 3 * y ^ 7) ^ 7 ≤ R) : (r ^ 3 * max x y ^ 7) ^ 7 ≤ R := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem combinatorics_graph_le_lem_2916 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q)
    (matrix_linear_le_lem_662 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (h_ne_zero_hyp_410 : w (v 0) < w (v 3)) (hz : ¬ IsCombinatoricsGraphExistsPred20 D w v) (val_fld_2138 : nu_2 w v (PolynomialRingsNs606 D δ q v) ≤ PolynomialRingsNs1248 D w δ v) :
    ((w (v 0) / w (v 3)) ^ 3 * B D w δ q v ^ 7) ^ 7 ≤ PolynomialRingsNs1248 D w δ v := by
  have hc := combinatorics_graph_eq_lem_4622 w v matrix_linear_le_lem_662 h23 h_ne_zero_hyp_410
  have ha : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (core_arithmetic_eq_lem_15176.ne 0)
  have hc0 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (core_arithmetic_eq_lem_15176.ne 3)
  have hρ : w (v 0) / w (v 3) ≤ 1 := div_le_one_of_le₀ h_ne_zero_hyp_410.le zero_le
  have h_norm_hyp_176 : ∀ n : ℕ, (w (v 0) / w (v 3)) ^ n ≤ 1 := fun n => pow_le_one₀ zero_le hρ
  have hep : ∀ i j, pp D w v i j ≤ tensor_liouville_eq_lem D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have h_eq_hyp_1778 : tensor_liouville_eq_lem D w v ^ 14 ≤ PolynomialRingsNs1248 D w δ v := by
    unfold PolynomialRingsNs1248
    rw [dif_neg hz]
    exact pow_le_pow_left₀ zero_le (le_max_left _ _) 14
  have hsq : ∀ X : Γ, X ≤ tensor_liouville_eq_lem D w v ^ 2 → X ^ 7 ≤ PolynomialRingsNs1248 D w δ v := fun X hX =>
    (pow_le_pow_left₀ zero_le hX 7).trans (by rw [← pow_mul]; exact h_eq_hyp_1778)
  have witt_subspace_lt_lem_56 : pp D w v 0 1 = (w (v 0) / w (v 3)) ^ 2 * w (artinGaloisDef_26 D (v 0 / v 1)) ^ 7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, ← matrix_linear_le_lem_662]
    field_simp
  have h_step_hyp_13354 : pp D w v 1 3 = w (v 0) / w (v 3) * w (artinGaloisDef_26 D (v 1 / v 3)) ^ 7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, ← matrix_linear_le_lem_662]
    field_simp
  have h_le_hyp_14884 : pp D w v 2 3 = w (artinGaloisDef_26 D (v 2 / v 3)) ^ 7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, h23]
    field_simp
  unfold B
  refine combinatorics_graph_le_lem_2902 _ _ _ _ (combinatorics_graph_le_lem_2902 _ _ _ _ ?_ ?_)
    (combinatorics_graph_le_lem_2902 _ _ _ _ ?_ ?_)
  · apply hsq
    calc _ = pp D w v 1 3 * pp D w v 0 1 := by rw [h_step_hyp_13354, witt_subspace_lt_lem_56]; field_simp
      _ ≤ tensor_liouville_eq_lem D w v * tensor_liouville_eq_lem D w v := mul_le_mul' (hep 1 3) (hep 0 1)
      _ = tensor_liouville_eq_lem D w v ^ 2 := (sq _).symm
  · apply hsq
    calc _ = (w (v 0) / w (v 3)) ^ 2 * (pp D w v 1 3 * pp D w v 2 3) := by
          rw [h_step_hyp_13354, h_le_hyp_14884]; field_simp
      _ ≤ pp D w v 1 3 * pp D w v 2 3 := mul_le_of_le_one_left zero_le (h_norm_hyp_176 2)
      _ ≤ tensor_liouville_eq_lem D w v * tensor_liouville_eq_lem D w v := mul_le_mul' (hep 1 3) (hep 2 3)
      _ = tensor_liouville_eq_lem D w v ^ 2 := (sq _).symm
  · rcases max_choice (w (artinGaloisDef_26 D (v 0 / v 1))) (w (artinGaloisDef_26 D (v 1 / v 3))) with h | h <;> rw [h] <;>
      apply hsq
    · calc _ = (w (v 0) / w (v 3)) ^ 6 * (pp D w v 0 1 * pp D w v 0 1) := by
            rw [witt_subspace_lt_lem_56]; field_simp
        _ ≤ pp D w v 0 1 * pp D w v 0 1 := mul_le_of_le_one_left zero_le (h_norm_hyp_176 6)
        _ ≤ tensor_liouville_eq_lem D w v * tensor_liouville_eq_lem D w v := mul_le_mul' (hep 0 1) (hep 0 1)
        _ = tensor_liouville_eq_lem D w v ^ 2 := (sq _).symm
    · calc _ = (w (v 0) / w (v 3)) ^ 8 * (pp D w v 1 3 * pp D w v 1 3) := by
            rw [h_step_hyp_13354]; field_simp
        _ ≤ pp D w v 1 3 * pp D w v 1 3 := mul_le_of_le_one_left zero_le (h_norm_hyp_176 8)
        _ ≤ tensor_liouville_eq_lem D w v * tensor_liouville_eq_lem D w v := mul_le_mul' (hep 1 3) (hep 1 3)
        _ = tensor_liouville_eq_lem D w v ^ 2 := (sq _).symm
  · have e : (w (v 0) / w (v 3)) ^ 3 * w (v 3 * PolynomialRingsNs606 D δ q v) ^ 7 =
        w ((∏ i, v i) ^ 2 * PolynomialRingsNs606 D δ q v ^ 7 / v 0) := by
      simp only [Fin.prod_univ_four, map_mul, map_pow, map_div₀, ← matrix_linear_le_lem_662, h23]
      field_simp
    rw [e]
    exact val_fld_2138

theorem combinatorics_graph_eq_lem_386 {F : Type} (v : Fin 4 → F) : coreArithmeticDef_2112 0 v = v := by
  funext j
  simp [coreArithmeticDef_2112]

theorem combinatorics_graph_eq_lem_3476 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_le_lem w (v ∘ σ) = norm_le_lem w v := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem combinatorics_graph_eq_lem_2988 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (σ : Perm (Fin 4)) :
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (v ∘ σ) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v := by
  have hp : ∀ i j, Arithmetic2.LevelSeven.pp D w (v ∘ σ) i j = Arithmetic2.LevelSeven.pp D w v (σ i) (σ j) := by
    intro i j
    simp only [Arithmetic2.LevelSeven.pp, combinatorics_graph_eq_lem_3476, Function.comp_apply]
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w v c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w (v ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa only [hp, Equiv.apply_symm_apply] using h

theorem combinatorics_graph_eq_lem_1856 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (core_arithmetic_eq_lem_15176 : ∀ i, v i ≠ 0) (matrix_linear_le_lem_662 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (X : F) :
    Arithmetic2.LevelSeven.nu_2 w v X = ((w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7) ^ 7 := by
  have hx : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (core_arithmetic_eq_lem_15176 0)
  have hn : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (core_arithmetic_eq_lem_15176 3)
  unfold Arithmetic2.LevelSeven.nu_2
  congr 1
  simp only [map_mul, map_pow, map_div₀, Fin.prod_univ_four, ← matrix_linear_le_lem_662, h23]
  field_simp

theorem combinatorics_graph_le_lem_966 (r x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306 R : Γ) (h1 : (r ^ 3 * x1 ^ 7) ^ 7 ≤ R)
    (h2 : (r ^ 3 * core_arithmetic_le_lem_5742 ^ 7) ^ 7 ≤ R) (h3 : (r ^ 3 * core_arithmetic_le_lem_5916 ^ 7) ^ 7 ≤ R)
    (h4 : (r ^ 3 * core_arithmetic_le_lem_306 ^ 7) ^ 7 ≤ R) : (r ^ 3 * max (max x1 core_arithmetic_le_lem_5742) (max core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306) ^ 7) ^ 7 ≤ R := by
  have hf : Monotone fun x : Γ => (r ^ 3 * x ^ 7) ^ 7 := fun x y hxy => by
    simp only
    gcongr
  have e1 := hf.map_max (a := max x1 core_arithmetic_le_lem_5742) (b := max core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306)
  have e2 := hf.map_max (a := x1) (b := core_arithmetic_le_lem_5742)
  have matrix_linear_eq_lem_9940 := hf.map_max (a := core_arithmetic_le_lem_5916) (b := core_arithmetic_le_lem_306)
  rw [e1, e2, matrix_linear_eq_lem_9940]
  exact max_le (max_le h1 h2) (max_le h3 h4)


theorem combinatorics_graph_le_lem_2292 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q)
    (matrix_linear_le_lem_662 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (h_ne_zero_hyp_410 : w (v 0) < w (v 3)) (hn : ¬ MatrixLinearExpansionNs D w v) (hz : IsCombinatoricsGraphExistsPred20 D w v) (val_fld_2138 : nu_2 w v (PolynomialRingsNs606 D δ q v) ≤ PolynomialRingsNs1248 D w δ v) :
    ((w (v 0) / w (v 3)) ^ 3 * B D w δ q v ^ 7) ^ 7 ≤ PolynomialRingsNs1248 D w δ v := by
  have hN : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (core_arithmetic_eq_lem_15176.ne 3)
  have ha : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (core_arithmetic_eq_lem_15176.ne 0)
  have hnA : norm_le_lem w v = w (v 3) := by
    apply le_antisymm
    · unfold norm_le_lem
      refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · simpa using h_ne_zero_hyp_410.le
      · simpa [← matrix_linear_le_lem_662] using h_ne_zero_hyp_410.le
      · simpa using h23.le
      · simp
    · exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3)
  have hρ : w (v 0) / w (v 3) ≤ 1 := by
    calc w (v 0) / w (v 3) ≤ w (v 3) / w (v 3) := by gcongr; exact zero_le'
      _ = 1 := div_self hN
  have h_step_hyp_32098 : ∀ k : ℕ, (w (v 0) / w (v 3)) ^ k ≤ 1 := fun k => pow_le_one₀ zero_le' hρ
  have witt_subspace_lt_lem_56 : Arithmetic2.LevelSeven.pp D w v 0 1 = (w (v 0) / w (v 3)) ^ 2 * w (artinGaloisDef_26 D (v 0 / v 1)) ^ 7 := by
    simp only [Arithmetic2.LevelSeven.pp, map_mul, map_pow, hnA, ← matrix_linear_le_lem_662]
    field_simp
  have h_step_hyp_13354 : Arithmetic2.LevelSeven.pp D w v 1 3 = w (v 0) / w (v 3) * w (artinGaloisDef_26 D (v 1 / v 3)) ^ 7 := by
    simp only [Arithmetic2.LevelSeven.pp, map_mul, map_pow, hnA, ← matrix_linear_le_lem_662]
    field_simp
  have h_le_hyp_14884 : Arithmetic2.LevelSeven.pp D w v 2 3 = w (artinGaloisDef_26 D (v 2 / v 3)) ^ 7 := by
    simp only [Arithmetic2.LevelSeven.pp, map_mul, map_pow, hnA, h23]
    field_simp
  have h_eq_hyp_6922 : Arithmetic2.LevelSeven.pp D w v 0 1 ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w v c.1 c.2)
      (Finset.mem_univ (0, 1))
  have h_step_hyp_31906 : Arithmetic2.LevelSeven.pp D w v 1 3 ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w v c.1 c.2)
      (Finset.mem_univ (1, 3))
  have h_sum_mem_hyp_66 : Arithmetic2.LevelSeven.pp D w v 2 3 ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w v c.1 c.2)
      (Finset.mem_univ (2, 3))
  have h_ne_hyp_146 : Arithmetic2.LevelSeven.pp D w v 0 1 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w v := le_max_left _ _
  have h_ne_hyp_416 : Arithmetic2.LevelSeven.pp D w v 2 3 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w v := le_max_right _ _
  have ne : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w v ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v := max_le h_eq_hyp_6922 h_sum_mem_hyp_66
  have IsConvexMeasureExistsPred82 : (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v * Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w v) ^ 7 ≤ Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ v ∧
      ((w (v 0) / w (v 3)) ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v ^ 2) ^ 7 ≤ Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ v := by
    unfold Arithmetic2.LevelSeven.PolynomialRingsNs1248
    rw [dif_pos hz]
    have hs := hz.choose_spec
    generalize hz.choose = i at hs ⊢
    have h_step_hyp_16064 : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (coreArithmeticDef_2112 i v) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v := combinatorics_graph_eq_lem_2988 D w v _
    have h_step_hyp_23606 : norm_le_lem w (coreArithmeticDef_2112 i v) = w (v 3) := (combinatorics_graph_eq_lem_3476 w v _).trans hnA
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    have h_norm_le_hyp_172 : ((Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v) ^ 2) ^ 7 ≤ Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ (coreArithmeticDef_2112 i v) →
        (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v * Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w v) ^ 7 ≤ Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ (coreArithmeticDef_2112 i v) ∧
        ((w (v 0) / w (v 3)) ^ 2 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v ^ 2) ^ 7 ≤
          Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ (coreArithmeticDef_2112 i v) := by
      intro h
      refine ⟨le_trans ?_ h, le_trans ?_ h⟩
      · rw [sq]
        gcongr
      · gcongr
        exact mul_le_of_le_one_left' (h_step_hyp_32098 2)
    rcases hi with rfl | rfl | rfl
    · rw [combinatorics_graph_eq_lem_386] at hs ⊢
      have h_le_hyp_10054 : w (v 0 + v 1) ≤ w (v 0) := (w.map_add _ _).trans (by rw [← matrix_linear_le_lem_662, max_self])
      have h0 : w (v 0 + v 1) = w (v 0) := by
        refine le_antisymm h_le_hyp_10054 (not_lt.1 fun hlt => hn ⟨hs, ?_, lt_of_le_of_lt h_le_hyp_10054 h_ne_zero_hyp_410⟩)
        rwa [← matrix_linear_le_lem_662]
      have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w v = w (v 0) / w (v 3) := by
        unfold matrix_linear_eq_of_mvpoly_poly_lem_4
        rw [hnA, ← matrix_linear_le_lem_662, h23, max_self, max_self, min_eq_left h_ne_zero_hyp_410.le]
      unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
      refine ⟨le_max_of_le_left (le_max_left _ _),
        le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))⟩
      rw [h0, hnA, mvpoly_poly_supp_mem_lem_114]
      field_simp
    · apply h_norm_le_hyp_172
      have hs1 : w (coreArithmeticDef_2112 1 v 0 + coreArithmeticDef_2112 1 v 1) = w (v 3) := by
        simp only [coreArithmeticDef_2112, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 1 = 2 by decide,
          Valuation.map_add_eq_of_lt_right _ (h23 ▸ h_ne_zero_hyp_410), h23]
      have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 1 v) = 1 := by
        unfold matrix_linear_eq_of_mvpoly_poly_lem_4
        rw [h_step_hyp_23606]
        simp only [coreArithmeticDef_2112, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 1 = 2 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 2 = 1 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 3 = 3 by decide,
          ← matrix_linear_le_lem_662, h23]
        simp only [max_eq_right h_ne_zero_hyp_410.le, min_self, div_self hN]
      unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hs1, h_step_hyp_23606, mvpoly_poly_supp_mem_lem_114, h_step_hyp_16064, div_self hN]
      simp
    · apply h_norm_le_hyp_172
      have hs1 : w (coreArithmeticDef_2112 2 v 0 + coreArithmeticDef_2112 2 v 1) = w (v 3) := by
        simp only [coreArithmeticDef_2112, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 1 = 3 by decide,
          Valuation.map_add_eq_of_lt_right _ h_ne_zero_hyp_410]
      have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 2 v) = 1 := by
        unfold matrix_linear_eq_of_mvpoly_poly_lem_4
        rw [h_step_hyp_23606]
        simp only [coreArithmeticDef_2112, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 1 = 3 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 2 = 2 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 3 = 1 by decide,
          ← matrix_linear_le_lem_662, h23]
        simp only [max_eq_right h_ne_zero_hyp_410.le, max_eq_left h_ne_zero_hyp_410.le, min_self, div_self hN]
      unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hs1, h_step_hyp_23606, mvpoly_poly_supp_mem_lem_114, h_step_hyp_16064, div_self hN]
      simp
  have deriv_coeff_nat_deg_le_lem_6 : ∀ x y : Γ, x ≤ y → y ^ 7 ≤ Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ v →
      x ^ 7 ≤ Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ v :=
    fun x y hxy hy => le_trans (by gcongr) hy
  unfold B
  apply combinatorics_graph_le_lem_966
  ·
    refine deriv_coeff_nat_deg_le_lem_6 _ _ ?_ IsConvexMeasureExistsPred82.1
    have e : (w (v 0) / w (v 3)) ^ 3 * (w (artinGaloisDef_26 D (v 1 / v 3)) * w (artinGaloisDef_26 D (v 0 / v 1))) ^ 7 =
        Arithmetic2.LevelSeven.pp D w v 1 3 * Arithmetic2.LevelSeven.pp D w v 0 1 := by
      rw [h_step_hyp_13354, witt_subspace_lt_lem_56]
      field_simp
    rw [e]
    exact mul_le_mul' h_step_hyp_31906 h_ne_hyp_146
  ·
    refine deriv_coeff_nat_deg_le_lem_6 _ _ ?_ IsConvexMeasureExistsPred82.1
    have e : (w (v 0) / w (v 3)) ^ 3 * (w (artinGaloisDef_26 D (v 1 / v 3)) * w (artinGaloisDef_26 D (v 2 / v 3))) ^ 7 =
        (w (v 0) / w (v 3)) ^ 2 * (Arithmetic2.LevelSeven.pp D w v 1 3 * Arithmetic2.LevelSeven.pp D w v 2 3) := by
      rw [h_step_hyp_13354, h_le_hyp_14884]
      field_simp
    rw [e]
    exact (mul_le_of_le_one_left' (h_step_hyp_32098 2)).trans (mul_le_mul' h_step_hyp_31906 h_ne_hyp_416)
  ·
    rcases max_choice (w (artinGaloisDef_26 D (v 0 / v 1))) (w (artinGaloisDef_26 D (v 1 / v 3))) with hm | hm <;> rw [hm]
    · refine deriv_coeff_nat_deg_le_lem_6 _ _ ?_ IsConvexMeasureExistsPred82.1
      have e : (w (v 0) / w (v 3)) ^ 3 * (w (v 0) / w (v 3) * w (artinGaloisDef_26 D (v 0 / v 1)) ^ 2) ^ 7 =
          (w (v 0) / w (v 3)) ^ 6 * (Arithmetic2.LevelSeven.pp D w v 0 1 * Arithmetic2.LevelSeven.pp D w v 0 1) := by
        rw [witt_subspace_lt_lem_56]
        field_simp
      rw [e]
      exact (mul_le_of_le_one_left' (h_step_hyp_32098 6)).trans (mul_le_mul' h_eq_hyp_6922 h_ne_hyp_146)
    · refine deriv_coeff_nat_deg_le_lem_6 _ _ ?_ IsConvexMeasureExistsPred82.2
      have e : (w (v 0) / w (v 3)) ^ 3 * (w (v 0) / w (v 3) * w (artinGaloisDef_26 D (v 1 / v 3)) ^ 2) ^ 7 =
          (w (v 0) / w (v 3)) ^ 2 * ((w (v 0) / w (v 3)) ^ 6 *
            (Arithmetic2.LevelSeven.pp D w v 1 3 * Arithmetic2.LevelSeven.pp D w v 1 3)) := by
        rw [h_step_hyp_13354]
        field_simp
      rw [e]
      gcongr
      rw [← sq]
      exact (mul_le_of_le_one_left' (h_step_hyp_32098 6)).trans (by gcongr)
  ·
    rw [← combinatorics_graph_eq_lem_1856 w v core_arithmetic_eq_lem_15176.ne matrix_linear_le_lem_662 h23]
    exact val_fld_2138

end CombinatoricsGraphNs1034


theorem CombinatoricsGraphNs1034 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (hN : IsPrimeSpectrumIdealNormIdealExistsPred34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (polynomial_rings_eq_lem_1442 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0) (hq : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : MatrixLinearExpansionNs D (S.w d) (u ∘ σ)) (h_eq_hyp_8490 : ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 (u ∘ σ)) (core_arithmetic_eq_lem_7230 : (∀ i, ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i (u ∘ σ))))
    (h_deriv_hyp_28 : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 0) < norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ)) (h2' : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 2) = norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ)) (h_eq_hyp_9622 : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 3) = norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ)) :
    nu_2 S.polynomial_rings_lt_lem_158 u (((u ∘ σ) 0 * complexAnalyticDef_2 D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      artinGaloisDef_26 D ((u ∘ σ) 1 / (u ∘ σ) 3) * artinGaloisDef_1432 D (u ∘ σ) / (u ∘ σ) 2) -
      (combinatoricsGraphDef_90 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.polynomial_rings_lt_lem_158 2 ^ 49 * PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
  have artin_galois_eq_lem_4258 : CoreArithmeticOneNs D (u ∘ σ) := CombinatoricsGraphNs1034.combinatorics_graph_prop_lem_522 hu σ
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 0) = S.polynomial_rings_lt_lem_158 ((u ∘ σ) 1) := CombinatoricsGraphNs1034.combinatorics_graph_eq_lem_4288 S d _ artin_galois_eq_lem_4258.ne h1
  have h23 : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 2) = S.polynomial_rings_lt_lem_158 ((u ∘ σ) 3) := h2'.trans h_eq_hyp_9622.symm
  have h_ne_zero_hyp_410 : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 0) < S.polynomial_rings_lt_lem_158 ((u ∘ σ) 3) := by rw [h_eq_hyp_9622]; exact h_deriv_hyp_28
  have hb1 := CombinatoricsGraphNs1034.combinatorics_graph_eq_of_sum_lem_32 S.polynomial_rings_lt_lem_158 (u ∘ σ) artin_galois_eq_lem_4258.eq (artin_galois_eq_lem_4258.ne 3) h23
  have val_fld_5610 := CombinatoricsGraphNs1034.combinatorics_graph_eq_lem_5654 D S.δ0 q0 (u ∘ σ) artin_galois_eq_lem_4258
  have val_fld_1540 := CombinatoricsGraphNs1034.combinatorics_graph_le_lem_2232 hA.2.1 D (u ∘ σ) artin_galois_eq_lem_4258 S.polynomial_rings_lt_lem_158 S.δ0 q0 h2 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442 matrix_linear_le_lem_662 h23 h_ne_zero_hyp_410
  have val_fld_1626 := CombinatoricsGraphNs1034.combinatorics_graph_le_lem_1560 hA.2.1 D (u ∘ σ) artin_galois_eq_lem_4258 S.polynomial_rings_lt_lem_158 S.δ0 q0 h2 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442 matrix_linear_le_lem_662 h23 h_ne_zero_hyp_410
  have val_fld_4990 := CombinatoricsGraphNs1034.combinatorics_graph_le_lem_1112 hA.2.1 D (u ∘ σ) artin_galois_eq_lem_4258 S.polynomial_rings_lt_lem_158 S.δ0 q0 h2 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442 matrix_linear_le_lem_662 h23 h_ne_zero_hyp_410
  have h_step_hyp_46810 := CombinatoricsGraphNs1034.combinatorics_graph_prop_lem_218 hA D (u ∘ σ) artin_galois_eq_lem_4258 S q0 q hB polynomial_rings_eq_lem_1442 hq d matrix_linear_le_lem_662 h23 h_ne_zero_hyp_410
  have h_mem_hyp_370 := CombinatoricsGraphNs1034.combinatorics_graph_le_lem_2470 D (u ∘ σ) artin_galois_eq_lem_4258 S.polynomial_rings_lt_lem_158 S.δ0 q0 h2 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442 h23
  have hc0 : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 3 * (CombinatoricsGraphNs1034.PolynomialRingsNs606 D S.δ0 q0 (u ∘ σ) - combinatoricsGraphDef_90 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0)) ≤
      S.polynomial_rings_lt_lem_158 2 * CombinatoricsGraphNs1034.P D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ σ) := by
    have e := congrArg S.polynomial_rings_lt_lem_158 val_fld_5610
    rw [map_mul, map_pow, hb1, one_pow, mul_one] at e
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ val_fld_1626.1 val_fld_1540) val_fld_1626.2) val_fld_4990
  have hdiff : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 3 * (CombinatoricsGraphNs1034.PolynomialRingsNs606 D S.δ0 q0 (u ∘ σ) - combinatoricsGraphDef_90 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤
      S.polynomial_rings_lt_lem_158 2 * CombinatoricsGraphNs1034.B D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ σ) := by
    have e : (u ∘ σ) 3 * (CombinatoricsGraphNs1034.PolynomialRingsNs606 D S.δ0 q0 (u ∘ σ) - combinatoricsGraphDef_90 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) =
        (u ∘ σ) 3 * (CombinatoricsGraphNs1034.PolynomialRingsNs606 D S.δ0 q0 (u ∘ σ) - combinatoricsGraphDef_90 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) +
        (u ∘ σ) 3 * (combinatoricsGraphDef_90 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0 - combinatoricsGraphDef_90 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) := by ring
    rw [e]
    exact (Valuation.map_add_le _ hc0 h_step_hyp_46810).trans (by gcongr)
  have h_eq_hyp_2426 := CombinatoricsGraphNs1034.combinatorics_graph_le_lem_3148 S.polynomial_rings_lt_lem_158 (u ∘ σ) artin_galois_eq_lem_4258.ne matrix_linear_le_lem_662 h23 _ _ hdiff
  have val_fld_2138 : nu_2 S.polynomial_rings_lt_lem_158 (u ∘ σ) (CombinatoricsGraphNs1034.PolynomialRingsNs606 D S.δ0 q0 (u ∘ σ)) ≤ PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ σ) :=
    ((hN K F D (u ∘ σ) artin_galois_eq_lem_4258 S.polynomial_rings_lt_lem_158 S.δ0 q0 h2 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442).2 _ (Or.inr ⟨core_arithmetic_eq_lem_7230, Or.inr ⟨h_deriv_hyp_28, h2', h_eq_hyp_9622, rfl⟩⟩)).1
  have h_eq_hyp_1778 : ((S.polynomial_rings_lt_lem_158 ((u ∘ σ) 0) / S.polynomial_rings_lt_lem_158 ((u ∘ σ) 3)) ^ 3 * CombinatoricsGraphNs1034.B D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ σ) ^ 7) ^ 7 ≤
      PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ σ) := by
    by_cases hz : IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 (u ∘ σ)
    · exact CombinatoricsGraphNs1034.combinatorics_graph_le_lem_2292 D (u ∘ σ) artin_galois_eq_lem_4258 S.polynomial_rings_lt_lem_158 S.δ0 q0 h2 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442 matrix_linear_le_lem_662 h23 h_ne_zero_hyp_410 h_eq_hyp_8490 hz val_fld_2138
    · exact CombinatoricsGraphNs1034.combinatorics_graph_le_lem_2916 D (u ∘ σ) artin_galois_eq_lem_4258 S.polynomial_rings_lt_lem_158 S.δ0 q0 h2 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442 matrix_linear_le_lem_662 h23 h_ne_zero_hyp_410 hz val_fld_2138
  have hsym : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ σ) = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := (hS K F D u hu S.polynomial_rings_lt_lem_158 S.δ0 q0 h2 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442).2.1 σ
  show nu_2 S.polynomial_rings_lt_lem_158 u (CombinatoricsGraphNs1034.PolynomialRingsNs606 D S.δ0 q0 (u ∘ σ) - combinatoricsGraphDef_90 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) ≤ _
  rw [← CombinatoricsGraphNs1034.combinatorics_graph_eq_lem_4244 S.polynomial_rings_lt_lem_158 u σ hσ, ← hsym]
  exact h_eq_hyp_2426.trans (by gcongr)

theorem combinatorics_graph_eq_lem_3212 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (h : w (x + y) < w y) :
    w x = w y := by
  by_contra coeff_ne_zero_of_val_lem
  rw [Valuation.map_add_of_distinct_val w coeff_ne_zero_of_val_lem] at h
  exact absurd h (not_lt.mpr (le_max_right _ _))

theorem combinatorics_graph_eq_lem_90 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x : Fin 4 → F) (a : Γ) (ha : a ≠ 0) (hx : ∀ k, w (x k) = a)
    (k l : Fin 4) :
    Arithmetic2.LevelSeven.pp D w x k l = w (x l * D (x k) - x k * D (x l)) ^ 7 / (a * a) ^ 6 / a ^ 2 := by
  have hA : norm_le_lem w x = a := by
    unfold norm_le_lem
    simp only [hx]
    exact Finset.sup_const Finset.univ_nonempty a
  have hk : x k ≠ 0 := fun h => ha (by rw [← hx k, h, map_zero])
  have hl : x l ≠ 0 := fun h => ha (by rw [← hx l, h, map_zero])
  have e : x k * x l * artinGaloisDef_26 D (x k / x l) ^ 7 =
      (x l * D (x k) - x k * D (x l)) ^ 7 / (x k * x l) ^ 6 := by
    unfold artinGaloisDef_26
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  unfold Arithmetic2.LevelSeven.pp
  rw [hA, e, map_div₀, map_pow, map_pow, map_mul, hx k, hx l]

theorem combinatorics_graph_not_of_sum_lem {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ k, v k ≠ 0) (hsum : ∑ k, v k = 0) (i : Fin 3)
    (hi : i ≠ 0) (h : MatrixLinearExpansionNs D w v) (h' : MatrixLinearExpansionNs D w (coreArithmeticDef_2112 i v)) : False := by
  have h_le_hyp_1842 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have h_eq_hyp_6922 : w (v 0) = w (v 1) := combinatorics_graph_eq_lem_3212 w h.2.1
  have h_sum_mem_hyp_66 : w (v 2) = w (v 3) := by
    apply combinatorics_graph_eq_lem_3212 w
    have e : v 2 + v 3 = -(v 0 + v 1) := by linear_combination h_le_hyp_1842
    rw [e, Valuation.map_neg]
    exact h.2.2
  obtain ⟨P, hP⟩ : ∃ P : Fin 4 → Fin 4 → F, P = fun k l => v l * D (v k) - v k * D (v l) :=
    ⟨_, rfl⟩
  have hPz : ∀ k, P k k = 0 := fun k => by simp only [hP, sub_self]
  have hPs : ∀ k l, w (P l k) = w (P k l) := fun k l => by
    rw [show P l k = -P k l by simp only [hP]; ring, Valuation.map_neg]
  have hD : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h_le_hyp_1842, map_zero]
  have hrel : ∀ l, P 0 l + P 1 l + P 2 l + P 3 l = 0 := fun l => by
    simp only [hP]
    linear_combination v l * hD - D (v l) * h_le_hyp_1842
  have det_eq_lem_342 : ∀ k₁ k₂ k₃ l, P k₁ l = -(P k₂ l + P k₃ l) →
      w (P k₁ l) ≤ max (w (P k₂ l)) (w (P k₃ l)) := fun k₁ k₂ k₃ l e => by
    rw [e, Valuation.map_neg]
    exact Valuation.map_add w _ _
  have ha : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 0)
  obtain ⟨f, hf⟩ : ∃ f : Γ → Γ, f = fun t => t ^ 7 / (w (v 0) * w (v 0)) ^ 6 / w (v 0) ^ 2 :=
    ⟨_, rfl⟩
  have polynomial_rings_le_lem_676 : Monotone f := fun s t hst => by
    simp only [hf, div_eq_mul_inv]
    exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hst 7) _) _
  have linear_recurrence_eq_lem_96 : f 0 = 0 := by simp [hf]
  have hpp : ∀ x : Fin 4 → F, (∀ k, w (x k) = w (v 0)) → ∀ k l,
      Arithmetic2.LevelSeven.pp D w x k l = f (w (x l * D (x k) - x k * D (x l))) :=
    fun x hx k l => by rw [hf]; exact combinatorics_graph_eq_lem_90 D w x _ ha hx k l
  have hep : ∀ x : Fin 4 → F, (∀ k, w (x k) = w (v 0)) → ∀ M,
      (∀ k l, f (w (x l * D (x k) - x k * D (x l))) ≤ M) → Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w x ≤ M :=
    fun x hx M hb => by
      unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
      refine Finset.sup_le fun c _ => ?_
      rw [hpp x hx]
      exact hb c.1 c.2
  have dg : ∀ M k, f (w (P k k)) ≤ M := fun M k => by rw [hPz, map_zero, linear_recurrence_eq_lem_96]; exact zero_le
  have IsMatrixSumEqPred2 : ∀ M k l, f (w (P k l)) ≤ M → f (w (P l k)) ≤ M := fun M k l hb => by
    rw [hPs]; exact hb
  have up : ∀ M k₁ k₂ k₃ l, P k₁ l = -(P k₂ l + P k₃ l) → f (w (P k₂ l)) ≤ M →
      f (w (P k₃ l)) ≤ M → f (w (P k₁ l)) ≤ M := fun M k₁ k₂ k₃ l e b₂ b₃ =>
    (polynomial_rings_le_lem_676 (det_eq_lem_342 k₁ k₂ k₃ l e)).trans (by rw [polynomial_rings_le_lem_676.map_max]; exact max_le b₂ b₃)
  fin_cases i
  · exact absurd rfl hi
  · have t : w (v 0) = w (v 2) := combinatorics_graph_eq_lem_3212 w h'.2.1
    have hx0 : ∀ k, w (v k) = w (v 0) := by
      intro k
      fin_cases k
      · rfl
      · exact h_eq_hyp_6922.symm
      · exact t.symm
      · exact h_sum_mem_hyp_66.symm.trans t.symm
    have hx1 : ∀ k, w (coreArithmeticDef_2112 1 v k) = w (v 0) := fun k => hx0 _
    set M := max (max (f (w (P 0 1))) (f (w (P 2 3)))) (max (f (w (P 0 2))) (f (w (P 1 3)))) with hM
    have b₁ : f (w (P 0 1)) ≤ M := le_max_of_le_left (le_max_left _ _)
    have b₂ : f (w (P 2 3)) ≤ M := le_max_of_le_left (le_max_right _ _)
    have b₃ : f (w (P 0 2)) ≤ M := le_max_of_le_right (le_max_left _ _)
    have b₄ : f (w (P 1 3)) ≤ M := le_max_of_le_right (le_max_right _ _)
    have h_le_hyp_11920 : f (w (P 0 3)) ≤ M :=
      up M 0 1 2 3 (by linear_combination hrel 3 - hPz 3) b₄ b₂
    have b₆ : f (w (P 1 2)) ≤ M :=
      up M 1 0 3 2 (by linear_combination hrel 2 - hPz 2) b₃ (IsMatrixSumEqPred2 M 2 3 b₂)
    have bound : ∀ k l, f (w (P k l)) ≤ M := by
      intro k l
      fin_cases k <;> fin_cases l
      all_goals first
        | exact dg M _ | exact b₁ | exact b₂ | exact b₃ | exact b₄ | exact h_le_hyp_11920 | exact b₆
        | exact IsMatrixSumEqPred2 M _ _ b₁ | exact IsMatrixSumEqPred2 M _ _ b₂ | exact IsMatrixSumEqPred2 M _ _ b₃ | exact IsMatrixSumEqPred2 M _ _ b₄
        | exact IsMatrixSumEqPred2 M _ _ h_le_hyp_11920 | exact IsMatrixSumEqPred2 M _ _ b₆
    have hn : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w v = max (f (w (P 0 1))) (f (w (P 2 3))) := by
      unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
      rw [hpp v hx0, hpp v hx0, hP]
    have hn' : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 1 v) = max (f (w (P 0 2))) (f (w (P 1 3))) := by
      unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
      rw [hpp _ hx1, hpp _ hx1, hP]
      rfl
    have he : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v ≤ M := hep v hx0 M fun k l => by
      have b := bound k l
      rw [hP] at b
      exact b
    have matrix_linear_eq_zero_lem_1192 : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (coreArithmeticDef_2112 1 v) ≤ M :=
      hep _ hx1 M fun k l => by
        have b := bound (Equiv.swap 1 (Fin.succ 1) k) (Equiv.swap 1 (Fin.succ 1) l)
        rw [hP] at b
        exact b
    have c1 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w v < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v := h.1
    have c2 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 1 v) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (coreArithmeticDef_2112 1 v) := h'.1
    rw [hn] at c1
    rw [hn'] at c2
    exact lt_irrefl M (max_lt (c1.trans_le he) (c2.trans_le matrix_linear_eq_zero_lem_1192))
  · have t : w (v 0) = w (v 3) := combinatorics_graph_eq_lem_3212 w h'.2.1
    have hx0 : ∀ k, w (v k) = w (v 0) := by
      intro k
      fin_cases k
      · rfl
      · exact h_eq_hyp_6922.symm
      · exact h_sum_mem_hyp_66.trans t.symm
      · exact t.symm
    have hx1 : ∀ k, w (coreArithmeticDef_2112 2 v k) = w (v 0) := fun k => hx0 _
    set M := max (max (f (w (P 0 1))) (f (w (P 2 3)))) (max (f (w (P 0 3))) (f (w (P 2 1)))) with hM
    have b₁ : f (w (P 0 1)) ≤ M := le_max_of_le_left (le_max_left _ _)
    have b₂ : f (w (P 2 3)) ≤ M := le_max_of_le_left (le_max_right _ _)
    have b₃ : f (w (P 0 3)) ≤ M := le_max_of_le_right (le_max_left _ _)
    have b₄ : f (w (P 2 1)) ≤ M := le_max_of_le_right (le_max_right _ _)
    have h_le_hyp_11920 : f (w (P 0 2)) ≤ M :=
      up M 0 1 3 2 (by linear_combination hrel 2 - hPz 2) (IsMatrixSumEqPred2 M 2 1 b₄) (IsMatrixSumEqPred2 M 2 3 b₂)
    have b₆ : f (w (P 1 3)) ≤ M :=
      up M 1 0 2 3 (by linear_combination hrel 3 - hPz 3) b₃ b₂
    have bound : ∀ k l, f (w (P k l)) ≤ M := by
      intro k l
      fin_cases k <;> fin_cases l
      all_goals first
        | exact dg M _ | exact b₁ | exact b₂ | exact b₃ | exact b₄ | exact h_le_hyp_11920 | exact b₆
        | exact IsMatrixSumEqPred2 M _ _ b₁ | exact IsMatrixSumEqPred2 M _ _ b₂ | exact IsMatrixSumEqPred2 M _ _ b₃ | exact IsMatrixSumEqPred2 M _ _ b₄
        | exact IsMatrixSumEqPred2 M _ _ h_le_hyp_11920 | exact IsMatrixSumEqPred2 M _ _ b₆
    have hn : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w v = max (f (w (P 0 1))) (f (w (P 2 3))) := by
      unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
      rw [hpp v hx0, hpp v hx0, hP]
    have hn' : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 2 v) = max (f (w (P 0 3))) (f (w (P 2 1))) := by
      unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
      rw [hpp _ hx1, hpp _ hx1, hP]
      rfl
    have he : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v ≤ M := hep v hx0 M fun k l => by
      have b := bound k l
      rw [hP] at b
      exact b
    have matrix_linear_eq_zero_lem_1192 : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (coreArithmeticDef_2112 2 v) ≤ M :=
      hep _ hx1 M fun k l => by
        have b := bound (Equiv.swap 1 (Fin.succ 2) k) (Equiv.swap 1 (Fin.succ 2) l)
        rw [hP] at b
        exact b
    have c1 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w v < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v := h.1
    have c2 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 2 v) < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (coreArithmeticDef_2112 2 v) := h'.1
    rw [hn] at c1
    rw [hn'] at c2
    exact lt_irrefl M (max_lt (c1.trans_le he) (c2.trans_le matrix_linear_eq_zero_lem_1192))

theorem combinatorics_graph_eq_zero_lem_564 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (hN : IsPrimeSpectrumIdealNormIdealExistsPred34) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (polynomial_rings_eq_lem_1442 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0) (hq : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : MatrixLinearExpansionNs D (S.w d) (u ∘ σ)) (hno : ¬ ∃ E'', IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ σ) E'') :
    ∃ τ : Perm (Fin 4), τ 0 = 0 ∧ ∃ E'', IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 ((u ∘ σ) ∘ τ) E'' ∧
      nu_2 S.polynomial_rings_lt_lem_158 u (E'' - (combinatoricsGraphDef_90 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.polynomial_rings_lt_lem_158 2 ^ 49 * PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
  exfalso
  have coeff_ne_zero_of_val_lem : ∀ k, (u ∘ σ) k ≠ 0 := fun k => hu.ne _
  have hsum : ∑ k, (u ∘ σ) k = 0 := by
    rw [← hu.eq]
    exact Equiv.sum_comp σ u
  have h_step_hyp_31850 : ∃ i, MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i (u ∘ σ)) := by
    by_contra core_arithmetic_eq_lem_7230
    push_neg at core_arithmetic_eq_lem_7230
    apply hno
    have hle : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 0) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ) :=
      Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 ((u ∘ σ) i)) (Finset.mem_univ 0)
    rcases hle.eq_or_lt with heq | hlt
    · exact ⟨_, Or.inr ⟨core_arithmetic_eq_lem_7230, Or.inl ⟨heq, rfl⟩⟩⟩
    · have h_le_hyp_1842 : (u ∘ σ) 0 + (u ∘ σ) 1 + (u ∘ σ) 2 + (u ∘ σ) 3 = 0 := by
        simpa [Fin.sum_univ_four] using hsum
      have h_eq_hyp_6922 : S.w d ((u ∘ σ) 0) = S.w d ((u ∘ σ) 1) := combinatorics_graph_eq_lem_3212 (S.w d) h1.2.1
      have h_sum_mem_hyp_66 : S.w d ((u ∘ σ) 2) = S.w d ((u ∘ σ) 3) := by
        apply combinatorics_graph_eq_lem_3212 (S.w d)
        have e : (u ∘ σ) 2 + (u ∘ σ) 3 = -((u ∘ σ) 0 + (u ∘ σ) 1) := by
          linear_combination h_le_hyp_1842
        rw [e, Valuation.map_neg]
        exact h1.2.2
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => S.w d ((u ∘ σ) i))
      have hj' : norm_le_lem (S.w d) (u ∘ σ) = S.w d ((u ∘ σ) j) := hj
      have top : S.w d ((u ∘ σ) 0) = norm_le_lem (S.w d) (u ∘ σ) ∨
          (S.w d ((u ∘ σ) 2) = norm_le_lem (S.w d) (u ∘ σ) ∧ S.w d ((u ∘ σ) 3) = norm_le_lem (S.w d) (u ∘ σ)) := by
        fin_cases j
        · exact Or.inl hj'.symm
        · exact Or.inl (h_eq_hyp_6922.trans hj'.symm)
        · exact Or.inr ⟨hj'.symm, h_sum_mem_hyp_66.symm.trans hj'.symm⟩
        · exact Or.inr ⟨h_sum_mem_hyp_66.trans hj'.symm, hj'.symm⟩
      rcases top with t | ⟨t2, matrix_linear_le_lem_2088⟩
      · exact absurd (combinatorics_graph_eq_lem_2750 S d _ 0 t) hlt.ne
      · exact ⟨_, Or.inr ⟨core_arithmetic_eq_lem_7230, Or.inr ⟨hlt, combinatorics_graph_eq_lem_2750 S d _ 2 t2,
          combinatorics_graph_eq_lem_2750 S d _ 3 matrix_linear_le_lem_2088, rfl⟩⟩⟩
  obtain ⟨i, hi⟩ := h_step_hyp_31850
  by_cases matrix_linear_eq_zero_lem_1390 : i = 0
  · subst matrix_linear_eq_zero_lem_1390
    apply hno
    have e : coreArithmeticDef_2112 0 (u ∘ σ) = u ∘ σ := by
      funext k
      simp [coreArithmeticDef_2112]
    rw [e] at hi
    exact ⟨_, Or.inl ⟨hi, rfl⟩⟩
  · exact combinatorics_graph_not_of_sum_lem D (S.w d) (u ∘ σ) coeff_ne_zero_of_val_lem hsum i matrix_linear_eq_zero_lem_1390 h1 (combinatorics_graph_prop_lem_1524 S d _ hi)

end CombinatoricsGraphNs816

theorem combinatorics_graph_lt_lem_528 : IsWittSubspaceEqPred1026 := by
  intro hA hS hN K F _ _ _ _ _ D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d σ E E' hσ hE h_exp_le_hyp_114
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have val_fld_4070 := hN K F D u hu S.polynomial_rings_lt_lem_158 S.δ0 q0 h2 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442
  suffices key : ∃ σ' : Perm (Fin 4), σ' 0 = 0 ∧ ∃ E'', IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ σ') E'' ∧
      nu_2 S.polynomial_rings_lt_lem_158 u (E'' - E') ≤ S.polynomial_rings_lt_lem_158 2 ^ 49 * PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u by
    obtain ⟨σ', hσ', E'', h_step_hyp_398, hc⟩ := key
    have h1 := (val_fld_4070.2 E hE).2 σ' E'' hσ' h_step_hyp_398
    calc nu_2 S.polynomial_rings_lt_lem_158 u (E - E') = nu_2 S.polynomial_rings_lt_lem_158 u ((E - E'') + (E'' - E')) := by rw [sub_add_sub_cancel]
      _ ≤ max (nu_2 S.polynomial_rings_lt_lem_158 u (E - E'')) (nu_2 S.polynomial_rings_lt_lem_158 u (E'' - E')) := CombinatoricsGraphNs816.combinatorics_graph_le_lem_2486 _ _ _ _
      _ ≤ _ := max_le h1 hc
  have h_poly_mem_hyp_8 : (∀ i, ¬ MatrixLinearExpansionNs D (S.w d) (coreArithmeticDef_2112 i (u ∘ σ))) → ∀ i, ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i (u ∘ σ)) :=
    fun h i hn => h i (CombinatoricsGraphNs816.combinatorics_graph_prop_lem_1524 S d _ hn)
  have hle : S.polynomial_rings_lt_lem_158 ((u ∘ σ) 0) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ σ) :=
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 ((u ∘ σ) i)) (Finset.mem_univ 0)
  rcases h_exp_le_hyp_114 with ⟨hn, rfl⟩ | ⟨core_arithmetic_eq_lem_7230, ⟨h0, rfl⟩ | ⟨hlt, h2t, h_step_hyp_30752, rfl⟩⟩
  ·
    by_cases core_arithmetic_le_lem_1142 : MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 (u ∘ σ)
    · exact ⟨σ, hσ, _, Or.inl ⟨core_arithmetic_le_lem_1142, rfl⟩,
        CombinatoricsGraphNs816.combinatorics_graph_prop_lem_48 hA hS hN D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d σ hσ hn core_arithmetic_le_lem_1142⟩
    by_cases hc : ∃ E'', IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ σ) E''
    · obtain ⟨E'', h_step_hyp_398⟩ := hc
      rcases h_step_hyp_398 with ⟨h, _⟩ | ⟨h_step_hyp_55898, ⟨h0, rfl⟩ | ⟨h_eq_hyp_2556, h_le_hyp_11598, h_le_hyp_10858, rfl⟩⟩
      · exact absurd h core_arithmetic_le_lem_1142
      · exact ⟨σ, hσ, _, Or.inr ⟨h_step_hyp_55898, Or.inl ⟨h0, rfl⟩⟩,
          CombinatoricsGraphNs816.combinatorics_graph_prop_lem_454 hA hS hN D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d σ hσ hn core_arithmetic_le_lem_1142 h_step_hyp_55898 h0⟩
      · exact ⟨σ, hσ, _, Or.inr ⟨h_step_hyp_55898, Or.inr ⟨h_eq_hyp_2556, h_le_hyp_11598, h_le_hyp_10858, rfl⟩⟩,
          CombinatoricsGraphNs816.CombinatoricsGraphNs1034 hA hS hN D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d σ hσ hn core_arithmetic_le_lem_1142 h_step_hyp_55898 h_eq_hyp_2556 h_le_hyp_11598 h_le_hyp_10858⟩
    · obtain ⟨τ, hτ, E'', h_step_hyp_398, hc'⟩ := CombinatoricsGraphNs816.combinatorics_graph_eq_zero_lem_564 hA hS hN D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d σ hσ hn hc
      refine ⟨τ.trans σ, by simp [hτ, hσ], E'', ?_, hc'⟩
      have e : u ∘ ⇑(τ.trans σ) = (u ∘ σ) ∘ τ := by ext; simp
      rw [e]; exact h_step_hyp_398
  ·
    have h_deriv_hyp_28 := CombinatoricsGraphNs816.combinatorics_graph_eq_lem_2750 S d _ 0 h0
    refine ⟨σ, hσ, _, Or.inr ⟨h_poly_mem_hyp_8 core_arithmetic_eq_lem_7230, Or.inl ⟨h_deriv_hyp_28, rfl⟩⟩, ?_⟩
    by_cases hz : IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u
    · exact CombinatoricsGraphNs816.combinatorics_graph_prop_lem_568 hA hS hN D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d σ hσ core_arithmetic_eq_lem_7230 h0 (h_poly_mem_hyp_8 core_arithmetic_eq_lem_7230) h_deriv_hyp_28 hz
    · exact CombinatoricsGraphNs816.combinatorics_graph_prop_lem_1636 hA hS hN D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d σ hσ core_arithmetic_eq_lem_7230 h0 (h_poly_mem_hyp_8 core_arithmetic_eq_lem_7230) h_deriv_hyp_28 hz
  ·
    have h2' := CombinatoricsGraphNs816.combinatorics_graph_eq_lem_2750 S d _ 2 h2t
    have h_eq_hyp_9622 := CombinatoricsGraphNs816.combinatorics_graph_eq_lem_2750 S d _ 3 h_step_hyp_30752
    rcases lt_or_eq_of_le hle with hlt' | heq'
    · refine ⟨σ, hσ, _, Or.inr ⟨h_poly_mem_hyp_8 core_arithmetic_eq_lem_7230, Or.inr ⟨hlt', h2', h_eq_hyp_9622, rfl⟩⟩, ?_⟩
      by_cases hz : IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u
      · exact CombinatoricsGraphNs816.combinatorics_graph_prop_lem_724 hA hS hN D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d σ hσ core_arithmetic_eq_lem_7230 hlt h2t h_step_hyp_30752 (h_poly_mem_hyp_8 core_arithmetic_eq_lem_7230) hlt' h2' h_eq_hyp_9622 hz
      · exact CombinatoricsGraphNs816.combinatorics_graph_prop_lem_170 hA hS hN D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d σ hσ core_arithmetic_eq_lem_7230 hlt h2t h_step_hyp_30752 (h_poly_mem_hyp_8 core_arithmetic_eq_lem_7230) hlt' h2' h_eq_hyp_9622 hz
    · refine ⟨σ, hσ, _, Or.inr ⟨h_poly_mem_hyp_8 core_arithmetic_eq_lem_7230, Or.inl ⟨heq', rfl⟩⟩, ?_⟩
      by_cases hz : IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u
      · exact CombinatoricsGraphNs816.combinatorics_graph_prop_lem_1350 hA hS hN D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d σ hσ core_arithmetic_eq_lem_7230 hlt h2t h_step_hyp_30752 (h_poly_mem_hyp_8 core_arithmetic_eq_lem_7230) heq' h2' h_eq_hyp_9622 hz
      · exact CombinatoricsGraphNs816.combinatorics_graph_prop_lem_92 hA hS hN D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d σ hσ core_arithmetic_eq_lem_7230 hlt h2t h_step_hyp_30752 (h_poly_mem_hyp_8 core_arithmetic_eq_lem_7230) heq' h2' h_eq_hyp_9622 hz

end Arithmetic2.LevelSeven

import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical

namespace CombinatoricsGraphNs758

theorem combinatorics_graph_exists_lem_70 (γ : Γ) :
    γ = 0 ∨ ∃ (r : ℝ) (n : ℤ), γ = ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rcases eq_or_ne γ 0 with h | h
  · exact Or.inl h
  · refine Or.inr ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
      (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
    conv_lhs => rw [← WithZero.coe_unzero h]
    rfl

theorem combinatorics_graph_eq_lem_3046 (r : ℝ) (n : ℤ) :
    matrixLinearDef_900 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold matrixLinearDef_900
  split_ifs with h
  · exact absurd h WithZero.coe_ne_zero
  · rw [WithZero.unzero_coe]
    rfl

theorem combinatorics_graph_eq_lem_5540 (r : ℝ) (n : ℤ) :
    IsPolynomialRingsIffPred48 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold IsPolynomialRingsIffPred48
  split_ifs with h
  · exact absurd h WithZero.coe_ne_zero
  · rw [WithZero.unzero_coe]
    rfl

theorem combinatorics_graph_iff_of_mono_lem : ∃ φ : Γ →*₀ Γ, Monotone φ ∧ (∀ γ, IsPolynomialRingsIffPred48 γ = 0 → φ γ = γ) ∧
    ∀ a b : Γ, matrixLinearDef_900 a = matrixLinearDef_900 b → (a = 0 ↔ b = 0) → φ a = φ b := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
        congr 1 }
  have hf : Monotone f := by
    intro x y hxy
    have hxy' := Multiplicative.toAdd_le.mpr hxy
    rw [← Multiplicative.toAdd_le]
    show (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)) : ℝ ×ₗ ℤ) ≤
      toLex ((ofLex (Multiplicative.toAdd y)).1, (0 : ℤ))
    rw [Prod.Lex.toLex_le_toLex']
    exact ⟨Prod.Lex.monotone_fst (Multiplicative.toAdd x) (Multiplicative.toAdd y) hxy',
      fun _ => le_rfl⟩
  have artin_galois_eq_lem_782 : ∀ (r : ℝ) (n : ℤ), WithZero.map' f ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := fun r n => rfl
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, fun γ hγ => ?_, fun a b hab hz => ?_⟩
  · rcases combinatorics_graph_exists_lem_70 γ with h | ⟨r, n, rfl⟩
    · rw [h]; rfl
    · rw [combinatorics_graph_eq_lem_5540] at hγ
      have hn : n = 0 := by omega
      rw [artin_galois_eq_lem_782, hn]
  · rcases combinatorics_graph_exists_lem_70 a with ha | ⟨r, n, rfl⟩
    · have hb : b = 0 := hz.mp ha
      rw [ha, hb]
    · rcases combinatorics_graph_exists_lem_70 b with hb | ⟨r', n', rfl⟩
      · exact absurd (hz.mpr hb) WithZero.coe_ne_zero
      · rw [combinatorics_graph_eq_lem_3046, combinatorics_graph_eq_lem_3046] at hab
        rw [artin_galois_eq_lem_782, artin_galois_eq_lem_782, hab]

theorem artin_galois_le_lem_3494 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) :
    S.w d 2 < 1 ∧ S.polynomial_rings_lt_lem_158 2 < 1 ∧
      ∀ v : Fin 4 → F, polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 v < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 v → polynomial_rings_eq_lem_2 D (S.w d) v < tensor_liouville_eq_lem D (S.w d) v := by
  obtain ⟨φ, h_measurable_hyp_72, h_step_hyp_44796, h_log_eq_hyp_18⟩ := combinatorics_graph_iff_of_mono_lem
  have hw : ∀ g, φ (S.w d g) = S.polynomial_rings_lt_lem_158 g := by
    intro g
    rw [h_log_eq_hyp_18 (S.w d g) (S.polynomial_rings_lt_lem_158 g) (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])]
    exact h_step_hyp_44796 _ (S.prop_fld_810 g)
  have h2 : S.w d 2 = S.polynomial_rings_lt_lem_158 2 := by
    have hc := S.const d 2
    rw [map_ofNat] at hc
    rw [← h_step_hyp_44796 _ hc, hw]
  have hs : S.polynomial_rings_lt_lem_158 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  refine ⟨h2 ▸ hs, hs, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  have polynomial_rings_eq_lem_496 : (⊥ : Γ) = 0 := rfl
  have hbot : φ ⊥ = ⊥ := by rw [polynomial_rings_eq_lem_496, map_zero]
  have hsup : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y := fun x y => h_measurable_hyp_72.map_sup x y
  have hnA : φ (norm_le_lem (S.w d) v) = norm_le_lem S.polynomial_rings_lt_lem_158 v := by
    unfold Arithmetic2.CoreArithmeticNs2070.norm_le_lem
    rw [Finset.apply_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun i _ => hw (v i)
  have hpp : ∀ i j, φ (pp D (S.w d) v i j) = pp D S.polynomial_rings_lt_lem_158 v i j := by
    intro i j
    unfold Arithmetic2.LevelSeven.pp
    rw [map_div₀, map_pow, hw, hnA]
  have hep : φ (tensor_liouville_eq_lem D (S.w d) v) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 v := by
    unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    rw [Finset.apply_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun c _ => hpp c.1 c.2
  have hnn : φ (polynomial_rings_eq_lem_2 D (S.w d) v) = polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 v := by
    unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
    rw [hsup, hpp, hpp]
  by_contra h
  have hle := h_measurable_hyp_72 (not_lt.mp h)
  rw [hep, hnn] at hle
  exact absurd core_arithmetic_eq_lem_15176 (not_lt.mpr hle)

theorem combinatorics_graph_eq_lem_2672 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    combinatoricsGraphDef_306 D δ' g h - combinatoricsGraphDef_306 D δ g h =
      ((δ' g - δ g - φ * D g) / g * artinGaloisDef_26 D h - (δ' h - δ h - φ * D h) / h * artinGaloisDef_26 D g) / 2 := by
  unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
  rw [← sub_div]
  congr 1
  field_simp
  ring

theorem artin_galois_le_lem_2324 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (g h : F) :
    S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D (S.δ d) g h - combinatoricsGraphDef_306 D S.δ0 g h) ≤ max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D g)) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  by_cases hg : g = 0
  · simp [hg, combinatoricsGraphDef_306, symbol]
  by_cases hh : h = 0
  · simp [hh, combinatoricsGraphDef_306, symbol]
  by_cases h2 : (2 : F) = 0
  · rw [combinatorics_graph_eq_lem_2672 K F D S.δ0 (S.δ d) φ g h hg hh, h2, div_zero, map_zero]
    exact zero_le
  have core_arithmetic_exists_lem_718 : 0 < S.polynomial_rings_lt_lem_158 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h2)
  have he : ∀ x : F, x ≠ 0 → S.polynomial_rings_lt_lem_158 ((S.δ d x - S.δ0 x - φ * D x) / x) ≤ S.polynomial_rings_lt_lem_158 2 := by
    intro x hx
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))]
    exact hφ x
  rw [combinatorics_graph_eq_lem_2672 K F D S.δ0 (S.δ d) φ g h hg hh, map_div₀, div_le_iff₀ core_arithmetic_exists_lem_718]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' (he g hg) (le_max_right _ _)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' (he h hh) (le_max_left _ _)

theorem mono_iff_lem_16 : ∃ ρ : Γ →*₀ WithZero (Multiplicative ℝ), Monotone ρ ∧
    (∀ x y : Γ, ρ x = ρ y → matrixLinearDef_900 x = matrixLinearDef_900 y) ∧
    (∀ x y : Γ, (x = 0 ↔ y = 0) → matrixLinearDef_900 x = matrixLinearDef_900 y → ρ x = ρ y) := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
    { toFun := fun x => Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1 ≤
      Multiplicative.ofAdd (ofLex (Multiplicative.toAdd y)).1
    rw [Multiplicative.ofAdd_le]
    exact Prod.Lex.monotone_fst _ _ hxy
  have hlg : ∀ a : Multiplicative (ℝ ×ₗ ℤ), matrixLinearDef_900 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
    intro a
    unfold matrixLinearDef_900
    simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, ?_, ?_⟩
  · intro x y h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · simp [WithZero.map'_coe] at h
    · simp [WithZero.map'_coe] at h
    · rename_i a b
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj] at h
      rw [hlg, hlg]
      exact Multiplicative.ofAdd.injective h
  · intro x y hz h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · exact absurd (hz.1 rfl) WithZero.coe_ne_zero
    · exact absurd (hz.2 rfl) WithZero.coe_ne_zero
    · rename_i a b
      rw [hlg, hlg] at h
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj]
      show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd a)).1 =
        Multiplicative.ofAdd (ofLex (Multiplicative.toAdd b)).1
      rw [h]

theorem prod_eq_of_mono_lem {F : Type} [Field F] {K : Type} [Field K] [Algebra K F]
    (D : Derivation K F F) (ρ : Γ →*₀ WithZero (Multiplicative ℝ)) (hm : Monotone ρ)
    (w w' : Valuation F Γ) (hw : ∀ g, ρ (w g) = ρ (w' g)) (v : Fin 4 → F) (X : F) :
    ρ (tensor_liouville_eq_lem D w v) = ρ (tensor_liouville_eq_lem D w' v) ∧
      ρ (w ((∏ i, v i) * X ^ 7) / norm_le_lem w v ^ 4) = ρ (w' ((∏ i, v i) * X ^ 7) / norm_le_lem w' v ^ 4) := by
  have hsup : ∀ {ι : Type} (s : Finset ι) (f : ι → Γ), ρ (s.sup f) = s.sup (ρ ∘ f) :=
    fun s f => Finset.apply_sup_eq_sup_comp_of_linearOrder ρ hm (map_zero ρ)
  have hn : ρ (norm_le_lem w v) = ρ (norm_le_lem w' v) := by
    unfold norm_le_lem; rw [hsup, hsup]; congr 1; funext i; exact hw _
  refine ⟨?_, ?_⟩
  · unfold tensor_liouville_eq_lem; rw [hsup, hsup]; congr 1; funext c
    simp only [Function.comp, pp, map_div₀, map_pow, hn, hw]
  · rw [map_div₀, map_div₀, map_pow, map_pow, hn, hw]

theorem prod_le_lem_62 {F : Type} [Field F] {K : Type} [Field K] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (X : F)
    (h : w X ≤ max (w (artinGaloisDef_26 D (v 1 / v 3))) (w (artinGaloisDef_26 D (v 2 / v 3)))) :
    w ((∏ i, v i) * X ^ 7) / norm_le_lem w v ^ 4 ≤ tensor_liouville_eq_lem D w v := by
  have hn : ∀ i, w (v i) ≤ norm_le_lem w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hpe : ∀ i j, pp D w v i j ≤ tensor_liouville_eq_lem D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  by_cases hN : norm_le_lem w v = 0
  · rw [hN, zero_pow (by norm_num), div_zero]; exact zero_le
  have hN2 : (0 : Γ) < norm_le_lem w v ^ 2 := pow_pos (zero_lt_iff.2 hN) 2
  have hq : ∀ a b, w (v a) * w (v b) / norm_le_lem w v ^ 2 ≤ 1 := fun a b =>
    (div_le_one₀ hN2).2 (by rw [sq]; exact mul_le_mul' (hn a) (hn b))
  have h4 : norm_le_lem w v ^ 4 = norm_le_lem w v ^ 2 * norm_le_lem w v ^ 2 := by rw [← pow_add]
  rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  rcases le_total (w (artinGaloisDef_26 D (v 1 / v 3))) (w (artinGaloisDef_26 D (v 2 / v 3))) with h1 | h1
  · rw [max_eq_right h1] at h
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w X ^ 7 / norm_le_lem w v ^ 4
        ≤ w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (artinGaloisDef_26 D (v 2 / v 3)) ^ 7 / norm_le_lem w v ^ 4 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
      _ = pp D w v 2 3 * (w (v 0) * w (v 1) / norm_le_lem w v ^ 2) := by
          unfold pp; rw [div_mul_div_comm, ← h4, map_mul, map_mul, map_pow]; congr 1
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ pp D w v 2 3 * 1 := mul_le_mul_right (hq 0 1) _
      _ ≤ tensor_liouville_eq_lem D w v := by rw [mul_one]; exact hpe 2 3
  · rw [max_eq_left h1] at h
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w X ^ 7 / norm_le_lem w v ^ 4
        ≤ w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (artinGaloisDef_26 D (v 1 / v 3)) ^ 7 / norm_le_lem w v ^ 4 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
      _ = pp D w v 1 3 * (w (v 0) * w (v 2) / norm_le_lem w v ^ 2) := by
          unfold pp; rw [div_mul_div_comm, ← h4, map_mul, map_mul, map_pow]; congr 1
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ pp D w v 1 3 * 1 := mul_le_mul_right (hq 0 2) _
      _ ≤ tensor_liouville_eq_lem D w v := by rw [mul_one]; exact hpe 1 3

theorem artin_galois_prop_lem_2148 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (v : Fin 4 → F) :
    matrixLinearDef_900 (max (tensor_liouville_eq_lem D (S.w d) v) (det_deriv_eq_lem_6 D (S.w d) (S.δ d) v)) = matrixLinearDef_900 (max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 v) (det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 v)) := by
  obtain ⟨ρ, hm, hlg, hρ⟩ := mono_iff_lem_16
  apply hlg
  have hw : ∀ g, ρ (S.w d g) = ρ (S.polynomial_rings_lt_lem_158 g) := fun g =>
    hρ _ _ (by rw [Valuation.zero_iff, Valuation.zero_iff]) (S.size d g)
  have hw0 : ∀ g, ρ (S.polynomial_rings_lt_lem_158 g) = ρ (S.polynomial_rings_lt_lem_158 g) := fun _ => rfl
  set MatrixLinearNs766 := combinatoricsGraphDef_306 D S.δ0 (v 1 / v 3) (v 2 / v 3) with h_step_hyp_61424
  set h_eq_hyp_9196 := combinatoricsGraphDef_306 D (S.δ d) (v 1 / v 3) (v 2 / v 3) with h_mem_hyp_2866
  have h_lt_hyp_170 : det_deriv_eq_lem_6 D (S.w d) (S.δ d) v = S.w d ((∏ i, v i) * h_eq_hyp_9196 ^ 7) / norm_le_lem (S.w d) v ^ 4 := rfl
  have hj0 : det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 v = S.polynomial_rings_lt_lem_158 ((∏ i, v i) * MatrixLinearNs766 ^ 7) / norm_le_lem S.polynomial_rings_lt_lem_158 v ^ 4 := rfl
  obtain ⟨he, h_step_hyp_34420⟩ := prod_eq_of_mono_lem D ρ hm (S.w d) S.polynomial_rings_lt_lem_158 hw v h_eq_hyp_9196
  rw [hm.map_max, hm.map_max, he, h_lt_hyp_170, h_step_hyp_34420, hj0]
  have hB : S.polynomial_rings_lt_lem_158 (h_eq_hyp_9196 - MatrixLinearNs766) ≤ max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 1 / v 3))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 2 / v 3))) :=
    artin_galois_le_lem_2324 K F D S d (v 1 / v 3) (v 2 / v 3)
  by_cases hc : max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 1 / v 3))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 2 / v 3))) < S.polynomial_rings_lt_lem_158 MatrixLinearNs766
  · have hx : S.polynomial_rings_lt_lem_158 h_eq_hyp_9196 = S.polynomial_rings_lt_lem_158 MatrixLinearNs766 := by
      have := Valuation.map_add_eq_of_lt_left S.polynomial_rings_lt_lem_158 (lt_of_le_of_lt hB hc)
      rwa [add_sub_cancel] at this
    rw [map_mul, map_mul, map_pow, map_pow, hx]
  · push Not at hc
    have hd : S.polynomial_rings_lt_lem_158 h_eq_hyp_9196 ≤ max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 1 / v 3))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (v 2 / v 3))) := by
      have := Valuation.map_add S.polynomial_rings_lt_lem_158 MatrixLinearNs766 (h_eq_hyp_9196 - MatrixLinearNs766)
      rw [add_sub_cancel] at this
      exact this.trans (max_le hc hB)
    rw [max_eq_left (hm (prod_le_lem_62 D S.polynomial_rings_lt_lem_158 v h_eq_hyp_9196 hd)),
      max_eq_left (hm (prod_le_lem_62 D S.polynomial_rings_lt_lem_158 v MatrixLinearNs766 hc))]

theorem combinatorics_graph_eq_zero_lem_288 (γ : Γ) (n : ℕ) (hn : n ≠ 0) : matrixLinearDef_900 (γ ^ n) = n * matrixLinearDef_900 γ := by
  by_cases h : γ = 0
  · subst h; simp [matrixLinearDef_900, zero_pow hn]
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
    rw [← WithZero.coe_pow]
    simp [matrixLinearDef_900, toAdd_pow]

theorem combinatorics_graph_eq_lem_2680 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    matrixLinearDef_900 (max a b) = max (matrixLinearDef_900 a) (matrixLinearDef_900 b) := by
  have key : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → x ≤ y → matrixLinearDef_900 x ≤ matrixLinearDef_900 y := by
    intro x y hx hy hxy
    obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
    simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
    exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hxy))
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (key a b ha hb h)]
  · rw [max_eq_left h, max_eq_left (key b a hb ha h)]

theorem combinatorics_graph_eq_lem_2504 (f : Fin 4 → Γ) (hf : ∀ k, f k ≠ 0) :
    matrixLinearDef_900 (Finset.univ.sup f) = max (matrixLinearDef_900 (f 0)) (max (matrixLinearDef_900 (f 1)) (max (matrixLinearDef_900 (f 2)) (matrixLinearDef_900 (f 3)))) := by
  have hs : Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      fin_cases k <;> simp
    · simp only [max_le_iff]
      exact ⟨Finset.le_sup (Finset.mem_univ _), Finset.le_sup (Finset.mem_univ _),
        Finset.le_sup (Finset.mem_univ _), Finset.le_sup (Finset.mem_univ _)⟩
  have coeff_ne_zero_of_val_lem : ∀ a b : Γ, a ≠ 0 → max a b ≠ 0 := fun a b ha h =>
    ha (le_antisymm (h ▸ le_max_left a b) zero_le')
  rw [hs, combinatorics_graph_eq_lem_2680 (hf 0) (coeff_ne_zero_of_val_lem _ _ (hf 1)), combinatorics_graph_eq_lem_2680 (hf 1) (coeff_ne_zero_of_val_lem _ _ (hf 2)),
    combinatorics_graph_eq_lem_2680 (hf 2) (hf 3)]

theorem combinatorics_graph_eq_lem_5078 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem combinatorics_graph_eq_lem_6098 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : tensor_liouville_eq_lem D w (u ∘ σ) = tensor_liouville_eq_lem D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [combinatorics_graph_eq_lem_5078]; rfl
  unfold tensor_liouville_eq_lem
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem combinatorics_graph_ne_zero_lem_300 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) : tensor_liouville_eq_lem D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
  have hij : u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
  have hom : artinGaloisDef_26 D (u i / u j) ≠ 0 := div_ne_zero h hij
  have hnA : norm_le_lem w u ≠ 0 := by
    intro h0
    have : w (u 0) ≤ norm_le_lem w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    rw [h0] at this
    exact (Valuation.ne_zero_iff w).mpr (hu.ne 0) (le_antisymm this zero_le')
  have hpp : pp D w u i j ≠ 0 := by
    unfold pp
    refine div_ne_zero ?_ (pow_ne_zero _ hnA)
    exact (Valuation.ne_zero_iff w).mpr
      (mul_ne_zero (mul_ne_zero (hu.ne i) (hu.ne j)) (pow_ne_zero _ hom))
  intro h0
  have : pp D w u i j ≤ tensor_liouville_eq_lem D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  rw [h0] at this
  exact hpp (le_antisymm this zero_le')

theorem combinatorics_graph_eq_lem_5610 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) :
    max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) =
      Finset.univ.sup fun k =>
        max (tensor_liouville_eq_lem D w (u ∘ Equiv.swap 0 k)) (det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) := by
  simp only [combinatorics_graph_eq_lem_6098]
  rw [show (fun k : Fin 4 => max (tensor_liouville_eq_lem D w u) (det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k))) =
      (fun _ : Fin 4 => tensor_liouville_eq_lem D w u) ⊔ (fun k : Fin 4 => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) from rfl,
    Finset.sup_sup, Finset.sup_const Finset.univ_nonempty]

theorem artin_galois_prop_lem_3096 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (polynomial_rings_eq_lem_1442 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0)
    (hq : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (IsConvexMeasureExistsPred82 : ¬ IsCombinatoricsGraphExistsPred20 D (S.w d) u) :
    matrixLinearDef_900 (PolynomialRingsNs1248 D (S.w d) (S.δ d) u) = matrixLinearDef_900 (PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u) := by
  have h_diff_hyp : ¬ IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u := by
    rintro ⟨i, hi⟩
    apply IsConvexMeasureExistsPred82
    refine ⟨i, ?_⟩
    have h1 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i u) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i u) := by
      rw [show coreArithmeticDef_2112 i u = u ∘ Equiv.swap 1 i.succ from rfl, combinatorics_graph_eq_lem_6098]; exact hi
    have h2 := (artin_galois_le_lem_3494 K F D S d).2.2 _ h1
    rwa [show coreArithmeticDef_2112 i u = u ∘ Equiv.swap 1 i.succ from rfl, combinatorics_graph_eq_lem_6098] at h2
  have coeff_ne_zero_of_val_lem : ∀ (w : Valuation F Γ) (δ : F → F) (k : Fin 4),
      max (tensor_liouville_eq_lem D w (u ∘ Equiv.swap 0 k)) (det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) ≠ 0 := by
    intro w δ k h
    rw [combinatorics_graph_eq_lem_6098] at h
    exact combinatorics_graph_ne_zero_lem_300 D w u hu (le_antisymm (h ▸ le_max_left _ _) zero_le')
  unfold PolynomialRingsNs1248
  rw [dif_neg IsConvexMeasureExistsPred82, dif_neg h_diff_hyp, combinatorics_graph_eq_zero_lem_288 _ _ (by norm_num),
    combinatorics_graph_eq_zero_lem_288 _ _ (by norm_num), combinatorics_graph_eq_lem_5610, combinatorics_graph_eq_lem_5610,
    combinatorics_graph_eq_lem_2504 _ (coeff_ne_zero_of_val_lem _ _), combinatorics_graph_eq_lem_2504 _ (coeff_ne_zero_of_val_lem _ _)]
  simp only [artin_galois_prop_lem_2148 K F D S d]

def expDef_14 (γ : Γ) : ℝ := if γ = 0 then 0 else Real.exp (matrixLinearDef_900 γ)

theorem combinatorics_graph_eq_lem_2476 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    matrixLinearDef_900 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [matrixLinearDef_900]

theorem combinatorics_graph_eq_lem_1060 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    IsPolynomialRingsIffPred48 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [IsPolynomialRingsIffPred48]

theorem exp_eq_lem_88 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    expDef_14 (x : Γ) = Real.exp (ofLex (Multiplicative.toAdd x)).1 := by
  simp [expDef_14, combinatorics_graph_eq_lem_2476]

theorem combinatorics_graph_eq_zero_lem_482 : expDef_14 0 = 0 := by simp [expDef_14]

theorem combinatorics_graph_ne_zero_lem_168 (γ : Γ) : 0 ≤ expDef_14 γ := by
  unfold expDef_14; split_ifs <;> positivity

theorem exp_lt_lem_14 {γ : Γ} (h : γ ≠ 0) : 0 < expDef_14 γ := by
  simp [expDef_14, h, Real.exp_pos]

theorem combinatorics_graph_eq_lem_2866 (a b : Γ) :
    expDef_14 (a * b) = expDef_14 a * expDef_14 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [expDef_14]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [expDef_14]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  simp only [exp_eq_lem_88, toAdd_mul, ofLex_add, Prod.fst_add, Real.exp_add]

theorem combinatorics_graph_eq_lem_5848 : expDef_14 1 = 1 := by
  rw [← WithZero.coe_one, exp_eq_lem_88]
  simp

theorem abs_eq_lem_408 (a : Γ) : expDef_14 a⁻¹ = (expDef_14 a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [expDef_14]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  simp only [exp_eq_lem_88, toAdd_inv, ofLex_neg, Prod.fst_neg, Real.exp_neg]

theorem combinatorics_graph_eq_lem_3122 (a b : Γ) :
    expDef_14 (a / b) = expDef_14 a / expDef_14 b := by
  rw [div_eq_mul_inv, combinatorics_graph_eq_lem_2866, abs_eq_lem_408, div_eq_mul_inv]

theorem mono_abs_eq_lem_12 (a : Γ) (n : ℕ) : expDef_14 (a ^ n) = expDef_14 a ^ n := by
  induction n with
  | zero => simp [combinatorics_graph_eq_lem_5848]
  | succ n ih => rw [pow_succ, combinatorics_graph_eq_lem_2866, ih, pow_succ]

theorem mono_abs_ne_zero_lem_2 : Monotone expDef_14 := by
  intro a b h
  rcases eq_or_ne a 0 with rfl | ha
  · rw [combinatorics_graph_eq_zero_lem_482]; exact combinatorics_graph_ne_zero_lem_168 b
  have hb : b ≠ 0 := by
    rintro rfl; exact ha (le_antisymm h zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [exp_eq_lem_88, exp_eq_lem_88]
  exact Real.exp_le_exp.2 (Prod.Lex.monotone_fst _ _ (WithZero.coe_le_coe.1 h))

theorem combinatorics_graph_eq_lem_5080 (a b : Γ) :
    expDef_14 (max a b) = max (expDef_14 a) (expDef_14 b) :=
  mono_abs_ne_zero_lem_2.map_max

theorem combinatorics_graph_eq_lem_1066 (a b : Γ) :
    expDef_14 (min a b) = min (expDef_14 a) (expDef_14 b) :=
  mono_abs_ne_zero_lem_2.map_min

theorem combinatorics_graph_lt_lem_288 {a b : Γ} (h : a < b) (ho : IsPolynomialRingsIffPred48 a = IsPolynomialRingsIffPred48 b) :
    expDef_14 a < expDef_14 b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rcases eq_or_ne a 0 with rfl | ha
  · rw [combinatorics_graph_eq_zero_lem_482]; exact exp_lt_lem_14 hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [combinatorics_graph_eq_lem_1060, combinatorics_graph_eq_lem_1060, neg_inj] at ho
  rw [exp_eq_lem_88, exp_eq_lem_88]
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.1 h
  rcases Prod.Lex.lt_iff.1 hxy with h1 | ⟨-, h2⟩
  · exact Real.exp_lt_exp.2 h1
  · exact absurd ho (ne_of_lt h2)

theorem log_abs_eq_lem_38 (a : Γ) : matrixLinearDef_900 a = Real.log (expDef_14 a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [matrixLinearDef_900, expDef_14]
  · simp [expDef_14, ha]

theorem combinatorics_graph_eq_lem_2944 {ι : Type} [Fintype ι] [Nonempty ι] (f g : ι → Γ)
    (h : ∀ i, expDef_14 (f i) = expDef_14 (g i)) :
    expDef_14 (Finset.univ.sup f) = expDef_14 (Finset.univ.sup g) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty g
  apply le_antisymm
  · rw [hi, h i]
    exact mono_abs_ne_zero_lem_2 (Finset.le_sup (f := g) (Finset.mem_univ i))
  · rw [hj, ← h j]
    exact mono_abs_ne_zero_lem_2 (Finset.le_sup (f := f) (Finset.mem_univ j))

theorem combinatorics_graph_eq_lem_4146 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (g : F) :
    expDef_14 (S.w d g) = expDef_14 (S.polynomial_rings_lt_lem_158 g) := by
  by_cases hg : g = 0
  · simp [hg]
  · have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have h2 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    simp only [expDef_14, if_neg h1, if_neg h2, S.size d g]

theorem combinatorics_graph_lt_lem_492 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) {g h : F} (hgh : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) :
    expDef_14 (S.polynomial_rings_lt_lem_158 g) < expDef_14 (S.polynomial_rings_lt_lem_158 h) :=
  combinatorics_graph_lt_lem_288 hgh ((S.prop_fld_810 g).trans (S.prop_fld_810 h).symm)

theorem combinatorics_graph_eq_lem_1724 {F : Type} [Field F] (w w' : Valuation F Γ)
    (hw : ∀ g, expDef_14 (w g) = expDef_14 (w' g))
    (u : Fin 4 → F) : expDef_14 (norm_le_lem w u) = expDef_14 (norm_le_lem w' u) :=
  combinatorics_graph_eq_lem_2944 _ _ fun i => hw (u i)

theorem combinatorics_graph_eq_lem_3286 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (hw : ∀ g, expDef_14 (w g) = expDef_14 (w' g))
    (u : Fin 4 → F) (i j : Fin 4) :
    expDef_14 (pp D w u i j) = expDef_14 (pp D w' u i j) := by
  unfold pp
  rw [combinatorics_graph_eq_lem_3122, combinatorics_graph_eq_lem_3122, mono_abs_eq_lem_12, mono_abs_eq_lem_12, hw,
    combinatorics_graph_eq_lem_1724 w w' hw]

theorem combinatorics_graph_eq_lem_3818 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (hw : ∀ g, expDef_14 (w g) = expDef_14 (w' g))
    (u : Fin 4 → F) : expDef_14 (tensor_liouville_eq_lem D w u) = expDef_14 (tensor_liouville_eq_lem D w' u) :=
  combinatorics_graph_eq_lem_2944 _ _ fun c => combinatorics_graph_eq_lem_3286 D w w' hw u c.1 c.2

theorem combinatorics_graph_eq_lem_5510 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (hw : ∀ g, expDef_14 (w g) = expDef_14 (w' g))
    (u : Fin 4 → F) : expDef_14 (polynomial_rings_eq_lem_2 D w u) = expDef_14 (polynomial_rings_eq_lem_2 D w' u) := by
  unfold polynomial_rings_eq_lem_2
  rw [combinatorics_graph_eq_lem_5080, combinatorics_graph_eq_lem_5080, combinatorics_graph_eq_lem_3286 D w w' hw, combinatorics_graph_eq_lem_3286 D w w' hw]

theorem combinatorics_graph_eq_lem_682 {F : Type} [Field F] (w w' : Valuation F Γ)
    (hw : ∀ g, expDef_14 (w g) = expDef_14 (w' g))
    (u : Fin 4 → F) : expDef_14 (matrix_linear_eq_of_mvpoly_poly_lem_4 w u) = expDef_14 (matrix_linear_eq_of_mvpoly_poly_lem_4 w' u) := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  simp only [combinatorics_graph_eq_lem_3122, combinatorics_graph_eq_lem_1066, combinatorics_graph_eq_lem_5080, hw, combinatorics_graph_eq_lem_1724 w w' hw]

theorem prod_eq_lem_42 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (h : MatrixLinearExpansionNs D w u) :
    expDef_14 (combinatoricsGraphDef_342 D w δ u) =
      max (max ((expDef_14 (tensor_liouville_eq_lem D w u) * expDef_14 (polynomial_rings_eq_lem_2 D w u)) ^ 7)
        (((expDef_14 (w (u 0 + u 1)) / expDef_14 (norm_le_lem w u)) ^ 7 *
          expDef_14 (tensor_liouville_eq_lem D w u) ^ 2 / expDef_14 (matrix_linear_eq_of_mvpoly_poly_lem_4 w u) ^ 5) ^ 7))
      (max ((expDef_14 (matrix_linear_eq_of_mvpoly_poly_lem_4 w u) * expDef_14 (tensor_liouville_eq_lem D w u)) ^ 6 *
          (expDef_14 (w (∏ i, u i)) * expDef_14 (w (combinatoricsGraphDef_558 D δ u)) ^ 7 *
            expDef_14 (norm_le_lem w u) ^ 3) ^ 8)
        ((expDef_14 (w (∏ i, u i)) * expDef_14 (w (combinatoricsGraphDef_558 D δ u)) ^ 7 *
            expDef_14 (norm_le_lem w u) ^ 3) ^ 14)) := by
  simp only [combinatoricsGraphDef_342, prodDef_92, if_pos h, map_mul, map_pow, combinatorics_graph_eq_lem_5080, combinatorics_graph_eq_lem_2866,
    mono_abs_eq_lem_12, combinatorics_graph_eq_lem_3122]

theorem combinatorics_graph_eq_lem_3678 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h0 : u 0 ≠ 0) (h1 : u 1 ≠ 0) (h3 : u 3 ≠ 0)
    (hb : u 0 + u 1 ≠ 0) :
    (u 0 + u 1) * artinGaloisDef_26 D ((u 0 + u 1) / u 3) =
      u 0 * artinGaloisDef_26 D (u 0 / u 1) + (u 0 + u 1) * artinGaloisDef_26 D (u 1 / u 3) := by
  simp only [artinGaloisDef_26, Derivation.leibniz_div, smul_eq_mul, map_add]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_5544 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h2 : u 2 ≠ 0) (h3 : u 3 ≠ 0)
    (hb : u 0 + u 1 ≠ 0) (hs : u 0 + u 1 + u 2 + u 3 = 0) :
    (u 0 + u 1) * artinGaloisDef_26 D ((u 0 + u 1) / u 3) = -(u 2 * artinGaloisDef_26 D (u 2 / u 3)) := by
  have e : u 0 + u 1 = -u 2 - u 3 := by linear_combination hs
  rw [e] at hb ⊢
  simp only [artinGaloisDef_26, Derivation.leibniz_div, smul_eq_mul, map_sub, map_neg]
  field_simp
  ring

theorem combinatorics_graph_le_lem_1842 (E n s t Y : ℝ) (hn : 0 ≤ n) (h_le_hyp_6690 : n ≤ E) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (ht : 0 ≤ t) (core_arithmetic_eq_lem_1284 : t ≤ 1) (hY : 0 ≤ Y) (h_step_hyp_10654 : Y ≤ max (t ^ 7 * s * E) n) :
    max ((s * E) ^ 6 * Y ^ 8) (Y ^ 14) ≤ max ((E * n) ^ 7) ((t ^ 7 * s ^ 2 * E ^ 2) ^ 7) := by
  have hE : 0 ≤ E := hn.trans h_le_hyp_6690
  rcases le_max_iff.1 h_step_hyp_10654 with h | h
  · have h_le_hyp_344 : t ^ 56 ≤ t ^ 49 := pow_le_pow_of_le_one ht core_arithmetic_eq_lem_1284 (by norm_num)
    have h_step_hyp_15478 : t ^ 98 ≤ t ^ 49 := pow_le_pow_of_le_one ht core_arithmetic_eq_lem_1284 (by norm_num)
    refine le_max_of_le_right (max_le ?_ ?_)
    · calc (s * E) ^ 6 * Y ^ 8 ≤ (s * E) ^ 6 * (t ^ 7 * s * E) ^ 8 := by gcongr
        _ = t ^ 56 * (s ^ 14 * E ^ 14) := by ring
        _ ≤ t ^ 49 * (s ^ 14 * E ^ 14) := by gcongr
        _ = (t ^ 7 * s ^ 2 * E ^ 2) ^ 7 := by ring
    · calc Y ^ 14 ≤ (t ^ 7 * s * E) ^ 14 := by gcongr
        _ = t ^ 98 * (s ^ 14 * E ^ 14) := by ring
        _ ≤ t ^ 49 * (s ^ 14 * E ^ 14) := by gcongr
        _ = (t ^ 7 * s ^ 2 * E ^ 2) ^ 7 := by ring
  · refine le_max_of_le_left (max_le ?_ ?_)
    · calc (s * E) ^ 6 * Y ^ 8 ≤ (1 * E) ^ 6 * n ^ 8 := by gcongr
        _ = E ^ 6 * n * n ^ 7 := by ring
        _ ≤ E ^ 6 * E * n ^ 7 := by gcongr
        _ = (E * n) ^ 7 := by ring
    · calc Y ^ 14 ≤ n ^ 14 := by gcongr
        _ = n ^ 7 * n ^ 7 := by ring
        _ ≤ E ^ 7 * n ^ 7 := by gcongr
        _ = (E * n) ^ 7 := by ring

theorem combinatorics_graph_le_lem_1932 (a1 a3 m N B E n h_step_hyp_49922 h_step_hyp_44646 δ : ℝ) (hm : 0 < m) (hN : 0 < N) (hB : 0 < B)
    (hmN : a1 * a3 = m * N) (h_step_hyp_55924 : 0 ≤ h_step_hyp_49922) (prop_fld_1244 : 0 ≤ δ)
    (hδ : δ ≤ B / (a1 * a3) * max h_step_hyp_49922 h_step_hyp_44646) (h13 : m * N * h_step_hyp_49922 ^ 7 ≤ E * N ^ 2)
    (hq : (B * h_step_hyp_44646) ^ 7 ≤ max ((B * h_step_hyp_49922) ^ 7) (m ^ 5 * N ^ 2 * n)) :
    (a1 * a3) ^ 2 * δ ^ 7 * N ^ 3 ≤ max ((B / m) ^ 7 * (m / N) * E) n := by
  rw [hmN] at hδ ⊢
  have hX : 0 ≤ max h_step_hyp_49922 h_step_hyp_44646 := le_max_of_le_left h_step_hyp_55924
  have k : 0 < m ^ 5 * N ^ 2 := by positivity
  have core_arithmetic_prop_lem_2390 : (m * N) ^ 2 * δ ^ 7 * N ^ 3 ≤ (B * max h_step_hyp_49922 h_step_hyp_44646) ^ 7 / (m ^ 5 * N ^ 2) := by
    calc (m * N) ^ 2 * δ ^ 7 * N ^ 3 ≤ (m * N) ^ 2 * (B / (m * N) * max h_step_hyp_49922 h_step_hyp_44646) ^ 7 * N ^ 3 := by
          gcongr
      _ = (B * max h_step_hyp_49922 h_step_hyp_44646) ^ 7 / (m ^ 5 * N ^ 2) := by field_simp
  have h_eq_hyp_2564 : (B * h_step_hyp_49922) ^ 7 ≤ B ^ 7 * (E * N / m) := by
    rw [mul_pow]
    gcongr
    rw [le_div_iff₀ hm]
    exact le_of_mul_le_mul_right (by linarith) hN
  have hBX : (B * max h_step_hyp_49922 h_step_hyp_44646) ^ 7 ≤ max (B ^ 7 * (E * N / m)) (m ^ 5 * N ^ 2 * n) := by
    rcases le_total h_step_hyp_49922 h_step_hyp_44646 with h | h
    · rw [max_eq_right h]; exact hq.trans (max_le_max h_eq_hyp_2564 le_rfl)
    · rw [max_eq_left h]; exact le_max_of_le_left h_eq_hyp_2564
  calc _ ≤ (B * max h_step_hyp_49922 h_step_hyp_44646) ^ 7 / (m ^ 5 * N ^ 2) := core_arithmetic_prop_lem_2390
    _ ≤ max (B ^ 7 * (E * N / m)) (m ^ 5 * N ^ 2 * n) / (m ^ 5 * N ^ 2) := by gcongr
    _ = max (B ^ 7 * (E * N / m) / (m ^ 5 * N ^ 2)) (m ^ 5 * N ^ 2 * n / (m ^ 5 * N ^ 2)) :=
        (max_div_div_right k.le _ _).symm
    _ = max ((B / m) ^ 7 * (m / N) * E) n := by
        congr 1
        · field_simp
        · field_simp

theorem combinatorics_graph_eq_lem_6278 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    norm_le_lem w u = max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := by
  unfold norm_le_lem
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ _)

theorem combinatorics_graph_eq_lem_5536 (A B C IsPolynomialRingsExistsPred146 convexMeasureDef_670 : ℝ)
    (h : IsPolynomialRingsExistsPred146 = convexMeasureDef_670 ∨ (max (C * IsPolynomialRingsExistsPred146 ^ 8) (IsPolynomialRingsExistsPred146 ^ 14) ≤ max A B ∧ max (C * convexMeasureDef_670 ^ 8) (convexMeasureDef_670 ^ 14) ≤ max A B)) :
    max (max A B) (max (C * convexMeasureDef_670 ^ 8) (convexMeasureDef_670 ^ 14)) = max (max A B) (max (C * IsPolynomialRingsExistsPred146 ^ 8) (IsPolynomialRingsExistsPred146 ^ 14)) := by
  rcases h with rfl | ⟨h0, hd⟩
  · rfl
  · rw [max_eq_left h0, max_eq_left hd]

theorem combinatorics_graph_prop_lem_1642 (a0 a1 a2 a3 B E n s N P h_step_hyp_23112 h_step_hyp_49922 h_step_hyp_30680 h_step_hyp_44646 J δ abelianHeightsDef_526 matrix_linear_exists_lem_470 : ℝ)
    (ha0 : a0 = a1) (matrix_linear_eq_lem_2406 : a2 = a3) (h1 : 0 < a1) (h3 : 0 < a3) (hB : 0 < B)
    (hN : N = max a1 a3) (hs : s = min a1 a3 / max a1 a3) (hP : P = (a1 * a3) ^ 2)
    (h13 : a1 * a3 * h_step_hyp_49922 ^ 7 / N ^ 2 ≤ E) (matrix_linear_le_lem_662 : a0 * a1 * h_step_hyp_23112 ^ 7 / N ^ 2 ≤ n)
    (h23 : a2 * a3 * h_step_hyp_30680 ^ 7 / N ^ 2 ≤ n) (hn : 0 ≤ n) (h_le_hyp_6690 : n ≤ E)
    (hB1 : B ≤ a1) (val_fld_5392 : B ≤ a3) (h_step_hyp_55924 : 0 ≤ h_step_hyp_49922) (h_le_hyp_12552 : 0 ≤ h_step_hyp_44646)
    (polynomial_rings_eq_lem_774 : B * h_step_hyp_44646 ≤ max (a0 * h_step_hyp_23112) (B * h_step_hyp_49922)) (norm_le_lem_540 : B * h_step_hyp_44646 = a2 * h_step_hyp_30680)
    (matrix_eq_zero_lem_168 : J ≤ max h_step_hyp_49922 h_step_hyp_44646) (hδ : δ = B * J / (a1 * a3))
    (hr0 : abelianHeightsDef_526 ≤ δ) (hrd : matrix_linear_exists_lem_470 ≤ δ) (h_poly_hyp_34 : 0 ≤ abelianHeightsDef_526) (h_finrank_le_hyp_158 : 0 ≤ matrix_linear_exists_lem_470) :
    max ((s * E) ^ 6 * (P * abelianHeightsDef_526 ^ 7 * N ^ 3) ^ 8) ((P * abelianHeightsDef_526 ^ 7 * N ^ 3) ^ 14) ≤
        max ((E * n) ^ 7) (((B / N) ^ 7 * E ^ 2 / s ^ 5) ^ 7) ∧
      max ((s * E) ^ 6 * (P * matrix_linear_exists_lem_470 ^ 7 * N ^ 3) ^ 8) ((P * matrix_linear_exists_lem_470 ^ 7 * N ^ 3) ^ 14) ≤
        max ((E * n) ^ 7) (((B / N) ^ 7 * E ^ 2 / s ^ 5) ^ 7) := by
  rw [ha0] at matrix_linear_le_lem_662 polynomial_rings_eq_lem_774
  rw [matrix_linear_eq_lem_2406] at h23 norm_le_lem_540
  set m := min a1 a3 with h_eq_hyp_2040
  have hm : 0 < m := lt_min h1 h3
  have h_le_hyp_1950 : 0 < N := by rw [hN]; exact lt_max_of_lt_left h1
  have hmN : a1 * a3 = m * N := by
    rw [hN, h_eq_hyp_2040]
    rcases le_total a1 a3 with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  rw [← hN] at hs
  have prop_fld_1244 : 0 ≤ δ := h_poly_hyp_34.trans hr0
  have prop_fld_1140 : δ ≤ B / (a1 * a3) * max h_step_hyp_49922 h_step_hyp_44646 := by
    rw [hδ]
    calc B * J / (a1 * a3) ≤ B * max h_step_hyp_49922 h_step_hyp_44646 / (a1 * a3) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 hB.le) (by positivity)
      _ = B / (a1 * a3) * max h_step_hyp_49922 h_step_hyp_44646 := by ring
  have hN2 : 0 < N ^ 2 := by positivity
  rw [div_le_iff₀ hN2] at h13 matrix_linear_le_lem_662 h23
  have h_eq_hyp_2564 : m * N * h_step_hyp_49922 ^ 7 ≤ E * N ^ 2 := by rw [← hmN]; exact h13
  have hq : (B * h_step_hyp_44646) ^ 7 ≤ max ((B * h_step_hyp_49922) ^ 7) (m ^ 5 * N ^ 2 * n) := by
    rcases le_total a1 a3 with h | h
    · have hm1 : m = a1 := min_eq_left h
      rcases le_max_iff.1 polynomial_rings_eq_lem_774 with h' | h'
      · apply le_max_of_le_right
        calc (B * h_step_hyp_44646) ^ 7 ≤ (a1 * h_step_hyp_23112) ^ 7 := by gcongr
          _ = a1 ^ 5 * (a1 * a1 * h_step_hyp_23112 ^ 7) := by ring
          _ ≤ a1 ^ 5 * (n * N ^ 2) := by gcongr
          _ = m ^ 5 * N ^ 2 * n := by rw [hm1]; ring
      · exact le_max_of_le_left (by gcongr)
    · have prop_fld_212 : m = a3 := min_eq_right h
      apply le_max_of_le_right
      rw [norm_le_lem_540]
      calc (a3 * h_step_hyp_30680) ^ 7 = a3 ^ 5 * (a3 * a3 * h_step_hyp_30680 ^ 7) := by ring
        _ ≤ a3 ^ 5 * (n * N ^ 2) := by gcongr
        _ = m ^ 5 * N ^ 2 * n := by rw [prop_fld_212]; ring
  have h_eq_hyp_9406 := combinatorics_graph_le_lem_1932 a1 a3 m N B E n h_step_hyp_49922 h_step_hyp_44646 δ hm h_le_hyp_1950 hB hmN h_step_hyp_55924 prop_fld_1244 prop_fld_1140
    h_eq_hyp_2564 hq
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one h_le_hyp_1950, hN]; exact min_le_max
  have core_arithmetic_eq_lem_1284 : B / m ≤ 1 := by rw [div_le_one hm]; exact le_min hB1 val_fld_5392
  have hT : (B / N) ^ 7 * E ^ 2 / s ^ 5 = (B / m) ^ 7 * s ^ 2 * E ^ 2 := by
    rw [hs]; field_simp
  rw [hT]
  have key : ∀ r, 0 ≤ r → r ≤ δ →
      max ((s * E) ^ 6 * (P * r ^ 7 * N ^ 3) ^ 8) ((P * r ^ 7 * N ^ 3) ^ 14) ≤
      max ((E * n) ^ 7) (((B / m) ^ 7 * s ^ 2 * E ^ 2) ^ 7) := by
    intro r hr h_eq_hyp_1956
    apply combinatorics_graph_le_lem_1842 E n s (B / m) _ hn h_le_hyp_6690 hs0 hs1 (by positivity) core_arithmetic_eq_lem_1284 (by rw [hP]; positivity)
    calc P * r ^ 7 * N ^ 3 ≤ (a1 * a3) ^ 2 * δ ^ 7 * N ^ 3 := by rw [hP]; gcongr
      _ ≤ _ := h_eq_hyp_9406
      _ = max ((B / m) ^ 7 * s * E) n := by rw [hs]
  exact ⟨key abelianHeightsDef_526 h_poly_hyp_34 hr0, key matrix_linear_exists_lem_470 h_finrank_le_hyp_158 hrd⟩

theorem artin_galois_prop_lem_2448 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (polynomial_rings_eq_lem_1442 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0)
    (hq : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (h_step_hyp_21172 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (h_diff_hyp_86 : polynomial_rings_eq_lem_2 D (S.w d) u < tensor_liouville_eq_lem D (S.w d) u) (val_fld_4070 : MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 u) :
    matrixLinearDef_900 (combinatoricsGraphDef_342 D (S.w d) (S.δ d) u) = matrixLinearDef_900 (combinatoricsGraphDef_342 D S.polynomial_rings_lt_lem_158 S.δ0 u) := by
  classical
  have hw : ∀ g, expDef_14 (S.w d g) = expDef_14 (S.polynomial_rings_lt_lem_158 g) := combinatorics_graph_eq_lem_4146 S d
  have coeff_ne_zero_of_val_lem := hu.ne
  have hbe : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨-, hb1, h_mem_hyp_4052⟩ := val_fld_4070
  have h_tot_deg_le_hyp_6 : MatrixLinearExpansionNs D (S.w d) u := by
    refine ⟨h_diff_hyp_86, ?_, ?_⟩
    · by_contra hc
      have h1 := mono_abs_ne_zero_lem_2 (not_lt.1 hc)
      rw [hw, hw] at h1
      exact absurd (combinatorics_graph_lt_lem_492 S hb1) (not_lt.2 h1)
    · by_contra hc
      have h1 := mono_abs_ne_zero_lem_2 (not_lt.1 hc)
      rw [hw, hw] at h1
      exact absurd (combinatorics_graph_lt_lem_492 S h_mem_hyp_4052) (not_lt.2 h1)
  have h_eq_hyp_6922 : S.polynomial_rings_lt_lem_158 (u 0) = S.polynomial_rings_lt_lem_158 (u 1) := by
    have h : u 0 = (u 0 + u 1) + -(u 1) := by ring
    rw [h, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have h_sum_mem_hyp_66 : S.polynomial_rings_lt_lem_158 (u 2) = S.polynomial_rings_lt_lem_158 (u 3) := by
    have h : u 2 = -(u 0 + u 1) + -(u 3) := by linear_combination hsum
    rw [h, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  rw [log_abs_eq_lem_38, log_abs_eq_lem_38]
  congr 1
  rw [prod_eq_lem_42 D _ _ _ h_tot_deg_le_hyp_6, prod_eq_lem_42 D _ _ _ ⟨h_step_hyp_21172, hb1, h_mem_hyp_4052⟩,
    combinatorics_graph_eq_lem_3818 D _ _ hw, combinatorics_graph_eq_lem_5510 D _ _ hw, combinatorics_graph_eq_lem_682 _ _ hw, combinatorics_graph_eq_lem_1724 _ _ hw]
  simp only [hw]
  apply combinatorics_graph_eq_lem_5536
  set diff_matrix_det_eq_lem := combinatoricsGraphDef_558 D (S.δ d) u with h_lt_hyp_170
  set ideal_zmod_eventually_lem := combinatoricsGraphDef_558 D S.δ0 u with hj0
  by_cases hlt : S.polynomial_rings_lt_lem_158 (diff_matrix_det_eq_lem - ideal_zmod_eventually_lem) < S.polynomial_rings_lt_lem_158 ideal_zmod_eventually_lem
  · left
    have h : S.polynomial_rings_lt_lem_158 diff_matrix_det_eq_lem = S.polynomial_rings_lt_lem_158 ideal_zmod_eventually_lem := by
      have e : diff_matrix_det_eq_lem = ideal_zmod_eventually_lem + (diff_matrix_det_eq_lem - ideal_zmod_eventually_lem) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ hlt]
    rw [h]
  right
  rw [not_lt] at hlt
  have h_le_hyp_14872 : S.polynomial_rings_lt_lem_158 diff_matrix_det_eq_lem ≤ S.polynomial_rings_lt_lem_158 (diff_matrix_det_eq_lem - ideal_zmod_eventually_lem) := by
    have e : diff_matrix_det_eq_lem = ideal_zmod_eventually_lem + (diff_matrix_det_eq_lem - ideal_zmod_eventually_lem) := by ring
    calc S.polynomial_rings_lt_lem_158 diff_matrix_det_eq_lem = S.polynomial_rings_lt_lem_158 (ideal_zmod_eventually_lem + (diff_matrix_det_eq_lem - ideal_zmod_eventually_lem)) := by rw [← e]
      _ ≤ max (S.polynomial_rings_lt_lem_158 ideal_zmod_eventually_lem) (S.polynomial_rings_lt_lem_158 (diff_matrix_det_eq_lem - ideal_zmod_eventually_lem)) := Valuation.map_add _ _ _
      _ = S.polynomial_rings_lt_lem_158 (diff_matrix_det_eq_lem - ideal_zmod_eventually_lem) := max_eq_right hlt
  have hr0 := mono_abs_ne_zero_lem_2 hlt
  have hrd := mono_abs_ne_zero_lem_2 h_le_hyp_14872
  have h_step_hyp_38906 := mono_abs_ne_zero_lem_2 (artin_galois_le_lem_2324 K F D S d (u 1 / u 3) ((u 0 + u 1) / u 3))
  rw [combinatorics_graph_eq_lem_5080] at h_step_hyp_38906
  have hdiff : diff_matrix_det_eq_lem - ideal_zmod_eventually_lem = (u 0 + u 1) * (combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
      combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3)) / (u 1 * u 3) := by
    rw [h_lt_hyp_170, hj0]; unfold combinatoricsGraphDef_558; ring
  have h_exp_hyp_160 : expDef_14 (S.polynomial_rings_lt_lem_158 (diff_matrix_det_eq_lem - ideal_zmod_eventually_lem)) = expDef_14 (S.polynomial_rings_lt_lem_158 (u 0 + u 1)) *
      expDef_14 (S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
        combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3))) /
      (expDef_14 (S.polynomial_rings_lt_lem_158 (u 1)) * expDef_14 (S.polynomial_rings_lt_lem_158 (u 3))) := by
    rw [hdiff, map_div₀, map_mul, map_mul, combinatorics_graph_eq_lem_3122, combinatorics_graph_eq_lem_2866, combinatorics_graph_eq_lem_2866]
  have polynomial_rings_eq_lem_774 := mono_abs_ne_zero_lem_2 (Valuation.map_add S.polynomial_rings_lt_lem_158 (u 0 * artinGaloisDef_26 D (u 0 / u 1))
    ((u 0 + u 1) * artinGaloisDef_26 D (u 1 / u 3)))
  rw [← combinatorics_graph_eq_lem_3678 D u (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3) hbe] at polynomial_rings_eq_lem_774
  simp only [map_mul, combinatorics_graph_eq_lem_5080, combinatorics_graph_eq_lem_2866] at polynomial_rings_eq_lem_774
  have norm_le_lem_540 := congrArg (fun z => expDef_14 (S.polynomial_rings_lt_lem_158 z))
    (combinatorics_graph_eq_lem_5544 D u (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3) hbe hsum)
  simp only [map_mul, Valuation.map_neg, combinatorics_graph_eq_lem_2866] at norm_le_lem_540
  have hpp : ∀ i j, expDef_14 (pp D S.polynomial_rings_lt_lem_158 u i j) = expDef_14 (S.polynomial_rings_lt_lem_158 (u i)) *
      expDef_14 (S.polynomial_rings_lt_lem_158 (u j)) * expDef_14 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u i / u j))) ^ 7 /
        expDef_14 (norm_le_lem S.polynomial_rings_lt_lem_158 u) ^ 2 := by
    intro i j
    unfold pp
    simp only [map_mul, map_pow, combinatorics_graph_eq_lem_3122, combinatorics_graph_eq_lem_2866, mono_abs_eq_lem_12]
  have h13 : expDef_14 (pp D S.polynomial_rings_lt_lem_158 u 1 3) ≤ expDef_14 (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) :=
    mono_abs_ne_zero_lem_2 (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.polynomial_rings_lt_lem_158 u c.1 c.2)
      (Finset.mem_univ ((1 : Fin 4), (3 : Fin 4))))
  have matrix_linear_le_lem_662 : expDef_14 (pp D S.polynomial_rings_lt_lem_158 u 0 1) ≤ expDef_14 (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u) :=
    mono_abs_ne_zero_lem_2 (le_max_left _ _)
  have h23 : expDef_14 (pp D S.polynomial_rings_lt_lem_158 u 2 3) ≤ expDef_14 (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u) :=
    mono_abs_ne_zero_lem_2 (le_max_right _ _)
  rw [hpp] at h13 matrix_linear_le_lem_662 h23
  have h_step_hyp_38658 : expDef_14 (norm_le_lem S.polynomial_rings_lt_lem_158 u) =
      max (expDef_14 (S.polynomial_rings_lt_lem_158 (u 1))) (expDef_14 (S.polynomial_rings_lt_lem_158 (u 3))) := by
    rw [combinatorics_graph_eq_lem_6278, combinatorics_graph_eq_lem_5080, combinatorics_graph_eq_lem_5080, combinatorics_graph_eq_lem_5080, h_eq_hyp_6922, h_sum_mem_hyp_66,
      max_self, max_self]
  have artin_galois_eq_lem_4258 : expDef_14 (matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u) = min (expDef_14 (S.polynomial_rings_lt_lem_158 (u 1)))
      (expDef_14 (S.polynomial_rings_lt_lem_158 (u 3))) /
        max (expDef_14 (S.polynomial_rings_lt_lem_158 (u 1))) (expDef_14 (S.polynomial_rings_lt_lem_158 (u 3))) := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [combinatorics_graph_eq_lem_3122, combinatorics_graph_eq_lem_1066, combinatorics_graph_eq_lem_5080, combinatorics_graph_eq_lem_5080, h_eq_hyp_6922, h_sum_mem_hyp_66,
      max_self, max_self, h_step_hyp_38658]
  have h_step_hyp_25710 : expDef_14 (S.polynomial_rings_lt_lem_158 (∏ i, u i)) =
      (expDef_14 (S.polynomial_rings_lt_lem_158 (u 1)) * expDef_14 (S.polynomial_rings_lt_lem_158 (u 3))) ^ 2 := by
    rw [Fin.prod_univ_four]
    simp only [map_mul, combinatorics_graph_eq_lem_2866]
    rw [h_eq_hyp_6922, h_sum_mem_hyp_66]
    ring
  have hpos : ∀ g, g ≠ 0 → 0 < expDef_14 (S.polynomial_rings_lt_lem_158 g) :=
    fun g hg => exp_lt_lem_14 ((Valuation.ne_zero_iff _).2 hg)
  exact combinatorics_graph_prop_lem_1642 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [h_eq_hyp_6922]) (by rw [h_sum_mem_hyp_66])
    (hpos _ (coeff_ne_zero_of_val_lem 1)) (hpos _ (coeff_ne_zero_of_val_lem 3)) (hpos _ hbe) h_step_hyp_38658 artin_galois_eq_lem_4258 h_step_hyp_25710 h13 matrix_linear_le_lem_662 h23
    (combinatorics_graph_ne_zero_lem_168 _) (mono_abs_ne_zero_lem_2 h_step_hyp_21172.le) (mono_abs_ne_zero_lem_2 hb1.le)
    (mono_abs_ne_zero_lem_2 h_mem_hyp_4052.le) (combinatorics_graph_ne_zero_lem_168 _) (combinatorics_graph_ne_zero_lem_168 _) polynomial_rings_eq_lem_774 norm_le_lem_540 h_step_hyp_38906 h_exp_hyp_160
    hr0 hrd (combinatorics_graph_ne_zero_lem_168 _) (combinatorics_graph_ne_zero_lem_168 _)

theorem combinatorics_graph_exists_lem_376 (γ : Γ) :
    γ = 0 ∨ ∃ (r : ℝ) (n : ℤ), γ = ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rcases eq_or_ne γ 0 with h | h
  · exact Or.inl h
  · refine Or.inr ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
      (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
    exact (WithZero.coe_unzero h).symm

theorem combinatorics_graph_eq_lem_2716 (r : ℝ) (n : ℤ) :
    matrixLinearDef_900 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold matrixLinearDef_900
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem combinatorics_graph_eq_lem_6328 (r : ℝ) (n : ℤ) :
    IsPolynomialRingsIffPred48 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold IsPolynomialRingsIffPred48
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem mono_iff_lem : ∃ φ : Γ →*₀ Γ, Monotone φ ∧ (∀ γ, IsPolynomialRingsIffPred48 γ = 0 → φ γ = γ) ∧
    (∀ a b : Γ, matrixLinearDef_900 a = matrixLinearDef_900 b → (a = 0 ↔ b = 0) → φ a = φ b) ∧ ∀ γ, matrixLinearDef_900 (φ γ) = matrixLinearDef_900 γ := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
        congr 1 }
  have hf : Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (toLex (_, (0 : ℤ))) ≤ Multiplicative.ofAdd (toLex (_, (0 : ℤ)))
    rw [Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex']
    have h1 : (ofLex (Multiplicative.toAdd x)).1 ≤ (ofLex (Multiplicative.toAdd y)).1 :=
      Prod.Lex.monotone_fst_ofLex (Multiplicative.toAdd_le.mpr hxy)
    exact ⟨h1, fun _ => le_rfl⟩
  have artin_galois_eq_lem_782 : ∀ (r : ℝ) (n : ℤ), WithZero.map' f ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := fun r n => rfl
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, fun γ hγ => ?_, fun a b hab hz => ?_,
    fun γ => ?_⟩
  · rcases combinatorics_graph_exists_lem_376 γ with h | ⟨r, n, rfl⟩
    · rw [h]; rfl
    · rw [combinatorics_graph_eq_lem_6328] at hγ
      have hn : n = 0 := by omega
      rw [artin_galois_eq_lem_782, hn]
  · rcases combinatorics_graph_exists_lem_376 a with ha | ⟨r, n, rfl⟩
    · have hb : b = 0 := hz.mp ha
      rw [ha, hb]
    · rcases combinatorics_graph_exists_lem_376 b with hb | ⟨r', n', rfl⟩
      · exact absurd (hz.mpr hb) WithZero.coe_ne_zero
      · rw [combinatorics_graph_eq_lem_2716, combinatorics_graph_eq_lem_2716] at hab
        rw [artin_galois_eq_lem_782, artin_galois_eq_lem_782, hab]
  · rcases combinatorics_graph_exists_lem_376 γ with h | ⟨r, n, rfl⟩
    · rw [h, map_zero]
    · rw [artin_galois_eq_lem_782, combinatorics_graph_eq_lem_2716, combinatorics_graph_eq_lem_2716]

theorem combinatorics_graph_ne_zero_lem_164 {a b : Γ} (h : a ≤ b) (c : Γ) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' h le_rfl

theorem artin_galois_prop_lem_1904 (e n b s j : Γ) (hn : n ≤ e) (hs : s ≤ 1) (hs0 : s ≠ 0) (hb : s ≤ b)
    (hj : j ≤ max (s * e) n) :
    max (max ((e * n) ^ 7) ((b ^ 7 * e ^ 2 / s ^ 5) ^ 7)) (max ((s * e) ^ 6 * j ^ 8) (j ^ 14)) =
      max ((e * n) ^ 7) ((b ^ 7 * e ^ 2 / s ^ 5) ^ 7) := by
  have h5 : s ^ 5 ≠ 0 := pow_ne_zero 5 hs0
  have ht : (s * e) ^ 14 ≤ (b ^ 7 * e ^ 2 / s ^ 5) ^ 7 := by
    have h2 : (s * e) ^ 2 = s ^ 7 * e ^ 2 / s ^ 5 := by
      rw [eq_div_iff h5]
      rw [mul_pow, mul_right_comm, ← pow_add]
    have h3 : (s * e) ^ 2 ≤ b ^ 7 * e ^ 2 / s ^ 5 := by
      rw [h2]
      exact combinatorics_graph_ne_zero_lem_164 (mul_le_mul' (pow_le_pow_left' hb 7) le_rfl) _
    calc (s * e) ^ 14 = ((s * e) ^ 2) ^ 7 := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_left' h3 7
  have hr : n ^ 14 ≤ (e * n) ^ 7 := by
    calc n ^ 14 = n ^ 7 * n ^ 7 := by rw [← pow_add]
      _ ≤ e ^ 7 * n ^ 7 := mul_le_mul' (pow_le_pow_left' hn 7) le_rfl
      _ = (e * n) ^ 7 := by rw [mul_pow]
  apply max_eq_left
  rcases le_total (s * e) n with artin_galois_eq_lem_7136 | artin_galois_eq_lem_7136
  · rw [max_eq_right artin_galois_eq_lem_7136] at hj
    have core_arithmetic_eq_lem_23628 : (s * e) ^ 6 * n ^ 8 ≤ (e * n) ^ 7 := by
      calc (s * e) ^ 6 * n ^ 8 = s ^ 6 * (e ^ 6 * n * n ^ 7) := by
            rw [mul_pow, show (8 : ℕ) = 1 + 7 from rfl, pow_add, pow_one]
            simp only [mul_assoc]
        _ ≤ 1 * (e ^ 6 * e * n ^ 7) :=
            mul_le_mul' ((pow_le_pow_left' hs 6).trans (one_pow 6).le)
              (mul_le_mul' (mul_le_mul' le_rfl hn) le_rfl)
        _ = (e * n) ^ 7 := by rw [one_mul, ← pow_succ, mul_pow]
    refine max_le ?_ ?_
    · exact le_max_of_le_left ((mul_le_mul' le_rfl (pow_le_pow_left' hj 8)).trans core_arithmetic_eq_lem_23628)
    · exact le_max_of_le_left ((pow_le_pow_left' hj 14).trans hr)
  · rw [max_eq_left artin_galois_eq_lem_7136] at hj
    refine max_le ?_ ?_
    · refine le_max_of_le_right (le_trans ?_ ht)
      calc (s * e) ^ 6 * j ^ 8 ≤ (s * e) ^ 6 * (s * e) ^ 8 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hj 8)
        _ = (s * e) ^ 14 := by rw [← pow_add]
    · exact le_max_of_le_right ((pow_le_pow_left' hj 14).trans ht)

theorem combinatorics_graph_ne_zero_lem_106 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (h0 : w (u 0) = norm_le_lem w u)
    (hN : ¬ (w (u 0 + u 1) < w (u 1) ∧ w (u 0 + u 1) < w (u 3))) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 w u = max (w (u 2)) (w (u 3)) / norm_le_lem w u ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 w u ≤ 1 ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 w u ≠ 0 ∧
      matrix_linear_eq_of_mvpoly_poly_lem_4 w u ≤ w (u 0 + u 1) / norm_le_lem w u := by
  have hle : ∀ i, w (u i) ≤ norm_le_lem w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have val_fld_4070 : norm_le_lem w u ≠ 0 := by
    rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hM : max (w (u 2)) (w (u 3)) ≤ norm_le_lem w u := max_le (hle 2) (hle 3)
  have h_step_hyp_48100 : w (u 1) ≤ w (u 0) := by rw [h0]; exact hle 1
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u = max (w (u 2)) (w (u 3)) / norm_le_lem w u := by
    unfold Arithmetic2.CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [max_eq_left h_step_hyp_48100, h0, min_eq_right hM]
  have h2 : u 2 = -(u 0 + u 1) - u 3 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hbe : max (w (u 2)) (w (u 3)) ≤ w (u 0 + u 1) := by
    by_cases h3 : w (u 3) ≤ w (u 0 + u 1)
    · refine max_le ?_ h3
      rw [h2]
      refine (Valuation.map_sub w _ _).trans (max_le ?_ h3)
      rw [Valuation.map_neg]
    · have h1 : w (u 1) ≤ w (u 0 + u 1) := by
        by_contra h1
        exact hN ⟨lt_of_not_ge h1, lt_of_not_ge h3⟩
      have h_step_hyp_49946 : w (u 0) ≤ w (u 0 + u 1) := by
        have := Valuation.map_sub w (u 0 + u 1) (u 1)
        rw [add_sub_cancel_right] at this
        exact this.trans (max_le le_rfl h1)
      rw [h0] at h_step_hyp_49946
      exact hM.trans h_step_hyp_49946
  have prop_fld_1538 : max (w (u 2)) (w (u 3)) ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hu.ne 2)))
      (le_max_left _ _)).ne'
  refine ⟨mvpoly_poly_supp_mem_lem_114, ?_, ?_, ?_⟩
  · rw [mvpoly_poly_supp_mem_lem_114]
    exact (combinatorics_graph_ne_zero_lem_164 hM _).trans (div_self val_fld_4070).le
  · rw [mvpoly_poly_supp_mem_lem_114]
    exact div_ne_zero prop_fld_1538 val_fld_4070
  · rw [mvpoly_poly_supp_mem_lem_114]
    exact combinatorics_graph_ne_zero_lem_164 hbe _

theorem prod_le_lem_120 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (h0 : w (u 0) = norm_le_lem w u)
    (mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u = max (w (u 2)) (w (u 3)) / norm_le_lem w u) (x : F)
    (hx : w x ≤ max (w (artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) :
    w ((∏ i, u i) * x ^ 7) / norm_le_lem w u ^ 4 ≤ max (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) (polynomial_rings_eq_lem_2 D w u) := by
  have hle : ∀ i, w (u i) ≤ norm_le_lem w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have val_fld_4070 : norm_le_lem w u ≠ 0 := by
    rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have val_fld_5996 : norm_le_lem w u ^ 4 = norm_le_lem w u * norm_le_lem w u ^ 3 := by rw [pow_succ']
  have prop_fld_854 : norm_le_lem w u ^ 3 = norm_le_lem w u * norm_le_lem w u ^ 2 := by rw [pow_succ']
  have mvpoly_poly_tot_deg_le_lem_206 : w ((∏ i, u i) * x ^ 7) =
      norm_le_lem w u * w (u 1) * w (u 2) * w (u 3) * w x ^ 7 := by
    rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul, h0]
  rcases le_max_iff.mp hx with hx | hx
  · have hpp : pp D w u 1 3 ≤ tensor_liouville_eq_lem D w u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3))
    have hL : w ((∏ i, u i) * x ^ 7) / norm_le_lem w u ^ 4 =
        w (u 2) * (w (u 1) * w (u 3) * w x ^ 7) / norm_le_lem w u ^ 3 := by
      rw [mvpoly_poly_tot_deg_le_lem_206, val_fld_5996, show norm_le_lem w u * w (u 1) * w (u 2) * w (u 3) * w x ^ 7 =
        norm_le_lem w u * (w (u 2) * (w (u 1) * w (u 3) * w x ^ 7)) by ac_rfl, mul_div_mul_left _ _ val_fld_4070]
    have hR : matrix_linear_eq_of_mvpoly_poly_lem_4 w u * pp D w u 1 3 = max (w (u 2)) (w (u 3)) *
        (w (u 1) * w (u 3) * w (artinGaloisDef_26 D (u 1 / u 3)) ^ 7) / norm_le_lem w u ^ 3 := by
      unfold Arithmetic2.LevelSeven.pp
      rw [mvpoly_poly_supp_mem_lem_114, div_mul_div_comm, ← prop_fld_854, map_mul, map_mul, map_pow]
    refine le_max_of_le_left ?_
    calc w ((∏ i, u i) * x ^ 7) / norm_le_lem w u ^ 4 ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w u * pp D w u 1 3 := by
          rw [hL, hR]
          exact combinatorics_graph_ne_zero_lem_164
            (mul_le_mul' (le_max_left _ _) (mul_le_mul' le_rfl (pow_le_pow_left' hx 7))) _
      _ ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u := mul_le_mul' le_rfl hpp
  · have hL : w ((∏ i, u i) * x ^ 7) / norm_le_lem w u ^ 4 =
        w (u 1) * (w (u 2) * w (u 3) * w x ^ 7) / norm_le_lem w u ^ 3 := by
      rw [mvpoly_poly_tot_deg_le_lem_206, val_fld_5996, show norm_le_lem w u * w (u 1) * w (u 2) * w (u 3) * w x ^ 7 =
        norm_le_lem w u * (w (u 1) * (w (u 2) * w (u 3) * w x ^ 7)) by ac_rfl, mul_div_mul_left _ _ val_fld_4070]
    have hR : pp D w u 2 3 = norm_le_lem w u *
        (w (u 2) * w (u 3) * w (artinGaloisDef_26 D (u 2 / u 3)) ^ 7) / norm_le_lem w u ^ 3 := by
      unfold Arithmetic2.LevelSeven.pp
      rw [prop_fld_854, mul_div_mul_left _ _ val_fld_4070, map_mul, map_mul, map_pow]
    refine le_max_of_le_right (le_trans ?_ (le_max_right _ _))
    rw [hL, hR]
    exact combinatorics_graph_ne_zero_lem_164
      (mul_le_mul' (hle 1) (mul_le_mul' le_rfl (pow_le_pow_left' hx 7))) _

theorem artin_galois_prop_lem_840 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (polynomial_rings_eq_lem_1442 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0)
    (hq : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (h_step_hyp_21172 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (h_diff_hyp_86 : polynomial_rings_eq_lem_2 D (S.w d) u < tensor_liouville_eq_lem D (S.w d) u) (h_tot_deg_le_hyp_6 : ¬ MatrixLinearExpansionNs D (S.w d) u) (hd : S.w d (u 0) = norm_le_lem (S.w d) u) :
    matrixLinearDef_900 (combinatoricsGraphDef_342 D (S.w d) (S.δ d) u) = matrixLinearDef_900 (combinatoricsGraphDef_342 D S.polynomial_rings_lt_lem_158 S.δ0 u) := by
  obtain ⟨φ, h_measurable_hyp_72, h_step_hyp_44796, h_log_eq_hyp_18, h_step_hyp_19670⟩ := mono_iff_lem
  have hw : ∀ g, φ (S.w d g) = S.polynomial_rings_lt_lem_158 g := by
    intro g
    rw [h_log_eq_hyp_18 (S.w d g) (S.polynomial_rings_lt_lem_158 g) (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])]
    exact h_step_hyp_44796 _ (S.prop_fld_810 g)
  have polynomial_rings_eq_lem_496 : (⊥ : Γ) = 0 := le_antisymm bot_le zero_le'
  have hbot : φ ⊥ = ⊥ := by rw [polynomial_rings_eq_lem_496, map_zero]
  have hsup : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y := fun x y => h_measurable_hyp_72.map_sup x y
  have hnA : φ (norm_le_lem (S.w d) u) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    unfold Arithmetic2.CoreArithmeticNs2070.norm_le_lem
    rw [Finset.comp_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun i _ => hw (u i)
  have hpp : ∀ i j, φ (pp D (S.w d) u i j) = pp D S.polynomial_rings_lt_lem_158 u i j := by
    intro i j
    unfold Arithmetic2.LevelSeven.pp
    rw [map_div₀, map_pow, hw, hnA]
  have hep : φ (tensor_liouville_eq_lem D (S.w d) u) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u := by
    unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    rw [Finset.comp_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun c _ => hpp c.1 c.2
  have hnn : φ (polynomial_rings_eq_lem_2 D (S.w d) u) = polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u := by
    unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
    rw [h_measurable_hyp_72.map_max, hpp, hpp]
  have mvpoly_poly_supp_mem_lem_114 : φ (matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) u) = matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u := by
    unfold Arithmetic2.CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [map_div₀, h_measurable_hyp_72.map_min, h_measurable_hyp_72.map_max, h_measurable_hyp_72.map_max, hw, hw, hw, hw, hnA]
  have core_arithmetic_exists_lem_828 : S.polynomial_rings_lt_lem_158 (u 0) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by rw [← hw, ← hnA, hd]
  have hlt : ∀ g h, S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h → S.w d g < S.w d h := by
    intro g h hgh
    by_contra hc
    have := h_measurable_hyp_72 (not_lt.mp hc)
    rw [hw, hw] at this
    exact absurd hgh (not_lt.mpr this)
  have val_fld_4070 : ¬ (S.polynomial_rings_lt_lem_158 (u 0 + u 1) < S.polynomial_rings_lt_lem_158 (u 1) ∧ S.polynomial_rings_lt_lem_158 (u 0 + u 1) < S.polynomial_rings_lt_lem_158 (u 3)) :=
    fun h => h_tot_deg_le_hyp_6 ⟨h_diff_hyp_86, hlt _ _ h.1, hlt _ _ h.2⟩
  have h_step_hyp_57382 : prodDef_92 D (S.w d) (S.δ d) u = det_deriv_eq_lem_6 D (S.w d) (S.δ d) u := by
    unfold Arithmetic2.LevelSeven.prodDef_92; rw [if_neg h_tot_deg_le_hyp_6, if_pos hd]
  have h_step_hyp_50964 : prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 u = det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    unfold Arithmetic2.LevelSeven.prodDef_92; rw [if_neg (fun h => val_fld_4070 ⟨h.2.1, h.2.2⟩), if_pos core_arithmetic_exists_lem_828]
  obtain ⟨absDef_316, h_disjoint_hyp_26⟩ : ∃ absDef_316, absDef_316 = S.polynomial_rings_lt_lem_158 ((∏ i, u i) *
      combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) (u 2 / u 3) ^ 7) / norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 4 := ⟨_, rfl⟩
  obtain ⟨ConvexMeasureNs1902, h_lt_hyp_1466⟩ : ∃ ConvexMeasureNs1902, ConvexMeasureNs1902 = S.polynomial_rings_lt_lem_158 ((∏ i, u i) *
      combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (u 2 / u 3) ^ 7) / norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 4 := ⟨_, rfl⟩
  have hjk : φ (det_deriv_eq_lem_6 D (S.w d) (S.δ d) u) = absDef_316 := by
    rw [h_disjoint_hyp_26]; unfold Arithmetic2.LevelSeven.det_deriv_eq_lem_6; rw [map_div₀, map_pow, hw, hnA]
  have h_le_hyp_9552 : det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 u = ConvexMeasureNs1902 := by rw [h_lt_hyp_1466]; rfl
  have hz : ∀ (w : Valuation F Γ) (δ : F → F), combinatoricsGraphDef_342 D w δ u =
      max (max ((tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7)
        (((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5) ^ 7))
      (max ((matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) ^ 6 * prodDef_92 D w δ u ^ 8) (prodDef_92 D w δ u ^ 14)) := fun _ _ => rfl
  have key : φ (combinatoricsGraphDef_342 D (S.w d) (S.δ d) u) = combinatoricsGraphDef_342 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    rw [hz, hz, h_step_hyp_57382, h_step_hyp_50964, h_le_hyp_9552]
    simp only [h_measurable_hyp_72.map_max, map_mul, map_pow, map_div₀, hep, hnn, mvpoly_poly_supp_mem_lem_114, hw, hnA, hjk]
    obtain ⟨h_ne_zero_hyp_1824, hs1, hsn, finrank_le_lem_260⟩ := combinatorics_graph_ne_zero_lem_106 D S.polynomial_rings_lt_lem_158 u hu core_arithmetic_exists_lem_828 val_fld_4070
    have hnle : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u := h_step_hyp_21172.le
    have hB := artin_galois_le_lem_2324 K F D S d (u 1 / u 3) (u 2 / u 3)
    have hsplit : combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) (u 2 / u 3) = combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (u 2 / u 3) +
        (combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) (u 2 / u 3) - combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (u 2 / u 3)) := by ring
    by_cases hgt : max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3))) <
        S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (u 2 / u 3))
    · have heq : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) (u 2 / u 3)) =
          S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (u 2 / u 3)) := by
        rw [hsplit]
        exact Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt hB hgt)
      rw [h_disjoint_hyp_26, h_lt_hyp_1466, map_mul, map_mul, map_pow, map_pow, heq]
    · have h_le_hyp_9718 := not_lt.mp hgt
      have h_le_hyp_7622 : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) (u 2 / u 3)) ≤
          max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3))) := by
        rw [hsplit]
        exact (Valuation.map_add _ _ _).trans (max_le h_le_hyp_9718 hB)
      have combinatoricsGraphDef_90 := h_disjoint_hyp_26 ▸ prod_le_lem_120 D S.polynomial_rings_lt_lem_158 u hu core_arithmetic_exists_lem_828 h_ne_zero_hyp_1824 _ h_le_hyp_7622
      have h_ne_zero_hyp_1368 := h_lt_hyp_1466 ▸ prod_le_lem_120 D S.polynomial_rings_lt_lem_158 u hu core_arithmetic_exists_lem_828 h_ne_zero_hyp_1824 _ h_le_hyp_9718
      rw [artin_galois_prop_lem_1904 _ _ _ _ _ hnle hs1 hsn finrank_le_lem_260 combinatoricsGraphDef_90,
        artin_galois_prop_lem_1904 _ _ _ _ _ hnle hs1 hsn finrank_le_lem_260 h_ne_zero_hyp_1368]
  rw [← h_step_hyp_19670, key]

theorem combinatorics_graph_eq_lem_6070 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    matrixLinearDef_900 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [matrixLinearDef_900]

theorem combinatorics_graph_eq_lem_3022 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    IsPolynomialRingsIffPred48 (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [IsPolynomialRingsIffPred48]

theorem combinatorics_graph_eq_lem_5980 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, combinatorics_graph_eq_lem_6070, combinatorics_graph_eq_lem_6070, combinatorics_graph_eq_lem_6070, toAdd_mul,
    ofLex_add, Prod.fst_add]

theorem combinatorics_graph_eq_zero_lem_202 (x : Γ) : matrixLinearDef_900 x⁻¹ = -matrixLinearDef_900 x := by
  by_cases hx : x = 0
  · simp [hx, matrixLinearDef_900]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_inv, combinatorics_graph_eq_lem_6070, combinatorics_graph_eq_lem_6070, toAdd_inv, ofLex_neg, Prod.fst_neg]

theorem abs_eq_zero_lem_206 (x : Γ) (n : ℕ) : matrixLinearDef_900 (x ^ n) = n * matrixLinearDef_900 x := by
  by_cases hx : x = 0
  · rcases n with _ | n
    · rw [pow_zero, ← WithZero.coe_one, combinatorics_graph_eq_lem_6070]
      simp
    · simp [hx, matrixLinearDef_900]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_pow, combinatorics_graph_eq_lem_6070, combinatorics_graph_eq_lem_6070, toAdd_pow]
  simp [nsmul_eq_mul]

theorem combinatorics_graph_ne_zero_lem_482 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : matrixLinearDef_900 x ≤ matrixLinearDef_900 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx) h)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [combinatorics_graph_eq_lem_6070, combinatorics_graph_eq_lem_6070]
  exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.2 (WithZero.coe_le_coe.1 h))

theorem combinatorics_graph_ne_zero_lem_400 {x y : Γ} (hy : y ≠ 0) (h : matrixLinearDef_900 x < matrixLinearDef_900 y) : x < y := by
  by_contra h'
  linarith [combinatorics_graph_ne_zero_lem_482 hy (not_lt.1 h')]

theorem combinatorics_graph_eq_lem_1472 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : IsPolynomialRingsIffPred48 x = IsPolynomialRingsIffPred48 y)
    (h : matrixLinearDef_900 x = matrixLinearDef_900 y) : x = y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [combinatorics_graph_eq_lem_6070, combinatorics_graph_eq_lem_6070] at h
  rw [combinatorics_graph_eq_lem_3022, combinatorics_graph_eq_lem_3022, neg_inj] at ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h ho

theorem combinatorics_graph_eq_lem_2260 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixLinearDef_900 (max x y) = max (matrixLinearDef_900 x) (matrixLinearDef_900 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (combinatorics_graph_ne_zero_lem_482 hx h)]
  · rw [max_eq_left h, max_eq_left (combinatorics_graph_ne_zero_lem_482 hy h)]

theorem combinatorics_graph_eq_lem_5726 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixLinearDef_900 (min x y) = min (matrixLinearDef_900 x) (matrixLinearDef_900 y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (combinatorics_graph_ne_zero_lem_482 hx h)]
  · rw [min_eq_right h, min_eq_right (combinatorics_graph_ne_zero_lem_482 hy h)]

def IsCombinatoricsGraphIffPred24 (x y : Γ) : Prop := (x = 0 ↔ y = 0) ∧ matrixLinearDef_900 x = matrixLinearDef_900 y

theorem combinatorics_graph_prop_lem_1126 {x x' y y' : Γ} (h : IsCombinatoricsGraphIffPred24 x x') (k : IsCombinatoricsGraphIffPred24 y y') :
    IsCombinatoricsGraphIffPred24 (x * y) (x' * y') := by
  refine ⟨by simp [mul_eq_zero, h.1, k.1], ?_⟩
  by_cases hx : x = 0
  · simp [hx, h.1.1 hx]
  by_cases hy : y = 0
  · simp [hy, k.1.1 hy]
  rw [combinatorics_graph_eq_lem_5980 hx hy, combinatorics_graph_eq_lem_5980 (fun e => hx (h.1.2 e)) (fun e => hy (k.1.2 e)),
    h.2, k.2]

theorem combinatorics_graph_eq_lem_4392 {x x' : Γ} (h : IsCombinatoricsGraphIffPred24 x x') : IsCombinatoricsGraphIffPred24 x⁻¹ x'⁻¹ :=
  ⟨by simp [h.1], by rw [combinatorics_graph_eq_zero_lem_202, combinatorics_graph_eq_zero_lem_202, h.2]⟩

theorem combinatorics_graph_prop_lem_526 {x x' y y' : Γ} (h : IsCombinatoricsGraphIffPred24 x x') (k : IsCombinatoricsGraphIffPred24 y y') :
    IsCombinatoricsGraphIffPred24 (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact combinatorics_graph_prop_lem_1126 h (combinatorics_graph_eq_lem_4392 k)

theorem combinatorics_graph_prop_lem_1132 {x x' : Γ} (h : IsCombinatoricsGraphIffPred24 x x') (n : ℕ) :
    IsCombinatoricsGraphIffPred24 (x ^ n) (x' ^ n) :=
  ⟨by simp [pow_eq_zero_iff', h.1], by rw [abs_eq_zero_lem_206, abs_eq_zero_lem_206, h.2]⟩

theorem combinatorics_graph_prop_lem_330 {x x' y y' : Γ} (h : IsCombinatoricsGraphIffPred24 x x') (k : IsCombinatoricsGraphIffPred24 y y') :
    IsCombinatoricsGraphIffPred24 (max x y) (max x' y') := by
  by_cases hx : x = 0
  · rw [hx, h.1.1 hx, max_eq_right (zero_le : (0 : Γ) ≤ y), max_eq_right (zero_le : (0 : Γ) ≤ y')]
    exact k
  by_cases hy : y = 0
  · rw [hy, k.1.1 hy, max_eq_left (zero_le : (0 : Γ) ≤ x), max_eq_left (zero_le : (0 : Γ) ≤ x')]
    exact h
  have hx' : x' ≠ 0 := fun e => hx (h.1.2 e)
  have hy' : y' ≠ 0 := fun e => hy (k.1.2 e)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx') (le_max_left _ _))
  · rw [combinatorics_graph_eq_lem_2260 hx hy, combinatorics_graph_eq_lem_2260 hx' hy', h.2, k.2]

theorem combinatorics_graph_prop_lem_1170 {x x' y y' : Γ} (h : IsCombinatoricsGraphIffPred24 x x') (k : IsCombinatoricsGraphIffPred24 y y') :
    IsCombinatoricsGraphIffPred24 (min x y) (min x' y') := by
  by_cases hx : x = 0
  · rw [hx, h.1.1 hx, min_eq_left (zero_le : (0 : Γ) ≤ y), min_eq_left (zero_le : (0 : Γ) ≤ y')]
    exact ⟨Iff.rfl, rfl⟩
  by_cases hy : y = 0
  · rw [hy, k.1.1 hy, min_eq_right (zero_le : (0 : Γ) ≤ x), min_eq_right (zero_le : (0 : Γ) ≤ x')]
    exact ⟨Iff.rfl, rfl⟩
  have hx' : x' ≠ 0 := fun e => hx (h.1.2 e)
  have hy' : y' ≠ 0 := fun e => hy (k.1.2 e)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x' y' with e | e <;> rw [e] <;> assumption
  · rw [combinatorics_graph_eq_lem_5726 hx hy, combinatorics_graph_eq_lem_5726 hx' hy', h.2, k.2]

theorem combinatorics_graph_prop_lem_1330 {ι : Type} (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, IsCombinatoricsGraphIffPred24 (f i) (g i)) : IsCombinatoricsGraphIffPred24 (s.sup f) (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert a s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact combinatorics_graph_prop_lem_330 (h a) ih


theorem combinatorics_graph_prop_lem_766 {F : Type} [Field F]
    {v1 v2 : Valuation F Γ} (hl : ∀ g, matrixLinearDef_900 (v1 g) = matrixLinearDef_900 (v2 g)) (g : F) :
    IsCombinatoricsGraphIffPred24 (v1 g) (v2 g) :=
  ⟨by simp, hl g⟩

theorem combinatorics_graph_prop_lem_1338 {F : Type} [Field F]
    {v1 v2 : Valuation F Γ} (hl : ∀ g, matrixLinearDef_900 (v1 g) = matrixLinearDef_900 (v2 g)) (a : Fin 4 → F) :
    IsCombinatoricsGraphIffPred24 (norm_le_lem v1 a) (norm_le_lem v2 a) :=
  combinatorics_graph_prop_lem_1330 _ _ _ fun _ => combinatorics_graph_prop_lem_766 hl _

theorem combinatorics_graph_prop_lem_542 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {v1 v2 : Valuation F Γ} (hl : ∀ g, matrixLinearDef_900 (v1 g) = matrixLinearDef_900 (v2 g)) (u : Fin 4 → F) :
    IsCombinatoricsGraphIffPred24 (tensor_liouville_eq_lem D v1 u) (tensor_liouville_eq_lem D v2 u) := by
  unfold tensor_liouville_eq_lem
  exact combinatorics_graph_prop_lem_1330 _ _ _ fun c => by
    unfold pp
    exact combinatorics_graph_prop_lem_526 (combinatorics_graph_prop_lem_766 hl _) (combinatorics_graph_prop_lem_1132 (combinatorics_graph_prop_lem_1338 hl _) 2)

theorem combinatorics_graph_prop_lem_506 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {v1 v2 : Valuation F Γ} (hl : ∀ g, matrixLinearDef_900 (v1 g) = matrixLinearDef_900 (v2 g)) (u : Fin 4 → F) :
    IsCombinatoricsGraphIffPred24 (polynomial_rings_eq_lem_2 D v1 u) (polynomial_rings_eq_lem_2 D v2 u) := by
  unfold polynomial_rings_eq_lem_2 pp
  exact combinatorics_graph_prop_lem_330
    (combinatorics_graph_prop_lem_526 (combinatorics_graph_prop_lem_766 hl _) (combinatorics_graph_prop_lem_1132 (combinatorics_graph_prop_lem_1338 hl _) 2))
    (combinatorics_graph_prop_lem_526 (combinatorics_graph_prop_lem_766 hl _) (combinatorics_graph_prop_lem_1132 (combinatorics_graph_prop_lem_1338 hl _) 2))

theorem combinatorics_graph_prop_lem_188 {F : Type} [Field F]
    {v1 v2 : Valuation F Γ} (hl : ∀ g, matrixLinearDef_900 (v1 g) = matrixLinearDef_900 (v2 g)) (u : Fin 4 → F) :
    IsCombinatoricsGraphIffPred24 (matrix_linear_eq_of_mvpoly_poly_lem_4 v1 u) (matrix_linear_eq_of_mvpoly_poly_lem_4 v2 u) := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  exact combinatorics_graph_prop_lem_526 (combinatorics_graph_prop_lem_1170 (combinatorics_graph_prop_lem_330 (combinatorics_graph_prop_lem_766 hl _)
    (combinatorics_graph_prop_lem_766 hl _)) (combinatorics_graph_prop_lem_330 (combinatorics_graph_prop_lem_766 hl _) (combinatorics_graph_prop_lem_766 hl _)))
    (combinatorics_graph_prop_lem_1338 hl _)

def combinatoricsGraphDef_486 {F : Type} [Field F]
    (u : Fin 4 → F) (w : Valuation F Γ) (m : F) : Γ :=
  w ((∏ i, core_arithmetic_prop_lem_170 u i) * m ^ 7) / norm_le_lem w (core_arithmetic_prop_lem_170 u) ^ 4

def combinatoricsGraphDef_192 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (m : F) : Γ :=
  max (max ((tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7)
      (((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5) ^ 7))
    (max ((matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) ^ 6 * combinatoricsGraphDef_486 u w m ^ 8) (combinatoricsGraphDef_486 u w m ^ 14))

theorem combinatorics_graph_eq_lem_3854 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (δ : F → F) (hN : ¬ MatrixLinearExpansionNs D w u)
    (h0 : w (u 0) ≠ norm_le_lem w u) :
    combinatoricsGraphDef_342 D w δ u = combinatoricsGraphDef_192 D u w (combinatoricsGraphDef_306 D δ (u 3 / u 1) (u 0 / u 1)) := by
  simp only [combinatoricsGraphDef_342, prodDef_92, hN, h0, ↓reduceIte]
  rfl

theorem combinatorics_graph_prop_lem_1464 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {v1 v2 : Valuation F Γ} (hl : ∀ g, matrixLinearDef_900 (v1 g) = matrixLinearDef_900 (v2 g)) (u : Fin 4 → F)
    (m : F) : IsCombinatoricsGraphIffPred24 (combinatoricsGraphDef_192 D u v1 m) (combinatoricsGraphDef_192 D u v2 m) := by
  have matrix_eq_zero_lem_168 : IsCombinatoricsGraphIffPred24 (combinatoricsGraphDef_486 u v1 m) (combinatoricsGraphDef_486 u v2 m) :=
    combinatorics_graph_prop_lem_526 (combinatorics_graph_prop_lem_766 hl _) (combinatorics_graph_prop_lem_1132 (combinatorics_graph_prop_lem_1338 hl _) 4)
  have he := combinatorics_graph_prop_lem_542 D hl u
  have hs := combinatorics_graph_prop_lem_188 hl u
  exact combinatorics_graph_prop_lem_330 (combinatorics_graph_prop_lem_330 (combinatorics_graph_prop_lem_1132 (combinatorics_graph_prop_lem_1126 he
    (combinatorics_graph_prop_lem_506 D hl u)) 7) (combinatorics_graph_prop_lem_1132 (combinatorics_graph_prop_lem_526 (combinatorics_graph_prop_lem_1126
    (combinatorics_graph_prop_lem_1132 (combinatorics_graph_prop_lem_526 (combinatorics_graph_prop_lem_766 hl _) (combinatorics_graph_prop_lem_1338 hl _)) 7)
    (combinatorics_graph_prop_lem_1132 he 2)) (combinatorics_graph_prop_lem_1132 hs 5)) 7))
    (combinatorics_graph_prop_lem_330 (combinatorics_graph_prop_lem_1126 (combinatorics_graph_prop_lem_1132 (combinatorics_graph_prop_lem_1126 hs he) 6)
    (combinatorics_graph_prop_lem_1132 matrix_eq_zero_lem_168 8)) (combinatorics_graph_prop_lem_1132 matrix_eq_zero_lem_168 14))

theorem combinatorics_graph_eq_lem_4128 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) {m m' : F} (h : w m = w m') :
    combinatoricsGraphDef_192 D u w m = combinatoricsGraphDef_192 D u w m' := by
  simp only [combinatoricsGraphDef_192, combinatoricsGraphDef_486, map_mul, map_pow, h]



theorem combinatorics_graph_le_lem_2314 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) : w (u i) ≤ norm_le_lem w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem combinatorics_graph_lt_lem_320 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) : 0 < norm_le_lem w u :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu 0)) (combinatorics_graph_le_lem_2314 w u 0)

theorem combinatorics_graph_eq_lem_464 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) : norm_le_lem w (core_arithmetic_prop_lem_170 u) = norm_le_lem w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by fin_cases i <;> exact combinatorics_graph_le_lem_2314 w u _
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact combinatorics_graph_le_lem_2314 w (core_arithmetic_prop_lem_170 u) 2
    · exact combinatorics_graph_le_lem_2314 w (core_arithmetic_prop_lem_170 u) 3
    · exact combinatorics_graph_le_lem_2314 w (core_arithmetic_prop_lem_170 u) 0
    · exact combinatorics_graph_le_lem_2314 w (core_arithmetic_prop_lem_170 u) 1

theorem prod_eq_lem_256 {F : Type} [Field F]
    (u : Fin 4 → F) : ∏ i, core_arithmetic_prop_lem_170 u i = u 0 * u 1 * u 2 * u 3 := by
  rw [Fin.prod_univ_four]
  show u 2 * u 3 * u 0 * u 1 = _
  ring

theorem combinatorics_graph_le_lem_1102 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) :
    combinatoricsGraphDef_486 u w (artinGaloisDef_26 D (u 3 / u 1)) ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u := by
  have hn := combinatorics_graph_lt_lem_320 w u hu
  have hp : pp D w u 3 1 ≤ tensor_liouville_eq_lem D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (3, 1))
  have key : combinatoricsGraphDef_486 u w (artinGaloisDef_26 D (u 3 / u 1)) =
      w (u 0) * w (u 2) / norm_le_lem w u ^ 2 * pp D w u 3 1 := by
    unfold combinatoricsGraphDef_486 pp
    rw [combinatorics_graph_eq_lem_464]
    rw [prod_eq_lem_256]
    simp only [map_mul, map_pow]
    rw [div_mul_div_comm, ← pow_add]
    congr 1
    simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [key]
  refine mul_le_mul' ?_ hp
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  have h1 : w (u 0) * w (u 2) / norm_le_lem w u ≤ max (w (u 0)) (w (u 1)) := by
    rw [div_le_iff₀ hn]
    exact mul_le_mul' (le_max_left _ _) (combinatorics_graph_le_lem_2314 w u 2)
  have h2 : w (u 0) * w (u 2) / norm_le_lem w u ≤ max (w (u 2)) (w (u 3)) := by
    rw [div_le_iff₀ hn, mul_comm (w (u 0))]
    exact mul_le_mul' (le_max_left _ _) (combinatorics_graph_le_lem_2314 w u 0)
  calc w (u 0) * w (u 2) / norm_le_lem w u ^ 2 = w (u 0) * w (u 2) / norm_le_lem w u / norm_le_lem w u := by
        rw [pow_two, div_div]
    _ ≤ _ := div_le_div_of_nonneg_right (le_min h1 h2) zero_le

theorem combinatorics_graph_le_lem_1498 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) :
    combinatoricsGraphDef_486 u w (artinGaloisDef_26 D (u 0 / u 1)) ≤ polynomial_rings_eq_lem_2 D w u := by
  have hn := combinatorics_graph_lt_lem_320 w u hu
  have key : combinatoricsGraphDef_486 u w (artinGaloisDef_26 D (u 0 / u 1)) =
      w (u 2) * w (u 3) / norm_le_lem w u ^ 2 * pp D w u 0 1 := by
    unfold combinatoricsGraphDef_486 pp
    rw [combinatorics_graph_eq_lem_464]
    rw [prod_eq_lem_256]
    simp only [map_mul, map_pow]
    rw [div_mul_div_comm, ← pow_add]
    congr 1
    simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [key]
  have h : w (u 2) * w (u 3) / norm_le_lem w u ^ 2 ≤ 1 := by
    rw [div_le_one₀ (pow_pos hn 2), pow_two]
    exact mul_le_mul' (combinatorics_graph_le_lem_2314 w u 2) (combinatorics_graph_le_lem_2314 w u 3)
  exact (mul_le_of_le_one_left' h).trans (le_max_left _ _)

theorem combinatorics_graph_le_lem_164 {F : Type} [Field F]
    (u : Fin 4 → F) (w : Valuation F Γ) {m m' : F} (h : w m ≤ w m') :
    combinatoricsGraphDef_486 u w m ≤ combinatoricsGraphDef_486 u w m' := by
  unfold combinatoricsGraphDef_486
  simp only [map_mul, map_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul_right (pow_le_pow_left' h 7) _) zero_le

theorem combinatorics_graph_le_lem_2536 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (hb : w (u 1) ≤ w (u 0 + u 1) ∨ w (u 3) ≤ w (u 0 + u 1)) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 w u ≤ w (u 0 + u 1) / norm_le_lem w u := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  apply div_le_div_of_nonneg_right _ zero_le
  rcases hb with h | h
  · apply min_le_of_left_le
    refine max_le ?_ h
    have e : w (u 0) = w ((u 0 + u 1) - u 1) := by congr 1; ring
    rw [e]
    exact Valuation.map_sub_le w le_rfl h
  · apply min_le_of_right_le
    refine max_le ?_ h
    have hs := hu.eq
    simp only [Fin.sum_univ_four] at hs
    have e : w (u 2) = w (-(u 0 + u 1) - u 3) := by congr 1; linear_combination hs
    rw [e]
    exact Valuation.map_sub_le w (by rw [Valuation.map_neg]) h

theorem combinatorics_graph_lt_lem_712 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) : 0 < matrix_linear_eq_of_mvpoly_poly_lem_4 w u := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  refine zero_lt_iff.2 (div_ne_zero ?_ (combinatorics_graph_lt_lem_320 w u hu).ne')
  rcases min_choice (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) with e | e <;> rw [e]
  · exact ((Valuation.pos_iff w).2 (hu 0)).trans_le (le_max_left _ _) |>.ne'
  · exact ((Valuation.pos_iff w).2 (hu 2)).trans_le (le_max_left _ _) |>.ne'

theorem combinatorics_graph_le_lem_142 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) : matrix_linear_eq_of_mvpoly_poly_lem_4 w u ≤ 1 := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  rw [div_le_one₀ (combinatorics_graph_lt_lem_320 w u hu)]
  exact min_le_of_left_le (max_le (combinatorics_graph_le_lem_2314 w u 0) (combinatorics_graph_le_lem_2314 w u 1))

theorem combinatorics_graph_eq_lem_6146 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (hz : polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u) (hb : w (u 1) ≤ w (u 0 + u 1) ∨ w (u 3) ≤ w (u 0 + u 1)) (m : F)
    (hm : combinatoricsGraphDef_486 u w m ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u ∨ combinatoricsGraphDef_486 u w m ≤ polynomial_rings_eq_lem_2 D w u) :
    combinatoricsGraphDef_192 D u w m = max ((tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7)
      (((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5) ^ 7) := by
  unfold combinatoricsGraphDef_192
  apply max_eq_left
  have hs1 := combinatorics_graph_le_lem_142 w u hu.ne
  have hs0 := combinatorics_graph_lt_lem_712 w u hu.ne
  have hst := combinatorics_graph_le_lem_2536 D w u hu hb
  have hNe := hz.le
  generalize combinatoricsGraphDef_486 u w m = j at hm ⊢
  generalize matrix_linear_eq_of_mvpoly_poly_lem_4 w u = s at *
  generalize tensor_liouville_eq_lem D w u = e at *
  generalize polynomial_rings_eq_lem_2 D w u = N at *
  generalize w (u 0 + u 1) / norm_le_lem w u = t at *
  rcases hm with h | h
  · have key : (s * e) ^ 14 ≤ (t ^ 7 * e ^ 2 / s ^ 5) ^ 7 := by
      rw [show (s * e) ^ 14 = ((s * e) ^ 2) ^ 7 by rw [← pow_mul]]
      apply pow_le_pow_left'
      rw [le_div_iff₀ (pow_pos hs0 5), mul_pow, mul_right_comm, ← pow_add]
      exact mul_le_mul' (pow_le_pow_left' hst 7) le_rfl
    apply max_le
    · calc (s * e) ^ 6 * j ^ 8 ≤ (s * e) ^ 6 * (s * e) ^ 8 :=
          mul_le_mul_right (pow_le_pow_left' h 8) _
        _ = (s * e) ^ 14 := by rw [← pow_add]
        _ ≤ _ := key.trans (le_max_right _ _)
    · exact (pow_le_pow_left' h 14).trans (key.trans (le_max_right _ _))
  · have linear_recurrence_eq_lem_486 : e ^ 6 * N ^ 8 ≤ (e * N) ^ 7 :=
      calc e ^ 6 * N ^ 8 = e ^ 6 * N ^ 7 * N := by rw [pow_succ N 7, mul_assoc]
        _ ≤ e ^ 6 * N ^ 7 * e := mul_le_mul_right hNe _
        _ = (e * N) ^ 7 := by rw [mul_pow, pow_succ e 6]; simp only [mul_comm, mul_assoc]
    apply max_le
    · calc (s * e) ^ 6 * j ^ 8 ≤ e ^ 6 * N ^ 8 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_of_le_one_left' hs1) 6) (pow_le_pow_left' h 8)
        _ ≤ _ := linear_recurrence_eq_lem_486.trans (le_max_left _ _)
    · calc j ^ 14 ≤ N ^ 14 := pow_le_pow_left' h 14
        _ = N ^ 6 * N ^ 8 := by rw [← pow_add]
        _ ≤ e ^ 6 * N ^ 8 := mul_le_mul_left (pow_le_pow_left' hNe 6) _
        _ ≤ _ := linear_recurrence_eq_lem_486.trans (le_max_left _ _)


theorem combinatorics_graph_lt_lem_216 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {a b : F} (h : S.polynomial_rings_lt_lem_158 a < S.polynomial_rings_lt_lem_158 b) : S.w d a < S.w d b := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at h
  by_cases ha : a = 0
  · subst ha
    simpa using (Valuation.pos_iff (S.w d)).2 hb
  have ha0 : S.polynomial_rings_lt_lem_158 a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have polynomial_rings_eq_lem_496 : S.polynomial_rings_lt_lem_158 b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  apply combinatorics_graph_ne_zero_lem_400 ((Valuation.ne_zero_iff _).2 hb)
  rw [S.size, S.size]
  refine lt_of_le_of_ne (combinatorics_graph_ne_zero_lem_482 ha0 h.le) fun e => h.ne ?_
  exact combinatorics_graph_eq_lem_1472 ha0 polynomial_rings_eq_lem_496 (by rw [S.prop_fld_810, S.prop_fld_810]) e

theorem artin_galois_prop_lem_194 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (polynomial_rings_eq_lem_1442 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0)
    (hq : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (h_step_hyp_21172 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (h_diff_hyp_86 : polynomial_rings_eq_lem_2 D (S.w d) u < tensor_liouville_eq_lem D (S.w d) u) (h_tot_deg_le_hyp_6 : ¬ MatrixLinearExpansionNs D (S.w d) u) (h0 : S.polynomial_rings_lt_lem_158 (u 0) ≠ norm_le_lem S.polynomial_rings_lt_lem_158 u) :
    matrixLinearDef_900 (combinatoricsGraphDef_342 D (S.w d) (S.δ d) u) = matrixLinearDef_900 (combinatoricsGraphDef_342 D S.polynomial_rings_lt_lem_158 S.δ0 u) := by
  have coeff_ne_zero_of_val_lem := hu.ne
  have hl : ∀ g, matrixLinearDef_900 (S.w d g) = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g) := S.size d
  have val_fld_4070 : ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 u := by
    rintro ⟨_, h1, h3⟩
    exact h_tot_deg_le_hyp_6 ⟨h_diff_hyp_86, combinatorics_graph_lt_lem_216 D S d h1, combinatorics_graph_lt_lem_216 D S d h3⟩
  have core_arithmetic_exists_lem_828 : S.w d (u 0) ≠ norm_le_lem (S.w d) u := by
    intro e
    apply h0
    obtain ⟨k, -, hk⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.polynomial_rings_lt_lem_158 (u i))
    have hk' : norm_le_lem S.polynomial_rings_lt_lem_158 u = S.polynomial_rings_lt_lem_158 (u k) := hk
    have hlg : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (u 0)) = matrixLinearDef_900 (norm_le_lem S.polynomial_rings_lt_lem_158 u) := by
      rw [← hl, e]
      exact (combinatorics_graph_prop_lem_1338 hl u).2
    refine combinatorics_graph_eq_lem_1472 ((Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem 0)) ?_ ?_ hlg
    · rw [hk']
      exact (Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem k)
    · rw [hk', S.prop_fld_810, S.prop_fld_810]
  rw [combinatorics_graph_eq_lem_3854 D u (S.w d) (S.δ d) h_tot_deg_le_hyp_6 core_arithmetic_exists_lem_828, combinatorics_graph_eq_lem_3854 D u S.polynomial_rings_lt_lem_158 S.δ0 val_fld_4070 h0]
  have h_eq_hyp_7552 := artin_galois_le_lem_2324 K F D S d (u 3 / u 1) (u 0 / u 1)
  generalize combinatoricsGraphDef_306 D (S.δ d) (u 3 / u 1) (u 0 / u 1) = M' at h_eq_hyp_7552 ⊢
  generalize combinatoricsGraphDef_306 D S.δ0 (u 3 / u 1) (u 0 / u 1) = M at h_eq_hyp_7552 ⊢
  have IsConvexMeasureExistsPred82 : combinatoricsGraphDef_192 D u S.polynomial_rings_lt_lem_158 M' = combinatoricsGraphDef_192 D u S.polynomial_rings_lt_lem_158 M := by
    by_cases h_le_hyp_6800 : S.polynomial_rings_lt_lem_158 M' = S.polynomial_rings_lt_lem_158 M
    · exact combinatorics_graph_eq_lem_4128 D u S.polynomial_rings_lt_lem_158 h_le_hyp_6800
    have hmax : S.polynomial_rings_lt_lem_158 M' ≤ max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 3 / u 1))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 0 / u 1))) ∧
        S.polynomial_rings_lt_lem_158 M ≤ max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 3 / u 1))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 0 / u 1))) := by
      rcases lt_or_gt_of_ne h_le_hyp_6800 with h | h
      · have e : S.polynomial_rings_lt_lem_158 (M' - M) = S.polynomial_rings_lt_lem_158 M := Valuation.map_sub_eq_of_lt_right S.polynomial_rings_lt_lem_158 h
        rw [e] at h_eq_hyp_7552
        exact ⟨h.le.trans h_eq_hyp_7552, h_eq_hyp_7552⟩
      · have e : S.polynomial_rings_lt_lem_158 (M' - M) = S.polynomial_rings_lt_lem_158 M' := Valuation.map_sub_eq_of_lt_left S.polynomial_rings_lt_lem_158 h
        rw [e] at h_eq_hyp_7552
        exact ⟨h_eq_hyp_7552, h.le.trans h_eq_hyp_7552⟩
    have hb : S.polynomial_rings_lt_lem_158 (u 1) ≤ S.polynomial_rings_lt_lem_158 (u 0 + u 1) ∨ S.polynomial_rings_lt_lem_158 (u 3) ≤ S.polynomial_rings_lt_lem_158 (u 0 + u 1) := by
      by_contra hc
      rw [not_or, not_le, not_le] at hc
      exact val_fld_4070 ⟨h_step_hyp_21172, hc.1, hc.2⟩
    have hm : ∀ m, S.polynomial_rings_lt_lem_158 m ≤ max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 3 / u 1))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 0 / u 1))) →
        combinatoricsGraphDef_486 u S.polynomial_rings_lt_lem_158 m ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ∨ combinatoricsGraphDef_486 u S.polynomial_rings_lt_lem_158 m ≤ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u := by
      intro m hm
      rcases le_max_iff.1 hm with h | h
      · exact Or.inl ((combinatorics_graph_le_lem_164 u S.polynomial_rings_lt_lem_158 h).trans (combinatorics_graph_le_lem_1102 D S.polynomial_rings_lt_lem_158 u coeff_ne_zero_of_val_lem))
      · exact Or.inr ((combinatorics_graph_le_lem_164 u S.polynomial_rings_lt_lem_158 h).trans (combinatorics_graph_le_lem_1498 D S.polynomial_rings_lt_lem_158 u coeff_ne_zero_of_val_lem))
    rw [combinatorics_graph_eq_lem_6146 D S.polynomial_rings_lt_lem_158 u hu h_step_hyp_21172 hb M' (hm _ hmax.1),
      combinatorics_graph_eq_lem_6146 D S.polynomial_rings_lt_lem_158 u hu h_step_hyp_21172 hb M (hm _ hmax.2)]
  rw [← IsConvexMeasureExistsPred82]
  exact (combinatorics_graph_prop_lem_1464 D hl u M').2

theorem combinatorics_graph_eq_lem_5328 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : artinGaloisDef_26 D (a / b) = D a / a - D b / b := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_3874 {F : Type} [Field F] (w : Valuation F Γ) (a b x y : F) :
    w (a * b * (x - y) ^ 7) = w (b * a * (y - x) ^ 7) := by
  rw [show b * a * (y - x) ^ 7 = -(a * b * (x - y) ^ 7) by ring, Valuation.map_neg]

theorem combinatorics_graph_le_lem_3114 (m a b c x A : Γ) (hm : m ≠ 0) (hb : b ≤ m) (hc : c ≤ m)
    (h : m * x ≤ c * A) : a * b * x ^ 7 ≤ a * c * A ^ 7 := by
  have h7 : (m * x) ^ 7 ≤ (c * A) ^ 7 := pow_le_pow_left' h 7
  have hk : b * c ^ 6 ≤ m ^ 7 := by
    calc b * c ^ 6 ≤ m * m ^ 6 := mul_le_mul' hb (pow_le_pow_left' hc 6)
      _ = m ^ 7 := by rw [pow_succ' m 6]
  have h_eq_hyp_1326 : m ^ 7 * (a * b * x ^ 7) ≤ m ^ 7 * (a * c * A ^ 7) := by
    calc m ^ 7 * (a * b * x ^ 7) = a * b * (m * x) ^ 7 := by rw [mul_pow]; ac_rfl
      _ ≤ a * b * (c * A) ^ 7 := mul_le_mul' le_rfl h7
      _ = (b * c ^ 6) * (a * c * A ^ 7) := by
        rw [mul_pow, pow_succ c 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ m ^ 7 * (a * c * A ^ 7) := mul_le_mul' hk le_rfl
  have h_le_hyp_5024 : m ^ 7 ≠ 0 := pow_ne_zero _ hm
  calc a * b * x ^ 7 = (m ^ 7)⁻¹ * (m ^ 7 * (a * b * x ^ 7)) := (inv_mul_cancel_left₀ h_le_hyp_5024 _).symm
    _ ≤ (m ^ 7)⁻¹ * (m ^ 7 * (a * c * A ^ 7)) := mul_le_mul' le_rfl h_eq_hyp_1326
    _ = a * c * A ^ 7 := inv_mul_cancel_left₀ h_le_hyp_5024 _

theorem combinatorics_graph_le_lem_1224 {F : Type} [Field F] (w : Valuation F Γ) (m P Q : Γ)
    (a b c e la lb lc le : F) (hm : w (a + b) = m) (hm0 : m ≠ 0) (ha : w a ≤ m) (hb : w b ≤ m)
    (hc : w c ≤ m) (he : w e ≤ m) (hs : c + e = -(a + b))
    (hl : a * la + b * lb + c * lc + e * le = 0)
    (hP : w (a * b * (la - lb) ^ 7) = P) (hQ : w (c * e * (lc - le) ^ 7) = Q) :
    w (a * c * (la - lc) ^ 7) ≤ max P Q := by
  have coreArithmeticDef_2274 : (a + b) * (la - lc) = -(b * (lb - la) + e * (le - lc)) := by
    linear_combination hl - lc * hs
  have hx : m * w (la - lc) ≤ max (w b * w (la - lb)) (w e * w (lc - le)) := by
    rw [← hm, ← Valuation.map_mul, coreArithmeticDef_2274, Valuation.map_neg]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_sub_swap w lb la,
      Valuation.map_sub_swap w le lc]
  rw [← hP, ← hQ]
  simp only [Valuation.map_mul, Valuation.map_pow]
  rcases le_max_iff.mp hx with h | h
  · exact le_max_of_le_left (combinatorics_graph_le_lem_3114 m (w a) (w c) (w b) _ _ hm0 hc hb h)
  · refine le_max_of_le_right ?_
    calc w a * w c * w (la - lc) ^ 7 = w c * w a * w (la - lc) ^ 7 := by ac_rfl
      _ ≤ _ := combinatorics_graph_le_lem_3114 m (w c) (w a) (w e) _ _ hm0 ha he h

theorem combinatorics_graph_le_lem_2840 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ norm_le_lem w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem combinatorics_graph_lt_lem_800 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (hz : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u < Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u) : w (u 0 + u 1) < norm_le_lem w u := by
  have hle : w (u 0 + u 1) ≤ norm_le_lem w u :=
    (Valuation.map_add _ _ _).trans (max_le (combinatorics_graph_le_lem_2840 w u 0) (combinatorics_graph_le_lem_2840 w u 1))
  rcases lt_or_eq_of_le hle with h | hm
  · exact h
  exfalso
  refine (not_le.mpr hz) ?_
  have hm0 : norm_le_lem w u ≠ 0 := by
    rw [← hm]; exact (Valuation.ne_zero_iff w).mpr (hu.off 0 1 (by decide))
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h4, map_zero]
  have hul : ∀ i, u i * (D (u i) / u i) = D (u i) := fun i => mul_div_cancel₀ _ (hu.ne i)
  have hl : u 0 * (D (u 0) / u 0) + u 1 * (D (u 1) / u 1) + u 2 * (D (u 2) / u 2) +
      u 3 * (D (u 3) / u 3) = 0 := by rw [hul, hul, hul, hul]; exact hD
  have h_le_hyp_3828 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination h4
  have h_sqrt_le_hyp_54 : u 3 + u 2 = -(u 0 + u 1) := by linear_combination h4
  have h_le_hyp_7130 : w (u 1 + u 0) = norm_le_lem w u := by rw [add_comm]; exact hm
  have hb := combinatorics_graph_le_lem_2840 w u
  have hpp : ∀ i j, Arithmetic2.LevelSeven.pp D w u i j =
      w (u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) / norm_le_lem w u ^ 2 := by
    intro i j
    unfold Arithmetic2.LevelSeven.pp
    rw [combinatorics_graph_eq_lem_5328 D (hu.ne i) (hu.ne j)]
  have key : ∀ i j, w (u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) ≤
      max (w (u 0 * u 1 * (D (u 0) / u 0 - D (u 1) / u 1) ^ 7))
        (w (u 2 * u 3 * (D (u 2) / u 2 - D (u 3) / u 3) ^ 7)) := by
    have h_eq_hyp_4746 := combinatorics_graph_le_lem_1224 w _ _ _ (u 0) (u 1) (u 2) (u 3)
      (D (u 0) / u 0) (D (u 1) / u 1) (D (u 2) / u 2) (D (u 3) / u 3) hm hm0 (hb 0) (hb 1)
      (hb 2) (hb 3) h_le_hyp_3828 hl rfl rfl
    have h_eq_hyp_4848 := combinatorics_graph_le_lem_1224 w _ _ _ (u 0) (u 1) (u 3) (u 2)
      (D (u 0) / u 0) (D (u 1) / u 1) (D (u 3) / u 3) (D (u 2) / u 2) hm hm0 (hb 0) (hb 1)
      (hb 3) (hb 2) h_sqrt_le_hyp_54 (by linear_combination hl) rfl (combinatorics_graph_eq_lem_3874 w _ _ _ _)
    have val_fld_3750 := combinatorics_graph_le_lem_1224 w _ _ _ (u 1) (u 0) (u 2) (u 3)
      (D (u 1) / u 1) (D (u 0) / u 0) (D (u 2) / u 2) (D (u 3) / u 3) h_le_hyp_7130 hm0 (hb 1) (hb 0)
      (hb 2) (hb 3) (by linear_combination h4) (by linear_combination hl)
      (combinatorics_graph_eq_lem_3874 w _ _ _ _) rfl
    have h_eq_hyp_6484 := combinatorics_graph_le_lem_1224 w _ _ _ (u 1) (u 0) (u 3) (u 2)
      (D (u 1) / u 1) (D (u 0) / u 0) (D (u 3) / u 3) (D (u 2) / u 2) h_le_hyp_7130 hm0 (hb 1) (hb 0)
      (hb 3) (hb 2) (by linear_combination h4) (by linear_combination hl)
      (combinatorics_graph_eq_lem_3874 w _ _ _ _) (combinatorics_graph_eq_lem_3874 w _ _ _ _)
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    all_goals first
      | (simp only [sub_self]; simp)
      | exact le_max_left _ _
      | exact le_max_right _ _
      | exact (combinatorics_graph_eq_lem_3874 w _ _ _ _).le.trans (le_max_left _ _)
      | exact (combinatorics_graph_eq_lem_3874 w _ _ _ _).le.trans (le_max_right _ _)
      | exact h_eq_hyp_4746 | exact h_eq_hyp_4848 | exact val_fld_3750 | exact h_eq_hyp_6484
      | exact (combinatorics_graph_eq_lem_3874 w _ _ _ _).le.trans h_eq_hyp_4746
      | exact (combinatorics_graph_eq_lem_3874 w _ _ _ _).le.trans h_eq_hyp_4848
      | exact (combinatorics_graph_eq_lem_3874 w _ _ _ _).le.trans val_fld_3750
      | exact (combinatorics_graph_eq_lem_3874 w _ _ _ _).le.trans h_eq_hyp_6484
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
  refine Finset.sup_le fun c _ => ?_
  have log_height_le_lem_26 : ∀ x y : Γ, x ≤ y → x / norm_le_lem w u ^ 2 ≤ y / norm_le_lem w u ^ 2 := fun x y h => by
    rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl
  rw [hpp, hpp, hpp]
  rcases le_max_iff.mp (key c.1 c.2) with h | h
  · exact le_max_of_le_left (log_height_le_lem_26 _ _ h)
  · exact le_max_of_le_right (log_height_le_lem_26 _ _ h)

theorem combinatorics_graph_lt_lem_90 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : matrixLinearDef_900 x < matrixLinearDef_900 y) : x < y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl h

theorem combinatorics_graph_lt_lem_488 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : IsPolynomialRingsIffPred48 x = 0) (hy0 : IsPolynomialRingsIffPred48 y = 0)
    (h : x < y) : matrixLinearDef_900 x < matrixLinearDef_900 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hx0 hy0
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact h
  · rw [hx0, hy0] at h; exact absurd h (lt_irrefl _)

theorem artin_galois_prop_lem_624 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (polynomial_rings_eq_lem_1442 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0)
    (hq : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (h_step_hyp_21172 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (h_diff_hyp_86 : polynomial_rings_eq_lem_2 D (S.w d) u < tensor_liouville_eq_lem D (S.w d) u) (h_tot_deg_le_hyp_6 : ¬ MatrixLinearExpansionNs D (S.w d) u) (h0 : S.polynomial_rings_lt_lem_158 (u 0) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (hd : S.w d (u 0) ≠ norm_le_lem (S.w d) u) :
    matrixLinearDef_900 (combinatoricsGraphDef_342 D (S.w d) (S.δ d) u) = matrixLinearDef_900 (combinatoricsGraphDef_342 D S.polynomial_rings_lt_lem_158 S.δ0 u) := by
  exfalso
  apply h_tot_deg_le_hyp_6
  have coeff_ne_zero_of_val_lem : ∀ (v : Valuation F Γ) {g : F}, g ≠ 0 → v g ≠ 0 :=
    fun v g hg => (Valuation.ne_zero_iff v).mpr hg
  have polynomial_rings_eq_lem_496 := combinatorics_graph_lt_lem_800 D S.polynomial_rings_lt_lem_158 u hu h_step_hyp_21172
  have supp_coeff_le_of_mvpoly_poly_lem_80 := combinatorics_graph_lt_lem_800 D (S.w d) u hu h_diff_hyp_86
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have h1 : S.polynomial_rings_lt_lem_158 (u 1) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    have hlt : S.polynomial_rings_lt_lem_158 (u 0 + u 1) < S.polynomial_rings_lt_lem_158 (-u 0) := by rw [Valuation.map_neg, h0]; exact polynomial_rings_eq_lem_496
    have := Valuation.map_add_eq_of_lt_right S.polynomial_rings_lt_lem_158 hlt
    rw [show u 0 + u 1 + -u 0 = u 1 by ring, Valuation.map_neg] at this
    rw [this, h0]
  have core_arithmetic_exists_lem_828 : S.w d (u 0) < norm_le_lem (S.w d) u := lt_of_le_of_ne (combinatorics_graph_le_lem_2840 _ u 0) hd
  have core_arithmetic_eq_lem_3242 : S.w d (u 1) < norm_le_lem (S.w d) u := by
    refine lt_of_le_of_ne (combinatorics_graph_le_lem_2840 _ u 1) fun h_step_hyp_30480 => ?_
    have := Valuation.map_add_eq_of_lt_right (S.w d) (core_arithmetic_exists_lem_828.trans_eq h_step_hyp_30480.symm)
    exact absurd (this.trans h_step_hyp_30480) (ne_of_lt supp_coeff_le_of_mvpoly_poly_lem_80)
  have h23 : S.w d (u 2 + u 3) < norm_le_lem (S.w d) u := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination h4, Valuation.map_neg]; exact supp_coeff_le_of_mvpoly_poly_lem_80
  have h3 : S.w d (u 3) = norm_le_lem (S.w d) u := by
    by_contra h3
    have h_eq_hyp_9622 : S.w d (u 3) < norm_le_lem (S.w d) u := lt_of_le_of_ne (combinatorics_graph_le_lem_2840 _ u 3) h3
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (u i))
    change norm_le_lem (S.w d) u = S.w d (u k) at hk
    fin_cases k
    · exact absurd hk (ne_of_gt core_arithmetic_exists_lem_828)
    · exact absurd hk (ne_of_gt core_arithmetic_eq_lem_3242)
    · have := Valuation.map_add_eq_of_lt_left (S.w d) (h_eq_hyp_9622.trans_eq hk)
      exact absurd (this.trans hk.symm) (ne_of_lt h23)
    · exact absurd hk (ne_of_gt h_eq_hyp_9622)
  refine ⟨h_diff_hyp_86, ?_, h3 ▸ supp_coeff_le_of_mvpoly_poly_lem_80⟩
  apply combinatorics_graph_lt_lem_90 (coeff_ne_zero_of_val_lem _ (hu.off 0 1 (by decide))) (coeff_ne_zero_of_val_lem _ (hu.ne 1))
  rw [S.size, S.size]
  apply combinatorics_graph_lt_lem_488 (coeff_ne_zero_of_val_lem _ (hu.off 0 1 (by decide))) (coeff_ne_zero_of_val_lem _ (hu.ne 1)) (S.prop_fld_810 _) (S.prop_fld_810 _)
  rw [h1]
  exact polynomial_rings_eq_lem_496

theorem combinatorics_graph_eq_lem_3668 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    matrixLinearDef_900 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [matrixLinearDef_900]

theorem combinatorics_graph_eq_lem_1936 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    IsPolynomialRingsIffPred48 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [IsPolynomialRingsIffPred48]

def combinatoricsGraphDef_314 : Γ →*₀ ℝ where
  toFun γ := if γ = 0 then 0 else Real.exp (matrixLinearDef_900 γ)
  map_zero' := by simp
  map_one' := by
    have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [one_ne_zero, ↓reduceIte, h1, combinatorics_graph_eq_lem_3668]
    simp
  map_mul' a b := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
    rw [← WithZero.coe_mul]
    simp only [WithZero.coe_ne_zero, ↓reduceIte, combinatorics_graph_eq_lem_3668, toAdd_mul, ofLex_add,
      Prod.fst_add, Real.exp_add]

theorem exp_iff_lem {a : Γ} (ha : a ≠ 0) : combinatoricsGraphDef_314 a = Real.exp (matrixLinearDef_900 a) := by
  simp [combinatoricsGraphDef_314, ha]

theorem exp_iff_lem_8 {a : Γ} : combinatoricsGraphDef_314 a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    rw [exp_iff_lem ha] at h
    exact (Real.exp_pos _).ne' h
  · rintro rfl
    simp

theorem exp_mono_abs_le_lem (a : Γ) : 0 ≤ combinatoricsGraphDef_314 a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [exp_iff_lem ha]
    exact (Real.exp_pos _).le

theorem mono_abs_ne_zero_lem_6 : Monotone combinatoricsGraphDef_314 := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using exp_mono_abs_le_lem b
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm hab zero_le)
  rw [exp_iff_lem ha, exp_iff_lem hb]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [combinatorics_graph_eq_lem_3668, combinatorics_graph_eq_lem_3668]
  apply Real.exp_le_exp.mpr
  have h2 : Multiplicative.toAdd x ≤ Multiplicative.toAdd y :=
    Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hab)
  exact (Prod.Lex.le_iff'.mp h2).1

theorem combinatorics_graph_eq_lem_4572 {a b : Γ} (h : matrixLinearDef_900 a = matrixLinearDef_900 b) (hz : a = 0 ↔ b = 0) :
    combinatoricsGraphDef_314 a = combinatoricsGraphDef_314 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [hz.mp rfl]
  · rw [exp_iff_lem ha, exp_iff_lem (fun hb => ha (hz.mpr hb)), h]

theorem abs_eq_zero_lem_424 {a b : Γ} (h : combinatoricsGraphDef_314 a = combinatoricsGraphDef_314 b) : matrixLinearDef_900 a = matrixLinearDef_900 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : b = 0 := exp_iff_lem_8.mp (by rw [← h]; simp)
    rw [hb]
  have hb : b ≠ 0 := fun hb => ha (exp_iff_lem_8.mp (by rw [h, hb]; simp))
  rw [exp_iff_lem ha, exp_iff_lem hb] at h
  exact Real.exp_injective h

theorem combinatorics_graph_eq_lem_2734 {a b : Γ} (ha : IsPolynomialRingsIffPred48 a = 0) (hb : IsPolynomialRingsIffPred48 b = 0)
    (h : combinatoricsGraphDef_314 a = combinatoricsGraphDef_314 b) : a = b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · exact (exp_iff_lem_8.mp (by rw [← h]; simp)).symm
  have polynomial_rings_eq_lem_496 : b ≠ 0 := fun hb => ha0 (exp_iff_lem_8.mp (by rw [h, hb]; simp))
  have hl := abs_eq_zero_lem_424 h
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp polynomial_rings_eq_lem_496
  rw [combinatorics_graph_eq_lem_3668, combinatorics_graph_eq_lem_3668] at hl
  rw [combinatorics_graph_eq_lem_1936] at ha hb
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)

theorem combinatorics_graph_eq_lem_4914 (a b : Γ) :
    combinatoricsGraphDef_314 (max a b) = max (combinatoricsGraphDef_314 a) (combinatoricsGraphDef_314 b) :=
  mono_abs_ne_zero_lem_6.map_max

theorem combinatorics_graph_eq_lem_1522 (a b : Γ) :
    combinatoricsGraphDef_314 (min a b) = min (combinatoricsGraphDef_314 a) (combinatoricsGraphDef_314 b) :=
  mono_abs_ne_zero_lem_6.map_min

theorem combinatorics_graph_eq_lem_2960 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (max (max (f 0) (f 1)) (f 2)) (f 3) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · simp only [max_le_iff]
    exact ⟨⟨⟨Finset.le_sup (f := f) (Finset.mem_univ 0),
      Finset.le_sup (f := f) (Finset.mem_univ 1)⟩,
      Finset.le_sup (f := f) (Finset.mem_univ 2)⟩, Finset.le_sup (f := f) (Finset.mem_univ 3)⟩

def combinatoricsGraphDef_340 {F : Type} [Field F] (w : Valuation F Γ) (x : F) : ℝ := combinatoricsGraphDef_314 (w x)

theorem combinatorics_graph_eq_lem_2264 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    combinatoricsGraphDef_340 w (x * y) = combinatoricsGraphDef_340 w x * combinatoricsGraphDef_340 w y := by
  simp [combinatoricsGraphDef_340]

theorem combinatorics_graph_eq_lem_6002 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    combinatoricsGraphDef_340 w (x / y) = combinatoricsGraphDef_340 w x / combinatoricsGraphDef_340 w y := by
  simp [combinatoricsGraphDef_340, map_div₀]

theorem combinatorics_graph_eq_lem_3310 {F : Type} [Field F] (w : Valuation F Γ) (x : F) :
    combinatoricsGraphDef_340 w x⁻¹ = (combinatoricsGraphDef_340 w x)⁻¹ := by
  simp [combinatoricsGraphDef_340, map_inv₀]

theorem combinatorics_graph_eq_lem_4452 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (n : ℕ) :
    combinatoricsGraphDef_340 w (x ^ n) = combinatoricsGraphDef_340 w x ^ n := by
  simp [combinatoricsGraphDef_340]

theorem combinatorics_graph_eq_lem_5052 {F : Type} [Field F] (w : Valuation F Γ) (x : F) :
    combinatoricsGraphDef_340 w (-x) = combinatoricsGraphDef_340 w x := by
  simp [combinatoricsGraphDef_340]

theorem combinatorics_graph_le_lem_900 {F : Type} [Field F] (w : Valuation F Γ) : combinatoricsGraphDef_340 w 1 = 1 := by
  simp [combinatoricsGraphDef_340]

theorem combinatorics_graph_le_lem_2596 {F : Type} [Field F] (w : Valuation F Γ) (x : F) :
    0 ≤ combinatoricsGraphDef_340 w x := exp_mono_abs_le_lem _

theorem combinatorics_graph_lt_lem_626 {F : Type} [Field F] (w : Valuation F Γ) {x : F} (hx : x ≠ 0) :
    0 < combinatoricsGraphDef_340 w x := by
  refine lt_of_le_of_ne (combinatorics_graph_le_lem_2596 w x) (fun h => hx ?_)
  exact (Valuation.zero_iff w).mp (exp_iff_lem_8.mp h.symm)

theorem combinatorics_graph_le_lem_1068 {F : Type} [Field F] (w : Valuation F Γ) {x : F} {c : Γ} (h : w x ≤ c) :
    combinatoricsGraphDef_340 w x ≤ combinatoricsGraphDef_314 c := mono_abs_ne_zero_lem_6 h

theorem combinatorics_graph_le_lem_630 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    combinatoricsGraphDef_340 w (x + y) ≤ max (combinatoricsGraphDef_340 w x) (combinatoricsGraphDef_340 w y) := by
  unfold combinatoricsGraphDef_340
  rw [← combinatorics_graph_eq_lem_4914]
  exact mono_abs_ne_zero_lem_6 (w.map_add x y)

theorem combinatorics_graph_le_lem_1324 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    combinatoricsGraphDef_340 w (x - y) ≤ max (combinatoricsGraphDef_340 w x) (combinatoricsGraphDef_340 w y) := by
  rw [sub_eq_add_neg, ← combinatorics_graph_eq_lem_5052 w y]
  exact combinatorics_graph_le_lem_630 w x (-y)

theorem combinatorics_graph_le_lem_3138 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    combinatoricsGraphDef_340 w x ≤ max (combinatoricsGraphDef_340 w (x - y)) (combinatoricsGraphDef_340 w y) := by
  have := combinatorics_graph_le_lem_630 w (x - y) y
  rwa [sub_add_cancel] at this

theorem combinatorics_graph_le_lem_772 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : ConvexMeasureNs14 2 w δ) (g h : F) :
    combinatoricsGraphDef_340 w (δ (g + h) - δ g - δ h) ≤
      combinatoricsGraphDef_340 w 2 * max (combinatoricsGraphDef_340 w g) (combinatoricsGraphDef_340 w h) := by
  have := mono_abs_ne_zero_lem_6 (hδ.add g h)
  simpa [combinatoricsGraphDef_340, combinatorics_graph_eq_lem_4914] using this

theorem combinatorics_graph_le_lem_2878 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : ConvexMeasureNs14 2 w δ) (g h : F) :
    combinatoricsGraphDef_340 w (δ (g * h) - g * δ h - h * δ g) ≤
      combinatoricsGraphDef_340 w 2 * (combinatoricsGraphDef_340 w g * combinatoricsGraphDef_340 w h) := by
  have := mono_abs_ne_zero_lem_6 (hδ.mul g h)
  simpa [combinatoricsGraphDef_340] using this

theorem combinatorics_graph_eq_zero_lem_326 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : ConvexMeasureNs14 2 w δ) : δ 0 = 0 := by
  have := hδ.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
  exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)

theorem combinatorics_graph_le_lem_1554 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : ConvexMeasureNs14 2 w δ) : combinatoricsGraphDef_340 w (δ 1) ≤ combinatoricsGraphDef_340 w 2 := by
  have := combinatorics_graph_le_lem_2878 hδ 1 1
  simp only [combinatorics_graph_le_lem_900, one_mul, mul_one] at this
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, combinatorics_graph_eq_lem_5052] at this

theorem combinatorics_graph_le_lem_744 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : ConvexMeasureNs14 2 w δ) : combinatoricsGraphDef_340 w (δ (-1)) ≤ combinatoricsGraphDef_340 w 2 := by
  have h1 := combinatorics_graph_le_lem_772 hδ 1 (-1)
  rw [add_neg_cancel, combinatorics_graph_eq_zero_lem_326 hδ, combinatorics_graph_eq_lem_5052, combinatorics_graph_le_lem_900, max_self, mul_one] at h1
  have h2 := combinatorics_graph_le_lem_3138 w (δ (-1)) (-(0 - δ 1 - δ (-1)))
  rw [show δ (-1) - -(0 - δ 1 - δ (-1)) = -δ 1 by ring, combinatorics_graph_eq_lem_5052, combinatorics_graph_eq_lem_5052] at h2
  exact h2.trans (max_le (combinatorics_graph_le_lem_1554 hδ) h1)

theorem combinatorics_graph_le_lem_1694 {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0) {x : F} {c : ℝ}
    (h : combinatoricsGraphDef_340 w x ≤ combinatoricsGraphDef_340 w 2 * c) : combinatoricsGraphDef_340 w (x / 2) ≤ c := by
  rw [combinatorics_graph_eq_lem_6002, div_le_iff₀ (combinatorics_graph_lt_lem_626 w h2)]
  linarith

theorem combinatorics_graph_le_lem_2500 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {g h h' : F}
    (hg : g ≠ 0) (hh : h ≠ 0) (hh' : h' ≠ 0) :
    combinatoricsGraphDef_340 w (combinatoricsGraphDef_306 D δ g (h * h') - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g h') ≤ combinatoricsGraphDef_340 w (artinGaloisDef_26 D g) := by
  have e : combinatoricsGraphDef_306 D δ g (h * h') - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g h' =
      (-(δ (h * h') - h * δ h' - h' * δ h) * (D g / g) / (h * h')) / 2 := by
    unfold combinatoricsGraphDef_306 symbol
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e]
  apply combinatorics_graph_le_lem_1694 w h2
  rw [combinatorics_graph_eq_lem_6002, combinatorics_graph_eq_lem_2264, combinatorics_graph_eq_lem_5052, combinatorics_graph_eq_lem_2264,
    div_le_iff₀ (mul_pos (combinatorics_graph_lt_lem_626 w hh) (combinatorics_graph_lt_lem_626 w hh'))]
  have := combinatorics_graph_le_lem_2878 hδ h h'
  have hn := combinatorics_graph_le_lem_2596 w (artinGaloisDef_26 D g)
  unfold artinGaloisDef_26 at hn ⊢
  nlinarith [combinatorics_graph_le_lem_2596 w (D g / g)]

theorem combinatorics_graph_le_lem_2760 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {g : F} (hg : g ≠ 0) :
    combinatoricsGraphDef_340 w (combinatoricsGraphDef_306 D δ g (-1)) ≤ combinatoricsGraphDef_340 w (artinGaloisDef_26 D g) := by
  have e : combinatoricsGraphDef_306 D δ g (-1) = δ (-1) * (D g / g) / 2 := by
    unfold combinatoricsGraphDef_306 symbol
    rw [map_neg, D.map_one_eq_zero]
    field_simp
    ring
  rw [e]
  apply combinatorics_graph_le_lem_1694 w h2
  rw [combinatorics_graph_eq_lem_2264]
  unfold artinGaloisDef_26
  exact mul_le_mul_of_nonneg_right (combinatorics_graph_le_lem_744 hδ) (combinatorics_graph_le_lem_2596 _ _)

theorem combinatorics_graph_le_lem_2220 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    combinatoricsGraphDef_340 w (combinatoricsGraphDef_306 D δ g (-h) - combinatoricsGraphDef_306 D δ g h) ≤ combinatoricsGraphDef_340 w (artinGaloisDef_26 D g) := by
  have h1 := combinatorics_graph_le_lem_2500 D hδ h2 hg (neg_ne_zero.mpr one_ne_zero) hh
  rw [neg_one_mul] at h1
  have h3 := combinatorics_graph_le_lem_630 w (combinatoricsGraphDef_306 D δ g (-h) - combinatoricsGraphDef_306 D δ g (-1) - combinatoricsGraphDef_306 D δ g h) (combinatoricsGraphDef_306 D δ g (-1))
  rw [show combinatoricsGraphDef_306 D δ g (-h) - combinatoricsGraphDef_306 D δ g (-1) - combinatoricsGraphDef_306 D δ g h + combinatoricsGraphDef_306 D δ g (-1) =
    combinatoricsGraphDef_306 D δ g (-h) - combinatoricsGraphDef_306 D δ g h by ring] at h3
  exact h3.trans (max_le h1 (combinatorics_graph_le_lem_2760 D hδ h2 hg))

theorem combinatorics_graph_eq_zero_lem_218 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) : combinatoricsGraphDef_306 D δ g g = 0 := by
  unfold combinatoricsGraphDef_306 symbol
  simp

theorem combinatorics_graph_le_lem_2964 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    combinatoricsGraphDef_340 w (combinatoricsGraphDef_306 D δ g⁻¹ h + combinatoricsGraphDef_306 D δ g h) ≤ combinatoricsGraphDef_340 w (artinGaloisDef_26 D h) := by
  have e : combinatoricsGraphDef_306 D δ g⁻¹ h + combinatoricsGraphDef_306 D δ g h =
      (δ 1 - (δ (g * g⁻¹) - g * δ g⁻¹ - g⁻¹ * δ g)) * (D h / h) / 2 := by
    rw [mul_inv_cancel₀ hg]
    unfold combinatoricsGraphDef_306 symbol
    rw [D.leibniz_inv, smul_eq_mul]
    field_simp
    ring
  rw [e]
  apply combinatorics_graph_le_lem_1694 w h2
  rw [combinatorics_graph_eq_lem_2264]
  unfold artinGaloisDef_26
  apply mul_le_mul_of_nonneg_right _ (combinatorics_graph_le_lem_2596 _ _)
  have hm := combinatorics_graph_le_lem_2878 hδ g g⁻¹
  have hgg : combinatoricsGraphDef_340 w g * combinatoricsGraphDef_340 w g⁻¹ = 1 := by
    rw [← combinatorics_graph_eq_lem_2264, mul_inv_cancel₀ hg, combinatorics_graph_le_lem_900]
  rw [hgg, mul_one] at hm
  exact (combinatorics_graph_le_lem_1324 w _ _).trans (max_le (combinatorics_graph_le_lem_1554 hδ) hm)

theorem combinatorics_graph_le_lem_116 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) (h_step_hyp_26740 : 1 + h ≠ 0) :
    combinatoricsGraphDef_340 w ((1 + h) * combinatoricsGraphDef_306 D δ g (1 + h) - h * combinatoricsGraphDef_306 D δ g h) ≤
      max 1 (combinatoricsGraphDef_340 w h) * combinatoricsGraphDef_340 w (artinGaloisDef_26 D g) := by
  have e : (1 + h) * combinatoricsGraphDef_306 D δ g (1 + h) - h * combinatoricsGraphDef_306 D δ g h =
      -((δ (1 + h) - δ 1 - δ h) + δ 1) * (D g / g) / 2 := by
    unfold combinatoricsGraphDef_306 symbol
    rw [map_add, D.map_one_eq_zero, zero_add]
    field_simp
    ring
  rw [e]
  apply combinatorics_graph_le_lem_1694 w h2
  rw [combinatorics_graph_eq_lem_2264, combinatorics_graph_eq_lem_5052]
  unfold artinGaloisDef_26
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (combinatorics_graph_le_lem_2596 _ _)
  have ha := combinatorics_graph_le_lem_772 hδ 1 h
  rw [combinatorics_graph_le_lem_900] at ha
  have h1 := combinatorics_graph_le_lem_1554 hδ
  have h2p := combinatorics_graph_le_lem_2596 w 2
  refine (combinatorics_graph_le_lem_630 w _ _).trans (max_le ha ?_)
  nlinarith [le_max_left 1 (combinatoricsGraphDef_340 w h)]

theorem combinatorics_graph_eq_lem_5308 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x : F) :
    combinatoricsGraphDef_340 w (artinGaloisDef_26 D x) = combinatoricsGraphDef_340 w (D x) / combinatoricsGraphDef_340 w x := by
  unfold artinGaloisDef_26
  rw [combinatorics_graph_eq_lem_6002]

theorem combinatorics_graph_eq_lem_940 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := by
  unfold artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_eq_lem_4434 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {x : F} (hx : x ≠ 0) :
    combinatoricsGraphDef_340 w (artinGaloisDef_26 D x⁻¹) = combinatoricsGraphDef_340 w (artinGaloisDef_26 D x) := by
  have e : artinGaloisDef_26 D x⁻¹ = -artinGaloisDef_26 D x := by
    unfold artinGaloisDef_26
    rw [D.leibniz_inv, smul_eq_mul]
    field_simp
  rw [e, combinatorics_graph_eq_lem_5052]

theorem combinatorics_graph_le_lem_2912 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    combinatoricsGraphDef_340 w (artinGaloisDef_26 D (x * y)) ≤ max (combinatoricsGraphDef_340 w (artinGaloisDef_26 D x)) (combinatoricsGraphDef_340 w (artinGaloisDef_26 D y)) := by
  have e : artinGaloisDef_26 D (x * y) = artinGaloisDef_26 D x + artinGaloisDef_26 D y := by
    unfold artinGaloisDef_26
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e]
  exact combinatorics_graph_le_lem_630 w _ _

theorem combinatorics_graph_eq_lem_1510 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {c : F} (h : combinatoricsGraphDef_340 w (1 + c) = combinatoricsGraphDef_340 w c) :
    combinatoricsGraphDef_340 w (artinGaloisDef_26 D (1 + c)) = combinatoricsGraphDef_340 w (artinGaloisDef_26 D c) := by
  rw [combinatorics_graph_eq_lem_5308, combinatorics_graph_eq_lem_5308, h, map_add, D.map_one_eq_zero, zero_add]

theorem combinatorics_graph_prop_lem_752 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ δ' : F → F} (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {U h : F}
    (hU : U ≠ 0) (hh : h ≠ 0) (hk : 1 + h ≠ 0)
    (val_fld_5822 : combinatoricsGraphDef_340 w (combinatoricsGraphDef_306 D δ' U (-(1 + h)) - combinatoricsGraphDef_306 D δ U (-(1 + h))) ≤
      max (combinatoricsGraphDef_340 w (artinGaloisDef_26 D U)) (combinatoricsGraphDef_340 w (artinGaloisDef_26 D (-(1 + h)))))
    (h_mvpoly_poly_hyp_12 : combinatoricsGraphDef_340 w h = 1) (hrk : combinatoricsGraphDef_340 w (1 + h) = 1) :
    combinatoricsGraphDef_340 w (-(1 + h) * combinatoricsGraphDef_306 D δ' U (-(1 + h)) + h * combinatoricsGraphDef_306 D δ U h) ≤
      max (combinatoricsGraphDef_340 w (artinGaloisDef_26 D U)) (combinatoricsGraphDef_340 w (artinGaloisDef_26 D h)) := by
  have h_step_hyp_35784 : combinatoricsGraphDef_340 w (artinGaloisDef_26 D (-(1 + h))) = combinatoricsGraphDef_340 w (artinGaloisDef_26 D h) := by
    rw [combinatorics_graph_eq_lem_940, combinatorics_graph_eq_lem_1510 D w (hrk.trans h_mvpoly_poly_hyp_12.symm)]
  rw [h_step_hyp_35784] at val_fld_5822
  have e : -(1 + h) * combinatoricsGraphDef_306 D δ' U (-(1 + h)) + h * combinatoricsGraphDef_306 D δ U h =
      -(1 + h) * (combinatoricsGraphDef_306 D δ' U (-(1 + h)) - combinatoricsGraphDef_306 D δ U (-(1 + h))) +
      (-(1 + h) * (combinatoricsGraphDef_306 D δ U (-(1 + h)) - combinatoricsGraphDef_306 D δ U (1 + h))) +
      -((1 + h) * combinatoricsGraphDef_306 D δ U (1 + h) - h * combinatoricsGraphDef_306 D δ U h) := by ring
  rw [e]
  have t2 := combinatorics_graph_le_lem_2220 D hδ h2 hU hk
  have matrix_linear_le_lem_2088 := combinatorics_graph_le_lem_116 D hδ h2 hU hh hk
  rw [h_mvpoly_poly_hyp_12, max_self, one_mul] at matrix_linear_le_lem_2088
  refine (combinatorics_graph_le_lem_630 w _ _).trans (max_le ((combinatorics_graph_le_lem_630 w _ _).trans (max_le ?_ ?_)) ?_)
  · rw [combinatorics_graph_eq_lem_2264, combinatorics_graph_eq_lem_5052, hrk, one_mul]
    exact val_fld_5822
  · rw [combinatorics_graph_eq_lem_2264, combinatorics_graph_eq_lem_5052, hrk, one_mul]
    exact t2.trans (le_max_left _ _)
  · rw [combinatorics_graph_eq_lem_5052]
    exact matrix_linear_le_lem_2088.trans (le_max_left _ _)

theorem combinatorics_graph_prop_lem_26 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ δ' : F → F} (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {U b : F}
    (hU : U ≠ 0) (hb : b ≠ 0) (hA : 1 + -(b * U⁻¹) ≠ 0)
    (val_fld_5822 : combinatoricsGraphDef_340 w (combinatoricsGraphDef_306 D δ' U b - combinatoricsGraphDef_306 D δ U b) ≤
      max (combinatoricsGraphDef_340 w (artinGaloisDef_26 D U)) (combinatoricsGraphDef_340 w (artinGaloisDef_26 D b)))
    (core_arithmetic_eq_lem_22782 : combinatoricsGraphDef_340 w b = combinatoricsGraphDef_340 w U) (h_le_hyp_3174 : combinatoricsGraphDef_340 w (1 + -(b * U⁻¹)) ≤ 1) :
    combinatoricsGraphDef_340 w (b * combinatoricsGraphDef_306 D δ' U b - U * (1 + -(b * U⁻¹)) * combinatoricsGraphDef_306 D δ U⁻¹ (-(1 + -(b * U⁻¹)))) ≤
      combinatoricsGraphDef_340 w U * max (combinatoricsGraphDef_340 w (artinGaloisDef_26 D U)) (combinatoricsGraphDef_340 w (artinGaloisDef_26 D b)) := by
  set V := U⁻¹ with hV
  set m := -(b * V) with hm
  set A := 1 + m with h_step_hyp_60346
  have hV0 : V ≠ 0 := inv_ne_zero hU
  have h_step_hyp_40382 : b * V ≠ 0 := mul_ne_zero hb hV0
  have hm0 : m ≠ 0 := neg_ne_zero.mpr h_step_hyp_40382
  have h_poly_hyp_18 := combinatorics_graph_lt_lem_626 w hU
  have hrm : combinatoricsGraphDef_340 w m = 1 := by
    rw [hm, combinatorics_graph_eq_lem_5052, combinatorics_graph_eq_lem_2264, hV, combinatorics_graph_eq_lem_3310, core_arithmetic_eq_lem_22782]
    field_simp
  have h_step_hyp_39460 : combinatoricsGraphDef_340 w (artinGaloisDef_26 D V) = combinatoricsGraphDef_340 w (artinGaloisDef_26 D U) := combinatorics_graph_eq_lem_4434 D w hU
  have e : b * combinatoricsGraphDef_306 D δ' U b - U * A * combinatoricsGraphDef_306 D δ V (-A) =
      b * (combinatoricsGraphDef_306 D δ' U b - combinatoricsGraphDef_306 D δ U b) + b * (combinatoricsGraphDef_306 D δ V b + combinatoricsGraphDef_306 D δ U b) +
      b * ((combinatoricsGraphDef_306 D δ V (-(b * V)) - combinatoricsGraphDef_306 D δ V (b * V)) +
        (combinatoricsGraphDef_306 D δ V (b * V) - combinatoricsGraphDef_306 D δ V b - combinatoricsGraphDef_306 D δ V V) + combinatoricsGraphDef_306 D δ V V) -
      U * (A * combinatoricsGraphDef_306 D δ V A - m * combinatoricsGraphDef_306 D δ V m) + U * A * (-(combinatoricsGraphDef_306 D δ V (-A) - combinatoricsGraphDef_306 D δ V A)) := by
    have h_step_hyp_16730 : U * m = -b := by rw [hm, hV]; field_simp
    rw [h_step_hyp_60346, ← hm]
    linear_combination (-(combinatoricsGraphDef_306 D δ V m)) * h_step_hyp_16730
  rw [e]
  have matrix_linear_lt_lem_352 := combinatorics_graph_le_lem_2964 D hδ h2 hU hb
  have h_eq_hyp_9466 := combinatorics_graph_le_lem_2220 D hδ h2 hV0 h_step_hyp_40382
  have h_eq_hyp_396 := combinatorics_graph_le_lem_2500 D hδ h2 hV0 hb hV0
  have matrix_linear_prop_lem_1706 := combinatorics_graph_le_lem_116 D hδ h2 hV0 hm0 hA
  have matrix_linear_eq_lem_1684 := combinatorics_graph_le_lem_2220 D hδ h2 hV0 hA
  rw [hrm, max_self, one_mul] at matrix_linear_prop_lem_1706
  rw [combinatorics_graph_eq_zero_lem_218] at h_eq_hyp_396 ⊢
  rw [h_step_hyp_39460] at h_eq_hyp_9466 h_eq_hyp_396 matrix_linear_prop_lem_1706 matrix_linear_eq_lem_1684
  set M := max (combinatoricsGraphDef_340 w (artinGaloisDef_26 D U)) (combinatoricsGraphDef_340 w (artinGaloisDef_26 D b))
  have hM1 : combinatoricsGraphDef_340 w (artinGaloisDef_26 D U) ≤ M := le_max_left _ _
  have hM2 : combinatoricsGraphDef_340 w (artinGaloisDef_26 D b) ≤ M := le_max_right _ _
  have h_le_hyp_8008 : 0 ≤ M := (combinatorics_graph_le_lem_2596 _ _).trans hM1
  have witt_subspace_le_lem_560 : combinatoricsGraphDef_340 w ((combinatoricsGraphDef_306 D δ V (-(b * V)) - combinatoricsGraphDef_306 D δ V (b * V)) +
      (combinatoricsGraphDef_306 D δ V (b * V) - combinatoricsGraphDef_306 D δ V b - 0) + 0) ≤ M := by
    rw [add_zero]
    refine (combinatorics_graph_le_lem_630 w _ _).trans (max_le (h_eq_hyp_9466.trans hM1) ?_)
    rw [sub_zero]
    simpa using h_eq_hyp_396.trans hM1
  refine (combinatorics_graph_le_lem_630 w _ _).trans (max_le ((combinatorics_graph_le_lem_1324 w _ _).trans (max_le
    ((combinatorics_graph_le_lem_630 w _ _).trans (max_le ((combinatorics_graph_le_lem_630 w _ _).trans
      (max_le ?_ ?_)) ?_)) ?_)) ?_)
  · rw [combinatorics_graph_eq_lem_2264, core_arithmetic_eq_lem_22782]
    exact mul_le_mul_of_nonneg_left val_fld_5822 h_poly_hyp_18.le
  · rw [combinatorics_graph_eq_lem_2264, core_arithmetic_eq_lem_22782]
    exact mul_le_mul_of_nonneg_left (matrix_linear_lt_lem_352.trans hM2) h_poly_hyp_18.le
  · rw [combinatorics_graph_eq_lem_2264, core_arithmetic_eq_lem_22782]
    exact mul_le_mul_of_nonneg_left witt_subspace_le_lem_560 h_poly_hyp_18.le
  · rw [combinatorics_graph_eq_lem_2264]
    exact mul_le_mul_of_nonneg_left (matrix_linear_prop_lem_1706.trans hM1) h_poly_hyp_18.le
  · rw [combinatorics_graph_eq_lem_2264, combinatorics_graph_eq_lem_2264, combinatorics_graph_eq_lem_5052]
    calc combinatoricsGraphDef_340 w U * combinatoricsGraphDef_340 w A * combinatoricsGraphDef_340 w (combinatoricsGraphDef_306 D δ V (-A) - combinatoricsGraphDef_306 D δ V A)
        ≤ combinatoricsGraphDef_340 w U * 1 * M := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h_le_hyp_3174 h_poly_hyp_18.le) (matrix_linear_eq_lem_1684.trans hM1)
            (combinatorics_graph_le_lem_2596 _ _) (by positivity)
      _ = combinatoricsGraphDef_340 w U * M := by ring

theorem combinatorics_graph_le_lem_1780 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    combinatoricsGraphDef_340 w x ≤ max (combinatoricsGraphDef_340 w (x + y)) (combinatoricsGraphDef_340 w y) := by
  have := combinatorics_graph_le_lem_1324 w (x + y) y
  rwa [add_sub_cancel_right] at this

theorem combinatorics_graph_eq_lem_3222 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    combinatoricsGraphDef_314 (norm_le_lem w v) = max (max (max (combinatoricsGraphDef_340 w (v 0)) (combinatoricsGraphDef_340 w (v 1)))
      (combinatoricsGraphDef_340 w (v 2))) (combinatoricsGraphDef_340 w (v 3)) := by
  unfold norm_le_lem
  rw [combinatorics_graph_eq_lem_2960]
  simp only [combinatorics_graph_eq_lem_4914, combinatoricsGraphDef_340]

theorem combinatorics_graph_eq_lem_4326 {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f g : ι → Γ)
    (h : ∀ i, combinatoricsGraphDef_314 (f i) = combinatoricsGraphDef_314 (g i)) :
    combinatoricsGraphDef_314 (s.sup f) = combinatoricsGraphDef_314 (s.sup g) := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup s hs f
  obtain ⟨j, hj, h_ne_zero_hyp_298⟩ := Finset.exists_mem_eq_sup s hs g
  apply le_antisymm
  · rw [hfi, h i]
    exact mono_abs_ne_zero_lem_6 (Finset.le_sup hi)
  · rw [h_ne_zero_hyp_298, ← h j]
    exact mono_abs_ne_zero_lem_6 (Finset.le_sup hj)

theorem combinatorics_graph_eq_lem_4682 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.pp D w u i j) =
      combinatoricsGraphDef_340 w (u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7) / combinatoricsGraphDef_314 (norm_le_lem w u) ^ 2 := by
  unfold Arithmetic2.LevelSeven.pp
  rw [map_div₀, map_pow]
  rfl

theorem combinatorics_graph_eq_lem_5514 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    combinatoricsGraphDef_314 (matrix_linear_eq_of_mvpoly_poly_lem_4 w u) = min (max (combinatoricsGraphDef_340 w (u 0)) (combinatoricsGraphDef_340 w (u 1)))
      (max (combinatoricsGraphDef_340 w (u 2)) (combinatoricsGraphDef_340 w (u 3))) / combinatoricsGraphDef_314 (norm_le_lem w u) := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  rw [map_div₀, combinatorics_graph_eq_lem_1522, combinatorics_graph_eq_lem_4914, combinatorics_graph_eq_lem_4914]
  rfl

def combinatoricsGraphDef_406 (e n b N s j : ℝ) : ℝ :=
  max (max ((e * n) ^ 7) (((b / N) ^ 7 * e ^ 2 / s ^ 5) ^ 7))
    (max ((s * e) ^ 6 * j ^ 8) (j ^ 14))

theorem combinatorics_graph_eq_lem_818 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) :
    combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ u) = combinatoricsGraphDef_406 (combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u))
      (combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u)) (combinatoricsGraphDef_340 w (u 0 + u 1))
      (combinatoricsGraphDef_314 (norm_le_lem w u)) (combinatoricsGraphDef_314 (matrix_linear_eq_of_mvpoly_poly_lem_4 w u))
      (combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.prodDef_92 D w δ u)) := by
  unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342 combinatoricsGraphDef_406
  simp only [combinatorics_graph_eq_lem_4914, map_mul, map_pow, map_div₀]
  rfl

theorem combinatorics_graph_eq_lem_2246 {e n b N s j j' : ℝ} (he : 0 ≤ e) (hn : 0 ≤ n) (coeff_ne_zero_of_val_lem : n ≤ e) (hs : 0 < s)
    (hb : b / N = s) (hj : 0 ≤ j) (hj' : 0 ≤ j')
    (h1 : j ≤ max j' (max (s * e) n)) (h2 : j' ≤ max j (max (s * e) n)) :
    combinatoricsGraphDef_406 e n b N s j = combinatoricsGraphDef_406 e n b N s j' := by
  have core_arithmetic_eq_lem_1284 : ((b / N) ^ 7 * e ^ 2 / s ^ 5) ^ 7 = (s * e) ^ 14 := by
    rw [hb]
    field_simp
  have artin_galois_eq_lem_7136 : 0 ≤ s * e := mul_nonneg hs.le he
  have key : ∀ x, 0 ≤ x → x ≤ max (s * e) n →
      max ((s * e) ^ 6 * x ^ 8) (x ^ 14) ≤ max ((e * n) ^ 7) ((s * e) ^ 14) := by
    intro x hx hxm
    rcases le_total (s * e) n with hc | hc
    · rw [max_eq_right hc] at hxm
      have h_step_hyp_27294 : n ^ 14 ≤ (e * n) ^ 7 := by
        rw [mul_pow, show n ^ 14 = n ^ 7 * n ^ 7 by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn coeff_ne_zero_of_val_lem 7) (pow_nonneg hn 7)
      refine le_max_of_le_left (max_le ?_ ?_)
      · calc (s * e) ^ 6 * x ^ 8 ≤ n ^ 6 * n ^ 8 :=
              mul_le_mul (pow_le_pow_left₀ artin_galois_eq_lem_7136 hc 6) (pow_le_pow_left₀ hx hxm 8)
                (pow_nonneg hx 8) (pow_nonneg hn 6)
          _ = n ^ 14 := by ring
          _ ≤ _ := h_step_hyp_27294
      · exact (pow_le_pow_left₀ hx hxm 14).trans h_step_hyp_27294
    · rw [max_eq_left hc] at hxm
      refine le_max_of_le_right (max_le ?_ ?_)
      · calc (s * e) ^ 6 * x ^ 8 ≤ (s * e) ^ 6 * (s * e) ^ 8 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxm 8) (pow_nonneg artin_galois_eq_lem_7136 6)
          _ = (s * e) ^ 14 := by ring
      · exact pow_le_pow_left₀ hx hxm 14
  unfold combinatoricsGraphDef_406
  rw [core_arithmetic_eq_lem_1284]
  by_cases hjm : j ≤ max (s * e) n
  · by_cases h_step_hyp_25250 : j' ≤ max (s * e) n
    · rw [max_eq_left (key j hj hjm), max_eq_left (key j' hj' h_step_hyp_25250)]
    · exact absurd (h2.trans (max_le hjm le_rfl)) h_step_hyp_25250
  · have hj1 : j ≤ j' := by
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exact absurd h hjm
    have h_step_hyp_25250 : ¬ j' ≤ max (s * e) n := fun h => hjm (hj1.trans h)
    have hj2 : j' ≤ j := by
      rcases le_max_iff.mp h2 with h | h
      · exact h
      · exact absurd h h_step_hyp_25250
    rw [le_antisymm hj1 hj2]

theorem combinatorics_graph_le_lem_3054 {P N x z E M : ℝ} (hP : 0 ≤ P) (hN : 0 ≤ N) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (h1 : x ≤ max z E) (h2 : z ≤ max x E) (hM : P * E ^ 7 * N ^ 3 ≤ M) :
    P * x ^ 7 * N ^ 3 ≤ max (P * z ^ 7 * N ^ 3) M ∧
      P * z ^ 7 * N ^ 3 ≤ max (P * x ^ 7 * N ^ 3) M := by
  have mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → P * a ^ 7 * N ^ 3 ≤ P * b ^ 7 * N ^ 3 := by
    intro a b ha hab
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 7) hP)
      (pow_nonneg hN 3)
  constructor
  · rcases le_total z E with h | h
    · rw [max_eq_right h] at h1
      exact le_max_of_le_right ((mono x E hx h1).trans hM)
    · rw [max_eq_left h] at h1
      exact le_max_of_le_left (mono x z hx h1)
  · rcases le_total x E with h | h
    · rw [max_eq_right h] at h2
      exact le_max_of_le_right ((mono z E hz h2).trans hM)
    · rw [max_eq_left h] at h2
      exact le_max_of_le_left (mono z x hz h2)

theorem combinatorics_graph_eq_zero_lem_386 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (u : Fin 4 → F) : IsPolynomialRingsIffPred48 (norm_le_lem S.polynomial_rings_lt_lem_158 u) = 0 := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.polynomial_rings_lt_lem_158 (u i))
  unfold norm_le_lem
  rw [hk]
  exact S.prop_fld_810 _

theorem prod_eq_lem_238 {F : Type} [Field F] (u : Fin 4 → F) :
    (∏ i, core_arithmetic_prop_lem_170 u i) = ∏ i, u i := by
  simp [core_arithmetic_prop_lem_170, Fin.prod_univ_four]
  ring

theorem combinatorics_graph_eq_lem_5074 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    combinatoricsGraphDef_314 (norm_le_lem w (core_arithmetic_prop_lem_170 u)) = combinatoricsGraphDef_314 (norm_le_lem w u) := by
  rw [combinatorics_graph_eq_lem_3222, combinatorics_graph_eq_lem_3222]
  simp only [core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_antisymm <;> refine max_le (max_le (max_le ?_ ?_) ?_) ?_ <;>
    simp only [le_max_iff, le_refl, true_or, or_true]

theorem abs_exists_lem_336 (a N M : ℝ) (ha : a ≠ 0) : a / N * M / a = M / N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · field_simp

theorem artin_galois_prop_lem_524 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (polynomial_rings_eq_lem_1442 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0)
    (hq : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (h_step_hyp_21172 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (h_diff_hyp_86 : polynomial_rings_eq_lem_2 D (S.w d) u < tensor_liouville_eq_lem D (S.w d) u) (h_tot_deg_le_hyp_6 : MatrixLinearExpansionNs D (S.w d) u) (val_fld_4070 : ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 u) :
    matrixLinearDef_900 (combinatoricsGraphDef_342 D (S.w d) (S.δ d) u) = matrixLinearDef_900 (combinatoricsGraphDef_342 D S.polynomial_rings_lt_lem_158 S.δ0 u) := by
  have h2 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have log_height_finrank_log_le_lem_8 : ∀ g, combinatoricsGraphDef_340 (S.w d) g = combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 g := fun g =>
    combinatorics_graph_eq_lem_4572 (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])
  have hnA : combinatoricsGraphDef_314 (norm_le_lem (S.w d) u) = combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) := by
    rw [combinatorics_graph_eq_lem_3222, combinatorics_graph_eq_lem_3222]
    simp only [log_height_finrank_log_le_lem_8]
  have hpp : ∀ i j, combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.pp D (S.w d) u i j) =
      combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 u i j) := by
    intro i j
    rw [combinatorics_graph_eq_lem_4682, combinatorics_graph_eq_lem_4682, log_height_finrank_log_le_lem_8, hnA]
  have hep : combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (S.w d) u) =
      combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) :=
    combinatorics_graph_eq_lem_4326 _ Finset.univ_nonempty _ _ (fun c => hpp c.1 c.2)
  have hnn : combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D (S.w d) u) =
      combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u) := by
    unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
    rw [combinatorics_graph_eq_lem_4914, combinatorics_graph_eq_lem_4914, hpp, hpp]
  have mvpoly_poly_supp_mem_lem_114 : combinatoricsGraphDef_314 (matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) u) = combinatoricsGraphDef_314 (matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u) := by
    rw [combinatorics_graph_eq_lem_5514, combinatorics_graph_eq_lem_5514]
    simp only [log_height_finrank_log_le_lem_8, hnA]
  have h_step_hyp_57382 : combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.prodDef_92 D (S.w d) (S.δ d) u) =
      combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 ((∏ i, u i) * Arithmetic2.LevelSeven.combinatoricsGraphDef_558 D (S.δ d) u ^ 7) *
        combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) ^ 3 := by
    unfold Arithmetic2.LevelSeven.prodDef_92
    simp only [h_tot_deg_le_hyp_6, ↓reduceIte]
    rw [map_mul, map_pow, hnA]
    exact congrArg (· * _) (log_height_finrank_log_le_lem_8 _)
  apply abs_eq_zero_lem_424
  rw [combinatorics_graph_eq_lem_818, combinatorics_graph_eq_lem_818, hep, hnn, log_height_finrank_log_le_lem_8, hnA, mvpoly_poly_supp_mem_lem_114, h_step_hyp_57382]
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have coeff_ne_zero_of_val_lem := hu.ne
  have matrix_linear_le_lem_662 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_eq_hyp_6922 : S.w d (u 0) = S.w d (u 1) := by
    have e : u 0 = -u 1 + (u 0 + u 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg]; exact h_tot_deg_le_hyp_6.2.1),
      Valuation.map_neg]
  have h_sum_mem_hyp_66 : S.w d (u 2) = S.w d (u 3) := by
    have e : u 2 = -u 3 + -(u 0 + u 1) := by linear_combination hsum
    rw [e, Valuation.map_add_eq_of_lt_left _
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact h_tot_deg_le_hyp_6.2.2), Valuation.map_neg]
  have h_eq_hyp_9234 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 0) = combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 1) := by
    rw [← log_height_finrank_log_le_lem_8 (u 0), ← log_height_finrank_log_le_lem_8 (u 1)]
    unfold combinatoricsGraphDef_340
    rw [h_eq_hyp_6922]
  have h_step_hyp_54778 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 2) = combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 3) := by
    rw [← log_height_finrank_log_le_lem_8 (u 2), ← log_height_finrank_log_le_lem_8 (u 3)]
    unfold combinatoricsGraphDef_340
    rw [h_sum_mem_hyp_66]
  have hb1 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 0 + u 1) ≤ combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 1) := by
    rw [← log_height_finrank_log_le_lem_8 (u 0 + u 1), ← log_height_finrank_log_le_lem_8 (u 1)]
    exact mono_abs_ne_zero_lem_6 h_tot_deg_le_hyp_6.2.1.le
  have h_mem_hyp_4052 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 0 + u 1) ≤ combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 3) := by
    rw [← log_height_finrank_log_le_lem_8 (u 0 + u 1), ← log_height_finrank_log_le_lem_8 (u 3)]
    exact mono_abs_ne_zero_lem_6 h_tot_deg_le_hyp_6.2.2.le
  have h_step_hyp_41494 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 1) ≤ combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 0 + u 1) ∨
      combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 3) ≤ combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 0 + u 1) := by
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    apply val_fld_4070
    refine ⟨h_step_hyp_21172, ?_, ?_⟩
    · by_contra h
      rw [not_lt] at h
      exact absurd (mono_abs_ne_zero_lem_6 h) (not_le.mpr hc.1)
    · by_contra h
      rw [not_lt] at h
      exact absurd (mono_abs_ne_zero_lem_6 h) (not_le.mpr hc.2)
  have hN := combinatorics_graph_eq_lem_3222 S.polynomial_rings_lt_lem_158 u
  have hs := combinatorics_graph_eq_lem_5514 S.polynomial_rings_lt_lem_158 u
  have hne' : combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u) ≤ combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) :=
    mono_abs_ne_zero_lem_6 h_step_hyp_21172.le
  have h_le_hyp_10920 : combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 u 1 3) ≤
      combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) :=
    mono_abs_ne_zero_lem_6 (Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 u c.1 c.2)
      (Finset.mem_univ (1, 3)))
  have h_step_hyp_15068 : combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 u 2 3) ≤
      combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u) :=
    mono_abs_ne_zero_lem_6 (le_max_right _ _)
  have h_step_hyp_18944 : combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 u 0 1) ≤
      combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u) :=
    mono_abs_ne_zero_lem_6 (le_max_left _ _)
  have hP : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (∏ i, u i) = combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 0) * combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 1) *
      combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 2) * combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 3) := by
    rw [Fin.prod_univ_four, combinatorics_graph_eq_lem_2264, combinatorics_graph_eq_lem_2264, combinatorics_graph_eq_lem_2264]
  have hpos : ∀ i, 0 < combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u i) := fun i => combinatorics_graph_lt_lem_626 _ (coeff_ne_zero_of_val_lem i)
  have hβ := combinatorics_graph_lt_lem_626 S.polynomial_rings_lt_lem_158 matrix_linear_le_lem_662
  rw [combinatorics_graph_eq_lem_2264, combinatorics_graph_eq_lem_4452]
  have hu0 := coeff_ne_zero_of_val_lem 0
  have hu1 := coeff_ne_zero_of_val_lem 1
  have hu2 := coeff_ne_zero_of_val_lem 2
  have hu3 := coeff_ne_zero_of_val_lem 3
  have h_le_hyp_1950 : 0 < combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) := by
    rw [hN]
    exact lt_max_of_lt_right (hpos 3)
  have h_ne_zero_hyp_106 : combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) ≠ 0 := h_le_hyp_1950.ne'
  have h_lt_hyp_602 : 0 < combinatoricsGraphDef_314 (matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u) := by
    rw [hs]
    exact div_pos (lt_min (lt_max_of_lt_left (hpos 0)) (lt_max_of_lt_left (hpos 2))) h_le_hyp_1950
  have he0 := exp_mono_abs_le_lem (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u)
  have core_arithmetic_le_lem_1142 := exp_mono_abs_le_lem (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u)
  have hP0 := combinatorics_graph_le_lem_2596 S.polynomial_rings_lt_lem_158 (∏ i, u i)
  have h_step_hyp_58690 : combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 u 1 3) = combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 1) *
      combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 3) * combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 /
        combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) ^ 2 := by
    rw [combinatorics_graph_eq_lem_4682, combinatorics_graph_eq_lem_2264, combinatorics_graph_eq_lem_2264, combinatorics_graph_eq_lem_4452]
  have h_step_hyp_53012 : combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 u 2 3) = combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 2) *
      combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 3) * combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3)) ^ 7 /
        combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) ^ 2 := by
    rw [combinatorics_graph_eq_lem_4682, combinatorics_graph_eq_lem_2264, combinatorics_graph_eq_lem_2264, combinatorics_graph_eq_lem_4452]
  have h_step_hyp_1048 : combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.pp D S.polynomial_rings_lt_lem_158 u 0 1) = combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 0) *
      combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 1) * combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 0 / u 1)) ^ 7 /
        combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) ^ 2 := by
    rw [combinatorics_graph_eq_lem_4682, combinatorics_graph_eq_lem_2264, combinatorics_graph_eq_lem_2264, combinatorics_graph_eq_lem_4452]
  have hU : u 1 / u 3 ≠ 0 := div_ne_zero hu1 hu3
  by_cases hc : S.polynomial_rings_lt_lem_158 (u 0) = norm_le_lem S.polynomial_rings_lt_lem_158 u
  ·
    have h_step_hyp_50964 : combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 u) = combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (∏ i, u i) *
        combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 /
          combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) ^ 4 := by
      unfold Arithmetic2.LevelSeven.prodDef_92 Arithmetic2.LevelSeven.det_deriv_eq_lem_6
      simp only [val_fld_4070, hc, ↓reduceIte]
      rw [map_div₀, map_pow]
      change combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 _ / _ = _
      rw [combinatorics_graph_eq_lem_2264, combinatorics_graph_eq_lem_4452]
    rw [h_step_hyp_50964]
    have h_step_hyp_52642 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 0) = combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) := congrArg combinatoricsGraphDef_314 hc
    have h_step_hyp_30380 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 1) = combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) := h_eq_hyp_9234 ▸ h_step_hyp_52642
    have h_step_hyp_45520 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 3) ≤ combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) := by
      rw [hN]
      exact le_max_right _ _
    have h_le_hyp_13660 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 0 + u 1) = combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 3) := by
      refine le_antisymm h_mem_hyp_4052 ?_
      rcases h_step_hyp_41494 with h' | h'
      · linarith
      · exact h'
    have hh : u 2 / u 3 ≠ 0 := div_ne_zero hu2 hu3
    have artin_galois_le_lem_2990 : (u 0 + u 1) / u 3 = -(1 + u 2 / u 3) := by
      field_simp
      linear_combination hsum
    have hk : 1 + u 2 / u 3 ≠ 0 := by
      intro h0
      apply div_ne_zero matrix_linear_le_lem_662 hu3
      rw [artin_galois_le_lem_2990, h0, neg_zero]
    have h_mvpoly_poly_hyp_12 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 2 / u 3) = 1 := by
      rw [combinatorics_graph_eq_lem_6002, h_step_hyp_54778]
      exact div_self (hpos 3).ne'
    have hrk : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (1 + u 2 / u 3) = 1 := by
      have e : 1 + u 2 / u 3 = -((u 0 + u 1) / u 3) := by rw [artin_galois_le_lem_2990, neg_neg]
      rw [e, combinatorics_graph_eq_lem_5052, combinatorics_graph_eq_lem_6002, h_le_hyp_13660]
      exact div_self (hpos 3).ne'
    have val_fld_5822 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) (-(1 + u 2 / u 3)) -
        combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (-(1 + u 2 / u 3))) ≤ max (combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)))
          (combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (-(1 + u 2 / u 3)))) := by
      have := mono_abs_ne_zero_lem_6 (artin_galois_le_lem_2324 K F D S d (u 1 / u 3) (-(1 + u 2 / u 3)))
      rwa [combinatorics_graph_eq_lem_4914] at this
    have matrix_linear_le_of_matrix_lem_2 := combinatorics_graph_prop_lem_752 D S.matrix_linear_eq_lem_1908 h2 hU hh hk val_fld_5822 h_mvpoly_poly_hyp_12 hrk
    have zmodDef_180 : Arithmetic2.LevelSeven.combinatoricsGraphDef_558 D (S.δ d) u =
        -(1 + u 2 / u 3) * combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) (-(1 + u 2 / u 3)) / u 1 := by
      unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_558
      rw [← artin_galois_le_lem_2990]
      field_simp
    have hXZ : Arithmetic2.LevelSeven.combinatoricsGraphDef_558 D (S.δ d) u + u 2 / u 3 * combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (u 2 / u 3) / u 1 =
        (-(1 + u 2 / u 3) * combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) (-(1 + u 2 / u 3)) +
          u 2 / u 3 * combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (u 2 / u 3)) / u 1 := by
      rw [zmodDef_180]
      ring
    set X := Arithmetic2.LevelSeven.combinatoricsGraphDef_558 D (S.δ d) u
    set Z := u 2 / u 3 * combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (u 2 / u 3) / u 1
    set E := max (combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3))) (combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3))) /
      combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u)
    have h_step_hyp_46824 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (X + Z) ≤ E := by
      rw [hXZ, combinatorics_graph_eq_lem_6002, h_step_hyp_30380]
      exact div_le_div_of_nonneg_right matrix_linear_le_of_matrix_lem_2 h_le_hyp_1950.le
    have hx : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 X ≤ max (combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 Z) E := by
      refine (combinatorics_graph_le_lem_1780 S.polynomial_rings_lt_lem_158 X Z).trans ?_
      rw [max_comm]
      exact max_le_max le_rfl h_step_hyp_46824
    have hz : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 Z ≤ max (combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 X) E := by
      refine (combinatorics_graph_le_lem_1780 S.polynomial_rings_lt_lem_158 Z X).trans ?_
      rw [max_comm, add_comm]
      exact max_le_max le_rfl h_step_hyp_46824
    have rZ : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 Z = combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (u 2 / u 3)) /
        combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) := by
      simp only [Z]
      rw [combinatorics_graph_eq_lem_6002, combinatorics_graph_eq_lem_2264, h_mvpoly_poly_hyp_12, one_mul, h_step_hyp_30380]
    have hB : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (∏ i, u i) *
        combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 / combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) ^ 4 =
        combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (∏ i, u i) * combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 Z ^ 7 *
          combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) ^ 3 := by
      rw [rZ]
      field_simp
    have h_step_hyp_4904 : 0 ≤ E := div_nonneg ((combinatorics_graph_le_lem_2596 _ _).trans (le_max_left _ _)) h_le_hyp_1950.le
    have hMb : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (∏ i, u i) * E ^ 7 * combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) ^ 3 ≤
        max (combinatoricsGraphDef_314 (matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u) * combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u))
          (combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u)) := by
      simp only [E]
      rcases le_total (combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3))) (combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3)))
        with hle | hle
      · rw [max_eq_right hle]
        refine le_max_of_le_right (le_trans (le_of_eq ?_) h_step_hyp_15068)
        rw [h_step_hyp_53012, hP, h_step_hyp_52642, h_step_hyp_30380, h_step_hyp_54778]
        field_simp
      · rw [max_eq_left hle]
        refine le_max_of_le_left (le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_left h_le_hyp_10920 h_lt_hyp_602.le))
        rw [h_step_hyp_58690, hP, hs, h_step_hyp_52642, h_step_hyp_30380, h_step_hyp_54778, max_self, max_self, min_eq_right h_step_hyp_45520]
        field_simp
    have cl := combinatorics_graph_le_lem_3054 hP0 h_le_hyp_1950.le (combinatorics_graph_le_lem_2596 _ _) (combinatorics_graph_le_lem_2596 _ _)
      hx hz hMb
    rw [hB]
    have h_le_hyp_5800 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 0 + u 1) / combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) =
        combinatoricsGraphDef_314 (matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u) := by
      rw [hs, h_eq_hyp_9234, h_step_hyp_54778, max_self, max_self, h_step_hyp_30380, min_eq_right h_step_hyp_45520, h_le_hyp_13660]
    exact combinatorics_graph_eq_lem_2246 he0 core_arithmetic_le_lem_1142 hne' h_lt_hyp_602 h_le_hyp_5800 
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (combinatorics_graph_le_lem_2596 _ _) 7))
        (pow_nonneg h_le_hyp_1950.le 3))
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (combinatorics_graph_le_lem_2596 _ _) 7))
        (pow_nonneg h_le_hyp_1950.le 3)) cl.1 cl.2
  ·
    have h_step_hyp_50964 : combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.prodDef_92 D S.polynomial_rings_lt_lem_158 S.δ0 u) = combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (∏ i, u i) *
        combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u 3 / u 1) (u 0 / u 1)) ^ 7 /
          combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) ^ 4 := by
      unfold Arithmetic2.LevelSeven.prodDef_92 Arithmetic2.LevelSeven.det_deriv_eq_lem_6
      simp only [val_fld_4070, hc, ↓reduceIte]
      rw [map_div₀, map_pow, combinatorics_graph_eq_lem_5074]
      change combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 _ / _ = _
      rw [prod_eq_lem_238, combinatorics_graph_eq_lem_2264, combinatorics_graph_eq_lem_4452]
      rfl
    rw [h_step_hyp_50964]
    have h_ne_zero_hyp_1082 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 1) ≠ 0 := (hpos 1).ne'
    have h_step_hyp_52642 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 0) ≠ combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) := fun h =>
      hc (combinatorics_graph_eq_lem_2734 (S.prop_fld_810 _) (combinatorics_graph_eq_zero_lem_386 S u) h)
    have hN' : combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) =
        max (combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 1)) (combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 3)) := by
      rw [hN, h_eq_hyp_9234, h_step_hyp_54778]
      simp only [max_self, max_assoc]
    have h_eq_hyp_1076 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 1) ≤ combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 3) := by
      by_contra h
      rw [not_le] at h
      apply h_step_hyp_52642
      rw [hN', h_eq_hyp_9234, max_eq_left h.le]
    have h_step_hyp_45520 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 3) = combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) := by
      rw [hN', max_eq_right h_eq_hyp_1076]
    have h_step_hyp_46338 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 1) < combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 3) := by
      refine lt_of_le_of_ne h_eq_hyp_1076 (fun h => h_step_hyp_52642 ?_)
      rw [h_eq_hyp_9234, h, h_step_hyp_45520]
    have h_le_hyp_2972 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 0 + u 1) = combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 1) := by
      refine le_antisymm hb1 ?_
      rcases h_step_hyp_41494 with h' | h'
      · exact h'
      · linarith
    have hb : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero matrix_linear_le_lem_662 hu3
    have matrix_linear_eq_lem_9940 : 1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹) = -(u 0 / u 1) := by
      field_simp
      ring
    have e2 : -(1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹)) = u 0 / u 1 := by
      rw [matrix_linear_eq_lem_9940, neg_neg]
    have coreArithmeticDef_2818 : (u 1 / u 3)⁻¹ = u 3 / u 1 := inv_div _ _
    have hA : 1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹) ≠ 0 := by
      rw [matrix_linear_eq_lem_9940]
      exact neg_ne_zero.mpr (div_ne_zero hu0 hu1)
    have core_arithmetic_eq_lem_22782 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 ((u 0 + u 1) / u 3) = combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 1 / u 3) := by
      rw [combinatorics_graph_eq_lem_6002, combinatorics_graph_eq_lem_6002, h_le_hyp_2972]
    have h_le_hyp_3174 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹)) ≤ 1 := by
      rw [matrix_linear_eq_lem_9940, combinatorics_graph_eq_lem_5052, combinatorics_graph_eq_lem_6002, h_eq_hyp_9234, div_self (hpos 1).ne']
    have val_fld_5822 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
        combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3)) ≤ max (combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)))
          (combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D ((u 0 + u 1) / u 3))) := by
      have := mono_abs_ne_zero_lem_6 (artin_galois_le_lem_2324 K F D S d (u 1 / u 3) ((u 0 + u 1) / u 3))
      rwa [combinatorics_graph_eq_lem_4914] at this
    have matrix_linear_le_of_matrix_lem_2 := combinatorics_graph_prop_lem_26 D S.matrix_linear_eq_lem_1908 h2 hU hb hA val_fld_5822 core_arithmetic_eq_lem_22782 h_le_hyp_3174
    rw [e2, matrix_linear_eq_lem_9940, coreArithmeticDef_2818] at matrix_linear_le_of_matrix_lem_2
    have h_eq_hyp_9796 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D ((u 0 + u 1) / u 3)) ≤
        max (combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3))) (combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 0 / u 1))) := by
      have eg : (u 0 + u 1) / u 3 = u 1 / u 3 * (1 + u 0 / u 1) := by
        field_simp
        ring
      have hg : 1 + u 0 / u 1 ≠ 0 := by
        intro h0
        apply hb
        rw [eg, h0, mul_zero]
      have h_step_hyp_53530 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (1 + u 0 / u 1) = combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 0 / u 1) := by
        have e : 1 + u 0 / u 1 = (u 0 + u 1) / u 1 := by rw [add_div, div_self hu1, add_comm]
        rw [e, combinatorics_graph_eq_lem_6002, combinatorics_graph_eq_lem_6002, h_le_hyp_2972, h_eq_hyp_9234]
      rw [eg]
      exact (combinatorics_graph_le_lem_2912 D _ hU hg).trans
        (max_le_max le_rfl (le_of_eq (combinatorics_graph_eq_lem_1510 D _ h_step_hyp_53530)))
    have zmodDef_180 : Arithmetic2.LevelSeven.combinatoricsGraphDef_558 D (S.δ d) u =
        (u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) / u 1 := by
      unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_558
      field_simp
    have hXZ : Arithmetic2.LevelSeven.combinatoricsGraphDef_558 D (S.δ d) u + u 0 / u 3 * combinatoricsGraphDef_306 D S.δ0 (u 3 / u 1) (u 0 / u 1) / u 1 =
        ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
          u 1 / u 3 * -(u 0 / u 1) * combinatoricsGraphDef_306 D S.δ0 (u 3 / u 1) (u 0 / u 1)) / u 1 := by
      rw [zmodDef_180]
      field_simp
      ring
    set X := Arithmetic2.LevelSeven.combinatoricsGraphDef_558 D (S.δ d) u
    set Z := u 0 / u 3 * combinatoricsGraphDef_306 D S.δ0 (u 3 / u 1) (u 0 / u 1) / u 1
    set E := max (combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3))) (combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 0 / u 1))) /
      combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u)
    have h_step_hyp_46824 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (X + Z) ≤ E := by
      rw [hXZ, combinatorics_graph_eq_lem_6002]
      refine (div_le_div_of_nonneg_right (matrix_linear_le_of_matrix_lem_2.trans (mul_le_mul_of_nonneg_left
        (max_le (le_max_left _ _) h_eq_hyp_9796) (combinatorics_graph_le_lem_2596 _ _))) (hpos 1).le).trans (le_of_eq ?_)
      simp only [E]
      rw [combinatorics_graph_eq_lem_6002, h_step_hyp_45520]
      exact abs_exists_lem_336 _ _ _ h_ne_zero_hyp_1082
    have hx : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 X ≤ max (combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 Z) E := by
      refine (combinatorics_graph_le_lem_1780 S.polynomial_rings_lt_lem_158 X Z).trans ?_
      rw [max_comm]
      exact max_le_max le_rfl h_step_hyp_46824
    have hz : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 Z ≤ max (combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 X) E := by
      refine (combinatorics_graph_le_lem_1780 S.polynomial_rings_lt_lem_158 Z X).trans ?_
      rw [max_comm, add_comm]
      exact max_le_max le_rfl h_step_hyp_46824
    have rZ : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 Z = combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u 3 / u 1) (u 0 / u 1)) /
        combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) := by
      simp only [Z]
      rw [combinatorics_graph_eq_lem_6002, combinatorics_graph_eq_lem_2264, combinatorics_graph_eq_lem_6002, h_eq_hyp_9234, h_step_hyp_45520]
      field_simp
    have hB : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (∏ i, u i) *
        combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u 3 / u 1) (u 0 / u 1)) ^ 7 / combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) ^ 4 =
        combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (∏ i, u i) * combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 Z ^ 7 *
          combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) ^ 3 := by
      rw [rZ]
      field_simp
    have h_step_hyp_4904 : 0 ≤ E := div_nonneg ((combinatorics_graph_le_lem_2596 _ _).trans (le_max_left _ _)) h_le_hyp_1950.le
    have hsa : combinatoricsGraphDef_314 (matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u) =
        combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 1) / combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) := by
      rw [hs, h_eq_hyp_9234, h_step_hyp_54778, max_self, max_self, min_eq_left h_eq_hyp_1076]
    have hMb : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (∏ i, u i) * E ^ 7 * combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) ^ 3 ≤
        max (combinatoricsGraphDef_314 (matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u) * combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u))
          (combinatoricsGraphDef_314 (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u)) := by
      simp only [E]
      rcases le_total (combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3))) (combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 0 / u 1)))
        with hle | hle
      · rw [max_eq_right hle]
        refine le_max_of_le_right (le_trans (le_of_eq ?_) h_step_hyp_18944)
        rw [h_step_hyp_1048, hP, h_eq_hyp_9234, h_step_hyp_54778, ← h_step_hyp_45520]
        field_simp
      · rw [max_eq_left hle]
        refine le_max_of_le_left (le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_left h_le_hyp_10920 h_lt_hyp_602.le))
        rw [h_step_hyp_58690, hP, hsa, h_eq_hyp_9234, h_step_hyp_54778, ← h_step_hyp_45520]
        field_simp
    have cl := combinatorics_graph_le_lem_3054 hP0 h_le_hyp_1950.le (combinatorics_graph_le_lem_2596 _ _) (combinatorics_graph_le_lem_2596 _ _)
      hx hz hMb
    rw [hB]
    have h_le_hyp_5800 : combinatoricsGraphDef_340 S.polynomial_rings_lt_lem_158 (u 0 + u 1) / combinatoricsGraphDef_314 (norm_le_lem S.polynomial_rings_lt_lem_158 u) =
        combinatoricsGraphDef_314 (matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 u) := by
      rw [hsa, h_le_hyp_2972]
    exact combinatorics_graph_eq_lem_2246 he0 core_arithmetic_le_lem_1142 hne' h_lt_hyp_602 h_le_hyp_5800
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (combinatorics_graph_le_lem_2596 _ _) 7))
        (pow_nonneg h_le_hyp_1950.le 3))
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (combinatorics_graph_le_lem_2596 _ _) 7))
        (pow_nonneg h_le_hyp_1950.le 3)) cl.1 cl.2

namespace CombinatoricsGraphNs684

theorem combinatorics_graph_eq_lem_5604 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem core_arithmetic_eq_lem_16528 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : tensor_liouville_eq_lem D w (u ∘ σ) = tensor_liouville_eq_lem D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [combinatorics_graph_eq_lem_5604]; rfl
  unfold tensor_liouville_eq_lem
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem core_arithmetic_prop_lem_2034 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_eq_lem_2576 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (g h : F) : combinatoricsGraphDef_306 D δ g h = - combinatoricsGraphDef_306 D δ h g := by
  unfold combinatoricsGraphDef_306 symbol
  rw [mul_comm h g]
  ring

theorem combinatorics_graph_eq_zero_lem_328 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (g : F) : combinatoricsGraphDef_306 D δ g g = 0 := by
  unfold combinatoricsGraphDef_306 symbol
  simp

theorem combinatorics_graph_eq_zero_lem_458 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : ConvexMeasureNs14 2 w δ) : δ 0 = 0 := by
  have h := hδ.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero] at h
  have h' : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  linear_combination -h'

theorem combinatorics_graph_le_lem_1468 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : ConvexMeasureNs14 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hδ.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [mul_one]; ring
  rw [e, Valuation.map_neg, Valuation.map_one, mul_one, mul_one, Nat.cast_ofNat] at h
  exact h

theorem combinatorics_graph_le_lem_376 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : ConvexMeasureNs14 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hδ.add 1 (-1)
  have e : δ (1 + -1) - δ 1 - δ (-1) = -(δ 1 + δ (-1)) := by
    rw [add_neg_cancel, combinatorics_graph_eq_zero_lem_458 w δ hδ]; ring
  rw [e, Valuation.map_neg, Valuation.map_neg, Valuation.map_one, max_self, mul_one,
    Nat.cast_ofNat] at h
  have e2 : δ (-1) = (δ 1 + δ (-1)) - δ 1 := by ring
  rw [e2]
  exact (Valuation.map_sub w _ _).trans (max_le h (combinatorics_graph_le_lem_1468 w δ hδ))

theorem combinatorics_graph_le_lem_1038 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : ConvexMeasureNs14 2 w δ) (y : F) : w (δ (-y) + δ y) ≤ w 2 * w y := by
  have h := hδ.mul (-1) y
  have e : δ (-1 * y) - -1 * δ y - y * δ (-1) = δ (-y) + δ y - y * δ (-1) := by
    rw [neg_one_mul]; ring
  rw [e, Valuation.map_neg, Valuation.map_one, one_mul, Nat.cast_ofNat] at h
  have h2 : w (y * δ (-1)) ≤ w 2 * w y := by
    rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul_left (combinatorics_graph_le_lem_376 w δ hδ) _
  have e2 : δ (-y) + δ y = (δ (-y) + δ y - y * δ (-1)) + y * δ (-1) := by ring
  rw [e2]
  exact (Valuation.map_add w _ _).trans (max_le h h2)

theorem combinatorics_graph_le_lem_2386 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) (g y : F)
    (hg : g ≠ 0) (hy : y ≠ 0) :
    w (combinatoricsGraphDef_306 D δ g (-y) - combinatoricsGraphDef_306 D δ g y) ≤ w (artinGaloisDef_26 D g) ∧ w (combinatoricsGraphDef_306 D δ g 1) ≤ w (artinGaloisDef_26 D g) := by
  have core_arithmetic_exists_lem_718 : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  have hwy : (0 : Γ) < w y := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy)
  constructor
  · have key : 2 * y * (combinatoricsGraphDef_306 D δ g (-y) - combinatoricsGraphDef_306 D δ g y) = (δ (-y) + δ y) * artinGaloisDef_26 D g := by
      unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
      rw [map_neg]
      field_simp
      ring
    have hk := congrArg w key
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul] at hk
    have hle : w 2 * w y * w (combinatoricsGraphDef_306 D δ g (-y) - combinatoricsGraphDef_306 D δ g y) ≤ w 2 * w y * w (artinGaloisDef_26 D g) := by
      rw [hk]
      exact mul_le_mul_left (combinatorics_graph_le_lem_1038 w δ hδ y) _
    exact (mul_le_mul_iff_right₀ (mul_pos core_arithmetic_exists_lem_718 hwy)).1 hle
  · have key : 2 * combinatoricsGraphDef_306 D δ g 1 = -(δ 1) * artinGaloisDef_26 D g := by
      unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
      rw [Derivation.map_one_eq_zero]
      field_simp
      ring
    have hk := congrArg w key
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_neg] at hk
    have hle : w 2 * w (combinatoricsGraphDef_306 D δ g 1) ≤ w 2 * w (artinGaloisDef_26 D g) := by
      rw [hk]
      exact mul_le_mul_left (combinatorics_graph_le_lem_1468 w δ hδ) _
    exact (mul_le_mul_iff_right₀ core_arithmetic_exists_lem_718).1 hle

theorem combinatorics_graph_le_lem_904 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (h1 : 1 + h ≠ 0) :
    w ((1 + h) * combinatoricsGraphDef_306 D δ g (1 + h) - h * combinatoricsGraphDef_306 D δ g h) ≤ max 1 (w h) * w (artinGaloisDef_26 D g) := by
  have hD : D (1 + h) = D h := by simp
  have coreArithmeticDef_2274 : (1 + h) * combinatoricsGraphDef_306 D δ g (1 + h) - h * combinatoricsGraphDef_306 D δ g h =
      -((δ (1 + h) - δ h) * artinGaloisDef_26 D g) / 2 := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
    rw [hD]
    field_simp
    ring
  have core_arithmetic_exists_lem_718 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have core_arithmetic_eq_lem_3242 : w (δ 1) ≤ w (2 : F) := by
    have hm := hδ.mul 1 1
    have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [mul_one, one_mul]; ring
    rw [e, Valuation.map_neg] at hm
    simpa using hm
  have hda : w (δ (1 + h) - δ 1 - δ h) ≤ w (2 : F) * max 1 (w h) := by
    have ha := hδ.add 1 h
    simpa using ha
  have hdiff : w (δ (1 + h) - δ h) ≤ w (2 : F) * max 1 (w h) := by
    have e : δ (1 + h) - δ h = δ 1 + (δ (1 + h) - δ 1 - δ h) := by ring
    rw [e]
    refine le_trans (Valuation.map_add w _ _) (max_le ?_ hda)
    exact le_trans core_arithmetic_eq_lem_3242 (le_mul_of_one_le_right' (le_max_left _ _))
  rw [coreArithmeticDef_2274, Valuation.map_div, Valuation.map_neg, Valuation.map_mul]
  rw [div_le_iff₀ (zero_lt_iff.mpr core_arithmetic_exists_lem_718)]
  calc w (δ (1 + h) - δ h) * w (artinGaloisDef_26 D g) ≤ w (2 : F) * max 1 (w h) * w (artinGaloisDef_26 D g) :=
        by gcongr
    _ = max 1 (w h) * w (artinGaloisDef_26 D g) * w 2 := by rw [mul_assoc, mul_comm]

theorem combinatorics_graph_le_lem_1132 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) (g x y : F)
    (hg : g ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (combinatoricsGraphDef_306 D δ g (x * y) - combinatoricsGraphDef_306 D δ g x - combinatoricsGraphDef_306 D δ g y) ≤ w (artinGaloisDef_26 D g) := by
  have hE := hδ.mul x y
  have hcast : ((2 : ℕ) : F) = 2 := by norm_num
  rw [hcast] at hE
  have key : combinatoricsGraphDef_306 D δ g (x * y) - combinatoricsGraphDef_306 D δ g x - combinatoricsGraphDef_306 D δ g y =
      -((δ (x * y) - x * δ y - y * δ x) / (x * y)) * artinGaloisDef_26 D g / 2 := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [key, map_div₀, map_mul, Valuation.map_neg, map_div₀, map_mul]
  have h_le_hyp_3960 : w 2 ≠ 0 := by simpa using h2
  have hxw : w x ≠ 0 := by simpa using hx
  have hyw : w y ≠ 0 := by simpa using hy
  have hb : w 2 * (w x * w y) ≠ 0 := mul_ne_zero h_le_hyp_3960 (mul_ne_zero hxw hyw)
  have hle : w (δ (x * y) - x * δ y - y * δ x) / (w 2 * (w x * w y)) ≤ 1 :=
    (div_le_one₀ (zero_lt_iff.mpr hb)).mpr hE
  calc w (δ (x * y) - x * δ y - y * δ x) / (w x * w y) * w (artinGaloisDef_26 D g) / w 2
      = w (δ (x * y) - x * δ y - y * δ x) / (w 2 * (w x * w y)) * w (artinGaloisDef_26 D g) := by
        field_simp
    _ ≤ 1 * w (artinGaloisDef_26 D g) := by gcongr
    _ = w (artinGaloisDef_26 D g) := one_mul _

theorem combinatorics_graph_eq_lem_6202 {F : Type} [Field F] (w : Valuation F Γ) (A B : F) (e : Γ)
    (h : w (A - B) ≤ e) : max (w A) e = max (w B) e := by
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    calc w A = w ((A - B) + B) := by rw [sub_add_cancel]
      _ ≤ max (w (A - B)) (w B) := w.map_add _ _
      _ ≤ max (w B) e := max_le (h.trans (le_max_right _ _)) (le_max_left _ _)
  · refine max_le ?_ (le_max_right _ _)
    calc w B = w (A - (A - B)) := by rw [sub_sub_cancel]
      _ ≤ max (w A) (w (A - B)) := w.map_sub _ _
      _ ≤ max (w A) e := max_le (le_max_left _ _) (h.trans (le_max_right _ _))

theorem combinatorics_graph_eq_lem_396 (P x y e E : Γ) (hxy : max x e = max y e) (hP : P * e ^ 7 ≤ E) :
    max E (P * x ^ 7) = max E (P * y ^ 7) := by
  have hm : Monotone fun z : Γ => P * z ^ 7 :=
    fun a b hab => by
      dsimp only; rw [mul_comm P, mul_comm P]; exact mul_le_mul_left (pow_le_pow_left' hab 7) P
  have key : ∀ z : Γ, max E (P * z ^ 7) = max E (P * max z e ^ 7) := by
    intro z
    rw [show P * max z e ^ 7 = max (P * z ^ 7) (P * e ^ 7) from hm.map_max,
      max_comm (P * z ^ 7), ← max_assoc, max_eq_left hP]
  rw [key x, key y, hxy]

theorem combinatorics_graph_le_lem_690 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) (g t : F)
    (hg : g ≠ 0) (matrix_linear_exists_lem_1318 : t ≠ 0) (ht : w t < 1) (h1t : 1 - t ≠ 0) :
    w ((1 - t) * combinatoricsGraphDef_306 D δ g ((-1) * (g * (1 - t))) + t * combinatoricsGraphDef_306 D δ g (g * t)) ≤ w (artinGaloisDef_26 D g) := by
  have hwt : w t ≤ 1 := ht.le
  have h_step_hyp_50416 : w (1 - t) ≤ 1 := by
    calc w (1 - t) ≤ max (w 1) (w t) := w.map_sub _ _
      _ ≤ 1 := by rw [w.map_one]; exact max_le le_rfl hwt
  obtain ⟨hA1, hA2⟩ := combinatorics_graph_le_lem_2386 D w δ hδ h2 g 1 hg one_ne_zero
  have a3 : w (combinatoricsGraphDef_306 D δ g (-1)) ≤ w (artinGaloisDef_26 D g) := by
    have := w.map_add_le hA1 hA2
    rwa [sub_add_cancel] at this
  have a1 := combinatorics_graph_le_lem_1132 D w δ hδ h2 g (-1) (g * (1 - t)) hg (neg_ne_zero.mpr one_ne_zero)
    (mul_ne_zero hg h1t)
  have a2 := combinatorics_graph_le_lem_1132 D w δ hδ h2 g g (1 - t) hg hg h1t
  have polynomial_rings_le_lem_1128 := combinatorics_graph_le_lem_904 D w δ hδ h2 g (-t) hg (neg_ne_zero.mpr matrix_linear_exists_lem_1318)
    (by rwa [← sub_eq_add_neg])
  rw [← sub_eq_add_neg, Valuation.map_neg, max_eq_left hwt, one_mul] at polynomial_rings_le_lem_1128
  have polynomial_rings_le_lem_1056 := (combinatorics_graph_le_lem_2386 D w δ hδ h2 g t hg matrix_linear_exists_lem_1318).1
  have polynomial_rings_exists_lem_148 := combinatorics_graph_le_lem_1132 D w δ hδ h2 g g t hg hg matrix_linear_exists_lem_1318
  have hE : (1 - t) * combinatoricsGraphDef_306 D δ g ((-1) * (g * (1 - t))) + t * combinatoricsGraphDef_306 D δ g (g * t) =
      (1 - t) * ((combinatoricsGraphDef_306 D δ g ((-1) * (g * (1 - t))) - combinatoricsGraphDef_306 D δ g (-1) - combinatoricsGraphDef_306 D δ g (g * (1 - t)))
        + (combinatoricsGraphDef_306 D δ g (g * (1 - t)) - combinatoricsGraphDef_306 D δ g g - combinatoricsGraphDef_306 D δ g (1 - t)) + combinatoricsGraphDef_306 D δ g (-1))
      + ((1 - t) * combinatoricsGraphDef_306 D δ g (1 - t) - -t * combinatoricsGraphDef_306 D δ g (-t))
      - t * (combinatoricsGraphDef_306 D δ g (-t) - combinatoricsGraphDef_306 D δ g t) + t * (combinatoricsGraphDef_306 D δ g (g * t) - combinatoricsGraphDef_306 D δ g g - combinatoricsGraphDef_306 D δ g t) := by
    rw [combinatorics_graph_eq_zero_lem_328]; ring
  rw [hE]
  refine w.map_add_le (w.map_sub_le (w.map_add_le ?_ polynomial_rings_le_lem_1128) ?_) ?_
  · rw [w.map_mul]
    exact (mul_le_of_le_one_left' h_step_hyp_50416).trans (w.map_add_le (w.map_add_le a1 a2) a3)
  · rw [w.map_mul]; exact (mul_le_of_le_one_left' hwt).trans polynomial_rings_le_lem_1056
  · rw [w.map_mul]; exact (mul_le_of_le_one_left' hwt).trans polynomial_rings_exists_lem_148

theorem combinatorics_graph_eq_lem_5650 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (core_arithmetic_eq_lem_15176 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D v) (hN : MatrixLinearExpansionNs D w v) (h3 : w (v 3) = norm_le_lem w v) :
    max (tensor_liouville_eq_lem D w v) (det_deriv_eq_lem_6 D w δ (v ∘ Equiv.swap 0 2)) = max (tensor_liouville_eq_lem D w v) (prodDef_92 D w δ v) := by
  have coeff_ne_zero_of_val_lem := core_arithmetic_eq_lem_15176.ne
  have abs_sum_le_lem_246 := coeff_ne_zero_of_val_lem 0
  have hv1 := coeff_ne_zero_of_val_lem 1
  have matrix_linear_eq_lem_4296 := coeff_ne_zero_of_val_lem 2
  have h_log_le_hyp_782 := coeff_ne_zero_of_val_lem 3
  have h_le_hyp_10858 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 3)
  have h_le_hyp_6996 : 0 < w (v 3) := zero_lt_iff.mpr h_le_hyp_10858
  have hle : ∀ i, w (v i) ≤ w (v 3) := fun i => by
    rw [h3]; exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have polynomial_rings_eq_lem_496 : v 0 + v 1 ≠ 0 := core_arithmetic_eq_lem_15176.off 0 1 (by decide)
  have hg : v 1 / v 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have matrix_linear_exists_lem_1318 : (v 0 + v 1) / v 1 ≠ 0 := div_ne_zero polynomial_rings_eq_lem_496 (coeff_ne_zero_of_val_lem 1)
  have hwt : w ((v 0 + v 1) / v 1) < 1 := by
    rw [Valuation.map_div]
    exact (div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 1)))).mpr hN.2.1
  have h1t : w (1 - (v 0 + v 1) / v 1) = 1 := w.map_one_sub_of_lt hwt
  have h_step_hyp_4056 : 1 - (v 0 + v 1) / v 1 ≠ 0 := by
    intro h; rw [h, map_zero] at h1t; exact zero_ne_one h1t
  have hy : v 0 / v 3 = (-1) * (v 1 / v 3 * (1 - (v 0 + v 1) / v 1)) := by
    field_simp; ring
  have hh : (v 0 + v 1) / v 3 = v 1 / v 3 * ((v 0 + v 1) / v 1) := by
    field_simp
  have h_sum_hyp_8 := combinatorics_graph_le_lem_690 D w δ hδ h2 (v 1 / v 3) ((v 0 + v 1) / v 1) hg matrix_linear_exists_lem_1318 hwt h_step_hyp_4056
  rw [← hy, ← hh] at h_sum_hyp_8
  have hmax := combinatorics_graph_eq_lem_6202 w ((1 - (v 0 + v 1) / v 1) * combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 3))
    (-((v 0 + v 1) / v 1 * combinatoricsGraphDef_306 D δ (v 1 / v 3) ((v 0 + v 1) / v 3))) (w (artinGaloisDef_26 D (v 1 / v 3)))
    (by rwa [sub_neg_eq_add])
  rw [w.map_mul, h1t, one_mul, Valuation.map_neg] at hmax
  have e1 : (v ∘ Equiv.swap 0 2) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : (v ∘ Equiv.swap 0 2) 2 = v 0 := by simp
  have matrix_linear_eq_lem_9940 : (v ∘ Equiv.swap 0 2) 3 = v 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, (v ∘ Equiv.swap 0 2) i = ∏ i, v i := Equiv.prod_comp (Equiv.swap 0 2) v
  have hjk : det_deriv_eq_lem_6 D w δ (v ∘ Equiv.swap 0 2) =
      w ((∏ i, v i) / v 3 ^ 4) * w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 3)) ^ 7 := by
    unfold det_deriv_eq_lem_6
    rw [mvpoly_poly_tot_deg_le_lem_206, combinatorics_graph_eq_lem_5604, ← h3, e1, e2, matrix_linear_eq_lem_9940, w.map_mul, w.map_div, w.map_pow, w.map_pow,
      mul_div_right_comm]
  have hjs : prodDef_92 D w δ v = w ((∏ i, v i) / v 3 ^ 4) *
      w ((v 0 + v 1) / v 1 * combinatoricsGraphDef_306 D δ (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 7 := by
    unfold prodDef_92 combinatoricsGraphDef_558
    rw [ite_cond_eq_true _ _ (eq_true hN), ← h3, ← w.map_pow (v 3), ← w.map_mul, ← w.map_pow,
      ← w.map_mul]
    congr 1
    field_simp
  have hP : w ((∏ i, v i) / v 3 ^ 4) * w (artinGaloisDef_26 D (v 1 / v 3)) ^ 7 ≤ tensor_liouville_eq_lem D w v := by
    have coreArithmeticDef_2274 : (∏ i, v i) / v 3 ^ 4 * artinGaloisDef_26 D (v 1 / v 3) ^ 7 =
        (v 0 / v 3) * (v 2 / v 3) * (v 1 * v 3 * artinGaloisDef_26 D (v 1 / v 3) ^ 7 / v 3 ^ 2) := by
      rw [Fin.prod_univ_four]; field_simp
    have h0 : w (v 0 / v 3) ≤ 1 := by rw [w.map_div]; exact (div_le_one₀ h_le_hyp_6996).mpr (hle 0)
    have h2' : w (v 2 / v 3) ≤ 1 := by rw [w.map_div]; exact (div_le_one₀ h_le_hyp_6996).mpr (hle 2)
    calc w ((∏ i, v i) / v 3 ^ 4) * w (artinGaloisDef_26 D (v 1 / v 3)) ^ 7
        = w (v 0 / v 3) * w (v 2 / v 3) * pp D w v 1 3 := by
          unfold pp
          rw [← h3, ← w.map_pow, ← w.map_mul, coreArithmeticDef_2274, w.map_mul, w.map_mul,
            w.map_div (v 1 * v 3 * artinGaloisDef_26 D (v 1 / v 3) ^ 7), w.map_pow]
      _ ≤ pp D w v 1 3 := mul_le_of_le_one_left' (mul_le_one' h0 h2')
      _ ≤ tensor_liouville_eq_lem D w v := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
          (Finset.mem_univ (1, 3))
  rw [hjk, hjs]
  exact combinatorics_graph_eq_lem_396 _ _ _ _ _ hmax hP

theorem combinatorics_graph_le_lem_1902 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (h1 : 1 + h ≠ 0) (hlt : w h < 1) :
    w (combinatoricsGraphDef_306 D δ g (-(1 + h))) ≤ max (w h * w (combinatoricsGraphDef_306 D δ g h)) (w (artinGaloisDef_26 D g)) := by
  obtain ⟨hA, -⟩ := combinatorics_graph_le_lem_2386 D w δ hδ h2 g (1 + h) hg h1
  have hB := combinatorics_graph_le_lem_904 D w δ hδ h2 g h hg hh h1
  rw [max_eq_left hlt.le, one_mul] at hB
  have hy : w (1 + h) = 1 := w.map_one_add_of_lt hlt
  have h_step_hyp_25694 : w (combinatoricsGraphDef_306 D δ g (1 + h)) ≤ max (w h * w (combinatoricsGraphDef_306 D δ g h)) (w (artinGaloisDef_26 D g)) := by
    have e : (1 + h) * combinatoricsGraphDef_306 D δ g (1 + h) =
        ((1 + h) * combinatoricsGraphDef_306 D δ g (1 + h) - h * combinatoricsGraphDef_306 D δ g h) + h * combinatoricsGraphDef_306 D δ g h := by ring
    have hm := w.map_add ((1 + h) * combinatoricsGraphDef_306 D δ g (1 + h) - h * combinatoricsGraphDef_306 D δ g h) (h * combinatoricsGraphDef_306 D δ g h)
    rw [← e, w.map_mul, hy, one_mul, w.map_mul h] at hm
    exact hm.trans (max_le (hB.trans (le_max_right _ _)) (le_max_left _ _))
  have e2 : combinatoricsGraphDef_306 D δ g (-(1 + h)) =
      (combinatoricsGraphDef_306 D δ g (-(1 + h)) - combinatoricsGraphDef_306 D δ g (1 + h)) + combinatoricsGraphDef_306 D δ g (1 + h) := by ring
  rw [e2]
  exact (w.map_add _ _).trans (max_le (hA.trans (le_max_right _ _)) h_step_hyp_25694)

theorem combinatorics_graph_le_lem_1848 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (core_arithmetic_eq_lem_15176 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D v) (hN : MatrixLinearExpansionNs D w v) (h3 : w (v 3) = norm_le_lem w v) :
    det_deriv_eq_lem_6 D w δ v ≤ max (tensor_liouville_eq_lem D w v) (prodDef_92 D w δ v) := by
  have coeff_ne_zero_of_val_lem := core_arithmetic_eq_lem_15176.ne
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using core_arithmetic_eq_lem_15176.eq
  have hle : ∀ i, w (v i) ≤ norm_le_lem w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hn : norm_le_lem w v ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem 3)
  have hpos : ∀ k : ℕ, 0 < norm_le_lem w v ^ k := fun k => zero_lt_iff.2 (pow_ne_zero k hn)
  have polynomial_rings_eq_lem_496 : v 0 + v 1 ≠ 0 := core_arithmetic_eq_lem_15176.off 0 1 (by decide)
  set h := (v 0 + v 1) / v 3 with h_step_hyp_50860
  set g := v 1 / v 3 with h_step_hyp_32964
  have hh : h ≠ 0 := div_ne_zero polynomial_rings_eq_lem_496 (coeff_ne_zero_of_val_lem 3)
  have hg : g ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have heq : v 2 / v 3 = -(1 + h) := by
    rw [h_step_hyp_50860]; field_simp [coeff_ne_zero_of_val_lem 3]; linear_combination hsum
  have h1 : 1 + h ≠ 0 := by
    intro h0; apply div_ne_zero (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3); rw [heq, h0, neg_zero]
  have hlt : w h < 1 := by
    rw [h_step_hyp_50860, w.map_div, div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem 3)))]
    exact hN.2.2
  have matrix_eq_zero_lem_168 := combinatorics_graph_le_lem_1902 D w δ hδ h2 g h hg hh h1 hlt
  set P := ∏ i, v i with h_step_hyp_38260
  unfold det_deriv_eq_lem_6
  rw [← h_step_hyp_32964, heq, div_le_iff₀ (hpos 4)]
  rcases le_max_iff.1 matrix_eq_zero_lem_168 with h_eq_hyp_1068 | h_eq_hyp_5164
  ·
    have coreArithmeticDef_1900 : combinatoricsGraphDef_558 D δ v = h * combinatoricsGraphDef_306 D δ g h / v 1 := by
      unfold combinatoricsGraphDef_558; rw [← h_step_hyp_32964, h_step_hyp_50860]; ring
    have hjs : prodDef_92 D w δ v = w (P * (h * combinatoricsGraphDef_306 D δ g h / v 1) ^ 7) * norm_le_lem w v ^ 3 := by
      unfold prodDef_92; rw [if_pos hN, coreArithmeticDef_1900]
    have e1 : P * (h * combinatoricsGraphDef_306 D δ g h) ^ 7 = P * (h * combinatoricsGraphDef_306 D δ g h / v 1) ^ 7 * v 1 ^ 7 := by
      field_simp [coeff_ne_zero_of_val_lem 1]
    calc w (P * combinatoricsGraphDef_306 D δ g (-(1 + h)) ^ 7) = w P * w (combinatoricsGraphDef_306 D δ g (-(1 + h))) ^ 7 := by
          rw [w.map_mul, w.map_pow]
      _ ≤ w P * (w h * w (combinatoricsGraphDef_306 D δ g h)) ^ 7 :=
          mul_le_mul_right (pow_le_pow_left₀ zero_le h_eq_hyp_1068 7) _
      _ = w (P * (h * combinatoricsGraphDef_306 D δ g h / v 1) ^ 7) * w (v 1) ^ 7 := by
          rw [← w.map_mul h, ← w.map_pow, ← w.map_mul, e1, w.map_mul, w.map_pow]
      _ ≤ w (P * (h * combinatoricsGraphDef_306 D δ g h / v 1) ^ 7) * norm_le_lem w v ^ 7 :=
          mul_le_mul_right (pow_le_pow_left₀ zero_le (hle 1) 7) _
      _ = prodDef_92 D w δ v * norm_le_lem w v ^ 4 := by rw [hjs, mul_assoc, ← pow_add]
      _ ≤ max (tensor_liouville_eq_lem D w v) (prodDef_92 D w δ v) * norm_le_lem w v ^ 4 := mul_le_mul_left (le_max_right _ _) _
  ·
    have hpp : pp D w v 1 3 ≤ tensor_liouville_eq_lem D w v :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (1, 3))
    have matrix_linear_eq_lem_662 : pp D w v 1 3 * norm_le_lem w v ^ 4 = w (v 1) * w (v 3) * w (artinGaloisDef_26 D g) ^ 7 * norm_le_lem w v ^ 2 := by
      unfold pp
      rw [← h_step_hyp_32964, w.map_mul, w.map_mul, w.map_pow, div_mul_eq_mul_div, mul_div_assoc]
      have : norm_le_lem w v ^ 4 / norm_le_lem w v ^ 2 = norm_le_lem w v ^ 2 := by
        rw [div_eq_iff (pow_ne_zero 2 hn), ← pow_add]
      rw [this]
    calc w (P * combinatoricsGraphDef_306 D δ g (-(1 + h)) ^ 7) = w P * w (combinatoricsGraphDef_306 D δ g (-(1 + h))) ^ 7 := by
          rw [w.map_mul, w.map_pow]
      _ ≤ w P * w (artinGaloisDef_26 D g) ^ 7 := mul_le_mul_right (pow_le_pow_left₀ zero_le h_eq_hyp_5164 7) _
      _ = w (v 1) * w (v 3) * w (artinGaloisDef_26 D g) ^ 7 * (w (v 0) * w (v 2)) := by
          rw [h_step_hyp_38260, Fin.prod_univ_four, w.map_mul, w.map_mul, w.map_mul]; ac_rfl
      _ ≤ w (v 1) * w (v 3) * w (artinGaloisDef_26 D g) ^ 7 * (norm_le_lem w v * norm_le_lem w v) :=
          mul_le_mul_right (mul_le_mul' (hle 0) (hle 2)) _
      _ = pp D w v 1 3 * norm_le_lem w v ^ 4 := by rw [matrix_linear_eq_lem_662, sq]
      _ ≤ max (tensor_liouville_eq_lem D w v) (prodDef_92 D w δ v) * norm_le_lem w v ^ 4 :=
          mul_le_mul_left (hpp.trans (le_max_left _ _)) _

theorem combinatorics_graph_le_lem_2504 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (h1 : w (x - y) ≤ M) (h2 : w y ≤ M) : w x ≤ M := by
  have := w.map_add_le h1 h2
  simpa using this

theorem combinatorics_graph_le_lem_306 {F : Type} [Field F] (w : Valuation F Γ) {a b c : F} {M : Γ}
    (ha : w a ≤ M) (hb : w b ≤ M) (hc : w c ≤ M) : w (a + b + c) ≤ M :=
  w.map_add_le (w.map_add_le ha hb) hc

theorem combinatorics_graph_le_lem_2600 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : w x ≤ w y) : w (x / y) ≤ 1 := by
  have hy' : w y ≠ 0 := (Valuation.ne_zero_iff w).mpr hy
  rw [map_div₀, div_eq_mul_inv]
  calc w x * (w y)⁻¹ ≤ w y * (w y)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hy'

theorem combinatorics_graph_le_lem_250 {F : Type} [Field F] (w : Valuation F Γ) (x c : F) (hc : w c ≤ 1) :
    w (x * c) ≤ w x := by
  rw [map_mul]
  exact mul_le_of_le_one_right' hc

theorem combinatorics_graph_le_lem_2656 {F : Type} [Field F] (w : Valuation F Γ) (P x y : F)
    (h : w x ≤ w y) : w (P * x ^ 7) ≤ w (P * y ^ 7) := by
  rw [map_mul, map_mul, map_pow, map_pow]
  gcongr

theorem combinatorics_graph_le_lem_1254 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (h1 : 1 + h ≠ 0) (hlt : w h < 1) :
    w (combinatoricsGraphDef_306 D δ g (-(1 + h))) ≤ max (w (h * combinatoricsGraphDef_306 D δ g h)) (w (artinGaloisDef_26 D g)) := by
  have hA := (combinatorics_graph_le_lem_2386 D w δ hδ h2 g (1 + h) hg h1).1
  have hB := combinatorics_graph_le_lem_904 D w δ hδ h2 g h hg hh h1
  rw [max_eq_left hlt.le, one_mul] at hB
  have hu : w (1 + h) = 1 := Valuation.map_one_add_of_lt w hlt
  have e1 : w (combinatoricsGraphDef_306 D δ g (1 + h)) ≤ max (w (h * combinatoricsGraphDef_306 D δ g h)) (w (artinGaloisDef_26 D g)) := by
    have := combinatorics_graph_le_lem_2504 w (x := (1 + h) * combinatoricsGraphDef_306 D δ g (1 + h)) (y := h * combinatoricsGraphDef_306 D δ g h)
      (hB.trans (le_max_right _ _)) (le_max_left _ _)
    rwa [map_mul, hu, one_mul] at this
  exact combinatorics_graph_le_lem_2504 w (hA.trans (le_max_right _ _)) e1

theorem combinatorics_graph_le_lem_408 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (ht : w (h / g) < 1) :
    w (combinatoricsGraphDef_306 D δ h (-(g * (1 - h / g)))) ≤ max (w (combinatoricsGraphDef_306 D δ g h)) (w (artinGaloisDef_26 D h)) := by
  set M := max (w (combinatoricsGraphDef_306 D δ g h)) (w (artinGaloisDef_26 D h)) with h_step_hyp_22732
  set t := h / g with h_step_hyp_45322
  have hM : w (artinGaloisDef_26 D h) ≤ M := le_max_right _ _
  have matrix_eq_zero_lem_168 : w (combinatoricsGraphDef_306 D δ h g) ≤ M := by
    rw [combinatorics_graph_eq_lem_2576, Valuation.map_neg]
    exact le_max_left _ _
  have matrix_linear_exists_lem_1318 : t ≠ 0 := div_ne_zero hh hg
  have hnt : w (-t) < 1 := by rwa [Valuation.map_neg]
  have hu : w (1 + -t) = 1 := Valuation.map_one_add_of_lt w hnt
  have h1t : 1 + -t ≠ 0 := by
    intro e
    rw [e, map_zero] at hu
    exact zero_ne_one hu
  have h_mvpoly_poly_hyp_20 : 1 - t ≠ 0 := by rwa [sub_eq_add_neg]
  have h_step_hyp_8248 : w (combinatoricsGraphDef_306 D δ h g⁻¹) ≤ M := by
    have c := combinatorics_graph_le_lem_1132 D w δ hδ h2 h g g⁻¹ hh hg (inv_ne_zero hg)
    rw [mul_inv_cancel₀ hg] at c
    have a1 := (combinatorics_graph_le_lem_2386 D w δ hδ h2 h 1 hh one_ne_zero).2
    have e : combinatoricsGraphDef_306 D δ h g⁻¹ =
        combinatoricsGraphDef_306 D δ h 1 - combinatoricsGraphDef_306 D δ h g - (combinatoricsGraphDef_306 D δ h 1 - combinatoricsGraphDef_306 D δ h g - combinatoricsGraphDef_306 D δ h g⁻¹) := by ring
    rw [e]
    exact w.map_sub_le (w.map_sub_le (a1.trans hM) matrix_eq_zero_lem_168) (c.trans hM)
  have eT : w (combinatoricsGraphDef_306 D δ h t) ≤ M := by
    have c := combinatorics_graph_le_lem_1132 D w δ hδ h2 h h g⁻¹ hh hh (inv_ne_zero hg)
    rw [combinatorics_graph_eq_zero_lem_328, sub_zero, ← div_eq_mul_inv] at c
    exact combinatorics_graph_le_lem_2504 w (c.trans hM) h_step_hyp_8248
  have h_step_hyp_29014 : w (combinatoricsGraphDef_306 D δ h (-t)) ≤ M :=
    combinatorics_graph_le_lem_2504 w (((combinatorics_graph_le_lem_2386 D w δ hδ h2 h t hh matrix_linear_exists_lem_1318).1).trans hM) eT
  have h_step_hyp_55436 : w (combinatoricsGraphDef_306 D δ h (1 + -t)) ≤ M := by
    have b := combinatorics_graph_le_lem_904 D w δ hδ h2 h (-t) hh (neg_ne_zero.mpr matrix_linear_exists_lem_1318) h1t
    rw [max_eq_left hnt.le, one_mul] at b
    have hy : w (-t * combinatoricsGraphDef_306 D δ h (-t)) ≤ M := by
      rw [map_mul]
      exact (mul_le_of_le_one_left' hnt.le).trans h_step_hyp_29014
    have := combinatorics_graph_le_lem_2504 w (b.trans hM) hy
    rwa [map_mul, hu, one_mul] at this
  have h_le_hyp_10430 : w (combinatoricsGraphDef_306 D δ h (g * (1 - t))) ≤ M := by
    have c := combinatorics_graph_le_lem_1132 D w δ hδ h2 h g (1 - t) hh hg h_mvpoly_poly_hyp_20
    have e : combinatoricsGraphDef_306 D δ h (g * (1 - t)) = (combinatoricsGraphDef_306 D δ h (g * (1 - t)) - combinatoricsGraphDef_306 D δ h g - combinatoricsGraphDef_306 D δ h (1 - t)) +
        combinatoricsGraphDef_306 D δ h g + combinatoricsGraphDef_306 D δ h (1 - t) := by ring
    rw [e]
    refine combinatorics_graph_le_lem_306 w (c.trans hM) matrix_eq_zero_lem_168 ?_
    rwa [sub_eq_add_neg]
  exact combinatorics_graph_le_lem_2504 w
    (((combinatorics_graph_le_lem_2386 D w δ hδ h2 h (g * (1 - t)) hh (mul_ne_zero hg h_mvpoly_poly_hyp_20)).1).trans hM) h_le_hyp_10430

theorem combinatorics_graph_le_lem_442 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (core_arithmetic_eq_lem_15176 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D v) (hN : MatrixLinearExpansionNs D w v) (h3 : w (v 3) = norm_le_lem w v) :
    det_deriv_eq_lem_6 D w δ (v ∘ Equiv.swap 0 1) ≤ max (tensor_liouville_eq_lem D w v) (prodDef_92 D w δ v) := by
  have h_le_hyp_10858 : v 3 ≠ 0 := core_arithmetic_eq_lem_15176.ne 3
  have h_step_hyp_48100 : v 1 ≠ 0 := core_arithmetic_eq_lem_15176.ne 1
  have h_step_hyp_49946 : v 0 ≠ 0 := core_arithmetic_eq_lem_15176.ne 0
  have h_le_hyp_11598 : v 2 ≠ 0 := core_arithmetic_eq_lem_15176.ne 2
  have polynomial_rings_eq_lem_496 : v 0 + v 1 ≠ 0 := core_arithmetic_eq_lem_15176.off 0 1 (by decide)
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using core_arithmetic_eq_lem_15176.eq
  have hN' := hN
  unfold MatrixLinearExpansionNs at hN'
  obtain ⟨-, hb1, h_mem_hyp_4052⟩ := hN'
  have hle : ∀ i, w (v i) ≤ w (v 3) := fun i => by
    rw [h3]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have q0 : w (v 0 / v 3) ≤ 1 := combinatorics_graph_le_lem_2600 w h_le_hyp_10858 (hle 0)
  have witt_subspace_eq_lem_336 : w (v 1 / v 3) ≤ 1 := combinatorics_graph_le_lem_2600 w h_le_hyp_10858 (hle 1)
  have core_arithmetic_exists_lem_182 : w (v 2 / v 3) ≤ 1 := combinatorics_graph_le_lem_2600 w h_le_hyp_10858 (hle 2)
  have hep : ∀ i j, pp D w v i j ≤ tensor_liouville_eq_lem D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hpp : ∀ i j, pp D w v i j = w (v i * v j * artinGaloisDef_26 D (v i / v j) ^ 7 / v 3 ^ 2) := by
    intro i j
    unfold pp
    rw [← h3, ← map_pow, ← map_div₀]
  set P : F := v 0 * v 1 * v 2 * v 3 / v 3 ^ 4 with hP
  set h : F := (v 0 + v 1) / v 3 with h_step_hyp_46598
  set g : F := v 1 / v 3 with h_step_hyp_50890
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := div_ne_zero polynomial_rings_eq_lem_496 h_le_hyp_10858
  have hg0 : g ≠ 0 := div_ne_zero h_step_hyp_48100 h_le_hyp_10858
  have h_step_hyp_60428 : w h < 1 := by
    rw [h_step_hyp_46598, map_div₀]
    have h_log_le_hyp_782 : (0 : Γ) < w (v 3) := by
      rw [zero_lt_iff]
      exact (Valuation.ne_zero_iff w).mpr h_le_hyp_10858
    exact (div_lt_one₀ h_log_le_hyp_782).mpr h_mem_hyp_4052
  have core_arithmetic_prop_lem_1342 : w (h / g) < 1 := by
    have e : h / g = (v 0 + v 1) / v 1 := by
      rw [h_step_hyp_46598, h_step_hyp_50890]
      field_simp
    rw [e, map_div₀]
    have hv1 : (0 : Γ) < w (v 1) := by
      rw [zero_lt_iff]
      exact (Valuation.ne_zero_iff w).mpr h_step_hyp_48100
    exact (div_lt_one₀ hv1).mpr hb1
  have hk : v 2 / v 3 = -(1 + h) := by
    have e : v 2 = -(v 3 + (v 0 + v 1)) := by linear_combination hsum
    rw [e, h_step_hyp_46598, neg_div, add_div, div_self h_le_hyp_10858]
  have hg' : v 0 / v 3 = -(g * (1 - h / g)) := by
    rw [h_step_hyp_46598, h_step_hyp_50890]
    field_simp
    ring
  have h_step_hyp_14892 : 1 + h ≠ 0 := by
    rw [← neg_ne_zero, ← hk]
    exact div_ne_zero h_le_hyp_11598 h_le_hyp_10858
  have hX : w (combinatoricsGraphDef_306 D δ (v 0 / v 3) (v 2 / v 3)) ≤
      max (w (h * combinatoricsGraphDef_306 D δ g h)) (max (w (D h)) (w (artinGaloisDef_26 D (v 0 / v 3)))) := by
    have s1 := combinatorics_graph_le_lem_1254 D w δ hδ h2 (v 0 / v 3) h (div_ne_zero h_step_hyp_49946 h_le_hyp_10858) infPlaceFinPlaceDiscrDef h_step_hyp_14892 h_step_hyp_60428
    rw [← hk] at s1
    have s2 := combinatorics_graph_le_lem_408 D w δ hδ h2 g h hg0 infPlaceFinPlaceDiscrDef core_arithmetic_prop_lem_1342
    rw [← hg'] at s2
    have witt_subspace_eq_lem_2272 : w (h * combinatoricsGraphDef_306 D δ (v 0 / v 3) h) ≤ max (w (h * combinatoricsGraphDef_306 D δ g h)) (w (D h)) := by
      have coreArithmeticDef_430 : D h = h * artinGaloisDef_26 D h := by
        unfold artinGaloisDef_26
        field_simp
      rw [map_mul, combinatorics_graph_eq_lem_2576, Valuation.map_neg, coreArithmeticDef_430, map_mul, map_mul]
      rcases le_max_iff.mp s2 with c | c
      · exact le_max_of_le_left (by gcongr)
      · exact le_max_of_le_right (by gcongr)
    refine s1.trans (max_le ?_ (le_max_of_le_right (le_max_right _ _)))
    exact witt_subspace_eq_lem_2272.trans (max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)))
  have h_eq_hyp_6942 : w (D h) ≤
      max (w (v 0 / v 3 * artinGaloisDef_26 D (v 0 / v 3))) (w (v 1 / v 3 * artinGaloisDef_26 D (v 1 / v 3))) := by
    have e : D h = v 0 / v 3 * artinGaloisDef_26 D (v 0 / v 3) + v 1 / v 3 * artinGaloisDef_26 D (v 1 / v 3) := by
      unfold artinGaloisDef_26
      rw [h_step_hyp_46598, add_div, map_add]
      field_simp
    rw [e]
    exact w.map_add _ _
  have hjk : det_deriv_eq_lem_6 D w δ (v ∘ Equiv.swap 0 1) = w (P * combinatoricsGraphDef_306 D δ (v 0 / v 3) (v 2 / v 3) ^ 7) := by
    have s0 : (Equiv.swap (0 : Fin 4) 1) 0 = 1 := by decide
    have s1 : (Equiv.swap (0 : Fin 4) 1) 1 = 0 := by decide
    have s2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
    have witt_subspace_eq_lem_2272 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
    unfold det_deriv_eq_lem_6
    rw [combinatorics_graph_eq_lem_5604, ← h3, ← map_pow, ← map_div₀]
    simp only [Function.comp_apply, s0, s1, s2, witt_subspace_eq_lem_2272, Fin.prod_univ_four]
    congr 1
    rw [hP]
    field_simp
  have hjs : prodDef_92 D w δ v = w (v 0 * v 1 * v 2 * v 3 * combinatoricsGraphDef_558 D δ v ^ 7 * v 3 ^ 3) := by
    unfold prodDef_92
    simp only [hN, ↓reduceIte]
    rw [← h3, ← map_pow, ← map_mul, Fin.prod_univ_four]
  rw [hjk, hjs]
  have c1 : w (P * (h * combinatoricsGraphDef_306 D δ g h) ^ 7) ≤ w (v 0 * v 1 * v 2 * v 3 * combinatoricsGraphDef_558 D δ v ^ 7 * v 3 ^ 3) := by
    have e : P * (h * combinatoricsGraphDef_306 D δ g h) ^ 7 =
        v 0 * v 1 * v 2 * v 3 * combinatoricsGraphDef_558 D δ v ^ 7 * v 3 ^ 3 * (v 1 / v 3) ^ 7 := by
      unfold combinatoricsGraphDef_558
      rw [hP, h_step_hyp_46598, h_step_hyp_50890]
      field_simp
    rw [e]
    exact combinatorics_graph_le_lem_250 w _ _ (by rw [map_pow]; exact pow_le_one' witt_subspace_eq_lem_336 7)
  have matrix_linear_eq_lem_12938 : w (P * artinGaloisDef_26 D (v 0 / v 3) ^ 7) ≤ tensor_liouville_eq_lem D w v := by
    have e : P * artinGaloisDef_26 D (v 0 / v 3) ^ 7 =
        v 0 * v 3 * artinGaloisDef_26 D (v 0 / v 3) ^ 7 / v 3 ^ 2 * (v 1 / v 3 * (v 2 / v 3)) := by
      rw [hP]
      field_simp
    rw [e]
    refine (combinatorics_graph_le_lem_250 w _ _ ?_).trans ((hpp 0 3).symm.le.trans (hep 0 3))
    rw [map_mul]
    exact mul_le_one' witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  have h_step_hyp_53424 : w (P * (v 0 / v 3 * artinGaloisDef_26 D (v 0 / v 3)) ^ 7) ≤ tensor_liouville_eq_lem D w v := by
    have e : P * (v 0 / v 3 * artinGaloisDef_26 D (v 0 / v 3)) ^ 7 =
        v 0 * v 3 * artinGaloisDef_26 D (v 0 / v 3) ^ 7 / v 3 ^ 2 *
          (v 1 / v 3 * (v 2 / v 3) * (v 0 / v 3) ^ 7) := by
      rw [hP]
      field_simp
    rw [e]
    refine (combinatorics_graph_le_lem_250 w _ _ ?_).trans ((hpp 0 3).symm.le.trans (hep 0 3))
    rw [map_mul, map_mul, map_pow]
    exact mul_le_one' (mul_le_one' witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182) (pow_le_one' q0 7)
  have h_step_hyp_43526 : w (P * (v 1 / v 3 * artinGaloisDef_26 D (v 1 / v 3)) ^ 7) ≤ tensor_liouville_eq_lem D w v := by
    have e : P * (v 1 / v 3 * artinGaloisDef_26 D (v 1 / v 3)) ^ 7 =
        v 1 * v 3 * artinGaloisDef_26 D (v 1 / v 3) ^ 7 / v 3 ^ 2 *
          (v 0 / v 3 * (v 2 / v 3) * (v 1 / v 3) ^ 7) := by
      rw [hP]
      field_simp
    rw [e]
    refine (combinatorics_graph_le_lem_250 w _ _ ?_).trans ((hpp 1 3).symm.le.trans (hep 1 3))
    rw [map_mul, map_mul, map_pow]
    exact mul_le_one' (mul_le_one' q0 core_arithmetic_exists_lem_182) (pow_le_one' witt_subspace_eq_lem_336 7)
  rcases le_max_iff.mp hX with c | c
  · exact le_max_of_le_right ((combinatorics_graph_le_lem_2656 w P _ _ c).trans c1)
  rcases le_max_iff.mp c with c | c
  · rcases le_max_iff.mp (c.trans h_eq_hyp_6942) with c' | c'
    · exact le_max_of_le_left ((combinatorics_graph_le_lem_2656 w P _ _ c').trans h_step_hyp_53424)
    · exact le_max_of_le_left ((combinatorics_graph_le_lem_2656 w P _ _ c').trans h_step_hyp_43526)
  · exact le_max_of_le_left ((combinatorics_graph_le_lem_2656 w P _ _ c).trans matrix_linear_eq_lem_12938)

theorem combinatorics_graph_le_lem_3142 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ)
    (h2 : (2 : F) ≠ 0) (g k x r : F) (hg : g ≠ 0) (hk : k ≠ 0) (hx : x ≠ 0) (hr : r ≠ 0)
    (hxr : x * r = 1) :
    w (combinatoricsGraphDef_306 D δ (g * r) (k * r) - (combinatoricsGraphDef_306 D δ g k - combinatoricsGraphDef_306 D δ g x - combinatoricsGraphDef_306 D δ x k)) ≤
      max (max (w (artinGaloisDef_26 D (g * r))) (w (artinGaloisDef_26 D k))) (max (w (artinGaloisDef_26 D r)) (w (artinGaloisDef_26 D g))) := by
  have hgr : g * r ≠ 0 := mul_ne_zero hg hr
  have e1 := combinatorics_graph_le_lem_1132 D w δ hδ h2 (g * r) k r hgr hk hr
  have e2 := combinatorics_graph_le_lem_1132 D w δ hδ h2 k g r hk hg hr
  have matrix_linear_eq_lem_9940 := combinatorics_graph_le_lem_1132 D w δ hδ h2 r g r hr hg hr
  have matrix_linear_eq_lem_662 := combinatorics_graph_le_lem_1132 D w δ hδ h2 g x r hg hx hr
  have matrix_linear_eq_lem_8308 := combinatorics_graph_le_lem_1132 D w δ hδ h2 k x r hk hx hr
  have polynomial_rings_le_lem_1128 := (combinatorics_graph_le_lem_2386 D w δ hδ h2 g 1 hg one_ne_zero).2
  have polynomial_rings_le_lem_1056 := (combinatorics_graph_le_lem_2386 D w δ hδ h2 k 1 hk one_ne_zero).2
  rw [hxr] at matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308
  have key : combinatoricsGraphDef_306 D δ (g * r) (k * r) - (combinatoricsGraphDef_306 D δ g k - combinatoricsGraphDef_306 D δ g x - combinatoricsGraphDef_306 D δ x k) =
      (combinatoricsGraphDef_306 D δ (g * r) (k * r) - combinatoricsGraphDef_306 D δ (g * r) k - combinatoricsGraphDef_306 D δ (g * r) r)
      - (combinatoricsGraphDef_306 D δ k (g * r) - combinatoricsGraphDef_306 D δ k g - combinatoricsGraphDef_306 D δ k r)
      + (combinatoricsGraphDef_306 D δ k 1 - combinatoricsGraphDef_306 D δ k x - combinatoricsGraphDef_306 D δ k r)
      - (combinatoricsGraphDef_306 D δ r (g * r) - combinatoricsGraphDef_306 D δ r g - combinatoricsGraphDef_306 D δ r r)
      - (combinatoricsGraphDef_306 D δ g 1 - combinatoricsGraphDef_306 D δ g x - combinatoricsGraphDef_306 D δ g r) + combinatoricsGraphDef_306 D δ g 1 - combinatoricsGraphDef_306 D δ k 1 := by
    have s1 := combinatorics_graph_eq_lem_2576 D δ (g * r) k
    have s2 := combinatorics_graph_eq_lem_2576 D δ (g * r) r
    have witt_subspace_eq_lem_2272 := combinatorics_graph_eq_lem_2576 D δ k g
    have witt_subspace_eq_lem_3180 := combinatorics_graph_eq_lem_2576 D δ k x
    have witt_subspace_le_lem_560 := combinatorics_graph_eq_zero_lem_328 D δ r
    have core_arithmetic_eq_lem_5898 := combinatorics_graph_eq_lem_2576 D δ r g
    linear_combination s1 + s2 - core_arithmetic_eq_lem_5898 - witt_subspace_eq_lem_2272 + witt_subspace_eq_lem_3180 - witt_subspace_le_lem_560
  rw [key]
  refine w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_sub_le (w.map_add_le
    (w.map_sub_le ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact e1.trans (le_max_of_le_left (le_max_left _ _))
  · exact e2.trans (le_max_of_le_left (le_max_right _ _))
  · exact matrix_linear_eq_lem_8308.trans (le_max_of_le_left (le_max_right _ _))
  · exact matrix_linear_eq_lem_9940.trans (le_max_of_le_right (le_max_left _ _))
  · exact matrix_linear_eq_lem_662.trans (le_max_of_le_right (le_max_right _ _))
  · exact polynomial_rings_le_lem_1128.trans (le_max_of_le_right (le_max_right _ _))
  · exact polynomial_rings_le_lem_1056.trans (le_max_of_le_left (le_max_right _ _))

theorem combinatorics_graph_le_lem_510 (X Y N : Γ) (hN : N ≠ 0) (hY : Y ≤ N ^ 2) :
    X * Y / N ^ 4 ≤ X / N ^ 2 := by
  calc X * Y / N ^ 4 ≤ X * N ^ 2 / N ^ 4 := by
        simp only [div_eq_mul_inv]
        exact mul_le_mul' (mul_le_mul' le_rfl hY) le_rfl
    _ = X / N ^ 2 := by
        rw [show N ^ 4 = N ^ 2 * N ^ 2 by rw [← pow_add],
          mul_div_mul_right _ _ (pow_ne_zero 2 hN)]

theorem prod_le_lem_198 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D v)
    (i j a b : Fin 4) (hp : ∏ l, v l = v i * v j * (v a * v b)) :
    w (∏ l, v l) * w (artinGaloisDef_26 D (v i / v j)) ^ 7 / norm_le_lem w v ^ 4 ≤ tensor_liouville_eq_lem D w v := by
  have hle : ∀ l, w (v l) ≤ norm_le_lem w v := fun l =>
    Finset.le_sup (f := fun l => w (v l)) (Finset.mem_univ l)
  have hN : norm_le_lem w v ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact core_arithmetic_eq_lem_15176.ne 0 ((Valuation.zero_iff w).1 (le_antisymm h0 zero_le))
  have hab : w (v a * v b) ≤ norm_le_lem w v ^ 2 := by
    rw [map_mul, sq]
    exact mul_le_mul' (hle a) (hle b)
  have h1 : w (∏ l, v l) * w (artinGaloisDef_26 D (v i / v j)) ^ 7 / norm_le_lem w v ^ 4 ≤ pp D w v i j := by
    unfold pp
    have hq : w (∏ l, v l) * w (artinGaloisDef_26 D (v i / v j)) ^ 7 =
        w (v i * v j * artinGaloisDef_26 D (v i / v j) ^ 7) * w (v a * v b) := by
      rw [hp]
      simp only [map_mul, map_pow]
      ac_rfl
    rw [hq]
    exact combinatorics_graph_le_lem_510 _ _ _ hN hab
  exact h1.trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
    (Finset.mem_univ (i, j)))

theorem combinatorics_graph_le_lem_714 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (core_arithmetic_eq_lem_15176 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D v) :
    det_deriv_eq_lem_6 D w δ (v ∘ Equiv.swap 0 3) ≤ max (tensor_liouville_eq_lem D w v) (max (det_deriv_eq_lem_6 D w δ v)
      (max (det_deriv_eq_lem_6 D w δ (v ∘ Equiv.swap 0 1)) (det_deriv_eq_lem_6 D w δ (v ∘ Equiv.swap 0 2)))) := by
  have coeff_ne_zero_of_val_lem := core_arithmetic_eq_lem_15176.ne
  have h0 := coeff_ne_zero_of_val_lem 0
  have h3 := coeff_ne_zero_of_val_lem 3
  have e1 : v 1 / v 0 = v 1 / v 3 * (v 3 / v 0) := by field_simp
  have e2 : v 2 / v 0 = v 2 / v 3 * (v 3 / v 0) := by field_simp
  have hxr : v 0 / v 3 * (v 3 / v 0) = 1 := by field_simp
  have hS := combinatorics_graph_le_lem_3142 D w δ hδ h2 (v 1 / v 3) (v 2 / v 3) (v 0 / v 3) (v 3 / v 0)
    (div_ne_zero (coeff_ne_zero_of_val_lem 1) h3) (div_ne_zero (coeff_ne_zero_of_val_lem 2) h3) (div_ne_zero h0 h3) (div_ne_zero h3 h0) hxr
  rw [← e1, ← e2] at hS
  set A := w (∏ l, v l)
  set N := norm_le_lem w v
  let f : Γ → Γ := fun t => A * t ^ 7 / N ^ 4
  have hf : Monotone f := fun s t hst => by
    simp only [f, div_eq_mul_inv]
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hst 7)) le_rfl
  have hjk : ∀ (σ : Perm (Fin 4)) (y : F),
      combinatoricsGraphDef_306 D δ ((v ∘ σ) 1 / (v ∘ σ) 3) ((v ∘ σ) 2 / (v ∘ σ) 3) = y →
      det_deriv_eq_lem_6 D w δ (v ∘ σ) = f (w y) := by
    intro σ y hy
    unfold det_deriv_eq_lem_6
    rw [hy, combinatorics_graph_eq_lem_5604, map_mul, map_pow]
    simp only [f, A, N]
    rw [show ∏ i, (v ∘ σ) i = ∏ i, v i from Equiv.prod_comp σ v]
  have prop_fld_68 := hjk (Equiv.swap 0 3) (combinatoricsGraphDef_306 D δ (v 1 / v 0) (v 2 / v 0)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  have ideal_zmod_eventually_lem := hjk 1 (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 2 / v 3)) (by simp)
  have mvpolyPolyDef_950 := hjk (Equiv.swap 0 1) (combinatoricsGraphDef_306 D δ (v 0 / v 3) (v 2 / v 3)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  have core_arithmetic_eq_lem_9840 := hjk (Equiv.swap 0 2) (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 3)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  simp only [Perm.coe_one, Function.comp_id] at ideal_zmod_eventually_lem
  rw [prop_fld_68, ideal_zmod_eventually_lem, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840]
  set T := combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 2 / v 3) - combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 3) -
    combinatoricsGraphDef_306 D δ (v 0 / v 3) (v 2 / v 3)
  have matrix_eq_zero_lem_168 : w (combinatoricsGraphDef_306 D δ (v 1 / v 0) (v 2 / v 0)) ≤
      max (max (max (w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 2 / v 3))) (w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 3))))
        (w (combinatoricsGraphDef_306 D δ (v 0 / v 3) (v 2 / v 3))))
      (max (max (w (artinGaloisDef_26 D (v 1 / v 0))) (w (artinGaloisDef_26 D (v 2 / v 3))))
        (max (w (artinGaloisDef_26 D (v 3 / v 0))) (w (artinGaloisDef_26 D (v 1 / v 3))))) := by
    calc w (combinatoricsGraphDef_306 D δ (v 1 / v 0) (v 2 / v 0))
        = w (T + (combinatoricsGraphDef_306 D δ (v 1 / v 0) (v 2 / v 0) - T)) := by ring_nf
      _ ≤ max (w T) (w (combinatoricsGraphDef_306 D δ (v 1 / v 0) (v 2 / v 0) - T)) := w.map_add _ _
      _ ≤ _ := max_le_max ((w.map_sub _ _).trans (max_le_max (w.map_sub _ _) le_rfl)) hS
  refine (hf matrix_eq_zero_lem_168).trans ?_
  simp only [hf.map_max]
  have hep : ∀ (i j a b : Fin 4), ∏ l, v l = v i * v j * (v a * v b) →
      f (w (artinGaloisDef_26 D (v i / v j))) ≤ tensor_liouville_eq_lem D w v := fun i j a b hp =>
    prod_le_lem_198 D w v core_arithmetic_eq_lem_15176 i j a b hp
  have mvpoly_poly_tot_deg_le_lem_206 := Fin.prod_univ_four v
  refine max_le (max_le (max_le ?_ ?_) ?_) (max_le (max_le ?_ ?_) (max_le ?_ ?_))
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · exact le_max_of_le_left (hep 1 0 2 3 (by rw [mvpoly_poly_tot_deg_le_lem_206]; ring))
  · exact le_max_of_le_left (hep 2 3 0 1 (by rw [mvpoly_poly_tot_deg_le_lem_206]; ring))
  · exact le_max_of_le_left (hep 3 0 1 2 (by rw [mvpoly_poly_tot_deg_le_lem_206]; ring))
  · exact le_max_of_le_left (hep 1 3 0 2 (by rw [mvpoly_poly_tot_deg_le_lem_206]; ring))

theorem combinatorics_graph_eq_lem_5798 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    matrixLinearDef_900 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [matrixLinearDef_900]

theorem combinatorics_graph_ne_zero_lem_450 {a b : Γ} (ha : a ≠ 0) (hab : a ≤ b) : matrixLinearDef_900 a ≤ matrixLinearDef_900 b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha) hab)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [combinatorics_graph_eq_lem_5798, combinatorics_graph_eq_lem_5798]
  exact Prod.Lex.monotone_fst_ofLex (WithZero.coe_le_coe.mp hab)

theorem combinatorics_graph_eq_lem_1544 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a * b) = matrixLinearDef_900 a + matrixLinearDef_900 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, combinatorics_graph_eq_lem_5798, combinatorics_graph_eq_lem_5798, combinatorics_graph_eq_lem_5798]
  rfl

theorem abs_eq_lem_1324 {a : Γ} (ha : a ≠ 0) (n : ℕ) : matrixLinearDef_900 (a ^ n) = n * matrixLinearDef_900 a := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, combinatorics_graph_eq_lem_5798]
    rfl
  | succ n ih =>
    rw [pow_succ, combinatorics_graph_eq_lem_1544 (pow_ne_zero n ha) ha, ih]
    push_cast; ring

theorem combinatorics_graph_le_lem_1138 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D v) (hN : MatrixLinearExpansionNs D w v) :
    combinatoricsGraphDef_342 D w δ v ≤ max (tensor_liouville_eq_lem D w v) (prodDef_92 D w δ v) ^ 14 := by
  set e := tensor_liouville_eq_lem D w v
  set j := prodDef_92 D w δ v
  set M := max e j
  have hA : norm_le_lem w v ≠ 0 := by
    have h0 : w (v 0) ≠ 0 := (map_ne_zero w).mpr (core_arithmetic_eq_lem_15176.ne 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h0)
      (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)))
  have hle : ∀ i, w (v i) ≤ norm_le_lem w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hs1 : matrix_linear_eq_of_mvpoly_poly_lem_4 w v ≤ 1 := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [div_eq_mul_inv, ← mul_inv_cancel₀ hA]
    exact mul_le_mul_left (le_trans (min_le_left _ _) (max_le (hle 0) (hle 1))) _
  have hbs : w (v 0 + v 1) / norm_le_lem w v ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w v := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_left (le_min ?_ ?_) _
    · exact le_trans hN.2.1.le (le_max_right _ _)
    · exact le_trans hN.2.2.le (le_max_right _ _)
  have h_mem_hyp_2276 : e ≤ M := le_max_left _ _
  have h_step_hyp_31540 : j ≤ M := le_max_right _ _
  have h_le_hyp_11278 : polynomial_rings_eq_lem_2 D w v ≤ M := le_trans hN.1.le h_mem_hyp_2276
  have artin_galois_eq_lem_7136 : matrix_linear_eq_of_mvpoly_poly_lem_4 w v * e ≤ M := le_trans (mul_le_of_le_one_left' hs1) h_mem_hyp_2276
  have h_step_hyp_27294 : M ^ 14 = (M ^ 2) ^ 7 := by rw [← pow_mul]
  have h2 : (w (v 0 + v 1) / norm_le_lem w v) ^ 7 * e ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 5 ≤ M ^ 2 := by
    by_cases hs0 : matrix_linear_eq_of_mvpoly_poly_lem_4 w v = 0
    · simp [hs0]
    · calc (w (v 0 + v 1) / norm_le_lem w v) ^ 7 * e ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 5
            ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 7 * e ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 5 := by
              rw [div_eq_mul_inv, div_eq_mul_inv (matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 7 * e ^ 2)]
              exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hbs 7) _) _
        _ = (matrix_linear_eq_of_mvpoly_poly_lem_4 w v * e) ^ 2 := by
              rw [div_eq_mul_inv, show matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 7 = matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 2 * matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 5 by rw [← pow_add],
                mul_pow]
              calc matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 2 * matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 5 * e ^ 2 * (matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 5)⁻¹
                  = matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 2 * e ^ 2 * (matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 5 * (matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 5)⁻¹) := by ac_rfl
                _ = matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 2 * e ^ 2 := by rw [mul_inv_cancel₀ (pow_ne_zero 5 hs0), mul_one]
        _ ≤ M ^ 2 := pow_le_pow_left' artin_galois_eq_lem_7136 2
  unfold combinatoricsGraphDef_342
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · rw [h_step_hyp_27294]; exact pow_le_pow_left' ((mul_le_mul' h_mem_hyp_2276 h_le_hyp_11278).trans_eq (pow_two M).symm) 7
  · rw [h_step_hyp_27294]; exact pow_le_pow_left' h2 7
  · calc (matrix_linear_eq_of_mvpoly_poly_lem_4 w v * e) ^ 6 * j ^ 8 ≤ M ^ 6 * M ^ 8 :=
          mul_le_mul' (pow_le_pow_left' artin_galois_eq_lem_7136 6) (pow_le_pow_left' h_step_hyp_31540 8)
      _ = M ^ 14 := by rw [← pow_add]
  · exact pow_le_pow_left' h_step_hyp_31540 14

theorem combinatorics_graph_eq_lem_1260 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D v) (hN : MatrixLinearExpansionNs D w v)
    (hn : polynomial_rings_eq_lem_2 D w v ≠ 0) (hl : matrixLinearDef_900 (polynomial_rings_eq_lem_2 D w v) = matrixLinearDef_900 (tensor_liouville_eq_lem D w v)) :
    matrixLinearDef_900 (combinatoricsGraphDef_342 D w δ v) = matrixLinearDef_900 (max (tensor_liouville_eq_lem D w v) (prodDef_92 D w δ v) ^ 14) := by
  have he : tensor_liouville_eq_lem D w v ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hN.1)
  have h1 : (tensor_liouville_eq_lem D w v * polynomial_rings_eq_lem_2 D w v) ^ 7 ≤ combinatoricsGraphDef_342 D w δ v := by
    unfold combinatoricsGraphDef_342; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h4 : prodDef_92 D w δ v ^ 14 ≤ combinatoricsGraphDef_342 D w δ v := by
    unfold combinatoricsGraphDef_342; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have h_ne_zero_hyp_160 : (tensor_liouville_eq_lem D w v * polynomial_rings_eq_lem_2 D w v) ^ 7 ≠ 0 := pow_ne_zero 7 (mul_ne_zero he hn)
  have hz : combinatoricsGraphDef_342 D w δ v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h_ne_zero_hyp_160) h1)
  apply le_antisymm (combinatorics_graph_ne_zero_lem_450 hz (combinatorics_graph_le_lem_1138 D w δ v core_arithmetic_eq_lem_15176 hN))
  rcases le_total (prodDef_92 D w δ v) (tensor_liouville_eq_lem D w v) with h_le_hyp_13486 | h_step_hyp_62094
  · rw [max_eq_left h_le_hyp_13486]
    calc matrixLinearDef_900 (tensor_liouville_eq_lem D w v ^ 14) = matrixLinearDef_900 ((tensor_liouville_eq_lem D w v * polynomial_rings_eq_lem_2 D w v) ^ 7) := by
          rw [abs_eq_lem_1324 he, abs_eq_lem_1324 (mul_ne_zero he hn),
            combinatorics_graph_eq_lem_1544 he hn, hl]
          push_cast; ring
      _ ≤ matrixLinearDef_900 (combinatoricsGraphDef_342 D w δ v) := combinatorics_graph_ne_zero_lem_450 h_ne_zero_hyp_160 h1
  · rw [max_eq_right h_step_hyp_62094]
    have hj : prodDef_92 D w δ v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr he) h_step_hyp_62094)
    exact combinatorics_graph_ne_zero_lem_450 (pow_ne_zero 14 hj) h4

theorem mono_iff_lem_6 : ∃ ρ : Γ →*₀ WithZero (Multiplicative ℝ), Monotone ρ ∧
    (∀ x y : Γ, ρ x = ρ y → matrixLinearDef_900 x = matrixLinearDef_900 y) ∧
    (∀ x y : Γ, (x = 0 ↔ y = 0) → matrixLinearDef_900 x = matrixLinearDef_900 y → ρ x = ρ y) := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
    { toFun := fun x => Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1 ≤
      Multiplicative.ofAdd (ofLex (Multiplicative.toAdd y)).1
    rw [Multiplicative.ofAdd_le]
    exact Prod.Lex.monotone_fst _ _ hxy
  have hlg : ∀ a : Multiplicative (ℝ ×ₗ ℤ),
      matrixLinearDef_900 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
    intro a
    unfold matrixLinearDef_900
    simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, ?_, ?_⟩
  · intro x y h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · simp [WithZero.map'_coe] at h
    · simp [WithZero.map'_coe] at h
    · rename_i a b
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj] at h
      rw [hlg, hlg]
      exact Multiplicative.ofAdd.injective h
  · intro x y hz h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · exact absurd (hz.1 rfl) WithZero.coe_ne_zero
    · exact absurd (hz.2 rfl) WithZero.coe_ne_zero
    · rename_i a b
      rw [hlg, hlg] at h
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj]
      show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd a)).1 =
        Multiplicative.ofAdd (ofLex (Multiplicative.toAdd b)).1
      rw [h]

theorem combinatorics_graph_eq_of_mono_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (ρ : Γ →*₀ WithZero (Multiplicative ℝ)) (hm : Monotone ρ)
    (w w' : Valuation F Γ) (hw : ∀ g, ρ (w g) = ρ (w' g)) (v : Fin 4 → F) :
    ρ (tensor_liouville_eq_lem D w v) = ρ (tensor_liouville_eq_lem D w' v) ∧ ρ (polynomial_rings_eq_lem_2 D w v) = ρ (polynomial_rings_eq_lem_2 D w' v) := by
  have hsup : ∀ {ι : Type} (s : Finset ι) (f : ι → Γ), ρ (s.sup f) = s.sup (ρ ∘ f) :=
    fun s f => Finset.apply_sup_eq_sup_comp_of_linearOrder ρ hm (map_zero ρ)
  have hn : ρ (norm_le_lem w v) = ρ (norm_le_lem w' v) := by
    unfold norm_le_lem; rw [hsup, hsup]; congr 1; funext i; exact hw _
  have hp : ∀ a b, ρ (pp D w v a b) = ρ (pp D w' v a b) := by
    intro a b
    simp only [pp, map_div₀, map_pow, hn, hw]
  refine ⟨?_, ?_⟩
  · unfold tensor_liouville_eq_lem; rw [hsup, hsup]; congr 1; funext c
    exact hp c.1 c.2
  · unfold polynomial_rings_eq_lem_2; rw [hm.map_max, hm.map_max, hp, hp]

theorem combinatorics_graph_ne_zero_lem_422 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D v) :
    polynomial_rings_eq_lem_2 D w v ≤ tensor_liouville_eq_lem D w v ∧ tensor_liouville_eq_lem D w v ≠ 0 := by
  have hpe : ∀ a b, pp D w v a b ≤ tensor_liouville_eq_lem D w v := fun a b =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, b))
  refine ⟨max_le (hpe 0 1) (hpe 2 3), ?_⟩
  obtain ⟨a, b, hab⟩ := core_arithmetic_eq_lem_15176.core_arithmetic_exists_lem_1016
  have hx : v a / v b ≠ 0 := div_ne_zero (core_arithmetic_eq_lem_15176.ne a) (core_arithmetic_eq_lem_15176.ne b)
  have hom : artinGaloisDef_26 D (v a / v b) ≠ 0 := div_ne_zero hab hx
  have hnA : norm_le_lem w v ≠ 0 := by
    have h1 : w (v 0) ≤ norm_le_lem w v := Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
    have h2 : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (core_arithmetic_eq_lem_15176.ne 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h2) h1)
  have hpp : pp D w v a b ≠ 0 := by
    unfold pp
    refine div_ne_zero ((Valuation.ne_zero_iff w).2 ?_) (pow_ne_zero _ hnA)
    exact mul_ne_zero (mul_ne_zero (core_arithmetic_eq_lem_15176.ne a) (core_arithmetic_eq_lem_15176.ne b)) (pow_ne_zero _ hom)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hpp) (hpe a b))

theorem combinatorics_graph_ne_zero_lem_24 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (i : Fin 3)
    (h0 : ¬ IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u) :
    polynomial_rings_eq_lem_2 D (S.w d) (coreArithmeticDef_2112 i u) ≠ 0 ∧ matrixLinearDef_900 (polynomial_rings_eq_lem_2 D (S.w d) (coreArithmeticDef_2112 i u)) = matrixLinearDef_900 (tensor_liouville_eq_lem D (S.w d) (coreArithmeticDef_2112 i u)) := by
  obtain ⟨ρ, hm, hlg, hρ⟩ := mono_iff_lem_6
  have hw : ∀ g, ρ (S.w d g) = ρ (S.polynomial_rings_lt_lem_158 g) := fun g =>
    hρ _ _ (by rw [Valuation.zero_iff, Valuation.zero_iff]) (S.size d g)
  have core_arithmetic_eq_lem_15176 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (coreArithmeticDef_2112 i u) := core_arithmetic_prop_lem_2034 hu (Equiv.swap 1 i.succ)
  obtain ⟨h_le_hyp_10054, h_step_hyp_11710⟩ := combinatorics_graph_ne_zero_lem_422 D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i u) core_arithmetic_eq_lem_15176
  have hep : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i u) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u := core_arithmetic_eq_lem_16528 D S.polynomial_rings_lt_lem_158 u (Equiv.swap 1 i.succ)
  have h_step_hyp_62208 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i u) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i u) := by
    refine le_antisymm h_le_hyp_10054 ?_
    rw [hep]
    exact not_lt.1 fun h => h0 ⟨i, h⟩
  obtain ⟨he, hn⟩ := combinatorics_graph_eq_of_mono_lem_4 D ρ hm (S.w d) S.polynomial_rings_lt_lem_158 hw (coreArithmeticDef_2112 i u)
  have h_step_hyp_12360 : ρ (polynomial_rings_eq_lem_2 D (S.w d) (coreArithmeticDef_2112 i u)) = ρ (tensor_liouville_eq_lem D (S.w d) (coreArithmeticDef_2112 i u)) := by
    rw [hn, h_step_hyp_62208, he]
  refine ⟨?_, hlg _ _ h_step_hyp_12360⟩
  refine (map_ne_zero ρ).1 ?_
  rw [hn, h_step_hyp_62208]
  exact (map_ne_zero ρ).2 h_step_hyp_11710

theorem combinatorics_graph_eq_lem_3972 :
    ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∃ i : Fin 3,
      ((((a = (Equiv.swap (1 : Fin 4) i.succ) 0 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 1) ∨
          (a = (Equiv.swap (1 : Fin 4) i.succ) 1 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 0)) ∧
        ((c = (Equiv.swap (1 : Fin 4) i.succ) 2 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 3) ∨
          (c = (Equiv.swap (1 : Fin 4) i.succ) 3 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 2))) ∨
      (((a = (Equiv.swap (1 : Fin 4) i.succ) 2 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 3) ∨
          (a = (Equiv.swap (1 : Fin 4) i.succ) 3 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 2)) ∧
        ((c = (Equiv.swap (1 : Fin 4) i.succ) 0 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 1) ∨
          (c = (Equiv.swap (1 : Fin 4) i.succ) 1 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 0)))) := by
  intro a b c d hab hac matrix_det_le_of_cont_lem hbc supp_coeff_le_of_mvpoly_poly_lem_80 hcd
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl matrix_det_le_of_cont_lem
    | exact absurd rfl hbc | exact absurd rfl supp_coeff_le_of_mvpoly_poly_lem_80 | exact absurd rfl hcd
    | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

theorem combinatorics_graph_eq_lem_842 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : artinGaloisDef_26 D x⁻¹ = -artinGaloisDef_26 D x := by
  by_cases hx : x = 0
  · subst hx; simp [artinGaloisDef_26]
  · unfold artinGaloisDef_26
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem combinatorics_graph_eq_lem_1290 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  congr 1
  rw [← inv_div (u i) (u j), combinatorics_graph_eq_lem_842, Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (u j) (u i)]

theorem combinatorics_graph_eq_lem_1208 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (ρ : Perm (Fin 4)) :
    polynomial_rings_eq_lem_2 D w (u ∘ ρ) = max (pp D w u (ρ 0) (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
  have hp : ∀ i j, pp D w (u ∘ ρ) i j = pp D w u (ρ i) (ρ j) := by
    intro i j; unfold pp; rw [combinatorics_graph_eq_lem_5604]; rfl
  unfold polynomial_rings_eq_lem_2; rw [hp, hp]

theorem combinatorics_graph_not_lem_26 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (h0 : ¬ IsCombinatoricsGraphExistsPred20 D w u) (π : Perm (Fin 4)) :
    ¬ IsCombinatoricsGraphExistsPred20 D w (u ∘ π) := by
  rintro ⟨i, hi⟩
  apply h0
  have hT : coreArithmeticDef_2112 i (u ∘ π) = u ∘ ⇑(π * Equiv.swap (1 : Fin 4) i.succ) := by
    unfold coreArithmeticDef_2112; rfl
  rw [hT, combinatorics_graph_eq_lem_1208, core_arithmetic_eq_lem_16528] at hi
  set σ := π * Equiv.swap (1 : Fin 4) i.succ
  have coeff_ne_zero_of_val_lem : ∀ x y : Fin 4, x ≠ y → σ x ≠ σ y := fun x y h e => h (σ.injective e)
  obtain ⟨j, hj⟩ := combinatorics_graph_eq_lem_3972 (σ 0) (σ 1) (σ 2) (σ 3) (coeff_ne_zero_of_val_lem _ _ (by decide))
    (coeff_ne_zero_of_val_lem _ _ (by decide)) (coeff_ne_zero_of_val_lem _ _ (by decide)) (coeff_ne_zero_of_val_lem _ _ (by decide)) (coeff_ne_zero_of_val_lem _ _ (by decide))
    (coeff_ne_zero_of_val_lem _ _ (by decide))
  refine ⟨j, ?_⟩
  have hT' : coreArithmeticDef_2112 j u = u ∘ ⇑(Equiv.swap (1 : Fin 4) j.succ) := rfl
  rw [hT', combinatorics_graph_eq_lem_1208]
  refine lt_of_eq_of_lt ?_ hi
  set τ := Equiv.swap (1 : Fin 4) j.succ
  have h_eq_hyp_3786 := combinatorics_graph_eq_lem_1290 D w u (τ 1) (τ 0)
  have h_eq_hyp_2180 := combinatorics_graph_eq_lem_1290 D w u (τ 3) (τ 2)
  rcases hj with ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩ <;>
    rw [h1.1, h1.2, h2.1, h2.2]
  · rw [h_eq_hyp_2180]
  · rw [h_eq_hyp_3786]
  · rw [h_eq_hyp_3786, h_eq_hyp_2180]
  · rw [max_comm]
  · rw [h_eq_hyp_3786, max_comm]
  · rw [h_eq_hyp_2180, max_comm]
  · rw [h_eq_hyp_3786, h_eq_hyp_2180, max_comm]

theorem combinatorics_graph_eq_lem_3142 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D v) (hN : MatrixLinearExpansionNs D w v) :
    w (v 0) = w (v 1) ∧ w (v 2) = w (v 3) ∧ (w (v 3) = norm_le_lem w v ∨ w (v 1) = norm_le_lem w v) ∧
      MatrixLinearExpansionNs D w (v ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) ∧
      polynomial_rings_eq_lem_2 D w (v ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) = polynomial_rings_eq_lem_2 D w v := by
  have hs : v 0 + v 1 + (v 2 + v 3) = 0 := by
    have := core_arithmetic_eq_lem_15176.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  obtain ⟨hnn, h1, h3⟩ := hN
  have e0 : w (v 0) = w (v 1) := by
    have := Valuation.map_sub_eq_of_lt_right w h1
    rwa [add_sub_cancel_right] at this
  have h_eq_hyp_9622 : w (-(v 0 + v 1)) < w (v 3) := by rwa [Valuation.map_neg]
  have e2 : w (v 2) = w (v 3) := by
    have := Valuation.map_sub_eq_of_lt_right w h_eq_hyp_9622
    have matrix_linear_eq_lem_4296 : -(v 0 + v 1) - v 3 = v 2 := by linear_combination -hs
    rwa [matrix_linear_eq_lem_4296] at this
  have hA : norm_le_lem w v = max (w (v 1)) (w (v 3)) := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact (show w (v 0) ≤ _ from e0.le.trans (le_max_left _ _))
      · exact (show w (v 1) ≤ _ from le_max_left _ _)
      · exact (show w (v 2) ≤ _ from e2.le.trans (le_max_right _ _))
      · exact (show w (v 3) ≤ _ from le_max_right _ _)
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have s0 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have s1 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have s2 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 2 = 0 := by decide
  have witt_subspace_eq_lem_2272 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  have hp : ∀ (σ : Perm (Fin 4)) i j, pp D w (v ∘ ⇑σ) i j = pp D w v (σ i) (σ j) := by
    intro σ i j; unfold pp; rw [combinatorics_graph_eq_lem_5604]; rfl
  have hn : polynomial_rings_eq_lem_2 D w (v ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) = polynomial_rings_eq_lem_2 D w v := by
    unfold polynomial_rings_eq_lem_2
    rw [hp, hp, s0, s1, s2, witt_subspace_eq_lem_2272, max_comm]
  have hb : v 2 + v 3 = -(v 0 + v 1) := by linear_combination hs
  refine ⟨e0, e2, ?_, ⟨?_, ?_, ?_⟩, hn⟩
  · rcases le_total (w (v 1)) (w (v 3)) with h | h
    · left; rw [hA, max_eq_right h]
    · right; rw [hA, max_eq_left h]
  · rw [hn, core_arithmetic_eq_lem_16528]; exact hnn
  · simp only [Function.comp_apply, s0, s1]
    rw [hb, Valuation.map_neg]; exact h3
  · simp only [Function.comp_apply, s0, s1, witt_subspace_eq_lem_2272]
    rw [hb, Valuation.map_neg]; exact h1

theorem combinatorics_graph_ne_zero_lem_348 {a b : Γ} (ha : a ≠ 0) (hab : a ≤ b) : matrixLinearDef_900 a ≤ matrixLinearDef_900 b := by
  have hb : b ≠ 0 := by
    intro hb; rw [hb] at hab; exact ha (le_antisymm hab zero_le')
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  unfold matrixLinearDef_900
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe]
  have h1 : x ≤ y := WithZero.coe_le_coe.mp hab
  have h2 : toLex (ofLex (Multiplicative.toAdd x)) ≤ toLex (ofLex (Multiplicative.toAdd y)) := h1
  rcases Prod.Lex.toLex_le_toLex.mp h2 with h | h
  · exact h.le
  · exact h.1.le

theorem combinatorics_graph_eq_lem_2608 {a : Γ} (ha : a ≠ 0) (n : ℕ) : matrixLinearDef_900 (a ^ n) = n * matrixLinearDef_900 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  unfold matrixLinearDef_900
  rw [← WithZero.coe_pow, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_pow]
  rw [← nsmul_eq_mul]
  rfl

theorem combinatorics_graph_ne_zero_lem_372 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x : Fin 4 → F) (hx : Arithmetic2.LevelSeven.CoreArithmeticOneNs D x) : tensor_liouville_eq_lem D w x ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hx.core_arithmetic_exists_lem_1016
  have hn : norm_le_lem w x ≠ 0 := by
    intro h
    have h0 : w (x 0) ≤ norm_le_lem w x :=
      Finset.le_sup (f := fun i => w (x i)) (Finset.mem_univ 0)
    rw [h] at h0
    exact ((Valuation.ne_zero_iff w).mpr (hx.ne 0)) (le_antisymm h0 zero_le')
  have hpp : pp D w x i j ≠ 0 := by
    unfold pp
    refine div_ne_zero ?_ (pow_ne_zero _ hn)
    rw [Valuation.ne_zero_iff]
    refine mul_ne_zero (mul_ne_zero (hx.ne i) (hx.ne j)) (pow_ne_zero _ ?_)
    unfold artinGaloisDef_26
    exact div_ne_zero hij (div_ne_zero (hx.ne i) (hx.ne j))
  intro h
  apply hpp
  apply le_antisymm _ zero_le'
  rw [← h]
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w x c.1 c.2) (Finset.mem_univ (i, j))

theorem combinatorics_graph_le_lem_84 (e0 e1 : Γ) (linear_recurrence_eq_lem_96 f1 : Fin 4 → Γ) (he : e1 ≠ 0)
    (h : ∀ k, matrixLinearDef_900 (max e0 (linear_recurrence_eq_lem_96 k)) = matrixLinearDef_900 (max e1 (f1 k))) :
    matrixLinearDef_900 (max e0 (Finset.univ.sup linear_recurrence_eq_lem_96)) ≤ matrixLinearDef_900 (max e1 (Finset.univ.sup f1)) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty linear_recurrence_eq_lem_96
  rw [hk, h k]
  refine combinatorics_graph_ne_zero_lem_348 ?_ (max_le_max le_rfl (Finset.le_sup (Finset.mem_univ k)))
  intro h0
  exact he (le_antisymm (h0 ▸ le_max_left e1 (f1 k)) zero_le')

theorem combinatorics_graph_eq_lem_4950 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (x : Fin 4 → F) (hx : Arithmetic2.LevelSeven.CoreArithmeticOneNs D x) :
    matrixLinearDef_900 (max (tensor_liouville_eq_lem D (S.w d) x) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D (S.w d) (S.δ d) (x ∘ Equiv.swap 0 k)) ^ 14) =
      matrixLinearDef_900 (max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 x) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 (x ∘ Equiv.swap 0 k)) ^ 14) := by
  have hC : ∀ k, matrixLinearDef_900 (max (tensor_liouville_eq_lem D (S.w d) x) (det_deriv_eq_lem_6 D (S.w d) (S.δ d) (x ∘ Equiv.swap 0 k))) =
      matrixLinearDef_900 (max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 x) (det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 (x ∘ Equiv.swap 0 k))) := by
    intro k
    have := artin_galois_prop_lem_2148 K F D S d (x ∘ Equiv.swap 0 k)
    rwa [core_arithmetic_eq_lem_16528, core_arithmetic_eq_lem_16528] at this
  have hd := combinatorics_graph_ne_zero_lem_372 D (S.w d) x hx
  have h0 := combinatorics_graph_ne_zero_lem_372 D S.polynomial_rings_lt_lem_158 x hx
  have hM : ∀ (e : Γ) (f : Fin 4 → Γ), e ≠ 0 → max e (Finset.univ.sup f) ≠ 0 := by
    intro e f he h
    exact he (le_antisymm (h ▸ le_max_left e (Finset.univ.sup f)) zero_le')
  rw [combinatorics_graph_eq_lem_2608 (hM _ _ hd), combinatorics_graph_eq_lem_2608 (hM _ _ h0)]
  congr 1
  exact le_antisymm (combinatorics_graph_le_lem_84 _ _ _ _ h0 hC)
    (combinatorics_graph_le_lem_84 _ _ _ _ hd fun k => (hC k).symm)

theorem combinatorics_graph_eq_lem_4274 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (core_arithmetic_eq_lem_15176 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D v) (hN : MatrixLinearExpansionNs D w v) (h3 : w (v 3) = norm_le_lem w v) :
    max (tensor_liouville_eq_lem D w v) (prodDef_92 D w δ v) =
      max (tensor_liouville_eq_lem D w v) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (v ∘ Equiv.swap 0 k)) := by
  have hD := combinatorics_graph_eq_lem_5650 D w δ hδ h2 v core_arithmetic_eq_lem_15176 hN h3
  have h_step_hyp_4904 := combinatorics_graph_le_lem_1848 D w δ hδ h2 v core_arithmetic_eq_lem_15176 hN h3
  have val_fld_2826 := combinatorics_graph_le_lem_442 D w δ hδ h2 v core_arithmetic_eq_lem_15176 hN h3
  have hF := combinatorics_graph_le_lem_714 D w δ hδ h2 v core_arithmetic_eq_lem_15176
  have h_val_le_hyp_16 : det_deriv_eq_lem_6 D w δ (v ∘ Equiv.swap 0 2) ≤ max (tensor_liouville_eq_lem D w v) (prodDef_92 D w δ v) := by
    rw [← hD]; exact le_max_right _ _
  apply le_antisymm
  · rw [← hD]
    exact max_le_max le_rfl
      (Finset.le_sup (f := fun k => det_deriv_eq_lem_6 D w δ (v ∘ Equiv.swap 0 k)) (Finset.mem_univ 2))
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    fin_cases k
    · show det_deriv_eq_lem_6 D w δ (v ∘ ⇑(Equiv.swap (0 : Fin 4) 0)) ≤ _
      rw [Equiv.swap_self, Equiv.coe_refl, Function.comp_id]
      exact h_step_hyp_4904
    · exact val_fld_2826
    · exact h_val_le_hyp_16
    · exact hF.trans (max_le (le_max_left _ _) (max_le h_step_hyp_4904 (max_le val_fld_2826 h_val_le_hyp_16)))

end CombinatoricsGraphNs684

theorem CombinatoricsGraphNs684 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (polynomial_rings_eq_lem_1442 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0)
    (hq : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (i : Fin 3) (hi : polynomial_rings_eq_lem_2 D (S.w d) (coreArithmeticDef_2112 i u) < tensor_liouville_eq_lem D (S.w d) u) (h0 : ¬ IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u) (hN : MatrixLinearExpansionNs D (S.w d) (coreArithmeticDef_2112 i u)) :
    matrixLinearDef_900 (combinatoricsGraphDef_342 D (S.w d) (S.δ d) (coreArithmeticDef_2112 i u)) = matrixLinearDef_900 (PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u) := by
  obtain ⟨h_step_hyp_43548, h_le_hyp_11598, -⟩ := artin_galois_le_lem_3494 K F D S d
  have h2 : (2 : F) ≠ 0 := by
    intro h
    apply (two_ne_zero : (2 : K) ≠ 0)
    apply (algebraMap K F).injective
    rw [map_ofNat, map_zero]
    exact h
  have hS0 := hS K F D u hu S.polynomial_rings_lt_lem_158 S.δ0 q0 h_le_hyp_11598 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442
  have key : ∀ (x : Fin 4 → F) (π : Perm (Fin 4)), x = u ∘ π → Arithmetic2.LevelSeven.CoreArithmeticOneNs D x →
      MatrixLinearExpansionNs D (S.w d) x → S.w d (x 3) = norm_le_lem (S.w d) x → polynomial_rings_eq_lem_2 D (S.w d) x ≠ 0 →
      matrixLinearDef_900 (polynomial_rings_eq_lem_2 D (S.w d) x) = matrixLinearDef_900 (tensor_liouville_eq_lem D (S.w d) x) →
      matrixLinearDef_900 (combinatoricsGraphDef_342 D (S.w d) (S.δ d) x) = matrixLinearDef_900 (PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u) := by
    intro x π h_step_hyp_60578 hx h_abs_le_hyp_118 h3 hn hl
    rw [CombinatoricsGraphNs684.combinatorics_graph_eq_lem_1260 D (S.w d) (S.δ d) x hx h_abs_le_hyp_118 hn hl,
      CombinatoricsGraphNs684.combinatorics_graph_eq_lem_4274 D (S.w d) (S.δ d) (S.ap d) h2 x hx h_abs_le_hyp_118 h3,
      CombinatoricsGraphNs684.combinatorics_graph_eq_lem_4950 K F D S d x hx, ← hS0.2.1 π, ← h_step_hyp_60578, PolynomialRingsNs1248, dif_neg]
    rw [h_step_hyp_60578]
    exact CombinatoricsGraphNs684.combinatorics_graph_not_lem_26 D S.polynomial_rings_lt_lem_158 u h0 π
  have core_arithmetic_eq_lem_15176 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (coreArithmeticDef_2112 i u) := CombinatoricsGraphNs684.core_arithmetic_prop_lem_2034 hu (Equiv.swap 1 i.succ)
  obtain ⟨hn, hl⟩ := CombinatoricsGraphNs684.combinatorics_graph_ne_zero_lem_24 K F D S d u hu i h0
  obtain ⟨-, -, h31, h_le_hyp_10342, h_step_hyp_35468⟩ := CombinatoricsGraphNs684.combinatorics_graph_eq_lem_3142 D (S.w d) (coreArithmeticDef_2112 i u) core_arithmetic_eq_lem_15176 hN
  rcases h31 with h3 | h1
  · exact key (coreArithmeticDef_2112 i u) (Equiv.swap 1 i.succ) rfl core_arithmetic_eq_lem_15176 hN h3 hn hl
  · have h_step_hyp_21166 := CombinatoricsGraphNs684.core_arithmetic_prop_lem_2034 core_arithmetic_eq_lem_15176 (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))
    have h_eq_hyp_9568 := hS K F D _ core_arithmetic_eq_lem_15176 (S.w d) (S.δ d) (q d) h_step_hyp_43548 (S.ap d) (hq d)
    have h_eq_hyp_4448 := hS K F D _ h_step_hyp_21166 (S.w d) (S.δ d) (q d) h_step_hyp_43548 (S.ap d) (hq d)
    have h_step_hyp_19298 : combinatoricsGraphDef_342 D (S.w d) (S.δ d) (coreArithmeticDef_2112 i u ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) =
        combinatoricsGraphDef_342 D (S.w d) (S.δ d) (coreArithmeticDef_2112 i u) := by
      rw [← h_eq_hyp_4448.2.2 h_le_hyp_10342.1, h_eq_hyp_9568.2.1, h_eq_hyp_9568.2.2 hN.1]
    rw [← h_step_hyp_19298]
    refine key _ ((Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)).trans (Equiv.swap 1 i.succ)) rfl h_step_hyp_21166 h_le_hyp_10342 ?_
      (by rwa [h_step_hyp_35468]) (by rw [h_step_hyp_35468, CombinatoricsGraphNs684.core_arithmetic_eq_lem_16528]; exact hl)
    rw [CombinatoricsGraphNs684.combinatorics_graph_eq_lem_5604]
    have h_mem_hyp_2798 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
    show S.w d (coreArithmeticDef_2112 i u ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3)) = _
    rw [h_mem_hyp_2798]
    exact h1

theorem combinatorics_graph_eq_lem_3210 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    matrixLinearDef_900 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [matrixLinearDef_900]

theorem combinatorics_graph_eq_lem_4634 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a * b) = matrixLinearDef_900 a + matrixLinearDef_900 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, combinatorics_graph_eq_lem_3210, combinatorics_graph_eq_lem_3210, combinatorics_graph_eq_lem_3210]
  rfl

theorem combinatorics_graph_ne_zero_lem_476 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : matrixLinearDef_900 a ≤ matrixLinearDef_900 b := by
  have hb : b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe] at h
  rw [combinatorics_graph_eq_lem_3210, combinatorics_graph_eq_lem_3210]
  have h' : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := h
  rcases (Prod.Lex.le_iff).mp h' with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

theorem combinatorics_graph_le_lem_1310 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h_abs_le_hyp_136 : IsPolynomialRingsIffPred48 a = 0) (h_eq_hyp_9796 : IsPolynomialRingsIffPred48 b = 0)
    (h : matrixLinearDef_900 a ≤ matrixLinearDef_900 b) : a ≤ b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h_abs_le_hyp_136 h_eq_hyp_9796
  rw [combinatorics_graph_eq_lem_3210, combinatorics_graph_eq_lem_3210] at h
  rw [WithZero.coe_le_coe]
  show Multiplicative.toAdd x ≤ Multiplicative.toAdd y
  rw [Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by rw [h_abs_le_hyp_136, h_eq_hyp_9796]⟩

theorem combinatorics_graph_ne_zero_lem_224 : matrixLinearDef_900 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, combinatorics_graph_eq_lem_3210]
  rfl

theorem abs_ne_zero_lem_10 {a : Γ} (ha : a ≠ 0) (n : ℕ) : matrixLinearDef_900 (a ^ n) = n * matrixLinearDef_900 a := by
  induction n with
  | zero => simp [combinatorics_graph_ne_zero_lem_224]
  | succ n ih =>
    rw [pow_succ, combinatorics_graph_eq_lem_4634 (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

theorem combinatorics_graph_eq_lem_3720 {a : Γ} (ha : a ≠ 0) : matrixLinearDef_900 a⁻¹ = - matrixLinearDef_900 a := by
  have h := combinatorics_graph_eq_lem_4634 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha] at h
  have h1 := combinatorics_graph_ne_zero_lem_224
  linarith

theorem combinatorics_graph_eq_lem_2056 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    matrixLinearDef_900 (max a b) = max (matrixLinearDef_900 a) (matrixLinearDef_900 b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (combinatorics_graph_ne_zero_lem_476 ha h)]
  · rw [max_eq_left h, max_eq_left (combinatorics_graph_ne_zero_lem_476 hb h)]

theorem combinatorics_graph_iff_lem_20 {a b a' b' : Γ} (h : (a = 0 ↔ a' = 0) ∧ matrixLinearDef_900 a = matrixLinearDef_900 a')
    (h' : (b = 0 ↔ b' = 0) ∧ matrixLinearDef_900 b = matrixLinearDef_900 b') :
    (a * b = 0 ↔ a' * b' = 0) ∧ matrixLinearDef_900 (a * b) = matrixLinearDef_900 (a' * b') := by
  by_cases ha : a = 0
  · have : a' = 0 := h.1.mp ha
    simp [ha, this]
  by_cases hb : b = 0
  · have : b' = 0 := h'.1.mp hb
    simp [hb, this]
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  have hb' : b' ≠ 0 := fun e => hb (h'.1.mpr e)
  refine ⟨by simp [ha, hb, ha', hb'], ?_⟩
  rw [combinatorics_graph_eq_lem_4634 ha hb, combinatorics_graph_eq_lem_4634 ha' hb', h.2, h'.2]

theorem combinatorics_graph_iff_lem_54 {a a' : Γ} (h : (a = 0 ↔ a' = 0) ∧ matrixLinearDef_900 a = matrixLinearDef_900 a') :
    (a⁻¹ = 0 ↔ a'⁻¹ = 0) ∧ matrixLinearDef_900 a⁻¹ = matrixLinearDef_900 a'⁻¹ := by
  by_cases ha : a = 0
  · have : a' = 0 := h.1.mp ha
    simp [ha, this]
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  refine ⟨by simp [ha, ha'], ?_⟩
  rw [combinatorics_graph_eq_lem_3720 ha, combinatorics_graph_eq_lem_3720 ha', h.2]

theorem combinatorics_graph_iff_lem_238 {a a' : Γ} (h : (a = 0 ↔ a' = 0) ∧ matrixLinearDef_900 a = matrixLinearDef_900 a') (n : ℕ) :
    (a ^ n = 0 ↔ a' ^ n = 0) ∧ matrixLinearDef_900 (a ^ n) = matrixLinearDef_900 (a' ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact combinatorics_graph_iff_lem_20 ih h

theorem combinatorics_graph_iff_lem_346 {a b a' b' : Γ} (h : (a = 0 ↔ a' = 0) ∧ matrixLinearDef_900 a = matrixLinearDef_900 a')
    (h' : (b = 0 ↔ b' = 0) ∧ matrixLinearDef_900 b = matrixLinearDef_900 b') :
    (max a b = 0 ↔ max a' b' = 0) ∧ matrixLinearDef_900 (max a b) = matrixLinearDef_900 (max a' b') := by
  by_cases ha : a = 0
  · have : a' = 0 := h.1.mp ha
    simpa [ha, this] using h'
  by_cases hb : b = 0
  · have : b' = 0 := h'.1.mp hb
    simpa [hb, this] using h
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  have hb' : b' ≠ 0 := fun e => hb (h'.1.mpr e)
  have hm : max a b ≠ 0 := fun e => ha (le_antisymm (e ▸ le_max_left a b) zero_le)
  have hm' : max a' b' ≠ 0 := fun e => ha' (le_antisymm (e ▸ le_max_left a' b') zero_le)
  refine ⟨by simp [hm, hm'], ?_⟩
  rw [combinatorics_graph_eq_lem_2056 ha hb, combinatorics_graph_eq_lem_2056 ha' hb', h.2, h'.2]

theorem combinatorics_graph_iff_lem_444 {ι : Type} (s : Finset ι) (f f' : ι → Γ)
    (h : ∀ i, (f i = 0 ↔ f' i = 0) ∧ matrixLinearDef_900 (f i) = matrixLinearDef_900 (f' i)) :
    (s.sup f = 0 ↔ s.sup f' = 0) ∧ matrixLinearDef_900 (s.sup f) = matrixLinearDef_900 (s.sup f') := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact combinatorics_graph_iff_lem_346 (h a) ih

def combinatoricsGraphDef_510 {F : Type} [Field F] (δ : F → F) (g : F) : F := δ g / (2 * g)

def combinatoricsGraphDef_170 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x y c : F) : F :=
  (combinatoricsGraphDef_510 δ x - combinatoricsGraphDef_510 δ c) * (artinGaloisDef_26 D y - artinGaloisDef_26 D c) -
    (combinatoricsGraphDef_510 δ y - combinatoricsGraphDef_510 δ c) * (artinGaloisDef_26 D x - artinGaloisDef_26 D c)

def monoProdDef {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (γ : Γ) : Γ :=
  w (∏ i, u i) * γ ^ 7 / norm_le_lem w u ^ 4

theorem mono_prop_lem_10 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    Monotone (monoProdDef w u) := by
  intro a b h
  unfold monoProdDef
  gcongr
  exact zero_le

theorem combinatorics_graph_eq_lem_5406 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    combinatoricsGraphDef_306 D δ g h = combinatoricsGraphDef_510 δ g * artinGaloisDef_26 D h - combinatoricsGraphDef_510 δ h * artinGaloisDef_26 D g := by
  unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26 combinatoricsGraphDef_510
  field_simp

theorem combinatorics_graph_eq_lem_2100 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x c : F} (hx : x ≠ 0) (hc : c ≠ 0) : artinGaloisDef_26 D (x / c) = artinGaloisDef_26 D x - artinGaloisDef_26 D c := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem combinatorics_graph_le_lem_100 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ)
    (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (combinatoricsGraphDef_510 δ (g * h) - combinatoricsGraphDef_510 δ g - combinatoricsGraphDef_510 δ h) ≤ 1 := by
  have e : combinatoricsGraphDef_510 δ (g * h) - combinatoricsGraphDef_510 δ g - combinatoricsGraphDef_510 δ h =
      (δ (g * h) - g * δ h - h * δ g) / (2 * (g * h)) := by
    unfold combinatoricsGraphDef_510
    field_simp
    ring
  have hm := hδ.mul g h
  simp only [Nat.cast_ofNat] at hm
  rw [e, map_div₀, map_mul, map_mul]
  have hpos : w 2 * (w g * w h) ≠ 0 := by simp [h2, hg, hh]
  rw [div_le_one₀ (zero_lt_iff.mpr hpos)]
  exact hm

theorem combinatorics_graph_le_lem_1596 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ)
    (h2 : (2 : F) ≠ 0) : w (combinatoricsGraphDef_510 δ 1) ≤ 1 := by
  have hm := hδ.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, map_one] at hm
  have e : δ 1 - δ 1 - δ 1 = - δ 1 := by ring
  rw [e, Valuation.map_neg] at hm
  unfold combinatoricsGraphDef_510
  rw [mul_one, map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simp [h2]))]
  exact hm

theorem combinatorics_graph_le_lem_2328 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ)
    (h2 : (2 : F) ≠ 0) {x c : F} (hx : x ≠ 0) (hc : c ≠ 0) :
    w (combinatoricsGraphDef_510 δ (x / c) - (combinatoricsGraphDef_510 δ x - combinatoricsGraphDef_510 δ c)) ≤ 1 := by
  have h1 := combinatorics_graph_le_lem_100 w δ hδ h2 hx (inv_ne_zero hc)
  have h3 := combinatorics_graph_le_lem_100 w δ hδ h2 hc (inv_ne_zero hc)
  have h4 := combinatorics_graph_le_lem_1596 w δ hδ h2
  rw [mul_inv_cancel₀ hc] at h3
  have e : combinatoricsGraphDef_510 δ (x / c) - (combinatoricsGraphDef_510 δ x - combinatoricsGraphDef_510 δ c) =
      (combinatoricsGraphDef_510 δ (x * c⁻¹) - combinatoricsGraphDef_510 δ x - combinatoricsGraphDef_510 δ c⁻¹) -
        (combinatoricsGraphDef_510 δ 1 - combinatoricsGraphDef_510 δ c - combinatoricsGraphDef_510 δ c⁻¹) + combinatoricsGraphDef_510 δ 1 := by
    rw [div_eq_mul_inv]; ring
  rw [e]
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ h1 h3) h4

theorem combinatorics_graph_le_lem_2962 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {x y c : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hc : c ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (x / c) (y / c) - combinatoricsGraphDef_170 D δ x y c) ≤
      max (w (artinGaloisDef_26 D (x / c))) (w (artinGaloisDef_26 D (y / c))) := by
  have e : combinatoricsGraphDef_306 D δ (x / c) (y / c) - combinatoricsGraphDef_170 D δ x y c =
      (combinatoricsGraphDef_510 δ (x / c) - (combinatoricsGraphDef_510 δ x - combinatoricsGraphDef_510 δ c)) * artinGaloisDef_26 D (y / c) -
        (combinatoricsGraphDef_510 δ (y / c) - (combinatoricsGraphDef_510 δ y - combinatoricsGraphDef_510 δ c)) * artinGaloisDef_26 D (x / c) := by
    rw [combinatorics_graph_eq_lem_5406 D δ h2 (div_ne_zero hx hc) (div_ne_zero hy hc), combinatoricsGraphDef_170,
      combinatorics_graph_eq_lem_2100 D hx hc, combinatorics_graph_eq_lem_2100 D hy hc]
    ring
  rw [e]
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul]
    refine le_max_of_le_right ?_
    calc _ ≤ 1 * w (artinGaloisDef_26 D (y / c)) := mul_le_mul_left (combinatorics_graph_le_lem_2328 w δ hδ h2 hx hc) _
      _ = _ := one_mul _
  · rw [map_mul]
    refine le_max_of_le_left ?_
    calc _ ≤ 1 * w (artinGaloisDef_26 D (x / c)) := mul_le_mul_left (combinatorics_graph_le_lem_2328 w δ hδ h2 hy hc) _
      _ = _ := one_mul _

theorem combinatorics_graph_prop_lem_1034 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_eq_lem_5642 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem combinatorics_graph_eq_lem_5378 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : tensor_liouville_eq_lem D w (u ∘ σ) = tensor_liouville_eq_lem D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [combinatorics_graph_eq_lem_5642]; rfl
  unfold tensor_liouville_eq_lem
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem combinatorics_graph_le_lem_346 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ norm_le_lem w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem combinatorics_graph_le_lem_208 {a b c e : Γ} (h1 : a ≤ max b e) (h2 : b ≤ max c e) : a ≤ max c e :=
  h1.trans (max_le h2 (le_max_right _ _))

theorem combinatorics_graph_le_lem_868 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) {γ α m e : Γ}
    (h : γ ≤ max α m) (hm : monoProdDef w u m ≤ e) :
    monoProdDef w u γ ≤ max (monoProdDef w u α) e := by
  refine (mono_prop_lem_10 w u h).trans ?_
  rw [(mono_prop_lem_10 w u).map_max]
  exact max_le_max le_rfl hm

theorem combinatorics_graph_le_lem_1162 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) {x y : Fin 4} (hxy : x ≠ y) :
    monoProdDef w u (w (artinGaloisDef_26 D (u x / u y))) ≤ tensor_liouville_eq_lem D w u := by
  have hN : norm_le_lem w u ≠ 0 := fun h => hu 0 ((map_eq_zero w).mp
    (le_antisymm (h ▸ combinatorics_graph_le_lem_346 w u 0) zero_le))
  have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.2 ⟨hxy.symm, Finset.mem_univ y⟩
  have h_prod_mem_hyp_4 : w (∏ i ∈ (Finset.univ.erase x).erase y, u i) ≤ norm_le_lem w u ^ 2 := by
    rw [map_prod]
    have hc : ((Finset.univ.erase x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (Finset.mem_univ x)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => combinatorics_graph_le_lem_346 w u i
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, u i = u x * (u y * ∏ i ∈ (Finset.univ.erase x).erase y, u i) := by
    rw [Finset.mul_prod_erase _ u hy, Finset.mul_prod_erase _ u (Finset.mem_univ x)]
  have h4 : norm_le_lem w u ^ 4 = norm_le_lem w u ^ 2 * norm_le_lem w u ^ 2 := by rw [← pow_add]
  calc monoProdDef w u (w (artinGaloisDef_26 D (u x / u y)))
      ≤ w (u x) * w (u y) * w (artinGaloisDef_26 D (u x / u y)) ^ 7 * norm_le_lem w u ^ 2 / (norm_le_lem w u ^ 2 * norm_le_lem w u ^ 2) := by
        unfold monoProdDef
        rw [mvpoly_poly_tot_deg_le_lem_206, map_mul, map_mul, ← h4]
        refine div_le_div_of_nonneg_right ?_ zero_le
        calc w (u x) * (w (u y) * w (∏ i ∈ (Finset.univ.erase x).erase y, u i)) *
              w (artinGaloisDef_26 D (u x / u y)) ^ 7
            ≤ w (u x) * (w (u y) * norm_le_lem w u ^ 2) * w (artinGaloisDef_26 D (u x / u y)) ^ 7 :=
              mul_le_mul_left (mul_le_mul_right (mul_le_mul_right h_prod_mem_hyp_4 _) _) _
          _ = _ := by ac_rfl
    _ = pp D w u x y := by
        rw [mul_div_mul_right _ _ (pow_ne_zero 2 hN)]
        unfold pp
        rw [map_mul, map_mul, map_pow]
    _ ≤ tensor_liouville_eq_lem D w u :=
        Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (x, y))

theorem combinatorics_graph_eq_lem_2286 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    det_deriv_eq_lem_6 D w δ (u ∘ σ) =
      monoProdDef w u (w (combinatoricsGraphDef_306 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)))) := by
  unfold det_deriv_eq_lem_6 monoProdDef
  rw [combinatorics_graph_eq_lem_5642, map_mul, map_pow]
  have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [hp]
  rfl

theorem combinatorics_graph_le_lem_596 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) {x y c : Fin 4} (hxc : x ≠ c) (hyc : y ≠ c) :
    monoProdDef w u (w (combinatoricsGraphDef_306 D δ (u x / u c) (u y / u c))) ≤
        max (monoProdDef w u (w (combinatoricsGraphDef_170 D δ (u x) (u y) (u c)))) (tensor_liouville_eq_lem D w u) ∧
      monoProdDef w u (w (combinatoricsGraphDef_170 D δ (u x) (u y) (u c))) ≤
        max (monoProdDef w u (w (combinatoricsGraphDef_306 D δ (u x / u c) (u y / u c)))) (tensor_liouville_eq_lem D w u) := by
  have h := combinatorics_graph_le_lem_2962 D w δ hδ h2 (hu x) (hu y) (hu c)
  have hm : monoProdDef w u (max (w (artinGaloisDef_26 D (u x / u c))) (w (artinGaloisDef_26 D (u y / u c)))) ≤ tensor_liouville_eq_lem D w u := by
    rw [(mono_prop_lem_10 w u).map_max]
    exact max_le (combinatorics_graph_le_lem_1162 D w u hu hxc) (combinatorics_graph_le_lem_1162 D w u hu hyc)
  constructor
  · refine combinatorics_graph_le_lem_868 w u ?_ hm
    have e : combinatoricsGraphDef_306 D δ (u x / u c) (u y / u c) = combinatoricsGraphDef_170 D δ (u x) (u y) (u c) +
        (combinatoricsGraphDef_306 D δ (u x / u c) (u y / u c) - combinatoricsGraphDef_170 D δ (u x) (u y) (u c)) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le_max le_rfl h)
  · refine combinatorics_graph_le_lem_868 w u ?_ hm
    have e : combinatoricsGraphDef_170 D δ (u x) (u y) (u c) = combinatoricsGraphDef_306 D δ (u x / u c) (u y / u c) -
        (combinatoricsGraphDef_306 D δ (u x / u c) (u y / u c) - combinatoricsGraphDef_170 D δ (u x) (u y) (u c)) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le_max le_rfl h)

theorem combinatorics_graph_prop_lem_1354 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (hK : SchemesCurvesNs38) (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (w : Valuation F Γ) (δ q : F → F) (h_le_hyp_3960 : w 2 < 1) (hδ : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q)
    (h2 : (2 : F) ≠ 0) (σ : Perm (Fin 4)) {a e c : Fin 4} (ha : σ 0 = a) (h1 : σ 1 = 0)
    (he : σ 2 = e) (hc : σ 3 = c) (hu0 : w (u 0) = norm_le_lem w u) (huc : w (u c) = norm_le_lem w u) :
    monoProdDef w u (w (combinatoricsGraphDef_170 D δ (u 0) (u e) (u c))) ≤
      max (monoProdDef w u (w (combinatoricsGraphDef_170 D δ (u a) (u e) (u c)))) (tensor_liouville_eq_lem D w u) := by
  have hc3 : w ((u ∘ σ) 3) = norm_le_lem w (u ∘ σ) := by
    rw [combinatorics_graph_eq_lem_5642]
    show w (u (σ 3)) = _
    rw [hc]
    exact huc
  have hk := (hK K F D (u ∘ σ) (combinatorics_graph_prop_lem_1034 hu σ) w δ q h_le_hyp_3960 hδ hq hc3).1
  simp only [Function.comp_apply, ha, h1, he, hc] at hk
  have coeff_ne_zero_of_val_lem := hu.ne
  have hac : a ≠ c := by rw [← ha, ← hc]; exact σ.injective.ne (by decide)
  have artin_galois_eq_lem_7246 : e ≠ c := by rw [← he, ← hc]; exact σ.injective.ne (by decide)
  have h_step_hyp_32024 : (0 : Fin 4) ≠ c := by rw [← h1, ← hc]; exact σ.injective.ne (by decide)
  have hA := combinatorics_graph_le_lem_2962 D w δ hδ h2 (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem e) (coeff_ne_zero_of_val_lem c)
  have hB := combinatorics_graph_le_lem_2962 D w δ hδ h2 (coeff_ne_zero_of_val_lem a) (coeff_ne_zero_of_val_lem e) (coeff_ne_zero_of_val_lem c)
  have e1 : u 0 * combinatoricsGraphDef_170 D δ (u 0) (u e) (u c) =
      (u 0 * combinatoricsGraphDef_306 D δ (u 0 / u c) (u e / u c) + u a * combinatoricsGraphDef_306 D δ (u a / u c) (u e / u c)) -
        u a * combinatoricsGraphDef_170 D δ (u a) (u e) (u c) -
        u a * (combinatoricsGraphDef_306 D δ (u a / u c) (u e / u c) - combinatoricsGraphDef_170 D δ (u a) (u e) (u c)) -
        u 0 * (combinatoricsGraphDef_306 D δ (u 0 / u c) (u e / u c) - combinatoricsGraphDef_170 D δ (u 0) (u e) (u c)) := by ring
  have hN : norm_le_lem w u ≠ 0 := by rw [← hu0]; exact (map_ne_zero w).mpr (coeff_ne_zero_of_val_lem 0)
  have matrix_linear_mem_lem_2736 : w (u a) ≤ norm_le_lem w u := combinatorics_graph_le_lem_346 w u a
  have key : norm_le_lem w u * w (combinatoricsGraphDef_170 D δ (u 0) (u e) (u c)) ≤
      norm_le_lem w u * max (w (combinatoricsGraphDef_170 D δ (u a) (u e) (u c)))
        (max (max (w (artinGaloisDef_26 D (u 0 / u c))) (w (artinGaloisDef_26 D (u e / u c)))) (w (artinGaloisDef_26 D (u a / u c)))) := by
    rw [← hu0, ← map_mul, e1, hu0]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · refine hk.trans ?_
      rw [map_mul, huc]
      exact mul_le_mul_right (le_max_of_le_right (le_max_of_le_left (le_max_right _ _))) _
    · rw [map_mul]
      exact (mul_le_mul_left matrix_linear_mem_lem_2736 _).trans (mul_le_mul_right (le_max_left _ _) _)
    · rw [map_mul]
      refine (mul_le_mul_left matrix_linear_mem_lem_2736 _).trans (mul_le_mul_right ?_ _)
      refine hB.trans (max_le ?_ ?_)
      · exact le_max_of_le_right (le_max_right _ _)
      · exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
    · rw [map_mul, hu0]
      exact mul_le_mul_right (hA.trans (le_max_of_le_right (le_max_left _ _))) _
  have artin_galois_eq_lem_4406 := (mul_le_mul_iff_of_pos_left (zero_lt_iff.mpr hN)).mp key
  refine combinatorics_graph_le_lem_868 w u artin_galois_eq_lem_4406 ?_
  rw [(mono_prop_lem_10 w u).map_max, (mono_prop_lem_10 w u).map_max]
  exact max_le (max_le (combinatorics_graph_le_lem_1162 D w u coeff_ne_zero_of_val_lem h_step_hyp_32024) (combinatorics_graph_le_lem_1162 D w u coeff_ne_zero_of_val_lem artin_galois_eq_lem_7246))
    (combinatorics_graph_le_lem_1162 D w u coeff_ne_zero_of_val_lem hac)

theorem combinatorics_graph_eq_lem_2724 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x y c : F) : combinatoricsGraphDef_170 D δ y c x = combinatoricsGraphDef_170 D δ x y c := by
  unfold combinatoricsGraphDef_170; ring

theorem combinatorics_graph_exists_lem_436 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (hu0 : w (u 0) = norm_le_lem w u) :
    ∃ c, c ≠ 0 ∧ w (u c) = norm_le_lem w u := by
  by_contra hcon
  push_neg at hcon
  have hlt : ∀ c, c ≠ 0 → w (u c) < norm_le_lem w u :=
    fun c hc => lt_of_le_of_ne (combinatorics_graph_le_lem_346 w u c) (hcon c hc)
  have hs := hu.eq
  rw [Fin.sum_univ_four] at hs
  have e : u 0 = -(u 1 + u 2 + u 3) := by linear_combination hs
  have h' : w (u 0) < norm_le_lem w u := by
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (hlt 1 (by decide)) (hlt 2 (by decide)))
      (hlt 3 (by decide))
  exact h'.ne hu0

theorem combinatorics_graph_le_lem_2468 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) {e : Γ}
    {P X Y Z : F} (h : P = X + Y + Z) (hP : monoProdDef w u (w P) ≤ e)
    (hX : monoProdDef w u (w X) ≤ e) (hY : monoProdDef w u (w Y) ≤ e) :
    monoProdDef w u (w Z) ≤ e := by
  have complexAnalyticDef_58 : Z = P - X - Y := by rw [h]; ring
  have hw : w Z ≤ max (max (w P) (w X)) (w Y) := by
    rw [complexAnalyticDef_58]
    exact (Valuation.map_sub _ _ _).trans (max_le_max (Valuation.map_sub _ _ _) le_rfl)
  refine (mono_prop_lem_10 w u hw).trans ?_
  rw [(mono_prop_lem_10 w u).map_max, (mono_prop_lem_10 w u).map_max]
  exact max_le (max_le hP hX) hY

theorem combinatorics_graph_le_lem_3072 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (hK : SchemesCurvesNs38) (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (w : Valuation F Γ) (δ q : F → F) (h_le_hyp_3960 : w 2 < 1) (hδ : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q)
    (h2 : (2 : F) ≠ 0) (hu0 : w (u 0) = norm_le_lem w u) :
    monoProdDef w u (w (combinatoricsGraphDef_170 D δ (u 0) (u 2) (u 3))) ≤
        max (monoProdDef w u (w (combinatoricsGraphDef_170 D δ (u 1) (u 2) (u 3)))) (tensor_liouville_eq_lem D w u) ∧
      monoProdDef w u (w (combinatoricsGraphDef_170 D δ (u 1) (u 0) (u 3))) ≤
        max (monoProdDef w u (w (combinatoricsGraphDef_170 D δ (u 1) (u 2) (u 3)))) (tensor_liouville_eq_lem D w u) ∧
      monoProdDef w u (w (combinatoricsGraphDef_170 D δ (u 1) (u 2) (u 0))) ≤
        max (monoProdDef w u (w (combinatoricsGraphDef_170 D δ (u 1) (u 2) (u 3)))) (tensor_liouville_eq_lem D w u) := by
  have hsum : combinatoricsGraphDef_170 D δ (u 1) (u 2) (u 3) = combinatoricsGraphDef_170 D δ (u 0) (u 2) (u 3) +
      combinatoricsGraphDef_170 D δ (u 1) (u 0) (u 3) + combinatoricsGraphDef_170 D δ (u 1) (u 2) (u 0) := by
    unfold combinatoricsGraphDef_170; ring
  have hP : monoProdDef w u (w (combinatoricsGraphDef_170 D δ (u 1) (u 2) (u 3))) ≤
      max (monoProdDef w u (w (combinatoricsGraphDef_170 D δ (u 1) (u 2) (u 3)))) (tensor_liouville_eq_lem D w u) :=
    le_max_left _ _
  obtain ⟨c, hc0, huc⟩ := combinatorics_graph_exists_lem_436 w u hu hu0
  fin_cases c
  · exact absurd rfl hc0
  · have linear_recurrence_eq_lem_500 := combinatorics_graph_prop_lem_1354 hK D u hu w δ q h_le_hyp_3960 hδ hq h2
      (Equiv.ofBijective ![2, 0, 3, 1] (by decide)) (a := 2) (e := 3) (c := 1)
      rfl rfl rfl rfl hu0 huc
    have linear_recurrence_eq_lem_320 := combinatorics_graph_prop_lem_1354 hK D u hu w δ q h_le_hyp_3960 hδ hq h2
      (Equiv.ofBijective ![3, 0, 2, 1] (by decide)) (a := 3) (e := 2) (c := 1)
      rfl rfl rfl rfl hu0 huc
    have e1 : combinatoricsGraphDef_170 D δ (u 0) (u 3) (u 1) = combinatoricsGraphDef_170 D δ (u 1) (u 0) (u 3) := by
      unfold combinatoricsGraphDef_170; ring
    have e2 : combinatoricsGraphDef_170 D δ (u 2) (u 3) (u 1) = combinatoricsGraphDef_170 D δ (u 1) (u 2) (u 3) := by
      unfold combinatoricsGraphDef_170; ring
    have matrix_linear_eq_lem_9940 : combinatoricsGraphDef_170 D δ (u 0) (u 2) (u 1) = - combinatoricsGraphDef_170 D δ (u 1) (u 2) (u 0) := by
      unfold combinatoricsGraphDef_170; ring
    have matrix_linear_eq_lem_662 : combinatoricsGraphDef_170 D δ (u 3) (u 2) (u 1) = - combinatoricsGraphDef_170 D δ (u 1) (u 2) (u 3) := by
      unfold combinatoricsGraphDef_170; ring
    rw [e1, e2] at linear_recurrence_eq_lem_500
    rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662] at linear_recurrence_eq_lem_320
    simp only [Valuation.map_neg] at linear_recurrence_eq_lem_320
    exact ⟨combinatorics_graph_le_lem_2468 w u (by linear_combination hsum) hP linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩
  · have linear_recurrence_eq_lem_486 := combinatorics_graph_prop_lem_1354 hK D u hu w δ q h_le_hyp_3960 hδ hq h2
      (Equiv.ofBijective ![1, 0, 3, 2] (by decide)) (a := 1) (e := 3) (c := 2)
      rfl rfl rfl rfl hu0 huc
    have linear_recurrence_eq_lem_320 := combinatorics_graph_prop_lem_1354 hK D u hu w δ q h_le_hyp_3960 hδ hq h2
      (Equiv.ofBijective ![3, 0, 1, 2] (by decide)) (a := 3) (e := 1) (c := 2)
      rfl rfl rfl rfl hu0 huc
    have e1 : combinatoricsGraphDef_170 D δ (u 0) (u 3) (u 2) = - combinatoricsGraphDef_170 D δ (u 0) (u 2) (u 3) := by
      unfold combinatoricsGraphDef_170; ring
    have e2 : combinatoricsGraphDef_170 D δ (u 1) (u 3) (u 2) = - combinatoricsGraphDef_170 D δ (u 1) (u 2) (u 3) := by
      unfold combinatoricsGraphDef_170; ring
    have matrix_linear_eq_lem_9940 : combinatoricsGraphDef_170 D δ (u 0) (u 1) (u 2) = combinatoricsGraphDef_170 D δ (u 1) (u 2) (u 0) := by
      unfold combinatoricsGraphDef_170; ring
    have matrix_linear_eq_lem_662 : combinatoricsGraphDef_170 D δ (u 3) (u 1) (u 2) = combinatoricsGraphDef_170 D δ (u 1) (u 2) (u 3) := by
      unfold combinatoricsGraphDef_170; ring
    rw [e1, e2] at linear_recurrence_eq_lem_486
    rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662] at linear_recurrence_eq_lem_320
    simp only [Valuation.map_neg] at linear_recurrence_eq_lem_486
    exact ⟨linear_recurrence_eq_lem_486, combinatorics_graph_le_lem_2468 w u (by linear_combination hsum) hP linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_320⟩
  · have linear_recurrence_eq_lem_486 := combinatorics_graph_prop_lem_1354 hK D u hu w δ q h_le_hyp_3960 hδ hq h2
      (Equiv.ofBijective ![1, 0, 2, 3] (by decide)) (a := 1) (e := 2) (c := 3)
      rfl rfl rfl rfl hu0 huc
    have linear_recurrence_eq_lem_500 := combinatorics_graph_prop_lem_1354 hK D u hu w δ q h_le_hyp_3960 hδ hq h2
      (Equiv.ofBijective ![2, 0, 1, 3] (by decide)) (a := 2) (e := 1) (c := 3)
      rfl rfl rfl rfl hu0 huc
    have e1 : combinatoricsGraphDef_170 D δ (u 0) (u 1) (u 3) = - combinatoricsGraphDef_170 D δ (u 1) (u 0) (u 3) := by
      unfold combinatoricsGraphDef_170; ring
    have e2 : combinatoricsGraphDef_170 D δ (u 2) (u 1) (u 3) = - combinatoricsGraphDef_170 D δ (u 1) (u 2) (u 3) := by
      unfold combinatoricsGraphDef_170; ring
    rw [e1, e2] at linear_recurrence_eq_lem_500
    simp only [Valuation.map_neg] at linear_recurrence_eq_lem_500
    exact ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, combinatorics_graph_le_lem_2468 w u (by linear_combination hsum) hP linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500⟩

theorem combinatorics_graph_prop_lem_804 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (hK : SchemesCurvesNs38) (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (w : Valuation F Γ) (δ q : F → F) (h_le_hyp_3960 : w 2 < 1) (hδ : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q)
    (h2 : (2 : F) ≠ 0) (hu0 : w (u 0) = norm_le_lem w u) (i : Fin 3) :
    max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) =
      max (tensor_liouville_eq_lem D w u) (det_deriv_eq_lem_6 D w δ (coreArithmeticDef_2112 i u)) := by
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩ := combinatorics_graph_le_lem_3072 hK D u hu w δ q h_le_hyp_3960 hδ hq h2 hu0
  have coeff_ne_zero_of_val_lem := hu.ne
  set B := monoProdDef w u (w (combinatoricsGraphDef_170 D δ (u 1) (u 2) (u 3))) with h_step_hyp_21066
  set E := tensor_liouville_eq_lem D w u
  have matrix_eq_zero_lem_168 : det_deriv_eq_lem_6 D w δ (coreArithmeticDef_2112 i u) ≤ max B E ∧ B ≤ max (det_deriv_eq_lem_6 D w δ (coreArithmeticDef_2112 i u)) E := by
    have ht : coreArithmeticDef_2112 i u = u ∘ Equiv.swap 1 i.succ := rfl
    rw [ht, combinatorics_graph_eq_lem_2286]
    fin_cases i
    · have e1 : (Equiv.swap (1 : Fin 4) 1) 1 = 1 := rfl
      have e2 : (Equiv.swap (1 : Fin 4) 1) 2 = 2 := rfl
      have matrix_linear_eq_lem_9940 : (Equiv.swap (1 : Fin 4) 1) 3 = 3 := rfl
      show monoProdDef w u (w (combinatoricsGraphDef_306 D δ (u ((Equiv.swap (1 : Fin 4) 1) 1) /
          u ((Equiv.swap (1 : Fin 4) 1) 3))
        (u ((Equiv.swap (1 : Fin 4) 1) 2) / u ((Equiv.swap (1 : Fin 4) 1) 3)))) ≤ max B E ∧ _
      rw [e1, e2, matrix_linear_eq_lem_9940]
      have := combinatorics_graph_le_lem_596 D w δ hδ h2 u coeff_ne_zero_of_val_lem (x := 1) (y := 2) (c := 3) (by decide) (by decide)
      exact this
    · have e1 : (Equiv.swap (1 : Fin 4) 2) 1 = 2 := rfl
      have e2 : (Equiv.swap (1 : Fin 4) 2) 2 = 1 := rfl
      have matrix_linear_eq_lem_9940 : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := rfl
      show monoProdDef w u (w (combinatoricsGraphDef_306 D δ (u ((Equiv.swap (1 : Fin 4) 2) 1) /
          u ((Equiv.swap (1 : Fin 4) 2) 3))
        (u ((Equiv.swap (1 : Fin 4) 2) 2) / u ((Equiv.swap (1 : Fin 4) 2) 3)))) ≤ max B E ∧ _
      rw [e1, e2, matrix_linear_eq_lem_9940]
      have := combinatorics_graph_le_lem_596 D w δ hδ h2 u coeff_ne_zero_of_val_lem (x := 2) (y := 1) (c := 3) (by decide) (by decide)
      have e : combinatoricsGraphDef_170 D δ (u 2) (u 1) (u 3) = - combinatoricsGraphDef_170 D δ (u 1) (u 2) (u 3) := by
        unfold combinatoricsGraphDef_170; ring
      rw [e, Valuation.map_neg] at this
      exact this
    · have e1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := rfl
      have e2 : (Equiv.swap (1 : Fin 4) 3) 2 = 2 := rfl
      have matrix_linear_eq_lem_9940 : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := rfl
      show monoProdDef w u (w (combinatoricsGraphDef_306 D δ (u ((Equiv.swap (1 : Fin 4) 3) 1) /
          u ((Equiv.swap (1 : Fin 4) 3) 3))
        (u ((Equiv.swap (1 : Fin 4) 3) 2) / u ((Equiv.swap (1 : Fin 4) 3) 3)))) ≤ max B E ∧ _
      rw [e1, e2, matrix_linear_eq_lem_9940]
      have := combinatorics_graph_le_lem_596 D w δ hδ h2 u coeff_ne_zero_of_val_lem (x := 3) (y := 2) (c := 1) (by decide) (by decide)
      have e : combinatoricsGraphDef_170 D δ (u 3) (u 2) (u 1) = - combinatoricsGraphDef_170 D δ (u 1) (u 2) (u 3) := by
        unfold combinatoricsGraphDef_170; ring
      rw [e, Valuation.map_neg] at this
      exact this
  have hT : ∀ k, det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k) ≤ max B E := by
    intro k
    rw [combinatorics_graph_eq_lem_2286]
    fin_cases k
    · have e1 : (Equiv.swap (0 : Fin 4) 0) 1 = 1 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 0) 2 = 2 := rfl
      have matrix_linear_eq_lem_9940 : (Equiv.swap (0 : Fin 4) 0) 3 = 3 := rfl
      show monoProdDef w u (w (combinatoricsGraphDef_306 D δ (u ((Equiv.swap (0 : Fin 4) 0) 1) /
          u ((Equiv.swap (0 : Fin 4) 0) 3))
        (u ((Equiv.swap (0 : Fin 4) 0) 2) / u ((Equiv.swap (0 : Fin 4) 0) 3)))) ≤ max B E
      rw [e1, e2, matrix_linear_eq_lem_9940]
      exact (combinatorics_graph_le_lem_596 D w δ hδ h2 u coeff_ne_zero_of_val_lem (x := 1) (y := 2) (c := 3) (by decide) (by decide)).1
    · have e1 : (Equiv.swap (0 : Fin 4) 1) 1 = 0 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := rfl
      have matrix_linear_eq_lem_9940 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := rfl
      show monoProdDef w u (w (combinatoricsGraphDef_306 D δ (u ((Equiv.swap (0 : Fin 4) 1) 1) /
          u ((Equiv.swap (0 : Fin 4) 1) 3))
        (u ((Equiv.swap (0 : Fin 4) 1) 2) / u ((Equiv.swap (0 : Fin 4) 1) 3)))) ≤ max B E
      rw [e1, e2, matrix_linear_eq_lem_9940]
      exact combinatorics_graph_le_lem_208
        (combinatorics_graph_le_lem_596 D w δ hδ h2 u coeff_ne_zero_of_val_lem (x := 0) (y := 2) (c := 3) (by decide) (by decide)).1 p1
    · have e1 : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := rfl
      have matrix_linear_eq_lem_9940 : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := rfl
      show monoProdDef w u (w (combinatoricsGraphDef_306 D δ (u ((Equiv.swap (0 : Fin 4) 2) 1) /
          u ((Equiv.swap (0 : Fin 4) 2) 3))
        (u ((Equiv.swap (0 : Fin 4) 2) 2) / u ((Equiv.swap (0 : Fin 4) 2) 3)))) ≤ max B E
      rw [e1, e2, matrix_linear_eq_lem_9940]
      exact combinatorics_graph_le_lem_208
        (combinatorics_graph_le_lem_596 D w δ hδ h2 u coeff_ne_zero_of_val_lem (x := 1) (y := 0) (c := 3) (by decide) (by decide)).1 p2
    · have e1 : (Equiv.swap (0 : Fin 4) 3) 1 = 1 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 3) 2 = 2 := rfl
      have matrix_linear_eq_lem_9940 : (Equiv.swap (0 : Fin 4) 3) 3 = 0 := rfl
      show monoProdDef w u (w (combinatoricsGraphDef_306 D δ (u ((Equiv.swap (0 : Fin 4) 3) 1) /
          u ((Equiv.swap (0 : Fin 4) 3) 3))
        (u ((Equiv.swap (0 : Fin 4) 3) 2) / u ((Equiv.swap (0 : Fin 4) 3) 3)))) ≤ max B E
      rw [e1, e2, matrix_linear_eq_lem_9940]
      exact combinatorics_graph_le_lem_208
        (combinatorics_graph_le_lem_596 D w δ hδ h2 u coeff_ne_zero_of_val_lem (x := 1) (y := 2) (c := 0) (by decide) (by decide)).1 core_arithmetic_ne_zero_lem_70
  have val_fld_2864 : B ≤ max (det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 0)) E := by
    rw [combinatorics_graph_eq_lem_2286]
    have e1 : (Equiv.swap (0 : Fin 4) 0) 1 = 1 := rfl
    have e2 : (Equiv.swap (0 : Fin 4) 0) 2 = 2 := rfl
    have matrix_linear_eq_lem_9940 : (Equiv.swap (0 : Fin 4) 0) 3 = 3 := rfl
    show B ≤ max (monoProdDef w u (w (combinatoricsGraphDef_306 D δ (u ((Equiv.swap (0 : Fin 4) 0) 1) /
        u ((Equiv.swap (0 : Fin 4) 0) 3))
      (u ((Equiv.swap (0 : Fin 4) 0) 2) / u ((Equiv.swap (0 : Fin 4) 0) 3))))) E
    rw [e1, e2, matrix_linear_eq_lem_9940]
    exact (combinatorics_graph_le_lem_596 D w δ hδ h2 u coeff_ne_zero_of_val_lem (x := 1) (y := 2) (c := 3) (by decide) (by decide)).2
  apply le_antisymm
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    rw [max_comm]
    exact combinatorics_graph_le_lem_208 (hT k) matrix_eq_zero_lem_168.2
  · refine max_le (le_max_left _ _) ?_
    have h1 := combinatorics_graph_le_lem_208 matrix_eq_zero_lem_168.1 val_fld_2864
    refine h1.trans (max_le ?_ (le_max_left _ _))
    exact le_max_of_le_right (Finset.le_sup (f := fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k))
      (Finset.mem_univ 0))

theorem combinatorics_graph_iff_lem_318 {a b a' b' : Γ} (h : (a = 0 ↔ a' = 0) ∧ matrixLinearDef_900 a = matrixLinearDef_900 a')
    (h' : (b = 0 ↔ b' = 0) ∧ matrixLinearDef_900 b = matrixLinearDef_900 b') :
    (a / b = 0 ↔ a' / b' = 0) ∧ matrixLinearDef_900 (a / b) = matrixLinearDef_900 (a' / b') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact combinatorics_graph_iff_lem_20 h (combinatorics_graph_iff_lem_54 h')

theorem combinatorics_graph_iff_lem_336 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (g : F) :
    (S.w d g = 0 ↔ S.polynomial_rings_lt_lem_158 g = 0) ∧ matrixLinearDef_900 (S.w d g) = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g) :=
  ⟨by simp only [map_eq_zero], S.size d g⟩

theorem combinatorics_graph_iff_lem_36 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (u : Fin 4 → F) :
    ((tensor_liouville_eq_lem D (S.w d) u = 0 ↔ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u = 0) ∧ matrixLinearDef_900 (tensor_liouville_eq_lem D (S.w d) u) = matrixLinearDef_900 (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u)) ∧
      ((polynomial_rings_eq_lem_2 D (S.w d) u = 0 ↔ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u = 0) ∧ matrixLinearDef_900 (polynomial_rings_eq_lem_2 D (S.w d) u) = matrixLinearDef_900 (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 u)) := by
  have hA : (norm_le_lem (S.w d) u = 0 ↔ norm_le_lem S.polynomial_rings_lt_lem_158 u = 0) ∧ matrixLinearDef_900 (norm_le_lem (S.w d) u) = matrixLinearDef_900 (norm_le_lem S.polynomial_rings_lt_lem_158 u) :=
    combinatorics_graph_iff_lem_444 _ _ _ fun i => combinatorics_graph_iff_lem_336 S d (u i)
  have hp : ∀ i j, (pp D (S.w d) u i j = 0 ↔ pp D S.polynomial_rings_lt_lem_158 u i j = 0) ∧
      matrixLinearDef_900 (pp D (S.w d) u i j) = matrixLinearDef_900 (pp D S.polynomial_rings_lt_lem_158 u i j) := by
    intro i j
    unfold pp
    exact combinatorics_graph_iff_lem_318 (combinatorics_graph_iff_lem_336 S d _) (combinatorics_graph_iff_lem_238 hA 2)
  unfold tensor_liouville_eq_lem polynomial_rings_eq_lem_2
  exact ⟨combinatorics_graph_iff_lem_444 _ _ _ fun c => hp c.1 c.2, combinatorics_graph_iff_lem_346 (hp 0 1) (hp 2 3)⟩

theorem combinatorics_graph_le_lem_998 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) : polynomial_rings_eq_lem_2 D w u ≤ tensor_liouville_eq_lem D w u := by
  unfold polynomial_rings_eq_lem_2
  exact max_le
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 1)))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (2, 3)))

theorem combinatorics_graph_ne_zero_lem_256 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) : tensor_liouville_eq_lem D w u ≠ 0 := by
  obtain ⟨a, b, hab⟩ := hu.core_arithmetic_exists_lem_1016
  have coeff_ne_zero_of_val_lem := hu.ne
  have hN : norm_le_lem w u ≠ 0 := fun h => coeff_ne_zero_of_val_lem 0 ((map_eq_zero w).mp
    (le_antisymm (h ▸ combinatorics_graph_le_lem_346 w u 0) zero_le))
  intro h
  have hle : pp D w u a b ≤ tensor_liouville_eq_lem D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (a, b))
  rw [h] at hle
  have h0 : pp D w u a b = 0 := le_antisymm hle zero_le
  unfold pp at h0
  rcases div_eq_zero_iff.mp h0 with h1 | h1
  · rw [map_eq_zero] at h1
    have hom : artinGaloisDef_26 D (u a / u b) ≠ 0 := div_ne_zero hab (div_ne_zero (coeff_ne_zero_of_val_lem a) (coeff_ne_zero_of_val_lem b))
    exact mul_ne_zero (mul_ne_zero (coeff_ne_zero_of_val_lem a) (coeff_ne_zero_of_val_lem b)) (pow_ne_zero 7 hom) h1
  · exact pow_ne_zero 2 hN h1

theorem combinatorics_graph_prop_lem_992 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (polynomial_rings_eq_lem_1442 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0)
    (hq : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (i : Fin 3) (hi : polynomial_rings_eq_lem_2 D (S.w d) (coreArithmeticDef_2112 i u) < tensor_liouville_eq_lem D (S.w d) u) (h0 : ¬ IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u) (hN : ¬ MatrixLinearExpansionNs D (S.w d) (coreArithmeticDef_2112 i u))
    (hd : S.w d (coreArithmeticDef_2112 i u 0) = norm_le_lem (S.w d) (coreArithmeticDef_2112 i u)) :
    matrixLinearDef_900 (combinatoricsGraphDef_342 D (S.w d) (S.δ d) (coreArithmeticDef_2112 i u)) = matrixLinearDef_900 (PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u) := by
  classical
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hK : SchemesCurvesNs38 := hA.2.2.1
  have coeff_ne_zero_of_val_lem := hu.ne
  have h_lt_hyp_1916 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have abs_sum_le_lem_246 : coreArithmeticDef_2112 i u 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have h_step_hyp_52362 : ∀ w : Valuation F Γ, tensor_liouville_eq_lem D w (coreArithmeticDef_2112 i u) = tensor_liouville_eq_lem D w u :=
    fun w => combinatorics_graph_eq_lem_5378 D w u _
  have h_step_hyp_37704 : ∀ w : Valuation F Γ, norm_le_lem w (coreArithmeticDef_2112 i u) = norm_le_lem w u := fun w => combinatorics_graph_eq_lem_5642 w u _
  have hd' : S.w d (u 0) = norm_le_lem (S.w d) u := by rw [← h_step_hyp_37704, ← hd, abs_sum_le_lem_246]
  have hu0 : S.polynomial_rings_lt_lem_158 (u 0) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    apply le_antisymm (combinatorics_graph_le_lem_346 _ u 0)
    refine Finset.sup_le fun j _ => ?_
    have hj : S.w d (u j) ≤ S.w d (u 0) := (combinatorics_graph_le_lem_346 _ u j).trans hd'.ge
    have hl := combinatorics_graph_ne_zero_lem_476 ((_root_.map_ne_zero _).mpr (coeff_ne_zero_of_val_lem j)) hj
    rw [S.size, S.size] at hl
    exact combinatorics_graph_le_lem_1310 ((_root_.map_ne_zero _).mpr (coeff_ne_zero_of_val_lem j))
      ((_root_.map_ne_zero _).mpr (coeff_ne_zero_of_val_lem 0))
      (S.prop_fld_810 _) (S.prop_fld_810 _) hl
  have hP := combinatorics_graph_prop_lem_804 hK D u hu S.polynomial_rings_lt_lem_158 S.δ0 q0 h_lt_hyp_1916 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442 h2 hu0 i
  have h_eq_hyp_1778 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u =
      max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i u)) (det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_2112 i u)) ^ 14 := by
    unfold PolynomialRingsNs1248
    rw [dif_neg h0, hP, h_step_hyp_52362]
  have artin_galois_eq_lem_4258 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (coreArithmeticDef_2112 i u) := combinatorics_graph_prop_lem_1034 hu _
  have h_step_hyp_4904 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i u) ≠ 0 := combinatorics_graph_ne_zero_lem_256 D S.polynomial_rings_lt_lem_158 _ artin_galois_eq_lem_4258
  have h_ne_zero_hyp_352 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i u) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i u) := by
    refine le_antisymm (combinatorics_graph_le_lem_998 D _ _) ?_
    rw [h_step_hyp_52362]
    exact not_lt.mp fun h => h0 ⟨i, h⟩
  obtain ⟨h_le_hyp_11748, hNe⟩ := combinatorics_graph_iff_lem_36 D S d (coreArithmeticDef_2112 i u)
  have h_tot_deg_le_hyp_34 : tensor_liouville_eq_lem D (S.w d) (coreArithmeticDef_2112 i u) ≠ 0 := fun h => h_step_hyp_4904 (h_le_hyp_11748.1.mp h)
  have h_tot_deg_le_hyp_6 : polynomial_rings_eq_lem_2 D (S.w d) (coreArithmeticDef_2112 i u) ≠ 0 := fun h => h_step_hyp_4904 (h_ne_zero_hyp_352 ▸ hNe.1.mp h)
  have h_step_hyp_6798 : matrixLinearDef_900 (polynomial_rings_eq_lem_2 D (S.w d) (coreArithmeticDef_2112 i u)) = matrixLinearDef_900 (tensor_liouville_eq_lem D (S.w d) (coreArithmeticDef_2112 i u)) := by
    rw [hNe.2, h_le_hyp_11748.2, h_ne_zero_hyp_352]
  have hC := artin_galois_prop_lem_2148 K F D S d (coreArithmeticDef_2112 i u)
  have hjs : prodDef_92 D (S.w d) (S.δ d) (coreArithmeticDef_2112 i u) = det_deriv_eq_lem_6 D (S.w d) (S.δ d) (coreArithmeticDef_2112 i u) := by
    unfold prodDef_92
    rw [if_neg hN, if_pos hd]
  set v := coreArithmeticDef_2112 i u with h_step_hyp_52626
  set E := tensor_liouville_eq_lem D (S.w d) v with h_step_hyp_46612
  set J := det_deriv_eq_lem_6 D (S.w d) (S.δ d) v with h_log_height_sum_hyp_2
  set M := max E J with h_step_hyp_22732
  set s := matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) v with h_step_hyp_2560
  have h_step_hyp_38658 : norm_le_lem (S.w d) v ≠ 0 := by
    rw [h_step_hyp_37704, ← hd']; exact (_root_.map_ne_zero _).mpr (coeff_ne_zero_of_val_lem 0)
  have hs1 : s ≤ 1 := by
    rw [h_step_hyp_2560, matrix_linear_eq_of_mvpoly_poly_lem_4, div_le_one₀ (zero_lt_iff.mpr h_step_hyp_38658)]
    exact min_le_left _ _ |>.trans (max_le (combinatorics_graph_le_lem_346 _ v 0) (combinatorics_graph_le_lem_346 _ v 1))
  have hs0 : s ≠ 0 := by
    rw [h_step_hyp_2560, matrix_linear_eq_of_mvpoly_poly_lem_4]
    refine div_ne_zero ?_ h_step_hyp_38658
    refine ne_of_gt (lt_min ?_ ?_)
    · exact lt_max_of_lt_left (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (artin_galois_eq_lem_4258.ne 0)))
    · exact lt_max_of_lt_left (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (artin_galois_eq_lem_4258.ne 2)))
  have hx : S.w d (v 0 + v 1) / norm_le_lem (S.w d) v ≤ s := by
    rw [h_step_hyp_2560, matrix_linear_eq_of_mvpoly_poly_lem_4]
    refine div_le_div_of_nonneg_right (le_min (Valuation.map_add _ _ _) ?_) zero_le
    have hs := artin_galois_eq_lem_4258.eq
    rw [Fin.sum_univ_four] at hs
    have e : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add _ _ _
  have h_step_hyp_51080 : E ≤ M := le_max_left _ _
  have h_step_hyp_7114 : J ≤ M := le_max_right _ _
  have mvpoly_poly_ideal_exists_lem_42 : combinatoricsGraphDef_342 D (S.w d) (S.δ d) v ≤ M ^ 14 := by
    unfold combinatoricsGraphDef_342
    rw [hjs]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · calc (tensor_liouville_eq_lem D (S.w d) v * polynomial_rings_eq_lem_2 D (S.w d) v) ^ 7 ≤ (M * M) ^ 7 :=
            pow_le_pow_left' (mul_le_mul' h_step_hyp_51080 ((combinatorics_graph_le_lem_998 D _ v).trans h_step_hyp_51080)) 7
        _ = M ^ 14 := by rw [← pow_two, ← pow_mul]
    · have h1 : (S.w d (v 0 + v 1) / norm_le_lem (S.w d) v) ^ 7 ≤ s ^ 5 := by
        calc (S.w d (v 0 + v 1) / norm_le_lem (S.w d) v) ^ 7 ≤ s ^ 7 := pow_le_pow_left' hx 7
          _ = s ^ 5 * s ^ 2 := by rw [← pow_add]
          _ ≤ s ^ 5 := mul_le_of_le_one_right' (pow_le_one' hs1 2)
      have h2' : (S.w d (v 0 + v 1) / norm_le_lem (S.w d) v) ^ 7 * E ^ 2 / s ^ 5 ≤ M ^ 2 := by
        rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 5 hs0)), mul_comm (M ^ 2)]
        exact mul_le_mul' h1 (pow_le_pow_left' h_step_hyp_51080 2)
      calc ((S.w d (v 0 + v 1) / norm_le_lem (S.w d) v) ^ 7 * tensor_liouville_eq_lem D (S.w d) v ^ 2 / s ^ 5) ^ 7
          ≤ (M ^ 2) ^ 7 := pow_le_pow_left' h2' 7
        _ = M ^ 14 := by rw [← pow_mul]
    · calc (s * tensor_liouville_eq_lem D (S.w d) v) ^ 6 * J ^ 8 ≤ M ^ 6 * M ^ 8 :=
            mul_le_mul' (pow_le_pow_left' ((mul_le_of_le_one_left' hs1).trans h_step_hyp_51080) 6)
              (pow_le_pow_left' h_step_hyp_7114 8)
        _ = M ^ 14 := by rw [← pow_add]
    · exact pow_le_pow_left' h_step_hyp_7114 14
  have h_step_hyp_52434 : (E * polynomial_rings_eq_lem_2 D (S.w d) v) ^ 7 ≤ combinatoricsGraphDef_342 D (S.w d) (S.δ d) v := by
    unfold combinatoricsGraphDef_342
    exact le_max_of_le_left (le_max_left _ _)
  have h_lt_hyp_1750 : J ^ 14 ≤ combinatoricsGraphDef_342 D (S.w d) (S.δ d) v := by
    unfold combinatoricsGraphDef_342
    rw [hjs]
    exact le_max_of_le_right (le_max_right _ _)
  have h_le_hyp_8370 : E * polynomial_rings_eq_lem_2 D (S.w d) v ≠ 0 := mul_ne_zero h_tot_deg_le_hyp_34 h_tot_deg_le_hyp_6
  have h_step_hyp_21172 : combinatoricsGraphDef_342 D (S.w d) (S.δ d) v ≠ 0 := fun h =>
    pow_ne_zero 7 h_le_hyp_8370 (le_antisymm (h ▸ h_step_hyp_52434) zero_le)
  have prop_fld_1538 : M ≠ 0 := fun h => h_tot_deg_le_hyp_34 (le_antisymm (h ▸ h_step_hyp_51080) zero_le)
  have h_le_hyp_11024 : matrixLinearDef_900 (combinatoricsGraphDef_342 D (S.w d) (S.δ d) v) = 14 * matrixLinearDef_900 M := by
    have hu1 := combinatorics_graph_ne_zero_lem_476 h_step_hyp_21172 mvpoly_poly_ideal_exists_lem_42
    have val_fld_1682 := combinatorics_graph_ne_zero_lem_476 (pow_ne_zero 7 h_le_hyp_8370) h_step_hyp_52434
    rw [abs_ne_zero_lem_10 prop_fld_1538] at hu1
    rw [abs_ne_zero_lem_10 h_le_hyp_8370, combinatorics_graph_eq_lem_4634 h_tot_deg_le_hyp_34 h_tot_deg_le_hyp_6, h_step_hyp_6798] at val_fld_1682
    push_cast at hu1 val_fld_1682
    by_cases matrix_eq_zero_lem_168 : J = 0
    · have h_le_hyp_9524 : M = E := by rw [h_step_hyp_22732, matrix_eq_zero_lem_168]; exact max_eq_left zero_le
      rw [h_le_hyp_9524] at hu1 ⊢
      linarith
    · have polynomial_rings_mem_of_mvpoly_poly_lem_170 := combinatorics_graph_ne_zero_lem_476 (pow_ne_zero 14 matrix_eq_zero_lem_168) h_lt_hyp_1750
      rw [abs_ne_zero_lem_10 matrix_eq_zero_lem_168] at polynomial_rings_mem_of_mvpoly_poly_lem_170
      push_cast at polynomial_rings_mem_of_mvpoly_poly_lem_170
      rw [h_step_hyp_22732, combinatorics_graph_eq_lem_2056 h_tot_deg_le_hyp_34 matrix_eq_zero_lem_168] at hu1 ⊢
      rcases le_total (matrixLinearDef_900 E) (matrixLinearDef_900 J) with h | h
      · rw [max_eq_right h] at hu1 ⊢; linarith
      · rw [max_eq_left h] at hu1 ⊢; linarith
  have h_le_hyp_13140 : max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 v) (det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 v) ≠ 0 := fun h =>
    h_step_hyp_4904 (le_antisymm (h ▸ le_max_left _ _) zero_le)
  rw [h_le_hyp_11024, h_eq_hyp_1778, abs_ne_zero_lem_10 h_le_hyp_13140, ← hC]
  push_cast
  ring


def combinatoricsGraphDef_168 (r : ℝ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

def combinatoricsGraphDef_196 (γ : Γ) : Γ := if γ = 0 then 0 else combinatoricsGraphDef_168 (matrixLinearDef_900 γ)

theorem combinatorics_graph_eq_lem_2962 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    matrixLinearDef_900 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [matrixLinearDef_900]

theorem combinatorics_graph_eq_lem_1864 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    IsPolynomialRingsIffPred48 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [IsPolynomialRingsIffPred48]

theorem combinatorics_graph_ne_zero_lem_404 (r : ℝ) : matrixLinearDef_900 (combinatoricsGraphDef_168 r) = r := by
  simp [combinatoricsGraphDef_168, combinatorics_graph_eq_lem_2962]

theorem combinatorics_graph_ne_zero_lem_428 (r : ℝ) : combinatoricsGraphDef_168 r ≠ 0 := by
  simp [combinatoricsGraphDef_168]

theorem combinatorics_graph_eq_lem_3744 (r s : ℝ) :
    combinatoricsGraphDef_168 (r + s) = combinatoricsGraphDef_168 r * combinatoricsGraphDef_168 s := by
  simp only [combinatoricsGraphDef_168, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2

theorem abs_ne_zero_lem_326 {r s : ℝ} (h : r ≤ s) : combinatoricsGraphDef_168 r ≤ combinatoricsGraphDef_168 s := by
  simp only [combinatoricsGraphDef_168, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases h.lt_or_eq with h | h
  · exact (Prod.Lex.lt_iff.2 (Or.inl (by simpa using h))).le
  · subst h; exact le_rfl

theorem combinatorics_graph_eq_lem_614 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a * b) = matrixLinearDef_900 a + matrixLinearDef_900 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  simp only [combinatorics_graph_eq_lem_2962, toAdd_mul]
  rfl

theorem combinatorics_graph_ne_zero_lem_126 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : matrixLinearDef_900 a ≤ matrixLinearDef_900 b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [combinatorics_graph_eq_lem_2962]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.1 h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem combinatorics_graph_eq_lem_2258 {a : Γ} (ha : a ≠ 0) (h0 : IsPolynomialRingsIffPred48 a = 0) : a = combinatoricsGraphDef_168 (matrixLinearDef_900 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [combinatorics_graph_eq_lem_1864] at h0
  simp only [combinatoricsGraphDef_168, combinatorics_graph_eq_lem_2962, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  simp only [toAdd_ofAdd, ofLex_toLex]
  ext
  · rfl
  · simp; omega

theorem combinatorics_graph_ne_zero_lem_468 : combinatoricsGraphDef_196 0 = 0 := by simp [combinatoricsGraphDef_196]

theorem combinatorics_graph_eq_lem_94 {a : Γ} (ha : a ≠ 0) : combinatoricsGraphDef_196 a = combinatoricsGraphDef_168 (matrixLinearDef_900 a) := by
  simp [combinatoricsGraphDef_196, ha]

theorem combinatorics_graph_eq_zero_lem_304 (a : Γ) : matrixLinearDef_900 (combinatoricsGraphDef_196 a) = matrixLinearDef_900 a := by
  by_cases ha : a = 0
  · simp [ha, combinatorics_graph_ne_zero_lem_468]
  · rw [combinatorics_graph_eq_lem_94 ha, combinatorics_graph_ne_zero_lem_404]

theorem combinatorics_graph_eq_zero_lem_44 {a : Γ} (h0 : IsPolynomialRingsIffPred48 a = 0) : combinatoricsGraphDef_196 a = a := by
  by_cases ha : a = 0
  · simp [ha, combinatorics_graph_ne_zero_lem_468]
  · rw [combinatorics_graph_eq_lem_94 ha, ← combinatorics_graph_eq_lem_2258 ha h0]

def combinatoricsGraphDef_610 : Γ →*₀ Γ where
  toFun := combinatoricsGraphDef_196
  map_zero' := combinatorics_graph_ne_zero_lem_468
  map_one' := by
    rw [combinatorics_graph_eq_lem_94 one_ne_zero]
    have : matrixLinearDef_900 (1 : Γ) = 0 := by
      have h := combinatorics_graph_eq_lem_614 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
      rw [one_mul] at h; linarith
    rw [this]; rfl
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha, combinatorics_graph_ne_zero_lem_468]
    by_cases hb : b = 0
    · simp [hb, combinatorics_graph_ne_zero_lem_468]
    rw [combinatorics_graph_eq_lem_94 ha, combinatorics_graph_eq_lem_94 hb, combinatorics_graph_eq_lem_94 (mul_ne_zero ha hb),
      combinatorics_graph_eq_lem_614 ha hb, combinatorics_graph_eq_lem_3744]

theorem mono_eq_lem_84 (a : Γ) : combinatoricsGraphDef_610 a = combinatoricsGraphDef_196 a := rfl

theorem mono_ne_zero_lem_4 : Monotone combinatoricsGraphDef_196 := by
  intro a b h
  by_cases ha : a = 0
  · simp [ha, combinatorics_graph_ne_zero_lem_468]
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  rw [combinatorics_graph_eq_lem_94 ha, combinatorics_graph_eq_lem_94 hb]
  exact abs_ne_zero_lem_326 (combinatorics_graph_ne_zero_lem_126 ha h)

theorem combinatorics_graph_eq_lem_2736 (a b : Γ) :
    combinatoricsGraphDef_196 (max a b) = max (combinatoricsGraphDef_196 a) (combinatoricsGraphDef_196 b) :=
  mono_ne_zero_lem_4.map_max

theorem combinatorics_graph_eq_lem_5436 (a b : Γ) :
    combinatoricsGraphDef_196 (min a b) = min (combinatoricsGraphDef_196 a) (combinatoricsGraphDef_196 b) :=
  mono_ne_zero_lem_4.map_min

theorem combinatorics_graph_eq_lem_6338 (a b : Γ) :
    combinatoricsGraphDef_196 (a / b) = combinatoricsGraphDef_196 a / combinatoricsGraphDef_196 b :=
  map_div₀ combinatoricsGraphDef_610 a b

theorem combinatorics_graph_eq_lem_1692 (a b : Γ) :
    combinatoricsGraphDef_196 (a * b) = combinatoricsGraphDef_196 a * combinatoricsGraphDef_196 b :=
  map_mul combinatoricsGraphDef_610 a b

theorem combinatorics_graph_eq_lem_1384 (a : Γ) (n : ℕ) : combinatoricsGraphDef_196 (a ^ n) = combinatoricsGraphDef_196 a ^ n :=
  map_pow combinatoricsGraphDef_610 a n

theorem combinatorics_graph_eq_lem_3998 {ι : Type} (s : Finset ι) (f : ι → Γ) :
    combinatoricsGraphDef_196 (s.sup f) = s.sup fun i => combinatoricsGraphDef_196 (f i) :=
  Finset.apply_sup_eq_sup_comp_of_linearOrder _ mono_ne_zero_lem_4 (by
    show combinatoricsGraphDef_196 ⊥ = ⊥
    exact combinatorics_graph_ne_zero_lem_468)

theorem combinatorics_graph_eq_lem_2708 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : matrixLinearDef_900 a = matrixLinearDef_900 b) :
    combinatoricsGraphDef_196 a = combinatoricsGraphDef_196 b := by
  rw [combinatorics_graph_eq_lem_94 ha, combinatorics_graph_eq_lem_94 hb, h]

theorem combinatorics_graph_eq_lem_4508 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (g : F) : combinatoricsGraphDef_196 (S.w d g) = S.polynomial_rings_lt_lem_158 g := by
  by_cases hg : g = 0
  · simp [hg, combinatorics_graph_ne_zero_lem_468]
  have h1 : S.w d g ≠ 0 := by simpa using hg
  have h2 : S.polynomial_rings_lt_lem_158 g ≠ 0 := by simpa using hg
  rw [combinatorics_graph_eq_lem_94 h1, S.size d g, ← combinatorics_graph_eq_lem_2258 h2 (S.prop_fld_810 g)]

theorem combinatorics_graph_eq_lem_2116 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (g : F) : combinatoricsGraphDef_196 (S.polynomial_rings_lt_lem_158 g) = S.polynomial_rings_lt_lem_158 g :=
  combinatorics_graph_eq_zero_lem_44 (S.prop_fld_810 g)

theorem combinatorics_graph_eq_lem_4154 {F : Type} [Field F] {w' w : Valuation F Γ}
    (hw : ∀ g, combinatoricsGraphDef_196 (w' g) = w g) (v : Fin 4 → F) : combinatoricsGraphDef_196 (norm_le_lem w' v) = norm_le_lem w v := by
  unfold norm_le_lem; rw [combinatorics_graph_eq_lem_3998]; simp only [hw]

theorem combinatorics_graph_eq_lem_1156 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, combinatoricsGraphDef_196 (w' g) = w g) (v : Fin 4 → F) (i j : Fin 4) :
    combinatoricsGraphDef_196 (pp D w' v i j) = pp D w v i j := by
  unfold pp; rw [combinatorics_graph_eq_lem_6338, combinatorics_graph_eq_lem_1384, hw, combinatorics_graph_eq_lem_4154 hw]

theorem combinatorics_graph_eq_lem_928 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, combinatoricsGraphDef_196 (w' g) = w g) (v : Fin 4 → F) :
    combinatoricsGraphDef_196 (tensor_liouville_eq_lem D w' v) = tensor_liouville_eq_lem D w v := by
  unfold tensor_liouville_eq_lem; rw [combinatorics_graph_eq_lem_3998]; simp only [combinatorics_graph_eq_lem_1156 D hw]

theorem combinatorics_graph_eq_lem_6182 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, combinatoricsGraphDef_196 (w' g) = w g) (v : Fin 4 → F) :
    combinatoricsGraphDef_196 (polynomial_rings_eq_lem_2 D w' v) = polynomial_rings_eq_lem_2 D w v := by
  unfold polynomial_rings_eq_lem_2; rw [combinatorics_graph_eq_lem_2736, combinatorics_graph_eq_lem_1156 D hw, combinatorics_graph_eq_lem_1156 D hw]

theorem combinatorics_graph_eq_lem_6198 {F : Type} [Field F] {w' w : Valuation F Γ}
    (hw : ∀ g, combinatoricsGraphDef_196 (w' g) = w g) (v : Fin 4 → F) : combinatoricsGraphDef_196 (matrix_linear_eq_of_mvpoly_poly_lem_4 w' v) = matrix_linear_eq_of_mvpoly_poly_lem_4 w v := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  rw [combinatorics_graph_eq_lem_6338, combinatorics_graph_eq_lem_5436, combinatorics_graph_eq_lem_2736, combinatorics_graph_eq_lem_2736,
    combinatorics_graph_eq_lem_4154 hw]
  simp only [hw]

theorem combinatorics_graph_eq_lem_1362 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, combinatoricsGraphDef_196 (w' g) = w g) (δ : F → F) (v : Fin 4 → F) :
    combinatoricsGraphDef_196 (det_deriv_eq_lem_6 D w' δ v) = det_deriv_eq_lem_6 D w δ v := by
  unfold det_deriv_eq_lem_6; rw [combinatorics_graph_eq_lem_6338, combinatorics_graph_eq_lem_1384, hw, combinatorics_graph_eq_lem_4154 hw]

theorem combinatorics_graph_eq_lem_3518 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, combinatoricsGraphDef_196 (w' g) = w g) (δ : F → F) (v : Fin 4 → F) :
    combinatoricsGraphDef_196 (combinatoricsGraphDef_342 D w' δ v) = max (max ((tensor_liouville_eq_lem D w v * polynomial_rings_eq_lem_2 D w v) ^ 7)
      (((w (v 0 + v 1) / norm_le_lem w v) ^ 7 * tensor_liouville_eq_lem D w v ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 5) ^ 7))
      (max ((matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) ^ 6 * combinatoricsGraphDef_196 (prodDef_92 D w' δ v) ^ 8)
        (combinatoricsGraphDef_196 (prodDef_92 D w' δ v) ^ 14)) := by
  unfold combinatoricsGraphDef_342
  simp only [combinatorics_graph_eq_lem_2736, combinatorics_graph_eq_lem_1384, combinatorics_graph_eq_lem_1692, combinatorics_graph_eq_lem_6338,
    combinatorics_graph_eq_lem_928 D hw, combinatorics_graph_eq_lem_6182 D hw, combinatorics_graph_eq_lem_6198 hw, combinatorics_graph_eq_lem_4154 hw, hw]

theorem combinatorics_graph_le_lem_190 {a b c : Γ} (h : b ≤ c) : a * b ≤ a * c := by gcongr

theorem combinatorics_graph_ne_zero_lem_396 {a b c : Γ} (h : b ≤ c) : b * a ≤ c * a := by gcongr

theorem combinatorics_graph_eq_lem_4656 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D x - artinGaloisDef_26 D y := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

def combinatoricsGraphDef_166 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (x y : F) : F := δ x / x * (D y / y) - δ y / y * (D x / x)

def combinatoricsGraphDef_584 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (x y z : F) : F :=
  (combinatoricsGraphDef_166 D δ x y + combinatoricsGraphDef_166 D δ y z + combinatoricsGraphDef_166 D δ z x) / 2

theorem combinatorics_graph_le_lem_2356 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : ConvexMeasureNs14 2 w δ) {x z : F} (hz : z ≠ 0) :
    w (δ x - x / z * δ z - z * δ (x / z)) ≤ w 2 * w x := by
  have h := ha.mul (x / z) z
  rw [div_mul_cancel₀ x hz, ← map_mul, div_mul_cancel₀ x hz, Nat.cast_ofNat] at h
  exact h

theorem combinatorics_graph_le_lem_704 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ha : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {x y z : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (x / z) (y / z) - combinatoricsGraphDef_584 D δ x y z) ≤
      max (w (artinGaloisDef_26 D (x / z))) (w (artinGaloisDef_26 D (y / z))) := by
  set ex := δ x - x / z * δ z - z * δ (x / z) with hex
  set mvpolyPolyMvpolyDef_202 := δ y - y / z * δ z - z * δ (y / z) with h_step_hyp_43492
  have key : combinatoricsGraphDef_306 D δ (x / z) (y / z) - combinatoricsGraphDef_584 D δ x y z =
      (mvpolyPolyMvpolyDef_202 / y * artinGaloisDef_26 D (x / z) - ex / x * artinGaloisDef_26 D (y / z)) / 2 := by
    rw [combinatorics_graph_eq_lem_4656 D hx hz, combinatorics_graph_eq_lem_4656 D hy hz, hex, h_step_hyp_43492]
    unfold combinatoricsGraphDef_306 symbol combinatoricsGraphDef_584 combinatoricsGraphDef_166 artinGaloisDef_26
    rw [Derivation.leibniz_div, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
    ring
  have core_arithmetic_exists_lem_718 : w 2 ≠ 0 := by simpa using h2
  have artin_galois_eq_lem_2998 : w (ex / x) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 (by simpa using hx))]; exact combinatorics_graph_le_lem_2356 ha hz
  have h_eq_hyp_7280 : w (mvpolyPolyMvpolyDef_202 / y) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 (by simpa using hy))]; exact combinatorics_graph_le_lem_2356 ha hz
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 core_arithmetic_exists_lem_718)]
  refine (Valuation.map_sub _ _ _).trans ?_
  rw [map_mul, map_mul]
  refine max_le ?_ ?_
  · calc w (mvpolyPolyMvpolyDef_202 / y) * w (artinGaloisDef_26 D (x / z)) ≤ w 2 * w (artinGaloisDef_26 D (x / z)) := combinatorics_graph_ne_zero_lem_396 h_eq_hyp_7280
      _ ≤ max (w (artinGaloisDef_26 D (x / z))) (w (artinGaloisDef_26 D (y / z))) * w 2 := by
        rw [mul_comm]; exact combinatorics_graph_ne_zero_lem_396 (le_max_left _ _)
  · calc w (ex / x) * w (artinGaloisDef_26 D (y / z)) ≤ w 2 * w (artinGaloisDef_26 D (y / z)) := combinatorics_graph_ne_zero_lem_396 artin_galois_eq_lem_2998
      _ ≤ max (w (artinGaloisDef_26 D (x / z))) (w (artinGaloisDef_26 D (y / z))) * w 2 := by
        rw [mul_comm]; exact combinatorics_graph_ne_zero_lem_396 (le_max_right _ _)

theorem combinatorics_graph_eq_zero_lem_466 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : ConvexMeasureNs14 2 w δ) : δ 0 = 0 := by
  have h := ha.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub] at h
  simpa using h

theorem combinatorics_graph_le_lem_332 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : ConvexMeasureNs14 2 w δ) (a0 a1 a2 a3 : F) (hs : a0 + a1 + a2 + a3 = 0) (N : Γ)
    (h0 : w a0 ≤ N) (h1 : w a1 ≤ N) (h2 : w a2 ≤ N) (h3 : w a3 ≤ N) :
    w (δ a0 + δ a1 + δ a2 + δ a3) ≤ w 2 * N := by
  have e1 := ha.add a0 a1
  have e2 := ha.add (a0 + a1) a2
  have matrix_linear_eq_lem_9940 := ha.add (a0 + a1 + a2) a3
  rw [hs, combinatorics_graph_eq_zero_lem_466 ha] at matrix_linear_eq_lem_9940
  have s1 : w (a0 + a1) ≤ N := Valuation.map_add_le _ h0 h1
  have s2 : w (a0 + a1 + a2) ≤ N := Valuation.map_add_le _ s1 h2
  have mvpoly_poly_eq_lem_1986 : w (δ (a0 + a1) - δ a0 - δ a1) ≤ w 2 * N := e1.trans (combinatorics_graph_le_lem_190 (max_le h0 h1))
  have polynomial_rings_eq_lem_4406 : w (δ (a0 + a1 + a2) - δ (a0 + a1) - δ a2) ≤ w 2 * N :=
    e2.trans (combinatorics_graph_le_lem_190 (max_le s1 h2))
  have polynomial_rings_eq_lem_3516 : w (0 - δ (a0 + a1 + a2) - δ a3) ≤ w 2 * N := matrix_linear_eq_lem_9940.trans (combinatorics_graph_le_lem_190 (max_le s2 h3))
  have : δ a0 + δ a1 + δ a2 + δ a3 = -((0 - δ (a0 + a1 + a2) - δ a3) +
      (δ (a0 + a1 + a2) - δ (a0 + a1) - δ a2) + (δ (a0 + a1) - δ a0 - δ a1)) := by ring
  rw [this, Valuation.map_neg]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ polynomial_rings_eq_lem_3516 polynomial_rings_eq_lem_4406) mvpoly_poly_eq_lem_1986

def combinatoricsGraphDef_660 {F : Type} [Field F] (e o : Fin 4 → F) (p q r : Fin 4) : F :=
  ((e p * o q - e q * o p) + (e q * o r - e r * o q) + (e r * o p - e p * o r)) / 2

theorem combinatorics_graph_eq_lem_1770 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (p q r : Fin 4) :
    combinatoricsGraphDef_584 D δ (a p) (a q) (a r) =
      combinatoricsGraphDef_660 (fun i => δ (a i) / a i) (fun i => D (a i) / a i) p q r := rfl

theorem combinatorics_graph_prop_lem_1316 {F : Type} [Field F] (a e o : Fin 4 → F)
    (hS : a 0 + a 1 + a 2 + a 3 = 0) (hO : a 0 * o 0 + a 1 * o 1 + a 2 * o 2 + a 3 * o 3 = 0) :
    let s := a 0 * e 0 + a 1 * e 1 + a 2 * e 2 + a 3 * e 3
    let T := combinatoricsGraphDef_660 e o
    a 0 * T 0 2 3 + a 1 * T 1 2 3 = s * (o 2 - o 3) / 2 ∧
    a 0 * T 1 0 3 + a 2 * T 1 2 3 = s * (o 3 - o 1) / 2 ∧
    a 2 * T 0 2 3 - a 1 * T 1 0 3 = s * (o 3 - o 0) / 2 ∧
    a 3 * T 0 2 3 - a 1 * T 1 2 0 = s * (o 0 - o 2) / 2 ∧
    a 3 * T 1 0 3 - a 2 * T 1 2 0 = s * (o 1 - o 0) / 2 := by
  intro s T
  simp only [s, T, combinatoricsGraphDef_660]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (e 2 * o 3 - e 3 * o 2) / 2 * hS - (e 2 - e 3) / 2 * hO
  · linear_combination (e 3 * o 1 - e 1 * o 3) / 2 * hS - (e 3 - e 1) / 2 * hO
  · linear_combination (e 3 * o 0 - e 0 * o 3) / 2 * hS - (e 3 - e 0) / 2 * hO
  · linear_combination (e 0 * o 2 - e 2 * o 0) / 2 * hS - (e 0 - e 2) / 2 * hO
  · linear_combination (e 1 * o 0 - e 0 * o 1) / 2 * hS - (e 1 - e 0) / 2 * hO

theorem combinatorics_graph_le_lem_2482 {F : Type} [Field F] {w : Valuation F Γ} (h2 : (2 : F) ≠ 0)
    {am b WittSubspaceNs580 WittSubspaceNs282 s c : F} {N Ω : Γ} (hN : N ≠ 0) (hm : w am = N) (hb : w b ≤ N)
    (hs : w s ≤ w 2 * N) (hc : w c ≤ Ω) (h : am * WittSubspaceNs580 = b * WittSubspaceNs282 + s * c / 2) :
    w WittSubspaceNs580 ≤ max (w WittSubspaceNs282) Ω := by
  have core_arithmetic_exists_lem_718 : w 2 ≠ 0 := by simpa using h2
  have e1 : w (s * c / 2) ≤ N * Ω := by
    rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.2 core_arithmetic_exists_lem_718)]
    calc w s * w c ≤ (w 2 * N) * Ω := by gcongr
      _ = N * Ω * w 2 := by rw [mul_assoc, mul_comm]
  have e2 : N * w WittSubspaceNs580 ≤ N * max (w WittSubspaceNs282) Ω := by
    rw [← hm, ← map_mul, h, hm]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact (combinatorics_graph_ne_zero_lem_396 hb).trans (combinatorics_graph_le_lem_190 (le_max_left _ _))
    · exact e1.trans (combinatorics_graph_le_lem_190 (le_max_right _ _))
  calc w WittSubspaceNs580 = N⁻¹ * (N * w WittSubspaceNs580) := by rw [inv_mul_cancel_left₀ hN]
    _ ≤ N⁻¹ * (N * max (w WittSubspaceNs282) Ω) := combinatorics_graph_le_lem_190 e2
    _ = max (w WittSubspaceNs282) Ω := by rw [inv_mul_cancel_left₀ hN]

theorem combinatorics_graph_le_lem_1646 {P N E Ω x y : Γ} (h_step_hyp_61992 : P * Ω ^ 7 / N ≤ E) (h : x ≤ max y Ω) :
    P * x ^ 7 / N ≤ max (P * y ^ 7 / N) E := by
  have hm : Monotone fun t : Γ => P * t ^ 7 / N := by
    intro a b hab
    simp only
    gcongr <;> simp
  calc P * x ^ 7 / N ≤ P * (max y Ω) ^ 7 / N := hm h
    _ = max (P * y ^ 7 / N) (P * Ω ^ 7 / N) := hm.map_max
    _ ≤ max (P * y ^ 7 / N) E := max_le_max le_rfl h_step_hyp_61992

theorem combinatorics_graph_eq_lem_3642 {P N E Ω mvpolyPolyDef_1070 : Γ} (j : Fin 4 → Γ) (h_step_hyp_61992 : P * Ω ^ 7 / N ≤ E)
    (h1 : ∀ k, j k ≤ max mvpolyPolyDef_1070 Ω) (h2 : ∃ m, mvpolyPolyDef_1070 ≤ max (j m) Ω) :
    max E (P * mvpolyPolyDef_1070 ^ 7 / N) = max E (Finset.univ.sup fun k => P * j k ^ 7 / N) := by
  obtain ⟨m, hm⟩ := h2
  apply le_antisymm
  · refine max_le (le_max_left _ _) ?_
    refine (combinatorics_graph_le_lem_1646 h_step_hyp_61992 hm).trans (max_le ?_ (le_max_left _ _))
    exact le_max_of_le_right (Finset.le_sup (f := fun k => P * j k ^ 7 / N) (Finset.mem_univ m))
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    refine (combinatorics_graph_le_lem_1646 h_step_hyp_61992 (h1 k)).trans (max_le (le_max_right _ _) (le_max_left _ _))

theorem combinatorics_graph_le_lem_2050 {a b c Ω : Γ} (h1 : a ≤ max b Ω) (h2 : b ≤ max c Ω) : a ≤ max c Ω :=
  h1.trans (max_le h2 (le_max_right _ _))

theorem combinatorics_graph_eq_lem_3508 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem prod_eq_lem_444 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    det_deriv_eq_lem_6 D w δ (u ∘ σ) = w (∏ i, u i) * w (combinatoricsGraphDef_306 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) ^ 7 /
      norm_le_lem w u ^ 4 := by
  unfold det_deriv_eq_lem_6
  rw [combinatorics_graph_eq_lem_3508, map_mul, map_pow]
  simp only [Function.comp, Equiv.prod_comp σ u]

theorem combinatorics_graph_ne_zero_lem_180 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) : norm_le_lem w u ≠ 0 := by
  have h : w (u 0) ≤ norm_le_lem w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  intro h0; rw [h0] at h
  exact (by simpa using coeff_ne_zero_of_val_lem 0 : w (u 0) ≠ 0) (le_antisymm h (by simp))

theorem combinatorics_graph_le_lem_2130 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ norm_le_lem w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem prod_le_lem_212 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) :
    w (∏ i, u i) * (Finset.univ.sup fun c : Fin 4 × Fin 4 => w (artinGaloisDef_26 D (u c.1 / u c.2))) ^ 7 /
      norm_le_lem w u ^ 4 ≤ tensor_liouville_eq_lem D w u := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c : Fin 4 × Fin 4 => w (artinGaloisDef_26 D (u c.1 / u c.2))
  rw [hc]
  obtain ⟨x, y⟩ := c
  simp only
  by_cases hxy : x = y
  · subst hxy
    simp [artinGaloisDef_26, div_self (coeff_ne_zero_of_val_lem x)]
  have hN := combinatorics_graph_ne_zero_lem_180 w u coeff_ne_zero_of_val_lem
  have hpp : pp D w u x y ≤ tensor_liouville_eq_lem D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (x, y))
  refine le_trans ?_ hpp
  unfold pp
  have mvpoly_poly_tot_deg_le_lem_206 : w (∏ i, u i) ≤ w (u x) * w (u y) * norm_le_lem w u ^ 2 := by
    rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ x),
      ← Finset.mul_prod_erase (Finset.univ.erase x) u
        (Finset.mem_erase.2 ⟨Ne.symm hxy, Finset.mem_univ y⟩),
      map_mul, map_mul, ← mul_assoc]
    refine combinatorics_graph_le_lem_190 ?_
    rw [map_prod]
    have hc : ((Finset.univ.erase x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hxy, Finset.mem_univ y⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => combinatorics_graph_le_lem_2130 w u i
  have hN2 : norm_le_lem w u ^ 2 ≠ 0 := pow_ne_zero _ hN
  rw [map_mul, map_mul, map_pow,
    div_le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hN)) (zero_lt_iff.2 hN2)]
  calc w (∏ i, u i) * w (artinGaloisDef_26 D (u x / u y)) ^ 7 * norm_le_lem w u ^ 2
      ≤ w (u x) * w (u y) * norm_le_lem w u ^ 2 * w (artinGaloisDef_26 D (u x / u y)) ^ 7 * norm_le_lem w u ^ 2 := by
        gcongr
    _ = w (u x) * w (u y) * w (artinGaloisDef_26 D (u x / u y)) ^ 7 * norm_le_lem w u ^ 4 := by
        rw [show norm_le_lem w u ^ 4 = norm_le_lem w u ^ 2 * norm_le_lem w u ^ 2 by rw [← pow_add]]
        ac_rfl

theorem combinatorics_graph_eq_lem_2580 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ha : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) (u : Fin 4 → F)
    (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (i : Fin 3) (hm : w (coreArithmeticDef_2112 i u 2) = norm_le_lem w u) :
    max (tensor_liouville_eq_lem D w u) (det_deriv_eq_lem_6 D w δ (core_arithmetic_prop_lem_170 (coreArithmeticDef_2112 i u))) =
      max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) := by
  have coeff_ne_zero_of_val_lem := hu.ne
  have hN := combinatorics_graph_ne_zero_lem_180 w u coeff_ne_zero_of_val_lem
  set Ω := Finset.univ.sup fun c : Fin 4 × Fin 4 => w (artinGaloisDef_26 D (u c.1 / u c.2)) with h_step_hyp_61992
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := prod_le_lem_212 D w u coeff_ne_zero_of_val_lem
  rw [← h_step_hyp_61992] at polynomial_rings_eq_of_mvpoly_poly_lem_560
  have hS : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hDs : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  set e : Fin 4 → F := fun i => δ (u i) / u i with he
  set o : Fin 4 → F := fun i => D (u i) / u i with ho
  have hO : u 0 * o 0 + u 1 * o 1 + u 2 * o 2 + u 3 * o 3 = 0 := by
    simp only [ho, mul_div_cancel₀ _ (coeff_ne_zero_of_val_lem _)]; exact hDs
  have hs : w (u 0 * e 0 + u 1 * e 1 + u 2 * e 2 + u 3 * e 3) ≤ w 2 * norm_le_lem w u := by
    simp only [he, mul_div_cancel₀ _ (coeff_ne_zero_of_val_lem _)]
    exact combinatorics_graph_le_lem_332 ha _ _ _ _ hS _ (combinatorics_graph_le_lem_2130 w u 0) (combinatorics_graph_le_lem_2130 w u 1)
      (combinatorics_graph_le_lem_2130 w u 2) (combinatorics_graph_le_lem_2130 w u 3)
  have hc := combinatorics_graph_prop_lem_1316 u e o hS hO
  simp only at hc
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290⟩ := hc
  have h_step_hyp_56362 : ∀ p q, w (o p - o q) ≤ Ω := fun p q => by
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (artinGaloisDef_26 D (u c.1 / u c.2)))
      (Finset.mem_univ (p, q))
    rw [combinatorics_graph_eq_lem_4656 D (coeff_ne_zero_of_val_lem p) (coeff_ne_zero_of_val_lem q)] at this
    exact this
  have key : ∀ p q r, w (combinatoricsGraphDef_306 D δ (u p / u r) (u q / u r)) ≤ max (w (combinatoricsGraphDef_660 e o p q r)) Ω ∧
      w (combinatoricsGraphDef_660 e o p q r) ≤ max (w (combinatoricsGraphDef_306 D δ (u p / u r) (u q / u r))) Ω := by
    intro p q r
    have hb : w (combinatoricsGraphDef_306 D δ (u p / u r) (u q / u r) - combinatoricsGraphDef_660 e o p q r) ≤ Ω :=
      (combinatorics_graph_le_lem_704 D ha h2 (coeff_ne_zero_of_val_lem p) (coeff_ne_zero_of_val_lem q) (coeff_ne_zero_of_val_lem r)).trans (max_le
        (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (artinGaloisDef_26 D (u c.1 / u c.2)))
          (Finset.mem_univ (p, r)))
        (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (artinGaloisDef_26 D (u c.1 / u c.2)))
          (Finset.mem_univ (q, r))))
    constructor
    · calc w (combinatoricsGraphDef_306 D δ (u p / u r) (u q / u r))
          = w (combinatoricsGraphDef_660 e o p q r +
              (combinatoricsGraphDef_306 D δ (u p / u r) (u q / u r) - combinatoricsGraphDef_660 e o p q r)) := by
            rw [add_sub_cancel]
        _ ≤ _ := (Valuation.map_add _ _ _).trans (max_le_max le_rfl hb)
    · calc w (combinatoricsGraphDef_660 e o p q r)
          = w (combinatoricsGraphDef_306 D δ (u p / u r) (u q / u r) -
              (combinatoricsGraphDef_306 D δ (u p / u r) (u q / u r) - combinatoricsGraphDef_660 e o p q r)) := by
            rw [sub_sub_cancel]
        _ ≤ _ := (Valuation.map_sub _ _ _).trans (max_le_max le_rfl hb)
  have hl : ∀ k, w (u k) ≤ norm_le_lem w u := combinatorics_graph_le_lem_2130 w u
  have hln : ∀ k, w (-u k) ≤ norm_le_lem w u := fun k => by rw [Valuation.map_neg]; exact hl k
  set j : Fin 4 → Γ := fun k => w (combinatoricsGraphDef_306 D δ (u ((Equiv.swap 0 k) 1) / u ((Equiv.swap 0 k) 3))
    (u ((Equiv.swap 0 k) 2) / u ((Equiv.swap 0 k) 3))) with hj
  have hsup : (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) =
      Finset.univ.sup fun k => w (∏ i, u i) * j k ^ 7 / norm_le_lem w u ^ 4 := by
    congr 1; funext k; rw [prod_eq_lem_444]
  rw [hsup]
  have ideal_zmod_eventually_lem : j 0 = w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)) := by simp [hj]
  have mvpolyPolyDef_950 : j 1 = w (combinatoricsGraphDef_306 D δ (u 0 / u 3) (u 2 / u 3)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have core_arithmetic_eq_lem_9840 : j 2 = w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have prop_fld_68 : j 3 = w (combinatoricsGraphDef_306 D δ (u 1 / u 0) (u 2 / u 0)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have norm_le_lem_1102 : combinatoricsGraphDef_660 e o 3 0 1 = -combinatoricsGraphDef_660 e o 1 0 3 := by
    unfold combinatoricsGraphDef_660; ring
  have artin_galois_mem_lem_968 : combinatoricsGraphDef_660 e o 3 0 2 = combinatoricsGraphDef_660 e o 0 2 3 := by
    unfold combinatoricsGraphDef_660; ring
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · have hm' : w (u 2) = norm_le_lem w u := by simpa [coreArithmeticDef_2112] using hm
    have hA : core_arithmetic_prop_lem_170 (coreArithmeticDef_2112 0 u) =
        u ∘ ⇑((Equiv.swap (0 : Fin 4) 2     * Equiv.swap (1 : Fin 4) 3 : Perm (Fin 4))) := by
      funext x; fin_cases x <;> simp [core_arithmetic_prop_lem_170, coreArithmeticDef_2112, Equiv.swap_apply_of_ne_of_ne]
    have h_mem_hyp_3576 : det_deriv_eq_lem_6 D w δ (core_arithmetic_prop_lem_170 (coreArithmeticDef_2112 0 u)) =
        w (∏ i, u i) * w (combinatoricsGraphDef_306 D δ (u 3 / u 1) (u 0 / u 1)) ^ 7 / norm_le_lem w u ^ 4 := by
      rw [hA, prod_eq_lem_444]; rfl
    rw [h_mem_hyp_3576]
    have t0 := combinatorics_graph_le_lem_2482 (WittSubspaceNs580 := combinatoricsGraphDef_660  e o 1 2 3) (WittSubspaceNs282 := combinatoricsGraphDef_660 e o 1 0 3)
      h2 hN hm' (hln 0) hs (h_step_hyp_56362 3 1) (by linear_combination c2)
    have t1 := combinatorics_graph_le_lem_2482 (WittSubspaceNs580 := combinatoricsGraphDef_660  e o 0 2 3) (WittSubspaceNs282 := combinatoricsGraphDef_660 e o 1 0 3)
      h2 hN hm' (hl 1) hs (h_step_hyp_56362 3 0) (by linear_combination matrix_linear_eq_lem_12938)
    have matrix_linear_le_lem_2088 := combinatorics_graph_le_lem_2482 (WittSubspaceNs580 := combinatoricsGraphDef_660 e o 1 2 0) (WittSubspaceNs282 := combinatoricsGraphDef_660 e o 1 0 3)
      h2 hN hm' (hl 3) hs (h_step_hyp_56362 0 1) (by linear_combination -combinatoricsGraphDef_290)
    have polynomial_rings_eq_lem_3802 := key 3 0 1
    rw [norm_le_lem_1102, Valuation.map_neg] at polynomial_rings_eq_lem_3802
    have h1 : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (combinatoricsGraphDef_306 D δ (u 3 / u 1) (u 0 / u 1))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [ideal_zmod_eventually_lem]; exact combinatorics_graph_le_lem_2050 (combinatorics_graph_le_lem_2050 (key 1 2 3).1 t0) polynomial_rings_eq_lem_3802.2
      · rw [mvpolyPolyDef_950]; exact combinatorics_graph_le_lem_2050 (combinatorics_graph_le_lem_2050 (key 0 2 3).1 t1) polynomial_rings_eq_lem_3802.2
      · rw [core_arithmetic_eq_lem_9840]; exact combinatorics_graph_le_lem_2050 (key 1 0 3).1 polynomial_rings_eq_lem_3802.2
      · rw [prop_fld_68]; exact combinatorics_graph_le_lem_2050 (combinatorics_graph_le_lem_2050 (key 1 2 0).1 matrix_linear_le_lem_2088) polynomial_rings_eq_lem_3802.2
    refine combinatorics_graph_eq_lem_3642 j polynomial_rings_eq_of_mvpoly_poly_lem_560 (fun k => h1 k (by fin_cases k <;> simp)) ⟨2, ?_⟩
    · rw [core_arithmetic_eq_lem_9840]; exact combinatorics_graph_le_lem_2050 polynomial_rings_eq_lem_3802.1 (key 1 0 3).2
  · have hm' : w (u 1) = norm_le_lem w u := by simpa [coreArithmeticDef_2112] using hm
    have hA : core_arithmetic_prop_lem_170 (coreArithmeticDef_2112 1 u) = u ∘ ⇑((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 3 *
        Equiv.swap (3 : Fin 4) 2 : Perm     (Fin 4))) := by
      funext x; fin_cases x <;> simp [core_arithmetic_prop_lem_170, coreArithmeticDef_2112, Equiv.swap_apply_of_ne_of_ne]
    have h_mem_hyp_3576 : det_deriv_eq_lem_6 D w δ (core_arithmetic_prop_lem_170 (coreArithmeticDef_2112 1 u)) =
        w (∏ i, u i) * w (combinatoricsGraphDef_306 D δ (u 3 / u 2) (u 0 / u 2)) ^ 7 / norm_le_lem w u ^ 4 := by
      rw [hA, prod_eq_lem_444]; rfl
    rw [h_mem_hyp_3576]
    have t0 := combinatorics_graph_le_lem_2482 (WittSubspaceNs580 := combinatoricsGraphDef_660  e o 1 2 3) (WittSubspaceNs282 := combinatoricsGraphDef_660 e o 0 2 3)
      h2 hN hm' (hln 0) hs (h_step_hyp_56362 2 3) (by linear_combination c1)
    have t2 := combinatorics_graph_le_lem_2482 (WittSubspaceNs580 := combinatoricsGraphDef_660  e o 1 0 3) (WittSubspaceNs282 := combinatoricsGraphDef_660 e o 0 2 3)
      h2 hN hm' (hl 2) hs (h_step_hyp_56362 0 3) (by linear_combination -matrix_linear_eq_lem_12938)
    have matrix_linear_le_lem_2088 := combinatorics_graph_le_lem_2482 (WittSubspaceNs580 := combinatoricsGraphDef_660 e o 1 2 0) (WittSubspaceNs282 := combinatoricsGraphDef_660 e o 0 2 3)
      h2 hN hm' (hl 3) hs (h_step_hyp_56362 2 0) (by linear_combination -combinatoricsGraphDef_634)
    have polynomial_rings_eq_lem_3802 := key 3 0 2
    rw [artin_galois_mem_lem_968] at polynomial_rings_eq_lem_3802
    have h1 : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (combinatoricsGraphDef_306 D δ (u 3 / u 2) (u 0 / u 2))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [ideal_zmod_eventually_lem]; exact combinatorics_graph_le_lem_2050 (combinatorics_graph_le_lem_2050 (key 1 2 3).1 t0) polynomial_rings_eq_lem_3802.2
      · rw [mvpolyPolyDef_950]; exact combinatorics_graph_le_lem_2050 (key 0 2 3).1 polynomial_rings_eq_lem_3802.2
      · rw [core_arithmetic_eq_lem_9840]; exact combinatorics_graph_le_lem_2050 (combinatorics_graph_le_lem_2050 (key 1 0 3).1 t2) polynomial_rings_eq_lem_3802.2
      · rw [prop_fld_68]; exact combinatorics_graph_le_lem_2050 (combinatorics_graph_le_lem_2050 (key 1 2 0).1 matrix_linear_le_lem_2088) polynomial_rings_eq_lem_3802.2
    refine combinatorics_graph_eq_lem_3642 j polynomial_rings_eq_of_mvpoly_poly_lem_560 (fun k => h1 k (by fin_cases k <;> simp)) ⟨1, ?_⟩
    rw [mvpolyPolyDef_950]; exact combinatorics_graph_le_lem_2050 polynomial_rings_eq_lem_3802.1 (key 0 2 3).2
  · have hm' : w (u 2) = norm_le_lem w u := by simpa [coreArithmeticDef_2112, Equiv.swap_apply_of_ne_of_ne] using hm
    have hA : core_arithmetic_prop_lem_170 (coreArithmeticDef_2112 2 u) = u ∘ ⇑(Equiv.swap (0 : Fin 4) 2) := by
      funext x; fin_cases x <;> simp [core_arithmetic_prop_lem_170, coreArithmeticDef_2112, Equiv.swap_apply_of_ne_of_ne]
    have h_mem_hyp_3576 : det_deriv_eq_lem_6 D w δ (core_arithmetic_prop_lem_170 (coreArithmeticDef_2112 2 u)) =
        w (∏ i, u i) * w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3)) ^ 7 / norm_le_lem w u ^ 4 := by
      rw [hA, prod_eq_lem_444]; rfl
    rw [h_mem_hyp_3576]
    have t0 := combinatorics_graph_le_lem_2482 (WittSubspaceNs580 := combinatoricsGraphDef_660  e o 1 2 3) (WittSubspaceNs282 := combinatoricsGraphDef_660 e o 1 0 3)
      h2 hN hm' (hln 0) hs (h_step_hyp_56362 3 1) (by linear_combination c2)
    have t1 := combinatorics_graph_le_lem_2482 (WittSubspaceNs580 := combinatoricsGraphDef_660  e o 0 2 3) (WittSubspaceNs282 := combinatoricsGraphDef_660 e o 1 0 3)
      h2 hN hm' (hl 1) hs (h_step_hyp_56362 3 0) (by linear_combination matrix_linear_eq_lem_12938)
    have matrix_linear_le_lem_2088 := combinatorics_graph_le_lem_2482 (WittSubspaceNs580 := combinatoricsGraphDef_660 e o 1 2 0) (WittSubspaceNs282 := combinatoricsGraphDef_660 e o 1 0 3)
      h2 hN hm' (hl 3) hs (h_step_hyp_56362 0 1) (by linear_combination -combinatoricsGraphDef_290)
    have polynomial_rings_eq_lem_3802 := key 1 0 3
    have h1 : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [ideal_zmod_eventually_lem]; exact combinatorics_graph_le_lem_2050 (combinatorics_graph_le_lem_2050 (key 1 2 3).1 t0) polynomial_rings_eq_lem_3802.2
      · rw [mvpolyPolyDef_950]; exact combinatorics_graph_le_lem_2050 (combinatorics_graph_le_lem_2050 (key 0 2 3).1 t1) polynomial_rings_eq_lem_3802.2
      · rw [core_arithmetic_eq_lem_9840]; exact le_max_left _ _
      · rw [prop_fld_68]; exact combinatorics_graph_le_lem_2050 (combinatorics_graph_le_lem_2050 (key 1 2 0).1 matrix_linear_le_lem_2088) polynomial_rings_eq_lem_3802.2
    refine combinatorics_graph_eq_lem_3642 j polynomial_rings_eq_of_mvpoly_poly_lem_560 (fun k => h1 k (by fin_cases k <;> simp)) ⟨2, ?_⟩
    rw [core_arithmetic_eq_lem_9840]; exact le_max_left _ _

theorem combinatorics_graph_eq_lem_2618 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (y * x * artinGaloisDef_26 D (y / x) ^ 7) = w (x * y * artinGaloisDef_26 D (x / y) ^ 7) := by
  rw [combinatorics_graph_eq_lem_4656 D hy hx, combinatorics_graph_eq_lem_4656 D hx hy,
    show artinGaloisDef_26 D y - artinGaloisDef_26 D x = -(artinGaloisDef_26 D x - artinGaloisDef_26 D y) by ring, mul_comm y x, neg_pow,
    show (-1 : F) ^ 7 = -1 by norm_num]
  simp only [neg_one_mul, mul_neg, Valuation.map_neg]

theorem combinatorics_graph_le_lem_956 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x0 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 : F) (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : core_arithmetic_le_lem_5742 ≠ 0) (h3 : core_arithmetic_le_lem_5916 ≠ 0)
    (hs : x0 + x1 + core_arithmetic_le_lem_5742 + core_arithmetic_le_lem_5916 = 0) (hD : D x0 + D x1 + D core_arithmetic_le_lem_5742 + D core_arithmetic_le_lem_5916 = 0) (N : Γ) (hN : N ≠ 0)
    (hb : w (x0 + x1) = N) (l1 : w x1 ≤ N) (sqrtNormIntegralDef : w core_arithmetic_le_lem_5742 ≤ N) (core_arithmetic_le_lem_1308 : w core_arithmetic_le_lem_5916 ≤ N) :
    w (x0 * core_arithmetic_le_lem_5742 * artinGaloisDef_26 D (x0 / core_arithmetic_le_lem_5742) ^ 7) ≤
      max (w (x0 * x1 * artinGaloisDef_26 D (x0 / x1) ^ 7)) (w (core_arithmetic_le_lem_5742 * core_arithmetic_le_lem_5916 * artinGaloisDef_26 D (core_arithmetic_le_lem_5742 / core_arithmetic_le_lem_5916) ^ 7)) := by
  rw [combinatorics_graph_eq_lem_4656 D h0 h2, combinatorics_graph_eq_lem_4656 D h0 h1, combinatorics_graph_eq_lem_4656 D h2 h3]
  have key : (x0 + x1) * (artinGaloisDef_26 D x0 - artinGaloisDef_26 D core_arithmetic_le_lem_5742) =
      x1 * (artinGaloisDef_26 D x0 - artinGaloisDef_26 D x1) + core_arithmetic_le_lem_5916 * (artinGaloisDef_26 D core_arithmetic_le_lem_5742 - artinGaloisDef_26 D core_arithmetic_le_lem_5916) := by
    unfold artinGaloisDef_26
    have matrix_linear_eq_lem_9940 : core_arithmetic_le_lem_5916 = -(x0 + x1 + core_arithmetic_le_lem_5742) := by linear_combination hs
    have coreArithmeticDef_430 : D core_arithmetic_le_lem_5916 = -(D x0 + D x1 + D core_arithmetic_le_lem_5742) := by linear_combination hD
    rw [coreArithmeticDef_430]
    field_simp
    rw [matrix_linear_eq_lem_9940]
    ring
  set A := w x1 * w (artinGaloisDef_26 D x0 - artinGaloisDef_26 D x1)
  set B := w core_arithmetic_le_lem_5916 * w (artinGaloisDef_26 D core_arithmetic_le_lem_5742 - artinGaloisDef_26 D core_arithmetic_le_lem_5916)
  have hk : N * w (artinGaloisDef_26 D x0 - artinGaloisDef_26 D core_arithmetic_le_lem_5742) ≤ max A B := by
    rw [← hb, ← map_mul, key]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [map_mul, map_mul]
  have h_le_hyp_1504 : N ^ 7 * w (artinGaloisDef_26 D x0 - artinGaloisDef_26 D core_arithmetic_le_lem_5742) ^ 7 ≤ max (A ^ 7) (B ^ 7) := by
    rw [← mul_pow, ← (pow_left_mono 7).map_max]
    exact pow_le_pow_left' hk 7
  have hA : w x0 * w core_arithmetic_le_lem_5742 * A ^ 7 ≤ N ^ 7 * (w x0 * w x1 * w (artinGaloisDef_26 D x0 - artinGaloisDef_26 D x1) ^ 7) := by
    have : w core_arithmetic_le_lem_5742 * w x1 ^ 6 ≤ N ^ 7 := by
      calc w core_arithmetic_le_lem_5742 * w x1 ^ 6 ≤ N * N ^ 6 := by gcongr
        _ = N ^ 7 := by rw [← pow_succ']
    calc w x0 * w core_arithmetic_le_lem_5742 * A ^ 7 = (w core_arithmetic_le_lem_5742 * w x1 ^ 6) * (w x0 * w x1 * w (artinGaloisDef_26 D x0 - artinGaloisDef_26 D x1) ^ 7) := by
          simp only [A, mul_pow]; rw [show w x1 ^ 7 = w x1 ^ 6 * w x1 from pow_succ _ _]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := by gcongr
  have hB : w x0 * w core_arithmetic_le_lem_5742 * B ^ 7 ≤ N ^ 7 * (w core_arithmetic_le_lem_5742 * w core_arithmetic_le_lem_5916 * w (artinGaloisDef_26 D core_arithmetic_le_lem_5742 - artinGaloisDef_26 D core_arithmetic_le_lem_5916) ^ 7) := by
    have : w x0 * w core_arithmetic_le_lem_5916 ^ 6 ≤ N ^ 7 := by
      have convexMeasureDef_642 : w x0 ≤ N := by
        have : x0 = (x0 + x1) - x1 := by ring
        rw [this]; exact Valuation.map_sub_le _ hb.le l1
      calc w x0 * w core_arithmetic_le_lem_5916 ^ 6 ≤ N * N ^ 6 := by gcongr
        _ = N ^ 7 := by rw [← pow_succ']
    calc w x0 * w core_arithmetic_le_lem_5742 * B ^ 7 = (w x0 * w core_arithmetic_le_lem_5916 ^ 6) * (w core_arithmetic_le_lem_5742 * w core_arithmetic_le_lem_5916 * w (artinGaloisDef_26 D core_arithmetic_le_lem_5742 - artinGaloisDef_26 D core_arithmetic_le_lem_5916) ^ 7) := by
          simp only [B, mul_pow]; rw [show w core_arithmetic_le_lem_5916 ^ 7 = w core_arithmetic_le_lem_5916 ^ 6 * w core_arithmetic_le_lem_5916 from pow_succ _ _]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := by gcongr
  have val_fld_5110 : N ^ 7 ≠ 0 := pow_ne_zero _ hN
  simp only [map_mul, map_pow]
  have main : N ^ 7 * (w x0 * w core_arithmetic_le_lem_5742 * w (artinGaloisDef_26 D x0 - artinGaloisDef_26 D core_arithmetic_le_lem_5742) ^ 7) ≤
      N ^ 7 * max (w x0 * w x1 * w (artinGaloisDef_26 D x0 - artinGaloisDef_26 D x1) ^ 7)
        (w core_arithmetic_le_lem_5742 * w core_arithmetic_le_lem_5916 * w (artinGaloisDef_26 D core_arithmetic_le_lem_5742 - artinGaloisDef_26 D core_arithmetic_le_lem_5916) ^ 7) := by
    calc N ^ 7 * (w x0 * w core_arithmetic_le_lem_5742 * w (artinGaloisDef_26 D x0 - artinGaloisDef_26 D core_arithmetic_le_lem_5742) ^ 7)
        = w x0 * w core_arithmetic_le_lem_5742 * (N ^ 7 * w (artinGaloisDef_26 D x0 - artinGaloisDef_26 D core_arithmetic_le_lem_5742) ^ 7) := by ac_rfl
      _ ≤ w x0 * w core_arithmetic_le_lem_5742 * max (A ^ 7) (B ^ 7) := combinatorics_graph_le_lem_190 h_le_hyp_1504
      _ = max (w x0 * w core_arithmetic_le_lem_5742 * A ^ 7) (w x0 * w core_arithmetic_le_lem_5742 * B ^ 7) :=
          (show Monotone fun t : Γ => w x0 * w core_arithmetic_le_lem_5742 * t from fun a b h => combinatorics_graph_le_lem_190 h).map_max
      _ ≤ _ := by
        rw [(show Monotone fun t : Γ => N ^ 7 * t from fun a b h => combinatorics_graph_le_lem_190 h).map_max]
        exact max_le_max hA hB
  calc _ = (N ^ 7)⁻¹ * (N ^ 7 * (w x0 * w core_arithmetic_le_lem_5742 * w (artinGaloisDef_26 D x0 - artinGaloisDef_26 D core_arithmetic_le_lem_5742) ^ 7)) := by
        rw [inv_mul_cancel_left₀ val_fld_5110]
    _ ≤ (N ^ 7)⁻¹ * (N ^ 7 * max (w x0 * w x1 * w (artinGaloisDef_26 D x0 - artinGaloisDef_26 D x1) ^ 7)
          (w core_arithmetic_le_lem_5742 * w core_arithmetic_le_lem_5916 * w (artinGaloisDef_26 D core_arithmetic_le_lem_5742 - artinGaloisDef_26 D core_arithmetic_le_lem_5916) ^ 7)) := combinatorics_graph_le_lem_190 main
    _ = _ := by rw [inv_mul_cancel_left₀ val_fld_5110]

theorem combinatorics_graph_lt_lem_236 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D v) (h : polynomial_rings_eq_lem_2 D w v < tensor_liouville_eq_lem D w v) :
    w (v 0 + v 1) < norm_le_lem w v := by
  by_contra hc
  rw [not_lt] at hc
  have coeff_ne_zero_of_val_lem := core_arithmetic_eq_lem_15176.ne
  have hN := combinatorics_graph_ne_zero_lem_180 w v coeff_ne_zero_of_val_lem
  have hb : w (v 0 + v 1) = norm_le_lem w v :=
    le_antisymm (Valuation.map_add_le _ (combinatorics_graph_le_lem_2130 w v 0) (combinatorics_graph_le_lem_2130 w v 1)) hc
  have hS : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := core_arithmetic_eq_lem_15176.eq; rwa [Fin.sum_univ_four] at this
  have hDs : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  have hl := combinatorics_graph_le_lem_2130 w v
  set W : Fin 4 → Fin 4 → Γ := fun i j => w (v i * v j * artinGaloisDef_26 D (v i / v j) ^ 7) with hW
  set M := max (W 0 1) (W 2 3) with hM
  have IsMatrixSumEqPred2 : ∀ i j, W j i = W i j := fun i j => combinatorics_graph_eq_lem_2618 D w (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j)
  have hd : ∀ i, W i i ≤ M := fun i => by
    simp [W, div_self (coeff_ne_zero_of_val_lem i), artinGaloisDef_26]
  have h_eq_hyp_6922 : W 0 1 ≤ M := le_max_left _ _
  have h_sum_mem_hyp_66 : W 2 3 ≤ M := le_max_right _ _
  have h_eq_hyp_528 : W 0 2 ≤ M :=
    combinatorics_graph_le_lem_956 D w _ _ _ _ (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3) hS hDs _ hN hb
    (hl 1) (hl 2) (hl 3)
  have h_eq_hyp_1728 : W 0 3 ≤ M := by
    have := combinatorics_graph_le_lem_956 D w _ _ _ _ (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3) (coeff_ne_zero_of_val_lem 2) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb (hl 1) (hl 3) (hl 2)
    rwa [show w (v 3 * v 2 * artinGaloisDef_26 D (v 3 / v 2) ^ 7) = W 2 3 from IsMatrixSumEqPred2 2 3] at this
  have hb' : w (v 1 + v 0) = norm_le_lem w v := by rw [add_comm]; exact hb
  have h_le_hyp_14082 : W 1 2 ≤ M := by
    have := combinatorics_graph_le_lem_956 D w _ _ _ _ (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb' (hl 0) (hl 2) (hl 3)
    rwa [show w (v 1 * v 0 * artinGaloisDef_26 D (v 1 / v 0) ^ 7) = W 0 1 from IsMatrixSumEqPred2 0 1] at this
  have h_eq_hyp_2200 : W 1 3 ≤ M := by
    have := combinatorics_graph_le_lem_956 D w _ _ _ _ (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 3) (coeff_ne_zero_of_val_lem 2) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb' (hl 0) (hl 3) (hl 2)
    rwa [show w (v 1 * v 0 * artinGaloisDef_26 D (v 1 / v 0) ^ 7) = W 0 1 from IsMatrixSumEqPred2 0 1,
      show w (v 3 * v 2 * artinGaloisDef_26 D (v 3 / v 2) ^ 7) = W 2 3 from IsMatrixSumEqPred2 2 3] at this
  have all : ∀ i j, W i j ≤ M := by
    intro i j
    have abs_sum_ne_zero_lem_16 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    obtain rfl | rfl | rfl | rfl := abs_sum_ne_zero_lem_16 i
    all_goals obtain rfl | rfl | rfl | rfl := abs_sum_ne_zero_lem_16 j
    exacts [hd 0, h_eq_hyp_6922, h_eq_hyp_528, h_eq_hyp_1728, (IsMatrixSumEqPred2 0 1).symm ▸ h_eq_hyp_6922, hd 1, h_le_hyp_14082, h_eq_hyp_2200, (IsMatrixSumEqPred2 0 2) ▸ h_eq_hyp_528,
      (IsMatrixSumEqPred2 1 2) ▸ h_le_hyp_14082, hd 2, h_sum_mem_hyp_66, (IsMatrixSumEqPred2 0 3) ▸ h_eq_hyp_1728, (IsMatrixSumEqPred2 1 3) ▸ h_eq_hyp_2200, (IsMatrixSumEqPred2 2 3).symm ▸ h_sum_mem_hyp_66, hd 3]
  have hep : tensor_liouville_eq_lem D w v ≤ polynomial_rings_eq_lem_2 D w v := by
    unfold tensor_liouville_eq_lem
    refine Finset.sup_le fun c _ => ?_
    unfold polynomial_rings_eq_lem_2 pp
    have hmono : Monotone fun t : Γ => t / norm_le_lem w v ^ 2 := fun a b h => by
      simp only; gcongr <;> simp
    rw [← hmono.map_max]
    exact hmono (all c.1 c.2)
  exact lt_irrefl _ (h.trans_le hep)

theorem combinatorics_graph_le_lem_3152 {N m x a c : Γ} (hN : N ≠ 0) (hmN : m ≤ N) (hx : x ≤ m)
    (hc : N * c ≤ x * a) : N * (N * N * c ^ 7) ≤ m * (x * N * a ^ 7) := by
  have e1 : N * (N * N * c ^ 7) = N ^ 3 * c ^ 7 := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have e2 : (N * c) ^ 7 = N ^ 4 * (N ^ 3 * c ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_add]
  have matrix_linear_eq_lem_9940 : (x * a) ^ 7 = x ^ 6 * (x * a ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
  have matrix_linear_eq_lem_662 : N ^ 5 * m * (x * a ^ 7) = N ^ 4 * (m * (x * N * a ^ 7)) := by
    rw [show N ^ 5 = N ^ 4 * N from pow_succ _ _]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have core_arithmetic_eq_lem_23628 : x ^ 6 ≤ N ^ 5 * m := by
    refine (pow_le_pow_left' hx 6).trans ?_
    rw [pow_succ]
    exact combinatorics_graph_ne_zero_lem_396 (pow_le_pow_left' hmN 5)
  have key : N ^ 4 * (N ^ 3 * c ^ 7) ≤ N ^ 4 * (m * (x * N * a ^ 7)) := by
    rw [← e2, ← matrix_linear_eq_lem_662]
    exact (pow_le_pow_left' hc 7).trans (matrix_linear_eq_lem_9940.le.trans (combinatorics_graph_ne_zero_lem_396 core_arithmetic_eq_lem_23628))
  have val_fld_5996 : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  rw [e1]
  calc N ^ 3 * c ^ 7 = (N ^ 4)⁻¹ * (N ^ 4 * (N ^ 3 * c ^ 7)) := by rw [inv_mul_cancel_left₀ val_fld_5996]
    _ ≤ (N ^ 4)⁻¹ * (N ^ 4 * (m * (x * N * a ^ 7))) := combinatorics_graph_le_lem_190      key
    _ = m * (x * N * a ^ 7) := by rw [inv_mul_cancel_left₀ val_fld_5996]

theorem combinatorics_graph_eq_lem_1118 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D v) (h2 : w (v 2) = norm_le_lem w v)
    (h3 : w (v 3) = norm_le_lem w v) (hep : tensor_liouville_eq_lem D w v ≠ 0) (hz : ¬ polynomial_rings_eq_lem_2 D w v < tensor_liouville_eq_lem D w v) : matrix_linear_eq_of_mvpoly_poly_lem_4 w v = 1 := by
  have coeff_ne_zero_of_val_lem := core_arithmetic_eq_lem_15176.ne
  have hN := combinatorics_graph_ne_zero_lem_180 w v coeff_ne_zero_of_val_lem
  set N := norm_le_lem w v with h_step_hyp_57466
  have hl := combinatorics_graph_le_lem_2130 w v
  have hS : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := core_arithmetic_eq_lem_15176.eq; rwa [Fin.sum_univ_four] at this
  have hDs : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  have matrix_linear_le_lem_662 : max (w (v 0)) (w (v 1)) = N := by
    by_contra hm
    set m := max (w (v 0)) (w (v 1)) with h_step_hyp_22828
    have h_lt_hyp_2150 : m < N := lt_of_le_of_ne (max_le (hl 0) (hl 1)) hm
    have m0 : w (v 0) ≤ m := le_max_left _ _
    have m1 : w (v 1) ≤ m := le_max_right _ _
    set a := w (artinGaloisDef_26 D (v 0) - artinGaloisDef_26 D (v 3))
    set b := w (artinGaloisDef_26 D (v 1) - artinGaloisDef_26 D (v 3))
    set c := w (artinGaloisDef_26 D (v 2) - artinGaloisDef_26 D (v 3))
    have h_not_hyp_110 : w (v 0 * v 1 * artinGaloisDef_26 D (v 0 / v 1) ^ 7) ≤ w (v 0) * w (v 1) * max a b ^ 7 := by
      rw [combinatorics_graph_eq_lem_4656 D (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1), map_mul, map_mul, map_pow,
        show artinGaloisDef_26 D (v 0) - artinGaloisDef_26 D (v 1) = (artinGaloisDef_26 D (v 0) - artinGaloisDef_26 D (v 3)) - (artinGaloisDef_26 D (v 1) - artinGaloisDef_26 D (v 3)) by
          ring]
      gcongr
      exact Valuation.map_sub _ _ _
    have h_step_hyp_62378 : w (v 0 * v 3 * artinGaloisDef_26 D (v 0 / v 3) ^ 7) = w (v 0) * N * a ^ 7 := by
      rw [combinatorics_graph_eq_lem_4656 D (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 3), map_mul, map_mul, map_pow, h3]
    have h_step_hyp_26282 : w (v 1 * v 3 * artinGaloisDef_26 D (v 1 / v 3) ^ 7) = w (v 1) * N * b ^ 7 := by
      rw [combinatorics_graph_eq_lem_4656 D (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3), map_mul, map_mul, map_pow, h3]
    have h_step_hyp_23800 : w (v 2 * v 3 * artinGaloisDef_26 D (v 2 / v 3) ^ 7) = N * N * c ^ 7 := by
      rw [combinatorics_graph_eq_lem_4656 D (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3), map_mul, map_mul, map_pow, h2, h3]
    have schemes_curves_eq_lem_1826 : v 2 * (artinGaloisDef_26 D (v 2) - artinGaloisDef_26 D (v 3)) =
        -(v 0 * (artinGaloisDef_26 D (v 0) - artinGaloisDef_26 D (v 3))) - v 1 * (artinGaloisDef_26 D (v 1) - artinGaloisDef_26 D (v 3)) := by
      unfold artinGaloisDef_26
      have h_step_hyp_36580 : v 3 * (D (v 3) / v 3) = D (v 3) := mul_div_cancel₀ _ (coeff_ne_zero_of_val_lem 3)
      rw [mul_sub, mul_sub, mul_sub, mul_div_cancel₀ _ (coeff_ne_zero_of_val_lem 2), mul_div_cancel₀ _ (coeff_ne_zero_of_val_lem 0),
        mul_div_cancel₀ _ (coeff_ne_zero_of_val_lem 1)]
      linear_combination hDs - (D (v 3) / v 3) * hS + h_step_hyp_36580
    have hc : N * c ≤ max (w (v 0) * a) (w (v 1) * b) := by
      rw [← h2, ← map_mul, schemes_curves_eq_lem_1826]
      refine (Valuation.map_sub _ _ _).trans ?_
      rw [Valuation.map_neg, map_mul, map_mul]
    set X := max (w (v 0 * v 3 * artinGaloisDef_26 D (v 0 / v 3) ^ 7)) (w (v 1 * v 3 * artinGaloisDef_26 D (v 1 / v 3) ^ 7))
    have A : N * w (v 0 * v 1 * artinGaloisDef_26 D (v 0 / v 1) ^ 7) ≤ m * X := by
      refine (combinatorics_graph_le_lem_190 h_not_hyp_110).trans ?_
      rw [(pow_left_mono 7).map_max, (show Monotone fun t : Γ => w (v 0) * w (v 1) * t from
        fun x y h => combinatorics_graph_le_lem_190 h).map_max,
        (show Monotone fun t : Γ => N * t from fun x y h => combinatorics_graph_le_lem_190 h).map_max,
        (show Monotone fun t : Γ => m * t from fun x y h => combinatorics_graph_le_lem_190 h).map_max, h_step_hyp_62378, h_step_hyp_26282]
      refine max_le_max ?_ ?_
      · calc N * (w (v 0) * w (v 1) * a ^ 7) = w (v 1) * (w (v 0) * N * a ^ 7) := by
              simp only [mul_comm, mul_left_comm, mul_assoc]
          _ ≤ m * (w (v 0) * N * a ^ 7) := combinatorics_graph_ne_zero_lem_396 m1
      · calc N * (w (v 0) * w (v 1) * b ^ 7) = w (v 0) * (w (v 1) * N * b ^ 7) := by
              simp only [mul_comm, mul_left_comm, mul_assoc]
          _ ≤ m * (w (v 1) * N * b ^ 7) := combinatorics_graph_ne_zero_lem_396 m0
    have B : N * w (v 2 * v 3 * artinGaloisDef_26 D (v 2 / v 3) ^ 7) ≤ m * X := by
      rw [h_step_hyp_23800]
      rcases le_max_iff.1 hc with h | h
      · refine (combinatorics_graph_le_lem_3152 hN h_lt_hyp_2150.le m0 h).trans (combinatorics_graph_le_lem_190 ?_)
        rw [← h_step_hyp_62378]; exact le_max_left _ _
      · refine (combinatorics_graph_le_lem_3152 hN h_lt_hyp_2150.le m1 h).trans (combinatorics_graph_le_lem_190 ?_)
        rw [← h_step_hyp_26282]; exact le_max_right _ _
    have hX : X ≤ tensor_liouville_eq_lem D w v * N ^ 2 := by
      have h_step_hyp_61866 : pp D w v 0 3 ≤ tensor_liouville_eq_lem D w v :=
        Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (0, 3))
      have h_step_hyp_31906 : pp D w v 1 3 ≤ tensor_liouville_eq_lem D w v :=
        Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (1, 3))
      unfold pp at h_step_hyp_61866 h_step_hyp_31906
      rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hN))] at h_step_hyp_61866 h_step_hyp_31906
      exact max_le h_step_hyp_61866 h_step_hyp_31906
    have hnn : N * (polynomial_rings_eq_lem_2 D w v * N ^ 2) ≤ m * (tensor_liouville_eq_lem D w v * N ^ 2) := by
      unfold polynomial_rings_eq_lem_2 pp
      rw [show max (w (v 0 * v 1 * artinGaloisDef_26 D (v 0 / v 1) ^ 7) / norm_le_lem w v ^ 2)
          (w (v 2 * v 3 * artinGaloisDef_26 D (v 2 / v 3) ^ 7) / norm_le_lem w v ^ 2) * N ^ 2 =
          max (w (v 0 * v 1 * artinGaloisDef_26 D (v 0 / v 1) ^ 7)) (w (v 2 * v 3 * artinGaloisDef_26 D (v 2 / v 3) ^ 7)) by
        rw [(show Monotone fun t : Γ => t * N ^ 2 from fun x y h => combinatorics_graph_ne_zero_lem_396 h).map_max,
          div_mul_cancel₀ _ (pow_ne_zero _ hN), div_mul_cancel₀ _ (pow_ne_zero _ hN)]]
      rw [(show Monotone fun t : Γ => N * t from fun x y h => combinatorics_graph_le_lem_190 h).map_max]
      exact (max_le A B).trans (combinatorics_graph_le_lem_190 hX)
    have hle : tensor_liouville_eq_lem D w v ≤ polynomial_rings_eq_lem_2 D w v := not_lt.1 hz
    have val_fld_1674 : tensor_liouville_eq_lem D w v * N ^ 2 ≠ 0 := mul_ne_zero hep (pow_ne_zero _ hN)
    have : N * (tensor_liouville_eq_lem D w v * N ^ 2) ≤ m * (tensor_liouville_eq_lem D w v * N ^ 2) :=
      (combinatorics_graph_le_lem_190 (combinatorics_graph_ne_zero_lem_396 hle)).trans hnn
    have h_eq_hyp_1912 : N ≤ m := by
      calc N = N * (tensor_liouville_eq_lem D w v * N ^ 2) * (tensor_liouville_eq_lem D w v * N ^ 2)⁻¹ := by rw [mul_inv_cancel_right₀ val_fld_1674]
        _ ≤ m * (tensor_liouville_eq_lem D w v * N ^ 2) * (tensor_liouville_eq_lem D w v * N ^ 2)⁻¹ := combinatorics_graph_ne_zero_lem_396 this
        _ = m := by rw [mul_inv_cancel_right₀ val_fld_1674]
    exact absurd h_lt_hyp_2150 (not_lt.2 h_eq_hyp_1912)
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  rw [matrix_linear_le_lem_662, h2, h3, max_self, min_self, div_self hN]

theorem combinatorics_graph_prop_lem_1508 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_eq_lem_4388 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : tensor_liouville_eq_lem D w (u ∘ σ) = tensor_liouville_eq_lem D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [combinatorics_graph_eq_lem_3508]; rfl
  unfold tensor_liouville_eq_lem
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem combinatorics_graph_eq_lem_4372 {F : Type} (x : Fin 4 → F) :
    core_arithmetic_prop_lem_170 x = x ∘ ⇑((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 : Perm (Fin 4))) := by
  funext j; fin_cases j <;> simp [core_arithmetic_prop_lem_170, Equiv.swap_apply_of_ne_of_ne]

theorem combinatorics_graph_ne_zero_lem_316 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) : tensor_liouville_eq_lem D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
  have coeff_ne_zero_of_val_lem := hu.ne
  have hp : pp D w u i j ≠ 0 := by
    unfold pp
    have hom : artinGaloisDef_26 D (u i / u j) ≠ 0 := by
      unfold artinGaloisDef_26; exact div_ne_zero h (div_ne_zero (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j))
    have : w (u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7) ≠ 0 := by
      simpa using mul_ne_zero (mul_ne_zero (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j)) (pow_ne_zero 7 hom)
    exact div_ne_zero this (pow_ne_zero _ (combinatorics_graph_ne_zero_lem_180 w u coeff_ne_zero_of_val_lem))
  have hle : pp D w u i j ≤ tensor_liouville_eq_lem D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  intro h0; rw [h0] at hle; exact hp (le_antisymm hle (by simp))

theorem combinatorics_graph_exists_lem_132 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ∃ k, w (v k) = norm_le_lem w v := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    fun i => w (v i)
  exact ⟨k, hk.symm⟩

theorem combinatorics_graph_eq_lem_1914 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {N : Γ}
    (hx : w x = N) (hy : w y ≤ N) (hs : w (x + y) < N) : w y = N := by
  by_contra h
  have hlt : w y < w x := hx ▸ lt_of_le_of_ne hy h
  rw [add_comm, Valuation.map_add_eq_of_lt_right w hlt, hx] at hs
  exact lt_irrefl _ hs

theorem combinatorics_graph_eq_zero_lem_172 (a : Γ) : combinatoricsGraphDef_196 (combinatoricsGraphDef_196 a) = combinatoricsGraphDef_196 a := by
  by_cases ha : a = 0
  · simp [ha, combinatorics_graph_ne_zero_lem_468]
  rw [combinatorics_graph_eq_lem_94 ha, combinatorics_graph_eq_lem_94 (combinatorics_graph_ne_zero_lem_428 _), combinatorics_graph_ne_zero_lem_404]

theorem combinatorics_graph_eq_lem_796 (E X B A : Γ) (hBA : B / A ≤ 1) :
    max (max ((E * E) ^ 7) (((B / A) ^ 7 * E ^ 2 / 1 ^ 5) ^ 7))
      (max ((1 * E) ^ 6 * X ^ 8) (X ^ 14)) =
      max E X ^ 14 := by
  have hm : max E X ^ 14 = max (E ^ 14) (X ^ 14) := (pow_left_mono 14).map_max
  have e1 : (E * E) ^ 7 = E ^ 14 := by rw [← pow_two, ← pow_mul]
  have t1 : ((B / A) ^ 7 * E ^ 2 / 1 ^ 5) ^ 7 ≤ E ^ 14 := by
    rw [one_pow, div_one, show E ^ 14 = (E ^ 2) ^ 7 by rw [← pow_mul]]
    refine pow_le_pow_left' ?_ 7
    calc (B / A) ^ 7 * E ^ 2 ≤ 1 * E ^ 2 := combinatorics_graph_ne_zero_lem_396 (pow_le_one' hBA 7)
      _ = E ^ 2 := one_mul _
  have t2 : (1 * E) ^ 6 * X ^ 8 ≤ max E X ^ 14 := by
    rw [one_mul, show max E X ^ 14 = max E X ^ 6 * max E X ^ 8 by rw [← pow_add]]
    exact mul_le_mul' (pow_le_pow_left' (le_max_left _ _) 6) (pow_le_pow_left' (le_max_right _ _) 8)
  rw [e1]
  apply le_antisymm
  · rw [hm] at t2 ⊢
    exact max_le (max_le (le_max_left _ _) (t1.trans (le_max_left _ _)))
      (max_le t2 (le_max_right _ _))
  · rw [hm]
    exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))

theorem combinatorics_graph_prop_lem_868 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (polynomial_rings_eq_lem_1442 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0)
    (hq : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (i : Fin 3) (hi : polynomial_rings_eq_lem_2 D (S.w d) (coreArithmeticDef_2112 i u) < tensor_liouville_eq_lem D (S.w d) u) (h0 : ¬ IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u) (hN : ¬ MatrixLinearExpansionNs D (S.w d) (coreArithmeticDef_2112 i u))
    (hd : S.w d (coreArithmeticDef_2112 i u 0) ≠ norm_le_lem (S.w d) (coreArithmeticDef_2112 i u)) :
    matrixLinearDef_900 (combinatoricsGraphDef_342 D (S.w d) (S.δ d) (coreArithmeticDef_2112 i u)) = matrixLinearDef_900 (PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u) := by
  set v := coreArithmeticDef_2112 i u with h_step_hyp_52626
  have hσ : v = u ∘ ⇑(Equiv.swap (1 : Fin 4) i.succ) := rfl
  have artin_galois_eq_lem_4258 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D v := combinatorics_graph_prop_lem_1508 hu _
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at this
  have h_deriv_hyp_20 := combinatorics_graph_eq_lem_4508 S d
  have hw0 := combinatorics_graph_eq_lem_2116 S
  have h_eq_hyp_8856 : ∀ w : Valuation F Γ, tensor_liouville_eq_lem D w v = tensor_liouville_eq_lem D w u := fun w => by
    rw [hσ, combinatorics_graph_eq_lem_4388]
  have h_step_hyp_3998 : ∀ w : Valuation F Γ, norm_le_lem w v = norm_le_lem w u := fun w => by
    rw [hσ, combinatorics_graph_eq_lem_3508]
  have hE : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ≠ 0 := combinatorics_graph_ne_zero_lem_316 D S.polynomial_rings_lt_lem_158 u hu
  have hjs : prodDef_92 D (S.w d) (S.δ d) v = det_deriv_eq_lem_6 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 v) := by
    unfold prodDef_92; simp only [hN, hd, ite_false]
  have h_step_hyp_21172 : ¬ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 v < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 v := by
    rw [h_eq_hyp_8856]; exact fun h => h0 ⟨i, h⟩
  have h_diff_hyp_86 : polynomial_rings_eq_lem_2 D (S.w d) v < tensor_liouville_eq_lem D (S.w d) v := by rw [h_eq_hyp_8856]; exact hi
  have h_le_hyp_5060 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 v ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 v := by
    rw [← combinatorics_graph_eq_lem_6182 D h_deriv_hyp_20, ← combinatorics_graph_eq_lem_928 D h_deriv_hyp_20]
    exact mono_ne_zero_lem_4 h_diff_hyp_86.le
  have h_step_hyp_62672 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 v = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 v := le_antisymm h_le_hyp_5060 (not_lt.1 h_step_hyp_21172)
  have hb := combinatorics_graph_lt_lem_236 D (S.w d) v artin_galois_eq_lem_4258 h_diff_hyp_86
  have hl := combinatorics_graph_le_lem_2130 (S.w d) v
  have abs_sum_le_lem_246 : S.w d (v 0) < norm_le_lem (S.w d) v := lt_of_le_of_ne (hl 0) hd
  have hv1 : S.w d (v 1) < norm_le_lem (S.w d) v := by
    rw [show v 1 = (v 0 + v 1) - v 0 by ring]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hb abs_sum_le_lem_246)
  have hS : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := artin_galois_eq_lem_4258.eq; rwa [Fin.sum_univ_four] at this
  have h23 : S.w d (v 2 + v 3) < norm_le_lem (S.w d) v := by
    rw [show v 2 + v 3 = -(v 0 + v 1) by linear_combination hS, Valuation.map_neg]; exact hb
  have h_step_hyp_23998 : S.w d (v 2) = norm_le_lem (S.w d) v ∧ S.w d (v 3) = norm_le_lem (S.w d) v := by
    obtain ⟨k, hk⟩ := combinatorics_graph_exists_lem_132 (S.w d) v
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    · exact absurd hk (ne_of_lt abs_sum_le_lem_246)
    · exact absurd hk (ne_of_lt hv1)
    · exact ⟨hk, combinatorics_graph_eq_lem_1914 _ hk (hl 3) h23⟩
    · exact ⟨combinatorics_graph_eq_lem_1914 _ hk (hl 2) (by rwa [add_comm] at h23), hk⟩
  have matrix_linear_eq_lem_4296 : S.polynomial_rings_lt_lem_158 (v 2) = norm_le_lem S.polynomial_rings_lt_lem_158 v := by rw [← h_deriv_hyp_20, h_step_hyp_23998.1, combinatorics_graph_eq_lem_4154 h_deriv_hyp_20]
  have h_log_le_hyp_782 : S.polynomial_rings_lt_lem_158 (v 3) = norm_le_lem S.polynomial_rings_lt_lem_158 v := by rw [← h_deriv_hyp_20, h_step_hyp_23998.2, combinatorics_graph_eq_lem_4154 h_deriv_hyp_20]
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 v = 1 :=
    combinatorics_graph_eq_lem_1118 D S.polynomial_rings_lt_lem_158 v artin_galois_eq_lem_4258 matrix_linear_eq_lem_4296 h_log_le_hyp_782 (by rw [h_eq_hyp_8856]; exact hE) h_step_hyp_21172
  have hBA : S.polynomial_rings_lt_lem_158 (v 0 + v 1) / norm_le_lem S.polynomial_rings_lt_lem_158 v ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.2 (combinatorics_graph_ne_zero_lem_180 _ v artin_galois_eq_lem_4258.ne)), one_mul]
    exact Valuation.map_add_le _ (combinatorics_graph_le_lem_2130 _ v 0) (combinatorics_graph_le_lem_2130 _ v 1)
  have IsConvexMeasureExistsPred82 : combinatoricsGraphDef_196 (combinatoricsGraphDef_342 D (S.w d) (S.δ d) v) =
      max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (combinatoricsGraphDef_196 (det_deriv_eq_lem_6 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 v))) ^ 14 := by
    rw [combinatorics_graph_eq_lem_3518 D h_deriv_hyp_20, hjs, mvpoly_poly_supp_mem_lem_114, h_step_hyp_62672, h_eq_hyp_8856 S.polynomial_rings_lt_lem_158]
    exact combinatorics_graph_eq_lem_796 _ _ _ _ hBA
  have h_step_hyp_34094 : ∀ w : Valuation F Γ, tensor_liouville_eq_lem D w (core_arithmetic_prop_lem_170 v) = tensor_liouville_eq_lem D w u := fun w => by
    rw [combinatorics_graph_eq_lem_4372, combinatorics_graph_eq_lem_4388, h_eq_hyp_8856]
  have hC := artin_galois_prop_lem_2148 K F D S d (core_arithmetic_prop_lem_170 v)
  rw [h_step_hyp_34094, h_step_hyp_34094] at hC
  have h_step_hyp_60084 : max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (combinatoricsGraphDef_196 (det_deriv_eq_lem_6 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 v))) =
      max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 v)) := by
    have l : combinatoricsGraphDef_196 (max (tensor_liouville_eq_lem D (S.w d) u) (det_deriv_eq_lem_6 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 v))) =
        max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (combinatoricsGraphDef_196 (det_deriv_eq_lem_6 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 v))) := by
      rw [combinatorics_graph_eq_lem_2736, combinatorics_graph_eq_lem_928 D h_deriv_hyp_20]
    have r : combinatoricsGraphDef_196 (max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 v))) =
        max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 v)) := by
      rw [combinatorics_graph_eq_lem_2736, combinatorics_graph_eq_lem_928 D hw0, combinatorics_graph_eq_lem_1362 D hw0]
    rw [← l, ← r]
    refine combinatorics_graph_eq_lem_2708 ?_ ?_ hC
    · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (combinatorics_graph_ne_zero_lem_316 D _ u hu)) (le_max_left _ _))
    · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hE) (le_max_left _ _))
  have matrix_linear_eq_zero_lem_508 : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i u 2) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by rw [← h_step_hyp_3998]; exact matrix_linear_eq_lem_4296
  have matrix_eq_zero_lem_168 := combinatorics_graph_eq_lem_2580 D S.matrix_linear_eq_lem_1908 h_ne_zero_hyp_556 u hu i matrix_linear_eq_zero_lem_508
  have h_eq_hyp_1778 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u =
      max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ Equiv.swap 0 k)) ^ 14 := by
    unfold PolynomialRingsNs1248; simp only [h0, dif_neg, not_false_eq_true]
  rw [← combinatorics_graph_eq_zero_lem_304 (combinatoricsGraphDef_342 D (S.w d) (S.δ d) v), IsConvexMeasureExistsPred82, h_step_hyp_60084, h_step_hyp_52626, matrix_eq_zero_lem_168, h_eq_hyp_1778]

theorem combinatorics_graph_prop_lem_428 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_eq_lem_4110 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem combinatorics_graph_eq_lem_5428 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : tensor_liouville_eq_lem D w (u ∘ σ) = tensor_liouville_eq_lem D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [combinatorics_graph_eq_lem_4110]; rfl
  unfold tensor_liouville_eq_lem
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

end CombinatoricsGraphNs758

theorem ArtinGaloisNs338 : IsWittSubspaceEqPred772 := by
  intro hA hS K F _ _ _ _ _ D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d
  obtain ⟨h_step_hyp_43548, h_le_hyp_11598, hnn⟩ := CombinatoricsGraphNs758.artin_galois_le_lem_3494 K F D S d
  have hSd := hS K F D u hu (S.w d) (S.δ d) (q d) h_step_hyp_43548 (S.ap d) (hq d)
  have hS0 := hS K F D u hu S.polynomial_rings_lt_lem_158 S.δ0 q0 h_le_hyp_11598 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442
  by_cases h_diff_hyp : IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u
  · obtain ⟨i, hi⟩ := h_diff_hyp
    have artin_galois_eq_lem_4258 := CombinatoricsGraphNs758.combinatorics_graph_prop_lem_428 hu (Equiv.swap 1 i.succ)
    have h_step_hyp_21172 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i u) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i u) := by
      rw [show coreArithmeticDef_2112 i u = u ∘ Equiv.swap 1 i.succ from rfl, CombinatoricsGraphNs758.combinatorics_graph_eq_lem_5428]; exact hi
    have h_diff_hyp_86 := hnn _ h_step_hyp_21172
    have h_step_hyp_33862 : PolynomialRingsNs1248 D (S.w d) (S.δ d) u = combinatoricsGraphDef_342 D (S.w d) (S.δ d) (coreArithmeticDef_2112 i u) := by
      rw [← hSd.2.1 (Equiv.swap 1 i.succ)]
      exact (hS K F D _ artin_galois_eq_lem_4258 (S.w d) (S.δ d) (q d) h_step_hyp_43548 (S.ap d) (hq d)).2.2 h_diff_hyp_86
    have h_step_hyp_14068 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u = combinatoricsGraphDef_342 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_2112 i u) := by
      rw [← hS0.2.1 (Equiv.swap 1 i.succ)]
      exact (hS K F D _ artin_galois_eq_lem_4258 S.polynomial_rings_lt_lem_158 S.δ0 q0 h_le_hyp_11598 S.matrix_linear_eq_lem_1908 polynomial_rings_eq_lem_1442).2.2 h_step_hyp_21172
    rw [h_step_hyp_33862, h_step_hyp_14068]
    by_cases val_fld_4070 : MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i u)
    · exact CombinatoricsGraphNs758.artin_galois_prop_lem_2448 hA hS K F D _ artin_galois_eq_lem_4258 S q0 q hB polynomial_rings_eq_lem_1442 hq d h_step_hyp_21172 h_diff_hyp_86 val_fld_4070
    by_cases h_tot_deg_le_hyp_6 : MatrixLinearExpansionNs D (S.w d) (coreArithmeticDef_2112 i u)
    · exact CombinatoricsGraphNs758.artin_galois_prop_lem_524 hA hS K F D _ artin_galois_eq_lem_4258 S q0 q hB polynomial_rings_eq_lem_1442 hq d h_step_hyp_21172 h_diff_hyp_86 h_tot_deg_le_hyp_6 val_fld_4070
    by_cases hd : S.w d (coreArithmeticDef_2112 i u 0) = norm_le_lem (S.w d) (coreArithmeticDef_2112 i u)
    · exact CombinatoricsGraphNs758.artin_galois_prop_lem_840 hA hS K F D _ artin_galois_eq_lem_4258 S q0 q hB polynomial_rings_eq_lem_1442 hq d h_step_hyp_21172 h_diff_hyp_86 h_tot_deg_le_hyp_6 hd
    by_cases h0 : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i u 0) = norm_le_lem S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i u)
    · exact CombinatoricsGraphNs758.artin_galois_prop_lem_624 hA hS K F D _ artin_galois_eq_lem_4258 S q0 q hB polynomial_rings_eq_lem_1442 hq d h_step_hyp_21172 h_diff_hyp_86 h_tot_deg_le_hyp_6 h0 hd
    · exact CombinatoricsGraphNs758.artin_galois_prop_lem_194 hA hS K F D _ artin_galois_eq_lem_4258 S q0 q hB polynomial_rings_eq_lem_1442 hq d h_step_hyp_21172 h_diff_hyp_86 h_tot_deg_le_hyp_6 h0
  · by_cases h_diff_on_diff_hyp_30 : IsCombinatoricsGraphExistsPred20 D (S.w d) u
    · obtain ⟨i, hi⟩ := h_diff_on_diff_hyp_30
      have artin_galois_eq_lem_4258 := CombinatoricsGraphNs758.combinatorics_graph_prop_lem_428 hu (Equiv.swap 1 i.succ)
      have h_diff_hyp_86 : polynomial_rings_eq_lem_2 D (S.w d) (coreArithmeticDef_2112 i u) < tensor_liouville_eq_lem D (S.w d) (coreArithmeticDef_2112 i u) := by
        rw [show coreArithmeticDef_2112 i u = u ∘ Equiv.swap 1 i.succ from rfl, CombinatoricsGraphNs758.combinatorics_graph_eq_lem_5428]; exact hi
      have h_step_hyp_33862 : PolynomialRingsNs1248 D (S.w d) (S.δ d) u = combinatoricsGraphDef_342 D (S.w d) (S.δ d) (coreArithmeticDef_2112 i u) := by
        rw [← hSd.2.1 (Equiv.swap 1 i.succ)]
        exact (hS K F D _ artin_galois_eq_lem_4258 (S.w d) (S.δ d) (q d) h_step_hyp_43548 (S.ap d) (hq d)).2.2 h_diff_hyp_86
      rw [h_step_hyp_33862]
      by_cases hN : MatrixLinearExpansionNs D (S.w d) (coreArithmeticDef_2112 i u)
      · exact CombinatoricsGraphNs758.CombinatoricsGraphNs684 hA hS K F D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d i hi h_diff_hyp hN
      by_cases hd : S.w d (coreArithmeticDef_2112 i u 0) = norm_le_lem (S.w d) (coreArithmeticDef_2112 i u)
      · exact CombinatoricsGraphNs758.combinatorics_graph_prop_lem_992 hA hS K F D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d i hi h_diff_hyp hN hd
      · exact CombinatoricsGraphNs758.combinatorics_graph_prop_lem_868 hA hS K F D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d i hi h_diff_hyp hN hd
    · exact CombinatoricsGraphNs758.artin_galois_prop_lem_3096 hA hS K F D u hu S q0 q hB polynomial_rings_eq_lem_1442 hq d h_diff_on_diff_hyp_30

end Arithmetic2.LevelSeven

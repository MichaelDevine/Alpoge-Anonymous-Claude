import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical

namespace CombinatoricsGraphNs986

theorem combinatorics_graph_le_lem_174 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) : w (u i) ≤ norm_le_lem w u := by
  unfold norm_le_lem
  exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem combinatorics_graph_exists_lem_100 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) : ∃ i, w (u i) = norm_le_lem w u := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  exact ⟨i, by unfold norm_le_lem; exact h.symm⟩

theorem combinatorics_graph_eq_lem_4110 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  apply le_antisymm
  · unfold norm_le_lem
    exact Finset.sup_le fun i _ => combinatorics_graph_le_lem_174 w u (σ i)
  · conv_lhs => unfold norm_le_lem
    refine Finset.sup_le fun i _ => ?_
    have := combinatorics_graph_le_lem_174 w (u ∘ σ) (σ.symm i)
    simpa using this

theorem val_exists_of_sum_lem_4 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (k : Fin 4)
    (hk : w (u k) < norm_le_lem w u) :
    ∃ a b, a ≠ b ∧ a ≠ k ∧ b ≠ k ∧ w (u a) = norm_le_lem w u ∧ w (u b) = norm_le_lem w u := by
  obtain ⟨a, ha⟩ := combinatorics_graph_exists_lem_100 w u
  have hak : a ≠ k := by rintro rfl; exact absurd ha (ne_of_lt hk)
  by_contra hno
  have hlt : ∀ b ∈ Finset.univ.erase a, w (u b) < norm_le_lem w u := by
    intro b hb
    refine lt_of_le_of_ne (combinatorics_graph_le_lem_174 w u b) fun hb' => hno ⟨a, b, (Finset.ne_of_mem_erase hb).symm,
      hak, fun h_le_hyp_774 => ?_, ha, hb'⟩
    subst h_le_hyp_774
    exact absurd hb' (ne_of_lt hk)
  have coeff_ne_zero_of_val_lem : norm_le_lem w u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hk)
  have hs := Valuation.map_sum_lt w coeff_ne_zero_of_val_lem hlt
  have heq : u a = -∑ b ∈ Finset.univ.erase a, u b := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
  have h' := ha
  rw [heq, Valuation.map_neg] at h'
  rw [h'] at hs
  exact lt_irrefl _ hs

theorem combinatorics_graph_eq_lem_3704 : ∀ k a b : Fin 4, a ≠ b → a ≠ k → b ≠ k →
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = k ∧ σ 2 = a ∧ σ 3 = b := by
  decide

theorem combinatorics_graph_exists_of_sum_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (k : Fin 4) :
    ∃ (σ : Equiv.Perm (Fin 4)) (E : F), σ 0 = k ∧ IsCombinatoricsGraphLtPred2 D w δ q (u ∘ σ) E := by
  by_cases hN : ∃ σ : Equiv.Perm (Fin 4), σ 0 = k ∧ MatrixLinearExpansionNs D w (u ∘ σ)
  · obtain ⟨σ, hσ, hn⟩ := hN
    exact ⟨σ, _, hσ, Or.inl ⟨hn, rfl⟩⟩
  push Not at hN
  have h_step_hyp_31850 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = k → ∀ i, ¬ MatrixLinearExpansionNs D w (coreArithmeticDef_2112 i (u ∘ σ)) := by
    intro σ hσ i
    have h0 : ((Equiv.swap 1 i.succ).trans σ) 0 = k := by
      simp only [Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hσ]
    exact hN _ h0
  by_cases hk : w (u k) = norm_le_lem w u
  · refine ⟨Equiv.swap 0 k, _, by simp, Or.inr ⟨h_step_hyp_31850 _ (by simp), Or.inl ⟨?_, rfl⟩⟩⟩
    simp [combinatorics_graph_eq_lem_4110, hk]
  · have hlt : w (u k) < norm_le_lem w u := lt_of_le_of_ne (combinatorics_graph_le_lem_174 w u k) hk
    obtain ⟨a, b, hab, hak, h_le_hyp_774, ha, hb⟩ := val_exists_of_sum_lem_4 w u hsum k hlt
    obtain ⟨σ, h0, h2, h3⟩ := combinatorics_graph_eq_lem_3704 k a b hab hak h_le_hyp_774
    refine ⟨σ, _, h0, Or.inr ⟨h_step_hyp_31850 σ h0, Or.inr ⟨?_, ?_, ?_, rfl⟩⟩⟩ <;>
      simp [combinatorics_graph_eq_lem_4110, h0, h2, h3, ha, hb, hlt]

theorem combinatorics_graph_prop_lem_720 (h : WittSubspaceNs1056 → IsMatrixLinearEqPred → Val fun D u w δ q => ∀ E, IsCombinatoricsGraphLtPred2 D w δ q u E →
    nu_2 w u E ≤ PolynomialRingsNs1248 D w δ u ∧ ∀ (σ : Equiv.Perm (Fin 4)) E', σ 0 = 0 → IsCombinatoricsGraphLtPred2 D w δ q (u ∘ σ) E' →
      nu_2 w u (E - E') ≤ w 2 ^ 49 * PolynomialRingsNs1248 D w δ u) : IsWittSubspaceEqPred728 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr
  exact ⟨fun k => combinatorics_graph_exists_of_sum_lem_4 D w δ q u hu.eq k, h hA hS K F D u hu w δ q h2 hap hfr⟩

theorem combinatorics_graph_prop_lem_428 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (σ : Equiv.Perm (Fin 4)) :
    CoreArithmeticOneNs D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_eq_lem_6050 {F : Type} (u : Fin 4 → F) : coreArithmeticDef_2112 0 u = u := by
  unfold coreArithmeticDef_2112
  simp

theorem combinatorics_graph_eq_lem_1282 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold Arithmetic2.LevelSeven.pp
  rw [combinatorics_graph_eq_lem_4110]
  rfl

theorem combinatorics_graph_eq_lem_5428 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    tensor_liouville_eq_lem D w (u ∘ σ) = tensor_liouville_eq_lem D w u := by
  apply le_antisymm
  · unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    refine Finset.sup_le fun c _ => ?_
    rw [combinatorics_graph_eq_lem_1282]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    refine Finset.sup_le fun c _ => ?_
    have e : pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
      rw [combinatorics_graph_eq_lem_1282]
      simp only [Equiv.apply_symm_apply]
    rw [e]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))

theorem combinatorics_graph_prop_lem_1424 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (h : MatrixLinearExpansionNs D w u) : IsCombinatoricsGraphExistsPred20 D w u :=
  ⟨0, by rw [combinatorics_graph_eq_lem_6050]; exact h.1⟩

theorem convex_measure_mem_lem_26 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) : nu_2 w u 0 = 0 := by
  simp [nu_2]

theorem combinatorics_graph_eq_lem_4152 (hS : IsMatrixLinearEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hfr : CombinatoricsGraphStruct30 w δ q) (i : Fin 3)
    (hi : polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i u) < tensor_liouville_eq_lem D w u) : PolynomialRingsNs1248 D w δ u = combinatoricsGraphDef_342 D w δ (coreArithmeticDef_2112 i u) := by
  have core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D (coreArithmeticDef_2112 i u) := combinatorics_graph_prop_lem_428 D u hu (Equiv.swap 1 i.succ)
  obtain ⟨-, h_step_hyp_4030, -⟩ := hS K F D u hu w δ q h2 hap hfr
  obtain ⟨-, -, hz⟩ := hS K F D (coreArithmeticDef_2112 i u) core_arithmetic_eq_lem_15176 w δ q h2 hap hfr
  rw [← h_step_hyp_4030 (Equiv.swap 1 i.succ)]
  exact hz (lt_of_lt_of_eq hi (combinatorics_graph_eq_lem_5428 D w u (Equiv.swap 1 i.succ)).symm)

theorem abs_le_lem_1296 (a b c : Γ) (h : a ≤ c * b) : a / b ≤ c := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · exact (div_le_iff₀ (zero_lt_iff.mpr hb)).mpr h

theorem combinatorics_graph_eq_lem_5034 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := by
  unfold artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_eq_lem_552 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x y : F) :
    combinatoricsGraphDef_306 D δ (-x) (-y) = combinatoricsGraphDef_306 D δ x y + (δ y + δ (-y)) / y / 2 * artinGaloisDef_26 D x -
      (δ x + δ (-x)) / x / 2 * artinGaloisDef_26 D y := by
  unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
  rw [map_neg, map_neg]
  ring

theorem combinatorics_graph_le_lem_2768 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (x : F) : w ((δ x + δ (-x)) / x / 2) ≤ 1 := by
  have h0 : δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have he : w (δ x + δ (-x)) ≤ w 2 * w x := by
    have := hap.add x (-x)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
    have e : (0 : F) - δ x - δ (-x) = -(δ x + δ (-x)) := by ring
    rwa [e, Valuation.map_neg] at this
  rw [map_div₀, map_div₀]
  refine abs_le_lem_1296 _ _ _ (abs_le_lem_1296 _ _ _ ?_)
  rw [one_mul]
  exact he

theorem combinatorics_graph_le_lem_880 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (x y : F) :
    w (combinatoricsGraphDef_306 D δ (-x) (-y)) ≤ size D w δ x y := by
  have matrix_eq_zero_lem_168 : w (combinatoricsGraphDef_306 D δ x y) ≤ size D w δ x y := le_max_left _ _
  have hx : w (artinGaloisDef_26 D x) ≤ size D w δ x y := le_max_of_le_right (le_max_left _ _)
  have hy : w (artinGaloisDef_26 D y) ≤ size D w δ x y := le_max_of_le_right (le_max_right _ _)
  rw [combinatorics_graph_eq_lem_552]
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ matrix_eq_zero_lem_168 ?_) ?_
  · rw [map_mul]
    calc _ ≤ 1 * size D w δ x y := mul_le_mul' (combinatorics_graph_le_lem_2768 w δ hap y) hx
      _ = _ := one_mul _
  · rw [map_mul]
    calc _ ≤ 1 * size D w δ x y := mul_le_mul' (combinatorics_graph_le_lem_2768 w δ hap x) hy
      _ = _ := one_mul _

theorem combinatorics_graph_le_lem_740 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (hfr : CombinatoricsGraphStruct30 w δ q) (u : Fin 4 → F) :
    w (complexAnalyticDef_2 D δ q u) ≤ size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2 := by
  have matrix_eq_zero_lem_168 := combinatorics_graph_le_lem_880 D w δ hap (u 1 / u 3) (u 2 / u 3)
  have hx : w (artinGaloisDef_26 D (u 1 / u 3)) ≤ size D w δ (u 1 / u 3) (u 2 / u 3) :=
    le_max_of_le_right (le_max_left _ _)
  have hy : w (artinGaloisDef_26 D (u 2 / u 3)) ≤ size D w δ (u 1 / u 3) (u 2 / u 3) :=
    le_max_of_le_right (le_max_right _ _)
  have hq : ∀ g, w (q g / g ^ 2) ≤ 1 := fun g => by
    rw [map_div₀, map_pow]
    exact abs_le_lem_1296 _ _ _ (by rw [one_mul]; exact hfr.bound g)
  unfold complexAnalyticDef_2 sum_eq_lem_32
  rw [neg_div, neg_div, combinatorics_graph_eq_lem_5034, combinatorics_graph_eq_lem_5034]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' matrix_eq_zero_lem_168 2
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2 :=
          mul_le_mul' (hq _) (pow_le_pow_left' hy 2)
      _ = _ := one_mul _
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2 :=
          mul_le_mul' (hq _) (pow_le_pow_left' hx 2)
      _ = _ := one_mul _
  · rw [map_mul, sq]
    exact mul_le_mul' hx hy

theorem prod_le_lem_208 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u k * u l * (u i * u j)) (hN : norm_le_lem w u ≠ 0) :
    w (∏ m, u m) * w (artinGaloisDef_26 D (u i / u j)) ^ 7 ≤ tensor_liouville_eq_lem D w u * norm_le_lem w u ^ 4 := by
  have e : pp D w u i j * norm_le_lem w u ^ 2 = w (u i) * w (u j) * w (artinGaloisDef_26 D (u i / u j)) ^ 7 := by
    unfold Arithmetic2.LevelSeven.pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN), map_mul, map_mul, map_pow]
  have hpp : pp D w u i j ≤ tensor_liouville_eq_lem D w u := by
    unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  calc w (∏ m, u m) * w (artinGaloisDef_26 D (u i / u j)) ^ 7
        = (w (u k) * w (u l)) * (w (u i) * w (u j) * w (artinGaloisDef_26 D (u i / u j)) ^ 7) := by
          rw [hP, map_mul, map_mul, map_mul]; ac_rfl
    _ ≤ norm_le_lem w u ^ 2 * (pp D w u i j * norm_le_lem w u ^ 2) := by
          rw [e, sq]
          exact mul_le_mul' (mul_le_mul' (combinatorics_graph_le_lem_174 w u k) (combinatorics_graph_le_lem_174 w u l)) le_rfl
    _ ≤ norm_le_lem w u ^ 2 * (tensor_liouville_eq_lem D w u * norm_le_lem w u ^ 2) := mul_le_mul' le_rfl (mul_le_mul' hpp le_rfl)
    _ = tensor_liouville_eq_lem D w u * norm_le_lem w u ^ 4 := by
          rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]; ac_rfl

theorem prod_le_lem_206 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hN : norm_le_lem w u ≠ 0) :
    w (∏ m, u m) * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 7 ≤
      max (tensor_liouville_eq_lem D w u) (det_deriv_eq_lem_6 D w δ u) * norm_le_lem w u ^ 4 := by
  have matrix_eq_zero_lem_168 : w (∏ m, u m) * w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 ≤
      max (tensor_liouville_eq_lem D w u) (det_deriv_eq_lem_6 D w δ u) * norm_le_lem w u ^ 4 := by
    have e : det_deriv_eq_lem_6 D w δ u * norm_le_lem w u ^ 4 =
        w (∏ m, u m) * w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
      unfold Arithmetic2.LevelSeven.det_deriv_eq_lem_6
      rw [div_mul_cancel₀ _ (pow_ne_zero 4 hN), map_mul, map_pow]
    rw [← e]
    exact mul_le_mul' (le_max_right _ _) le_rfl
  have hx := (prod_le_lem_208 D w u 1 3 0 2 (by rw [Fin.prod_univ_four]; ring) hN).trans
    (mul_le_mul' (le_max_left (tensor_liouville_eq_lem D w u) (det_deriv_eq_lem_6 D w δ u)) le_rfl)
  have hy := (prod_le_lem_208 D w u 2 3 0 1 (by rw [Fin.prod_univ_four]; ring) hN).trans
    (mul_le_mul' (le_max_left (tensor_liouville_eq_lem D w u) (det_deriv_eq_lem_6 D w δ u)) le_rfl)
  unfold Arithmetic2.LevelSeven.size
  rcases max_choice (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) with h | h <;> rw [h]
  · exact matrix_eq_zero_lem_168
  · rcases max_choice (w (artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3))) with h' | h' <;> rw [h']
    · exact hx
    · exact hy

theorem combinatorics_graph_le_lem_188 : Val fun D u w δ q => w (u 0) = norm_le_lem w u →
    nu_2 w u (complexAnalyticDef_2 D δ q u / u 0) ≤ max (tensor_liouville_eq_lem D w u) (det_deriv_eq_lem_6 D w δ u) ^ 14 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr h0
  have hN : norm_le_lem w u ≠ 0 := h0 ▸ (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hS := prod_le_lem_206 D w δ u hN
  have hH := combinatorics_graph_le_lem_740 D w δ q hap hfr u
  have inner : w ((∏ i, u i) ^ 2 * (complexAnalyticDef_2 D δ q u / u 0) ^ 7 / u 0) ≤
      max (tensor_liouville_eq_lem D w u) (det_deriv_eq_lem_6 D w δ u) ^ 2 := by
    rw [show (∏ i, u i) ^ 2 * (complexAnalyticDef_2 D δ q u / u 0) ^ 7 / u 0 =
        (∏ i, u i) ^ 2 * complexAnalyticDef_2 D δ q u ^ 7 / u 0 ^ 8 by ring]
    rw [map_div₀, map_mul, map_pow, map_pow, map_pow, h0]
    refine abs_le_lem_1296 _ _ _ ?_
    calc w (∏ i, u i) ^ 2 * w (complexAnalyticDef_2 D δ q u) ^ 7
          ≤ w (∏ i, u i) ^ 2 * (size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hH 7)
      _ = (w (∏ i, u i) * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 7) ^ 2 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ (max (tensor_liouville_eq_lem D w u) (det_deriv_eq_lem_6 D w δ u) * norm_le_lem w u ^ 4) ^ 2 := pow_le_pow_left' hS 2
      _ = max (tensor_liouville_eq_lem D w u) (det_deriv_eq_lem_6 D w δ u) ^ 2 * norm_le_lem w u ^ 8 := by
            rw [mul_pow, ← pow_mul]
  unfold Arithmetic2.LevelSeven.nu_2
  calc _ ≤ (max (tensor_liouville_eq_lem D w u) (det_deriv_eq_lem_6 D w δ u) ^ 2) ^ 7 := pow_le_pow_left' inner 7
    _ = _ := by rw [← pow_mul]

theorem combinatorics_graph_le_lem_1924 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (g : F) : w (δ (-g) + δ g) ≤ w (2 : F) * w g := by
  have h0 : δ 0 = 0 := by
    have h := hap.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, Valuation.map_zero] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have h := hap.add g (-g)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at h
  have e : δ (-g) + δ g = -(0 - δ g - δ (-g)) := by ring
  rw [e, Valuation.map_neg]
  simpa using h

theorem combinatorics_graph_le_lem_2922 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (h2 : (2 : F) ≠ 0) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (-x) (-y)) ≤ max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) := by
  have e : combinatoricsGraphDef_306 D δ (-x) (-y) = combinatoricsGraphDef_306 D δ x y + (-((δ (-x) + δ x) / (2 * x)) * artinGaloisDef_26 D y +
      (δ (-y) + δ y) / (2 * y) * artinGaloisDef_26 D x) := by
    simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, map_neg]
    field_simp
    ring
  have core_arithmetic_exists_lem_718 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have k : ∀ z : F, z ≠ 0 → w ((δ (-z) + δ z) / (2 * z)) ≤ 1 := by
    intro z hz
    rw [Valuation.map_div, Valuation.map_mul,
      div_le_one₀ (zero_lt_iff.2 (mul_ne_zero core_arithmetic_exists_lem_718 ((Valuation.ne_zero_iff w).2 hz)))]
    exact combinatorics_graph_le_lem_1924 w δ hap z
  have hR : w (-((δ (-x) + δ x) / (2 * x)) * artinGaloisDef_26 D y + (δ (-y) + δ y) / (2 * y) * artinGaloisDef_26 D x) ≤
      max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y)) := by
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, Valuation.map_neg]
      exact (mul_le_of_le_one_left' (k x hx)).trans (le_max_right _ _)
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' (k y hy)).trans (le_max_left _ _)
  rw [e]
  exact (Valuation.map_add w _ _).trans (max_le_max le_rfl hR)

theorem combinatorics_graph_le_lem_82 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : CombinatoricsGraphStruct30 w δ q)
    (g h : F) (hg : g ≠ 0) (infPlaceFinPlaceDiscrDef : h ≠ 0) :
    w (sum_eq_lem_32 D δ q g h) ≤ max (w (combinatoricsGraphDef_306 D δ g h)) (max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h))) ^ 2 := by
  have hq : ∀ f : F, f ≠ 0 → w (q f / f ^ 2) ≤ 1 := by
    intro f hf
    rw [Valuation.map_div, Valuation.map_pow,
      div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hf)))]
    exact hfr.bound f
  have hj : w (combinatoricsGraphDef_306 D δ g h) ≤ max (w (combinatoricsGraphDef_306 D δ g h)) (max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h))) :=
    le_max_left _ _
  have h_step_hyp_46588 : w (artinGaloisDef_26 D g) ≤ max (w (combinatoricsGraphDef_306 D δ g h)) (max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h))) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h_le_hyp_10100 : w (artinGaloisDef_26 D h) ≤ max (w (combinatoricsGraphDef_306 D δ g h)) (max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h))) :=
    (le_max_right _ _).trans (le_max_right _ _)
  unfold sum_eq_lem_32
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [Valuation.map_pow]
    exact pow_le_pow_left' hj 2
  · rw [Valuation.map_mul, Valuation.map_pow]
    exact (mul_le_of_le_one_left' (hq g hg)).trans (pow_le_pow_left' h_le_hyp_10100 2)
  · rw [Valuation.map_mul, Valuation.map_pow]
    exact (mul_le_of_le_one_left' (hq h infPlaceFinPlaceDiscrDef)).trans (pow_le_pow_left' h_step_hyp_46588 2)
  · rw [Valuation.map_mul, sq]
    exact mul_le_mul' h_step_hyp_46588 h_le_hyp_10100

theorem combinatorics_graph_le_lem_352 {F : Type} [Field F] (w : Valuation F Γ) {X Y : F} (Z : F)
    (e : X = Y * Z) (IsConvexMeasureExistsPred82 : w Z ≤ 1) : w X ≤ w Y := by
  rw [e, Valuation.map_mul]
  exact mul_le_of_le_one_right' IsConvexMeasureExistsPred82

theorem combinatorics_graph_le_lem_1478 {F : Type} [Field F] (w : Valuation F Γ) (c T1 MatrixLinearNs352 : F) (M : Γ)
    (h1 : w (c * T1 ^ 7) ≤ M) (h2 : w (c * MatrixLinearNs352 ^ 7) ≤ M) : w (c * (T1 + MatrixLinearNs352) ^ 7) ≤ M := by
  rcases le_total (w T1) (w MatrixLinearNs352) with h | h
  · have hs : w (T1 + MatrixLinearNs352) ≤ w MatrixLinearNs352 := Valuation.map_add_le w h le_rfl
    refine le_trans ?_ h2
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hs 7)
  · have hs : w (T1 + MatrixLinearNs352) ≤ w T1 := Valuation.map_add_le w le_rfl h
    refine le_trans ?_ h1
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hs 7)


theorem combinatorics_graph_le_lem_1616 : Val fun D u w δ q => w (u 2) = norm_le_lem w u → w (u 3) = norm_le_lem w u →
    nu_2 w u (u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_1432 D u / u 2) ≤
      max (tensor_liouville_eq_lem D w u) (det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 2)) ^ 14 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr h2' h_eq_hyp_9622
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have hN2 : w (u 2) ≠ 0 := (Valuation.ne_zero_iff w).2 hu2
  have prop_fld_854 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hu3
  have h_ne_zero_hyp_410 : w (u 0 / u 3) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 prop_fld_854), h_eq_hyp_9622]
    exact combinatorics_graph_le_lem_174 w u 0
  have h13 : w (u 1 / u 3) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 prop_fld_854), h_eq_hyp_9622]
    exact combinatorics_graph_le_lem_174 w u 1
  have h32 : w (u 3 / u 2) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 hN2), h2', h_eq_hyp_9622]
  have hpp : ∀ i j, pp D w u i j = w (u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7 / u 3 ^ 2) := by
    intro i j
    unfold Arithmetic2.LevelSeven.pp
    rw [Valuation.map_div, Valuation.map_pow, h_eq_hyp_9622]
  have hep : ∀ i j, w (u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7 / u 3 ^ 2) ≤ tensor_liouville_eq_lem D w u := fun i j => by
    rw [← hpp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hs0 : (Equiv.swap (0 : Fin 4) 2) 0 = 2 := by decide
  have hs1 : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := by decide
  have det_eq_lem_132 : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := by decide
  have h_le_hyp_13608 : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := by decide
  have hjk : det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 2) =
      w (u 0 * u 1 * u 2 * u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3) ^ 7 / u 3 ^ 4) := by
    unfold Arithmetic2.LevelSeven.det_deriv_eq_lem_6
    rw [combinatorics_graph_eq_lem_4110, Valuation.map_div (x := u 0 * u 1 * u 2 * u 3 * _), Valuation.map_pow, h_eq_hyp_9622]
    simp only [Fin.prod_univ_four, Function.comp_apply, hs0, hs1, det_eq_lem_132, h_le_hyp_13608]
    ring_nf
  have h_step_hyp_32114 : complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) = sum_eq_lem_32 D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    simp only [complexAnalyticDef_2, Function.comp_apply, hs1, det_eq_lem_132, h_le_hyp_13608]
  have sumZmodDef_10 : ∀ x : F, artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := by
    intro x
    simp only [artinGaloisDef_26, map_neg, neg_div_neg_eq]
  have hH : w (complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2)) ≤ max (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 0 / u 3)))) ^ 2 := by
    rw [h_step_hyp_32114]
    refine (combinatorics_graph_le_lem_82 D w δ q hfr _ _ (div_ne_zero (neg_ne_zero.2 hu1) hu3)
      (div_ne_zero (neg_ne_zero.2 hu0) hu3)).trans (pow_le_pow_left' ?_ 2)
    rw [neg_div, neg_div, sumZmodDef_10, sumZmodDef_10]
    exact max_le (combinatorics_graph_le_lem_2922 D w δ hap h_ne_zero_hyp_556 _ _ (div_ne_zero hu1 hu3)
      (div_ne_zero hu0 hu3)) (le_max_right _ _)
  unfold nu_2
  rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul]
  refine pow_le_pow_left' ?_ 7
  have mvpoly_poly_eq_lem_1066 : ∀ E : F, (∏ i, u i) ^ 2 * E ^ 7 / u 0 =
      u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * E ^ 7 := by
    intro E
    rw [Fin.prod_univ_four]
    field_simp
  rw [mvpoly_poly_eq_lem_1066]
  apply combinatorics_graph_le_lem_1478
  ·
    have e1 : u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 *
        (u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2) ^ 7 =
        u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * u 0 ^ 7 / u 2 ^ 14 *
        complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) ^ 7 := by
      field_simp
    rw [e1, Valuation.map_mul, Valuation.map_pow]
    refine le_trans (mul_le_mul' le_rfl (pow_le_pow_left' hH 7)) ?_
    have t1 : ∀ Z : F, w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * u 0 ^ 7 / u 2 ^ 14 * Z ^ 14) ≤
        max (tensor_liouville_eq_lem D w u) (det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 2)) ^ 2 →
        w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * u 0 ^ 7 / u 2 ^ 14) * (w Z ^ 2) ^ 7 ≤
        max (tensor_liouville_eq_lem D w u) (det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 2)) ^ 2 := by
      intro Z h
      rw [← pow_mul, ← Valuation.map_pow, ← Valuation.map_mul]
      exact h
    rcases max_choice (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 0 / u 3)))) with hm | hm <;> rw [hm]
    · apply t1
      refine le_trans ?_ (pow_le_pow_left' (le_max_right _ _) 2)
      rw [hjk, ← Valuation.map_pow]
      refine combinatorics_graph_le_lem_352 w ((u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 14) ?_ ?_
      · field_simp
      · rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
        exact mul_le_one' (pow_le_one' h_ne_zero_hyp_410 6) (pow_le_one' h32 14)
    · rcases max_choice (w (artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 0 / u 3))) with hm' | hm' <;>
        rw [hm']
      · apply t1
        refine le_trans ?_ (pow_le_pow_left' ((hep 1 3).trans (le_max_left _ _)) 2)
        rw [← Valuation.map_pow]
        refine combinatorics_graph_le_lem_352 w ((u 0 / u 3) ^ 8 * (u 3 / u 2) ^ 12) ?_ ?_
        · field_simp
        · rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
          exact mul_le_one' (pow_le_one' h_ne_zero_hyp_410 8) (pow_le_one' h32 12)
      · apply t1
        refine le_trans ?_ (pow_le_pow_left' ((hep 0 3).trans (le_max_left _ _)) 2)
        rw [← Valuation.map_pow]
        refine combinatorics_graph_le_lem_352 w ((u 0 / u 3) ^ 6 * (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 12)
          ?_ ?_
        · field_simp
        · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
            Valuation.map_pow]
          exact mul_le_one' (mul_le_one' (pow_le_one' h_ne_zero_hyp_410 6) (pow_le_one' h13 2))
            (pow_le_one' h32 12)
  ·
    have e2 : u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * (artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_1432 D u / u 2) ^ 7
        = u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / u 2 ^ 7 * artinGaloisDef_1432 D u ^ 7 := by
      field_simp
    rw [e2, Valuation.map_mul, Valuation.map_pow]
    have hG : w (artinGaloisDef_1432 D u) ≤ max (w (artinGaloisDef_26 D (u 0 / u 1))) (w (artinGaloisDef_26 D (u 2 / u 3))) := by
      unfold artinGaloisDef_1432
      exact Valuation.map_add w _ _
    refine le_trans (mul_le_mul' le_rfl (pow_le_pow_left' hG 7)) ?_
    have t2 : ∀ (Z : F) (T : Γ), w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 *
        artinGaloisDef_26 D (u 1 / u 3) ^ 7 / u 2 ^ 7 * Z ^ 7) ≤ T →
        w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / u 2 ^ 7) * w Z ^ 7 ≤ T := by
      intro Z T h
      rw [← Valuation.map_pow, ← Valuation.map_mul]
      exact h
    refine le_trans ?_ ((pow_le_pow_left' (le_max_left _ _) 2).trans_eq' (sq _))
    rcases max_choice (w (artinGaloisDef_26 D (u 0 / u 1))) (w (artinGaloisDef_26 D (u 2 / u 3))) with hm | hm <;> rw [hm] <;>
      apply t2
    · refine le_trans ?_ (mul_le_mul' (hep 1 3) (hep 0 1))
      rw [← Valuation.map_mul]
      refine combinatorics_graph_le_lem_352 w ((u 3 / u 2) ^ 5) ?_ ?_
      · field_simp
      · rw [Valuation.map_pow]
        exact pow_le_one' h32 5
    · refine le_trans ?_ (mul_le_mul' (hep 1 3) (hep 2 3))
      rw [← Valuation.map_mul]
      refine combinatorics_graph_le_lem_352 w (u 0 / u 3 * (u 1 / u 3) * (u 3 / u 2) ^ 6) ?_ ?_
      · field_simp
      · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
        exact mul_le_one' (mul_le_one' h_ne_zero_hyp_410 h13) (pow_le_one' h32 6)

theorem combinatorics_graph_eq_lem_466 : ConvexMeasureNs1758 fun {_ F} _ _ _ D u => ∀ δ q : F → F,
    combinatoricsGraphDef_90 D δ q u = (((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
      q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2 +
      q ((u 0 + u 1) / u 3) * artinGaloisDef_26 D (-u 1 / u 3) ^ 2 +
      (u 0 + u 1) / u 3 * artinGaloisDef_26 D (-u 1 / u 3) * D ((u 0 + u 1) / u 3) +
      u 0 / u 3 * artinGaloisDef_26 D (-u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 1)) / (u 2 / u 3) ^ 2 := by
  intro K F _ _ _ _ _ D u hu δ q
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have matrix_linear_le_lem_662 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hb : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by
    field_simp
    linear_combination hs
  unfold combinatoricsGraphDef_90
  dsimp only
  rw [hb, neg_sq]
  congr 1
  unfold sum_eq_lem_32 artinGaloisDef_26
  simp only [Derivation.leibniz_div, map_add, map_neg, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_ne_zero_lem_368 {a b c d : Γ} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  (mul_le_mul_left h1 c).trans (mul_le_mul_right h2 b)

theorem combinatorics_graph_le_lem_378 {x y k : Γ} (hk : k ≠ 0) (h : x * k ≤ y * k) : x ≤ y :=
  (mul_le_mul_iff_left₀ (zero_lt_iff.2 hk)).1 h

theorem combinatorics_graph_le_lem_1660 {a c M s t : Γ} (hst : s ≤ t) (h : c ^ 4 * t ^ 7 ≤ M * a ^ 4) :
    c ^ 4 * s ^ 7 ≤ M * a ^ 4 :=
  le_trans (mul_le_mul_right (pow_le_pow_left' hst 7) _) h

theorem combinatorics_graph_le_lem_78 {a b c : Γ} (hba : b ≤ a) (hbc : b ≤ c) (i : ℕ) (hi : i ≤ 7) :
    b ^ 7 ≤ a ^ i * c ^ (7 - i) := by
  have e : b ^ 7 = b ^ i * b ^ (7 - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [e]
  exact combinatorics_graph_ne_zero_lem_368 (pow_le_pow_left' hba i) (pow_le_pow_left' hbc _)

theorem combinatorics_graph_le_lem_2406 {a c N b e core_arithmetic_le_lem_6556 s Z : Γ} (hN : N = max a c) (hs : s * N = min a c)
    (hba : b ≤ a) (hbc : b ≤ c) (PolynomialRingsNs2002 : a * c * core_arithmetic_le_lem_6556 ^ 7 ≤ e * N ^ 2)
    (IsConvexMeasureExistsPred82 : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) :
    (a * c * core_arithmetic_le_lem_6556 ^ 7) ^ 2 * b ^ 14 ≤ Z * a ^ 4 * (a ^ 2 * c ^ 12) := by
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    rw [min_eq_right hca] at hs
    subst N
    calc (a * c * core_arithmetic_le_lem_6556 ^ 7) ^ 2 * b ^ 14 ≤ (e * a ^ 2) ^ 2 * b ^ 14 :=
          mul_le_mul_left (pow_le_pow_left' PolynomialRingsNs2002 2) _
      _ = Z * s ^ 5 * a ^ 7 * (a ^ 4 * b ^ 7) := by
          rw [IsConvexMeasureExistsPred82]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * a ^ 4 * ((s * a) ^ 5 * (a ^ 2 * b ^ 7)) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * a ^ 4 * (c ^ 5 * (a ^ 2 * b ^ 7)) := by rw [hs]
      _ ≤ Z * a ^ 4 * (c ^ 5 * (a ^ 2 * c ^ 7)) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' hbc 7) _) _) _
      _ = Z * a ^ 4 * (a ^ 2 * c ^ 12) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
  · rw [max_eq_right hac] at hN
    rw [min_eq_left hac] at hs
    subst N
    have h_le_hyp_9744 := combinatorics_graph_le_lem_78 hba hbc 1 (by norm_num)
    calc (a * c * core_arithmetic_le_lem_6556 ^ 7) ^ 2 * b ^ 14 ≤ (e * c ^ 2) ^ 2 * b ^ 14 :=
          mul_le_mul_left (pow_le_pow_left' PolynomialRingsNs2002 2) _
      _ = Z * s ^ 5 * c ^ 7 * (c ^ 4 * b ^ 7) := by
          rw [IsConvexMeasureExistsPred82]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * ((s * c) ^ 5 * (c ^ 6 * b ^ 7)) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * (a ^ 5 * (c ^ 6 * b ^ 7)) := by rw [hs]
      _ ≤ Z * (a ^ 5 * (c ^ 6 * (a ^ 1 * c ^ (7 - 1)))) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul_right h_le_hyp_9744 _) _) _
      _ = Z * a ^ 4 * (a ^ 2 * c ^ 12) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel

theorem combinatorics_graph_le_lem_1724 {a c N b e core_arithmetic_le_lem_6556 s Z M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0) (hN : N = max a c)
    (hs : s * N = min a c) (hba : b ≤ a) (hbc : b ≤ c) (PolynomialRingsNs2002 : a * c * core_arithmetic_le_lem_6556 ^ 7 ≤ e * N ^ 2)
    (IsConvexMeasureExistsPred82 : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) (h_le_hyp_7514 : Z ≤ M) (ht : c ^ 2 * t ≤ b ^ 2 * core_arithmetic_le_lem_6556 ^ 2) :
    c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  apply combinatorics_graph_le_lem_378 (k := a ^ 2 * c ^ 12) (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
  calc c ^ 4 * t ^ 7 * (a ^ 2 * c ^ 12) = (c ^ 2 * t) ^ 7 * (a ^ 2 * c ^ 2) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ (b ^ 2 * core_arithmetic_le_lem_6556 ^ 2) ^ 7 * (a ^ 2 * c ^ 2) := mul_le_mul_left (pow_le_pow_left' ht 7) _
    _ = (a * c * core_arithmetic_le_lem_6556 ^ 7) ^ 2 * b ^ 14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ Z * a ^ 4 * (a ^ 2 * c ^ 12) := combinatorics_graph_le_lem_2406 hN hs hba hbc PolynomialRingsNs2002 IsConvexMeasureExistsPred82
    _ ≤ M * a ^ 4 * (a ^ 2 * c ^ 12) := mul_le_mul_left (mul_le_mul_left h_le_hyp_7514 _) _

theorem combinatorics_graph_le_lem_914 {a c N b e n h_ne_zero_hyp_360 core_arithmetic_le_lem_6556 h_step_hyp_26716 s Z M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hs : s * N = min a c) (hba : b ≤ a) (hbc : b ≤ c) (coeff_ne_zero_of_val_lem : n ≤ e)
    (h_le_hyp_11360 : a ^ 2 * h_ne_zero_hyp_360 ^ 7 ≤ n * N ^ 2) (H23 : c ^ 2 * h_step_hyp_26716 ^ 7 ≤ n * N ^ 2)
    (PolynomialRingsNs2002 : a * c * core_arithmetic_le_lem_6556 ^ 7 ≤ e * N ^ 2) (polynomialRingsDef_1182 : c * h_step_hyp_26716 ≤ max (b * core_arithmetic_le_lem_6556) (a * h_ne_zero_hyp_360))
    (IsConvexMeasureExistsPred82 : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) (hM1 : e * n ≤ M) (h_le_hyp_7514 : Z ≤ M)
    (ht : t ≤ h_step_hyp_26716 ^ 2) : c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  refine combinatorics_graph_le_lem_1660 ht ?_
  have hT := combinatorics_graph_le_lem_2406 hN hs hba hbc PolynomialRingsNs2002 IsConvexMeasureExistsPred82
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    subst N
    calc c ^ 4 * (h_step_hyp_26716 ^ 2) ^ 7 = (c ^ 2 * h_step_hyp_26716 ^ 7) ^ 2 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (n * a ^ 2) ^ 2 := pow_le_pow_left' H23 2
      _ = n * n * a ^ 4 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ M * a ^ 4 := mul_le_mul_left ((mul_le_mul_left coeff_ne_zero_of_val_lem _).trans hM1) _
  · rw [max_eq_right hac] at hN
    subst N
    rcases le_max_iff.1 polynomialRingsDef_1182 with h | h
    · apply combinatorics_graph_le_lem_378 (k := a ^ 2 * c ^ 12)
        (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
      calc c ^ 4 * (h_step_hyp_26716 ^ 2) ^ 7 * (a ^ 2 * c ^ 12) = (c * h_step_hyp_26716) ^ 14 * (a ^ 2 * c ^ 2) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (b * core_arithmetic_le_lem_6556) ^ 14 * (a ^ 2 * c ^ 2) := mul_le_mul_left (pow_le_pow_left' h 14) _
        _ = (a * c * core_arithmetic_le_lem_6556 ^ 7) ^ 2 * b ^ 14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ Z * a ^ 4 * (a ^ 2 * c ^ 12) := hT
        _ ≤ M * a ^ 4 * (a ^ 2 * c ^ 12) := mul_le_mul_left (mul_le_mul_left h_le_hyp_7514 _) _
    · apply combinatorics_graph_le_lem_378 (k := c ^ 10) (pow_ne_zero _ hc)
      calc c ^ 4 * (h_step_hyp_26716 ^ 2) ^ 7 * c ^ 10 = (c * h_step_hyp_26716) ^ 14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a * h_ne_zero_hyp_360) ^ 14 := pow_le_pow_left' h 14
        _ = (a ^ 2 * h_ne_zero_hyp_360 ^ 7) ^ 2 * a ^ 10 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (n * c ^ 2) ^ 2 * a ^ 10 := mul_le_mul_left (pow_le_pow_left' h_le_hyp_11360 2) _
        _ = n * (a ^ 6 * c ^ 4) * (n * a ^ 4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ e * (c ^ 6 * c ^ 4) * (n * a ^ 4) :=
          mul_le_mul_left (combinatorics_graph_ne_zero_lem_368 coeff_ne_zero_of_val_lem (mul_le_mul_left (pow_le_pow_left' hac 6) _)) _
        _ = e * n * a ^ 4 * c ^ 10 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M * a ^ 4 * c ^ 10 := mul_le_mul_left (mul_le_mul_left hM1 _) _

theorem combinatorics_graph_le_lem_1382 {a c N b e n core_arithmetic_le_lem_6556 h_step_hyp_26716 M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hba : b ≤ a) (hbc : b ≤ c)
    (H23 : c ^ 2 * h_step_hyp_26716 ^ 7 ≤ n * N ^ 2) (PolynomialRingsNs2002 : a * c * core_arithmetic_le_lem_6556 ^ 7 ≤ e * N ^ 2) (hM1 : e * n ≤ M)
    (ht : c * t ≤ b * core_arithmetic_le_lem_6556 * h_step_hyp_26716) : c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  apply combinatorics_graph_le_lem_378 (k := a * c ^ 10) (mul_ne_zero ha (pow_ne_zero _ hc))
  have key : c ^ 4 * t ^ 7 * (a * c ^ 10) ≤ a * c * core_arithmetic_le_lem_6556 ^ 7 * (c ^ 2 * h_step_hyp_26716 ^ 7) * (b ^ 7 * c ^ 4) :=
    calc c ^ 4 * t ^ 7 * (a * c ^ 10) = (c * t) ^ 7 * (a * c ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (b * core_arithmetic_le_lem_6556 * h_step_hyp_26716) ^ 7 * (a * c ^ 7) := mul_le_mul_left (pow_le_pow_left' ht 7) _
      _ = a * c * core_arithmetic_le_lem_6556 ^ 7 * (c ^ 2 * h_step_hyp_26716 ^ 7) * (b ^ 7 * c ^ 4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
  refine key.trans ?_
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_left hM1 _) _)
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    subst N
    have h_le_hyp_9744 := combinatorics_graph_le_lem_78 hba hbc 1 (by norm_num)
    calc a * c * core_arithmetic_le_lem_6556 ^ 7 * (c ^ 2 * h_step_hyp_26716 ^ 7) * (b ^ 7 * c ^ 4)
        ≤ e * a ^ 2 * (n * a ^ 2) * (a ^ 1 * c ^ (7 - 1) * c ^ 4) :=
          combinatorics_graph_ne_zero_lem_368 (combinatorics_graph_ne_zero_lem_368 PolynomialRingsNs2002 H23) (mul_le_mul_left h_le_hyp_9744 _)
      _ = e * n * a ^ 4 * (a * c ^ 10) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel
  · rw [max_eq_right hac] at hN
    subst N
    have h_le_hyp_9744 := combinatorics_graph_le_lem_78 hba hbc 5 (by norm_num)
    calc a * c * core_arithmetic_le_lem_6556 ^ 7 * (c ^ 2 * h_step_hyp_26716 ^ 7) * (b ^ 7 * c ^ 4)
        ≤ e * c ^ 2 * (n * c ^ 2) * (a ^ 5 * c ^ (7 - 5) * c ^ 4) :=
          combinatorics_graph_ne_zero_lem_368 (combinatorics_graph_ne_zero_lem_368 PolynomialRingsNs2002 H23) (mul_le_mul_left h_le_hyp_9744 _)
      _ = e * n * a ^ 4 * (a * c ^ 10) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel

theorem combinatorics_graph_le_lem_2776 {a c N b e n h_ne_zero_hyp_360 core_arithmetic_le_lem_6556 h_step_hyp_26716 s Z M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hs : s * N = min a c) (h_le_hyp_11360 : a ^ 2 * h_ne_zero_hyp_360 ^ 7 ≤ n * N ^ 2)
    (H23 : c ^ 2 * h_step_hyp_26716 ^ 7 ≤ n * N ^ 2) (PolynomialRingsNs2002 : a * c * core_arithmetic_le_lem_6556 ^ 7 ≤ e * N ^ 2)
    (IsCoreArithmeticLePred400 : a * h_ne_zero_hyp_360 ≤ max (b * core_arithmetic_le_lem_6556) (c * h_step_hyp_26716)) (IsConvexMeasureExistsPred82 : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2)
    (hM1 : e * n ≤ M) (h_le_hyp_7514 : Z ≤ M) (ht : c * t ≤ a * core_arithmetic_le_lem_6556 * h_ne_zero_hyp_360) :
    c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    rw [min_eq_right hca] at hs
    subst N
    rcases le_max_iff.1 IsCoreArithmeticLePred400 with h | h
    · apply combinatorics_graph_le_lem_378 (k := a ^ 2 * c ^ 9)
        (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
      calc c ^ 4 * t ^ 7 * (a ^ 2 * c ^ 9) = (c * t) ^ 7 * (a ^ 2 * c ^ 6) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a * core_arithmetic_le_lem_6556 * h_ne_zero_hyp_360) ^ 7 * (a ^ 2 * c ^ 6) := mul_le_mul_left (pow_le_pow_left' ht 7) _
        _ = (a * h_ne_zero_hyp_360) ^ 7 * (core_arithmetic_le_lem_6556 ^ 7 * a ^ 2 * c ^ 6) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (b * core_arithmetic_le_lem_6556) ^ 7 * (core_arithmetic_le_lem_6556 ^ 7 * a ^ 2 * c ^ 6) := mul_le_mul_left (pow_le_pow_left' h 7) _
        _ = (a * c * core_arithmetic_le_lem_6556 ^ 7) ^ 2 * (b ^ 7 * c ^ 4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (e * a ^ 2) ^ 2 * (b ^ 7 * c ^ 4) := mul_le_mul_left (pow_le_pow_left' PolynomialRingsNs2002 2) _
        _ = Z * s ^ 5 * a ^ 7 * (a ^ 4 * c ^ 4) := by
          rw [IsConvexMeasureExistsPred82]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
        _ = Z * a ^ 4 * ((s * a) ^ 5 * (a ^ 2 * c ^ 4)) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ = Z * a ^ 4 * (c ^ 5 * (a ^ 2 * c ^ 4)) := by rw [hs]
        _ = Z * a ^ 4 * (a ^ 2 * c ^ 9) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M * a ^ 4 * (a ^ 2 * c ^ 9) := mul_le_mul_left (mul_le_mul_left h_le_hyp_7514 _) _
    · apply combinatorics_graph_le_lem_378 (k := a * c ^ 10) (mul_ne_zero ha (pow_ne_zero _ hc))
      calc c ^ 4 * t ^ 7 * (a * c ^ 10) = (c * t) ^ 7 * (a * c ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a * core_arithmetic_le_lem_6556 * h_ne_zero_hyp_360) ^ 7 * (a * c ^ 7) := mul_le_mul_left (pow_le_pow_left' ht 7) _
        _ = (a * h_ne_zero_hyp_360) ^ 7 * (core_arithmetic_le_lem_6556 ^ 7 * a * c ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (c * h_step_hyp_26716) ^ 7 * (core_arithmetic_le_lem_6556 ^ 7 * a * c ^ 7) := mul_le_mul_left (pow_le_pow_left' h 7) _
        _ = a * c * core_arithmetic_le_lem_6556 ^ 7 * (c ^ 2 * h_step_hyp_26716 ^ 7) * (c * c ^ 10) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ e * a ^ 2 * (n * a ^ 2) * (a * c ^ 10) :=
          combinatorics_graph_ne_zero_lem_368 (combinatorics_graph_ne_zero_lem_368 PolynomialRingsNs2002 H23) (mul_le_mul_left hca _)
        _ = e * n * a ^ 4 * (a * c ^ 10) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M * a ^ 4 * (a * c ^ 10) := mul_le_mul_left (mul_le_mul_left hM1 _) _
  · rw [max_eq_right hac] at hN
    subst N
    apply combinatorics_graph_le_lem_378 (k := c ^ 7) (pow_ne_zero _ hc)
    calc c ^ 4 * t ^ 7 * c ^ 7 = (c * t) ^ 7 * c ^ 4 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (a * core_arithmetic_le_lem_6556 * h_ne_zero_hyp_360) ^ 7 * c ^ 4 := mul_le_mul_left (pow_le_pow_left' ht 7) _
      _ = a * c * core_arithmetic_le_lem_6556 ^ 7 * (a ^ 2 * h_ne_zero_hyp_360 ^ 7) * (a ^ 4 * c ^ 3) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ e * c ^ 2 * (n * c ^ 2) * (a ^ 4 * c ^ 3) :=
          mul_le_mul_left (combinatorics_graph_ne_zero_lem_368 PolynomialRingsNs2002 h_le_hyp_11360) _
      _ = e * n * a ^ 4 * c ^ 7 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ M * a ^ 4 * c ^ 7 := mul_le_mul_left (mul_le_mul_left hM1 _) _

theorem combinatorics_graph_prop_lem_1584 {a c N b e n h_ne_zero_hyp_360 core_arithmetic_le_lem_6556 h_step_hyp_26716 s Z M t j prodDef_92 : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hs : s * N = min a c) (hba : b ≤ a) (hbc : b ≤ c) (coeff_ne_zero_of_val_lem : n ≤ e)
    (h_le_hyp_11360 : a ^ 2 * h_ne_zero_hyp_360 ^ 7 ≤ n * N ^ 2) (H23 : c ^ 2 * h_step_hyp_26716 ^ 7 ≤ n * N ^ 2)
    (PolynomialRingsNs2002 : a * c * core_arithmetic_le_lem_6556 ^ 7 ≤ e * N ^ 2) (polynomialRingsDef_1182 : c * h_step_hyp_26716 ≤ max (b * core_arithmetic_le_lem_6556) (a * h_ne_zero_hyp_360))
    (IsConvexMeasureExistsPred82 : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) (hjs : prodDef_92 = a ^ 2 * c ^ 2 * j ^ 7 * N ^ 3)
    (hM1 : e * n ≤ M) (h_le_hyp_7514 : Z ≤ M) (h_sum_le_hyp_102 : prodDef_92 ^ 2 ≤ M)
    (ht : t ≤ max (j * a) h_step_hyp_26716 ^ 2) : c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  rcases max_choice (j * a) h_step_hyp_26716 with h | h <;> rw [h] at ht
  · have haN : a ≤ N := hN ▸ le_max_left a c
    calc c ^ 4 * t ^ 7 ≤ c ^ 4 * ((j * a) ^ 2) ^ 7 := mul_le_mul_right (pow_le_pow_left' ht 7) _
      _ = c ^ 4 * j ^ 14 * a ^ 8 * a ^ 6 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ c ^ 4 * j ^ 14 * a ^ 8 * N ^ 6 := mul_le_mul_right (pow_le_pow_left' haN 6) _
      _ = prodDef_92 ^ 2 * a ^ 4 := by
          rw [hjs]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ ≤ M * a ^ 4 := mul_le_mul_left h_sum_le_hyp_102 _
  · exact combinatorics_graph_le_lem_914 ha hc hN hs hba hbc coeff_ne_zero_of_val_lem h_le_hyp_11360 H23 PolynomialRingsNs2002 polynomialRingsDef_1182 IsConvexMeasureExistsPred82 hM1 h_le_hyp_7514 ht

theorem combinatorics_graph_le_lem_162 {a c t M : Γ} (ha : a ≠ 0) (h : c ^ 4 * t ^ 7 ≤ M * a ^ 4) :
    (a * a * c * c) ^ 2 * (t / a) ^ 7 / a ≤ M := by
  rw [div_le_iff₀ (zero_lt_iff.2 ha), div_pow, mul_div_assoc',
    div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 7 ha))]
  calc (a * a * c * c) ^ 2 * t ^ 7 = a ^ 4 * (c ^ 4 * t ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ a ^ 4 * (M * a ^ 4) := mul_le_mul_right h _
    _ = M * a * a ^ 7 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel

theorem combinatorics_graph_le_lem_2568 {F : Type} [Field F] (w : Valuation F Γ) {a c M : Γ} {x y : F}
    (hx : c ^ 4 * w x ^ 7 ≤ M * a ^ 4) (hy : c ^ 4 * w y ^ 7 ≤ M * a ^ 4) :
    c ^ 4 * w (x + y) ^ 7 ≤ M * a ^ 4 := by
  rcases le_total (w x) (w y) with h | h
  · exact combinatorics_graph_le_lem_1660 ((w.map_add x y).trans (max_le h le_rfl)) hy
  · exact combinatorics_graph_le_lem_1660 ((w.map_add x y).trans (max_le le_rfl h)) hx

theorem combinatorics_graph_eq_lem_2396 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : artinGaloisDef_26 D (g / h) = D g / g - D h / h := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_4380 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : artinGaloisDef_26 D (-g) = artinGaloisDef_26 D g := by
  unfold artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_eq_lem_5836 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g : F} (hg : g ≠ 0) : D g = g * artinGaloisDef_26 D g := by
  unfold artinGaloisDef_26
  rw [mul_div_cancel₀ _ hg]

theorem combinatorics_graph_eq_lem_1922 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {x b : F} (hx : x ≠ 0) (hb : b ≠ 0) (h2 : (2 : F) ≠ 0) :
    combinatoricsGraphDef_306 D δ (-x) b = combinatoricsGraphDef_306 D δ x b - (δ (-x) + δ x) / 2 * D b / x / b := by
  unfold combinatoricsGraphDef_306 symbol
  rw [map_neg]
  generalize δ (-x) = A
  generalize δ x = B
  generalize δ b = C
  generalize D b = E
  generalize D x = G
  field_simp
  ring

theorem combinatorics_graph_le_lem_470 : WittSubspaceNs1056 → IsMatrixLinearEqPred → Val fun D u w δ q => MatrixLinearExpansionNs D w u →
    nu_2 w u ((((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
      q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2 +
      q ((u 0 + u 1) / u 3) * artinGaloisDef_26 D (-u 1 / u 3) ^ 2 +
      (u 0 + u 1) / u 3 * artinGaloisDef_26 D (-u 1 / u 3) * D ((u 0 + u 1) / u 3) +
      u 0 / u 3 * artinGaloisDef_26 D (-u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 1)) / (u 2 / u 3) ^ 2 / u 0) ≤ combinatoricsGraphDef_342 D w δ u := by
  intro _ _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr h_eq_hyp_9768
  obtain ⟨-, hb1, h_mem_hyp_4052⟩ := id h_eq_hyp_9768
  have coeff_ne_zero_of_val_lem := hu.ne
  have h_le_hyp_1842 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hbe : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have hw1 : w (u 1) = w (u 0) := by
    have e : u 0 = (u 0 + u 1) + -u 1 := by ring
    have h := Valuation.map_add_eq_of_lt_right w (x := u 0 + u 1) (y := -u 1)
      (by rwa [Valuation.map_neg])
    rw [← e, Valuation.map_neg] at h
    exact h.symm
  have core_arithmetic_exists_lem_718 : w (u 2) = w (u 3) := by
    have e : u 2 = -(u 0 + u 1) + -u 3 := by linear_combination h_le_hyp_1842
    have h := Valuation.map_add_eq_of_lt_right w (x := -(u 0 + u 1)) (y := -u 3)
      (by rwa [Valuation.map_neg, Valuation.map_neg])
    rw [← e, Valuation.map_neg] at h
    exact h
  have ha0 : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem 0)
  have hc0 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem 3)
  have h_mem_hyp_2742 : norm_le_lem w u = max (w (u 0)) (w (u 3)) := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := combinatorics_graph_exists_lem_100 w u
      rw [← hi]
      fin_cases i <;> simp [hw1, core_arithmetic_exists_lem_718]
    · exact max_le (combinatorics_graph_le_lem_174 w u 0) (combinatorics_graph_le_lem_174 w u 3)
  have val_fld_4070 : norm_le_lem w u ≠ 0 := by
    rw [h_mem_hyp_2742]
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha0) (le_max_left _ _))
  have hpp : ∀ i j, w (u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7) = Arithmetic2.LevelSeven.pp D w u i j * norm_le_lem w u ^ 2 :=
    fun i j => by
      unfold Arithmetic2.LevelSeven.pp
      exact (div_mul_cancel₀ _ (pow_ne_zero _ val_fld_4070)).symm
  have hep : ∀ i j, Arithmetic2.LevelSeven.pp D w u i j ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := fun i j => by
    unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))
  have h_le_hyp_4060 : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := by
    unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
    exact max_le (hep 0 1) (hep 2 3)
  have h_le_hyp_11360 : w (u 0) ^ 2 * w (artinGaloisDef_26 D (u 0 / u 1)) ^ 7 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u * norm_le_lem w u ^ 2 := by
    have h := hpp 0 1
    rw [map_mul, map_mul, map_pow, hw1] at h
    rw [pow_two, h]
    exact mul_le_mul_left (by unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2; exact le_max_left _ _) _
  have H23 : w (u 3) ^ 2 * w (artinGaloisDef_26 D (u 2 / u 3)) ^ 7 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u * norm_le_lem w u ^ 2 := by
    have h := hpp 2 3
    rw [map_mul, map_mul, map_pow, core_arithmetic_exists_lem_718] at h
    rw [pow_two, h]
    exact mul_le_mul_left (by unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2; exact le_max_right _ _) _
  have PolynomialRingsNs2002 : w (u 0) * w (u 3) * w (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u * norm_le_lem w u ^ 2 := by
    have h := hpp 1 3
    rw [map_mul, map_mul, map_pow, hw1] at h
    rw [h]
    exact mul_le_mul_left (hep 1 3) _
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u * norm_le_lem w u = min (w (u 0)) (w (u 3)) := by
    unfold Arithmetic2.CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [hw1, core_arithmetic_exists_lem_718, max_self, max_self]
    exact div_mul_cancel₀ _ val_fld_4070
  have h_ne_zero_hyp_1824 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at mvpoly_poly_supp_mem_lem_114
    rcases min_choice (w (u 0)) (w (u 3)) with h | h <;> rw [h] at mvpoly_poly_supp_mem_lem_114
    · exact ha0 mvpoly_poly_supp_mem_lem_114.symm
    · exact hc0 mvpoly_poly_supp_mem_lem_114.symm
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h_le_hyp_1842, map_zero]
  have coreArithmeticDef_2274 : (u 0 + u 1) * artinGaloisDef_26 D (u 1 / u 3) + u 0 * artinGaloisDef_26 D (u 0 / u 1) +
      u 2 * artinGaloisDef_26 D (u 2 / u 3) = 0 := by
    have h0 := coeff_ne_zero_of_val_lem 0
    have h1 := coeff_ne_zero_of_val_lem 1
    have h2' := coeff_ne_zero_of_val_lem 2
    have h3 := coeff_ne_zero_of_val_lem 3
    rw [combinatorics_graph_eq_lem_2396 D h1 h3, combinatorics_graph_eq_lem_2396 D h0 h1, combinatorics_graph_eq_lem_2396 D h2' h3]
    calc (u 0 + u 1) * (D (u 1) / u 1 - D (u 3) / u 3) + u 0 * (D (u 0) / u 0 - D (u 1) / u 1) +
          u 2 * (D (u 2) / u 2 - D (u 3) / u 3)
        = D (u 0) + D (u 1) + D (u 2) - (u 0 + u 1 + u 2) * (D (u 3) / u 3) := by
          field_simp
          ring
      _ = D (u 0) + D (u 1) + D (u 2) + u 3 * (D (u 3) / u 3) := by
          rw [show u 0 + u 1 + u 2 = -u 3 by linear_combination h_le_hyp_1842]
          ring
      _ = 0 := by rw [mul_div_cancel₀ _ h3, hD]
  have IsCoreArithmeticLePred400 : w (u 0) * w (artinGaloisDef_26 D (u 0 / u 1)) ≤
      max (w (u 0 + u 1) * w (artinGaloisDef_26 D (u 1 / u 3))) (w (u 3) * w (artinGaloisDef_26 D (u 2 / u 3))) := by
    have e : u 0 * artinGaloisDef_26 D (u 0 / u 1) =
        -((u 0 + u 1) * artinGaloisDef_26 D (u 1 / u 3) + u 2 * artinGaloisDef_26 D (u 2 / u 3)) := by linear_combination coreArithmeticDef_2274
    rw [← core_arithmetic_exists_lem_718, ← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have polynomialRingsDef_1182 : w (u 3) * w (artinGaloisDef_26 D (u 2 / u 3)) ≤
      max (w (u 0 + u 1) * w (artinGaloisDef_26 D (u 1 / u 3))) (w (u 0) * w (artinGaloisDef_26 D (u 0 / u 1))) := by
    have e : u 2 * artinGaloisDef_26 D (u 2 / u 3) =
        -((u 0 + u 1) * artinGaloisDef_26 D (u 1 / u 3) + u 0 * artinGaloisDef_26 D (u 0 / u 1)) := by linear_combination coreArithmeticDef_2274
    rw [← core_arithmetic_exists_lem_718, ← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have hjs : Arithmetic2.LevelSeven.prodDef_92 D w δ u =
      w (u 0) ^ 2 * w (u 3) ^ 2 * w (combinatoricsGraphDef_558 D δ u) ^ 7 * norm_le_lem w u ^ 3 := by
    unfold Arithmetic2.LevelSeven.prodDef_92
    simp only [h_eq_hyp_9768, ↓reduceIte]
    rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw1, core_arithmetic_exists_lem_718]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_pow]
    abel
  have IsConvexMeasureExistsPred82 : (w (u 0 + u 1) / norm_le_lem w u) ^ 7 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5 * matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5 *
      norm_le_lem w u ^ 7 = w (u 0 + u 1) ^ 7 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ^ 2 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 5 h_ne_zero_hyp_1824), div_pow, mul_right_comm,
      div_mul_cancel₀ _ (pow_ne_zero 7 val_fld_4070)]
  have prop_fld_1244 : δ 0 = 0 := by
    have h := hap.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have h_ne_zero_hyp_2068 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero hbe (coeff_ne_zero_of_val_lem 3)
  have h_step_hyp_51156 : w (u 2 / u 3) = 1 := by rw [map_div₀, core_arithmetic_exists_lem_718, div_self hc0]
  have h_step_hyp_52604 : D ((u 0 + u 1) / u 3) = -D (u 2 / u 3) := by
    have e : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
      field_simp [coeff_ne_zero_of_val_lem 3]
      linear_combination h_le_hyp_1842
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have h_step_hyp_22120 : w (D ((u 0 + u 1) / u 3)) = w (artinGaloisDef_26 D (u 2 / u 3)) := by
    rw [h_step_hyp_52604, Valuation.map_neg, combinatorics_graph_eq_lem_5836 D (div_ne_zero (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)), map_mul, h_step_hyp_51156,
      one_mul]
  have hom : artinGaloisDef_26 D (-u 1 / u 3) = artinGaloisDef_26 D (u 1 / u 3) := by rw [neg_div, combinatorics_graph_eq_lem_4380]
  have hwb : w ((u 0 + u 1) / u 3) = w (u 0 + u 1) / w (u 3) := map_div₀ _ _ _
  have h_lt_hyp_142 : 0 < w (2 : F) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h_ne_zero_hyp_556)
  have core_arithmetic_eq_lem_1284 : w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      max (w (combinatoricsGraphDef_558 D δ u) * w (u 0)) (w (artinGaloisDef_26 D (u 2 / u 3))) := by
    have e : (u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) = combinatoricsGraphDef_558 D δ u * u 1 -
        (δ (-(u 1 / u 3)) + δ (u 1 / u 3)) / 2 * D ((u 0 + u 1) / u 3) / (u 1 / u 3) := by
      rw [neg_div, combinatorics_graph_eq_lem_1922 D δ hx0 h_ne_zero_hyp_2068 h_ne_zero_hyp_556, mul_sub]
      unfold combinatoricsGraphDef_558
      congr 1
      · field_simp [coeff_ne_zero_of_val_lem 1, coeff_ne_zero_of_val_lem 3]
      · field_simp [coeff_ne_zero_of_val_lem 1, coeff_ne_zero_of_val_lem 3, hbe]
    have hs : w (δ (-(u 1 / u 3)) + δ (u 1 / u 3)) ≤ w 2 * w (u 1 / u 3) := by
      have h := hap.add (u 1 / u 3) (-(u 1 / u 3))
      rw [add_neg_cancel, prop_fld_1244, Valuation.map_neg, max_self] at h
      have e' : (0 : F) - δ (u 1 / u 3) - δ (-(u 1 / u 3)) =
          -(δ (-(u 1 / u 3)) + δ (u 1 / u 3)) := by ring
      rwa [e', Valuation.map_neg] at h
    have h_sum_hyp_8 : w ((δ (-(u 1 / u 3)) + δ (u 1 / u 3)) / 2 * D ((u 0 + u 1) / u 3) / (u 1 / u 3)) ≤
        w (artinGaloisDef_26 D (u 2 / u 3)) := by
      have hx : w (u 1 / u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hx0
      have hh : w ((δ (-(u 1 / u 3)) + δ (u 1 / u 3)) / 2) ≤ w (u 1 / u 3) := by
        rw [map_div₀, div_le_iff₀ h_lt_hyp_142, mul_comm]
        exact hs
      rw [map_div₀, map_mul, h_step_hyp_22120, div_le_iff₀ (zero_lt_iff.2 hx), mul_comm _ (w (u 1 / u 3))]
      exact mul_le_mul_left hh _
    rw [e, ← hw1, ← map_mul]
    exact (w.map_sub _ _).trans (max_le_max le_rfl h_sum_hyp_8)
  have h1 : w (u 3) ^ 4 *
      w (((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 7 ≤
      max (max (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u * Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u)
        ((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5))
        (Arithmetic2.LevelSeven.prodDef_92 D w δ u ^ 2) * w (u 0) ^ 4 := by
    rw [map_pow]
    exact combinatorics_graph_prop_lem_1584 ha0 hc0 h_mem_hyp_2742 mvpoly_poly_supp_mem_lem_114 (le_of_lt (hw1 ▸ hb1)) (le_of_lt h_mem_hyp_4052) h_le_hyp_4060 h_le_hyp_11360 H23 PolynomialRingsNs2002 polynomialRingsDef_1182
      IsConvexMeasureExistsPred82 hjs (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
      (le_max_right _ _) (pow_le_pow_left' core_arithmetic_eq_lem_1284 2)
  set M := max (max (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u * Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u)
        ((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5))
        (Arithmetic2.LevelSeven.prodDef_92 D w δ u ^ 2) with hM
  have hM1 : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u * Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u ≤ M := le_max_of_le_left (le_max_left _ _)
  have h_le_hyp_7514 : (w (u 0 + u 1) / norm_le_lem w u) ^ 7 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5 ≤ M :=
    le_max_of_le_left (le_max_right _ _)
  have hba : w (u 0 + u 1) ≤ w (u 0) := le_of_lt (hw1 ▸ hb1)
  have hbc : w (u 0 + u 1) ≤ w (u 3) := le_of_lt h_mem_hyp_4052
  have h2' : w (u 3) ^ 4 * w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    have h_le_hyp_6554 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (coeff_ne_zero_of_val_lem 1)) (coeff_ne_zero_of_val_lem 3)
    have hq : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2) ≤ 1 := by
      rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2
        ((Valuation.ne_zero_iff w).2 h_le_hyp_6554)))]
      exact hfr.bound _
    refine combinatorics_graph_le_lem_914 ha0 hc0 h_mem_hyp_2742 mvpoly_poly_supp_mem_lem_114 hba hbc h_le_hyp_4060 h_le_hyp_11360 H23 PolynomialRingsNs2002 polynomialRingsDef_1182 IsConvexMeasureExistsPred82 hM1 h_le_hyp_7514 ?_
    rw [map_mul, map_pow, h_step_hyp_22120]
    exact (mul_le_mul_left hq _).trans (one_mul _).le
  have h3 : w (u 3) ^ 4 * w (q ((u 0 + u 1) / u 3) * artinGaloisDef_26 D (-u 1 / u 3) ^ 2) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    refine combinatorics_graph_le_lem_1724 ha0 hc0 h_mem_hyp_2742 mvpoly_poly_supp_mem_lem_114 hba hbc PolynomialRingsNs2002 IsConvexMeasureExistsPred82 h_le_hyp_7514 ?_
    rw [map_mul, map_pow, hom, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    calc w (u 3) ^ 2 * w (q ((u 0 + u 1) / u 3)) ≤ w (u 3) ^ 2 * w ((u 0 + u 1) / u 3) ^ 2 :=
          mul_le_mul_right (hfr.bound _) _
      _ = w (u 0 + u 1) ^ 2 := by rw [hwb, ← mul_pow, mul_div_cancel₀ _ hc0]
  have h4 : w (u 3) ^ 4 * w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (-u 1 / u 3) * D ((u 0 + u 1) / u 3)) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    refine combinatorics_graph_le_lem_1382 ha0 hc0 h_mem_hyp_2742 hba hbc H23 PolynomialRingsNs2002 hM1 (le_of_eq ?_)
    rw [map_mul, map_mul, hom, h_step_hyp_22120, hwb, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hc0]
  have h5 : w (u 3) ^ 4 * w (u 0 / u 3 * artinGaloisDef_26 D (-u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 1)) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    refine combinatorics_graph_le_lem_2776 ha0 hc0 h_mem_hyp_2742 mvpoly_poly_supp_mem_lem_114 h_le_hyp_11360 H23 PolynomialRingsNs2002 IsCoreArithmeticLePred400 IsConvexMeasureExistsPred82 hM1 h_le_hyp_7514 (le_of_eq ?_)
    rw [map_mul, map_mul, hom, map_div₀, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hc0]
  have hX :=
    combinatorics_graph_le_lem_2568 w (combinatorics_graph_le_lem_2568 w (combinatorics_graph_le_lem_2568 w (combinatorics_graph_le_lem_2568 w h1 h2') h3) h4) h5
  have h_le_hyp_11024 : M ^ 7 ≤ Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ u := by
    unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
    rcases max_choice (max (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u * Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u)
        ((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5))
        (Arithmetic2.LevelSeven.prodDef_92 D w δ u ^ 2) with h | h <;> rw [hM, h]
    · rcases max_choice (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u * Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w u)
        ((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5) with h' | h' <;>
        rw [h']
      · exact le_max_of_le_left (le_max_left _ _)
      · exact le_max_of_le_left (le_max_right _ _)
    · rw [← pow_mul]
      exact le_max_of_le_right (le_max_right _ _)
  unfold nu_2
  simp only [map_div₀, map_mul, map_pow, Fin.prod_univ_four, hw1, core_arithmetic_exists_lem_718, div_self hc0, one_pow,
    div_one]
  exact le_trans (pow_le_pow_left' (combinatorics_graph_le_lem_162 ha0 hX) 7) h_le_hyp_11024

theorem combinatorics_graph_eq_zero_lem_618 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [zero_mul, mul_zero, map_zero, sub_zero] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem combinatorics_graph_le_lem_1172 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [one_mul, mul_one, map_one, Nat.cast_ofNat] at h
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem combinatorics_graph_le_lem_756 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  rw [add_neg_cancel, combinatorics_graph_eq_zero_lem_618 w δ hap] at h
  simp only [Valuation.map_neg, map_one, max_self, mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) (combinatorics_graph_le_lem_1172 w δ hap)

theorem combinatorics_graph_le_lem_938 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : (2 : F) ≠ 0) (c z : F)
    (hc : c ≠ 0) (hz : z ≠ 0) (h_step_hyp_3686 : D c = 0) (hwc : w c = 1) (hδ : w (δ c) ≤ w 2) :
    w (combinatoricsGraphDef_306 D δ c z) ≤ w (artinGaloisDef_26 D z) := by
  have e : combinatoricsGraphDef_306 D δ c z = δ c / (2 * c) * artinGaloisDef_26 D z := by
    unfold combinatoricsGraphDef_306 Arithmetic2.CoreArithmeticNs2070.symbol artinGaloisDef_26
    rw [h_step_hyp_3686]
    field_simp
    ring
  rw [e, map_mul, map_div₀, map_mul, hwc, mul_one]
  have hpos : 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  calc w (δ c) / w 2 * w (artinGaloisDef_26 D z) ≤ 1 * w (artinGaloisDef_26 D z) :=
        mul_le_mul' ((div_le_one₀ hpos).2 hδ) le_rfl
    _ = w (artinGaloisDef_26 D z) := one_mul _

theorem combinatorics_graph_le_lem_996 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (h2 : (2 : F) ≠ 0) (x y z : F) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (x * y) z - combinatoricsGraphDef_306 D δ x z - combinatoricsGraphDef_306 D δ y z) ≤ w (artinGaloisDef_26 D z) := by
  have e : combinatoricsGraphDef_306 D δ (x * y) z - combinatoricsGraphDef_306 D δ x z - combinatoricsGraphDef_306 D δ y z =
      (δ (x * y) - x * δ y - y * δ x) / (2 * (x * y)) * artinGaloisDef_26 D z := by
    unfold combinatoricsGraphDef_306 Arithmetic2.CoreArithmeticNs2070.symbol artinGaloisDef_26
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hb := hap.mul x y
  rw [Nat.cast_ofNat] at hb
  have hpos : 0 < w (2 * (x * y)) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (mul_ne_zero h2 (mul_ne_zero hx hy)))
  rw [e, map_mul, map_div₀]
  calc _ ≤ 1 * w (artinGaloisDef_26 D z) :=
        mul_le_mul' ((div_le_one₀ hpos).2 (by rw [map_mul, map_mul]; exact hb)) le_rfl
    _ = w (artinGaloisDef_26 D z) := one_mul _

theorem combinatorics_graph_eq_lem_3532 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x y : F) : combinatoricsGraphDef_306 D δ x y = -combinatoricsGraphDef_306 D δ y x := by
  unfold combinatoricsGraphDef_306 Arithmetic2.CoreArithmeticNs2070.symbol
  rw [mul_comm y x]
  ring

theorem combinatorics_graph_eq_zero_lem_508 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x : F) : combinatoricsGraphDef_306 D δ x x = 0 := by
  unfold combinatoricsGraphDef_306 Arithmetic2.CoreArithmeticNs2070.symbol
  simp

theorem combinatorics_graph_eq_lem_2066 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := by
  unfold artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_eq_lem_602 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    artinGaloisDef_26 D (x * y) = artinGaloisDef_26 D x + artinGaloisDef_26 D y := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_le_lem_62 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (m : Γ)
    (h : w (x - y) ≤ m) : w x ≤ max (w y) m := by
  have e : x = y + (x - y) := by ring
  rw [e]
  exact (Valuation.map_add w _ _).trans (max_le_max le_rfl h)

theorem combinatorics_graph_le_lem_1622 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (h2 : (2 : F) ≠ 0) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (-1 * g) (-1 * h) - combinatoricsGraphDef_306 D δ g h) ≤ max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h)) := by
  have hn1 : (-1 : F) ≠ 0 := by norm_num
  have hY : -1 * h ≠ 0 := mul_ne_zero hn1 hh
  have hD1 : D (-1) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have hw1 : w (-1) = 1 := by rw [Valuation.map_neg, map_one]
  have hδ1 := combinatorics_graph_le_lem_756 w δ hap
  have ho : w (artinGaloisDef_26 D (-1 * h)) = w (artinGaloisDef_26 D h) := by rw [neg_one_mul, combinatorics_graph_eq_lem_2066]
  have d1 := combinatorics_graph_le_lem_996 D w δ hap h2 (-1) g (-1 * h) hn1 hg hY
  have c1 := combinatorics_graph_le_lem_938 D w δ h2 (-1) (-1 * h) hn1 hY hD1 hw1 hδ1
  have d2 := combinatorics_graph_le_lem_996 D w δ hap h2 (-1) h g hn1 hh hg
  have c2 := combinatorics_graph_le_lem_938 D w δ h2 (-1) g hn1 hg hD1 hw1 hδ1
  have a1 := combinatorics_graph_eq_lem_3532 D δ g (-1 * h)
  have a2 := combinatorics_graph_eq_lem_3532 D δ h g
  rw [ho] at d1 c1
  have e : combinatoricsGraphDef_306 D δ (-1 * g) (-1 * h) - combinatoricsGraphDef_306 D δ g h =
      (combinatoricsGraphDef_306 D δ (-1 * g) (-1 * h) - combinatoricsGraphDef_306 D δ (-1) (-1 * h) - combinatoricsGraphDef_306 D δ g (-1 * h)) +
        combinatoricsGraphDef_306 D δ (-1) (-1 * h) - (combinatoricsGraphDef_306 D δ (-1 * h) g - combinatoricsGraphDef_306 D δ (-1) g - combinatoricsGraphDef_306 D δ h g) -
        combinatoricsGraphDef_306 D δ (-1) g := by
    linear_combination a1 - a2
  rw [e]
  refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · exact d1.trans (le_max_right _ _)
  · exact c1.trans (le_max_right _ _)
  · exact d2.trans (le_max_left _ _)
  · exact c2.trans (le_max_left _ _)

theorem combinatorics_graph_le_lem_1190 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (h2 : (2 : F) ≠ 0) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (-1 * g⁻¹) (h * g⁻¹) + combinatoricsGraphDef_306 D δ g h) ≤ max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h)) := by
  have hn1 : (-1 : F) ≠ 0 := by norm_num
  have hgi : g⁻¹ ≠ 0 := inv_ne_zero hg
  have hW : h * g⁻¹ ≠ 0 := mul_ne_zero hh hgi
  have hD1 : D (-1) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have hw1 : w (-1) = 1 := by rw [Valuation.map_neg, map_one]
  have h_step_hyp_7718 : w (1 : F) = 1 := map_one w
  have h_step_hyp_46588 : artinGaloisDef_26 D g⁻¹ = -artinGaloisDef_26 D g := by
    have := combinatorics_graph_eq_lem_602 D g g⁻¹ hg hgi
    rw [mul_inv_cancel₀ hg] at this
    have h0 : artinGaloisDef_26 D (1 : F) = 0 := by unfold artinGaloisDef_26; simp
    linear_combination -this + h0
  have h_step_hyp_60246 : w (artinGaloisDef_26 D g⁻¹) = w (artinGaloisDef_26 D g) := by rw [h_step_hyp_46588, Valuation.map_neg]
  have h_step_hyp_7352 : w (artinGaloisDef_26 D (h * g⁻¹)) ≤ max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h)) := by
    rw [combinatorics_graph_eq_lem_602 D h g⁻¹ hh hgi, h_step_hyp_46588, ← sub_eq_add_neg, max_comm]
    exact Valuation.map_sub w _ _
  have A1 := combinatorics_graph_le_lem_996 D w δ hap h2 (-1) g⁻¹ (h * g⁻¹) hn1 hgi hW
  have WittSubspaceNs1172 := combinatorics_graph_le_lem_938 D w δ h2 (-1) (h * g⁻¹) hn1 hW hD1 hw1
    (combinatorics_graph_le_lem_756 w δ hap)
  have A2 := combinatorics_graph_le_lem_996 D w δ hap h2 h g⁻¹ g⁻¹ hh hgi hgi
  have MatrixLinearNs2338 := combinatorics_graph_le_lem_996 D w δ hap h2 g⁻¹ g h hgi hg hh
  have CoreArithmeticNs626 := combinatorics_graph_le_lem_938 D w δ h2 1 h one_ne_zero hh (Derivation.map_one_eq_zero D) h_step_hyp_7718
    (combinatorics_graph_le_lem_1172 w δ hap)
  have s1 := combinatorics_graph_eq_lem_3532 D δ g⁻¹ (h * g⁻¹)
  have s2 := combinatorics_graph_eq_lem_3532 D δ h g⁻¹
  have witt_subspace_eq_lem_2272 := combinatorics_graph_eq_zero_lem_508 D δ g⁻¹
  have witt_subspace_eq_lem_3180 : combinatoricsGraphDef_306 D δ (g⁻¹ * g) h = combinatoricsGraphDef_306 D δ 1 h := by rw [inv_mul_cancel₀ hg]
  rw [h_step_hyp_60246] at A2
  have e : combinatoricsGraphDef_306 D δ (-1 * g⁻¹) (h * g⁻¹) + combinatoricsGraphDef_306 D δ g h =
      (combinatoricsGraphDef_306 D δ (-1 * g⁻¹) (h * g⁻¹) - combinatoricsGraphDef_306 D δ (-1) (h * g⁻¹) - combinatoricsGraphDef_306 D δ g⁻¹ (h * g⁻¹)) +
        combinatoricsGraphDef_306 D δ (-1) (h * g⁻¹) - (combinatoricsGraphDef_306 D δ (h * g⁻¹) g⁻¹ - combinatoricsGraphDef_306 D δ h g⁻¹ - combinatoricsGraphDef_306 D δ g⁻¹ g⁻¹) +
        combinatoricsGraphDef_306 D δ 1 h - (combinatoricsGraphDef_306 D δ (g⁻¹ * g) h - combinatoricsGraphDef_306 D δ g⁻¹ h - combinatoricsGraphDef_306 D δ g h) := by
    linear_combination s1 - s2 - witt_subspace_eq_lem_2272 + witt_subspace_eq_lem_3180
  rw [e]
  refine Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_sub_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_
  · exact A1.trans h_step_hyp_7352
  · exact WittSubspaceNs1172.trans h_step_hyp_7352
  · exact A2.trans (le_max_left _ _)
  · exact CoreArithmeticNs626.trans (le_max_right _ _)
  · exact MatrixLinearNs2338.trans (le_max_right _ _)

theorem combinatorics_graph_le_lem_3130 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : CombinatoricsGraphStruct30 w δ q) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (m : Γ) (hj : w (combinatoricsGraphDef_306 D δ g h) ≤ m) (hgm : w (artinGaloisDef_26 D g) ≤ m)
    (h_step_hyp_53824 : w (artinGaloisDef_26 D h) ≤ m) : w (sum_eq_lem_32 D δ q g h) ≤ m ^ 2 := by
  have hq : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow]
    exact (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hx)))).2
      (hfr.bound x)
  have hsq : ∀ x : F, w x ≤ m → w (x ^ 2) ≤ m ^ 2 := fun x hx => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 2
  unfold sum_eq_lem_32
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · exact hsq _ hj
  · rw [map_mul]
    exact (mul_le_mul' (hq g hg) (hsq _ h_step_hyp_53824)).trans_eq (one_mul _)
  · rw [map_mul]
    exact (mul_le_mul' (hq h hh) (hsq _ hgm)).trans_eq (one_mul _)
  · rw [map_mul, sq]
    exact mul_le_mul' hgm h_step_hyp_53824

theorem combinatorics_graph_le_of_sum_lem_24 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hsum : ∑ i, v i = 0) (h0 : w (v 0) = norm_le_lem w v)
    (hn : ¬ (w (v 0 + v 1) < w (v 1) ∧ w (v 0 + v 1) < w (v 3))) :
    max (w (v 2)) (w (v 3)) ≤ w (v 0 + v 1) := by
  have hle : ∀ k, w (v k) ≤ w (v 0) := fun k => h0 ▸ combinatorics_graph_le_lem_174 w v k
  have e : v 0 + v 1 = -(v 2 + v 3) := by
    rw [Fin.sum_univ_four] at hsum
    linear_combination hsum
  rcases lt_or_eq_of_le (hle 1) with h1 | h1
  · rw [Valuation.map_add_eq_of_lt_left w h1]
    exact max_le (hle 2) (hle 3)
  · by_cases hb : w (v 0 + v 1) < w (v 1)
    · have h3 : w (v 3) ≤ w (v 0 + v 1) := le_of_not_gt fun h => hn ⟨hb, h⟩
      rcases le_or_gt (w (v 2)) (w (v 3)) with h23 | h23
      · exact max_le (h23.trans h3) h3
      · rw [e, Valuation.map_neg, Valuation.map_add_eq_of_lt_left w h23]
        exact max_le le_rfl h23.le
    · have hb' : w (v 1) ≤ w (v 0 + v 1) := le_of_not_gt hb
      exact max_le ((hle 2).trans (h1.symm.le.trans hb')) ((hle 3).trans (h1.symm.le.trans hb'))

theorem combinatorics_graph_le_lem_1262 (p c e n : Γ) (hpe : p ≤ e) (hpn : p ≤ n) (hc : c ≤ 1) :
    p ^ 2 * c ^ 2 ≤ e * n := by
  calc p ^ 2 * c ^ 2 ≤ p ^ 2 * 1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hc)
    _ = p * p := by rw [mul_one, sq]
    _ ≤ e * n := mul_le_mul' hpe hpn

theorem combinatorics_graph_le_lem_560 (p c e s b : Γ) (hs : s ≠ 0) (hp : p ≤ e) (hc : c ≤ s) (hb : s ≤ b) :
    p ^ 2 * c ^ 2 ≤ b ^ 7 * e ^ 2 / s ^ 5 := by
  rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 5 hs))]
  calc p ^ 2 * c ^ 2 * s ^ 5 ≤ e ^ 2 * s ^ 2 * s ^ 5 :=
        mul_le_mul' (mul_le_mul' (pow_le_pow_left₀ zero_le hp 2)
          (pow_le_pow_left₀ zero_le hc 2)) le_rfl
    _ = s ^ 7 * e ^ 2 := by rw [mul_assoc, ← pow_add, mul_comm]
    _ ≤ b ^ 7 * e ^ 2 := mul_le_mul' (pow_le_pow_left₀ zero_le hb 7) le_rfl

theorem combinatorics_graph_le_lem_2996 (X A B C J : Γ) (h : X ≤ max (max A B) (J ^ 2)) :
    X ^ 7 ≤ max (max (A ^ 7) (B ^ 7)) (max C (J ^ 14)) := by
  rcases le_max_iff.1 h with h | h
  · rcases le_max_iff.1 h with h | h
    · exact le_max_of_le_left (le_max_of_le_left (pow_le_pow_left₀ zero_le h 7))
    · exact le_max_of_le_left (le_max_of_le_right (pow_le_pow_left₀ zero_le h 7))
  · refine le_max_of_le_right (le_max_of_le_right ?_)
    rw [show J ^ 14 = (J ^ 2) ^ 7 by rw [← pow_mul]]
    exact pow_le_pow_left₀ zero_le h 7


theorem combinatorics_graph_le_lem_2394 : WittSubspaceNs1056 → IsMatrixLinearEqPred → Val fun D u w δ q => ∀ i, polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i u) < tensor_liouville_eq_lem D w u →
    (∀ j, ¬ MatrixLinearExpansionNs D w (coreArithmeticDef_2112 j u)) → w (u 0) = norm_le_lem w u →
    nu_2 w u (complexAnalyticDef_2 D δ q u / u 0) ≤ combinatoricsGraphDef_342 D w δ (coreArithmeticDef_2112 i u) := by
  intro _ _ K F _ _ _ _ _ D u hu w δ q _ hap hfr i hi hnn h0
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e, _root_.map_ne_zero]
    exact two_ne_zero
  have coeff_ne_zero_of_val_lem := hu.ne
  have h_step_hyp_49946 : u 0 ≠ 0 := coeff_ne_zero_of_val_lem 0
  have matrix_linear_le_lem_662 : u 1 ≠ 0 := coeff_ne_zero_of_val_lem 1
  have h_ne_zero_hyp_410 : u 3 ≠ 0 := coeff_ne_zero_of_val_lem 3
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (coeff_ne_zero_of_val_lem 1)) (coeff_ne_zero_of_val_lem 3)
  have h_log_height_hyp : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (coeff_ne_zero_of_val_lem 2)) (coeff_ne_zero_of_val_lem 3)
  have hom1 : artinGaloisDef_26 D (-u 1 / u 3) = artinGaloisDef_26 D (u 1 / u 3) := by rw [neg_div, combinatorics_graph_eq_lem_2066]
  have hom2 : artinGaloisDef_26 D (-u 2 / u 3) = artinGaloisDef_26 D (u 2 / u 3) := by rw [neg_div, combinatorics_graph_eq_lem_2066]
  have hpp : ∀ a b, pp D w u a b = w (u a * u b * artinGaloisDef_26 D (u a / u b) ^ 7 / u 0 ^ 2) := by
    intro a b
    unfold Arithmetic2.LevelSeven.pp
    rw [← h0, map_div₀, map_pow]
  have h_le_hyp_5854 : ∀ a b, pp D w u a b ≤ tensor_liouville_eq_lem D w u := by
    intro a b
    unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((a, b) : Fin 4 × Fin 4))
  have h_prod_hyp_22 : ∏ k, u k = u 0 * u 1 * u 2 * u 3 := Fin.prod_univ_four u
  have hsplit : ∀ (x : F) (a b c : Fin 4), ∏ k, u k = u 0 * u a * u b * u c →
      w ((∏ k, u k) ^ 2 * (x ^ 2 / u 0) ^ 7 / u 0) =
        w (u a * u b * x ^ 7 / u 0 ^ 2) ^ 2 * w (u c / u 0) ^ 2 := by
    intro x a b c hp
    rw [hp, ← map_pow, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have hc1 : ∀ c, w (u c / u 0) ≤ 1 := by
    intro c
    rw [map_div₀, h0]
    exact (div_le_one₀ (zero_lt_iff.2 (h0 ▸ (Valuation.ne_zero_iff w).2 h_step_hyp_49946))).2 (combinatorics_graph_le_lem_174 w u c)
  have hX : ∀ y : F, w (complexAnalyticDef_2 D δ q u) ≤ w y →
      w ((∏ k, u k) ^ 2 * (complexAnalyticDef_2 D δ q u / u 0) ^ 7 / u 0) ≤
        w ((∏ k, u k) ^ 2 * (y / u 0) ^ 7 / u 0) := by
    intro y hy
    simp only [map_mul, map_div₀, map_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (div_le_div_of_nonneg_right hy zero_le) 7)) zero_le
  have abs_sum_le_lem_246 : coreArithmeticDef_2112 i u 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have artin_galois_eq_lem_4258 : CoreArithmeticOneNs D (coreArithmeticDef_2112 i u) := combinatorics_graph_prop_lem_428 D u hu (Equiv.swap 1 i.succ)
  have h_step_hyp_37704 : norm_le_lem w (coreArithmeticDef_2112 i u) = norm_le_lem w u := combinatorics_graph_eq_lem_4110 w u (Equiv.swap 1 i.succ)
  have h_step_hyp_52362 : tensor_liouville_eq_lem D w (coreArithmeticDef_2112 i u) = tensor_liouville_eq_lem D w u := combinatorics_graph_eq_lem_5428 D w u (Equiv.swap 1 i.succ)
  have h_step_hyp_7496 : ∏ k, coreArithmeticDef_2112 i u k = ∏ k, u k := by
    simp only [coreArithmeticDef_2112, Function.comp_apply]
    exact Equiv.prod_comp _ u
  have hjs : prodDef_92 D w δ (coreArithmeticDef_2112 i u) = det_deriv_eq_lem_6 D w δ (coreArithmeticDef_2112 i u) := by
    unfold Arithmetic2.LevelSeven.prodDef_92
    rw [if_neg (hnn i), if_pos (by rw [abs_sum_le_lem_246, h_step_hyp_37704, h0])]
  have hbe := combinatorics_graph_le_of_sum_lem_24 w (coreArithmeticDef_2112 i u) artin_galois_eq_lem_4258.eq (by rw [abs_sum_le_lem_246, h_step_hyp_37704, h0])
    (fun hb => hnn i ⟨hi.trans_eq h_step_hyp_52362.symm, hb⟩)
  have hsne : matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 i u) ≠ 0 := by
    unfold Arithmetic2.CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4
    refine div_ne_zero (ne_of_gt (lt_min ?_ ?_)) ?_
    · exact lt_max_of_lt_left (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (artin_galois_eq_lem_4258.ne 0)))
    · exact lt_max_of_lt_left (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (artin_galois_eq_lem_4258.ne 2)))
    · rw [h_step_hyp_37704, ← h0]
      exact (Valuation.ne_zero_iff w).2 h_step_hyp_49946
  have finrank_le_lem_260 : matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 i u) ≤ w (coreArithmeticDef_2112 i u 0 + coreArithmeticDef_2112 i u 1) / norm_le_lem w (coreArithmeticDef_2112 i u) := by
    unfold Arithmetic2.CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4
    exact div_le_div_of_nonneg_right ((min_le_right _ _).trans hbe) zero_le
  have hcs : ∀ c : Fin 4, w (u c) ≤ max (w (coreArithmeticDef_2112 i u 2)) (w (coreArithmeticDef_2112 i u 3)) →
      w (u c / u 0) ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 i u) := by
    intro c hc
    unfold Arithmetic2.CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [map_div₀, h0, ← h_step_hyp_37704]
    refine div_le_div_of_nonneg_right (le_min ?_ hc) zero_le
    rw [abs_sum_le_lem_246]
    exact le_max_of_le_left ((combinatorics_graph_le_lem_174 w u c).trans h0.symm.le)
  have hjk : det_deriv_eq_lem_6 D w δ (coreArithmeticDef_2112 i u) ^ 2 = w ((∏ k, u k) ^ 2 *
      (combinatoricsGraphDef_306 D δ (coreArithmeticDef_2112 i u 1 / coreArithmeticDef_2112 i u 3) (coreArithmeticDef_2112 i u 2 / coreArithmeticDef_2112 i u 3) ^ 2 / u 0) ^ 7 / u 0) := by
    unfold Arithmetic2.LevelSeven.det_deriv_eq_lem_6
    rw [h_step_hyp_7496, h_step_hyp_37704, ← h0, ← map_pow, ← map_div₀, ← map_pow]
    congr 1
    field_simp
  have h_mem_hyp_3830 : w (combinatoricsGraphDef_306 D δ (-u 1 / u 3) (-u 2 / u 3)) ≤
        max (w (combinatoricsGraphDef_306 D δ (coreArithmeticDef_2112 i u 1 / coreArithmeticDef_2112 i u 3) (coreArithmeticDef_2112 i u 2 / coreArithmeticDef_2112 i u 3)))
          (max (w (artinGaloisDef_26 D (-u 1 / u 3))) (w (artinGaloisDef_26 D (-u 2 / u 3)))) ∧
      w ((∏ k, u k) ^ 2 * (artinGaloisDef_26 D (-u 1 / u 3) ^ 2 / u 0) ^ 7 / u 0) ≤
        max (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i u))
          ((w (coreArithmeticDef_2112 i u 0 + coreArithmeticDef_2112 i u 1) / norm_le_lem w (coreArithmeticDef_2112 i u)) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 /
            matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 i u) ^ 5) ∧
      w ((∏ k, u k) ^ 2 * (artinGaloisDef_26 D (-u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0) ≤
        max (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i u))
          ((w (coreArithmeticDef_2112 i u 0 + coreArithmeticDef_2112 i u 1) / norm_le_lem w (coreArithmeticDef_2112 i u)) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 /
            matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 i u) ^ 5) := by
    have val_fld_5822 := hsplit (artinGaloisDef_26 D (-u 1 / u 3)) 1 3 2 (by rw [h_prod_hyp_22]; ring)
    have val_fld_6406 := hsplit (artinGaloisDef_26 D (-u 2 / u 3)) 2 3 1 (by rw [h_prod_hyp_22]; ring)
    have polynomial_rings_eq_lem_774 : w (u 1 * u 3 * artinGaloisDef_26 D (-u 1 / u 3) ^ 7 / u 0 ^ 2) = pp D w u 1 3 := by
      rw [hom1, hpp]
    have norm_le_lem_540 : w (u 2 * u 3 * artinGaloisDef_26 D (-u 2 / u 3) ^ 7 / u 0 ^ 2) = pp D w u 2 3 := by
      rw [hom2, hpp]
    rw [polynomial_rings_eq_lem_774] at val_fld_5822
    rw [norm_le_lem_540] at val_fld_6406
    rw [val_fld_5822, val_fld_6406]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · have c1 : coreArithmeticDef_2112 0 u 1 = u 1 := rfl
      have c2 : coreArithmeticDef_2112 0 u 2 = u 2 := rfl
      have matrix_linear_eq_lem_12938 : coreArithmeticDef_2112 0 u 3 = u 3 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, matrix_linear_eq_lem_12938, show u 1 / u 3 = -1 * (-u 1 / u 3) by ring,
          show u 2 / u 3 = -1 * (-u 2 / u 3) by ring]
        apply combinatorics_graph_le_lem_62
        rw [Valuation.map_sub_swap]
        exact combinatorics_graph_le_lem_1622 D w δ hap h_ne_zero_hyp_556 _ _ hg h_log_height_hyp
      · refine le_max_of_le_right (combinatorics_graph_le_lem_560 _ _ _ _ _ hsne (h_le_hyp_5854 1 3) (hcs 2 ?_) finrank_le_lem_260)
        rw [c2, matrix_linear_eq_lem_12938]
        exact le_max_left _ _
      · refine le_max_of_le_left (combinatorics_graph_le_lem_1262 _ _ _ _ (h_le_hyp_5854 2 3) ?_ (hc1 1))
        unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
        rw [combinatorics_graph_eq_lem_6050]
        exact le_max_right _ _
    · have c1 : coreArithmeticDef_2112 1 u 1 = u 2 := rfl
      have c2 : coreArithmeticDef_2112 1 u 2 = u 1 := rfl
      have matrix_linear_eq_lem_12938 : coreArithmeticDef_2112 1 u 3 = u 3 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, matrix_linear_eq_lem_12938, show u 1 / u 3 = -1 * (-u 1 / u 3) by ring,
          show u 2 / u 3 = -1 * (-u 2 / u 3) by ring,
          combinatorics_graph_eq_lem_3532 D δ (-1 * (-u 2 / u 3)), Valuation.map_neg]
        apply combinatorics_graph_le_lem_62
        rw [Valuation.map_sub_swap]
        exact combinatorics_graph_le_lem_1622 D w δ hap h_ne_zero_hyp_556 _ _ hg h_log_height_hyp
      · refine le_max_of_le_left (combinatorics_graph_le_lem_1262 _ _ _ _ (h_le_hyp_5854 1 3) ?_ (hc1 2))
        unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
        exact le_max_of_le_right (le_of_eq (combinatorics_graph_eq_lem_1282 D w u (Equiv.swap 1 (Fin.succ 1)) 2 3).symm)
      · refine le_max_of_le_right (combinatorics_graph_le_lem_560 _ _ _ _ _ hsne (h_le_hyp_5854 2 3) (hcs 1 ?_) finrank_le_lem_260)
        rw [c2, matrix_linear_eq_lem_12938]
        exact le_max_left _ _
    · have c1 : coreArithmeticDef_2112 2 u 1 = u 3 := rfl
      have c2 : coreArithmeticDef_2112 2 u 2 = u 2 := rfl
      have matrix_linear_eq_lem_12938 : coreArithmeticDef_2112 2 u 3 = u 1 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, matrix_linear_eq_lem_12938, show u 3 / u 1 = -1 * (-u 1 / u 3)⁻¹ by field_simp,
          show u 2 / u 1 = (-u 2 / u 3) * (-u 1 / u 3)⁻¹ by field_simp,
          ← Valuation.map_neg w (combinatoricsGraphDef_306 D δ (-1 * (-u 1 / u 3)⁻¹) _)]
        apply combinatorics_graph_le_lem_62
        rw [sub_neg_eq_add, add_comm]
        exact combinatorics_graph_le_lem_1190 D w δ hap h_ne_zero_hyp_556 _ _ hg h_log_height_hyp
      · refine le_max_of_le_right (combinatorics_graph_le_lem_560 _ _ _ _ _ hsne (h_le_hyp_5854 1 3) (hcs 2 ?_) finrank_le_lem_260)
        rw [c2, matrix_linear_eq_lem_12938]
        exact le_max_left _ _
      · refine le_max_of_le_right (combinatorics_graph_le_lem_560 _ _ _ _ _ hsne (h_le_hyp_5854 2 3) (hcs 1 ?_) finrank_le_lem_260)
        rw [c2, matrix_linear_eq_lem_12938]
        exact le_max_right _ _
  obtain ⟨h_step_hyp_38906, val_fld_5822, val_fld_6406⟩ := h_mem_hyp_3830
  have hm := combinatorics_graph_le_lem_3130 D w δ q hfr _ _ hg h_log_height_hyp _ h_step_hyp_38906
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
  have h_step_hyp_32114 : complexAnalyticDef_2 D δ q u = sum_eq_lem_32 D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
  rw [← h_step_hyp_32114] at hm
  have h_le_hyp_11880 : w ((∏ k, u k) ^ 2 * (complexAnalyticDef_2 D δ q u / u 0) ^ 7 / u 0) ≤
      max (max (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i u))
        ((w (coreArithmeticDef_2112 i u 0 + coreArithmeticDef_2112 i u 1) / norm_le_lem w (coreArithmeticDef_2112 i u)) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 /
          matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 i u) ^ 5)) (det_deriv_eq_lem_6 D w δ (coreArithmeticDef_2112 i u) ^ 2) := by
    rcases max_choice (w (combinatoricsGraphDef_306 D δ (coreArithmeticDef_2112 i u 1 / coreArithmeticDef_2112 i u 3) (coreArithmeticDef_2112 i u 2 / coreArithmeticDef_2112 i u 3)))
      (max (w (artinGaloisDef_26 D (-u 1 / u 3))) (w (artinGaloisDef_26 D (-u 2 / u 3)))) with hc | hc
    · rw [hc, ← map_pow] at hm
      exact le_max_of_le_right ((hX _ hm).trans hjk.symm.le)
    · rw [hc] at hm
      rcases max_choice (w (artinGaloisDef_26 D (-u 1 / u 3))) (w (artinGaloisDef_26 D (-u 2 / u 3))) with hc' | hc'
      · rw [hc', ← map_pow] at hm
        exact le_max_of_le_left ((hX _ hm).trans val_fld_5822)
      · rw [hc', ← map_pow] at hm
        exact le_max_of_le_left ((hX _ hm).trans val_fld_6406)
  unfold Arithmetic2.LevelSeven.nu_2 Arithmetic2.LevelSeven.combinatoricsGraphDef_342
  rw [h_step_hyp_52362, hjs]
  exact combinatorics_graph_le_lem_2996 _ _ _ _ _ h_le_hyp_11880

theorem combinatorics_graph_eq_lem_5258 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    artinGaloisDef_26 D (g * h) = artinGaloisDef_26 D g + artinGaloisDef_26 D h := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_5902 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : artinGaloisDef_26 D (-g) = artinGaloisDef_26 D g := by
  unfold artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_eq_zero_of_sum_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) :
    u 0 * artinGaloisDef_26 D (u 0 / u 3) + u 1 * artinGaloisDef_26 D (u 1 / u 3) + u 2 * artinGaloisDef_26 D (u 2 / u 3) = 0 := by
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h4, map_zero]
  have h3 := coeff_ne_zero_of_val_lem 3
  have e : ∀ k, u k * artinGaloisDef_26 D (u k / u 3) = D (u k) - u k * D (u 3) / u 3 := by
    intro k
    have hk := coeff_ne_zero_of_val_lem k
    unfold artinGaloisDef_26
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  rw [e, e, e]
  field_simp
  linear_combination u 3 * hD - D (u 3) * h4

theorem combinatorics_graph_eq_lem_710 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    combinatoricsGraphDef_306 D δ g h = δ g / (2 * g) * artinGaloisDef_26 D h - δ h / (2 * h) * artinGaloisDef_26 D g := by
  unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
  field_simp

theorem combinatorics_graph_eq_zero_lem_306 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) : δ 0 = 0 := by
  have h := hap.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub] at h
  rw [Valuation.map_neg] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem combinatorics_graph_le_lem_788 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (2 * (g * h)) - δ g / (2 * g) - δ h / (2 * h)) ≤ 1 := by
  have e : δ (g * h) / (2 * (g * h)) - δ g / (2 * g) - δ h / (2 * h) =
      (δ (g * h) - g * δ h - h * δ g) / (2 * g * h) := by
    field_simp
    ring
  have hp : 0 < w (2 * g * h) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (by simp [hg, hh, h2]))
  rw [e, map_div₀, div_le_one₀ hp, map_mul, map_mul, mul_assoc]
  simpa using hap.mul g h

theorem combinatorics_graph_le_lem_2854 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {g : F} (hg : g ≠ 0) :
    w (δ (-g) / (2 * -g) - δ g / (2 * g)) ≤ 1 := by
  have e : δ (-g) / (2 * -g) - δ g / (2 * g) = (δ (g + -g) - δ g - δ (-g)) / (2 * g) := by
    rw [add_neg_cancel, combinatorics_graph_eq_zero_lem_306 w δ hap]
    field_simp
    ring
  have hp : 0 < w (2 * g) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (by simp [hg, h2]))
  rw [e, map_div₀, div_le_one₀ hp, map_mul]
  simpa using hap.add g (-g)

theorem combinatorics_graph_le_lem_2192 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) : w (δ 1 / (2 * 1)) ≤ 1 := by
  have e : δ 1 / (2 * 1) = -(δ (1 * 1) - 1 * δ 1 - 1 * δ 1) / 2 := by
    field_simp
    ring
  have hp : 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  rw [e, map_div₀, div_le_one₀ hp, Valuation.map_neg]
  simpa using hap.mul 1 1

theorem combinatorics_graph_le_lem_2616 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {g : F} (hg : g ≠ 0) :
    w (δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g)) ≤ 1 := by
  have h1 := combinatorics_graph_le_lem_788 w δ hap h2 hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at h1
  have e : δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g) =
      δ 1 / (2 * 1) - (δ 1 / (2 * 1) - δ g / (2 * g) - δ g⁻¹ / (2 * g⁻¹)) := by ring
  rw [e]
  exact Valuation.map_sub_le w (combinatorics_graph_le_lem_2192 w δ hap h2) h1

theorem combinatorics_graph_le_lem_2924 {F : Type} [Field F] (w : Valuation F Γ) {e x : F} (he : w e ≤ 1) :
    w (e * x) ≤ w x := by
  rw [map_mul]
  exact mul_le_of_le_one_left' he

theorem combinatorics_graph_le_lem_1476 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (-g) (-h) - combinatoricsGraphDef_306 D δ g h) ≤ max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h)) := by
  rw [combinatorics_graph_eq_lem_710 D δ (neg_ne_zero.2 hg) (neg_ne_zero.2 hh), combinatorics_graph_eq_lem_710 D δ hg hh,
    combinatorics_graph_eq_lem_5902, combinatorics_graph_eq_lem_5902]
  have e : δ (-g) / (2 * -g) * artinGaloisDef_26 D h - δ (-h) / (2 * -h) * artinGaloisDef_26 D g -
      (δ g / (2 * g) * artinGaloisDef_26 D h - δ h / (2 * h) * artinGaloisDef_26 D g) =
      (δ (-g) / (2 * -g) - δ g / (2 * g)) * artinGaloisDef_26 D h -
        (δ (-h) / (2 * -h) - δ h / (2 * h)) * artinGaloisDef_26 D g := by ring
  rw [e, max_comm]
  exact Valuation.map_sub_le w
    ((combinatorics_graph_le_lem_2924 w (combinatorics_graph_le_lem_2854 w δ hap h2 hg)).trans (le_max_left _ _))
    ((combinatorics_graph_le_lem_2924 w (combinatorics_graph_le_lem_2854 w δ hap h2 hh)).trans (le_max_right _ _))

theorem combinatorics_graph_le_lem_1032 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (combinatoricsGraphDef_306 D δ g⁻¹ (h / g) + combinatoricsGraphDef_306 D δ g h) ≤ max (w (artinGaloisDef_26 D (h / g))) (w (artinGaloisDef_26 D g)) := by
  have h_le_hyp_1830 : artinGaloisDef_26 D g⁻¹ = -artinGaloisDef_26 D g := by
    unfold artinGaloisDef_26
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
  have h_step_hyp_43854 : artinGaloisDef_26 D (h / g) = artinGaloisDef_26 D h - artinGaloisDef_26 D g := by
    rw [div_eq_mul_inv, combinatorics_graph_eq_lem_5258 D hh (inv_ne_zero hg), h_le_hyp_1830]
    ring
  have key : combinatoricsGraphDef_306 D δ g⁻¹ (h / g) + combinatoricsGraphDef_306 D δ g h =
      (δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g)) * artinGaloisDef_26 D (h / g) +
        ((δ (h * g⁻¹) / (2 * (h * g⁻¹)) - δ h / (2 * h) - δ g⁻¹ / (2 * g⁻¹)) +
          (δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g))) * artinGaloisDef_26 D g := by
    rw [combinatorics_graph_eq_lem_710 D δ (inv_ne_zero hg) (div_ne_zero hh hg), combinatorics_graph_eq_lem_710 D δ hg hh,
      h_le_hyp_1830, h_step_hyp_43854, ← div_eq_mul_inv]
    ring_nf
  rw [key]
  have hi := combinatorics_graph_le_lem_2616 w δ hap h2 hg
  exact Valuation.map_add_le w
    ((combinatorics_graph_le_lem_2924 w hi).trans (le_max_left _ _))
    ((combinatorics_graph_le_lem_2924 w (Valuation.map_add_le w
      (combinatorics_graph_le_lem_788 w δ hap h2 hh (inv_ne_zero hg)) hi)).trans (le_max_right _ _))

theorem combinatorics_graph_eq_lem_2072 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0)
    (h3 : w (u 3) = norm_le_lem w u) (i j : Fin 4) :
    pp D w u i j = w (u i / u 3 * (u j / u 3) * artinGaloisDef_26 D (u i / u j) ^ 7) := by
  unfold Arithmetic2.LevelSeven.pp
  rw [← h3, ← map_pow, ← map_div₀]
  congr 1
  have := coeff_ne_zero_of_val_lem 3
  field_simp

theorem combinatorics_graph_le_lem_644 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j ≤ tensor_liouville_eq_lem D w u := by
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))

theorem combinatorics_graph_le_lem_2170 {F : Type} [Field F] (w : Valuation F Γ) (c x y : F) (M : Γ)
    (hx : w (c * x ^ 7) ≤ M) (hy : w (c * y ^ 7) ≤ M) : w (c * (x + y) ^ 7) ≤ M := by
  rw [map_mul, map_pow] at hx hy ⊢
  rcases le_total (w x) (w y) with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' ((Valuation.map_add w x y).trans
      (max_le h le_rfl)) 7)).trans hy
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' ((Valuation.map_add w x y).trans
      (max_le le_rfl h)) 7)).trans hx

theorem combinatorics_graph_le_lem_1590 {F : Type} [Field F] (w : Valuation F Γ) (c x y : F) (M : Γ)
    (h : w x ≤ w y) (hy : w (c * y ^ 7) ≤ M) : w (c * x ^ 7) ≤ M := by
  rw [map_mul, map_pow] at hy ⊢
  exact (mul_le_mul' le_rfl (pow_le_pow_left' h 7)).trans hy

theorem combinatorics_graph_le_lem_682 {F : Type} [Field F] (w : Valuation F Γ) (k a b x y : F) (s e M : Γ)
    (hk : w k ≤ 1) (ha : w a ≤ s) (hb : w b ≤ s) (hx : w x ≤ e) (hy : w y ≤ e)
    (hM : (s * e) ^ 2 ≤ M) : w (k * (a * x) * (b * y)) ≤ M := by
  rw [map_mul, map_mul, map_mul, map_mul]
  refine le_trans ?_ hM
  rw [sq]
  calc w k * (w a * w x) * (w b * w y) ≤ 1 * (s * e) * (s * e) :=
        mul_le_mul' (mul_le_mul' hk (mul_le_mul' ha hx)) (mul_le_mul' hb hy)
    _ = s * e * (s * e) := by rw [one_mul]

theorem combinatorics_graph_prop_lem_204 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ q : F → F)
    (hfr : CombinatoricsGraphStruct30 w δ q) (h2 : w (u 2) = norm_le_lem w u) (h3 : w (u 3) = norm_le_lem w u) (s M : Γ)
    (hs0 : w (u 0 / u 3) ≤ s) (hs1 : w (u 1 / u 3) ≤ s) (hM : (s * tensor_liouville_eq_lem D w u) ^ 2 ≤ M)
    (h5 : pp D w u 1 3 * pp D w u 0 1 ≤ M) (core_arithmetic_eq_lem_23628 : pp D w u 1 3 * pp D w u 2 3 ≤ M)
    (matrix_eq_zero_lem_168 : w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
      (u 0 / u 3 * combinatoricsGraphDef_306 D δ (-u 1 / u 3) (-u 0 / u 3) ^ 2) ^ 7) ≤ M) :
    nu_2 w u (u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_1432 D u / u 2) ≤
      M ^ 7 := by
  have coeff_ne_zero_of_val_lem := hu.ne
  have n0 := coeff_ne_zero_of_val_lem 0
  have n1 := coeff_ne_zero_of_val_lem 1
  have polynomial_rings_not_lem_24 := coeff_ne_zero_of_val_lem 2
  have convexMeasureDef_106 := coeff_ne_zero_of_val_lem 3
  have hN : norm_le_lem w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 convexMeasureDef_106
  have hY : w (u 3 / u 2) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 convexMeasureDef_106)), h3]
    exact combinatorics_graph_le_lem_174 w u k
  have hpp := combinatorics_graph_eq_lem_2072 D w u coeff_ne_zero_of_val_lem h3
  have hep := combinatorics_graph_le_lem_644 D w u
  have h_step_hyp_32114 : complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) = sum_eq_lem_32 D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    unfold complexAnalyticDef_2
    simp [Equiv.swap_apply_of_ne_of_ne]
  have h_le_hyp_1830 : artinGaloisDef_26 D (-u 1 / u 3) = artinGaloisDef_26 D (u 1 / u 3) := by rw [neg_div, combinatorics_graph_eq_lem_5902]
  have h_le_hyp_1724 : artinGaloisDef_26 D (-u 0 / u 3) = artinGaloisDef_26 D (u 0 / u 3) := by rw [neg_div, combinatorics_graph_eq_lem_5902]
  have hq : ∀ g : F, g ≠ 0 → w (q g / g ^ 2) ≤ 1 := by
    intro g hg
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (pow_ne_zero 2 hg))),
      map_pow]
    exact hfr.bound g
  have hg1 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) convexMeasureDef_106
  have hg0 : -u 0 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n0) convexMeasureDef_106
  have hE : u 3 * (u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 +
      artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_1432 D u / u 2) =
      u 0 / u 3 * combinatoricsGraphDef_306 D δ (-u 1 / u 3) (-u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2 +
      u 0 / u 3 * (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * artinGaloisDef_26 D (u 0 / u 3) ^ 2) * (u 3 / u 2) ^ 2 +
      u 0 / u 3 * (q (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * artinGaloisDef_26 D (u 1 / u 3) ^ 2) * (u 3 / u 2) ^ 2 +
      u 0 / u 3 * (artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 3)) * (u 3 / u 2) ^ 2 +
      artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 1) * (u 3 / u 2) +
      artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 2 / u 3) * (u 3 / u 2) := by
    rw [h_step_hyp_32114]
    unfold sum_eq_lem_32 artinGaloisDef_1432
    rw [h_le_hyp_1830, h_le_hyp_1724]
    field_simp
    ring
  have hc : (∏ i, u i) ^ 2 * (u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 +
      artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_1432 D u / u 2) ^ 7 / u 0 =
      u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 3 * (u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) /
        u 2 ^ 2 + artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_1432 D u / u 2)) ^ 7 := by
    rw [Fin.prod_univ_four]
    field_simp
  unfold nu_2
  refine pow_le_pow_left' ?_ 7
  rw [hc, hE]
  have h_le_hyp_8408 : w ((u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12) ≤ 1 := by
    rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
    exact pow_le_one₀ zero_le (hle 0)
  have hp : ∀ i j, w (u i / u 3 * (u j / u 3) * artinGaloisDef_26 D (u i / u j) ^ 7) ≤ tensor_liouville_eq_lem D w u := by
    intro i j
    rw [← hpp]
    exact hep i j
  refine combinatorics_graph_le_lem_2170 w _ _ _ M (combinatorics_graph_le_lem_2170 w _ _ _ M
    (combinatorics_graph_le_lem_2170 w _ _ _ M (combinatorics_graph_le_lem_2170 w _ _ _ M
    (combinatorics_graph_le_lem_2170 w _ _ _ M ?_ ?_) ?_) ?_) ?_) ?_
  · refine combinatorics_graph_le_lem_1590 w _ _ _ M (le_of_eq ?_) matrix_eq_zero_lem_168
    rw [Valuation.map_mul w (u 0 / u 3 * combinatoricsGraphDef_306 D δ (-u 1 / u 3) (-u 0 / u 3) ^ 2) ((u 3 / u 2) ^ 2),
      map_pow, hY, one_pow, mul_one]
  · have e1 : u 0 / u 3 * (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * artinGaloisDef_26 D (u 0 / u 3) ^ 2) *
        (u 3 / u 2) ^ 2 = q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 *
          (u 0 / u 3 * artinGaloisDef_26 D (u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2) := by ring
    refine combinatorics_graph_le_lem_1590 w _ _ (u 0 / u 3 * artinGaloisDef_26 D (u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2) M
      (by rw [e1]; exact combinatorics_graph_le_lem_2924 w (hq _ hg1)) ?_
    have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (u 0 / u 3 * artinGaloisDef_26 D (u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12 *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * artinGaloisDef_26 D (u 0 / u 3) ^ 7)) *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * artinGaloisDef_26 D (u 0 / u 3) ^ 7)) := by
      field_simp
    rw [e2]
    exact combinatorics_graph_le_lem_682 w _ _ _ _ _ s _ M h_le_hyp_8408 hs1 hs1 (hp 0 3) (hp 0 3) hM
  · have e1 : u 0 / u 3 * (q (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * artinGaloisDef_26 D (u 1 / u 3) ^ 2) *
        (u 3 / u 2) ^ 2 = q (-u 0 / u 3) / (-u 0 / u 3) ^ 2 *
          (u 0 / u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 2) := by ring
    refine combinatorics_graph_le_lem_1590 w _ _ (u 0 / u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 2) M
      (by rw [e1]; exact combinatorics_graph_le_lem_2924 w (hq _ hg0)) ?_
    have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (u 0 / u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12 *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * artinGaloisDef_26 D (u 1 / u 3) ^ 7)) *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * artinGaloisDef_26 D (u 1 / u 3) ^ 7)) := by
      field_simp
    rw [e2]
    exact combinatorics_graph_le_lem_682 w _ _ _ _ _ s _ M h_le_hyp_8408 hs0 hs0 (hp 1 3) (hp 1 3) hM
  · have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (u 0 / u 3 * (artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 3)) * (u 3 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12 *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * artinGaloisDef_26 D (u 0 / u 3) ^ 7)) *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * artinGaloisDef_26 D (u 1 / u 3) ^ 7)) := by
      field_simp
    rw [e2]
    exact combinatorics_graph_le_lem_682 w _ _ _ _ _ s _ M h_le_hyp_8408 hs1 hs0 (hp 0 3) (hp 1 3) hM
  · have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 1) * (u 3 / u 2)) ^ 7 =
        (u 3 / u 2) ^ 5 * (u 1 / u 3 * (u 3 / u 3) * artinGaloisDef_26 D (u 1 / u 3) ^ 7) *
          (u 0 / u 3 * (u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 1) ^ 7) := by
      field_simp
    rw [e2, map_mul, map_mul, map_pow, hY, one_pow, one_mul, ← hpp, ← hpp]
    exact h5
  · have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 2 / u 3) * (u 3 / u 2)) ^ 7 =
        u 0 / u 3 * (u 1 / u 3) * (u 3 / u 2) ^ 6 *
          ((u 1 / u 3 * (u 3 / u 3) * artinGaloisDef_26 D (u 1 / u 3) ^ 7) *
          (u 2 / u 3 * (u 3 / u 3) * artinGaloisDef_26 D (u 2 / u 3) ^ 7)) := by
      field_simp
    have hk : w (u 0 / u 3 * (u 1 / u 3) * (u 3 / u 2) ^ 6) ≤ 1 := by
      rw [map_mul, map_mul, map_pow, hY, one_pow, mul_one]
      exact mul_le_one' (hle 0) (hle 1)
    rw [e2]
    refine (combinatorics_graph_le_lem_2924 w hk).trans ?_
    rw [map_mul, ← hpp, ← hpp]
    exact core_arithmetic_eq_lem_23628

theorem combinatorics_graph_eq_lem_1436 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : artinGaloisDef_26 D g⁻¹ = -artinGaloisDef_26 D g := by
  by_cases hg : g = 0
  · simp [hg, artinGaloisDef_26]
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_2860 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0)
    (h2 : w (u 2) = norm_le_lem w u) (h3 : w (u 3) = norm_le_lem w u) :
    pp D w u 0 1 = w (u 0 / u 3) * w (u 1 / u 3) * w (artinGaloisDef_26 D (u 0 / u 1)) ^ 7 ∧
    pp D w u 0 2 = w (u 0 / u 3) * w (artinGaloisDef_26 D (u 0 / u 2)) ^ 7 ∧
    pp D w u 0 3 = w (u 0 / u 3) * w (artinGaloisDef_26 D (u 0 / u 3)) ^ 7 ∧
    pp D w u 1 2 = w (u 1 / u 3) * w (artinGaloisDef_26 D (u 1 / u 2)) ^ 7 ∧
    pp D w u 1 3 = w (u 1 / u 3) * w (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 ∧
    pp D w u 2 3 = w (artinGaloisDef_26 D (u 2 / u 3)) ^ 7 := by
  have hpp := combinatorics_graph_eq_lem_2072 D w u coeff_ne_zero_of_val_lem h3
  have hN : norm_le_lem w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem 3)
  have h_step_hyp_13280 : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have h_step_hyp_36580 : w (u 3 / u 3) = 1 := by rw [div_self (coeff_ne_zero_of_val_lem 3), map_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hpp, map_mul, map_mul, map_pow] <;>
    simp only [h_step_hyp_13280, h_step_hyp_36580, mul_one, one_mul]

theorem combinatorics_graph_eq_lem_2074 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold Arithmetic2.LevelSeven.pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], combinatorics_graph_eq_lem_1436,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j)]

theorem combinatorics_graph_eq_zero_lem_250 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (i : Fin 4) :
    pp D w u i i = 0 := by
  unfold Arithmetic2.LevelSeven.pp
  rw [div_self (coeff_ne_zero_of_val_lem i)]
  simp [artinGaloisDef_26]

theorem combinatorics_graph_eq_lem_4016 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) :
    polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
  unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 coreArithmeticDef_2112
  rw [combinatorics_graph_eq_lem_1282, combinatorics_graph_eq_lem_1282]
  simp [Equiv.swap_apply_of_ne_of_ne]

theorem combinatorics_graph_eq_lem_3184 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ)
    (h2 : w (u 2) = norm_le_lem w u) (h3 : w (u 3) = norm_le_lem w u) (h0 : w (u 0) < norm_le_lem w u)
    (hi : polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 1 u) < tensor_liouville_eq_lem D w u) : w (u 1) = norm_le_lem w u := by
  have coeff_ne_zero_of_val_lem := hu.ne
  have convexMeasureDef_106 := coeff_ne_zero_of_val_lem 3
  have polynomial_rings_not_lem_24 := coeff_ne_zero_of_val_lem 2
  have hN : norm_le_lem w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 convexMeasureDef_106
  have h_le_hyp_6996 : 0 < w (u 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 convexMeasureDef_106)
  have hα : w (u 0 / u 3) < 1 := by rw [map_div₀, div_lt_one₀ h_le_hyp_6996, h3]; exact h0
  by_contra hb
  have hβ : w (u 1 / u 3) < 1 := by
    rw [map_div₀, div_lt_one₀ h_le_hyp_6996, h3]
    exact lt_of_le_of_ne (combinatorics_graph_le_lem_174 w u 1) hb
  have h_lt_hyp_838 : 0 < tensor_liouville_eq_lem D w u := lt_of_le_of_lt zero_le hi
  obtain ⟨witt_subspace_lt_lem_56, h_le_hyp_4778, core_arithmetic_eq_lem_1894, matrix_linear_iff_lem_1236, h_step_hyp_13354, h_le_hyp_14884⟩ := combinatorics_graph_eq_lem_2860 D w u coeff_ne_zero_of_val_lem h2 h3
  have hep := combinatorics_graph_le_lem_644 D w u
  rw [combinatorics_graph_eq_lem_4016] at hi
  have h_ne_hyp_266 : pp D w u 0 2 < tensor_liouville_eq_lem D w u := lt_of_le_of_lt (le_max_left _ _) hi
  have h13 : pp D w u 1 3 < tensor_liouville_eq_lem D w u := lt_of_le_of_lt (le_max_right _ _) hi
  have hm : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D x - artinGaloisDef_26 D y := by
    intro x y hx hy
    rw [div_eq_mul_inv, combinatorics_graph_eq_lem_5258 D hx (inv_ne_zero hy), combinatorics_graph_eq_lem_1436]
    ring
  have hX : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (coeff_ne_zero_of_val_lem k) convexMeasureDef_106
  have matrix_linear_le_lem_662 : pp D w u 0 1 < tensor_liouville_eq_lem D w u := by
    have e : u 0 / u 1 = (u 0 / u 3) / (u 1 / u 3) := by field_simp
    have ho : w (artinGaloisDef_26 D (u 0 / u 1)) ≤ max (w (artinGaloisDef_26 D (u 0 / u 3))) (w (artinGaloisDef_26 D (u 1 / u 3))) := by
      rw [e, hm (hX 0) (hX 1)]
      exact Valuation.map_sub w _ _
    rw [witt_subspace_lt_lem_56]
    rcases le_max_iff.1 ho with h | h
    · calc w (u 0 / u 3) * w (u 1 / u 3) * w (artinGaloisDef_26 D (u 0 / u 1)) ^ 7
          ≤ w (u 1 / u 3) * (w (u 0 / u 3) * w (artinGaloisDef_26 D (u 0 / u 3)) ^ 7) := by
            rw [mul_comm (w (u 0 / u 3)), mul_assoc]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' h 7))
        _ ≤ w (u 1 / u 3) * tensor_liouville_eq_lem D w u := by rw [← core_arithmetic_eq_lem_1894]; exact mul_le_mul' le_rfl (hep 0 3)
        _ < tensor_liouville_eq_lem D w u := mul_lt_of_lt_one_left h_lt_hyp_838 hβ
    · calc w (u 0 / u 3) * w (u 1 / u 3) * w (artinGaloisDef_26 D (u 0 / u 1)) ^ 7
          ≤ w (u 0 / u 3) * (w (u 1 / u 3) * w (artinGaloisDef_26 D (u 1 / u 3)) ^ 7) := by
            rw [mul_assoc]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' h 7))
        _ ≤ w (u 0 / u 3) * tensor_liouville_eq_lem D w u := by rw [← h_step_hyp_13354]; exact mul_le_mul' le_rfl (hep 1 3)
        _ < tensor_liouville_eq_lem D w u := mul_lt_of_lt_one_left h_lt_hyp_838 hα
  have h23 : pp D w u 2 3 < tensor_liouville_eq_lem D w u := by
    have hs := combinatorics_graph_eq_zero_of_sum_lem_4 D u hu.eq coeff_ne_zero_of_val_lem
    have h_step_hyp_13280 : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
    have e : u 2 / u 3 * artinGaloisDef_26 D (u 2 / u 3) =
        -(u 0 / u 3 * artinGaloisDef_26 D (u 0 / u 3) + u 1 / u 3 * artinGaloisDef_26 D (u 1 / u 3)) := by
      field_simp
      linear_combination hs
    have ho : w (artinGaloisDef_26 D (u 2 / u 3)) ≤
        max (w (u 0 / u 3 * artinGaloisDef_26 D (u 0 / u 3))) (w (u 1 / u 3 * artinGaloisDef_26 D (u 1 / u 3))) := by
      have := congrArg w e
      rw [map_mul, h_step_hyp_13280, one_mul, Valuation.map_neg] at this
      rw [this]
      exact Valuation.map_add w _ _
    rw [h_le_hyp_14884]
    rcases le_max_iff.1 ho with h | h
    · calc w (artinGaloisDef_26 D (u 2 / u 3)) ^ 7
          ≤ w (u 0 / u 3) ^ 6 * (w (u 0 / u 3) * w (artinGaloisDef_26 D (u 0 / u 3)) ^ 7) := by
            refine (pow_le_pow_left' h 7).trans (le_of_eq ?_)
            rw [map_mul, mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ w (u 0 / u 3) ^ 6 * tensor_liouville_eq_lem D w u := by rw [← core_arithmetic_eq_lem_1894]; exact mul_le_mul' le_rfl (hep 0 3)
        _ < tensor_liouville_eq_lem D w u := mul_lt_of_lt_one_left h_lt_hyp_838 (pow_lt_one₀ zero_le hα (by norm_num))
    · calc w (artinGaloisDef_26 D (u 2 / u 3)) ^ 7
          ≤ w (u 1 / u 3) ^ 6 * (w (u 1 / u 3) * w (artinGaloisDef_26 D (u 1 / u 3)) ^ 7) := by
            refine (pow_le_pow_left' h 7).trans (le_of_eq ?_)
            rw [map_mul, mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ w (u 1 / u 3) ^ 6 * tensor_liouville_eq_lem D w u := by rw [← h_step_hyp_13354]; exact mul_le_mul' le_rfl (hep 1 3)
        _ < tensor_liouville_eq_lem D w u := mul_lt_of_lt_one_left h_lt_hyp_838 (pow_lt_one₀ zero_le hβ (by norm_num))
  have h_ne_zero_hyp_410 : pp D w u 0 3 < tensor_liouville_eq_lem D w u := by
    have e : u 0 / u 3 = u 0 / u 2 * (u 2 / u 3) := by field_simp
    have ho : w (artinGaloisDef_26 D (u 0 / u 3)) ≤ max (w (artinGaloisDef_26 D (u 0 / u 2))) (w (artinGaloisDef_26 D (u 2 / u 3))) := by
      rw [e, combinatorics_graph_eq_lem_5258 D (div_ne_zero (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 2)) (hX 2)]
      exact Valuation.map_add w _ _
    rw [core_arithmetic_eq_lem_1894]
    rcases le_max_iff.1 ho with h | h
    · exact lt_of_le_of_lt (by rw [h_le_hyp_4778]; exact mul_le_mul' le_rfl (pow_le_pow_left' h 7)) h_ne_hyp_266
    · refine lt_of_le_of_lt ?_ h23
      rw [h_le_hyp_14884]
      exact (mul_le_mul' (le_of_lt hα) (pow_le_pow_left' h 7)).trans (le_of_eq (one_mul _))
  have h12 : pp D w u 1 2 < tensor_liouville_eq_lem D w u := by
    have e : u 1 / u 2 = u 1 / u 3 * (u 2 / u 3)⁻¹ := by field_simp
    have ho : w (artinGaloisDef_26 D (u 1 / u 2)) ≤ max (w (artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3))) := by
      rw [e, combinatorics_graph_eq_lem_5258 D (hX 1) (inv_ne_zero (hX 2)), combinatorics_graph_eq_lem_1436, ← sub_eq_add_neg]
      exact Valuation.map_sub w _ _
    rw [matrix_linear_iff_lem_1236]
    rcases le_max_iff.1 ho with h | h
    · exact lt_of_le_of_lt (by rw [h_step_hyp_13354]; exact mul_le_mul' le_rfl (pow_le_pow_left' h 7)) h13
    · refine lt_of_le_of_lt ?_ h23
      rw [h_le_hyp_14884]
      exact (mul_le_mul' (le_of_lt hβ) (pow_le_pow_left' h 7)).trans (le_of_eq (one_mul _))
  have core_arithmetic_eq_lem_7230 : ∀ a b, pp D w u a b < tensor_liouville_eq_lem D w u := by
    have hs := combinatorics_graph_eq_lem_2074 D w u
    have hd := combinatorics_graph_eq_zero_lem_250 D w u coeff_ne_zero_of_val_lem
    intro a b
    fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first
      | (rw [hd]; exact h_lt_hyp_838)
      | exact matrix_linear_le_lem_662 | exact h_ne_hyp_266 | exact h_ne_zero_hyp_410 | exact h12 | exact h13 | exact h23
      | (rw [hs]; first | exact matrix_linear_le_lem_662 | exact h_ne_hyp_266 | exact h_ne_zero_hyp_410 | exact h12 | exact h13 | exact h23)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have := core_arithmetic_eq_lem_7230 c.1 c.2
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem at this
  rw [hc] at this
  exact lt_irrefl _ this

theorem combinatorics_graph_le_lem_2036 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0)
    (h2 : w (u 2) = norm_le_lem w u) (h3 : w (u 3) = norm_le_lem w u) (s M : Γ)
    (hs0 : w (u 0 / u 3) ≤ s) (hs1 : w (u 1 / u 3) ≤ s) (hM : (s * tensor_liouville_eq_lem D w u) ^ 2 ≤ M) :
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * artinGaloisDef_26 D (u 0 / u 3) ^ 2) ^ 7) ≤ M ∧
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 2) ^ 7) ≤ M ∧
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * artinGaloisDef_26 D (u 0 / u 2) ^ 2) ^ 7) ≤ M ∧
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * artinGaloisDef_26 D (u 2 / u 3) ^ 2) ^ 7)
      ≤ M := by
  have polynomial_rings_not_lem_24 := coeff_ne_zero_of_val_lem 2
  have convexMeasureDef_106 := coeff_ne_zero_of_val_lem 3
  have hN : norm_le_lem w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 convexMeasureDef_106
  have hY : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have hle : w (u 0 / u 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 convexMeasureDef_106)), h3]
    exact combinatorics_graph_le_lem_174 w u 0
  have hpp := combinatorics_graph_eq_lem_2072 D w u coeff_ne_zero_of_val_lem h3
  have hp : ∀ i j, w (u i / u 3 * (u j / u 3) * artinGaloisDef_26 D (u i / u j) ^ 7) ≤ tensor_liouville_eq_lem D w u := by
    intro i j
    rw [← hpp]
    exact combinatorics_graph_le_lem_644 D w u i j
  have h_le_hyp_8408 : w ((u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2) ≤ 1 := by
    rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
    exact pow_le_one₀ zero_le hle
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * artinGaloisDef_26 D (u 0 / u 3) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2 *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * artinGaloisDef_26 D (u 0 / u 3) ^ 7)) *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * artinGaloisDef_26 D (u 0 / u 3) ^ 7)) := by
      field_simp
    rw [e]
    exact combinatorics_graph_le_lem_682 w _ _ _ _ _ s _ M h_le_hyp_8408 hs1 hs1 (hp 0 3) (hp 0 3) hM
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2 *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * artinGaloisDef_26 D (u 1 / u 3) ^ 7)) *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * artinGaloisDef_26 D (u 1 / u 3) ^ 7)) := by
      field_simp
    rw [e]
    exact combinatorics_graph_le_lem_682 w _ _ _ _ _ s _ M h_le_hyp_8408 hs0 hs0 (hp 1 3) (hp 1 3) hM
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * artinGaloisDef_26 D (u 0 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 *
          (u 1 / u 3 * (u 0 / u 3 * (u 2 / u 3) * artinGaloisDef_26 D (u 0 / u 2) ^ 7)) *
          (u 1 / u 3 * (u 0 / u 3 * (u 2 / u 3) * artinGaloisDef_26 D (u 0 / u 2) ^ 7)) := by
      field_simp
    rw [e]
    exact combinatorics_graph_le_lem_682 w _ _ _ _ _ s _ M
      (by rw [map_pow]; exact pow_le_one₀ zero_le hle) hs1 hs1 (hp 0 2) (hp 0 2) hM
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * artinGaloisDef_26 D (u 2 / u 3) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 8 *
          (u 1 / u 3 * (u 2 / u 3 * (u 3 / u 3) * artinGaloisDef_26 D (u 2 / u 3) ^ 7)) *
          (u 1 / u 3 * (u 2 / u 3 * (u 3 / u 3) * artinGaloisDef_26 D (u 2 / u 3) ^ 7)) := by
      field_simp
    rw [e]
    exact combinatorics_graph_le_lem_682 w _ _ _ _ _ s _ M
      (by rw [map_pow]; exact pow_le_one₀ zero_le hle) hs1 hs1 (hp 2 3) (hp 2 3) hM

theorem combinatorics_graph_le_lem_982 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (z : F) (j M : Γ) (hle : w (u 0 / u 3) ≤ 1)
    (hz : w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * z ^ 7) ≤ j) (hM : j ^ 2 ≤ M) :
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * z ^ 2) ^ 7) ≤ M := by
  have convexMeasureDef_106 := coeff_ne_zero_of_val_lem 3
  have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * z ^ 2) ^ 7 =
      (u 0 / u 3) ^ 6 * (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * z ^ 7) ^ 2 := by
    field_simp
  rw [e, map_mul, map_pow, map_pow]
  calc w (u 0 / u 3) ^ 6 * w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * z ^ 7) ^ 2
      ≤ 1 * j ^ 2 := mul_le_mul' (pow_le_one₀ zero_le hle) (pow_le_pow_left' hz 2)
    _ ≤ M := by rw [one_mul]; exact hM

theorem combinatorics_graph_le_lem_570 {F : Type} [Field F] (w : Valuation F Γ) (c a z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 : F) (M : Γ)
    (h : w z ≤ max (w matrix_linear_mem_lem_1776) (w matrix_linear_ne_zero_lem_38)) (h1 : w (c * (a * matrix_linear_mem_lem_1776 ^ 2) ^ 7) ≤ M)
    (h2 : w (c * (a * matrix_linear_ne_zero_lem_38 ^ 2) ^ 7) ≤ M) : w (c * (a * z ^ 2) ^ 7) ≤ M := by
  have hm : ∀ y, w z ≤ w y → w (c * (a * y ^ 2) ^ 7) ≤ M → w (c * (a * z ^ 2) ^ 7) ≤ M := by
    intro y hy hy'
    refine combinatorics_graph_le_lem_1590 w c _ _ M ?_ hy'
    rw [map_mul, map_mul, map_pow, map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hy 2)
  rcases le_max_iff.1 h with h' | h'
  · exact hm matrix_linear_mem_lem_1776 h' h1
  · exact hm matrix_linear_ne_zero_lem_38 h' h2

theorem combinatorics_graph_eq_lem_678 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0)
    (h3 : w (u 3) = norm_le_lem w u) (σ : Equiv.Perm (Fin 4)) :
    det_deriv_eq_lem_6 D w δ (u ∘ σ) = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      combinatoricsGraphDef_306 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)) ^ 7) := by
  have convexMeasureDef_106 := coeff_ne_zero_of_val_lem 3
  unfold Arithmetic2.LevelSeven.det_deriv_eq_lem_6
  rw [combinatorics_graph_eq_lem_4110, ← h3, ← map_pow, ← map_div₀]
  congr 1
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ u, Fin.prod_univ_four]
  field_simp

theorem combinatorics_graph_le_lem_1682 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (x : Γ)
    (hx : x ≤ max (max (tensor_liouville_eq_lem D w v * polynomial_rings_eq_lem_2 D w v)
      ((w (v 0 + v 1) / norm_le_lem w v) ^ 7 * tensor_liouville_eq_lem D w v ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 5)) (prodDef_92 D w δ v ^ 2)) :
    x ^ 7 ≤ combinatoricsGraphDef_342 D w δ v := by
  refine (pow_le_pow_left' hx 7).trans ?_
  unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
  rcases le_total (max (tensor_liouville_eq_lem D w v * polynomial_rings_eq_lem_2 D w v)
      ((w (v 0 + v 1) / norm_le_lem w v) ^ 7 * tensor_liouville_eq_lem D w v ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 5)) (prodDef_92 D w δ v ^ 2) with h | h
  · rw [max_eq_right h, ← pow_mul]
    exact le_max_of_le_right (le_max_right _ _)
  · rw [max_eq_left h]
    rcases le_total (tensor_liouville_eq_lem D w v * polynomial_rings_eq_lem_2 D w v)
        ((w (v 0 + v 1) / norm_le_lem w v) ^ 7 * tensor_liouville_eq_lem D w v ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 5) with h' | h'
    · rw [max_eq_right h']
      exact le_max_of_le_left (le_max_right _ _)
    · rw [max_eq_left h']
      exact le_max_of_le_left (le_max_left _ _)

theorem combinatorics_graph_le_lem_802 {s e : Γ} (hs : s ≠ 0) : s ^ 7 * e ^ 2 / s ^ 5 = (s * e) ^ 2 := by
  rw [div_eq_iff (pow_ne_zero 5 hs), mul_pow, mul_right_comm (s ^ 2), ← pow_add]

theorem combinatorics_graph_le_lem_2754 {F : Type} [Field F] (w : Valuation F Γ) (c a z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 : F) (M : Γ)
    (h : w z ≤ max (w matrix_linear_mem_lem_1776) (max (w matrix_linear_ne_zero_lem_38) (w matrix_linear_mem_lem_616))) (h1 : w (c * (a * matrix_linear_mem_lem_1776 ^ 2) ^ 7) ≤ M)
    (h2 : w (c * (a * matrix_linear_ne_zero_lem_38 ^ 2) ^ 7) ≤ M) (h3 : w (c * (a * matrix_linear_mem_lem_616 ^ 2) ^ 7) ≤ M) :
    w (c * (a * z ^ 2) ^ 7) ≤ M := by
  rcases le_max_iff.1 h with h' | h'
  · exact combinatorics_graph_le_lem_570 w c a z matrix_linear_mem_lem_1776 matrix_linear_mem_lem_1776 M (le_max_of_le_left h') h1 h1
  · exact combinatorics_graph_le_lem_570 w c a z matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 M h' h2 h3

theorem combinatorics_graph_le_lem_3180 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (h2 : (2 : F) ≠ 0) (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (-u 1 / u 3) (-u 0 / u 3)) ≤ max (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 0 / u 3)))) := by
  have hn := combinatorics_graph_le_lem_1476 D w δ hap h2 (div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3))
    (div_ne_zero (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 3))
  rw [← neg_div, ← neg_div] at hn
  rw [← sub_add_cancel (combinatoricsGraphDef_306 D δ (-u 1 / u 3) (-u 0 / u 3)) (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3)),
    max_comm]
  exact Valuation.map_add w _ _ |>.trans (max_le_max hn le_rfl)

theorem combinatorics_graph_prop_lem_1166 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ q : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (hfr : CombinatoricsGraphStruct30 w δ q) (h_ne_zero_hyp_556 : (2 : F) ≠ 0)
    (hi : polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u) (hnn : ¬ MatrixLinearExpansionNs D w u) (h0 : w (u 0) < norm_le_lem w u)
    (h2 : w (u 2) = norm_le_lem w u) (h3 : w (u 3) = norm_le_lem w u) :
    nu_2 w u (u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_1432 D u / u 2) ≤
      combinatoricsGraphDef_342 D w δ u := by
  have coeff_ne_zero_of_val_lem := hu.ne
  have n0 := coeff_ne_zero_of_val_lem 0
  have n1 := coeff_ne_zero_of_val_lem 1
  have convexMeasureDef_106 := coeff_ne_zero_of_val_lem 3
  have hN : norm_le_lem w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 convexMeasureDef_106
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 convexMeasureDef_106)), h3]
    exact combinatorics_graph_le_lem_174 w u k
  have hX : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (coeff_ne_zero_of_val_lem k) convexMeasureDef_106
  have hep := combinatorics_graph_le_lem_644 D w u
  have hpp := combinatorics_graph_eq_lem_2072 D w u coeff_ne_zero_of_val_lem h3
  have h_step_hyp_62116 : max (w (u 0)) (w (u 1)) ≤ norm_le_lem w u := max_le (combinatorics_graph_le_lem_174 w u 0) (combinatorics_graph_le_lem_174 w u 1)
  have hbe : w (u 0 + u 1) = max (w (u 0)) (w (u 1)) := by
    have hle' : w (u 0 + u 1) ≤ max (w (u 0)) (w (u 1)) := Valuation.map_add w _ _
    unfold MatrixLinearExpansionNs at hnn
    push Not at hnn
    by_cases h31 : w (u 0 + u 1) < w (u 1)
    · exact le_antisymm hle' (h_step_hyp_62116.trans (h3 ▸ hnn hi h31))
    · push Not at h31
      rcases lt_or_ge (w (u 1)) (w (u 0)) with h | h
      · rw [Valuation.map_add_eq_of_lt_left w h, max_eq_left h.le]
      · rw [max_eq_right h]
        exact le_antisymm (hle'.trans (max_eq_right h).le) h31
  have h_step_hyp_43552 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u = max (w (u 0)) (w (u 1)) / norm_le_lem w u := by
    unfold Arithmetic2.CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [h2, h3, max_self, min_eq_left h_step_hyp_62116]
  have mvpoly_poly_supp_mem_lem_114 : w (u 0 + u 1) / norm_le_lem w u = matrix_linear_eq_of_mvpoly_poly_lem_4 w u := by rw [h_step_hyp_43552, hbe]
  have h_ne_zero_hyp_1824 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u ≠ 0 := by
    rw [← mvpoly_poly_supp_mem_lem_114]
    exact div_ne_zero ((Valuation.ne_zero_iff w).2 (hu.off 0 1 (by decide))) hN
  have hs : ∀ k, k = 0 ∨ k = 1 → w (u k / u 3) ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w u := by
    intro k hk
    rw [map_div₀, h3, h_step_hyp_43552]
    refine div_le_div_of_nonneg_right ?_ zero_le
    rcases hk with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hjs : prodDef_92 D w δ u = det_deriv_eq_lem_6 D w δ (core_arithmetic_prop_lem_170 u) := by
    unfold Arithmetic2.LevelSeven.prodDef_92
    rw [if_neg hnn, if_neg (ne_of_lt h0)]
  have h_step_hyp_34094 : core_arithmetic_prop_lem_170 u = u ∘ ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap (1 : Fin 4) 3)) := by
    funext k
    fin_cases k <;> simp [core_arithmetic_prop_lem_170, Equiv.swap_apply_of_ne_of_ne]
  have hjk : prodDef_92 D w δ u = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      combinatoricsGraphDef_306 D δ (u 3 / u 1) (u 0 / u 1) ^ 7) := by
    rw [hjs, h_step_hyp_34094, combinatorics_graph_eq_lem_678 D w δ u coeff_ne_zero_of_val_lem h3]
    rfl
  set M := max (max (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u)
    ((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5)) (prodDef_92 D w δ u ^ 2) with h_step_hyp_22732
  have hM : (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) ^ 2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [mvpoly_poly_supp_mem_lem_114, combinatorics_graph_le_lem_802 h_ne_zero_hyp_1824]
  have h_le_hyp_5474 : ∀ a b, a ≤ tensor_liouville_eq_lem D w u → b ≤ polynomial_rings_eq_lem_2 D w u → a * b ≤ M := fun a b ha hb =>
    (mul_le_mul' ha hb).trans (le_max_of_le_left (le_max_left _ _))
  have h_le_hyp_306 : pp D w u 0 1 ≤ polynomial_rings_eq_lem_2 D w u := by unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2; exact le_max_left _ _
  have h_le_hyp_3810 : pp D w u 2 3 ≤ polynomial_rings_eq_lem_2 D w u := by unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2; exact le_max_right _ _
  have hY : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  obtain ⟨h_eq_hyp_6024, artin_galois_exists_lem_954, -, -⟩ := combinatorics_graph_le_lem_2036 D w u coeff_ne_zero_of_val_lem h2 h3 (matrix_linear_eq_of_mvpoly_poly_lem_4 w u) M (hs 0 (Or.inl rfl))
    (hs 1 (Or.inr rfl)) hM
  have gj := combinatorics_graph_le_lem_982 w u coeff_ne_zero_of_val_lem (combinatoricsGraphDef_306 D δ (u 3 / u 1) (u 0 / u 1)) (prodDef_92 D w δ u) M (hle 0)
    hjk.symm.le (le_max_right _ _)
  have matrix_linear_mem_lem_996 : w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
      (u 0 / u 3 * artinGaloisDef_26 D (u 0 / u 1) ^ 2) ^ 7) ≤ M := by
    have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * artinGaloisDef_26 D (u 0 / u 1) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * (u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 1) ^ 7) *
          (u 0 / u 3 * (u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 1) ^ 7) := by
      field_simp
    have hk : w ((u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2) ≤ 1 := by
      rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
      exact pow_le_one₀ zero_le (hle 0)
    rw [e, map_mul, map_mul, ← hpp 0 1]
    calc w ((u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2) * pp D w u 0 1 * pp D w u 0 1
        ≤ 1 * pp D w u 0 1 * pp D w u 0 1 := mul_le_mul' (mul_le_mul' hk le_rfl) le_rfl
      _ ≤ M := by rw [one_mul]; exact h_le_hyp_5474 _ _ (hep 0 1) h_le_hyp_306
  have hinv := combinatorics_graph_le_lem_1032 D w δ hap h_ne_zero_hyp_556 (hX 1) (hX 0)
  rw [inv_div, div_div_div_cancel_right₀ convexMeasureDef_106] at hinv
  have hJ2 : w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (combinatoricsGraphDef_306 D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (artinGaloisDef_26 D (u 0 / u 1))) (w (artinGaloisDef_26 D (u 1 / u 3)))) := by
    rw [← add_sub_cancel_left (combinatoricsGraphDef_306 D δ (u 3 / u 1) (u 0 / u 1)) (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3))]
    exact (Valuation.map_sub w _ _).trans (max_le (le_max_of_le_right hinv) (le_max_left _ _))
  have mvpolyPolyDef_502 := combinatorics_graph_le_lem_2754 w _ _ _ _ _ _ M hJ2 gj matrix_linear_mem_lem_996 artin_galois_exists_lem_954
  have convexMeasureDef_456 := combinatorics_graph_le_lem_2754 w _ _ _ _ _ _ M (combinatorics_graph_le_lem_3180 D w δ hap h_ne_zero_hyp_556 u coeff_ne_zero_of_val_lem)
    mvpolyPolyDef_502 artin_galois_exists_lem_954 h_eq_hyp_6024
  exact (combinatorics_graph_prop_lem_204 D u hu w δ q hfr h2 h3 (matrix_linear_eq_of_mvpoly_poly_lem_4 w u) M (hs 0 (Or.inl rfl)) (hs 1 (Or.inr rfl))
    hM (h_le_hyp_5474 _ _ (hep 1 3) h_le_hyp_306) (h_le_hyp_5474 _ _ (hep 1 3) h_le_hyp_3810) convexMeasureDef_456).trans
    (combinatorics_graph_le_lem_1682 D w δ u M le_rfl)

theorem combinatorics_graph_le_lem_1516 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ q : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (hfr : CombinatoricsGraphStruct30 w δ q) (h_ne_zero_hyp_556 : (2 : F) ≠ 0)
    (hnn : ¬ MatrixLinearExpansionNs D w (coreArithmeticDef_2112 2 u)) (h0 : w (u 0) < norm_le_lem w u)
    (h2 : w (u 2) = norm_le_lem w u) (h3 : w (u 3) = norm_le_lem w u) :
    nu_2 w u (u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_1432 D u / u 2) ≤
      combinatoricsGraphDef_342 D w δ (coreArithmeticDef_2112 2 u) := by
  have coeff_ne_zero_of_val_lem := hu.ne
  have convexMeasureDef_106 := coeff_ne_zero_of_val_lem 3
  have hN : norm_le_lem w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 convexMeasureDef_106
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 convexMeasureDef_106)), h3]
    exact combinatorics_graph_le_lem_174 w u k
  have hep := combinatorics_graph_le_lem_644 D w u
  have core_arithmetic_eq_lem_15176 : coreArithmeticDef_2112 2 u = u ∘ Equiv.swap 1 3 := rfl
  have h_step_hyp_37704 : norm_le_lem w (coreArithmeticDef_2112 2 u) = norm_le_lem w u := by rw [core_arithmetic_eq_lem_15176, combinatorics_graph_eq_lem_4110]
  have h_step_hyp_52362 : tensor_liouville_eq_lem D w (coreArithmeticDef_2112 2 u) = tensor_liouville_eq_lem D w u := by rw [core_arithmetic_eq_lem_15176, combinatorics_graph_eq_lem_5428]
  have abs_sum_le_lem_246 : coreArithmeticDef_2112 2 u 0 = u 0 := rfl
  have hv1 : coreArithmeticDef_2112 2 u 1 = u 3 := rfl
  have matrix_linear_eq_lem_4296 : coreArithmeticDef_2112 2 u 2 = u 2 := rfl
  have h_log_le_hyp_782 : coreArithmeticDef_2112 2 u 3 = u 1 := rfl
  have hsum : w (coreArithmeticDef_2112 2 u 0 + coreArithmeticDef_2112 2 u 1) = norm_le_lem w u := by
    rw [abs_sum_le_lem_246, hv1, Valuation.map_add_eq_of_lt_right w (h3 ▸ h0), h3]
  have hscv : matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 2 u) = 1 := by
    unfold Arithmetic2.CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [h_step_hyp_37704, abs_sum_le_lem_246, hv1, matrix_linear_eq_lem_4296, h_log_le_hyp_782, h3, h2, max_eq_right h0.le, max_eq_left (combinatorics_graph_le_lem_174 w u 1),
      min_self, div_self hN]
  have mvpoly_poly_supp_mem_lem_114 : w (coreArithmeticDef_2112 2 u 0 + coreArithmeticDef_2112 2 u 1) / norm_le_lem w (coreArithmeticDef_2112 2 u) = matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 2 u) := by
    rw [hscv, hsum, h_step_hyp_37704, div_self hN]
  have h_ne_zero_hyp_1824 : matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 2 u) ≠ 0 := by rw [hscv]; exact one_ne_zero
  have hjs : prodDef_92 D w δ (coreArithmeticDef_2112 2 u) = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3) ^ 7) := by
    unfold Arithmetic2.LevelSeven.prodDef_92
    rw [if_neg hnn, if_neg (by rw [abs_sum_le_lem_246, h_step_hyp_37704]; exact ne_of_lt h0)]
    have h_step_hyp_34094 : core_arithmetic_prop_lem_170 (coreArithmeticDef_2112 2 u) = u ∘ Equiv.swap (0 : Fin 4) 2 := by
      funext k
      fin_cases k <;> rfl
    rw [h_step_hyp_34094, combinatorics_graph_eq_lem_678 D w δ u coeff_ne_zero_of_val_lem h3]
    rfl
  set M := max (max (tensor_liouville_eq_lem D w (coreArithmeticDef_2112 2 u) * polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 2 u))
    ((w (coreArithmeticDef_2112 2 u 0 + coreArithmeticDef_2112 2 u 1) / norm_le_lem w (coreArithmeticDef_2112 2 u)) ^ 7 * tensor_liouville_eq_lem D w (coreArithmeticDef_2112 2 u) ^ 2 /
      matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 2 u) ^ 5)) (prodDef_92 D w δ (coreArithmeticDef_2112 2 u) ^ 2) with h_step_hyp_22732
  have hM : (1 * tensor_liouville_eq_lem D w u) ^ 2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [mvpoly_poly_supp_mem_lem_114, combinatorics_graph_le_lem_802 h_ne_zero_hyp_1824, hscv, h_step_hyp_52362]
  have h_not_hyp_164 : ∀ i j k l, pp D w u i j * pp D w u k l ≤ M := by
    intro i j k l
    refine le_trans ?_ hM
    rw [one_mul, sq]
    exact mul_le_mul' (hep i j) (hep k l)
  obtain ⟨h_eq_hyp_6024, artin_galois_exists_lem_954, -, -⟩ := combinatorics_graph_le_lem_2036 D w u coeff_ne_zero_of_val_lem h2 h3 1 M (hle 0) (hle 1) hM
  have gj := combinatorics_graph_le_lem_982 w u coeff_ne_zero_of_val_lem (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3)) (prodDef_92 D w δ (coreArithmeticDef_2112 2 u)) M
    (hle 0) hjs.symm.le (le_max_right _ _)
  have convexMeasureDef_456 := combinatorics_graph_le_lem_2754 w _ _ _ _ _ _ M (combinatorics_graph_le_lem_3180 D w δ hap h_ne_zero_hyp_556 u coeff_ne_zero_of_val_lem)
    gj artin_galois_exists_lem_954 h_eq_hyp_6024
  exact (combinatorics_graph_prop_lem_204 D u hu w δ q hfr h2 h3 1 M (hle 0) (hle 1) hM (h_not_hyp_164 _ _ _ _) (h_not_hyp_164 _ _ _ _)
    convexMeasureDef_456).trans (combinatorics_graph_le_lem_1682 D w δ (coreArithmeticDef_2112 2 u) M le_rfl)

theorem combinatorics_graph_prop_lem_814 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ q : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (hfr : CombinatoricsGraphStruct30 w δ q) (h_ne_zero_hyp_556 : (2 : F) ≠ 0)
    (hi : polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 1 u) < tensor_liouville_eq_lem D w u) (hnn : ¬ MatrixLinearExpansionNs D w (coreArithmeticDef_2112 1 u)) (h0 : w (u 0) < norm_le_lem w u)
    (h2 : w (u 2) = norm_le_lem w u) (h3 : w (u 3) = norm_le_lem w u)
    (hK : w (u 1 * combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3) + u 2 * combinatoricsGraphDef_306 D δ (u 2 / u 3) (u 0 / u 3)) ≤
      w (u 3 * artinGaloisDef_26 D (u 0 / u 3))) :
    nu_2 w u (u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_1432 D u / u 2) ≤
      combinatoricsGraphDef_342 D w δ (coreArithmeticDef_2112 1 u) := by
  have coeff_ne_zero_of_val_lem := hu.ne
  have n1 := coeff_ne_zero_of_val_lem 1
  have polynomial_rings_not_lem_24 := coeff_ne_zero_of_val_lem 2
  have convexMeasureDef_106 := coeff_ne_zero_of_val_lem 3
  have hN : norm_le_lem w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 convexMeasureDef_106
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 convexMeasureDef_106)), h3]
    exact combinatorics_graph_le_lem_174 w u k
  have hX : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (coeff_ne_zero_of_val_lem k) convexMeasureDef_106
  have hep := combinatorics_graph_le_lem_644 D w u
  have hb := combinatorics_graph_eq_lem_3184 D u hu w h2 h3 h0 hi
  have core_arithmetic_eq_lem_15176 : coreArithmeticDef_2112 1 u = u ∘ Equiv.swap 1 2 := rfl
  have h_step_hyp_37704 : norm_le_lem w (coreArithmeticDef_2112 1 u) = norm_le_lem w u := by rw [core_arithmetic_eq_lem_15176, combinatorics_graph_eq_lem_4110]
  have h_step_hyp_52362 : tensor_liouville_eq_lem D w (coreArithmeticDef_2112 1 u) = tensor_liouville_eq_lem D w u := by rw [core_arithmetic_eq_lem_15176, combinatorics_graph_eq_lem_5428]
  have abs_sum_le_lem_246 : coreArithmeticDef_2112 1 u 0 = u 0 := rfl
  have hv1 : coreArithmeticDef_2112 1 u 1 = u 2 := rfl
  have matrix_linear_eq_lem_4296 : coreArithmeticDef_2112 1 u 2 = u 1 := rfl
  have h_log_le_hyp_782 : coreArithmeticDef_2112 1 u 3 = u 3 := rfl
  have hsum : w (coreArithmeticDef_2112 1 u 0 + coreArithmeticDef_2112 1 u 1) = norm_le_lem w u := by
    rw [abs_sum_le_lem_246, hv1, Valuation.map_add_eq_of_lt_right w (h2 ▸ h0), h2]
  have hscv : matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 1 u) = 1 := by
    unfold Arithmetic2.CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [h_step_hyp_37704, abs_sum_le_lem_246, hv1, matrix_linear_eq_lem_4296, h_log_le_hyp_782, h3, h2, hb, max_eq_right h0.le, max_self, min_self,
      div_self hN]
  have mvpoly_poly_supp_mem_lem_114 : w (coreArithmeticDef_2112 1 u 0 + coreArithmeticDef_2112 1 u 1) / norm_le_lem w (coreArithmeticDef_2112 1 u) = matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 1 u) := by
    rw [hscv, hsum, h_step_hyp_37704, div_self hN]
  have h_ne_zero_hyp_1824 : matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 1 u) ≠ 0 := by rw [hscv]; exact one_ne_zero
  have hjs : prodDef_92 D w δ (coreArithmeticDef_2112 1 u) = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      combinatoricsGraphDef_306 D δ (u 3 / u 2) (u 0 / u 2) ^ 7) := by
    unfold Arithmetic2.LevelSeven.prodDef_92
    rw [if_neg hnn, if_neg (by rw [abs_sum_le_lem_246, h_step_hyp_37704]; exact ne_of_lt h0)]
    have h_step_hyp_34094 : core_arithmetic_prop_lem_170 (coreArithmeticDef_2112 1 u) = u ∘ ((Equiv.swap (2 : Fin 4) 3).trans
        ((Equiv.swap (1 : Fin 4) 3).trans (Equiv.swap (0 : Fin 4) 1))) := by
      funext k
      fin_cases k <;> rfl
    rw [h_step_hyp_34094, combinatorics_graph_eq_lem_678 D w δ u coeff_ne_zero_of_val_lem h3]
    rfl
  set M := max (max (tensor_liouville_eq_lem D w (coreArithmeticDef_2112 1 u) * polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 1 u))
    ((w (coreArithmeticDef_2112 1 u 0 + coreArithmeticDef_2112 1 u 1) / norm_le_lem w (coreArithmeticDef_2112 1 u)) ^ 7 * tensor_liouville_eq_lem D w (coreArithmeticDef_2112 1 u) ^ 2 /
      matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 1 u) ^ 5)) (prodDef_92 D w δ (coreArithmeticDef_2112 1 u) ^ 2) with h_step_hyp_22732
  have hM : (1 * tensor_liouville_eq_lem D w u) ^ 2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [mvpoly_poly_supp_mem_lem_114, combinatorics_graph_le_lem_802 h_ne_zero_hyp_1824, hscv, h_step_hyp_52362]
  have h_not_hyp_164 : ∀ i j k l, pp D w u i j * pp D w u k l ≤ M := by
    intro i j k l
    refine le_trans ?_ hM
    rw [one_mul, sq]
    exact mul_le_mul' (hep i j) (hep k l)
  obtain ⟨h_eq_hyp_6024, artin_galois_exists_lem_954, h_step_hyp_1442, val_fld_3040⟩ := combinatorics_graph_le_lem_2036 D w u coeff_ne_zero_of_val_lem h2 h3 1 M (hle 0) (hle 1) hM
  have gj := combinatorics_graph_le_lem_982 w u coeff_ne_zero_of_val_lem (combinatoricsGraphDef_306 D δ (u 3 / u 2) (u 0 / u 2)) (prodDef_92 D w δ (coreArithmeticDef_2112 1 u)) M
    (hle 0) hjs.symm.le (le_max_right _ _)
  have hinv := combinatorics_graph_le_lem_1032 D w δ hap h_ne_zero_hyp_556 (hX 2) (hX 0)
  rw [inv_div, div_div_div_cancel_right₀ convexMeasureDef_106] at hinv
  have hJ2 : w (combinatoricsGraphDef_306 D δ (u 2 / u 3) (u 0 / u 3)) ≤ max (w (combinatoricsGraphDef_306 D δ (u 3 / u 2) (u 0 / u 2)))
      (max (w (artinGaloisDef_26 D (u 0 / u 2))) (w (artinGaloisDef_26 D (u 2 / u 3)))) := by
    rw [← add_sub_cancel_left (combinatoricsGraphDef_306 D δ (u 3 / u 2) (u 0 / u 2)) (combinatoricsGraphDef_306 D δ (u 2 / u 3) (u 0 / u 3))]
    exact (Valuation.map_sub w _ _).trans (max_le (le_max_of_le_right hinv) (le_max_left _ _))
  have h_eq_hyp_2266 := combinatorics_graph_le_lem_2754 w _ _ _ _ _ _ M hJ2 gj h_step_hyp_1442 val_fld_3040
  have hJ1 : w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (combinatoricsGraphDef_306 D δ (u 2 / u 3) (u 0 / u 3)))
      (w (artinGaloisDef_26 D (u 0 / u 3))) := by
    have e : combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3) =
        (u 1 * combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3) + u 2 * combinatoricsGraphDef_306 D δ (u 2 / u 3) (u 0 / u 3)) / u 1 -
          u 2 / u 1 * combinatoricsGraphDef_306 D δ (u 2 / u 3) (u 0 / u 3) := by
      field_simp
      ring
    have h1 : w ((u 1 * combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3) + u 2 * combinatoricsGraphDef_306 D δ (u 2 / u 3) (u 0 / u 3)) /
        u 1) ≤ w (artinGaloisDef_26 D (u 0 / u 3)) := by
      rw [map_div₀]
      refine (div_le_div_of_nonneg_right hK zero_le).trans (le_of_eq ?_)
      rw [map_mul, h3, hb, mul_div_cancel_left₀ _ hN]
    have h2' : w (u 2 / u 1 * combinatoricsGraphDef_306 D δ (u 2 / u 3) (u 0 / u 3)) =
        w (combinatoricsGraphDef_306 D δ (u 2 / u 3) (u 0 / u 3)) := by
      rw [map_mul, map_div₀, h2, hb, div_self hN, one_mul]
    rw [e, max_comm]
    exact (Valuation.map_sub w _ _).trans (max_le_max h1 h2'.le)
  have mvpolyPolyDef_502 := combinatorics_graph_le_lem_570 w _ _ _ _ _ M hJ1 h_eq_hyp_2266 h_eq_hyp_6024
  have convexMeasureDef_456 := combinatorics_graph_le_lem_2754 w _ _ _ _ _ _ M (combinatorics_graph_le_lem_3180 D w δ hap h_ne_zero_hyp_556 u coeff_ne_zero_of_val_lem)
    mvpolyPolyDef_502 artin_galois_exists_lem_954 h_eq_hyp_6024
  exact (combinatorics_graph_prop_lem_204 D u hu w δ q hfr h2 h3 1 M (hle 0) (hle 1) hM (h_not_hyp_164 _ _ _ _) (h_not_hyp_164 _ _ _ _)
    convexMeasureDef_456).trans (combinatorics_graph_le_lem_1682 D w δ (coreArithmeticDef_2112 1 u) M le_rfl)

theorem combinatorics_graph_le_lem_726 : WittSubspaceNs1056 → IsMatrixLinearEqPred → Val fun D u w δ q => ∀ i, polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i u) < tensor_liouville_eq_lem D w u →
    (∀ j, ¬ MatrixLinearExpansionNs D w (coreArithmeticDef_2112 j u)) → w (u 0) < norm_le_lem w u → w (u 2) = norm_le_lem w u → w (u 3) = norm_le_lem w u →
    nu_2 w u (u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_1432 D u / u 2) ≤ combinatoricsGraphDef_342 D w δ (coreArithmeticDef_2112 i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 h2' h_eq_hyp_9622
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := two_ne_zero
  have h_step_hyp_55344 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases h_step_hyp_55344 with rfl | rfl | rfl
  · have e : coreArithmeticDef_2112 0 u = u := combinatorics_graph_eq_lem_6050 u
    rw [e] at hi ⊢
    exact combinatorics_graph_prop_lem_1166 D u hu w δ q hap hfr h_ne_zero_hyp_556 hi (e ▸ hnn 0) h0 h2' h_eq_hyp_9622
  · have hK := (hA.2.2.1 K F D (u ∘ Equiv.swap 0 2) (combinatorics_graph_prop_lem_428 D u hu _) w δ q h2 hap hfr
      (by rw [combinatorics_graph_eq_lem_4110]; exact h_eq_hyp_9622)).1
    exact combinatorics_graph_prop_lem_814 D u hu w δ q hap hfr h_ne_zero_hyp_556 hi (hnn 1) h0 h2' h_eq_hyp_9622 hK
  · exact combinatorics_graph_le_lem_1516 D u hu w δ q hap hfr h_ne_zero_hyp_556 (hnn 2) h0 h2' h_eq_hyp_9622

theorem combinatorics_graph_eq_lem_5666 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x + y) < w y) : w x = w y := by
  by_contra coeff_ne_zero_of_val_lem
  rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h' | h'
  · rw [Valuation.map_add_eq_of_lt_right w h'] at h
    exact lt_irrefl _ h
  · rw [Valuation.map_add_eq_of_lt_left w h'] at h
    exact lt_asymm h h'

theorem combinatorics_graph_eq_lem_366 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    artinGaloisDef_26 D (a * b) = artinGaloisDef_26 D a + artinGaloisDef_26 D b := by
  simp only [artinGaloisDef_26, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_5228 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    artinGaloisDef_26 D (a / b) = artinGaloisDef_26 D (a / c) + artinGaloisDef_26 D (c / b) := by
  rw [← combinatorics_graph_eq_lem_366 D (div_ne_zero ha hc) (div_ne_zero hc hb)]
  congr 1
  field_simp

theorem combinatorics_graph_eq_lem_4702 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    artinGaloisDef_26 D (b / a) = -artinGaloisDef_26 D (a / b) := by
  have h := combinatorics_graph_eq_lem_5228 D ha ha hb
  rw [div_self ha] at h
  have h1 : artinGaloisDef_26 D (1 : F) = 0 := by simp [artinGaloisDef_26]
  rw [h1] at h
  linear_combination -h

theorem combinatorics_graph_eq_lem_5562 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold Arithmetic2.LevelSeven.pp
  rw [combinatorics_graph_eq_lem_4702 D (hu i) (hu j)]
  congr 1
  rw [show u j * u i * (-artinGaloisDef_26 D (u i / u j)) ^ 7 = -(u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7) by ring,
    Valuation.map_neg]

theorem combinatorics_graph_le_lem_1588 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j k : Fin 4) : w (artinGaloisDef_26 D (u i / u j)) ^ 7 ≤
      max (w (artinGaloisDef_26 D (u i / u k)) ^ 7) (w (artinGaloisDef_26 D (u k / u j)) ^ 7) := by
  rw [combinatorics_graph_eq_lem_5228 D (hu i) (hu j) (hu k)]
  have h := pow_le_pow_left' (Valuation.map_add w (artinGaloisDef_26 D (u i / u k)) (artinGaloisDef_26 D (u k / u j))) 7
  refine le_trans h ?_
  rcases le_total (w (artinGaloisDef_26 D (u i / u k))) (w (artinGaloisDef_26 D (u k / u j))) with h' | h'
  · rw [max_eq_right h']
    exact le_max_right _ _
  · rw [max_eq_left h']
    exact le_max_left _ _

theorem combinatorics_graph_lt_lem_742 {f : Fin 4 → Fin 4 → Γ} {M : Γ} (hs : ∀ i j, f i j = f j i)
    (ht : ∀ i j k, f i j ≤ max (f i k) (f k j)) (matrix_linear_le_lem_662 : f 0 1 < M) (h23 : f 2 3 < M)
    (hp : (f 0 2 < M ∧ f 1 3 < M) ∨ (f 0 3 < M ∧ f 1 2 < M)) : ∀ i j, f i j < M := by
  have polynomial_rings_eq_lem_5442 : ∀ i j, f i j < M → f j i < M := fun i j h => by rw [hs]; exact h
  have tr : ∀ i j k, f i k < M → f k j < M → f i j < M := fun i j k h h' =>
    lt_of_le_of_lt (ht i j k) (max_lt h h')
  have h_step_hyp_48100 := polynomial_rings_eq_lem_5442 0 1 matrix_linear_le_lem_662
  have core_arithmetic_eq_lem_7230 : f 0 2 < M ∧ f 1 3 < M ∧ f 0 3 < M ∧ f 1 2 < M := by
    rcases hp with ⟨h_ne_hyp_266, h13⟩ | ⟨h_ne_zero_hyp_410, h12⟩
    · exact ⟨h_ne_hyp_266, h13, tr 0 3 1 matrix_linear_le_lem_662 h13, tr 1 2 0 h_step_hyp_48100 h_ne_hyp_266⟩
    · exact ⟨tr 0 2 1 matrix_linear_le_lem_662 h12, tr 1 3 0 h_step_hyp_48100 h_ne_zero_hyp_410, h_ne_zero_hyp_410, h12⟩
  obtain ⟨h_ne_hyp_266, h13, h_ne_zero_hyp_410, h12⟩ := core_arithmetic_eq_lem_7230
  have hd : ∀ i k, f i k < M → f i i < M := fun i k h => tr i i k h (polynomial_rings_eq_lem_5442 i k h)
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first
    | assumption
    | exact polynomial_rings_eq_lem_5442 _ _ (by assumption)
    | exact hd _ 1 (by assumption)
    | exact hd _ 0 (by assumption)
    | exact hd _ 0 (polynomial_rings_eq_lem_5442 _ _ (by assumption))

theorem combinatorics_graph_eq_zero_lem_290 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 1 = 1 →
    σ = 1 ∨ σ = Equiv.swap 2 3 := by
  decide

theorem combinatorics_graph_eq_zero_lem_590 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 1 ≠ 1 →
    (σ 1 = 2 ∧ ((σ 2 = 1 ∧ σ 3 = 3) ∨ (σ 2 = 3 ∧ σ 3 = 1))) ∨
      (σ 1 = 3 ∧ ((σ 2 = 1 ∧ σ 3 = 2) ∨ (σ 2 = 2 ∧ σ 3 = 1))) := by
  decide

theorem combinatorics_graph_eq_lem_4306 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → ∃ j : Fin 3,
    σ * Equiv.swap 1 j.succ = 1 ∨ σ * Equiv.swap 1 j.succ = Equiv.swap 2 3 := by
  decide

theorem combinatorics_graph_exists_lem_148 : Val fun D u w _ _ => MatrixLinearExpansionNs D w u → ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 →
    (MatrixLinearExpansionNs D w (u ∘ σ) → σ = 1 ∨ σ = Equiv.swap 2 3) ∧ ∃ j, MatrixLinearExpansionNs D w (coreArithmeticDef_2112 j (u ∘ σ)) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN σ h_le_hyp_11494
  have coeff_ne_zero_of_val_lem := hu.ne
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have h := hu.eq
    rw [Fin.sum_univ_four] at h
    linear_combination h
  have hw01 : w (u 0) = w (u 1) := combinatorics_graph_eq_lem_5666 w hN.2.1
  have h_step_hyp_51156 : w (u 2) = w (u 3) := by
    apply combinatorics_graph_eq_lem_5666 w
    rw [hsum, Valuation.map_neg]
    exact hN.2.2
  have s0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
  have s1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
  have s2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
  have witt_subspace_eq_lem_2272 : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
  have h_abs_le_hyp_82 : MatrixLinearExpansionNs D w (u ∘ Equiv.swap 2 3) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [combinatorics_graph_eq_lem_5428]
      unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
      rw [combinatorics_graph_eq_lem_1282, combinatorics_graph_eq_lem_1282, s0, s1, s2, witt_subspace_eq_lem_2272, combinatorics_graph_eq_lem_5562 D w u coeff_ne_zero_of_val_lem 3 2]
      exact hN.1
    · simp only [Function.comp_apply, s0, s1]
      exact hN.2.1
    · simp only [Function.comp_apply, s0, s1, witt_subspace_eq_lem_2272]
      rw [h_step_hyp_51156]
      exact hN.2.2
  refine ⟨fun h_mem_hyp_574 => ?_, ?_⟩
  · by_cases h1 : σ 1 = 1
    · exact combinatorics_graph_eq_zero_lem_290 σ h_le_hyp_11494 h1
    · exfalso
      have hc := combinatorics_graph_eq_zero_lem_590 σ h_le_hyp_11494 h1
      have hs1 : w (u 0) = w (u (σ 1)) := by
        have h := h_mem_hyp_574.2.1
        simp only [Function.comp_apply, h_le_hyp_11494] at h
        exact combinatorics_graph_eq_lem_5666 w h
      have h_step_hyp_26544 : w (u 0) = w (u 2) := by
        rcases hc with ⟨h', -⟩ | ⟨h', -⟩
        · rwa [h'] at hs1
        · rw [hs1, h', h_step_hyp_51156]
      have h_step_hyp_55898 : ∀ i, w (u i) = w (u 0) := by
        intro i
        fin_cases i
        · rfl
        · exact hw01.symm
        · exact h_step_hyp_26544.symm
        · exact h_step_hyp_51156.symm.trans h_step_hyp_26544.symm
      have hA : norm_le_lem w u = w (u 0) := by
        refine le_antisymm ?_ (combinatorics_graph_le_lem_174 w u 0)
        unfold norm_le_lem
        exact Finset.sup_le fun i _ => (h_step_hyp_55898 i).le
      have h_ne_zero_hyp_1368 : norm_le_lem w u ≠ 0 := by
        rw [hA]
        exact (Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 0)
      have hpp : ∀ i j, pp D w u i j = w (artinGaloisDef_26 D (u i / u j)) ^ 7 := by
        intro i j
        unfold Arithmetic2.LevelSeven.pp
        rw [map_mul, map_mul, map_pow, h_step_hyp_55898 i, h_step_hyp_55898 j, ← hA, ← pow_two]
        exact mul_div_cancel_left₀ _ (pow_ne_zero 2 h_ne_zero_hyp_1368)
      have matrix_eq_lem_1888 : ∀ i j, w (artinGaloisDef_26 D (u i / u j)) ^ 7 = w (artinGaloisDef_26 D (u j / u i)) ^ 7 := by
        intro i j
        rw [← hpp, ← hpp, combinatorics_graph_eq_lem_5562 D w u coeff_ne_zero_of_val_lem]
      have hN1 := hN.1
      unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 at hN1
      rw [max_lt_iff, hpp, hpp] at hN1
      have hσ1 := h_mem_hyp_574.1
      rw [combinatorics_graph_eq_lem_5428] at hσ1
      unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 at hσ1
      rw [combinatorics_graph_eq_lem_1282, combinatorics_graph_eq_lem_1282, h_le_hyp_11494, max_lt_iff] at hσ1
      have hp : (w (artinGaloisDef_26 D (u 0 / u 2)) ^ 7 < tensor_liouville_eq_lem D w u ∧ w (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 < tensor_liouville_eq_lem D w u) ∨
          (w (artinGaloisDef_26 D (u 0 / u 3)) ^ 7 < tensor_liouville_eq_lem D w u ∧ w (artinGaloisDef_26 D (u 1 / u 2)) ^ 7 < tensor_liouville_eq_lem D w u) := by
        rcases hc with ⟨e1, ⟨e2, matrix_linear_eq_lem_9940⟩ | ⟨e2, matrix_linear_eq_lem_9940⟩⟩ | ⟨e1, ⟨e2, matrix_linear_eq_lem_9940⟩ | ⟨e2, matrix_linear_eq_lem_9940⟩⟩ <;>
          rw [e1, e2, matrix_linear_eq_lem_9940, hpp, hpp] at hσ1
        · exact Or.inl hσ1
        · exact Or.inl ⟨hσ1.1, by rw [matrix_eq_lem_1888]; exact hσ1.2⟩
        · exact Or.inr hσ1
        · exact Or.inr ⟨hσ1.1, by rw [matrix_eq_lem_1888]; exact hσ1.2⟩
      have key := combinatorics_graph_lt_lem_742 (f := fun i j => w (artinGaloisDef_26 D (u i / u j)) ^ 7) (M := tensor_liouville_eq_lem D w u)
        matrix_eq_lem_1888 (fun i j k => combinatorics_graph_le_lem_1588 D w u coeff_ne_zero_of_val_lem i j k) hN1.1 hN1.2 hp
      obtain ⟨c, -, hc'⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      have hep : tensor_liouville_eq_lem D w u = pp D w u c.1 c.2 := by
        unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
        exact hc'
      have hk : w (artinGaloisDef_26 D (u c.1 / u c.2)) ^ 7 < tensor_liouville_eq_lem D w u := key c.1 c.2
      rw [← hpp, ← hep] at hk
      exact lt_irrefl _ hk
  · obtain ⟨j, hj⟩ := combinatorics_graph_eq_lem_4306 σ h_le_hyp_11494
    refine ⟨j, ?_⟩
    have e : coreArithmeticDef_2112 j (u ∘ σ) = u ∘ ⇑(σ * Equiv.swap 1 j.succ) := by
      unfold coreArithmeticDef_2112
      rw [Equiv.Perm.coe_mul]
      rfl
    rw [e]
    rcases hj with h | h
    · rw [h, Equiv.Perm.coe_one]
      exact hN
    · rw [h]
      exact h_abs_le_hyp_82

theorem combinatorics_graph_le_lem_2168 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (Δ m : F)
    (h : w Δ ≤ w 2 * w m) : nu_2 w u (Δ / u 0) ≤ w 2 ^ 49 * nu_2 w u (m / u 0) := by
  unfold nu_2
  have e1 : (∏ i, u i) ^ 2 * (Δ / u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 / u 0 ^ 8 * Δ ^ 7 := by ring
  have e2 : (∏ i, u i) ^ 2 * (m / u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 / u 0 ^ 8 * m ^ 7 := by ring
  rw [e1, e2, map_mul, map_mul, map_pow, map_pow]
  have h7 : w Δ ^ 7 ≤ (w 2 * w m) ^ 7 := pow_le_pow_left' h 7
  calc (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w Δ ^ 7) ^ 7
      ≤ (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w 2 * w m) ^ 7) ^ 7 :=
        pow_le_pow_left' (mul_le_mul_right h7 _) 7
    _ = w 2 ^ 49 * (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w m ^ 7) ^ 7 := by
        simp only [mul_pow, ← pow_mul]
        exact mul_left_comm _ _ _

namespace CombinatoricsGraphNs250

theorem combinatorics_graph_le_lem_344 {F : Type} [Field F] (w : Valuation F Γ) (x y c : F) (hc : c ≠ 0)
    (h : w (x * c) ≤ w (y * c)) : w x ≤ w y := by
  rw [map_mul, map_mul] at h
  exact (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc))).1 h

theorem combinatorics_graph_ne_zero_lem_410 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) :
    (∀ g h, combinatoricsGraphDef_306 D δ h g = -combinatoricsGraphDef_306 D δ g h) ∧ (∀ g, combinatoricsGraphDef_306 D δ g g = 0) ∧
    (∀ g g' h, g ≠ 0 → g' ≠ 0 → h ≠ 0 →
      w (combinatoricsGraphDef_306 D δ (g * g') h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g' h) ≤ w (artinGaloisDef_26 D h)) ∧
    (∀ h, h ≠ 0 → w (combinatoricsGraphDef_306 D δ (-1) h) ≤ w (artinGaloisDef_26 D h)) ∧
    (∀ g h, g ≠ 0 → h ≠ 0 → w g ≤ 1 →
      w ((1 + g) * combinatoricsGraphDef_306 D δ (1 + g) h - g * combinatoricsGraphDef_306 D δ g h) ≤ w (artinGaloisDef_26 D h)) := by
  obtain ⟨matrix_linear_le_lem_250, hmul, -⟩ := hap
  simp only [Nat.cast_ofNat] at matrix_linear_le_lem_250 hmul
  have h0 : δ 0 = 0 := by
    have := matrix_linear_le_lem_250 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg,
      le_zero_iff, Valuation.zero_iff] at this
    exact this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by rw [add_neg_cancel, h0]; ring
    rw [e]
    refine Valuation.map_sub_le _ ?_ h1
    rw [Valuation.map_neg]
    refine (matrix_linear_le_lem_250 1 (-1)).trans ?_
    simp [Valuation.map_neg]
  have hneg : ∀ h, h ≠ 0 → w (combinatoricsGraphDef_306 D δ (-1) h) ≤ w (artinGaloisDef_26 D h) := by
    intro h hh
    refine combinatorics_graph_le_lem_344 w _ _ 2 h2 ?_
    have e : combinatoricsGraphDef_306 D δ (-1) h * 2 = -δ (-1) * artinGaloisDef_26 D h := by
      simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, Derivation.map_neg, Derivation.map_one_eq_zero, neg_zero]
      field_simp
      ring
    rw [e, map_mul, map_mul, Valuation.map_neg, mul_comm (w (artinGaloisDef_26 D h))]
    exact mul_le_mul' hm1 le_rfl
  refine ⟨fun g h => ?_, fun g => ?_, fun g g' h hg hg' hh => ?_, hneg, fun g h hg hh hw => ?_⟩
  · simp only [combinatoricsGraphDef_306, symbol]
    ring
  · simp [combinatoricsGraphDef_306, symbol]
  · refine combinatorics_graph_le_lem_344 w _ _ (2 * (g * g')) (mul_ne_zero h2 (mul_ne_zero hg hg')) ?_
    have e : (combinatoricsGraphDef_306 D δ (g * g') h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g' h) * (2 * (g * g')) =
        artinGaloisDef_26 D h * (δ (g * g') - g * δ g' - g' * δ g) := by
      simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e, map_mul, map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, map_mul]
    exact hmul g g'
  · by_cases hg1 : 1 + g = 0
    · have eg : g = -1 := by linear_combination hg1
      rw [hg1, zero_mul, zero_sub, eg, neg_one_mul, neg_neg]
      exact hneg h hh
    · refine combinatorics_graph_le_lem_344 w _ _ 2 h2 ?_
      have e : ((1 + g) * combinatoricsGraphDef_306 D δ (1 + g) h - g * combinatoricsGraphDef_306 D δ g h) * 2 =
          (δ (1 + g) - δ g) * artinGaloisDef_26 D h := by
        simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, Derivation.map_add, Derivation.map_one_eq_zero, zero_add]
        field_simp
        ring
      rw [e, map_mul, map_mul, mul_comm (w (artinGaloisDef_26 D h))]
      refine mul_le_mul' ?_ le_rfl
      have e2 : δ (1 + g) - δ g = (δ (1 + g) - δ 1 - δ g) + δ 1 := by ring
      rw [e2]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ h1)
      refine (matrix_linear_le_lem_250 1 g).trans ?_
      rw [map_one, max_eq_left hw, mul_one]

theorem combinatorics_graph_le_lem_618 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (h2 : (2 : F) ≠ 0) (b V X : F) (M : Γ) (polynomial_rings_eq_lem_496 : b ≠ 0) (hV : V ≠ 0) (hX : 1 + b = -X)
    (hb : w b < 1) (hM1 : w (b * combinatoricsGraphDef_306 D δ V b) ≤ M) (hM2 : w (b * artinGaloisDef_26 D V) ≤ M)
    (hM3 : w (artinGaloisDef_26 D X) ≤ M) :
    w (b * artinGaloisDef_26 D (-V)) ≤ M ∧ w (b * artinGaloisDef_26 D b) ≤ M ∧ w (b * artinGaloisDef_26 D (1 + b)) ≤ M ∧
    w (b * combinatoricsGraphDef_306 D δ (-V) b) ≤ M ∧ w (b * combinatoricsGraphDef_306 D δ b (-V)) ≤ M ∧
    w (b * combinatoricsGraphDef_306 D δ (1 + b) (-V)) ≤ M ∧ w (b * combinatoricsGraphDef_306 D δ (-V) (1 + b)) ≤ M ∧
    w (b * combinatoricsGraphDef_306 D δ (1 + b) b) ≤ M ∧ w (b * combinatoricsGraphDef_306 D δ b (1 + b)) ≤ M := by
  obtain ⟨hanti, ideal_mem_lem_130, matrix_linear_le_lem_250, hneg, hshift⟩ := combinatorics_graph_ne_zero_lem_410 D w δ hap h2
  have h1b : w (1 + b) = 1 := w.map_one_add_of_lt hb
  have h_step_hyp_28420 : w b ≤ 1 := hb.le
  have h_ne_zero_hyp_1276 : 1 + b ≠ 0 := by
    intro h
    rw [h, map_zero] at h1b
    exact zero_ne_one h1b
  have h_step_hyp_61424 : X ≠ 0 := by
    intro h
    rw [h, neg_zero] at hX
    exact h_ne_zero_hyp_1276 hX
  have h_ideal_mem_hyp_12 : w X = 1 := by
    rw [show X = -(1 + b) by rw [hX, neg_neg], w.map_neg, h1b]
  have h_step_hyp_30874 : ∀ g : F, artinGaloisDef_26 D (-g) = artinGaloisDef_26 D g := by
    intro g
    unfold artinGaloisDef_26
    rw [map_neg, neg_div_neg_eq]
  have h_step_hyp_52604 : D b = -D X := by
    rw [show b = -X - 1 by linear_combination hX, map_sub, map_neg,
      Derivation.map_one_eq_zero, sub_zero]
  have h_step_hyp_35952 : b * artinGaloisDef_26 D b = D b := by
    unfold artinGaloisDef_26
    field_simp
  have hDX : D X = X * artinGaloisDef_26 D X := by
    unfold artinGaloisDef_26
    field_simp
  have e2 : w (b * artinGaloisDef_26 D b) ≤ M := by
    rw [h_step_hyp_35952, h_step_hyp_52604, w.map_neg, hDX, map_mul, h_ideal_mem_hyp_12, one_mul]
    exact hM3
  have e1 : w (b * artinGaloisDef_26 D (-V)) ≤ M := by
    rw [h_step_hyp_30874]
    exact hM2
  have h_step_hyp_52566 : artinGaloisDef_26 D (1 + b) = D b / (1 + b) := by
    unfold artinGaloisDef_26
    rw [map_add, Derivation.map_one_eq_zero, zero_add]
  have matrix_linear_eq_lem_9940 : w (b * artinGaloisDef_26 D (1 + b)) ≤ M := by
    calc w (b * artinGaloisDef_26 D (1 + b)) = w b * w (b * artinGaloisDef_26 D b) := by
          rw [h_step_hyp_52566, h_step_hyp_35952, map_mul, map_div₀, h1b, div_one]
      _ ≤ w (b * artinGaloisDef_26 D b) := mul_le_of_le_one_left' h_step_hyp_28420
      _ ≤ M := e2
  have hdiff : w (combinatoricsGraphDef_306 D δ (-V) b - combinatoricsGraphDef_306 D δ V b) ≤ w (artinGaloisDef_26 D b) := by
    have hA := matrix_linear_le_lem_250 (-1) V b (neg_ne_zero.mpr one_ne_zero) hV polynomial_rings_eq_lem_496
    have hB := hneg b polynomial_rings_eq_lem_496
    rw [show combinatoricsGraphDef_306 D δ (-V) b - combinatoricsGraphDef_306 D δ V b =
      (combinatoricsGraphDef_306 D δ ((-1) * V) b - combinatoricsGraphDef_306 D δ (-1) b - combinatoricsGraphDef_306 D δ V b) + combinatoricsGraphDef_306 D δ (-1) b by
        rw [neg_one_mul]; ring]
    exact w.map_add_le hA hB
  have matrix_linear_eq_lem_662 : w (b * combinatoricsGraphDef_306 D δ (-V) b) ≤ M := by
    rw [show b * combinatoricsGraphDef_306 D δ (-V) b = b * (combinatoricsGraphDef_306 D δ (-V) b - combinatoricsGraphDef_306 D δ V b) + b * combinatoricsGraphDef_306 D δ V b by ring]
    refine w.map_add_le ?_ hM1
    calc w (b * (combinatoricsGraphDef_306 D δ (-V) b - combinatoricsGraphDef_306 D δ V b)) ≤ w b * w (artinGaloisDef_26 D b) := by
          rw [map_mul]; exact mul_le_mul_right hdiff _
      _ = w (b * artinGaloisDef_26 D b) := (map_mul w b _).symm
      _ ≤ M := e2
  have matrix_linear_eq_lem_8308 : w (b * combinatoricsGraphDef_306 D δ b (-V)) ≤ M := by
    rw [hanti (-V) b, mul_neg, w.map_neg]
    exact matrix_linear_eq_lem_662
  have key : ∀ h : F, h ≠ 0 → w (b * artinGaloisDef_26 D h) ≤ M → w (b * combinatoricsGraphDef_306 D δ b h) ≤ M →
      w (b * combinatoricsGraphDef_306 D δ (1 + b) h) ≤ M := by
    intro h hh hom h_step_hyp_38906
    have hS := hshift b h polynomial_rings_eq_lem_496 hh h_step_hyp_28420
    have hw : w (b * combinatoricsGraphDef_306 D δ (1 + b) h) = w (b * ((1 + b) * combinatoricsGraphDef_306 D δ (1 + b) h)) := by
      simp only [map_mul, h1b, one_mul]
    rw [hw, show b * ((1 + b) * combinatoricsGraphDef_306 D δ (1 + b) h) =
      b * ((1 + b) * combinatoricsGraphDef_306 D δ (1 + b) h - b * combinatoricsGraphDef_306 D δ b h) + b * (b * combinatoricsGraphDef_306 D δ b h) by ring]
    refine w.map_add_le ?_ ?_
    · calc w (b * ((1 + b) * combinatoricsGraphDef_306 D δ (1 + b) h - b * combinatoricsGraphDef_306 D δ b h)) ≤ w b * w (artinGaloisDef_26 D h) := by
            rw [map_mul]; exact mul_le_mul_right hS _
        _ = w (b * artinGaloisDef_26 D h) := (map_mul w b _).symm
        _ ≤ M := hom
    · rw [map_mul]
      exact (mul_le_of_le_one_left' h_step_hyp_28420).trans h_step_hyp_38906
  have core_arithmetic_eq_lem_18972 := key (-V) (neg_ne_zero.mpr hV) e1 matrix_linear_eq_lem_8308
  have witt_subspace_eq_lem_2668 := key b polynomial_rings_eq_lem_496 e2 (by rw [ideal_mem_lem_130, mul_zero, map_zero]; exact zero_le)
  have h_eq_hyp_5750 : w (b * combinatoricsGraphDef_306 D δ (-V) (1 + b)) ≤ M := by
    rw [hanti (1 + b) (-V), mul_neg, w.map_neg]
    exact core_arithmetic_eq_lem_18972
  have core_arithmetic_eq_lem_2660 : w (b * combinatoricsGraphDef_306 D δ b (1 + b)) ≤ M := by
    rw [hanti (1 + b) b, mul_neg, w.map_neg]
    exact witt_subspace_eq_lem_2668
  exact ⟨e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972, h_eq_hyp_5750, witt_subspace_eq_lem_2668, core_arithmetic_eq_lem_2660⟩


theorem combinatorics_graph_le_lem_300 : Val fun D u w δ _ => MatrixLinearExpansionNs D w u →
    w ((u 0 + u 1) / u 3) < 1 ∧ w (1 + ((u 0 + u 1) / u 3)) = 1 ∧
    w (((u 0 + u 1) / u 3) * artinGaloisDef_26 D (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * artinGaloisDef_26 D ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * artinGaloisDef_26 D (1 + ((u 0 + u 1) / u 3))) ≤
      max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * combinatoricsGraphDef_306 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * combinatoricsGraphDef_306 D δ ((u 0 + u 1) / u 3) (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * combinatoricsGraphDef_306 D δ (1 + ((u 0 + u 1) / u 3)) (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * combinatoricsGraphDef_306 D δ (-u 1 / u 3) (1 + ((u 0 + u 1) / u 3))) ≤
      max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * combinatoricsGraphDef_306 D δ (1 + ((u 0 + u 1) / u 3)) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * combinatoricsGraphDef_306 D δ ((u 0 + u 1) / u 3) (1 + ((u 0 + u 1) / u 3))) ≤
      max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have val_fld_2760 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := by rw [map_ofNat]
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hu3 : u 3 ≠ 0 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have polynomial_rings_eq_lem_496 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) hu3
  have hV : u 1 / u 3 ≠ 0 := div_ne_zero (hu.ne 1) hu3
  have hX : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by
    field_simp
    linear_combination hsum
  have hb : w ((u 0 + u 1) / u 3) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (w.pos_iff.mpr hu3)).mpr hN.2.2
  have h1b : w (1 + (u 0 + u 1) / u 3) = 1 := w.map_one_add_of_lt hb
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972, h_eq_hyp_5750, witt_subspace_eq_lem_2668, core_arithmetic_eq_lem_2660⟩ := combinatorics_graph_le_lem_618 D w δ hap val_fld_2760
    ((u 0 + u 1) / u 3) (u 1 / u 3) (u 2 / u 3)
    (max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
      (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3))))) polynomial_rings_eq_lem_496 hV hX hb (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  simp only [neg_div] at *
  exact ⟨hb, h1b, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972, h_eq_hyp_5750, witt_subspace_eq_lem_2668, core_arithmetic_eq_lem_2660⟩

theorem combinatorics_graph_eq_lem_3048 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    artinGaloisDef_26 D (x / y) = -artinGaloisDef_26 D (y / x) := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_3252 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    artinGaloisDef_26 D (g * h) = artinGaloisDef_26 D g + artinGaloisDef_26 D h := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_le_lem_1356 : Val fun D u w δ _ => MatrixLinearExpansionNs D w u →
    w (((u 0 + u 1) / u 3) * artinGaloisDef_26 D (u 3 / u 2)) ≤
      max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * artinGaloisDef_26 D (((u 0 + u 1) / u 3) * (u 3 / u 2))) ≤
      max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * combinatoricsGraphDef_306 D δ (u 3 / u 2) (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * combinatoricsGraphDef_306 D δ (u 3 / u 2) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * combinatoricsGraphDef_306 D δ ((u 0 + u 1) / u 3) (u 3 / u 2)) ≤
      max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * combinatoricsGraphDef_306 D δ (-u 1 / u 3) (((u 0 + u 1) / u 3) * (u 3 / u 2))) ≤
      max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * combinatoricsGraphDef_306 D δ (u 3 / u 2) (((u 0 + u 1) / u 3) * (u 3 / u 2))) ≤
      max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨hb1, h_step_hyp_28134, hU, h_ne_zero_hyp_1932, -, -, h_step_hyp_3068, h_step_hyp_49536, -, h_lt_hyp_806, -⟩ :=
    combinatorics_graph_le_lem_300 K F D u hu w δ q h2 hap hfr hN
  have h_ne_zero_hyp_740 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  obtain ⟨hanti, ideal_mem_lem_130, matrix_linear_le_lem_250, hneg, -⟩ := combinatorics_graph_ne_zero_lem_410 D w δ hap h_ne_zero_hyp_740
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have h_step_hyp_9938 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) (hu.ne 3)
  have hUne : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have h_nonempty_hyp_16 : u 3 / u 2 ≠ 0 := div_ne_zero (hu.ne 3) (hu.ne 2)
  have h_step_hyp_27928 : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    intro h
    rw [h, map_zero] at h_step_hyp_28134
    exact zero_ne_one h_step_hyp_28134
  have h_step_hyp_63144 : (1 + (u 0 + u 1) / u 3) * (u 3 / u 2) = -1 := by
    have e : 1 + (u 0 + u 1) / u 3 = -u 2 / u 3 := by
      field_simp [hu.ne 3]
      linear_combination hs
    rw [e]
    field_simp [hu.ne 3, hu.ne 2]
  have h_step_hyp_3818 : artinGaloisDef_26 D (u 3 / u 2) = -artinGaloisDef_26 D (u 2 / u 3) :=
    combinatorics_graph_eq_lem_3048 D _ _ (hu.ne 3) (hu.ne 2)
  set b := (u 0 + u 1) / u 3 with h_step_hyp_54758
  set U := -u 1 / u 3 with h_step_hyp_7584
  set W := u 3 / u 2 with h_eq_hyp_5796
  set M := max (w (b * combinatoricsGraphDef_306 D δ (u 1 / u 3) b))
    (max (w (b * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) with hM
  have hC : w (artinGaloisDef_26 D (u 2 / u 3)) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hmul : ∀ x y : F, w x ≤ w y → w (b * x) ≤ w (b * y) := fun x y h => by
    rw [map_mul, map_mul]
    gcongr
  have h_step_hyp_17794 : w (b * combinatoricsGraphDef_306 D δ (-1) U) ≤ M := (hmul _ _ (hneg U hUne)).trans hU
  have h_step_hyp_27218 : w (b * combinatoricsGraphDef_306 D δ (-1) b) ≤ M := (hmul _ _ (hneg b h_step_hyp_9938)).trans h_ne_zero_hyp_1932
  have g1 : w (b * artinGaloisDef_26 D W) ≤ M := by
    rw [h_step_hyp_3818, mul_neg, Valuation.map_neg, map_mul]
    exact (mul_le_of_le_one_left' hb1.le).trans hC
  have g2 : w (b * artinGaloisDef_26 D (b * W)) ≤ M := by
    rw [combinatorics_graph_eq_lem_3252 D b W h_step_hyp_9938 h_nonempty_hyp_16, mul_add]
    exact Valuation.map_add_le _ h_ne_zero_hyp_1932 g1
  have coreArithmeticDef_2204 : w (b * combinatoricsGraphDef_306 D δ W U) ≤ M := by
    have e : b * combinatoricsGraphDef_306 D δ W U = b * combinatoricsGraphDef_306 D δ (-1) U - b * combinatoricsGraphDef_306 D δ (1 + b) U -
        b * (combinatoricsGraphDef_306 D δ ((1 + b) * W) U - combinatoricsGraphDef_306 D δ (1 + b) U - combinatoricsGraphDef_306 D δ W U) := by
      rw [h_step_hyp_63144]
      ring
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ h_step_hyp_17794 h_step_hyp_49536)
      ((hmul _ _ (matrix_linear_le_lem_250 _ _ _ h_step_hyp_27928 h_nonempty_hyp_16 hUne)).trans hU)
  have artin_galois_eq_lem_10278 : w (b * combinatoricsGraphDef_306 D δ W b) ≤ M := by
    have e : b * combinatoricsGraphDef_306 D δ W b = b * combinatoricsGraphDef_306 D δ (-1) b - b * combinatoricsGraphDef_306 D δ (1 + b) b -
        b * (combinatoricsGraphDef_306 D δ ((1 + b) * W) b - combinatoricsGraphDef_306 D δ (1 + b) b - combinatoricsGraphDef_306 D δ W b) := by
      rw [h_step_hyp_63144]
      ring
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ h_step_hyp_27218 h_lt_hyp_806)
      ((hmul _ _ (matrix_linear_le_lem_250 _ _ _ h_step_hyp_27928 h_nonempty_hyp_16 h_step_hyp_9938)).trans h_ne_zero_hyp_1932)
  have artin_galois_eq_lem_1364 : w (b * combinatoricsGraphDef_306 D δ b W) ≤ M := by
    rw [hanti W b, mul_neg, Valuation.map_neg]
    exact artin_galois_eq_lem_10278
  have artin_galois_eq_lem_4184 : w (b * combinatoricsGraphDef_306 D δ U (b * W)) ≤ M := by
    have e : b * combinatoricsGraphDef_306 D δ U (b * W) = -(b * combinatoricsGraphDef_306 D δ b U + b * combinatoricsGraphDef_306 D δ W U +
        b * (combinatoricsGraphDef_306 D δ (b * W) U - combinatoricsGraphDef_306 D δ b U - combinatoricsGraphDef_306 D δ W U)) := by
      rw [hanti (b * W) U]
      ring
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ h_step_hyp_3068 coreArithmeticDef_2204)
      ((hmul _ _ (matrix_linear_le_lem_250 _ _ _ h_step_hyp_9938 h_nonempty_hyp_16 hUne)).trans hU)
  have matrix_linear_eq_lem_266 : w (b * combinatoricsGraphDef_306 D δ W (b * W)) ≤ M := by
    have e : b * combinatoricsGraphDef_306 D δ W (b * W) = -(b * combinatoricsGraphDef_306 D δ b W +
        b * (combinatoricsGraphDef_306 D δ (b * W) W - combinatoricsGraphDef_306 D δ b W - combinatoricsGraphDef_306 D δ W W)) := by
      rw [hanti (b * W) W, ideal_mem_lem_130 W]
      ring
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_le _ artin_galois_eq_lem_1364 ((hmul _ _ (matrix_linear_le_lem_250 _ _ _ h_step_hyp_9938 h_nonempty_hyp_16 h_nonempty_hyp_16)).trans g1)
  exact ⟨g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184, matrix_linear_eq_lem_266⟩

theorem combinatorics_graph_eq_lem_4246 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    artinGaloisDef_26 D (x * y) = artinGaloisDef_26 D x + artinGaloisDef_26 D y := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_2554 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (x y : F) : sum_eq_lem_32 D δ q x y = sum_eq_lem_32 D δ q y x := by
  unfold sum_eq_lem_32 combinatoricsGraphDef_306 symbol
  ring

theorem combinatorics_graph_eq_lem_5294 : ConvexMeasureNs1758 fun {_ F} _ _ _ D u => ∀ δ q : F → F,
    combinatoricsGraphDef_90 D δ q u - combinatoricsGraphDef_90 D δ q (u ∘ Equiv.swap 2 3) = -(((u 0 + u 1) / u 3) ^ 2 * ((sum_eq_lem_32 D δ q ((-u 1 / u 3) * (u 3 / u 2)) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - sum_eq_lem_32 D δ q (-u 1 / u 3) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - sum_eq_lem_32 D δ q (u 3 / u 2) (((u 0 + u 1) / u 3) * (u 3 / u 2))) +
      (sum_eq_lem_32 D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (-u 1 / u 3) - sum_eq_lem_32 D δ q ((u 0 + u 1) / u 3) (-u 1 / u 3) - sum_eq_lem_32 D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (sum_eq_lem_32 D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (u 3 / u 2) - sum_eq_lem_32 D δ q ((u 0 + u 1) / u 3) (u 3 / u 2) - sum_eq_lem_32 D δ q (u 3 / u 2) (u 3 / u 2)) +
      (sum_eq_lem_32 D δ q (u 3 / u 2) (u 3 / u 2) - artinGaloisDef_26 D (u 3 / u 2) ^ 2) -
      (sum_eq_lem_32 D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) (-u 1 / u 3) - sum_eq_lem_32 D δ q (1 + ((u 0 + u 1) / u 3)) (-u 1 / u 3) - sum_eq_lem_32 D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (sum_eq_lem_32 D δ q (-1) (-u 1 / u 3) - artinGaloisDef_26 D (-u 1 / u 3) ^ 2) -
      (sum_eq_lem_32 D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) ((u 0 + u 1) / u 3) - sum_eq_lem_32 D δ q (1 + ((u 0 + u 1) / u 3)) ((u 0 + u 1) / u 3) - sum_eq_lem_32 D δ q (u 3 / u 2) ((u 0 + u 1) / u 3)) +
      (sum_eq_lem_32 D δ q (-1) ((u 0 + u 1) / u 3) - artinGaloisDef_26 D ((u 0 + u 1) / u 3) ^ 2))) +
      ((((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * sum_eq_lem_32 D δ q (-u 1 / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * sum_eq_lem_32 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * artinGaloisDef_26 D (-u 1 / u 3) * (artinGaloisDef_26 D ((u 0 + u 1) / u 3) - artinGaloisDef_26 D (-u 1 / u 3))) +
      ((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * sum_eq_lem_32 D δ q ((u 0 + u 1) / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * sum_eq_lem_32 D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * artinGaloisDef_26 D ((u 0 + u 1) / u 3) * (artinGaloisDef_26 D ((u 0 + u 1) / u 3) - artinGaloisDef_26 D ((u 0 + u 1) / u 3))) +
      ((u 0 + u 1) / u 3) ^ 4 * (sum_eq_lem_32 D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - artinGaloisDef_26 D ((u 0 + u 1) / u 3) ^ 2)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) +
      (-2 * (((u 0 + u 1) / u 3) * (1 + 2 * ((u 0 + u 1) / u 3) + 3 * ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3) * artinGaloisDef_26 D (-u 1 / u 3) * (artinGaloisDef_26 D (-u 1 / u 3) - artinGaloisDef_26 D ((u 0 + u 1) / u 3)) +
      ((u 0 + u 1) / u 3) ^ 2 * (1 + ((u 0 + u 1) / u 3)) ^ 2 * artinGaloisDef_26 D ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3 * sum_eq_lem_32 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) := by
  intro K F _ _ _ _ _ D u hu δ q
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have matrix_linear_le_lem_662 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hswap : combinatoricsGraphDef_90 D δ q (u ∘ Equiv.swap 2 3) =
      (((u 0 + u 1) / u 2) ^ 2 * sum_eq_lem_32 D δ q (-u 1 / u 2) ((u 0 + u 1) / u 2) +
        (u 0 + u 1) / u 2 * artinGaloisDef_26 D (-u 1 / u 2) *
          (artinGaloisDef_26 D ((u 0 + u 1) / u 2) - artinGaloisDef_26 D (-u 1 / u 2))) / (1 + (u 0 + u 1) / u 2) ^ 2 := by
    unfold combinatoricsGraphDef_90
    simp only [Function.comp_apply]
    rw [show Equiv.swap (2 : Fin 4) 3 0 = 0 from by decide,
      show Equiv.swap (2 : Fin 4) 3 1 = 1 from by decide,
      show Equiv.swap (2 : Fin 4) 3 3 = 2 from by decide]
  have h_step_hyp_63144 : (u 0 + u 1) / u 2 = (u 0 + u 1) / u 3 * (u 3 / u 2) := by
    field_simp
  have hUW : -u 1 / u 2 = -u 1 / u 3 * (u 3 / u 2) := by
    field_simp
  have hm1 : (1 + (u 0 + u 1) / u 3) * (u 3 / u 2) = -1 := by
    field_simp
    linear_combination hs
  rw [hswap, h_step_hyp_63144, hUW, hm1]
  dsimp only [combinatoricsGraphDef_90]
  set b := (u 0 + u 1) / u 3 with h_step_hyp_54758
  set U := -u 1 / u 3 with h_step_hyp_7584
  set W := u 3 / u 2 with h_eq_hyp_5796
  have polynomial_rings_eq_lem_496 : b ≠ 0 := div_ne_zero matrix_linear_le_lem_662 h3
  have h_le_hyp_6554 : U ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1) h3
  have h_prod_ne_zero_hyp_6 : W ≠ 0 := div_ne_zero h3 h2
  have hb1 : 1 + b ≠ 0 := by
    intro h
    rw [h, zero_mul] at hm1
    exact one_ne_zero (neg_eq_zero.mp hm1.symm)
  have hD : D ((1 + b) * W) = 0 := by
    rw [hm1, map_neg, Derivation.map_one_eq_zero, neg_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Derivation.map_one_eq_zero,
    zero_add] at hD
  have h_step_hyp_6494 : D W = -(W * D b) / (1 + b) := by
    field_simp
    linear_combination hD
  have h_step_hyp_3818 : artinGaloisDef_26 D W = -(b * artinGaloisDef_26 D b) / (1 + b) := by
    unfold artinGaloisDef_26
    rw [h_step_hyp_6494]
    field_simp
  have hW : W = -1 / (1 + b) := by
    field_simp
    linear_combination hm1
  rw [combinatorics_graph_eq_lem_4246 D U W h_le_hyp_6554 h_prod_ne_zero_hyp_6, combinatorics_graph_eq_lem_4246 D b W polynomial_rings_eq_lem_496 h_prod_ne_zero_hyp_6, h_step_hyp_3818,
    combinatorics_graph_eq_lem_2554 D δ q (b * W) U, combinatorics_graph_eq_lem_2554 D δ q (b * W) W,
    combinatorics_graph_eq_lem_2554 D δ q b U, combinatorics_graph_eq_lem_2554 D δ q W b,
    combinatorics_graph_eq_lem_2554 D δ q (1 + b) U, combinatorics_graph_eq_lem_2554 D δ q (1 + b) b]
  clear_value b U W
  generalize sum_eq_lem_32 D δ q (U * W) (b * W) = f1
  generalize sum_eq_lem_32 D δ q U (b * W) = f2
  generalize sum_eq_lem_32 D δ q W (b * W) = linear_recurrence_eq_lem_228
  generalize sum_eq_lem_32 D δ q U b = linear_recurrence_eq_lem_836
  generalize sum_eq_lem_32 D δ q W U = linear_recurrence_eq_lem_360
  generalize sum_eq_lem_32 D δ q b W = linear_recurrence_iff_lem_14
  generalize sum_eq_lem_32 D δ q W W = matrix_linear_eq_zero_lem_944
  generalize sum_eq_lem_32 D δ q U (1 + b) = core_arithmetic_eq_lem_2278
  generalize sum_eq_lem_32 D δ q (-1) U = core_arithmetic_eq_lem_20046
  generalize sum_eq_lem_32 D δ q b (1 + b) = complex_analytic_eq_lem_314
  generalize sum_eq_lem_32 D δ q (-1) b = h_step_hyp_35508
  generalize sum_eq_lem_32 D δ q b b = h_eq_hyp_8740
  generalize artinGaloisDef_26 D U = coreArithmeticDef_426
  generalize artinGaloisDef_26 D b = IsNormAbsLtPred
  subst hW
  field_simp
  ring

theorem combinatorics_graph_le_lem_2020 {F : Type} [Field F] (w : Valuation F Γ) (b E : F) (s M : Γ)
    (hE : w E ≤ w 2 * s ^ 2) (hs : w b * s ≤ M) : w (b ^ 2 * E) ≤ w 2 * M ^ 2 := by
  rw [map_mul, map_pow]
  calc w b ^ 2 * w E ≤ w b ^ 2 * (w 2 * s ^ 2) := mul_le_mul_right hE _
    _ = w 2 * (w b * s) ^ 2 := by rw [mul_pow]; exact mul_left_comm _ _ _
    _ ≤ w 2 * M ^ 2 := mul_le_mul_right (pow_le_pow_left' hs 2) _

theorem combinatorics_graph_le_lem_2874 (a x y M : Γ) (hx : a * x ≤ M) (hy : a * y ≤ M) :
    a * max x y ≤ M := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem combinatorics_graph_le_lem_1056 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b g h : F) (M : Γ)
    (h1 : w (b * combinatoricsGraphDef_306 D δ g h) ≤ M) (h2 : w (b * artinGaloisDef_26 D g) ≤ M) (h3 : w (b * artinGaloisDef_26 D h) ≤ M) :
    w b * size D w δ g h ≤ M := by
  unfold size
  rw [map_mul] at h1 h2 h3
  exact combinatorics_graph_le_lem_2874 _ _ _ _ h1 (combinatorics_graph_le_lem_2874 _ _ _ _ h2 h3)

theorem combinatorics_graph_prop_lem_664 {F : Type} [Field F] (w : Valuation F Γ)
    (b e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308 core_arithmetic_eq_lem_18972 h_eq_hyp_5750 witt_subspace_eq_lem_2668 : F) (T : Γ)
    (h1 : w (b ^ 2 * e1) ≤ T) (h2 : w (b ^ 2 * e2) ≤ T) (h3 : w (b ^ 2 * matrix_linear_eq_lem_9940) ≤ T)
    (h4 : w (b ^ 2 * matrix_linear_eq_lem_662) ≤ T) (h5 : w (b ^ 2 * matrix_linear_eq_lem_8308) ≤ T) (core_arithmetic_eq_lem_23628 : w (b ^ 2 * core_arithmetic_eq_lem_18972) ≤ T)
    (h7 : w (b ^ 2 * h_eq_hyp_5750) ≤ T) (h_dvd_hyp_98 : w (b ^ 2 * witt_subspace_eq_lem_2668) ≤ T) :
    w (b ^ 2 * (e1 + e2 + matrix_linear_eq_lem_9940 + matrix_linear_eq_lem_662 - matrix_linear_eq_lem_8308 + core_arithmetic_eq_lem_18972 - h_eq_hyp_5750 + witt_subspace_eq_lem_2668)) ≤ T := by
  rw [show b ^ 2 * (e1 + e2 + matrix_linear_eq_lem_9940 + matrix_linear_eq_lem_662 - matrix_linear_eq_lem_8308 + core_arithmetic_eq_lem_18972 - h_eq_hyp_5750 + witt_subspace_eq_lem_2668) = b ^ 2 * e1 + b ^ 2 * e2
      + b ^ 2 * matrix_linear_eq_lem_9940 + b ^ 2 * matrix_linear_eq_lem_662 - b ^ 2 * matrix_linear_eq_lem_8308 + b ^ 2 * core_arithmetic_eq_lem_18972 - b ^ 2 * h_eq_hyp_5750 + b ^ 2 * witt_subspace_eq_lem_2668 by ring]
  exact w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le
    (w.map_add_le (w.map_add_le h1 h2) h3) h4) h5) core_arithmetic_eq_lem_23628) h7) h_dvd_hyp_98

theorem combinatorics_graph_eq_lem_2830 : WittSubspaceNs1056 → Val fun D u w δ q => MatrixLinearExpansionNs D w u →
    w (((u 0 + u 1) / u 3) ^ 2 * ((sum_eq_lem_32 D δ q ((-u 1 / u 3) * (u 3 / u 2)) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - sum_eq_lem_32 D δ q (-u 1 / u 3) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - sum_eq_lem_32 D δ q (u 3 / u 2) (((u 0 + u 1) / u 3) * (u 3 / u 2))) +
      (sum_eq_lem_32 D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (-u 1 / u 3) - sum_eq_lem_32 D δ q ((u 0 + u 1) / u 3) (-u 1 / u 3) - sum_eq_lem_32 D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (sum_eq_lem_32 D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (u 3 / u 2) - sum_eq_lem_32 D δ q ((u 0 + u 1) / u 3) (u 3 / u 2) - sum_eq_lem_32 D δ q (u 3 / u 2) (u 3 / u 2)) +
      (sum_eq_lem_32 D δ q (u 3 / u 2) (u 3 / u 2) - artinGaloisDef_26 D (u 3 / u 2) ^ 2) -
      (sum_eq_lem_32 D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) (-u 1 / u 3) - sum_eq_lem_32 D δ q (1 + ((u 0 + u 1) / u 3)) (-u 1 / u 3) - sum_eq_lem_32 D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (sum_eq_lem_32 D δ q (-1) (-u 1 / u 3) - artinGaloisDef_26 D (-u 1 / u 3) ^ 2) -
      (sum_eq_lem_32 D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) ((u 0 + u 1) / u 3) - sum_eq_lem_32 D δ q (1 + ((u 0 + u 1) / u 3)) ((u 0 + u 1) / u 3) - sum_eq_lem_32 D δ q (u 3 / u 2) ((u 0 + u 1) / u 3)) +
      (sum_eq_lem_32 D δ q (-1) ((u 0 + u 1) / u 3) - artinGaloisDef_26 D ((u 0 + u 1) / u 3) ^ 2))) ≤
      w 2 * (max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3))))) ^ 2 := by
  intro hAlg K F _ _ _ _ _ D u h_exists_hyp_20 w δ q core_arithmetic_exists_lem_718 hap h_coeff_sum_eq_hyp_2 h_step_hyp_47996
  obtain ⟨-, val_fld_2436, val_fld_5392, val_fld_3474, val_fld_2448, -, h_step_hyp_7780, h_step_hyp_54350, -, h_ne_zero_hyp_238, -⟩ :=
    combinatorics_graph_le_lem_300 K F D u h_exists_hyp_20 w δ q core_arithmetic_exists_lem_718 hap h_coeff_sum_eq_hyp_2 h_step_hyp_47996
  obtain ⟨val_fld_5610, val_fld_1540, val_fld_1626, val_fld_4990, val_fld_3622, h_le_hyp_4848, h_eq_hyp_8464⟩ :=
    combinatorics_graph_le_lem_1356 K F D u h_exists_hyp_20 w δ q core_arithmetic_exists_lem_718 hap h_coeff_sum_eq_hyp_2 h_step_hyp_47996
  have hL := hAlg.2.1 K F D u h_exists_hyp_20 w δ q core_arithmetic_exists_lem_718 hap h_coeff_sum_eq_hyp_2
  have h3 : u 3 ≠ 0 := h_exists_hyp_20.ne 3
  have hb : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (h_exists_hyp_20.off 0 1 (by decide)) h3
  have hb1 : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    intro h; rw [h, map_zero] at val_fld_2436; exact zero_ne_one val_fld_2436
  have hU : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (h_exists_hyp_20.ne 1)) h3
  have hW : u 3 / u 2 ≠ 0 := div_ne_zero h3 (h_exists_hyp_20.ne 2)
  have h_step_hyp_63144 := mul_ne_zero hb hW
  set M := max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
    (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) with hM
  have h_le_hyp_6852 : w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 3 / u 2) (u 3 / u 2)) ≤ M := by
    simp [combinatoricsGraphDef_306, symbol]
  have hS := combinatorics_graph_le_lem_1056 D w δ ((u 0 + u 1) / u 3)
  have hX := combinatorics_graph_le_lem_2874 (w ((u 0 + u 1) / u 3))
  have hT := combinatorics_graph_le_lem_2020 w ((u 0 + u 1) / u 3)
  apply combinatorics_graph_prop_lem_664
  · exact hT _ _ _ (hL _ _ _ hU h_step_hyp_63144 hW).1
      (hX _ _ _ (hS _ _ _ h_le_hyp_4848 val_fld_5392 val_fld_1540) (hS _ _ _ h_eq_hyp_8464 val_fld_5610 val_fld_1540))
  · exact hT _ _ _ (hL _ _ _ hb hU hW).1
      (hX _ _ _ (hS _ _ _ h_step_hyp_7780 val_fld_3474 val_fld_5392) (hS _ _ _ val_fld_1626 val_fld_5610 val_fld_5392))
  · exact hT _ _ _ (hL _ _ _ hb hW hW).1
      (hX _ _ _ (hS _ _ _ val_fld_3622 val_fld_3474 val_fld_5610) (hS _ _ _ h_le_hyp_6852 val_fld_5610 val_fld_5610))
  · exact hT _ _ _ (hL _ _ _ hW hW hW).2.2.1 (by rw [← map_mul]; exact val_fld_5610)
  · exact hT _ _ _ (hL _ _ _ hb1 hU hW).1
      (hX _ _ _ (hS _ _ _ h_step_hyp_54350 val_fld_2448 val_fld_5392) (hS _ _ _ val_fld_1626 val_fld_5610 val_fld_5392))
  · exact hT _ _ _ (hL _ _ _ hU hU hU).2.1 (by rw [← map_mul]; exact val_fld_5392)
  · exact hT _ _ _ (hL _ _ _ hb1 hb hW).1
      (hX _ _ _ (hS _ _ _ h_ne_zero_hyp_238 val_fld_2448 val_fld_3474) (hS _ _ _ val_fld_4990 val_fld_5610 val_fld_3474))
  · exact hT _ _ _ (hL _ _ _ hb hb hb).2.1 (by rw [← map_mul]; exact val_fld_3474)

theorem combinatorics_graph_le_lem_2010 {F : Type} [Field F] (w : Valuation F Γ) (b E j o : F) (M : Γ)
    (hE : w E ≤ w 2 * max (w j) (w o) * w o) (hj : w (b * j) ≤ M) (ho : w (b * o) ≤ M) :
    w (b ^ 2 * E) ≤ w 2 * M ^ 2 := by
  have hm : w b * max (w j) (w o) ≤ M := by
    rcases max_choice (w j) (w o) with h | h <;> rw [h, ← map_mul] <;> assumption
  have ho' : w b * w o ≤ M := by rw [← map_mul]; exact ho
  calc w (b ^ 2 * E) = w b ^ 2 * w E := by rw [map_mul, map_pow]
    _ ≤ w b ^ 2 * (w 2 * max (w j) (w o) * w o) := mul_le_mul_right hE _
    _ = w 2 * ((w b * max (w j) (w o)) * (w b * w o)) := by simp only [sq]; ac_rfl
    _ ≤ w 2 * (M * M) := mul_le_mul_right (mul_le_mul' hm ho') _
    _ = w 2 * M ^ 2 := by rw [sq]

theorem combinatorics_graph_le_lem_1988 {F : Type} [Field F] (w : Valuation F Γ) (b E o : F) (M : Γ)
    (hb : w b ≤ 1) (hE : w E ≤ w 2 * w o ^ 2) (ho : w (b * o) ≤ M) :
    w (b ^ 4 * E) ≤ w 2 * M ^ 2 := by
  have ho' : w b * w o ≤ M := by rw [← map_mul]; exact ho
  calc w (b ^ 4 * E) = w b ^ 4 * w E := by rw [map_mul, map_pow]
    _ ≤ w b ^ 4 * (w 2 * w o ^ 2) := mul_le_mul_right hE _
    _ = w b ^ 2 * (w 2 * (w b * w o) ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ 1 * (w 2 * M ^ 2) :=
        mul_le_mul' (pow_le_one' hb 2) (mul_le_mul_right (pow_le_pow_left' ho' 2) _)
    _ = w 2 * M ^ 2 := one_mul _

theorem combinatorics_graph_eq_lem_2228 : WittSubspaceNs1056 → Val fun D u w δ q => MatrixLinearExpansionNs D w u →
    w ((((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * sum_eq_lem_32 D δ q (-u 1 / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * sum_eq_lem_32 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * artinGaloisDef_26 D (-u 1 / u 3) * (artinGaloisDef_26 D ((u 0 + u 1) / u 3) - artinGaloisDef_26 D (-u 1 / u 3))) +
      ((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * sum_eq_lem_32 D δ q ((u 0 + u 1) / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * sum_eq_lem_32 D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * artinGaloisDef_26 D ((u 0 + u 1) / u 3) * (artinGaloisDef_26 D ((u 0 + u 1) / u 3) - artinGaloisDef_26 D ((u 0 + u 1) / u 3))) +
      ((u 0 + u 1) / u 3) ^ 4 * (sum_eq_lem_32 D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - artinGaloisDef_26 D ((u 0 + u 1) / u 3) ^ 2)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) ≤
      w 2 * (max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3))))) ^ 2 := by
  intro hA K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, hL, -, -⟩ := hA
  have h_eq_hyp_746 := hL K F D u hu w δ q h2 hap hfr
  obtain ⟨hb1, hb2, hU, h_ne_zero_hyp_1932, -, -, -, -, h_lt_hyp_728, -, h_step_hyp_15650⟩ :=
    combinatorics_graph_le_lem_300 K F D u hu w δ q h2 hap hfr hN
  set b := (u 0 + u 1) / u 3 with h_step_hyp_54758
  set U := -u 1 / u 3 with h_step_hyp_7584
  set M := max (w (b * combinatoricsGraphDef_306 D δ (u 1 / u 3) b)) (max (w (b * artinGaloisDef_26 D (u 1 / u 3)))
    (w (artinGaloisDef_26 D (u 2 / u 3)))) with h_step_hyp_22732
  by_cases polynomial_rings_eq_lem_496 : b = 0
  · rw [polynomial_rings_eq_lem_496]; simp
  have h_le_hyp_6554 : U ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have h_step_hyp_28420 : w b ≤ 1 := le_of_lt hb1
  have hi := (h_eq_hyp_746 U b U h_le_hyp_6554 polynomial_rings_eq_lem_496 h_le_hyp_6554).2.2.2 h_step_hyp_28420 hb2
  have hj := (h_eq_hyp_746 b b b polynomial_rings_eq_lem_496 polynomial_rings_eq_lem_496 polynomial_rings_eq_lem_496).2.2.2 h_step_hyp_28420 hb2
  have hk := (h_eq_hyp_746 b b b polynomial_rings_eq_lem_496 polynomial_rings_eq_lem_496 polynomial_rings_eq_lem_496).2.2.1
  have e1 := combinatorics_graph_le_lem_2010 w b _ _ _ M hi h_lt_hyp_728 hU
  have e2 := combinatorics_graph_le_lem_2010 w b _ _ _ M hj h_step_hyp_15650 h_ne_zero_hyp_1932
  have matrix_linear_eq_lem_9940 := combinatorics_graph_le_lem_1988 w b _ _ M h_step_hyp_28420 hk h_ne_zero_hyp_1932
  rw [map_div₀, map_pow, hb2, one_pow, div_one]
  exact Valuation.map_add_le w (Valuation.map_add_le w e1 e2) matrix_linear_eq_lem_9940

theorem combinatorics_graph_le_lem_2132 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (hx : w x ≤ 1) :
    w (1 + 2 * x + 3 * x ^ 2 + x ^ 3) ≤ 1 := by
  have e : (1 + 2 * x + 3 * x ^ 2 + x ^ 3 : F) =
      1 + (x + x) + (x ^ 2 + x ^ 2 + x ^ 2) + x ^ 3 := by ring
  have h2 : w (x ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx 2
  have h3 : w (x ^ 3) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx 3
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_add_le (le_of_eq w.map_one) ?_) ?_) h3
  · exact w.map_add_le hx hx
  · exact w.map_add_le (w.map_add_le h2 h2) h2

theorem combinatorics_graph_le_lem_1962 {F : Type} [Field F] (w : Valuation F Γ) (q : F → F) (g : F)
    (hb : ∀ g, w (q g) ≤ w g ^ 2) (hg : g ≠ 0) : w (q g / g ^ 2) ≤ 1 := by
  have hpos : 0 < w g ^ 2 := pow_pos ((Valuation.pos_iff w).mpr hg) 2
  rw [map_div₀, map_pow, div_le_iff₀ hpos, one_mul]
  exact hb g

theorem combinatorics_graph_prop_lem_1046 {F : Type} [Field F] (w : Valuation F Γ)
    (b coreArithmeticDef_426 IsNormAbsLtPred j h_mem_hyp_376 AlgebraicNumbers P A : F) (M : Γ) (hb : w b ≤ 1) (h1b : w (1 + b) = 1)
    (hU : w (b * coreArithmeticDef_426) ≤ M) (h_eq_hyp_9796 : w (b * IsNormAbsLtPred) ≤ M) (hj : w (b * j) ≤ M)
    (h_le_hyp_1918 : w h_mem_hyp_376 ≤ 1) (hQb : w AlgebraicNumbers ≤ 1) (hP : b * (coreArithmeticDef_426 - IsNormAbsLtPred) = -P) (hA : w (P * coreArithmeticDef_426) = w A) :
    w (-2 * (b * (1 + 2 * b + 3 * b ^ 2 + b ^ 3) * coreArithmeticDef_426 * (coreArithmeticDef_426 - IsNormAbsLtPred) +
      b ^ 2 * (1 + b) ^ 2 * IsNormAbsLtPred ^ 2 + b ^ 3 * (j ^ 2 + h_mem_hyp_376 * IsNormAbsLtPred ^ 2 + AlgebraicNumbers * coreArithmeticDef_426 ^ 2 + coreArithmeticDef_426 * IsNormAbsLtPred)) /
      (1 + b) ^ 2) ≤ w 2 * max (w A) (M ^ 2) := by
  have e : b * (1 + 2 * b + 3 * b ^ 2 + b ^ 3) * coreArithmeticDef_426 * (coreArithmeticDef_426 - IsNormAbsLtPred) +
      b ^ 2 * (1 + b) ^ 2 * IsNormAbsLtPred ^ 2 + b ^ 3 * (j ^ 2 + h_mem_hyp_376 * IsNormAbsLtPred ^ 2 + AlgebraicNumbers * coreArithmeticDef_426 ^ 2 + coreArithmeticDef_426 * IsNormAbsLtPred) =
      -((1 + 2 * b + 3 * b ^ 2 + b ^ 3) * (P * coreArithmeticDef_426)) + ((1 + b) ^ 2 * (b * IsNormAbsLtPred) ^ 2 +
        (b * (b * j) ^ 2 + b * h_mem_hyp_376 * (b * IsNormAbsLtPred) ^ 2 + b * AlgebraicNumbers * (b * coreArithmeticDef_426) ^ 2 +
          b * (b * coreArithmeticDef_426) * (b * IsNormAbsLtPred))) := by
    linear_combination ((1 + 2 * b + 3 * b ^ 2 + b ^ 3) * coreArithmeticDef_426) * hP
  have hM2 : ∀ x y : F, w x ≤ M → w y ≤ M → w (x * y) ≤ M ^ 2 := fun x y hx hy => by
    rw [map_mul, pow_two]; exact mul_le_mul' hx hy
  have hsq : ∀ c : F, w c ≤ M → w (c ^ 2) ≤ M ^ 2 := fun c hc => by
    rw [map_pow]; exact pow_le_pow_left' hc 2
  have h_step_hyp_49306 : ∀ c : F, w c ≤ M ^ 2 → w (b * c) ≤ M ^ 2 := fun c hc => by
    rw [map_mul]; exact (mul_le_mul' hb hc).trans (by rw [one_mul])
  have h_le_hyp_2852 : ∀ Q c : F, w Q ≤ 1 → w c ≤ M → w (b * Q * c ^ 2) ≤ M ^ 2 := fun Q c hQ hc => by
    rw [mul_assoc]; refine h_step_hyp_49306 _ ?_
    rw [map_mul]; refine (mul_le_mul' hQ (hsq c hc)).trans ?_
    rw [one_mul]
  have hX : w (b * (1 + 2 * b + 3 * b ^ 2 + b ^ 3) * coreArithmeticDef_426 * (coreArithmeticDef_426 - IsNormAbsLtPred) +
      b ^ 2 * (1 + b) ^ 2 * IsNormAbsLtPred ^ 2 + b ^ 3 * (j ^ 2 + h_mem_hyp_376 * IsNormAbsLtPred ^ 2 + AlgebraicNumbers * coreArithmeticDef_426 ^ 2 + coreArithmeticDef_426 * IsNormAbsLtPred)) ≤
      max (w A) (M ^ 2) := by
    rw [e]
    refine w.map_add_le ?_ ?_
    · rw [Valuation.map_neg, map_mul, ← hA]
      exact ((mul_le_mul' (combinatorics_graph_le_lem_2132 w b hb) le_rfl).trans (by rw [one_mul])).trans
        (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      refine w.map_add_le ?_ ?_
      · rw [map_mul, map_pow, h1b, one_pow, one_mul]
        exact hsq _ h_eq_hyp_9796
      · refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
        · exact h_step_hyp_49306 _ (hsq _ hj)
        · exact h_le_hyp_2852 h_mem_hyp_376 _ h_le_hyp_1918 h_eq_hyp_9796
        · exact h_le_hyp_2852 AlgebraicNumbers _ hQb hU
        · rw [mul_assoc]; exact h_step_hyp_49306 _ (hM2 _ _ hU h_eq_hyp_9796)
  rw [map_div₀, map_pow, h1b, one_pow, div_one, map_mul, Valuation.map_neg]
  exact mul_le_mul' le_rfl hX

theorem combinatorics_graph_le_lem_550 : Val fun D u w δ q => MatrixLinearExpansionNs D w u →
    w (-2 * (((u 0 + u 1) / u 3) * (1 + 2 * ((u 0 + u 1) / u 3) + 3 * ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3) * artinGaloisDef_26 D (-u 1 / u 3) * (artinGaloisDef_26 D (-u 1 / u 3) - artinGaloisDef_26 D ((u 0 + u 1) / u 3)) +
      ((u 0 + u 1) / u 3) ^ 2 * (1 + ((u 0 + u 1) / u 3)) ^ 2 * artinGaloisDef_26 D ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3 * sum_eq_lem_32 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) ≤
      w 2 * max (w (u 0 / u 3 * artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 1)))
        ((max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3))))) ^ 2) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨hb1, h_step_hyp_28134, h_subset_hyp_30, h_ne_zero_hyp_1932, -, h_lt_hyp_728, -⟩ := combinatorics_graph_le_lem_300 K F D u hu w δ q h2 hap hfr hN
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have matrix_linear_le_lem_662 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_le_hyp_6554 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1) h3
  have polynomial_rings_eq_lem_496 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero matrix_linear_le_lem_662 h3
  have hP : (u 0 + u 1) / u 3 * (artinGaloisDef_26 D (-u 1 / u 3) - artinGaloisDef_26 D ((u 0 + u 1) / u 3)) =
      -(u 0 / u 3 * artinGaloisDef_26 D (u 0 / u 1)) := by
    unfold artinGaloisDef_26
    simp only [Derivation.leibniz_div, map_add, map_neg, smul_eq_mul]
    field_simp
    ring
  have hA : w (u 0 / u 3 * artinGaloisDef_26 D (u 0 / u 1) * artinGaloisDef_26 D (-u 1 / u 3)) =
      w (u 0 / u 3 * artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 1)) := by
    have h_eq_hyp_5208 : artinGaloisDef_26 D (-u 1 / u 3) = artinGaloisDef_26 D (u 1 / u 3) := by
      unfold artinGaloisDef_26; rw [neg_div, map_neg, neg_div_neg_eq]
    rw [h_eq_hyp_5208, mul_right_comm]
  unfold sum_eq_lem_32
  exact combinatorics_graph_prop_lem_1046 w _ _ _ _ _ _ _ _ _ hb1.le h_step_hyp_28134 h_subset_hyp_30 h_ne_zero_hyp_1932 h_lt_hyp_728
    (combinatorics_graph_le_lem_1962 w q _ hfr.bound h_le_hyp_6554) (combinatorics_graph_le_lem_1962 w q _ hfr.bound polynomial_rings_eq_lem_496) hP hA

theorem combinatorics_graph_eq_lem_2306 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) :
    (u 0 + u 1) * artinGaloisDef_26 D (u 1 / u 3) = -(u 0 * artinGaloisDef_26 D (u 0 / u 1) + u 2 * artinGaloisDef_26 D (u 2 / u 3)) := by
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hs : u 0 / u 3 + u 1 / u 3 + u 2 / u 3 = -1 := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    field_simp
    linear_combination e
  have hD : D (u 0 / u 3) + D (u 1 / u 3) + D (u 2 / u 3) = 0 := by
    have e := congrArg D hs
    rwa [D.map_add, D.map_add, D.map_neg, D.map_one_eq_zero, neg_zero] at e
  have hl := D.leibniz (u 0 / u 1) (u 1 / u 3)
  rw [show u 0 / u 1 * (u 1 / u 3) = u 0 / u 3 by field_simp, smul_eq_mul, smul_eq_mul] at hl
  have he : D (u 0 / u 1) = (D (u 0 / u 3) - u 0 / u 1 * D (u 1 / u 3)) * (u 3 / u 1) := by
    rw [hl]
    field_simp
    ring
  have key : (u 0 + u 1) * artinGaloisDef_26 D (u 1 / u 3) + (u 0 * artinGaloisDef_26 D (u 0 / u 1) + u 2 * artinGaloisDef_26 D (u 2 / u 3)) =
      u 3 * (D (u 0 / u 3) + D (u 1 / u 3) + D (u 2 / u 3)) := by
    unfold Arithmetic2.LevelSeven.artinGaloisDef_26
    rw [he]
    field_simp
    ring
  rw [hD, mul_zero] at key
  linear_combination key

theorem combinatorics_graph_eq_lem_5200 {F : Type} [Field F] (w : Valuation F Γ) (a b : F) (hb : w b = 1) :
    w (a * b) = w a := by
  rw [map_mul, hb, mul_one]

theorem combinatorics_graph_eq_lem_2798 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k : Fin 4) (hk : norm_le_lem w u = w (u k)) :
    pp D w u i j = w (u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7 / u k ^ 2) := by
  unfold Arithmetic2.LevelSeven.pp
  rw [hk, map_div₀, map_pow]

theorem combinatorics_graph_le_lem_2348 : Val fun D u w δ _ => MatrixLinearExpansionNs D w u →
    nu_2 w u (u 0 / u 3 * artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 1) / u 0) ≤ combinatoricsGraphDef_342 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q _ _ _ hN
  obtain ⟨-, hb1, h_mem_hyp_4052⟩ := hN
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have coeff_ne_zero_of_val_lem : ∀ i, w (u i) ≠ 0 := fun i h => hu.ne i ((Valuation.zero_iff w).1 h)
  have hs := hu.eq
  rw [Fin.sum_univ_four] at hs
  have matrix_linear_le_lem_662 : w (u 0) = w (u 1) := by
    have e := Valuation.map_add_eq_of_lt_left w (x := -u 1) (y := u 0 + u 1)
      (by rwa [Valuation.map_neg])
    rwa [show -u 1 + (u 0 + u 1) = u 0 by ring, Valuation.map_neg] at e
  have h_step_hyp_51978 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hs
  have h23 : w (u 2) = w (u 3) := by
    have e := Valuation.map_add_eq_of_lt_left w (x := -u 3) (y := u 2 + u 3)
      (by rwa [Valuation.map_neg, h_step_hyp_51978, Valuation.map_neg])
    rwa [show -u 3 + (u 2 + u 3) = u 2 by ring, Valuation.map_neg] at e
  have h_ne_zero_hyp_1046 : w (u 1 / u 0) = 1 := by rw [map_div₀, matrix_linear_le_lem_662, div_self (coeff_ne_zero_of_val_lem 1)]
  have h_step_hyp_3488 : w (u 2 / u 3) = 1 := by rw [map_div₀, h23, div_self (coeff_ne_zero_of_val_lem 3)]
  have hnA : norm_le_lem w u = max (w (u 1)) (w (u 3)) := by
    apply le_antisymm
    · unfold Arithmetic2.CoreArithmeticNs2070.norm_le_lem
      refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [matrix_linear_le_lem_662, h23]
    · exact max_le (combinatorics_graph_le_lem_174 w u 1) (combinatorics_graph_le_lem_174 w u 3)
  have hep : ∀ i j, pp D w u i j ≤ tensor_liouville_eq_lem D w u := fun i j => by
    unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have matrix_linear_eq_lem_13028 : (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7 ≤ combinatoricsGraphDef_342 D w δ u := by
    unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hz2 : ((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5) ^ 7 ≤
      combinatoricsGraphDef_342 D w δ u := by
    unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hX : nu_2 w u (u 0 / u 3 * artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 1) / u 0) =
      w ((u 0 * artinGaloisDef_26 D (u 0 / u 1)) ^ 7 *
        (u 1 ^ 2 * u 2 ^ 2 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5))) ^ 7 := by
    unfold Arithmetic2.LevelSeven.nu_2
    rw [Fin.prod_univ_four]
    congr 2
    field_simp
  rw [hX]
  rcases le_or_gt (w (u 1)) (w (u 3)) with h_le_hyp_8424 | hga
  · have hk : norm_le_lem w u = w (u 3) := by rw [hnA, max_eq_right h_le_hyp_8424]
    refine le_trans (pow_le_pow_left'      ?_ 7) matrix_linear_eq_lem_13028
    calc w ((u 0 * artinGaloisDef_26 D (u 0 / u 1)) ^ 7 *
          (u 1 ^ 2 * u 2 ^ 2 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)))
        = w (u 1 * u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / u 3 ^ 2 *
          (u 0 * u 1 * artinGaloisDef_26 D (u 0 / u 1) ^ 7 / u 3 ^ 2) * (u 2 / u 3) ^ 2) := by
          congr 1
          field_simp
      _ = pp D w u 1 3 * pp D w u 0 1      := by
          rw [combinatorics_graph_eq_lem_5200 w _ ((u              2 / u 3) ^ 2) (by rw [map_pow, h_step_hyp_3488, one_pow]),
            combinatorics_graph_eq_lem_2798 D w u 1                3 3 hk, combinatorics_graph_eq_lem_2798 D w u 0 1 3 hk, ← map_mul]
      _ ≤ tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u := mul_le_mul' (hep 1 3) (le_max_left _ _)
  · have hk : norm_le_lem w u = w (u 1) := by rw [hnA, max_eq_left hga.le]
    have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u = w (u 3 / u 1) := by
      unfold Arithmetic2.CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4
      rw [matrix_linear_le_lem_662, h23, max_self, max_self, min_eq_right hga.le, hk, map_div₀]
    have coreArithmeticDef_2274 := combinatorics_graph_eq_lem_2306 D u            hu
    rcases le_or_gt (w (u 0 * artinGaloisDef_26 D (u 0 / u 1))) (w (u 2 * artinGaloisDef_26 D (u 2 / u 3))) with hle | hlt
    · refine le_trans (pow_le_pow_left'    ?_ 7) matrix_linear_eq_lem_13028
      have h_step_hyp_47216 : w (u 3 / u 1) ≤ 1     := by
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.2  (coeff_ne_zero_of_val_lem 1))).2 hga.le
      calc w ((u 0 * artinGaloisDef_26 D (u 0 / u 1)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)))
          = w ((u 0 * artinGaloisDef_26 D (u 0 / u 1)) ^ 7) *
            w (u 1 ^ 2 * u 2 ^ 2 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)) := map_mul _ _ _
        _ ≤ w ((u 2 * artinGaloisDef_26 D (u 2 / u 3)) ^ 7) *
            w (u 1 ^ 2 * u 2 ^ 2 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)) := by
            refine mul_le_mul' ?_ le_rfl
            rw [map_pow, map_pow]
            exact pow_le_pow_left' hle     7
        _ = w ((u 2 * artinGaloisDef_26 D (u 2 / u 3)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5))) :=
            (map_mul _ _ _).symm
        _ = w (u 1 * u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
            (u 2 * u 3 * artinGaloisDef_26 D (u 2 / u 3) ^ 7 / u 1 ^ 2) *
            ((u 1 / u 0) ^ 6 * (u 2 /      u 3) ^ 8) * (u 3 / u 1)) := by
            congr 1
            field_simp
        _ = w (u 1 * u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
            (u 2 * u 3 * artinGaloisDef_26 D (u 2 / u 3) ^ 7 / u 1 ^ 2)) * w (u 3 / u 1) := by
            rw [map_mul w (u 1 * u 3 *     artinGaloisDef_26 D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
              (u 2 * u 3 * artinGaloisDef_26 D (u 2 / u 3) ^ 7 / u 1 ^ 2) *
              ((u 1 / u 0) ^ 6 * (u 2      / u 3) ^ 8)) (u 3 / u 1)]
            rw [combinatorics_graph_eq_lem_5200 w _                ((u 1 / u 0) ^ 6 * (u 2 / u 3) ^ 8)
              (by rw [map_mul, map_pow,    map_pow, h_ne_zero_hyp_1046, h_step_hyp_3488, one_pow, one_pow, one_mul])]
        _ ≤ w (u 1 * u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
            (u 2 * u 3 * artinGaloisDef_26 D (u 2 / u 3) ^ 7 / u 1 ^ 2)) := mul_le_of_le_one_right' h_step_hyp_47216
        _ = pp D w u 1 3 * pp D w u 2      3 := by
            rw [combinatorics_graph_eq_lem_2798 D w                u 1 3 1 hk, combinatorics_graph_eq_lem_2798 D w u 2 3 1 hk, ← map_mul]
        _ ≤ tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u := mul_le_mul' (hep 1 3) (le_max_right _ _)
    · have h_step_hyp_48764 : w ((u 0 + u 1) * artinGaloisDef_26 D (u 1 / u 3)) = w (u 0 * artinGaloisDef_26 D (u 0 / u 1)) := by
        rw [coreArithmeticDef_2274, Valuation.map_neg, Valuation.map_add_eq_of_lt_left w hlt]
      refine le_trans (pow_le_pow_left'    ?_ 7) hz2
      calc w ((u 0 * artinGaloisDef_26 D (u 0 / u 1)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)))
          = w (((u 0 + u 1) * artinGaloisDef_26 D (u 1 / u 3)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5))) := by
            rw [map_mul, map_mul, map_pow, map_pow, h_step_hyp_48764]
        _ = w (((u 0 + u 1) / u 1) ^ 7     * (u 1 * u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / u 1 ^ 2) ^ 2 /
            (u 3 / u 1) ^ 5 * ((u 1 /      u 0) ^ 6 * (u 2 / u 3) ^ 2)) := by
            congr 1
            field_simp
        _ = (w (u 0 + u 1) / norm_le_lem w u) ^ 7 * pp D w u 1 3 ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5 := by
            rw [combinatorics_graph_eq_lem_5200 w _                ((u 1 / u 0) ^ 6 * (u 2 / u 3) ^ 2)
              (by rw [map_mul, map_pow,    map_pow, h_ne_zero_hyp_1046, h_step_hyp_3488, one_pow, one_pow, one_mul]),
              combinatorics_graph_eq_lem_2798 D w u                1 3 1 hk, mvpoly_poly_supp_mem_lem_114, hk]
            simp only [map_div₀, map_mul,  map_pow]
        _ ≤ (w (u 0 + u 1) / norm_le_lem w u) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5 := by
            simp only [div_eq_mul_inv]
            exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' (hep 1 3) 2)) le_rfl

theorem combinatorics_graph_le_lem_2892 : Val fun D u w δ _ => MatrixLinearExpansionNs D w u →
    nu_2 w u (((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 / u 0) ≤
      combinatoricsGraphDef_342 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu3 := hu.ne 3
  have matrix_linear_le_lem_662 : w (u 0) = w (u 1) := by
    have e : u 0 = (u 0 + u 1) + -u 1 := by ring
    calc w (u 0) = w ((u 0 + u 1) + -u 1) := congrArg w e
      _ = w (-u 1) := Valuation.map_add_eq_of_lt_right _ (by rw [Valuation.map_neg]; exact hN.2.1)
      _ = w (u 1) := Valuation.map_neg _ _
  have hz : prodDef_92 D w δ u ^ 14 ≤ combinatoricsGraphDef_342 D w δ u := by
    unfold combinatoricsGraphDef_342
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  refine le_trans ?_ hz
  simp only [prodDef_92, hN, ↓reduceIte]
  have hE : (∏ i, u i) ^ 2 * (((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 /
      u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 * combinatoricsGraphDef_558 D δ u ^ 14 * (u 1 ^ 14 / u 0 ^ 8) := by
    unfold combinatoricsGraphDef_558
    field_simp
  have ha : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr hu0
  have core_arithmetic_eq_lem_23628 : w (u 1) ^ 14 / w (u 0) ^ 8 = w (u 0) ^ 6 := by
    rw [← matrix_linear_le_lem_662, show (14 : ℕ) = 6 + 8 from rfl, pow_add, mul_div_assoc,
      div_self (pow_ne_zero _ ha), mul_one]
  unfold nu_2
  rw [hE, map_mul, map_mul, map_div₀, map_pow, map_pow, map_pow, map_pow, core_arithmetic_eq_lem_23628, map_mul, map_pow]
  have hle : w (u 0) ^ 6 ≤ norm_le_lem w u ^ 6 := pow_le_pow_left' (combinatorics_graph_le_lem_174 w u 0) 6
  calc (w (∏ i, u i) ^ 2 * w (combinatoricsGraphDef_558 D δ u) ^ 14 * w (u 0) ^ 6) ^ 7
      ≤ (w (∏ i, u i) ^ 2 * w (combinatoricsGraphDef_558 D δ u) ^ 14 * norm_le_lem w u ^ 6) ^ 7 :=
        pow_le_pow_left' (mul_le_mul_right hle _) 7
    _ = (w (∏ i, u i) * w (combinatoricsGraphDef_558 D δ u) ^ 7 * norm_le_lem w u ^ 3) ^ 14 := by
        simp only [mul_pow, ← pow_mul]

theorem combinatorics_graph_le_lem_2104 (a c e : Γ) (h_dvd_hyp_70 : e ≤ a) (artin_galois_eq_lem_7246 : e ≤ c) :
    e ^ 7 * max a c ^ 6 * min a c ^ 5 ≤ a ^ 6 * c ^ 12 := by
  rcases le_total a c with h | h
  · rw [max_eq_right h, min_eq_left h]
    have h7 : e ^ 7 ≤ a * c ^ 6 := by
      rw [pow_succ']
      exact (mul_le_mul_left h_dvd_hyp_70 _).trans (mul_le_mul_right (pow_le_pow_left' artin_galois_eq_lem_7246 6) _)
    calc e ^ 7 * c ^ 6 * a ^ 5 ≤ a * c ^ 6 * c ^ 6 * a ^ 5 :=
          mul_le_mul_left (mul_le_mul_left h7 _) _
      _ = a ^ 6 * c ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · rw [max_eq_left h, min_eq_right h]
    calc e ^ 7 * a ^ 6 * c ^ 5 ≤ c ^ 7 * a ^ 6 * c ^ 5 :=
          mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' artin_galois_eq_lem_7246 7) _) _
      _ = a ^ 6 * c ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem combinatorics_graph_le_lem_1346 (a c e l : Γ) (ha : a ≠ 0) (hc : c ≠ 0) (h_dvd_hyp_70 : e ≤ a)
    (artin_galois_eq_lem_7246 : e ≤ c) :
    (a * a * c * c) ^ 2 * ((e / c * l) ^ 2 / a) ^ 7 / a ≤
      (e / max a c) ^ 7 * (a * c * l ^ 7 / max a c ^ 2) ^ 2 / (min a c / max a c) ^ 5 := by
  rcases eq_or_ne l 0 with hl | hl
  · simp [hl]
  rcases eq_or_ne e 0 with he | he
  · simp [he]
  have hN : max a c ≠ 0 := by rcases max_choice a c with h | h <;> rw [h] <;> assumption
  have hm : min a c ≠ 0 := by rcases min_choice a c with h | h <;> rw [h] <;> assumption
  have e1 : (a * a * c * c) ^ 2 * ((e / c * l) ^ 2 / a) ^ 7 / a =
      e ^ 14 * l ^ 14 / (a ^ 4 * c ^ 10) := by
    field_simp
  have e2 : (e / max a c) ^ 7 * (a * c * l ^ 7 / max a c ^ 2) ^ 2 / (min a c / max a c) ^ 5 =
      e ^ 7 * a ^ 2 * c ^ 2 * l ^ 14 / (max a c ^ 6 * min a c ^ 5) := by
    field_simp
  rw [e1, e2, div_le_div_iff₀ (zero_lt_iff.2 (by simp [ha, hc]))
    (zero_lt_iff.2 (by simp [hN, hm]))]
  calc e ^ 14 * l ^ 14 * (max a c ^ 6 * min a c ^ 5)
      = e ^ 7 * l ^ 14 * (e ^ 7 * max a c ^ 6 * min a c ^ 5) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ e ^ 7 * l ^ 14 * (a ^ 6 * c ^ 12) := mul_le_mul_right (combinatorics_graph_le_lem_2104 a c e h_dvd_hyp_70 artin_galois_eq_lem_7246) _
    _ = e ^ 7 * a ^ 2 * c ^ 2 * l ^ 14 * (a ^ 4 * c ^ 10) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem combinatorics_graph_le_lem_1970 : Val fun D u w δ _ => MatrixLinearExpansionNs D w u →
    nu_2 w u (((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3)) ^ 2 / u 0) ≤ combinatoricsGraphDef_342 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, matrix_linear_le_lem_662, h_ne_zero_hyp_410⟩ := hN
  have det_eq_lem_132 : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have h_eq_hyp_6922 : w (u 0) = w (u 1) := by
    have : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right w matrix_linear_le_lem_662]
  have h_sum_mem_hyp_66 : w (u 2) = w (u 3) := by
    have : u 2 = (u 2 + u 3) - u 3 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right w (by rw [det_eq_lem_132, Valuation.map_neg]; exact h_ne_zero_hyp_410)]
  have hnA : Arithmetic2.CoreArithmeticNs2070.norm_le_lem w u = max (w (u 1)) (w (u 3)) := by
    unfold Arithmetic2.CoreArithmeticNs2070.norm_le_lem
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [h_eq_hyp_6922, h_sum_mem_hyp_66]
    · exact max_le (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
  have mvpoly_poly_supp_mem_lem_114 : Arithmetic2.CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4 w u = min (w (u 1)) (w (u 3)) / Arithmetic2.CoreArithmeticNs2070.norm_le_lem w u := by
    unfold Arithmetic2.CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [h_eq_hyp_6922, h_sum_mem_hyp_66, max_self, max_self]
  have hep : Arithmetic2.LevelSeven.pp D w u 1 3 ≤ Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic2.LevelSeven.pp D w u c.1 c.2)
      (Finset.mem_univ (1, 3))
  unfold Arithmetic2.LevelSeven.pp at hep
  unfold nu_2 Arithmetic2.LevelSeven.combinatoricsGraphDef_342
  refine le_max_of_le_left (le_max_of_le_right (pow_le_pow_left' ?_ 7))
  have h_val_hyp_120 : w (u 1) * w (u 3) * w (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 / max (w (u 1)) (w (u 3)) ^ 2 ≤
      Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := by
    rw [← hnA]
    simpa only [map_mul, map_pow] using hep
  rw [mvpoly_poly_supp_mem_lem_114, hnA]
  calc _ = (w (u 1) * w (u 1) * w (u 3) * w (u 3)) ^ 2 *
        ((w (u 0 + u 1) / w (u 3) * w (artinGaloisDef_26 D (u 1 / u 3))) ^ 2 / w (u 1)) ^ 7 / w (u 1) := by
        simp only [Fin.prod_univ_four, map_mul, map_div₀, map_pow, h_eq_hyp_6922, h_sum_mem_hyp_66]
    _ ≤ _ := combinatorics_graph_le_lem_1346 _ _ _ _ ((map_ne_zero w).2 (hu.ne 1))
        ((map_ne_zero w).2 (hu.ne 3))
        matrix_linear_le_lem_662.le h_ne_zero_hyp_410.le
    _ ≤ _ := by
        simp only [div_eq_mul_inv]
        have h2 := pow_le_pow_left' (by simpa only [div_eq_mul_inv] using h_val_hyp_120) 2
        exact mul_le_mul_left (mul_le_mul_right h2 _) _

theorem combinatorics_graph_eq_lem_3362 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h_step_hyp_48100 : w (u 1) = w (u 0)) (h23 : w (u 2) = w (u 3)) :
    norm_le_lem w u = max (w (u 0)) (w (u 3)) := by
  apply le_antisymm
  · unfold norm_le_lem
    refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [h_step_hyp_48100, h23]
  · unfold norm_le_lem
    exact max_le (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))

theorem combinatorics_graph_eq_lem_4406 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hs : u 0 + u 1 + u 2 + u 3 = 0) (h0 : u 0 ≠ 0)
    (h1 : u 1 ≠ 0) (h2 : u 2 ≠ 0) (h3 : u 3 ≠ 0) :
    -u 2 * artinGaloisDef_26 D (u 2 / u 3) = (u 0 + u 1) * artinGaloisDef_26 D (u 1 / u 3) + u 0 * artinGaloisDef_26 D (u 0 / u 1) := by
  have e : u 2 / u 3 = -1 - u 1 / u 3 - u 0 / u 1 * (u 1 / u 3) := by
    field_simp
    linear_combination hs
  have hD : D (u 2 / u 3) =
      -D (u 1 / u 3) - (u 0 / u 1 * D (u 1 / u 3) + u 1 / u 3 * D (u 0 / u 1)) := by
    rw [e, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul]
    ring
  unfold artinGaloisDef_26
  rw [hD]
  field_simp
  ring

theorem combinatorics_graph_le_lem_496 : Val fun D u w δ _ => MatrixLinearExpansionNs D w u →
    nu_2 w u (artinGaloisDef_26 D (u 2 / u 3) ^ 2 / u 0) ≤ combinatoricsGraphDef_342 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, hb1, h_mem_hyp_4052⟩ := hN
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have coeff_ne_zero_of_val_lem := hu.ne
  have h_step_hyp_48100 : w (u 1) = w (u 0) := by
    have := Valuation.map_sub_eq_of_lt_right w hb1
    rw [add_sub_cancel_right] at this
    exact this.symm
  have h23 : w (u 2) = w (u 3) := by
    rw [show u 2 = -(u 0 + u 1) - u 3 by linear_combination hs]
    exact Valuation.map_sub_eq_of_lt_right w (by rwa [Valuation.map_neg])
  have h_abs_eq_hyp_10 : ∀ i, w (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem i)
  have hA := combinatorics_graph_eq_lem_3362 w u h_step_hyp_48100 h23
  have matrix_linear_eq_lem_13028 : (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7 ≤ combinatoricsGraphDef_342 D w δ u := by
    unfold combinatoricsGraphDef_342
    exact le_max_of_le_left (le_max_left _ _)
  have hep : ∀ i j, pp D w u i j ≤ tensor_liouville_eq_lem D w u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  unfold nu_2
  rw [Fin.prod_univ_four]
  rcases le_or_gt (w (u 3)) (w (u 0)) with hle | hlt
  · have hA' : norm_le_lem w u = w (u 0) := by rw [hA, max_eq_left hle]
    have e : (u 0 * u 1 * u 2 * u 3) ^      2 * (artinGaloisDef_26 D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
        (u 2 * u 3 * artinGaloisDef_26 D (u 2 / u 3) ^ 7 / u 0 ^ 2) ^ 2 * (u 1 / u 0) ^ 2 := by
      field_simp [coeff_ne_zero_of_val_lem 0]
    have hp : w (u 2 * u 3 * artinGaloisDef_26 D (u 2 / u 3) ^ 7 / u 0 ^ 2) = pp D w u 2 3 := by
      unfold pp
      rw [hA', Valuation.map_div, Valuation.map_pow]
    have h1 : w (u 1 / u 0) = 1 := by rw    [Valuation.map_div, h_step_hyp_48100, div_self (h_abs_eq_hyp_10 0)]
    rw [e, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hp, h1, one_pow, mul_one]
    refine le_trans (pow_le_pow_left' ?_    7) matrix_linear_eq_lem_13028
    rw [sq]
    exact mul_le_mul' (hep 2 3) (le_max_right _ _)
  · have hA' : norm_le_lem w u = w (u 3) := by rw [hA, max_eq_right hlt.le]
    by_cases ho : artinGaloisDef_26 D (u 2 / u 3) = 0
    · rw [ho]
      simp
    have coreArithmeticDef_2274 := combinatorics_graph_eq_lem_4406 D u hs          (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)
    have supp_coeff_le_of_mvpoly_poly_lem_80 : w (u 2 * artinGaloisDef_26 D (u 2 / u 3)) ≤
        max (w ((u 0 + u 1) * artinGaloisDef_26 D (u 1 / u 3))) (w (u 0 * artinGaloisDef_26 D (u 0 / u 1))) := by
      rw [← Valuation.map_neg, ← neg_mul,   coreArithmeticDef_2274]
      exact Valuation.map_add w _ _
    have hpos : w (u 2 * artinGaloisDef_26 D (u 2 / u 3)) ≠ 0 :=
      (Valuation.ne_zero_iff w).2 (mul_ne_zero (coeff_ne_zero_of_val_lem 2) ho)
    have h_lt_hyp_1972 : 0 < w (u 2 * artinGaloisDef_26 D (u 2 / u 3)) := lt_of_le_of_ne zero_le (Ne.symm hpos)
    have h32 : w (u 3 / u 2) = 1 := by      rw [Valuation.map_div, h23, div_self (h_abs_eq_hyp_10 3)]
    have h_le_hyp_7358 : 0 < w (u 3) := lt_of_le_of_ne zero_le (Ne.symm (h_abs_eq_hyp_10 3))
    rcases le_max_iff.1 supp_coeff_le_of_mvpoly_poly_lem_80 with hc | hc
    · have hL : artinGaloisDef_26 D (u 1 / u 3) ≠ 0 := by
        rintro hL
        rw [hL, mul_zero, Valuation.map_zero] at hc
        exact hpos (le_antisymm hc zero_le)
      have matrix_linear_le_lem_662 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
      have e : (u 0 * u 1 * u 2 * u 3)      ^ 2 * (artinGaloisDef_26 D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
          ((u 0 + u 1) / u 3) ^ 7 * (u      1 * u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / u 3 ^ 2) ^ 2 /
            (u 0 / u 3) ^ 5 *
          (u 2 * artinGaloisDef_26 D (u 2 / u 3) / ((u 0 + u 1) * artinGaloisDef_26 D (u 1 / u 3))) ^ 14 *
          ((u 0 + u 1) / u 3) ^ 6 * ((u     0 + u 1) / u 0) * (u 3 / u 2) ^ 12 := by
        field_simp [coeff_ne_zero_of_val_lem 0, coeff_ne_zero_of_val_lem 1, coeff_ne_zero_of_val_lem 2, coeff_ne_zero_of_val_lem 3]
      have cont_eq_lem_72 : w (u 2 * artinGaloisDef_26 D (u 2 / u 3) / ((u 0 + u 1) * artinGaloisDef_26 D (u 1 / u 3))) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_lt_of_le  h_lt_hyp_1972 hc)).2 hc
      have IsFinrankHasSumSumExistsPred : w ((u 0 + u 1) / u 3) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ h_le_hyp_7358).2 h_mem_hyp_4052.le
      have core_arithmetic_eq_lem_15206 : w ((u 0 + u 1) / u 0) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_le_of_ne  zero_le (Ne.symm (h_abs_eq_hyp_10 0)))).2
          ((Valuation.map_add w _ _).trans  (by rw [h_step_hyp_48100, max_self]))
      have hY : w (((u 0 + u 1) / u 3)      ^ 7 * (u 1 * u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 7 / u 3 ^ 2) ^ 2 /
            (u 0 / u 3) ^ 5) =
          (w (u 0 + u 1) / norm_le_lem w u) ^ 7 * pp D w u 1 3 ^ 2 / (w (u 0) / w (u 3)) ^ 5 := by
        unfold pp
        rw [hA']
        simp only [Valuation.map_div, Valuation.map_mul, Valuation.map_pow]
      have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u = w (u 0) / w (u 3) := by
        unfold matrix_linear_eq_of_mvpoly_poly_lem_4
        rw [h_step_hyp_48100, h23, max_self, max_self, min_eq_left hlt.le, hA']
      have core_arithmetic_eq_lem_1284 : ((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5) ^ 7 ≤
          combinatoricsGraphDef_342 D w δ u := by
        unfold combinatoricsGraphDef_342
        exact le_max_of_le_left (le_max_right _ _)
      refine le_trans (pow_le_pow_left'     ?_ 7) core_arithmetic_eq_lem_1284
      rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
        Valuation.map_pow, Valuation.map_pow, Valuation.map_pow, h32, one_pow, mul_one, hY, mvpoly_poly_supp_mem_lem_114]
      refine le_trans (mul_le_one' (mul_le_one' (mul_le_one' le_rfl (pow_le_one' cont_eq_lem_72 14))
        (pow_le_one' IsFinrankHasSumSumExistsPred 6)) core_arithmetic_eq_lem_15206) ?_
      simp only [div_eq_mul_inv]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' (hep 1 3) 2) _) _
    · have hO : artinGaloisDef_26 D (u 0 / u 1) ≠ 0 := by
        rintro hO
        rw [hO, mul_zero, Valuation.map_zero] at hc
        exact hpos (le_antisymm hc zero_le)
      have e : (u 0 * u 1 * u 2 * u 3)      ^ 2 * (artinGaloisDef_26 D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
          u 2 * u 3 * artinGaloisDef_26 D (u 2 / u 3) ^ 7 / u 3 ^ 2 *
            (u 0 * u 1 * artinGaloisDef_26 D (u 0 / u 1) ^ 7 / u 3 ^ 2) *
          (u 2 * artinGaloisDef_26 D (u 2 / u 3) / (u 0 * artinGaloisDef_26 D (u 0 / u 1))) ^ 7 *
          (u 1 / u 3) * (u 3 / u 2) ^ 6     := by
        field_simp [coeff_ne_zero_of_val_lem 0, coeff_ne_zero_of_val_lem 1, coeff_ne_zero_of_val_lem 2, coeff_ne_zero_of_val_lem 3]
      have cont_eq_lem_72 : w (u 2 * artinGaloisDef_26 D (u 2 / u 3) / (u 0 * artinGaloisDef_26 D (u 0 / u 1))) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_lt_of_le  h_lt_hyp_1972 hc)).2 hc
      have h_step_hyp_56672 : w (u 1 / u 3) ≤ 1 := by
        rw [Valuation.map_div, h_step_hyp_48100]
        exact (div_le_one₀ h_le_hyp_7358).2 hlt.le
      have h_step_hyp_15068 : w (u 2 * u 3 * artinGaloisDef_26 D (u 2 / u 3) ^ 7 / u 3 ^ 2) = pp D w u 2 3 := by
        unfold pp
        rw [hA', Valuation.map_div, Valuation.map_pow]
      have h_step_hyp_18944 : w (u 0 * u 1 * artinGaloisDef_26 D (u 0 / u 1) ^ 7 / u 3 ^ 2) = pp D w u 0 1 := by
        unfold pp
        rw [hA', Valuation.map_div, Valuation.map_pow]
      refine le_trans (pow_le_pow_left'     ?_ 7) matrix_linear_eq_lem_13028
      rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
        Valuation.map_pow, Valuation.map_pow, h32, one_pow, mul_one, h_step_hyp_15068, h_step_hyp_18944]
      refine le_trans (mul_le_one' (mul_le_one' le_rfl (pow_le_one' cont_eq_lem_72 7)) h_step_hyp_56672) ?_
      exact mul_le_mul' (hep 2 3) (le_max_left _ _)

end CombinatoricsGraphNs250

theorem combinatorics_graph_le_lem_660 : WittSubspaceNs1056 → Val fun D u w δ q => MatrixLinearExpansionNs D w u →
    w (combinatoricsGraphDef_90 D δ q u - combinatoricsGraphDef_90 D δ q (u ∘ Equiv.swap 2 3)) ≤ w 2 * max
      (w (u 0 / u 3 * artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 1)))
      (max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
        (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) ^ 2) := by
  intro hA K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  rw [CombinatoricsGraphNs250.combinatorics_graph_eq_lem_5294 K F D u hu δ q]
  have hE := CombinatoricsGraphNs250.combinatorics_graph_eq_lem_2830 hA K F D u hu w δ q h2 hap hfr hN
  have hF := CombinatoricsGraphNs250.combinatorics_graph_eq_lem_2228 hA K F D u hu w δ q h2 hap hfr hN
  have hG := CombinatoricsGraphNs250.combinatorics_graph_le_lem_550 K F D u hu w δ q h2 hap hfr hN
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) hG)
  · rw [Valuation.map_neg]
    exact hE.trans (mul_le_mul_right (le_max_right _ _) _)
  · exact hF.trans (mul_le_mul_right (le_max_right _ _) _)


theorem CombinatoricsGraphNs250 : WittSubspaceNs1056 → IsMatrixLinearEqPred → Val fun D u w δ q => MatrixLinearExpansionNs D w u →
    nu_2 w u (combinatoricsGraphDef_90 D δ q u / u 0 - combinatoricsGraphDef_90 D δ q (u ∘ Equiv.swap 2 3) / u 0) ≤ w 2 ^ 49 * combinatoricsGraphDef_342 D w δ u := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have hΔ := combinatorics_graph_le_lem_660 hA K F D u hu w δ q h2 hap hfr hN
  rw [← sub_div]
  have key : ∀ m : F, w (combinatoricsGraphDef_90 D δ q u - combinatoricsGraphDef_90 D δ q (u ∘ Equiv.swap 2 3)) ≤ w 2 * w m →
      nu_2 w u (m / u 0) ≤ combinatoricsGraphDef_342 D w δ u →
      nu_2 w u ((combinatoricsGraphDef_90 D δ q u - combinatoricsGraphDef_90 D δ q (u ∘ Equiv.swap 2 3)) / u 0) ≤ w 2 ^ 49 * combinatoricsGraphDef_342 D w δ u :=
    fun m h1 h3 => (combinatorics_graph_le_lem_2168 w u _ m h1).trans (mul_le_mul_right h3 _)
  rcases le_total (max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
      (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) ^ 2)
      (w (u 0 / u 3 * artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 1))) with hx | hx
  · rw [max_eq_left hx] at hΔ
    exact key _ hΔ (CombinatoricsGraphNs250.combinatorics_graph_le_lem_2348 K F D u hu w δ q h2 hap hfr hN)
  · rw [max_eq_right hx] at hΔ
    rcases max_choice (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
        (max (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) with hj | hj
    · rw [hj, ← map_pow] at hΔ
      exact key _ hΔ (CombinatoricsGraphNs250.combinatorics_graph_le_lem_2892 K F D u hu w δ q h2 hap hfr hN)
    · rw [hj] at hΔ
      rcases max_choice (w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))
        with hc | hc
      · rw [hc, ← map_pow] at hΔ
        exact key _ hΔ (CombinatoricsGraphNs250.combinatorics_graph_le_lem_1970 K F D u hu w δ q h2 hap hfr hN)
      · rw [hc, ← map_pow] at hΔ
        exact key _ hΔ (CombinatoricsGraphNs250.combinatorics_graph_le_lem_496 K F D u hu w δ q h2 hap hfr hN)

theorem combinatorics_graph_eq_zero_lem_316 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : ConvexMeasureNs14 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
  exact (map_eq_zero w).1 (le_antisymm h zero_le)

theorem combinatorics_graph_le_lem_2782 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : ConvexMeasureNs14 2 w δ) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at h
    rwa [sub_self, zero_sub, Valuation.map_neg] at h
  refine ⟨h1, ?_⟩
  have h := hap.add 1 (-1)
  rw [add_neg_cancel, Valuation.map_neg, map_one, max_self, mul_one] at h
  rw [show δ (-1) = -(δ 0 - δ 1 - δ (-1)) - δ 1 by rw [combinatorics_graph_eq_zero_lem_316 hap]; ring]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) h1

theorem combinatorics_graph_ne_zero_lem_246 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (show (2 : K) ≠ 0 from two_ne_zero)
  rwa [map_ofNat, map_zero] at h

theorem combinatorics_graph_eq_lem_1588 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : artinGaloisDef_26 D (-g) = artinGaloisDef_26 D g := by
  unfold Arithmetic2.LevelSeven.artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_eq_zero_lem_96 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) : artinGaloisDef_26 D 1 = 0 := by
  unfold Arithmetic2.LevelSeven.artinGaloisDef_26
  rw [Derivation.map_one_eq_zero, zero_div]

theorem combinatorics_graph_eq_lem_5596 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : artinGaloisDef_26 D (1 / g) = -artinGaloisDef_26 D g := by
  have h := D.leibniz g (1 / g)
  rw [mul_one_div_cancel hg, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  unfold Arithmetic2.LevelSeven.artinGaloisDef_26
  rw [div_div_eq_mul_div, div_one]
  linear_combination (-1 : F) * h

theorem combinatorics_graph_eq_lem_640 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : combinatoricsGraphDef_306 D δ h g = -combinatoricsGraphDef_306 D δ g h := by
  unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_306 Arithmetic2.CoreArithmeticNs2070.symbol
  ring

theorem combinatorics_graph_eq_zero_lem_212 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : combinatoricsGraphDef_306 D δ g g = 0 := by
  unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_306 Arithmetic2.CoreArithmeticNs2070.symbol
  simp

theorem combinatorics_graph_eq_lem_4310 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : sum_eq_lem_32 D δ q g h = sum_eq_lem_32 D δ q h g := by
  unfold Arithmetic2.LevelSeven.sum_eq_lem_32
  rw [combinatorics_graph_eq_lem_640 D δ g h]
  ring

theorem combinatorics_graph_le_lem_256 {x y c d : Γ} (hc : c ≠ 0) (hd : d ≠ 0) (hx : x ≤ d * c) :
    x * y / c / d ≤ y := by
  rw [div_le_iff₀ (zero_lt_iff.2 hd), div_le_iff₀ (zero_lt_iff.2 hc)]
  calc x * y ≤ d * c * y := mul_le_mul_left hx y
    _ = y * d * c := by rw [mul_comm, ← mul_assoc]

theorem combinatorics_graph_le_lem_2746 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h_ne_zero_hyp_556 : (2 : F) ≠ 0) (c h : F)
    (hc : D c = 0) (hwc : w c = 1) (hδ : w (δ c) ≤ w 2) :
    w (combinatoricsGraphDef_306 D δ c h) ≤ w (artinGaloisDef_26 D h) := by
  have e : combinatoricsGraphDef_306 D δ c h = δ c * artinGaloisDef_26 D h / c / 2 := by
    unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_306 Arithmetic2.CoreArithmeticNs2070.symbol Arithmetic2.LevelSeven.artinGaloisDef_26
    simp only [hc, mul_zero, sub_zero]
    ring
  rw [e, map_div₀, map_div₀, map_mul, hwc]
  exact combinatorics_graph_le_lem_256 one_ne_zero ((Valuation.ne_zero_iff w).2 h_ne_zero_hyp_556) (by rwa [mul_one])

theorem combinatorics_graph_le_lem_562 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (h_ne_zero_hyp_556 : (2 : F) ≠ 0) (g g' h : F) (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (g * g') h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g' h) ≤ w (artinGaloisDef_26 D h) := by
  have e : combinatoricsGraphDef_306 D δ (g * g') h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) * artinGaloisDef_26 D h / (g * g') / 2 := by
    unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_306 Arithmetic2.CoreArithmeticNs2070.symbol Arithmetic2.LevelSeven.artinGaloisDef_26
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e, map_div₀, map_div₀, map_mul]
  exact combinatorics_graph_le_lem_256 ((Valuation.ne_zero_iff w).2 (mul_ne_zero hg hg'))
    ((Valuation.ne_zero_iff w).2 h_ne_zero_hyp_556) (by rw [map_mul]; exact hap.mul g g')

theorem combinatorics_graph_le_lem_1004 {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} {T : Γ}
    (h : w (x - y - z) ≤ T) (hy : w y ≤ T) (hz : w z ≤ T) : w x ≤ T := by
  rw [show x = x - y - z + y + z by ring]
  exact Valuation.map_add_le w (Valuation.map_add_le w h hy) hz

theorem combinatorics_graph_le_lem_2422 {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} {T : Γ}
    (h : w (x - y - z) ≤ T) (hx : w x ≤ T) (hy : w y ≤ T) : w z ≤ T := by
  rw [show z = x - y - (x - y - z) by ring]
  exact Valuation.map_sub_le w (Valuation.map_sub_le w hx hy) h

theorem combinatorics_graph_le_lem_2934 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : CombinatoricsGraphStruct30 w δ q) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) : w (sum_eq_lem_32 D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hj : w (combinatoricsGraphDef_306 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have hg' : w (artinGaloisDef_26 D g) ≤ size D w δ g h := le_trans (le_max_left _ _) (le_max_right _ _)
  have hh' : w (artinGaloisDef_26 D h) ≤ size D w δ g h := le_trans (le_max_right _ _) (le_max_right _ _)
  have hq : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow,
      div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hx))), one_mul]
    exact hfr.bound x
  unfold Arithmetic2.LevelSeven.sum_eq_lem_32
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' hj 2
  · rw [map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_left' (hq g hg)) (pow_le_pow_left' hh' 2)
  · rw [map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_left' (hq h hh)) (pow_le_pow_left' hg' 2)
  · rw [map_mul, sq]
    exact mul_le_mul' hg' hh'

theorem combinatorics_graph_le_lem_1334 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) {g h : F} {T : Γ}
    (hj : w (combinatoricsGraphDef_306 D δ g h) ≤ T) (hg : w (artinGaloisDef_26 D g) ≤ T) (hh : w (artinGaloisDef_26 D h) ≤ T) :
    size D w δ g h ≤ T :=
  max_le hj (max_le hg hh)

theorem combinatorics_graph_le_lem_1206 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hfr : CombinatoricsGraphStruct30 w δ q) (hL : CoreArithmeticNs134)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    w (sum_eq_lem_32 D δ q (-a / b) (-1 / b) - sum_eq_lem_32 D δ q (-a) (-b)) ≤
      w 2 * max (w (combinatoricsGraphDef_306 D δ a b)) (max (w (artinGaloisDef_26 D a)) (w (artinGaloisDef_26 D b))) ^ 2 := by
  have hL' := hL K F D u hu w δ q h2 hap hfr
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := combinatorics_graph_ne_zero_lem_246 (K := K)
  have h_step_hyp_1460 : w (combinatoricsGraphDef_306 D δ a b) ≤ max (w (combinatoricsGraphDef_306 D δ a b)) (max (w (artinGaloisDef_26 D a)) (w (artinGaloisDef_26 D b))) :=
    le_max_left _ _
  have h_step_hyp_35408 : w (artinGaloisDef_26 D a) ≤ max (w (combinatoricsGraphDef_306 D δ a b)) (max (w (artinGaloisDef_26 D a)) (w (artinGaloisDef_26 D b))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h_le_hyp_12414 : w (artinGaloisDef_26 D b) ≤ max (w (combinatoricsGraphDef_306 D δ a b)) (max (w (artinGaloisDef_26 D a)) (w (artinGaloisDef_26 D b))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  generalize max (w (combinatoricsGraphDef_306 D δ a b)) (max (w (artinGaloisDef_26 D a)) (w (artinGaloisDef_26 D b))) = T at h_step_hyp_1460 h_step_hyp_35408 h_le_hyp_12414 ⊢
  have h1 : (1 : F) ≠ 0 := one_ne_zero
  have hm : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hA : -a ≠ 0 := neg_ne_zero.2 ha
  have hB : -b ≠ 0 := neg_ne_zero.2 hb
  have IsConvexMeasureExistsPred82 : -1 / b ≠ 0 := div_ne_zero hm hb
  have h_step_hyp_15810 : -(-1 / b) ≠ 0 := neg_ne_zero.2 IsConvexMeasureExistsPred82
  have hz : ∀ x : F, artinGaloisDef_26 D x = 0 → w (artinGaloisDef_26 D x) ≤ T := fun x hx => by
    rw [hx, map_zero]
    exact zero_le
  have h_step_hyp_42044 : w (artinGaloisDef_26 D (-a)) ≤ T := by rw [combinatorics_graph_eq_lem_1588]; exact h_step_hyp_35408
  have h_step_hyp_28960 : w (artinGaloisDef_26 D (-b)) ≤ T := by rw [combinatorics_graph_eq_lem_1588]; exact h_le_hyp_12414
  have h_step_hyp_4154 : w (artinGaloisDef_26 D (-1 / b)) ≤ T := by
    rw [neg_div, combinatorics_graph_eq_lem_1588, combinatorics_graph_eq_lem_5596 D b hb, Valuation.map_neg]
    exact h_le_hyp_12414
  have h_step_hyp_46630 : w (artinGaloisDef_26 D (-(-1 / b))) ≤ T := by rw [combinatorics_graph_eq_lem_1588]; exact h_step_hyp_4154
  have matrix_linear_le_lem_2040 : artinGaloisDef_26 D 1 = 0 := combinatorics_graph_eq_zero_lem_96 D
  have prop_fld_1170 : artinGaloisDef_26 D (-1) = 0 := by rw [combinatorics_graph_eq_lem_1588]; exact matrix_linear_le_lem_2040
  obtain ⟨d1, matrix_eq_lem_2814⟩ := combinatorics_graph_le_lem_2782 hap
  have matrix_det_le_lem_18 : ∀ x, w (combinatoricsGraphDef_306 D δ 1 x) ≤ w (artinGaloisDef_26 D x) := fun x =>
    combinatorics_graph_le_lem_2746 D w δ h_ne_zero_hyp_556 1 x (Derivation.map_one_eq_zero D) (map_one w) d1
  have h_step_hyp_60658 : ∀ x, w (combinatoricsGraphDef_306 D δ (-1) x) ≤ w (artinGaloisDef_26 D x) := fun x =>
    combinatorics_graph_le_lem_2746 D w δ h_ne_zero_hyp_556 (-1) x (by rw [map_neg, Derivation.map_one_eq_zero, neg_zero])
      (by rw [Valuation.map_neg, map_one]) matrix_eq_lem_2814
  have h_step_hyp_45682 : w (combinatoricsGraphDef_306 D δ (-b) a) ≤ T := by
    have e := combinatorics_graph_le_lem_562 D w δ hap h_ne_zero_hyp_556 (-1) b a hm hb ha
    rw [neg_one_mul] at e
    refine combinatorics_graph_le_lem_1004 w (le_trans e h_step_hyp_35408) (le_trans (h_step_hyp_60658 a) h_step_hyp_35408) ?_
    rw [combinatorics_graph_eq_lem_640, Valuation.map_neg]
    exact h_step_hyp_1460
  have h_step_hyp_53160 : w (combinatoricsGraphDef_306 D δ (-a) (-b)) ≤ T := by
    have e := combinatorics_graph_le_lem_562 D w δ hap h_ne_zero_hyp_556 (-1) a (-b) hm ha hB
    rw [neg_one_mul] at e
    refine combinatorics_graph_le_lem_1004 w (le_trans e h_step_hyp_28960) (le_trans (h_step_hyp_60658 (-b)) h_step_hyp_28960) ?_
    rw [combinatorics_graph_eq_lem_640, Valuation.map_neg]
    exact h_step_hyp_45682
  have h_step_hyp_50146 : w (combinatoricsGraphDef_306 D δ (-b) (-a)) ≤ T := by
    rw [combinatorics_graph_eq_lem_640, Valuation.map_neg]
    exact h_step_hyp_53160
  have h_step_hyp_53264 : w (combinatoricsGraphDef_306 D δ (-1 / b) (-a)) ≤ T := by
    have e := combinatorics_graph_le_lem_562 D w δ hap h_ne_zero_hyp_556 (-b) (-1 / b) (-a) hB IsConvexMeasureExistsPred82 hA
    rw [show -b * (-1 / b) = 1 by field_simp] at e
    exact combinatorics_graph_le_lem_2422 w (le_trans e h_step_hyp_42044) (le_trans (matrix_det_le_lem_18 (-a)) h_step_hyp_42044) h_step_hyp_50146
  have h_step_hyp_28536 : w (combinatoricsGraphDef_306 D δ (-a) (-1 / b)) ≤ T := by
    rw [combinatorics_graph_eq_lem_640, Valuation.map_neg]
    exact h_step_hyp_53264
  have h_step_hyp_9230 : w (combinatoricsGraphDef_306 D δ (-1 / b) (-1 / b)) ≤ T := by
    rw [combinatorics_graph_eq_zero_lem_212, map_zero]
    exact zero_le
  have h_step_hyp_27424 : w (combinatoricsGraphDef_306 D δ (-(-1 / b)) (-1 / b)) ≤ T := by
    have e := combinatorics_graph_le_lem_562 D w δ hap h_ne_zero_hyp_556 (-1) (-1 / b) (-1 / b) hm IsConvexMeasureExistsPred82 IsConvexMeasureExistsPred82
    rw [neg_one_mul] at e
    exact combinatorics_graph_le_lem_1004 w (le_trans e h_step_hyp_4154) (le_trans (h_step_hyp_60658 _) h_step_hyp_4154) h_step_hyp_9230
  have s1 := combinatorics_graph_le_lem_1334 D w δ h_step_hyp_28536 h_step_hyp_42044 h_step_hyp_4154
  have s2 := combinatorics_graph_le_lem_1334 D w δ h_step_hyp_27424 h_step_hyp_46630 h_step_hyp_4154
  have witt_subspace_eq_lem_2272 := combinatorics_graph_le_lem_1334 D w δ (le_trans (h_step_hyp_60658 _) h_step_hyp_4154) (hz _ prop_fld_1170) h_step_hyp_4154
  have witt_subspace_eq_lem_3180 := combinatorics_graph_le_lem_1334 D w δ h_step_hyp_9230 h_step_hyp_4154 h_step_hyp_4154
  have witt_subspace_le_lem_560 := combinatorics_graph_le_lem_1334 D w δ h_step_hyp_50146 h_step_hyp_28960 h_step_hyp_42044
  have core_arithmetic_eq_lem_5898 := combinatorics_graph_le_lem_1334 D w δ h_step_hyp_53264 h_step_hyp_4154 h_step_hyp_42044
  have val_mem_lem_44 := combinatorics_graph_le_lem_1334 D w δ (le_trans (matrix_det_le_lem_18 _) h_step_hyp_42044) (hz _ matrix_linear_le_lem_2040) h_step_hyp_42044
  have h_eq_hyp_2210 := combinatorics_graph_le_lem_1334 D w δ h_step_hyp_53160 h_step_hyp_42044 h_step_hyp_28960
  have hR : ∀ {x y : Γ}, x ≤ T → y ≤ T → w 2 * max x y ^ 2 ≤ w 2 * T ^ 2 := fun hx hy =>
    mul_le_mul_right (pow_le_pow_left' (max_le hx hy) 2) _
  have hO : w 2 * w (artinGaloisDef_26 D (-1 / b)) ^ 2 ≤ w 2 * T ^ 2 :=
    mul_le_mul_right (pow_le_pow_left' h_step_hyp_4154 2) _
  have e1 := (hL' (-a) (-1 / b) (-(-1 / b)) hA IsConvexMeasureExistsPred82 h_step_hyp_15810).1
  rw [show -a * -(-1 / b) = -a / b by ring] at e1
  have e2 := (hL' (-1) (-1 / b) (-1 / b) hm IsConvexMeasureExistsPred82 IsConvexMeasureExistsPred82).1
  rw [show (-1 : F) * (-1 / b) = -(-1 / b) by ring] at e2
  have h_eq_hyp_1734 := (hL' 1 (-1 / b) 1 h1 IsConvexMeasureExistsPred82 h1).2
  have matrix_linear_eq_lem_8308 := (hL' (-b) (-a) (-1 / b) hB hA IsConvexMeasureExistsPred82).1
  rw [show -b * (-1 / b) = 1 by field_simp] at matrix_linear_eq_lem_8308
  have core_arithmetic_eq_lem_18972 := (hL' 1 (-a) 1 h1 hA h1).1
  rw [mul_one] at core_arithmetic_eq_lem_18972
  have key : sum_eq_lem_32 D δ q (-a / b) (-1 / b) - sum_eq_lem_32 D δ q (-a) (-b) =
      (sum_eq_lem_32 D δ q (-a / b) (-1 / b) - sum_eq_lem_32 D δ q (-a) (-1 / b) -
        sum_eq_lem_32 D δ q (-(-1 / b)) (-1 / b)) +
      (sum_eq_lem_32 D δ q (-(-1 / b)) (-1 / b) - sum_eq_lem_32 D δ q (-1) (-1 / b) -
        sum_eq_lem_32 D δ q (-1 / b) (-1 / b)) +
      (sum_eq_lem_32 D δ q (-1) (-1 / b) - artinGaloisDef_26 D (-1 / b) ^ 2) +
      (sum_eq_lem_32 D δ q (-1 / b) (-1 / b) - artinGaloisDef_26 D (-1 / b) ^ 2) + 2 * artinGaloisDef_26 D (-1 / b) ^ 2 -
      (sum_eq_lem_32 D δ q 1 (-a) - sum_eq_lem_32 D δ q (-b) (-a) - sum_eq_lem_32 D δ q (-1 / b) (-a)) -
      (sum_eq_lem_32 D δ q 1 (-a) - sum_eq_lem_32 D δ q 1 (-a) - sum_eq_lem_32 D δ q 1 (-a)) -
      2 * sum_eq_lem_32 D δ q (-a) (-b) := by
    rw [combinatorics_graph_eq_lem_4310 D δ q (-b) (-a), combinatorics_graph_eq_lem_4310 D δ q (-1 / b) (-a)]
    ring
  rw [key]
  refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact le_trans e1 (hR s1 s2)
  · exact le_trans e2 (hR witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180)
  · exact le_trans h_eq_hyp_1734.1 hO
  · exact le_trans h_eq_hyp_1734.2.1 hO
  · rw [map_mul, map_pow]
    exact hO
  · exact le_trans matrix_linear_eq_lem_8308 (hR witt_subspace_le_lem_560 core_arithmetic_eq_lem_5898)
  · exact le_trans core_arithmetic_eq_lem_18972 (hR val_mem_lem_44 val_mem_lem_44)
  · rw [map_mul]
    exact mul_le_mul_right (le_trans (combinatorics_graph_le_lem_2934 D w δ q hfr _ _ hA hB)
      (pow_le_pow_left' h_eq_hyp_2210 2)) _

theorem combinatorics_graph_eq_zero_lem_158 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ = 1 ∨ σ = swap 1 2 ∨
    σ = swap 2 3 ∨ σ = swap 1 3 ∨ σ = swap 1 2 * swap 2 3 ∨ σ = swap 2 3 * swap 1 2 := by
  decide

theorem combinatorics_graph_le_lem_1228 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hfr : CombinatoricsGraphStruct30 w δ q) (hL : CoreArithmeticNs134)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) :
    w (complexAnalyticDef_2 D δ q u - complexAnalyticDef_2 D δ q (u ∘ σ)) ≤ w 2 * max (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) ^ 2 := by
  have n1 := hu.ne 1
  have polynomial_rings_not_lem_24 := hu.ne 2
  have convexMeasureDef_106 := hu.ne 3
  have ha : u 1 / u 3 ≠ 0 := div_ne_zero n1 convexMeasureDef_106
  have hb : u 2 / u 3 ≠ 0 := div_ne_zero polynomial_rings_not_lem_24 convexMeasureDef_106
  have CoreArithmeticNs3954 := combinatorics_graph_le_lem_1206 D u hu w δ q h2 hap hfr hL _ _ ha hb
  have G2 := combinatorics_graph_le_lem_1206 D u hu w δ q h2 hap hfr hL _ _ hb ha
  rw [combinatorics_graph_eq_lem_640, Valuation.map_neg, max_comm (w (artinGaloisDef_26 D (u 2 / u 3))),
    combinatorics_graph_eq_lem_4310 D δ q (-(u 2 / u 3))] at G2
  have h0 : complexAnalyticDef_2 D δ q u = sum_eq_lem_32 D δ q (-(u 1 / u 3)) (-(u 2 / u 3)) := by
    show sum_eq_lem_32 D δ q (-u 1 / u 3) (-u 2 / u 3) = _
    rw [neg_div, neg_div]
  have hc : complexAnalyticDef_2 D δ q (u ∘ σ) = sum_eq_lem_32 D δ q (-u (σ 1) / u (σ 3)) (-u (σ 2) / u (σ 3)) := rfl
  have A1 : sum_eq_lem_32 D δ q (-u 1 / u 2) (-u 3 / u 2) =
      sum_eq_lem_32 D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-1 / (u 2 / u 3)) := by
    congr 1 <;> field_simp
  have A2 : sum_eq_lem_32 D δ q (-u 2 / u 1) (-u 3 / u 1) =
      sum_eq_lem_32 D δ q (-(u 2 / u 3) / (u 1 / u 3)) (-1 / (u 1 / u 3)) := by
    congr 1 <;> field_simp
  rw [hc, h0]
  rcases combinatorics_graph_eq_zero_lem_158 σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (1 : Equiv.Perm (Fin 4)) 1 = 1 from rfl, show (1 : Equiv.Perm (Fin 4)) 2 = 2 from rfl,
      show (1 : Equiv.Perm (Fin 4)) 3 = 3 from rfl, ← neg_div, ← neg_div, sub_self, map_zero]
    exact zero_le
  · rw [show (swap 1 2 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
      show (swap 1 2 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
      show (swap 1 2 : Equiv.Perm (Fin 4)) 3 = 3 by decide, combinatorics_graph_eq_lem_4310 D δ q (-u 2 / u 3),
      ← neg_div, ← neg_div, sub_self, map_zero]
    exact zero_le
  · rw [show (swap 2 3 : Equiv.Perm (Fin 4)) 1 = 1 by decide,
      show (swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
      show (swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 by decide, A1, ← neg_sub, Valuation.map_neg]
    exact CoreArithmeticNs3954
  · rw [show (swap 1 3 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
      show (swap 1 3 : Equiv.Perm (Fin 4)) 2 = 2 by decide,
      show (swap 1 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide, combinatorics_graph_eq_lem_4310 D δ q (-u 3 / u 1),
      A2, ← neg_sub, Valuation.map_neg]
    exact G2
  · rw [show (swap 1 2 * swap 2 3 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
      show (swap 1 2 * swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
      show (swap 1 2 * swap 2 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide,
      A2, ← neg_sub, Valuation.map_neg]
    exact G2
  · rw [show (swap 2 3 * swap 1 2 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
      show (swap 2 3 * swap 1 2 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
      show (swap 2 3 * swap 1 2 : Equiv.Perm (Fin 4)) 3 = 2 by decide,
      combinatorics_graph_eq_lem_4310 D δ q (-u 3 / u 2), A1, ← neg_sub, Valuation.map_neg]
    exact CoreArithmeticNs3954

theorem combinatorics_graph_eq_lem_308 : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → ∃ j : Fin 3,
    τ 1 = swap 1 j.succ 1 ∧ ((τ 2 = swap 1 j.succ 2 ∧ τ 3 = swap 1 j.succ 3) ∨
      (τ 2 = swap 1 j.succ 3 ∧ τ 3 = swap 1 j.succ 2)) := by
  decide

theorem combinatorics_graph_eq_lem_3260 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold Arithmetic2.LevelSeven.pp
  rw [show u j / u i = 1 / (u i / u j) by rw [one_div_div],
    combinatorics_graph_eq_lem_5596 D _ (div_ne_zero (hu i) (hu j)), Odd.neg_pow (show Odd 7 from ⟨3, rfl⟩),
    mul_neg,
    Valuation.map_neg, mul_comm (u j) (u i)]

theorem combinatorics_graph_exists_lem_268 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (τ : Equiv.Perm (Fin 4)) (hτ : τ 0 = 0) : ∃ j, polynomial_rings_eq_lem_2 D w (u ∘ τ) = polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 j u) := by
  obtain ⟨j, h1, h23⟩ := combinatorics_graph_eq_lem_308 τ hτ
  refine ⟨j, ?_⟩
  have h0 : (swap 1 j.succ : Equiv.Perm (Fin 4)) 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm
  show polynomial_rings_eq_lem_2 D w (u ∘ τ) = polynomial_rings_eq_lem_2 D w (u ∘ (swap 1 j.succ : Equiv.Perm (Fin 4)))
  unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
  rw [combinatorics_graph_eq_lem_1282, combinatorics_graph_eq_lem_1282, combinatorics_graph_eq_lem_1282, combinatorics_graph_eq_lem_1282, hτ, h0, h1]
  rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h2, h3]
  · rw [h2, h3, combinatorics_graph_eq_lem_3260 D w u hu (swap 1 j.succ 3)]

theorem combinatorics_graph_not_lem_16 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (hz : ¬ IsCombinatoricsGraphExistsPred20 D w u) (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) : ¬ MatrixLinearExpansionNs D w (u ∘ σ) := by
  intro hN
  obtain ⟨i, hi⟩ := combinatorics_graph_prop_lem_1424 D w (u ∘ σ) hN
  apply hz
  have hτ : (σ * swap 1 i.succ) 0 = 0 := by
    rw [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hσ]
  obtain ⟨j, hj⟩ := combinatorics_graph_exists_lem_268 D w u hu _ hτ
  refine ⟨j, ?_⟩
  rw [← hj, ← combinatorics_graph_eq_lem_5428 D w u σ]
  exact hi

theorem combinatorics_graph_le_lem_106 {x y z v t M N : Γ} (hp : x * y * t ^ 7 ≤ M * N ^ 2) (hz : z ≤ N)
    (core_arithmetic_eq_lem_15176 : v ≤ N) : t ^ 7 * (x * y * (z * v)) ≤ M * N ^ 4 := by
  calc t ^ 7 * (x * y * (z * v)) = x * y * t ^ 7 * (z * v) := by ac_rfl
    _ ≤ M * N ^ 2 * (N * N) := mul_le_mul' hp (mul_le_mul' hz core_arithmetic_eq_lem_15176)
    _ = M * N ^ 4 := by rw [mul_assoc, ← sq, ← pow_add]

theorem prod_le_lem_122 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hN : norm_le_lem w u ≠ 0) :
    max (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3))) (max (w (artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3))))
      ^ 7 * w (∏ i, u i) ≤ max (tensor_liouville_eq_lem D w u)
        (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) * norm_le_lem w u ^ 4 := by
  have val_fld_4070 : 0 < norm_le_lem w u := zero_lt_iff.2 hN
  generalize hM : max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) = M
  have hjk : det_deriv_eq_lem_6 D w δ u ≤ M := by
    rw [← hM]
    refine le_trans ?_ (le_max_right _ _)
    simpa using Finset.le_sup (f := fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
  have hpp : ∀ i j, pp D w u i j ≤ M := fun i j => by
    rw [← hM]
    exact le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))) (le_max_left _ _)
  have hP : w (∏ i, u i) = w (u 0) * w (u 1) * w (u 2) * w (u 3) := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul]
  have polynomial_rings_le_lem_1506 : w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 * w (∏ i, u i) ≤ M * norm_le_lem w u ^ 4 := by
    unfold Arithmetic2.LevelSeven.det_deriv_eq_lem_6 at hjk
    rw [div_le_iff₀ (pow_pos val_fld_4070 4), map_mul, map_pow, mul_comm] at hjk
    exact hjk
  have h_step_hyp_43398 : w (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 * w (∏ i, u i) ≤ M * norm_le_lem w u ^ 4 := by
    have h := hpp 1 3
    unfold Arithmetic2.LevelSeven.pp at h
    rw [div_le_iff₀ (pow_pos val_fld_4070 2), map_mul, map_mul, map_pow] at h
    rw [hP, show w (u 0) * w (u 1) * w (u 2) * w (u 3) =
      w (u 1) * w (u 3) * (w (u 0) * w (u 2)) by ac_rfl]
    exact combinatorics_graph_le_lem_106 h (combinatorics_graph_le_lem_174 w u 0) (combinatorics_graph_le_lem_174 w u 2)
  have h_step_hyp_35262 : w (artinGaloisDef_26 D (u 2 / u 3)) ^ 7 * w (∏ i, u i) ≤ M * norm_le_lem w u ^ 4 := by
    have h := hpp 2 3
    unfold Arithmetic2.LevelSeven.pp at h
    rw [div_le_iff₀ (pow_pos val_fld_4070 2), map_mul, map_mul, map_pow] at h
    rw [hP, show w (u 0) * w (u 1) * w (u 2) * w (u 3) =
      w (u 2) * w (u 3) * (w (u 0) * w (u 1)) by ac_rfl]
    exact combinatorics_graph_le_lem_106 h (combinatorics_graph_le_lem_174 w u 0) (combinatorics_graph_le_lem_174 w u 1)
  rcases max_choice (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)))
    (max (w (artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))) with h | h <;> rw [h]
  · exact polynomial_rings_le_lem_1506
  · rcases max_choice (w (artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3))) with h' | h' <;> rw [h']
    · exact h_step_hyp_43398
    · exact h_step_hyp_35262

theorem combinatorics_graph_le_lem_436 {P N d T M t : Γ} (hN : N ≠ 0) (hd : d ≤ t * T ^ 2)
    (hk : T ^ 7 * P ≤ M * N ^ 4) : (P ^ 2 * (d / N) ^ 7 / N) ^ 7 ≤ t ^ 49 * M ^ 14 := by
  have val_fld_4070 : 0 < N := zero_lt_iff.2 hN
  calc (P ^ 2 * (d / N) ^ 7 / N) ^ 7 ≤ (t ^ 7 * M ^ 2) ^ 7 := pow_le_pow_left' ?_ 7
    _ = t ^ 49 * M ^ 14 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [div_le_iff₀ val_fld_4070, div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos val_fld_4070 7)]
  calc P ^ 2 * d ^ 7 ≤ P ^ 2 * (t * T ^ 2) ^ 7 := mul_le_mul_right (pow_le_pow_left' hd 7) _
    _ = t ^ 7 * (T ^ 7 * P) ^ 2 := by
      have e : (T ^ 2) ^ 7 = (T ^ 7) ^ 2 := by rw [← pow_mul, ← pow_mul]
      rw [mul_pow, e, mul_pow, mul_left_comm, mul_comm (P ^ 2)]
    _ ≤ t ^ 7 * (M * N ^ 4) ^ 2 := mul_le_mul_right (pow_le_pow_left' hk 2) _
    _ = t ^ 7 * M ^ 2 * N * N ^ 7 := by
      have e : (N ^ 4) ^ 2 = N * N ^ 7 := by rw [← pow_mul, ← pow_succ']
      rw [mul_pow, e, ← mul_assoc, ← mul_assoc]

theorem combinatorics_graph_eq_zero_lem_268 : WittSubspaceNs1056 → IsMatrixLinearEqPred → Val fun D u w δ q => ¬ IsCombinatoricsGraphExistsPred20 D w u → w (u 0) = norm_le_lem w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → IsCombinatoricsGraphLtPred2 D w δ q u E → IsCombinatoricsGraphLtPred2 D w δ q (u ∘ σ) E' →
      nu_2 w u (E - E') ≤ w 2 ^ 49 * max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE h_exp_le_hyp_114
  have h_step_hyp_4904 : E = complexAnalyticDef_2 D δ q u / u 0 := by
    rcases hE with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨hlt, -⟩⟩
    · exact absurd (combinatorics_graph_prop_lem_1424 D w u hN) hz
    · exact h
    · exact absurd h0 (ne_of_lt hlt)
  have e0 : (u ∘ σ) 0 = u 0 := by simp [hσ]
  have h_ne_zero_hyp_1642 : E' = complexAnalyticDef_2 D δ q (u ∘ σ) / u 0 := by
    rcases h_exp_le_hyp_114 with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨hlt, -⟩⟩
    · exact absurd hN (combinatorics_graph_not_lem_16 D w u hu.ne hz σ hσ)
    · rw [h, e0]
    · rw [e0, combinatorics_graph_eq_lem_4110, h0] at hlt
      exact absurd hlt (lt_irrefl _)
  subst h_step_hyp_4904 h_ne_zero_hyp_1642
  rw [← sub_div]
  have hN : norm_le_lem w u ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff w).2 (hu.ne 0)
  have hd := combinatorics_graph_le_lem_1228 D u hu w δ q h2 hap hfr hA.2.1 σ hσ
  have hk := prod_le_lem_122 D w δ u hN
  unfold Arithmetic2.LevelSeven.nu_2
  rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, h0]
  exact combinatorics_graph_le_lem_436 hN hd hk

theorem combinatorics_graph_eq_lem_478 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → ∃ i : Fin 3,
    σ 1 = Equiv.swap (1 : Fin 4) i.succ 1 ∧
    ((σ 2 = Equiv.swap (1 : Fin 4) i.succ 2 ∧ σ 3 = Equiv.swap (1 : Fin 4) i.succ 3) ∨
      (σ 2 = Equiv.swap (1 : Fin 4) i.succ 3 ∧ σ 3 = Equiv.swap (1 : Fin 4) i.succ 2)) := by
  decide

theorem combinatorics_graph_eq_zero_lem_104 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 2 ≠ 1 → σ 3 ≠ 1 →
    σ = 1 ∨ σ = Equiv.swap 2 3 := by
  decide

theorem combinatorics_graph_eq_lem_5520 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : artinGaloisDef_26 D g⁻¹ = - artinGaloisDef_26 D g := by
  unfold Arithmetic2.LevelSeven.artinGaloisDef_26
  by_cases hg : g = 0
  · simp [hg]
  · rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem combinatorics_graph_eq_lem_5502 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    Arithmetic2.LevelSeven.pp D w u i j = Arithmetic2.LevelSeven.pp D w u j i := by
  unfold Arithmetic2.LevelSeven.pp
  have h : u j / u i = (u i / u j)⁻¹ := (inv_div _ _).symm
  rw [h, combinatorics_graph_eq_lem_5520, mul_comm (u j) (u i)]
  congr 1
  rw [show (-artinGaloisDef_26 D (u i / u j)) ^ 7 = -(artinGaloisDef_26 D (u i / u j) ^ 7) by ring, mul_neg, Valuation.map_neg]

theorem combinatorics_graph_eq_lem_482 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (u ∘ σ) =
      max (Arithmetic2.LevelSeven.pp D w u (σ 0) (σ 1)) (Arithmetic2.LevelSeven.pp D w u (σ 2) (σ 3)) := by
  unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
  rw [combinatorics_graph_eq_lem_1282, combinatorics_graph_eq_lem_1282]

theorem combinatorics_graph_not_lem_32 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ IsCombinatoricsGraphExistsPred20 D w u)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) : ¬ MatrixLinearExpansionNs D w (u ∘ σ) := by
  intro hN
  obtain ⟨i, h1, h23⟩ := combinatorics_graph_eq_lem_478 σ hσ
  apply hz
  refine ⟨i, ?_⟩
  have hl := hN.1
  rw [combinatorics_graph_eq_lem_5428, combinatorics_graph_eq_lem_482] at hl
  have e : Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i u) = Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (u ∘ σ) := by
    unfold coreArithmeticDef_2112
    rw [combinatorics_graph_eq_lem_482, combinatorics_graph_eq_lem_482]
    have s0 : Equiv.swap (1 : Fin 4) i.succ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm
    rw [s0, hσ, h1]
    rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, h3]
    · rw [h2, h3, combinatorics_graph_eq_lem_5502 D w u (Equiv.swap (1 : Fin 4) i.succ 3)]
  rw [e, combinatorics_graph_eq_lem_482]
  exact hl

theorem combinatorics_graph_eq_lem_5634 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hz : ¬ IsCombinatoricsGraphExistsPred20 D w u) (h0 : w (u 0) < norm_le_lem w u) (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0)
    (E : F) (hE : IsCombinatoricsGraphLtPred2 D w δ q (u ∘ σ) E) :
    w (u (σ 2)) = norm_le_lem w u ∧ w (u (σ 3)) = norm_le_lem w u ∧
      E = (u ∘ σ) 0 * complexAnalyticDef_2 D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
        artinGaloisDef_26 D ((u ∘ σ) 1 / (u ∘ σ) 3) * artinGaloisDef_1432 D (u ∘ σ) / (u ∘ σ) 2 := by
  rcases hE with ⟨hN, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h2, h3, rfl⟩⟩
  · exact absurd hN (combinatorics_graph_not_lem_32 D w u hz σ hσ)
  · rw [combinatorics_graph_eq_lem_4110] at h
    simp only [Function.comp_apply, hσ] at h
    exact absurd h (ne_of_lt h0)
  · rw [combinatorics_graph_eq_lem_4110] at h2 h3
    exact ⟨h2, h3, rfl⟩

theorem combinatorics_graph_eq_lem_2766 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hz : ¬ IsCombinatoricsGraphExistsPred20 D w u) (h0 : w (u 0) < norm_le_lem w u) (E : F) (hE : IsCombinatoricsGraphLtPred2 D w δ q u E) :
    w (u 2) = norm_le_lem w u ∧ w (u 3) = norm_le_lem w u ∧
      E = u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_1432 D u / u 2 :=
  combinatorics_graph_eq_lem_5634 D w δ q u hz h0 1 rfl E hE

theorem combinatorics_graph_prop_lem_90
    (ha : WittSubspaceNs1056 → IsMatrixLinearEqPred → Val fun D u w δ q => ¬ IsCombinatoricsGraphExistsPred20 D w u → w (u 0) < norm_le_lem w u →
      w (u 2) = norm_le_lem w u → w (u 3) = norm_le_lem w u →
      nu_2 w u ((u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_1432 D u / u 2) -
        ((u ∘ Equiv.swap 2 3) 0 * complexAnalyticDef_2 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
          (u ∘ Equiv.swap 2 3) 2 ^ 2 + artinGaloisDef_26 D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
            artinGaloisDef_1432 D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤
        w 2 ^ 49 * max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) ^ 14)
    (hb : WittSubspaceNs1056 → IsMatrixLinearEqPred → Val fun D u w δ q => ¬ IsCombinatoricsGraphExistsPred20 D w u → w (u 0) < norm_le_lem w u →
      w (u 1) = norm_le_lem w u → w (u 2) = norm_le_lem w u → w (u 3) = norm_le_lem w u →
      ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 →
      nu_2 w u ((u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_1432 D u / u 2) -
        ((u ∘ σ) 0 * complexAnalyticDef_2 D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
          artinGaloisDef_26 D ((u ∘ σ) 1 / (u ∘ σ) 3) * artinGaloisDef_1432 D (u ∘ σ) / (u ∘ σ) 2)) ≤
        w 2 ^ 49 * max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) ^ 14) :
    WittSubspaceNs1056 → IsMatrixLinearEqPred → Val fun D u w δ q => ¬ IsCombinatoricsGraphExistsPred20 D w u → w (u 0) < norm_le_lem w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → IsCombinatoricsGraphLtPred2 D w δ q u E → IsCombinatoricsGraphLtPred2 D w δ q (u ∘ σ) E' →
      nu_2 w u (E - E') ≤ w 2 ^ 49 *
        max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE h_exp_le_hyp_114
  obtain ⟨h2u, h_le_hyp_9784, rfl⟩ := combinatorics_graph_eq_lem_2766 D w δ q u hz h0 E hE
  obtain ⟨h2s, h3s, rfl⟩ := combinatorics_graph_eq_lem_5634 D w δ q u hz h0 σ hσ E' h_exp_le_hyp_114
  by_cases h1 : w (u 1) = norm_le_lem w u
  · exact hb hA hS K F D u hu w δ q h2 hap hfr hz h0 h1 h2u h_le_hyp_9784 σ hσ
  · have polynomial_rings_not_lem_24 : σ 2 ≠ 1 := fun e => h1 (by rw [← e]; exact h2s)
    have convexMeasureDef_106 : σ 3 ≠ 1 := fun e => h1 (by rw [← e]; exact h3s)
    rcases combinatorics_graph_eq_zero_lem_104 σ hσ polynomial_rings_not_lem_24 convexMeasureDef_106 with rfl | rfl
    · have e1 : (u ∘ ⇑(1 : Equiv.Perm (Fin 4))) = u := rfl
      rw [e1, sub_self, convex_measure_mem_lem_26]
      exact zero_le
    · exact ha hA hS K F D u hu w δ q h2 hap hfr hz h0 h2u h_le_hyp_9784

def combinatoricsGraphDef_332 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (v : Fin 4 → F) : F :=
  v 0 * complexAnalyticDef_2 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + artinGaloisDef_26 D (v 1 / v 3) * artinGaloisDef_1432 D v / v 2

def combinatoricsGraphDef_418 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) : Γ :=
  max (Finset.univ.sup fun c : Fin 4 × Fin 4 => w (artinGaloisDef_26 D (u c.1 / u c.2)))
    (max (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (combinatoricsGraphDef_306 D δ (u 0 / u 3) (u 2 / u 3))) (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3)))))

namespace CombinatoricsGraphNs764

theorem combinatorics_graph_le_lem_1008 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (E c k : F) (hc : c ≠ 0) (hk : k ≠ 0)
    (h2 : (2 : F) ≠ 0) (hE : w E ≤ w 2 * w c) : w (E * D k / (c * k * 2)) ≤ w (artinGaloisDef_26 D k) := by
  have heq : E * D k / (c * k * 2) * (c * 2) = E * artinGaloisDef_26 D k := by
    unfold artinGaloisDef_26; field_simp
  have hw := congrArg w heq
  simp only [map_mul] at hw
  have hpos : (0 : Γ) < w c * w 2 :=
    zero_lt_iff.2 (mul_ne_zero ((Valuation.ne_zero_iff w).2 hc) ((Valuation.ne_zero_iff w).2 h2))
  refine (mul_le_mul_iff_left₀ hpos).1 ?_
  rw [hw]
  calc w E * w (artinGaloisDef_26 D k) ≤ w 2 * w c * w (artinGaloisDef_26 D k) := mul_le_mul_left hE _
    _ = w (artinGaloisDef_26 D k) * (w c * w 2) := by rw [mul_comm (w 2) (w c)]; exact mul_comm _ _

theorem combinatorics_graph_le_lem_1250 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (g g' k : F) (hg : g ≠ 0)
    (hg' : g' ≠ 0) (hk : k ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (g * g') k - combinatoricsGraphDef_306 D δ g k - combinatoricsGraphDef_306 D δ g' k) ≤ w (artinGaloisDef_26 D k) ∧
      w (combinatoricsGraphDef_306 D δ (-1) k) ≤ w (artinGaloisDef_26 D k) ∧ w (combinatoricsGraphDef_306 D δ 1 k) ≤ w (artinGaloisDef_26 D k) ∧
      combinatoricsGraphDef_306 D δ g k = -combinatoricsGraphDef_306 D δ k g := by
  by_cases h2 : (2 : F) = 0
  · have hz : ∀ a b, combinatoricsGraphDef_306 D δ a b = 0 := fun a b => by simp [combinatoricsGraphDef_306, h2]
    simp [hz]
  have hp : w ((2 : ℕ) : F) = w 2 := by norm_num
  have h0 : δ 0 = 0 := by
    have h := hap.add 0 0
    simp only [add_zero, sub_self, zero_sub, Valuation.map_neg, map_zero, max_self,
      mul_zero, le_zero_iff, Valuation.zero_iff] at h
    exact h
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, sub_self, zero_sub, Valuation.map_neg, map_one, hp] at h
    exact h
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have h := hap.add 1 (-1)
    simp only [add_neg_cancel, h0, Valuation.map_neg, map_one, max_self, mul_one, hp] at h
    have he : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [he]
    exact Valuation.map_sub_le w (by rw [Valuation.map_neg]; exact h) h1
  have hD1 : D (-1) = 0 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he : combinatoricsGraphDef_306 D δ (g * g') k - combinatoricsGraphDef_306 D δ g k - combinatoricsGraphDef_306 D δ g' k =
        (δ (g * g') - g * δ g' - g' * δ g) * D k / (g * g' * k * 2) := by
      unfold combinatoricsGraphDef_306 symbol
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rw [he]
    refine combinatorics_graph_le_lem_1008 D w _ _ k (mul_ne_zero hg hg') hk h2 ?_
    have h := hap.mul g g'
    rw [hp] at h
    rw [map_mul]
    exact h
  · have he : combinatoricsGraphDef_306 D δ (-1) k = δ (-1) * D k / (-1 * k * 2) := by
      unfold combinatoricsGraphDef_306 symbol
      rw [hD1, mul_zero, sub_zero]
      field_simp
    rw [he]
    refine combinatorics_graph_le_lem_1008 D w _ _ k (by norm_num) hk h2 ?_
    simpa using hm1
  · have he : combinatoricsGraphDef_306 D δ 1 k = δ 1 * D k / (1 * k * 2) := by
      unfold combinatoricsGraphDef_306 symbol
      rw [Derivation.map_one_eq_zero]
      ring
    rw [he]
    refine combinatorics_graph_le_lem_1008 D w _ _ k one_ne_zero hk h2 ?_
    simpa using h1
  · unfold combinatoricsGraphDef_306 symbol
    ring

theorem combinatorics_graph_le_lem_2244 {a b B : Γ} (ha : a ≤ B) (hb : b ≤ B) : a * b ≤ B ^ 2 := by
  rw [sq]; exact mul_le_mul' ha hb

theorem combinatorics_graph_ne_zero_lem_186 {a B : Γ} (ha : a ≤ B) : a ^ 2 ≤ B ^ 2 := by
  rw [sq]; exact combinatorics_graph_le_lem_2244 ha ha

theorem combinatorics_graph_le_lem_1994 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : CombinatoricsGraphStruct30 w δ q) (x k : F)
    (B : Γ) (hx : x ≠ 0) (hk : k ≠ 0) (hj : w (combinatoricsGraphDef_306 D δ x k) ≤ B) (h_step_hyp_14278 : w (artinGaloisDef_26 D x) ≤ B)
    (h_step_hyp_7150 : w (artinGaloisDef_26 D k) ≤ B) : w (sum_eq_lem_32 D δ q x k) ≤ B ^ 2 := by
  have hq : ∀ y : F, y ≠ 0 → w (q y / y ^ 2) ≤ 1 := by
    intro y hy
    calc w (q y / y ^ 2) = w (q y) * (w y ^ 2)⁻¹ := by rw [map_div₀, map_pow, div_eq_mul_inv]
      _ ≤ w y ^ 2 * (w y ^ 2)⁻¹ := mul_le_mul_left (hfr.bound y) _
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ ((Valuation.ne_zero_iff w).2 hy))
  unfold Arithmetic2.LevelSeven.sum_eq_lem_32
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]; exact combinatorics_graph_ne_zero_lem_186 hj
  · rw [map_mul, map_pow, ← one_mul (B ^ 2)]
    exact mul_le_mul' (hq x hx) (combinatorics_graph_ne_zero_lem_186 h_step_hyp_7150)
  · rw [map_mul, map_pow, ← one_mul (B ^ 2)]
    exact mul_le_mul' (hq k hk) (combinatorics_graph_ne_zero_lem_186 h_step_hyp_14278)
  · rw [map_mul]; exact combinatorics_graph_le_lem_2244 h_step_hyp_14278 h_step_hyp_7150

theorem combinatorics_graph_ne_zero_lem_296 : CoreArithmeticNs134 → Val fun {_ F} _ _ _ D _ w δ q => ∀ (g k : F) (B : Γ), g ≠ 0 →
    k ≠ 0 → w (artinGaloisDef_26 D g) ≤ B → w (artinGaloisDef_26 D k) ≤ B → w (combinatoricsGraphDef_306 D δ g k) ≤ B → w (combinatoricsGraphDef_306 D δ g⁻¹ k) ≤ B →
    w (combinatoricsGraphDef_306 D δ 1 k) ≤ B → w (combinatoricsGraphDef_306 D δ (-1) k) ≤ B →
    sum_eq_lem_32 D δ q g k = sum_eq_lem_32 D δ q k g ∧ w (sum_eq_lem_32 D δ q g k) ≤ B ^ 2 ∧
      w (sum_eq_lem_32 D δ q g⁻¹ k - sum_eq_lem_32 D δ q g k) ≤ w 2 * B ^ 2 ∧
      w (sum_eq_lem_32 D δ q (-g) k - sum_eq_lem_32 D δ q g k - artinGaloisDef_26 D k ^ 2) ≤ w 2 * B ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr g k B hg hk h_step_hyp_46588 h_step_hyp_7150 h_mem_hyp_4124 h_step_hyp_59116 hj1 h_lt_hyp_1772
  have h_le_hyp_10040 := hL K F D u hu w δ q h2 hap hfr
  have hom1 : artinGaloisDef_26 D (1 : F) = 0 := by simp [Arithmetic2.LevelSeven.artinGaloisDef_26]
  have h_step_hyp_41686 : artinGaloisDef_26 D (-1 : F) = 0 := by simp [Arithmetic2.LevelSeven.artinGaloisDef_26]
  have h_step_hyp_302 : w (artinGaloisDef_26 D g⁻¹) ≤ B := by rw [combinatorics_graph_eq_lem_5520, Valuation.map_neg]; exact h_step_hyp_46588
  have h_mem_hyp_1260 : w (0 : F) ≤ B := by rw [map_zero]; exact zero_le
  have log_height_finrank_log_le_lem_8 : ∀ x, w (combinatoricsGraphDef_306 D δ x k) ≤ B → w (artinGaloisDef_26 D x) ≤ B → size D w δ x k ≤ B := by
    intro x h1 h_eq_hyp_8490
    unfold Arithmetic2.LevelSeven.size
    exact max_le h1 (max_le h_eq_hyp_8490 h_step_hyp_7150)
  have hmax : ∀ a b : Γ, a ≤ B → b ≤ B → w 2 * max a b ^ 2 ≤ w 2 * B ^ 2 := fun a b ha hb =>
    mul_le_mul_right (combinatorics_graph_ne_zero_lem_186 (max_le ha hb)) _
  have hfg := combinatorics_graph_le_lem_1994 D w δ q hfr g k B hg hk h_mem_hyp_4124 h_step_hyp_46588 h_step_hyp_7150
  refine ⟨?_, hfg, ?_, ?_⟩
  · unfold Arithmetic2.LevelSeven.sum_eq_lem_32 Arithmetic2.LevelSeven.combinatoricsGraphDef_306 Arithmetic2.CoreArithmeticNs2070.symbol
    ring
  · have e1 := (h_le_hyp_10040 g k g⁻¹ hg hk (inv_ne_zero hg)).1
    rw [mul_inv_cancel₀ hg] at e1
    have e2 := (h_le_hyp_10040 1 k 1 one_ne_zero hk one_ne_zero).1
    rw [mul_one] at e2
    have hs1 : size D w δ 1 k ≤ B := log_height_finrank_log_le_lem_8 1 hj1 (by rw [hom1]; exact h_mem_hyp_1260)
    have hf1 : w (sum_eq_lem_32 D δ q 1 k) ≤ w 2 * B ^ 2 := by
      have he : sum_eq_lem_32 D δ q 1 k - sum_eq_lem_32 D δ q 1 k - sum_eq_lem_32 D δ q 1 k = -sum_eq_lem_32 D δ q 1 k := by ring
      rw [he, Valuation.map_neg] at e2
      exact e2.trans (hmax _ _ hs1 hs1)
    have h_step_hyp_50370 := e1.trans (hmax _ _ (log_height_finrank_log_le_lem_8 g h_mem_hyp_4124 h_step_hyp_46588) (log_height_finrank_log_le_lem_8 g⁻¹ h_step_hyp_59116 h_step_hyp_302))
    have hf2 : w (2 * sum_eq_lem_32 D δ q g k) ≤ w 2 * B ^ 2 := by
      rw [map_mul]; exact mul_le_mul_right hfg _
    have he : sum_eq_lem_32 D δ q g⁻¹ k - sum_eq_lem_32 D δ q g k = sum_eq_lem_32 D δ q 1 k - 2 * sum_eq_lem_32 D δ q g k -
        (sum_eq_lem_32 D δ q 1 k - sum_eq_lem_32 D δ q g k - sum_eq_lem_32 D δ q g⁻¹ k) := by ring
    rw [he]
    exact Valuation.map_sub_le w (Valuation.map_sub_le w hf1 hf2) h_step_hyp_50370
  · have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
    have matrix_linear_eq_lem_9940 := (h_le_hyp_10040 (-1) k g hm1 hk hg).1
    rw [neg_one_mul] at matrix_linear_eq_lem_9940
    have matrix_linear_eq_lem_662 := (h_le_hyp_10040 (-1) k g hm1 hk hg).2.1
    have he : sum_eq_lem_32 D δ q (-g) k - sum_eq_lem_32 D δ q g k - artinGaloisDef_26 D k ^ 2 =
        (sum_eq_lem_32 D δ q (-g) k - sum_eq_lem_32 D δ q (-1) k - sum_eq_lem_32 D δ q g k) +
          (sum_eq_lem_32 D δ q (-1) k - artinGaloisDef_26 D k ^ 2) := by ring
    rw [he]
    refine Valuation.map_add_le w
      (matrix_linear_eq_lem_9940.trans (hmax _ _ (log_height_finrank_log_le_lem_8 (-1) h_lt_hyp_1772 (by rw [h_step_hyp_41686]; exact h_mem_hyp_1260)) (log_height_finrank_log_le_lem_8 g h_mem_hyp_4124 h_step_hyp_46588))) ?_
    exact matrix_linear_eq_lem_662.trans (mul_le_mul_right (combinatorics_graph_ne_zero_lem_186 h_step_hyp_7150) _)

theorem combinatorics_graph_eq_lem_374 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    artinGaloisDef_26 D (g * h) = artinGaloisDef_26 D g + artinGaloisDef_26 D h := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_626 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : artinGaloisDef_26 D g⁻¹ = -artinGaloisDef_26 D g := by
  have h := combinatorics_graph_eq_lem_374 D g g⁻¹ hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at h
  have h1 : artinGaloisDef_26 D (1 : F) = 0 := by simp [artinGaloisDef_26]
  rw [h1] at h
  linear_combination -h

theorem combinatorics_graph_eq_lem_2628 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : artinGaloisDef_26 D (-g) = artinGaloisDef_26 D g := by
  unfold artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_eq_lem_3710 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    artinGaloisDef_26 D (g / h) = artinGaloisDef_26 D g - artinGaloisDef_26 D h := by
  rw [div_eq_mul_inv, combinatorics_graph_eq_lem_374 D g h⁻¹ hg (inv_ne_zero hh),
    combinatorics_graph_eq_lem_626 D h hh]
  ring

theorem combinatorics_graph_le_lem_1274 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (B : Γ) (s : Set Fˣ)
    (hs : ∀ a ∈ s, w (artinGaloisDef_26 D (a : F)) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), w (artinGaloisDef_26 D (a : F)) ≤ B := by
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · simp [artinGaloisDef_26]
    · exact hs x hx
  | one => simp [artinGaloisDef_26]
  | mul x y _ _ ihx ihy =>
    rw [Units.val_mul, combinatorics_graph_eq_lem_374 D _ _ x.ne_zero y.ne_zero]
    exact Valuation.map_add_le w ihx ihy
  | inv x _ ih =>
    rw [Units.val_inv_eq_inv_val, combinatorics_graph_eq_lem_626 D _ x.ne_zero, Valuation.map_neg]
    exact ih

theorem combinatorics_graph_le_lem_552 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (B : Γ) (k : F)
    (hk : k ≠ 0) (h_zmod_hyp_30 : w (artinGaloisDef_26 D k) ≤ B) (s : Set Fˣ) (hs : ∀ a ∈ s, w (combinatoricsGraphDef_306 D δ (a : F) k) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), w (combinatoricsGraphDef_306 D δ (a : F) k) ≤ B := by
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · have h := (combinatorics_graph_le_lem_1250 D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.1
      simpa using h.trans h_zmod_hyp_30
    · exact hs x hx
  | one =>
    have h := (combinatorics_graph_le_lem_1250 D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.2.1
    simpa using h.trans h_zmod_hyp_30
  | mul x y _ _ ihx ihy =>
    have h := (combinatorics_graph_le_lem_1250 D w δ hap _ _ k x.ne_zero y.ne_zero hk).1
    have e : combinatoricsGraphDef_306 D δ ((x : F) * y) k =
        (combinatoricsGraphDef_306 D δ ((x : F) * y) k - combinatoricsGraphDef_306 D δ x k - combinatoricsGraphDef_306 D δ y k) + combinatoricsGraphDef_306 D δ x k + combinatoricsGraphDef_306 D δ y k := by ring
    rw [Units.val_mul, e]
    exact Valuation.map_add_le w (Valuation.map_add_le w (h.trans h_zmod_hyp_30) ihx) ihy
  | inv x _ ih =>
    have hx : (x : F) ≠ 0 := x.ne_zero
    have h := (combinatorics_graph_le_lem_1250 D w δ hap _ _ k hx (inv_ne_zero hx) hk).1
    have h1 := (combinatorics_graph_le_lem_1250 D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.2.1
    have e : combinatoricsGraphDef_306 D δ (x : F)⁻¹ k =
        combinatoricsGraphDef_306 D δ 1 k - (combinatoricsGraphDef_306 D δ ((x : F) * (x : F)⁻¹) k - combinatoricsGraphDef_306 D δ x k - combinatoricsGraphDef_306 D δ (x : F)⁻¹ k) -
          combinatoricsGraphDef_306 D δ x k := by
      rw [mul_inv_cancel₀ hx]
      ring
    rw [Units.val_inv_eq_inv_val, e]
    exact Valuation.map_sub_le w (Valuation.map_sub_le w (h1.trans h_zmod_hyp_30) (h.trans h_zmod_hyp_30)) ih

theorem combinatorics_graph_le_lem_102 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (B : Γ)
    (s : Set Fˣ) (hO : ∀ a ∈ s, w (artinGaloisDef_26 D (a : F)) ≤ B)
    (matrix_eq_zero_lem_168 : ∀ a ∈ s, ∀ b ∈ s, w (combinatoricsGraphDef_306 D δ (a : F) b) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), ∀ b ∈ Subgroup.closure (insert (-1) s),
      w (combinatoricsGraphDef_306 D δ (a : F) b) ≤ B := by
  intro a ha b hb
  have h1 : ∀ c ∈ s, w (combinatoricsGraphDef_306 D δ (b : F) c) ≤ B := fun c hc =>
    combinatorics_graph_le_lem_552 D w δ hap B c c.ne_zero (hO c hc) s (fun x hx => matrix_eq_zero_lem_168 x hx c hc) b hb
  have h2 : ∀ c ∈ s, w (combinatoricsGraphDef_306 D δ (c : F) b) ≤ B := by
    intro c hc
    rw [(combinatorics_graph_le_lem_1250 D w δ hap _ _ _ c.ne_zero c.ne_zero b.ne_zero).2.2.2, Valuation.map_neg]
    exact h1 c hc
  exact combinatorics_graph_le_lem_552 D w δ hap B b b.ne_zero (combinatorics_graph_le_lem_1274 D w B s hO b hb) s h2
    a ha

theorem combinatorics_graph_eq_lem_1680 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hap : ConvexMeasureNs14 2 w δ) (g k : F)
    (hg : g ≠ 0) (hk : k ≠ 0) : sum_eq_lem_32 D δ q g k = sum_eq_lem_32 D δ q k g := by
  unfold sum_eq_lem_32
  rw [(combinatorics_graph_le_lem_1250 D w δ hap g g k hg hg hk).2.2.2]
  ring

theorem combinatorics_graph_eq_zero_lem_204 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (g : F)
    (hg : g ≠ 0) : combinatoricsGraphDef_306 D δ g g = 0 := by
  have h := (combinatorics_graph_le_lem_1250 D w δ hap g g g hg hg hg).2.2.2
  have h2 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (_root_.map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at this
  have h3 : (2 : F) * combinatoricsGraphDef_306 D δ g g = 0 := by linear_combination h
  exact (mul_eq_zero.1 h3).resolve_left h2

theorem combinatorics_graph_ne_zero_lem_290 : CoreArithmeticNs134 → Val fun {_ F} _ _ _ D _ w δ q => ∀ (x y z : F) (B : Γ), x ≠ 0 →
    y ≠ 0 → z ≠ 0 → w (artinGaloisDef_26 D x) ≤ B → w (artinGaloisDef_26 D y) ≤ B → w (artinGaloisDef_26 D z) ≤ B → w (combinatoricsGraphDef_306 D δ x y) ≤ B →
    w (combinatoricsGraphDef_306 D δ x z) ≤ B → w (combinatoricsGraphDef_306 D δ z y) ≤ B →
    w (sum_eq_lem_32 D δ q (-x / z) (-y / z) - sum_eq_lem_32 D δ q (-x) (-y) - sum_eq_lem_32 D δ q (-x) (-z) -
      sum_eq_lem_32 D δ q (-z) (-y) - artinGaloisDef_26 D (x / z) ^ 2 - artinGaloisDef_26 D (y / z) ^ 2 - artinGaloisDef_26 D z ^ 2) ≤ w 2 * B ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y z B hx hy hz h_step_hyp_14278 h_le_hyp_8346 h_step_hyp_49348 hxy hxz hzy
  have h_eq_hyp_7568 := hL K F D u hu w δ q h2 hap hfr
  have hB := combinatorics_graph_ne_zero_lem_296 hL K F D u hu w δ q h2 hap hfr
  have h_eq_hyp_2826 : ∀ a ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ),
      w (artinGaloisDef_26 D (a : F)) ≤ B := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl <;> simpa
  have alt : ∀ g k : F, g ≠ 0 → k ≠ 0 → combinatoricsGraphDef_306 D δ g k = -combinatoricsGraphDef_306 D δ k g := fun g k hg hk =>
    (combinatorics_graph_le_lem_1250 D w δ hap g g k hg hg hk).2.2.2
  have dg : ∀ g : F, g ≠ 0 → w (combinatoricsGraphDef_306 D δ g g) ≤ B := fun g hg => by
    rw [combinatorics_graph_eq_zero_lem_204 D w δ hap g hg, Valuation.map_zero]
    exact zero_le
  have h_le_hyp_5314 : ∀ a ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ),
      ∀ b ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ),
      w (combinatoricsGraphDef_306 D δ (a : F) b) ≤ B := by
    intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp only [Units.val_mk0]
    · exact dg x hx
    · exact hxy
    · exact hxz
    · rw [alt y x hy hx, Valuation.map_neg]; exact hxy
    · exact dg y hy
    · rw [alt y z hy hz, Valuation.map_neg]; exact hzy
    · rw [alt z x hz hx, Valuation.map_neg]; exact hxz
    · exact hzy
    · exact dg z hz
  have matrix_eq_zero_lem_168 := combinatorics_graph_le_lem_102 D w δ hap B _ h_eq_hyp_2826 h_le_hyp_5314
  have hO := combinatorics_graph_le_lem_1274 D w B _ h_eq_hyp_2826
  have m1 : (-1 : Fˣ) ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have IsMatrixLinearLePred76 : Units.mk0 x hx ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have my : Units.mk0 y hy ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have witt_subspace_eq_lem_2366 : Units.mk0 z hz ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have mvpolyPolyProdDef_8 := Subgroup.mul_mem _ m1 IsMatrixLinearLePred76
  have sumDef_106 := Subgroup.mul_mem _ m1 my
  have h_eq_hyp_6494 := Subgroup.inv_mem _ witt_subspace_eq_lem_2366
  have h_eq_hyp_6728 := Subgroup.mul_mem _ sumDef_106 h_eq_hyp_6494
  have mvpolyPolyDef_182 := Subgroup.one_mem (Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)))
  have mvpoly_poly_coeff_le_lem_128 : ((-1 * Units.mk0 x hx : Fˣ) : F) = -x := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0]; ring
  have abelianHeightsDef_244 : ((-1 * Units.mk0 y hy : Fˣ) : F) = -y := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0]; ring
  have h_eq_hyp_1874 : (((Units.mk0 z hz)⁻¹ : Fˣ) : F) = z⁻¹ := by
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
  have h_eq_hyp_2406 : ((-1 * Units.mk0 y hy * (Units.mk0 z hz)⁻¹ : Fˣ) : F) = -y / z := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_inv_eq_inv_val,
      Units.val_mk0]
    ring
  have submoduleDef_248 : ((Units.mk0 z hz : Fˣ) : F) = z := Units.val_mk0 hz
  have c1 : ((1 : Fˣ) : F) = 1 := Units.val_one
  have abelian_heights_prop_of_ideal_prime_lem_6 : ((-1 : Fˣ) : F) = -1 := by simp
  have IsDerivSumMemPred : ∀ (a b : Fˣ) (g k : F), a ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) →
      b ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) →
      (a : F) = g → (b : F) = k → w (combinatoricsGraphDef_306 D δ g k) ≤ B := by
    rintro a b g k ha hb rfl rfl
    exact matrix_eq_zero_lem_168 a ha b hb
  have h_eq_hyp_4284 : ∀ (a : Fˣ) (g : F), a ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) →
      (a : F) = g → w (artinGaloisDef_26 D g) ≤ B := by
    rintro a g ha rfl
    exact hO a ha
  have hX : -x ≠ 0 := neg_ne_zero.2 hx
  have hY : -y ≠ 0 := neg_ne_zero.2 hy
  have hzi : z⁻¹ ≠ 0 := inv_ne_zero hz
  have h_step_hyp_30768 : -y / z ≠ 0 := div_ne_zero hY hz
  have h_card_subset_hyp_2 := h_eq_hyp_4284 _ _ mvpolyPolyProdDef_8 mvpoly_poly_coeff_le_lem_128
  have h_card_subset_hyp := h_eq_hyp_4284 _ _ sumDef_106 abelianHeightsDef_244
  have h_eq_hyp_7006 := h_eq_hyp_4284 _ _ h_eq_hyp_6494 h_eq_hyp_1874
  have h_eq_hyp_4862 := h_eq_hyp_4284 _ _ h_eq_hyp_6728 h_eq_hyp_2406
  have sz : ∀ g k : F, w (combinatoricsGraphDef_306 D δ g k) ≤ B → w (artinGaloisDef_26 D g) ≤ B → w (artinGaloisDef_26 D k) ≤ B →
      size D w δ g k ≤ B := fun g k h1 h2 h3 => max_le h1 (max_le h2 h3)
  have deriv_sum_eq_lem_56 : ∀ a b : Γ, a ≤ B → b ≤ B → w 2 * max a b ^ 2 ≤ w 2 * B ^ 2 := fun a b ha hb =>
    mul_le_mul' le_rfl (pow_le_pow_left' (max_le ha hb) 2)
  have e1 := ((h_eq_hyp_7568 (-x) (-y / z) z⁻¹ hX h_step_hyp_30768 hzi).1).trans (deriv_sum_eq_lem_56 _ _
    (sz _ _ (IsDerivSumMemPred _ _ _ _ mvpolyPolyProdDef_8 h_eq_hyp_6728 mvpoly_poly_coeff_le_lem_128 h_eq_hyp_2406) h_card_subset_hyp_2 h_eq_hyp_4862) (sz _ _ (IsDerivSumMemPred _ _ _ _ h_eq_hyp_6494 h_eq_hyp_6728 h_eq_hyp_1874 h_eq_hyp_2406) h_eq_hyp_7006 h_eq_hyp_4862))
  have e2 := ((h_eq_hyp_7568 (-y) (-x) z⁻¹ hY hX hzi).1).trans (deriv_sum_eq_lem_56 _ _
    (sz _ _ (IsDerivSumMemPred _ _ _ _ sumDef_106 mvpolyPolyProdDef_8 abelianHeightsDef_244 mvpoly_poly_coeff_le_lem_128) h_card_subset_hyp h_card_subset_hyp_2) (sz _ _ (IsDerivSumMemPred _ _ _ _ h_eq_hyp_6494 mvpolyPolyProdDef_8 h_eq_hyp_1874 mvpoly_poly_coeff_le_lem_128) h_eq_hyp_7006 h_card_subset_hyp_2))
  have matrix_linear_eq_lem_9940 := ((h_eq_hyp_7568 (-y) z⁻¹ z⁻¹ hY hzi hzi).1).trans (deriv_sum_eq_lem_56 _ _
    (sz _ _ (IsDerivSumMemPred _ _ _ _ sumDef_106 h_eq_hyp_6494 abelianHeightsDef_244 h_eq_hyp_1874) h_card_subset_hyp h_eq_hyp_7006) (sz _ _ (IsDerivSumMemPred _ _ _ _ h_eq_hyp_6494 h_eq_hyp_6494 h_eq_hyp_1874 h_eq_hyp_1874) h_eq_hyp_7006 h_eq_hyp_7006))
  have matrix_linear_eq_lem_662 := ((h_eq_hyp_7568 z⁻¹ z⁻¹ z⁻¹ hzi hzi hzi).2.2.1).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' h_eq_hyp_7006 2))
  have mvpoly_poly_eq_lem_126 := hB z (-x) B hz hX h_step_hyp_49348 h_card_subset_hyp_2 (IsDerivSumMemPred _ _ _ _ witt_subspace_eq_lem_2366 mvpolyPolyProdDef_8 submoduleDef_248 mvpoly_poly_coeff_le_lem_128) (IsDerivSumMemPred _ _ _ _ h_eq_hyp_6494 mvpolyPolyProdDef_8 h_eq_hyp_1874 mvpoly_poly_coeff_le_lem_128)
    (IsDerivSumMemPred _ _ _ _ mvpolyPolyDef_182 mvpolyPolyProdDef_8 c1 mvpoly_poly_coeff_le_lem_128) (IsDerivSumMemPred _ _ _ _ m1 mvpolyPolyProdDef_8 abelian_heights_prop_of_ideal_prime_lem_6 mvpoly_poly_coeff_le_lem_128)
  have coreArithmeticDef_1234 := hB z (-y) B hz hY h_step_hyp_49348 h_card_subset_hyp (IsDerivSumMemPred _ _ _ _ witt_subspace_eq_lem_2366 sumDef_106 submoduleDef_248 abelianHeightsDef_244) (IsDerivSumMemPred _ _ _ _ h_eq_hyp_6494 sumDef_106 h_eq_hyp_1874 abelianHeightsDef_244)
    (IsDerivSumMemPred _ _ _ _ mvpolyPolyDef_182 sumDef_106 c1 abelianHeightsDef_244) (IsDerivSumMemPred _ _ _ _ m1 sumDef_106 abelian_heights_prop_of_ideal_prime_lem_6 abelianHeightsDef_244)
  have matrix_linear_eq_lem_8308 := mvpoly_poly_eq_lem_126.2.2.1
  have core_arithmetic_eq_lem_18972 := mvpoly_poly_eq_lem_126.2.2.2
  have h_eq_hyp_5750 := coreArithmeticDef_1234.2.2.1
  have witt_subspace_eq_lem_2668 := coreArithmeticDef_1234.2.2.2
  rw [← div_eq_mul_inv, combinatorics_graph_eq_lem_1680 D w δ q hap (-x) (-y / z) hX h_step_hyp_30768,
    combinatorics_graph_eq_lem_1680 D w δ q hap z⁻¹ (-y / z) hzi h_step_hyp_30768] at e1
  rw [← div_eq_mul_inv, combinatorics_graph_eq_lem_1680 D w δ q hap (-y) (-x) hY hX] at e2
  rw [← div_eq_mul_inv, combinatorics_graph_eq_lem_1680 D w δ q hap (-y) z⁻¹ hY hzi] at matrix_linear_eq_lem_9940
  rw [combinatorics_graph_eq_lem_626 D z hz] at matrix_linear_eq_lem_662
  rw [combinatorics_graph_eq_lem_1680 D w δ q hap (-z) (-x) (neg_ne_zero.2 hz) hX,
    combinatorics_graph_eq_lem_2628 D x] at core_arithmetic_eq_lem_18972
  rw [combinatorics_graph_eq_lem_2628 D y] at witt_subspace_eq_lem_2668
  have pr : ∀ g k : F, w g ≤ B → w k ≤ B → w (g * k) ≤ B ^ 2 := fun g k hg hk => by
    rw [Valuation.map_mul, sq]
    exact mul_le_mul' hg hk
  have coreArithmeticDef_1016 : w (2 * (-(artinGaloisDef_26 D x * artinGaloisDef_26 D x) - artinGaloisDef_26 D y * artinGaloisDef_26 D y + artinGaloisDef_26 D x * artinGaloisDef_26 D z + artinGaloisDef_26 D y * artinGaloisDef_26 D z -
      artinGaloisDef_26 D z * artinGaloisDef_26 D z)) ≤ w 2 * B ^ 2 := by
    rw [Valuation.map_mul]
    refine mul_le_mul' le_rfl ?_
    refine Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_sub_le w ?_ (pr _ _ h_le_hyp_8346 h_le_hyp_8346)) (pr _ _ h_step_hyp_14278 h_step_hyp_49348)) (pr _ _ h_le_hyp_8346 h_step_hyp_49348))
      (pr _ _ h_step_hyp_49348 h_step_hyp_49348)
    rw [Valuation.map_neg]
    exact pr _ _ h_step_hyp_14278 h_step_hyp_14278
  have s1 := Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w e1 e2) matrix_linear_eq_lem_8308) core_arithmetic_eq_lem_18972
  have s2 := Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w s1 matrix_linear_eq_lem_9940) h_eq_hyp_5750) witt_subspace_eq_lem_2668
  have hsum := Valuation.map_add_le w (Valuation.map_add_le w s2 matrix_linear_eq_lem_662) coreArithmeticDef_1016
  refine le_trans (le_of_eq (congrArg w ?_)) hsum
  rw [combinatorics_graph_eq_lem_3710 D x z hx hz, combinatorics_graph_eq_lem_3710 D y z hy hz]
  ring

theorem combinatorics_graph_eq_lem_4500 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g k : F) :
    sum_eq_lem_32 D δ q g k = sum_eq_lem_32 D δ q k g := by
  unfold Arithmetic2.LevelSeven.sum_eq_lem_32 Arithmetic2.LevelSeven.combinatoricsGraphDef_306 Arithmetic2.CoreArithmeticNs2070.symbol
  ring

theorem combinatorics_graph_eq_lem_998 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    artinGaloisDef_26 D (a * b) = artinGaloisDef_26 D a + artinGaloisDef_26 D b := by
  unfold Arithmetic2.LevelSeven.artinGaloisDef_26
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_2972 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : artinGaloisDef_26 D (-g) = artinGaloisDef_26 D g := by
  unfold Arithmetic2.LevelSeven.artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_le_lem_3166 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (g k : F)
    (B : Γ) (hg : g ≠ 0) (hk : k ≠ 0) (h_step_hyp_7150 : w (artinGaloisDef_26 D k) ≤ B) (hj : w (combinatoricsGraphDef_306 D δ g k) ≤ B) :
    w (combinatoricsGraphDef_306 D δ (-g) k) ≤ B ∧ w (combinatoricsGraphDef_306 D δ g⁻¹ k) ≤ B ∧ w (combinatoricsGraphDef_306 D δ k g) ≤ B := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h1, h2, -, -⟩ := combinatorics_graph_le_lem_1250 D w δ hap (-1) g k (by norm_num) hg hk
    have e : combinatoricsGraphDef_306 D δ (-g) k = (combinatoricsGraphDef_306 D δ (-1 * g) k - combinatoricsGraphDef_306 D δ (-1) k - combinatoricsGraphDef_306 D δ g k) +
        combinatoricsGraphDef_306 D δ (-1) k + combinatoricsGraphDef_306 D δ g k := by
      rw [neg_one_mul]; ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (h1.trans h_step_hyp_7150) (h2.trans h_step_hyp_7150)) hj
  · obtain ⟨h1, -, h3, -⟩ := combinatorics_graph_le_lem_1250 D w δ hap g⁻¹ g k (inv_ne_zero hg) hg hk
    have e : combinatoricsGraphDef_306 D δ g⁻¹ k = -(combinatoricsGraphDef_306 D δ (g⁻¹ * g) k - combinatoricsGraphDef_306 D δ g⁻¹ k - combinatoricsGraphDef_306 D δ g k) +
        combinatoricsGraphDef_306 D δ 1 k - combinatoricsGraphDef_306 D δ g k := by
      rw [inv_mul_cancel₀ hg]; ring
    rw [e]
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ ?_ (h3.trans h_step_hyp_7150)) hj
    rw [Valuation.map_neg]
    exact h1.trans h_step_hyp_7150
  · have e : combinatoricsGraphDef_306 D δ k g = -combinatoricsGraphDef_306 D δ g k := by
      unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_306 Arithmetic2.CoreArithmeticNs2070.symbol
      ring
    rw [e, Valuation.map_neg]
    exact hj

theorem combinatorics_graph_le_lem_1692 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (g k : F)
    (B : Γ) (hg : g ≠ 0) (hk : k ≠ 0) (h_step_hyp_46588 : w (artinGaloisDef_26 D g) ≤ B) (h_step_hyp_7150 : w (artinGaloisDef_26 D k) ≤ B)
    (hj : w (combinatoricsGraphDef_306 D δ g k) ≤ B) :
    w (artinGaloisDef_26 D (-g)) ≤ B ∧ w (artinGaloisDef_26 D (-k)) ≤ B ∧ w (combinatoricsGraphDef_306 D δ (-g) (-k)) ≤ B ∧
      w (combinatoricsGraphDef_306 D δ (-g)⁻¹ (-k)) ≤ B ∧ w (combinatoricsGraphDef_306 D δ 1 (-k)) ≤ B ∧ w (combinatoricsGraphDef_306 D δ (-1) (-k)) ≤ B := by
  have matrix_linear_eq_lem_8260 : -g ≠ 0 := neg_ne_zero.2 hg
  have matrix_eq_lem_630 : -k ≠ 0 := neg_ne_zero.2 hk
  have matrix_linear_mem_lem_2394 : w (artinGaloisDef_26 D (-g)) ≤ B := by rw [combinatorics_graph_eq_lem_2972]; exact h_step_hyp_46588
  have ok : w (artinGaloisDef_26 D (-k)) ≤ B := by rw [combinatorics_graph_eq_lem_2972]; exact h_step_hyp_7150
  have a1 := (combinatorics_graph_le_lem_3166 D w δ hap g k B hg hk h_step_hyp_7150 hj).1
  have a2 := (combinatorics_graph_le_lem_3166 D w δ hap (-g) k B matrix_linear_eq_lem_8260 hk h_step_hyp_7150 a1).2.2
  have a3 := (combinatorics_graph_le_lem_3166 D w δ hap k (-g) B hk matrix_linear_eq_lem_8260 matrix_linear_mem_lem_2394 a2).1
  have polynomial_rings_le_lem_1128 := (combinatorics_graph_le_lem_3166 D w δ hap (-k) (-g) B matrix_eq_lem_630 matrix_linear_eq_lem_8260 matrix_linear_mem_lem_2394 a3).2.2
  have polynomial_rings_le_lem_1056 := (combinatorics_graph_le_lem_3166 D w δ hap (-g) (-k) B matrix_linear_eq_lem_8260 matrix_eq_lem_630 ok polynomial_rings_le_lem_1128).2.1
  obtain ⟨-, h2, h3, -⟩ := combinatorics_graph_le_lem_1250 D w δ hap 1 1 (-k) one_ne_zero one_ne_zero matrix_eq_lem_630
  exact ⟨matrix_linear_mem_lem_2394, ok, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, h3.trans ok, h2.trans ok⟩

theorem combinatorics_graph_le_lem_1786 : CoreArithmeticNs134 → Val fun D u w δ q => ∀ B : Γ, (∀ i j, w (artinGaloisDef_26 D (u i / u j)) ≤ B) →
    w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)) ≤ B → w (combinatoricsGraphDef_306 D δ (u 0 / u 3) (u 2 / u 3)) ≤ B →
    w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3)) ≤ B →
    w (complexAnalyticDef_2 D δ q u + complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 1) + complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) +
      complexAnalyticDef_2 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) - artinGaloisDef_1432 D u ^ 2) ≤ w 2 * B ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr B hom hj1 hj2 h_step_hyp_19028
  have coeff_ne_zero_of_val_lem := hu.ne
  have h_step_hyp_6212 : u 1 / u 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have h_ne_zero_hyp_774 : u 0 / u 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 3)
  have h_step_hyp_27486 : u 2 / u 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)
  have hC := combinatorics_graph_ne_zero_lem_290 hL K F D u hu w δ q h2 hap hfr (u 1 / u 3) (u 0 / u 3) (u 2 / u 3) B
    h_step_hyp_6212 h_ne_zero_hyp_774 h_step_hyp_27486 (hom 1 3) (hom 0 3) (hom 2 3) h_step_hyp_19028 hj1
    (combinatorics_graph_le_lem_3166 D w δ hap _ _ B h_ne_zero_hyp_774 h_step_hyp_27486 (hom 2 3) hj2).2.2
  have e1 : -(u 1 / u 3) / (u 2 / u 3) = -u 1 / u 2 := by field_simp [coeff_ne_zero_of_val_lem 3]
  have e2 : -(u 0 / u 3) / (u 2 / u 3) = -u 0 / u 2 := by field_simp [coeff_ne_zero_of_val_lem 3]
  have matrix_linear_eq_lem_9940 : u 1 / u 3 / (u 2 / u 3) = u 1 / u 2 := by field_simp [coeff_ne_zero_of_val_lem 3]
  have matrix_linear_eq_lem_662 : u 0 / u 3 / (u 2 / u 3) = u 0 / u 2 := by field_simp [coeff_ne_zero_of_val_lem 3]
  rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662] at hC
  simp only [← neg_div] at hC
  rw [combinatorics_graph_eq_lem_4500 D δ q (-u 2 / u 3) (-u 0 / u 3)] at hC
  have h0 : complexAnalyticDef_2 D δ q u = sum_eq_lem_32 D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
  have h1 : complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 1) = sum_eq_lem_32 D δ q (-u 0 / u 3) (-u 2 / u 3) := rfl
  have h2' : complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) = sum_eq_lem_32 D δ q (-u 1 / u 3) (-u 0 / u 3) := rfl
  have h_eq_hyp_9622 : complexAnalyticDef_2 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) =
      sum_eq_lem_32 D δ q (-u 1 / u 2) (-u 0 / u 2) := rfl
  have hg : artinGaloisDef_26 D (u 0 / u 1) = artinGaloisDef_26 D (u 0 / u 2) - artinGaloisDef_26 D (u 1 / u 2) := by
    have e : u 0 / u 2 = u 0 / u 1 * (u 1 / u 2) := by field_simp [coeff_ne_zero_of_val_lem 1, coeff_ne_zero_of_val_lem 2]
    rw [e, combinatorics_graph_eq_lem_998 D _ _ (div_ne_zero (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1))
      (div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 2))]
    ring
  have key : complexAnalyticDef_2 D δ q u + complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 1) + complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) +
      complexAnalyticDef_2 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) - artinGaloisDef_1432 D u ^ 2 =
      (sum_eq_lem_32 D δ q (-u 1 / u 2) (-u 0 / u 2) - sum_eq_lem_32 D δ q (-u 1 / u 3) (-u 0 / u 3) -
        sum_eq_lem_32 D δ q (-u 1 / u 3) (-u 2 / u 3) - sum_eq_lem_32 D δ q (-u 0 / u 3) (-u 2 / u 3) -
        artinGaloisDef_26 D (u 1 / u 2) ^ 2 - artinGaloisDef_26 D (u 0 / u 2) ^ 2 - artinGaloisDef_26 D (u 2 / u 3) ^ 2) +
      2 * (sum_eq_lem_32 D δ q (-u 1 / u 3) (-u 2 / u 3) + sum_eq_lem_32 D δ q (-u 0 / u 3) (-u 2 / u 3) +
        sum_eq_lem_32 D δ q (-u 1 / u 3) (-u 0 / u 3) + artinGaloisDef_26 D (u 1 / u 2) * artinGaloisDef_26 D (u 0 / u 2) -
        artinGaloisDef_26 D (u 0 / u 2) * artinGaloisDef_26 D (u 2 / u 3) + artinGaloisDef_26 D (u 1 / u 2) * artinGaloisDef_26 D (u 2 / u 3)) := by
    rw [h0, h1, h2', h_eq_hyp_9622]
    unfold Arithmetic2.LevelSeven.artinGaloisDef_1432
    rw [hg]
    ring
  rw [key]
  have hF : ∀ g k : F, g ≠ 0 → k ≠ 0 → w (artinGaloisDef_26 D g) ≤ B → w (artinGaloisDef_26 D k) ≤ B →
      w (combinatoricsGraphDef_306 D δ g k) ≤ B → w (sum_eq_lem_32 D δ q (-g) (-k)) ≤ B ^ 2 := by
    intro g k hg hk h_step_hyp_46588 h_step_hyp_7150 hj
    obtain ⟨a, b, c, d, e, f⟩ := combinatorics_graph_le_lem_1692 D w δ hap g k B hg hk h_step_hyp_46588 h_step_hyp_7150 hj
    exact (combinatorics_graph_ne_zero_lem_296 hL K F D u hu w δ q h2 hap hfr (-g) (-k) B (neg_ne_zero.2 hg)
      (neg_ne_zero.2 hk) a b c d e f).2.1
  have PolynomialRingsNs1186 := hF _ _ h_step_hyp_6212 h_step_hyp_27486 (hom 1 3) (hom 2 3) hj1
  have MatrixLinearNs1124 := hF _ _ h_ne_zero_hyp_774 h_step_hyp_27486 (hom 0 3) (hom 2 3) hj2
  have PolynomialRingsNs2176 := hF _ _ h_step_hyp_6212 h_ne_zero_hyp_774 (hom 1 3) (hom 0 3) h_step_hyp_19028
  simp only [← neg_div] at PolynomialRingsNs1186 MatrixLinearNs1124 PolynomialRingsNs2176
  have val_fld_2436 : ∀ i j k l : Fin 4, w (artinGaloisDef_26 D (u i / u j) * artinGaloisDef_26 D (u k / u l)) ≤ B ^ 2 := by
    intro i j k l
    rw [map_mul, sq]
    exact mul_le_mul' (hom i j) (hom k l)
  have hX : w (sum_eq_lem_32 D δ q (-u 1 / u 3) (-u 2 / u 3) + sum_eq_lem_32 D δ q (-u 0 / u 3) (-u 2 / u 3) +
      sum_eq_lem_32 D δ q (-u 1 / u 3) (-u 0 / u 3) + artinGaloisDef_26 D (u 1 / u 2) * artinGaloisDef_26 D (u 0 / u 2) -
      artinGaloisDef_26 D (u 0 / u 2) * artinGaloisDef_26 D (u 2 / u 3) + artinGaloisDef_26 D (u 1 / u 2) * artinGaloisDef_26 D (u 2 / u 3)) ≤ B ^ 2 := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _
      (Valuation.map_add_le _ (Valuation.map_add_le _ PolynomialRingsNs1186 MatrixLinearNs1124) PolynomialRingsNs2176) (val_fld_2436 1 2 0 2)) (val_fld_2436 0 2 2 3)) (val_fld_2436 1 2 2 3)
  refine Valuation.map_add_le _ hC ?_
  rw [map_mul]
  exact mul_le_mul' le_rfl hX

theorem combinatorics_graph_eq_lem_3526 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : combinatoricsGraphDef_306 D δ g h = -combinatoricsGraphDef_306 D δ h g := by
  unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_306 Arithmetic2.CoreArithmeticNs2070.symbol
  ring

theorem combinatorics_graph_eq_lem_1674 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : sum_eq_lem_32 D δ q g h = sum_eq_lem_32 D δ q h g := by
  unfold Arithmetic2.LevelSeven.sum_eq_lem_32
  rw [combinatorics_graph_eq_lem_3526 D δ g h]
  ring

theorem combinatorics_graph_le_lem_266 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g h : F) (B : Γ)
    (hg : w (artinGaloisDef_26 D g) ≤ B) (hh' : w (artinGaloisDef_26 D h) ≤ B) (hj : w (combinatoricsGraphDef_306 D δ h g) ≤ B) :
    size D w δ g h ≤ B := by
  unfold Arithmetic2.LevelSeven.size
  rw [combinatorics_graph_eq_lem_3526 D δ g h, Valuation.map_neg]
  exact max_le hj (max_le hg hh')

theorem combinatorics_graph_le_lem_3058 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu3 : u 3 ≠ 0) (h3 : w (u 3) = norm_le_lem w u) (X : F) (B : Γ)
    (hX : w X ≤ w 2 * (norm_le_lem w u * B) ^ 2) : w (X / u 3 ^ 2) ≤ w 2 * B ^ 2 := by
  have coeff_ne_zero_of_val_lem : norm_le_lem w u ^ 2 ≠ 0 := pow_ne_zero _ (h3 ▸ (Valuation.ne_zero_iff w).2 hu3)
  rw [map_div₀, map_pow, h3, div_eq_mul_inv]
  calc w X * (norm_le_lem w u ^ 2)⁻¹ ≤ (w 2 * B ^ 2 * norm_le_lem w u ^ 2) * (norm_le_lem w u ^ 2)⁻¹ :=
        mul_le_mul' (by rw [mul_pow, mul_comm (norm_le_lem w u ^ 2), ← mul_assoc] at hX; exact hX) le_rfl
    _ = w 2 * B ^ 2 := by rw [mul_assoc _ (norm_le_lem w u ^ 2), mul_inv_cancel₀ coeff_ne_zero_of_val_lem, mul_one]

theorem combinatorics_graph_le_lem_1750 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h3 : w (u 3) = norm_le_lem w u) (a b : Fin 4) (s t : Γ) (x : F) (B : Γ) (hs : s ≤ B)
    (ht : t ≤ B) (ho : w x ≤ B) :
    w 2 * max (max (w (u a) * s) (w (u b) * t)) (w (u 3 * x)) ^ 2 ≤ w 2 * (norm_le_lem w u * B) ^ 2 := by
  refine mul_le_mul' le_rfl (pow_le_pow_left' ?_ 2)
  refine max_le (max_le ?_ ?_) ?_
  · exact mul_le_mul' (combinatorics_graph_le_lem_174 w u a) hs
  · exact mul_le_mul' (combinatorics_graph_le_lem_174 w u b) ht
  · rw [map_mul, h3]; exact mul_le_mul' le_rfl ho

theorem combinatorics_graph_le_lem_1574 : SchemesCurvesNs38 → Val fun D u w δ q => w (u 3) = norm_le_lem w u → ∀ B : Γ,
    (∀ i j, w (artinGaloisDef_26 D (u i / u j)) ≤ B) →
    w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)) ≤ B → w (combinatoricsGraphDef_306 D δ (u 0 / u 3) (u 2 / u 3)) ≤ B →
    w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3)) ≤ B →
    w ((u 2 / u 3) ^ 2 * complexAnalyticDef_2 D δ q u + (u 0 / u 3) ^ 2 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) -
      u 0 / u 3 * (u 2 / u 3) * artinGaloisDef_26 D (u 1 / u 3) * (artinGaloisDef_26 D (u 0 / u 2) + artinGaloisDef_26 D (u 1 / u 3))) ≤
        w 2 * B ^ 2 ∧
    w ((u 2 / u 3) ^ 2 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 1) +
      (u 1 / u 3) ^ 2 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) -
      u 1 / u 3 * (u 2 / u 3) * artinGaloisDef_26 D (u 0 / u 3) * (artinGaloisDef_26 D (u 1 / u 2) + artinGaloisDef_26 D (u 0 / u 3))) ≤
        w 2 * B ^ 2 := by
  intro hK K F _ _ _ _ _ D u hu w δ q h2 hap hfr h3 B hom h_step_hyp_45012 h_step_hyp_36132 h_step_hyp_15022
  have hu3 : u 3 ≠ 0 := hu.ne 3
  have a0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have a1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
  have a2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
  have a3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  have mvpoly_poly_eq_lem_1986 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
  have polynomial_rings_eq_lem_4406 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
  have polynomial_rings_eq_lem_3516 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
  obtain ⟨c, c0, c1, c2, matrix_linear_eq_lem_12938⟩ : ∃ c : Equiv.Perm (Fin 4), c 0 = 1 ∧ c 1 = 2 ∧ c 2 = 0 ∧ c 3 = 3 :=
    ⟨Equiv.swap 0 2 * Equiv.swap 0 1, by decide⟩
  have d1 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by decide
  have d2 : Equiv.swap (0 : Fin 4) 2 2 = 0 := by decide
  have d3 : Equiv.swap (0 : Fin 4) 2 3 = 3 := by decide
  have hjs : ∀ g h : F, w (combinatoricsGraphDef_306 D δ h g) = w (combinatoricsGraphDef_306 D δ g h) := fun g h => by
    rw [combinatorics_graph_eq_lem_3526 D δ h g, Valuation.map_neg]
  constructor
  · have k := (hK K F D (u ∘ Equiv.swap 1 2) (combinatorics_graph_prop_lem_428 D u hu _) w δ q h2 hap hfr
      (by rw [combinatorics_graph_eq_lem_4110]; simpa [a3] using h3)).2
    simp only [Function.comp_apply, Arithmetic2.LevelSeven.complexAnalyticDef_2, Arithmetic2.LevelSeven.artinGaloisDef_1432, a0, a1, a2, a3, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406,
      polynomial_rings_eq_lem_3516] at k
    have e : (u 2 / u 3) ^ 2 * complexAnalyticDef_2 D δ q u + (u 0 / u 3) ^ 2 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) -
        u 0 / u 3 * (u 2 / u 3) * artinGaloisDef_26 D (u 1 / u 3) * (artinGaloisDef_26 D (u 0 / u 2) + artinGaloisDef_26 D (u 1 / u 3)) =
        (u 2 ^ 2 * sum_eq_lem_32 D δ q (-u 2 / u 3) (-u 1 / u 3) + u 0 ^ 2 * sum_eq_lem_32 D δ q (-u 0 / u 3)
          (-u 1 / u 3) - u 0 * u 2 * artinGaloisDef_26 D (u 1 / u 3) * (artinGaloisDef_26 D (u 0 / u 2) + artinGaloisDef_26 D (u 1 / u 3))) /
          u 3 ^ 2 := by
      simp only [Arithmetic2.LevelSeven.complexAnalyticDef_2, Function.comp_apply, d1, d2, d3]
      rw [combinatorics_graph_eq_lem_1674 D δ q (-u 2 / u 3), combinatorics_graph_eq_lem_1674 D δ q (-u 0 / u 3)]
      ring
    rw [e]
    refine combinatorics_graph_le_lem_3058 w u hu3 h3 _ B (le_trans k ?_)
    refine combinatorics_graph_le_lem_1750 w u h3 2 0 _ _ _ B ?_ ?_ (hom 1 3)
    · exact combinatorics_graph_le_lem_266 D w δ _ _ B (hom 2 3) (hom 1 3) h_step_hyp_45012
    · exact combinatorics_graph_le_lem_266 D w δ _ _ B (hom 0 3) (hom 1 3) h_step_hyp_15022
  · have k := (hK K F D (u ∘ c) (combinatorics_graph_prop_lem_428 D u hu _) w δ q h2 hap
      hfr (by rw [combinatorics_graph_eq_lem_4110]; simpa [matrix_linear_eq_lem_12938] using h3)).2
    simp only [Function.comp_apply, Arithmetic2.LevelSeven.complexAnalyticDef_2, Arithmetic2.LevelSeven.artinGaloisDef_1432, c0, c1, c2, matrix_linear_eq_lem_12938, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406,
      polynomial_rings_eq_lem_3516] at k
    have e : (u 2 / u 3) ^ 2 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 1) +
        (u 1 / u 3) ^ 2 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) -
        u 1 / u 3 * (u 2 / u 3) * artinGaloisDef_26 D (u 0 / u 3) * (artinGaloisDef_26 D (u 1 / u 2) + artinGaloisDef_26 D (u 0 / u 3)) =
        (u 2 ^ 2 * sum_eq_lem_32 D δ q (-u 2 / u 3) (-u 0 / u 3) + u 1 ^ 2 * sum_eq_lem_32 D δ q (-u 1 / u 3)
          (-u 0 / u 3) - u 1 * u 2 * artinGaloisDef_26 D (u 0 / u 3) * (artinGaloisDef_26 D (u 1 / u 2) + artinGaloisDef_26 D (u 0 / u 3))) /
          u 3 ^ 2 := by
      simp only [Arithmetic2.LevelSeven.complexAnalyticDef_2, Function.comp_apply, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, d1, d2, d3]
      rw [combinatorics_graph_eq_lem_1674 D δ q (-u 0 / u 3) (-u 2 / u 3)]
      ring
    rw [e]
    refine combinatorics_graph_le_lem_3058 w u hu3 h3 _ B (le_trans k ?_)
    refine combinatorics_graph_le_lem_1750 w u h3 2 1 _ _ _ B ?_ ?_ (hom 0 3)
    · exact combinatorics_graph_le_lem_266 D w δ _ _ B (hom 2 3) (hom 0 3) h_step_hyp_36132
    · exact combinatorics_graph_le_lem_266 D w δ _ _ B (hom 1 3) (hom 0 3) (by rw [hjs]; exact h_step_hyp_15022)

theorem combinatorics_graph_eq_lem_3168 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) : artinGaloisDef_26 D (a / c) = artinGaloisDef_26 D a - artinGaloisDef_26 D c := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_zero_of_sum_lem_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) :
    u 0 * artinGaloisDef_26 D (u 0) + u 1 * artinGaloisDef_26 D (u 1) + u 2 * artinGaloisDef_26 D (u 2) + u 3 * artinGaloisDef_26 D (u 3) = 0 := by
  have h : ∀ i, u i * artinGaloisDef_26 D (u i) = D (u i) := fun i => by
    unfold artinGaloisDef_26
    exact mul_div_cancel₀ _ (coeff_ne_zero_of_val_lem i)
  rw [h, h, h, h, ← map_add, ← map_add, ← map_add]
  rw [Fin.sum_univ_four] at hsum
  rw [hsum, map_zero]

theorem combinatorics_graph_eq_lem_3068 {F : Type} [Field F] (matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_lt_lem_158 abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 H0 H1 H2 MatrixLinearNs1458 : F)
    (hs : matrix_linear_eq_lem_4104 + mvpoly_poly_eq_lem_1986 + polynomial_rings_eq_lem_4406 + 1 = 0) (ht : matrix_linear_eq_lem_4104 * polynomial_rings_lt_lem_158 + mvpoly_poly_eq_lem_1986 * abelianHeightsDef_260 + polynomial_rings_eq_lem_4406 * complexAnalyticDef_38 + complexAnalyticDef_128 = 0) :
    H2 - polynomial_rings_eq_lem_4406 ^ 2 * MatrixLinearNs1458 + polynomial_rings_eq_lem_4406 * (polynomial_rings_lt_lem_158 - abelianHeightsDef_260) * ((polynomial_rings_lt_lem_158 - abelianHeightsDef_260) + (complexAnalyticDef_38 - complexAnalyticDef_128)) =
      -polynomial_rings_eq_lem_4406 ^ 2 * (H0 + H1 + H2 + MatrixLinearNs1458 - ((polynomial_rings_lt_lem_158 - abelianHeightsDef_260) + (complexAnalyticDef_38 - complexAnalyticDef_128)) ^ 2) +
        (polynomial_rings_eq_lem_4406 ^ 2 * H0 + matrix_linear_eq_lem_4104 ^ 2 * H2 - matrix_linear_eq_lem_4104 * polynomial_rings_eq_lem_4406 * (abelianHeightsDef_260 - complexAnalyticDef_128) * ((polynomial_rings_lt_lem_158 - complexAnalyticDef_38) + (abelianHeightsDef_260 - complexAnalyticDef_128))) +
        (polynomial_rings_eq_lem_4406 ^ 2 * H1 + mvpoly_poly_eq_lem_1986 ^ 2 * H2 - mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406 * (polynomial_rings_lt_lem_158 - complexAnalyticDef_128) * ((abelianHeightsDef_260 - complexAnalyticDef_38) + (polynomial_rings_lt_lem_158 - complexAnalyticDef_128))) +
        2 * (matrix_linear_eq_lem_4104 * mvpoly_poly_eq_lem_1986 - polynomial_rings_eq_lem_4406) * H2 +
        2 * (polynomial_rings_eq_lem_4406 * ((abelianHeightsDef_260 - complexAnalyticDef_38) * (matrix_linear_eq_lem_4104 * (abelianHeightsDef_260 - complexAnalyticDef_128) + mvpoly_poly_eq_lem_1986 * (polynomial_rings_lt_lem_158 - complexAnalyticDef_128)) -
          ((polynomial_rings_lt_lem_158 - abelianHeightsDef_260) + (complexAnalyticDef_38 - complexAnalyticDef_128)) * (matrix_linear_eq_lem_4104 * (polynomial_rings_lt_lem_158 - abelianHeightsDef_260) + polynomial_rings_eq_lem_4406 * ((polynomial_rings_lt_lem_158 - abelianHeightsDef_260) + (complexAnalyticDef_38 - complexAnalyticDef_128))))) := by
  linear_combination
    (-H2*matrix_linear_eq_lem_4104 - H2*mvpoly_poly_eq_lem_1986 + H2*polynomial_rings_eq_lem_4406 + H2 + matrix_linear_eq_lem_4104^2*polynomial_rings_eq_lem_4406*polynomial_rings_lt_lem_158^2 + 2*matrix_linear_eq_lem_4104*mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_4406*polynomial_rings_lt_lem_158*abelianHeightsDef_260 + 2*matrix_linear_eq_lem_4104*polynomial_rings_eq_lem_4406^2*polynomial_rings_lt_lem_158*complexAnalyticDef_38
      + 2*matrix_linear_eq_lem_4104*polynomial_rings_eq_lem_4406*polynomial_rings_lt_lem_158^2 - 2*matrix_linear_eq_lem_4104*polynomial_rings_eq_lem_4406*polynomial_rings_lt_lem_158*abelianHeightsDef_260 + matrix_linear_eq_lem_4104*polynomial_rings_eq_lem_4406*polynomial_rings_lt_lem_158*complexAnalyticDef_38 + mvpoly_poly_eq_lem_1986^2*polynomial_rings_eq_lem_4406*abelianHeightsDef_260^2 + 2*mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_4406^2*abelianHeightsDef_260*complexAnalyticDef_38
      + 2*mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_4406*polynomial_rings_lt_lem_158*abelianHeightsDef_260 - 2*mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_4406*abelianHeightsDef_260^2 + mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_4406*abelianHeightsDef_260*complexAnalyticDef_38 + polynomial_rings_eq_lem_4406^3*complexAnalyticDef_38^2 + 2*polynomial_rings_eq_lem_4406^2*polynomial_rings_lt_lem_158*complexAnalyticDef_38 - 2*polynomial_rings_eq_lem_4406^2*abelianHeightsDef_260*complexAnalyticDef_38
      + polynomial_rings_eq_lem_4406^2*complexAnalyticDef_38^2 + polynomial_rings_eq_lem_4406*polynomial_rings_lt_lem_158^2 - 2*polynomial_rings_eq_lem_4406*polynomial_rings_lt_lem_158*abelianHeightsDef_260 + polynomial_rings_eq_lem_4406*polynomial_rings_lt_lem_158*complexAnalyticDef_38 + polynomial_rings_eq_lem_4406*abelianHeightsDef_260^2 - polynomial_rings_eq_lem_4406*abelianHeightsDef_260*complexAnalyticDef_38) * hs +
    (-polynomial_rings_eq_lem_4406*(matrix_linear_eq_lem_4104^2*polynomial_rings_lt_lem_158 + matrix_linear_eq_lem_4104*mvpoly_poly_eq_lem_1986*polynomial_rings_lt_lem_158 + matrix_linear_eq_lem_4104*mvpoly_poly_eq_lem_1986*abelianHeightsDef_260 + matrix_linear_eq_lem_4104*polynomial_rings_eq_lem_4406*polynomial_rings_lt_lem_158 + matrix_linear_eq_lem_4104*polynomial_rings_eq_lem_4406*complexAnalyticDef_38 + 3*matrix_linear_eq_lem_4104*polynomial_rings_lt_lem_158 - 2*matrix_linear_eq_lem_4104*abelianHeightsDef_260 + matrix_linear_eq_lem_4104*complexAnalyticDef_38
      - matrix_linear_eq_lem_4104*complexAnalyticDef_128 + mvpoly_poly_eq_lem_1986^2*abelianHeightsDef_260 + mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_4406*abelianHeightsDef_260 + mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_4406*complexAnalyticDef_38 + 2*mvpoly_poly_eq_lem_1986*polynomial_rings_lt_lem_158 - mvpoly_poly_eq_lem_1986*abelianHeightsDef_260 + mvpoly_poly_eq_lem_1986*complexAnalyticDef_38 - mvpoly_poly_eq_lem_1986*complexAnalyticDef_128 + polynomial_rings_eq_lem_4406^2*complexAnalyticDef_38
      + 2*polynomial_rings_eq_lem_4406*polynomial_rings_lt_lem_158 - 2*polynomial_rings_eq_lem_4406*abelianHeightsDef_260 + 2*polynomial_rings_eq_lem_4406*complexAnalyticDef_38 - polynomial_rings_eq_lem_4406*complexAnalyticDef_128 + polynomial_rings_lt_lem_158 - abelianHeightsDef_260)) * ht

theorem combinatorics_graph_prop_of_sum_lem_58 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (H0 H1 H2 MatrixLinearNs1458 : F) (B : Γ) (hsum : ∑ i, u i = 0)
    (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (h3 : w (u 3) = norm_le_lem w u) (hom : ∀ i j, w (artinGaloisDef_26 D (u i / u j)) ≤ B)
    (h_step_hyp_49376 : w H2 ≤ B ^ 2) (hC : w (H0 + H1 + H2 + MatrixLinearNs1458 - artinGaloisDef_1432 D u ^ 2) ≤ w 2 * B ^ 2)
    (h_ne_hyp_266 : w ((u 2 / u 3) ^ 2 * H0 + (u 0 / u 3) ^ 2 * H2 -
      u 0 / u 3 * (u 2 / u 3) * artinGaloisDef_26 D (u 1 / u 3) * (artinGaloisDef_26 D (u 0 / u 2) + artinGaloisDef_26 D (u 1 / u 3))) ≤
        w 2 * B ^ 2)
    (h12 : w ((u 2 / u 3) ^ 2 * H1 + (u 1 / u 3) ^ 2 * H2 -
      u 1 / u 3 * (u 2 / u 3) * artinGaloisDef_26 D (u 0 / u 3) * (artinGaloisDef_26 D (u 1 / u 2) + artinGaloisDef_26 D (u 0 / u 3))) ≤
        w 2 * B ^ 2) :
    w (H2 - (u 2 / u 3) ^ 2 * MatrixLinearNs1458 + u 2 / u 3 * artinGaloisDef_26 D (u 0 / u 1) * artinGaloisDef_1432 D u) ≤ w 2 * B ^ 2 := by
  have hω : ∀ i j, artinGaloisDef_26 D (u i / u j) = artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u j) := fun i j =>
    combinatorics_graph_eq_lem_3168 D (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j)
  have h_eq_hyp_6138 := coeff_ne_zero_of_val_lem 3
  have hs : u 0 / u 3 + u 1 / u 3 + u 2 / u 3 + 1 = 0 := by
    have h := hsum
    rw [Fin.sum_univ_four] at h
    field_simp
    linear_combination h
  have ht : u 0 / u 3 * artinGaloisDef_26 D (u 0) + u 1 / u 3 * artinGaloisDef_26 D (u 1) + u 2 / u 3 * artinGaloisDef_26 D (u 2) +
      artinGaloisDef_26 D (u 3) = 0 := by
    have h := combinatorics_graph_eq_zero_of_sum_lem_12 D u hsum coeff_ne_zero_of_val_lem
    field_simp
    linear_combination h
  have e := combinatorics_graph_eq_lem_3068 (u 0 / u 3) (u 1 / u 3) (u 2 / u 3) (artinGaloisDef_26 D (u 0)) (artinGaloisDef_26 D (u 1))
    (artinGaloisDef_26 D (u 2)) (artinGaloisDef_26 D (u 3)) H0 H1 H2 MatrixLinearNs1458 hs ht
  rw [← hω 0 1, ← hω 2 3, ← hω 1 3, ← hω 0 2, ← hω 0 3, ← hω 1 2] at e
  unfold artinGaloisDef_1432 at hC ⊢
  rw [e]
  have hpos : 0 < w (u 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h_eq_hyp_6138)
  have hb : ∀ i, w (u i / u 3) ≤ 1 := fun i => by
    rw [map_div₀]
    exact (div_le_one₀ hpos).2 (h3 ▸ combinatorics_graph_le_lem_174 w u i)
  have hm : ∀ x y : F, w x ≤ 1 → w y ≤ B → w (x * y) ≤ B := fun x y hx hy => by
    rw [map_mul]
    simpa using mul_le_mul' hx hy
  have hga : w (artinGaloisDef_26 D (u 0 / u 1) + artinGaloisDef_26 D (u 2 / u 3)) ≤ B := w.map_add_le (hom 0 1) (hom 2 3)
  have h_nat_deg_eq_hyp_30 : ∀ x y : F, w x ≤ B → w y ≤ B → w (x * y) ≤ B ^ 2 := fun x y hx hy => by
    rw [map_mul, pow_two]
    exact mul_le_mul' hx hy
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le ?_ h_ne_hyp_266) h12) ?_) ?_
  · rw [map_mul, Valuation.map_neg, map_pow]
    calc _ ≤ 1 * (w 2 * B ^ 2) := mul_le_mul' (pow_le_one' (hb 2) 2) hC
      _ = _ := one_mul _
  · have hb01 : w (u 0 / u 3 * (u 1 / u 3) - u 2 / u 3) ≤ 1 :=
      w.map_sub_le (by rw [map_mul]; exact mul_le_one' (hb 0) (hb 1)) (hb 2)
    rw [map_mul, map_mul]
    calc _ ≤ w 2 * 1 * B ^ 2 := mul_le_mul' (mul_le_mul' le_rfl hb01) h_step_hyp_49376
      _ = _ := by rw [mul_one]
  · rw [map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul]
    calc _ ≤ 1 * B ^ 2 := by
          refine mul_le_mul' (hb 2) (w.map_sub_le (h_nat_deg_eq_hyp_30 _ _ (hom 1 2) ?_) (h_nat_deg_eq_hyp_30 _ _ hga ?_))
          · exact w.map_add_le (hm _ _ (hb 0) (hom 1 3)) (hm _ _ (hb 1) (hom 0 3))
          · exact w.map_add_le (hm _ _ (hb 0) (hom 0 1)) (hm _ _ (hb 2) hga)
      _ = _ := one_mul _

theorem combinatorics_graph_eq_lem_2874 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    artinGaloisDef_26 D (a / b) = artinGaloisDef_26 D a - artinGaloisDef_26 D b := by
  unfold Arithmetic2.LevelSeven.artinGaloisDef_26
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_zero_of_sum_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) :
    u 0 * (artinGaloisDef_26 D (u 0) - artinGaloisDef_26 D (u 1)) + u 2 * (artinGaloisDef_26 D (u 2) - artinGaloisDef_26 D (u 1)) +
      u 3 * (artinGaloisDef_26 D (u 3) - artinGaloisDef_26 D (u 1)) = 0 := by
  have hD : ∑ i, D (u i) = 0 := by rw [← map_sum, hsum, map_zero]
  have hw : ∀ i, D (u i) = u i * artinGaloisDef_26 D (u i) := fun i => by
    unfold Arithmetic2.LevelSeven.artinGaloisDef_26
    field_simp [coeff_ne_zero_of_val_lem i]
  rw [Fin.sum_univ_four] at hsum hD
  rw [hw, hw, hw, hw] at hD
  linear_combination hD - artinGaloisDef_26 D (u 1) * hsum

theorem combinatorics_graph_eq_of_sum_lem_16 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) :
    combinatoricsGraphDef_332 D δ q u - combinatoricsGraphDef_332 D δ q (u ∘ Equiv.swap 2 3) =
      u 0 / u 2 ^ 2 * (complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) -
        (u 2 / u 3) ^ 2 * complexAnalyticDef_2 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) +
        u 2 / u 3 * artinGaloisDef_26 D (u 0 / u 1) * artinGaloisDef_1432 D u) - 2 * artinGaloisDef_26 D (u 0 / u 1) * artinGaloisDef_26 D (u 1 / u 2) / u 3 := by
  have e0 : (u ∘ Equiv.swap 2 3) 0 = u 0 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e1 : (u ∘ Equiv.swap 2 3) 1 = u 1 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : (u ∘ Equiv.swap 2 3) 2 = u 3 := by simp
  have matrix_linear_eq_lem_9940 : (u ∘ Equiv.swap 2 3) 3 = u 2 := by simp
  have hE := combinatorics_graph_eq_zero_of_sum_lem_2 D u hsum coeff_ne_zero_of_val_lem
  unfold combinatoricsGraphDef_332 Arithmetic2.LevelSeven.artinGaloisDef_1432
  rw [e0, e1, e2, matrix_linear_eq_lem_9940, combinatorics_graph_eq_lem_2874 D (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3),
    combinatorics_graph_eq_lem_2874 D (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 2), combinatorics_graph_eq_lem_2874 D (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1),
    combinatorics_graph_eq_lem_2874 D (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3), combinatorics_graph_eq_lem_2874 D (coeff_ne_zero_of_val_lem 3) (coeff_ne_zero_of_val_lem 2)]
  have h2 := coeff_ne_zero_of_val_lem 2
  have h3 := coeff_ne_zero_of_val_lem 3
  generalize complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) = X at *
  generalize complexAnalyticDef_2 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) = Y at *
  generalize artinGaloisDef_26 D (u 0) = a at *
  generalize artinGaloisDef_26 D (u 1) = b at *
  generalize artinGaloisDef_26 D (u 2) = c at *
  generalize artinGaloisDef_26 D (u 3) = d at *
  rw [← sub_eq_zero]
  have hz : -(a - b + (c - d)) * (u 0 * (a - b) + u 2 * (c - b) + u 3 * (d - b)) /
      (u 2 * u 3) = 0 := by rw [hE]; simp
  rw [← hz]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_4318 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D x - artinGaloisDef_26 D y := by
  unfold Arithmetic2.LevelSeven.artinGaloisDef_26
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_3236 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) (hx : x ≠ 0) : x * artinGaloisDef_26 D x = D x := by
  unfold Arithmetic2.LevelSeven.artinGaloisDef_26
  field_simp

theorem combinatorics_graph_eq_of_sum_lem_8 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (v : Fin 4 → F) (hsum : ∑ i, v i = 0) (coeff_ne_zero_of_val_lem : ∀ i, v i ≠ 0) :
    combinatoricsGraphDef_332 D δ q v - combinatoricsGraphDef_332 D δ q (v ∘ Equiv.swap 1 2) =
      v 0 / (v 1 ^ 2 * v 2 ^ 2) * (v 1 ^ 2 * complexAnalyticDef_2 D δ q (v ∘ Equiv.swap 0 2) -
        v 2 ^ 2 * complexAnalyticDef_2 D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) -
        v 1 * v 2 * artinGaloisDef_26 D (v 0 / v 3) * artinGaloisDef_1432 D v) - 2 * artinGaloisDef_26 D (v 0 / v 3) * artinGaloisDef_26 D (v 2 / v 3) / v 1 := by
  have core_arithmetic_eq_lem_15176 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have hS : v 0 * artinGaloisDef_26 D (v 0) + v 1 * artinGaloisDef_26 D (v 1) + v 2 * artinGaloisDef_26 D (v 2) + v 3 * artinGaloisDef_26 D (v 3) = 0 := by
    rw [combinatorics_graph_eq_lem_3236 D _ (coeff_ne_zero_of_val_lem 0), combinatorics_graph_eq_lem_3236 D _ (coeff_ne_zero_of_val_lem 1),
      combinatorics_graph_eq_lem_3236 D _ (coeff_ne_zero_of_val_lem 2), combinatorics_graph_eq_lem_3236 D _ (coeff_ne_zero_of_val_lem 3), ← map_add, ← map_add,
      ← map_add, core_arithmetic_eq_lem_15176, map_zero]
  have e1 : complexAnalyticDef_2 D δ q (v ∘ Equiv.swap 0 2) = sum_eq_lem_32 D δ q (-v 1 / v 3) (-v 0 / v 3) := by
    unfold Arithmetic2.LevelSeven.complexAnalyticDef_2
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : complexAnalyticDef_2 D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) =
      sum_eq_lem_32 D δ q (-v 2 / v 3) (-v 0 / v 3) := by
    unfold Arithmetic2.LevelSeven.complexAnalyticDef_2
    simp [Equiv.swap_apply_of_ne_of_ne]
  have matrix_linear_eq_lem_9940 : artinGaloisDef_1432 D (v ∘ Equiv.swap 1 2) = artinGaloisDef_26 D (v 0 / v 2) + artinGaloisDef_26 D (v 1 / v 3) := by
    unfold Arithmetic2.LevelSeven.artinGaloisDef_1432
    simp [Equiv.swap_apply_of_ne_of_ne]
  have matrix_linear_eq_lem_662 : (v ∘ Equiv.swap 1 2) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have matrix_linear_eq_lem_8308 : (v ∘ Equiv.swap 1 2) 1 = v 2 := by simp
  have core_arithmetic_eq_lem_18972 : (v ∘ Equiv.swap 1 2) 2 = v 1 := by simp
  have h_eq_hyp_5750 : (v ∘ Equiv.swap 1 2) 3 = v 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  unfold combinatoricsGraphDef_332
  rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972, h_eq_hyp_5750]
  unfold Arithmetic2.LevelSeven.artinGaloisDef_1432
  have core_arithmetic_le_lem_1142 := coeff_ne_zero_of_val_lem 0
  have hn1 := coeff_ne_zero_of_val_lem 1
  have hn2 := coeff_ne_zero_of_val_lem 2
  have hn3 := coeff_ne_zero_of_val_lem 3
  rw [combinatorics_graph_eq_lem_4318 D _ _ hn1 hn3, combinatorics_graph_eq_lem_4318 D _ _ core_arithmetic_le_lem_1142 hn1,
    combinatorics_graph_eq_lem_4318 D _ _ hn2 hn3, combinatorics_graph_eq_lem_4318 D _ _ core_arithmetic_le_lem_1142 hn2,
    combinatorics_graph_eq_lem_4318 D _ _ core_arithmetic_le_lem_1142 hn3]
  generalize sum_eq_lem_32 D δ q (-v 1 / v 3) (-v 0 / v 3) = f1
  generalize sum_eq_lem_32 D δ q (-v 2 / v 3) (-v 0 / v 3) = f2
  generalize artinGaloisDef_26 D (v 0) = a at hS ⊢
  generalize artinGaloisDef_26 D (v 1) = b at hS ⊢
  generalize artinGaloisDef_26 D (v 2) = c at hS ⊢
  generalize artinGaloisDef_26 D (v 3) = d at hS ⊢
  have hT : v 0 * a + v 1 * b + v 2 * c + v 3 * d - d * (v 0 + v 1 + v 2 + v 3) = 0 := by
    rw [hS, core_arithmetic_eq_lem_15176]
    ring
  linear_combination (norm := skip) ((a - d) - (b - d) + (c - d)) / (v 1 * v 2) * hT
  field_simp
  ring

theorem combinatorics_graph_eq_lem_3152 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : F) : artinGaloisDef_26 D (-a) = artinGaloisDef_26 D a := by
  unfold artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_le_lem_686 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (B : Γ) (h_abs_le_hyp_136 : w (artinGaloisDef_26 D a) ≤ B) (h_eq_hyp_9796 : w (artinGaloisDef_26 D b) ≤ B) (hba : w (combinatoricsGraphDef_306 D δ b a) ≤ B) :
    w (combinatoricsGraphDef_306 D δ a b) ≤ B ∧ w (combinatoricsGraphDef_306 D δ (-a) (-b)) ≤ B := by
  have hab := (CombinatoricsGraphNs764.combinatorics_graph_le_lem_1250 D w δ hap a 1 b ha one_ne_zero hb).2.2.2
  have hnb := (CombinatoricsGraphNs764.combinatorics_graph_le_lem_1250 D w δ hap a 1 (-b) ha one_ne_zero (neg_ne_zero.2 hb)).2.2.2
  obtain ⟨h1, h2, -, -⟩ :=
    CombinatoricsGraphNs764.combinatorics_graph_le_lem_1250 D w δ hap (-1) a (-b) (by norm_num) ha (neg_ne_zero.2 hb)
  obtain ⟨h3, h4, -, -⟩ :=
    CombinatoricsGraphNs764.combinatorics_graph_le_lem_1250 D w δ hap (-1) b a (by norm_num) hb ha
  rw [combinatorics_graph_eq_lem_3152, neg_one_mul] at h1
  rw [combinatorics_graph_eq_lem_3152] at h2
  rw [neg_one_mul] at h3
  refine ⟨by rw [hab, Valuation.map_neg]; exact hba, ?_⟩
  have hX : w (combinatoricsGraphDef_306 D δ (-b) a) ≤ B := by
    have e : combinatoricsGraphDef_306 D δ (-b) a =
        (combinatoricsGraphDef_306 D δ (-b) a - combinatoricsGraphDef_306 D δ (-1) a - combinatoricsGraphDef_306 D δ b a) + combinatoricsGraphDef_306 D δ (-1) a + combinatoricsGraphDef_306 D δ b a := by ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (h3.trans h_abs_le_hyp_136) (h4.trans h_abs_le_hyp_136)) hba
  rw [hnb] at h1
  have e' : combinatoricsGraphDef_306 D δ (-a) (-b) =
      (combinatoricsGraphDef_306 D δ (-a) (-b) - combinatoricsGraphDef_306 D δ (-1) (-b) - -combinatoricsGraphDef_306 D δ (-b) a) + combinatoricsGraphDef_306 D δ (-1) (-b) -
        combinatoricsGraphDef_306 D δ (-b) a := by ring
  rw [e']
  exact Valuation.map_sub_le _ (Valuation.map_add_le _ (h1.trans h_eq_hyp_9796) (h2.trans h_eq_hyp_9796)) hX

theorem combinatorics_graph_le_lem_2206 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : CombinatoricsGraphStruct30 w δ q) (g h : F)
    (hg : g ≠ 0) (hh' : h ≠ 0) (B : Γ) (hj : w (combinatoricsGraphDef_306 D δ g h) ≤ B) (h_step_hyp_46588 : w (artinGaloisDef_26 D g) ≤ B)
    (h_le_hyp_10100 : w (artinGaloisDef_26 D h) ≤ B) : w (sum_eq_lem_32 D δ q g h) ≤ B ^ 2 := by
  have hq : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ (hfr.bound x) zero_le
  unfold sum_eq_lem_32
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left' hj 2
  · rw [map_mul, map_pow]
    calc w (q g / g ^ 2) * w (artinGaloisDef_26 D h) ^ 2 ≤ 1 * B ^ 2 :=
          mul_le_mul' (hq g hg) (pow_le_pow_left' h_le_hyp_10100 2)
      _ = B ^ 2 := one_mul _
  · rw [map_mul, map_pow]
    calc w (q h / h ^ 2) * w (artinGaloisDef_26 D g) ^ 2 ≤ 1 * B ^ 2 :=
          mul_le_mul' (hq h hh') (pow_le_pow_left' h_step_hyp_46588 2)
      _ = B ^ 2 := one_mul _
  · rw [map_mul, pow_two]; exact mul_le_mul' h_step_hyp_46588 h_le_hyp_10100

theorem combinatorics_graph_eq_lem_5856 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    artinGaloisDef_26 D (a / b) = artinGaloisDef_26 D a - artinGaloisDef_26 D b := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c * b := ⟨a / b, (div_mul_cancel₀ a hb).symm⟩
  have hc : c ≠ 0 := left_ne_zero_of_mul ha
  rw [mul_div_cancel_right₀ c hb]
  unfold artinGaloisDef_26
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_le_lem_1420 : SchemesCurvesNs38 → Val fun D v w δ q => w (v 3) = norm_le_lem w v → ∀ B : Γ,
    (∀ i j, w (artinGaloisDef_26 D (v i / v j)) ≤ B) →
    w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 2 / v 3)) ≤ B → w (combinatoricsGraphDef_306 D δ (v 0 / v 3) (v 2 / v 3)) ≤ B →
    w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 3)) ≤ B →
    w (v 1 ^ 2 * complexAnalyticDef_2 D δ q (v ∘ Equiv.swap 0 2) -
      v 2 ^ 2 * complexAnalyticDef_2 D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) -
      v 1 * v 2 * artinGaloisDef_26 D (v 0 / v 3) * artinGaloisDef_1432 D v) ≤ w 2 * (norm_le_lem w v * B) ^ 2 := by
  intro hK K F _ _ _ _ _ D v core_arithmetic_eq_lem_15176 w δ q h2 hap hfr h3 B hom hj1 hj2 h_step_hyp_19028
  have coeff_ne_zero_of_val_lem : ∀ i, v i ≠ 0 := core_arithmetic_eq_lem_15176.ne
  set v' := (v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2 with hv'
  have e0 : v' 0 = v 1 := congrArg v (by decide)
  have e1 : v' 1 = v 2 := congrArg v (by decide)
  have e2 : v' 2 = v 0 := congrArg v (by decide)
  have matrix_linear_eq_lem_9940 : v' 3 = v 3 := congrArg v (by decide)
  have hs' : CoreArithmeticOneNs D v' := combinatorics_graph_prop_lem_428 D _ (combinatorics_graph_prop_lem_428 D v core_arithmetic_eq_lem_15176 _) _
  have hn' : norm_le_lem w v' = norm_le_lem w v := by rw [hv', combinatorics_graph_eq_lem_4110, combinatorics_graph_eq_lem_4110]
  have h_eq_hyp_9622 : w (v' 3) = norm_le_lem w v' := by rw [matrix_linear_eq_lem_9940, hn', h3]
  obtain ⟨-, hk⟩ := hK K F D v' hs' w δ q h2 hap hfr h_eq_hyp_9622
  have hH : complexAnalyticDef_2 D δ q (v' ∘ Equiv.swap 0 1) = complexAnalyticDef_2 D δ q (v ∘ Equiv.swap 0 2) := by
    unfold complexAnalyticDef_2
    simp [v', Equiv.swap_apply_def]
  have hg' : artinGaloisDef_1432 D v' = artinGaloisDef_26 D (v 1 / v 2) + artinGaloisDef_26 D (v 0 / v 3) := by
    unfold artinGaloisDef_1432
    rw [e0, e1, e2, matrix_linear_eq_lem_9940]
  have hg : artinGaloisDef_1432 D v = artinGaloisDef_26 D (v 1 / v 2) + artinGaloisDef_26 D (v 0 / v 3) + 2 * artinGaloisDef_26 D (v 2 / v 1) := by
    unfold artinGaloisDef_1432
    simp only [combinatorics_graph_eq_lem_5856 D _ _ (coeff_ne_zero_of_val_lem _) (coeff_ne_zero_of_val_lem _)]
    ring
  rw [e0, e1, e2, matrix_linear_eq_lem_9940, hH, hg'] at hk
  obtain ⟨h_step_hyp_35248, h_step_hyp_49346⟩ := combinatorics_graph_le_lem_686 D w δ hap (v 2 / v 3) (v 0 / v 3)
    (div_ne_zero (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)) (div_ne_zero (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 3)) B (hom 2 3) (hom 0 3) hj2
  have h_le_hyp_12766 : w (complexAnalyticDef_2 D δ q v') ≤ B ^ 2 := by
    unfold complexAnalyticDef_2
    rw [e1, e2, matrix_linear_eq_lem_9940, neg_div, neg_div]
    refine combinatorics_graph_le_lem_2206 D w δ q hfr _ _ (neg_ne_zero.2 (div_ne_zero (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)))
      (neg_ne_zero.2 (div_ne_zero (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 3))) B h_step_hyp_49346 ?_ ?_
    · rw [combinatorics_graph_eq_lem_3152]; exact hom 2 3
    · rw [combinatorics_graph_eq_lem_3152]; exact hom 0 3
  have h_eq_hyp_7176 : ∀ i, w (v i) ≤ norm_le_lem w v := fun i => combinatorics_graph_le_lem_174 w v i
  have h_eq_zero_hyp_76 : size D w δ (v 2 / v 3) (v 0 / v 3) ≤ B :=
    max_le h_step_hyp_35248 (max_le (hom 2 3) (hom 0 3))
  have h_step_hyp_51544 : size D w δ (v 1 / v 3) (v 0 / v 3) ≤ B :=
    max_le h_step_hyp_19028 (max_le (hom 1 3) (hom 0 3))
  have hM : max (max (w (v 2) * size D w δ (v 2 / v 3) (v 0 / v 3))
      (w (v 1) * size D w δ (v 1 / v 3) (v 0 / v 3))) (w (v 3 * artinGaloisDef_26 D (v 0 / v 3))) ≤
      norm_le_lem w v * B := by
    refine max_le (max_le (mul_le_mul' (h_eq_hyp_7176 2) h_eq_zero_hyp_76) (mul_le_mul' (h_eq_hyp_7176 1) h_step_hyp_51544)) ?_
    rw [map_mul]
    exact mul_le_mul' (h_eq_hyp_7176 3) (hom 0 3)
  have hK' : w (v 2 ^ 2 * complexAnalyticDef_2 D δ q v' + v 1 ^ 2 * complexAnalyticDef_2 D δ q (v ∘ Equiv.swap 0 2) -
      v 1 * v 2 * artinGaloisDef_26 D (v 0 / v 3) * (artinGaloisDef_26 D (v 1 / v 2) + artinGaloisDef_26 D (v 0 / v 3))) ≤
      w 2 * (norm_le_lem w v * B) ^ 2 :=
    hk.trans (mul_le_mul_right (pow_le_pow_left' hM 2) _)
  have hX : w (2 * v 2 ^ 2 * complexAnalyticDef_2 D δ q v') ≤ w 2 * (norm_le_lem w v * B) ^ 2 := by
    simp only [map_mul, map_pow, mul_pow, mul_assoc]
    exact mul_le_mul_right (mul_le_mul' (pow_le_pow_left' (h_eq_hyp_7176 2) 2) h_le_hyp_12766) _
  have hY : w (2 * v 1 * v 2 * artinGaloisDef_26 D (v 0 / v 3) * artinGaloisDef_26 D (v 2 / v 1)) ≤
      w 2 * (norm_le_lem w v * B) ^ 2 := by
    have e : 2 * v 1 * v 2 * artinGaloisDef_26 D (v 0 / v 3) * artinGaloisDef_26 D (v 2 / v 1) =
        2 * ((v 1 * artinGaloisDef_26 D (v 0 / v 3)) * (v 2 * artinGaloisDef_26 D (v 2 / v 1))) := by ring
    rw [e, map_mul, map_mul, pow_two]
    refine mul_le_mul_right (mul_le_mul' ?_ ?_) _
    · rw [map_mul]; exact mul_le_mul' (h_eq_hyp_7176 1) (hom 0 3)
    · rw [map_mul]; exact mul_le_mul' (h_eq_hyp_7176 2) (hom 2 1)
  have hT : v 1 ^ 2 * complexAnalyticDef_2 D δ q (v ∘ Equiv.swap 0 2) - v 2 ^ 2 * complexAnalyticDef_2 D δ q v' -
      v 1 * v 2 * artinGaloisDef_26 D (v 0 / v 3) * artinGaloisDef_1432 D v =
      (v 2 ^ 2 * complexAnalyticDef_2 D δ q v' + v 1 ^ 2 * complexAnalyticDef_2 D δ q (v ∘ Equiv.swap 0 2) -
        v 1 * v 2 * artinGaloisDef_26 D (v 0 / v 3) * (artinGaloisDef_26 D (v 1 / v 2) + artinGaloisDef_26 D (v 0 / v 3))) -
      2 * v 2 ^ 2 * complexAnalyticDef_2 D δ q v' - 2 * v 1 * v 2 * artinGaloisDef_26 D (v 0 / v 3) * artinGaloisDef_26 D (v 2 / v 1) := by
    rw [hg]; ring
  rw [hT]
  exact Valuation.map_sub_le _ (Valuation.map_sub_le _ hK' hX) hY

theorem combinatorics_graph_eq_lem_1508 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g k : F) : combinatoricsGraphDef_306 D δ k g = -combinatoricsGraphDef_306 D δ g k := by
  unfold combinatoricsGraphDef_306 symbol
  rw [mul_comm k g]
  ring

theorem combinatorics_graph_eq_zero_lem_20 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : combinatoricsGraphDef_306 D δ g g = 0 := by
  unfold combinatoricsGraphDef_306 symbol
  simp

theorem combinatorics_graph_le_lem_720 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g k : F) (B : Γ)
    (h : w (combinatoricsGraphDef_306 D δ g k) ≤ B) : w (combinatoricsGraphDef_306 D δ k g) ≤ B := by
  rw [combinatorics_graph_eq_lem_1508, Valuation.map_neg]
  exact h

theorem combinatorics_graph_le_lem_814 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (g g' k : F)
    (hg : g ≠ 0) (hg' : g' ≠ 0) (hk : k ≠ 0) (B : Γ) (h1 : w (combinatoricsGraphDef_306 D δ g k) ≤ B)
    (h2 : w (combinatoricsGraphDef_306 D δ g' k) ≤ B) (hk' : w (artinGaloisDef_26 D k) ≤ B) : w (combinatoricsGraphDef_306 D δ (g * g') k) ≤ B := by
  have hA := (combinatorics_graph_le_lem_1250 D w δ hap g g' k hg hg' hk).1
  have e : combinatoricsGraphDef_306 D δ (g * g') k =
      (combinatoricsGraphDef_306 D δ (g * g') k - combinatoricsGraphDef_306 D δ g k - combinatoricsGraphDef_306 D δ g' k) + combinatoricsGraphDef_306 D δ g k + combinatoricsGraphDef_306 D δ g' k := by ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le (hA.trans hk') h1)) h2)

theorem combinatorics_graph_le_lem_608 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (g k : F)
    (hg : g ≠ 0) (hk : k ≠ 0) (B : Γ) (h1 : w (combinatoricsGraphDef_306 D δ g k) ≤ B) (hk' : w (artinGaloisDef_26 D k) ≤ B) :
    w (combinatoricsGraphDef_306 D δ g⁻¹ k) ≤ B := by
  obtain ⟨hA, -, h_eq_hyp_4966, -⟩ := combinatorics_graph_le_lem_1250 D w δ hap g g⁻¹ k hg (inv_ne_zero hg) hk
  rw [mul_inv_cancel₀ hg] at hA
  have e : combinatoricsGraphDef_306 D δ g⁻¹ k =
      combinatoricsGraphDef_306 D δ 1 k - combinatoricsGraphDef_306 D δ g k - (combinatoricsGraphDef_306 D δ 1 k - combinatoricsGraphDef_306 D δ g k - combinatoricsGraphDef_306 D δ g⁻¹ k) := by ring
  rw [e]
  exact le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
    (max_le (h_eq_hyp_4966.trans hk') h1)) (hA.trans hk'))

theorem combinatorics_graph_le_lem_1330 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (g k : F)
    (hg : g ≠ 0) (hk : k ≠ 0) (B : Γ) (h1 : w (combinatoricsGraphDef_306 D δ g k) ≤ B) (hk' : w (artinGaloisDef_26 D k) ≤ B) :
    w (combinatoricsGraphDef_306 D δ (-g) k) ≤ B := by
  have h := (combinatorics_graph_le_lem_1250 D w δ hap (-1) g k (neg_ne_zero.2 one_ne_zero) hg hk).2.1
  rw [neg_eq_neg_one_mul g]
  exact combinatorics_graph_le_lem_814 D w δ hap (-1) g k (neg_ne_zero.2 one_ne_zero) hg hk B (h.trans hk')
    h1 hk'

theorem combinatorics_graph_eq_lem_4732 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : artinGaloisDef_26 D (-g) = artinGaloisDef_26 D g := by
  unfold artinGaloisDef_26
  rw [Derivation.map_neg, neg_div_neg_eq]

theorem combinatorics_graph_le_lem_1270 {F : Type} [Field F] (w : Valuation F Γ) (δ q : F → F)
    (hq : CombinatoricsGraphStruct30 w δ q) (g : F) (hg : g ≠ 0) : w (q g / g ^ 2) ≤ 1 := by
  have h0 : w g ^ 2 ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff w).2 hg)
  rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 h0)]
  exact hq.bound g

theorem combinatorics_graph_le_lem_1910 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : CombinatoricsGraphStruct30 w δ q) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (B : Γ) (hj : w (combinatoricsGraphDef_306 D δ g h) ≤ B) (h_step_hyp_46588 : w (artinGaloisDef_26 D g) ≤ B)
    (h_le_hyp_10100 : w (artinGaloisDef_26 D h) ≤ B) : w (sum_eq_lem_32 D δ q g h) ≤ B ^ 2 := by
  unfold sum_eq_lem_32
  have t1 : w (combinatoricsGraphDef_306 D δ g h ^ 2) ≤ B ^ 2 := by rw [map_pow]; exact pow_le_pow_left' hj 2
  have t2 : w (q g / g ^ 2 * artinGaloisDef_26 D h ^ 2) ≤ B ^ 2 := by
    rw [map_mul, map_pow]
    exact (mul_le_mul' (combinatorics_graph_le_lem_1270 w δ q hq g hg) (pow_le_pow_left' h_le_hyp_10100 2)).trans_eq
      (one_mul _)
  have matrix_linear_le_lem_2088 : w (q h / h ^ 2 * artinGaloisDef_26 D g ^ 2) ≤ B ^ 2 := by
    rw [map_mul, map_pow]
    exact (mul_le_mul' (combinatorics_graph_le_lem_1270 w δ q hq h hh) (pow_le_pow_left' h_step_hyp_46588 2)).trans_eq
      (one_mul _)
  have matrix_linear_lt_lem_352 : w (artinGaloisDef_26 D g * artinGaloisDef_26 D h) ≤ B ^ 2 := by
    rw [map_mul, sq]; exact mul_le_mul' h_step_hyp_46588 h_le_hyp_10100
  exact le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le (le_trans (Valuation.map_add _ _ _) (max_le t1 t2)) matrix_linear_le_lem_2088)) matrix_linear_lt_lem_352)

theorem combinatorics_graph_prop_lem_70 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0)
    (B : Γ) (hom : ∀ i j, w (artinGaloisDef_26 D (u i / u j)) ≤ B) (hj1 : w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)) ≤ B)
    (hj2 : w (combinatoricsGraphDef_306 D δ (u 0 / u 3) (u 2 / u 3)) ≤ B) (h_step_hyp_19028 : w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3)) ≤ B)
    (a b c : Fin 4) : w (combinatoricsGraphDef_306 D δ (u a / u c) (u b / u c)) ≤ B ∧
      ∀ q : F → F, CombinatoricsGraphStruct30 w δ q → w (sum_eq_lem_32 D δ q (-u a / u c) (-u b / u c)) ≤ B ^ 2 := by
  have h3 : u 3 ≠ 0 := coeff_ne_zero_of_val_lem 3
  have h_mem_hyp_3608 : ∀ i, u i / u 3 ≠ 0 := fun i => div_ne_zero (coeff_ne_zero_of_val_lem i) h3
  have hX : ∀ i j, w (combinatoricsGraphDef_306 D δ (u i / u 3) (u j / u 3)) ≤ B := by
    have h_step_hyp_36580 : u 3 / u 3 = 1 := div_self h3
    have matrix_linear_le_lem_796 : ∀ j, w (combinatoricsGraphDef_306 D δ 1 (u j / u 3)) ≤ B := fun j =>
      ((combinatorics_graph_le_lem_1250 D w δ hap 1 1 (u j / u 3) one_ne_zero one_ne_zero
        (h_mem_hyp_3608 j)).2.2.1).trans (hom j 3)
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | (rw [combinatorics_graph_eq_zero_lem_20, Valuation.map_zero]; exact zero_le)
      | exact hj1 | exact hj2 | exact h_step_hyp_19028
      | exact combinatorics_graph_le_lem_720 D w δ _ _ B hj1
      | exact combinatorics_graph_le_lem_720 D w δ _ _ B hj2
      | exact combinatorics_graph_le_lem_720 D w δ _ _ B h_step_hyp_19028
      | (simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at *
         first
         | (rw [h_step_hyp_36580]; exact matrix_linear_le_lem_796 _)
         | (rw [h_step_hyp_36580]; exact combinatorics_graph_le_lem_720 D w δ _ _ B (matrix_linear_le_lem_796 _)))
  have hr : ∀ a c, u a / u c = u a / u 3 * (u c / u 3)⁻¹ := fun a c => by
    have := coeff_ne_zero_of_val_lem a; have := coeff_ne_zero_of_val_lem c; field_simp
  have hL : ∀ k : F, k ≠ 0 → w (artinGaloisDef_26 D k) ≤ B → (∀ i, w (combinatoricsGraphDef_306 D δ (u i / u 3) k) ≤ B) →
      ∀ a c, w (combinatoricsGraphDef_306 D δ (u a / u c) k) ≤ B := by
    intro k hk h_step_hyp_7150 hik a c
    rw [hr a c]
    exact combinatorics_graph_le_lem_814 D w δ hap _ _ k (h_mem_hyp_3608 a) (inv_ne_zero (h_mem_hyp_3608 c)) hk B (hik a)
      (combinatorics_graph_le_lem_608 D w δ hap _ k (h_mem_hyp_3608 c) hk B (hik c) h_step_hyp_7150) h_step_hyp_7150
  have matrix_eq_zero_lem_168 : ∀ a b c, w (combinatoricsGraphDef_306 D δ (u a / u c) (u b / u c)) ≤ B := by
    intro a b c
    refine hL _ (div_ne_zero (coeff_ne_zero_of_val_lem b) (coeff_ne_zero_of_val_lem c)) (hom b c) (fun i => ?_) a c
    exact combinatorics_graph_le_lem_720 D w δ _ _ B
      (hL _ (h_mem_hyp_3608 i) (hom i 3) (fun j => hX j i) b c)
  refine ⟨matrix_eq_zero_lem_168 a b c, fun q hq => ?_⟩
  have hx : u a / u c ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem a) (coeff_ne_zero_of_val_lem c)
  have hy : u b / u c ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem b) (coeff_ne_zero_of_val_lem c)
  rw [neg_div, neg_div]
  refine combinatorics_graph_le_lem_1910 D w δ q hq _ _ (neg_ne_zero.2 hx) (neg_ne_zero.2 hy) B ?_
    (by rw [combinatorics_graph_eq_lem_4732]; exact hom a c) (by rw [combinatorics_graph_eq_lem_4732]; exact hom b c)
  have hxy : w (combinatoricsGraphDef_306 D δ (-(u a / u c)) (u b / u c)) ≤ B :=
    combinatorics_graph_le_lem_1330 D w δ hap _ _ hx hy B (matrix_eq_zero_lem_168 a b c) (hom b c)
  have hyx : w (combinatoricsGraphDef_306 D δ (-(u b / u c)) (-(u a / u c))) ≤ B :=
    combinatorics_graph_le_lem_1330 D w δ hap _ _ hy (neg_ne_zero.2 hx) B (combinatorics_graph_le_lem_720 D w δ _ _ B hxy)
      (by rw [combinatorics_graph_eq_lem_4732]; exact hom a c)
  exact combinatorics_graph_le_lem_720 D w δ _ _ B hyx

theorem combinatorics_graph_le_lem_1830 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h2 : w (u 2) = norm_le_lem w u) (h3 : w (u 3) = norm_le_lem w u) (i j : Fin 4) (hij : i ≠ j) :
    w (u 0) * w (u 1) ≤ w (u i) * w (u j) := by
  have ha := combinatorics_graph_le_lem_174 w u 0
  have hb := combinatorics_graph_le_lem_174 w u 1
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | (try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, h2, h3]
       first
        | exact le_rfl
        | exact (mul_comm _ _).le
        | exact mul_le_mul_right hb _
        | exact (mul_le_mul_right hb _).trans (mul_comm _ _).le
        | exact mul_le_mul_left ha _
        | exact (mul_le_mul_left ha _).trans (mul_comm _ _).le
        | exact mul_le_mul' ha hb)

theorem combinatorics_graph_le_lem_952 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (h2 : w (u 2) = norm_le_lem w u)
    (h3 : w (u 3) = norm_le_lem w u) :
    combinatoricsGraphDef_418 D w δ u ^ 7 * (w (u 0) * w (u 1)) ≤
      max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) * norm_le_lem w u ^ 2 := by
  set M := max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) with hM
  set N := norm_le_lem w u with hN
  have val_fld_4070 : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 2)
  have h_lt_hyp_628 : 0 < N := zero_lt_iff.mpr val_fld_4070
  have mvpoly_poly_tot_deg_le_lem_206 : w (∏ i, u i) = w (u 0) * w (u 1) * N ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  have hom : ∀ c : Fin 4 × Fin 4,
      w (artinGaloisDef_26 D (u c.1 / u c.2)) ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 := by
    intro ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      have : artinGaloisDef_26 D (u i / u i) = 0 := by
        rw [div_self (coeff_ne_zero_of_val_lem i)]; unfold Arithmetic2.LevelSeven.artinGaloisDef_26; simp
      rw [this, map_zero, zero_pow (by norm_num), zero_mul]
      exact zero_le
    · have hpp : pp D w u i j ≤ M :=
        le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
          (Finset.mem_univ (i, j))) (le_max_left _ _)
      unfold Arithmetic2.LevelSeven.pp at hpp
      rw [div_le_iff₀ (pow_pos h_lt_hyp_628 2), map_mul, map_mul, map_pow] at hpp
      calc w (artinGaloisDef_26 D (u i / u j)) ^ 7 * (w (u 0) * w (u 1))
          ≤ w (artinGaloisDef_26 D (u i / u j)) ^ 7 * (w (u i) * w (u j)) :=
            mul_le_mul_right (combinatorics_graph_le_lem_1830 w u h2 h3 i j hij) _
        _ = w (u i) * w (u j) * w (artinGaloisDef_26 D (u i / u j)) ^ 7 := mul_comm _ _
        _ ≤ M * N ^ 2 := hpp
  have hjk : ∀ k : Fin 4, w (combinatoricsGraphDef_306 D δ ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3)) ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 := by
    intro k
    have hj : det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k) ≤ M :=
      le_trans (Finset.le_sup (f := fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k))
        (le_max_right _ _)
    unfold Arithmetic2.LevelSeven.det_deriv_eq_lem_6 at hj
    have hpc : ∏ i, (u ∘ Equiv.swap 0 k) i = ∏ i, u i := Equiv.prod_comp (Equiv.swap 0 k) u
    rw [combinatorics_graph_eq_lem_4110, ← hN, hpc, div_le_iff₀ (pow_pos h_lt_hyp_628 4), map_mul, map_pow, mvpoly_poly_tot_deg_le_lem_206] at hj
    rw [← mul_le_mul_iff_left₀ (pow_pos h_lt_hyp_628 2)]
    convert hj using 1
    · ac_rfl
    · rw [mul_assoc, ← pow_add]
  have core_arithmetic_exists_lem_758 := hjk 0
  have schemes_curves_mem_lem_272 := hjk 1
  have core_arithmetic_eq_lem_1694 := hjk 2
  simp only [Equiv.swap_self, Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.swap_apply_def]
    at core_arithmetic_exists_lem_758 schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694
  simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true] at core_arithmetic_exists_lem_758 schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694
  unfold combinatoricsGraphDef_418
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => w (artinGaloisDef_26 D (u c.1 / u c.2)))
  rw [hc]
  have key : ∀ x y : Γ, x ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 →
      y ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 → max x y ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 := by
    intro x y hx hy
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  exact key _ _ (hom c) (key _ _ core_arithmetic_exists_lem_758 (key _ _ schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694))

theorem combinatorics_graph_le_lem_816 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (h2 : w (u 2) = norm_le_lem w u)
    (h3 : w (u 3) = norm_le_lem w u) (X : F)
    (hX : w X ≤ w 2 * (w (u 0) * combinatoricsGraphDef_418 D w δ u ^ 2 / norm_le_lem w u ^ 2)) :
    nu_2 w u X ≤ w 2 ^ 49 *
      max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  set M := max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) with hM
  have hB := combinatorics_graph_le_lem_952 D w δ u coeff_ne_zero_of_val_lem h2 h3
  rw [← hM] at hB
  set N := norm_le_lem w u with hN
  set IsPolynomialRingsNeZeroPred10 := combinatoricsGraphDef_418 D w δ u with h_step_hyp_31994
  have val_fld_4070 : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 2)
  have h_lt_hyp_628 : 0 < N := zero_lt_iff.mpr val_fld_4070
  have ha0 : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 0)
  have hap : 0 < w (u 0) := zero_lt_iff.mpr ha0
  have mvpoly_poly_tot_deg_le_lem_206 : w (∏ i, u i) = w (u 0) * w (u 1) * N ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  have key : w (∏ i, u i) ^ 2 * w X ^ 7 / w (u 0) ≤ w 2 ^ 7 * M ^ 2 := by
    rw [div_le_iff₀ hap, mvpoly_poly_tot_deg_le_lem_206]
    calc (w (u 0) * w (u 1) * N ^ 2) ^ 2 * w X ^ 7
        ≤ (w (u 0) * w (u 1) * N ^ 2) ^ 2 * (w 2 * (w (u 0) * IsPolynomialRingsNeZeroPred10 ^ 2 / N ^ 2)) ^ 7 :=
          mul_le_mul_right (pow_le_pow_left' hX 7) _
      _ = w 2 ^ 7 * w (u 0) * (IsPolynomialRingsNeZeroPred10 ^ 7 * (w (u 0) * w (u 1))) ^ 2 * (w (u 0) ^ 6 / N ^ 10) := by
          field_simp
      _ ≤ w 2 ^ 7 * w (u 0) * (M * N ^ 2) ^ 2 * (w (u 0) ^ 6 / N ^ 10) :=
          mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' hB 2) _) _
      _ = w 2 ^ 7 * M ^ 2 * w (u 0) * (w (u 0) ^ 6 / N ^ 6) := by field_simp
      _ ≤ w 2 ^ 7 * M ^ 2 * w (u 0) * 1 :=
          mul_le_mul_right ((div_le_one₀ (pow_pos h_lt_hyp_628 6)).mpr (pow_le_pow_left' (combinatorics_graph_le_lem_174 w u 0) 6)) _
      _ = w 2 ^ 7 * M ^ 2 * w (u 0) := mul_one _
  unfold nu_2
  simp only [map_div₀, map_mul, map_pow]
  calc _ ≤ (w 2 ^ 7 * M ^ 2) ^ 7 := pow_le_pow_left' key 7
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem combinatorics_graph_le_lem_1020 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (i j : Fin 4) :
    w (u i) * w (u j) * w (artinGaloisDef_26 D (u i / u j)) ^ 7 ≤
      max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) * norm_le_lem w u ^ 2 := by
  have hN : 0 < norm_le_lem w u :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 0))) (combinatorics_graph_le_lem_174 w u 0)
  have hpp : pp D w u i j ≤
      max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) :=
    le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))) (le_max_left _ _)
  unfold Arithmetic2.LevelSeven.pp at hpp
  rwa [div_le_iff₀ (pow_pos hN 2), map_mul, map_mul, map_pow] at hpp

theorem combinatorics_graph_le_lem_196 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (h2 : w (u 2) = norm_le_lem w u)
    (h3 : w (u 3) = norm_le_lem w u) (a b : Fin 4) (ha : a = 1 ∨ w (u a) = norm_le_lem w u)
    (hb : w (u b) = norm_le_lem w u) (X : F)
    (hX : w X ≤ w 2 * (w (artinGaloisDef_26 D (u 0 / u a)) * w (artinGaloisDef_26 D (u a / u b)) / norm_le_lem w u)) :
    nu_2 w u X ≤ w 2 ^ 49 *
      max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have h_mem_hyp_1628 : w (u 1) ≤ w (u a) := by
    rcases ha with rfl | ha
    · exact le_rfl
    · rw [ha]; exact combinatorics_graph_le_lem_174 w u 1
  have h1 := combinatorics_graph_le_lem_1020 D w δ u coeff_ne_zero_of_val_lem 0 a
  have h2' := combinatorics_graph_le_lem_1020 D w δ u coeff_ne_zero_of_val_lem a b
  rw [hb] at h2'
  set M := max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) with hM
  set N := norm_le_lem w u with hN
  have val_fld_4070 : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 2)
  have h_lt_hyp_628 : 0 < N := zero_lt_iff.mpr val_fld_4070
  have h_diff_hyp : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 0)
  have h_step_hyp_16092 : 0 < w (u 0) := zero_lt_iff.mpr h_diff_hyp
  have h_ne_zero_hyp_1368 : w (u a) ≠ 0 := (Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem a)
  have h_eq_hyp_6110 : 0 < w (u a) := zero_lt_iff.mpr h_ne_zero_hyp_1368
  have mvpoly_poly_tot_deg_le_lem_206 : w (∏ i, u i) = w (u 0) * w (u 1) * N ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  set IsMvpolyPolyIdealExistsPred44 := w (artinGaloisDef_26 D (u 0 / u a)) with h_step_hyp_37896
  set ConvexMeasureNs388 := w (artinGaloisDef_26 D (u a / u b)) with h_step_hyp_5546
  set Z := w (u 0) with IsConvexMeasureExistsPred82
  set Y := w (u 1) with hY
  set A := w (u a) with hA
  have key : w (∏ i, u i) ^ 2 * w X ^ 7 / Z ≤ w 2 ^ 7 * M ^ 2 := by
    rw [div_le_iff₀ h_step_hyp_16092, mvpoly_poly_tot_deg_le_lem_206]
    calc (Z * Y * N ^ 2) ^ 2 * w X ^ 7
        ≤ (Z * Y * N ^ 2) ^ 2 * (w 2 * (IsMvpolyPolyIdealExistsPred44 * ConvexMeasureNs388 / N)) ^ 7 :=
          mul_le_mul_right (pow_le_pow_left' hX 7) _
      _ = w 2 ^ 7 * Z * ((Z * A * IsMvpolyPolyIdealExistsPred44 ^ 7) * (A * N * ConvexMeasureNs388 ^ 7)) * (Y ^ 2 / (A ^ 2 * N ^ 4)) := by
          field_simp
      _ ≤ w 2 ^ 7 * Z * ((M * N ^ 2) * (M * N ^ 2)) * (Y ^ 2 / (A ^ 2 * N ^ 4)) :=
          mul_le_mul_left (mul_le_mul_right (mul_le_mul' h1 h2') _) _
      _ = w 2 ^ 7 * M ^ 2 * Z * (Y ^ 2 / A ^ 2) := by field_simp
      _ ≤ w 2 ^ 7 * M ^ 2 * Z * 1 :=
          mul_le_mul_right ((div_le_one₀ (pow_pos h_eq_hyp_6110 2)).mpr (pow_le_pow_left' h_mem_hyp_1628 2)) _
      _ = w 2 ^ 7 * M ^ 2 * Z := mul_one _
  unfold nu_2
  simp only [map_div₀, map_mul, map_pow]
  calc _ ≤ (w 2 ^ 7 * M ^ 2) ^ 7 := pow_le_pow_left' key 7
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]

end CombinatoricsGraphNs764

theorem combinatorics_graph_le_lem_1302 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F)
    (h : w X ≤ w Y) : nu_2 w u X ≤ nu_2 w u Y := by
  unfold nu_2
  apply pow_le_pow_left'
  simp only [map_mul, map_pow, div_eq_mul_inv]
  exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _

theorem combinatorics_graph_le_lem_908 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) :
    nu_2 w u (X - Y) ≤ max (nu_2 w u X) (nu_2 w u Y) := by
  rcases le_total (w X) (w Y) with h | h
  · refine le_max_of_le_right (combinatorics_graph_le_lem_1302 w u _ _ ((w.map_sub X Y).trans ?_))
    exact max_le h le_rfl
  · refine le_max_of_le_left (combinatorics_graph_le_lem_1302 w u _ _ ((w.map_sub X Y).trans ?_))
    exact max_le le_rfl h

theorem combinatorics_graph_le_lem_1214 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) :
    w (artinGaloisDef_26 D (u i / u j)) ≤ combinatoricsGraphDef_418 D w δ u :=
  le_max_of_le_left (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (artinGaloisDef_26 D (u c.1 / u c.2)))
    (Finset.mem_univ (i, j)))

theorem combinatorics_graph_prop_lem_8 (hA : WittSubspaceNs1056) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hfr : CombinatoricsGraphStruct30 w δ q)
    (hu2 : w (u 2) = norm_le_lem w u) (hu3 : w (u 3) = norm_le_lem w u) (τ : Equiv.Perm (Fin 4)) (hτ : τ 0 = 0)
    (core_arithmetic_eq_lem_1284 : τ 1 = 1 ∨ w (u (τ 1)) = norm_le_lem w u) (polynomial_rings_eq_lem_2624 : w (u (τ 2)) = norm_le_lem w u)
    (polynomial_rings_le_lem_24 : w (u (τ 3)) = norm_le_lem w u) :
    nu_2 w u (combinatoricsGraphDef_332 D δ q (u ∘ τ) - combinatoricsGraphDef_332 D δ q ((u ∘ τ) ∘ Equiv.swap 2 3)) ≤
      w 2 ^ 49 * max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D (u ∘ τ) := combinatorics_graph_prop_lem_428 D u hu τ
  have h_eq_hyp_8556 : norm_le_lem w (u ∘ τ) = norm_le_lem w u := combinatorics_graph_eq_lem_4110 w u τ
  have hom : ∀ i j, w (artinGaloisDef_26 D ((u ∘ τ) i / (u ∘ τ) j)) ≤ combinatoricsGraphDef_418 D w δ u :=
    fun i j => combinatorics_graph_le_lem_1214 D w δ u (τ i) (τ j)
  have matrix_eq_zero_lem_168 := CombinatoricsGraphNs764.combinatorics_graph_prop_lem_70 D w δ hap u hu.ne (combinatoricsGraphDef_418 D w δ u)
    (combinatorics_graph_le_lem_1214 D w δ u) (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have hj1 : w (combinatoricsGraphDef_306 D δ ((u ∘ τ) 1 / (u ∘ τ) 3) ((u ∘ τ) 2 / (u ∘ τ) 3)) ≤ combinatoricsGraphDef_418 D w δ u :=
    (matrix_eq_zero_lem_168 (τ 1) (τ 2) (τ 3)).1
  have hj2 : w (combinatoricsGraphDef_306 D δ ((u ∘ τ) 0 / (u ∘ τ) 3) ((u ∘ τ) 2 / (u ∘ τ) 3)) ≤ combinatoricsGraphDef_418 D w δ u :=
    (matrix_eq_zero_lem_168 (τ 0) (τ 2) (τ 3)).1
  have h_step_hyp_19028 : w (combinatoricsGraphDef_306 D δ ((u ∘ τ) 1 / (u ∘ τ) 3) ((u ∘ τ) 0 / (u ∘ τ) 3)) ≤ combinatoricsGraphDef_418 D w δ u :=
    (matrix_eq_zero_lem_168 (τ 1) (τ 0) (τ 3)).1
  have h_log_le_hyp_782 : w ((u ∘ τ) 3) = norm_le_lem w (u ∘ τ) := by rw [h_eq_hyp_8556]; exact polynomial_rings_le_lem_24
  have hC := CombinatoricsGraphNs764.combinatorics_graph_le_lem_1786 hA.2.1 K F D (u ∘ τ) core_arithmetic_eq_lem_15176 w δ q h2 hap hfr _ hom hj1 hj2 h_step_hyp_19028
  obtain ⟨h_step_hyp_600, h_step_hyp_43176⟩ := CombinatoricsGraphNs764.combinatorics_graph_le_lem_1574 hA.2.2.1 K F D (u ∘ τ) core_arithmetic_eq_lem_15176 w δ q h2 hap hfr h_log_le_hyp_782
    _ hom hj1 hj2 h_step_hyp_19028
  have h_step_hyp_49376 : w (complexAnalyticDef_2 D δ q ((u ∘ τ) ∘ Equiv.swap 0 2)) ≤ combinatoricsGraphDef_418 D w δ u ^ 2 :=
    (matrix_eq_zero_lem_168 (τ 1) (τ 0) (τ 3)).2 q hfr
  have hKx := CombinatoricsGraphNs764.combinatorics_graph_prop_of_sum_lem_58 D w (u ∘ τ) _ _ _ _ _ core_arithmetic_eq_lem_15176.eq core_arithmetic_eq_lem_15176.ne h_log_le_hyp_782 hom h_step_hyp_49376 hC h_step_hyp_600 h_step_hyp_43176
  rw [CombinatoricsGraphNs764.combinatorics_graph_eq_of_sum_lem_16 D δ q (u ∘ τ) core_arithmetic_eq_lem_15176.eq core_arithmetic_eq_lem_15176.ne]
  have core_arithmetic_le_lem_1142 : norm_le_lem w u ≠ 0 := by rw [← hu2]; exact (Valuation.ne_zero_iff w).2 (hu.ne 2)
  refine (combinatorics_graph_le_lem_908 w u _ _).trans (max_le ?_ ?_)
  · apply CombinatoricsGraphNs764.combinatorics_graph_le_lem_816 D w δ u hu.ne hu2 hu3
    show w (u (τ 0) / u (τ 2) ^ 2 * _) ≤ _
    rw [hτ, map_mul, map_div₀, map_pow, polynomial_rings_eq_lem_2624]
    calc w (u 0) / norm_le_lem w u ^ 2 * w _ ≤ w (u 0) / norm_le_lem w u ^ 2 * (w 2 * combinatoricsGraphDef_418 D w δ u ^ 2) :=
          mul_le_mul_right hKx _
      _ = _ := by simp only [div_eq_mul_inv]; ac_rfl
  · apply CombinatoricsGraphNs764.combinatorics_graph_le_lem_196 D w δ u hu.ne hu2 hu3 (τ 1) (τ 2) core_arithmetic_eq_lem_1284 polynomial_rings_eq_lem_2624
    show w (2 * artinGaloisDef_26 D (u (τ 0) / u (τ 1)) * artinGaloisDef_26 D (u (τ 1) / u (τ 2)) / u (τ 3)) ≤ _
    rw [hτ, map_div₀, map_mul, map_mul, polynomial_rings_le_lem_24, mul_assoc, mul_div_assoc]

theorem combinatorics_graph_prop_lem_490 (hA : WittSubspaceNs1056) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hfr : CombinatoricsGraphStruct30 w δ q)
    (hu2 : w (u 2) = norm_le_lem w u) (hu3 : w (u 3) = norm_le_lem w u) (τ : Equiv.Perm (Fin 4)) (hτ : τ 0 = 0)
    (core_arithmetic_eq_lem_1284 : w (u (τ 1)) = norm_le_lem w u) (polynomial_rings_eq_lem_2624 : w (u (τ 2)) = norm_le_lem w u) (polynomial_rings_le_lem_24 : w (u (τ 3)) = norm_le_lem w u) :
    nu_2 w u (combinatoricsGraphDef_332 D δ q (u ∘ τ) - combinatoricsGraphDef_332 D δ q ((u ∘ τ) ∘ Equiv.swap 1 2)) ≤
      w 2 ^ 49 * max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D (u ∘ τ) := combinatorics_graph_prop_lem_428 D u hu τ
  have h_eq_hyp_8556 : norm_le_lem w (u ∘ τ) = norm_le_lem w u := combinatorics_graph_eq_lem_4110 w u τ
  have hom : ∀ i j, w (artinGaloisDef_26 D ((u ∘ τ) i / (u ∘ τ) j)) ≤ combinatoricsGraphDef_418 D w δ u :=
    fun i j => combinatorics_graph_le_lem_1214 D w δ u (τ i) (τ j)
  have matrix_eq_zero_lem_168 := CombinatoricsGraphNs764.combinatorics_graph_prop_lem_70 D w δ hap u hu.ne (combinatoricsGraphDef_418 D w δ u)
    (combinatorics_graph_le_lem_1214 D w δ u) (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have h_log_le_hyp_782 : w ((u ∘ τ) 3) = norm_le_lem w (u ∘ τ) := by rw [h_eq_hyp_8556]; exact polynomial_rings_le_lem_24
  have hR := CombinatoricsGraphNs764.combinatorics_graph_le_lem_1420 hA.2.2.1 K F D (u ∘ τ) core_arithmetic_eq_lem_15176 w δ q h2 hap hfr h_log_le_hyp_782 _ hom
    (matrix_eq_zero_lem_168 (τ 1) (τ 2) (τ 3)).1 (matrix_eq_zero_lem_168 (τ 0) (τ 2) (τ 3)).1 (matrix_eq_zero_lem_168 (τ 1) (τ 0) (τ 3)).1
  rw [h_eq_hyp_8556] at hR
  rw [CombinatoricsGraphNs764.combinatorics_graph_eq_of_sum_lem_8 D δ q (u ∘ τ) core_arithmetic_eq_lem_15176.eq core_arithmetic_eq_lem_15176.ne]
  have core_arithmetic_le_lem_1142 : norm_le_lem w u ≠ 0 := by rw [← hu2]; exact (Valuation.ne_zero_iff w).2 (hu.ne 2)
  refine (combinatorics_graph_le_lem_908 w u _ _).trans (max_le ?_ ?_)
  · apply CombinatoricsGraphNs764.combinatorics_graph_le_lem_816 D w δ u hu.ne hu2 hu3
    show w (u (τ 0) / (u (τ 1) ^ 2 * u (τ 2) ^ 2) * _) ≤ _
    rw [hτ, map_mul, map_div₀, map_mul, map_pow, map_pow, core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624]
    calc w (u 0) / (norm_le_lem w u ^ 2 * norm_le_lem w u ^ 2) * w _ ≤
          w (u 0) / (norm_le_lem w u ^ 2 * norm_le_lem w u ^ 2) * (w 2 * (norm_le_lem w u * combinatoricsGraphDef_418 D w δ u) ^ 2) :=
          mul_le_mul_right hR _
      _ = _ := by
        rw [mul_pow]
        field_simp
  · apply CombinatoricsGraphNs764.combinatorics_graph_le_lem_196 D w δ u hu.ne hu2 hu3 (τ 3) (τ 2) (Or.inr polynomial_rings_le_lem_24) polynomial_rings_eq_lem_2624
    show w (2 * artinGaloisDef_26 D (u (τ 0) / u (τ 3)) * artinGaloisDef_26 D (u (τ 2) / u (τ 3)) / u (τ 1)) ≤ _
    rw [hτ, map_div₀, map_mul, map_mul, core_arithmetic_eq_lem_1284, ← inv_div (u (τ 2)) (u (τ 3)), combinatorics_graph_eq_lem_5520,
      Valuation.map_neg, mul_assoc, mul_div_assoc]

theorem combinatorics_graph_le_lem_248 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) :
    nu_2 w u (X + Y) ≤ max (nu_2 w u X) (nu_2 w u Y) := by
  have h := combinatorics_graph_le_lem_908 w u X (-Y)
  rw [sub_neg_eq_add] at h
  exact h.trans (max_le_max le_rfl (combinatorics_graph_le_lem_1302 w u _ _ (by rw [Valuation.map_neg])))

theorem combinatorics_graph_eq_zero_lem_162 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 →
    σ = 1 ∨ σ = 1 * Equiv.swap 2 3 ∨ σ = 1 * Equiv.swap 1 2 ∨
      σ = 1 * Equiv.swap 2 3 * Equiv.swap 1 2 ∨ σ = 1 * Equiv.swap 1 2 * Equiv.swap 2 3 ∨
      σ = 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 1 2 := by
  decide

theorem combinatorics_graph_ne_zero_lem_28 : ∀ j : Fin 4, j ≠ 0 → j = 1 ∨ j = 2 ∨ j = 3 := by
  decide

theorem combinatorics_graph_le_lem_1504 (hA : WittSubspaceNs1056) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hfr : CombinatoricsGraphStruct30 w δ q)
    (hu1 : w (u 1) = norm_le_lem w u) (hu2 : w (u 2) = norm_le_lem w u) (hu3 : w (u 3) = norm_le_lem w u)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) :
    nu_2 w u (combinatoricsGraphDef_332 D δ q u - combinatoricsGraphDef_332 D δ q (u ∘ σ)) ≤ w 2 ^ 49 * max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have h_eq_hyp_6070 : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → ∀ i : Fin 4, i ≠ 0 → w (u (τ i)) = norm_le_lem w u := by
    intro τ hτ i hi
    have h0 : τ i ≠ 0 := fun h => hi (τ.injective (h.trans hτ.symm))
    rcases combinatorics_graph_ne_zero_lem_28 _ h0 with h | h | h <;> rw [h]
    · exact hu1
    · exact hu2
    · exact hu3
  have ext : ∀ τ s : Equiv.Perm (Fin 4), τ 0 = 0 → (s = Equiv.swap 2 3 ∨ s = Equiv.swap 1 2) →
      nu_2 w u (combinatoricsGraphDef_332 D δ q u - combinatoricsGraphDef_332 D δ q (u ∘ τ)) ≤ w 2 ^ 49 * max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 →
      nu_2 w u (combinatoricsGraphDef_332 D δ q u - combinatoricsGraphDef_332 D δ q (u ∘ ⇑(τ * s))) ≤ w 2 ^ 49 * max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
    intro τ s hτ hs hP
    have e : combinatoricsGraphDef_332 D δ q u - combinatoricsGraphDef_332 D δ q (u ∘ ⇑(τ * s)) =
        (combinatoricsGraphDef_332 D δ q u - combinatoricsGraphDef_332 D δ q (u ∘ τ)) +
          (combinatoricsGraphDef_332 D δ q (u ∘ τ) - combinatoricsGraphDef_332 D δ q ((u ∘ τ) ∘ s)) := by
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc]
      ring
    rw [e]
    refine (combinatorics_graph_le_lem_248 w u _ _).trans (max_le hP ?_)
    rcases hs with rfl | rfl
    · exact combinatorics_graph_prop_lem_8 hA D u hu w δ q h2 hap hfr hu2 hu3 τ hτ
        (Or.inr (h_eq_hyp_6070 τ hτ 1 (by decide))) (h_eq_hyp_6070 τ hτ 2 (by decide)) (h_eq_hyp_6070 τ hτ 3 (by decide))
    · exact combinatorics_graph_prop_lem_490 hA D u hu w δ q h2 hap hfr hu2 hu3 τ hτ
        (h_eq_hyp_6070 τ hτ 1 (by decide)) (h_eq_hyp_6070 τ hτ 2 (by decide)) (h_eq_hyp_6070 τ hτ 3 (by decide))
  have PolynomialRingsNs244 : nu_2 w u (combinatoricsGraphDef_332 D δ q u - combinatoricsGraphDef_332 D δ q (u ∘ ⇑(1 : Equiv.Perm (Fin 4)))) ≤
      w 2 ^ 49 * max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
    have e1 : (u ∘ ⇑(1 : Equiv.Perm (Fin 4))) = u := rfl
    rw [e1, sub_self, convex_measure_mem_lem_26]
    exact zero_le
  have A1 := ext 1 (Equiv.swap 2 3) rfl (Or.inl rfl) PolynomialRingsNs244
  have A2 := ext 1 (Equiv.swap 1 2) rfl (Or.inr rfl) PolynomialRingsNs244
  have MatrixLinearNs2338 := ext _ (Equiv.swap 1 2) (by decide) (Or.inr rfl) A1
  have MatrixLinearNs224 := ext _ (Equiv.swap 2 3) (by decide) (Or.inl rfl) A2
  have PolynomialRingsNs1828 := ext _ (Equiv.swap 1 2) (by decide) (Or.inr rfl) MatrixLinearNs224
  rcases combinatorics_graph_eq_zero_lem_162 σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact PolynomialRingsNs244
  · exact A1
  · exact A2
  · exact MatrixLinearNs2338
  · exact MatrixLinearNs224
  · exact PolynomialRingsNs1828

theorem CombinatoricsGraphNs764 : WittSubspaceNs1056 → IsMatrixLinearEqPred → Val fun D u w δ q => ¬ IsCombinatoricsGraphExistsPred20 D w u → w (u 0) < norm_le_lem w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → IsCombinatoricsGraphLtPred2 D w δ q u E → IsCombinatoricsGraphLtPred2 D w δ q (u ∘ σ) E' →
      nu_2 w u (E - E') ≤ w 2 ^ 49 * max (tensor_liouville_eq_lem D w u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  refine combinatorics_graph_prop_lem_90 ?_ ?_
  · intro hA _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr _ _ h2u h_le_hyp_9784
    exact combinatorics_graph_prop_lem_8 hA D u hu w δ q h2 hap hfr h2u h_le_hyp_9784 1 rfl (Or.inl rfl) h2u h_le_hyp_9784
  · intro hA _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr _ _ h_witt_eq_hyp_10 h2u h_le_hyp_9784 σ hσ
    exact combinatorics_graph_le_lem_1504 hA D u hu w δ q h2 hap hfr h_witt_eq_hyp_10 h2u h_le_hyp_9784 σ hσ

theorem combinatorics_graph_prop_of_abs_lem_20 {F : Type} [Field F] (w : Valuation F Γ) (B : Γ) :
    ∀ (l : List F), (∀ y ∈ l, w y ≤ B) → w l.sum ≤ B
  | [], _ => by rw [List.sum_nil, Valuation.map_zero]; exact zero_le
  | y :: l, h => by
    rw [List.sum_cons]
    exact (Valuation.map_add w _ _).trans (max_le (h y (by simp))
      (combinatorics_graph_prop_of_abs_lem_20 w B l fun z hz => h z (by simp [hz])))

theorem combinatorics_graph_le_lem_2626 {F : Type} [Field F] (w : Valuation F Γ) (B : Γ) {x : F}
    (l : List F) (hx : x = l.sum) (h : ∀ y ∈ l, w y ≤ B) : w x ≤ B := by
  rw [hx]
  exact combinatorics_graph_prop_of_abs_lem_20 w B l h

theorem combinatorics_graph_ne_zero_lem_492 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h : (algebraMap K F) 2 = 2 := map_ofNat _ 2
  rw [← h]
  exact (_root_.map_ne_zero _).mpr two_ne_zero

theorem combinatorics_graph_eq_zero_lem_556 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simpa using h

theorem combinatorics_graph_le_lem_2858 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [mul_one, one_mul, Valuation.map_one, Nat.cast_ofNat] at h
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h

theorem combinatorics_graph_le_lem_2888 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  simp only [add_neg_cancel, Valuation.map_one, Valuation.map_neg, max_self, mul_one,
    Nat.cast_ofNat, combinatorics_graph_eq_zero_lem_556 w δ hap] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact (Valuation.map_sub w _ _).trans
    (max_le (by rwa [Valuation.map_neg]) (combinatorics_graph_le_lem_2858 w δ hap))

theorem combinatorics_graph_eq_lem_3070 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (infPlaceFinPlaceDiscrDef : h ≠ 0) :
    artinGaloisDef_26 D (g * h) = artinGaloisDef_26 D g + artinGaloisDef_26 D h := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_5606 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : artinGaloisDef_26 D (-g) = artinGaloisDef_26 D g := by
  unfold artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_eq_lem_2294 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    artinGaloisDef_26 D (b / a) = -artinGaloisDef_26 D (a / b) := by
  have h := combinatorics_graph_eq_lem_3070 D (div_ne_zero hb ha) (div_ne_zero ha hb)
  rw [show b / a * (a / b) = 1 by field_simp] at h
  have h1 : artinGaloisDef_26 D (1 : F) = 0 := by simp [artinGaloisDef_26]
  rw [h1] at h
  linear_combination -h

theorem combinatorics_graph_eq_lem_6036 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : combinatoricsGraphDef_306 D δ g h = -combinatoricsGraphDef_306 D δ h g := by
  unfold combinatoricsGraphDef_306 symbol
  ring

theorem combinatorics_graph_eq_zero_lem_100 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : combinatoricsGraphDef_306 D δ g g = 0 := by
  unfold combinatoricsGraphDef_306 symbol
  ring

theorem combinatorics_graph_eq_lem_584 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (infPlaceFinPlaceDiscrDef : h ≠ 0) (h2 : (2 : F) ≠ 0) :
    combinatoricsGraphDef_306 D δ (g * g') h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (2 * (g * g')) * artinGaloisDef_26 D h := by
  unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_le_lem_2298 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (h2 : (2 : F) ≠ 0) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0) (infPlaceFinPlaceDiscrDef : h ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (g * g') h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g' h) ≤ w (artinGaloisDef_26 D h) := by
  rw [combinatorics_graph_eq_lem_584 D δ hg hg' infPlaceFinPlaceDiscrDef h2, Valuation.map_mul, Valuation.map_div,
    Valuation.map_mul]
  have hm := hap.mul g g'
  simp only [Nat.cast_ofNat] at hm
  have hw : w 2 * w (g * g') ≠ 0 := by
    rw [← Valuation.map_mul]
    exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero h2 (mul_ne_zero hg hg'))
  have hle : w (δ (g * g') - g * δ g' - g' * δ g) / (w 2 * w (g * g')) ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr hw), one_mul, Valuation.map_mul]
    exact hm
  calc _ ≤ 1 * w (artinGaloisDef_26 D h) := mul_le_mul' hle le_rfl
    _ = _ := one_mul _

theorem combinatorics_graph_le_lem_928 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : (2 : F) ≠ 0) {c h : F}
    (hc : w c = 1) (h_step_hyp_3686 : D c = 0) (hδ : w (δ c) ≤ w 2) :
    w (combinatoricsGraphDef_306 D δ c h) ≤ w (artinGaloisDef_26 D h) := by
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hc
    exact zero_ne_one hc
  by_cases infPlaceFinPlaceDiscrDef : h = 0
  · subst infPlaceFinPlaceDiscrDef
    simp [combinatoricsGraphDef_306, symbol]
  have e : combinatoricsGraphDef_306 D δ c h = δ c / (2 * c) * artinGaloisDef_26 D h := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
    rw [h_step_hyp_3686, mul_zero, sub_zero]
    field_simp
  rw [e, Valuation.map_mul, Valuation.map_div, Valuation.map_mul, hc, mul_one]
  have hw : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have hle : w (δ c) / w 2 ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr hw), one_mul]
    exact hδ
  calc _ ≤ 1 * w (artinGaloisDef_26 D h) := mul_le_mul' hle le_rfl
    _ = _ := one_mul _

theorem combinatorics_graph_eq_lem_6132 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : sum_eq_lem_32 D δ q g h = sum_eq_lem_32 D δ q h g := by
  unfold sum_eq_lem_32
  rw [combinatorics_graph_eq_lem_6036 D δ g h]
  ring

theorem combinatorics_graph_le_lem_2752 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : CombinatoricsGraphStruct30 w δ q) (g h : F) :
    w (sum_eq_lem_32 D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hq : ∀ x : F, w (q x / x ^ 2) ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr
      ((Valuation.ne_zero_iff w).mpr (pow_ne_zero 2 hx))), one_mul]
    simpa using hfr.bound x
  have hj : w (combinatoricsGraphDef_306 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have h_step_hyp_46588 : w (artinGaloisDef_26 D g) ≤ size D w δ g h := (le_max_left _ _).trans (le_max_right _ _)
  have h_le_hyp_10100 : w (artinGaloisDef_26 D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
  unfold sum_eq_lem_32
  refine combinatorics_graph_le_lem_2626 w _ [combinatoricsGraphDef_306 D δ g h ^ 2, q g / g ^ 2 * artinGaloisDef_26 D h ^ 2,
    q h / h ^ 2 * artinGaloisDef_26 D g ^ 2, artinGaloisDef_26 D g * artinGaloisDef_26 D h] (by simp only [List.sum_cons, List.sum_nil]; ring) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · rw [Valuation.map_pow]; exact pow_le_pow_left' hj 2
  · rw [Valuation.map_mul, Valuation.map_pow]
    calc _ ≤ 1 * size D w δ g h ^ 2 := mul_le_mul' (hq g) (pow_le_pow_left' h_le_hyp_10100 2)
      _ = _ := one_mul _
  · rw [Valuation.map_mul, Valuation.map_pow]
    calc _ ≤ 1 * size D w δ g h ^ 2 := mul_le_mul' (hq h) (pow_le_pow_left' h_step_hyp_46588 2)
      _ = _ := one_mul _
  · rw [Valuation.map_mul, sq]; exact mul_le_mul' h_step_hyp_46588 h_le_hyp_10100

theorem combinatorics_graph_le_lem_338 (hA : WittSubspaceNs1056) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hfr : CombinatoricsGraphStruct30 w δ q) {a b c : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (sum_eq_lem_32 D δ q (-a / b) (-c / b) - sum_eq_lem_32 D δ q (-a / c) (-b / c)) ≤
      w 2 * size D w δ (-a / c) (-b / c) ^ 2 := by
  have hL := hA.2.1 K F D u hu w δ q h2 hap hfr
  have ht : (2 : F) ≠ 0 := combinatorics_graph_ne_zero_lem_492 (K := K)
  set x := -a / c with hxd
  set y := -b / c with h_step_hyp_37684
  set m := -c / b with h_finrank_le_hyp_74
  set Z := size D w δ x y with IsConvexMeasureExistsPred82
  have hx0 : x ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hc
  have hy0 : y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) hc
  have hm0 : m ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) hb
  have schemes_curves_mem_of_ideal_lem_48 : -a / b = x * -m := by rw [hxd, h_finrank_le_hyp_74]; field_simp
  have h_step_hyp_61826 : y * m = 1 := by rw [h_step_hyp_37684, h_finrank_le_hyp_74]; field_simp
  have hn1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have prop_fld_1170 : artinGaloisDef_26 D (1 : F) = 0 := by simp [artinGaloisDef_26]
  have h_step_hyp_43072 : artinGaloisDef_26 D (-1 : F) = 0 := by rw [combinatorics_graph_eq_lem_5606, prop_fld_1170]
  have h_step_hyp_21806 : artinGaloisDef_26 D m = -artinGaloisDef_26 D y := by
    have h := combinatorics_graph_eq_lem_3070 D hy0 hm0
    rw [h_step_hyp_61826, prop_fld_1170] at h
    linear_combination -h
  have h_step_hyp_14278 : w (artinGaloisDef_26 D x) ≤ Z := (le_max_left _ _).trans (le_max_right _ _)
  have h_le_hyp_8346 : w (artinGaloisDef_26 D y) ≤ Z := (le_max_right _ _).trans (le_max_right _ _)
  have hom : w (artinGaloisDef_26 D m) ≤ Z := by rw [h_step_hyp_21806, Valuation.map_neg]; exact h_le_hyp_8346
  have h_step_hyp_42116 : w (artinGaloisDef_26 D (-m)) ≤ Z := by rw [combinatorics_graph_eq_lem_5606]; exact hom
  have h_step_hyp_21172 : w (0 : F) ≤ Z := by rw [Valuation.map_zero]; exact zero_le
  have h_step_hyp_24074 : w (combinatoricsGraphDef_306 D δ x y) ≤ Z := le_max_left _ _
  have h_step_hyp_47408 : w (combinatoricsGraphDef_306 D δ y x) ≤ Z := by
    rw [combinatorics_graph_eq_lem_6036, Valuation.map_neg]; exact h_step_hyp_24074
  have core_arithmetic_eq_lem_3242 : D (1 : F) = 0 := Derivation.map_one_eq_zero D
  have h_padic_norm_hyp_2 : D (-1 : F) = 0 := by rw [map_neg, core_arithmetic_eq_lem_3242, neg_zero]
  have hj1 : ∀ h : F, w (combinatoricsGraphDef_306 D δ 1 h) ≤ w (artinGaloisDef_26 D h) := fun h =>
    combinatorics_graph_le_lem_928 D w δ ht (Valuation.map_one w) core_arithmetic_eq_lem_3242 (combinatorics_graph_le_lem_2858 w δ hap)
  have h_step_hyp_26612 : ∀ h : F, w (combinatoricsGraphDef_306 D δ (-1) h) ≤ w (artinGaloisDef_26 D h) := fun h =>
    combinatorics_graph_le_lem_928 D w δ ht (by rw [Valuation.map_neg, Valuation.map_one]) h_padic_norm_hyp_2
      (combinatorics_graph_le_lem_2888 w δ hap)
  have h_step_hyp_56392 : w (combinatoricsGraphDef_306 D δ (-m) m) ≤ Z := by
    have h := combinatorics_graph_le_lem_2298 D w δ hap ht hn1 hm0 hm0
    rw [neg_one_mul, combinatorics_graph_eq_zero_lem_100, sub_zero] at h
    have e : combinatoricsGraphDef_306 D δ (-m) m = (combinatoricsGraphDef_306 D δ (-m) m - combinatoricsGraphDef_306 D δ (-1) m) + combinatoricsGraphDef_306 D δ (-1) m := by ring
    rw [e]
    exact (Valuation.map_add w _ _).trans (max_le (h.trans hom) ((h_step_hyp_26612 m).trans hom))
  have h_step_hyp_57698 : w (combinatoricsGraphDef_306 D δ x m) ≤ Z := by
    have h := combinatorics_graph_le_lem_2298 D w δ hap ht hy0 hm0 hx0
    rw [h_step_hyp_61826] at h
    rw [combinatorics_graph_eq_lem_6036, Valuation.map_neg]
    have e : combinatoricsGraphDef_306 D δ m x = combinatoricsGraphDef_306 D δ 1 x - combinatoricsGraphDef_306 D δ y x - (combinatoricsGraphDef_306 D δ 1 x - combinatoricsGraphDef_306 D δ y x - combinatoricsGraphDef_306 D δ m x) := by
      ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le ((Valuation.map_sub w _ _).trans
      (max_le ((hj1 x).trans h_step_hyp_14278) h_step_hyp_47408)) (h.trans h_step_hyp_14278))
  have hs : ∀ {g h : F}, w (combinatoricsGraphDef_306 D δ g h) ≤ Z → w (artinGaloisDef_26 D g) ≤ Z → w (artinGaloisDef_26 D h) ≤ Z →
      size D w δ g h ≤ Z := fun h1 h2 h3 => max_le h1 (max_le h2 h3)
  have hsq : ∀ s t : Γ, s ≤ Z → t ≤ Z → w 2 * max s t ^ 2 ≤ w 2 * Z ^ 2 := fun s t hs ht =>
    mul_le_mul' le_rfl (pow_le_pow_left' (max_le hs ht) 2)
  have h_step_hyp_57098 : ∀ s : Γ, s ≤ Z → w 2 * s ^ 2 ≤ w 2 * Z ^ 2 := fun s hs =>
    mul_le_mul' le_rfl (pow_le_pow_left' hs 2)
  have h_le_hyp_13862 : size D w δ x m ≤ Z := hs h_step_hyp_57698 h_step_hyp_14278 hom
  have h_step_hyp_17074 : size D w δ (-m) m ≤ Z := hs h_step_hyp_56392 h_step_hyp_42116 hom
  have h_step_hyp_17268 : size D w δ (-1) m ≤ Z := hs ((h_step_hyp_26612 m).trans hom) (by rw [h_step_hyp_43072]; exact h_step_hyp_21172) hom
  have h_le_hyp_4242 : size D w δ m m ≤ Z := hs (by rw [combinatorics_graph_eq_zero_lem_100]; exact h_step_hyp_21172) hom hom
  have h_le_hyp_10948 : size D w δ y x ≤ Z := hs h_step_hyp_47408 h_le_hyp_8346 h_step_hyp_14278
  have h_le_hyp_6134 : size D w δ m x ≤ Z := hs (by rw [combinatorics_graph_eq_lem_6036, Valuation.map_neg]; exact h_step_hyp_57698)
    hom h_step_hyp_14278
  have h_le_hyp_10806 : size D w δ 1 x ≤ Z := hs ((hj1 x).trans h_step_hyp_14278) (by rw [prop_fld_1170]; exact h_step_hyp_21172) h_step_hyp_14278
  have p1 := (hL x m (-m) hx0 hm0 (neg_ne_zero.mpr hm0)).1
  have p2 := (hL (-1) m m hn1 hm0 hm0).1
  have core_arithmetic_ne_zero_lem_70 := (hL x m x hx0 hm0 hx0).2.1
  have matrix_linear_le_lem_512 := (hL x m x hx0 hm0 hx0).2.2.1
  have matrix_linear_eq_lem_10522 := (hL y x m hy0 hx0 hm0).1
  have val_fld_5902 := (hL 1 x 1 one_ne_zero hx0 one_ne_zero).1
  rw [neg_one_mul] at p2
  rw [h_step_hyp_61826] at matrix_linear_eq_lem_10522
  rw [one_mul] at val_fld_5902
  have hxm := combinatorics_graph_eq_lem_6132 D δ q x m
  have hyx := combinatorics_graph_eq_lem_6132 D δ q y x
  have core_arithmetic_exists_lem_718 : w (2 : F) ≤ w 2 := le_rfl
  rw [schemes_curves_mem_of_ideal_lem_48]
  refine combinatorics_graph_le_lem_2626 w _
    [sum_eq_lem_32 D δ q (x * -m) m - sum_eq_lem_32 D δ q x m - sum_eq_lem_32 D δ q (-m) m,
     sum_eq_lem_32 D δ q (-m) m - sum_eq_lem_32 D δ q (-1) m - sum_eq_lem_32 D δ q m m,
     sum_eq_lem_32 D δ q (-1) m - artinGaloisDef_26 D m ^ 2, sum_eq_lem_32 D δ q m m - artinGaloisDef_26 D m ^ 2, 2 * artinGaloisDef_26 D m ^ 2,
     -(sum_eq_lem_32 D δ q 1 x - sum_eq_lem_32 D δ q y x - sum_eq_lem_32 D δ q m x),
     -(sum_eq_lem_32 D δ q 1 x - sum_eq_lem_32 D δ q 1 x - sum_eq_lem_32 D δ q 1 x), -(2 * sum_eq_lem_32 D δ q x y)]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination hxm - hyx) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p1.trans (hsq _ _ h_le_hyp_13862 h_step_hyp_17074)
  · exact p2.trans (hsq _ _ h_step_hyp_17268 h_le_hyp_4242)
  · exact core_arithmetic_ne_zero_lem_70.trans (h_step_hyp_57098 _ hom)
  · exact matrix_linear_le_lem_512.trans (h_step_hyp_57098 _ hom)
  · rw [Valuation.map_mul, Valuation.map_pow]; exact h_step_hyp_57098 _ hom
  · rw [Valuation.map_neg]; exact matrix_linear_eq_lem_10522.trans (hsq _ _ h_le_hyp_10948 h_le_hyp_6134)
  · rw [Valuation.map_neg]; exact val_fld_5902.trans (hsq _ _ h_le_hyp_10806 h_le_hyp_10806)
  · rw [Valuation.map_neg, Valuation.map_mul]
    exact mul_le_mul' le_rfl (combinatorics_graph_le_lem_2752 D w δ q hfr x y)

theorem combinatorics_graph_le_lem_2110 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (ht : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (infPlaceFinPlaceDiscrDef : h ≠ 0) :
    w (combinatoricsGraphDef_306 D δ ((-1) * g) ((-1) * h)) ≤ max (w (combinatoricsGraphDef_306 D δ g h)) (max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h))) := by
  have hn1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h_eq_hyp_2362 : (-1) * h ≠ 0 := mul_ne_zero hn1 infPlaceFinPlaceDiscrDef
  have core_arithmetic_eq_lem_3242 : D (1 : F) = 0 := Derivation.map_one_eq_zero D
  have h_padic_norm_hyp_2 : D (-1 : F) = 0 := by rw [map_neg, core_arithmetic_eq_lem_3242, neg_zero]
  have h_step_hyp_26612 : ∀ k : F, w (combinatoricsGraphDef_306 D δ (-1) k) ≤ w (artinGaloisDef_26 D k) := fun k =>
    combinatorics_graph_le_lem_928 D w δ ht (by rw [Valuation.map_neg, Valuation.map_one]) h_padic_norm_hyp_2
      (combinatorics_graph_le_lem_2888 w δ hap)
  have h_step_hyp_61752 : artinGaloisDef_26 D ((-1) * h) = artinGaloisDef_26 D h := by rw [neg_one_mul, combinatorics_graph_eq_lem_5606]
  have e1 := combinatorics_graph_le_lem_2298 D w δ hap ht hn1 hg h_eq_hyp_2362
  have e2 := combinatorics_graph_le_lem_2298 D w δ hap ht hn1 infPlaceFinPlaceDiscrDef hg
  rw [h_step_hyp_61752] at e1
  set M := max (w (combinatoricsGraphDef_306 D δ g h)) (max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h)))
  have h_step_hyp_46588 : w (artinGaloisDef_26 D g) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h_le_hyp_10100 : w (artinGaloisDef_26 D h) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hj : w (combinatoricsGraphDef_306 D δ g h) ≤ M := le_max_left _ _
  have a1 := combinatorics_graph_eq_lem_6036 D δ g ((-1) * h)
  have a2 := combinatorics_graph_eq_lem_6036 D δ h g
  refine combinatorics_graph_le_lem_2626 w M
    [combinatoricsGraphDef_306 D δ ((-1) * g) ((-1) * h) - combinatoricsGraphDef_306 D δ (-1) ((-1) * h) - combinatoricsGraphDef_306 D δ g ((-1) * h),
     combinatoricsGraphDef_306 D δ (-1) ((-1) * h),
     -(combinatoricsGraphDef_306 D δ ((-1) * h) g - combinatoricsGraphDef_306 D δ (-1) g - combinatoricsGraphDef_306 D δ h g), -combinatoricsGraphDef_306 D δ (-1) g, combinatoricsGraphDef_306 D δ g h]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination a1 - a2) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl | rfl
  · exact e1.trans h_le_hyp_10100
  · exact (h_step_hyp_26612 _).trans (by rw [h_step_hyp_61752]; exact h_le_hyp_10100)
  · rw [Valuation.map_neg]; exact e2.trans h_step_hyp_46588
  · rw [Valuation.map_neg]; exact (h_step_hyp_26612 g).trans h_step_hyp_46588
  · exact hj

theorem combinatorics_graph_le_lem_736 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (ht : (2 : F) ≠ 0) {g h k : F} (hg : g ≠ 0) (infPlaceFinPlaceDiscrDef : h ≠ 0) (hk : k ≠ 0) (hgk : g * k = 1) :
    w (combinatoricsGraphDef_306 D δ g h) ≤ max (w (combinatoricsGraphDef_306 D δ k (h * k))) (max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h))) := by
  have core_arithmetic_eq_lem_3242 : D (1 : F) = 0 := Derivation.map_one_eq_zero D
  have prop_fld_1170 : artinGaloisDef_26 D (1 : F) = 0 := by simp [artinGaloisDef_26]
  have h_step_hyp_30860 : artinGaloisDef_26 D k = -artinGaloisDef_26 D g := by
    have h := combinatorics_graph_eq_lem_3070 D hg hk
    rw [hgk, prop_fld_1170] at h
    linear_combination -h
  have e1 := combinatorics_graph_le_lem_2298 D w δ hap ht infPlaceFinPlaceDiscrDef hk hk
  have e2 := combinatorics_graph_le_lem_2298 D w δ hap ht hg hk infPlaceFinPlaceDiscrDef
  rw [combinatorics_graph_eq_zero_lem_100, sub_zero] at e1
  rw [hgk] at e2
  have hj1 : w (combinatoricsGraphDef_306 D δ 1 h) ≤ w (artinGaloisDef_26 D h) :=
    combinatorics_graph_le_lem_928 D w δ ht (Valuation.map_one w) core_arithmetic_eq_lem_3242 (combinatorics_graph_le_lem_2858 w δ hap)
  set M := max (w (combinatoricsGraphDef_306 D δ k (h * k))) (max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h)))
  have h_step_hyp_46588 : w (artinGaloisDef_26 D g) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h_le_hyp_10100 : w (artinGaloisDef_26 D h) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have h_step_hyp_7150 : w (artinGaloisDef_26 D k) ≤ M := by rw [h_step_hyp_30860, Valuation.map_neg]; exact h_step_hyp_46588
  have a1 := combinatorics_graph_eq_lem_6036 D δ k (h * k)
  have a2 := combinatorics_graph_eq_lem_6036 D δ k h
  refine combinatorics_graph_le_lem_2626 w M
    [combinatoricsGraphDef_306 D δ 1 h, -(combinatoricsGraphDef_306 D δ 1 h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ k h),
     -(combinatoricsGraphDef_306 D δ (h * k) k - combinatoricsGraphDef_306 D δ h k), -combinatoricsGraphDef_306 D δ k (h * k)]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination a1 - a2) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl
  · exact hj1.trans h_le_hyp_10100
  · rw [Valuation.map_neg]; exact e2.trans h_le_hyp_10100
  · rw [Valuation.map_neg]; exact e1.trans h_step_hyp_7150
  · rw [Valuation.map_neg]; exact le_max_left _ _

theorem combinatorics_graph_eq_lem_1256 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g h : F) :
    size D w δ g h = size D w δ h g := by
  unfold size
  rw [combinatorics_graph_eq_lem_6036 D δ g h, Valuation.map_neg, max_comm (w (artinGaloisDef_26 D g))]

theorem combinatorics_graph_eq_lem_432 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ k, u k ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold Arithmetic2.LevelSeven.pp
  rw [combinatorics_graph_eq_lem_2294 D (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j), Odd.neg_pow (by decide : Odd 7), mul_neg,
    Valuation.map_neg,
    mul_comm (u j) (u i)]

theorem combinatorics_graph_prop_lem_1612 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ k, v k ≠ 0)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) (h : MatrixLinearExpansionNs D w (v ∘ Equiv.swap 2 3)) : MatrixLinearExpansionNs D w v := by
  obtain ⟨h1, h2, h3⟩ := h
  have e0 : (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e1 : (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have matrix_linear_eq_lem_9940 : (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  rw [e0, e1] at h2 h3
  rw [matrix_linear_eq_lem_9940] at h3
  refine ⟨?_, h2, ?_⟩
  · have hn : polynomial_rings_eq_lem_2 D w (v ∘ Equiv.swap 2 3) = polynomial_rings_eq_lem_2 D w v := by
      unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
      rw [combinatorics_graph_eq_lem_1282, combinatorics_graph_eq_lem_1282]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        combinatorics_graph_eq_lem_432 D w v coeff_ne_zero_of_val_lem 3 2]
    rw [← hn, ← combinatorics_graph_eq_lem_5428 D w v (Equiv.swap 2 3)]
    exact h1
  · have e : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hsum
    rw [e, Valuation.map_neg] at h3 ⊢
    by_contra hc
    have h_step_hyp_13074 : w (v 2) ≠ w (v 3) := by
      intro h23
      rw [← h23] at hc
      exact hc h3
    rw [Valuation.map_add_of_distinct_val w h_step_hyp_13074] at h3
    exact absurd (le_max_left _ _) (not_le.mpr h3)

theorem combinatorics_graph_le_lem_254 {a b c Z : Γ} (ha : a ^ 7 ≤ Z) (hb : b ^ 7 ≤ Z) (hc : c ^ 7 ≤ Z) :
    max a (max b c) ^ 7 ≤ Z := by
  have hmono : ∀ x y : Γ, x ^ 7 ≤ Z → y ^ 7 ≤ Z → max x y ^ 7 ≤ Z := fun x y hx hy => by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; exact hy
    · rw [max_eq_left h]; exact hx
  exact hmono _ _ ha (hmono _ _ hb hc)

theorem combinatorics_graph_le_lem_1620 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F)
    (coeff_ne_zero_of_val_lem : ∀ k, v k ≠ 0) (hsum : v 0 + v 1 + v 2 + v 3 = 0) (h0 : w (v 0) = norm_le_lem w v)
    (hN : ¬ MatrixLinearExpansionNs D w v) (hn : polynomial_rings_eq_lem_2 D w v < tensor_liouville_eq_lem D w v) :
    max (tensor_liouville_eq_lem D w v * polynomial_rings_eq_lem_2 D w v) (max ((matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) ^ 2) (det_deriv_eq_lem_6 D w δ v ^ 2)) ^ 7 ≤
      combinatoricsGraphDef_342 D w δ v ∧ w (v 2) ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w v * norm_le_lem w v ∧ w (v 3) ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w v * norm_le_lem w v := by
  set N := norm_le_lem w v with h_tot_deg_le_hyp_6
  set M := max (w (v 2)) (w (v 3)) with h_log_hyp_324
  have hw : ∀ k, w (v k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem k)
  have val_fld_4070 : N ≠ 0 := by rw [← h0]; exact hw 0
  have hM : M ≤ N := max_le (combinatorics_graph_le_lem_174 w v 2) (combinatorics_graph_le_lem_174 w v 3)
  have hmax : max (w (v 0)) (w (v 1)) = N := by rw [h0]; exact max_eq_left (combinatorics_graph_le_lem_174 w v 1)
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w v = M / N := by
    unfold Arithmetic2.CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [hmax, min_eq_right hM]
  have h_step_hyp_1462 : matrix_linear_eq_of_mvpoly_poly_lem_4 w v * N = M := by rw [mvpoly_poly_supp_mem_lem_114]; exact div_mul_cancel₀ M val_fld_4070
  have e : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hsum
  have h_step_hyp_15458 : w (v 0 + v 1) = M := by
    apply le_antisymm
    · rw [e, Valuation.map_neg]; exact Valuation.map_add w _ _
    by_contra hlt
    push Not at hlt
    apply hN
    have h_eq_hyp_2556 : w (v 0 + v 1) < w (v 0) := by rw [h0]; exact lt_of_lt_of_le hlt hM
    have h1 : w (v 0 + v 1) < w (v 1) := by
      have abs_sum_le_lem_246 : w (v 0) ≤ max (w (v 0 + v 1)) (w (v 1)) := by
        have := Valuation.map_sub w (v 0 + v 1) (v 1)
        rwa [add_sub_cancel_right] at this
      rcases le_max_iff.mp abs_sum_le_lem_246 with h | h
      · exact absurd h (not_le.mpr h_eq_hyp_2556)
      · exact lt_of_lt_of_le h_eq_hyp_2556 h
    refine ⟨hn, h1, ?_⟩
    by_contra h3
    push Not at h3
    have h32 : w (v 3) < w (v 2) := by
      have h_step_hyp_41542 : w (v 3) < M := lt_of_le_of_lt h3 hlt
      rcases le_total (w (v 2)) (w (v 3)) with h | h
      · rw [h_log_hyp_324, max_eq_right h] at h_step_hyp_41542; exact absurd h_step_hyp_41542 (lt_irrefl _)
      · exact lt_of_le_of_ne h (fun h' => by rw [h_log_hyp_324, h', max_self] at h_step_hyp_41542; exact lt_irrefl _ h_step_hyp_41542)
    have h_step_hyp_194 : w (v 2 + v 3) = M := by
      rw [Valuation.map_add_of_distinct_val w (ne_of_gt h32)]
    rw [e, Valuation.map_neg, h_step_hyp_194] at hlt
    exact lt_irrefl _ hlt
  have prop_fld_1538 : M ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 2)) (le_max_left _ _))
  have h_ne_zero_hyp_1824 : matrix_linear_eq_of_mvpoly_poly_lem_4 w v ≠ 0 := by
    intro h
    rw [h, zero_mul] at h_step_hyp_1462
    exact prop_fld_1538 h_step_hyp_1462.symm
  have hjs : prodDef_92 D w δ v = det_deriv_eq_lem_6 D w δ v := by
    unfold Arithmetic2.LevelSeven.prodDef_92
    rw [if_neg hN, if_pos h0]
  refine ⟨combinatorics_graph_le_lem_254 ?_ ?_ ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · have core_arithmetic_eq_lem_1284 : ((w (v 0 + v 1) / N) ^ 7 * tensor_liouville_eq_lem D w v ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 5) ^ 7 =
        ((matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) ^ 2) ^ 7 := by
      congr 1
      rw [h_step_hyp_15458, ← mvpoly_poly_supp_mem_lem_114, mul_pow, show matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 7 = matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 5 * matrix_linear_eq_of_mvpoly_poly_lem_4 w v ^ 2 by rw [← pow_add],
        mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 5 h_ne_zero_hyp_1824)]
    rw [← core_arithmetic_eq_lem_1284]
    exact (le_max_right _ _).trans (le_max_left _ _)
  · rw [← pow_mul, ← hjs]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · rw [h_step_hyp_1462]; exact le_max_left _ _
  · rw [h_step_hyp_1462]; exact le_max_right _ _

theorem combinatorics_graph_eq_lem_3492 (N p : Γ) : (N * N) ^ 2 * (p * N ^ 2) ^ 2 = p ^ 2 * N ^ 8 := by
  simp only [mul_pow, ← pow_mul, Nat.reduceMul]
  rw [show N ^ 8 = N ^ 2 * N ^ 2 * N ^ 4 by rw [← pow_add, ← pow_add]]
  simp only [mul_left_comm, mul_assoc]

theorem combinatorics_graph_eq_lem_5554 (N s e : Γ) :
    (N * (s * N)) ^ 2 * (e * N ^ 2) ^ 2 = (s * e) ^ 2 * N ^ 8 := by
  simp only [mul_pow, ← pow_mul, Nat.reduceMul]
  rw [show N ^ 8 = N ^ 2 * N ^ 2 * N ^ 4 by rw [← pow_add, ← pow_add]]
  simp only [mul_left_comm, mul_assoc]

theorem prod_eq_lem_34 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (a b c d : Fin 4)
    (hP : ∏ i, v i = v c * v d * (v a * v b)) (val_fld_4070 : norm_le_lem w v ≠ 0) :
    w (∏ i, v i) ^ 2 * w (artinGaloisDef_26 D (v a / v b)) ^ 14 =
      (w (v c) * w (v d)) ^ 2 * (pp D w v a b * norm_le_lem w v ^ 2) ^ 2 := by
  have hpp : pp D w v a b * norm_le_lem w v ^ 2 = w (v a * v b * artinGaloisDef_26 D (v a / v b) ^ 7) := by
    unfold Arithmetic2.LevelSeven.pp
    exact div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070)
  have e : (∏ i, v i) ^ 2 * artinGaloisDef_26 D (v a / v b) ^ 14 =
      (v c * v d) ^ 2 * (v a * v b * artinGaloisDef_26 D (v a / v b) ^ 7) ^ 2 := by
    rw [hP]; ring
  rw [hpp, ← Valuation.map_mul, ← Valuation.map_pow, ← Valuation.map_pow, ← Valuation.map_pow,
    ← Valuation.map_mul, ← Valuation.map_pow, ← Valuation.map_mul, e]

theorem prod_le_lem_264 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F)
    (coeff_ne_zero_of_val_lem : ∀ k, v k ≠ 0) (h2 : w (v 2) ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w v * norm_le_lem w v) (h3 : w (v 3) ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w v * norm_le_lem w v) :
    w (∏ i, v i) ^ 2 * max (w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 2 / v 3))) (max (w (artinGaloisDef_26 D (v 1 / v 2)))
      (max (w (artinGaloisDef_26 D (v 1 / v 3))) (w (artinGaloisDef_26 D (v 2 / v 3))))) ^ 14 ≤
      max (tensor_liouville_eq_lem D w v * polynomial_rings_eq_lem_2 D w v) (max ((matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) ^ 2) (det_deriv_eq_lem_6 D w δ v ^ 2)) * norm_le_lem w v ^ 8 := by
  set N := norm_le_lem w v with h_tot_deg_le_hyp_6
  set T := max (tensor_liouville_eq_lem D w v * polynomial_rings_eq_lem_2 D w v) (max ((matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) ^ 2) (det_deriv_eq_lem_6 D w δ v ^ 2))
  have val_fld_4070 : N ≠ 0 := by
    intro h
    have := combinatorics_graph_le_lem_174 w v 0
    rw [← h_tot_deg_le_hyp_6, h, le_zero_iff, Valuation.zero_iff] at this
    exact coeff_ne_zero_of_val_lem 0 this
  have h_card_hyp_180 : ∀ k, w (v k) ≤ N := fun k => combinatorics_graph_le_lem_174 w v k
  have hep : ∀ a b, pp D w v a b ≤ tensor_liouville_eq_lem D w v := fun a b => by
    unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, b))
  have val_fld_5822 : tensor_liouville_eq_lem D w v * polynomial_rings_eq_lem_2 D w v ≤ T := le_max_left _ _
  have val_fld_6406 : (matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) ^ 2 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have val_fld_5644 : det_deriv_eq_lem_6 D w δ v ^ 2 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hP := Fin.prod_univ_four v
  have matrix_eq_zero_lem_168 : w (∏ i, v i) ^ 2 * w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 2 / v 3)) ^ 14 ≤ T * N ^ 8 := by
    have hjk : det_deriv_eq_lem_6 D w δ v * N ^ 4 = w ((∏ i, v i) * combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 2 / v 3) ^ 7) := by
      unfold Arithmetic2.LevelSeven.det_deriv_eq_lem_6
      exact div_mul_cancel₀ _ (pow_ne_zero 4 val_fld_4070)
    have e : w (∏ i, v i) ^ 2 * w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 2 / v 3)) ^ 14 =
        det_deriv_eq_lem_6 D w δ v ^ 2 * N ^ 8 := by
      rw [show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul], ← mul_pow, hjk, Valuation.map_mul,
        Valuation.map_pow, mul_pow, ← pow_mul]
    rw [e]
    exact mul_le_mul' val_fld_5644 le_rfl
  have h_step_hyp_44928 : w (∏ i, v i) ^ 2 * w (artinGaloisDef_26 D (v 2 / v 3)) ^ 14 ≤ T * N ^ 8 := by
    rw [prod_eq_lem_34 D w v 2 3 0 1 (by rw [hP]; ring) val_fld_4070]
    have hnn : pp D w v 2 3 ≤ polynomial_rings_eq_lem_2 D w v := le_max_right _ _
    calc _ ≤ (N * N) ^ 2 * (pp D w v 2 3 * N ^ 2) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (h_card_hyp_180 0) (h_card_hyp_180 1)) 2) le_rfl
      _ = pp D w v 2 3 ^ 2 * N ^ 8 := combinatorics_graph_eq_lem_3492 N _
      _ ≤ T * N ^ 8 := mul_le_mul' ((sq (pp D w v 2 3)).le.trans
          ((mul_le_mul' (hep 2 3) hnn).trans val_fld_5822)) le_rfl
  have h_step_hyp_55924 : w (∏ i, v i) ^ 2 * w (artinGaloisDef_26 D (v 1 / v 3)) ^ 14 ≤ T * N ^ 8 := by
    rw [prod_eq_lem_34 D w v 1 3 0 2 (by rw [hP]; ring) val_fld_4070]
    calc _ ≤ (N * (matrix_linear_eq_of_mvpoly_poly_lem_4 w v * N)) ^ 2 * (tensor_liouville_eq_lem D w v * N ^ 2) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (h_card_hyp_180 0) h2) 2)
            (pow_le_pow_left' (mul_le_mul' (hep 1 3) le_rfl) 2)
      _ = (matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) ^ 2 * N ^ 8 := combinatorics_graph_eq_lem_5554 N _ _
      _ ≤ T * N ^ 8 := mul_le_mul' val_fld_6406 le_rfl
  have h_step_hyp_21244 : w (∏ i, v i) ^ 2 * w (artinGaloisDef_26 D (v 1 / v 2)) ^ 14 ≤ T * N ^ 8 := by
    rw [prod_eq_lem_34 D w v 1 2 0 3 (by rw [hP]; ring) val_fld_4070]
    calc _ ≤ (N * (matrix_linear_eq_of_mvpoly_poly_lem_4 w v * N)) ^ 2 * (tensor_liouville_eq_lem D w v * N ^ 2) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (h_card_hyp_180 0) h3) 2)
            (pow_le_pow_left' (mul_le_mul' (hep 1 2) le_rfl) 2)
      _ = (matrix_linear_eq_of_mvpoly_poly_lem_4 w v * tensor_liouville_eq_lem D w v) ^ 2 * N ^ 8 := combinatorics_graph_eq_lem_5554 N _ _
      _ ≤ T * N ^ 8 := mul_le_mul' val_fld_6406 le_rfl
  rcases max_choice (w (artinGaloisDef_26 D (v 1 / v 3))) (w (artinGaloisDef_26 D (v 2 / v 3))) with h | h <;> rw [h] <;>
    rcases max_choice (w (artinGaloisDef_26 D (v 1 / v 2))) _ with h' | h' <;> rw [h'] <;>
    rcases max_choice (w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 2 / v 3))) _ with h'' | h'' <;> rw [h''] <;>
    assumption

theorem combinatorics_graph_le_of_prod_lem {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (d : F)
    {Z MvpolyPolyStruct30 T R : Γ} (val_fld_4070 : norm_le_lem w u ≠ 0) (h0 : w (u 0) = norm_le_lem w u) (hd : w d ≤ w 2 * Z ^ 2)
    (IsConvexMeasureExistsPred82 : Z ≤ MvpolyPolyStruct30) (hG : w (∏ i, u i) ^ 2 * MvpolyPolyStruct30 ^ 14 ≤ T * norm_le_lem w u ^ 8) (hT : T ^ 7 ≤ R) :
    nu_2 w u (d / u 0) ≤ w 2 ^ 49 * R := by
  have e : (∏ i, u i) ^ 2 * (d / u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 * d ^ 7 / u 0 ^ 8 := by ring
  unfold Arithmetic2.LevelSeven.nu_2
  rw [e, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
    Valuation.map_pow, h0]
  have hX : w (∏ i, u i) ^ 2 * w d ^ 7 / norm_le_lem w u ^ 8 ≤ w 2 ^ 7 * T := by
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 8 val_fld_4070))]
    calc w (∏ i, u i) ^ 2 * w d ^ 7 ≤ w (∏ i, u i) ^ 2 * (w 2 * MvpolyPolyStruct30 ^ 2) ^ 7 :=
          mul_le_mul' le_rfl (pow_le_pow_left'
            (hd.trans (mul_le_mul' le_rfl (pow_le_pow_left' IsConvexMeasureExistsPred82 2))) 7)
      _ = w 2 ^ 7 * (w (∏ i, u i) ^ 2 * MvpolyPolyStruct30 ^ 14) := by
          simp only [mul_pow, ← pow_mul, Nat.reduceMul]; exact mul_left_comm _ _ _
      _ ≤ w 2 ^ 7 * (T * norm_le_lem w u ^ 8) := mul_le_mul' le_rfl hG
      _ = w 2 ^ 7 * T * norm_le_lem w u ^ 8 := (mul_assoc _ _ _).symm
  calc (w (∏ i, u i) ^ 2 * w d ^ 7 / norm_le_lem w u ^ 8) ^ 7 ≤ (w 2 ^ 7 * T) ^ 7 := pow_le_pow_left' hX 7
    _ = w 2 ^ 49 * T ^ 7 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    _ ≤ w 2 ^ 49 * R := mul_le_mul' le_rfl hT

theorem combinatorics_graph_le_lem_780 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (ht : (2 : F) ≠ 0) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    size D w δ (-a / c) (-b / c) ≤
      max (w (combinatoricsGraphDef_306 D δ (a / c) (b / c))) (max (w (artinGaloisDef_26 D (a / c))) (w (artinGaloisDef_26 D (b / c)))) := by
  have matrix_linear_eq_lem_13958 : -a / c = (-1) * (a / c) := by ring
  have artin_galois_le_lem_2990 : -b / c = (-1) * (b / c) := by ring
  unfold size
  rw [matrix_linear_eq_lem_13958, artin_galois_le_lem_2990, neg_one_mul, neg_one_mul, combinatorics_graph_eq_lem_5606, combinatorics_graph_eq_lem_5606, ← neg_one_mul,
    ← neg_one_mul (b / c)]
  exact max_le (combinatorics_graph_le_lem_2110 D w δ hap ht (div_ne_zero ha hc) (div_ne_zero hb hc))
    (max_le_max (le_refl _) (le_refl _) |>.trans (le_max_right _ _))

theorem combinatorics_graph_eq_zero_lem_464 : WittSubspaceNs1056 → IsMatrixLinearEqPred → Val fun D u w δ q => ∀ i, polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i u) < tensor_liouville_eq_lem D w u →
    (∀ j, ¬ MatrixLinearExpansionNs D w (coreArithmeticDef_2112 j u)) → w (u 0) = norm_le_lem w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → IsCombinatoricsGraphLtPred2 D w δ q u E → IsCombinatoricsGraphLtPred2 D w δ q (u ∘ σ) E' →
      nu_2 w u (E - E') ≤ w 2 ^ 49 * combinatoricsGraphDef_342 D w δ (coreArithmeticDef_2112 i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ hE h_exp_le_hyp_114
  have ht : (2 : F) ≠ 0 := combinatorics_graph_ne_zero_lem_492 (K := K)
  have coeff_ne_zero_of_val_lem : ∀ k, u k ≠ 0 := hu.ne
  have val_fld_4070 : norm_le_lem w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 0)
  have h_step_hyp_4904 : E = complexAnalyticDef_2 D δ q u / u 0 := by
    rcases hE with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd (by rw [combinatorics_graph_eq_lem_6050]; exact hN) (hnn 0)
    · exact h
    · exact absurd h0 (ne_of_lt h)
  have hcases : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → τ = 1 ∨ τ = Equiv.swap 2 3 ∨
      τ = Equiv.swap 1 2 ∨ τ = Equiv.swap 1 2 * Equiv.swap 2 3 ∨ τ = Equiv.swap 1 3 ∨
      τ = Equiv.swap 1 3 * Equiv.swap 2 3 := by decide
  have h_step_hyp_31774 : ∀ τ : Equiv.Perm (Fin 4),
      (u ∘ τ) 0 + (u ∘ τ) 1 + (u ∘ τ) 2 + (u ∘ τ) 3 = 0 := by
    intro τ
    have := (combinatorics_graph_prop_lem_428 D u hu τ).eq
    rwa [Fin.sum_univ_four] at this
  have h_step_hyp_21870 : ∀ τ : Equiv.Perm (Fin 4), ∀ k, (u ∘ τ) k ≠ 0 := fun τ k => coeff_ne_zero_of_val_lem (τ k)
  have t1 : coreArithmeticDef_2112 1 u = u ∘ Equiv.swap 1 2 := rfl
  have t2 : coreArithmeticDef_2112 2 u = u ∘ Equiv.swap 1 3 := rfl
  have h_le_hyp_10342 : ¬ MatrixLinearExpansionNs D w (u ∘ σ) := by
    have h_step_hyp_14074 : ∀ τ : Equiv.Perm (Fin 4), ¬ MatrixLinearExpansionNs D w (u ∘ τ) →
        ¬ MatrixLinearExpansionNs D w (u ∘ ⇑(τ * Equiv.swap 2 3 : Equiv.Perm (Fin 4))) := by
      intro τ h hN
      have e : u ∘ ⇑(τ * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) = (u ∘ τ) ∘ Equiv.swap 2 3 := rfl
      rw [e] at hN
      exact h (combinatorics_graph_prop_lem_1612 D w (u ∘ τ) (h_step_hyp_21870 τ) (h_step_hyp_31774 τ) hN)
    have n0 : ¬ MatrixLinearExpansionNs D w (u ∘ (1 : Equiv.Perm (Fin 4))) := by
      have := hnn 0
      rwa [combinatorics_graph_eq_lem_6050] at this
    have n1 : ¬ MatrixLinearExpansionNs D w (u ∘ Equiv.swap 1 2) := by rw [← t1]; exact hnn 1
    have polynomial_rings_not_lem_24 : ¬ MatrixLinearExpansionNs D w (u ∘ Equiv.swap 1 3) := by rw [← t2]; exact hnn 2
    rcases hcases σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n0
    · have := h_step_hyp_14074 1 n0
      rwa [one_mul] at this
    · exact n1
    · exact h_step_hyp_14074 _ n1
    · exact polynomial_rings_not_lem_24
    · exact h_step_hyp_14074 _ polynomial_rings_not_lem_24
  have h_eq_hyp_8902 : (u ∘ σ) 0 = u 0 := by simp [hσ]
  have h_le_hyp_206 : E' = complexAnalyticDef_2 D δ q (u ∘ σ) / u 0 := by
    rcases h_exp_le_hyp_114 with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd hN h_le_hyp_10342
    · rw [h, h_eq_hyp_8902]
    · rw [h_eq_hyp_8902, combinatorics_graph_eq_lem_4110] at h
      exact absurd h0 (ne_of_lt h)
  have WittSubspaceNs1172 : w (sum_eq_lem_32 D δ q (-u 1 / u 3) (-u 2 / u 3) - sum_eq_lem_32 D δ q (-u 1 / u 2) (-u 3 / u 2)) ≤
      w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    rw [Valuation.map_sub_swap]
    exact combinatorics_graph_le_lem_338 hA D u hu w δ q h2 hap hfr (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)
  have SchemesCurvesNs650 : w (sum_eq_lem_32 D δ q (-u 1 / u 3) (-u 2 / u 3) - sum_eq_lem_32 D δ q (-u 2 / u 1) (-u 3 / u 1)) ≤
      w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    rw [Valuation.map_sub_swap, combinatorics_graph_eq_lem_6132 D δ q (-u 1 / u 3),
      combinatorics_graph_eq_lem_1256 D w δ (-u 1 / u 3)]
    exact combinatorics_graph_le_lem_338 hA D u hu w δ q h2 hap hfr (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have witt_subspace_eq_zero_lem_174 : w (0 : F) ≤ w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    rw [Valuation.map_zero]; exact zero_le
  have hdiff : w (complexAnalyticDef_2 D δ q u - complexAnalyticDef_2 D δ q (u ∘ σ)) ≤
      w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    have sumDef_264 : ∀ τ : Equiv.Perm (Fin 4), complexAnalyticDef_2 D δ q (u ∘ τ) =
        sum_eq_lem_32 D δ q (-u (τ 1) / u (τ 3)) (-u (τ 2) / u (τ 3)) := fun τ => rfl
    have h_log_height_hyp_38 : complexAnalyticDef_2 D δ q u = sum_eq_lem_32 D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
    rw [sumDef_264 σ, h_log_height_hyp_38]
    rcases hcases σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Equiv.Perm.one_apply, sub_self]; exact witt_subspace_eq_zero_lem_174
    · rw [show (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 1 by decide,
        show (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
        show (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 by decide]
      exact WittSubspaceNs1172
    · rw [show (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
        show (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
        show (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 3 = 3 by decide,
        combinatorics_graph_eq_lem_6132 D δ q (-u 2 / u 3), sub_self]
      exact witt_subspace_eq_zero_lem_174
    · rw [show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
        show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
        show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide]
      exact SchemesCurvesNs650
    · rw [show (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
        show (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 2 = 2 by decide,
        show (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide,
        combinatorics_graph_eq_lem_6132 D δ q (-u 3 / u 1)]
      exact SchemesCurvesNs650
    · rw [show (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
        show (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
        show (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 by decide,
        combinatorics_graph_eq_lem_6132 D δ q (-u 3 / u 2)]
      exact WittSubspaceNs1172
  have hd' : E - E' = (complexAnalyticDef_2 D δ q u - complexAnalyticDef_2 D δ q (u ∘ σ)) / u 0 := by rw [h_step_hyp_4904, h_le_hyp_206, sub_div]
  have abs_sum_le_lem_246 : (coreArithmeticDef_2112 i u) 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have h_step_hyp_37704 : norm_le_lem w (coreArithmeticDef_2112 i u) = norm_le_lem w u := combinatorics_graph_eq_lem_4110 w u _
  have h_step_hyp_52362 : tensor_liouville_eq_lem D w (coreArithmeticDef_2112 i u) = tensor_liouville_eq_lem D w u := combinatorics_graph_eq_lem_5428 D w u _
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ k, (coreArithmeticDef_2112 i u) k = ∏ k, u k := Equiv.prod_comp _ u
  have hz := combinatorics_graph_le_lem_1620 D w δ (coreArithmeticDef_2112 i u) (h_step_hyp_21870 _) (h_step_hyp_31774 _) (by rw [abs_sum_le_lem_246, h_step_hyp_37704]; exact h0)
    (hnn i) (by rw [h_step_hyp_52362]; exact hi)
  have hG := prod_le_lem_264 D w δ (coreArithmeticDef_2112 i u) (h_step_hyp_21870 _) hz.2.1 hz.2.2
  rw [mvpoly_poly_tot_deg_le_lem_206, h_step_hyp_37704] at hG
  rw [hd']
  refine combinatorics_graph_le_of_prod_lem w u _ val_fld_4070 h0 hdiff ?_ hG hz.1
  refine (combinatorics_graph_le_lem_780 D w δ hap ht (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)).trans ?_
  have key : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases key i with rfl | rfl | rfl
  · show _ ≤ max (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3))) (max (w (artinGaloisDef_26 D (u 1 / u 2)))
      (max (w (artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3)))))
    exact max_le_max le_rfl (le_max_right _ _)
  · show _ ≤ max (w (combinatoricsGraphDef_306 D δ (u 2 / u 3) (u 1 / u 3))) (max (w (artinGaloisDef_26 D (u 2 / u 1)))
      (max (w (artinGaloisDef_26 D (u 2 / u 3))) (w (artinGaloisDef_26 D (u 1 / u 3)))))
    rw [combinatorics_graph_eq_lem_6036 D δ (u 2 / u 3), Valuation.map_neg, max_comm (w (artinGaloisDef_26 D (u 2 / u 3)))]
    exact max_le_max le_rfl (le_max_right _ _)
  · show _ ≤ max (w (combinatoricsGraphDef_306 D δ (u 3 / u 1) (u 2 / u 1))) (max (w (artinGaloisDef_26 D (u 3 / u 2)))
      (max (w (artinGaloisDef_26 D (u 3 / u 1))) (w (artinGaloisDef_26 D (u 2 / u 1)))))
    have hk : u 1 / u 3 * (u 3 / u 1) = 1 := by
      rw [div_mul_div_comm, mul_comm (u 3) (u 1), div_self (mul_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3))]
    have hhk : u 2 / u 3 * (u 3 / u 1) = u 2 / u 1 := by
      rw [div_mul_div_comm, mul_comm (u 3) (u 1), mul_div_mul_right _ _ (coeff_ne_zero_of_val_lem 3)]
    have hj := combinatorics_graph_le_lem_736 D w δ hap ht (div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3))
      (div_ne_zero (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)) (div_ne_zero (coeff_ne_zero_of_val_lem 3) (coeff_ne_zero_of_val_lem 1)) hk
    rw [hhk] at hj
    have core_arithmetic_le_lem_6556 : w (artinGaloisDef_26 D (u 1 / u 3)) = w (artinGaloisDef_26 D (u 3 / u 1)) := by
      rw [combinatorics_graph_eq_lem_2294 D (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3), Valuation.map_neg]
    have h_step_hyp_26716 : w (artinGaloisDef_26 D (u 2 / u 3)) ≤ max (w (artinGaloisDef_26 D (u 2 / u 1))) (w (artinGaloisDef_26 D (u 3 / u 1))) := by
      have e := combinatorics_graph_eq_lem_3070 D (div_ne_zero (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 1)) (div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3))
      rw [show u 2 / u 1 * (u 1 / u 3) = u 2 / u 3 by
        rw [div_mul_div_comm, mul_comm (u 2) (u 1), mul_div_mul_left _ _ (coeff_ne_zero_of_val_lem 1)]] at e
      rw [e, ← core_arithmetic_le_lem_6556]
      exact Valuation.map_add w _ _
    set MvpolyPolyStruct30 := max (w (combinatoricsGraphDef_306 D δ (u 3 / u 1) (u 2 / u 1))) (max (w (artinGaloisDef_26 D (u 3 / u 2)))
      (max (w (artinGaloisDef_26 D (u 3 / u 1))) (w (artinGaloisDef_26 D (u 2 / u 1)))))
    have matrix_eq_zero_lem_168 : w (combinatoricsGraphDef_306 D δ (u 3 / u 1) (u 2 / u 1)) ≤ MvpolyPolyStruct30 := le_max_left _ _
    have h31 : w (artinGaloisDef_26 D (u 3 / u 1)) ≤ MvpolyPolyStruct30 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h21 : w (artinGaloisDef_26 D (u 2 / u 1)) ≤ MvpolyPolyStruct30 :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h13 : w (artinGaloisDef_26 D (u 1 / u 3)) ≤ MvpolyPolyStruct30 := core_arithmetic_le_lem_6556 ▸ h31
    have h23 : w (artinGaloisDef_26 D (u 2 / u 3)) ≤ MvpolyPolyStruct30 := h_step_hyp_26716.trans (max_le h21 h31)
    exact max_le (hj.trans (max_le matrix_eq_zero_lem_168 (max_le h13 h23))) (max_le h13 h23)


theorem combinatorics_graph_eq_lem_2656 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) :
    artinGaloisDef_26 D (a / c) = D a / a - D c / c := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_5672 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : a + b + c + d = 0) (hD : D a + D b + D c + D d = 0) :
    (a + b) * artinGaloisDef_26 D (a / c) = b * artinGaloisDef_26 D (a / b) - d * artinGaloisDef_26 D (d / c) := by
  rw [combinatorics_graph_eq_lem_2656 D ha hc, combinatorics_graph_eq_lem_2656 D ha hb, combinatorics_graph_eq_lem_2656 D hd hc]
  field_simp
  linear_combination (a * c) * hD - (a * D c) * hs

theorem combinatorics_graph_le_lem_364 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hs : a + b + c + d = 0) (hab : a + b ≠ 0) (M : Γ)
    (hM : w (a + b) = M) (haM : w a ≤ M) (h_step_hyp_49306 : w b ≤ M) (hcM : w c ≤ M) (h_dvd_hyp_248 : w d ≤ M) :
    w (a * c * artinGaloisDef_26 D (a / c) ^ 7) ≤
      max (w (a * b * artinGaloisDef_26 D (a / b) ^ 7)) (w (c * d * artinGaloisDef_26 D (c / d) ^ 7)) := by
  have hD : D a + D b + D c + D d = 0 := by
    rw [← map_add, ← map_add, ← map_add, hs, map_zero]
  have coreArithmeticDef_2274 := congrArg w (combinatorics_graph_eq_lem_5672 D ha hb hc hd hs hD)
  have prop_fld_1538 : 0 < M := by rw [← hM]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hab)
  have key : M * w (artinGaloisDef_26 D (a / c)) ≤ max (w b * w (artinGaloisDef_26 D (a / b))) (w d * w (artinGaloisDef_26 D (d / c))) := by
    rw [← hM, ← Valuation.map_mul, coreArithmeticDef_2274, ← Valuation.map_mul, ← Valuation.map_mul]
    exact Valuation.map_sub _ _ _
  have IsConvexMeasureExistsPred82 : w (artinGaloisDef_26 D (c / d)) = w (artinGaloisDef_26 D (d / c)) := by
    rw [combinatorics_graph_eq_lem_2656 D hc hd, combinatorics_graph_eq_lem_2656 D hd hc, ← Valuation.map_neg]
    congr 1
    ring
  have e : ∀ x y z : F, w (x * y * z ^ 7) = w x * w y * w z ^ 7 := fun x y z => by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
  rw [e, e, e, IsConvexMeasureExistsPred82]
  refine le_of_mul_le_mul_right (a := M ^ 7) ?_ (pow_pos prop_fld_1538 7)
  rcases le_max_iff.1 key with h | h
  · calc w a * w c * w (artinGaloisDef_26 D (a / c)) ^ 7 * M ^ 7
          = w a * w c * (M * w (artinGaloisDef_26 D (a / c))) ^ 7 := by
            rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a * w c * (w b * w (artinGaloisDef_26 D (a / b))) ^ 7 := by gcongr
      _ = w a * w b * w (artinGaloisDef_26 D (a / b)) ^ 7 * (w c * w b ^ 6) := by
            rw [mul_pow, pow_succ' (w b) 6]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a * w b * w (artinGaloisDef_26 D (a / b)) ^ 7 * (M * M ^ 6) := by gcongr
      _ ≤ max (w a * w b * w (artinGaloisDef_26 D (a / b)) ^ 7) (w c * w d * w (artinGaloisDef_26 D (d / c)) ^ 7) * M ^ 7 := by
        rw [← pow_succ']
        gcongr
        exact le_max_left _ _
  · calc w a * w c * w (artinGaloisDef_26 D (a / c)) ^ 7 * M ^ 7
          = w a * w c * (M * w (artinGaloisDef_26 D (a / c))) ^ 7 := by
            rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a * w c * (w d * w (artinGaloisDef_26 D (d / c))) ^ 7 := by gcongr
      _ = w c * w d * w (artinGaloisDef_26 D (d / c)) ^ 7 * (w a * w d ^ 6) := by
            rw [mul_pow, pow_succ' (w d) 6]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w c * w d * w (artinGaloisDef_26 D (d / c)) ^ 7 * (M * M ^ 6) := by gcongr
      _ ≤ max (w a * w b * w (artinGaloisDef_26 D (a / b)) ^ 7) (w c * w d * w (artinGaloisDef_26 D (d / c)) ^ 7) * M ^ 7 := by
        rw [← pow_succ']
        gcongr
        exact le_max_right _ _

theorem combinatorics_graph_eq_lem_6254 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    w (b * a * artinGaloisDef_26 D (b / a) ^ 7) = w (a * b * artinGaloisDef_26 D (a / b) ^ 7) := by
  have h : b * a * artinGaloisDef_26 D (b / a) ^ 7 = -(a * b * artinGaloisDef_26 D (a / b) ^ 7) := by
    rw [combinatorics_graph_eq_lem_2656 D hb ha, combinatorics_graph_eq_lem_2656 D ha hb]
    ring
  rw [h, Valuation.map_neg]

theorem combinatorics_graph_eq_lem_3196 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : ∀ i, v i ≠ 0)
    (i j : Fin 4) : pp D w v j i = pp D w v i j := by
  unfold Arithmetic2.LevelSeven.pp
  rw [combinatorics_graph_eq_lem_6254 D w (core_arithmetic_eq_lem_15176 i) (core_arithmetic_eq_lem_15176 j)]

theorem combinatorics_graph_eq_zero_lem_78 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : ∀ i, v i ≠ 0)
    (i : Fin 4) : pp D w v i i = 0 := by
  unfold Arithmetic2.LevelSeven.pp artinGaloisDef_26
  simp [div_self (core_arithmetic_eq_lem_15176 i)]

theorem combinatorics_graph_le_lem_2630 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D v)
    (hM : w (v 0 + v 1) = norm_le_lem w v) : tensor_liouville_eq_lem D w v ≤ polynomial_rings_eq_lem_2 D w v := by
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by rw [← core_arithmetic_eq_lem_15176.eq, Fin.sum_univ_four]
  have hM' : w (v 2 + v 3) = norm_le_lem w v := by
    rw [show v 2 + v 3 = -(v 0 + v 1) by linear_combination hs, Valuation.map_neg, hM]
  have hle := combinatorics_graph_le_lem_174 w v
  have coeff_ne_zero_of_val_lem := core_arithmetic_eq_lem_15176.ne
  have cr : ∀ a b c d : Fin 4, v a + v b + v c + v d = 0 → v a + v b ≠ 0 →
      w (v a + v b) = norm_le_lem w v → pp D w v a c ≤ max (pp D w v a b) (pp D w v c d) := by
    intro a b c d hs' hab h_step_hyp_24486
    unfold Arithmetic2.LevelSeven.pp
    have := combinatorics_graph_le_lem_364 D w (coeff_ne_zero_of_val_lem a) (coeff_ne_zero_of_val_lem b) (coeff_ne_zero_of_val_lem c) (coeff_ne_zero_of_val_lem d) hs' hab _ h_step_hyp_24486
      (hle a) (hle b) (hle c) (hle d)
    have val_iff_lem_160 : ∀ x y n : Γ, x ≤ y → x / n ≤ y / n := fun x y n h => by
      rw [div_eq_mul_inv, div_eq_mul_inv]; gcongr
    rcases le_max_iff.1 this with h | h
    · exact le_max_of_le_left (val_iff_lem_160 _ _ _ h)
    · exact le_max_of_le_right (val_iff_lem_160 _ _ _ h)
  have witt_subspace_lt_lem_56 : pp D w v 0 1 ≤ polynomial_rings_eq_lem_2 D w v := le_max_left _ _
  have h_le_hyp_14884 : pp D w v 2 3 ≤ polynomial_rings_eq_lem_2 D w v := le_max_right _ _
  have h_eq_hyp_1038 : pp D w v 1 0 ≤ polynomial_rings_eq_lem_2 D w v := (combinatorics_graph_eq_lem_3196 D w v coeff_ne_zero_of_val_lem 0 1).le.trans witt_subspace_lt_lem_56
  have h_le_hyp_15220 : pp D w v 3 2 ≤ polynomial_rings_eq_lem_2 D w v := (combinatorics_graph_eq_lem_3196 D w v coeff_ne_zero_of_val_lem 2 3).le.trans h_le_hyp_14884
  have h_ne_zero_hyp_360 : v 0 + v 1 ≠ 0 := core_arithmetic_eq_lem_15176.off 0 1 (by decide)
  have core_arithmetic_le_lem_2474 : v 1 + v 0 ≠ 0 := core_arithmetic_eq_lem_15176.off 1 0 (by decide)
  have h_step_hyp_26716 : v 2 + v 3 ≠ 0 := core_arithmetic_eq_lem_15176.off 2 3 (by decide)
  have h_ne_zero_hyp_176 : v 3 + v 2 ≠ 0 := core_arithmetic_eq_lem_15176.off 3 2 (by decide)
  have val_fld_5118 : w (v 1 + v 0) = norm_le_lem w v := by rw [add_comm]; exact hM
  have prop_fld_1600 : w (v 3 + v 2) = norm_le_lem w v := by rw [add_comm]; exact hM'
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (le_of_eq (combinatorics_graph_eq_zero_lem_78 D w v coeff_ne_zero_of_val_lem _)).trans zero_le
    | exact witt_subspace_lt_lem_56 | exact h_eq_hyp_1038 | exact h_le_hyp_14884 | exact h_le_hyp_15220
    | exact (cr 0 1 2 3 (by linear_combination hs) h_ne_zero_hyp_360 hM).trans (max_le witt_subspace_lt_lem_56 h_le_hyp_14884)
    | exact (cr 0 1 3 2 (by linear_combination hs) h_ne_zero_hyp_360 hM).trans (max_le witt_subspace_lt_lem_56 h_le_hyp_15220)
    | exact (cr 1 0 2 3 (by linear_combination hs) core_arithmetic_le_lem_2474 val_fld_5118).trans (max_le h_eq_hyp_1038 h_le_hyp_14884)
    | exact (cr 1 0 3 2 (by linear_combination hs) core_arithmetic_le_lem_2474 val_fld_5118).trans (max_le h_eq_hyp_1038 h_le_hyp_15220)
    | exact (cr 2 3 0 1 (by linear_combination hs) h_step_hyp_26716 hM').trans (max_le h_le_hyp_14884 witt_subspace_lt_lem_56)
    | exact (cr 2 3 1 0 (by linear_combination hs) h_step_hyp_26716 hM').trans (max_le h_le_hyp_14884 h_eq_hyp_1038)
    | exact (cr 3 2 0 1 (by linear_combination hs) h_ne_zero_hyp_176 prop_fld_1600).trans (max_le h_le_hyp_15220 witt_subspace_lt_lem_56)
    | exact (cr 3 2 1 0 (by linear_combination hs) h_ne_zero_hyp_176 prop_fld_1600).trans (max_le h_le_hyp_15220 h_eq_hyp_1038)

theorem combinatorics_graph_eq_zero_lem_348 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ = 1 ∨ σ = Equiv.swap 2 3 ∨
    ((σ 1 = 2 ∨ σ 1 = 3) ∧ (σ 2 = 1 ∨ σ 3 = 1)) := by
  decide

namespace CombinatoricsGraphNs852

theorem combinatorics_graph_le_lem_670 {F : Type} [Field F] (w : Valuation F Γ) (x y c : F) (hc : c ≠ 0)
    (h : w (x * c) ≤ w (y * c)) : w x ≤ w y := by
  rw [map_mul, map_mul] at h
  exact (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc))).1 h

theorem combinatorics_graph_ne_zero_lem_228 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) :
    (∀ g h, combinatoricsGraphDef_306 D δ h g = -combinatoricsGraphDef_306 D δ g h) ∧ (∀ g, combinatoricsGraphDef_306 D δ g g = 0) ∧
    (∀ g g' h, g ≠ 0 → g' ≠ 0 → h ≠ 0 →
      w (combinatoricsGraphDef_306 D δ (g * g') h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g' h) ≤ w (artinGaloisDef_26 D h)) ∧
    (∀ h, h ≠ 0 → w (combinatoricsGraphDef_306 D δ (-1) h) ≤ w (artinGaloisDef_26 D h)) ∧
    (∀ g h, g ≠ 0 → h ≠ 0 → w g ≤ 1 →
      w ((1 + g) * combinatoricsGraphDef_306 D δ (1 + g) h - g * combinatoricsGraphDef_306 D δ g h) ≤ w (artinGaloisDef_26 D h)) := by
  obtain ⟨matrix_linear_le_lem_250, hmul, -⟩ := hap
  simp only [Nat.cast_ofNat] at matrix_linear_le_lem_250 hmul
  have h0 : δ 0 = 0 := by
    have := matrix_linear_le_lem_250 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg,
      le_zero_iff, Valuation.zero_iff] at this
    exact this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by rw [add_neg_cancel, h0]; ring
    rw [e]
    refine Valuation.map_sub_le _ ?_ h1
    rw [Valuation.map_neg]
    refine (matrix_linear_le_lem_250 1 (-1)).trans ?_
    simp [Valuation.map_neg]
  have hneg : ∀ h, h ≠ 0 → w (combinatoricsGraphDef_306 D δ (-1) h) ≤ w (artinGaloisDef_26 D h) := by
    intro h hh
    refine combinatorics_graph_le_lem_670 w _ _ 2 h2 ?_
    have e : combinatoricsGraphDef_306 D δ (-1) h * 2 = -δ (-1) * artinGaloisDef_26 D h := by
      simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, Derivation.map_neg, Derivation.map_one_eq_zero, neg_zero]
      field_simp
      ring
    rw [e, map_mul, map_mul, Valuation.map_neg, mul_comm (w (artinGaloisDef_26 D h))]
    exact mul_le_mul' hm1 le_rfl
  refine ⟨fun g h => ?_, fun g => ?_, fun g g' h hg hg' hh => ?_, hneg, fun g h hg hh hw => ?_⟩
  · simp only [combinatoricsGraphDef_306, symbol]
    ring
  · simp [combinatoricsGraphDef_306, symbol]
  · refine combinatorics_graph_le_lem_670 w _ _ (2 * (g * g')) (mul_ne_zero h2 (mul_ne_zero hg hg')) ?_
    have e : (combinatoricsGraphDef_306 D δ (g * g') h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g' h) * (2 * (g * g')) =
        artinGaloisDef_26 D h * (δ (g * g') - g * δ g' - g' * δ g) := by
      simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e, map_mul, map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, map_mul]
    exact hmul g g'
  · by_cases hg1 : 1 + g = 0
    · have eg : g = -1 := by linear_combination hg1
      rw [hg1, zero_mul, zero_sub, eg, neg_one_mul, neg_neg]
      exact hneg h hh
    · refine combinatorics_graph_le_lem_670 w _ _ 2 h2 ?_
      have e : ((1 + g) * combinatoricsGraphDef_306 D δ (1 + g) h - g * combinatoricsGraphDef_306 D δ g h) * 2 =
          (δ (1 + g) - δ g) * artinGaloisDef_26 D h := by
        simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, Derivation.map_add, Derivation.map_one_eq_zero, zero_add]
        field_simp
        ring
      rw [e, map_mul, map_mul, mul_comm (w (artinGaloisDef_26 D h))]
      refine mul_le_mul' ?_ le_rfl
      have e2 : δ (1 + g) - δ g = (δ (1 + g) - δ 1 - δ g) + δ 1 := by ring
      rw [e2]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ h1)
      refine (matrix_linear_le_lem_250 1 g).trans ?_
      rw [map_one, max_eq_left hw, mul_one]

theorem combinatorics_graph_le_lem_638 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) (g h k : F)
    (hh : h ≠ 0) (hk : k ≠ 0) (hhk : h + k ≠ 0) :
    w ((h + k) * combinatoricsGraphDef_306 D δ (h + k) g - h * combinatoricsGraphDef_306 D δ h g - k * combinatoricsGraphDef_306 D δ k g) ≤
      max (w h) (w k) * w (artinGaloisDef_26 D g) := by
  obtain ⟨matrix_linear_le_lem_250, -, -⟩ := hap
  simp only [Nat.cast_ofNat] at matrix_linear_le_lem_250
  by_cases hg : g = 0
  · subst hg
    simp [combinatoricsGraphDef_306, symbol, artinGaloisDef_26]
  have e : ((h + k) * combinatoricsGraphDef_306 D δ (h + k) g - h * combinatoricsGraphDef_306 D δ h g - k * combinatoricsGraphDef_306 D δ k g) * 2 =
      (δ (h + k) - δ h - δ k) * artinGaloisDef_26 D g := by
    simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, Derivation.map_add]
    field_simp
    ring
  refine (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 h2))).1 ?_
  rw [← map_mul, e, map_mul]
  calc w (δ (h + k) - δ h - δ k) * w (artinGaloisDef_26 D g) ≤ w 2 * max (w h) (w k) * w (artinGaloisDef_26 D g) :=
        mul_le_mul' (matrix_linear_le_lem_250 h k) le_rfl
    _ = max (w h) (w k) * w (artinGaloisDef_26 D g) * w 2 := by
        rw [mul_comm (w 2), mul_assoc, mul_assoc, mul_comm (w 2)]

theorem combinatorics_graph_ne_zero_lem_216 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) :
    (∀ h, h ≠ 0 → w (combinatoricsGraphDef_306 D δ 1 h) ≤ w (artinGaloisDef_26 D h)) ∧
    (∀ g h, g ≠ 0 → h ≠ 0 → w (combinatoricsGraphDef_306 D δ g⁻¹ h + combinatoricsGraphDef_306 D δ g h) ≤ w (artinGaloisDef_26 D h)) ∧
    (∀ x y, x ≠ 0 → y ≠ 0 →
      w (combinatoricsGraphDef_306 D δ x y - combinatoricsGraphDef_306 D δ (1 / y) (x / y)) ≤ max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) := by
  obtain ⟨hanti, ideal_mem_lem_130, hmul, -, -⟩ := combinatorics_graph_ne_zero_lem_228 D w δ hap h2
  obtain ⟨-, hmul', -⟩ := hap
  simp only [Nat.cast_ofNat] at hmul'
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul' 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have c1 : ∀ h, h ≠ 0 → w (combinatoricsGraphDef_306 D δ 1 h) ≤ w (artinGaloisDef_26 D h) := by
    intro h hh
    refine combinatorics_graph_le_lem_670 w _ _ 2 h2 ?_
    have e : combinatoricsGraphDef_306 D δ 1 h * 2 = δ 1 * artinGaloisDef_26 D h := by
      simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, Derivation.map_one_eq_zero]
      field_simp
      ring
    rw [e, map_mul, map_mul, mul_comm (w (artinGaloisDef_26 D h))]
    exact mul_le_mul' h1 le_rfl
  have c2 : ∀ g h, g ≠ 0 → h ≠ 0 → w (combinatoricsGraphDef_306 D δ g⁻¹ h + combinatoricsGraphDef_306 D δ g h) ≤ w (artinGaloisDef_26 D h) := by
    intro g h hg hh
    have hm := hmul g g⁻¹ h hg (inv_ne_zero hg) hh
    rw [mul_inv_cancel₀ hg] at hm
    have e : combinatoricsGraphDef_306 D δ g⁻¹ h + combinatoricsGraphDef_306 D δ g h =
        combinatoricsGraphDef_306 D δ 1 h - (combinatoricsGraphDef_306 D δ 1 h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g⁻¹ h) := by ring
    rw [e]
    exact Valuation.map_sub_le _ (c1 h hh) hm
  have h_ne_zero_hyp_42 : ∀ y, y ≠ 0 → w (artinGaloisDef_26 D y⁻¹) = w (artinGaloisDef_26 D y) := by
    intro y hy
    have e := combinatorics_graph_eq_lem_2656 D (one_ne_zero : (1 : F) ≠ 0) hy
    rw [one_div, Derivation.map_one_eq_zero, zero_div, zero_sub] at e
    rw [e, Valuation.map_neg]
    rfl
  refine ⟨c1, c2, fun x y hx hy => ?_⟩
  have hyi : y⁻¹ ≠ 0 := inv_ne_zero hy
  have hA := hmul x y⁻¹ y⁻¹ hx hyi hyi
  rw [h_ne_zero_hyp_42 y hy] at hA
  have hB := c2 y x hy hx
  have e : combinatoricsGraphDef_306 D δ x y - combinatoricsGraphDef_306 D δ (1 / y) (x / y) =
      (combinatoricsGraphDef_306 D δ (x * y⁻¹) y⁻¹ - combinatoricsGraphDef_306 D δ x y⁻¹ - combinatoricsGraphDef_306 D δ y⁻¹ y⁻¹) - (combinatoricsGraphDef_306 D δ y⁻¹ x + combinatoricsGraphDef_306 D δ y x) := by
    rw [one_div, div_eq_mul_inv]
    linear_combination (-1 : F) * hanti (x * y⁻¹) y⁻¹ + hanti y⁻¹ x + hanti x y + ideal_mem_lem_130 y⁻¹
  rw [e]
  exact Valuation.map_sub_le _ (hA.trans (le_max_right _ _)) (hB.trans (le_max_left _ _))

theorem combinatorics_graph_eq_lem_5198 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : combinatoricsGraphDef_306 D δ h g = -combinatoricsGraphDef_306 D δ g h := by
  simp only [combinatoricsGraphDef_306, symbol]
  rw [mul_comm h g]
  ring

theorem combinatorics_graph_eq_lem_3560 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : artinGaloisDef_26 D g⁻¹ = -artinGaloisDef_26 D g := by
  simp only [artinGaloisDef_26]
  rw [D.leibniz_inv, smul_eq_mul]
  field_simp

theorem combinatorics_graph_ne_zero_lem_140 (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
  rwa [map_ofNat, map_zero] at h

theorem combinatorics_graph_le_lem_1450 {F : Type} [Field F] (w : Valuation F Γ) (δ q : F → F)
    (hfr : CombinatoricsGraphStruct30 w δ q) (g x : F) (hg : g ≠ 0) : w (q g / g ^ 2 * x) ≤ w x := by
  rw [map_mul, map_div₀, map_pow]
  have hpos : (0 : Γ) < w g ^ 2 := pow_pos ((Valuation.pos_iff w).2 hg) 2
  have h1 : w (q g) / w g ^ 2 ≤ 1 := div_le_one_of_le₀ (hfr.bound g) (le_of_lt hpos)
  calc w (q g) / w g ^ 2 * w x ≤ 1 * w x := mul_le_mul' h1 le_rfl
    _ = w x := one_mul _

theorem combinatorics_graph_ne_zero_lem_502 : CoreArithmeticNs134 → Val fun {_ F} _ _ _ D _ w δ q =>
    (∀ g h : F, sum_eq_lem_32 D δ q g h = sum_eq_lem_32 D δ q h g) ∧
    (∀ g h : F, g ≠ 0 → h ≠ 0 → w (sum_eq_lem_32 D δ q g h) ≤ size D w δ g h ^ 2) ∧
    (∀ h : F, h ≠ 0 → w (sum_eq_lem_32 D δ q 1 h) ≤ w 2 * w (artinGaloisDef_26 D h) ^ 2) ∧
    (∀ g h : F, g ≠ 0 → h ≠ 0 →
      w (sum_eq_lem_32 D δ q g⁻¹ h + sum_eq_lem_32 D δ q g h) ≤ w 2 * size D w δ g h ^ 2) := by
  intro hL K F _ _ _ _ _ D u hu w δ q core_arithmetic_exists_lem_718 hap hfr
  have h2 : (2 : F) ≠ 0 := combinatorics_graph_ne_zero_lem_140 K F
  obtain ⟨hA1, hA2, -⟩ := combinatorics_graph_ne_zero_lem_216 D w δ hap h2
  have h_step_hyp_28838 := hL K F D u hu w δ q core_arithmetic_exists_lem_718 hap hfr
  have hom1 : artinGaloisDef_26 D (1 : F) = 0 := by simp [artinGaloisDef_26]
  have hsq : ∀ a b : Γ, a ≤ b → a ^ 2 ≤ b ^ 2 := fun a b hab => by
    rw [sq, sq]
    exact mul_le_mul' hab hab
  have matrix_linear_le_lem_796 : ∀ h : F, h ≠ 0 → w (sum_eq_lem_32 D δ q 1 h) ≤ w 2 * w (artinGaloisDef_26 D h) ^ 2 := by
    intro h hh
    have hs : size D w δ 1 h ≤ w (artinGaloisDef_26 D h) := by
      unfold size
      refine max_le (hA1 h hh) (max_le ?_ le_rfl)
      rw [hom1, map_zero]
      exact zero_le
    obtain ⟨hl, -⟩ := h_step_hyp_28838 1 h 1 one_ne_zero hh one_ne_zero
    rw [mul_one, max_self] at hl
    have e : sum_eq_lem_32 D δ q 1 h - sum_eq_lem_32 D δ q 1 h - sum_eq_lem_32 D δ q 1 h = -sum_eq_lem_32 D δ q 1 h := by ring
    rw [e, Valuation.map_neg] at hl
    exact hl.trans (mul_le_mul' le_rfl (hsq _ _ hs))
  refine ⟨?_, ?_, matrix_linear_le_lem_796, ?_⟩
  · intro g h
    simp only [sum_eq_lem_32]
    rw [combinatorics_graph_eq_lem_5198 D δ g h]
    ring
  · intro g h hg hh
    have hj : w (combinatoricsGraphDef_306 D δ g h) ≤ size D w δ g h := le_max_left _ _
    have hg' : w (artinGaloisDef_26 D g) ≤ size D w δ g h := (le_max_left _ _).trans (le_max_right _ _)
    have hh' : w (artinGaloisDef_26 D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
    unfold sum_eq_lem_32
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [map_pow]
      exact hsq _ _ hj
    · refine (combinatorics_graph_le_lem_1450 w δ q hfr g _ hg).trans ?_
      rw [map_pow]
      exact hsq _ _ hh'
    · refine (combinatorics_graph_le_lem_1450 w δ q hfr h _ hh).trans ?_
      rw [map_pow]
      exact hsq _ _ hg'
    · rw [map_mul, sq]
      exact mul_le_mul' hg' hh'
  · intro g h hg hh
    have hh' : w (artinGaloisDef_26 D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
    have log_height_finrank_log_le_lem_8 : size D w δ g⁻¹ h ≤ size D w δ g h := by
      unfold size
      refine max_le ?_ (max_le ?_ (le_max_right _ _ |>.trans (le_max_right _ _)))
      · have e : combinatoricsGraphDef_306 D δ g⁻¹ h = (combinatoricsGraphDef_306 D δ g⁻¹ h + combinatoricsGraphDef_306 D δ g h) - combinatoricsGraphDef_306 D δ g h := by ring
        rw [e]
        exact Valuation.map_sub_le w ((hA2 g h hg hh).trans
          ((le_max_right _ _).trans (le_max_right _ _))) (le_max_left _ _)
      · rw [combinatorics_graph_eq_lem_3560 D g hg, Valuation.map_neg]
        exact (le_max_left _ _).trans (le_max_right _ _)
    obtain ⟨hl, -⟩ := h_step_hyp_28838 g h g⁻¹ hg hh (inv_ne_zero hg)
    rw [mul_inv_cancel₀ hg, max_eq_left log_height_finrank_log_le_lem_8] at hl
    have e : sum_eq_lem_32 D δ q g⁻¹ h + sum_eq_lem_32 D δ q g h =
        sum_eq_lem_32 D δ q 1 h - (sum_eq_lem_32 D δ q 1 h - sum_eq_lem_32 D δ q g h - sum_eq_lem_32 D δ q g⁻¹ h) := by ring
    rw [e]
    exact Valuation.map_sub_le w
      ((matrix_linear_le_lem_796 h hh).trans (mul_le_mul' le_rfl (hsq _ _ hh'))) hl

theorem combinatorics_graph_ne_zero_lem_388 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) (x y : F)
    (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : w x < 1) (hy1 : w y < 1)
    (hb : w (x + y) = max (w x) (w y)) :
    x + y ≠ 0 ∧ 1 + (x + y) ≠ 0 ∧ w (1 + (x + y)) = 1 ∧
    w (artinGaloisDef_26 D (x + y)) ≤ max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) ∧
    w (artinGaloisDef_26 D (1 + (x + y))) ≤ max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) ∧
    w (combinatoricsGraphDef_306 D δ x (x + y)) ≤ max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) ∧
    w (combinatoricsGraphDef_306 D δ y (x + y)) ≤ max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) ∧
    w (combinatoricsGraphDef_306 D δ x (1 + (x + y))) ≤ max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) ∧
    w (combinatoricsGraphDef_306 D δ y (1 + (x + y))) ≤ max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) := by
  obtain ⟨matrix_linear_ne_zero_lem_686, ideal_mem_lem_130, -, -, hshift⟩ := combinatorics_graph_ne_zero_lem_228 D w δ hap h2
  have h_step_hyp_31540 : w (combinatoricsGraphDef_306 D δ x y) ≤ max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) :=
    le_max_left _ _
  have h_step_hyp_48178 : w (artinGaloisDef_26 D x) ≤ max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) :=
    le_max_of_le_right (le_max_left _ _)
  have h_step_hyp_10622 : w (artinGaloisDef_26 D y) ≤ max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) :=
    le_max_of_le_right (le_max_right _ _)
  generalize max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) = M at h_step_hyp_31540 h_step_hyp_48178 h_step_hyp_10622 ⊢
  have hxpos : 0 < w x := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hx)
  have h_lt_hyp_1746 : 0 < w (x + y) := by rw [hb]; exact lt_max_of_lt_left hxpos
  have polynomial_rings_eq_lem_496 : x + y ≠ 0 := (Valuation.ne_zero_iff w).1 h_lt_hyp_1746.ne'
  have hb1 : w (x + y) < 1 := by rw [hb]; exact max_lt hx1 hy1
  have hxb : w x ≤ w (x + y) := by rw [hb]; exact le_max_left _ _
  have hyb : w y ≤ w (x + y) := by rw [hb]; exact le_max_right _ _
  have hP : w (1 + (x + y)) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left w (by rwa [map_one]), map_one]
  have hP0 : 1 + (x + y) ≠ 0 := (Valuation.ne_zero_iff w).1 (by rw [hP]; exact one_ne_zero)
  have cancel : ∀ t : Γ, w (x + y) * t ≤ w (x + y) * M → t ≤ M := fun t h =>
    (mul_le_mul_iff_of_pos_left h_lt_hyp_1746).1 h
  have h_eq_hyp_9796 : w (artinGaloisDef_26 D (x + y)) ≤ M := by
    have e1 : (x + y) * artinGaloisDef_26 D (x + y) = x * artinGaloisDef_26 D x + y * artinGaloisDef_26 D y := by
      simp only [artinGaloisDef_26]
      rw [map_add D x y]
      field_simp
    apply cancel
    rw [← Valuation.map_mul, e1]
    refine Valuation.map_add_le w ?_ ?_
    · rw [Valuation.map_mul]; exact mul_le_mul' hxb h_step_hyp_48178
    · rw [Valuation.map_mul]; exact mul_le_mul' hyb h_step_hyp_10622
  have h_step_hyp_32656 : w (artinGaloisDef_26 D (1 + (x + y))) ≤ M := by
    have e2 : (1 + (x + y)) * artinGaloisDef_26 D (1 + (x + y)) = (x + y) * artinGaloisDef_26 D (x + y) := by
      simp only [artinGaloisDef_26]
      rw [map_add D 1 (x + y), Derivation.map_one_eq_zero, zero_add]
      field_simp
    have h3 := congrArg w e2
    rw [Valuation.map_mul w (1 + (x + y)), hP, one_mul, Valuation.map_mul] at h3
    rw [h3]
    calc w (x + y) * w (artinGaloisDef_26 D (x + y)) ≤ 1 * M := mul_le_mul' hb1.le h_eq_hyp_9796
      _ = M := one_mul M
  have h_step_hyp_15650 : ∀ g, g ≠ 0 → w (artinGaloisDef_26 D g) ≤ M → w (x * combinatoricsGraphDef_306 D δ x g) ≤ w (x + y) * M →
      w (y * combinatoricsGraphDef_306 D δ y g) ≤ w (x + y) * M → w (combinatoricsGraphDef_306 D δ (x + y) g) ≤ M := by
    intro g hg h_le_hyp_15442 h1 h3
    apply cancel
    rw [← Valuation.map_mul]
    have s := combinatorics_graph_le_lem_638 D w δ hap h2 g x y hx hy polynomial_rings_eq_lem_496
    rw [← hb] at s
    have e : (x + y) * combinatoricsGraphDef_306 D δ (x + y) g = ((x + y) * combinatoricsGraphDef_306 D δ (x + y) g - x * combinatoricsGraphDef_306 D δ x g -
        y * combinatoricsGraphDef_306 D δ y g) + x * combinatoricsGraphDef_306 D δ x g + y * combinatoricsGraphDef_306 D δ y g := by ring
    rw [e]
    refine Valuation.map_add_le w (Valuation.map_add_le w (s.trans ?_) h1) h3
    exact mul_le_mul' le_rfl h_le_hyp_15442
  have h_step_hyp_23778 : w (combinatoricsGraphDef_306 D δ (x + y) x) ≤ M := by
    refine h_step_hyp_15650 x hx h_step_hyp_48178 ?_ ?_
    · rw [ideal_mem_lem_130 x, mul_zero, map_zero]; exact zero_le
    · rw [matrix_linear_ne_zero_lem_686 x y, Valuation.map_mul, Valuation.map_neg]; exact mul_le_mul' hyb h_step_hyp_31540
  have h_step_hyp_25262 : w (combinatoricsGraphDef_306 D δ (x + y) y) ≤ M := by
    refine h_step_hyp_15650 y hy h_step_hyp_10622 ?_ ?_
    · rw [Valuation.map_mul]; exact mul_le_mul' hxb h_step_hyp_31540
    · rw [ideal_mem_lem_130 y, mul_zero, map_zero]; exact zero_le
  have h_step_hyp_2880 : ∀ g, g ≠ 0 → w (artinGaloisDef_26 D g) ≤ M → w (combinatoricsGraphDef_306 D δ (x + y) g) ≤ M →
      w (combinatoricsGraphDef_306 D δ (1 + (x + y)) g) ≤ M := by
    intro g hg h_le_hyp_15442 hbg
    have s := hshift (x + y) g polynomial_rings_eq_lem_496 hg hb1.le
    have e : (1 + (x + y)) * combinatoricsGraphDef_306 D δ (1 + (x + y)) g = ((1 + (x + y)) * combinatoricsGraphDef_306 D δ (1 + (x + y)) g -
        (x + y) * combinatoricsGraphDef_306 D δ (x + y) g) + (x + y) * combinatoricsGraphDef_306 D δ (x + y) g := by ring
    have h3 := congrArg w e
    rw [Valuation.map_mul w (1 + (x + y)), hP, one_mul] at h3
    rw [h3]
    refine Valuation.map_add_le w (s.trans h_le_hyp_15442) ?_
    rw [Valuation.map_mul]
    calc w (x + y) * w (combinatoricsGraphDef_306 D δ (x + y) g) ≤ 1 * M := mul_le_mul' hb1.le hbg
      _ = M := one_mul M
  refine ⟨polynomial_rings_eq_lem_496, hP0, hP, h_eq_hyp_9796, h_step_hyp_32656, ?_, ?_, ?_, ?_⟩
  · rw [matrix_linear_ne_zero_lem_686 (x + y) x, Valuation.map_neg]; exact h_step_hyp_23778
  · rw [matrix_linear_ne_zero_lem_686 (x + y) y, Valuation.map_neg]; exact h_step_hyp_25262
  · rw [matrix_linear_ne_zero_lem_686 (1 + (x + y)) x, Valuation.map_neg]; exact h_step_hyp_2880 x hx h_step_hyp_48178 h_step_hyp_23778
  · rw [matrix_linear_ne_zero_lem_686 (1 + (x + y)) y, Valuation.map_neg]; exact h_step_hyp_2880 y hy h_step_hyp_10622 h_step_hyp_25262

theorem combinatorics_graph_ne_zero_lem_506 : CoreArithmeticNs134 → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y : F, x ≠ 0 → y ≠ 0 →
    w (sum_eq_lem_32 D δ q (-y) (-x) - (sum_eq_lem_32 D δ q x y + artinGaloisDef_26 D x ^ 2 + artinGaloisDef_26 D y ^ 2)) ≤
      w 2 * max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q core_arithmetic_exists_lem_718 hap hfr x y hx hy
  have hL' := hL K F D u hu w δ q core_arithmetic_exists_lem_718 hap hfr
  have h2 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at this
  obtain ⟨halt, -, hmul, hneg, -⟩ := combinatorics_graph_ne_zero_lem_228 D w δ hap h2
  set M := max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) with hM
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hnx : -x ≠ 0 := neg_ne_zero.2 hx
  have hom : artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := by simp only [artinGaloisDef_26, map_neg, neg_div_neg_eq]
  have hom1 : artinGaloisDef_26 D (-1 : F) = 0 := by simp [artinGaloisDef_26]
  have h_step_hyp_31540 : w (combinatoricsGraphDef_306 D δ x y) ≤ M := le_max_left _ _
  have h_step_hyp_48178 : w (artinGaloisDef_26 D x) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h_step_hyp_10622 : w (artinGaloisDef_26 D y) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hsym : ∀ g h : F, sum_eq_lem_32 D δ q g h = sum_eq_lem_32 D δ q h g := by
    intro g h
    simp only [sum_eq_lem_32]
    rw [halt g h]
    ring
  have h_step_hyp_34420 : w (combinatoricsGraphDef_306 D δ (-x) y) ≤ M := by
    have e : combinatoricsGraphDef_306 D δ (-x) y = (combinatoricsGraphDef_306 D δ ((-1) * x) y - combinatoricsGraphDef_306 D δ (-1) y - combinatoricsGraphDef_306 D δ x y) +
        combinatoricsGraphDef_306 D δ (-1) y + combinatoricsGraphDef_306 D δ x y := by rw [neg_one_mul]; ring
    rw [e]
    refine (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) h_step_hyp_31540)
    · exact (hmul (-1) x y hm1 hx hy).trans h_step_hyp_10622
    · exact (hneg y hy).trans h_step_hyp_10622
  have s1 : size D w δ (-1) (-x) ≤ M := by
    refine max_le ((hneg (-x) hnx).trans ?_) (max_le ?_ ?_)
    · rw [hom]; exact h_step_hyp_48178
    · rw [hom1, map_zero]; exact zero_le
    · rw [hom]; exact h_step_hyp_48178
  have s2 : size D w δ y (-x) ≤ M := by
    refine max_le ?_ (max_le h_step_hyp_10622 ?_)
    · rw [halt (-x) y, Valuation.map_neg]; exact h_step_hyp_34420
    · rw [hom]; exact h_step_hyp_48178
  have witt_subspace_eq_lem_2272 : size D w δ (-1) y ≤ M := by
    refine max_le ((hneg y hy).trans h_step_hyp_10622) (max_le ?_ h_step_hyp_10622)
    rw [hom1, map_zero]; exact zero_le
  have witt_subspace_eq_lem_3180 : size D w δ x y ≤ M := le_rfl
  have e1 := (hL' (-1) (-x) y hm1 hnx hy).1
  have e2 := (hL' (-1) (-x) y hm1 hnx hy).2.1
  have matrix_linear_eq_lem_9940 := (hL' (-1) y x hm1 hy hx).1
  have matrix_linear_eq_lem_662 := (hL' (-1) y x hm1 hy hx).2.1
  have mvpoly_poly_eq_lem_1986 : w (sum_eq_lem_32 D δ q ((-1) * y) (-x) - sum_eq_lem_32 D δ q (-1) (-x) - sum_eq_lem_32 D δ q y (-x)) ≤
      w 2 * M ^ 2 := e1.trans (by gcongr; exact max_le s1 s2)
  have polynomial_rings_eq_lem_4406 : w (sum_eq_lem_32 D δ q (-1) (-x) - artinGaloisDef_26 D (-x) ^ 2) ≤ w 2 * M ^ 2 := by
    refine e2.trans ?_
    rw [hom]
    gcongr
  have polynomial_rings_eq_lem_3516 : w (sum_eq_lem_32 D δ q ((-1) * x) y - sum_eq_lem_32 D δ q (-1) y - sum_eq_lem_32 D δ q x y) ≤ w 2 * M ^ 2 :=
    matrix_linear_eq_lem_9940.trans (by gcongr; exact max_le witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180)
  have polynomial_rings_exists_lem_690 : w (sum_eq_lem_32 D δ q (-1) y - artinGaloisDef_26 D y ^ 2) ≤ w 2 * M ^ 2 := matrix_linear_eq_lem_662.trans (by gcongr)
  have key : sum_eq_lem_32 D δ q (-y) (-x) - (sum_eq_lem_32 D δ q x y + artinGaloisDef_26 D x ^ 2 + artinGaloisDef_26 D y ^ 2) =
      ((sum_eq_lem_32 D δ q ((-1) * y) (-x) - sum_eq_lem_32 D δ q (-1) (-x) - sum_eq_lem_32 D δ q y (-x)) +
        (sum_eq_lem_32 D δ q (-1) (-x) - artinGaloisDef_26 D (-x) ^ 2)) +
      ((sum_eq_lem_32 D δ q ((-1) * x) y - sum_eq_lem_32 D δ q (-1) y - sum_eq_lem_32 D δ q x y) +
        (sum_eq_lem_32 D δ q (-1) y - artinGaloisDef_26 D y ^ 2)) := by
    rw [neg_one_mul, neg_one_mul, hom, hsym y (-x)]
    ring
  rw [key]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406) (Valuation.map_add_le _ polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690)

theorem combinatorics_graph_eq_lem_3586 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : artinGaloisDef_26 D g⁻¹ = -artinGaloisDef_26 D g := by
  simp only [artinGaloisDef_26, Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_414 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    artinGaloisDef_26 D (g * h) = artinGaloisDef_26 D g + artinGaloisDef_26 D h := by
  simp only [artinGaloisDef_26, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_ne_zero_lem_496 : CoreArithmeticNs134 → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y : F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x + y) = max (w x) (w y) →
    w (sum_eq_lem_32 D δ q (y / (1 + (x + y))) (x / (1 + (x + y))) - (sum_eq_lem_32 D δ q x y -
      sum_eq_lem_32 D δ q x (1 + (x + y)) - sum_eq_lem_32 D δ q y (1 + (x + y)) + artinGaloisDef_26 D (1 + (x + y)) ^ 2)) ≤
      w 2 * max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y hx hy hx1 hy1 hb
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  obtain ⟨-, hP0, -, -, h_step_hyp_32656, -, -, h_step_hyp_56168, h_step_hyp_35816⟩ :=
    combinatorics_graph_ne_zero_lem_388 D w δ hap h_ne_zero_hyp_556 x y hx hy hx1 hy1 hb
  obtain ⟨hanti, ideal_mem_lem_130, matrix_linear_le_lem_250, -, -⟩ := combinatorics_graph_ne_zero_lem_228 D w δ hap h_ne_zero_hyp_556
  obtain ⟨-, hinv, -⟩ := combinatorics_graph_ne_zero_lem_216 D w δ hap h_ne_zero_hyp_556
  obtain ⟨hsym, -, -, h_step_hyp_31584⟩ := combinatorics_graph_ne_zero_lem_502 hL K F D u hu w δ q h2 hap hfr
  have hL' := hL K F D u hu w δ q h2 hap hfr
  rw [div_eq_mul_inv, div_eq_mul_inv]
  set P := 1 + (x + y) with h_step_hyp_50862
  set M := max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) with hM
  have hPi : P⁻¹ ≠ 0 := inv_ne_zero hP0
  have h_ne_zero_hyp_1288 : x * P⁻¹ ≠ 0 := mul_ne_zero hx hPi
  have h_step_hyp_14278 : w (artinGaloisDef_26 D x) ≤ M := le_max_of_le_right (le_max_left _ _)
  have h_le_hyp_8346 : w (artinGaloisDef_26 D y) ≤ M := le_max_of_le_right (le_max_right _ _)
  have h_step_hyp_24074 : w (combinatoricsGraphDef_306 D δ x y) ≤ M := le_max_left _ _
  have h_step_hyp_44416 : w (artinGaloisDef_26 D P⁻¹) ≤ M := by
    rw [combinatorics_graph_eq_lem_3586 D P hP0, Valuation.map_neg]
    exact h_step_hyp_32656
  have h_step_hyp_52474 : w (artinGaloisDef_26 D (x * P⁻¹)) ≤ M := by
    rw [combinatorics_graph_eq_lem_414 D x P⁻¹ hx hPi]
    exact Valuation.map_add_le _ h_step_hyp_14278 h_step_hyp_44416
  have h_step_hyp_8680 : w (combinatoricsGraphDef_306 D δ P y) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact h_step_hyp_35816
  have h_step_hyp_6446 : w (combinatoricsGraphDef_306 D δ P x) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact h_step_hyp_56168
  have h_step_hyp_4416 : w (combinatoricsGraphDef_306 D δ P⁻¹ y) ≤ M := by
    have e : combinatoricsGraphDef_306 D δ P⁻¹ y = (combinatoricsGraphDef_306 D δ P⁻¹ y + combinatoricsGraphDef_306 D δ P y) - combinatoricsGraphDef_306 D δ P y := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((hinv P y hP0 hy).trans h_le_hyp_8346) h_step_hyp_8680
  have h_step_hyp_47174 : w (combinatoricsGraphDef_306 D δ P⁻¹ x) ≤ M := by
    have e : combinatoricsGraphDef_306 D δ P⁻¹ x = (combinatoricsGraphDef_306 D δ P⁻¹ x + combinatoricsGraphDef_306 D δ P x) - combinatoricsGraphDef_306 D δ P x := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((hinv P x hP0 hx).trans h_step_hyp_14278) h_step_hyp_6446
  have h_step_hyp_14530 : w (combinatoricsGraphDef_306 D δ x P⁻¹) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact h_step_hyp_47174
  have h_step_hyp_61728 : w (combinatoricsGraphDef_306 D δ P⁻¹ P⁻¹) ≤ M := by
    rw [ideal_mem_lem_130, map_zero]
    exact zero_le
  have h_step_hyp_36984 : w (combinatoricsGraphDef_306 D δ (x * P⁻¹) y) ≤ M := by
    have e : combinatoricsGraphDef_306 D δ (x * P⁻¹) y = (combinatoricsGraphDef_306 D δ (x * P⁻¹) y - combinatoricsGraphDef_306 D δ x y - combinatoricsGraphDef_306 D δ P⁻¹ y) +
        combinatoricsGraphDef_306 D δ x y + combinatoricsGraphDef_306 D δ P⁻¹ y := by ring
    rw [e]
    exact Valuation.map_add_le _
      (Valuation.map_add_le _ ((matrix_linear_le_lem_250 x P⁻¹ y hx hPi hy).trans h_le_hyp_8346) h_step_hyp_24074) h_step_hyp_4416
  have h_step_hyp_62128 : w (combinatoricsGraphDef_306 D δ y (x * P⁻¹)) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact h_step_hyp_36984
  have h_step_hyp_15232 : w (combinatoricsGraphDef_306 D δ (x * P⁻¹) P⁻¹) ≤ M := by
    have e : combinatoricsGraphDef_306 D δ (x * P⁻¹) P⁻¹ = (combinatoricsGraphDef_306 D δ (x * P⁻¹) P⁻¹ - combinatoricsGraphDef_306 D δ x P⁻¹ - combinatoricsGraphDef_306 D δ P⁻¹ P⁻¹) +
        combinatoricsGraphDef_306 D δ x P⁻¹ + combinatoricsGraphDef_306 D δ P⁻¹ P⁻¹ := by ring
    rw [e]
    exact Valuation.map_add_le _
      (Valuation.map_add_le _ ((matrix_linear_le_lem_250 x P⁻¹ P⁻¹ hx hPi hPi).trans h_step_hyp_44416) h_step_hyp_14530) h_step_hyp_61728
  have h_step_hyp_51570 : w (combinatoricsGraphDef_306 D δ P⁻¹ (x * P⁻¹)) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact h_step_hyp_15232
  have log_height_finrank_log_le_lem_8 : ∀ g h : F, w (combinatoricsGraphDef_306 D δ g h) ≤ M → w (artinGaloisDef_26 D g) ≤ M → w (artinGaloisDef_26 D h) ≤ M →
      size D w δ g h ≤ M := fun g h a b c => max_le a (max_le b c)
  have hsq : ∀ a b : Γ, a ≤ M → b ≤ M → w 2 * max a b ^ 2 ≤ w 2 * M ^ 2 :=
    fun a b ha hb => mul_le_mul' le_rfl (pow_le_pow_left' (max_le ha hb) 2)
  have mvpoly_poly_eq_lem_1986 := ((hL' y (x * P⁻¹) P⁻¹ hy h_ne_zero_hyp_1288 hPi).1).trans
    (hsq _ _ (log_height_finrank_log_le_lem_8 _ _ h_step_hyp_62128 h_le_hyp_8346 h_step_hyp_52474) (log_height_finrank_log_le_lem_8 _ _ h_step_hyp_51570 h_step_hyp_44416 h_step_hyp_52474))
  have polynomial_rings_eq_lem_4406 := ((hL' x y P⁻¹ hx hy hPi).1).trans
    (hsq _ _ (log_height_finrank_log_le_lem_8 _ _ h_step_hyp_24074 h_step_hyp_14278 h_le_hyp_8346) (log_height_finrank_log_le_lem_8 _ _ h_step_hyp_4416 h_step_hyp_44416 h_le_hyp_8346))
  have polynomial_rings_eq_lem_3516 := ((hL' x P⁻¹ P⁻¹ hx hPi hPi).1).trans
    (hsq _ _ (log_height_finrank_log_le_lem_8 _ _ h_step_hyp_14530 h_step_hyp_14278 h_step_hyp_44416) (log_height_finrank_log_le_lem_8 _ _ h_step_hyp_61728 h_step_hyp_44416 h_step_hyp_44416))
  have polynomial_rings_exists_lem_690 := (h_step_hyp_31584 P y hP0 hy).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (log_height_finrank_log_le_lem_8 _ _ h_step_hyp_8680 h_step_hyp_32656 h_le_hyp_8346) 2))
  have core_arithmetic_le_lem_4402 := (h_step_hyp_31584 P x hP0 hx).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (log_height_finrank_log_le_lem_8 _ _ h_step_hyp_6446 h_step_hyp_32656 h_step_hyp_14278) 2))
  have val_fld_2500 := ((hL' P⁻¹ P⁻¹ P⁻¹ hPi hPi hPi).2.2.1).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' h_step_hyp_44416 2))
  have matrix_linear_le_lem_1054 : artinGaloisDef_26 D P⁻¹ ^ 2 = artinGaloisDef_26 D P ^ 2 := by rw [combinatorics_graph_eq_lem_3586 D P hP0, neg_sq]
  have key : sum_eq_lem_32 D δ q (y * P⁻¹) (x * P⁻¹) -
      (sum_eq_lem_32 D δ q x y - sum_eq_lem_32 D δ q x P - sum_eq_lem_32 D δ q y P + artinGaloisDef_26 D P ^ 2) =
      (sum_eq_lem_32 D δ q (y * P⁻¹) (x * P⁻¹) - sum_eq_lem_32 D δ q y (x * P⁻¹) - sum_eq_lem_32 D δ q P⁻¹ (x * P⁻¹)) +
      (sum_eq_lem_32 D δ q (x * P⁻¹) y - sum_eq_lem_32 D δ q x y - sum_eq_lem_32 D δ q P⁻¹ y) +
      (sum_eq_lem_32 D δ q (x * P⁻¹) P⁻¹ - sum_eq_lem_32 D δ q x P⁻¹ - sum_eq_lem_32 D δ q P⁻¹ P⁻¹) +
      (sum_eq_lem_32 D δ q P⁻¹ y + sum_eq_lem_32 D δ q P y) + (sum_eq_lem_32 D δ q P⁻¹ x + sum_eq_lem_32 D δ q P x) +
      (sum_eq_lem_32 D δ q P⁻¹ P⁻¹ - artinGaloisDef_26 D P⁻¹ ^ 2) := by
    linear_combination hsym y (x * P⁻¹) + hsym P⁻¹ (x * P⁻¹) + hsym x P⁻¹ - hsym P y -
      hsym P x + matrix_linear_le_lem_1054
  rw [key]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (Valuation.map_add_le _ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406) polynomial_rings_eq_lem_3516) polynomial_rings_exists_lem_690) core_arithmetic_le_lem_4402) val_fld_2500

theorem combinatorics_graph_prop_lem_778 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (h2 : (2 : F) ≠ 0)
    (L1 : ∀ g h g' : F, g ≠ 0 → h ≠ 0 → g' ≠ 0 →
      w (sum_eq_lem_32 D δ q (g * g') h - sum_eq_lem_32 D δ q g h - sum_eq_lem_32 D δ q g' h) ≤
        w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2)
    (ConvexMeasureNs386 : ∀ g h : F, g ≠ 0 → h ≠ 0 → w h ≤ 1 → w (1 + h) = 1 →
      w ((1 + h) ^ 2 * sum_eq_lem_32 D δ q g (1 + h) - h ^ 2 * sum_eq_lem_32 D δ q g h -
        h * artinGaloisDef_26 D g * (artinGaloisDef_26 D h - artinGaloisDef_26 D g)) ≤
        w 2 * max (w (combinatoricsGraphDef_306 D δ g (1 + h))) (w (artinGaloisDef_26 D g)) * w (artinGaloisDef_26 D g))
    (h_step_hyp_11954 : ∀ g h : F, g ≠ 0 → h ≠ 0 → w (sum_eq_lem_32 D δ q g h) ≤ size D w δ g h ^ 2)
    (h_step_hyp_14986 : ∀ g h : F, g ≠ 0 → h ≠ 0 →
      w (sum_eq_lem_32 D δ q g⁻¹ h + sum_eq_lem_32 D δ q g h) ≤ w 2 * size D w δ g h ^ 2)
    (IsSubmoduleAbsIffPred6 : ∀ g h : F, g ≠ 0 → h ≠ 0 → w (combinatoricsGraphDef_306 D δ g⁻¹ h + combinatoricsGraphDef_306 D δ g h) ≤ w (artinGaloisDef_26 D h))
    (g x y : F) (hg : g ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0)
    (hyx : w y ≤ w x) (hb : w (x + y) = w x) :
    w ((x + y) ^ 2 * sum_eq_lem_32 D δ q g (x + y) - x ^ 2 * sum_eq_lem_32 D δ q g x -
      y ^ 2 * sum_eq_lem_32 D δ q g y - x * y * artinGaloisDef_26 D g * (artinGaloisDef_26 D x + artinGaloisDef_26 D y + artinGaloisDef_26 D g)) ≤
      w 2 * w x ^ 2 * max (max (w (combinatoricsGraphDef_306 D δ g x)) (w (combinatoricsGraphDef_306 D δ g y)))
        (max (w (artinGaloisDef_26 D g)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y)))) ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = max (max (w (combinatoricsGraphDef_306 D δ g x)) (w (combinatoricsGraphDef_306 D δ g y)))
      (max (w (artinGaloisDef_26 D g)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y)))) := ⟨_, rfl⟩
  rw [← hS]
  have sjx : w (combinatoricsGraphDef_306 D δ g x) ≤ S := hS ▸ le_max_of_le_left (le_max_left _ _)
  have h_step_hyp_53146 : w (combinatoricsGraphDef_306 D δ g y) ≤ S := hS ▸ le_max_of_le_left (le_max_right _ _)
  have h_step_hyp_56814 : w (artinGaloisDef_26 D g) ≤ S := hS ▸ le_max_of_le_right (le_max_left _ _)
  have h_step_hyp_54220 : w (artinGaloisDef_26 D x) ≤ S := hS ▸ le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have h_step_hyp_32726 : w (artinGaloisDef_26 D y) ≤ S := hS ▸ le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have anti : ∀ a b : F, combinatoricsGraphDef_306 D δ a b = -combinatoricsGraphDef_306 D δ b a := fun a b => by
    unfold combinatoricsGraphDef_306 symbol
    ring
  have sym : ∀ a b : F, sum_eq_lem_32 D δ q a b = sum_eq_lem_32 D δ q b a := fun a b => by
    unfold sum_eq_lem_32
    rw [anti a b]
    ring
  have h_step_hyp_226 : ∀ a b : F, w (combinatoricsGraphDef_306 D δ a b) = w (combinatoricsGraphDef_306 D δ b a) := fun a b => by
    rw [anti, Valuation.map_neg]
  obtain ⟨-, -, schemes_curves_eq_lem_2586, -, h_step_hyp_48032⟩ := combinatorics_graph_ne_zero_lem_228 D w δ hap h2
  obtain ⟨t, ht⟩ : ∃ t, t = y * x⁻¹ := ⟨_, rfl⟩
  have polynomial_rings_le_lem_1006 : y = x * t := by
    rw [ht]
    field_simp
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    rw [ht]
    exact mul_ne_zero hy (inv_ne_zero hx)
  have hx0 : 0 < w x := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx)
  have hxt : x * (1 + t) = x + y := by
    rw [polynomial_rings_le_lem_1006]
    ring
  have h1t : 1 + t ≠ 0 := by
    intro h
    apply hxy
    rw [← hxt, h, mul_zero]
  have wt : w t ≤ 1 := by
    have h : w x * w t ≤ w x * 1 := by
      rw [← map_mul, ← polynomial_rings_le_lem_1006, mul_one]
      exact hyx
    exact le_of_mul_le_mul_left h hx0
  have h_step_hyp_52912 : w (1 + t) = 1 := by
    have h : w x * w (1 + t) = w x * 1 := by
      rw [← map_mul, hxt, hb, mul_one]
    exact mul_left_cancel₀ (ne_of_gt hx0) h
  have h_exists_hyp_350 : artinGaloisDef_26 D t = artinGaloisDef_26 D y - artinGaloisDef_26 D x := by
    rw [ht, ← div_eq_mul_inv, combinatorics_graph_eq_lem_2656 D hy hx]
    rfl
  have oinv : artinGaloisDef_26 D x⁻¹ = -artinGaloisDef_26 D x := by
    rw [← one_div, combinatorics_graph_eq_lem_2656 D one_ne_zero hx, Derivation.map_one_eq_zero]
    unfold artinGaloisDef_26
    ring
  have h_step_hyp_33930 : w (artinGaloisDef_26 D t) ≤ S := by
    rw [h_exists_hyp_350]
    exact Valuation.map_sub_le _ h_step_hyp_32726 h_step_hyp_54220
  have h_step_hyp_9388 : w (artinGaloisDef_26 D (1 + t)) ≤ S := by
    have e : artinGaloisDef_26 D (1 + t) = t * artinGaloisDef_26 D t / (1 + t) := by
      unfold artinGaloisDef_26
      rw [map_add, Derivation.map_one_eq_zero, zero_add]
      field_simp
    rw [e, map_div₀, h_step_hyp_52912, div_one, map_mul]
    exact (mul_le_mul' wt h_step_hyp_33930).trans (one_mul S).le
  have h_step_hyp_38996 : w (combinatoricsGraphDef_306 D δ x⁻¹ g) ≤ S := by
    have e : combinatoricsGraphDef_306 D δ x⁻¹ g = (combinatoricsGraphDef_306 D δ x⁻¹ g + combinatoricsGraphDef_306 D δ x g) - combinatoricsGraphDef_306 D δ x g := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((IsSubmoduleAbsIffPred6 x g hx hg).trans h_step_hyp_56814) (by rw [h_step_hyp_226]; exact sjx)
  have h_step_hyp_19818 : w (combinatoricsGraphDef_306 D δ t g) ≤ S := by
    have e : combinatoricsGraphDef_306 D δ t g = (combinatoricsGraphDef_306 D δ (y * x⁻¹) g - combinatoricsGraphDef_306 D δ y g - combinatoricsGraphDef_306 D δ x⁻¹ g) +
        combinatoricsGraphDef_306 D δ y g + combinatoricsGraphDef_306 D δ x⁻¹ g := by
      rw [ht]
      ring
    rw [e]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) h_step_hyp_38996
    · exact (schemes_curves_eq_lem_2586 y x⁻¹ g hy (inv_ne_zero hx) hg).trans h_step_hyp_56814
    · rw [h_step_hyp_226]
      exact h_step_hyp_53146
  have h_step_hyp_54870 : w (combinatoricsGraphDef_306 D δ (1 + t) g) ≤ S := by
    have e : (1 + t) * combinatoricsGraphDef_306 D δ (1 + t) g =
        ((1 + t) * combinatoricsGraphDef_306 D δ (1 + t) g - t * combinatoricsGraphDef_306 D δ t g) + t * combinatoricsGraphDef_306 D δ t g := by ring
    have h := congrArg w e
    rw [map_mul, h_step_hyp_52912, one_mul] at h
    rw [h]
    refine Valuation.map_add_le _ ((h_step_hyp_48032 t g matrix_linear_exists_lem_1318 hg wt).trans h_step_hyp_56814) ?_
    rw [map_mul]
    exact (mul_le_mul' wt h_step_hyp_19818).trans (one_mul S).le
  have h_le_hyp_3228 : size D w δ x g ≤ S := max_le (by rw [h_step_hyp_226]; exact sjx) (max_le h_step_hyp_54220 h_step_hyp_56814)
  have h_step_hyp_3662 : size D w δ (1 + t) g ≤ S := max_le h_step_hyp_54870 (max_le h_step_hyp_9388 h_step_hyp_56814)
  have h_le_hyp_726 : size D w δ y g ≤ S := max_le (by rw [h_step_hyp_226]; exact h_step_hyp_53146) (max_le h_step_hyp_32726 h_step_hyp_56814)
  have artin_galois_iff_of_coprime_lem : size D w δ x⁻¹ g ≤ S :=
    max_le h_step_hyp_38996 (max_le (by rw [oinv, Valuation.map_neg]; exact h_step_hyp_54220) h_step_hyp_56814)
  have h_le_hyp_1444 : size D w δ g x ≤ S := max_le sjx (max_le h_step_hyp_56814 h_step_hyp_54220)
  have val_fld_2826 : w (sum_eq_lem_32 D δ q g (x + y) - sum_eq_lem_32 D δ q g x - sum_eq_lem_32 D δ q g (1 + t)) ≤
      w 2 * S ^ 2 := by
    have h := L1 x g (1 + t) hx hg h1t
    rw [hxt, sym (x + y) g, sym x g, sym (1 + t) g] at h
    refine h.trans ?_
    gcongr
    exact max_le h_le_hyp_3228 h_step_hyp_3662
  have val_fld_1674 : w ((1 + t) ^ 2 * sum_eq_lem_32 D δ q g (1 + t) - t ^ 2 * sum_eq_lem_32 D δ q g t -
      t * artinGaloisDef_26 D g * (artinGaloisDef_26 D y - artinGaloisDef_26 D x - artinGaloisDef_26 D g)) ≤ w 2 * S ^ 2 := by
    have h := ConvexMeasureNs386 g t hg matrix_linear_exists_lem_1318 wt h_step_hyp_52912
    rw [h_exists_hyp_350] at h
    refine h.trans ?_
    rw [sq, ← mul_assoc]
    gcongr
    exact max_le (by rw [h_step_hyp_226]; exact h_step_hyp_54870) h_step_hyp_56814
  have val_fld_2138 : w (sum_eq_lem_32 D δ q g t - sum_eq_lem_32 D δ q g y + sum_eq_lem_32 D δ q g x) ≤ w 2 * S ^ 2 := by
    have e : sum_eq_lem_32 D δ q g t - sum_eq_lem_32 D δ q g y + sum_eq_lem_32 D δ q g x =
        (sum_eq_lem_32 D δ q (y * x⁻¹) g - sum_eq_lem_32 D δ q y g - sum_eq_lem_32 D δ q x⁻¹ g) +
        (sum_eq_lem_32 D δ q x⁻¹ g + sum_eq_lem_32 D δ q x g) := by
      rw [sym (y * x⁻¹) g, sym y g, sym x⁻¹ g, sym x g, ht]
      ring
    rw [e]
    refine Valuation.map_add_le _ ((L1 y g x⁻¹ hy hg (inv_ne_zero hx)).trans ?_)
      ((h_step_hyp_14986 x g hx hg).trans ?_)
    · gcongr
      exact max_le h_le_hyp_726 artin_galois_iff_of_coprime_lem
    · gcongr
  have val_fld_2596 : w (sum_eq_lem_32 D δ q g x - artinGaloisDef_26 D g * artinGaloisDef_26 D x - artinGaloisDef_26 D g ^ 2) ≤ S ^ 2 := by
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · exact (h_step_hyp_11954 g x hg hx).trans (by gcongr)
    · rw [map_mul, sq]
      exact mul_le_mul' h_step_hyp_56814 h_step_hyp_54220
    · rw [map_pow]
      gcongr
  have key : (x + y) ^ 2 * sum_eq_lem_32 D δ q g (x + y) - x ^ 2 * sum_eq_lem_32 D δ q g x -
      y ^ 2 * sum_eq_lem_32 D δ q g y - x * y * artinGaloisDef_26 D g * (artinGaloisDef_26 D x + artinGaloisDef_26 D y + artinGaloisDef_26 D g) =
      (x + y) ^ 2 * (sum_eq_lem_32 D δ q g (x + y) - sum_eq_lem_32 D δ q g x - sum_eq_lem_32 D δ q g (1 + t)) +
      x ^ 2 * ((1 + t) ^ 2 * sum_eq_lem_32 D δ q g (1 + t) - t ^ 2 * sum_eq_lem_32 D δ q g t -
        t * artinGaloisDef_26 D g * (artinGaloisDef_26 D y - artinGaloisDef_26 D x - artinGaloisDef_26 D g)) +
      y ^ 2 * (sum_eq_lem_32 D δ q g t - sum_eq_lem_32 D δ q g y + sum_eq_lem_32 D δ q g x) +
      2 * x * y * (sum_eq_lem_32 D δ q g x - artinGaloisDef_26 D g * artinGaloisDef_26 D x - artinGaloisDef_26 D g ^ 2) := by
    linear_combination (sum_eq_lem_32 D δ q g (1 + t) * (2 * x + x * t + y) -
      sum_eq_lem_32 D δ q g t * (y + x * t) - x * artinGaloisDef_26 D g * (artinGaloisDef_26 D y - artinGaloisDef_26 D x - artinGaloisDef_26 D g)) * polynomial_rings_le_lem_1006
  rw [key]
  have ac : ∀ a : Γ, w x ^ 2 * (w 2 * a) = w 2 * w x ^ 2 * a := fun a => by
    rw [mul_left_comm, mul_assoc]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_mul, map_pow, hb, ← ac]
    exact mul_le_mul' le_rfl val_fld_2826
  · rw [map_mul, map_pow, ← ac]
    exact mul_le_mul' le_rfl val_fld_1674
  · rw [map_mul, map_pow, ← ac]
    exact mul_le_mul' (pow_le_pow_left' hyx 2) val_fld_2138
  · rw [map_mul, map_mul, map_mul, sq (w x), ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl hyx) val_fld_2596


theorem combinatorics_graph_ne_zero_lem_330 : CoreArithmeticNs134 → Val fun {_ F} _ _ _ D _ w δ q => ∀ g x y : F, g ≠ 0 → x ≠ 0 →
    y ≠ 0 → x + y ≠ 0 → w (x + y) = max (w x) (w y) →
    w ((x + y) ^ 2 * sum_eq_lem_32 D δ q g (x + y) - x ^ 2 * sum_eq_lem_32 D δ q g x - y ^ 2 * sum_eq_lem_32 D δ q g y -
      x * y * artinGaloisDef_26 D g * (artinGaloisDef_26 D x + artinGaloisDef_26 D y + artinGaloisDef_26 D g)) ≤
      w 2 * w (x + y) ^ 2 * max (max (w (combinatoricsGraphDef_306 D δ g x)) (w (combinatoricsGraphDef_306 D δ g y)))
        (max (w (artinGaloisDef_26 D g)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y)))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h_le_hyp_3960 hap hfr g x y hg hx hy hxy hb
  have h2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (_root_.map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have L := hL K F D u hu w δ q h_le_hyp_3960 hap hfr
  obtain ⟨-, h_step_hyp_11954, -, h_step_hyp_14986⟩ := combinatorics_graph_ne_zero_lem_502 hL K F D u hu w δ q h_le_hyp_3960 hap hfr
  obtain ⟨-, IsSubmoduleAbsIffPred6, -⟩ := combinatorics_graph_ne_zero_lem_216 D w δ hap h2
  have L1 := fun a b c (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) => (L a b c ha hb hc).1
  have ConvexMeasureNs386 := fun a b (ha : a ≠ 0) (hb : b ≠ 0) => (L a b a ha hb ha).2.2.2
  rcases le_total (w y) (w x) with hyx | hxy'
  · rw [hb, max_eq_left hyx]
    exact combinatorics_graph_prop_lem_778 D w δ q hap h2 L1 ConvexMeasureNs386 h_step_hyp_11954 h_step_hyp_14986 IsSubmoduleAbsIffPred6 g x y hg hx hy hxy hyx
      (hb.trans (max_eq_left hyx))
  · have h := combinatorics_graph_prop_lem_778 D w δ q hap h2 L1 ConvexMeasureNs386 h_step_hyp_11954 h_step_hyp_14986 IsSubmoduleAbsIffPred6 g y x hg hy hx
      (by rwa [add_comm]) hxy' (by rw [add_comm, hb, max_eq_right hxy'])
    rw [add_comm y x] at h
    rw [hb, max_eq_right hxy', max_comm (w (combinatoricsGraphDef_306 D δ g x)), max_comm (w (artinGaloisDef_26 D x))]
    refine le_of_eq_of_le ?_ h
    congr 1
    ring

theorem combinatorics_graph_ne_zero_lem_436 : CoreArithmeticNs134 → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y g : F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x + y) = max (w x) (w y) → (g = x ∨ g = y) →
    w ((1 + (x + y)) ^ 2 * sum_eq_lem_32 D δ q g (1 + (x + y)) - (x ^ 2 * sum_eq_lem_32 D δ q g x +
      y ^ 2 * sum_eq_lem_32 D δ q g y + x * y * artinGaloisDef_26 D g * (artinGaloisDef_26 D x + artinGaloisDef_26 D y + artinGaloisDef_26 D g)) -
      (x + y) * artinGaloisDef_26 D g * (artinGaloisDef_26 D (x + y) - artinGaloisDef_26 D g)) ≤
      w 2 * max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y g hx hy hx1 hy1 hb hg
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have h : (algebraMap K F) 2 ≠ 0 := (_root_.map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  obtain ⟨polynomial_rings_eq_lem_496, -, hP1, -, -, -, -, h_step_hyp_56168, h_step_hyp_35816⟩ :=
    combinatorics_graph_ne_zero_lem_388 D w δ hap h_ne_zero_hyp_556 x y hx hy hx1 hy1 hb
  obtain ⟨hanti, ideal_mem_lem_130, -⟩ := combinatorics_graph_ne_zero_lem_228 D w δ hap h_ne_zero_hyp_556
  set M := max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) with h_step_hyp_22732
  have h_step_hyp_48178 : w (artinGaloisDef_26 D x) ≤ M := le_max_of_le_right (le_max_left _ _)
  have h_step_hyp_10622 : w (artinGaloisDef_26 D y) ≤ M := le_max_of_le_right (le_max_right _ _)
  have h_step_hyp_31540 : w (combinatoricsGraphDef_306 D δ x y) ≤ M := le_max_left _ _
  have hg0 : g ≠ 0 := by rcases hg with rfl | rfl <;> assumption
  have h_le_hyp_15442 : w (artinGaloisDef_26 D g) ≤ M := by rcases hg with rfl | rfl <;> assumption
  have h_step_hyp_37160 : w (combinatoricsGraphDef_306 D δ g (1 + (x + y))) ≤ M := by rcases hg with rfl | rfl <;> assumption
  have hbw : w (x + y) ≤ 1 := hb ▸ max_le hx1.le hy1.le
  have hA := ((hL K F D u hu w δ q h2 hap hfr g (x + y) g hg0 polynomial_rings_eq_lem_496 hg0).2.2.2 hbw hP1).trans
    (show w 2 * max (w (combinatoricsGraphDef_306 D δ g (1 + (x + y)))) (w (artinGaloisDef_26 D g)) * w (artinGaloisDef_26 D g) ≤ w 2 * M ^ 2 by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul' (mul_le_mul' le_rfl (max_le h_step_hyp_37160 h_le_hyp_15442)) h_le_hyp_15442)
  have hS : max (max (w (combinatoricsGraphDef_306 D δ g x)) (w (combinatoricsGraphDef_306 D δ g y)))
      (max (w (artinGaloisDef_26 D g)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y)))) ≤ M := by
    refine max_le (max_le ?_ ?_) (max_le h_le_hyp_15442 (max_le h_step_hyp_48178 h_step_hyp_10622))
    · rcases hg with rfl | rfl
      · rw [ideal_mem_lem_130, map_zero]; exact zero_le
      · rw [hanti, Valuation.map_neg]; exact h_step_hyp_31540
    · rcases hg with rfl | rfl
      · exact h_step_hyp_31540
      · rw [ideal_mem_lem_130, map_zero]; exact zero_le
  have hB := (combinatorics_graph_ne_zero_lem_330 hL K F D u hu w δ q h2 hap hfr g x y hg0 hx hy polynomial_rings_eq_lem_496 hb).trans
    (show w 2 * w (x + y) ^ 2 * max (max (w (combinatoricsGraphDef_306 D δ g x)) (w (combinatoricsGraphDef_306 D δ g y)))
        (max (w (artinGaloisDef_26 D g)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y)))) ^ 2 ≤ w 2 * M ^ 2 by
      calc _ ≤ w 2 * 1 * M ^ 2 := by
            gcongr
            exact pow_le_one' hbw 2
        _ = w 2 * M ^ 2 := by rw [mul_one])
  have e : (1 + (x + y)) ^ 2 * sum_eq_lem_32 D δ q g (1 + (x + y)) - (x ^ 2 * sum_eq_lem_32 D δ q g x +
      y ^ 2 * sum_eq_lem_32 D δ q g y + x * y * artinGaloisDef_26 D g * (artinGaloisDef_26 D x + artinGaloisDef_26 D y + artinGaloisDef_26 D g)) -
      (x + y) * artinGaloisDef_26 D g * (artinGaloisDef_26 D (x + y) - artinGaloisDef_26 D g) =
      ((1 + (x + y)) ^ 2 * sum_eq_lem_32 D δ q g (1 + (x + y)) - (x + y) ^ 2 * sum_eq_lem_32 D δ q g (x + y) -
        (x + y) * artinGaloisDef_26 D g * (artinGaloisDef_26 D (x + y) - artinGaloisDef_26 D g)) +
      ((x + y) ^ 2 * sum_eq_lem_32 D δ q g (x + y) - x ^ 2 * sum_eq_lem_32 D δ q g x - y ^ 2 * sum_eq_lem_32 D δ q g y -
        x * y * artinGaloisDef_26 D g * (artinGaloisDef_26 D x + artinGaloisDef_26 D y + artinGaloisDef_26 D g)) := by ring
  show w _ ≤ w 2 * M ^ 2
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le hA hB)

theorem combinatorics_graph_eq_lem_2588 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) :
    artinGaloisDef_26 D (a / c) = artinGaloisDef_26 D a - artinGaloisDef_26 D c :=
  combinatorics_graph_eq_lem_2656 D ha hc

theorem combinatorics_graph_eq_lem_4650 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : artinGaloisDef_26 D (-g) = artinGaloisDef_26 D g := by
  unfold artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_eq_lem_2450 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : artinGaloisDef_26 D (1 / g) = -artinGaloisDef_26 D g := by
  rw [combinatorics_graph_eq_lem_2588 D one_ne_zero hg]
  unfold artinGaloisDef_26
  simp

theorem combinatorics_graph_eq_lem_5986 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : g * artinGaloisDef_26 D g = D g := by
  unfold artinGaloisDef_26
  field_simp

theorem combinatorics_graph_prop_lem_602 {F : Type} [Field F]
    (x y h_step_hyp_9448 h_step_hyp_62362 h_step_hyp_18344 h_step_hyp_2702 N PolynomialRingsNs1186 MatrixLinearNs1124 h_eq_hyp_314 h_step_hyp_5122 h_step_hyp_57786 h_step_hyp_37838 h_step_hyp_29926 : F)
    (hP : 1 + (x + y) ≠ 0) (hs : x + y ≠ 0)
    (h_step_hyp_32656 : (1 + (x + y)) * h_step_hyp_18344 = x * h_step_hyp_9448 + y * h_step_hyp_62362) (primeSpectrumIdealDef_6 : (x + y) * h_step_hyp_2702 = x * h_step_hyp_9448 + y * h_step_hyp_62362)
    (hyx : h_step_hyp_29926 = N) :
    x * PolynomialRingsNs1186 / (-(1 + (x + y))) ^ 2 + h_step_hyp_62362 * (h_step_hyp_9448 - h_step_hyp_62362 + h_step_hyp_18344) / -(1 + (x + y)) -
      (x * MatrixLinearNs1124 + (h_step_hyp_62362 - h_step_hyp_18344) * (h_step_hyp_9448 - h_step_hyp_62362 + -h_step_hyp_18344)) =
    -(2 * (h_step_hyp_62362 * (h_step_hyp_9448 - h_step_hyp_62362) * (1 + y) / (1 + (x + y)) ^ 2))
      - 2 * (x * (N * (x * y + x + y) - h_step_hyp_9448 ^ 2 * (x * y + 1) + h_step_hyp_9448 * h_step_hyp_62362 * (y + 2)
        - h_step_hyp_62362 ^ 2 * (x * y + y + 2)) / (1 + (x + y)) ^ 2)
      + x / (1 + (x + y)) ^ 2 * (PolynomialRingsNs1186 - (N + h_step_hyp_9448 ^ 2 + h_step_hyp_62362 ^ 2))
      - x * (MatrixLinearNs1124 - (N - h_step_hyp_57786 - h_step_hyp_37838 + h_step_hyp_18344 ^ 2))
      + x / (1 + (x + y)) ^ 2 * ((1 + (x + y)) ^ 2 * h_step_hyp_57786 - (x ^ 2 * h_eq_hyp_314 + y ^ 2 * N
        + x * y * h_step_hyp_9448 * (h_step_hyp_9448 + h_step_hyp_62362 + h_step_hyp_9448)) - (x + y) * h_step_hyp_9448 * (h_step_hyp_2702 - h_step_hyp_9448))
      + x / (1 + (x + y)) ^ 2 * ((1 + (x + y)) ^ 2 * h_step_hyp_37838 - (x ^ 2 * h_step_hyp_29926 + y ^ 2 * h_step_hyp_5122
        + x * y * h_step_hyp_62362 * (h_step_hyp_9448 + h_step_hyp_62362 + h_step_hyp_62362)) - (x + y) * h_step_hyp_62362 * (h_step_hyp_2702 - h_step_hyp_62362))
      + x ^ 3 / (1 + (x + y)) ^ 2 * (h_eq_hyp_314 - h_step_hyp_9448 ^ 2)
      + x * y ^ 2 / (1 + (x + y)) ^ 2 * (h_step_hyp_5122 - h_step_hyp_62362 ^ 2) := by
  have e1 : h_step_hyp_18344 = (x * h_step_hyp_9448 + y * h_step_hyp_62362) / (1 + (x + y)) := by
    rw [eq_div_iff hP]; linear_combination h_step_hyp_32656
  have e2 : h_step_hyp_2702 = (x * h_step_hyp_9448 + y * h_step_hyp_62362) / (x + y) := by
    rw [eq_div_iff hs]; linear_combination primeSpectrumIdealDef_6
  subst hyx
  rw [e1, e2]
  have hn : -(1 + (x + y)) ≠ 0 := neg_ne_zero.mpr hP
  field_simp
  ring

theorem combinatorics_graph_le_lem_1540 {a s e c m t : Γ} (ha : a ≤ s) (he : e ≤ c * m)
    (ht : c * (s * m) ≤ t) : a * e ≤ t :=
  calc a * e ≤ s * (c * m) := mul_le_mul' ha he
    _ = c * (s * m) := mul_left_comm _ _ _
    _ ≤ t := ht

theorem combinatorics_graph_ne_zero_lem_480 : CoreArithmeticNs134 → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y r : F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x + y) = max (w x) (w y) → 1 + x + y + r = 0 →
    w ((x * sum_eq_lem_32 D δ q (-y) (-x) / r ^ 2 + artinGaloisDef_26 D y * (artinGaloisDef_26 D (x / y) + artinGaloisDef_26 D r) / r) -
      (x * sum_eq_lem_32 D δ q (-y / r) (-x / r) + artinGaloisDef_26 D (y / r) * (artinGaloisDef_26 D (x / y) + artinGaloisDef_26 D (1 / r)))) ≤
      w 2 * max (w (artinGaloisDef_26 D y) * w (artinGaloisDef_26 D x - artinGaloisDef_26 D y)) (w x * max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) ^ 2) := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y r hx hy hx1 hy1 hb hr
  obtain ⟨hsym, hN, -, -⟩ := combinatorics_graph_ne_zero_lem_502 hL K F D u hu w δ q h2 hap hfr
  have hD := combinatorics_graph_ne_zero_lem_506 hL K F D u hu w δ q h2 hap hfr x y hx hy
  have hE := combinatorics_graph_ne_zero_lem_496 hL K F D u hu w δ q h2 hap hfr x y hx hy hx1 hy1 hb
  have h_ne_zero_hyp_1812 := combinatorics_graph_ne_zero_lem_436 hL K F D u hu w δ q h2 hap hfr x y x hx hy hx1 hy1 hb (Or.inl rfl)
  have h_tendsto_hyp_40 := combinatorics_graph_ne_zero_lem_436 hL K F D u hu w δ q h2 hap hfr x y y hx hy hx1 hy1 hb (Or.inr rfl)
  have h_step_hyp_30444 := (hL K F D u hu w δ q h2 hap hfr x x x hx hx hx).2.2.1
  have h_step_hyp_18690 := (hL K F D u hu w δ q h2 hap hfr y y y hy hy hy).2.2.1
  have hNM : w (sum_eq_lem_32 D δ q x y) ≤ max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) ^ 2 :=
    hN x y hx hy
  set M := max (w (combinatoricsGraphDef_306 D δ x y)) (max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y))) with hM
  have hxy1 : w (x + y) < 1 := by rw [hb]; exact max_lt hx1 hy1
  have hP1 : w (1 + (x + y)) = 1 := Valuation.map_one_add_of_lt w hxy1
  have hP0 : 1 + (x + y) ≠ 0 := fun h => by rw [h, map_zero] at hP1; exact zero_ne_one hP1
  have hs0 : x + y ≠ 0 := fun h => by
    rw [h, map_zero] at hb
    exact hx ((Valuation.zero_iff w).1
      (le_antisymm ((le_max_left (w x) (w y)).trans hb.symm.le) zero_le))
  obtain rfl : r = -(1 + (x + y)) := by linear_combination hr
  have h_mem_hyp_3346 : -(1 + (x + y)) ≠ 0 := neg_ne_zero.mpr hP0
  rw [neg_div_neg_eq y, neg_div_neg_eq x, combinatorics_graph_eq_lem_2588 D hy h_mem_hyp_3346,
    combinatorics_graph_eq_lem_2450 D h_mem_hyp_3346, combinatorics_graph_eq_lem_4650, combinatorics_graph_eq_lem_2588 D hx hy]
  have h_step_hyp_32656 : (1 + (x + y)) * artinGaloisDef_26 D (1 + (x + y)) = x * artinGaloisDef_26 D x + y * artinGaloisDef_26 D y := by
    rw [combinatorics_graph_eq_lem_5986 D hP0, combinatorics_graph_eq_lem_5986 D hx, combinatorics_graph_eq_lem_5986 D hy,
      map_add, map_add, Derivation.map_one_eq_zero, zero_add]
  have primeSpectrumIdealDef_6 : (x + y) * artinGaloisDef_26 D (x + y) = x * artinGaloisDef_26 D x + y * artinGaloisDef_26 D y := by
    rw [combinatorics_graph_eq_lem_5986 D hs0, combinatorics_graph_eq_lem_5986 D hx, combinatorics_graph_eq_lem_5986 D hy,
      map_add]
  rw [combinatorics_graph_prop_lem_602 x y (artinGaloisDef_26 D x) (artinGaloisDef_26 D y) (artinGaloisDef_26 D (1 + (x + y))) (artinGaloisDef_26 D (x + y))
    (sum_eq_lem_32 D δ q x y) (sum_eq_lem_32 D δ q (-y) (-x))
    (sum_eq_lem_32 D δ q (y / (1 + (x + y))) (x / (1 + (x + y)))) (sum_eq_lem_32 D δ q x x) (sum_eq_lem_32 D δ q y y)
    (sum_eq_lem_32 D δ q x (1 + (x + y))) (sum_eq_lem_32 D δ q y (1 + (x + y))) (sum_eq_lem_32 D δ q y x)
    hP0 hs0 h_step_hyp_32656 primeSpectrumIdealDef_6 (hsym y x)]
  have hwx : w x ≤ 1 := hx1.le
  have hwy : w y ≤ 1 := hy1.le
  have core_arithmetic_exists_lem_718 : w 2 ≤ 1 := h2.le
  have h_step_hyp_14278 : w (artinGaloisDef_26 D x) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_le_hyp_8346 : w (artinGaloisDef_26 D y) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have h_eq_hyp_7050 : w ((1 + (x + y)) ^ 2) = 1 := by rw [Valuation.map_pow, hP1, one_pow]
  have hT : w 2 * (w x * M ^ 2) ≤
      w 2 * max (w (artinGaloisDef_26 D y) * w (artinGaloisDef_26 D x - artinGaloisDef_26 D y)) (w x * M ^ 2) :=
    mul_le_mul' le_rfl (le_max_right _ _)
  have h_step_hyp_28336 : w (1 + y) ≤ 1 := w.map_add_le w.map_one.le hwy
  have hsq : ∀ a b : F, w a ≤ M → w b ≤ M → w (a * b) ≤ M ^ 2 := fun a b ha hb' => by
    rw [Valuation.map_mul, sq]; exact mul_le_mul' ha hb'
  have h_sqrt_le_hyp_24 : ∀ a : F, w a ≤ M → w (a ^ 2) ≤ M ^ 2 := fun a ha => by
    rw [sq]; exact hsq a a ha ha
  have hR : w (sum_eq_lem_32 D δ q x y * (x * y + x + y) - artinGaloisDef_26 D x ^ 2 * (x * y + 1) +
      artinGaloisDef_26 D x * artinGaloisDef_26 D y * (y + 2) - artinGaloisDef_26 D y ^ 2 * (x * y + y + 2)) ≤ M ^ 2 := by
    have core_arithmetic_le_lem_4728 : w (x * y) ≤ 1 := by rw [Valuation.map_mul]; exact mul_le_one' hwx hwy
    refine w.map_sub_le (w.map_add_le (w.map_sub_le ?_ ?_) ?_) ?_
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one hNM (w.map_add_le (w.map_add_le core_arithmetic_le_lem_4728 hwx) hwy)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (h_sqrt_le_hyp_24 _ h_step_hyp_14278) (w.map_add_le core_arithmetic_le_lem_4728 w.map_one.le)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (hsq _ _ h_step_hyp_14278 h_le_hyp_8346) (w.map_add_le hwy core_arithmetic_exists_lem_718)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (h_sqrt_le_hyp_24 _ h_le_hyp_8346) (w.map_add_le (w.map_add_le core_arithmetic_le_lem_4728 hwy) core_arithmetic_exists_lem_718)
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_sub_le
    (w.map_add_le (w.map_sub_le ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_div, h_eq_hyp_7050, div_one, Valuation.map_mul,
      Valuation.map_mul]
    exact mul_le_mul' le_rfl ((mul_le_of_le_one_right' h_step_hyp_28336).trans (le_max_left _ _))
  · rw [Valuation.map_mul, Valuation.map_div, h_eq_hyp_7050, div_one, Valuation.map_mul]
    exact le_trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hR)) hT
  · rw [Valuation.map_mul, Valuation.map_div, h_eq_hyp_7050, div_one]
    exact combinatorics_graph_le_lem_1540 le_rfl hD hT
  · rw [Valuation.map_mul]
    exact combinatorics_graph_le_lem_1540 le_rfl hE hT
  · rw [Valuation.map_mul, Valuation.map_div, h_eq_hyp_7050, div_one]
    exact combinatorics_graph_le_lem_1540 le_rfl h_ne_zero_hyp_1812 hT
  · rw [Valuation.map_mul, Valuation.map_div, h_eq_hyp_7050, div_one]
    exact combinatorics_graph_le_lem_1540 le_rfl h_tendsto_hyp_40 hT
  · rw [Valuation.map_mul, Valuation.map_div, h_eq_hyp_7050, div_one, Valuation.map_pow, pow_succ]
    exact combinatorics_graph_le_lem_1540 (mul_le_of_le_one_left' (pow_le_one' hwx 2))
      (h_step_hyp_30444.trans (mul_le_mul' le_rfl (pow_le_pow_left' h_step_hyp_14278 2))) hT
  · rw [Valuation.map_mul, Valuation.map_div, h_eq_hyp_7050, div_one, Valuation.map_mul]
    exact combinatorics_graph_le_lem_1540 (mul_le_of_le_one_right' (by
        rw [Valuation.map_pow]; exact pow_le_one' hwy 2))
      (h_step_hyp_18690.trans (mul_le_mul' le_rfl (pow_le_pow_left' h_le_hyp_8346 2))) hT

theorem combinatorics_graph_ne_zero_lem_412 : Val fun D u w _ _ => polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u → ¬ MatrixLinearExpansionNs D w u →
    w (u 0) < norm_le_lem w u → w (u 1) < norm_le_lem w u → w (u 2) = norm_le_lem w u → w (u 3) = norm_le_lem w u →
    u 0 / u 3 ≠ 0 ∧ u 1 / u 3 ≠ 0 ∧ w (u 0 / u 3) < 1 ∧ w (u 1 / u 3) < 1 ∧
    w (u 0 / u 3 + u 1 / u 3) = max (w (u 0 / u 3)) (w (u 1 / u 3)) ∧
    1 + u 0 / u 3 + u 1 / u 3 + u 2 / u 3 = 0 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_eq_hyp_9622
  have h_coeff_ne_zero_hyp_16 : u 3 ≠ 0 := hu.ne 3
  have h_le_hyp_7358 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 h_coeff_ne_zero_hyp_16
  have hd : ∀ a : F, w (a / u 3) = w a / w (u 3) := fun a => map_div₀ w a (u 3)
  have hlt : ∀ a : F, w a < w (u 3) → w (a / u 3) < 1 := fun a ha => by
    rw [hd, div_lt_one₀ (zero_lt_iff.2 h_le_hyp_7358)]
    exact ha
  have hmono : Monotone fun t : Γ => t / w (u 3) := fun s t hst => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul_left hst _
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hmax : w (u 0 + u 1) = max (w (u 0)) (w (u 1)) := by
    have hle : w (u 0 + u 1) ≤ max (w (u 0)) (w (u 1)) := Valuation.map_add w _ _
    have h_log_le_hyp_540 : w (u 0 + u 1) < w (u 3) := by
      rw [h_eq_hyp_9622]
      exact lt_of_le_of_lt hle (max_lt h0 h1)
    have IsSumExistsPred28 : w (u 1) ≤ w (u 0 + u 1) := by
      by_contra hc
      exact hN ⟨hnn, lt_of_not_ge hc, h_log_le_hyp_540⟩
    rcases lt_or_ge (w (u 1)) (w (u 0)) with hc | hc
    · rw [Valuation.map_add_eq_of_lt_left w hc, max_eq_left hc.le]
    · rw [max_eq_right hc]
      exact le_antisymm (hle.trans (max_eq_right hc).le) IsSumExistsPred28
  refine ⟨div_ne_zero (hu.ne 0) h_coeff_ne_zero_hyp_16, div_ne_zero (hu.ne 1) h_coeff_ne_zero_hyp_16, hlt _ (by rw [h_eq_hyp_9622]; exact h0),
    hlt _ (by rw [h_eq_hyp_9622]; exact h1), ?_, ?_⟩
  · rw [← add_div, hd, hd, hd, hmax]
    exact hmono.map_max
  · field_simp
    linear_combination hsum

theorem combinatorics_graph_eq_lem_1600 {F : Type} [Field F] (a0 a2 a3 f1 f2 matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400 core_arithmetic_le_lem_2942 core_arithmetic_le_lem_1704 : F)
    (h2 : a2 ≠ 0) (h3 : a3 ≠ 0) :
    (a0 * f1 / a2 ^ 2 + matrix_linear_le_lem_2040 * (polynomial_rings_le_lem_1078 + core_arithmetic_le_lem_1400) / a2) - (a0 * f2 / a3 ^ 2 + core_arithmetic_le_lem_2942 * (polynomial_rings_le_lem_1078 + core_arithmetic_le_lem_1704) / a3) =
      ((a0 / a3 * f1 / (a2 / a3) ^ 2 + matrix_linear_le_lem_2040 * (polynomial_rings_le_lem_1078 + core_arithmetic_le_lem_1400) / (a2 / a3)) -
        (a0 / a3 * f2 + core_arithmetic_le_lem_2942 * (polynomial_rings_le_lem_1078 + core_arithmetic_le_lem_1704))) / a3 := by
  field_simp

theorem combinatorics_graph_eq_lem_6186 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (h23 : w (u 2) = w (u 3)) (H : F) :
    nu_2 w u (H / u 3) = (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * w H ^ 7) ^ 7 := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have e : (∏ i, u i) ^ 2 * (H / u 3) ^ 7 / u 0 =
      u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * H ^ 7 := by
    rw [Fin.prod_univ_four]
    field_simp
  have hr : w (u 2 / u 3) = 1 := by
    rw [Valuation.map_div, h23]
    exact div_self ((Valuation.ne_zero_iff w).2 h3)
  unfold nu_2
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hr, one_pow, mul_one]

theorem combinatorics_graph_le_lem_782 : Val fun D u w δ q => w (u 2) = norm_le_lem w u → w (u 3) = norm_le_lem w u → ∀ W : Γ,
    w ((u 0 / u 3 * sum_eq_lem_32 D δ q (-(u 1 / u 3)) (-(u 0 / u 3)) / (u 2 / u 3) ^ 2 +
        artinGaloisDef_26 D (u 1 / u 3) * (artinGaloisDef_26 D (u 0 / u 3 / (u 1 / u 3)) + artinGaloisDef_26 D (u 2 / u 3)) / (u 2 / u 3)) -
      (u 0 / u 3 * sum_eq_lem_32 D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-(u 0 / u 3) / (u 2 / u 3)) +
        artinGaloisDef_26 D (u 1 / u 3 / (u 2 / u 3)) * (artinGaloisDef_26 D (u 0 / u 3 / (u 1 / u 3)) + artinGaloisDef_26 D (1 / (u 2 / u 3))))) ≤
      w 2 * W →
    nu_2 w u ((u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_1432 D u / u 2) -
      ((u ∘ Equiv.swap 2 3) 0 * complexAnalyticDef_2 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
        (u ∘ Equiv.swap 2 3) 2 ^ 2 + artinGaloisDef_26 D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
        artinGaloisDef_1432 D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤
      w 2 ^ 49 * (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * W ^ 7) ^ 7 := by
  intro K F _ _ _ _ _ D u hu w δ q _ _ _ h_step_hyp_5564 h_step_hyp_12824 W hW
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have a0 : (u ∘ Equiv.swap 2 3) 0 = u 0 := rfl
  have a1 : (u ∘ Equiv.swap 2 3) 1 = u 1 := rfl
  have a2 : (u ∘ Equiv.swap 2 3) 2 = u 3 := rfl
  have a3 : (u ∘ Equiv.swap 2 3) 3 = u 2 := rfl
  have e1 : complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) = sum_eq_lem_32 D δ q (-(u 1 / u 3)) (-(u 0 / u 3)) := by
    show sum_eq_lem_32 D δ q (-u 1 / u 3) (-u 0 / u 3) = _
    rw [neg_div, neg_div]
  have e2 : artinGaloisDef_1432 D u = artinGaloisDef_26 D (u 0 / u 3 / (u 1 / u 3)) + artinGaloisDef_26 D (u 2 / u 3) := by
    show artinGaloisDef_26 D (u 0 / u 1) + artinGaloisDef_26 D (u 2 / u 3) = _
    congr 2
    field_simp
  have matrix_linear_eq_lem_9940 : complexAnalyticDef_2 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) =
      sum_eq_lem_32 D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-(u 0 / u 3) / (u 2 / u 3)) := by
    show sum_eq_lem_32 D δ q (-u 1 / u 2) (-u 0 / u 2) = _
    congr 1 <;> field_simp
  have matrix_linear_eq_lem_662 : artinGaloisDef_26 D (u 1 / u 2) = artinGaloisDef_26 D (u 1 / u 3 / (u 2 / u 3)) := by
    congr 1
    field_simp
  have matrix_linear_eq_lem_8308 : artinGaloisDef_1432 D (u ∘ Equiv.swap 2 3) =
      artinGaloisDef_26 D (u 0 / u 3 / (u 1 / u 3)) + artinGaloisDef_26 D (1 / (u 2 / u 3)) := by
    show artinGaloisDef_26 D (u 0 / u 1) + artinGaloisDef_26 D (u 3 / u 2) = _
    congr 2 <;> field_simp
  rw [a0, a1, a2, a3, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, combinatorics_graph_eq_lem_1600 _ _ _ _ _ _ _ _ _ _ h2 h3,
    combinatorics_graph_eq_lem_6186 w u hu.ne (h_step_hyp_5564.trans h_step_hyp_12824.symm)]
  calc (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * w _ ^ 7) ^ 7
      ≤ (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * (w 2 * W) ^ 7) ^ 7 :=
        pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hW 7)) 7
    _ = w 2 ^ 49 * (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * W ^ 7) ^ 7 := by
        rw [mul_pow (w 2) W 7, mul_left_comm _ (w 2 ^ 7),
          mul_pow (w 2 ^ 7), ← pow_mul]

theorem combinatorics_graph_le_lem_2650 (X Y complexAnalyticDef_96 h_step_hyp_29798 h_step_hyp_37686 J h_step_hyp_2168 tensor_liouville_eq_lem nn s prodDef_92 : Γ) (hX : X ≤ 1) (h_step_hyp_32108 : Y ≤ s)
    (hXs : X ≤ s) (h13 : Y * h_step_hyp_29798 ^ 7 ≤ tensor_liouville_eq_lem) (h_ne_zero_hyp_410 : X * complexAnalyticDef_96 ^ 7 ≤ tensor_liouville_eq_lem)
    (matrix_linear_le_lem_662 : X * Y * h_step_hyp_37686 ^ 7 ≤ nn)
    (hjs : X * Y * J ^ 7 ≤ prodDef_92) (matrix_eq_zero_lem_168 : h_step_hyp_2168 ≤ max J (max complexAnalyticDef_96 h_step_hyp_29798)) :
    X * Y ^ 2 * max (h_step_hyp_29798 * h_step_hyp_37686) (X * max h_step_hyp_2168 (max complexAnalyticDef_96 h_step_hyp_29798) ^ 2) ^ 7 ≤
      max (tensor_liouville_eq_lem * nn) (max ((s * tensor_liouville_eq_lem) ^ 2) (prodDef_92 ^ 2)) := by
  have hM : max h_step_hyp_2168 (max complexAnalyticDef_96 h_step_hyp_29798) ≤ max J (max complexAnalyticDef_96 h_step_hyp_29798) := max_le matrix_eq_zero_lem_168 (le_max_right _ _)
  rcases le_total (h_step_hyp_29798 * h_step_hyp_37686) (X * max h_step_hyp_2168 (max complexAnalyticDef_96 h_step_hyp_29798) ^ 2) with h | h
  · rw [max_eq_right h]
    refine (mul_le_mul' le_rfl
      (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hM 2)) 7)).trans ?_
    rcases max_choice J (max complexAnalyticDef_96 h_step_hyp_29798) with e | e <;> rw [e]
    · calc X * Y ^ 2 * (X * J ^ 2) ^ 7 = (X * Y * J ^ 7) ^ 2 * X ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ prodDef_92 ^ 2 * 1 := mul_le_mul' (pow_le_pow_left' hjs 2) (pow_le_one' hX 6)
        _ ≤ _ := by rw [mul_one]; exact le_max_of_le_right (le_max_right _ _)
    · have det_eq_lem_132 : tensor_liouville_eq_lem ^ 2 * (1 * s ^ 2) ≤ max (tensor_liouville_eq_lem * nn) (max ((s * tensor_liouville_eq_lem) ^ 2) (prodDef_92 ^ 2)) := by
        rw [one_mul, mul_pow, mul_comm]; exact le_max_of_le_right (le_max_left _ _)
      rcases max_choice complexAnalyticDef_96 h_step_hyp_29798 with e' | e' <;> rw [e']
      · calc X * Y ^ 2 * (X * complexAnalyticDef_96 ^ 2) ^ 7 = (X * complexAnalyticDef_96 ^ 7) ^ 2 * (X ^ 6 * Y ^ 2) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ tensor_liouville_eq_lem ^ 2 * (1 * s ^ 2) := mul_le_mul' (pow_le_pow_left' h_ne_zero_hyp_410 2)
              (mul_le_mul' (pow_le_one' hX 6) (pow_le_pow_left' h_step_hyp_32108 2))
          _ ≤ _ := det_eq_lem_132
      · calc X * Y ^ 2 * (X * h_step_hyp_29798 ^ 2) ^ 7 = (Y * h_step_hyp_29798 ^ 7) ^ 2 * (X ^ 6 * X ^ 2) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ tensor_liouville_eq_lem ^ 2 * (1 * s ^ 2) := mul_le_mul' (pow_le_pow_left' h13 2)
              (mul_le_mul' (pow_le_one' hX 6) (pow_le_pow_left' hXs 2))
          _ ≤ _ := det_eq_lem_132
  · rw [max_eq_left h]
    calc X * Y ^ 2 * (h_step_hyp_29798 * h_step_hyp_37686) ^ 7 = (Y * h_step_hyp_29798 ^ 7) * (X * Y * h_step_hyp_37686 ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ tensor_liouville_eq_lem * nn := mul_le_mul' h13 matrix_linear_le_lem_662
      _ ≤ _ := le_max_left _ _

theorem combinatorics_graph_le_lem_230 : Val fun D u w δ _ => polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u → ¬ MatrixLinearExpansionNs D w u →
    w (u 0) < norm_le_lem w u → w (u 1) < norm_le_lem w u → w (u 2) = norm_le_lem w u → w (u 3) = norm_le_lem w u →
    (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 *
      max (w (artinGaloisDef_26 D (u 1 / u 3)) * w (artinGaloisDef_26 D (u 0 / u 3) - artinGaloisDef_26 D (u 1 / u 3)))
        (w (u 0 / u 3) * max (w (combinatoricsGraphDef_306 D δ (u 0 / u 3) (u 1 / u 3))) (max (w (artinGaloisDef_26 D (u 0 / u 3))) (w (artinGaloisDef_26 D (u 1 / u 3)))) ^ 2) ^ 7) ^ 7 ≤
      combinatoricsGraphDef_342 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_eq_hyp_9622
  obtain ⟨hx, hy, hx1, hy1, hb, -⟩ :=
    combinatorics_graph_ne_zero_lem_412 K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_eq_hyp_9622
  have coeff_ne_zero_of_val_lem := hu.ne
  have hu0 := coeff_ne_zero_of_val_lem 0
  have hu1 := coeff_ne_zero_of_val_lem 1
  have hu3 := coeff_ne_zero_of_val_lem 3
  have hA : norm_le_lem w u ≠ 0 := by rw [← h_eq_hyp_9622]; exact (Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem 3)
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (_root_.map_ne_zero _).2 two_ne_zero
  have val_iff_lem_160 : ∀ (a : F) (n : ℕ), w a / norm_le_lem w u ^ n = w (a / u 3 ^ n) := fun a n => by
    rw [map_div₀, map_pow, h_eq_hyp_9622]
  have h_step_hyp_13354 : pp D w u 1 3 = w (u 1 / u 3) * w (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 := by
    unfold Arithmetic2.LevelSeven.pp
    rw [val_iff_lem_160, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have core_arithmetic_eq_lem_1894 : pp D w u 0 3 = w (u 0 / u 3) * w (artinGaloisDef_26 D (u 0 / u 3)) ^ 7 := by
    unfold Arithmetic2.LevelSeven.pp
    rw [val_iff_lem_160, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have sumZmodDef_10 : artinGaloisDef_26 D (u 0 / u 1) = artinGaloisDef_26 D (u 0 / u 3) - artinGaloisDef_26 D (u 1 / u 3) := by
    rw [combinatorics_graph_eq_lem_2656 D (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1), combinatorics_graph_eq_lem_2656 D (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 3),
      combinatorics_graph_eq_lem_2656 D (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)]
    ring
  have witt_subspace_lt_lem_56 : pp D w u 0 1 =
      w (u 0 / u 3) * w (u 1 / u 3) * w (artinGaloisDef_26 D (u 0 / u 3) - artinGaloisDef_26 D (u 1 / u 3)) ^ 7 := by
    unfold Arithmetic2.LevelSeven.pp
    rw [sumZmodDef_10, val_iff_lem_160, ← map_pow, ← map_mul, ← map_mul]
    congr 1
    field_simp
  have hep : ∀ i j, pp D w u i j ≤ tensor_liouville_eq_lem D w u := fun i j => by
    unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have h_le_hyp_306 : pp D w u 0 1 ≤ polynomial_rings_eq_lem_2 D w u := by
    unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
    exact le_max_left _ _
  have hs : w (u 0 + u 1) / norm_le_lem w u = w (u 0 / u 3 + u 1 / u 3) := by
    rw [← add_div, map_div₀, h_eq_hyp_9622]
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u = w (u 0 / u 3 + u 1 / u 3) := by
    unfold Arithmetic2.CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [h2', h_eq_hyp_9622, max_self, min_eq_left (max_lt h0 h1).le, hb, map_div₀, map_div₀, h_eq_hyp_9622]
    rcases le_total (w (u 0)) (w (u 1)) with h | h
    · rw [max_eq_right h, max_eq_right (by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl)]
    · rw [max_eq_left h, max_eq_left (by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl)]
  have hs0 : w (u 0 / u 3 + u 1 / u 3) ≠ 0 := by
    refine (Valuation.ne_zero_iff w).2 ?_
    rw [← add_div]
    exact div_ne_zero (hu.off 0 1 (by decide)) (coeff_ne_zero_of_val_lem 3)
  have matrix_eq_zero_lem_168 : w (combinatoricsGraphDef_306 D δ (u 0 / u 3) (u 1 / u 3)) ≤ max (w (combinatoricsGraphDef_306 D δ (1 / (u 1 / u 3))
      (u 0 / u 3 / (u 1 / u 3)))) (max (w (artinGaloisDef_26 D (u 0 / u 3))) (w (artinGaloisDef_26 D (u 1 / u 3)))) := by
    obtain ⟨-, -, h_step_hyp_36432⟩ := combinatorics_graph_ne_zero_lem_216 D w δ hap h_ne_zero_hyp_556
    have h3 := h_step_hyp_36432 _ _ hx hy
    have e : combinatoricsGraphDef_306 D δ (u 0 / u 3) (u 1 / u 3) = (combinatoricsGraphDef_306 D δ (u 0 / u 3) (u 1 / u 3) -
        combinatoricsGraphDef_306 D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3))) +
        combinatoricsGraphDef_306 D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3)) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le (h3.trans (le_max_right _ _)) (le_max_left _ _))
  have hjs : prodDef_92 D w δ u = w (u 0 / u 3) * w (u 1 / u 3) *
      w (combinatoricsGraphDef_306 D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3))) ^ 7 := by
    unfold Arithmetic2.LevelSeven.prodDef_92
    rw [if_neg hN, if_neg (ne_of_lt h0)]
    unfold Arithmetic2.LevelSeven.det_deriv_eq_lem_6
    have hac : Arithmetic2.CoreArithmeticNs2070.core_arithmetic_prop_lem_170 u =
        u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
      funext i
      fin_cases i <;> rfl
    have hnA : norm_le_lem w (Arithmetic2.CoreArithmeticNs2070.core_arithmetic_prop_lem_170 u) = norm_le_lem w u := by rw [hac, combinatorics_graph_eq_lem_4110]
    have mvpoly_poly_tot_deg_le_lem_206 : (∏ i, Arithmetic2.CoreArithmeticNs2070.core_arithmetic_prop_lem_170 u i) = u 0 * u 1 * u 2 * u 3 := by
      rw [Fin.prod_univ_four]
      show u 2 * u 3 * u 0 * u 1 = _
      ring
    have a1 : Arithmetic2.CoreArithmeticNs2070.core_arithmetic_prop_lem_170 u 1 = u 3 := rfl
    have a2 : Arithmetic2.CoreArithmeticNs2070.core_arithmetic_prop_lem_170 u 2 = u 0 := rfl
    have a3 : Arithmetic2.CoreArithmeticNs2070.core_arithmetic_prop_lem_170 u 3 = u 1 := rfl
    have h_step_hyp_36586 : u 3 / u 1 = 1 / (u 1 / u 3) := by field_simp
    have h_eq_hyp_6922 : u 0 / u 1 = u 0 / u 3 / (u 1 / u 3) := by field_simp
    have key : ∀ j : F, u 0 * u 1 * u 2 * u 3 * j ^ 7 / u 3 ^ 4 =
        u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * j ^ 7 := fun j => by field_simp
    have h_step_hyp_51156 : w (u 2 / u 3) = 1 := by rw [map_div₀, h2', h_eq_hyp_9622, div_self hA]
    rw [hnA, mvpoly_poly_tot_deg_le_lem_206, a1, a2, a3, h_step_hyp_36586, h_eq_hyp_6922, val_iff_lem_160, key, map_mul, map_mul, map_mul, map_pow, h_step_hyp_51156,
      mul_one]
  have h_norm_lt_hyp_26 := combinatorics_graph_le_lem_2650 (w (u 0 / u 3)) (w (u 1 / u 3)) (w (artinGaloisDef_26 D (u 0 / u 3)))
    (w (artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 0 / u 3) - artinGaloisDef_26 D (u 1 / u 3)))
    (w (combinatoricsGraphDef_306 D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3))))
    (w (combinatoricsGraphDef_306 D δ (u 0 / u 3) (u 1 / u 3))) (tensor_liouville_eq_lem D w u) (polynomial_rings_eq_lem_2 D w u) (w (u 0 / u 3 + u 1 / u 3))
    (prodDef_92 D w δ u) hx1.le (by rw [hb]; exact le_max_right _ _) (by rw [hb]; exact le_max_left _ _)
    (by rw [← h_step_hyp_13354]; exact hep 1 3) (by rw [← core_arithmetic_eq_lem_1894]; exact hep 0 3)
    (by rw [← witt_subspace_lt_lem_56]; exact h_le_hyp_306) hjs.symm.le matrix_eq_zero_lem_168
  refine (pow_le_pow_left' h_norm_lt_hyp_26 7).trans ?_
  unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
  rw [hs, mvpoly_poly_supp_mem_lem_114]
  have e2 : w (u 0 / u 3 + u 1 / u 3) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 / w (u 0 / u 3 + u 1 / u 3) ^ 5 =
      (w (u 0 / u 3 + u 1 / u 3) * tensor_liouville_eq_lem D w u) ^ 2 := by
    rw [show w (u 0 / u 3 + u 1 / u 3) ^ 7 = w (u 0 / u 3 + u 1 / u 3) ^ 5 *
      w (u 0 / u 3 + u 1 / u 3) ^ 2 by rw [← pow_add], mul_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero 5 hs0), mul_pow]
  rw [e2]
  rcases max_choice (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u)
      (max ((w (u 0 / u 3 + u 1 / u 3) * tensor_liouville_eq_lem D w u) ^ 2) (prodDef_92 D w δ u ^ 2)) with e | e <;> rw [e]
  · exact le_max_of_le_left (le_max_left _ _)
  · rcases max_choice ((w (u 0 / u 3 + u 1 / u 3) * tensor_liouville_eq_lem D w u) ^ 2) (prodDef_92 D w δ u ^ 2)
      with e' | e' <;> rw [e']
    · exact le_max_of_le_left (le_max_right _ _)
    · rw [← pow_mul]
      exact le_max_of_le_right (le_max_right _ _)

end CombinatoricsGraphNs852

theorem combinatorics_graph_lt_lem_690 : WittSubspaceNs1056 → IsMatrixLinearEqPred → Val fun D u w δ q => polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u →
    ¬ MatrixLinearExpansionNs D w u → w (u 0) < norm_le_lem w u → w (u 1) < norm_le_lem w u → w (u 2) = norm_le_lem w u →
    w (u 3) = norm_le_lem w u →
    nu_2 w u ((u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_1432 D u / u 2) -
      ((u ∘ Equiv.swap 2 3) 0 * complexAnalyticDef_2 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
        (u ∘ Equiv.swap 2 3) 2 ^ 2 + artinGaloisDef_26 D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
        artinGaloisDef_1432 D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤ w 2 ^ 49 * combinatoricsGraphDef_342 D w δ u := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_eq_hyp_9622
  obtain ⟨hx, hy, hx1, hy1, hb, hr⟩ :=
    CombinatoricsGraphNs852.combinatorics_graph_ne_zero_lem_412 K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_eq_hyp_9622
  have hH := CombinatoricsGraphNs852.combinatorics_graph_ne_zero_lem_480 hA.2.1 K F D u hu w δ q h2 hap hfr _ _ _ hx hy hx1 hy1 hb hr
  refine (CombinatoricsGraphNs852.combinatorics_graph_le_lem_782 K F D u hu w δ q h2 hap hfr h2' h_eq_hyp_9622 _ hH).trans ?_
  exact mul_le_mul' le_rfl
    (CombinatoricsGraphNs852.combinatorics_graph_le_lem_230 K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_eq_hyp_9622)

theorem CombinatoricsGraphNs852 : WittSubspaceNs1056 → IsMatrixLinearEqPred → Val fun D u w δ q => ∀ i, polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i u) < tensor_liouville_eq_lem D w u →
    (∀ j, ¬ MatrixLinearExpansionNs D w (coreArithmeticDef_2112 j u)) → w (u 0) < norm_le_lem w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → IsCombinatoricsGraphLtPred2 D w δ q u E → IsCombinatoricsGraphLtPred2 D w δ q (u ∘ σ) E' →
      nu_2 w u (E - E') ≤ w 2 ^ 49 * combinatoricsGraphDef_342 D w δ (coreArithmeticDef_2112 i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ hE h_exp_le_hyp_114
  have hle := combinatorics_graph_le_lem_174 w u
  rcases hE with ⟨hN, -⟩ | ⟨-, ⟨h_deriv_hyp_28, -⟩ | ⟨-, h2', h_eq_hyp_9622, rfl⟩⟩
  · exact absurd (by rw [combinatorics_graph_eq_lem_6050]; exact hN) (hnn 0)
  · exact absurd h_deriv_hyp_28 (ne_of_lt h0)
  have hsum : ∀ k, w (u k) = norm_le_lem w u → w (u 0 + u k) = norm_le_lem w u := fun k hk => by
    rw [Valuation.map_add_eq_of_lt_right w (by rw [hk]; exact h0), hk]
  have t0 : ∀ j : Fin 3, coreArithmeticDef_2112 j u 0 = u 0 := fun j => by
    simp only [coreArithmeticDef_2112, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm]
  have t1 : ∀ j : Fin 3, coreArithmeticDef_2112 j u 1 = u j.succ := fun j => by simp [coreArithmeticDef_2112]
  have submodule_mem_lem_352 : w (coreArithmeticDef_2112 i u 0 + coreArithmeticDef_2112 i u 1) ≠ norm_le_lem w u := fun hj => by
    have core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D (coreArithmeticDef_2112 i u) := combinatorics_graph_prop_lem_428 D u hu _
    have hn : norm_le_lem w (coreArithmeticDef_2112 i u) = norm_le_lem w u := combinatorics_graph_eq_lem_4110 w u _
    have h' := combinatorics_graph_le_lem_2630 D w (coreArithmeticDef_2112 i u) core_arithmetic_eq_lem_15176 (hj.trans hn.symm)
    have he : tensor_liouville_eq_lem D w (coreArithmeticDef_2112 i u) = tensor_liouville_eq_lem D w u := combinatorics_graph_eq_lem_5428 D w u _
    rw [he] at h'
    exact absurd hi (not_lt.2 h')
  have matrix_linear_eq_zero_lem_1390 : i = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    apply submodule_mem_lem_352
    rw [t0, t1]
    apply hsum
    fin_cases i
    · exact absurd rfl coeff_ne_zero_of_val_lem
    · simpa using h2'
    · simpa using h_eq_hyp_9622
  subst matrix_linear_eq_zero_lem_1390
  rw [combinatorics_graph_eq_lem_6050] at hi ⊢
  have h1 : w (u 1) < norm_le_lem w u := by
    refine lt_of_le_of_ne (hle 1) fun h1 => submodule_mem_lem_352 ?_
    rw [t0, t1]
    exact hsum _ h1
  have h_le_hyp_1094 : ¬ MatrixLinearExpansionNs D w u := by simpa [combinatorics_graph_eq_lem_6050] using hnn 0
  rcases combinatorics_graph_eq_zero_lem_348 σ hσ with rfl | rfl | ⟨hs1, h_le_hyp_3828⟩
  · rcases h_exp_le_hyp_114 with ⟨hN', -⟩ | ⟨-, ⟨h_deriv_hyp_28, -⟩ | ⟨-, -, -, rfl⟩⟩
    · exact absurd (by simpa using hN') h_le_hyp_1094
    · exact absurd (by simpa [combinatorics_graph_eq_lem_4110] using h_deriv_hyp_28) (ne_of_lt h0)
    · simp only [Equiv.Perm.coe_one, Function.comp_id, sub_self, convex_measure_mem_lem_26]
      exact zero_le
  · rcases h_exp_le_hyp_114 with ⟨hN', -⟩ | ⟨-, ⟨h_deriv_hyp_28, -⟩ | ⟨-, -, -, rfl⟩⟩
    · exfalso
      apply h_le_hyp_1094
      refine ⟨hi, ?_, ?_⟩
      · simpa [Equiv.swap_apply_def] using hN'.2.1
      · exact (lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt h0 h1)).trans_eq h_eq_hyp_9622.symm
    · exfalso
      have e0 : (u ∘ Equiv.swap (2 : Fin 4) 3) 0 = u 0 := by simp [Equiv.swap_apply_def]
      rw [e0, combinatorics_graph_eq_lem_4110] at h_deriv_hyp_28
      exact ne_of_lt h0 h_deriv_hyp_28
    · exact combinatorics_graph_lt_lem_690 hA hS K F D u hu w δ q h2 hap hfr hi h_le_hyp_1094 h0 h1 h2' h_eq_hyp_9622
  · have hσ1 : w (u (σ 1)) = norm_le_lem w u := by
      rcases hs1 with h | h <;> rw [h]
      exacts [h2', h_eq_hyp_9622]
    exfalso
    rcases h_exp_le_hyp_114 with ⟨hN', -⟩ | ⟨-, ⟨h_deriv_hyp_28, -⟩ | ⟨-, h_le_hyp_2360, h_le_hyp_3832, -⟩⟩
    · have h' := hN'.2.1
      simp only [Function.comp_apply, hσ] at h'
      rw [hsum _ hσ1, hσ1] at h'
      exact lt_irrefl _ h'
    · simp only [Function.comp_apply, hσ, combinatorics_graph_eq_lem_4110] at h_deriv_hyp_28
      exact ne_of_lt h0 h_deriv_hyp_28
    · rw [combinatorics_graph_eq_lem_4110] at h_le_hyp_2360 h_le_hyp_3832
      simp only [Function.comp_apply] at h_le_hyp_2360 h_le_hyp_3832
      rcases h_le_hyp_3828 with h | h
      · rw [h] at h_le_hyp_2360
        exact ne_of_lt h1 h_le_hyp_2360
      · rw [h] at h_le_hyp_3832
        exact ne_of_lt h1 h_le_hyp_3832

end CombinatoricsGraphNs986

theorem CombinatoricsGraphNs986 : IsWittSubspaceEqPred728 := by
  refine CombinatoricsGraphNs986.combinatorics_graph_prop_lem_720 ?_
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr E hE
  have hsup : ∀ k, det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k) ≤
      Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k) := fun k =>
    Finset.le_sup (f := fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k)
  have h_le_hyp_9552 : det_deriv_eq_lem_6 D w δ u ≤ Finset.univ.sup fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k) := by
    simpa using hsup 0
  have h_le_hyp_13008 : MatrixLinearExpansionNs D w u → PolynomialRingsNs1248 D w δ u = combinatoricsGraphDef_342 D w δ u := fun hN =>
    (hS K F D u hu w δ q h2 hap hfr).2.2 hN.1
  refine ⟨?_, ?_⟩
  · by_cases hz : IsCombinatoricsGraphExistsPred20 D w u
    · rcases hE with ⟨hN, rfl⟩ | ⟨hnn, ⟨h0, rfl⟩ | ⟨h0, h2', h_eq_hyp_9622, rfl⟩⟩
      · rw [h_le_hyp_13008 hN, CombinatoricsGraphNs986.combinatorics_graph_eq_lem_466 K F D u hu δ q]
        exact CombinatoricsGraphNs986.combinatorics_graph_le_lem_470 hA hS K F D u hu w δ q h2 hap hfr hN
      · obtain ⟨i, hi⟩ := hz
        rw [CombinatoricsGraphNs986.combinatorics_graph_eq_lem_4152 hS D u hu w δ q h2 hap hfr i hi]
        exact CombinatoricsGraphNs986.combinatorics_graph_le_lem_2394 hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0
      · obtain ⟨i, hi⟩ := hz
        rw [CombinatoricsGraphNs986.combinatorics_graph_eq_lem_4152 hS D u hu w δ q h2 hap hfr i hi]
        exact CombinatoricsGraphNs986.combinatorics_graph_le_lem_726 hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0 h2' h_eq_hyp_9622
    · rw [Arithmetic2.LevelSeven.PolynomialRingsNs1248, dif_neg hz]
      rcases hE with ⟨hN, -⟩ | ⟨-, ⟨h0, rfl⟩ | ⟨-, h2', h_eq_hyp_9622, rfl⟩⟩
      · exact absurd (CombinatoricsGraphNs986.combinatorics_graph_prop_lem_1424 D w u hN) hz
      · exact (CombinatoricsGraphNs986.combinatorics_graph_le_lem_188 K F D u hu w δ q h2 hap hfr h0).trans
          (pow_le_pow_left' (max_le_max le_rfl h_le_hyp_9552) 14)
      · exact (CombinatoricsGraphNs986.combinatorics_graph_le_lem_1616 K F D u hu w δ q h2 hap hfr h2' h_eq_hyp_9622).trans
          (pow_le_pow_left' (max_le_max le_rfl (hsup 2)) 14)
  · intro σ E' hσ h_exp_le_hyp_114
    by_cases hz : IsCombinatoricsGraphExistsPred20 D w u
    · by_cases hN : MatrixLinearExpansionNs D w u
      · have h_zmod_eq_hyp_14 : E = combinatoricsGraphDef_90 D δ q u / u 0 := by
          rcases hE with ⟨-, h⟩ | ⟨hnn, -⟩
          · exact h
          · exact absurd (by rw [CombinatoricsGraphNs986.combinatorics_graph_eq_lem_6050]; exact hN) (hnn 0)
        subst h_zmod_eq_hyp_14
        obtain ⟨val_fld_2938, val_fld_4718⟩ := CombinatoricsGraphNs986.combinatorics_graph_exists_lem_148 K F D u hu w δ q h2 hap hfr hN σ hσ
        rcases h_exp_le_hyp_114 with ⟨hN', rfl⟩ | ⟨hnn', -⟩
        · rcases val_fld_2938 hN' with rfl | rfl
          · simp only [Equiv.Perm.coe_one, Function.comp_id, sub_self, CombinatoricsGraphNs986.convex_measure_mem_lem_26]
            exact zero_le
          · rw [h_le_hyp_13008 hN]
            have h0 : (u ∘ Equiv.swap (2 : Fin 4) 3) 0 = u 0 := by
              simp [Equiv.swap_apply_of_ne_of_ne]
            rw [h0]
            exact CombinatoricsGraphNs986.CombinatoricsGraphNs250 hA hS K F D u hu w δ q h2 hap hfr hN
        · obtain ⟨j, hj⟩ := val_fld_4718
          exact absurd hj (hnn' j)
      · rcases hE with ⟨hN', -⟩ | ⟨hnn, h_step_hyp_4904⟩
        · exact absurd hN' hN
        · obtain ⟨i, hi⟩ := hz
          rw [CombinatoricsGraphNs986.combinatorics_graph_eq_lem_4152 hS D u hu w δ q h2 hap hfr i hi]
          rcases eq_or_lt_of_le (CombinatoricsGraphNs986.combinatorics_graph_le_lem_174 w u 0) with h0 | h0
          · exact CombinatoricsGraphNs986.combinatorics_graph_eq_zero_lem_464 hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ
              (Or.inr ⟨hnn, h_step_hyp_4904⟩) h_exp_le_hyp_114
          · exact CombinatoricsGraphNs986.CombinatoricsGraphNs852 hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ
              (Or.inr ⟨hnn, h_step_hyp_4904⟩) h_exp_le_hyp_114
    · rw [Arithmetic2.LevelSeven.PolynomialRingsNs1248, dif_neg hz]
      rcases eq_or_lt_of_le (CombinatoricsGraphNs986.combinatorics_graph_le_lem_174 w u 0) with h0 | h0
      · exact CombinatoricsGraphNs986.combinatorics_graph_eq_zero_lem_268 hA hS K F D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE h_exp_le_hyp_114
      · exact CombinatoricsGraphNs986.CombinatoricsGraphNs764 hA hS K F D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE h_exp_le_hyp_114

end Arithmetic2.LevelSeven

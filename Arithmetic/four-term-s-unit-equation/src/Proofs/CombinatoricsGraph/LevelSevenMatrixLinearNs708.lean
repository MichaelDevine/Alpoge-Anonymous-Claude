import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical

namespace CombinatoricsGraphNs752

def MatrixLinearNs708 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F)
    (S : CoreArithmeticNs212 2 K F D) (q0 : F → F) (q : S.Dir → F → F) : Prop :=
  Loc ∧ CoreArithmeticOneNs D u ∧ (∃ t, ArtinGaloisNs758 S t) ∧ CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0 ∧ (∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d)) ∧
    AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u ∧ ¬ IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u ∧ IsCombinatoricsGraphLtPred26 S.polynomial_rings_lt_lem_158 u

def combinatoricsGraphDef_136 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (u : Fin 4 → F) : Γ :=
  Finset.univ.sup fun k : Fin 4 => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)

def polynomialRingsDef_1122 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D)
    (τ : F) (d : S.Dir) : ℤ :=
  max (max 0 (IsPolynomialRingsIffPred48 (S.w d τ))) (max (IsPolynomialRingsIffPred48 (S.w d (τ + 1))) (-IsPolynomialRingsIffPred48 (S.w d τ)))

def IsCombinatoricsGraphPropPred10 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F)
    (S : CoreArithmeticNs212 2 K F D) (τ : F) : Prop :=
  artinGaloisDef_26 D (u 1 / u 3) ≠ 0 ∧
    S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3) - τ ^ 2 * artinGaloisDef_26 D (u 1 / u 3)) < S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ∧
    S.polynomial_rings_lt_lem_158 τ = 1 ∧ S.polynomial_rings_lt_lem_158 (τ + 1) = 1

theorem combinatorics_graph_eq_lem_4092 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hO : ∀ i j, w (u i + u j) < Arithmetic2.CoreArithmeticNs2070.norm_le_lem w u) (i : Fin 4) :
    w (u i) = Arithmetic2.CoreArithmeticNs2070.norm_le_lem w u := by
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have hk' : Arithmetic2.CoreArithmeticNs2070.norm_le_lem w u = w (u k) := hk
  have hle : w (u i) ≤ Arithmetic2.CoreArithmeticNs2070.norm_le_lem w u :=
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  rw [hk'] at hlt
  have h := hO i k
  rw [w.map_add_eq_of_lt_right hlt, hk'] at h
  exact lt_irrefl _ h

theorem combinatorics_graph_eq_lem_1654 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : Arithmetic2.CoreArithmeticNs2070.norm_le_lem w (u ∘ σ) = Arithmetic2.CoreArithmeticNs2070.norm_le_lem w u := by
  unfold Arithmetic2.CoreArithmeticNs2070.norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem combinatorics_graph_eq_lem_4348 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w (u ∘ σ) = Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u := by
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem Arithmetic2.LevelSeven.pp
  rw [combinatorics_graph_eq_lem_1654 w u σ]
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    exact Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w (u c.1 * u c.2 * artinGaloisDef_26 D (u c.1 / u c.2) ^ 7) /
        Arithmetic2.CoreArithmeticNs2070.norm_le_lem w u ^ 2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w ((u ∘ σ) c.1 * (u ∘ σ) c.2 *
        artinGaloisDef_26 D ((u ∘ σ) c.1 / (u ∘ σ) c.2) ^ 7) / Arithmetic2.CoreArithmeticNs2070.norm_le_lem w u ^ 2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using h

theorem combinatorics_graph_lt_lem_114 (a x : Γ) (ha : a ≠ 0) : (a ^ 4) ^ 2 * (x / a) ^ 7 / a = x ^ 7 := by
  rw [div_eq_iff ha, div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 7 ha), ← pow_mul,
    mul_assoc, ← pow_succ', mul_comm]

theorem combinatorics_graph_lt_lem_512 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) :
    S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D S.δ0 q0 u) ^ 7 < max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u) ^ 2 := by
  obtain ⟨_, hu, _, _, _, h_le_hyp_4390, IsConvexMeasureExistsPred82, hO⟩ := hS
  have core_arithmetic_eq_lem_7230 := combinatorics_graph_eq_lem_4092 S.polynomial_rings_lt_lem_158 u hO
  have hnot : ∀ i, ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i u) := fun i h =>
    IsConvexMeasureExistsPred82 ⟨i, lt_of_lt_of_eq h.1 (by exact combinatorics_graph_eq_lem_4348 D S.polynomial_rings_lt_lem_158 u (Equiv.swap 1 i.succ))⟩
  have h1 := h_le_hyp_4390 (Equiv.refl _) (complexAnalyticDef_2 D S.δ0 q0 u / u 0)
  simp only [Equiv.coe_refl, Function.comp_id] at h1
  have h2 := h1 (Or.inr ⟨hnot, Or.inl ⟨core_arithmetic_eq_lem_7230 0, rfl⟩⟩)
  have ha : Arithmetic2.CoreArithmeticNs2070.norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := by
    rw [← core_arithmetic_eq_lem_7230 0]
    exact (Valuation.ne_zero_iff _).mpr (hu.ne 0)
  have mvpoly_poly_tot_deg_le_lem_206 : S.polynomial_rings_lt_lem_158 (∏ i, u i) = Arithmetic2.CoreArithmeticNs2070.norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 4 := by
    rw [map_prod, Fin.prod_univ_four, core_arithmetic_eq_lem_7230 0, core_arithmetic_eq_lem_7230 1, core_arithmetic_eq_lem_7230 2, core_arithmetic_eq_lem_7230 3]
    simp only [pow_succ, pow_zero, one_mul]
  have h_eq_hyp_2426 : nu_2 S.polynomial_rings_lt_lem_158 u (complexAnalyticDef_2 D S.δ0 q0 u / u 0) = (S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D S.δ0 q0 u) ^ 7) ^ 7 := by
    unfold nu_2
    rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, mvpoly_poly_tot_deg_le_lem_206, core_arithmetic_eq_lem_7230 0,
      combinatorics_graph_lt_lem_114 _ _ ha]
  have hR : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u =
      (max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u) ^ 2) ^ 7 := by
    rw [PolynomialRingsNs1248, dif_neg IsConvexMeasureExistsPred82, ← pow_mul]
    rfl
  rw [h_eq_hyp_2426, hR] at h2
  refine lt_of_not_ge fun hc => ?_
  exact absurd (pow_le_pow_left' hc 7) (not_le.mpr h2)

theorem combinatorics_graph_le_lem_2372 {F : Type} [Field F] (w : Valuation F Γ) (M : Γ) (x y : F)
    (hx : w x ^ 7 ≤ M) (hy : w y ^ 7 ≤ M) : w (x + y) ^ 7 ≤ M := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact (pow_le_pow_left' h 7).trans hx
  · exact (pow_le_pow_left' h 7).trans hy

theorem combinatorics_graph_lt_lem_142 {F : Type} [Field F] (w : Valuation F Γ) (M : Γ) (x y : F)
    (hx : w x ^ 7 < M) (hy : w y ^ 7 < M) : w (x + y) ^ 7 < M := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' h 7) hx
  · exact lt_of_le_of_lt (pow_le_pow_left' h 7) hy

theorem combinatorics_graph_lt_lem_174 {F : Type} [Field F] (w : Valuation F Γ) (M : Γ) (k y z : F)
    (hk : w k < 1) (hy : w y ^ 7 ≤ M) (hz : w z ^ 7 ≤ M) (hM : 0 < M) :
    w (k * y * z) ^ 7 < M ^ 2 := by
  have h_le_hyp_1504 : w k ^ 7 < 1 := pow_lt_one₀ zero_le hk (by norm_num)
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM.ne'
  rw [map_mul, map_mul, mul_pow, mul_pow, mul_assoc]
  calc w k ^ 7 * (w y ^ 7 * w z ^ 7) ≤ w k ^ 7 * M ^ 2 := by
        rw [sq]; exact mul_le_mul' le_rfl (mul_le_mul' hy hz)
    _ < 1 * M ^ 2 := mul_lt_mul_of_pos_right h_le_hyp_1504 (zero_lt_iff.mpr hM2)
    _ = M ^ 2 := one_mul _

theorem combinatorics_graph_le_lem_872 {F : Type} [Field F] (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (h_le_hyp_11598 : (2 : F) ≠ 0) (hA : ConvexMeasureNs14 2 w δ) (hF : CombinatoricsGraphStruct30 w δ q) (g : F) (hg : w (g - 1) < 1) :
    ∃ s r : F, q g / g ^ 2 = s ^ 2 + r ∧ w s ≤ 1 ∧ w r < 1 := by
  set e := g - 1 with he
  have IsSumExistsPred28 : g = 1 + e := by rw [he]; ring
  have h_step_hyp_20044 : w g = 1 := by
    rw [IsSumExistsPred28, Valuation.map_add_eq_of_lt_left w (by rwa [w.map_one])]; exact w.map_one
  have hg0 : g ≠ 0 := by intro h; rw [h, w.map_zero] at h_step_hyp_20044; exact zero_ne_one h_step_hyp_20044
  have h_ne_zero_hyp_1936 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h_le_hyp_11598
  have hmax : max (w 1) (w e) = 1 := by rw [w.map_one]; exact max_eq_left hg.le
  have core_arithmetic_eq_lem_3242 : w (δ 1) ≤ w 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, w.map_one, Nat.cast_ofNat] at this
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
  have hΔ : w (δ (1 + e) - δ 1 - δ e) ≤ w 2 := by
    have := hA.add 1 e
    rwa [hmax, Nat.cast_ofNat, mul_one] at this
  have polynomial_rings_eq_lem_774 : w (q 1 + (δ 1 / 2) ^ 2) ≤ w 2 := by
    have := hF.mul 1 1
    simp only [mul_one, one_mul, one_pow, w.map_one] at this
    rwa [show q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2 = -(q 1 + (δ 1 / 2) ^ 2) by ring,
      Valuation.map_neg] at this
  have hqa : w (q (1 + e) - q 1 - q e - 1 * e - ((δ (1 + e) - δ 1 - δ e) / 2) ^ 2) ≤ w 2 := by
    have := hF.add 1 e
    rwa [hmax, one_pow, mul_one] at this
  have h_step_hyp_14030 : w (q e) < 1 := lt_of_le_of_lt (hF.bound e) (pow_lt_one₀ zero_le hg (by norm_num))
  set Δ := δ (1 + e) - δ 1 - δ e with h_step_hyp_61278
  set s0 := (Δ + δ 1) / 2 with hs0
  have h_step_hyp_26216 : w s0 ≤ 1 := by
    have h : w (Δ + δ 1) ≤ w 2 := (w.map_add _ _).trans (max_le hΔ core_arithmetic_eq_lem_3242)
    have h' : s0 * 2 = Δ + δ 1 := by rw [hs0]; field_simp
    have h'' : w s0 * w 2 ≤ 1 * w 2 := by rw [← map_mul, h', one_mul]; exact h
    by_contra hc
    rw [not_le] at hc
    exact absurd h'' (not_le.mpr (mul_lt_mul_of_pos_right hc (zero_lt_iff.mpr h_ne_zero_hyp_1936)))
  set abelianHeightsDef_526 := q g - s0 ^ 2 with hr0
  have h_poly_hyp_34 : abelianHeightsDef_526 = (q (1 + e) - q 1 - q e - 1 * e - (Δ / 2) ^ 2) + (q 1 + (δ 1 / 2) ^ 2) +
      q e + e + (-(δ 1 * s0)) := by
    rw [hr0, hs0, IsSumExistsPred28]; field_simp; ring
  have hds : w (-(δ 1 * s0)) < 1 := by
    rw [Valuation.map_neg, map_mul]
    calc w (δ 1) * w s0 ≤ w 2 * 1 := mul_le_mul' core_arithmetic_eq_lem_3242 h_step_hyp_26216
      _ < 1 := by rwa [mul_one]
  have h_mem_hyp_1344 : w abelianHeightsDef_526 < 1 := by
    rw [h_poly_hyp_34]
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ hds)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ hg)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ h_step_hyp_14030)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ (lt_of_le_of_lt polynomial_rings_eq_lem_774 h2))
    exact lt_of_le_of_lt hqa h2
  refine ⟨s0 / g, abelianHeightsDef_526 / g ^ 2, ?_, ?_, ?_⟩
  · rw [show q g = s0 ^ 2 + abelianHeightsDef_526 by rw [hr0]; ring]; field_simp
  · rw [map_div₀, h_step_hyp_20044, div_one]; exact h_step_hyp_26216
  · rw [map_div₀, map_pow, h_step_hyp_20044, one_pow, div_one]; exact h_mem_hyp_1344

theorem combinatorics_graph_lt_lem_688 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (δ q : F → F) (hL : Loc)
    (hu : CoreArithmeticOneNs D u) (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (hF : CombinatoricsGraphStruct30 w δ q) (hO : IsCombinatoricsGraphLtPred26 w u) :
    w (artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 2 / u 3)) ^ 7 ≤ tensor_liouville_eq_lem D w u ^ 2 ∧
    ∃ X : F, w (complexAnalyticDef_2 D δ q u - X ^ 2 - artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 2 / u 3)) ^ 7 <
        max (tensor_liouville_eq_lem D w u) (w X ^ 7) ^ 2 ∧
      w (combinatoricsGraphDef_306 D δ (-u 1 / u 3) (-u 2 / u 3)) ^ 7 ≤ max (tensor_liouville_eq_lem D w u) (w X ^ 7) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_le_hyp_11598 : (2 : F) ≠ 0 := two_ne_zero
  have hN : ∀ i, w (u i) = norm_le_lem w u := by
    intro i
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hle : w (u i) ≤ norm_le_lem w u :=
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    refine le_antisymm hle ?_
    by_contra hc
    rw [not_le] at hc
    have hj' : w (u i) < w (u j) := by rw [← hj]; exact hc
    have := hO i j
    rw [Valuation.map_add_eq_of_lt_right w hj', ← hj] at this
    exact lt_irrefl _ (this.trans_le le_rfl)
  have val_fld_4070 : norm_le_lem w u ≠ 0 := by rw [← hN 0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hpp : ∀ i j, pp D w u i j = w (artinGaloisDef_26 D (u i / u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [map_mul, map_mul, map_pow, hN i, hN j, ← sq]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 val_fld_4070)
  have hle : ∀ i j, w (artinGaloisDef_26 D (u i / u j)) ^ 7 ≤ tensor_liouville_eq_lem D w u := by
    intro i j
    rw [← hpp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have h_lt_hyp_838 : 0 < tensor_liouville_eq_lem D w u := by
    obtain ⟨i, j, hij⟩ := hu.core_arithmetic_exists_lem_1016
    have hx : u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
    have ho : artinGaloisDef_26 D (u i / u j) ≠ 0 := div_ne_zero hij hx
    have : w (artinGaloisDef_26 D (u i / u j)) ^ 7 ≠ 0 := pow_ne_zero 7 ((Valuation.ne_zero_iff w).mpr ho)
    exact lt_of_lt_of_le (zero_lt_iff.mpr this) (hle i j)
  have hom : ∀ i, artinGaloisDef_26 D (-u i / u 3) = artinGaloisDef_26 D (u i / u 3) := by
    intro i
    unfold artinGaloisDef_26
    rw [neg_div, map_neg, neg_div_neg_eq]
  have h_le_hyp_7358 : ∀ i, w (-u i / u 3 - 1) < 1 := by
    intro i
    have e1 : -u i / u 3 - 1 = -((u i + u 3) / u 3) := by field_simp [hu.ne 3]; ring
    rw [e1, Valuation.map_neg, map_div₀, hN 3]
    by_contra hc
    rw [not_lt] at hc
    have h1 := mul_le_mul' hc (le_refl (norm_le_lem w u))
    rw [one_mul, div_mul_cancel₀ _ val_fld_4070] at h1
    exact absurd (hO i 3) (not_lt.mpr h1)
  obtain ⟨sg, polynomial_rings_eq_lem_3886, hsg, h_le_hyp_14300, h_step_hyp_47050⟩ := combinatorics_graph_le_lem_872 w δ q h2 h_le_hyp_11598 hA hF _ (h_le_hyp_7358 1)
  obtain ⟨sh, matrixLinearDef_284, h_coeff_eq_hyp_48, h_step_hyp_27450, h_step_hyp_13712⟩ := combinatorics_graph_le_lem_872 w δ q h2 h_le_hyp_11598 hA hF _ (h_le_hyp_7358 2)
  have h_step_hyp_32114 : complexAnalyticDef_2 D δ q u = combinatoricsGraphDef_306 D δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 +
      (sg ^ 2 + polynomial_rings_eq_lem_3886) * artinGaloisDef_26 D (u 2 / u 3) ^ 2 + (sh ^ 2 + matrixLinearDef_284) * artinGaloisDef_26 D (u 1 / u 3) ^ 2 +
      artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 2 / u 3) := by
    unfold complexAnalyticDef_2 sum_eq_lem_32
    rw [hsg, h_coeff_eq_hyp_48, hom 1, hom 2]
  set a := artinGaloisDef_26 D (u 1 / u 3) with ha
  set c := artinGaloisDef_26 D (u 2 / u 3) with hc
  set n := combinatoricsGraphDef_306 D δ (-u 1 / u 3) (-u 2 / u 3) with hn
  have h_le_hyp_9924 : w a ^ 7 ≤ tensor_liouville_eq_lem D w u := hle 1 3
  have h_le_hyp_11080 : w c ^ 7 ≤ tensor_liouville_eq_lem D w u := hle 2 3
  refine ⟨?_, n + sg * c + sh * a, ?_⟩
  · rw [map_mul, mul_pow, sq]
    exact mul_le_mul' h_le_hyp_9924 h_le_hyp_11080
  set X := n + sg * c + sh * a with hX
  set M := max (tensor_liouville_eq_lem D w u) (w X ^ 7) with hM
  have prop_fld_1538 : 0 < M := lt_of_lt_of_le h_lt_hyp_838 (le_max_left _ _)
  have haM : w a ^ 7 ≤ M := h_le_hyp_9924.trans (le_max_left _ _)
  have hcM : w c ^ 7 ≤ M := h_le_hyp_11080.trans (le_max_left _ _)
  have h_step_hyp_34626 : w X ^ 7 ≤ M := le_max_right _ _
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ s y : F, w s ≤ 1 → w y ^ 7 ≤ M → w (-(s * y)) ^ 7 ≤ M := by
    intro s y hs hy
    rw [Valuation.map_neg, map_mul]
    exact (pow_le_pow_left' (mul_le_of_le_one_left' hs) 7).trans hy
  have h_le_hyp_11278 : w n ^ 7 ≤ M := by
    have e2 : n = X + -(sg * c) + -(sh * a) := by rw [hX]; ring
    rw [e2]
    exact combinatorics_graph_le_lem_2372 w M _ _ (combinatorics_graph_le_lem_2372 w M _ _ h_step_hyp_34626 (polynomial_rings_eq_of_mvpoly_poly_lem_560 _ _ h_le_hyp_14300 hcM))
      (polynomial_rings_eq_of_mvpoly_poly_lem_560 _ _ h_step_hyp_27450 haM)
  refine ⟨?_, h_le_hyp_11278⟩
  have h2s : ∀ s : F, w s ≤ 1 → w (-(2 * s)) < 1 := by
    intro s hs
    rw [Valuation.map_neg, map_mul]
    calc w 2 * w s ≤ w 2 * 1 := mul_le_mul' le_rfl hs
      _ < 1 := by rwa [mul_one]
  have h_step_hyp_62260 : w (-(2 * sg * sh)) < 1 := by
    rw [Valuation.map_neg, map_mul, map_mul]
    calc w 2 * w sg * w sh ≤ w 2 * 1 * 1 := mul_le_mul' (mul_le_mul' le_rfl h_le_hyp_14300) h_step_hyp_27450
      _ < 1 := by rwa [mul_one, mul_one]
  have matrix_linear_eq_lem_9940 : complexAnalyticDef_2 D δ q u - X ^ 2 - a * c = polynomial_rings_eq_lem_3886 * c * c + matrixLinearDef_284 * a * a + (-(2 * sg)) * n * c +
      (-(2 * sh)) * n * a + (-(2 * sg * sh)) * a * c := by
    rw [h_step_hyp_32114, hX]; ring
  rw [matrix_linear_eq_lem_9940]
  refine combinatorics_graph_lt_lem_142 w _ _ _ ?_ (combinatorics_graph_lt_lem_174 w M _ _ _ h_step_hyp_62260 haM hcM prop_fld_1538)
  refine combinatorics_graph_lt_lem_142 w _ _ _ ?_ (combinatorics_graph_lt_lem_174 w M _ _ _ (h2s _ h_step_hyp_27450) h_le_hyp_11278 haM prop_fld_1538)
  refine combinatorics_graph_lt_lem_142 w _ _ _ ?_ (combinatorics_graph_lt_lem_174 w M _ _ _ (h2s _ h_le_hyp_14300) h_le_hyp_11278 hcM prop_fld_1538)
  exact combinatorics_graph_lt_lem_142 w _ _ _ (combinatorics_graph_lt_lem_174 w M _ _ _ h_step_hyp_47050 hcM hcM prop_fld_1538)
    (combinatorics_graph_lt_lem_174 w M _ _ _ h_step_hyp_13712 haM haM prop_fld_1538)

theorem combinatorics_graph_eq_zero_lem_146 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {p : ℕ}
    (hA : ConvexMeasureNs14 p w δ) : δ 0 = 0 := by
  have h := hA.mul 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero] at h
  simpa using h

theorem combinatorics_graph_le_lem_458 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : ConvexMeasureNs14 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 := combinatorics_graph_eq_zero_lem_146 hA
  have h1 := hA.mul 1 1
  have h2 := hA.add 1 (-1)
  simp only [mul_one, one_mul, map_one, Valuation.map_neg, max_self, add_neg_cancel, h0,
    Nat.cast_ofNat] at h1 h2
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) + (δ 1 - δ 1 - δ 1) := by ring
  rw [e]
  exact Valuation.map_add_le w (by rwa [Valuation.map_neg]) h1

theorem combinatorics_graph_le_lem_2060 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (h : w (x - y) ≤ M) (hy : w y ≤ M) : w x ≤ M := by
  simpa using Valuation.map_add_le w h hy

theorem combinatorics_graph_eq_lem_2916 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := by
  simp [artinGaloisDef_26, neg_div_neg_eq]

theorem combinatorics_graph_eq_lem_6026 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : combinatoricsGraphDef_306 D δ g h = -combinatoricsGraphDef_306 D δ h g := by
  simp only [combinatoricsGraphDef_306, symbol]
  ring

theorem combinatorics_graph_le_lem_50 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ) (h_ne_zero_hyp_556 : (2 : F) ≠ 0) {g g' h : F}
    (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (g * g') h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g' h) ≤ w (artinGaloisDef_26 D h) := by
  have hm := hA.mul g g'
  simp only [Nat.cast_ofNat] at hm
  obtain ⟨A, h_step_hyp_60346⟩ : ∃ A, A = δ (g * g') - g * δ g' - g' * δ g := ⟨_, rfl⟩
  rw [← h_step_hyp_60346] at hm
  have e : combinatoricsGraphDef_306 D δ (g * g') h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g' h = A * artinGaloisDef_26 D h / (g * g' * 2) := by
    have hd : δ (g * g') = A + g * δ g' + g' * δ g := by rw [h_step_hyp_60346]; ring
    simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, hd, Derivation.leibniz, smul_eq_mul]
    field_simp
    ring
  rw [e, map_div₀, map_mul, map_mul, map_mul]
  have hpos : 0 < w g * w g' * w 2 := by
    simp only [zero_lt_iff, ne_eq, mul_eq_zero, Valuation.zero_iff, not_or]
    exact ⟨⟨hg, hg'⟩, h_ne_zero_hyp_556⟩
  rw [div_le_iff₀ hpos]
  calc w A * w (artinGaloisDef_26 D h) ≤ w 2 * (w g * w g') * w (artinGaloisDef_26 D h) := mul_le_mul_left hm _
    _ = w (artinGaloisDef_26 D h) * (w g * w g' * w 2) := by ac_rfl

theorem combinatorics_graph_le_lem_3002 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ) (h_ne_zero_hyp_556 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : w (combinatoricsGraphDef_306 D δ (-g) h - combinatoricsGraphDef_306 D δ g h) ≤ w (artinGaloisDef_26 D h) := by
  have h1 := combinatorics_graph_le_lem_50 D w δ hA h_ne_zero_hyp_556 (neg_ne_zero.mpr one_ne_zero) hg hh
  rw [neg_one_mul] at h1
  have h0 : w (combinatoricsGraphDef_306 D δ (-1) h) ≤ w (artinGaloisDef_26 D h) := by
    have hn := combinatorics_graph_le_lem_458 hA
    have e : combinatoricsGraphDef_306 D δ (-1) h = -(δ (-1) * artinGaloisDef_26 D h / 2) := by
      simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, map_neg, Derivation.map_one_eq_zero, neg_zero, mul_zero,
        sub_zero]
      field_simp
    rw [e, Valuation.map_neg, map_div₀, map_mul]
    have hp : 0 < w 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h_ne_zero_hyp_556)
    rw [div_le_iff₀ hp]
    calc w (δ (-1)) * w (artinGaloisDef_26 D h) ≤ w 2 * w (artinGaloisDef_26 D h) := mul_le_mul_left hn _
      _ = w (artinGaloisDef_26 D h) * w 2 := mul_comm _ _
  have e2 : combinatoricsGraphDef_306 D δ (-g) h - combinatoricsGraphDef_306 D δ g h =
      (combinatoricsGraphDef_306 D δ (-g) h - combinatoricsGraphDef_306 D δ (-1) h - combinatoricsGraphDef_306 D δ g h) + combinatoricsGraphDef_306 D δ (-1) h := by ring
  rw [e2]
  exact Valuation.map_add_le w h1 h0

theorem combinatorics_graph_le_lem_790 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ)
    (h_ne_zero_hyp_556 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (combinatoricsGraphDef_306 D δ g (-h) - combinatoricsGraphDef_306 D δ g h) ≤ w (artinGaloisDef_26 D g) := by
  have e : combinatoricsGraphDef_306 D δ g (-h) - combinatoricsGraphDef_306 D δ g h = -(combinatoricsGraphDef_306 D δ (-h) g - combinatoricsGraphDef_306 D δ h g) := by
    rw [combinatorics_graph_eq_lem_6026 D δ g (-h), combinatorics_graph_eq_lem_6026 D δ g h]
    ring
  rw [e, Valuation.map_neg]
  exact combinatorics_graph_le_lem_3002 D w δ hA h_ne_zero_hyp_556 hh hg

theorem combinatorics_graph_le_lem_1218 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ)
    (h_ne_zero_hyp_556 : (2 : F) ≠ 0) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (g / g') h - (combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g' h)) ≤ w (artinGaloisDef_26 D h) := by
  have h1 := combinatorics_graph_le_lem_50 D w δ hA h_ne_zero_hyp_556 (div_ne_zero hg hg') hg' hh
  rw [div_mul_cancel₀ g hg'] at h1
  have e : combinatoricsGraphDef_306 D δ (g / g') h - (combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g' h) =
      -(combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ (g / g') h - combinatoricsGraphDef_306 D δ g' h) := by ring
  rw [e, Valuation.map_neg]
  exact h1

theorem combinatorics_graph_le_lem_1760 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ)
    (h_ne_zero_hyp_556 : (2 : F) ≠ 0) {g h h' : F} (hg : g ≠ 0) (hh : h ≠ 0) (hh' : h' ≠ 0) :
    w (combinatoricsGraphDef_306 D δ g (h / h') - (combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g h')) ≤ w (artinGaloisDef_26 D g) := by
  have e : combinatoricsGraphDef_306 D δ g (h / h') - (combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g h') =
      -(combinatoricsGraphDef_306 D δ (h / h') g - (combinatoricsGraphDef_306 D δ h g - combinatoricsGraphDef_306 D δ h' g)) := by
    rw [combinatorics_graph_eq_lem_6026 D δ g (h / h'), combinatorics_graph_eq_lem_6026 D δ g h, combinatorics_graph_eq_lem_6026 D δ g h']
    ring
  rw [e, Valuation.map_neg]
  exact combinatorics_graph_le_lem_1218 D w δ hA h_ne_zero_hyp_556 hh hh' hg

theorem combinatorics_graph_le_lem_2572 {F : Type} [Field F] (w : Valuation F Γ) {x y z X Y Z : F} {M : Γ}
    (hx : w x = w z) (hy : w y = w z) (hz : z ≠ 0) (hk : w (y * X + x * Y) ≤ w (z * Z))
    (hX : w X ≤ M) (IsConvexMeasureExistsPred82 : w Z ≤ M) : w Y ≤ M := by
  have h_step_hyp_21172 : 0 < w z := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hz)
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact h_step_hyp_21172.ne hx
  have e : Y = ((y * X + x * Y) - y * X) / x := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hx0]
  rw [e, map_div₀, hx, div_le_iff₀ h_step_hyp_21172]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · refine hk.trans ?_
    rw [map_mul, mul_comm]
    exact mul_le_mul_left IsConvexMeasureExistsPred82 _
  · rw [map_mul, hy, mul_comm]
    exact mul_le_mul_left hX _

theorem combinatorics_graph_prop_lem_1138 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : CoreArithmeticOneNs D u) (σ : Equiv.Perm (Fin 4)) : CoreArithmeticOneNs D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_le_lem_214 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (δ q : F → F) (hL : Loc)
    (hu : CoreArithmeticOneNs D u) (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (hF : CombinatoricsGraphStruct30 w δ q) (hO : IsCombinatoricsGraphLtPred26 w u) :
    combinatoricsGraphDef_136 D w δ u ≤ max (tensor_liouville_eq_lem D w u) (w (combinatoricsGraphDef_306 D δ (-u 1 / u 3) (-u 2 / u 3)) ^ 7) := by
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  obtain ⟨⟨-, -, h_step_hyp_25218, -⟩, -⟩ := hL
  have coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0 := hu.ne
  have core_arithmetic_eq_lem_7230 : ∀ i, w (u i) = norm_le_lem w u := by
    intro i
    have hle : w (u i) ≤ norm_le_lem w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    by_contra hne'
    have hlt : w (u i) < w (u j) := lt_of_lt_of_eq (lt_of_le_of_ne hle hne') hj
    have h := hO i j
    rw [Valuation.map_add_eq_of_lt_right w hlt] at h
    exact (lt_irrefl _) (lt_of_lt_of_eq h hj)
  have val_fld_4070 : norm_le_lem w u ≠ 0 := by
    rw [← core_arithmetic_eq_lem_7230 0]
    exact (Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 0)
  have hnA : ∀ v : Fin 4 → F, (∀ i, w (v i) = norm_le_lem w u) → norm_le_lem w v = norm_le_lem w u := by
    intro v core_arithmetic_eq_lem_15176
    refine le_antisymm (Finset.sup_le fun i _ => (core_arithmetic_eq_lem_15176 i).le) ?_
    rw [← core_arithmetic_eq_lem_15176 0]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
  have hjk : ∀ v : Fin 4 → F, (∀ i, w (v i) = norm_le_lem w u) →
      det_deriv_eq_lem_6 D w δ v = w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 := by
    intro v core_arithmetic_eq_lem_15176
    unfold det_deriv_eq_lem_6
    rw [hnA v core_arithmetic_eq_lem_15176, map_mul, map_pow, map_prod]
    simp only [core_arithmetic_eq_lem_15176, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 4 val_fld_4070)
  obtain ⟨E, h_step_hyp_46612⟩ : ∃ E, E = Finset.univ.sup fun c : Fin 4 × Fin 4 =>
      w (artinGaloisDef_26 D (u c.1 / u c.2)) := ⟨_, rfl⟩
  have hE : ∀ i j, w (artinGaloisDef_26 D (u i / u j)) ≤ E := fun i j => by
    rw [h_step_hyp_46612]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (artinGaloisDef_26 D (u c.1 / u c.2)))
      (Finset.mem_univ (i, j))
  have h_le_hyp_13712 : E ^ 7 ≤ tensor_liouville_eq_lem D w u := by
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun c : Fin 4 × Fin 4 => w (artinGaloisDef_26 D (u c.1 / u c.2)))
    have hc' : E = w (artinGaloisDef_26 D (u c.1 / u c.2)) := h_step_hyp_46612.trans hc
    have hp : pp D w u c.1 c.2 = w (artinGaloisDef_26 D (u c.1 / u c.2)) ^ 7 := by
      unfold pp
      rw [map_mul, map_mul, map_pow, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, ← sq]
      exact mul_div_cancel_left₀ _ (pow_ne_zero 2 val_fld_4070)
    rw [hc', ← hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ c)
  obtain ⟨M, h_step_hyp_22732⟩ : ∃ M, M = max E (w (combinatoricsGraphDef_306 D δ (-u 1 / u 3) (-u 2 / u 3))) := ⟨_, rfl⟩
  have hom : ∀ i j, w (artinGaloisDef_26 D (u i / u j)) ≤ M := fun i j => by
    rw [h_step_hyp_22732]
    exact le_max_of_le_left (hE i j)
  have h3 : u 3 ≠ 0 := coeff_ne_zero_of_val_lem 3
  have hq : ∀ i j, u i / u j ≠ 0 := fun i j => div_ne_zero (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j)
  have s0 : w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)) ≤ M := by
    have matrix_eq_zero_lem_168 : w (combinatoricsGraphDef_306 D δ (-(u 1 / u 3)) (-(u 2 / u 3))) ≤ M := by
      rw [h_step_hyp_22732, ← neg_div, ← neg_div]
      exact le_max_right _ _
    have hA1 := combinatorics_graph_le_lem_3002 D w δ hA h_ne_zero_hyp_556 (hq 1 3) (neg_ne_zero.mpr (hq 2 3))
    rw [combinatorics_graph_eq_lem_2916, Valuation.map_sub_swap] at hA1
    have hB := combinatorics_graph_le_lem_2060 w (hA1.trans (hom 2 3)) matrix_eq_zero_lem_168
    have hA2 := combinatorics_graph_le_lem_790 D w δ hA h_ne_zero_hyp_556 (hq 1 3) (hq 2 3)
    rw [Valuation.map_sub_swap] at hA2
    exact combinatorics_graph_le_lem_2060 w (hA2.trans (hom 1 3)) hB
  have core_arithmetic_exists_lem_758 := (h_step_hyp_25218 K F D u hu w δ q h2 hA hF (core_arithmetic_eq_lem_7230 3)).1
  have s1 : w (combinatoricsGraphDef_306 D δ (u 0 / u 3) (u 2 / u 3)) ≤ M :=
    combinatorics_graph_le_lem_2572 w ((core_arithmetic_eq_lem_7230 0).trans (core_arithmetic_eq_lem_7230 3).symm) ((core_arithmetic_eq_lem_7230 1).trans (core_arithmetic_eq_lem_7230 3).symm) h3 core_arithmetic_exists_lem_758
      s0 (hom 2 3)
  have h_val_hyp_180 : ∀ i, w ((u ∘ Equiv.swap 1 2) i) = norm_le_lem w u := fun i => core_arithmetic_eq_lem_7230 _
  have core_arithmetic_eq_lem_1694 := (h_step_hyp_25218 K F D (u ∘ Equiv.swap 1 2) (combinatorics_graph_prop_lem_1138 hu _) w δ q h2 hA hF
    (by rw [hnA _ h_val_hyp_180]; exact h_val_hyp_180 3)).1
  have e0 : Equiv.swap (1 : Fin 4) 2 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have e1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := Equiv.swap_apply_left _ _
  have e2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := Equiv.swap_apply_right _ _
  have matrix_linear_eq_lem_9940 : Equiv.swap (1 : Fin 4) 2 3 = 3 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  simp only [Function.comp_apply, e0, e1, e2, matrix_linear_eq_lem_9940] at core_arithmetic_eq_lem_1694
  have s2 : w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3)) ≤ M := by
    have hX : w (combinatoricsGraphDef_306 D δ (u 2 / u 3) (u 1 / u 3)) ≤ M := by
      rw [combinatorics_graph_eq_lem_6026, Valuation.map_neg]
      exact s0
    have h' := combinatorics_graph_le_lem_2572 w ((core_arithmetic_eq_lem_7230 0).trans (core_arithmetic_eq_lem_7230 3).symm) ((core_arithmetic_eq_lem_7230 2).trans (core_arithmetic_eq_lem_7230 3).symm)
      h3 core_arithmetic_eq_lem_1694 hX (hom 1 3)
    rw [combinatorics_graph_eq_lem_6026, Valuation.map_neg]
    exact h'
  have hba : (u 1 / u 3) / (u 0 / u 3) = u 1 / u 0 := by field_simp
  have hca : (u 2 / u 3) / (u 0 / u 3) = u 2 / u 0 := by field_simp
  have witt_subspace_eq_lem_2272 : w (combinatoricsGraphDef_306 D δ (u 1 / u 0) (u 2 / u 0)) ≤ M := by
    have t1 := combinatorics_graph_le_lem_1218 D w δ hA h_ne_zero_hyp_556 (hq 1 3) (hq 0 3)
      (div_ne_zero (hq 2 3) (hq 0 3))
    rw [hba, hca] at t1
    have t2 := combinatorics_graph_le_lem_1760 D w δ hA h_ne_zero_hyp_556 (hq 1 3) (hq 2 3) (hq 0 3)
    rw [hca] at t2
    have matrix_linear_le_lem_2088 := combinatorics_graph_le_lem_1760 D w δ hA h_ne_zero_hyp_556 (hq 0 3) (hq 2 3) (hq 0 3)
    rw [hca] at matrix_linear_le_lem_2088
    have prop_fld_1970 : combinatoricsGraphDef_306 D δ (u 0 / u 3) (u 0 / u 3) = 0 := by simp [combinatoricsGraphDef_306, symbol]
    rw [prop_fld_1970, sub_zero] at matrix_linear_le_lem_2088
    have mvpoly_poly_eq_lem_1986 : w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 0)) ≤ M :=
      combinatorics_graph_le_lem_2060 w (t2.trans (hom 1 3)) (Valuation.map_sub_le w s0 s2)
    have polynomial_rings_eq_lem_4406 : w (combinatoricsGraphDef_306 D δ (u 0 / u 3) (u 2 / u 0)) ≤ M := combinatorics_graph_le_lem_2060 w (matrix_linear_le_lem_2088.trans (hom 0 3)) s1
    exact combinatorics_graph_le_lem_2060 w (t1.trans (hom 2 0)) (Valuation.map_sub_le w mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406)
  unfold combinatoricsGraphDef_136
  refine Finset.sup_le fun k _ => ?_
  rw [hjk (u ∘ Equiv.swap 0 k) fun i => core_arithmetic_eq_lem_7230 _]
  have hb : w (combinatoricsGraphDef_306 D δ ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3)) ≤ M := by
    fin_cases k <;> simp [Equiv.swap_apply_def] <;> assumption
  rw [h_step_hyp_22732] at hb
  rcases le_max_iff.mp hb with h | h
  · exact le_max_of_le_left ((pow_le_pow_left' h 7).trans h_le_hyp_13712)
  · exact le_max_of_le_right (pow_le_pow_left' h 7)

theorem combinatorics_graph_le_lem_1598 {F : Type} [Field F] (w : Valuation F Γ) (H X P : F) (e J n : Γ)
    (hP : w P ^ 7 ≤ e ^ 2) (hX : w (H - X ^ 2 - P) ^ 7 < max e (w X ^ 7) ^ 2)
    (hn : n ≤ max e (w X ^ 7)) (matrix_eq_zero_lem_168 : J ≤ max e n) (hH : w H ^ 7 < max e J ^ 2) :
    J ≤ e ∧ w H ^ 7 < e ^ 2 := by
  have h_step_hyp_48280 : J ≤ e := by
    by_contra hc
    push Not at hc
    have abs_exists_lem_488 : e < n := by
      rcases lt_max_iff.1 (lt_of_lt_of_le hc matrix_eq_zero_lem_168) with h | h
      · exact absurd h (lt_irrefl e)
      · exact h
    have h_exists_hyp_54 : J ≤ n := by rwa [max_eq_right abs_exists_lem_488.le] at matrix_eq_zero_lem_168
    have h_step_hyp_43492 : e < w X ^ 7 := by
      rcases lt_max_iff.1 (lt_of_lt_of_le abs_exists_lem_488 hn) with h | h
      · exact absurd h (lt_irrefl e)
      · exact h
    rw [max_eq_right h_step_hyp_43492.le] at hX hn
    have hsq : (w X ^ 7) ^ 2 = w (X ^ 2) ^ 7 := by
      simp only [w.map_pow, ← pow_mul]
    have hP2 : w P < w (X ^ 2) := by
      apply lt_of_pow_lt_pow_left' 7
      rw [← hsq]
      exact lt_of_le_of_lt hP (pow_lt_pow_left₀ h_step_hyp_43492 zero_le two_ne_zero)
    have hR : w (H - X ^ 2 - P) < w (X ^ 2) := by
      apply lt_of_pow_lt_pow_left' 7
      rwa [← hsq]
    have h_step_hyp_47216 : w (P + (H - X ^ 2 - P)) < w (X ^ 2) := w.map_add_lt hP2 hR
    have h_cont_hyp_184 : w H = w (X ^ 2) := by
      have hsplit : H = X ^ 2 + (P + (H - X ^ 2 - P)) := by ring
      rw [hsplit, w.map_add_eq_of_lt_left h_step_hyp_47216]
    have h_eq_hyp_6070 : max e J ^ 2 ≤ w H ^ 7 := by
      rw [max_eq_right hc.le, h_cont_hyp_184, ← hsq]
      exact pow_le_pow_left' (h_exists_hyp_54.trans hn) 2
    exact absurd hH (not_lt.2 h_eq_hyp_6070)
  refine ⟨h_step_hyp_48280, ?_⟩
  rwa [max_eq_left h_step_hyp_48280] at hH

theorem combinatorics_graph_eq_lem_4846 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (c : Γ)
    (core_arithmetic_eq_lem_15176 : ∀ k, w (v k) = c) : norm_le_lem w v = c := by
  apply le_antisymm
  · exact Finset.sup_le fun k _ => (core_arithmetic_eq_lem_15176 k).le
  · rw [← core_arithmetic_eq_lem_15176 0]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)

theorem combinatorics_graph_eq_lem_6226 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (c : Γ) (core_arithmetic_eq_lem_15176 : ∀ k, w (v k) = c) (hc : c ≠ 0)
    (i j : Fin 4) : pp D w v i j = w (artinGaloisDef_26 D (v i / v j)) ^ 7 := by
  unfold pp
  rw [combinatorics_graph_eq_lem_4846 w v c core_arithmetic_eq_lem_15176, map_mul, map_mul, map_pow, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176,
    show c * c * w (artinGaloisDef_26 D (v i / v j)) ^ 7 = w (artinGaloisDef_26 D (v i / v j)) ^ 7 * c ^ 2 by
      rw [sq, mul_comm]]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ hc)

theorem combinatorics_graph_eq_lem_1152 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D x - artinGaloisDef_26 D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold artinGaloisDef_26
  rw [h]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_1078 {F : Type} [Field F] {w : Valuation F Γ} {u : Fin 4 → F}
    (hO : IsCombinatoricsGraphLtPred26 w u) (k : Fin 4) : w (u k) = norm_le_lem w u := by
  obtain ⟨linear_recurrence_eq_lem_476, -, core_arithmetic_exists_lem_758⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have hle : w (u k) ≤ norm_le_lem w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have h1 : w (u linear_recurrence_eq_lem_476) = norm_le_lem w u := core_arithmetic_exists_lem_758.symm
  have h2 := hO linear_recurrence_eq_lem_476 k
  rw [Valuation.map_add_eq_of_lt_left w (h1 ▸ hlt), h1] at h2
  exact lt_irrefl _ h2

theorem combinatorics_graph_prop_lem_946 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) (X : F)
    (hX : S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D S.δ0 q0 u - X ^ 2 - artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 2 / u 3)) ^ 7 <
      max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (S.polynomial_rings_lt_lem_158 X ^ 7) ^ 2)
    (hH : S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D S.δ0 q0 u) ^ 7 < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 2) :
    IsCombinatoricsGraphPropPred10 u S (X / artinGaloisDef_26 D (u 1 / u 3)) := by
  obtain ⟨-, hu, -, -, -, -, IsConvexMeasureExistsPred82, hO⟩ := hS
  have hN : ∀ k, S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u := combinatorics_graph_eq_lem_1078 hO
  have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := by
    rw [← hN 0]
    exact (map_ne_zero S.polynomial_rings_lt_lem_158).2 (hu.ne 0)
  have hpp : ∀ i j, pp D S.polynomial_rings_lt_lem_158 u i j = S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u i / u j)) ^ 7 :=
    combinatorics_graph_eq_lem_6226 D S.polynomial_rings_lt_lem_158 u _ hN val_fld_4070
  have h_step_hyp_16922 : ∀ (t : Fin 3) i j,
      pp D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 t u) i j = S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (coreArithmeticDef_2112 t u i / coreArithmeticDef_2112 t u j)) ^ 7 :=
    fun t => combinatorics_graph_eq_lem_6226 D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 t u) _ (fun k => hN _) val_fld_4070
  have hx : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (hu.ne k) (hu.ne 3)
  have hdiff : ∀ i j, artinGaloisDef_26 D (u i / u j) = artinGaloisDef_26 D (u i / u 3) - artinGaloisDef_26 D (u j / u 3) := by
    intro i j
    rw [← combinatorics_graph_eq_lem_1152 D (hx i) (hx j)]
    congr 1
    field_simp [hu.ne i, hu.ne j, hu.ne 3]
  have h_step_hyp_36580 : artinGaloisDef_26 D (u 3 / u 3) = 0 := by
    rw [div_self (hu.ne 3)]
    simp [artinGaloisDef_26]
  obtain ⟨M, hM⟩ : ∃ M, M = max (max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 0 / u 3))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3))))
      (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3))) := ⟨_, rfl⟩
  have haM : ∀ k, S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u k / u 3)) ≤ M := by
    intro k
    fin_cases k <;> simp [hM, h_step_hyp_36580]
  have hom : ∀ i j, S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u i / u j)) ≤ M := fun i j => by
    rw [hdiff]
    exact (S.polynomial_rings_lt_lem_158.map_sub _ _).trans (max_le (haM i) (haM j))
  have h_le_hyp_5074 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ≤ M ^ 7 := by
    unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    exact Finset.sup_le fun c _ => by
      rw [hpp]
      exact pow_le_pow_left₀ zero_le (hom _ _) 7
  have h_step_hyp_57316 : ∀ k, S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u k / u 3)) ^ 7 ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u := fun k => by
    rw [← hpp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.polynomial_rings_lt_lem_158 u c.1 c.2)
      (Finset.mem_univ (k, 3))
  have hMk : ∃ k, S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u k / u 3)) = M := by
    rcases le_total (max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 0 / u 3))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3))))
      (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3))) with h | h
    · exact ⟨2, by rw [hM, max_eq_right h]⟩
    · rcases le_total (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 0 / u 3))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3))) with h' | h'
      · exact ⟨1, by rw [hM, max_eq_left h, max_eq_right h']⟩
      · exact ⟨0, by rw [hM, max_eq_left h, max_eq_left h']⟩
  have h_le_hyp_6278 : M ^ 7 ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u := by
    obtain ⟨k, hk⟩ := hMk
    rw [← hk]
    exact h_step_hyp_57316 k
  have prop_fld_1538 : M ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hu.core_arithmetic_exists_lem_1016
    intro h0
    have h1 := hom i j
    rw [h0] at h1
    have h2 := (map_eq_zero S.polynomial_rings_lt_lem_158).1 (le_antisymm h1 zero_le)
    exact div_ne_zero hij (div_ne_zero (hu.ne i) (hu.ne j)) h2
  have h_le_hyp_13140 : 0 < M := zero_lt_iff.2 prop_fld_1538
  have hsum : u 0 / u 3 + u 1 / u 3 + u 2 / u 3 = -1 := by
    have h := hu.eq
    simp only [Fin.sum_univ_four] at h
    field_simp [hu.ne 3]
    linear_combination h
  have hDs : D (u 0 / u 3) + D (u 1 / u 3) + D (u 2 / u 3) = 0 := by
    rw [← map_add, ← map_add, hsum]
    simp
  have hR : artinGaloisDef_26 D (u 0 / u 3) + artinGaloisDef_26 D (u 1 / u 3) + artinGaloisDef_26 D (u 2 / u 3) =
      artinGaloisDef_26 D (u 0 / u 3) * (u 0 / u 3 + 1) + artinGaloisDef_26 D (u 1 / u 3) * (u 1 / u 3 + 1) +
        artinGaloisDef_26 D (u 2 / u 3) * (u 2 / u 3 + 1) := by
    have e : ∀ k, artinGaloisDef_26 D (u k / u 3) * (u k / u 3) = D (u k / u 3) :=
      fun k => div_mul_cancel₀ _ (hx k)
    linear_combination -(e 0) - e 1 - e 2 - hDs
  have hη : ∀ k, S.polynomial_rings_lt_lem_158 (u k / u 3 + 1) < 1 := fun k => by
    rw [show u k / u 3 + 1 = (u k + u 3) / u 3 by field_simp [hu.ne 3], map_div₀, hN 3]
    exact (div_lt_one₀ (zero_lt_iff.2 val_fld_4070)).2 (hO k 3)
  have h_abs_hyp_36 : ∀ k, S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u k / u 3) * (u k / u 3 + 1)) < M := fun k => by
    rw [map_mul]
    calc _ ≤ M * S.polynomial_rings_lt_lem_158 (u k / u 3 + 1) := by gcongr; exact haM k
      _ < M * 1 := mul_lt_mul_of_pos_left (hη     k) h_le_hyp_13140
      _ = M := mul_one M
  have h_step_hyp_16080 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 0 / u 3) + artinGaloisDef_26 D (u 1 / u 3) + artinGaloisDef_26 D (u 2 / u 3)) < M := by
    rw [hR]
    exact S.polynomial_rings_lt_lem_158.map_add_lt (S.polynomial_rings_lt_lem_158.map_add_lt (h_abs_hyp_36 0) (h_abs_hyp_36 1)) (h_abs_hyp_36 2)
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by
    have h := S.small
    simpa using h
  have h_ne_hyp_404 : ∀ y, S.polynomial_rings_lt_lem_158 y ≤ M → S.polynomial_rings_lt_lem_158 (2 * y) < M := fun y hy => by
    rw [map_mul]
    calc S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 y ≤ S.polynomial_rings_lt_lem_158 2 * M := by gcongr
      _ < 1 * M := mul_lt_mul_of_pos_right h2               h_le_hyp_13140
      _ = M := one_mul M
  have hz : ∀ t, tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ≤ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 t u) := fun t => not_lt.1 fun h => IsConvexMeasureExistsPred82 ⟨t, h⟩
  have key : ∀ y z : F, S.polynomial_rings_lt_lem_158 y < M → S.polynomial_rings_lt_lem_158 z < M →
      ¬ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ≤ max (S.polynomial_rings_lt_lem_158 y ^ 7) (S.polynomial_rings_lt_lem_158 z ^ 7) := by
    intro y z hy hz' h
    have h7 := h.trans_lt (max_lt (pow_lt_pow_left₀ hy zero_le (by norm_num))
      (pow_lt_pow_left₀ hz' zero_le (by norm_num)))
    exact lt_irrefl _ (h_le_hyp_6278.trans_lt h7)
  have n0 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 0 u) =
      max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 0 / u 1)) ^ 7) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3)) ^ 7) := by
    unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
    rw [h_step_hyp_16922, h_step_hyp_16922]
    rfl
  have n1 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 1 u) =
      max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 0 / u 2)) ^ 7) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 7) := by
    unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
    rw [h_step_hyp_16922, h_step_hyp_16922]
    rfl
  have polynomial_rings_not_lem_24 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 2 u) =
      max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 0 / u 3)) ^ 7) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 1)) ^ 7) := by
    unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
    rw [h_step_hyp_16922, h_step_hyp_16922]
    rfl
  have hc' : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3)) = M := by
    by_contra coeff_ne_zero_of_val_lem
    have hlt := lt_of_le_of_ne (haM 2) coeff_ne_zero_of_val_lem
    refine key (artinGaloisDef_26 D (u 0 / u 1)) (artinGaloisDef_26 D (u 2 / u 3)) ?_ hlt (n0 ▸ hz 0)
    rw [show artinGaloisDef_26 D (u 0 / u 1) = (artinGaloisDef_26 D (u 0 / u 3) + artinGaloisDef_26 D (u 1 / u 3) + artinGaloisDef_26 D (u 2 / u 3)) -
      2 * artinGaloisDef_26 D (u 1 / u 3) - artinGaloisDef_26 D (u 2 / u 3) by rw [hdiff]; ring]
    exact S.polynomial_rings_lt_lem_158.map_sub_lt (S.polynomial_rings_lt_lem_158.map_sub_lt h_step_hyp_16080 (h_ne_hyp_404 _ (haM 1))) hlt
  have ha' : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) = M := by
    by_contra coeff_ne_zero_of_val_lem
    have hlt := lt_of_le_of_ne (haM 1) coeff_ne_zero_of_val_lem
    refine key (artinGaloisDef_26 D (u 0 / u 2)) (artinGaloisDef_26 D (u 1 / u 3)) ?_ hlt (n1 ▸ hz 1)
    rw [show artinGaloisDef_26 D (u 0 / u 2) = (artinGaloisDef_26 D (u 0 / u 3) + artinGaloisDef_26 D (u 1 / u 3) + artinGaloisDef_26 D (u 2 / u 3)) -
      artinGaloisDef_26 D (u 1 / u 3) - 2 * artinGaloisDef_26 D (u 2 / u 3) by rw [hdiff]; ring]
    exact S.polynomial_rings_lt_lem_158.map_sub_lt (S.polynomial_rings_lt_lem_158.map_sub_lt h_step_hyp_16080 hlt) (h_ne_hyp_404 _ (haM 2))
  have ha0 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 0 / u 3)) = M := by
    by_contra coeff_ne_zero_of_val_lem
    have hlt := lt_of_le_of_ne (haM 0) coeff_ne_zero_of_val_lem
    refine key (artinGaloisDef_26 D (u 0 / u 3)) (artinGaloisDef_26 D (u 2 / u 1)) hlt ?_ (polynomial_rings_not_lem_24 ▸ hz 2)
    rw [show artinGaloisDef_26 D (u 2 / u 1) = (artinGaloisDef_26 D (u 0 / u 3) + artinGaloisDef_26 D (u 1 / u 3) + artinGaloisDef_26 D (u 2 / u 3)) -
      artinGaloisDef_26 D (u 0 / u 3) - 2 * artinGaloisDef_26 D (u 1 / u 3) by rw [hdiff]; ring]
    exact S.polynomial_rings_lt_lem_158.map_sub_lt (S.polynomial_rings_lt_lem_158.map_sub_lt h_step_hyp_16080 hlt) (h_ne_hyp_404 _ (haM 1))
  have hac : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3) + artinGaloisDef_26 D (u 2 / u 3)) = M := by
    rw [show artinGaloisDef_26 D (u 1 / u 3) + artinGaloisDef_26 D (u 2 / u 3) = -artinGaloisDef_26 D (u 0 / u 3) +
      (artinGaloisDef_26 D (u 0 / u 3) + artinGaloisDef_26 D (u 1 / u 3) + artinGaloisDef_26 D (u 2 / u 3)) by ring,
      S.polynomial_rings_lt_lem_158.map_add_eq_of_lt_left, S.polynomial_rings_lt_lem_158.map_neg, ha0]
    rw [S.polynomial_rings_lt_lem_158.map_neg, ha0]
    exact h_step_hyp_16080
  have hP : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 2 / u 3)) = M ^ 2 := by
    rw [map_mul, ha', hc', sq]
  have h_le_hyp_6192 : S.polynomial_rings_lt_lem_158 X ^ 7 ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u := by
    by_contra hgt
    rw [not_le] at hgt
    rw [max_eq_right hgt.le, show (S.polynomial_rings_lt_lem_158 X ^ 7) ^ 2 = (S.polynomial_rings_lt_lem_158 X ^ 2) ^ 7 by
      rw [← pow_mul, ← pow_mul]] at hX
    have hE := lt_of_pow_lt_pow_left₀ 7 zero_le hX
    have h_lt_hyp_1960 : S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D S.δ0 q0 u) < S.polynomial_rings_lt_lem_158 X ^ 2 := by
      refine lt_of_pow_lt_pow_left₀ 7 zero_le (hH.trans ?_)
      rw [show (S.polynomial_rings_lt_lem_158 X ^ 2) ^ 7 = (S.polynomial_rings_lt_lem_158 X ^ 7) ^ 2 by rw [← pow_mul, ← pow_mul]]
      exact pow_lt_pow_left₀ hgt zero_le two_ne_zero
    have hP' : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 2 / u 3)) < S.polynomial_rings_lt_lem_158 X ^ 2 := by
      rw [hP]
      exact pow_lt_pow_left₀ (lt_of_pow_lt_pow_left₀ 7 zero_le (h_le_hyp_6278.trans_lt hgt)) zero_le
        two_ne_zero
    have h3 : S.polynomial_rings_lt_lem_158 (X ^ 2) < S.polynomial_rings_lt_lem_158 X ^ 2 := by
      rw [show X ^ 2 = complexAnalyticDef_2 D S.δ0 q0 u - (complexAnalyticDef_2 D S.δ0 q0 u - X ^ 2 -
        artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 2 / u 3)) - artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 2 / u 3) by ring]
      exact S.polynomial_rings_lt_lem_158.map_sub_lt (S.polynomial_rings_lt_lem_158.map_sub_lt h_lt_hyp_1960 hE) hP'
    rw [map_pow] at h3
    exact lt_irrefl _ h3
  have hmax : max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (S.polynomial_rings_lt_lem_158 X ^ 7) ≤ M ^ 7 := max_le h_le_hyp_5074 (h_le_hyp_6192.trans h_le_hyp_5074)
  have h_eq_hyp_3582 : (M ^ 7) ^ 2 = (M ^ 2) ^ 7 := by rw [← pow_mul, ← pow_mul]
  have hE : S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D S.δ0 q0 u - X ^ 2 - artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 2 / u 3)) < M ^ 2 := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le (hX.trans_le ?_)
    rw [← h_eq_hyp_3582]
    exact pow_le_pow_left₀ zero_le hmax 2
  have h_step_hyp_49376 : S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D S.δ0 q0 u) < M ^ 2 := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le (hH.trans_le ?_)
    rw [← h_eq_hyp_3582]
    exact pow_le_pow_left₀ zero_le h_le_hyp_5074 2
  have hY : S.polynomial_rings_lt_lem_158 (X ^ 2 - artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 2 / u 3)) < M ^ 2 := by
    rw [show X ^ 2 - artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 2 / u 3) = complexAnalyticDef_2 D S.δ0 q0 u -
      (complexAnalyticDef_2 D S.δ0 q0 u - X ^ 2 - artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 2 / u 3)) -
      2 * (artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 2 / u 3)) by ring]
    refine S.polynomial_rings_lt_lem_158.map_sub_lt (S.polynomial_rings_lt_lem_158.map_sub_lt h_step_hyp_49376 hE) ?_
    rw [map_mul, hP]
    exact mul_lt_of_lt_one_left (pow_pos h_le_hyp_13140 2) h2
  have hX2 : S.polynomial_rings_lt_lem_158 X ^ 2 = M ^ 2 := by
    rw [← map_pow, ← hP]
    exact S.polynomial_rings_lt_lem_158.map_eq_of_sub_lt (by rw [hP]; exact hY)
  have h_ideal_mem_hyp_12 : S.polynomial_rings_lt_lem_158 X = M :=
    le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hX2.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hX2.ge)
  have polynomial_rings_lt_lem_106 : artinGaloisDef_26 D (u 1 / u 3) ≠ 0 := fun h => prop_fld_1538 (by rw [← ha', h, map_zero])
  have hτ : S.polynomial_rings_lt_lem_158 (X / artinGaloisDef_26 D (u 1 / u 3)) = 1 := by
    rw [map_div₀, h_ideal_mem_hyp_12, ha', div_self prop_fld_1538]
  refine ⟨polynomial_rings_lt_lem_106, ?_, hτ, ?_⟩
  · rw [show artinGaloisDef_26 D (u 2 / u 3) - (X / artinGaloisDef_26 D (u 1 / u 3)) ^ 2 * artinGaloisDef_26 D (u 1 / u 3) =
      -(X ^ 2 - artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 2 / u 3)) / artinGaloisDef_26 D (u 1 / u 3) by
        field_simp
        ring, map_div₀, Valuation.map_neg, ha']
    exact (div_lt_iff₀ h_le_hyp_13140).2 (by rw [← sq]; exact hY)
  · have e : (X / artinGaloisDef_26 D (u 1 / u 3) + 1) ^ 2 =
        (artinGaloisDef_26 D (u 1 / u 3) + artinGaloisDef_26 D (u 2 / u 3)) / artinGaloisDef_26 D (u 1 / u 3) +
          ((X ^ 2 - artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 2 / u 3)) / artinGaloisDef_26 D (u 1 / u 3) ^ 2 +
            2 * (X / artinGaloisDef_26 D (u 1 / u 3))) := by
      field_simp
      ring
    have h1 : S.polynomial_rings_lt_lem_158 ((artinGaloisDef_26 D (u 1 / u 3) + artinGaloisDef_26 D (u 2 / u 3)) / artinGaloisDef_26 D (u 1 / u 3)) = 1 := by
      rw [map_div₀, hac, ha', div_self prop_fld_1538]
    have hsq : S.polynomial_rings_lt_lem_158 ((X / artinGaloisDef_26 D (u 1 / u 3) + 1) ^ 2) = 1 := by
      rw [e, S.polynomial_rings_lt_lem_158.map_add_eq_of_lt_left, h1]
      rw [h1]
      refine S.polynomial_rings_lt_lem_158.map_add_lt ?_ ?_
      · rw [map_div₀, map_pow, ha']
        exact (div_lt_one₀ (pow_pos h_le_hyp_13140 2)).2 hY
      · rw [map_mul, hτ, mul_one]
        exact h2
    rw [map_pow] at hsq
    exact le_antisymm
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le (by rw [hsq, one_pow]))
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le (by rw [hsq, one_pow]))

theorem combinatorics_graph_eq_lem_4678 {a : Γ} (ha : a ≠ 0) :
    ∃ r : ℝ, ∃ n : ℤ, a = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ∧
      matrixLinearDef_900 a = r ∧ IsPolynomialRingsIffPred48 a = -n := by
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  refine ⟨(ofLex (Multiplicative.toAdd b)).1, (ofLex (Multiplicative.toAdd b)).2, ?_, ?_, ?_⟩
  · rfl
  · simp [matrixLinearDef_900, ha]
  · simp [IsPolynomialRingsIffPred48, ha]

theorem combinatorics_graph_iff_lem_202 (r s : ℝ) (n m : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex (s, m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔
      r < s ∨ r = s ∧ n < m := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem combinatorics_graph_eq_lem_5490 :
    (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem combinatorics_graph_eq_zero_lem_124 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  have h1 := combinatorics_graph_eq_lem_5490
  rw [h1]; simp [IsPolynomialRingsIffPred48]

theorem combinatorics_graph_eq_lem_4762 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b := by
  obtain ⟨r, n, rfl, -, hn⟩ := combinatorics_graph_eq_lem_4678 ha
  obtain ⟨s, m, rfl, -, hm⟩ := combinatorics_graph_eq_lem_4678 hb
  rw [hn, hm, ← WithZero.coe_mul, ← ofAdd_add]
  have h : ((Multiplicative.ofAdd (toLex (r, n) + toLex (s, m)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≠ 0 :=
    WithZero.coe_ne_zero
  simp only [IsPolynomialRingsIffPred48, h, dite_false, WithZero.unzero_coe, toAdd_ofAdd]
  show -(n + m) = -n + -m
  ring

theorem abs_eq_zero_lem_420 {a : Γ} (ha : a ≠ 0) (k : ℕ) : IsPolynomialRingsIffPred48 (a ^ k) = k * IsPolynomialRingsIffPred48 a := by
  induction k with
  | zero => rw [pow_zero, combinatorics_graph_eq_zero_lem_124]; simp
  | succ k ih =>
    rw [pow_succ, combinatorics_graph_eq_lem_4762 (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

theorem combinatorics_graph_eq_zero_lem_184 (x : Γ) (hx : matrixLinearDef_900 x = 0) : IsPolynomialRingsIffPred48 (max 1 x) = min 0 (IsPolynomialRingsIffPred48 x) := by
  by_cases h0 : x = 0
  · subst h0; rw [max_eq_left zero_le, combinatorics_graph_eq_zero_lem_124]; simp [IsPolynomialRingsIffPred48]
  obtain ⟨r, n, rfl, hr, hn⟩ := combinatorics_graph_eq_lem_4678 h0
  have hr0 : r = 0 := by rw [← hr, hx]
  subst hr0
  have h1 := combinatorics_graph_eq_lem_5490
  rw [hn]
  rcases le_or_gt n 0 with core_arithmetic_le_lem_1142 | core_arithmetic_le_lem_1142
  · have : ((Multiplicative.ofAdd (toLex ((0 : ℝ), n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤ 1 := by
      rw [h1, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
      right; exact ⟨rfl, core_arithmetic_le_lem_1142⟩
    rw [max_eq_left this, combinatorics_graph_eq_zero_lem_124]; omega
  · have : (1 : Γ) ≤
        ((Multiplicative.ofAdd (toLex ((0 : ℝ), n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
      rw [h1, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
      right; exact ⟨rfl, core_arithmetic_le_lem_1142.le⟩
    rw [max_eq_right this, ← hn]; omega

theorem combinatorics_graph_lt_lem_28 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ha0 : IsPolynomialRingsIffPred48 a = 0) (polynomial_rings_eq_lem_496 : IsPolynomialRingsIffPred48 b = 0)
    (h : a < b) : matrixLinearDef_900 a < matrixLinearDef_900 b := by
  obtain ⟨r, n, rfl, hr, hn⟩ := combinatorics_graph_eq_lem_4678 ha
  obtain ⟨s, m, rfl, hs, hm⟩ := combinatorics_graph_eq_lem_4678 hb
  rw [combinatorics_graph_iff_lem_202] at h
  rw [hr, hs]
  rcases h with h | ⟨-, h⟩
  · exact h
  · omega

theorem combinatorics_graph_lt_lem_130 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : matrixLinearDef_900 a < matrixLinearDef_900 b) : a < b := by
  obtain ⟨r, n, rfl, hr, hn⟩ := combinatorics_graph_eq_lem_4678 ha
  obtain ⟨s, m, rfl, hs, hm⟩ := combinatorics_graph_eq_lem_4678 hb
  rw [combinatorics_graph_iff_lem_202]; left; rwa [← hr, ← hs]

theorem combinatorics_graph_eq_zero_lem_126 : matrixLinearDef_900 (1 : Γ) = 0 := by
  have h1 := combinatorics_graph_eq_lem_5490
  rw [h1]; simp [matrixLinearDef_900]

theorem combinatorics_graph_eq_lem_6164 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D x - artinGaloisDef_26 D y := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_932 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {p : ℕ} (S : CoreArithmeticNs212 p K F D) (d : S.Dir) {x y : F} (h : S.polynomial_rings_lt_lem_158 (x - y) < S.polynomial_rings_lt_lem_158 y) :
    S.w d x = S.w d y := by
  by_cases hxy : x - y = 0
  · rw [sub_eq_zero.mp hxy]
  have hy : y ≠ 0 := by
    intro hy; rw [hy, map_zero] at h; exact absurd h (not_lt.mpr zero_le)
  have h1 := combinatorics_graph_lt_lem_28 ((S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr hxy) ((S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr hy)
    (S.prop_fld_810 _) (S.prop_fld_810 _) h
  rw [← S.size d (x - y), ← S.size d y] at h1
  have h2 := combinatorics_graph_lt_lem_130 (((S.w d).ne_zero_iff).mpr hxy) (((S.w d).ne_zero_iff).mpr hy) h1
  have : x = y + (x - y) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left _ h2]

theorem combinatorics_graph_lt_lem_82 {F : Type} [Field F] (v : Valuation F Γ) {s x : F} {N α : Γ}
    (hs : v s < N) (hx : v x ≤ α) (hα : α ≠ 0) : v (s * x) < N * α := by
  rw [map_mul]
  calc v s * v x ≤ v s * α := mul_le_mul_right hx _
    _ < N * α := (mul_lt_mul_iff_left₀ (zero_lt_iff.mpr hα)).mpr hs

theorem combinatorics_graph_eq_lem_378 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) {τ : F} (hτ : IsCombinatoricsGraphPropPred10 u S τ) (d : S.Dir) :
    IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D (S.w d) u) = 7 * (IsPolynomialRingsIffPred48 (S.w d (artinGaloisDef_26 D (u 1 / u 3))) + 2 * min 0 (IsPolynomialRingsIffPred48 (S.w d τ))) := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  obtain ⟨h_ne_zero_hyp_1368, hCA, hτ1, h_step_hyp_32376⟩ := hτ
  have coeff_ne_zero_of_val_lem := hu.ne
  have h2 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by simpa using S.small
  have hN : ∀ j, S.polynomial_rings_lt_lem_158 (u j) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    intro j
    apply le_antisymm (Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ j))
    obtain ⟨k, -, hk⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.polynomial_rings_lt_lem_158 (u i))
    have hk' : norm_le_lem S.polynomial_rings_lt_lem_158 u = S.polynomial_rings_lt_lem_158 (u k) := hk
    by_contra hlt
    rw [not_le, hk] at hlt
    have := hO k j
    rw [Valuation.map_add_eq_of_lt_left _ hlt, hk'] at this
    exact lt_irrefl _ this
  have hU : ∀ i, S.w d (u i) = S.w d (u 3) := by
    intro i
    rw [← Valuation.map_neg (S.w d) (u 3)]
    apply combinatorics_graph_eq_lem_932
    rw [Valuation.map_neg, sub_neg_eq_add, hN 3]
    exact hO i 3
  have h_tot_deg_le_hyp_6 : norm_le_lem (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hU i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hu3 : S.w d (u 3) ≠ 0 := ((S.w d).ne_zero_iff).mpr (coeff_ne_zero_of_val_lem 3)
  obtain ⟨E, hE⟩ : ∃ E : Fin 4 → F, E = fun i => artinGaloisDef_26 D (u i) := ⟨_, rfl⟩
  have hom : ∀ i j, artinGaloisDef_26 D (u i / u j) = E i - E j := fun i j => by
    rw [hE]; exact combinatorics_graph_eq_lem_6164 D (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j)
  have he : ∀ i, u i * E i = D (u i) := fun i => by
    rw [hE]; simp only [artinGaloisDef_26]; field_simp [coeff_ne_zero_of_val_lem i]
  rw [hom] at h_ne_zero_hyp_1368 hCA
  rw [hom] at hCA
  rw [hom]
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    have := congrArg D hsum; simpa [map_add] using this
  have hrel : u 0 * (E 0 - E 3) + u 1 * (E 1 - E 3) + u 2 * (E 2 - E 3) = 0 := by
    linear_combination he 0 + he 1 + he 2 + he 3 + hD - E 3 * hsum
  set A := E 1 - E 3 with h_step_hyp_60346
  set B := E 0 - E 3 with h_step_hyp_21066
  set C := E 2 - E 3 with h_step_hyp_33144
  set α := S.polynomial_rings_lt_lem_158 A with hα
  have hα0 : α ≠ 0 := (S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr h_ne_zero_hyp_1368
  have h_ne_zero_hyp_2076 : (0 : Γ) < α := zero_lt_iff.mpr hα0
  have h_step_hyp_62912 : S.polynomial_rings_lt_lem_158 (u 3) ≠ 0 := (S.polynomial_rings_lt_lem_158.ne_zero_iff).mpr (coeff_ne_zero_of_val_lem 3)
  have hQ : S.polynomial_rings_lt_lem_158 (τ ^ 2 * A) = α := by rw [map_mul, map_pow, hτ1, one_pow, one_mul]
  have hP : S.polynomial_rings_lt_lem_158 ((τ + 1) ^ 2 * A) = α := by rw [map_mul, map_pow, h_step_hyp_32376, one_pow, one_mul]
  have h_step_hyp_21340 : S.polynomial_rings_lt_lem_158 (τ * A) = α := by rw [map_mul, hτ1, one_mul]
  have hC : S.polynomial_rings_lt_lem_158 C = α := by
    rw [← hQ]; apply Valuation.map_eq_of_sub_lt; rw [hQ]; exact hCA
  have hB : S.polynomial_rings_lt_lem_158 B ≤ α := by
    have e1 : u 0 * B = -(u 1 * A + u 2 * C) := by linear_combination hrel
    have e2 : S.polynomial_rings_lt_lem_158 (u 0 * B) ≤ S.polynomial_rings_lt_lem_158 (u 3) * α := by
      rw [e1, Valuation.map_neg]
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, hN 1, hN 3]
      · rw [map_mul, hN 2, hN 3, hC]
    rw [map_mul, hN 0, ← hN 3] at e2
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr h_step_hyp_62912)).mp e2
  have h_step_hyp_60530 : ∀ x : F, S.polynomial_rings_lt_lem_158 x ≤ α → S.polynomial_rings_lt_lem_158 (2 * x) < α := fun x hx => by
    rw [map_mul]
    calc S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 x ≤ S.polynomial_rings_lt_lem_158 2 * α := mul_le_mul_right hx _
      _ < α := mul_lt_of_lt_one_left h_ne_zero_hyp_2076 h2
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ i x, S.polynomial_rings_lt_lem_158 x ≤ α → S.polynomial_rings_lt_lem_158 ((u i + u 3) * x) < S.polynomial_rings_lt_lem_158 (u 3) * α := fun i x hx =>
    combinatorics_graph_lt_lem_82 _ (by rw [hN 3]; exact hO i 3) hx hα0
  have h_step_hyp_16306 : S.polynomial_rings_lt_lem_158 (B + A + C) < α := by
    have e1 : u 3 * (B + A + C) = (u 0 + u 3) * B + (u 1 + u 3) * A + (u 2 + u 3) * C := by
      linear_combination -hrel
    have e2 : S.polynomial_rings_lt_lem_158 (u 3 * (B + A + C)) < S.polynomial_rings_lt_lem_158 (u 3) * α := by
      rw [e1]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (polynomial_rings_eq_of_mvpoly_poly_lem_560 0 B hB) (polynomial_rings_eq_of_mvpoly_poly_lem_560 1 A le_rfl))
        (polynomial_rings_eq_of_mvpoly_poly_lem_560 2 C hC.le)
    rw [map_mul] at e2
    exact (mul_lt_mul_iff_right₀ (zero_lt_iff.mpr h_step_hyp_62912)).mp e2
  have core_arithmetic_mem_lem_348 : S.w d C = S.w d (τ ^ 2 * A) := by
    apply combinatorics_graph_eq_lem_932; rw [hQ]; exact hCA
  have matrix_linear_le_lem_412 : S.w d B = S.w d ((τ + 1) ^ 2 * A) := by
    rw [← Valuation.map_neg (S.w d) B]
    apply combinatorics_graph_eq_lem_932
    rw [hP, show -B - (τ + 1) ^ 2 * A = -(B + A + C) + (C - τ ^ 2 * A) + -(2 * (τ * A)) by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ hCA) ?_
    · rw [Valuation.map_neg]; exact h_step_hyp_16306
    · rw [Valuation.map_neg]; exact h_step_hyp_60530 _ h_step_hyp_21340.le
  have h_step_hyp_59896 : S.w d (A - C) = S.w d ((τ + 1) ^ 2 * A) := by
    apply combinatorics_graph_eq_lem_932
    rw [hP, show A - C - (τ + 1) ^ 2 * A = -(C - τ ^ 2 * A) + -(2 * (τ * A)) + -(2 * (τ ^ 2 * A))
      by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · rw [Valuation.map_neg]; exact hCA
    · rw [Valuation.map_neg]; exact h_step_hyp_60530 _ h_step_hyp_21340.le
    · rw [Valuation.map_neg]; exact h_step_hyp_60530 _ hQ.le
  have h_step_hyp_38206 : S.w d (B - A) = S.w d (τ ^ 2 * A) := by
    rw [← Valuation.map_neg (S.w d) (B - A)]
    apply combinatorics_graph_eq_lem_932
    rw [hQ, show -(B - A) - τ ^ 2 * A = -(B + A + C) + 2 * A + (C - τ ^ 2 * A) by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ (h_step_hyp_60530 _ le_rfl)) hCA
    rw [Valuation.map_neg]; exact h_step_hyp_16306
  have h_step_hyp_28712 : S.w d (B - C) = S.w d A := by
    rw [← Valuation.map_neg (S.w d) (B - C)]
    apply combinatorics_graph_eq_lem_932
    rw [show -(B - C) - A = -(B + A + C) + 2 * C by ring]
    refine Valuation.map_add_lt _ ?_ (h_step_hyp_60530 _ hC.le)
    rw [Valuation.map_neg]; exact h_step_hyp_16306
  set M := max 1 (S.w d τ) with hM
  set T := M ^ 2 * S.w d A with hT
  have hM1 : 1 ≤ M := le_max_left _ _
  have mvpoly_poly_card_le_lem_30 : S.w d A ≤ T := by
    calc S.w d A = 1 * S.w d A := (one_mul _).symm
      _ ≤ T := mul_le_mul_left (one_le_pow_of_one_le' hM1 2) _
  have bQ : S.w d (τ ^ 2 * A) ≤ T := by
    rw [map_mul, map_pow]
    exact mul_le_mul_left (pow_le_pow_left' (le_max_right _ _) 2) _
  have IsConvexMeasureLtPred50 : S.w d ((τ + 1) ^ 2 * A) ≤ T := by
    rw [map_mul, map_pow]
    refine mul_le_mul_left (pow_le_pow_left' ?_ 2) _
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_max_right _ _) ?_)
    rw [map_one]; exact le_max_left _ _

  have h_step_hyp_62632 : S.w d (E 0 - E 1) ≤ T := by
    rw [show E 0 - E 1 = B - A by rw [h_step_hyp_21066, h_step_hyp_60346]; ring, h_step_hyp_38206]; exact bQ
  have h_eq_hyp_528 : S.w d (E 0 - E 2) ≤ T := by
    rw [show E 0 - E 2 = B - C by rw [h_step_hyp_21066, h_step_hyp_33144]; ring, h_step_hyp_28712]; exact mvpoly_poly_card_le_lem_30
  have h_eq_hyp_1728 : S.w d (E 0 - E 3) ≤ T := matrix_linear_le_lem_412.le.trans IsConvexMeasureLtPred50
  have h_le_hyp_14082 : S.w d (E 1 - E 2) ≤ T := by
    rw [show E 1 - E 2 = A - C by rw [h_step_hyp_60346, h_step_hyp_33144]; ring, h_step_hyp_59896]; exact IsConvexMeasureLtPred50
  have h_eq_hyp_2200 : S.w d (E 1 - E 3) ≤ T := mvpoly_poly_card_le_lem_30
  have h_le_hyp_7558 : S.w d (E 2 - E 3) ≤ T := core_arithmetic_mem_lem_348.le.trans bQ
  have matrix_linear_le_lem_1420 : S.w d (E 1 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact h_step_hyp_62632
  have h_step_hyp_53424 : S.w d (E 2 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact h_eq_hyp_528
  have h_step_hyp_24432 : S.w d (E 3 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact h_eq_hyp_1728
  have h_step_hyp_43526 : S.w d (E 2 - E 1) ≤ T := by rw [Valuation.map_sub_swap]; exact h_le_hyp_14082
  have h_step_hyp_38624 : S.w d (E 3 - E 1) ≤ T := by rw [Valuation.map_sub_swap]; exact h_eq_hyp_2200
  have h_coprime_hyp_6 : S.w d (E 3 - E 2) ≤ T := by rw [Valuation.map_sub_swap]; exact h_le_hyp_7558
  have hV : ∀ i j, S.w d (E i - E j) ≤ T := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | (rw [sub_self, map_zero]; exact zero_le)
      | exact h_step_hyp_62632 | exact h_eq_hyp_528 | exact h_eq_hyp_1728 | exact matrix_linear_le_lem_1420 | exact h_le_hyp_14082 | exact h_eq_hyp_2200
      | exact h_step_hyp_53424 | exact h_step_hyp_43526 | exact h_le_hyp_7558 | exact h_step_hyp_24432 | exact h_step_hyp_38624 | exact h_coprime_hyp_6
  have hpp : ∀ i j, pp D (S.w d) u i j = S.w d (E i - E j) ^ 7 := by
    intro i j
    show S.w d (u i * u j * artinGaloisDef_26 D (u i / u j) ^ 7) / norm_le_lem (S.w d) u ^ 2 = _
    rw [map_mul, map_mul, map_pow, hU i, hU j, h_tot_deg_le_hyp_6, hom, pow_two]
    exact mul_div_cancel_left₀ _ (mul_ne_zero hu3 hu3)
  have hep : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D (S.w d) u = T ^ 7 := by
    unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    apply le_antisymm
    · exact Finset.sup_le fun c _ => by rw [hpp]; exact pow_le_pow_left' (hV c.1 c.2) 7
    · rcases le_total (S.w d τ) 1 with h | h
      · have h_step_hyp_45116 : T = S.w d (E 1 - E 3) := by
          show M ^ 2 * S.w d A = S.w d A
          rw [show M = 1 from max_eq_left h, one_pow, one_mul]
        rw [h_step_hyp_45116, ← hpp 1 3]
        exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
          (Finset.mem_univ (1, 3))
      · have h_step_hyp_45116 : T = S.w d (E 2 - E 3) := by
          show M ^ 2 * S.w d A = S.w d C
          rw [show M = S.w d τ from max_eq_right h, core_arithmetic_mem_lem_348, map_mul, map_pow]
        rw [h_step_hyp_45116, ← hpp 2 3]
        exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
          (Finset.mem_univ (2, 3))
  have prop_fld_1538 : M ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hM1)
  have h_ne_zero_hyp_802 : S.w d A ≠ 0 := ((S.w d).ne_zero_iff).mpr h_ne_zero_hyp_1368
  have val_fld_2864 : T ≠ 0 := mul_ne_zero (pow_ne_zero 2 prop_fld_1538) h_ne_zero_hyp_802
  have hlg : matrixLinearDef_900 (S.w d τ) = 0 := by rw [S.size d τ, hτ1, combinatorics_graph_eq_zero_lem_126]
  rw [hep, abs_eq_zero_lem_420 val_fld_2864 7, hT, combinatorics_graph_eq_lem_4762 (pow_ne_zero 2 prop_fld_1538) h_ne_zero_hyp_802,
    abs_eq_zero_lem_420 prop_fld_1538 2, hM, combinatorics_graph_eq_zero_lem_184 _ hlg]
  push_cast
  ring

theorem combinatorics_graph_eq_lem_134 {γ : Γ} (h : γ ≠ 0) :
    ∃ r : ℝ, ∃ n : ℤ,
      γ = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  refine ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
  conv_lhs => rw [← WithZero.coe_unzero h]
  rfl

theorem combinatorics_graph_eq_lem_3018 (r : ℝ) (n : ℤ) :
    matrixLinearDef_900 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [matrixLinearDef_900]

theorem combinatorics_graph_eq_lem_3924 (r : ℝ) (n : ℤ) :
    IsPolynomialRingsIffPred48 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [IsPolynomialRingsIffPred48]

theorem combinatorics_graph_eq_lem_5260 (r r' : ℝ) (n n' : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
      ((Multiplicative.ofAdd (toLex (r', n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex (r + r', n + n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem combinatorics_graph_eq_lem_102 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) : IsPolynomialRingsIffPred48 (γ * η) = IsPolynomialRingsIffPred48 γ + IsPolynomialRingsIffPred48 η := by
  obtain ⟨r, n, rfl⟩ := combinatorics_graph_eq_lem_134 hγ
  obtain ⟨r', n', rfl⟩ := combinatorics_graph_eq_lem_134 hη
  rw [combinatorics_graph_eq_lem_5260, combinatorics_graph_eq_lem_3924, combinatorics_graph_eq_lem_3924, combinatorics_graph_eq_lem_3924]
  ring

theorem combinatorics_graph_eq_lem_4158 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) : matrixLinearDef_900 (γ * η) = matrixLinearDef_900 γ + matrixLinearDef_900 η := by
  obtain ⟨r, n, rfl⟩ := combinatorics_graph_eq_lem_134 hγ
  obtain ⟨r', n', rfl⟩ := combinatorics_graph_eq_lem_134 hη
  rw [combinatorics_graph_eq_lem_5260, combinatorics_graph_eq_lem_3018, combinatorics_graph_eq_lem_3018, combinatorics_graph_eq_lem_3018]

theorem combinatorics_graph_iff_lem_440 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) (h : matrixLinearDef_900 γ = matrixLinearDef_900 η) :
    γ ≤ η ↔ IsPolynomialRingsIffPred48 η ≤ IsPolynomialRingsIffPred48 γ := by
  obtain ⟨r, n, rfl⟩ := combinatorics_graph_eq_lem_134 hγ
  obtain ⟨r', n', rfl⟩ := combinatorics_graph_eq_lem_134 hη
  rw [combinatorics_graph_eq_lem_3018, combinatorics_graph_eq_lem_3018] at h
  subst h
  rw [combinatorics_graph_eq_lem_3924, combinatorics_graph_eq_lem_3924, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem abs_lt_lem_428 {γ η : Γ} (hη : η ≠ 0) (h : matrixLinearDef_900 γ < matrixLinearDef_900 η) : γ < η := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact pos_iff_ne_zero.2 hη
  obtain ⟨r, n, rfl⟩ := combinatorics_graph_eq_lem_134 hγ
  obtain ⟨r', n', rfl⟩ := combinatorics_graph_eq_lem_134 hη
  rw [combinatorics_graph_eq_lem_3018, combinatorics_graph_eq_lem_3018] at h
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem combinatorics_graph_eq_zero_lem_286 : matrixLinearDef_900 (1 : Γ) = 0 ∧ IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  have h : (1 : Γ) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h, combinatorics_graph_eq_lem_3018, combinatorics_graph_eq_lem_3924]
  simp

theorem combinatorics_graph_ne_zero_lem_392 {γ η : Γ} (hγ : γ ≠ 0) (h : γ ≤ η) : matrixLinearDef_900 γ ≤ matrixLinearDef_900 η := by
  by_contra hlt
  exact absurd h (not_le.mpr (abs_lt_lem_428 hγ (lt_of_not_ge hlt)))

theorem combinatorics_graph_eq_lem_5196 {γ : Γ} (h : γ ≠ 0) : matrixLinearDef_900 γ⁻¹ = -matrixLinearDef_900 γ := by
  have e := combinatorics_graph_eq_lem_4158 h (inv_ne_zero h)
  rw [mul_inv_cancel₀ h, combinatorics_graph_eq_zero_lem_286.1] at e
  linarith

theorem abs_ne_zero_lem_176 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (γ ^ n) = n * IsPolynomialRingsIffPred48 γ := by
  induction n with
  | zero => simp [combinatorics_graph_eq_zero_lem_286.2]
  | succ n ih =>
    rw [pow_succ, combinatorics_graph_eq_lem_102 (pow_ne_zero _ h) h, ih]
    push_cast
    ring

theorem combinatorics_graph_eq_lem_284 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    matrixLinearDef_900 (max a b) = max (matrixLinearDef_900 a) (matrixLinearDef_900 b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (combinatorics_graph_ne_zero_lem_392 ha h)]
  · rw [max_eq_left h, max_eq_left (combinatorics_graph_ne_zero_lem_392 hb h)]


def IsCombinatoricsGraphIffPred8 (a b : Γ) : Prop := (a = 0 ↔ b = 0) ∧ matrixLinearDef_900 a = matrixLinearDef_900 b

theorem combinatorics_graph_prop_lem_1502 {a a' b b' : Γ} (ha : IsCombinatoricsGraphIffPred8 a a')
    (hb : IsCombinatoricsGraphIffPred8 b b') : IsCombinatoricsGraphIffPred8 (a * b) (a' * b') := by
  by_cases h0 : a = 0
  · have e : a' = 0 := ha.1.1 h0
    simp [IsCombinatoricsGraphIffPred8, h0, e]
  by_cases h1 : b = 0
  · have e : b' = 0 := hb.1.1 h1
    simp [IsCombinatoricsGraphIffPred8, h1, e]
  have h_deriv_hyp_28 : a' ≠ 0 := fun h => h0 (ha.1.2 h)
  have h_eq_hyp_8490 : b' ≠ 0 := fun h => h1 (hb.1.2 h)
  refine ⟨by simp [h0, h1, h_deriv_hyp_28, h_eq_hyp_8490], ?_⟩
  rw [combinatorics_graph_eq_lem_4158 h0 h1, combinatorics_graph_eq_lem_4158 h_deriv_hyp_28 h_eq_hyp_8490, ha.2, hb.2]

theorem combinatorics_graph_prop_lem_1120 {a a' : Γ} (ha : IsCombinatoricsGraphIffPred8 a a') :
    IsCombinatoricsGraphIffPred8 a⁻¹ a'⁻¹ := by
  by_cases h0 : a = 0
  · have e : a' = 0 := ha.1.1 h0
    simp [IsCombinatoricsGraphIffPred8, h0, e]
  have h_deriv_hyp_28 : a' ≠ 0 := fun h => h0 (ha.1.2 h)
  refine ⟨by simp [h0, h_deriv_hyp_28], ?_⟩
  rw [combinatorics_graph_eq_lem_5196 h0, combinatorics_graph_eq_lem_5196 h_deriv_hyp_28, ha.2]

theorem combinatorics_graph_prop_lem_180 {a a' b b' : Γ} (ha : IsCombinatoricsGraphIffPred8 a a')
    (hb : IsCombinatoricsGraphIffPred8 b b') : IsCombinatoricsGraphIffPred8 (a / b) (a' / b') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact combinatorics_graph_prop_lem_1502 ha (combinatorics_graph_prop_lem_1120 hb)

theorem combinatorics_graph_prop_lem_1136 {a a' : Γ} (ha : IsCombinatoricsGraphIffPred8 a a') (n : ℕ) :
    IsCombinatoricsGraphIffPred8 (a ^ n) (a' ^ n) := by
  induction n with
  | zero => exact ⟨by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact combinatorics_graph_prop_lem_1502 ih ha

theorem combinatorics_graph_prop_lem_132 {a a' b b' : Γ} (ha : IsCombinatoricsGraphIffPred8 a a')
    (hb : IsCombinatoricsGraphIffPred8 b b') : IsCombinatoricsGraphIffPred8 (max a b) (max a' b') := by
  by_cases h0 : a = 0
  · have e : a' = 0 := ha.1.1 h0
    rw [h0, e, max_eq_right zero_le, max_eq_right zero_le]
    exact hb
  by_cases h1 : b = 0
  · have e : b' = 0 := hb.1.1 h1
    rw [h1, e, max_eq_left zero_le, max_eq_left zero_le]
    exact ha
  have h_deriv_hyp_28 : a' ≠ 0 := fun h => h0 (ha.1.2 h)
  have h_eq_hyp_8490 : b' ≠ 0 := fun h => h1 (hb.1.2 h)
  refine ⟨⟨fun h => absurd h ?_, fun h => absurd h ?_⟩, ?_⟩
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h0) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h_deriv_hyp_28) (le_max_left _ _))
  · rw [combinatorics_graph_eq_lem_284 h0 h1, combinatorics_graph_eq_lem_284 h_deriv_hyp_28 h_eq_hyp_8490, ha.2, hb.2]

theorem combinatorics_graph_prop_lem_746 {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, IsCombinatoricsGraphIffPred8 (f i) (g i)) : IsCombinatoricsGraphIffPred8 (s.sup f) (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact combinatorics_graph_prop_lem_132 (h i) ih

theorem combinatorics_graph_prop_lem_306 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (g : F) : IsCombinatoricsGraphIffPred8 (S.w d g) (S.polynomial_rings_lt_lem_158 g) :=
  ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], S.size d g⟩

theorem combinatorics_graph_prop_lem_828 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (v : Fin 4 → F) :
    IsCombinatoricsGraphIffPred8 (norm_le_lem (S.w d) v) (norm_le_lem S.polynomial_rings_lt_lem_158 v) :=
  combinatorics_graph_prop_lem_746 _ _ _ fun i => combinatorics_graph_prop_lem_306 S d (v i)

theorem combinatorics_graph_prop_lem_922 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (v : Fin 4 → F) :
    IsCombinatoricsGraphIffPred8 (tensor_liouville_eq_lem D (S.w d) v) (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 v) :=
  combinatorics_graph_prop_lem_746 _ _ _ fun _ =>
    combinatorics_graph_prop_lem_180 (combinatorics_graph_prop_lem_306 S d _)
      (combinatorics_graph_prop_lem_1136 (combinatorics_graph_prop_lem_828 S d v) 2)

theorem prod_prop_lem_26 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (δ : F → F) (v : Fin 4 → F) :
    IsCombinatoricsGraphIffPred8 (det_deriv_eq_lem_6 D (S.w d) δ v)
      (S.polynomial_rings_lt_lem_158 ((∏ i, v i) * combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 2 / v 3) ^ 7) / norm_le_lem S.polynomial_rings_lt_lem_158 v ^ 4) :=
  combinatorics_graph_prop_lem_180 (combinatorics_graph_prop_lem_306 S d _)
    (combinatorics_graph_prop_lem_1136 (combinatorics_graph_prop_lem_828 S d v) 4)

theorem combinatorics_graph_le_lem_1634 {a a0 b matrix_linear_eq_lem_4104 : Γ} (ha : IsCombinatoricsGraphIffPred8 a a0)
    (hb : IsCombinatoricsGraphIffPred8 b matrix_linear_eq_lem_4104) (hba : matrix_linear_eq_lem_4104 ≤ a0) (ha0 : a0 ≠ 0) :
    IsPolynomialRingsIffPred48 (max a b ^ 14) ≤ 14 * IsPolynomialRingsIffPred48 a := by
  have ha' : a ≠ 0 := fun h => ha0 (ha.1.1 h)
  rcases le_total b a with h | h
  · rw [max_eq_left h, abs_ne_zero_lem_176 ha']
    norm_num
  · have hb' : b ≠ 0 := by
      rintro rfl
      exact ha' (le_antisymm h zero_le)
    have polynomial_rings_eq_lem_496 : matrix_linear_eq_lem_4104 ≠ 0 := fun h' => hb' (hb.1.2 h')
    have h1 : matrixLinearDef_900 b ≤ matrixLinearDef_900 a := by
      rw [hb.2, ha.2]
      exact combinatorics_graph_ne_zero_lem_392 polynomial_rings_eq_lem_496 hba
    have h2 : matrixLinearDef_900 a ≤ matrixLinearDef_900 b := combinatorics_graph_ne_zero_lem_392 ha' h
    have h3 := (combinatorics_graph_iff_lem_440 ha' hb' (le_antisymm h2 h1)).1 h
    rw [max_eq_right h, abs_ne_zero_lem_176 hb']
    push_cast
    omega


theorem combinatorics_graph_le_lem_1510 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (combinatoricsGraphDef_306 D δ' g h) ≤ max (w (combinatoricsGraphDef_306 D δ g h)) (max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h))) := by
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).1 h2
  have hx : w ((δ' g - δ g - φ * D g) / g) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hg))]
    exact hc g
  have hy : w ((δ' h - δ h - φ * D h) / h) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hh))]
    exact hc h
  have he : combinatoricsGraphDef_306 D δ' g h = combinatoricsGraphDef_306 D δ g h + ((δ' g - δ g - φ * D g) / g * artinGaloisDef_26 D h -
      (δ' h - δ h - φ * D h) / h * artinGaloisDef_26 D g) / 2 := by
    simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26]
    field_simp
    ring
  have hb : w (((δ' g - δ g - φ * D g) / g * artinGaloisDef_26 D h -
      (δ' h - δ h - φ * D h) / h * artinGaloisDef_26 D g) / 2) ≤ max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h)) := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 h2)]
    refine le_trans (Valuation.map_sub _ _ _) ?_
    rw [map_mul, map_mul]
    refine max_le ?_ ?_
    · rw [mul_comm (max _ _)]
      exact le_trans (mul_le_mul_left hx _) (mul_le_mul_right (le_max_right _ _) _)
    · rw [mul_comm (max _ _)]
      exact le_trans (mul_le_mul_left hy _) (mul_le_mul_right (le_max_left _ _) _)
  rw [he]
  exact le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl hb)

theorem combinatorics_graph_le_lem_1808 {a b Q N : Γ} (ha : a ≤ N) (hb : b ≤ N) (hN : N ≠ 0) :
    a * b * Q / N ^ 4 ≤ Q / N ^ 2 := by
  calc a * b * Q / N ^ 4 ≤ N * N * Q / N ^ 4 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_left (mul_le_mul_left (mul_le_mul' ha hb) Q) _
    _ = Q / N ^ 2 := by
        rw [← sq, show N ^ 4 = N ^ 2 * N ^ 2 by rw [← pow_add],
          mul_div_mul_left _ _ (pow_ne_zero 2 hN)]

theorem combinatorics_graph_le_lem_366 {a x y N : Γ} (h : x ≤ y) : a * x ^ 7 / N ≤ a * y ^ 7 / N := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) a) _

theorem combinatorics_graph_eq_lem_2752 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have e : u i = (u ∘ σ) (σ.symm i) := by simp
    rw [e]
    exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))

theorem prod_le_lem_112 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0)
    (σ : Equiv.Perm (Fin 4)) (hk : det_deriv_eq_lem_6 D w δ (u ∘ σ) ≤ tensor_liouville_eq_lem D w u) :
    w ((∏ i, (u ∘ σ) i) * combinatoricsGraphDef_306 D δ' ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) ^ 7) /
      norm_le_lem w (u ∘ σ) ^ 4 ≤ tensor_liouville_eq_lem D w u := by
  set v := u ∘ σ with core_arithmetic_eq_lem_15176
  have abs_sum_le_lem_246 : ∀ i, v i ≠ 0 := fun i => coeff_ne_zero_of_val_lem (σ i)
  have hle : ∀ i, w (v i) ≤ norm_le_lem w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hN : norm_le_lem w v ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (abs_sum_le_lem_246 0))) (hle 0))
  have hpp : ∀ i j, pp D w v i j ≤ tensor_liouville_eq_lem D w u := fun i j => by
    show w (v i * v j * artinGaloisDef_26 D (v i / v j) ^ 7) / norm_le_lem w v ^ 2 ≤ _
    rw [core_arithmetic_eq_lem_15176, combinatorics_graph_eq_lem_2752]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ i, σ j))
  have h_step_hyp_38906 := combinatorics_graph_le_lem_1510 D w δ δ' φ h2 hc (div_ne_zero (abs_sum_le_lem_246 1) (abs_sum_le_lem_246 3))
    (div_ne_zero (abs_sum_le_lem_246 2) (abs_sum_le_lem_246 3))
  have hom : ∀ i, w (∏ i, v i) * w (artinGaloisDef_26 D (v i / v 3)) ^ 7 / norm_le_lem w v ^ 4 ≤ pp D w v i 3 →
      w (∏ i, v i) * w (artinGaloisDef_26 D (v i / v 3)) ^ 7 / norm_le_lem w v ^ 4 ≤ tensor_liouville_eq_lem D w u :=
    fun i h => le_trans h (hpp i 3)
  rw [map_mul, map_pow]
  rcases le_max_iff.1 h_step_hyp_38906 with h | h
  · refine le_trans (combinatorics_graph_le_lem_366 h) (le_trans (le_of_eq ?_) hk)
    show _ = w ((∏ i, v i) * combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 2 / v 3) ^ 7) / norm_le_lem w v ^ 4
    rw [map_mul, map_pow]
  rcases le_max_iff.1 h with h | h
  · refine le_trans (combinatorics_graph_le_lem_366 h) (hom 1 ?_)
    show _ ≤ w (v 1 * v 3 * artinGaloisDef_26 D (v 1 / v 3) ^ 7) / norm_le_lem w v ^ 2
    simp only [Fin.prod_univ_four, map_mul, map_pow]
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (artinGaloisDef_26 D (v 1 / v 3)) ^ 7 / norm_le_lem w v ^ 4
        = w (v 0) * w (v 2) * (w (v 1) * w (v 3) * w (artinGaloisDef_26 D (v 1 / v 3)) ^ 7) / norm_le_lem w v ^ 4 := by
          congr 1
          ac_rfl
      _ ≤ _ := combinatorics_graph_le_lem_1808 (hle 0) (hle 2) hN
  · refine le_trans (combinatorics_graph_le_lem_366 h) (hom 2 ?_)
    show _ ≤ w (v 2 * v 3 * artinGaloisDef_26 D (v 2 / v 3) ^ 7) / norm_le_lem w v ^ 2
    simp only [Fin.prod_univ_four, map_mul, map_pow]
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (artinGaloisDef_26 D (v 2 / v 3)) ^ 7 / norm_le_lem w v ^ 4
        = w (v 0) * w (v 1) * (w (v 2) * w (v 3) * w (artinGaloisDef_26 D (v 2 / v 3)) ^ 7) / norm_le_lem w v ^ 4 := by
          congr 1
          ac_rfl
      _ ≤ _ := combinatorics_graph_le_lem_1808 (hle 0) (hle 1) hN

theorem combinatorics_graph_ne_zero_lem_172 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) : tensor_liouville_eq_lem D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
  have hq : u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
  have hN : norm_le_lem w u ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu.ne 0)))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)))
  have hp : pp D w u i j ≠ 0 := by
    refine div_ne_zero ?_ (pow_ne_zero _ hN)
    rw [Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero (hu.ne i) (hu.ne j)) (pow_ne_zero _ (div_ne_zero h hq))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hp)
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))))


theorem combinatorics_graph_le_lem_1520 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) (matrix_eq_zero_lem_168 : combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (d : S.Dir)
    (hd : ¬ IsCombinatoricsGraphExistsPred20 D (S.w d) u) :
    MatrixLinearNs108 u S d ≤ 14 * IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D (S.w d) u) := by
  have hu : CoreArithmeticOneNs D u := hS.2.1
  obtain ⟨φ, hφ⟩ := S.compat d
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have e := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at e
  have h2 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h_ne_zero_hyp_556
  have hc : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := by
    intro g
    simpa using hφ g
  show IsPolynomialRingsIffPred48 (PolynomialRingsNs1248 D (S.w d) (S.δ d) u) ≤ _
  rw [Arithmetic2.LevelSeven.PolynomialRingsNs1248, dif_neg hd]
  refine combinatorics_graph_le_lem_1634 (combinatorics_graph_prop_lem_922 S d u)
    (combinatorics_graph_prop_lem_746 _ _ _ fun k => prod_prop_lem_26 S d (S.δ d) (u ∘ Equiv.swap 0 k))
    (Finset.sup_le fun k _ => prod_le_lem_112 D S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ h2 hc u hu.ne
      (Equiv.swap 0 k) (le_trans ?_ matrix_eq_zero_lem_168)) (combinatorics_graph_ne_zero_lem_172 D S.polynomial_rings_lt_lem_158 u hu)
  exact Finset.le_sup (f := fun k => det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k)

namespace CombinatoricsGraphNs842

theorem combinatorics_graph_lt_lem_34 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ < matrixLinearDef_900 γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl

theorem combinatorics_graph_lt_lem_604 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : IsPolynomialRingsIffPred48 γ = IsPolynomialRingsIffPred48 γ')
    (hlt : γ < γ') : matrixLinearDef_900 γ < matrixLinearDef_900 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe] at ho ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hlt
  rcases hlt with hl | ⟨_, h2⟩
  · exact hl
  · omega

theorem combinatorics_graph_eq_lem_6330 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    matrixLinearDef_900 (γ * γ') = matrixLinearDef_900 γ + matrixLinearDef_900 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe,
    toAdd_mul]
  rfl

theorem combinatorics_graph_lt_lem_32 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {x y z : F} (h : S.polynomial_rings_lt_lem_158 x < S.polynomial_rings_lt_lem_158 y) (hz : z ≠ 0)
    (h_step_hyp_21172 : matrixLinearDef_900 (S.w d z) = 0) :
    S.w d x < S.w d (y * z) := by
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := by
      rintro rfl
      exact lt_irrefl _ h
    rw [map_zero, map_mul]
    exact zero_lt_iff.mpr (mul_ne_zero ((S.w d).ne_zero_iff.mpr hy) ((S.w d).ne_zero_iff.mpr hz))
  · have hy : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact not_lt_zero h
    have h_step_hyp_37684 : S.w d y ≠ 0 := (S.w d).ne_zero_iff.mpr hy
    have h_diff_hyp_86 : S.w d z ≠ 0 := (S.w d).ne_zero_iff.mpr hz
    apply combinatorics_graph_lt_lem_34 ((S.w d).ne_zero_iff.mpr hx)
      (by rw [map_mul]; exact mul_ne_zero h_step_hyp_37684 h_diff_hyp_86)
    rw [map_mul, combinatorics_graph_eq_lem_6330 h_step_hyp_37684 h_diff_hyp_86, h_step_hyp_21172, add_zero, S.size, S.size]
    exact combinatorics_graph_lt_lem_604 ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hx) ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hy)
      (by rw [S.prop_fld_810, S.prop_fld_810]) h

theorem combinatorics_graph_iff_lem_376 (γ : Γ) (h : γ ≠ 0) : γ < 1 ↔ matrixLinearDef_900 γ < 0 ∨ (matrixLinearDef_900 γ = 0 ∧ 0 < IsPolynomialRingsIffPred48 γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  have h1 : ((x : Γ) < 1) ↔ x < 1 := by
    rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  rw [h1]
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero, neg_pos]

theorem combinatorics_graph_eq_lem_3914 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} (hO : IsCombinatoricsGraphLtPred26 S.polynomial_rings_lt_lem_158 u) (i : Fin 4) :
    S.polynomial_rings_lt_lem_158 (u i) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.polynomial_rings_lt_lem_158 (u k))
  have hm' : norm_le_lem S.polynomial_rings_lt_lem_158 u = S.polynomial_rings_lt_lem_158 (u m) := hm
  apply le_antisymm (Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (u k)) (Finset.mem_univ i))
  by_contra hle
  have hlt : S.polynomial_rings_lt_lem_158 (u i) < S.polynomial_rings_lt_lem_158 (u m) := hm ▸ not_le.mp hle
  have h := hO i m
  rw [S.polynomial_rings_lt_lem_158.map_add_eq_of_lt_right hlt, hm'] at h
  exact lt_irrefl _ h

theorem combinatorics_graph_ne_zero_lem_384 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} (hu : CoreArithmeticOneNs D u) (hO : IsCombinatoricsGraphLtPred26 S.polynomial_rings_lt_lem_158 u)
    (i j k : Fin 4) :
    (u i + u j) / u k ≠ 0 ∧ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 ((u i + u j) / u k)) < 0 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hs : u i + u j ≠ 0 := by
    by_cases hij : i = j
    · subst hij
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero (hu.ne i)
    · exact hu.off i j hij
  have coeff_ne_zero_of_val_lem : (u i + u j) / u k ≠ 0 := div_ne_zero hs (hu.ne k)
  refine ⟨coeff_ne_zero_of_val_lem, ?_⟩
  have hk : 0 < S.polynomial_rings_lt_lem_158 (u k) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hu.ne k))
  have h3 : S.polynomial_rings_lt_lem_158 ((u i + u j) / u k) < 1 := by
    rw [map_div₀, div_lt_one₀ hk, combinatorics_graph_eq_lem_3914 hO k]
    exact hO i j
  rcases (combinatorics_graph_iff_lem_376 _ ((Valuation.ne_zero_iff _).mpr coeff_ne_zero_of_val_lem)).mp h3 with h | h
  · exact h
  · exact absurd h.2 (by rw [S.prop_fld_810]; exact lt_irrefl 0)

theorem combinatorics_graph_lt_lem_202 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) (d : S.Dir) (i j : Fin 4) :
    S.w d (u i / u j) = 1 ∧ matrixLinearDef_900 (S.w d ((u i + u j) / u 3)) < 0 := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  refine ⟨?_, ?_⟩
  · obtain ⟨coeff_ne_zero_of_val_lem, hlg⟩ := combinatorics_graph_ne_zero_lem_384 hu hO i j j
    have h1 : S.w d ((u i + u j) / u j) < 1 := by
      refine (combinatorics_graph_iff_lem_376 _ ((Valuation.ne_zero_iff _).mpr coeff_ne_zero_of_val_lem)).mpr (Or.inl ?_)
      rw [S.size]
      exact hlg
    have he : (u i + u j) / u j = u i / u j + 1 := by
      rw [add_div, div_self (hu.ne j)]
    rw [he, ← (S.w d).map_one] at h1
    have h2 := Valuation.map_sub_eq_of_lt_right (S.w d) h1
    rwa [add_sub_cancel_right, (S.w d).map_one] at h2
  · rw [S.size]
    exact (combinatorics_graph_ne_zero_lem_384 hu hO i j 3).2

theorem combinatorics_graph_eq_lem_4964 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    matrixLinearDef_900 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [matrixLinearDef_900]

theorem combinatorics_graph_eq_lem_6028 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    matrixLinearDef_900 (a * b) = matrixLinearDef_900 a + matrixLinearDef_900 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, combinatorics_graph_eq_lem_4964, combinatorics_graph_eq_lem_4964, combinatorics_graph_eq_lem_4964,
    toAdd_mul, ofLex_add, Prod.fst_add]

theorem abs_ne_zero_lem_190 {a : Γ} (ha : a ≠ 0) (n : ℕ) : matrixLinearDef_900 (a ^ n) = n * matrixLinearDef_900 a := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul,
      show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, combinatorics_graph_eq_lem_4964]
    rfl
  | succ n ih =>
    rw [pow_succ, combinatorics_graph_eq_lem_6028 (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem combinatorics_graph_le_lem_448 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) :
    matrixLinearDef_900 a ≤ matrixLinearDef_900 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [combinatorics_graph_eq_lem_4964, combinatorics_graph_eq_lem_4964]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | h
  · exact h.le
  · exact h.1.le

theorem combinatorics_graph_eq_lem_960 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D x - artinGaloisDef_26 D y := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_3058 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {x : F} (h1 : w x = 1) :
    w (D x) = w (artinGaloisDef_26 D x) := by
  unfold artinGaloisDef_26
  rw [map_div₀, h1, div_one]

theorem combinatorics_graph_eq_lem_5962 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {c : Γ} (hc : c ≠ 0)
    (h : ∀ i, w (u i) = c) (i j : Fin 4) :
    pp D w u i j = w (artinGaloisDef_26 D (u i / u j)) ^ 7 := by
  have hn : norm_le_lem w u = c := by
    unfold norm_le_lem
    simp only [h]
    exact Finset.sup_const Finset.univ_nonempty c
  unfold pp
  rw [map_mul, map_mul, map_pow, h, h, hn, sq, mul_comm (c * c)]
  exact mul_div_cancel_right₀ _ (mul_ne_zero hc hc)

theorem combinatorics_graph_ne_zero_lem_150 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) {τ : F} (hτ : IsCombinatoricsGraphPropPred10 u S τ) :
    tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u = S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 ∧ ∀ d, tensor_liouville_eq_lem D (S.w d) u ≠ 0 ∧
      matrixLinearDef_900 (tensor_liouville_eq_lem D (S.w d) u) = 7 * matrixLinearDef_900 (S.w d (artinGaloisDef_26 D (u 1 / u 3))) := by
  have hS' := hS
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS'
  have coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0 := hu.ne
  obtain ⟨i0, -, matrix_linear_eq_zero_lem_1390⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.polynomial_rings_lt_lem_158 (u i))
  have h_step_hyp_4400 : norm_le_lem S.polynomial_rings_lt_lem_158 u = S.polynomial_rings_lt_lem_158 (u i0) := by
    unfold norm_le_lem
    exact matrix_linear_eq_zero_lem_1390
  have hw : ∀ i, S.polynomial_rings_lt_lem_158 (u i) = S.polynomial_rings_lt_lem_158 (u i0) := by
    intro i
    have hlt : S.polynomial_rings_lt_lem_158 (u i + u i0) < S.polynomial_rings_lt_lem_158 (-u i0) := by
      rw [Valuation.map_neg, ← h_step_hyp_4400]
      exact hO i i0
    have e : u i = -u i0 + (u i + u i0) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ hlt, Valuation.map_neg]
  have h0 : S.polynomial_rings_lt_lem_158 (u i0) ≠ 0 := (_root_.map_ne_zero _).mpr (coeff_ne_zero_of_val_lem i0)
  have hq : ∀ i, S.polynomial_rings_lt_lem_158 (u i / u 3) = 1 := fun i => by rw [map_div₀, hw i, hw 3, div_self h0]
  have h_eq_hyp_2822 := combinatorics_graph_eq_lem_5962 D S.polynomial_rings_lt_lem_158 u h0 hw
  have hom : ∀ i j, artinGaloisDef_26 D (u i / u j) = artinGaloisDef_26 D (u i / u 3) - artinGaloisDef_26 D (u j / u 3) := by
    intro i j
    rw [← combinatorics_graph_eq_lem_960 D (div_ne_zero (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem 3)) (div_ne_zero (coeff_ne_zero_of_val_lem j) (coeff_ne_zero_of_val_lem 3))]
    congr 1
    exact (div_div_div_cancel_right₀ (coeff_ne_zero_of_val_lem 3) _ _).symm
  obtain ⟨ha0, hlt, hτ1, -⟩ := hτ
  have core_arithmetic_prop_lem_2528 : S.polynomial_rings_lt_lem_158 (τ ^ 2 * artinGaloisDef_26 D (u 1 / u 3)) = S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    rw [map_mul, map_pow, hτ1, one_pow, one_mul]
  have hc : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3)) = S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    have e : artinGaloisDef_26 D (u 2 / u 3) =
        τ ^ 2 * artinGaloisDef_26 D (u 1 / u 3) + (artinGaloisDef_26 D (u 2 / u 3) - τ ^ 2 * artinGaloisDef_26 D (u 1 / u 3)) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [core_arithmetic_prop_lem_2528]), core_arithmetic_prop_lem_2528]
  have h3 : artinGaloisDef_26 D (u 3 / u 3) = 0 := by
    rw [div_self (coeff_ne_zero_of_val_lem 3)]
    unfold artinGaloisDef_26
    simp
  have hsum : u 0 / u 3 = -(u 1 / u 3) - u 2 / u 3 - 1 := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    have h_eq_hyp_9622 := coeff_ne_zero_of_val_lem 3
    field_simp
    linear_combination e
  have hw0 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 0 / u 3)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    have coreArithmeticDef_430 : D (-(u 1 / u 3) - u 2 / u 3 - 1) = -D (u 1 / u 3) - D (u 2 / u 3) := by
      rw [map_sub D, map_sub D, map_neg D, Derivation.map_one_eq_zero, sub_zero]
    rw [← combinatorics_graph_eq_lem_3058 D S.polynomial_rings_lt_lem_158 (hq 0), hsum, coreArithmeticDef_430]
    calc S.polynomial_rings_lt_lem_158 (-D (u 1 / u 3) - D (u 2 / u 3))
        ≤ max (S.polynomial_rings_lt_lem_158 (-D (u 1 / u 3))) (S.polynomial_rings_lt_lem_158 (D (u 2 / u 3))) := Valuation.map_sub _ _ _
      _ = S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
        rw [Valuation.map_neg, combinatorics_graph_eq_lem_3058 D S.polynomial_rings_lt_lem_158 (hq 1),
          combinatorics_graph_eq_lem_3058 D S.polynomial_rings_lt_lem_158 (hq 2), hc, max_self]
  have hk : ∀ k, S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u k / u 3)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    intro k
    fin_cases k
    · exact hw0
    · exact le_rfl
    · exact hc.le
    · show S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 3 / u 3)) ≤ _
      rw [h3, map_zero]
      exact zero_le
  have hb : ∀ i j, S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u i / u j)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    intro i j
    rw [hom]
    exact (Valuation.map_sub _ _ _).trans (max_le (hk i) (hk j))
  have h_lt_hyp_838 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u = S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 := by
    unfold tensor_liouville_eq_lem
    apply le_antisymm
    · exact Finset.sup_le fun c _ => by
        show pp D S.polynomial_rings_lt_lem_158 u c.1 c.2 ≤ _
        rw [h_eq_hyp_2822]
        exact pow_le_pow_left' (hb _ _) 7
    · rw [← h_eq_hyp_2822 1 3]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.polynomial_rings_lt_lem_158 u c.1 c.2)
        (Finset.mem_univ (1, 3))
  refine ⟨h_lt_hyp_838, fun d => ?_⟩
  have h_step_hyp_42088 : S.w d (u 3) ≠ 0 := (_root_.map_ne_zero _).mpr (coeff_ne_zero_of_val_lem 3)
  have core_arithmetic_eq_lem_15176 : ∀ i, S.w d (u i) = S.w d (u 3) := fun i => by
    have e := (combinatorics_graph_lt_lem_202 hS d i 3).1
    rw [map_div₀, div_eq_one_iff_eq h_step_hyp_42088] at e
    exact e
  have h_eq_hyp_8954 := combinatorics_graph_eq_lem_5962 D (S.w d) u h_step_hyp_42088 core_arithmetic_eq_lem_15176
  have h_step_hyp_22366 : S.w d (artinGaloisDef_26 D (u 1 / u 3)) ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have hle : S.w d (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 ≤ tensor_liouville_eq_lem D (S.w d) u := by
    rw [← h_eq_hyp_8954 1 3]
    unfold tensor_liouville_eq_lem
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ (1, 3))
  have h_step_hyp_36116 : S.w d (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 ≠ 0 := pow_ne_zero 7 h_step_hyp_22366
  have h_step_hyp_23108 : tensor_liouville_eq_lem D (S.w d) u ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h_step_hyp_36116) hle)
  refine ⟨h_step_hyp_23108, ?_⟩
  obtain ⟨c, -, h_le_hyp_2628⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
  have h_step_hyp_51800 : tensor_liouville_eq_lem D (S.w d) u = S.w d (artinGaloisDef_26 D (u c.1 / u c.2)) ^ 7 := by
    rw [← h_eq_hyp_8954]
    exact h_le_hyp_2628
  have h_step_hyp_13410 : S.w d (artinGaloisDef_26 D (u c.1 / u c.2)) ≠ 0 := fun h =>
    h_step_hyp_23108 (by rw [h_step_hyp_51800, h, zero_pow (by norm_num)])
  have hm0 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u c.1 / u c.2)) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero (S.w d)).mp h_step_hyp_13410)
  have h_step_hyp_624 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have h1 : matrixLinearDef_900 (S.w d (artinGaloisDef_26 D (u c.1 / u c.2))) ≤ matrixLinearDef_900 (S.w d (artinGaloisDef_26 D (u 1 / u 3))) := by
    rw [S.size, S.size]
    exact combinatorics_graph_le_lem_448 hm0 h_step_hyp_624 (hb _ _)
  have h2 : matrixLinearDef_900 (S.w d (artinGaloisDef_26 D (u 1 / u 3)) ^ 7) ≤ matrixLinearDef_900 (S.w d (artinGaloisDef_26 D (u c.1 / u c.2)) ^ 7) := by
    rw [← h_step_hyp_51800]
    exact combinatorics_graph_le_lem_448 h_step_hyp_36116 h_step_hyp_23108 hle
  rw [abs_ne_zero_lem_190 h_step_hyp_22366, abs_ne_zero_lem_190 h_step_hyp_13410] at h2
  rw [h_step_hyp_51800, abs_ne_zero_lem_190 h_step_hyp_13410]
  push_cast at h2 ⊢
  linarith

theorem combinatorics_graph_eq_lem_1958 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    matrixLinearDef_900 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [matrixLinearDef_900]

theorem combinatorics_graph_eq_lem_3880 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, combinatorics_graph_eq_lem_1958, combinatorics_graph_eq_lem_1958, combinatorics_graph_eq_lem_1958,
    toAdd_mul]
  rfl

theorem combinatorics_graph_eq_lem_1094 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixLinearDef_900 (x / y) = matrixLinearDef_900 x - matrixLinearDef_900 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_div, combinatorics_graph_eq_lem_1958, combinatorics_graph_eq_lem_1958, combinatorics_graph_eq_lem_1958,
    toAdd_div]
  rfl

theorem abs_ne_zero_lem_178 (x : Γ) (n : ℕ) : matrixLinearDef_900 (x ^ n) = n * matrixLinearDef_900 x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, combinatorics_graph_eq_lem_1958]
    rfl
  | succ n ih =>
    by_cases hx : x = 0
    · subst hx
      simp [matrixLinearDef_900]
    · rw [pow_succ, combinatorics_graph_eq_lem_3880 (pow_ne_zero n hx) hx, ih]
      push_cast
      ring

theorem combinatorics_graph_ne_zero_lem_254 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : matrixLinearDef_900 x ≤ matrixLinearDef_900 y := by
  have hy : y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 hx) h).ne'
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [combinatorics_graph_eq_lem_1958, combinatorics_graph_eq_lem_1958]
  have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := WithZero.coe_le_coe.1 h
  rcases Prod.Lex.le_iff.1 h' with h1 | h1
  · exact h1.le
  · exact h1.1.le

theorem combinatorics_graph_eq_lem_1738 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixLinearDef_900 (max x y) = max (matrixLinearDef_900 x) (matrixLinearDef_900 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (combinatorics_graph_ne_zero_lem_254 hx h)]
  · rw [max_eq_left h, max_eq_left (combinatorics_graph_ne_zero_lem_254 hy h)]

theorem combinatorics_graph_iff_lem_178 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ matrixLinearDef_900 x = matrixLinearDef_900 x')
    (hy : (y = 0 ↔ y' = 0) ∧ matrixLinearDef_900 y = matrixLinearDef_900 y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ matrixLinearDef_900 (max x y) = matrixLinearDef_900 (max x' y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.1 h0, max_eq_right zero_le, max_eq_right zero_le]
    exact hy
  by_cases h1 : y = 0
  · rw [h1, hy.1.1 h1, max_eq_left zero_le, max_eq_left zero_le]
    exact hx
  have h_deriv_hyp_28 : x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have h_eq_hyp_8490 : y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · exact (lt_of_lt_of_le (zero_lt_iff.2 h0) (le_max_left _ _)).ne'
  · exact (lt_of_lt_of_le (zero_lt_iff.2 h_deriv_hyp_28) (le_max_left _ _)).ne'
  · rw [combinatorics_graph_eq_lem_1738 h0 h1, combinatorics_graph_eq_lem_1738 h_deriv_hyp_28 h_eq_hyp_8490, hx.2, hy.2]

theorem combinatorics_graph_iff_lem_348 {ι : Type} (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, (f i = 0 ↔ g i = 0) ∧ matrixLinearDef_900 (f i) = matrixLinearDef_900 (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ matrixLinearDef_900 (s.sup f) = matrixLinearDef_900 (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact combinatorics_graph_iff_lem_178 (h a) ih

theorem combinatorics_graph_iff_lem_374 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ matrixLinearDef_900 x = matrixLinearDef_900 x')
    (hy : (y = 0 ↔ y' = 0) ∧ matrixLinearDef_900 y = matrixLinearDef_900 y') :
    (x * y = 0 ↔ x' * y' = 0) ∧ matrixLinearDef_900 (x * y) = matrixLinearDef_900 (x' * y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.1 h0, zero_mul, zero_mul]
    exact ⟨Iff.rfl, rfl⟩
  by_cases h1 : y = 0
  · rw [h1, hy.1.1 h1, mul_zero, mul_zero]
    exact ⟨Iff.rfl, rfl⟩
  have h_deriv_hyp_28 : x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have h_eq_hyp_8490 : y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false (mul_ne_zero h0 h1) (mul_ne_zero h_deriv_hyp_28 h_eq_hyp_8490), ?_⟩
  rw [combinatorics_graph_eq_lem_3880 h0 h1, combinatorics_graph_eq_lem_3880 h_deriv_hyp_28 h_eq_hyp_8490, hx.2, hy.2]

theorem combinatorics_graph_iff_lem_424 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ matrixLinearDef_900 x = matrixLinearDef_900 x')
    (hy : (y = 0 ↔ y' = 0) ∧ matrixLinearDef_900 y = matrixLinearDef_900 y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ matrixLinearDef_900 (x / y) = matrixLinearDef_900 (x' / y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.1 h0, zero_div, zero_div]
    exact ⟨Iff.rfl, rfl⟩
  by_cases h1 : y = 0
  · rw [h1, hy.1.1 h1, div_zero, div_zero]
    exact ⟨Iff.rfl, rfl⟩
  have h_deriv_hyp_28 : x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have h_eq_hyp_8490 : y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false (div_ne_zero h0 h1) (div_ne_zero h_deriv_hyp_28 h_eq_hyp_8490), ?_⟩
  rw [combinatorics_graph_eq_lem_1094 h0 h1, combinatorics_graph_eq_lem_1094 h_deriv_hyp_28 h_eq_hyp_8490, hx.2, hy.2]

theorem combinatorics_graph_iff_lem_480 {x x' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ matrixLinearDef_900 x = matrixLinearDef_900 x') (n : ℕ) :
    (x ^ n = 0 ↔ x' ^ n = 0) ∧ matrixLinearDef_900 (x ^ n) = matrixLinearDef_900 (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ⟨Iff.rfl, rfl⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact combinatorics_graph_iff_lem_374 ih hx

theorem combinatorics_graph_iff_lem_14 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (u : Fin 4 → F) (d : S.Dir) :
    (tensor_liouville_eq_lem D (S.w d) u = 0 ↔ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u = 0) ∧ matrixLinearDef_900 (tensor_liouville_eq_lem D (S.w d) u) = matrixLinearDef_900 (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) := by
  have hw : ∀ g, (S.w d g = 0 ↔ S.polynomial_rings_lt_lem_158 g = 0) ∧ matrixLinearDef_900 (S.w d g) = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g) := fun g =>
    ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], S.size d g⟩
  have hA : (norm_le_lem (S.w d) u = 0 ↔ norm_le_lem S.polynomial_rings_lt_lem_158 u = 0) ∧ matrixLinearDef_900 (norm_le_lem (S.w d) u) = matrixLinearDef_900 (norm_le_lem S.polynomial_rings_lt_lem_158 u) :=
    combinatorics_graph_iff_lem_348 _ _ _ fun i => hw (u i)
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem Arithmetic2.LevelSeven.pp
  exact combinatorics_graph_iff_lem_348 _ _ _ fun c =>
    combinatorics_graph_iff_lem_424 (hw _) (combinatorics_graph_iff_lem_480 hA 2)

theorem combinatorics_graph_eq_lem_3420 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q)
    (matrix_eq_zero_lem_168 : combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (d : S.Dir) :
    matrixLinearDef_900 (PolynomialRingsNs1248 D (S.w d) (S.δ d) u) = 14 * matrixLinearDef_900 (tensor_liouville_eq_lem D (S.w d) u) := by
  obtain ⟨hL, hu, hB, hF0, hF, -, IsConvexMeasureExistsPred82, -⟩ := hS
  have h1 := hL.2.2.1 K F D u hu S q0 q hB hF0 hF d
  have h0 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 14 := by
    unfold Arithmetic2.LevelSeven.PolynomialRingsNs1248
    rw [dite_cond_eq_false (eq_false IsConvexMeasureExistsPred82)]
    show max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u) ^ 14 = _
    rw [max_eq_left matrix_eq_zero_lem_168]
  rw [h1, h0, abs_ne_zero_lem_178, (combinatorics_graph_iff_lem_14 S u d).2]
  push_cast
  ring

theorem combinatorics_graph_eq_zero_lem_276 {γ : Γ} (h : matrixLinearDef_900 γ < 0) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
    unfold matrixLinearDef_900 at h
    rw [dif_neg h0, WithZero.unzero_coe] at h
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
    exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem combinatorics_graph_lt_lem_380 {γ : Γ} (h0 : γ ≠ 0) (h : γ < 1) (ho : IsPolynomialRingsIffPred48 γ = 0) : matrixLinearDef_900 γ < 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold matrixLinearDef_900
  unfold IsPolynomialRingsIffPred48 at ho
  rw [dif_neg h0, WithZero.unzero_coe] at ho ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one] at h
  rcases Prod.Lex.lt_iff.mp h with h1 | ⟨-, h2⟩
  · exact h1
  · exfalso
    simp at h2
    omega

theorem combinatorics_graph_le_lem_2346 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) (d : S.Dir)
    (hd : polynomial_rings_eq_lem_2 D (S.w d) (coreArithmeticDef_2112 0 u) < tensor_liouville_eq_lem D (S.w d) u) :
    tensor_liouville_eq_lem D (S.w d) u ^ 6 *
        S.w d ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 56 ≤
      PolynomialRingsNs1248 D (S.w d) (S.δ d) u := by
  have coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0 := hS.2.1.ne
  have h_step_hyp_31850 : coreArithmeticDef_2112 0 u = u := by
    funext i
    simp [coreArithmeticDef_2112]
  rw [h_step_hyp_31850] at hd
  have hw0 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have h2 : S.w d 2 < 1 := by
    apply combinatorics_graph_eq_zero_lem_276
    rw [S.size]
    have h_le_hyp_11598 : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2]
      exact (_root_.map_ne_zero _).mpr two_ne_zero
    exact combinatorics_graph_lt_lem_380 ((_root_.map_ne_zero _).mpr h_le_hyp_11598) hw0 (S.prop_fld_810 2)
  have h_step_hyp_3070 := hS.1.2.1 K F D u hS.2.1 (S.w d) (S.δ d) (q d) h2 (S.ap d) (hS.2.2.2.2.1 d)
  rw [h_step_hyp_3070.2.2 hd]
  have hw1 : S.w d (u 1) ≠ 0 := (_root_.map_ne_zero _).mpr (coeff_ne_zero_of_val_lem 1)
  have heq : ∀ i, S.w d (u i) = S.w d (u 1) := fun i => by
    have h := (combinatorics_graph_lt_lem_202 hS d i 1).1
    rwa [map_div₀, div_eq_one_iff_eq hw1] at h
  have hnA : Arithmetic2.CoreArithmeticNs2070.norm_le_lem (S.w d) u = S.w d (u 1) := by
    unfold Arithmetic2.CoreArithmeticNs2070.norm_le_lem
    simp_rw [heq]
    exact Finset.sup_const Finset.univ_nonempty _
  have mvpoly_poly_supp_mem_lem_114 : Arithmetic2.CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) u = 1 := by
    unfold Arithmetic2.CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [heq 0, heq 2, heq 3, max_self, min_self, hnA, div_self hw1]
  have hlt : S.w d ((u 0 + u 1) / u 3) < 1 :=
    combinatorics_graph_eq_zero_lem_276 (combinatorics_graph_lt_lem_202 hS d 0 1).2
  have h3 : S.w d (u 0 + u 1) < S.w d (u 3) := by
    have e : u 0 + u 1 = (u 0 + u 1) / u 3 * u 3 := (div_mul_cancel₀ _ (coeff_ne_zero_of_val_lem 3)).symm
    rw [e, map_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (coeff_ne_zero_of_val_lem 3))) hlt
  have h_eq_hyp_9768 : Arithmetic2.LevelSeven.MatrixLinearExpansionNs D (S.w d) u := ⟨hd, heq 3 ▸ h3, h3⟩
  have hjs : Arithmetic2.LevelSeven.prodDef_92 D (S.w d) (S.δ d) u =
      S.w d ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 := by
    unfold Arithmetic2.LevelSeven.prodDef_92
    rw [if_pos h_eq_hyp_9768]
    have e : (∏ i, u i) * Arithmetic2.LevelSeven.combinatoricsGraphDef_558 D (S.δ d) u ^ 7 =
        ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 *
          (u 0 / u 1 * (u 2 / u 1) * (u 3 / u 1) / u 1 ^ 3) := by
      unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_558
      rw [Fin.prod_univ_four]
      field_simp [coeff_ne_zero_of_val_lem 0, coeff_ne_zero_of_val_lem 1, coeff_ne_zero_of_val_lem 2, coeff_ne_zero_of_val_lem 3]
    rw [e, map_mul, map_div₀, map_mul, map_mul, (combinatorics_graph_lt_lem_202 hS d 0 1).1,
      (combinatorics_graph_lt_lem_202 hS d 2 1).1, (combinatorics_graph_lt_lem_202 hS d 3 1).1, map_pow,
      map_pow (S.w d) (u 1) 3, hnA, one_mul, one_mul,
      mul_assoc, one_div, inv_mul_cancel₀ (pow_ne_zero 3 hw1), mul_one]
  unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
  rw [mvpoly_poly_supp_mem_lem_114, hjs, one_mul]
  refine le_trans (le_of_eq ?_) (le_max_of_le_right (le_max_left _ _))
  rw [← pow_mul]

theorem combinatorics_graph_eq_lem_5346 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    matrixLinearDef_900 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 ∧
      IsPolynomialRingsIffPred48 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [matrixLinearDef_900, IsPolynomialRingsIffPred48]

theorem combinatorics_graph_eq_lem_5364 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    matrixLinearDef_900 (a * b) = matrixLinearDef_900 a + matrixLinearDef_900 b ∧ IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [combinatorics_graph_eq_lem_5346, toAdd_mul, ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨trivial, by ring⟩

theorem combinatorics_graph_eq_zero_lem_620 : matrixLinearDef_900 (1 : Γ) = 0 ∧ IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  have h := combinatorics_graph_eq_lem_5346 1
  simpa using h

theorem combinatorics_graph_eq_lem_3036 {a : Γ} (ha : a ≠ 0) (n : ℕ) :
    matrixLinearDef_900 (a ^ n) = n * matrixLinearDef_900 a ∧ IsPolynomialRingsIffPred48 (a ^ n) = n * IsPolynomialRingsIffPred48 a := by
  induction n with
  | zero => simpa using combinatorics_graph_eq_zero_lem_620
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := combinatorics_graph_eq_lem_5364 (pow_ne_zero n ha) ha
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem combinatorics_graph_eq_lem_902 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : matrixLinearDef_900 a = matrixLinearDef_900 b)
    (h2 : IsPolynomialRingsIffPred48 a = IsPolynomialRingsIffPred48 b) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [(combinatorics_graph_eq_lem_5346 x).1, (combinatorics_graph_eq_lem_5346 y).1] at h1
  rw [(combinatorics_graph_eq_lem_5346 x).2, (combinatorics_graph_eq_lem_5346 y).2, neg_inj] at h2
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem combinatorics_graph_lt_lem_118 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) {τ : F} (hτ : IsCombinatoricsGraphPropPred10 u S τ) (d : S.Dir)
    (hd : polynomial_rings_eq_lem_2 D (S.w d) (coreArithmeticDef_2112 0 u) < tensor_liouville_eq_lem D (S.w d) u)
    (hF : IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D (S.w d) u) = 7 * (IsPolynomialRingsIffPred48 (S.w d (artinGaloisDef_26 D (u 1 / u 3))) + 2 * min 0 (IsPolynomialRingsIffPred48 (S.w d τ)))) :
    0 < IsPolynomialRingsIffPred48 (S.w d τ) := by
  by_contra h_eventually_hyp_108
  have hneg := not_lt.mp h_eventually_hyp_108
  have hu : CoreArithmeticOneNs D u := hS.2.1
  obtain ⟨hom, hlt, hτ1, hτ2⟩ := hτ
  have h_le_hyp_8702 : τ ≠ 0 := by
    intro h
    rw [h, map_zero] at hτ1
    exact zero_ne_one hτ1
  have h_step_hyp_26256 : matrixLinearDef_900 (S.w d τ) = 0 := by rw [S.size, hτ1]; exact combinatorics_graph_eq_zero_lem_620.1
  have h_step_hyp_3828 : S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).mpr h_le_hyp_8702
  have h_step_hyp_37684 : S.w d (artinGaloisDef_26 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hom
  have h_step_hyp_21172 : matrixLinearDef_900 (S.w d (τ ^ 2)) = 0 := by
    rw [map_pow, (combinatorics_graph_eq_lem_3036 h_step_hyp_3828 2).1, h_step_hyp_26256, mul_zero]
  have hA := combinatorics_graph_lt_lem_32 S d hlt (pow_ne_zero 2 h_le_hyp_8702) h_step_hyp_21172
  have hc : S.w d (artinGaloisDef_26 D (u 2 / u 3)) = S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d τ ^ 2 := by
    have e : artinGaloisDef_26 D (u 2 / u 3) =
        (artinGaloisDef_26 D (u 2 / u 3) - τ ^ 2 * artinGaloisDef_26 D (u 1 / u 3)) + artinGaloisDef_26 D (u 1 / u 3) * τ ^ 2 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ hA, map_mul, map_pow]
  have hc0 : S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d τ ^ 2 ≠ 0 := mul_ne_zero h_step_hyp_37684 (pow_ne_zero 2 h_step_hyp_3828)
  obtain ⟨-, hC⟩ := combinatorics_graph_ne_zero_lem_150 hS ⟨hom, hlt, hτ1, hτ2⟩
  obtain ⟨h_step_hyp_4904, h_step_hyp_18958⟩ := hC d
  have artin_galois_exists_of_submodule_matrix_lem : min 0 (IsPolynomialRingsIffPred48 (S.w d τ)) = IsPolynomialRingsIffPred48 (S.w d τ) := min_eq_right hneg
  rw [artin_galois_exists_of_submodule_matrix_lem] at hF
  have hE : tensor_liouville_eq_lem D (S.w d) u = S.w d (artinGaloisDef_26 D (u 2 / u 3)) ^ 7 := by
    rw [hc]
    apply combinatorics_graph_eq_lem_902 h_step_hyp_4904 (pow_ne_zero 7 hc0)
    · rw [h_step_hyp_18958, (combinatorics_graph_eq_lem_3036 hc0 7).1, (combinatorics_graph_eq_lem_5364 h_step_hyp_37684 (pow_ne_zero 2 h_step_hyp_3828)).1,
        (combinatorics_graph_eq_lem_3036 h_step_hyp_3828 2).1, h_step_hyp_26256]
      push_cast
      ring
    · rw [hF, (combinatorics_graph_eq_lem_3036 hc0 7).2, (combinatorics_graph_eq_lem_5364 h_step_hyp_37684 (pow_ne_zero 2 h_step_hyp_3828)).2,
        (combinatorics_graph_eq_lem_3036 h_step_hyp_3828 2).2]
      push_cast
      ring
  have hu3 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hui : ∀ i, S.w d (u i) = S.w d (u 3) := by
    intro i
    have h1 := (combinatorics_graph_lt_lem_202 hS d i 3).1
    rw [map_div₀, div_eq_one_iff_eq hu3] at h1
    exact h1
  have hnA : norm_le_lem (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hui i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hpp : pp D (S.w d) u 2 3 = tensor_liouville_eq_lem D (S.w d) u := by
    rw [hE, pp, hnA, map_mul, map_mul, map_pow, hui 2, div_eq_iff (pow_ne_zero 2 hu3), sq]
    exact mul_comm _ _
  have h_step_hyp_31850 : coreArithmeticDef_2112 0 u = u := by
    funext i
    simp [coreArithmeticDef_2112]
  rw [h_step_hyp_31850] at hd
  have hle : tensor_liouville_eq_lem D (S.w d) u ≤ polynomial_rings_eq_lem_2 D (S.w d) u := by
    rw [← hpp]
    exact le_max_right _ _
  exact absurd hd (not_lt.mpr hle)

theorem combinatorics_graph_le_lem_1664 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ g h : F) (h2 : (2 : F) ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (hbg : w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h_tendsto_hyp_68 : w (δ' h - δ h - φ * D h) ≤ w 2 * w h) :
    w (combinatoricsGraphDef_306 D δ' g h - combinatoricsGraphDef_306 D δ g h) ≤ max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h)) := by
  have key : combinatoricsGraphDef_306 D δ' g h - combinatoricsGraphDef_306 D δ g h =
      (δ' g - δ g - φ * D g) / (2 * g) * artinGaloisDef_26 D h - (δ' h - δ h - φ * D h) / (2 * h) * artinGaloisDef_26 D g := by
    simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26]
    field_simp
    ring
  have hA : w ((δ' g - δ g - φ * D g) / (2 * g)) ≤ 1 := by
    rw [div_eq_mul_inv, map_mul]
    calc w (δ' g - δ g - φ * D g) * w ((2 * g)⁻¹) ≤ w (2 * g) * w ((2 * g)⁻¹) := by
          rw [map_mul w (2 : F) g]
          exact mul_le_mul_of_nonneg_right hbg zero_le
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero h2 hg), map_one]
  have hB : w ((δ' h - δ h - φ * D h) / (2 * h)) ≤ 1 := by
    rw [div_eq_mul_inv, map_mul]
    calc w (δ' h - δ h - φ * D h) * w ((2 * h)⁻¹) ≤ w (2 * h) * w ((2 * h)⁻¹) := by
          rw [map_mul w (2 : F) h]
          exact mul_le_mul_of_nonneg_right h_tendsto_hyp_68 zero_le
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero h2 hh), map_one]
  rw [key]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hA).trans (le_max_right _ _)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hB).trans (le_max_left _ _)

theorem combinatorics_graph_eq_lem_2912 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : combinatoricsGraphDef_306 D δ (-g) (-h) = combinatoricsGraphDef_306 D (fun x => -δ (-x)) g h := by
  simp only [combinatoricsGraphDef_306, symbol, map_neg, neg_mul_neg]
  ring

theorem combinatorics_graph_le_lem_192 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : ConvexMeasureNs14 2 w δ) (g : F) :
    w (-δ (-g) - δ g - 0 * g) ≤ w 2 * w g := by
  have h0 : δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have := hA.add g (-g)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
  have e : -δ (-g) - δ g - 0 * g = 0 - δ g - δ (-g) := by ring
  rw [e]
  simpa using this

theorem combinatorics_graph_le_lem_1062 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {τ : F} (hτ : IsCombinatoricsGraphPropPred10 u S τ) :
    S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
  have e : artinGaloisDef_26 D (u 2 / u 3) =
      (artinGaloisDef_26 D (u 2 / u 3) - τ ^ 2 * artinGaloisDef_26 D (u 1 / u 3)) + τ ^ 2 * artinGaloisDef_26 D (u 1 / u 3) := by ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le hτ.2.1.le ?_)
  rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]

theorem combinatorics_graph_eq_lem_5620 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hO : IsCombinatoricsGraphLtPred26 w u) (j : Fin 4) : w (u j) = norm_le_lem w u := by
  obtain ⟨i0, -, matrix_linear_eq_zero_lem_1390⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have e : norm_le_lem w u = w (u i0) := matrix_linear_eq_zero_lem_1390
  have hlt : w (u j + u i0) < w (u i0) := e ▸ hO j i0
  have : u j = -u i0 + (u j + u i0) := by ring
  rw [e, this, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg]),
    Valuation.map_neg]

theorem combinatorics_graph_le_lem_3186 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) {τ : F} (hτ : IsCombinatoricsGraphPropPred10 u S τ)
    (matrix_eq_zero_lem_168 : combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) :
    S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ∧
      ∀ d, S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := id hS
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have ha : u 1 / u 3 ≠ 0 := div_ne_zero (hu.ne 1) (hu.ne 3)
  have hb : u 2 / u 3 ≠ 0 := div_ne_zero (hu.ne 2) (hu.ne 3)
  have h_step_hyp_60864 : S.polynomial_rings_lt_lem_158 ((2 : ℕ) : F) = S.polynomial_rings_lt_lem_158 2 := by norm_num
  have hba := combinatorics_graph_le_lem_1062 hτ
  have hnA := combinatorics_graph_eq_lem_5620 S.polynomial_rings_lt_lem_158 u hO
  have hjk : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 := by
    have h1 : det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 u ≤ combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
      unfold combinatoricsGraphDef_136
      have := Finset.le_sup (f := fun k : Fin 4 => det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ Equiv.swap 0 k))
        (Finset.mem_univ 0)
      simpa using this
    have h3 := h1.trans matrix_eq_zero_lem_168
    rw [(combinatorics_graph_ne_zero_lem_150 hS hτ).1] at h3
    have hn : norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := by
      rw [← hnA 0]
      exact (_root_.map_ne_zero _).mpr (hu.ne 0)
    have e : det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 u = S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
      unfold det_deriv_eq_lem_6
      rw [map_mul, map_prod, Fin.prod_univ_four, hnA 0, hnA 1, hnA 2, hnA 3, map_pow,
        show norm_le_lem S.polynomial_rings_lt_lem_158 u * norm_le_lem S.polynomial_rings_lt_lem_158 u * norm_le_lem S.polynomial_rings_lt_lem_158 u * norm_le_lem S.polynomial_rings_lt_lem_158 u = norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 4 by
          simp only [pow_succ, pow_zero, one_mul]]
      exact mul_div_cancel_left₀ _ (pow_ne_zero 4 hn)
    rwa [e] at h3
  have hj1 : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) :=
    (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hjk
  have hmax : max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3))) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3))) =
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := max_eq_left hba
  have h_ne_zero_hyp_1368 : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    rw [neg_div, neg_div, combinatorics_graph_eq_lem_2912]
    have hd := combinatorics_graph_le_lem_1664 D S.polynomial_rings_lt_lem_158 S.δ0 (fun x => -S.δ0 (-x)) 0 (u 1 / u 3) (u 2 / u 3)
      h2 ha hb (by have := combinatorics_graph_le_lem_192 S.polynomial_rings_lt_lem_158 S.δ0 S.matrix_linear_eq_lem_1908 (u 1 / u 3); simpa using this)
      (by have := combinatorics_graph_le_lem_192 S.polynomial_rings_lt_lem_158 S.δ0 S.matrix_linear_eq_lem_1908 (u 2 / u 3); simpa using this)
    rw [hmax] at hd
    have e : combinatoricsGraphDef_306 D (fun x => -S.δ0 (-x)) (u 1 / u 3) (u 2 / u 3) =
        (combinatoricsGraphDef_306 D (fun x => -S.δ0 (-x)) (u 1 / u 3) (u 2 / u 3) - combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (u 2 / u 3)) +
          combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (u 2 / u 3) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hd hj1)
  refine ⟨h_ne_zero_hyp_1368, fun d => ?_⟩
  obtain ⟨φ, hφ⟩ := S.compat d
  have hd := combinatorics_graph_le_lem_1664 D S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ (-u 1 / u 3) (-u 2 / u 3) h2
    (div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3))
    (div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3))
    (by rw [← h_step_hyp_60864]; exact hφ _) (by rw [← h_step_hyp_60864]; exact hφ _)
  have hom : ∀ i, artinGaloisDef_26 D (-u i / u 3) = artinGaloisDef_26 D (u i / u 3) := by
    intro i
    simp only [artinGaloisDef_26, neg_div, map_neg, div_neg, neg_neg]
  rw [hom, hom, hmax] at hd
  have e : combinatoricsGraphDef_306 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) =
      (combinatoricsGraphDef_306 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) - combinatoricsGraphDef_306 D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) +
        combinatoricsGraphDef_306 D S.δ0 (-u 1 / u 3) (-u 2 / u 3) := by ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le hd h_ne_zero_hyp_1368)


theorem combinatorics_graph_lt_lem_534 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) {τ : F} (hτ : IsCombinatoricsGraphPropPred10 u S τ)
    (hA : S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D S.δ0 q0 u) ^ 7 < S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 14)
    (hj : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3))) (d : S.Dir) :
    S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D (S.δ d) (q d) u) < S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 := by
  obtain ⟨hL, hu, hB, hF0, h_diff_hyp_104, -⟩ := hS
  have hU := hL.1.2.2.2
  have h3 : u 3 ≠ 0 := hu.ne 3
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) h3
  have hg' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) h3
  have key := hU K F D u hu S q0 q hB hF0 h_diff_hyp_104 d _ _ hg hg'
  have hom : ∀ x : F, artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := by
    intro x
    simp only [artinGaloisDef_26, map_neg, neg_div_neg_eq]
  set A := S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) with h_step_hyp_60346
  have h_ne_zero_hyp_1368 : A ≠ 0 := (_root_.map_ne_zero _).mpr hτ.1
  have h_ne_zero_hyp_1938 : 0 < A ^ 2 := pow_pos (zero_lt_iff.mpr h_ne_zero_hyp_1368) 2
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have h_step_hyp_2296 : S.polynomial_rings_lt_lem_158 (τ ^ 2 * artinGaloisDef_26 D (u 1 / u 3)) = A := by
    rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]
  have hc : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3)) = A := by
    rw [← h_step_hyp_2296]
    exact Valuation.map_eq_of_sub_lt _ (by rw [h_step_hyp_2296]; exact hτ.2.1)
  have hsize : size D S.polynomial_rings_lt_lem_158 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ A := by
    unfold size
    refine max_le hj (max_le ?_ ?_)
    · rw [neg_div, hom]
    · rw [neg_div, hom, hc]
  have hdiff : S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D (S.δ d) (q d) u - complexAnalyticDef_2 D S.δ0 q0 u) < A ^ 2 := by
    refine lt_of_le_of_lt key ?_
    calc S.polynomial_rings_lt_lem_158 2 * size D S.polynomial_rings_lt_lem_158 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2 ≤ S.polynomial_rings_lt_lem_158 2 * A ^ 2 :=
          by gcongr
      _ < A ^ 2 := mul_lt_of_lt_one_left h_ne_zero_hyp_1938 h2
  have hA2 : S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D S.δ0 q0 u) < A ^ 2 := by
    by_contra h_eventually_hyp_128
    have hcon := not_lt.mp h_eventually_hyp_128
    have h7 : A ^ 14 ≤ S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D S.δ0 q0 u) ^ 7 := by
      calc A ^ 14 = (A ^ 2) ^ 7 := by rw [← pow_mul]
        _ ≤ _ := pow_le_pow_left' hcon 7
    exact absurd hA (not_lt.mpr h7)
  have hsplit : complexAnalyticDef_2 D (S.δ d) (q d) u =
      (complexAnalyticDef_2 D (S.δ d) (q d) u - complexAnalyticDef_2 D S.δ0 q0 u) + complexAnalyticDef_2 D S.δ0 q0 u := by ring
  rw [hsplit]
  exact Valuation.map_add_lt _ hdiff hA2

theorem combinatorics_graph_lt_lem_814 (γ : Γ) (h0 : γ ≠ 0) (hl : matrixLinearDef_900 γ < 0) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe] at hl
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key : toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0 : ℝ), (0 : ℤ)) := by
    rw [Prod.Lex.lt_iff]
    left
    exact hl
  exact key

theorem combinatorics_graph_lt_lem_384 (γ : Γ) (h0 : γ ≠ 0) (hl : matrixLinearDef_900 γ = 0) (ho : 0 < IsPolynomialRingsIffPred48 γ) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
    at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key : toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0 : ℝ), (0 : ℤ)) := by
    rw [Prod.Lex.lt_iff]
    right
    exact ⟨hl, by show (ofLex (Multiplicative.toAdd x)).2 < (0 : ℤ); omega⟩
  exact key

theorem abs_eq_lem_362 (x y : Γ) (h : x ^ 2 = y ^ 2) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hxy zero_le two_ne_zero))
  · exact hxy
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hxy zero_le two_ne_zero))

theorem combinatorics_graph_prop_lem_1368 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) {τ : F} (hτ : IsCombinatoricsGraphPropPred10 u S τ) (d : S.Dir)
    (h_step_hyp_3828 : 0 < IsPolynomialRingsIffPred48 (S.w d τ)) (hH : S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D (S.δ d) (q d) u) < S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 2)
    (hj : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3))) :
    S.w d ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D (S.δ d) (-u 1 / u 3) ((u 0 + u 1) / u 3)) =
      S.w d (τ * artinGaloisDef_26 D (u 1 / u 3)) := by
  have hu := hS.2.1
  have h_eq_hyp_746 := hS.1.1.2.1
  have h_diff_hyp_104 := hS.2.2.2.2.1 d
  have hCF : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).mp inferInstance
  have h3 : u 3 ≠ 0 := hu.ne 3
  have h_sum_hyp_58 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    exact this
  have h_log_height_hyp : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp
    linear_combination h_sum_hyp_58
  have h_step_hyp_14892 : 1 + (u 0 + u 1) / u 3 = -u 2 / u 3 := by
    rw [h_log_height_hyp, neg_div]
    ring
  have hom : ∀ x : F, artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := by
    intro x
    simp only [artinGaloisDef_26, map_neg, neg_div_neg_eq]
  have h_le_hyp_8702 : τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have h_step_hyp_21172 : matrixLinearDef_900 (S.w d (τ ^ 2)) = 0 := by
    rw [S.size, map_pow, hτ.2.2.1, one_pow]
    simp [matrixLinearDef_900]
    rfl
  have h_ne_zero_hyp_696 : D ((u 0 + u 1) / u 3) = -(u 2 / u 3) * artinGaloisDef_26 D (u 2 / u 3) := by
    have h2' : u 2 ≠ 0 := hu.ne 2
    rw [h_log_height_hyp, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, artinGaloisDef_26]
    field_simp
  set v := S.w d with core_arithmetic_eq_lem_15176
  set δ := S.δ d with hδ
  set Q := q d with hQ
  set g := -u 1 / u 3 with h_step_hyp_50890
  set h := (u 0 + u 1) / u 3 with h_step_hyp_46598
  set a := artinGaloisDef_26 D (u 1 / u 3) with h_step_hyp_44200
  set c := artinGaloisDef_26 D (u 2 / u 3) with h_step_hyp_53444
  have hga : artinGaloisDef_26 D g = a := by rw [h_step_hyp_50890, neg_div, hom]
  have hg0 : g ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) h3
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have ha0 : a ≠ 0 := hτ.1
  have h_ne_zero_hyp_166 : v a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have h_ne_zero_hyp_376 : S.polynomial_rings_lt_lem_158 a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have h_ne_zero_hyp_692 : v τ ≠ 0 := (_root_.map_ne_zero _).mpr h_le_hyp_8702
  have tr : ∀ x : F, S.polynomial_rings_lt_lem_158 x < S.polynomial_rings_lt_lem_158 (a ^ 2) → v x < v (a ^ 2 * τ ^ 2) :=
    fun x hx => combinatorics_graph_lt_lem_32 S d hx (pow_ne_zero 2 h_le_hyp_8702) h_step_hyp_21172
  have h_le_hyp_3960 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have val_fld_1784 : v 2 < 1 := by
    have := combinatorics_graph_lt_lem_32 S d (x := 2) (y := 1) (z := 1) (by rw [map_one]; exact h_le_hyp_3960)
      one_ne_zero (by rw [map_one]; simp [matrixLinearDef_900]; rfl)
    rwa [mul_one, map_one] at this
  have h_mem_hyp_3832 := (combinatorics_graph_lt_lem_202 hS d 0 1).2
  have h_step_hyp_23998 : v (u 2 / u 3) = 1 := (combinatorics_graph_lt_lem_202 hS d 2 3).1
  have h_step_hyp_46954 : v h < 1 := combinatorics_graph_lt_lem_814 _ ((_root_.map_ne_zero _).mpr infPlaceFinPlaceDiscrDef) h_mem_hyp_3832
  have h_step_hyp_18508 : S.polynomial_rings_lt_lem_158 h < 1 := combinatorics_graph_lt_lem_814 _ ((_root_.map_ne_zero _).mpr infPlaceFinPlaceDiscrDef)
    (by rw [← S.size d]; exact h_mem_hyp_3832)
  have h_step_hyp_14794 : v (1 + h) = 1 := by rw [h_step_hyp_14892, neg_div, Valuation.map_neg, h_step_hyp_23998]
  have h_val_ne_zero_hyp_4 : v τ < 1 :=
    combinatorics_graph_lt_lem_384 _ h_ne_zero_hyp_692 (by rw [core_arithmetic_eq_lem_15176, S.size, hτ.2.2.1]; simp [matrixLinearDef_900]; rfl) h_step_hyp_3828
  have hlt := combinatorics_graph_lt_lem_32 S d hτ.2.1 (pow_ne_zero 2 h_le_hyp_8702) h_step_hyp_21172
  have hc : v c = v (a * τ ^ 2) := by
    apply Valuation.map_eq_of_sub_lt
    rw [show c - a * τ ^ 2 = c - τ ^ 2 * a by ring]
    exact hlt
  have h_eq_hyp_6942 : D h = -(u 2 / u 3) * c := h_ne_zero_hyp_696
  have h_step_hyp_36298 : v (D h) = v (a * τ ^ 2) := by
    rw [h_eq_hyp_6942, map_mul, Valuation.map_neg, h_step_hyp_23998, one_mul, hc]
  have L := (h_eq_hyp_746 K F D u hu v δ Q val_fld_1784 (S.ap d) h_diff_hyp_104 g h g hg0 infPlaceFinPlaceDiscrDef hg0).2.2.2 h_step_hyp_46954.le h_step_hyp_14794
  rw [hga] at L
  set E := (1 + h) ^ 2 * sum_eq_lem_32 D δ Q g (1 + h) - h ^ 2 * sum_eq_lem_32 D δ Q g h - h * a * (artinGaloisDef_26 D h - a)
    with h_step_hyp_46612
  have sumDef_264 : sum_eq_lem_32 D δ Q g (1 + h) = complexAnalyticDef_2 D δ Q u := by
    rw [h_step_hyp_14892]
    rfl
  have key : (h * combinatoricsGraphDef_306 D δ g h) ^ 2 = -(a * D h) + ((1 + h) ^ 2 * complexAnalyticDef_2 D δ Q u + -E + h * a ^ 2 +
      -(Q g / g ^ 2 * D h ^ 2) + -(Q h * a ^ 2) + -(a * h * D h)) := by
    rw [h_step_hyp_46612, sumDef_264]
    have h_step_hyp_9062 : artinGaloisDef_26 D h = D h / h := rfl
    simp only [sum_eq_lem_32, hga, h_step_hyp_9062]
    field_simp
    ring
  set T := v (a ^ 2 * τ ^ 2) with hT
  have hM : v (-(a * D h)) = T := by
    rw [Valuation.map_neg, map_mul, h_step_hyp_36298, hT, map_mul, map_mul, map_pow, map_pow, pow_two (v a),
      mul_assoc]
  have h_card_lt_hyp_24 : 0 < S.polynomial_rings_lt_lem_158 (a ^ 2) := by
    rw [map_pow]
    exact pow_pos (zero_lt_iff.mpr h_ne_zero_hyp_376) 2
  have mvpoly_poly_eq_lem_1986 : v ((1 + h) ^ 2 * complexAnalyticDef_2 D δ Q u) < T := by
    rw [map_mul, map_pow, h_step_hyp_14794, one_pow, one_mul]
    exact tr _ (by rw [map_pow]; exact hH)
  have polynomial_rings_eq_lem_4406 : v (-E) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt L ?_
    rcases max_choice (v (combinatoricsGraphDef_306 D δ g (1 + h))) (v a) with hm | hm
    · rw [hm, ← map_mul, ← map_mul]
      apply tr
      rw [map_mul, map_mul, map_pow, pow_two]
      have hj' : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D δ g (1 + h)) ≤ S.polynomial_rings_lt_lem_158 a := by rw [h_step_hyp_14892]; exact hj
      calc S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D δ g (1 + h)) * S.polynomial_rings_lt_lem_158 a ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 a * S.polynomial_rings_lt_lem_158 a := by gcongr
        _ = S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 a * S.polynomial_rings_lt_lem_158 a) := mul_assoc _ _ _
        _ < S.polynomial_rings_lt_lem_158 a * S.polynomial_rings_lt_lem_158 a :=
          mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero h_ne_zero_hyp_376 h_ne_zero_hyp_376)) h_le_hyp_3960
    · rw [hm, ← map_mul, ← map_mul]
      apply tr
      rw [map_mul, map_mul, map_pow, pow_two, mul_assoc]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero h_ne_zero_hyp_376 h_ne_zero_hyp_376)) h_le_hyp_3960
  have polynomial_rings_eq_lem_3516 : v (h * a ^ 2) < T := by
    apply tr
    rw [map_mul]
    exact mul_lt_of_lt_one_left h_card_lt_hyp_24 h_step_hyp_18508
  have polynomial_rings_exists_lem_690 : v (-(Q g / g ^ 2 * D h ^ 2)) < T := by
    rw [Valuation.map_neg, map_mul, map_div₀, map_pow, map_pow, h_step_hyp_36298]
    have hq : v (Q g) / v g ^ 2 ≤ 1 := by
      have hg2 : 0 < v g ^ 2 := pow_pos (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr hg0)) 2
      rw [div_le_one₀ hg2]
      exact h_diff_hyp_104.bound g
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : v (a * τ ^ 2) ^ 2 < T := by
      rw [hT, map_mul, map_mul, map_pow, map_pow, mul_pow, ← pow_mul]
      have hpos : 0 < v a ^ 2 * v τ ^ 2 :=
        zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero 2 h_ne_zero_hyp_166) (pow_ne_zero 2 h_ne_zero_hyp_692))
      have polynomial_rings_eq_lem_2624 : v τ ^ 2 < 1 := pow_lt_one₀ zero_le h_val_ne_zero_hyp_4 two_ne_zero
      calc v a ^ 2 * v τ ^ (2 * 2) = v τ ^ 2 * (v a ^ 2 * v τ ^ 2) := by
            rw [pow_mul, pow_two (v τ ^ 2)]; ac_rfl
        _ < v a ^ 2 * v τ ^ 2 := mul_lt_of_lt_one_left hpos polynomial_rings_eq_lem_2624
    calc v (Q g) / v g ^ 2 * v (a * τ ^ 2) ^ 2 ≤ 1 * v (a * τ ^ 2) ^ 2 := by gcongr
      _ = v (a * τ ^ 2) ^ 2 := one_mul _
      _ < T := polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_lt_hyp_1910 : S.polynomial_rings_lt_lem_158 (h ^ 2 * a ^ 2) < S.polynomial_rings_lt_lem_158 (a ^ 2) := by
    rw [map_mul]
    exact mul_lt_of_lt_one_left h_card_lt_hyp_24 (by rw [map_pow]; exact pow_lt_one₀ zero_le h_step_hyp_18508 two_ne_zero)
  have core_arithmetic_le_lem_4402 : v (-(Q h * a ^ 2)) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt ?_ (tr _ h_lt_hyp_1910)
    rw [map_mul, map_mul, map_pow]
    gcongr
    rw [map_pow]
    exact h_diff_hyp_104.bound h
  have val_fld_2500 : v (-(a * h * D h)) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt ?_ (tr _ (by rw [map_mul]; exact mul_lt_of_lt_one_left h_card_lt_hyp_24 h_step_hyp_18508))
    rw [map_mul, map_mul, h_step_hyp_36298, map_mul, map_mul, map_pow, map_pow]
    have polynomial_rings_eq_lem_2624 : v τ ^ 2 ≤ 1 := (pow_lt_one₀ zero_le h_val_ne_zero_hyp_4 two_ne_zero).le
    calc v a * v h * (v a * v τ ^ 2) ≤ v a * v h * (v a * 1) := by gcongr
      _ = v h * v a ^ 2 := by rw [mul_one, pow_two]; ac_rfl
  have hB : v ((1 + h) ^ 2 * complexAnalyticDef_2 D δ Q u + -E + h * a ^ 2 + -(Q g / g ^ 2 * D h ^ 2) +
      -(Q h * a ^ 2) + -(a * h * D h)) < T :=
    v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406) polynomial_rings_eq_lem_3516) polynomial_rings_exists_lem_690) core_arithmetic_le_lem_4402) val_fld_2500
  have hsq : v (h * combinatoricsGraphDef_306 D δ g h) ^ 2 = v (τ * a) ^ 2 := by
    rw [← map_pow, key, Valuation.map_add_eq_of_lt_left _ (by rw [hM]; exact hB), hM, hT,
      ← map_pow]
    congr 1
    ring
  exact abs_eq_lem_362 _ _ hsq

theorem combinatorics_graph_lt_lem_824 (γ : Γ) (h0 : γ ≠ 0) (hl : matrixLinearDef_900 γ = 0) (ho : 0 < IsPolynomialRingsIffPred48 γ) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key : toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0 : ℝ), (0 : ℤ)) := by
    rw [Prod.Lex.lt_iff]
    right
    exact ⟨hl, by show (ofLex (Multiplicative.toAdd x)).2 < (0 : ℤ); omega⟩
  exact key

theorem combinatorics_graph_prop_lem_532 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) {τ : F} (hτ : IsCombinatoricsGraphPropPred10 u S τ) (d : S.Dir)
    (h_step_hyp_3828 : 0 < IsPolynomialRingsIffPred48 (S.w d τ))
    (hI : S.w d ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D (S.δ d) (-u 1 / u 3) ((u 0 + u 1) / u 3)) =
      S.w d (τ * artinGaloisDef_26 D (u 1 / u 3))) :
    S.w d ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) =
      S.w d (τ * artinGaloisDef_26 D (u 1 / u 3)) := by
  have hu := hS.2.1
  have hA : ConvexMeasureNs14 2 (S.w d) (S.δ d) := S.ap d
  have hCF : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).mp inferInstance
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have h_step_hyp_23998 : S.w d (u 2 / u 3) = 1 := (combinatorics_graph_lt_lem_202 hS d 2 3).1
  have h_sum_hyp_58 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    exact this
  have h_log_height_hyp : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp [hu.ne 3]
    linear_combination h_sum_hyp_58
  rw [neg_div] at hI
  set v := S.w d with core_arithmetic_eq_lem_15176
  set δ := S.δ d with hδ
  set g := u 1 / u 3 with hg
  set h := (u 0 + u 1) / u 3 with hh
  have hg0 : g ≠ 0 := div_ne_zero (hu.ne 1) (hu.ne 3)
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) (hu.ne 3)
  have prop_fld_1244 : δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have hsum : v (δ g + δ (-g)) ≤ v 2 * v g := by
    have := hA.add g (-g)
    rw [add_neg_cancel, prop_fld_1244, Valuation.map_neg, max_self, Nat.cast_ofNat] at this
    calc v (δ g + δ (-g)) = v (0 - δ g - δ (-g)) := by
          rw [← Valuation.map_neg]; congr 1; ring
      _ ≤ _ := this
  have coreArithmeticDef_2274 : h * combinatoricsGraphDef_306 D δ g h - h * combinatoricsGraphDef_306 D δ (-g) h = (δ g + δ (-g)) * D h / (2 * g) := by
    simp only [combinatoricsGraphDef_306, symbol, map_neg]
    field_simp
    ring
  have h_eq_hyp_6942 : v (D h) = v (artinGaloisDef_26 D (u 2 / u 3)) := by
    rw [h_log_height_hyp, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, Valuation.map_neg, artinGaloisDef_26,
      map_div₀ v, h_step_hyp_23998, div_one]
  have hdiff : v (h * combinatoricsGraphDef_306 D δ g h - h * combinatoricsGraphDef_306 D δ (-g) h) ≤ v (artinGaloisDef_26 D (u 2 / u 3)) := by
    rw [coreArithmeticDef_2274, ← h_eq_hyp_6942, map_div₀, map_mul, map_mul]
    have coeff_ne_zero_of_val_lem : v 2 * v g ≠ 0 := mul_ne_zero ((_root_.map_ne_zero _).mpr h2)
      ((_root_.map_ne_zero _).mpr hg0)
    rw [div_le_iff₀ (zero_lt_iff.mpr coeff_ne_zero_of_val_lem), mul_comm (v (D h))]
    exact mul_le_mul_of_nonneg_right hsum zero_le
  have h_le_hyp_8702 : τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have hlt := combinatorics_graph_lt_lem_32 S d hτ.2.1 (pow_ne_zero 2 h_le_hyp_8702) (by
    rw [S.size, map_pow, hτ.2.2.1, one_pow]
    simp [matrixLinearDef_900]
    rfl)
  have hc : v (artinGaloisDef_26 D (u 2 / u 3)) = v (artinGaloisDef_26 D g * τ ^ 2) := by
    apply Valuation.map_eq_of_sub_lt
    calc v (artinGaloisDef_26 D (u 2 / u 3) - artinGaloisDef_26 D g * τ ^ 2) = v (artinGaloisDef_26 D (u 2 / u 3) - τ ^ 2 * artinGaloisDef_26 D g) := by
          rw [mul_comm (artinGaloisDef_26 D g)]
      _ < _ := hlt
  have h_val_ne_zero_hyp_4 : v τ < 1 := combinatorics_graph_lt_lem_824 _ ((_root_.map_ne_zero _).mpr h_le_hyp_8702)
    (by rw [core_arithmetic_eq_lem_15176, S.size, hτ.2.2.1]; simp [matrixLinearDef_900]; rfl) h_step_hyp_3828
  have ha0 : v (artinGaloisDef_26 D g) ≠ 0 := (_root_.map_ne_zero _).mpr hτ.1
  have h_ne_zero_hyp_576 : v τ ≠ 0 := (_root_.map_ne_zero _).mpr h_le_hyp_8702
  have h_step_hyp_47216 : v (artinGaloisDef_26 D g * τ ^ 2) < v (τ * artinGaloisDef_26 D g) := by
    rw [map_mul, map_mul, map_pow, pow_two]
    calc v (artinGaloisDef_26 D g) * (v τ * v τ) = v τ * (v τ * v (artinGaloisDef_26 D g)) := by
          rw [mul_comm, mul_assoc]
      _ < 1 * (v τ * v (artinGaloisDef_26 D g)) :=
          mul_lt_mul_of_pos_right h_val_ne_zero_hyp_4 (zero_lt_iff.mpr (mul_ne_zero h_ne_zero_hyp_576 ha0))
      _ = v τ * v (artinGaloisDef_26 D g) := one_mul _
  rw [← hI]
  apply Valuation.map_eq_of_sub_lt
  rw [hI]
  exact lt_of_le_of_lt (hdiff.trans hc.le) h_step_hyp_47216


theorem combinatorics_graph_exists_lem_490 (x : Γ) (hx : x ≠ 0) :
    ∃ (r : ℝ) (n : ℤ),
      x = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  exact ⟨(ofLex (Multiplicative.toAdd y)).1, (ofLex (Multiplicative.toAdd y)).2, rfl⟩

theorem combinatorics_graph_eq_lem_3488 (r : ℝ) (n : ℤ) :
    matrixLinearDef_900 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [matrixLinearDef_900]

theorem combinatorics_graph_eq_lem_5146 (r : ℝ) (n : ℤ) :
    IsPolynomialRingsIffPred48 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [IsPolynomialRingsIffPred48]

theorem combinatorics_graph_eq_lem_2300 (a b : ℝ) (m k : ℤ) :
    ((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
        ((Multiplicative.ofAdd (toLex (b, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex (a + b, m + k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rfl

theorem combinatorics_graph_eq_lem_452 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y := by
  obtain ⟨a, m, rfl⟩ := combinatorics_graph_exists_lem_490 x hx
  obtain ⟨b, k, rfl⟩ := combinatorics_graph_exists_lem_490 y hy
  rw [combinatorics_graph_eq_lem_2300]
  constructor
  · simp only [combinatorics_graph_eq_lem_3488]
  · simp only [combinatorics_graph_eq_lem_5146]
    ring

theorem combinatorics_graph_eq_lem_2402 (x : Γ) (hx : x ≠ 0) (n : ℕ) :
    matrixLinearDef_900 (x ^ n) = n * matrixLinearDef_900 x ∧ IsPolynomialRingsIffPred48 (x ^ n) = n * IsPolynomialRingsIffPred48 x := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
        Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [pow_zero, h1, combinatorics_graph_eq_lem_3488, combinatorics_graph_eq_lem_5146]
    simp
  | succ n ih =>
    rw [pow_succ, (combinatorics_graph_eq_lem_452 _ _ (pow_ne_zero _ hx) hx).1,
      (combinatorics_graph_eq_lem_452 _ _ (pow_ne_zero _ hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem combinatorics_graph_ne_zero_lem_292 (x y : Γ) (hx : x ≠ 0) (h : x ≤ y) (hl : matrixLinearDef_900 x = matrixLinearDef_900 y) :
    y ≠ 0 ∧ IsPolynomialRingsIffPred48 y ≤ IsPolynomialRingsIffPred48 x := by
  have hy : y ≠ 0 := ne_of_gt ((zero_lt_iff.mpr hx).trans_le h)
  refine ⟨hy, ?_⟩
  obtain ⟨a, m, rfl⟩ := combinatorics_graph_exists_lem_490 x hx
  obtain ⟨b, k, rfl⟩ := combinatorics_graph_exists_lem_490 y hy
  simp only [combinatorics_graph_eq_lem_3488] at hl
  simp only [combinatorics_graph_eq_lem_5146]
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | h
  · exact absurd hl (ne_of_lt h)
  · simp only at h
    omega

theorem combinatorics_graph_le_lem_1676 (e t α R : Γ) (he : e ≠ 0) (ht : t ≠ 0) (hα : α ≠ 0)
    (hX : e ^ 6 * (t * α) ^ 56 ≤ R) (hR : matrixLinearDef_900 R = 14 * matrixLinearDef_900 e) (h_le_hyp_4608 : matrixLinearDef_900 e = 7 * matrixLinearDef_900 α)
    (core_arithmetic_prop_lem_1342 : matrixLinearDef_900 t = 0) (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 e = 7 * IsPolynomialRingsIffPred48 α) :
    IsPolynomialRingsIffPred48 R ≤ 14 * IsPolynomialRingsIffPred48 e + 56 * IsPolynomialRingsIffPred48 t := by
  have core_arithmetic_prop_lem_2528 : t * α ≠ 0 := mul_ne_zero ht hα
  have h1 := combinatorics_graph_eq_lem_452 t α ht hα
  have h2 := combinatorics_graph_eq_lem_2402 e he 6
  have h3 := combinatorics_graph_eq_lem_2402 (t * α) core_arithmetic_prop_lem_2528 56
  have h4 := combinatorics_graph_eq_lem_452 (e ^ 6) ((t * α) ^ 56) (pow_ne_zero _ he) (pow_ne_zero _ core_arithmetic_prop_lem_2528)
  have hY : e ^ 6 * (t * α) ^ 56 ≠ 0 := mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ core_arithmetic_prop_lem_2528)
  have hl : matrixLinearDef_900 (e ^ 6 * (t * α) ^ 56) = matrixLinearDef_900 R := by
    rw [h4.1, h2.1, h3.1, h1.1, hR, h_le_hyp_4608, core_arithmetic_prop_lem_1342]
    push_cast
    ring
  have h5 := (combinatorics_graph_ne_zero_lem_292 _ _ hY hX hl).2
  rw [h4.2, h2.2, h3.2, h1.2] at h5
  push_cast at h5
  omega

end CombinatoricsGraphNs842

theorem combinatorics_graph_le_lem_942 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) {τ : F} (hτ : IsCombinatoricsGraphPropPred10 u S τ)
    (matrix_eq_zero_lem_168 : combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (d : S.Dir)
    (hd : polynomial_rings_eq_lem_2 D (S.w d) (coreArithmeticDef_2112 0 u) < tensor_liouville_eq_lem D (S.w d) u) :
    MatrixLinearNs108 u S d ≤ 14 * IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D (S.w d) u) + 56 * polynomialRingsDef_1122 S τ d := by
  open CombinatoricsGraphNs842 in
  obtain ⟨val_fld_5594, h_eq_hyp_7304⟩ := combinatorics_graph_ne_zero_lem_150 hS hτ
  have h_ne_zero_hyp_1368 := combinatorics_graph_lt_lem_512 hS
  rw [max_eq_left matrix_eq_zero_lem_168, val_fld_5594, ← pow_mul] at h_ne_zero_hyp_1368
  obtain ⟨hj0, h_lt_hyp_170⟩ := CombinatoricsGraphNs842.combinatorics_graph_le_lem_3186 hS hτ matrix_eq_zero_lem_168
  have hH := CombinatoricsGraphNs842.combinatorics_graph_lt_lem_534 hS hτ h_ne_zero_hyp_1368 hj0 d
  have h_diff_hyp_104 := combinatorics_graph_eq_lem_378 hS hτ d
  have h_step_hyp_3828 := CombinatoricsGraphNs842.combinatorics_graph_lt_lem_118 hS hτ d hd h_diff_hyp_104
  have hI := CombinatoricsGraphNs842.combinatorics_graph_prop_lem_1368 hS hτ d h_step_hyp_3828 hH (h_lt_hyp_170 d)
  have hJ2 := CombinatoricsGraphNs842.combinatorics_graph_prop_lem_532 hS hτ d h_step_hyp_3828 hI
  have hE := CombinatoricsGraphNs842.combinatorics_graph_le_lem_2346 hS d hd
  rw [hJ2, map_mul] at hE
  have hD := CombinatoricsGraphNs842.combinatorics_graph_eq_lem_3420 hS matrix_eq_zero_lem_168 d
  obtain ⟨coeff_ne_zero_of_val_lem, hlg⟩ := h_eq_hyp_7304 d
  have h_le_hyp_8702 : τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have matrix_linear_exists_lem_1318 : S.w d τ ≠ 0 := (_root_.map_ne_zero _).mpr h_le_hyp_8702
  have hα : S.w d (artinGaloisDef_26 D (u 1 / u 3)) ≠ 0 := (_root_.map_ne_zero _).mpr hτ.1
  have core_arithmetic_prop_lem_1342 : matrixLinearDef_900 (S.w d τ) = 0 := by
    rw [S.size, hτ.2.2.1]
    simp [matrixLinearDef_900]
    rfl
  have matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D (S.w d) u) = 7 * IsPolynomialRingsIffPred48 (S.w d (artinGaloisDef_26 D (u 1 / u 3))) := by
    rw [h_diff_hyp_104, min_eq_left h_step_hyp_3828.le]
    ring
  have hk := CombinatoricsGraphNs842.combinatorics_graph_le_lem_1676 _ _ _ _ coeff_ne_zero_of_val_lem matrix_linear_exists_lem_1318 hα hE hD hlg core_arithmetic_prop_lem_1342 matrix_linear_eq_lem_1488
  have h_step_hyp_49120 : IsPolynomialRingsIffPred48 (S.w d τ) ≤ polynomialRingsDef_1122 S τ d := le_max_of_le_left (le_max_right _ _)
  show IsPolynomialRingsIffPred48 (PolynomialRingsNs1248 D (S.w d) (S.δ d) u) ≤ _
  omega

theorem combinatorics_graph_iff_lem_282 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ matrixLinearDef_900 x < matrixLinearDef_900 y ∨ (matrixLinearDef_900 x = matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 y ≤ IsPolynomialRingsIffPred48 x) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, dif_neg hx, dif_neg hy, WithZero.unzero_coe, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff, neg_le_neg_iff]

theorem abs_ne_zero_lem_200 {x y : Γ} (hy : y ≠ 0) (h : matrixLinearDef_900 x < matrixLinearDef_900 y) : x < y := by
  by_cases hx : x = 0
  · subst hx; exact zero_lt_iff.mpr hy
  refine not_le.mp fun hle => ?_
  rcases (combinatorics_graph_iff_lem_282 hy hx).mp hle with h' | ⟨h', _⟩ <;> linarith

theorem combinatorics_graph_le_lem_2798 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hle : x ≤ y) (h : matrixLinearDef_900 x = matrixLinearDef_900 y) :
    IsPolynomialRingsIffPred48 y ≤ IsPolynomialRingsIffPred48 x := by
  rcases (combinatorics_graph_iff_lem_282 hx hy).mp hle with h' | ⟨_, h'⟩
  · linarith
  · exact h'

theorem combinatorics_graph_eq_lem_5204 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  have hxy : ((a : Γ) * (b : Γ)) ≠ 0 := mul_ne_zero hx hy
  rw [← WithZero.coe_mul] at hxy ⊢
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, dif_neg hx, dif_neg hy, dif_neg hxy, WithZero.unzero_coe, toAdd_mul]
  constructor
  · rfl
  · show -((ofLex (Multiplicative.toAdd a)).2 + (ofLex (Multiplicative.toAdd b)).2) = _
    ring

theorem combinatorics_graph_ne_zero_lem_318 : matrixLinearDef_900 (1 : Γ) = 0 ∧ IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  have h : (1 : Γ) ≠ 0 := one_ne_zero
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, dif_neg h]
  constructor <;> rfl

theorem combinatorics_graph_eq_lem_2828 {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    matrixLinearDef_900 (x ^ n) = n * matrixLinearDef_900 x ∧ IsPolynomialRingsIffPred48 (x ^ n) = n * IsPolynomialRingsIffPred48 x := by
  induction n with
  | zero => simpa using combinatorics_graph_ne_zero_lem_318
  | succ n ih =>
    rw [pow_succ, (combinatorics_graph_eq_lem_5204 (pow_ne_zero n hx) hx).1,
      (combinatorics_graph_eq_lem_5204 (pow_ne_zero n hx) hx).2, ih.1, ih.2]
    push_cast; constructor <;> ring

theorem combinatorics_graph_eq_lem_1894 {x : Γ} (hx : x ≠ 0) : matrixLinearDef_900 x⁻¹ = -matrixLinearDef_900 x ∧ IsPolynomialRingsIffPred48 x⁻¹ = -IsPolynomialRingsIffPred48 x := by
  have h := combinatorics_graph_eq_lem_5204 hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, combinatorics_graph_ne_zero_lem_318.1, combinatorics_graph_ne_zero_lem_318.2] at h
  constructor <;> linarith [h.1, h.2]

theorem combinatorics_graph_lt_lem_322 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g h : F} (hgh : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at hgh
  have core_arithmetic_exists_lem_828 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · subst hg; simpa [zero_lt_iff] using core_arithmetic_exists_lem_828
  apply abs_ne_zero_lem_200 core_arithmetic_exists_lem_828
  rw [S.size, S.size]
  have hg0 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.polynomial_rings_lt_lem_158 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_contra hc
  rw [not_lt] at hc
  refine absurd hgh (not_lt.mpr ((combinatorics_graph_iff_lem_282 h0 hg0).mpr ?_))
  rcases hc.lt_or_eq with hc | hc
  · exact Or.inl hc
  · exact Or.inr ⟨hc, by rw [S.prop_fld_810, S.prop_fld_810]⟩

theorem combinatorics_graph_eq_lem_6260 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g h : F} (hgh : S.polynomial_rings_lt_lem_158 (g - h) < S.polynomial_rings_lt_lem_158 h) : S.w d g = S.w d h := by
  have := combinatorics_graph_lt_lem_322 S d hgh
  have e : g = h + (g - h) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ this]

theorem combinatorics_graph_lt_lem_116 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) :
    (∀ i, S.polynomial_rings_lt_lem_158 (u i) = norm_le_lem S.polynomial_rings_lt_lem_158 u) ∧ (∀ d i, S.w d (u i) = norm_le_lem (S.w d) u) ∧
      ∀ d i j, S.w d (u i + u j) < S.w d (u j) := by
  have hO : IsCombinatoricsGraphLtPred26 S.polynomial_rings_lt_lem_158 u := hS.2.2.2.2.2.2.2
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => S.polynomial_rings_lt_lem_158 (u i))
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 u = S.polynomial_rings_lt_lem_158 (u k) := hk
  have h0 : ∀ i, S.polynomial_rings_lt_lem_158 (u i) = S.polynomial_rings_lt_lem_158 (u k) := by
    intro i
    have h1 : S.polynomial_rings_lt_lem_158 (u i + u k) < S.polynomial_rings_lt_lem_158 (u k) := by rw [← hnA]; exact hO i k
    have e : u i = (u i + u k) - u k := by ring
    rw [e, Valuation.map_sub_eq_of_lt_right _ h1]
  have hd : ∀ d i, S.w d (u i) = S.w d (u k) := by
    intro d i
    have h1 : S.polynomial_rings_lt_lem_158 (u i - -u k) < S.polynomial_rings_lt_lem_158 (-u k) := by
      rw [sub_neg_eq_add, Valuation.map_neg, ← hnA]; exact hO i k
    rw [combinatorics_graph_eq_lem_6260 S d h1, Valuation.map_neg]
  have hnd : ∀ d, norm_le_lem (S.w d) u = S.w d (u k) := by
    intro d
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hd d i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ k)
  refine ⟨fun i => (h0 i).trans hnA.symm, fun d i => (hd d i).trans (hnd d).symm, ?_⟩
  intro d i j
  apply combinatorics_graph_lt_lem_322 S d
  rw [h0 j, ← hnA]
  exact hO i j

theorem combinatorics_graph_eq_lem_814 {ι : Type} [Fintype ι] (f : ι → Γ) (σ : Equiv.Perm ι) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))
    (Finset.sup_le fun i _ => ?_)
  have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
  simpa using this

theorem combinatorics_graph_prop_lem_1020 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : CoreArithmeticOneNs D u) : CoreArithmeticOneNs D (coreArithmeticDef_2112 1 u) := by
  have e : ∀ i, coreArithmeticDef_2112 1 u i = u (Equiv.swap 1 2 i) := fun i => rfl
  refine ⟨?_, fun i => by rw [e]; exact hu.ne _, fun i j hij => by
    rw [e, e]; exact hu.off _ _ ((Equiv.swap 1 2).injective.ne hij), ?_⟩
  · rw [show (∑ i, coreArithmeticDef_2112 1 u i) = ∑ i, u (Equiv.swap 1 2 i) from rfl,
      Equiv.sum_comp (Equiv.swap 1 2) u]
    exact hu.eq
  · obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    refine ⟨Equiv.swap 1 2 i, Equiv.swap 1 2 j, ?_⟩
    rw [e, e, Equiv.swap_apply_self, Equiv.swap_apply_self]
    exact h

theorem combinatorics_graph_eq_lem_6270 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) :
    norm_le_lem w (coreArithmeticDef_2112 1 u) = norm_le_lem w u ∧ tensor_liouville_eq_lem D w (coreArithmeticDef_2112 1 u) = tensor_liouville_eq_lem D w u := by
  have hA : norm_le_lem w (coreArithmeticDef_2112 1 u) = norm_le_lem w u :=
    combinatorics_graph_eq_lem_814 (fun i => w (u i)) (Equiv.swap 1 2)
  refine ⟨hA, ?_⟩
  show Finset.univ.sup (fun c : Fin 4 × Fin 4 => pp D w (coreArithmeticDef_2112 1 u) c.1 c.2) =
    Finset.univ.sup (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  rw [← combinatorics_graph_eq_lem_814 (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
    (Equiv.prodCongr (Equiv.swap 1 2) (Equiv.swap 1 2))]
  congr 1
  funext c
  show pp D w (coreArithmeticDef_2112 1 u) c.1 c.2 = pp D w u (Equiv.swap 1 2 c.1) (Equiv.swap 1 2 c.2)
  unfold pp
  rw [hA]
  rfl


theorem combinatorics_graph_eq_lem_5974 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    artinGaloisDef_26 D (g / h) = artinGaloisDef_26 D g - artinGaloisDef_26 D h := by
  have e : D g = g / h * D h + h * D (g / h) := by
    have := D.leibniz (g / h) h
    rw [div_mul_cancel₀ g hh] at this
    simpa [smul_eq_mul] using this
  have e' : D (g / h) = (D g - g / h * D h) / h := by
    rw [eq_div_iff hh]
    linear_combination (-1 : F) * e
  simp only [artinGaloisDef_26]
  rw [e']
  field_simp

theorem combinatorics_graph_le_lem_1156 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hu : CoreArithmeticOneNs D u) (hU : ∀ i, w (u i) = norm_le_lem w u) :
    tensor_liouville_eq_lem D w u = max (w (artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3))) ^ 7 ∧
      w (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 ≤ polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 1 u) := by
  have coeff_ne_zero_of_val_lem := hu.ne
  have core_arithmetic_le_lem_1142 : norm_le_lem w u ≠ 0 := by rw [← hU 0]; exact (Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem 0)
  have hpp : ∀ i j, pp D w u i j = w (artinGaloisDef_26 D (u i / u j)) ^ 7 := by
    intro i j
    simp only [pp, Valuation.map_mul, Valuation.map_pow, hU]
    rw [div_eq_iff (pow_ne_zero 2 core_arithmetic_le_lem_1142), sq]
    ac_rfl
  have hx : ∀ i j, artinGaloisDef_26 D (u i / u j) = artinGaloisDef_26 D (u i / u 3) - artinGaloisDef_26 D (u j / u 3) := by
    intro i j
    rw [combinatorics_graph_eq_lem_5974 D (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j), combinatorics_graph_eq_lem_5974 D (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem 3),
      combinatorics_graph_eq_lem_5974 D (coeff_ne_zero_of_val_lem j) (coeff_ne_zero_of_val_lem 3)]
    ring
  have hx3 : artinGaloisDef_26 D (u 3 / u 3) = 0 := by simp [artinGaloisDef_26, div_self (coeff_ne_zero_of_val_lem 3)]
  have hq : ∀ k, w (u k / u 3) = 1 := by
    intro k
    rw [Valuation.map_div, hU, hU, div_self core_arithmetic_le_lem_1142]
  have h_step_hyp_29842 : ∀ k, u k / u 3 * artinGaloisDef_26 D (u k / u 3) = D (u k / u 3) := by
    intro k
    have : u k / u 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem k) (coeff_ne_zero_of_val_lem 3)
    simp only [artinGaloisDef_26]
    exact mul_div_cancel₀ _ this
  have hsum : u 0 / u 3 = -(u 1 / u 3) - u 2 / u 3 - 1 := by
    have h4 := hu.eq
    rw [Fin.sum_univ_four] at h4
    field_simp [coeff_ne_zero_of_val_lem 3]
    linear_combination h4
  have hD0 : u 0 / u 3 * artinGaloisDef_26 D (u 0 / u 3) =
      -(u 1 / u 3 * artinGaloisDef_26 D (u 1 / u 3)) - u 2 / u 3 * artinGaloisDef_26 D (u 2 / u 3) := by
    rw [h_step_hyp_29842, h_step_hyp_29842, h_step_hyp_29842, hsum]
    simp [Derivation.map_one_eq_zero]
  set M := max (w (artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3))) with hM
  have prop_fld_1538 : w (artinGaloisDef_26 D (u 0 / u 3)) ≤ M := by
    have : w (artinGaloisDef_26 D (u 0 / u 3)) = w (u 0 / u 3 * artinGaloisDef_26 D (u 0 / u 3)) := by
      rw [Valuation.map_mul, hq, one_mul]
    rw [this, hD0]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · rw [Valuation.map_neg, Valuation.map_mul, hq, one_mul]; exact le_max_left _ _
    · rw [Valuation.map_mul, hq, one_mul]; exact le_max_right _ _
  have hMk : ∀ k, w (artinGaloisDef_26 D (u k / u 3)) ≤ M := by
    intro k
    fin_cases k
    · exact prop_fld_1538
    · exact le_max_left _ _
    · exact le_max_right _ _
    · simp only [Fin.reduceFinMk, Fin.isValue]
      rw [hx3, Valuation.map_zero]; exact zero_le
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · refine Finset.sup_le fun c _ => ?_
    rw [hpp, hx]
    exact pow_le_pow_left₀ zero_le
      (le_trans (Valuation.map_sub _ _ _) (max_le (hMk _) (hMk _))) 7
  · have h13 := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
    have h23 := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((2, 3) : Fin 4 × Fin 4))
    rw [hpp] at h13 h23
    rcases le_total (w (artinGaloisDef_26 D (u 1 / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3))) with h | h
    · rw [hM, max_eq_right h]; exact h23
    · rw [hM, max_eq_left h]; exact h13
  · have h_eq_hyp_8556 : norm_le_lem w (coreArithmeticDef_2112 1 u) = norm_le_lem w u := (combinatorics_graph_eq_lem_6270 D u w).1
    have e2 : coreArithmeticDef_2112 1 u 2 = u 1 := by
      show u (Equiv.swap 1 (Fin.succ 1) 2) = u 1
      congr 1
    have matrix_linear_eq_lem_9940 : coreArithmeticDef_2112 1 u 3 = u 3 := by
      show u (Equiv.swap 1 (Fin.succ 1) 3) = u 3
      congr 1
    have h_step_hyp_45388 : pp D w (coreArithmeticDef_2112 1 u) 2 3 = pp D w u 1 3 := by
      simp only [pp, e2, matrix_linear_eq_lem_9940, h_eq_hyp_8556]
    rw [← hpp, ← h_step_hyp_45388]
    exact le_max_right _ _

theorem combinatorics_graph_le_lem_1410 {F : Type} [Field F] (K : Type) [Field K] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : w (combinatoricsGraphDef_306 D δ (-g) h - combinatoricsGraphDef_306 D δ g h) ≤ w (artinGaloisDef_26 D h) := by
  have prop_fld_1244 : δ 0 = 0 := by
    have := hA.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff] at this
    linear_combination -this
  have he : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have := hA.add g (-g)
    simp only [add_neg_cancel, prop_fld_1244, Valuation.map_neg, max_self, Nat.cast_ofNat] at this
    have e : δ (-g) + δ g = -(0 - δ g - δ (-g)) := by ring
    rw [e, Valuation.map_neg]
    exact this
  have core_arithmetic_exists_lem_718 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have h_step_hyp_20044 : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hg' : -g ≠ 0 := neg_ne_zero.mpr hg
  have key : combinatoricsGraphDef_306 D δ (-g) h - combinatoricsGraphDef_306 D δ g h = -((δ (-g) + δ g) * D h) / (2 * g * h) := by
    simp only [combinatoricsGraphDef_306, symbol, map_neg]
    field_simp
    ring
  rw [key, Valuation.map_div, Valuation.map_neg, Valuation.map_mul, Valuation.map_mul,
    Valuation.map_mul, artinGaloisDef_26, Valuation.map_div, div_eq_mul_inv, div_eq_mul_inv]
  calc w (δ (-g) + δ g) * w (D h) * (w 2 * w g * w h)⁻¹
      ≤ (w 2 * w g) * w (D h) * (w 2 * w g * w h)⁻¹ := by
        exact mul_le_mul_left (mul_le_mul_left he _) _
    _ = w (D h) * (w h)⁻¹ := by
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_mul_left _ _ (mul_ne_zero core_arithmetic_exists_lem_718 h_step_hyp_20044)]

theorem combinatorics_graph_le_lem_1322 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D (S.δ d) g h - combinatoricsGraphDef_306 D S.δ0 g h) ≤ max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D g)) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hb : ∀ x : F, x ≠ 0 → S.polynomial_rings_lt_lem_158 ((S.δ d x - S.δ0 x - φ * D x) / (2 * x)) ≤ 1 := by
    intro x hx
    have := hφ x
    simp only [Nat.cast_ofNat] at this
    have hx' : S.polynomial_rings_lt_lem_158 x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
    rw [Valuation.map_div, Valuation.map_mul, div_eq_mul_inv]
    calc S.polynomial_rings_lt_lem_158 (S.δ d x - S.δ0 x - φ * D x) * (S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 x)⁻¹
        ≤ (S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 x) * (S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 x)⁻¹ := mul_le_mul_left this _
      _ = 1 := mul_inv_cancel₀ (mul_ne_zero core_arithmetic_exists_lem_718 hx')
  have key : combinatoricsGraphDef_306 D (S.δ d) g h - combinatoricsGraphDef_306 D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / (2 * g) * artinGaloisDef_26 D h -
        (S.δ d h - S.δ0 h - φ * D h) / (2 * h) * artinGaloisDef_26 D g := by
    simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hb g hg)).trans (le_max_right _ _)
  · rw [Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hb h hh)).trans (le_max_left _ _)


theorem combinatorics_graph_eq_lem_4658 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) (matrix_eq_zero_lem_168 : combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) :
    PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 14 := by
  have IsConvexMeasureExistsPred82 : ¬ IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u := hS.2.2.2.2.2.2.1
  rw [Arithmetic2.LevelSeven.PolynomialRingsNs1248, dif_neg IsConvexMeasureExistsPred82]
  have hm : max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (Finset.univ.sup fun k => det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ Equiv.swap 0 k)) =
      tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u := max_eq_left matrix_eq_zero_lem_168
  rw [hm]

theorem combinatorics_graph_eq_zero_lem_360 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) {τ : F} (hτ : IsCombinatoricsGraphPropPred10 u S τ) (d : S.Dir) :
    S.w d (artinGaloisDef_26 D (u 2 / u 3)) = S.w d τ ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3)) ∧ matrixLinearDef_900 (S.w d τ) = 0 ∧
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3)) = S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
  obtain ⟨_, hlt, h1, _⟩ := hτ
  have e0 : S.polynomial_rings_lt_lem_158 (τ ^ 2 * artinGaloisDef_26 D (u 1 / u 3)) = S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow, h1, one_pow, one_mul]
  rw [← e0] at hlt
  have e : τ ^ 2 * artinGaloisDef_26 D (u 1 / u 3) + (artinGaloisDef_26 D (u 2 / u 3) - τ ^ 2 * artinGaloisDef_26 D (u 1 / u 3)) =
      artinGaloisDef_26 D (u 2 / u 3) := by ring
  have hc0 := Valuation.map_add_eq_of_lt_left S.polynomial_rings_lt_lem_158 hlt
  rw [e] at hc0
  refine ⟨?_, ?_, hc0.trans e0⟩
  · rw [combinatorics_graph_eq_lem_6260 S d hlt, Valuation.map_mul, Valuation.map_pow]
  · rw [S.size, h1]
    exact combinatorics_graph_ne_zero_lem_318.1

theorem combinatorics_graph_le_lem_1184 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) {τ : F} (hτ : IsCombinatoricsGraphPropPred10 u S τ)
    (matrix_eq_zero_lem_168 : combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) :
    S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
  have hu : CoreArithmeticOneNs D u := hS.2.1
  have hU := (combinatorics_graph_lt_lem_116 hS).1
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have h' : algebraMap K F 2 = algebraMap K F 0 := by rw [map_ofNat, map_zero]; exact h
    exact two_ne_zero ((algebraMap K F).injective h')
  have coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0 := hu.ne
  have hg : u 1 / u 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have hh : u 2 / u 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)
  have hc : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3)) = S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    have h1 : S.polynomial_rings_lt_lem_158 (τ ^ 2 * artinGaloisDef_26 D (u 1 / u 3)) = S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
      rw [Valuation.map_mul, Valuation.map_pow, hτ.2.2.1, one_pow, one_mul]
    have h3 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3) - τ ^ 2 * artinGaloisDef_26 D (u 1 / u 3)) <
        S.polynomial_rings_lt_lem_158 (τ ^ 2 * artinGaloisDef_26 D (u 1 / u 3)) := by
      rw [h1]; exact hτ.2.1
    have h4 := Valuation.map_add_eq_of_lt_left S.polynomial_rings_lt_lem_158 h3
    have e : τ ^ 2 * artinGaloisDef_26 D (u 1 / u 3) + (artinGaloisDef_26 D (u 2 / u 3) - τ ^ 2 * artinGaloisDef_26 D (u 1 / u 3)) =
        artinGaloisDef_26 D (u 2 / u 3) := by ring
    rw [e] at h4
    rw [h4, h1]
  have hep : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u = S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 := by
    rw [(combinatorics_graph_le_lem_1156 D u S.polynomial_rings_lt_lem_158 hu hU).1, hc, max_self]
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := by
    rw [← hU 0]; exact (Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem 0)
  have hk : det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ Equiv.swap 0 0) ≤ combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u :=
    Finset.le_sup (f := fun k : Fin 4 => det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
  rw [Equiv.swap_self, Equiv.coe_refl, Function.comp_id] at hk
  have hjk : det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 u = S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
    unfold det_deriv_eq_lem_6
    rw [Valuation.map_mul, Valuation.map_pow, map_prod]
    simp only [hU, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_comm, mul_div_assoc, div_self (pow_ne_zero 4 hnA), mul_one]
  have h_step_hyp_38906 : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    have h7 : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 := by
      rw [← hjk, ← hep]; exact hk.trans matrix_eq_zero_lem_168
    by_contra hlt
    exact absurd h7 (not_le.mpr (pow_lt_pow_left₀ (not_le.mp hlt) zero_le' (by norm_num)))
  have hanti : ∀ g h : F, combinatoricsGraphDef_306 D S.δ0 g h = -combinatoricsGraphDef_306 D S.δ0 h g := by
    intro g h; unfold combinatoricsGraphDef_306 symbol; ring
  have hom_neg : ∀ g : F, artinGaloisDef_26 D (-g) = artinGaloisDef_26 D g := by
    intro g; unfold artinGaloisDef_26; rw [map_neg, neg_div_neg_eq]
  rw [neg_div, neg_div]
  set g := u 1 / u 3 with h_step_hyp_50890
  set h := u 2 / u 3 with h_step_hyp_46598
  have d1 := combinatorics_graph_le_lem_1410 K D S.polynomial_rings_lt_lem_158 S.δ0 S.matrix_linear_eq_lem_1908 h2 hg (neg_ne_zero.mpr hh)
  have d2 := combinatorics_graph_le_lem_1410 K D S.polynomial_rings_lt_lem_158 S.δ0 S.matrix_linear_eq_lem_1908 h2 hh hg
  rw [hom_neg] at d1
  have matrix_linear_eq_lem_9940 : combinatoricsGraphDef_306 D S.δ0 (-g) (-h) = combinatoricsGraphDef_306 D S.δ0 g h + (combinatoricsGraphDef_306 D S.δ0 (-g) (-h) - combinatoricsGraphDef_306 D S.δ0 g (-h)) -
      (combinatoricsGraphDef_306 D S.δ0 (-h) g - combinatoricsGraphDef_306 D S.δ0 h g) := by
    rw [hanti g (-h), hanti g h]; ring
  rw [matrix_linear_eq_lem_9940, sub_eq_add_neg]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ h_step_hyp_38906 ?_) ?_
  · exact d1.trans hc.le
  · rw [Valuation.map_neg]; exact d2

theorem combinatorics_graph_lt_lem_162 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) {τ : F} (hτ : IsCombinatoricsGraphPropPred10 u S τ)
    (matrix_eq_zero_lem_168 : combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (d : S.Dir) :
    S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D (S.δ d) (q d) u) < S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 := by
  have hA := combinatorics_graph_lt_lem_512 hS
  have hU := (combinatorics_graph_lt_lem_116 hS).1
  have hj := combinatorics_graph_le_lem_1184 hS hτ matrix_eq_zero_lem_168
  have hc := (combinatorics_graph_eq_zero_lem_360 hS hτ d).2.2
  obtain ⟨hL, hu, hB, hF0, hF, -, -, -⟩ := id hS
  obtain ⟨⟨-, -, -, h_step_hyp_37638⟩, -⟩ := hL
  have hep := (combinatorics_graph_le_lem_1156 D u S.polynomial_rings_lt_lem_158 hu hU).1
  rw [hc, max_self] at hep
  have ha0 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have h0 : S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D S.δ0 q0 u) < S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 := by
    rw [max_eq_left matrix_eq_zero_lem_168, hep] at hA
    by_contra hc'
    push_neg at hc'
    have h7 := pow_le_pow_left₀ zero_le' hc' 7
    rw [pow_right_comm] at h7
    exact absurd (lt_of_le_of_lt h7 hA) (lt_irrefl _)
  have hom : ∀ x : F, artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := fun x => by
    simp only [artinGaloisDef_26, map_neg, neg_div_neg_eq]
  have e1 : artinGaloisDef_26 D (-u 1 / u 3) = artinGaloisDef_26 D (u 1 / u 3) := by rw [neg_div, hom]
  have e2 : artinGaloisDef_26 D (-u 2 / u 3) = artinGaloisDef_26 D (u 2 / u 3) := by rw [neg_div, hom]
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3)
  have h_step_hyp_3952 : S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D (S.δ d) (q d) u - complexAnalyticDef_2 D S.δ0 q0 u) ≤
      S.polynomial_rings_lt_lem_158 2 * size D S.polynomial_rings_lt_lem_158 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2 :=
    h_step_hyp_37638 K F D u hu S q0 q hB hF0 hF d _ _ hg hh'
  have log_height_finrank_log_le_lem_8 : size D S.polynomial_rings_lt_lem_158 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    simp only [size, e1, e2, hc, max_self]
    exact max_le hj le_rfl
  have hdiff : S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D (S.δ d) (q d) u - complexAnalyticDef_2 D S.δ0 q0 u) < S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 :=
    calc _ ≤ S.polynomial_rings_lt_lem_158 2 * size D S.polynomial_rings_lt_lem_158 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2 := h_step_hyp_3952
      _ ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 :=
        mul_le_mul_right (pow_le_pow_left₀ zero_le' log_height_finrank_log_le_lem_8 2) _
      _ < S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 :=
        mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 ha0)) h2
  have e : complexAnalyticDef_2 D (S.δ d) (q d) u = complexAnalyticDef_2 D S.δ0 q0 u + (complexAnalyticDef_2 D (S.δ d) (q d) u - complexAnalyticDef_2 D S.δ0 q0 u) := by
    ring
  rw [e]
  exact Valuation.map_add_lt _ h0 hdiff

theorem combinatorics_graph_eq_lem_5786 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : matrixLinearDef_900 x = matrixLinearDef_900 y)
    (ho : IsPolynomialRingsIffPred48 x = IsPolynomialRingsIffPred48 y) : x = y :=
  le_antisymm ((combinatorics_graph_iff_lem_282 hx hy).mpr (Or.inr ⟨hl, ho.ge⟩))
    ((combinatorics_graph_iff_lem_282 hy hx).mpr (Or.inr ⟨hl.symm, ho.le⟩))

theorem combinatorics_graph_lt_lem_538 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : matrixLinearDef_900 x = matrixLinearDef_900 y)
    (ho : IsPolynomialRingsIffPred48 y < IsPolynomialRingsIffPred48 x) : x < y :=
  not_le.mp fun h => by
    rcases (combinatorics_graph_iff_lem_282 hy hx).mp h with h | ⟨_, h⟩ <;> linarith

theorem abs_ne_zero_lem_170 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : matrixLinearDef_900 x ≤ matrixLinearDef_900 y := by
  rcases (combinatorics_graph_iff_lem_282 hx hy).mp h with h | ⟨h, _⟩ <;> linarith

theorem combinatorics_graph_lt_lem_240 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) {g h : F} (hg : g ≠ 0) (hgh : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) :
    matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g) < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 h) := by
  have hh : h ≠ 0 := by rintro rfl; simp at hgh
  have hg0 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.polynomial_rings_lt_lem_158 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_contra hc
  rw [not_lt] at hc
  refine absurd hgh (not_lt.mpr ((combinatorics_graph_iff_lem_282 h0 hg0).mpr ?_))
  rcases hc.lt_or_eq with hc | hc
  · exact Or.inl hc
  · exact Or.inr ⟨hc, by rw [S.prop_fld_810, S.prop_fld_810]⟩

theorem combinatorics_graph_eq_lem_4670 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) {τ : F} (hτ : IsCombinatoricsGraphPropPred10 u S τ)
    (matrix_eq_zero_lem_168 : combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (d : S.Dir) (ht : 1 < S.w d τ) :
    S.w d ((u 0 + u 2) / u 3 * combinatoricsGraphDef_306 D (S.δ d) (u 2 / u 3) ((u 0 + u 2) / u 3)) =
      S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d τ := by
  have hu : CoreArithmeticOneNs D u := hS.2.1
  have hO : IsCombinatoricsGraphLtPred26 S.polynomial_rings_lt_lem_158 u := hS.2.2.2.2.2.2.2
  have h_diff_hyp_104 : CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d) := hS.2.2.2.2.1 d
  obtain ⟨h_le_hyp_6554, prop_fld_1338, h_step_hyp_18170⟩ := combinatorics_graph_lt_lem_116 hS
  obtain ⟨hct, hlt, hc0⟩ := combinatorics_graph_eq_zero_lem_360 hS hτ d
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have : (algebraMap K F) 2 ≠ 0 := (_root_.map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have h_lt_hyp_1244 : 0 < S.w d (u 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu3)
  have h_lt_hyp_318 : 0 < S.polynomial_rings_lt_lem_158 (u 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu3)
  have h13 : S.w d (u 1 / u 3) = 1 := by
    rw [Valuation.map_div, prop_fld_1338 d 1, prop_fld_1338 d 3, div_self]
    rw [← prop_fld_1338 d 3]; exact h_lt_hyp_1244.ne'
  obtain ⟨b, hb⟩ : ∃ b, b = (u 0 + u 2) / u 3 := ⟨_, rfl⟩
  rw [← hb]
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by rw [hb]; exact div_ne_zero (hu.off 0 2 (by decide)) hu3
  have h_step_hyp_9888 : b = -(u 1 / u 3) - 1 := by
    rw [hb, show u 0 + u 2 = -u 1 - u 3 by linear_combination hsum, sub_div, neg_div,
      div_self hu3]
  have h1b : 1 + b = -u 1 / u 3 := by rw [h_step_hyp_9888, neg_div]; ring
  have h_step_hyp_52604 : D b = -(u 1 / u 3 * artinGaloisDef_26 D (u 1 / u 3)) := by
    rw [h_step_hyp_9888, map_sub, Derivation.map_neg, Derivation.map_one_eq_zero, sub_zero, artinGaloisDef_26,
      mul_div_cancel₀ _ (div_ne_zero hu1 hu3)]
  have h_step_hyp_22120 : S.w d (D b) = S.w d (artinGaloisDef_26 D (u 1 / u 3)) := by
    rw [h_step_hyp_52604, Valuation.map_neg, Valuation.map_mul, h13, one_mul]
  have h_step_hyp_46718 : S.w d (1 + b) = 1 := by
    rw [h1b, neg_div, Valuation.map_neg, h13]
  have hbv : S.w d b < 1 := by
    rw [hb, Valuation.map_div, div_lt_one₀ h_lt_hyp_1244, prop_fld_1338 d 3, ← prop_fld_1338 d 2]
    exact h_step_hyp_18170 d 0 2
  have h_step_hyp_48384 : matrixLinearDef_900 (S.w d b) < 0 := by
    rw [S.size]
    have h0 : S.polynomial_rings_lt_lem_158 b < S.polynomial_rings_lt_lem_158 1 := by
      rw [Valuation.map_one, hb, Valuation.map_div, div_lt_one₀ h_lt_hyp_318, h_le_hyp_6554 3]
      exact hO 0 2
    have := combinatorics_graph_lt_lem_240 S polynomial_rings_eq_lem_496 h0
    rwa [Valuation.map_one, combinatorics_graph_ne_zero_lem_318.1] at this
  have h_le_hyp_11598 : S.polynomial_rings_lt_lem_158 2 < S.polynomial_rings_lt_lem_158 1 := by
    rw [Valuation.map_one]; simpa using S.small
  have h_step_hyp_43548 : S.w d 2 < 1 := by
    simpa using combinatorics_graph_lt_lem_322 S d h_le_hyp_11598
  have h_step_hyp_5014 : matrixLinearDef_900 (S.w d 2) < 0 := by
    rw [S.size]
    have := combinatorics_graph_lt_lem_240 S h_ne_zero_hyp_556 h_le_hyp_11598
    rwa [Valuation.map_one, combinatorics_graph_ne_zero_lem_318.1] at this
  have ha0 : artinGaloisDef_26 D (u 1 / u 3) ≠ 0 := hτ.1
  have hx0 : S.w d (artinGaloisDef_26 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have matrix_linear_exists_lem_1318 : S.w d τ ≠ 0 := (lt_trans zero_lt_one ht).ne'
  have h_step_hyp_40806 : IsPolynomialRingsIffPred48 (S.w d τ) < 0 := by
    by_contra hc
    rw [not_lt] at hc
    have : S.w d τ ≤ 1 := (combinatorics_graph_iff_lem_282 matrix_linear_exists_lem_1318 one_ne_zero).mpr
      (Or.inr ⟨by rw [hlt, combinatorics_graph_ne_zero_lem_318.1], by rw [combinatorics_graph_ne_zero_lem_318.2]; exact hc⟩)
    exact absurd ht (not_lt.mpr this)
  have hU : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu2) hu3
  have h_sum_hyp_354 : artinGaloisDef_26 D (-u 2 / u 3) = artinGaloisDef_26 D (u 2 / u 3) := by
    simp only [artinGaloisDef_26, neg_div, Derivation.map_neg, div_neg, neg_neg]
  have hom1 : artinGaloisDef_26 D (-u 1 / u 3) = artinGaloisDef_26 D (u 1 / u 3) := by
    simp only [artinGaloisDef_26, neg_div, Derivation.map_neg, div_neg, neg_neg]
  have h_step_hyp_62288 : S.w d (artinGaloisDef_26 D (-u 2 / u 3)) = S.w d τ ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3)) := by rw [h_sum_hyp_354, hct]
  have h_step_hyp_61152 : S.w d (artinGaloisDef_26 D (-u 2 / u 3)) ≠ 0 := by
    rw [h_step_hyp_62288]; exact mul_ne_zero (pow_ne_zero 2 matrix_linear_exists_lem_1318) hx0
  have h_le_hyp_14004 : matrixLinearDef_900 (S.w d (artinGaloisDef_26 D (-u 2 / u 3))) = matrixLinearDef_900 (S.w d (artinGaloisDef_26 D (u 1 / u 3))) := by
    rw [h_step_hyp_62288, (combinatorics_graph_eq_lem_5204 (pow_ne_zero 2 matrix_linear_exists_lem_1318) hx0).1, (combinatorics_graph_eq_lem_2828 matrix_linear_exists_lem_1318 2).1, hlt]; ring
  have h_ne_zero_hyp_44 : S.w d b ≠ 0 := (Valuation.ne_zero_iff _).mpr polynomial_rings_eq_lem_496
  have h_ne_zero_hyp_1384 : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h_ne_zero_hyp_556
  have h_eq_hyp_746 := hS.1.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) h_step_hyp_43548 (S.ap d) h_diff_hyp_104 (-u 2 / u 3) b 1
    hU polynomial_rings_eq_lem_496 one_ne_zero
  have hE := h_eq_hyp_746.2.2.2 hbv.le h_step_hyp_46718
  have h_eq_hyp_9796 : D b = b * artinGaloisDef_26 D b := by rw [artinGaloisDef_26, mul_div_cancel₀ _ polynomial_rings_eq_lem_496]
  have hX : b ^ 2 * (q d b / b ^ 2) = q d b := mul_div_cancel₀ _ (pow_ne_zero 2 polynomial_rings_eq_lem_496)
  have coreArithmeticDef_2274 : (b * combinatoricsGraphDef_306 D (S.δ d) (-u 2 / u 3) b) ^ 2 =
      -(artinGaloisDef_26 D (-u 2 / u 3) * D b) +
      ((1 + b) ^ 2 * sum_eq_lem_32 D (S.δ d) (q d) (-u 2 / u 3) (1 + b) + -((1 + b) ^ 2
          * sum_eq_lem_32 D (S.δ d) (q d) (-u 2 / u 3) (1 + b) -
          b ^ 2 * sum_eq_lem_32 D (S.δ d) (q d) (-u 2 / u 3) b -
          b * artinGaloisDef_26 D (-u 2 / u 3) * (artinGaloisDef_26 D b - artinGaloisDef_26 D (-u 2 / u 3))) + b * artinGaloisDef_26 D (-u 2 / u 3) ^ 2 +
              -(q d (-u 2 / u 3) / (-u 2 / u 3) ^ 2 * D b ^ 2) +
        -(q d b * artinGaloisDef_26 D (-u 2 / u 3) ^ 2) + -(b * artinGaloisDef_26 D (-u 2 / u 3) * D b)) := by
    simp only [sum_eq_lem_32]
    linear_combination (artinGaloisDef_26 D (-u 2 / u 3) + q d (-u 2 / u 3) / (-u 2 / u 3) ^ 2 * (D b + b
        * artinGaloisDef_26 D b) +
      b * artinGaloisDef_26 D (-u 2 / u 3)) * h_eq_hyp_9796 - artinGaloisDef_26 D (-u 2 / u 3) ^ 2 * hX
  have hM : S.w d (-(artinGaloisDef_26 D (-u 2 / u 3) * D b)) = S.w d τ ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3))
      * S.w d (artinGaloisDef_26 D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, h_step_hyp_62288, h_step_hyp_22120]
  have val_fld_2864 : S.w d τ ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d (artinGaloisDef_26 D (u 1 / u 3))
      ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 matrix_linear_exists_lem_1318) hx0) hx0
  have h_mem_hyp_1354 : matrixLinearDef_900 (S.w d τ ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d (artinGaloisDef_26 D (u 1 / u 3))) = 2
      * matrixLinearDef_900 (S.w d (artinGaloisDef_26 D (u 1 / u 3))) := by
    rw [(combinatorics_graph_eq_lem_5204 (mul_ne_zero (pow_ne_zero 2 matrix_linear_exists_lem_1318) hx0) hx0).1,
      (combinatorics_graph_eq_lem_5204 (pow_ne_zero 2 matrix_linear_exists_lem_1318) hx0).1, (combinatorics_graph_eq_lem_2828 matrix_linear_exists_lem_1318 2).1, hlt]
    ring
  have h_coeff_sum_eq_hyp : IsPolynomialRingsIffPred48 (S.w d τ ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d (artinGaloisDef_26 D (u 1 / u 3))) = 2
      * IsPolynomialRingsIffPred48 (S.w d τ) + 2 * IsPolynomialRingsIffPred48 (S.w d (artinGaloisDef_26 D (u 1 / u 3))) := by
    rw [(combinatorics_graph_eq_lem_5204 (mul_ne_zero (pow_ne_zero 2 matrix_linear_exists_lem_1318) hx0) hx0).2,
      (combinatorics_graph_eq_lem_5204 (pow_ne_zero 2 matrix_linear_exists_lem_1318) hx0).2, (combinatorics_graph_eq_lem_2828 matrix_linear_exists_lem_1318 2).2]
    push_cast; ring
  have hx2 : S.w d (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 < S.w d τ ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3))
      * S.w d (artinGaloisDef_26 D (u 1 / u 3)) := by
    refine combinatorics_graph_lt_lem_538 (pow_ne_zero 2 hx0) val_fld_2864 ?_ ?_
    · rw [h_mem_hyp_1354, (combinatorics_graph_eq_lem_2828 hx0 2).1]; push_cast; ring
    · rw [h_coeff_sum_eq_hyp, (combinatorics_graph_eq_lem_2828 hx0 2).2]; push_cast; omega
  have h_nat_deg_le_hyp_12 : S.w d (complexAnalyticDef_2 D (S.δ d) (q d) u) < S.w d (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 := by
    have h := combinatorics_graph_lt_lem_162 hS hτ matrix_eq_zero_lem_168 d
    rw [← Valuation.map_pow] at h
    have h' := combinatorics_graph_lt_lem_322 S d h
    rwa [Valuation.map_pow] at h'
  have h_step_hyp_19348 : sum_eq_lem_32 D (S.δ d) (q d) (-u 2 / u 3) (1 + b) = complexAnalyticDef_2 D (S.δ d) (q d) u := by
    rw [h1b]; simp only [complexAnalyticDef_2, sum_eq_lem_32, combinatoricsGraphDef_306, symbol]; ring
  have ta : S.w d ((1 + b) ^ 2 * sum_eq_lem_32 D (S.δ d) (q d) (-u 2 / u 3) (1 + b)) < S.w d τ ^ 2
      * S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d (artinGaloisDef_26 D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow, h_step_hyp_46718, one_pow, one_mul, h_step_hyp_19348]
    exact lt_trans h_nat_deg_le_hyp_12 hx2
  have h_disjoint_hyp_26 : S.w d (combinatoricsGraphDef_306 D (S.δ d) (-u 2 / u 3) (1 + b)) = 0 ∨
      matrixLinearDef_900 (S.w d (combinatoricsGraphDef_306 D (S.δ d) (-u 2 / u 3) (1 + b))) ≤ matrixLinearDef_900 (S.w d (artinGaloisDef_26 D (u 1 / u 3))) := by
    by_cases hz : combinatoricsGraphDef_306 D (S.δ d) (-u 2 / u 3) (1 + b) = 0
    · left; rw [hz, Valuation.map_zero]
    right
    rw [S.size, S.size]
    have hle : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D (S.δ d) (-u 2 / u 3) (1 + b)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
      rw [h1b]
      have e1 : combinatoricsGraphDef_306 D (S.δ d) (-u 2 / u 3) (-u 1 / u 3) =
          -combinatoricsGraphDef_306 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) := by
        simp only [combinatoricsGraphDef_306, symbol]; ring
      rw [e1, Valuation.map_neg]
      have hc := combinatorics_graph_le_lem_1322 S d h_ne_zero_hyp_556 (div_ne_zero (neg_ne_zero.mpr hu1) hu3) hU
      rw [hom1, h_sum_hyp_354, hc0, max_self] at hc
      have hj := combinatorics_graph_le_lem_1184 hS hτ matrix_eq_zero_lem_168
      rw [← sub_add_cancel (combinatoricsGraphDef_306 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3))
        (combinatoricsGraphDef_306 D S.δ0 (-u 1 / u 3) (-u 2 / u 3))]
      exact Valuation.map_add_le _ hc hj
    exact abs_ne_zero_lem_170 ((Valuation.ne_zero_iff _).mpr hz)
      ((Valuation.ne_zero_iff _).mpr ha0) hle
  have tb : S.w d (-((1 + b) ^ 2 * sum_eq_lem_32 D (S.δ d) (q d) (-u 2 / u 3) (1 + b) -
          b ^ 2 * sum_eq_lem_32 D (S.δ d) (q d) (-u 2 / u 3) b -
          b * artinGaloisDef_26 D (-u 2 / u 3) * (artinGaloisDef_26 D b - artinGaloisDef_26 D (-u 2 / u 3)))) < S.w d τ ^ 2
              * S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d (artinGaloisDef_26 D (u 1 / u 3)) := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt hE ?_
    have hm0 : max (S.w d (combinatoricsGraphDef_306 D (S.δ d) (-u 2 / u 3) (1 + b))) (S.w d (artinGaloisDef_26 D (-u 2 / u 3))) ≠ 0 :=
      (lt_of_lt_of_le (zero_lt_iff.mpr h_step_hyp_61152) (le_max_right _ _)).ne'
    have hlm : matrixLinearDef_900 (max (S.w d (combinatoricsGraphDef_306 D (S.δ d) (-u 2 / u 3) (1 + b))) (S.w d (artinGaloisDef_26 D (-u 2 / u 3))))
        ≤ matrixLinearDef_900 (S.w d (artinGaloisDef_26 D (u 1 / u 3))) := by
      rcases le_total (S.w d (combinatoricsGraphDef_306 D (S.δ d) (-u 2 / u 3) (1 + b)))
          (S.w d (artinGaloisDef_26 D (-u 2 / u 3))) with h | h
      · rw [max_eq_right h, h_le_hyp_14004]
      · rw [max_eq_left h]
        rcases h_disjoint_hyp_26 with h' | h'
        · rw [h'] at h; exact absurd (le_antisymm h zero_le) h_step_hyp_61152
        · exact h'
    apply abs_ne_zero_lem_200 val_fld_2864
    rw [(combinatorics_graph_eq_lem_5204 (mul_ne_zero h_ne_zero_hyp_1384 hm0) h_step_hyp_61152).1, (combinatorics_graph_eq_lem_5204 h_ne_zero_hyp_1384 hm0).1, h_le_hyp_14004, h_mem_hyp_1354]
    linarith
  have prod_eq_of_matrix_sum_lem : S.w d (b * artinGaloisDef_26 D (-u 2 / u 3) ^ 2) < S.w d τ ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3))
      * S.w d (artinGaloisDef_26 D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow]
    apply abs_ne_zero_lem_200 val_fld_2864
    rw [(combinatorics_graph_eq_lem_5204 h_ne_zero_hyp_44 (pow_ne_zero 2 h_step_hyp_61152)).1, (combinatorics_graph_eq_lem_2828 h_step_hyp_61152 2).1, h_le_hyp_14004, h_mem_hyp_1354]
    push_cast; linarith
  have mvpolyPolyIdealDef_142 : S.w d (-(q d (-u 2 / u 3) / (-u 2 / u 3) ^ 2 * D b ^ 2)) < S.w d τ ^ 2
      * S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d (artinGaloisDef_26 D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_pow, h_step_hyp_22120]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) hx2
    rw [Valuation.map_div, Valuation.map_pow]
    exact (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff _).mpr hU)))).mpr
      (h_diff_hyp_104.bound _)
  have core_arithmetic_eq_lem_17194 : S.w d (-(q d b * artinGaloisDef_26 D (-u 2 / u 3) ^ 2)) < S.w d τ ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3))
      * S.w d (artinGaloisDef_26 D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_pow]
    refine lt_of_le_of_lt (mul_le_mul' (h_diff_hyp_104.bound b) le_rfl) ?_
    apply abs_ne_zero_lem_200 val_fld_2864
    rw [(combinatorics_graph_eq_lem_5204 (pow_ne_zero 2 h_ne_zero_hyp_44) (pow_ne_zero 2 h_step_hyp_61152)).1, (combinatorics_graph_eq_lem_2828 h_ne_zero_hyp_44 2).1,
      (combinatorics_graph_eq_lem_2828 h_step_hyp_61152 2).1, h_le_hyp_14004, h_mem_hyp_1354]
    push_cast; linarith
  have matrix_linear_eq_zero_of_norm_lem_2 : S.w d (-(b * artinGaloisDef_26 D (-u 2 / u 3) * D b)) < S.w d τ ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3))
      * S.w d (artinGaloisDef_26 D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, h_step_hyp_22120]
    apply abs_ne_zero_lem_200 val_fld_2864
    rw [(combinatorics_graph_eq_lem_5204 (mul_ne_zero h_ne_zero_hyp_44 h_step_hyp_61152) hx0).1, (combinatorics_graph_eq_lem_5204 h_ne_zero_hyp_44 h_step_hyp_61152).1, h_le_hyp_14004, h_mem_hyp_1354]
    linarith
  have hR := Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ ta tb) prod_eq_of_matrix_sum_lem) mvpolyPolyIdealDef_142) core_arithmetic_eq_lem_17194) matrix_linear_eq_zero_of_norm_lem_2
  rw [← hM] at hR
  have hsq : S.w d (b * combinatoricsGraphDef_306 D (S.δ d) (-u 2 / u 3) b) ^ 2 = S.w d τ ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3))
      * S.w d (artinGaloisDef_26 D (u 1 / u 3)) := by
    rw [← Valuation.map_pow, coreArithmeticDef_2274, Valuation.map_add_eq_of_lt_left _ hR, hM]
  have h_step_hyp_58688 : S.w d (b * combinatoricsGraphDef_306 D (S.δ d) (-u 2 / u 3) b) ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq; exact val_fld_2864 hsq.symm
  have h_step_hyp_27618 : S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d τ ≠ 0 := mul_ne_zero hx0 matrix_linear_exists_lem_1318
  have hbj : S.w d (b * combinatoricsGraphDef_306 D (S.δ d) (-u 2 / u 3) b) = S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d τ := by
    have hl := congrArg matrixLinearDef_900 hsq
    have ho := congrArg IsPolynomialRingsIffPred48 hsq
    rw [(combinatorics_graph_eq_lem_2828 h_step_hyp_58688 2).1, h_mem_hyp_1354] at hl
    rw [(combinatorics_graph_eq_lem_2828 h_step_hyp_58688 2).2, h_coeff_sum_eq_hyp] at ho
    refine combinatorics_graph_eq_lem_5786 h_step_hyp_58688 h_step_hyp_27618 ?_ ?_
    · rw [(combinatorics_graph_eq_lem_5204 hx0 matrix_linear_exists_lem_1318).1, hlt]; push_cast at hl; linarith
    · rw [(combinatorics_graph_eq_lem_5204 hx0 matrix_linear_exists_lem_1318).2]; push_cast at ho; omega
  have hneg := combinatorics_graph_le_lem_1410 K D (S.w d) (S.δ d) (S.ap d) h_ne_zero_hyp_556 (div_ne_zero hu2 hu3) polynomial_rings_eq_lem_496
  rw [← neg_div] at hneg
  have h_step_hyp_47216 : S.w d (b * (combinatoricsGraphDef_306 D (S.δ d) (-u 2 / u 3) b - combinatoricsGraphDef_306 D (S.δ d) (u 2 / u 3) b)) <
      S.w d (b * combinatoricsGraphDef_306 D (S.δ d) (-u 2 / u 3) b) := by
    rw [hbj, Valuation.map_mul]
    calc S.w d b * S.w d (combinatoricsGraphDef_306 D (S.δ d) (-u 2 / u 3) b - combinatoricsGraphDef_306 D (S.δ d) (u 2 / u 3) b)
        ≤ S.w d b * S.w d (artinGaloisDef_26 D b) := mul_le_mul' le_rfl hneg
      _ = S.w d (artinGaloisDef_26 D (u 1 / u 3)) := by rw [← Valuation.map_mul, ← h_eq_hyp_9796, h_step_hyp_22120]
      _ < S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d τ := combinatorics_graph_lt_lem_538 hx0 h_step_hyp_27618
          (by rw [(combinatorics_graph_eq_lem_5204 hx0 matrix_linear_exists_lem_1318).1, hlt, add_zero])
          (by rw [(combinatorics_graph_eq_lem_5204 hx0 matrix_linear_exists_lem_1318).2]; omega)
  have e2 : b * combinatoricsGraphDef_306 D (S.δ d) (u 2 / u 3) b = b * combinatoricsGraphDef_306 D (S.δ d) (-u 2 / u 3) b -
      b * (combinatoricsGraphDef_306 D (S.δ d) (-u 2 / u 3) b - combinatoricsGraphDef_306 D (S.δ d) (u 2 / u 3) b) := by ring
  rw [e2, Valuation.map_sub_eq_of_lt_left _ h_step_hyp_47216, hbj]

theorem combinatorics_graph_eq_lem_6296 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) (d : S.Dir) (hd : polynomial_rings_eq_lem_2 D (S.w d) (coreArithmeticDef_2112 1 u) < tensor_liouville_eq_lem D (S.w d) u) :
    prodDef_92 D (S.w d) (S.δ d) (coreArithmeticDef_2112 1 u) =
      S.w d ((u 0 + u 2) / u 3 * combinatoricsGraphDef_306 D (S.δ d) (u 2 / u 3) ((u 0 + u 2) / u 3)) ^ 7 ∧
      matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) (coreArithmeticDef_2112 1 u) = 1 := by
  have hu : CoreArithmeticOneNs D u := hS.2.1
  obtain ⟨-, hU, hP⟩ := combinatorics_graph_lt_lem_116 hS
  have hU' := hU d
  obtain ⟨hnA, hep⟩ := combinatorics_graph_eq_lem_6270 D u (S.w d)
  have e0 : coreArithmeticDef_2112 1 u 0 = u 0 := rfl
  have e1 : coreArithmeticDef_2112 1 u 1 = u 2 := rfl
  have e2 : coreArithmeticDef_2112 1 u 2 = u 1 := rfl
  have matrix_linear_eq_lem_9940 : coreArithmeticDef_2112 1 u 3 = u 3 := rfl
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hN : norm_le_lem (S.w d) u ≠ 0 := by rw [← hU' 0]; exact (Valuation.ne_zero_iff _).mpr h0
  have h_eq_hyp_9768 : MatrixLinearExpansionNs D (S.w d) (coreArithmeticDef_2112 1 u) := by
    refine ⟨hep ▸ hd, ?_, ?_⟩
    · rw [e0, e1]; exact hP d 0 2
    · rw [e0, e1, matrix_linear_eq_lem_9940, hU' 3, ← hU' 2]; exact hP d 0 2
  constructor
  · rw [Arithmetic2.LevelSeven.prodDef_92, if_pos h_eq_hyp_9768, hnA, ← hU' 3, ← Valuation.map_pow (S.w d) (u 3) 3,
      ← Valuation.map_mul (S.w d)]
    have hA : (∏ i, coreArithmeticDef_2112 1 u i) * combinatoricsGraphDef_558 D (S.δ d) (coreArithmeticDef_2112 1 u) ^ 7 * u 3 ^ 3 =
        ((u 0 + u 2) / u 3 * combinatoricsGraphDef_306 D (S.δ d) (u 2 / u 3) ((u 0 + u 2) / u 3)) ^ 7 *
          (u 0 * u 1 * u 3 ^ 4 / u 2 ^ 6) := by
      simp only [combinatoricsGraphDef_558, Fin.prod_univ_four, e0, e1, e2, matrix_linear_eq_lem_9940]
      field_simp
    have matrix_linear_le_lem_796 : S.w d (u 0 * u 1 * u 3 ^ 4 / u 2 ^ 6) = 1 := by
      rw [Valuation.map_div, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
        Valuation.map_pow, hU' 0, hU' 1, hU' 3, hU' 2, ← pow_two, ← pow_add,
        div_self (pow_ne_zero _ hN)]
    rw [hA, Valuation.map_mul, matrix_linear_le_lem_796, mul_one, Valuation.map_pow]
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_4, hnA, e0, e1, e2, matrix_linear_eq_lem_9940, hU' 0, hU' 1, hU' 2, hU' 3, max_self, min_self, div_self hN]

theorem combinatorics_graph_le_lem_1042 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) {τ : F} (hτ : IsCombinatoricsGraphPropPred10 u S τ)
    (matrix_eq_zero_lem_168 : combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (d : S.Dir)
    (hd : polynomial_rings_eq_lem_2 D (S.w d) (coreArithmeticDef_2112 1 u) < tensor_liouville_eq_lem D (S.w d) u) :
    MatrixLinearNs108 u S d ≤ 14 * IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D (S.w d) u) + 56 * polynomialRingsDef_1122 S τ d := by
  have hu : CoreArithmeticOneNs D u := hS.2.1
  have h_step_hyp_43548 : S.w d 2 < 1 := by
    have h := combinatorics_graph_lt_lem_322 S d (g := (2 : F)) (h := 1) (by simpa using S.small)
    simpa using h
  have h_diff_hyp_104 : CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d) := hS.2.2.2.2.1 d
  have hsy := hS.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) h_step_hyp_43548 (S.ap d) h_diff_hyp_104
  have h_eq_hyp_4626 := hS.1.2.1 K F D (coreArithmeticDef_2112 1 u) (combinatorics_graph_prop_lem_1020 hu) (S.w d) (S.δ d) (q d) h_step_hyp_43548 (S.ap d) h_diff_hyp_104
  obtain ⟨_, h_step_hyp_52362⟩ := combinatorics_graph_eq_lem_6270 D u (S.w d)
  have h_eq_hyp_1778 : PolynomialRingsNs1248 D (S.w d) (S.δ d) u = combinatoricsGraphDef_342 D (S.w d) (S.δ d) (coreArithmeticDef_2112 1 u) := by
    rw [← hsy.2.1 (Equiv.swap (1 : Fin 4) 2)]
    exact h_eq_hyp_4626.2.2 (by rw [h_step_hyp_52362]; exact hd)
  obtain ⟨h_le_hyp_6554, prop_fld_1338, -⟩ := combinatorics_graph_lt_lem_116 hS
  obtain ⟨hc', hlt, hc0⟩ := combinatorics_graph_eq_zero_lem_360 hS hτ d
  have hxd : S.w d (artinGaloisDef_26 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have ht : 1 < S.w d τ := by
    by_contra hc
    rw [not_lt] at hc
    obtain ⟨he, hn⟩ := combinatorics_graph_le_lem_1156 D u (S.w d) hu (prop_fld_1338 d)
    have hle : tensor_liouville_eq_lem D (S.w d) u ≤ polynomial_rings_eq_lem_2 D (S.w d) (coreArithmeticDef_2112 1 u) := by
      rw [he]
      refine le_trans (le_of_eq ?_) hn
      congr 1
      apply max_eq_left
      rw [hc']
      calc S.w d τ ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3)) ≤ 1 * S.w d (artinGaloisDef_26 D (u 1 / u 3)) :=
            mul_le_mul_left (pow_le_one' hc 2) _
        _ = _ := one_mul _
    exact absurd hd (not_lt.mpr hle)
  have htd : S.w d τ ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht)
  have h_eq_hyp_9592 : tensor_liouville_eq_lem D (S.w d) u = (S.w d τ ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3))) ^ 7 := by
    rw [(combinatorics_graph_le_lem_1156 D u (S.w d) hu (prop_fld_1338 d)).1, hc']
    congr 1
    exact max_eq_right (le_mul_of_one_le_left' (one_le_pow_of_one_le' ht.le 2))
  have h_lt_hyp_838 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u = S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 := by
    rw [(combinatorics_graph_le_lem_1156 D u S.polynomial_rings_lt_lem_158 hu h_le_hyp_6554).1, hc0, max_self]
  have hcont := hS.1.2.2.1 K F D u hu S q0 q hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 d
  have h_lt_hyp_2170 := combinatorics_graph_eq_lem_4658 hS matrix_eq_zero_lem_168
  obtain ⟨hjs, mvpoly_poly_supp_mem_lem_114⟩ := combinatorics_graph_eq_lem_6296 hS d hd
  have h_norm_lt_hyp_26 := combinatorics_graph_eq_lem_4670 hS hτ matrix_eq_zero_lem_168 d ht
  have hC : (matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) (coreArithmeticDef_2112 1 u) * tensor_liouville_eq_lem D (S.w d) (coreArithmeticDef_2112 1 u)) ^ 6 *
      prodDef_92 D (S.w d) (S.δ d) (coreArithmeticDef_2112 1 u) ^ 8 ≤ PolynomialRingsNs1248 D (S.w d) (S.δ d) u := by
    rw [h_eq_hyp_1778]
    unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
    exact le_max_of_le_right (le_max_left _ _)
  rw [mvpoly_poly_supp_mem_lem_114, one_mul, h_step_hyp_52362, h_eq_hyp_9592, hjs, h_norm_lt_hyp_26] at hC
  have hA : S.w d τ ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero _ htd) hxd
  have hB : S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d τ ≠ 0 := mul_ne_zero hxd htd
  have h_step_hyp_17852 : (S.w d τ ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3))) ^ 7 ≠ 0 := pow_ne_zero _ hA
  have h_step_hyp_7780 : (S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d τ) ^ 7 ≠ 0 := pow_ne_zero _ hB
  have prop_fld_2190 := combinatorics_graph_eq_lem_5204 (pow_ne_zero 6 h_step_hyp_17852) (pow_ne_zero 8 h_step_hyp_7780)
  have h_le_hyp_15290 := combinatorics_graph_eq_lem_2828 h_step_hyp_17852 6
  have h_step_hyp_54350 := combinatorics_graph_eq_lem_2828 h_step_hyp_7780 8
  have hA' := combinatorics_graph_eq_lem_2828 hA 7
  have hB' := combinatorics_graph_eq_lem_2828 hB 7
  have h_measurable_hyp_14 := combinatorics_graph_eq_lem_5204 (pow_ne_zero 2 htd) hxd
  have val_fld_3706 := combinatorics_graph_eq_lem_5204 hxd htd
  have polynomial_rings_eq_lem_2624 := combinatorics_graph_eq_lem_2828 htd 2
  have h_ne_zero_hyp_1972 : PolynomialRingsNs1248 D (S.w d) (S.δ d) u ≠ 0 := hsy.1
  have hx0 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h_step_hyp_16204 : matrixLinearDef_900 (PolynomialRingsNs1248 D (S.w d) (S.δ d) u) = 98 * matrixLinearDef_900 (S.w d (artinGaloisDef_26 D (u 1 / u 3))) := by
    rw [hcont, h_lt_hyp_2170, h_lt_hyp_838, ← pow_mul, (combinatorics_graph_eq_lem_2828 hx0 _).1, S.size]
    push_cast; ring
  have matrix_linear_eq_lem_1488 := combinatorics_graph_le_lem_2798 (mul_ne_zero (pow_ne_zero 6 h_step_hyp_17852) (pow_ne_zero 8 h_step_hyp_7780)) h_ne_zero_hyp_1972 hC (by
    rw [h_step_hyp_16204, prop_fld_2190.1, h_le_hyp_15290.1, h_step_hyp_54350.1, hA'.1, hB'.1, h_measurable_hyp_14.1, val_fld_3706.1, polynomial_rings_eq_lem_2624.1, hlt]
    push_cast; ring)
  rw [prop_fld_2190.2, h_le_hyp_15290.2, h_step_hyp_54350.2, hA'.2, hB'.2, h_measurable_hyp_14.2, val_fld_3706.2, polynomial_rings_eq_lem_2624.2] at matrix_linear_eq_lem_1488
  have h_step_hyp_40806 : IsPolynomialRingsIffPred48 (S.w d τ) < 0 := by
    have h1 := combinatorics_graph_le_lem_2798 one_ne_zero htd ht.le (by rw [combinatorics_graph_ne_zero_lem_318.1, hlt])
    rw [combinatorics_graph_ne_zero_lem_318.2] at h1
    rcases h1.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have : S.w d τ ≤ 1 := (combinatorics_graph_iff_lem_282 htd one_ne_zero).mpr
        (Or.inr ⟨by rw [hlt, combinatorics_graph_ne_zero_lem_318.1], by rw [combinatorics_graph_ne_zero_lem_318.2, h1]⟩)
      exact absurd ht (not_lt.mpr this)
  have core_arithmetic_eq_lem_1284 : S.w d (τ + 1) = S.w d τ :=
    Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact ht)
  have hk : polynomialRingsDef_1122 S τ d = -IsPolynomialRingsIffPred48 (S.w d τ) := by
    unfold polynomialRingsDef_1122
    rw [core_arithmetic_eq_lem_1284]
    omega
  have h_step_hyp_49996 : MatrixLinearNs108 u S d = IsPolynomialRingsIffPred48 (PolynomialRingsNs1248 D (S.w d) (S.δ d) u) := rfl
  rw [h_step_hyp_49996, hk, h_eq_hyp_9592, (combinatorics_graph_eq_lem_2828 hA 7).2, h_measurable_hyp_14.2, polynomial_rings_eq_lem_2624.2]
  push_cast at matrix_linear_eq_lem_1488 ⊢
  linarith

theorem combinatorics_graph_iff_lem_276 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ matrixLinearDef_900 x < matrixLinearDef_900 y ∨ (matrixLinearDef_900 x = matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 y ≤ IsPolynomialRingsIffPred48 x) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  rw [← Multiplicative.toAdd_le]
  exact Prod.Lex.le_iff

theorem combinatorics_graph_eq_lem_1844 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  exact ⟨rfl, neg_add _ _⟩

theorem combinatorics_graph_ne_zero_lem_26 : matrixLinearDef_900 (1 : Γ) = 0 ∧ IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  have h : (1 : Γ) ≠ 0 := one_ne_zero
  have := combinatorics_graph_eq_lem_1844 h h
  rw [one_mul] at this
  constructor <;> linarith [this.1, this.2]

theorem combinatorics_graph_eq_lem_5742 {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    matrixLinearDef_900 (x ^ n) = n * matrixLinearDef_900 x ∧ IsPolynomialRingsIffPred48 (x ^ n) = n * IsPolynomialRingsIffPred48 x := by
  induction n with
  | zero => simpa using combinatorics_graph_ne_zero_lem_26
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := combinatorics_graph_eq_lem_1844 (pow_ne_zero n hx) hx
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem abs_ne_zero_lem_138 {x y : Γ} (hy : y ≠ 0) (h : matrixLinearDef_900 x < matrixLinearDef_900 y) : x < y := by
  by_cases hx : x = 0
  · subst hx; exact zero_lt_iff.mpr hy
  · refine lt_of_not_ge fun hyx => ?_
    rcases (combinatorics_graph_iff_lem_276 hy hx).mp hyx with h' | ⟨h', _⟩ <;> linarith

theorem combinatorics_graph_lt_lem_154 {x y : Γ} (hx : x ≠ 0) (hxo : IsPolynomialRingsIffPred48 x = 0) (hyo : IsPolynomialRingsIffPred48 y = 0) (h : x < y) :
    matrixLinearDef_900 x < matrixLinearDef_900 y := by
  have hy : y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  rcases (combinatorics_graph_iff_lem_276 hx hy).mp h.le with h' | ⟨h', _⟩
  · exact h'
  · exact absurd h (not_lt.mpr ((combinatorics_graph_iff_lem_276 hy hx).mpr (Or.inr ⟨h'.symm, by omega⟩)))

theorem combinatorics_graph_le_lem_56 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : matrixLinearDef_900 x = matrixLinearDef_900 y) (h : x ≤ y) :
    IsPolynomialRingsIffPred48 y ≤ IsPolynomialRingsIffPred48 x := by
  rcases (combinatorics_graph_iff_lem_276 hx hy).mp h with h' | ⟨_, h'⟩
  · linarith
  · exact h'

theorem combinatorics_graph_lt_lem_182 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) {x y : F} (h : S.polynomial_rings_lt_lem_158 x < S.polynomial_rings_lt_lem_158 y) (d : S.Dir) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have h_step_hyp_37684 : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  by_cases hx : x = 0
  · subst hx; rw [Valuation.map_zero]; exact zero_lt_iff.mpr h_step_hyp_37684
  apply abs_ne_zero_lem_138 h_step_hyp_37684
  rw [S.size d x, S.size d y]
  exact combinatorics_graph_lt_lem_154 ((Valuation.ne_zero_iff _).mpr hx) (S.prop_fld_810 x) (S.prop_fld_810 y) h

theorem combinatorics_graph_eq_lem_2384 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) {x y : F} (h : S.polynomial_rings_lt_lem_158 (x - y) < S.polynomial_rings_lt_lem_158 y) (d : S.Dir) : S.w d x = S.w d y := by
  have h' := combinatorics_graph_lt_lem_182 S h d
  calc S.w d x = S.w d ((x - y) + y) := by rw [sub_add_cancel]
    _ = S.w d y := Valuation.map_add_eq_of_lt_right _ h'

theorem combinatorics_graph_eq_lem_2044 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) {u : Fin 4 → F} (hO : IsCombinatoricsGraphLtPred26 S.polynomial_rings_lt_lem_158 u) :
    (∀ i, S.polynomial_rings_lt_lem_158 (u i) = norm_le_lem S.polynomial_rings_lt_lem_158 u) ∧ ∀ d i, S.w d (u i) = S.w d (u 3) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => S.polynomial_rings_lt_lem_158 (u i))
  have hj' : norm_le_lem S.polynomial_rings_lt_lem_158 u = S.polynomial_rings_lt_lem_158 (u j) := hj
  have h1 : ∀ i, S.polynomial_rings_lt_lem_158 (u i) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    intro i
    have h : S.polynomial_rings_lt_lem_158 (u i - -u j) < S.polynomial_rings_lt_lem_158 (-u j) := by
      rw [sub_neg_eq_add, Valuation.map_neg, ← hj']; exact hO i j
    rw [Valuation.map_eq_of_sub_lt S.polynomial_rings_lt_lem_158 h, Valuation.map_neg, hj']
  refine ⟨h1, fun d i => ?_⟩
  have h : S.polynomial_rings_lt_lem_158 (u i - -u 3) < S.polynomial_rings_lt_lem_158 (-u 3) := by
    rw [sub_neg_eq_add, Valuation.map_neg, h1 3]; exact hO i 3
  rw [combinatorics_graph_eq_lem_2384 S h d, Valuation.map_neg]

theorem combinatorics_graph_eq_lem_2172 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (c : Γ)
    (h : ∀ i, w (u i) = c) : norm_le_lem w u = c := by
  show Finset.univ.sup (fun i => w (u i)) = c
  rw [show (fun i => w (u i)) = fun _ => c from funext h]
  exact Finset.sup_const Finset.univ_nonempty _

theorem combinatorics_graph_prop_lem_1644 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : LevelSeven.CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) : LevelSeven.CoreArithmeticOneNs D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_eq_lem_3510 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (c : Γ) (hc : c ≠ 0) (h : ∀ i, w (u i) = c) (i j : Fin 4) :
    LevelSeven.pp D w u i j = w (artinGaloisDef_26 D (u i / u j)) ^ 7 := by
  unfold LevelSeven.pp
  rw [combinatorics_graph_eq_lem_2172 w u c h, map_mul, map_mul, map_pow, h i, h j, ← sq, mul_div_right_comm,
    div_self (pow_ne_zero 2 hc), one_mul]

theorem combinatorics_graph_eq_lem_1652 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (hn : norm_le_lem w (u ∘ σ) = norm_le_lem w u) :
    LevelSeven.tensor_liouville_eq_lem D w (u ∘ σ) = LevelSeven.tensor_liouville_eq_lem D w u := by
  have hp : ∀ i j, LevelSeven.pp D w (u ∘ σ) i j = LevelSeven.pp D w u (σ i) (σ j) := by
    intro i j; unfold LevelSeven.pp; rw [hn]; rfl
  unfold LevelSeven.tensor_liouville_eq_lem
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven.pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven.pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem combinatorics_graph_eq_lem_4028 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D x - artinGaloisDef_26 D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold artinGaloisDef_26
  rw [h]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_774 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {τ : F} (hu : LevelSeven.CoreArithmeticOneNs D u)
    (val_fld_4070 : ∀ i, S.polynomial_rings_lt_lem_158 (u i) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (hτ : IsCombinatoricsGraphPropPred10 u S τ) :
    LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u = S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 := by
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := by rw [← val_fld_4070 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hg : ∀ k, S.polynomial_rings_lt_lem_158 (u k / u 3) = 1 := fun k => by rw [map_div₀, val_fld_4070 k, val_fld_4070 3, div_self hnA]
  have hom : ∀ k, S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u k / u 3)) = S.polynomial_rings_lt_lem_158 (D (u k / u 3)) := fun k => by
    unfold artinGaloisDef_26; rw [map_div₀, hg k, div_one]
  have hc : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    have h := hτ.2.1
    have e : artinGaloisDef_26 D (u 2 / u 3) =
        (artinGaloisDef_26 D (u 2 / u 3) - τ ^ 2 * artinGaloisDef_26 D (u 1 / u 3)) + τ ^ 2 * artinGaloisDef_26 D (u 1 / u 3) := by ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le h.le ?_)
    rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]
  have hsum : D (u 0 / u 3) = -(D (u 1 / u 3) + D (u 2 / u 3)) := by
    have h3 := hu.ne 3
    have e : u 0 / u 3 = -1 - u 1 / u 3 - u 2 / u 3 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero]
    ring
  have hb : ∀ k, S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u k / u 3)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    intro k
    fin_cases k
    · show S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 0 / u 3)) ≤ _
      rw [hom 0, hsum, Valuation.map_neg]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [← hom 1]
      · rw [← hom 2]; exact hc
    · exact le_rfl
    · exact hc
    · show S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 3 / u 3)) ≤ _
      rw [div_self (hu.ne 3)]
      unfold artinGaloisDef_26
      rw [Derivation.map_one_eq_zero, zero_div, Valuation.map_zero]
      exact zero_le
  have hle : LevelSeven.pp D S.polynomial_rings_lt_lem_158 u 1 3 ≤ LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven.pp D S.polynomial_rings_lt_lem_158 u c.1 c.2) (Finset.mem_univ (1, 3))
  rw [combinatorics_graph_eq_lem_3510 D S.polynomial_rings_lt_lem_158 u _ hnA val_fld_4070] at hle
  refine le_antisymm ?_ hle
  unfold LevelSeven.tensor_liouville_eq_lem
  refine Finset.sup_le fun c _ => ?_
  show LevelSeven.pp D S.polynomial_rings_lt_lem_158 u c.1 c.2 ≤ _
  rw [combinatorics_graph_eq_lem_3510 D S.polynomial_rings_lt_lem_158 u _ hnA val_fld_4070]
  refine pow_le_pow_left' ?_ 7
  rw [← div_div_div_cancel_right₀ (hu.ne 3) (u c.1) (u c.2),
    combinatorics_graph_eq_lem_4028 D (div_ne_zero (hu.ne _) (hu.ne 3)) (div_ne_zero (hu.ne _) (hu.ne 3)),
    sub_eq_add_neg]
  exact (Valuation.map_add _ _ _).trans (max_le (hb _) (by rw [Valuation.map_neg]; exact hb _))

namespace CombinatoricsGraphNs444

theorem abs_le_lem_550 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : matrixLinearDef_900 x ≤ matrixLinearDef_900 y := by
  rcases (combinatorics_graph_iff_lem_276 hx hy).mp h with h' | ⟨h', _⟩
  · exact h'.le
  · exact h'.le

theorem combinatorics_graph_le_lem_2722 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {τ : F} (hu : LevelSeven.CoreArithmeticOneNs D u)
    (val_fld_4070 : ∀ i, S.polynomial_rings_lt_lem_158 (u i) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (h_tot_deg_le_hyp_6 : ∀ d i, S.w d (u i) = S.w d (u 3))
    (hτ : IsCombinatoricsGraphPropPred10 u S τ) (d : S.Dir) (coeff_ne_zero_of_val_lem : LevelSeven.tensor_liouville_eq_lem D (S.w d) u ≠ 0) :
    matrixLinearDef_900 (LevelSeven.tensor_liouville_eq_lem D (S.w d) u) ≤ 7 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3))) := by
  have h_step_hyp_12274 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := by rw [← val_fld_4070 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c : Fin 4 × Fin 4 => LevelSeven.pp D (S.w d) u c.1 c.2)
  have he : LevelSeven.tensor_liouville_eq_lem D (S.w d) u = S.w d (artinGaloisDef_26 D (u c.1 / u c.2)) ^ 7 := by
    rw [← combinatorics_graph_eq_lem_3510 D (S.w d) u _ h_step_hyp_12274 (h_tot_deg_le_hyp_6 d)]; exact hc
  have hom : artinGaloisDef_26 D (u c.1 / u c.2) ≠ 0 := by
    intro h; rw [he, h, Valuation.map_zero, zero_pow (by norm_num)] at coeff_ne_zero_of_val_lem; exact coeff_ne_zero_of_val_lem rfl
  have hw0 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u c.1 / u c.2)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hom
  have ha0 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have hle : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u c.1 / u c.2)) ^ 7 ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 := by
    rw [← combinatorics_graph_eq_lem_3510 D S.polynomial_rings_lt_lem_158 u _ hnA val_fld_4070, ← combinatorics_graph_eq_lem_774 hu val_fld_4070 hτ]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven.pp D S.polynomial_rings_lt_lem_158 u c.1 c.2)
      (Finset.mem_univ c)
  have h7 := abs_le_lem_550 (pow_ne_zero 7 hw0) (pow_ne_zero 7 ha0) hle
  rw [(combinatorics_graph_eq_lem_5742 hw0 7).1, (combinatorics_graph_eq_lem_5742 ha0 7).1] at h7
  rw [he, (combinatorics_graph_eq_lem_5742 ((Valuation.ne_zero_iff _).mpr hom) 7).1, S.size d]
  exact_mod_cast h7

theorem combinatorics_graph_lt_lem_642 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) {τ : F} (hτ : IsCombinatoricsGraphPropPred10 u S τ) (d : S.Dir)
    (hd : polynomial_rings_eq_lem_2 D (S.w d) (coreArithmeticDef_2112 2 u) < tensor_liouville_eq_lem D (S.w d) u) :
    S.w d (τ + 1) < 1 ∧
      S.w d (artinGaloisDef_26 D (u 2 / u 1)) = S.w d (τ + 1) ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3)) := by
  obtain ⟨val_fld_4070, h_tot_deg_le_hyp_6⟩ := combinatorics_graph_eq_lem_2044 S hS.2.2.2.2.2.2.2
  have hu : LevelSeven.CoreArithmeticOneNs D u := hS.2.1
  have h_step_hyp_12274 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have h_deriv_norm_hyp : S.polynomial_rings_lt_lem_158 ((τ - 1) - (τ + 1)) < S.polynomial_rings_lt_lem_158 (τ + 1) := by
    rw [hτ.2.2.2, show (τ - 1) - (τ + 1) = -(2 : F) by ring, Valuation.map_neg]
    have := S.small
    simpa using this
  have h_step_hyp_49116 : S.w d (τ - 1) = S.w d (τ + 1) := combinatorics_graph_eq_lem_2384 S h_deriv_norm_hyp d
  have hom : artinGaloisDef_26 D (u 2 / u 1) =
      (τ + 1) * (τ - 1) * artinGaloisDef_26 D (u 1 / u 3) + (artinGaloisDef_26 D (u 2 / u 3) - τ ^ 2 * artinGaloisDef_26 D (u 1 / u 3)) := by
    rw [← div_div_div_cancel_right₀ (hu.ne 3) (u 2) (u 1),
      combinatorics_graph_eq_lem_4028 D (div_ne_zero (hu.ne 2) (hu.ne 3)) (div_ne_zero (hu.ne 1) (hu.ne 3))]
    ring
  have hE : S.w d (artinGaloisDef_26 D (u 2 / u 3) - τ ^ 2 * artinGaloisDef_26 D (u 1 / u 3)) <
      S.w d ((τ + 1) * (τ - 1) * artinGaloisDef_26 D (u 1 / u 3)) := by
    have h0 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3) - τ ^ 2 * artinGaloisDef_26 D (u 1 / u 3)) <
        S.polynomial_rings_lt_lem_158 ((τ + 1) * (τ - 1) * artinGaloisDef_26 D (u 1 / u 3)) := by
      rw [map_mul, map_mul, Valuation.map_eq_of_sub_lt _ h_deriv_norm_hyp, hτ.2.2.2, one_mul, one_mul]
      exact hτ.2.1
    exact combinatorics_graph_lt_lem_182 S h0 d
  have h_step_hyp_7254 : S.w d (artinGaloisDef_26 D (u 2 / u 1)) = S.w d (τ + 1) ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3)) := by
    rw [hom, Valuation.map_add_eq_of_lt_left _ hE, map_mul, map_mul, h_step_hyp_49116, sq]
  refine ⟨?_, h_step_hyp_7254⟩
  by_contra hlt
  rw [not_lt] at hlt
  have hτ1 : S.w d (τ + 1) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hlt)
  have ha : S.w d (artinGaloisDef_26 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h_step_hyp_13736 : matrixLinearDef_900 (S.w d (τ + 1)) = 0 := by rw [S.size, hτ.2.2.2]; exact combinatorics_graph_ne_zero_lem_26.1
  have h_step_hyp_4370 : IsPolynomialRingsIffPred48 (S.w d (τ + 1)) ≤ 0 := by
    have := combinatorics_graph_le_lem_56 one_ne_zero hτ1 (by rw [h_step_hyp_13736, combinatorics_graph_ne_zero_lem_26.1]) hlt
    rwa [combinatorics_graph_ne_zero_lem_26.2] at this
  have h_step_hyp_32814 : IsPolynomialRingsIffPred48 (S.w d (τ + 1)) ≤ min 0 (IsPolynomialRingsIffPred48 (S.w d τ)) := by
    refine le_min h_step_hyp_4370 ?_
    by_cases hneg : IsPolynomialRingsIffPred48 (S.w d τ) < 0
    · have h_le_hyp_8702 : S.w d τ ≠ 0 := by intro h; rw [h] at hneg; simp [IsPolynomialRingsIffPred48] at hneg
      have hgt : S.w d 1 < S.w d τ :=   by
        rw [Valuation.map_one]
        refine lt_of_not_ge fun hle     => ?_
        rcases (combinatorics_graph_iff_lem_276 h_le_hyp_8702         one_ne_zero).mp hle with h | ⟨_, h'⟩
        · rw [S.size, hτ.2.2.1, combinatorics_graph_ne_zero_lem_26.1] at h; exact lt_irrefl _ h
        · rw [combinatorics_graph_ne_zero_lem_26.2] at h';         omega
      exact (congrArg IsPolynomialRingsIffPred48 (Valuation.map_add_eq_of_lt_left _ hgt)).le
    · rw [not_lt] at hneg; exact h_step_hyp_4370.trans hneg
  have h_step_hyp_61424 : S.w d (τ + 1) ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hτ1) ha
  have hnn : (S.w d (τ + 1) ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3))) ^ 7 ≤
      LevelSeven.polynomial_rings_eq_lem_2 D (S.w d) (coreArithmeticDef_2112 2 u) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [combinatorics_graph_eq_lem_3510 D (S.w d) (coreArithmeticDef_2112 2 u) (S.w d (u 3)) h_step_hyp_12274 (fun i => h_tot_deg_le_hyp_6 d _), ← h_step_hyp_7254]
    exact le_of_eq (by simp [coreArithmeticDef_2112, Equiv.swap_apply_def])
  have coeff_ne_zero_of_val_lem : LevelSeven.tensor_liouville_eq_lem D (S.w d) u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hd)
  have h_eq_hyp_5254 := combinatorics_graph_le_lem_2722 hu val_fld_4070 h_tot_deg_le_hyp_6 hτ d coeff_ne_zero_of_val_lem
  have h_eq_hyp_8664 := combinatorics_graph_eq_lem_378 hS hτ d
  obtain ⟨hm1, matrix_linear_eq_zero_lem_508⟩ := combinatorics_graph_eq_lem_1844 (pow_ne_zero 2 hτ1) ha
  obtain ⟨polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := combinatorics_graph_eq_lem_5742 hτ1 2
  obtain ⟨hp1, hp2⟩ := combinatorics_graph_eq_lem_5742 h_step_hyp_61424 7
  have hla : matrixLinearDef_900 (S.w d (artinGaloisDef_26 D (u 1 / u 3))) = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3))) := S.size d _
  have hep : LevelSeven.tensor_liouville_eq_lem D (S.w d) u ≤ (S.w d (τ + 1) ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3))) ^ 7 := by
    rw [combinatorics_graph_iff_lem_276 coeff_ne_zero_of_val_lem (pow_ne_zero 7 h_step_hyp_61424), hp1, hp2, hm1, matrix_linear_eq_zero_lem_508, polynomial_rings_eq_lem_774, norm_le_lem_540, h_step_hyp_13736]
    push_cast at h_eq_hyp_5254 h_eq_hyp_8664 ⊢
    rcases lt_or_eq_of_le h_eq_hyp_5254 with h | h
    · left; linarith
    · right; constructor
      · linarith
      · rw [h_eq_hyp_8664]; nlinarith [h_step_hyp_32814]
  exact absurd (lt_of_lt_of_le hd (hep.trans hnn)) (lt_irrefl _)

theorem combinatorics_graph_eq_lem_1932 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0) (infPlaceFinPlaceDiscrDef : h ≠ 0) :
    symbol D δ (g * g') h - symbol D δ g h - symbol D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * artinGaloisDef_26 D h := by
  unfold symbol artinGaloisDef_26
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_3076 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {h : F} (infPlaceFinPlaceDiscrDef : h ≠ 0) :
    symbol D δ (-1) h = -δ (-1) * artinGaloisDef_26 D h := by
  unfold symbol artinGaloisDef_26
  rw [map_neg, Derivation.map_one_eq_zero]
  field_simp
  ring

theorem combinatorics_graph_le_lem_2018 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : ConvexMeasureNs14 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 := hA.mul 0 0
  have h1 := hA.mul 1 1
  have hs := hA.add 1 (-1)
  simp only [Nat.cast_ofNat, mul_zero, zero_mul, sub_zero, Valuation.map_zero,
    Valuation.map_one, mul_one, one_mul, add_neg_cancel, Valuation.map_neg, max_self] at h0 h1 hs
  have core_arithmetic_exists_lem_828 : δ 0 = 0 := by simpa using h0
  rw [core_arithmetic_exists_lem_828, zero_sub] at hs
  have h_eq_hyp_8490 : w (δ 1) ≤ w 2 := by
    have e : δ 1 = -(δ 1 - δ 1 - δ 1) := by ring
    rw [e, Valuation.map_neg]; exact h1
  have e : δ (-1) = -(-δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h_eq_hyp_8490)
  rw [Valuation.map_neg]; exact hs

theorem combinatorics_graph_le_lem_1708 {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0)
    (a x : F) (ha : w a ≤ w 2) : w (a * x / 2) ≤ w x := by
  have ht : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.mpr ht), mul_comm (w x)]
  gcongr

theorem combinatorics_graph_le_lem_1558 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (infPlaceFinPlaceDiscrDef : h ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (g * g') h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g' h) ≤ w (artinGaloisDef_26 D h) ∧
      w (combinatoricsGraphDef_306 D δ (-1) h) ≤ w (artinGaloisDef_26 D h) := by
  by_cases h2 : (2 : F) = 0
  · simp [combinatoricsGraphDef_306, h2]
  have e1 : combinatoricsGraphDef_306 D δ (g * g') h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * artinGaloisDef_26 D h / 2 := by
    rw [← combinatorics_graph_eq_lem_1932 D δ hg hg' infPlaceFinPlaceDiscrDef]; unfold combinatoricsGraphDef_306; ring
  have e2 : combinatoricsGraphDef_306 D δ (-1) h = -δ (-1) * artinGaloisDef_26 D h / 2 := by
    unfold combinatoricsGraphDef_306; rw [combinatorics_graph_eq_lem_3076 D δ infPlaceFinPlaceDiscrDef]
  rw [e1, e2]
  refine ⟨combinatorics_graph_le_lem_1708 w h2 _ _ ?_, combinatorics_graph_le_lem_1708 w h2 _ _ ?_⟩
  · have hm := hA.mul g g'
    rw [Nat.cast_ofNat] at hm
    have hgg : w (g * g') ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hg hg')
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.mpr hgg), map_mul w g g']
    exact hm
  · rw [Valuation.map_neg]; exact combinatorics_graph_le_lem_2018 w δ hA

theorem combinatorics_graph_le_lem_2870 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (infPlaceFinPlaceDiscrDef : h ≠ 0) :
    S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D (S.δ d) g h - combinatoricsGraphDef_306 D S.δ0 g h) ≤ max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D g)) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have h_step_hyp_60864 : ((2 : ℕ) : F) = 2 := by norm_num
  simp only [h_step_hyp_60864] at hφ
  have hsym : symbol D (S.δ d) g h - symbol D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / g * artinGaloisDef_26 D h - (S.δ d h - S.δ0 h - φ * D h) / h * artinGaloisDef_26 D g := by
    simp only [symbol, artinGaloisDef_26]
    field_simp
    ring
  have h_eq_hyp_322 : combinatoricsGraphDef_306 D (S.δ d) g h - combinatoricsGraphDef_306 D S.δ0 g h =
      ((S.δ d g - S.δ0 g - φ * D g) / g * artinGaloisDef_26 D h -
        (S.δ d h - S.δ0 h - φ * D h) / h * artinGaloisDef_26 D g) / 2 := by
    simp only [combinatoricsGraphDef_306]
    rw [← sub_div, hsym]
  rw [h_eq_hyp_322]
  by_cases h2 : (2 : F) = 0
  · rw [h2, div_zero, Valuation.map_zero]
    exact zero_le
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hq : ∀ x : F, x ≠ 0 → S.polynomial_rings_lt_lem_158 ((S.δ d x - S.δ0 x - φ * D x) / x) ≤ S.polynomial_rings_lt_lem_158 2 := by
    intro x hx
    have hwx : S.polynomial_rings_lt_lem_158 x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.2 hwx)]
    exact hφ x
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.2 core_arithmetic_exists_lem_718)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) (hq g hg)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) (hq h infPlaceFinPlaceDiscrDef)

theorem combinatorics_graph_le_lem_2128 {x y : Γ} (h : x ^ 7 ≤ y ^ 7) : x ≤ y :=
  le_of_pow_le_pow_left₀ (by norm_num) zero_le h

theorem combinatorics_graph_eq_lem_1878 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {s : F} (hs : s ^ 2 = 1) (x : F) : artinGaloisDef_26 D (s * x) = artinGaloisDef_26 D x := by
  have h : (s - 1) * (s + 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp h with h | h
  · rw [sub_eq_zero.mp h, one_mul]
  · rw [eq_neg_of_add_eq_zero_left h]
    unfold artinGaloisDef_26
    rw [neg_one_mul, map_neg, neg_div_neg_eq]

theorem combinatorics_graph_eq_lem_5994 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : combinatoricsGraphDef_306 D δ g h = -combinatoricsGraphDef_306 D δ h g := by
  simp only [combinatoricsGraphDef_306, symbol]
  ring

theorem combinatorics_graph_eq_zero_lem_50 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : combinatoricsGraphDef_306 D δ g g = 0 := by
  simp only [combinatoricsGraphDef_306, symbol, sub_self, zero_div]

theorem combinatorics_graph_le_lem_2112 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ) {h : F}
    (infPlaceFinPlaceDiscrDef : h ≠ 0) : w (combinatoricsGraphDef_306 D δ 1 h) ≤ w (artinGaloisDef_26 D h) := by
  have e := (combinatorics_graph_le_lem_1558 D w δ hA one_ne_zero one_ne_zero infPlaceFinPlaceDiscrDef).1
  rwa [one_mul, show combinatoricsGraphDef_306 D δ 1 h - combinatoricsGraphDef_306 D δ 1 h - combinatoricsGraphDef_306 D δ 1 h = -combinatoricsGraphDef_306 D δ 1 h by ring,
    Valuation.map_neg] at e

theorem combinatorics_graph_le_lem_2494 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ) {g g' h : F}
    (hg : g ≠ 0) (hg' : g' ≠ 0) (infPlaceFinPlaceDiscrDef : h ≠ 0) {A : Γ} (hom : w (artinGaloisDef_26 D h) ≤ A)
    (h1 : w (combinatoricsGraphDef_306 D δ g h) ≤ A) (h2 : w (combinatoricsGraphDef_306 D δ g' h) ≤ A) : w (combinatoricsGraphDef_306 D δ (g * g') h) ≤ A := by
  have e := (combinatorics_graph_le_lem_1558 D w δ hA hg hg' infPlaceFinPlaceDiscrDef).1
  rw [show combinatoricsGraphDef_306 D δ (g * g') h =
      (combinatoricsGraphDef_306 D δ (g * g') h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g' h) + combinatoricsGraphDef_306 D δ g h + combinatoricsGraphDef_306 D δ g' h by ring]
  exact (Valuation.map_add _ _ _).trans
    (max_le ((Valuation.map_add _ _ _).trans (max_le (e.trans hom) h1)) h2)

theorem combinatorics_graph_le_lem_158 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ) {g h : F}
    (hg : g ≠ 0) (infPlaceFinPlaceDiscrDef : h ≠ 0) {A : Γ} (hom : w (artinGaloisDef_26 D h) ≤ A) (h1 : w (combinatoricsGraphDef_306 D δ g h) ≤ A) :
    w (combinatoricsGraphDef_306 D δ g⁻¹ h) ≤ A := by
  have e := (combinatorics_graph_le_lem_1558 D w δ hA hg (inv_ne_zero hg) infPlaceFinPlaceDiscrDef).1
  rw [mul_inv_cancel₀ hg] at e
  have e1 := combinatorics_graph_le_lem_2112 D w δ hA infPlaceFinPlaceDiscrDef
  rw [show combinatoricsGraphDef_306 D δ g⁻¹ h =
      combinatoricsGraphDef_306 D δ 1 h - (combinatoricsGraphDef_306 D δ 1 h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g⁻¹ h) - combinatoricsGraphDef_306 D δ g h by ring]
  exact (Valuation.map_sub _ _ _).trans
    (max_le ((Valuation.map_sub _ _ _).trans (max_le (e1.trans hom) (e.trans hom))) h1)

theorem combinatorics_graph_le_lem_2610 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ) {s h : F}
    (hs : s ^ 2 = 1) (infPlaceFinPlaceDiscrDef : h ≠ 0) : w (combinatoricsGraphDef_306 D δ s h) ≤ w (artinGaloisDef_26 D h) := by
  have h' : (s - 1) * (s + 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp h' with h' | h'
  · rw [sub_eq_zero.mp h']
    exact combinatorics_graph_le_lem_2112 D w δ hA infPlaceFinPlaceDiscrDef
  · rw [eq_neg_of_add_eq_zero_left h']
    exact (combinatorics_graph_le_lem_1558 D w δ hA one_ne_zero one_ne_zero infPlaceFinPlaceDiscrDef).2

theorem combinatorics_graph_le_lem_1674 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ) {s a b h : F}
    (hs : s ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0) (infPlaceFinPlaceDiscrDef : h ≠ 0) {A : Γ} (hom : w (artinGaloisDef_26 D h) ≤ A)
    (h1 : w (combinatoricsGraphDef_306 D δ a h) ≤ A) (h2 : w (combinatoricsGraphDef_306 D δ b h) ≤ A) : w (combinatoricsGraphDef_306 D δ (s * (a / b)) h) ≤ A := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  rw [div_eq_mul_inv]
  refine combinatorics_graph_le_lem_2494 D w δ hA hs0 (mul_ne_zero ha (inv_ne_zero hb)) infPlaceFinPlaceDiscrDef hom
    ((combinatorics_graph_le_lem_2610 D w δ hA hs infPlaceFinPlaceDiscrDef).trans hom) ?_
  exact combinatorics_graph_le_lem_2494 D w δ hA ha (inv_ne_zero hb) infPlaceFinPlaceDiscrDef hom h1
    (combinatorics_graph_le_lem_158 D w δ hA hb infPlaceFinPlaceDiscrDef hom h2)

theorem combinatorics_graph_eq_lem_1526 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (c : Γ) (hc : c ≠ 0)
    (h : ∀ i, w (v i) = c) : LevelSeven.det_deriv_eq_lem_6 D w δ v = w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 := by
  unfold LevelSeven.det_deriv_eq_lem_6
  rw [combinatorics_graph_eq_lem_2172 w v c h, map_mul, map_pow, map_prod]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 4 hc)

theorem combinatorics_graph_eq_lem_2892 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) {τ : F} (hτ : IsCombinatoricsGraphPropPred10 u S τ)
    (matrix_eq_zero_lem_168 : combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) :
    (∀ i j, S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u i / u j)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3))) ∧
      ∀ s t : F, s ^ 2 = 1 → t ^ 2 = 1 → ∀ i j k l,
        S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (s * (u i / u j)) (t * (u k / u l))) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ∧
          ∀ d, S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D (S.δ d) (s * (u i / u j)) (t * (u k / u l))) ≤
            S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
  have hu : LevelSeven.CoreArithmeticOneNs D u := hS.2.1
  obtain ⟨val_fld_4070, -⟩ := combinatorics_graph_eq_lem_2044 S hS.2.2.2.2.2.2.2
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := by rw [← val_fld_4070 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hep := combinatorics_graph_eq_lem_774 hu val_fld_4070 hτ
  have hom : ∀ i j, S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u i / u j)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    intro i j
    have hle : LevelSeven.pp D S.polynomial_rings_lt_lem_158 u i j ≤ LevelSeven.tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven.pp D S.polynomial_rings_lt_lem_158 u c.1 c.2)
        (Finset.mem_univ (i, j))
    rw [combinatorics_graph_eq_lem_3510 D S.polynomial_rings_lt_lem_158 u _ hnA val_fld_4070, hep] at hle
    exact combinatorics_graph_le_lem_2128 hle
  have hk : ∀ k : Fin 4, S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    intro k
    have h1 : LevelSeven.det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ Equiv.swap 0 k) ≤ combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u :=
      Finset.le_sup (f := fun k : Fin 4 => LevelSeven.det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ Equiv.swap 0 k))
        (Finset.mem_univ k)
    rw [combinatorics_graph_eq_lem_1526 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ Equiv.swap 0 k) _ hnA (fun i => val_fld_4070 _)] at h1
    exact combinatorics_graph_le_lem_2128 ((h1.trans matrix_eq_zero_lem_168).trans_eq hep)
  have abelianHeightsDef_526 : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    simpa using hk 0
  have r1 : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u 0 / u 3) (u 2 / u 3)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    simpa [Equiv.swap_apply_of_ne_of_ne] using hk 1
  have r2 : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (u 0 / u 3)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    simpa [Equiv.swap_apply_of_ne_of_ne] using hk 2
  have hr : ∀ a, u a / u 3 ≠ 0 := fun a => div_ne_zero (hu.ne a) (hu.ne 3)
  have matrix_linear_eq_lem_2540 : ∀ g h : F, S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 g h) = S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 h g) := fun g h => by
    rw [combinatorics_graph_eq_lem_5994, Valuation.map_neg]
  have base : ∀ a b : Fin 4, S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u a / u 3) (u b / u 3)) ≤
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    have h_step_hyp_36580 : u 3 / u 3 = 1 := div_self (hu.ne 3)
    have zero : ∀ g, S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 g g) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := fun g => by
      rw [combinatorics_graph_eq_zero_lem_50, Valuation.map_zero]; exact zero_le
    have one : ∀ b, S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u 3 / u 3) (u b / u 3)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) :=
      fun b => by
        rw [h_step_hyp_36580]; exact (combinatorics_graph_le_lem_2112 D S.polynomial_rings_lt_lem_158 S.δ0 S.matrix_linear_eq_lem_1908 (hr b)).trans (hom b 3)
    have one' : ∀ a, S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u a / u 3) (u 3 / u 3)) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) :=
      fun a => (matrix_linear_eq_lem_2540 _ _).trans_le (one a)
    intro a b
    match a, b with
    | 0, 0 => exact zero _
    | 0, 1 => exact (matrix_linear_eq_lem_2540 _ _).trans_le r2
    | 0, 2 => exact r1
    | 0, 3 => exact one' _
    | 1, 0 => exact r2
    | 1, 1 => exact zero _
    | 1, 2 => exact abelianHeightsDef_526
    | 1, 3 => exact one' _
    | 2, 0 => exact (matrix_linear_eq_lem_2540 _ _).trans_le r1
    | 2, 1 => exact (matrix_linear_eq_lem_2540 _ _).trans_le abelianHeightsDef_526
    | 2, 2 => exact zero _
    | 2, 3 => exact one' _
    | 3, 0 => exact one _
    | 3, 1 => exact one _
    | 3, 2 => exact one _
    | 3, 3 => exact zero _
  have gen : ∀ s t : F, s ^ 2 = 1 → t ^ 2 = 1 → ∀ i j k l,
      S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (s * (u i / u j)) (t * (u k / u l))) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    intro s t hs ht i j k l
    have q : ∀ a b, u a / u b = (u a / u 3) / (u b / u 3) := fun a b =>
      (div_div_div_cancel_right₀ (hu.ne 3) _ _).symm
    have matrix_linear_exists_lem_1318 : t ≠ 0 := by rintro rfl; norm_num at ht
    have hh : t * (u k / u l) ≠ 0 := mul_ne_zero matrix_linear_exists_lem_1318 (div_ne_zero (hu.ne k) (hu.ne l))
    have h_step_hyp_9062 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (t * (u k / u l))) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
      rw [combinatorics_graph_eq_lem_1878 D ht]; exact hom k l
    have polynomial_rings_prop_lem_452 : ∀ a, S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u a / u 3) (t * (u k / u l))) ≤
        S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
      intro a
      rw [matrix_linear_eq_lem_2540, q k l]
      exact combinatorics_graph_le_lem_1674 D S.polynomial_rings_lt_lem_158 S.δ0 S.matrix_linear_eq_lem_1908 ht (hr k) (hr l) (hr a) (hom a 3)
        (base k a) (base l a)
    rw [q i j]
    exact combinatorics_graph_le_lem_1674 D S.polynomial_rings_lt_lem_158 S.δ0 S.matrix_linear_eq_lem_1908 hs (hr i) (hr j) hh h_step_hyp_9062 (polynomial_rings_prop_lem_452 i) (polynomial_rings_prop_lem_452 j)
  refine ⟨hom, fun s t hs ht i j k l => ⟨gen s t hs ht i j k l, fun d => ?_⟩⟩
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by rintro rfl; norm_num at ht
  have hC := combinatorics_graph_le_lem_2870 S d (mul_ne_zero hs0 (div_ne_zero (hu.ne i) (hu.ne j)))
    (mul_ne_zero matrix_linear_exists_lem_1318 (div_ne_zero (hu.ne k) (hu.ne l)))
  rw [combinatorics_graph_eq_lem_1878 D hs, combinatorics_graph_eq_lem_1878 D ht] at hC
  rw [show combinatoricsGraphDef_306 D (S.δ d) (s * (u i / u j)) (t * (u k / u l)) =
      (combinatoricsGraphDef_306 D (S.δ d) (s * (u i / u j)) (t * (u k / u l)) -
        combinatoricsGraphDef_306 D S.δ0 (s * (u i / u j)) (t * (u k / u l))) +
        combinatoricsGraphDef_306 D S.δ0 (s * (u i / u j)) (t * (u k / u l)) by ring]
  exact (Valuation.map_add _ _ _).trans
    (max_le (hC.trans (max_le (hom i j) (hom k l))) (gen s t hs ht i j k l))

theorem combinatorics_graph_lt_lem_330 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) {τ : F} (hτ : IsCombinatoricsGraphPropPred10 u S τ)
    (matrix_eq_zero_lem_168 : combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (d : S.Dir) :
    S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D (S.δ d) (q d) u) < S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 := by
  have hu : LevelSeven.CoreArithmeticOneNs D u := hS.2.1
  have val_fld_4070 := (combinatorics_graph_eq_lem_2044 S hS.2.2.2.2.2.2.2).1
  have hep := combinatorics_graph_eq_lem_774 (S := S) hu val_fld_4070 hτ
  have ha0 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h0 : S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D S.δ0 q0 u) < S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 := by
    have hA := combinatorics_graph_lt_lem_512 hS
    rw [max_eq_left matrix_eq_zero_lem_168, hep, ← pow_mul, mul_comm 7 2, pow_mul] at hA
    exact lt_of_pow_lt_pow_left' 7 hA
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3)
  have hU := hS.1.1.2.2.2 K F D u hu S q0 q hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 d _ _ hg hh'
  obtain ⟨hD1, val_fld_5152⟩ := combinatorics_graph_eq_lem_2892 hS hτ matrix_eq_zero_lem_168
  have hneg : ∀ x : F, -x = (-1) * x := fun x => by ring
  have hom : ∀ x : F, artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := by
    intro x; unfold artinGaloisDef_26; rw [map_neg, neg_div_neg_eq]
  have hs : size D S.polynomial_rings_lt_lem_158 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    unfold size
    refine max_le ?_ (max_le ?_ ?_)
    · rw [neg_div (u 3) (u 1), neg_div (u 3) (u 2), hneg (u 1 / u 3), hneg (u 2 / u 3)]
      exact (val_fld_5152 (-1) (-1) (by norm_num) (by norm_num) 1 3 2 3).1
    · rw [neg_div, hom]
    · rw [neg_div, hom]; exact hD1 2 3
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by have := S.small; simpa using this
  have hpos : 0 < S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 ha0)
  have hdiff : S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D (S.δ d) (q d) u - complexAnalyticDef_2 D S.δ0 q0 u) < S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 := by
    refine lt_of_le_of_lt hU ?_
    calc S.polynomial_rings_lt_lem_158 2 * size D S.polynomial_rings_lt_lem_158 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2
        ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 := mul_le_mul_right (pow_le_pow_left' hs 2) _
      _ < 1 * S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 := mul_lt_mul_of_pos_right h2 hpos
      _ = S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 := one_mul _
  calc S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D (S.δ d) (q d) u)
      = S.polynomial_rings_lt_lem_158 ((complexAnalyticDef_2 D (S.δ d) (q d) u - complexAnalyticDef_2 D S.δ0 q0 u) + complexAnalyticDef_2 D S.δ0 q0 u) := by rw [sub_add_cancel]
    _ ≤ max (S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D (S.δ d) (q d) u - complexAnalyticDef_2 D S.δ0 q0 u)) (S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D S.δ0 q0 u)) :=
        Valuation.map_add _ _ _
    _ < S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 := max_lt hdiff h0

theorem combinatorics_graph_lt_lem_416 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {a : Γ} (ha : a ≠ 0) {z m : F}
    (hz : S.w d z ≤ S.w d 2 * S.w d m ^ 2) (hm : S.polynomial_rings_lt_lem_158 m ≤ a) : S.polynomial_rings_lt_lem_158 z < a ^ 2 := by
  by_cases h_step_hyp_21172 : z = 0
  · subst h_step_hyp_21172; rw [Valuation.map_zero]; exact zero_lt_iff.mpr (pow_ne_zero 2 ha)
  have hwz : S.w d z ≠ 0 := (Valuation.ne_zero_iff _).mpr h_step_hyp_21172
  have hR : S.w d 2 * S.w d m ^ 2 ≠ 0 := fun h => hwz (le_antisymm (h ▸ hz) zero_le)
  have h2 : S.w d 2 ≠ 0 := left_ne_zero_of_mul hR
  have hm0 : S.w d m ≠ 0 := fun h => hR (by rw [h]; simp)
  have hmm : m ≠ 0 := fun h => hm0 (by rw [h, Valuation.map_zero])
  have h_le_hyp_11598 : (2 : F) ≠ 0 := fun h => h2 (by rw [h, Valuation.map_zero])
  have h_ne_zero_hyp_1702 : S.polynomial_rings_lt_lem_158 m ≠ 0 := (Valuation.ne_zero_iff _).mpr hmm
  have val_fld_1682 : matrixLinearDef_900 (S.w d z) ≤ matrixLinearDef_900 (S.w d 2 * S.w d m ^ 2) := by
    rcases (combinatorics_graph_iff_lem_276 hwz hR).mp hz with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  have hmul := combinatorics_graph_eq_lem_1844 h2 (pow_ne_zero 2 hm0)
  have deriv_coeff_nat_deg_le_lem_6 := combinatorics_graph_eq_lem_5742 hm0 2
  have hs : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by simpa using S.small
  have h_step_hyp_44336 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) < 0 := by
    have := combinatorics_graph_lt_lem_154 ((Valuation.ne_zero_iff _).mpr h_le_hyp_11598) (S.prop_fld_810 2)
      (by rw [← Valuation.map_one S.polynomial_rings_lt_lem_158]; exact S.prop_fld_810 1) hs
    rwa [combinatorics_graph_ne_zero_lem_26.1] at this
  have hlm : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 m) ≤ matrixLinearDef_900 a := by
    rcases (combinatorics_graph_iff_lem_276 h_ne_zero_hyp_1702 ha).mp hm with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  have hpa := combinatorics_graph_eq_lem_5742 ha 2
  apply abs_ne_zero_lem_138 (pow_ne_zero 2 ha)
  rw [hmul.1, deriv_coeff_nat_deg_le_lem_6.1, S.size d 2, S.size d m, S.size d z] at val_fld_1682
  rw [hpa.1]
  push_cast at val_fld_1682 ⊢
  linarith

theorem combinatorics_graph_exists_lem_428 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {a M N : Γ} (hM : ∃ m, M = S.w d m ∧ S.polynomial_rings_lt_lem_158 m ≤ a)
    (hN : ∃ m, N = S.w d m ∧ S.polynomial_rings_lt_lem_158 m ≤ a) : ∃ m, max M N = S.w d m ∧ S.polynomial_rings_lt_lem_158 m ≤ a := by
  rcases max_choice M N with e | e <;> rw [e]
  · exact hM
  · exact hN

theorem combinatorics_graph_exists_lem_198 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {a : Γ} {g h : F} (hj : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D (S.δ d) g h) ≤ a)
    (hg : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D g) ≤ a) (infPlaceFinPlaceDiscrDef : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D h) ≤ a) :
    ∃ m, size D (S.w d) (S.δ d) g h = S.w d m ∧ S.polynomial_rings_lt_lem_158 m ≤ a :=
  combinatorics_graph_exists_lem_428 S d ⟨_, rfl, hj⟩ (combinatorics_graph_exists_lem_428 S d ⟨_, rfl, hg⟩ ⟨_, rfl, infPlaceFinPlaceDiscrDef⟩)

theorem combinatorics_graph_eq_lem_3934 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : sum_eq_lem_32 D δ q g h = sum_eq_lem_32 D δ q h g := by
  simp only [sum_eq_lem_32, combinatoricsGraphDef_306, symbol]
  ring

theorem combinatorics_graph_eq_lem_5404 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : artinGaloisDef_26 D (-g) = artinGaloisDef_26 D g := by
  unfold artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_lt_lem_776 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) {τ : F} (hτ : IsCombinatoricsGraphPropPred10 u S τ)
    (matrix_eq_zero_lem_168 : combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (d : S.Dir) :
    S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D (S.δ d) (q d) (coreArithmeticDef_2112 2 u) + complexAnalyticDef_2 D (S.δ d) (q d) u) <
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 := by
  have hu : LevelSeven.CoreArithmeticOneNs D u := hS.2.1
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have h_step_hyp_43548 : S.w d 2 < 1 := by
    have h : S.polynomial_rings_lt_lem_158 (2 : F) < S.polynomial_rings_lt_lem_158 1 := by rw [Valuation.map_one]; simpa using S.small
    simpa using combinatorics_graph_lt_lem_182 S h d
  have h_eq_hyp_7568 := hS.1.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) h_step_hyp_43548 (S.ap d) (hS.2.2.2.2.1 d)
  have h_eq_hyp_2196 := combinatorics_graph_eq_lem_2892 hS hτ matrix_eq_zero_lem_168
  have ha : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have hR : ∀ z z' : F, (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z = s * (u i / u j)) →
      (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z' = s * (u i / u j)) →
      z ≠ 0 ∧ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D z) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ∧
        S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D (S.δ d) z z') ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    rintro z z' ⟨s, i, j, hs, rfl⟩ ⟨t, k, l, ht, rfl⟩
    have det_eq_lem_132 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have polynomial_rings_eq_lem_2624 : t ^ 2 = 1 := by rcases ht with rfl | rfl <;> norm_num
    refine ⟨?_, ?_, ((h_eq_hyp_2196.2 s t det_eq_lem_132 polynomial_rings_eq_lem_2624 i j k l).2 d)⟩
    · refine mul_ne_zero ?_ (div_ne_zero (hu.ne i) (hu.ne j))
      rcases hs with rfl | rfl <;> norm_num
    · rcases hs with rfl | rfl
      · rw [one_mul]; exact h_eq_hyp_2196.1 i j
      · rw [neg_one_mul, combinatorics_graph_eq_lem_5404]; exact h_eq_hyp_2196.1 i j
  have log_height_finrank_log_le_lem_8 : ∀ z z' : F, (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z = s * (u i / u j)) →
      (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z' = s * (u i / u j)) →
      ∃ m, size D (S.w d) (S.δ d) z z' = S.w d m ∧ S.polynomial_rings_lt_lem_158 m ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) :=
    fun z z' hz hz' => combinatorics_graph_exists_lem_198 S d (hR z z' hz hz').2.2 (hR z z' hz hz').2.1
      (hR z' z hz' hz).2.1
  have Rx : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -u 1 / u 3 = s * (u i / u j) :=
    ⟨-1, 1, 3, Or.inr rfl, by ring⟩
  have TensorLiouvilleNs130 : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -u 2 / u 3 = s * (u i / u j) :=
    ⟨-1, 2, 3, Or.inr rfl, by ring⟩
  have PolynomialRingsNs1660 : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -u 3 / u 1 = s * (u i / u j) :=
    ⟨-1, 3, 1, Or.inr rfl, by ring⟩
  have IsMatrixLinearNePred4 : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -(-u 3 / u 1) = s * (u i / u j) :=
    ⟨1, 3, 1, Or.inl rfl, by ring⟩
  have CombinatoricsGraphNs470 : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ (-1 : F) = s * (u i / u j) :=
    ⟨-1, 1, 1, Or.inr rfl, by rw [div_self h1]; ring⟩
  obtain ⟨x, hx⟩ : ∃ x : F, x = -u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : F, y = -u 2 / u 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : F, g = -u 3 / u 1 := ⟨_, rfl⟩
  rw [← hx] at Rx
  rw [← hy] at TensorLiouvilleNs130
  rw [← hg] at PolynomialRingsNs1660 IsMatrixLinearNePred4
  have hx0 := (hR x x Rx Rx).1
  have hy0 := (hR y y TensorLiouvilleNs130 TensorLiouvilleNs130).1
  have hg0 := (hR g g PolynomialRingsNs1660 PolynomialRingsNs1660).1
  have h_eq_hyp_8300 := (hR _ _ IsMatrixLinearNePred4 IsMatrixLinearNePred4).1
  have hm0 := (hR _ _ CombinatoricsGraphNs470 CombinatoricsGraphNs470).1
  have hxg : x * g = (-1) * (-1) := by rw [hx, hg]; field_simp
  set Q := q d with hQ
  set δ := S.δ d with hδ
  have witt_subspace_le_lem_560 : complexAnalyticDef_2 D δ Q (coreArithmeticDef_2112 2 u) = sum_eq_lem_32 D δ Q (y * -g) g := by
    rw [combinatorics_graph_eq_lem_3934]
    show sum_eq_lem_32 D δ Q (-u 3 / u 1) (-u 2 / u 1) = _
    congr 1
    · exact hg.symm
    · rw [hy, hg]; field_simp
  have core_arithmetic_eq_lem_5898 : complexAnalyticDef_2 D δ Q u = sum_eq_lem_32 D δ Q x y := by rw [hx, hy]; rfl
  have s1 : sum_eq_lem_32 D δ Q ((-1) * g) g = sum_eq_lem_32 D δ Q (-g) g := by rw [neg_one_mul]
  have s2 : sum_eq_lem_32 D δ Q (x * g) y = sum_eq_lem_32 D δ Q ((-1) * (-1)) y := by rw [hxg]
  have witt_subspace_eq_lem_3180 : sum_eq_lem_32 D δ Q y g = sum_eq_lem_32 D δ Q g y := combinatorics_graph_eq_lem_3934 D δ Q y g
  have key : complexAnalyticDef_2 D δ Q (coreArithmeticDef_2112 2 u) + complexAnalyticDef_2 D δ Q u =
      (sum_eq_lem_32 D δ Q (y * -g) g - sum_eq_lem_32 D δ Q y g - sum_eq_lem_32 D δ Q (-g) g) +
      (sum_eq_lem_32 D δ Q ((-1) * g) g - sum_eq_lem_32 D δ Q (-1) g - sum_eq_lem_32 D δ Q g g) +
      (sum_eq_lem_32 D δ Q (-1) g - artinGaloisDef_26 D g ^ 2) + (sum_eq_lem_32 D δ Q g g - artinGaloisDef_26 D g ^ 2) +
      -(sum_eq_lem_32 D δ Q (x * g) y - sum_eq_lem_32 D δ Q x y - sum_eq_lem_32 D δ Q g y) +
      (sum_eq_lem_32 D δ Q ((-1) * (-1)) y - sum_eq_lem_32 D δ Q (-1) y - sum_eq_lem_32 D δ Q (-1) y) +
      (sum_eq_lem_32 D δ Q (-1) y - artinGaloisDef_26 D y ^ 2) + (sum_eq_lem_32 D δ Q (-1) y - artinGaloisDef_26 D y ^ 2) +
      2 * artinGaloisDef_26 D g ^ 2 + 2 * artinGaloisDef_26 D y ^ 2 := by
    linear_combination witt_subspace_le_lem_560 + core_arithmetic_eq_lem_5898 + witt_subspace_eq_lem_3180 - s1 + s2
  rw [key]
  have tr := fun {z m : F} (hz : S.w d z ≤ S.w d 2 * S.w d m ^ 2)
    (hm : S.polynomial_rings_lt_lem_158 m ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3))) => combinatorics_graph_lt_lem_416 S d ha hz hm
  have h_step_hyp_29466 : ∀ {z : F} {M : Γ}, S.w d z ≤ S.w d 2 * M ^ 2 →
      (∃ m, M = S.w d m ∧ S.polynomial_rings_lt_lem_158 m ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3))) →
      S.polynomial_rings_lt_lem_158 z < S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 := by
    rintro z M hz ⟨m, rfl, hm⟩
    exact tr hz hm
  have norm_sum_le_lem_24 : ∀ z : F, S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D z) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) →
      S.polynomial_rings_lt_lem_158 (2 * artinGaloisDef_26 D z ^ 2) < S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 := by
    intro z hz
    exact tr (by rw [map_mul, map_pow]) hz
  have core_arithmetic_eq_lem_8922 := (hR g g PolynomialRingsNs1660 PolynomialRingsNs1660).2.1
  have h_eq_hyp_3870 := (hR y y TensorLiouvilleNs130 TensorLiouvilleNs130).2.1
  have CoreArithmeticNs3744 := h_step_hyp_29466 (h_eq_hyp_7568 y g (-g) hy0 hg0 h_eq_hyp_8300).1
    (combinatorics_graph_exists_lem_428 S d (log_height_finrank_log_le_lem_8 y g TensorLiouvilleNs130 PolynomialRingsNs1660) (log_height_finrank_log_le_lem_8 _ g IsMatrixLinearNePred4 PolynomialRingsNs1660))
  have E2 := h_step_hyp_29466 (h_eq_hyp_7568 (-1) g g hm0 hg0 hg0).1
    (combinatorics_graph_exists_lem_428 S d (log_height_finrank_log_le_lem_8 _ g CombinatoricsGraphNs470 PolynomialRingsNs1660) (log_height_finrank_log_le_lem_8 g g PolynomialRingsNs1660 PolynomialRingsNs1660))
  have PolynomialRingsNs606 := tr (h_eq_hyp_7568 g g g hg0 hg0 hg0).2.1 core_arithmetic_eq_lem_8922
  have CoreArithmeticNs2568 := tr (h_eq_hyp_7568 g g g hg0 hg0 hg0).2.2.1 core_arithmetic_eq_lem_8922
  have ArtinGaloisNs896 := h_step_hyp_29466 (h_eq_hyp_7568 x y g hx0 hy0 hg0).1
    (combinatorics_graph_exists_lem_428 S d (log_height_finrank_log_le_lem_8 x y Rx TensorLiouvilleNs130) (log_height_finrank_log_le_lem_8 g y PolynomialRingsNs1660 TensorLiouvilleNs130))
  rw [← Valuation.map_neg] at ArtinGaloisNs896
  have E6 := h_step_hyp_29466 (h_eq_hyp_7568 (-1) y (-1) hm0 hy0 hm0).1
    (combinatorics_graph_exists_lem_428 S d (log_height_finrank_log_le_lem_8 _ y CombinatoricsGraphNs470 TensorLiouvilleNs130) (log_height_finrank_log_le_lem_8 _ y CombinatoricsGraphNs470 TensorLiouvilleNs130))
  have E7 := tr (h_eq_hyp_7568 y y y hy0 hy0 hy0).2.1 h_eq_hyp_3870
  have E8 := norm_sum_le_lem_24 g core_arithmetic_eq_lem_8922
  have WittSubspaceStruct238 := norm_sum_le_lem_24 y h_eq_hyp_3870
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ CoreArithmeticNs3744 E2) PolynomialRingsNs606) CoreArithmeticNs2568) ArtinGaloisNs896) E6)
    E7) E7) E8) WittSubspaceStruct238

theorem combinatorics_graph_eq_lem_716 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) {g h : F} (hg : g ≠ 0) (infPlaceFinPlaceDiscrDef : h ≠ 0) :
    h ^ 2 * sum_eq_lem_32 D δ q g h =
      (h * combinatoricsGraphDef_306 D δ g h) ^ 2 + q g / g ^ 2 * D h ^ 2 + q h * artinGaloisDef_26 D g ^ 2 + h * artinGaloisDef_26 D g * D h := by
  unfold sum_eq_lem_32
  simp only [artinGaloisDef_26]
  field_simp

theorem combinatorics_graph_lt_lem_476 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {x y z : F} (hz : S.polynomial_rings_lt_lem_158 z = 1) (hy : y ≠ 0)
    (h : S.polynomial_rings_lt_lem_158 x < S.polynomial_rings_lt_lem_158 y) : S.w d x < S.w d y * S.w d z := by
  have h_step_hyp_21172 : z ≠ 0 := by rintro rfl; simp at hz
  have h_step_hyp_37684 : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have h_diff_hyp_86 : S.w d z ≠ 0 := (Valuation.ne_zero_iff _).mpr h_step_hyp_21172
  by_cases hx : x = 0
  · subst hx; rw [Valuation.map_zero]; exact zero_lt_iff.mpr (mul_ne_zero h_step_hyp_37684 h_diff_hyp_86)
  apply abs_ne_zero_lem_138 (mul_ne_zero h_step_hyp_37684 h_diff_hyp_86)
  rw [(combinatorics_graph_eq_lem_1844 h_step_hyp_37684 h_diff_hyp_86).1, S.size d x, S.size d y, S.size d z, hz, combinatorics_graph_ne_zero_lem_26.1,
    add_zero]
  exact combinatorics_graph_lt_lem_154 ((Valuation.ne_zero_iff _).mpr hx) (S.prop_fld_810 x) (S.prop_fld_810 y) h

theorem combinatorics_graph_lt_lem_644 {F : Type} [Field F] (w : Valuation F Γ) {m a : F} (h2 : w 2 < 1)
    (ha : a ≠ 0) (hm : w m ≤ w a) : w (2 * m * a) < w (a ^ 2) := by
  have hwa : 0 < w a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha)
  rw [map_mul, map_mul, map_pow, sq, mul_assoc]
  calc w 2 * (w m * w a) ≤ w 2 * (w a * w a) := by gcongr
    _ < 1 * (w a * w a) := mul_lt_mul_of_pos_right h2 (mul_pos hwa hwa)
    _ = w a * w a := one_mul _

theorem combinatorics_graph_prop_lem_1262 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) {τ : F} (hτ : IsCombinatoricsGraphPropPred10 u S τ)
    (matrix_eq_zero_lem_168 : combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (d : S.Dir)
    (hd : polynomial_rings_eq_lem_2 D (S.w d) (coreArithmeticDef_2112 2 u) < tensor_liouville_eq_lem D (S.w d) u) :
    S.w d (((u 0 + u 3) / u 1 * combinatoricsGraphDef_306 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) ^ 2 -
        artinGaloisDef_26 D (u 1 / u 3) * D ((u 0 + u 3) / u 1)) <
      (S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 2 := by
  have hu : LevelSeven.CoreArithmeticOneNs D u := hS.2.1
  obtain ⟨val_fld_4070, h_tot_deg_le_hyp_6⟩ := combinatorics_graph_eq_lem_2044 S hS.2.2.2.2.2.2.2
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have h_ne_zero_hyp_410 : u 0 + u 3 ≠ 0 := hu.off 0 3 (by decide)
  obtain ⟨hτ1, h_step_hyp_8232⟩ := combinatorics_graph_lt_lem_642 hS hτ d hd
  have h_diff_hyp_104 := hS.2.2.2.2.1 d
  have h_eq_hyp_7568 := hS.1.1.2.1
  obtain ⟨-, h_eq_hyp_2196⟩ := combinatorics_graph_eq_lem_2892 hS hτ matrix_eq_zero_lem_168
  have h_step_hyp_4904 := combinatorics_graph_lt_lem_330 hS hτ matrix_eq_zero_lem_168 d
  have hF0 := combinatorics_graph_lt_lem_776 hS hτ matrix_eq_zero_lem_168 d
  have ha0 : artinGaloisDef_26 D (u 1 / u 3) ≠ 0 := hτ.1
  have h_le_hyp_8702 : τ + 1 ≠ 0 := by
    intro h; have := hτ.2.2.2; rw [h, Valuation.map_zero] at this; exact zero_ne_one this
  have h_step_hyp_26544 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by simpa using S.small
  have h_step_hyp_1808 : S.w d (2 : F) < 1 := by
    have := combinatorics_graph_lt_lem_182 S (x := (2 : F)) (y := 1) (by rwa [Valuation.map_one]) d
    rwa [Valuation.map_one] at this
  have polynomial_rings_eq_lem_496 : (u 0 + u 3) / u 1 ≠ 0 := div_ne_zero h_ne_zero_hyp_410 h1
  have hnA : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    rw [← val_fld_4070 1]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h1)
  have h_step_hyp_31892 : S.polynomial_rings_lt_lem_158 ((u 0 + u 3) / u 1) < 1 := by
    rw [map_div₀, val_fld_4070 1, div_lt_one₀ hnA]
    exact hS.2.2.2.2.2.2.2 0 3
  have h_step_hyp_30672 : S.w d ((u 0 + u 3) / u 1) < 1 := by
    have := combinatorics_graph_lt_lem_182 S (x := (u 0 + u 3) / u 1) (y := 1) (by rwa [Valuation.map_one]) d
    rwa [Valuation.map_one] at this
  have hb1 : 1 + (u 0 + u 3) / u 1 = -u 2 / u 1 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    field_simp
    linear_combination this
  have h_step_hyp_17862 : S.w d (1 + (u 0 + u 3) / u 1) = 1 := by
    rw [hb1, map_div₀, Valuation.map_neg, h_tot_deg_le_hyp_6 d 2, h_tot_deg_le_hyp_6 d 1,
      div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have hg0 : -u 3 / u 1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr h3) h1
  have h_step_hyp_20044 : S.w d (-u 3 / u 1) = 1 := by
    rw [map_div₀, Valuation.map_neg, h_tot_deg_le_hyp_6 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have h_step_hyp_46588 : artinGaloisDef_26 D (-u 3 / u 1) = -artinGaloisDef_26 D (u 1 / u 3) := by
    rw [combinatorics_graph_eq_lem_4028 D (neg_ne_zero.mpr h3) h1, combinatorics_graph_eq_lem_4028 D h1 h3]
    unfold artinGaloisDef_26
    rw [map_neg, neg_div_neg_eq]
    ring
  have h_step_hyp_52604 : D ((u 0 + u 3) / u 1) = -(u 2 / u 1 * artinGaloisDef_26 D (u 2 / u 1)) := by
    have e : (u 0 + u 3) / u 1 = -1 - u 2 / u 1 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold artinGaloisDef_26
    rw [mul_div_cancel₀ _ (div_ne_zero h2 h1)]
  have h_step_hyp_32716 : S.w d (u 2 / u 1) = 1 := by
    rw [map_div₀, h_tot_deg_le_hyp_6 d 2, h_tot_deg_le_hyp_6 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have h_step_hyp_22120 : S.w d (D ((u 0 + u 3) / u 1)) =
      S.w d (τ + 1) ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3)) := by
    rw [h_step_hyp_52604, Valuation.map_neg, map_mul, h_step_hyp_32716, one_mul, h_step_hyp_8232]
  have hσ1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  have hσ2 : (Equiv.swap (1 : Fin 4) 3) 2 = 2 := by decide
  have h_mem_hyp_2798 : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  have h_step_hyp_32114 : complexAnalyticDef_2 D (S.δ d) (q d) (coreArithmeticDef_2112 2 u) =
      sum_eq_lem_32 D (S.δ d) (q d) (-u 3 / u 1) (1 + (u 0 + u 3) / u 1) := by
    rw [hb1, show coreArithmeticDef_2112 2 u = u ∘ Equiv.swap 1 3 from rfl]
    simp only [complexAnalyticDef_2, Function.comp_apply, hσ1, hσ2, h_mem_hyp_2798]
  have h_step_hyp_1520 : S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D (S.δ d) (q d) (coreArithmeticDef_2112 2 u)) < S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3) ^ 2) := by
    rw [map_pow]
    have e : complexAnalyticDef_2 D (S.δ d) (q d) (coreArithmeticDef_2112 2 u) =
        (complexAnalyticDef_2 D (S.δ d) (q d) (coreArithmeticDef_2112 2 u) + complexAnalyticDef_2 D (S.δ d) (q d) u) - complexAnalyticDef_2 D (S.δ d) (q d) u := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hF0 h_step_hyp_4904)
  have h_step_hyp_38906 : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D (S.δ d) (-u 3 / u 1) (1 + (u 0 + u 3) / u 1)) ≤
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) := by
    have := (h_eq_hyp_2196 (-1) (-1) (by norm_num) (by norm_num) 3 1 2 1).2 d
    rwa [neg_one_mul, neg_one_mul, ← neg_div, ← neg_div, ← hb1] at this
  have val_fld_1586 := (h_eq_hyp_7568 K F D u hu (S.w d) (S.δ d) (q d) h_step_hyp_1808 (S.ap d) h_diff_hyp_104 (-u 3 / u 1)
    ((u 0 + u 3) / u 1) 1 hg0 polynomial_rings_eq_lem_496 one_ne_zero).2.2.2 h_step_hyp_30672.le h_step_hyp_17862
  have h_le_hyp_9440 := combinatorics_graph_eq_lem_716 D (S.δ d) (q d) hg0 polynomial_rings_eq_lem_496
  have h_eq_hyp_9796 : (u 0 + u 3) / u 1 * artinGaloisDef_26 D ((u 0 + u 3) / u 1) = D ((u 0 + u 3) / u 1) := by
    unfold artinGaloisDef_26; field_simp
  rw [h_step_hyp_46588] at val_fld_1586 h_le_hyp_9440
  set b := (u 0 + u 3) / u 1 with h_step_hyp_54758
  set g := -u 3 / u 1 with h_step_hyp_50890
  set a := artinGaloisDef_26 D (u 1 / u 3) with h_step_hyp_44200
  set E := (1 + b) ^ 2 * sum_eq_lem_32 D (S.δ d) (q d) g (1 + b) - b ^ 2 * sum_eq_lem_32 D (S.δ d) (q d) g b -
    b * -a * (artinGaloisDef_26 D b - -a) with h_step_hyp_46612
  have key : (b * combinatoricsGraphDef_306 D (S.δ d) g b) ^ 2 - a * D b =
      (1 + b) ^ 2 * sum_eq_lem_32 D (S.δ d) (q d) g (1 + b) - E + b * a ^ 2 -
        q d g / g ^ 2 * D b ^ 2 - q d b * a ^ 2 + b * a * D b := by
    rw [h_step_hyp_46612]
    linear_combination (-1 : F) * h_le_hyp_9440 + a * h_eq_hyp_9796
  rw [key]
  have hT : ∀ x, S.polynomial_rings_lt_lem_158 x < S.polynomial_rings_lt_lem_158 (a ^ 2) →
      S.w d x < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    intro x hx
    have := combinatorics_graph_lt_lem_476 S d (z := (τ + 1) ^ 2)
      (by rw [map_pow, hτ.2.2.2, one_pow]) (pow_ne_zero 2 ha0) hx
    rwa [map_pow, map_pow, ← mul_pow] at this
  have hwa : 0 < S.w d a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha0)
  have hwt : 0 < S.w d (τ + 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h_le_hyp_8702)
  have h_ne_zero_hyp_376 : 0 < S.polynomial_rings_lt_lem_158 a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha0)
  have t1 : S.w d ((1 + b) ^ 2 * sum_eq_lem_32 D (S.δ d) (q d) g (1 + b)) <
      (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [map_mul, map_pow, h_step_hyp_17862, one_pow, one_mul, ← h_step_hyp_32114]
    exact hT _ h_step_hyp_1520
  have t2 : S.w d E < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [Valuation.map_neg] at val_fld_1586
    refine lt_of_le_of_lt val_fld_1586 ?_
    rcases max_choice (S.w d (combinatoricsGraphDef_306 D (S.δ d) g (1 + b))) (S.w d a) with hm | hm
    · rw [hm, ← map_mul, ← map_mul]
      exact hT _ (combinatorics_graph_lt_lem_644 S.polynomial_rings_lt_lem_158 h_step_hyp_26544 ha0 h_step_hyp_38906)
    · rw [hm, ← map_mul, ← map_mul]
      exact hT _ (combinatorics_graph_lt_lem_644 S.polynomial_rings_lt_lem_158 h_step_hyp_26544 ha0 le_rfl)
  have matrix_linear_le_lem_2088 : S.w d (b * a ^ 2) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    refine hT _ ?_
    rw [map_mul]
    exact mul_lt_of_lt_one_left (by rw [map_pow]; exact pow_pos h_ne_zero_hyp_376 2) h_step_hyp_31892
  have matrix_linear_lt_lem_352 : S.w d (q d g / g ^ 2 * D b ^ 2) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [map_mul, map_div₀, map_pow, map_pow, h_step_hyp_20044, one_pow, div_one, h_step_hyp_22120]
    have hq : S.w d (q d g) ≤ 1 := by
      have := h_diff_hyp_104.bound g; rwa [h_step_hyp_20044, one_pow] at this
    refine lt_of_le_of_lt (mul_le_of_le_one_left' hq) ?_
    rw [mul_pow, mul_pow, mul_comm (S.w d a ^ 2)]
    refine mul_lt_mul_of_pos_right ?_ (pow_pos hwa 2)
    rw [← pow_mul]
    exact pow_lt_pow_right_of_lt_one₀ hwt hτ1 (by norm_num)
  have matrix_linear_eq_lem_12402 : S.w d (q d b * a ^ 2) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    refine lt_of_le_of_lt ?_ (hT (b ^ 2 * a ^ 2) ?_)
    · rw [map_mul, map_mul]
      exact mul_le_mul' (by rw [map_pow]; exact h_diff_hyp_104.bound b) le_rfl
    · rw [map_mul]
      refine mul_lt_of_lt_one_left (by rw [map_pow]; exact pow_pos h_ne_zero_hyp_376 2) ?_
      rw [map_pow]
      exact pow_lt_one₀ zero_le h_step_hyp_31892 two_ne_zero
  have matrix_linear_prop_lem_1706 : S.w d (b * a * D b) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [map_mul, map_mul, h_step_hyp_22120]
    have e : S.w d b * S.w d a * (S.w d (τ + 1) ^ 2 * S.w d a) =
        S.w d b * (S.w d a * S.w d (τ + 1)) ^ 2 := by
      rw [mul_pow, sq, sq]; ac_rfl
    rw [e]
    exact mul_lt_of_lt_one_left (pow_pos (mul_pos hwa hwt) 2) h_step_hyp_30672
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _
    (Valuation.map_add_lt _ (Valuation.map_sub_lt _ t1 t2) matrix_linear_le_lem_2088) matrix_linear_lt_lem_352) matrix_linear_eq_lem_12402) matrix_linear_prop_lem_1706

end CombinatoricsGraphNs444


theorem combinatorics_graph_le_lem_2274 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) {τ : F} (hτ : IsCombinatoricsGraphPropPred10 u S τ)
    (matrix_eq_zero_lem_168 : combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (d : S.Dir)
    (hd : polynomial_rings_eq_lem_2 D (S.w d) (coreArithmeticDef_2112 2 u) < tensor_liouville_eq_lem D (S.w d) u) :
    S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d (τ + 1) ≤ S.w d (u 1 * combinatoricsGraphDef_558 D (S.δ d) (coreArithmeticDef_2112 2 u)) := by
  obtain ⟨hτ1, h_step_hyp_8232⟩ := CombinatoricsGraphNs444.combinatorics_graph_lt_lem_642 hS hτ d hd
  have h_eq_hyp_1326 := CombinatoricsGraphNs444.combinatorics_graph_prop_lem_1262 hS hτ matrix_eq_zero_lem_168 d hd
  have hu : LevelSeven.CoreArithmeticOneNs D u := hS.2.1
  obtain ⟨-, h_tot_deg_le_hyp_6⟩ := combinatorics_graph_eq_lem_2044 S hS.2.2.2.2.2.2.2
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have polynomial_rings_eq_lem_496 : (u 0 + u 3) / u 1 ≠ 0 := div_ne_zero (hu.off 0 3 (by decide)) h1
  have hV : u 3 / u 1 ≠ 0 := div_ne_zero h3 h1
  have h_ne_zero_hyp_410 : u 0 + u 3 ≠ 0 := hu.off 0 3 (by decide)
  have h_le_hyp_11494 : (Equiv.swap (1 : Fin 4) 3) 0 = 0 := by decide
  have hσ1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  have h_mem_hyp_2798 : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  have hG : u 1 * combinatoricsGraphDef_558 D (S.δ d) (coreArithmeticDef_2112 2 u) =
      (u 0 + u 3) / u 1 * combinatoricsGraphDef_306 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1) * (u 1 / u 3) := by
    rw [show coreArithmeticDef_2112 2 u = u ∘ Equiv.swap 1 3 from rfl]
    simp only [combinatoricsGraphDef_558, Function.comp_apply, h_le_hyp_11494, hσ1, h_mem_hyp_2798]
    field_simp
  have h_step_hyp_32490 : S.w d (u 1 / u 3) = 1 := by
    rw [map_div₀, h_tot_deg_le_hyp_6 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have h_step_hyp_32716 : S.w d (u 2 / u 1) = 1 := by
    rw [map_div₀, h_tot_deg_le_hyp_6 d 2, h_tot_deg_le_hyp_6 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have h_step_hyp_52604 : D ((u 0 + u 3) / u 1) = -(u 2 / u 1 * artinGaloisDef_26 D (u 2 / u 1)) := by
    have e : (u 0 + u 3) / u 1 = -1 - u 2 / u 1 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold artinGaloisDef_26
    rw [mul_div_cancel₀ _ (div_ne_zero h2 h1)]
  have h_step_hyp_22120 : S.w d (D ((u 0 + u 3) / u 1)) =
      S.w d (τ + 1) ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3)) := by
    rw [h_step_hyp_52604, Valuation.map_neg, map_mul, h_step_hyp_32716, one_mul, h_step_hyp_8232]
  have ha0 : artinGaloisDef_26 D (u 1 / u 3) ≠ 0 := hτ.1
  have h_le_hyp_8702 : τ + 1 ≠ 0 := by
    intro h; have := hτ.2.2.2; rw [h, Valuation.map_zero] at this; exact zero_ne_one this
  have hwa : S.w d (artinGaloisDef_26 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have hwt : S.w d (τ + 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr h_le_hyp_8702
  have hT : S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d (τ + 1) ≠ 0 := mul_ne_zero hwa hwt
  have h_step_hyp_33248 : S.w d (D ((u 0 + u 3) / u 1)) < S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d (τ + 1) := by
    rw [h_step_hyp_22120, sq, mul_assoc, mul_comm (S.w d (artinGaloisDef_26 D (u 1 / u 3))) (S.w d (τ + 1))]
    calc S.w d (τ + 1) * (S.w d (τ + 1) * S.w d (artinGaloisDef_26 D (u 1 / u 3)))
        < 1 * (S.w d (τ + 1) * S.w d (artinGaloisDef_26 D (u 1 / u 3))) :=
          mul_lt_mul_of_pos_right hτ1 (zero_lt_iff.mpr (mul_ne_zero hwt hwa))
      _ = S.w d (τ + 1) * S.w d (artinGaloisDef_26 D (u 1 / u 3)) := one_mul _
  obtain ⟨hB1, val_fld_2436⟩ := CombinatoricsGraphNs444.combinatorics_graph_le_lem_1558 D (S.w d) (S.δ d) (S.ap d) (g := -1)
    (g' := u 3 / u 1) (h := (u 0 + u 3) / u 1) (neg_ne_zero.mpr one_ne_zero) hV polynomial_rings_eq_lem_496
  rw [neg_one_mul, ← neg_div] at hB1
  have h_le_hyp_4674 : S.w d (combinatoricsGraphDef_306 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) -
      combinatoricsGraphDef_306 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1)) ≤ S.w d (artinGaloisDef_26 D ((u 0 + u 3) / u 1)) := by
    have e : combinatoricsGraphDef_306 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) -
        combinatoricsGraphDef_306 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1) =
        (combinatoricsGraphDef_306 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) - combinatoricsGraphDef_306 D (S.δ d) (-1) ((u 0 + u 3) / u 1) -
          combinatoricsGraphDef_306 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1)) + combinatoricsGraphDef_306 D (S.δ d) (-1) ((u 0 + u 3) / u 1) := by
      ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hB1 val_fld_2436)
  have hdiff : S.w d ((u 0 + u 3) / u 1 * combinatoricsGraphDef_306 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1) -
      (u 0 + u 3) / u 1 * combinatoricsGraphDef_306 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) <
      S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d (τ + 1) := by
    rw [← mul_sub, map_mul, Valuation.map_sub_swap]
    refine lt_of_le_of_lt ?_ h_step_hyp_33248
    calc S.w d ((u 0 + u 3) / u 1) * S.w d (combinatoricsGraphDef_306 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) -
          combinatoricsGraphDef_306 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1))
        ≤ S.w d ((u 0 + u 3) / u 1) * S.w d (artinGaloisDef_26 D ((u 0 + u 3) / u 1)) :=
          by gcongr
      _ = S.w d (D ((u 0 + u 3) / u 1)) := by
          unfold artinGaloisDef_26
          rw [← map_mul]
          congr 1
          field_simp [h_ne_zero_hyp_410]
  have hsq : S.w d (((u 0 + u 3) / u 1 * combinatoricsGraphDef_306 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) ^ 2) =
      (S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 2 := by
    have h_step_hyp_3508 : S.w d (artinGaloisDef_26 D (u 1 / u 3) * D ((u 0 + u 3) / u 1)) =
        (S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 2 := by
      rw [map_mul, h_step_hyp_22120, mul_pow, sq, sq]; ac_rfl
    rw [← h_step_hyp_3508] at h_eq_hyp_1326 ⊢
    exact Valuation.map_eq_of_sub_lt _ h_eq_hyp_1326
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : S.w d ((u 0 + u 3) / u 1 * combinatoricsGraphDef_306 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) =
      S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d (τ + 1) := by
    rw [map_pow] at hsq
    have key : ∀ x y : Γ, x < y → x ^ 2 < y ^ 2 := fun x y h => by
      have hy : y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
      rw [sq, sq]
      calc x * x ≤ x * y := by gcongr
        _ < y * y := mul_lt_mul_of_pos_right h (zero_lt_iff.mpr hy)
    rcases lt_trichotomy (S.w d ((u 0 + u 3) / u 1 * combinatoricsGraphDef_306 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)))
      (S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d (τ + 1)) with h | h | h
    · exact absurd hsq (key _ _ h).ne
    · exact h
    · exact absurd hsq (key _ _ h).ne'
  rw [hG, map_mul, h_step_hyp_32490, mul_one, Valuation.map_eq_of_sub_lt _ (hdiff.trans_eq witt_subspace_prop_of_mvpoly_poly_lem_138.symm), witt_subspace_prop_of_mvpoly_poly_lem_138]

theorem CombinatoricsGraphNs444 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) {τ : F} (hτ : IsCombinatoricsGraphPropPred10 u S τ)
    (matrix_eq_zero_lem_168 : combinatoricsGraphDef_136 D S.polynomial_rings_lt_lem_158 S.δ0 u ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) (d : S.Dir)
    (hd : polynomial_rings_eq_lem_2 D (S.w d) (coreArithmeticDef_2112 2 u) < tensor_liouville_eq_lem D (S.w d) u) :
    MatrixLinearNs108 u S d ≤ 14 * IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D (S.w d) u) + 56 * polynomialRingsDef_1122 S τ d := by
  have hL := hS.1
  have hu : LevelSeven.CoreArithmeticOneNs D u := hS.2.1
  have hB := hS.2.2.1
  have hF0 := hS.2.2.2.1
  have hF := hS.2.2.2.2.1
  have IsConvexMeasureExistsPred82 := hS.2.2.2.2.2.2.1
  have hO := hS.2.2.2.2.2.2.2
  have hF' := combinatorics_graph_eq_lem_378 hS hτ d
  have h_norm_lt_hyp_26 := combinatorics_graph_le_lem_2274 hS hτ matrix_eq_zero_lem_168 d hd
  obtain ⟨ha0, h_eq_hyp_2388, h_le_hyp_8702, hτ1⟩ := hτ
  obtain ⟨val_fld_4070, h_tot_deg_le_hyp_6⟩ := combinatorics_graph_eq_lem_2044 S hO
  have hN : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have h_step_hyp_43548 : S.w d 2 < 1 := by
    have h : S.polynomial_rings_lt_lem_158 (2 : F) < S.polynomial_rings_lt_lem_158 1 := by rw [Valuation.map_one]; simpa using S.small
    simpa using combinatorics_graph_lt_lem_182 S h d
  have hsym := hL.2.1 K F D u hu (S.w d) (S.δ d) (q d) h_step_hyp_43548 (S.ap d) (hF d)
  have hu' := combinatorics_graph_prop_lem_1644 hu (Equiv.swap 1 3)
  have h_step_hyp_37800 := hL.2.1 K F D _ hu' (S.w d) (S.δ d) (q d) h_step_hyp_43548 (S.ap d) (hF d)
  have h_dvd_hyp_80 : ∀ i, S.w d ((u ∘ Equiv.swap 1 3) i) = S.w d (u 3) := fun i => h_tot_deg_le_hyp_6 d _
  have h_le_hyp_2318 : norm_le_lem (S.w d) (u ∘ Equiv.swap 1 3) = norm_le_lem (S.w d) u := by
    rw [combinatorics_graph_eq_lem_2172 _ _ _ h_dvd_hyp_80, combinatorics_graph_eq_lem_2172 _ _ _ (h_tot_deg_le_hyp_6 d)]
  have hep := combinatorics_graph_eq_lem_1652 D (S.w d) u (Equiv.swap 1 3) h_le_hyp_2318
  have h_step_hyp_31850 : coreArithmeticDef_2112 2 u = u ∘ Equiv.swap 1 3 := rfl
  rw [h_step_hyp_31850] at hd h_norm_lt_hyp_26
  have h_eq_hyp_1778 : PolynomialRingsNs1248 D (S.w d) (S.δ d) u = combinatoricsGraphDef_342 D (S.w d) (S.δ d) (u ∘ Equiv.swap 1 3) := by
    rw [← hsym.2.1 (Equiv.swap 1 3)]; exact h_step_hyp_37800.2.2 (by rw [hep]; exact hd)
  have h_le_hyp_11494 : (Equiv.swap (1 : Fin 4) 3) 0 = 0 := by decide
  have hσ1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  have h_mem_hyp_2798 : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  have h_step_hyp_47996 : MatrixLinearExpansionNs D (S.w d) (u ∘ Equiv.swap 1 3) := by
    refine ⟨by rw [hep]; exact hd, ?_, ?_⟩
    · simp only [Function.comp_apply, h_le_hyp_11494, hσ1]
      exact combinatorics_graph_lt_lem_182 S (by rw [val_fld_4070 3]; exact hO 0 3) d
    · simp only [Function.comp_apply, h_le_hyp_11494, hσ1, h_mem_hyp_2798]
      exact combinatorics_graph_lt_lem_182 S (by rw [val_fld_4070 1]; exact hO 0 3) d
  have hjs : prodDef_92 D (S.w d) (S.δ d) (u ∘ Equiv.swap 1 3) =
      S.w d (u 1 * combinatoricsGraphDef_558 D (S.δ d) (u ∘ Equiv.swap 1 3)) ^ 7 := by
    unfold LevelSeven.prodDef_92
    rw [if_pos h_step_hyp_47996, combinatorics_graph_eq_lem_2172 _ _ _ h_dvd_hyp_80, map_mul, map_pow, map_prod]
    simp only [h_dvd_hyp_80, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [map_mul, h_tot_deg_le_hyp_6 d 1, mul_pow, mul_right_comm, ← pow_add]
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) (u ∘ Equiv.swap 1 3) = 1 := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [combinatorics_graph_eq_lem_2172 _ _ _ h_dvd_hyp_80]
    simp only [h_dvd_hyp_80, max_self, min_self]
    exact div_self hN
  have h_le_hyp_11024 : ∀ E, E ≤ tensor_liouville_eq_lem D (S.w d) u →
      E ^ 6 * (S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 56 ≤ PolynomialRingsNs1248 D (S.w d) (S.δ d) u := by
    intro E hE
    rw [h_eq_hyp_1778]
    refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
    rw [mvpoly_poly_supp_mem_lem_114, one_mul, hep, hjs, ← pow_mul]
    exact mul_le_mul' (pow_le_pow_left' hE 6) (pow_le_pow_left' h_norm_lt_hyp_26 56)
  have h_lt_hyp_838 := combinatorics_graph_eq_lem_774 hu val_fld_4070 ⟨ha0, h_eq_hyp_2388, h_le_hyp_8702, hτ1⟩
  have h_step_hyp_53190 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u ^ 14 := by
    unfold LevelSeven.PolynomialRingsNs1248; rw [dif_neg IsConvexMeasureExistsPred82]; exact congrArg (· ^ 14) (max_eq_left matrix_eq_zero_lem_168)
  have hcont := hL.2.2.1 K F D u hu S q0 q hB hF0 hF d
  have h_ne_zero_hyp_376 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have h_step_hyp_21258 : matrixLinearDef_900 (PolynomialRingsNs1248 D (S.w d) (S.δ d) u) = 98 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3))) := by
    rw [hcont, h_step_hyp_53190, h_lt_hyp_838, ← pow_mul, (combinatorics_graph_eq_lem_5742 h_ne_zero_hyp_376 _).1]
    norm_num
  have h_step_hyp_13116 : PolynomialRingsNs1248 D (S.w d) (S.δ d) u ≠ 0 := hsym.1
  have h_ne_zero_hyp_160 : τ + 1 ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at hτ1; exact zero_ne_one hτ1
  have h_ne_zero_hyp_290 : τ ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at h_le_hyp_8702; exact zero_ne_one h_le_hyp_8702
  have hwa : S.w d (artinGaloisDef_26 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have hw1 : S.w d (τ + 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr h_ne_zero_hyp_160
  have hwt : S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).mpr h_ne_zero_hyp_290
  have h_step_hyp_34424 : matrixLinearDef_900 (S.w d (artinGaloisDef_26 D (u 1 / u 3))) = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 1 / u 3))) := S.size d _
  have h_step_hyp_13736 : matrixLinearDef_900 (S.w d (τ + 1)) = 0 := by rw [S.size, hτ1]; exact combinatorics_graph_ne_zero_lem_26.1
  have h_step_hyp_62946 : matrixLinearDef_900 (S.w d τ) = 0 := by rw [S.size, h_le_hyp_8702]; exact combinatorics_graph_ne_zero_lem_26.1
  show IsPolynomialRingsIffPred48 (PolynomialRingsNs1248 D (S.w d) (S.δ d) u) ≤ _
  unfold polynomialRingsDef_1122
  by_cases ht : 0 ≤ IsPolynomialRingsIffPred48 (S.w d τ)
  · have hE : S.w d (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 ≤ tensor_liouville_eq_lem D (S.w d) u := by
      rw [← combinatorics_graph_eq_lem_3510 D (S.w d) u _ hN (h_tot_deg_le_hyp_6 d) 1 3]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven.pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ (1, 3))
    have hC := h_le_hyp_11024 _ hE
    have h_ne_hyp_66 : (S.w d (artinGaloisDef_26 D (u 1 / u 3)) ^ 7) ^ 6 *
        (S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 56 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hwa)) (pow_ne_zero _ (mul_ne_zero hwa hw1))
    have hm := combinatorics_graph_eq_lem_1844 (pow_ne_zero 6 (pow_ne_zero 7 hwa))
      (pow_ne_zero 56 (mul_ne_zero hwa hw1))
    have p1 := combinatorics_graph_eq_lem_5742 (pow_ne_zero 7 hwa) 6
    have p2 := combinatorics_graph_eq_lem_5742 hwa 7
    have core_arithmetic_ne_zero_lem_70 := combinatorics_graph_eq_lem_5742 (mul_ne_zero hwa hw1) 56
    have log_sum_prod_exists_lem := combinatorics_graph_eq_lem_1844 hwa hw1
    have h_step_hyp_9412 : matrixLinearDef_900 ((S.w d (artinGaloisDef_26 D (u 1 / u 3)) ^ 7) ^ 6 *
        (S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 56) = matrixLinearDef_900 (PolynomialRingsNs1248 D (S.w d) (S.δ d) u) := by
      rw [h_step_hyp_21258, hm.1, p1.1, p2.1, core_arithmetic_ne_zero_lem_70.1, log_sum_prod_exists_lem.1, h_step_hyp_13736, h_step_hyp_34424]; push_cast; ring
    have matrix_linear_eq_lem_1488 := combinatorics_graph_le_lem_56 h_ne_hyp_66 h_step_hyp_13116 h_step_hyp_9412 hC
    rw [hm.2, p1.2, p2.2, core_arithmetic_ne_zero_lem_70.2, log_sum_prod_exists_lem.2] at matrix_linear_eq_lem_1488
    push_cast at matrix_linear_eq_lem_1488
    omega
  · rw [not_le] at ht
    have hgt : 1 < S.w d τ := by
      have h1 : (1 : Γ) ≤ S.w d τ := (combinatorics_graph_iff_lem_276 one_ne_zero hwt).mpr
        (Or.inr ⟨by rw [h_step_hyp_62946, combinatorics_graph_ne_zero_lem_26.1], by rw [combinatorics_graph_ne_zero_lem_26.2]; exact ht.le⟩)
      refine lt_of_le_of_ne h1 fun h => ?_
      rw [← h, combinatorics_graph_ne_zero_lem_26.2] at ht
      exact lt_irrefl _ ht
    have h_step_hyp_50416 : S.w d (τ + 1) = S.w d τ :=
      Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact hgt)
    have hc : S.w d (artinGaloisDef_26 D (u 2 / u 3)) = S.w d τ ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3)) := by
      rw [combinatorics_graph_eq_lem_2384 S (y := τ ^ 2 * artinGaloisDef_26 D (u 1 / u 3)) ?_ d, map_mul, map_pow]
      rw [map_mul, map_pow, h_le_hyp_8702, one_pow, one_mul]
      exact h_eq_hyp_2388
    have hE : (S.w d τ ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3))) ^ 7 ≤ tensor_liouville_eq_lem D (S.w d) u := by
      rw [← hc, ← combinatorics_graph_eq_lem_3510 D (S.w d) u _ hN (h_tot_deg_le_hyp_6 d) 2 3]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven.pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ (2, 3))
    have hC := h_le_hyp_11024 _ hE
    rw [h_step_hyp_50416] at hC
    have hx : S.w d τ ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero _ hwt) hwa
    have h_ne_hyp_66 : ((S.w d τ ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3))) ^ 7) ^ 6 *
        (S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d τ) ^ 56 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hx)) (pow_ne_zero _ (mul_ne_zero hwa hwt))
    have hm := combinatorics_graph_eq_lem_1844 (pow_ne_zero 6 (pow_ne_zero 7 hx))
      (pow_ne_zero 56 (mul_ne_zero hwa hwt))
    have p1 := combinatorics_graph_eq_lem_5742 (pow_ne_zero 7 hx) 6
    have p2 := combinatorics_graph_eq_lem_5742 hx 7
    have core_arithmetic_ne_zero_lem_70 := combinatorics_graph_eq_lem_5742 (mul_ne_zero hwa hwt) 56
    have log_sum_prod_exists_lem := combinatorics_graph_eq_lem_1844 hwa hwt
    have abelian_heights_eq_lem_2914 := combinatorics_graph_eq_lem_1844 (pow_ne_zero 2 hwt) hwa
    have matrix_linear_le_lem_512 := combinatorics_graph_eq_lem_5742 hwt 2
    have h_step_hyp_9412 : matrixLinearDef_900 (((S.w d τ ^ 2 * S.w d (artinGaloisDef_26 D (u 1 / u 3))) ^ 7) ^ 6 *
        (S.w d (artinGaloisDef_26 D (u 1 / u 3)) * S.w d τ) ^ 56) = matrixLinearDef_900 (PolynomialRingsNs1248 D (S.w d) (S.δ d) u) := by
      rw [h_step_hyp_21258, hm.1, p1.1, p2.1, core_arithmetic_ne_zero_lem_70.1, log_sum_prod_exists_lem.1, abelian_heights_eq_lem_2914.1, matrix_linear_le_lem_512.1, h_step_hyp_62946, h_step_hyp_34424]; push_cast; ring
    have matrix_linear_eq_lem_1488 := combinatorics_graph_le_lem_56 h_ne_hyp_66 h_step_hyp_13116 h_step_hyp_9412 hC
    rw [hm.2, p1.2, p2.2, core_arithmetic_ne_zero_lem_70.2, log_sum_prod_exists_lem.2, abelian_heights_eq_lem_2914.2, matrix_linear_le_lem_512.2] at matrix_linear_eq_lem_1488
    push_cast at matrix_linear_eq_lem_1488
    omega

theorem combinatorics_graph_lt_lem_238 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : matrixLinearDef_900 a < matrixLinearDef_900 b) : a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe]
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem combinatorics_graph_le_lem_424 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : matrixLinearDef_900 a = matrixLinearDef_900 b)
    (h2 : IsPolynomialRingsIffPred48 b ≤ IsPolynomialRingsIffPred48 a) : a ≤ b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero,
    WithZero.unzero_coe] at h1 h2
  rw [WithZero.coe_le_coe]
  rcases (neg_le_neg_iff.mp h2).lt_or_eq with h | h
  · exact (Prod.Lex.lt_iff.mpr (Or.inr ⟨h1, h⟩)).le
  · have : Multiplicative.toAdd x = Multiplicative.toAdd y := by
      apply ofLex.injective
      exact Prod.ext h1 h
    exact (Multiplicative.toAdd.injective this).le

theorem combinatorics_graph_eq_zero_lem_546 : matrixLinearDef_900 (1 : Γ) = 0 ∧ IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  constructor <;> rfl

theorem combinatorics_graph_lt_lem_432 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {x y : F} (h : S.polynomial_rings_lt_lem_158 x < S.polynomial_rings_lt_lem_158 y) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have hdy : S.w d y ≠ 0 := (S.w d).ne_zero_iff.mpr hy
  by_cases hx : x = 0
  · subst hx
    simpa [zero_lt_iff] using hdy
  have h0x : S.polynomial_rings_lt_lem_158 x ≠ 0 := S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hx
  have h_step_hyp_18096 : S.polynomial_rings_lt_lem_158 y ≠ 0 := S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hy
  apply combinatorics_graph_lt_lem_238 ((S.w d).ne_zero_iff.mpr hx) hdy
  rw [S.size, S.size]
  by_contra hle'
  have hle := not_lt.mp hle'
  rcases hle.lt_or_eq with hlt | heq
  · exact absurd h (not_lt.mpr (combinatorics_graph_lt_lem_238 h_step_hyp_18096 h0x hlt).le)
  · exact absurd h (not_lt.mpr (combinatorics_graph_le_lem_424 h_step_hyp_18096 h0x heq (by rw [S.prop_fld_810, S.prop_fld_810])))

theorem combinatorics_graph_eq_lem_1338 {F : Type} [Field F] (v : Valuation F Γ) {a b : F}
    (h : v (a + b) < v b) : v a = v b := by
  have := v.map_eq_of_sub_lt (y := a) (x := -b) (by rwa [sub_neg_eq_add, v.map_neg])
  rwa [v.map_neg] at this

theorem combinatorics_graph_eq_lem_126 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D x - artinGaloisDef_26 D y := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_3354 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) {U : Γ} (hU : U ≠ 0) (core_arithmetic_eq_lem_15176 : ∀ k, w (v k) = U)
    (a b : Fin 4) : Arithmetic2.LevelSeven.pp D w v a b = w (artinGaloisDef_26 D (v a / v b)) ^ 7 := by
  have hN : norm_le_lem w v = U := by
    unfold norm_le_lem
    simp only [core_arithmetic_eq_lem_15176]
    exact Finset.sup_const Finset.univ_nonempty U
  unfold Arithmetic2.LevelSeven.pp
  rw [hN, map_mul, map_mul, map_pow, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, sq, mul_div_cancel_left₀ _ (mul_ne_zero hU hU)]

theorem combinatorics_graph_lt_lem_498 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatrixLinearNs708 u S q0 q) {τ : F} (hτ : IsCombinatoricsGraphPropPred10 u S τ) (d : S.Dir) (i : Fin 3)
    (hd : polynomial_rings_eq_lem_2 D (S.w d) (coreArithmeticDef_2112 i u) < tensor_liouville_eq_lem D (S.w d) u) :
    0 < polynomialRingsDef_1122 S τ d := by
  by_contra hk'
  have hk := not_lt.mp hk'
  simp only [polynomialRingsDef_1122, max_le_iff] at hk
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  obtain ⟨h_ne_zero_hyp_1368, hR, h_le_hyp_8702, hτ1⟩ := hτ
  have coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0 := hu.ne
  set polynomial_rings_lt_lem_158 := S.polynomial_rings_lt_lem_158 with hw0
  set w := S.w d with hw
  set A := artinGaloisDef_26 D (u 1 / u 3) with h_step_hyp_60346
  set B := artinGaloisDef_26 D (u 2 / u 3) with h_step_hyp_21066
  set C := artinGaloisDef_26 D (u 0 / u 3) with h_step_hyp_33144
  have hN : ∀ i, polynomial_rings_lt_lem_158 (u i + u 3) < polynomial_rings_lt_lem_158 (u 3) := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun i => polynomial_rings_lt_lem_158 (u i)
    have h3 : polynomial_rings_lt_lem_158 (u 3) = polynomial_rings_lt_lem_158 (u k) := combinatorics_graph_eq_lem_1338 polynomial_rings_lt_lem_158 (by
      have := hO 3 k
      rwa [norm_le_lem, hk] at this)
    intro i
    have := hO i 3
    rwa [norm_le_lem, hk, ← h3] at this
  have prop_fld_1338 : ∀ i, w (u i) = w (u 3) := fun i =>
    combinatorics_graph_eq_lem_1338 w (combinatorics_graph_lt_lem_432 S d (hN i))
  have hU : w (u 3) ≠ 0 := w.ne_zero_iff.mpr (coeff_ne_zero_of_val_lem 3)
  have hrel : u 0 * C + u 1 * A + u 2 * B = 0 := by
    have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
      have := hu.eq
      rwa [Fin.sum_univ_four] at this
    have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
      rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
    have h_le_hyp_12454 : ∀ i, D (u i) = artinGaloisDef_26 D (u i) * u i := fun i => by
      unfold artinGaloisDef_26
      rw [div_mul_cancel₀ _ (coeff_ne_zero_of_val_lem i)]
    rw [h_step_hyp_60346, h_step_hyp_21066, h_step_hyp_33144, combinatorics_graph_eq_lem_126 D (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 3),
      combinatorics_graph_eq_lem_126 D (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3), combinatorics_graph_eq_lem_126 D (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)]
    linear_combination hD - h_le_hyp_12454 0 - h_le_hyp_12454 1 - h_le_hyp_12454 2 - h_le_hyp_12454 3 - artinGaloisDef_26 D (u 3) * hsum
  have hα : polynomial_rings_lt_lem_158 A ≠ 0 := polynomial_rings_lt_lem_158.ne_zero_iff.mpr h_ne_zero_hyp_1368
  have hτ2 : polynomial_rings_lt_lem_158 (τ ^ 2 * A) = polynomial_rings_lt_lem_158 A := by rw [map_mul, map_pow, h_le_hyp_8702, one_pow, one_mul]
  have hB0 : polynomial_rings_lt_lem_158 B = polynomial_rings_lt_lem_158 A := by
    rw [← hτ2]
    exact polynomial_rings_lt_lem_158.map_eq_of_sub_lt (by rwa [hτ2])
  have hε : ∀ i, polynomial_rings_lt_lem_158 ((u i + u 3) / u 3) < 1 := fun i => by
    rw [map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.mpr (polynomial_rings_lt_lem_158.ne_zero_iff.mpr (coeff_ne_zero_of_val_lem 3)))).mpr (hN i)
  have val_fld_3972 : A + B + C = (u 0 + u 3) / u 3 * C + (u 1 + u 3) / u 3 * A +
      (u 2 + u 3) / u 3 * B := by
    field_simp [coeff_ne_zero_of_val_lem 3]
    linear_combination -hrel
  have h_step_hyp_47216 : ∀ i X β, polynomial_rings_lt_lem_158 X ≤ β → β ≠ 0 → polynomial_rings_lt_lem_158 ((u i + u 3) / u 3 * X) < β := by
    intro i X β hX hβ
    rw [map_mul]
    calc polynomial_rings_lt_lem_158 ((u i + u 3) / u 3) * polynomial_rings_lt_lem_158 X ≤ polynomial_rings_lt_lem_158 ((u i + u 3) / u 3) * β := mul_le_mul_right hX _
      _ < β := mul_lt_of_lt_one_left (zero_lt_iff.mpr hβ) (hε i)
  have h_le_hyp_12038 : ∀ β, polynomial_rings_lt_lem_158 A ≤ β → polynomial_rings_lt_lem_158 C ≤ β → polynomial_rings_lt_lem_158 (A + B + C) < β := by
    intro β h_eq_hyp_5980 h_le_hyp_14370
    have hβ : β ≠ 0 := ne_bot_of_le_ne_bot hα h_eq_hyp_5980
    rw [val_fld_3972]
    refine lt_of_le_of_lt (polynomial_rings_lt_lem_158.map_add _ _) (max_lt (lt_of_le_of_lt (polynomial_rings_lt_lem_158.map_add _ _)
      (max_lt (h_step_hyp_47216 0 C β h_le_hyp_14370 hβ) (h_step_hyp_47216 1 A β h_eq_hyp_5980 hβ))) (h_step_hyp_47216 2 B β (hB0 ▸ h_eq_hyp_5980) hβ))
  have val_fld_5594 : polynomial_rings_lt_lem_158 C ≤ polynomial_rings_lt_lem_158 A := by
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 := h_le_hyp_12038 (polynomial_rings_lt_lem_158 C) hlt.le le_rfl
    have h2 : polynomial_rings_lt_lem_158 (A + B) < polynomial_rings_lt_lem_158 C :=
      lt_of_le_of_lt (polynomial_rings_lt_lem_158.map_add _ _) (max_lt hlt (hB0 ▸ hlt))
    have h3 : C = (A + B + C) - (A + B) := by ring
    have h4 := lt_of_le_of_lt (polynomial_rings_lt_lem_158.map_sub (A + B + C) (A + B)) (max_lt h1 h2)
    rw [← h3] at h4
    exact lt_irrefl _ h4
  have h_le_hyp_14510 : polynomial_rings_lt_lem_158 (C + (1 + τ ^ 2) * A) < polynomial_rings_lt_lem_158 A := by
    have h3 : C + (1 + τ ^ 2) * A = (A + B + C) - (B - τ ^ 2 * A) := by ring
    rw [h3]
    exact lt_of_le_of_lt (polynomial_rings_lt_lem_158.map_sub _ _) (max_lt (h_le_hyp_12038 _ le_rfl val_fld_5594) hR)
  have h_step_hyp_3828 : w τ = 1 := by
    have h_ne_zero_hyp_290 : τ ≠ 0 := by
      rintro rfl
      simp at h_le_hyp_8702
    apply le_antisymm
    · exact combinatorics_graph_le_lem_424 (w.ne_zero_iff.mpr h_ne_zero_hyp_290) one_ne_zero
        (by rw [hw, S.size, h_le_hyp_8702]) (by rw [combinatorics_graph_eq_zero_lem_546.2]; omega)
    · exact combinatorics_graph_le_lem_424 one_ne_zero (w.ne_zero_iff.mpr h_ne_zero_hyp_290)
        (by rw [hw, S.size, h_le_hyp_8702]) (by rw [combinatorics_graph_eq_zero_lem_546.2]; omega)
  have h_step_hyp_47034 : w (τ + 1) = 1 := by
    have hne1 : τ + 1 ≠ 0 := by
      intro h
      rw [h, map_zero] at hτ1
      exact zero_ne_one hτ1
    apply le_antisymm
    · calc w (τ + 1) ≤ max (w τ) (w 1) := w.map_add _ _
        _ = 1 := by rw [h_step_hyp_3828, map_one, max_self]
    · exact combinatorics_graph_le_lem_424 one_ne_zero (w.ne_zero_iff.mpr hne1)
        (by rw [hw, S.size, hτ1]) (by rw [combinatorics_graph_eq_zero_lem_546.2]; omega)
  have h_step_hyp_43548 : w 2 < 1 := by
    have h := combinatorics_graph_lt_lem_432 S d (x := 2) (y := 1) (by simpa using S.small)
    rwa [map_one] at h
  have hsq : w (1 + τ ^ 2) = 1 := by
    have h4 : w ((τ + 1) ^ 2) = 1 := by rw [map_pow, h_step_hyp_47034, one_pow]
    rw [← h4]
    apply w.map_eq_of_sub_lt
    have h3 : 1 + τ ^ 2 - (τ + 1) ^ 2 = -(2 * τ) := by ring
    rw [h3, w.map_neg, map_mul, h_step_hyp_3828, mul_one, h4]
    exact h_step_hyp_43548
  have hM : w A ≠ 0 := w.ne_zero_iff.mpr h_ne_zero_hyp_1368
  have h_step_hyp_16512 : w B = w A := by
    have h5 : w (τ ^ 2 * A) = w A := by rw [map_mul, map_pow, h_step_hyp_3828, one_pow, one_mul]
    rw [← h5]
    exact w.map_eq_of_sub_lt (by rw [h5]; exact combinatorics_graph_lt_lem_432 S d hR)
  have h_eq_hyp_7304 : w C = w A := by
    have h5 : w (-((1 + τ ^ 2) * A)) = w A := by rw [w.map_neg, map_mul, hsq, one_mul]
    rw [← h5]
    exact w.map_eq_of_sub_lt (by rw [h5, sub_neg_eq_add]; exact combinatorics_graph_lt_lem_432 S d h_le_hyp_14510)
  have hΔ : ∀ i, w (artinGaloisDef_26 D (u i / u 3)) ≤ w A := by
    intro i
    fin_cases i
    · exact h_eq_hyp_7304.le
    · exact le_rfl
    · exact h_step_hyp_16512.le
    · simp [artinGaloisDef_26, div_self (coeff_ne_zero_of_val_lem 3)]
  have core_arithmetic_eq_lem_7230 : ∀ a b, w (artinGaloisDef_26 D (u a / u b)) ≤ w A := by
    intro a b
    have core_arithmetic_eq_lem_23628 : artinGaloisDef_26 D (u a / u b) = artinGaloisDef_26 D (u a / u 3) - artinGaloisDef_26 D (u b / u 3) := by
      rw [combinatorics_graph_eq_lem_126 D (coeff_ne_zero_of_val_lem a) (coeff_ne_zero_of_val_lem b), combinatorics_graph_eq_lem_126 D (coeff_ne_zero_of_val_lem a) (coeff_ne_zero_of_val_lem 3),
        combinatorics_graph_eq_lem_126 D (coeff_ne_zero_of_val_lem b) (coeff_ne_zero_of_val_lem 3)]
      ring
    rw [core_arithmetic_eq_lem_23628]
    exact le_trans (w.map_sub _ _) (max_le (hΔ a) (hΔ b))
  have hep : Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w u ≤ w A ^ 7 := by
    unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    refine Finset.sup_le fun c _ => ?_
    rw [combinatorics_graph_eq_lem_3354 D w u hU prop_fld_1338]
    exact pow_le_pow_left' (core_arithmetic_eq_lem_7230 _ _) 7
  have h_step_hyp_31850 : ∀ k, w (coreArithmeticDef_2112 i u k) = w (u 3) := fun k => prop_fld_1338 _
  have hnn : w A ^ 7 ≤ Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 i u) := by
    unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
    rw [combinatorics_graph_eq_lem_3354 D w (coreArithmeticDef_2112 i u) hU h_step_hyp_31850, combinatorics_graph_eq_lem_3354 D w (coreArithmeticDef_2112 i u) hU h_step_hyp_31850]
    simp only [coreArithmeticDef_2112, Function.comp_apply]
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
    · have e2 : Equiv.swap (1 : Fin 4) (Fin.succ (0 : Fin 3)) 2 = 2 := by decide
      have matrix_linear_eq_lem_9940 : Equiv.swap (1 : Fin 4) (Fin.succ (0 : Fin 3)) 3 = 3 := by decide
      simp only [e2, matrix_linear_eq_lem_9940]
      exact le_max_of_le_right (pow_le_pow_left' h_step_hyp_16512.ge 7)
    · have e2 : Equiv.swap (1 : Fin 4) (Fin.succ (1 : Fin 3)) 2 = 1 := by decide
      have matrix_linear_eq_lem_9940 : Equiv.swap (1 : Fin 4) (Fin.succ (1 : Fin 3)) 3 = 3 := by decide
      simp only [e2, matrix_linear_eq_lem_9940]
      exact le_max_right _ _
    · have e0 : Equiv.swap (1 : Fin 4) (Fin.succ (2 : Fin 3)) 0 = 0 := by decide
      have e1 : Equiv.swap (1 : Fin 4) (Fin.succ (2 : Fin 3)) 1 = 3 := by decide
      simp only [e0, e1]
      exact le_max_of_le_left (pow_le_pow_left' h_eq_hyp_7304.ge 7)
  exact absurd hd (not_lt.mpr (le_trans hep hnn))

theorem combinatorics_graph_iff_lem_516 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 ∧ matrixLinearDef_900 (1 : Γ) = 0 := by
  constructor <;> simp [IsPolynomialRingsIffPred48, matrixLinearDef_900] <;> rfl

theorem combinatorics_graph_iff_lem_74 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ = matrixLinearDef_900 γ') :
    γ ≤ γ' ↔ IsPolynomialRingsIffPred48 γ' ≤ IsPolynomialRingsIffPred48 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h1 | ⟨_, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩

theorem combinatorics_graph_eq_zero_lem_46 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (τ : F) (hτ : S.polynomial_rings_lt_lem_158 τ = 1) (hτ1 : S.polynomial_rings_lt_lem_158 (τ + 1) = 1) (d : S.Dir) :
    (0 < IsPolynomialRingsIffPred48 (S.w d τ) → IsPolynomialRingsIffPred48 (S.w d (τ + 1)) = 0) ∧
    (IsPolynomialRingsIffPred48 (S.w d τ) < 0 → IsPolynomialRingsIffPred48 (S.w d (τ + 1)) = IsPolynomialRingsIffPred48 (S.w d τ)) ∧
    (IsPolynomialRingsIffPred48 (S.w d τ) = 0 → 0 ≤ IsPolynomialRingsIffPred48 (S.w d (τ + 1))) := by
  obtain ⟨matrix_linear_le_lem_2040, -⟩ := combinatorics_graph_iff_lem_516
  have n0 : τ ≠ 0 := by
    rintro rfl
    simp at hτ
  have n1 : τ + 1 ≠ 0 := by
    intro h
    rw [h] at hτ1
    simp at hτ1
  have a0 : S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).2 n0
  have a1 : S.w d (τ + 1) ≠ 0 := (Valuation.ne_zero_iff _).2 n1
  have e1 : S.w d 1 = 1 := Valuation.map_one _
  have convexMeasureDef_642 : matrixLinearDef_900 (S.w d τ) = matrixLinearDef_900 1 := by rw [S.size, hτ]
  have l1 : matrixLinearDef_900 (S.w d (τ + 1)) = matrixLinearDef_900 1 := by rw [S.size, hτ1]
  have c0 := combinatorics_graph_iff_lem_74 a0 one_ne_zero convexMeasureDef_642
  have h_ne_zero_hyp_170 := combinatorics_graph_iff_lem_74 one_ne_zero a0 convexMeasureDef_642.symm
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hlt : S.w d τ < S.w d 1 := by
      rw [e1]
      refine lt_of_le_of_ne (c0.2 (by omega)) (fun e => ?_)
      rw [e] at h
      omega
    rw [Valuation.map_add_eq_of_lt_right _ hlt, e1, matrix_linear_le_lem_2040]
  · have hlt : S.w d 1 < S.w d τ := by
      rw [e1]
      refine lt_of_le_of_ne (h_ne_zero_hyp_170.2 (by omega)) (fun e => ?_)
      rw [← e] at h
      omega
    rw [Valuation.map_add_eq_of_lt_left _ hlt]
  · have hle : S.w d (τ + 1) ≤ 1 := Valuation.map_add_le _ (c0.2 (by omega)) e1.le
    have := (combinatorics_graph_iff_lem_74 a1 one_ne_zero l1).1 hle
    omega

theorem combinatorics_graph_eq_lem_3780 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (a τ : F) (hτ : S.polynomial_rings_lt_lem_158 τ = 1) (hτ1 : S.polynomial_rings_lt_lem_158 (τ + 1) = 1) (d : S.Dir) :
    98 * (IsPolynomialRingsIffPred48 (S.w d a) + 2 * min 0 (IsPolynomialRingsIffPred48 (S.w d τ))) + 56 * polynomialRingsDef_1122 S τ d =
        98 * IsPolynomialRingsIffPred48 (S.w d a) + 56 * IsPolynomialRingsIffPred48 (S.w d τ) + 56 * IsPolynomialRingsIffPred48 (S.w d (τ + 1)) -
          28 * max 0 (-IsPolynomialRingsIffPred48 (S.w d τ)) ∧
      polynomialRingsDef_1122 S τ d = IsPolynomialRingsIffPred48 (S.w d τ) + IsPolynomialRingsIffPred48 (S.w d (τ + 1)) + 3 * max 0 (-IsPolynomialRingsIffPred48 (S.w d τ)) ∧
      0 ≤ polynomialRingsDef_1122 S τ d := by
  obtain ⟨h1, h2, h3⟩ := combinatorics_graph_eq_zero_lem_46 S τ hτ hτ1 d
  simp only [polynomialRingsDef_1122]
  omega

theorem supp_sum_eq_zero_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (a τ : F) (hτ : S.polynomial_rings_lt_lem_158 τ = 1) (hτ1 : S.polynomial_rings_lt_lem_158 (τ + 1) = 1) :
    (Function.support fun d => 98 * (IsPolynomialRingsIffPred48 (S.w d a) + 2 * min 0 (IsPolynomialRingsIffPred48 (S.w d τ))) + 56 * polynomialRingsDef_1122 S τ d).Finite ∧
    ∑ᶠ d, (98 * (IsPolynomialRingsIffPred48 (S.w d a) + 2 * min 0 (IsPolynomialRingsIffPred48 (S.w d τ))) + 56 * polynomialRingsDef_1122 S τ d) ≤ 0 ∧
    (∑ᶠ d, (98 * (IsPolynomialRingsIffPred48 (S.w d a) + 2 * min 0 (IsPolynomialRingsIffPred48 (S.w d τ))) + 56 * polynomialRingsDef_1122 S τ d) = 0 →
      ∀ d, polynomialRingsDef_1122 S τ d = 0) := by
  have hT : ({d | IsPolynomialRingsIffPred48 (S.w d a) ≠ 0} ∪ {d | IsPolynomialRingsIffPred48 (S.w d τ) ≠ 0} ∪
      {d | IsPolynomialRingsIffPred48 (S.w d (τ + 1)) ≠ 0}).Finite := ((S.fin a).union (S.fin τ)).union (S.fin _)
  have key := combinatorics_graph_eq_lem_3780 S a τ hτ hτ1
  have out : ∀ d, d ∉ hT.toFinset → IsPolynomialRingsIffPred48 (S.w d a) = 0 ∧ IsPolynomialRingsIffPred48 (S.w d τ) = 0 ∧
      IsPolynomialRingsIffPred48 (S.w d (τ + 1)) = 0 := by
    intro d hd
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hd
    exact ⟨hd.1.1, hd.1.2, hd.2⟩
  have sub : ∀ g : S.Dir → ℤ, (∀ d, IsPolynomialRingsIffPred48 (S.w d a) = 0 → IsPolynomialRingsIffPred48 (S.w d τ) = 0 →
      IsPolynomialRingsIffPred48 (S.w d (τ + 1)) = 0 → g d = 0) → ∑ᶠ d, g d = ∑ d ∈ hT.toFinset, g d := by
    intro g hg
    refine finsum_eq_sum_of_support_subset g (fun d hd => ?_)
    by_contra hn
    obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := out d hn
    exact hd (hg d e1 e2 matrix_linear_eq_lem_9940)
  have polynomialRingsDef_692 : ∑ d ∈ hT.toFinset, IsPolynomialRingsIffPred48 (S.w d a) = 0 := by
    rw [← sub _ fun d h _ _ => h]
    exact S.sum a
  have st : ∑ d ∈ hT.toFinset, IsPolynomialRingsIffPred48 (S.w d τ) = 0 := by
    rw [← sub _ fun d _ h _ => h]
    exact S.sum τ
  have artin_galois_exists_lem_102 : ∑ d ∈ hT.toFinset, IsPolynomialRingsIffPred48 (S.w d (τ + 1)) = 0 := by
    rw [← sub _ fun d _ _ h => h]
    exact S.sum (τ + 1)
  have hm : 0 ≤ ∑ d ∈ hT.toFinset, max 0 (-IsPolynomialRingsIffPred48 (S.w d τ)) :=
    Finset.sum_nonneg fun d _ => le_max_left _ _
  have hf : ∑ᶠ d, (98 * (IsPolynomialRingsIffPred48 (S.w d a) + 2 * min 0 (IsPolynomialRingsIffPred48 (S.w d τ))) + 56 * polynomialRingsDef_1122 S τ d) =
      -28 * ∑ d ∈ hT.toFinset, max 0 (-IsPolynomialRingsIffPred48 (S.w d τ)) := by
    rw [sub]
    · rw [Finset.sum_congr rfl fun d _ => (key d).1]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, polynomialRingsDef_692, st, artin_galois_exists_lem_102]
      ring
    · intro d h1 h2 h3
      have := key d
      omega
  have hk : ∑ d ∈ hT.toFinset, polynomialRingsDef_1122 S τ d = 3 * ∑ d ∈ hT.toFinset, max 0 (-IsPolynomialRingsIffPred48 (S.w d τ)) := by
    rw [Finset.sum_congr rfl fun d _ => (key d).2.1]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, st, artin_galois_exists_lem_102]
    ring
  refine ⟨?_, ?_, fun h0 d => ?_⟩
  · refine hT.subset fun d hd => ?_
    by_contra hn
    have hn' : d ∉ hT.toFinset := by simpa using hn
    obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := out d hn'
    have := key d
    exact hd (by simp only; omega)
  · rw [hf]
    omega
  · by_cases hd : d ∈ hT.toFinset
    · have hs : ∑ d ∈ hT.toFinset, polynomialRingsDef_1122 S τ d = 0 := by
        rw [hf] at h0
        omega
      exact (Finset.sum_eq_zero_iff_of_nonneg fun d _ => (key d).2.2).1 hs d hd
    · obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := out d hd
      have := key d
      omega

end CombinatoricsGraphNs752

theorem CombinatoricsGraphNs752 : IsWittSubspaceEqPred370 := by
  intro hL K F _ _ _ _ _ D u hu S q0 q hB hF0 hF h_le_hyp_4390 IsConvexMeasureExistsPred82 hO
  have hS : CombinatoricsGraphNs752.MatrixLinearNs708 u S q0 q := ⟨hL, hu, hB, hF0, hF, h_le_hyp_4390, IsConvexMeasureExistsPred82, hO⟩
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have hA := CombinatoricsGraphNs752.combinatorics_graph_lt_lem_512 hS
  obtain ⟨hP, X, hX, hn⟩ := CombinatoricsGraphNs752.combinatorics_graph_lt_lem_688 D u S.polynomial_rings_lt_lem_158 S.δ0 q0 hL hu h2 S.matrix_linear_eq_lem_1908 hF0 hO
  have hC := CombinatoricsGraphNs752.combinatorics_graph_le_lem_214 D u S.polynomial_rings_lt_lem_158 S.δ0 q0 hL hu h2 S.matrix_linear_eq_lem_1908 hF0 hO
  obtain ⟨matrix_eq_zero_lem_168, hH⟩ := CombinatoricsGraphNs752.combinatorics_graph_le_lem_1598 S.polynomial_rings_lt_lem_158 _ X _ _ _ _ hP hX hn hC hA
  have hτ := CombinatoricsGraphNs752.combinatorics_graph_prop_lem_946 hS X hX hH
  obtain ⟨hfin, hsum, witt_subspace_eq_zero_lem_174⟩ := CombinatoricsGraphNs752.supp_sum_eq_zero_lem_4 S (artinGaloisDef_26 D (u 1 / u 3)) (X / artinGaloisDef_26 D (u 1 / u 3))
    hτ.2.2.1 hτ.2.2.2
  have core_arithmetic_exists_lem_758 : ∀ d, 0 ≤ CombinatoricsGraphNs752.polynomialRingsDef_1122 S (X / artinGaloisDef_26 D (u 1 / u 3)) d :=
    fun d => le_max_of_le_left (le_max_left _ _)
  have h_step_hyp_49996 : ∀ d, MatrixLinearNs108 u S d ≤ 98 * (IsPolynomialRingsIffPred48 (S.w d (artinGaloisDef_26 D (u 1 / u 3))) +
      2 * min 0 (IsPolynomialRingsIffPred48 (S.w d (X / artinGaloisDef_26 D (u 1 / u 3))))) +
      56 * CombinatoricsGraphNs752.polynomialRingsDef_1122 S (X / artinGaloisDef_26 D (u 1 / u 3)) d := by
    intro d
    have e := CombinatoricsGraphNs752.combinatorics_graph_eq_lem_378 hS hτ d
    have k := core_arithmetic_exists_lem_758 d
    by_cases hz : IsCombinatoricsGraphExistsPred20 D (S.w d) u
    · obtain ⟨i, hi⟩ := hz
      fin_cases i
      · have := CombinatoricsGraphNs752.combinatorics_graph_le_lem_942 hS hτ matrix_eq_zero_lem_168 d hi
        omega
      · have := CombinatoricsGraphNs752.combinatorics_graph_le_lem_1042 hS hτ matrix_eq_zero_lem_168 d hi
        omega
      · have := CombinatoricsGraphNs752.CombinatoricsGraphNs444 hS hτ matrix_eq_zero_lem_168 d hi
        omega
    · have := CombinatoricsGraphNs752.combinatorics_graph_le_lem_1520 hS matrix_eq_zero_lem_168 d hz
      omega
  refine ⟨⟨_, hfin, h_step_hyp_49996, hsum⟩, fun matrix_linear_exists_of_mvpoly_poly_lem_80 d hz => ?_⟩
  have core_arithmetic_eq_zero_lem_46 : ∀ d, 0 ≤ 98 * (IsPolynomialRingsIffPred48 (S.w d (artinGaloisDef_26 D (u 1 / u 3))) +
      2 * min 0 (IsPolynomialRingsIffPred48 (S.w d (X / artinGaloisDef_26 D (u 1 / u 3))))) +
      56 * CombinatoricsGraphNs752.polynomialRingsDef_1122 S (X / artinGaloisDef_26 D (u 1 / u 3)) d :=
    fun d => (matrix_linear_exists_of_mvpoly_poly_lem_80 d) ▸ h_step_hyp_49996 d
  have h0 := witt_subspace_eq_zero_lem_174 (le_antisymm hsum (finsum_nonneg core_arithmetic_eq_zero_lem_46)) d
  obtain ⟨i, hi⟩ := hz
  have := CombinatoricsGraphNs752.combinatorics_graph_lt_lem_498 hS hτ d i hi
  omega

end Arithmetic2.LevelSeven

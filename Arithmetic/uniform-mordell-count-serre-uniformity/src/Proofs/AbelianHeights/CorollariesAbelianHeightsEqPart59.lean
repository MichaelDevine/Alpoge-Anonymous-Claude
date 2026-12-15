module
public import Proofs.AbelianHeights.CorollariesPrimeCoeffLe
public import Proofs.AbelianHeights.CorollariesFamilyAbelianHeightsFamily
public import Proofs.CombinatoricsGraph.CorollariesCoeffEq720

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve Filter Topology
open scoped Classical
open CombinatoricsGraphNs892

private theorem abelian_heights_eq_zero_lem_204 {K : Type} [CommRing K] (j₀ : ℤ) (t : K) :
    (abelianHeightsDef_358 j₀ t).a₁ = 0 ∧ (abelianHeightsDef_358 j₀ t).a₂ = 0 ∧ (abelianHeightsDef_358 j₀ t).a₃ = 0 := by
  unfold abelianHeightsDef_358
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private theorem abelian_heights_eq_lem_1460 {K : Type} [CommRing K] {W : WeierstrassCurve K} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) : W.Δ = -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈, h₁, h₂, h₃]
  ring

private theorem abelian_heights_eq_lem_1048 {K : Type} [CommRing K] {W : WeierstrassCurve K} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) : W.c₄ = -48 * W.a₄ := by
  simp only [c₄, b₂, b₄, h₁, h₂, h₃]
  ring

private def sumProdDef_14 {R : Type} [CommRing R] (a b : R) (x : ℕ → R) (e : R) (p : ℕ) : R :=
  (-48 * a + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + 2 * a)) ^ 3 *
    (∏ k ∈ Finset.Ico 1 p, (4 * (x k ^ 3 + a * x k + b))) ^ 2 * e ^ p

private theorem abelian_heights_eq_lem_2762 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b : R) (x : ℕ → R) (e : R) (p : ℕ) :
    φ (sumProdDef_14 a b x e p) = sumProdDef_14 (φ a) (φ b) (fun k ↦ φ (x k)) (φ e) p := by
  simp [sumProdDef_14, map_sum, map_prod, map_ofNat]

private theorem abelian_heights_eq_lem_412 {K : Type} [Field K] {W : WeierstrassCurve K} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {p : ℕ} (hp : 1 ≤ p) (T : W.toAffine.Point) :
    abelianHeightsDef_226 W p T = sumProdDef_14 W.a₄ W.a₆ (fun k ↦ (k • T).xRep 0) W.Δ⁻¹ p := by
  have hb₂ : W.b₂ = 0 := by simp [b₂, h₁, h₂]
  have h_ne_zero_hyp_388 : W.b₄ = 2 * W.a₄ := by simp [b₄, h₁, h₃]
  have h_eq_hyp_7738 : W.b₆ = 4 * W.a₆ := by simp [b₆, h₃]
  have hs : ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄) =
      ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + 2 * W.a₄) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hb₂, h_ne_zero_hyp_388]; ring
  have hq : ∏ k ∈ Finset.Ico 1 p, twoCubic W ((k • T).xRep 0) =
      ∏ k ∈ Finset.Ico 1 p, (4 * ((k • T).xRep 0 ^ 3 + W.a₄ * (k • T).xRep 0 + W.a₆)) :=
    Finset.prod_congr rfl fun k _ ↦ by simp only [twoCubic, hb₂, h_ne_zero_hyp_388, h_eq_hyp_7738]; ring
  rw [abelianHeightsDef_226, abelianHeightsDef_502, hs, hq, abelian_heights_eq_lem_1048 h₁ h₂ h₃, sumProdDef_14, mul_div_assoc, div_div,
    ← pow_succ, Nat.sub_add_cancel hp, div_eq_mul_inv, ← inv_pow, mul_assoc]

private def abelianHeightsDef_228 {R : Type} [CommRing R] (a b x₁ x₂ : R) : R :=
  x₂ * (4 * (x₁ ^ 3 + a * x₁ + b)) - (x₁ ^ 4 - 2 * a * x₁ ^ 2 - 8 * b * x₁ + a ^ 2)

private def abelianHeightsDef_164 {R : Type} [CommRing R] (a b u v w z : R) : R :=
  (w + z) * (u - v) ^ 2 - (2 * (u ^ 3 + v ^ 3 + a * (u + v) + 2 * b) - 2 * (u + v) * (u - v) ^ 2)

private theorem abelian_heights_eq_lem_386 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b x₁ x₂ : R) : φ (abelianHeightsDef_228 a b x₁ x₂) = abelianHeightsDef_228 (φ a) (φ b) (φ x₁) (φ x₂) := by
  simp [abelianHeightsDef_228, map_ofNat]

private theorem abelian_heights_eq_lem_2496 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b u v w z : R) :
    φ (abelianHeightsDef_164 a b u v w z) = abelianHeightsDef_164 (φ a) (φ b) (φ u) (φ v) (φ w) (φ z) := by
  simp [abelianHeightsDef_164, map_ofNat]

private theorem abelian_heights_ne_zero_lem_24 {F : Type} [Field F] {W : WeierstrassCurve F} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : P.xRep 0 ≠ Q.xRep 0) :
    P + Q ≠ 0 ∧ abelianHeightsDef_164 W.a₄ W.a₆ (P.xRep 0) (Q.xRep 0) ((P + Q).xRep 0) ((P - Q).xRep 0) = 0 := by
  classical
  rcases P with _ | ⟨x₁, y₁, hP'⟩
  · exact (hP rfl).elim
  rcases Q with _ | ⟨x₂, y₂, hQ'⟩
  · exact (hQ rfl).elim
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
  refine ⟨by rw [Affine.Point.add_of_X_ne hx]; exact Affine.Point.some_ne_zero _, ?_⟩
  rw [Affine.Point.xRep_add_of_X_ne hP' hQ' hx, Affine.Point.xRep_sub_of_X_ne hP' hQ' hx]
  have e₁ := (W.toAffine.equation_iff x₁ y₁).1 hP'.1
  have e₂ := (W.toAffine.equation_iff x₂ y₂).1 hQ'.1
  have hd : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 hx)
  simp only [Matrix.cons_val_zero, abelianHeightsDef_164]
  rw [← add_div, div_mul_cancel₀ _ hd]
  simp only [h₁, h₂, h₃] at e₁ e₂ ⊢
  linear_combination 2 * e₁ + 2 * e₂

private theorem abelian_heights_ne_zero_lem_272 {F : Type} [Field F] {W : WeierstrassCurve F} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h2 : (2 : F) ≠ 0) {x y : F}
    (h : W.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    2 • Affine.Point.some x y h ≠ 0 ∧
      abelianHeightsDef_228 W.a₄ W.a₆ x ((2 • Affine.Point.some x y h).xRep 0) = 0 := by
  classical
  have coeff_ne_zero_of_val_lem : y ≠ W.toAffine.negY x y := by
    simp only [Affine.negY, h₁, h₃, zero_mul, sub_zero]
    intro e
    apply hy
    have h_step_hyp_55360 : 2 * y = 0 := by linear_combination e
    exact (mul_eq_zero.1 h_step_hyp_55360).resolve_left h2
  have e := (W.toAffine.equation_iff x y).1 h.1
  simp only [h₁, h₃, h₂] at e
  have hc : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 4 * (x ^ 3 + W.a₄ * x + W.a₆) := by
    simp only [b₂, b₄, b₆, h₁, h₂, h₃]
    ring
  have hc0 : 4 * (x ^ 3 + W.a₄ * x + W.a₆) ≠ 0 := by
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    refine mul_ne_zero h4 ?_
    intro h0
    apply hy
    have : y ^ 2 = 0 := by linear_combination e + h0
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  rw [two_nsmul]
  refine ⟨by rw [Affine.Point.add_self_of_Y_ne coeff_ne_zero_of_val_lem]; exact Affine.Point.some_ne_zero _, ?_⟩
  rw [Affine.Point.xRep_add_self_of_Y_ne h coeff_ne_zero_of_val_lem]
  simp only [Matrix.cons_val_zero, abelianHeightsDef_228]
  rw [hc, div_mul_cancel₀ _ hc0]
  simp only [b₄, b₆, b₈, h₁, h₂, h₃]
  ring

private theorem abelian_heights_eq_lem_784 {F : Type} [Field F] {W : WeierstrassCurve F}
    {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P.xRep = Q.xRep := by
  rcases P with _ | ⟨x₁, y₁, hP'⟩
  · exact (hP rfl).elim
  rcases Q with _ | ⟨x₂, y₂, hQ'⟩
  · exact (hQ rfl).elim
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h ⊢
  rw [h]

private theorem abelian_heights_ne_lem_8 {F : Type} [Field F] {W : WeierstrassCurve F} {P : W.toAffine.Point}
    {p k : ℕ} (hP : addOrderOf P = p) (hk : 2 ≤ k) (hkp : k + 2 ≤ p) :
    (k • P).xRep 0 ≠ P.xRep 0 := by
  intro h
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at hP
    omega
  have primeZmodDef_58 : k • P ≠ 0 :=
    nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  rcases (Affine.Point.xRep_eq_xRep_iff.1 (abelian_heights_eq_lem_784 primeZmodDef_58 hP0 h)) with h' | h'
  · have : (k - 1) • P = 0 := by
      have : k • P = (k - 1) • P + P := by
        rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
      rw [this] at h'
      simpa using h'
    have hd := addOrderOf_dvd_of_nsmul_eq_zero this
    rw [hP] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  · have : (k + 1) • P = 0 := by rw [succ_nsmul, h', neg_add_cancel]
    have hd := addOrderOf_dvd_of_nsmul_eq_zero this
    rw [hP] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega

private theorem abelian_heights_eq_of_prime_lem_28 {W : WeierstrassCurve ℂ} (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0)
    (h₃ : W.a₃ = 0) {p : ℕ} (hp : p.Prime) (prop_fld_1748 : 5 ≤ p) (x : ℕ → ℂ) {y : ℂ}
    (hS : W.toAffine.Nonsingular (x 1) y) (hy : y ≠ 0)
    (hd : abelianHeightsDef_228 W.a₄ W.a₆ (x 1) (x 2) = 0)
    (hs : ∀ k ∈ Finset.Icc 2 (p - 2), abelianHeightsDef_164 W.a₄ W.a₆ (x k) (x 1) (x (k + 1)) (x (k - 1)) = 0)
    (coeff_ne_zero_of_val_lem : ∀ k ∈ Finset.Icc 2 (p - 2), x k ≠ x 1) (hlast : x (p - 1) = x 1) :
    addOrderOf (Affine.Point.some _ _ hS) = p ∧
      ∀ k, 0 < k → k < p → (k • Affine.Point.some _ _ hS).xRep 0 = x k := by
  have := Fact.mk hp
  set S := Affine.Point.some _ _ hS with h_step_hyp_43226
  have hS0 : S ≠ 0 := Affine.Point.some_ne_zero _
  have h_sum_hyp_82 : S.xRep 0 = x 1 := by simp [h_step_hyp_43226]
  have key : ∀ k, 1 ≤ k → k + 1 ≤ p - 1 → (k • S ≠ 0 ∧ (k • S).xRep 0 = x k) ∧
      ((k + 1) • S ≠ 0 ∧ ((k + 1) • S).xRep 0 = x (k + 1)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      refine ⟨⟨by simpa using hS0, by simp [h_sum_hyp_82]⟩, ?_⟩
      obtain ⟨h_step_hyp_6958, h_step_hyp_20084⟩ := abelian_heights_ne_zero_lem_272 h₁ h₂ h₃ two_ne_zero hS hy
      refine ⟨h_step_hyp_6958, ?_⟩
      have e := (W.toAffine.equation_iff (x 1) y).1 hS.1
      simp only [h₁, h₂, h₃] at e
      have hc0 : 4 * (x 1 ^ 3 + W.a₄ * x 1 + W.a₆) ≠ 0 := by
        refine mul_ne_zero (by norm_num) ?_
        intro h0
        apply hy
        have : y ^ 2 = 0 := by linear_combination e + h0
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      simp only [abelianHeightsDef_228] at hd h_step_hyp_20084
      have : ((2 • S).xRep 0 - x 2) * (4 * (x 1 ^ 3 + W.a₄ * x 1 + W.a₆)) = 0 := by
        linear_combination h_step_hyp_20084 - hd
      simpa [sub_eq_zero] using (mul_eq_zero.1 this).resolve_right hc0
    | succ k hk ih =>
      intro hk'
      obtain ⟨⟨core_arithmetic_exists_lem_758, hkx⟩, ⟨h_le_hyp_6414, h_step_hyp_32642⟩⟩ := ih (by omega)
      refine ⟨⟨h_le_hyp_6414, h_step_hyp_32642⟩, ?_⟩
      have hmem : k + 1 ∈ Finset.Icc 2 (p - 2) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have h_step_hyp_18298 : ((k + 1) • S).xRep 0 ≠ S.xRep 0 := by rw [h_step_hyp_32642, h_sum_hyp_82]; exact coeff_ne_zero_of_val_lem _ hmem
      obtain ⟨h_step_hyp_1454, hsum⟩ := abelian_heights_ne_zero_lem_24 h₁ h₂ h₃ h_le_hyp_6414 hS0 h_step_hyp_18298
      have matrix_linear_le_lem_250 : (k + 1) • S + S = (k + 1 + 1) • S := (succ_nsmul S (k + 1)).symm
      have hsub : (k + 1) • S - S = k • S := by rw [succ_nsmul, add_sub_cancel_right]
      rw [matrix_linear_le_lem_250, hsub, h_step_hyp_32642, h_sum_hyp_82, hkx] at hsum
      rw [matrix_linear_le_lem_250] at h_step_hyp_1454
      refine ⟨h_step_hyp_1454, ?_⟩
      have h' := hs _ hmem
      simp only [Nat.add_sub_cancel] at h'
      simp only [abelianHeightsDef_164] at hsum h'
      have has_deriv_eq_lem_62 : (x (k + 1) - x 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 (coeff_ne_zero_of_val_lem _ hmem))
      have : (((k + 1 + 1) • S).xRep 0 - x (k + 1 + 1)) * (x (k + 1) - x 1) ^ 2 = 0 := by
        linear_combination hsum - h'
      simpa [sub_eq_zero] using (mul_eq_zero.1 this).resolve_right has_deriv_eq_lem_62
  have core_arithmetic_eq_lem_7230 : ∀ k, 0 < k → k < p → k • S ≠ 0 ∧ (k • S).xRep 0 = x k := by
    intro k hk hkp
    by_cases core_arithmetic_eq_lem_1694 : k + 1 ≤ p - 1
    · exact (key k hk core_arithmetic_eq_lem_1694).1
    · have h := (key (p - 2) (by omega) (by omega)).2
      have hk' : p - 2 + 1 = k := by omega
      rw [hk'] at h
      exact h
  refine ⟨?_, fun k hk hkp ↦ (core_arithmetic_eq_lem_7230 k hk hkp).2⟩
  obtain ⟨h_ne_zero_hyp_608, h_step_hyp_15620⟩ := core_arithmetic_eq_lem_7230 (p - 1) (by omega) (by omega)
  have hxr : ((p - 1) • S).xRep = S.xRep :=
    abelian_heights_eq_lem_784 h_ne_zero_hyp_608 hS0 (by rw [h_step_hyp_15620, hlast, h_sum_hyp_82])
  have hsplit : (p - 1) • S = (p - 2) • S + S := by
    rw [← succ_nsmul]
    congr 1
    omega
  have hpS : p • S = 0 := by
    rcases Affine.Point.xRep_eq_xRep_iff.1 hxr with h | h
    · exfalso
      rw [hsplit, add_eq_right] at h
      exact (core_arithmetic_eq_lem_7230 (p - 2) (by omega) (by omega)).1 h
    · have : p • S = (p - 1) • S + S := by
        rw [← succ_nsmul]
        congr 1
        omega
      rw [this, h, neg_add_cancel]
  exact addOrderOf_eq_prime hpS hS0

private noncomputable def abelianHeightsDef_124 (j₀ : ℤ) : combinatoricsGraphDef_596 :=
  if j₀ = 1728 then -27 else -27 * combinatoricsGraphDef_122

private noncomputable def abelianHeightsDef_390 (j₀ : ℤ) : combinatoricsGraphDef_596 :=
  if j₀ = 1728 then -54 * combinatoricsGraphDef_122 else -54

private theorem abelian_heights_eq_lem_724 (t : ℂ) : combinatoricsGraphDef_296 t combinatoricsGraphDef_122 = t := rfl

private theorem abelian_heights_eq_lem_2116 (j₀ : ℤ) (t : ℂ) :
    combinatoricsGraphDef_296 t (abelianHeightsDef_124 j₀) = (abelianHeightsDef_358 j₀ t).a₄ := by
  unfold abelianHeightsDef_124 abelianHeightsDef_358
  split_ifs <;> simp [abelian_heights_eq_lem_724, map_ofNat]

private theorem abelian_heights_eq_lem_916 (j₀ : ℤ) (t : ℂ) :
    combinatoricsGraphDef_296 t (abelianHeightsDef_390 j₀) = (abelianHeightsDef_358 j₀ t).a₆ := by
  unfold abelianHeightsDef_390 abelianHeightsDef_358
  split_ifs <;> simp [abelian_heights_eq_lem_724, map_ofNat]

private theorem abelian_heights_eq_lem_2102 (j₀ : ℤ) :
    combinatoricsGraphDef_268 (abelianHeightsDef_124 j₀) = (abelianHeightsDef_486 ℂ j₀).a₄ := by
  unfold abelianHeightsDef_124 abelianHeightsDef_486 abelianHeightsDef_358
  split_ifs <;> simp [combinatorics_graph_eq_lem_4542, map_ofNat]

private theorem abelian_heights_eq_lem_1258 (j₀ : ℤ) :
    combinatoricsGraphDef_268 (abelianHeightsDef_390 j₀) = (abelianHeightsDef_486 ℂ j₀).a₆ := by
  unfold abelianHeightsDef_390 abelianHeightsDef_486 abelianHeightsDef_358
  split_ifs <;> simp [combinatorics_graph_eq_lem_4542, map_ofNat]

private noncomputable def abelianHeightsDef_276 (f : ℕ → ℂ → ℂ) (p : ℕ)
    (hf : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0) (k : ℕ) : combinatoricsGraphDef_596 :=
  ⟨if 0 < k ∧ k < p then f k else 0, by
    show AnalyticAt ℂ _ 0
    split_ifs with h
    exacts [hf k h.1 h.2, analyticAt_const]⟩

private theorem abelian_heights_eq_lem_2466 {f : ℕ → ℂ → ℂ} {p : ℕ}
    (hf : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0) {k : ℕ} (h1 : 0 < k) (h2 : k < p) (t : ℂ) :
    combinatoricsGraphDef_296 t (abelianHeightsDef_276 f p hf k) = f k t := by
  show (if 0 < k ∧ k < p then f k else 0) t = f k t
  rw [ite_eq_left_iff.2 (fun h ↦ (h ⟨h1, h2⟩).elim)]

private theorem abelian_heights_eq_lem_1296 {f : ℕ → ℂ → ℂ} {p : ℕ}
    (hf : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0) {k : ℕ} (h1 : 0 < k) (h2 : k < p) :
    combinatoricsGraphDef_268 (abelianHeightsDef_276 f p hf k) = HahnSeries.ofPowerSeries ℤ ℂ (coeffDef_24 (f k)) := by
  show HahnSeries.ofPowerSeries ℤ ℂ (coeffDef_24 (if 0 < k ∧ k < p then f k else 0)) = _
  rw [ite_eq_left_iff.2 (fun h ↦ (h ⟨h1, h2⟩).elim)]

private theorem abelian_heights_eq_lem_2370 {R : Type} [CommRing R] (a b e : R) {x x' : ℕ → R} {p : ℕ}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = x' k) :
    sumProdDef_14 a b x e p = sumProdDef_14 a b x' e p := by
  unfold sumProdDef_14
  rw [Finset.sum_congr rfl fun k hk ↦ by rw [h k hk], Finset.prod_congr rfl fun k hk ↦ by rw [h k hk]]

private theorem abelian_heights_ne_zero_lem_138 {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) {x y : F} (h : W.toAffine.Nonsingular x y) {p : ℕ}
    (hP : addOrderOf (Affine.Point.some x y h) = p) (hp : 3 ≤ p) : y ≠ 0 := by
  intro hy0
  have hneg : y = W.toAffine.negY x y := by simp [Affine.negY, h₁, h₃, hy0]
  have h2 : 2 • Affine.Point.some x y h = 0 := by
    rw [two_nsmul, Affine.Point.add_self_of_Y_eq hneg]
  have hd := addOrderOf_dvd_of_nsmul_eq_zero h2
  rw [hP] at hd
  have := Nat.le_of_dvd two_pos hd
  omega

private theorem abelian_heights_eq_zero_lem_98 {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h2 : (2 : F) ≠ 0) {P : W.toAffine.Point}
    {p : ℕ} (hP : addOrderOf P = p) (hp : 3 ≤ p) :
    abelianHeightsDef_228 W.a₄ W.a₆ (P.xRep 0) ((2 • P).xRep 0) = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exfalso
    have h0 : addOrderOf (0 : W.toAffine.Point) = p := hP
    rw [addOrderOf_zero] at h0
    omega
  · have := (abelian_heights_ne_zero_lem_272 h₁ h₂ h₃ h2 h (abelian_heights_ne_zero_lem_138 h₁ h₃ h hP hp)).2
    simpa only [Affine.Point.xRep_some, Matrix.cons_val_zero] using this

private theorem abelian_heights_ne_zero_lem_198 {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {P : W.toAffine.Point}
    {p : ℕ} (hP : addOrderOf P = p) (hp : 3 ≤ p) :
    P.xRep 0 ^ 3 + W.a₄ * P.xRep 0 + W.a₆ ≠ 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exfalso
    have h0 : addOrderOf (0 : W.toAffine.Point) = p := hP
    rw [addOrderOf_zero] at h0
    omega
  · have hy := abelian_heights_ne_zero_lem_138 h₁ h₃ h hP hp
    have e := (W.toAffine.equation_iff x y).1 h.1
    simp only [h₁, h₂, h₃] at e
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
    intro h0
    apply hy
    have : y ^ 2 = 0 := by linear_combination e + h0
    exact pow_eq_zero_iff two_ne_zero |>.1 this

private theorem abelian_heights_eq_zero_lem_110 {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {P : W.toAffine.Point} {p k : ℕ}
    (hP : addOrderOf P = p) (hk : 2 ≤ k) (hkp : k + 2 ≤ p) :
    abelianHeightsDef_164 W.a₄ W.a₆ ((k • P).xRep 0) (P.xRep 0) (((k + 1) • P).xRep 0)
      (((k - 1) • P).xRep 0) = 0 := by
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at hP
    omega
  have primeZmodDef_58 : k • P ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  have h := (abelian_heights_ne_zero_lem_24 h₁ h₂ h₃ primeZmodDef_58 hP0 (abelian_heights_ne_lem_8 hP hk hkp)).2
  have hs : k • P = (k - 1) • P + P := by rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
  rw [← succ_nsmul] at h
  rwa [show k • P - P = (k - 1) • P by rw [hs, add_sub_cancel_right]] at h

private theorem abelian_heights_eq_lem_1076 {F : Type} [Field F] {W : WeierstrassCurve F}
    {P : W.toAffine.Point} {p : ℕ} (hP : addOrderOf P = p) (hp : 1 ≤ p) :
    ((p - 1) • P).xRep 0 = P.xRep 0 := by
  have h : (p - 1) • P + P = 0 := by
    rw [← succ_nsmul, Nat.sub_add_cancel hp, ← hP, addOrderOf_nsmul_eq_zero]
  rw [eq_neg_of_add_eq_zero_left h, Affine.Point.xRep_neg]

theorem abelian_heights_lt_lem_148 : IsPrimeExistsPred144 := by
  intro j₀ p T f prop_fld_236 hp prop_fld_1748 hT hf
  have matrix_eq_lem_2288 : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0 := fun k h1 h2 ↦ (hf k h1 h2).1
  set X := abelianHeightsDef_276 f p matrix_eq_lem_2288 with h_step_hyp_53260
  set A := abelianHeightsDef_124 j₀ with h_step_hyp_60346
  set B := abelianHeightsDef_390 j₀ with h_step_hyp_21066
  set D : combinatoricsGraphDef_596 := -16 * (4 * A ^ 3 + 27 * B ^ 2) with h_step_hyp_8568
  have hsL := abelian_heights_eq_zero_lem_204 j₀ (HahnSeries.single 1 1 : LaurentSeries ℂ)
  have hs := fun t : ℂ ↦ abelian_heights_eq_zero_lem_204 j₀ t
  have h_le_hyp_8720 : ∀ t, combinatoricsGraphDef_296 t A = (abelianHeightsDef_358 j₀ t).a₄ := abelian_heights_eq_lem_2116 j₀
  have hBt : ∀ t, combinatoricsGraphDef_296 t B = (abelianHeightsDef_358 j₀ t).a₆ := abelian_heights_eq_lem_916 j₀
  have h_step_hyp_24056 : ∀ t, combinatoricsGraphDef_296 t D = (abelianHeightsDef_358 j₀ t).Δ := by
    intro t
    rw [abelian_heights_eq_lem_1460 (hs t).1 (hs t).2.1 (hs t).2.2, ← h_le_hyp_8720, ← hBt]
    simp [h_step_hyp_8568, map_ofNat]
  have hD0 : combinatoricsGraphDef_296 0 D ≠ 0 := by
    rw [h_step_hyp_24056, abelian_heights_eq_lem_1460 (hs 0).1 (hs 0).2.1 (hs 0).2.2]
    rcases prop_fld_236 with h | h <;> simp [h, abelianHeightsDef_358]
  set E := combinatoricsGraphDef_444 D hD0 with h_step_hyp_46612
  have h_step_hyp_27468 : ∀ k, 0 < k → k < p → combinatoricsGraphDef_268 (X k) = (k • T).xRep 0 := fun k h1 h2 ↦ by
    rw [h_step_hyp_53260, abelian_heights_eq_lem_1296 matrix_eq_lem_2288 h1 h2, (hf k h1 h2).2]
  have h_step_hyp_11428 : ∀ k, 0 < k → k < p → ∀ t, combinatoricsGraphDef_296 t (X k) = f k t := fun k h1 h2 t ↦
    abelian_heights_eq_lem_2466 matrix_eq_lem_2288 h1 h2 t
  have h_le_hyp_11758 : combinatoricsGraphDef_268 A = (abelianHeightsDef_486 ℂ j₀).a₄ := abelian_heights_eq_lem_2102 j₀
  have h_step_hyp_30772 : combinatoricsGraphDef_268 B = (abelianHeightsDef_486 ℂ j₀).a₆ := abelian_heights_eq_lem_1258 j₀
  have hDL : combinatoricsGraphDef_268 D = (abelianHeightsDef_486 ℂ j₀).Δ := by
    rw [abelian_heights_eq_lem_1460 hsL.1 hsL.2.1 hsL.2.2]
    simp [h_step_hyp_8568, h_le_hyp_11758, h_step_hyp_30772, map_ofNat]
  have h_finrank_le_hyp_168 : combinatoricsGraphDef_268 E = (abelianHeightsDef_486 ℂ j₀).Δ⁻¹ := by rw [h_step_hyp_46612, combinatorics_graph_eq_lem_3030, hDL]
  have hp1 : 0 < 1 := one_pos
  have h_ne_hyp_374 : 1 < p := by omega
  have h_ideal_le_hyp_20 : T.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ (coeffDef_24 (f 1)) := by
    have := (hf 1 hp1 h_ne_hyp_374).2
    rwa [one_nsmul] at this
  obtain ⟨T₀, hT₀, h_step_hyp_10746⟩ := abelian_heights_eq_lem_1188 ℂ j₀ p T (coeffDef_24 (f 1)) hp prop_fld_1748 hT h_ideal_le_hyp_20
  have hx0 : ∀ k, 0 < k → k < p → (k • T₀).xRep 0 = f k 0 := by
    intro k h1 h2
    obtain ⟨x, hx, hc⟩ := h_step_hyp_10746 k h1 h2
    rw [(hf k h1 h2).2] at hx
    rw [← hc, ← HahnSeries.ofPowerSeries_injective hx, abelian_heights_eq_lem_1276]
  have hL2 : (2 : LaurentSeries ℂ) ≠ 0 := by
    have h := (map_ne_zero_iff (HahnSeries.C (Γ := ℤ) (R := ℂ)) HahnSeries.C_injective).2
      (two_ne_zero : (2 : ℂ) ≠ 0)
    rwa [map_ofNat] at h
  have h_le_hyp_6002 : ∀ᶠ t in 𝓝 (0 : ℂ), combinatoricsGraphDef_296 t (abelianHeightsDef_228 A B (X 1) (X 2)) = 0 := by
    refine combinatorics_graph_eventually_lem_4 ?_
    rw [abelian_heights_eq_lem_386, h_le_hyp_11758, h_step_hyp_30772, h_step_hyp_27468 1 hp1 h_ne_hyp_374, h_step_hyp_27468 2 two_pos (by omega), one_nsmul]
    exact abelian_heights_eq_zero_lem_98 hsL.1 hsL.2.1 hsL.2.2 hL2 hT (by omega)
  have hsG : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k ∈ Finset.Icc 2 (p - 2),
      combinatoricsGraphDef_296 t (abelianHeightsDef_164 A B (X k) (X 1) (X (k + 1)) (X (k - 1))) = 0 := by
    refine (Filter.eventually_all_finset _).2 fun k hk ↦ combinatorics_graph_eventually_lem_4 ?_
    obtain ⟨schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := Finset.mem_Icc.1 hk
    rw [abelian_heights_eq_lem_2496, h_le_hyp_11758, h_step_hyp_30772, h_step_hyp_27468 k (by omega) (by omega), h_step_hyp_27468 1 hp1 h_ne_hyp_374,
      h_step_hyp_27468 (k + 1) (by omega) (by omega), h_step_hyp_27468 (k - 1) (by omega) (by omega), one_nsmul]
    exact abelian_heights_eq_zero_lem_110 hsL.1 hsL.2.1 hsL.2.2 hT schemes_curves_mem_lem_272 (by omega)
  have h_eq_hyp_7112 : ∀ᶠ t in 𝓝 (0 : ℂ), combinatoricsGraphDef_296 t (X (p - 1) - X 1) = 0 := by
    refine combinatorics_graph_eventually_lem_4 ?_
    rw [map_sub, h_step_hyp_27468 (p - 1) (by omega) (by omega), h_step_hyp_27468 1 hp1 h_ne_hyp_374, one_nsmul,
      abelian_heights_eq_lem_1076 hT (by omega), sub_self]
  have h_step_hyp_47996 : ∀ g : combinatoricsGraphDef_596, combinatoricsGraphDef_296 0 g ≠ 0 → ∀ᶠ t in 𝓝 (0 : ℂ), combinatoricsGraphDef_296 t g ≠ 0 :=
    fun g hg ↦ (combinatorics_graph_eq_lem_2366 g).continuousAt.eventually_ne hg
  have h_eventually_hyp_18 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k ∈ Finset.Icc 2 (p - 2), combinatoricsGraphDef_296 t (X k - X 1) ≠ 0 := by
    refine (Filter.eventually_all_finset _).2 fun k hk ↦ h_step_hyp_47996 _ ?_
    obtain ⟨schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := Finset.mem_Icc.1 hk
    rw [map_sub, h_step_hyp_11428 k (by omega) (by omega), h_step_hyp_11428 1 hp1 h_ne_hyp_374, ← hx0 k (by omega) (by omega),
      ← hx0 1 hp1 h_ne_hyp_374, one_nsmul, sub_ne_zero]
    exact abelian_heights_ne_lem_8 hT₀ schemes_curves_mem_lem_272 (by omega)
  have polyCoeffSumDef_2 : ∀ᶠ t in 𝓝 (0 : ℂ), combinatoricsGraphDef_296 t (X 1 ^ 3 + A * X 1 + B) ≠ 0 := by
    refine h_step_hyp_47996 _ ?_
    have hs0 := hs 0
    simp only [map_add, map_mul, map_pow, h_step_hyp_11428 1 hp1 h_ne_hyp_374, h_le_hyp_8720, hBt, ← hx0 1 hp1 h_ne_hyp_374, one_nsmul]
    exact abelian_heights_ne_zero_lem_198 hs0.1 hs0.2.1 hs0.2.2 hT₀ (by omega)
  have h_le_hyp_8456 : ∀ᶠ t in 𝓝 (0 : ℂ), combinatoricsGraphDef_296 t D ≠ 0 := h_step_hyp_47996 D hD0
  let y : ℂ → ℂ := fun t ↦ Classical.choose
    (IsAlgClosed.exists_eq_mul_self (f 1 t ^ 3 + (abelianHeightsDef_358 j₀ t).a₄ * f 1 t + (abelianHeightsDef_358 j₀ t).a₆))
  have hy : ∀ t, f 1 t ^ 3 + (abelianHeightsDef_358 j₀ t).a₄ * f 1 t + (abelianHeightsDef_358 j₀ t).a₆ = y t * y t :=
    fun t ↦ Classical.choose_spec
      (IsAlgClosed.exists_eq_mul_self (f 1 t ^ 3 + (abelianHeightsDef_358 j₀ t).a₄ * f 1 t + (abelianHeightsDef_358 j₀ t).a₆))
  let S : (t : ℂ) → (abelianHeightsDef_358 j₀ t).toAffine.Point := fun t ↦
    if h : (abelianHeightsDef_358 j₀ t).toAffine.Nonsingular (f 1 t) (y t) then Affine.Point.some _ _ h else 0
  set J : combinatoricsGraphDef_596 := (-48 * A) ^ 3 * E with h_log_height_sum_hyp_2
  have matrix_eq_zero_lem_168 : (fun t : ℂ ↦ jInv (abelianHeightsDef_358 j₀ t)) = (J : ℂ → ℂ) := by
    funext t
    show _ = combinatoricsGraphDef_296 t J
    rw [jInv, abelian_heights_eq_lem_1048 (hs t).1 (hs t).2.1 (hs t).2.2, div_eq_mul_inv, h_log_height_sum_hyp_2, map_mul, map_pow,
      map_mul, h_step_hyp_46612, combinatorics_graph_eq_lem_1462, h_step_hyp_24056, h_le_hyp_8720]
    simp [map_ofNat]
  refine ⟨(sumProdDef_14 A B X E p : combinatoricsGraphDef_596), S, combinatorics_graph_eq_lem_2366 _, ?_, ?_, ?_, ?_,
    ?_⟩
  · show combinatoricsGraphDef_268 _ = _
    rw [abelian_heights_eq_lem_2762, h_le_hyp_11758, h_step_hyp_30772, h_finrank_le_hyp_168, abelian_heights_eq_lem_412 hsL.1 hsL.2.1 hsL.2.2 (by omega) T]
    refine abelian_heights_eq_lem_2370 _ _ _ fun k hk ↦ ?_
    obtain ⟨schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := Finset.mem_Ico.1 hk
    exact h_step_hyp_27468 k (by omega) core_arithmetic_eq_lem_1694
  · rw [matrix_eq_zero_lem_168]
    exact combinatorics_graph_eq_lem_2366 J
  · rw [matrix_eq_zero_lem_168]
    show combinatoricsGraphDef_268 J = _
    rw [h_log_height_sum_hyp_2, map_mul, map_pow, map_mul, h_finrank_le_hyp_168, h_le_hyp_11758, jInv, abelian_heights_eq_lem_1048 hsL.1 hsL.2.1 hsL.2.2,
      div_eq_mul_inv]
    simp [map_ofNat]
  · filter_upwards [nhdsWithin_le_nhds h_le_hyp_8456, self_mem_nhdsWithin] with t hΔ ht
    rw [h_step_hyp_24056] at hΔ
    have matrix_linear_exists_lem_1318 : t ≠ 0 := ht
    intro h
    rw [jInv, div_eq_iff hΔ, abelian_heights_eq_lem_1048 (hs t).1 (hs t).2.1 (hs t).2.2,
      abelian_heights_eq_lem_1460 (hs t).1 (hs t).2.1 (hs t).2.2] at h
    rcases prop_fld_236 with hj | hj <;> simp [hj, abelianHeightsDef_358] at h
    · exact matrix_linear_exists_lem_1318 h
    · exact matrix_linear_exists_lem_1318 (pow_eq_zero_iff two_ne_zero |>.1
        (by linear_combination (1 / 2176782336 : ℂ) * h))
  · filter_upwards [h_le_hyp_6002, hsG, h_eq_hyp_7112, h_eventually_hyp_18, polyCoeffSumDef_2, h_le_hyp_8456] with t h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628
    rw [abelian_heights_eq_lem_386, h_le_hyp_8720, hBt, h_step_hyp_11428 1 hp1 h_ne_hyp_374, h_step_hyp_11428 2 two_pos (by omega)] at h1
    have h2' : ∀ k ∈ Finset.Icc 2 (p - 2), abelianHeightsDef_164 (abelianHeightsDef_358 j₀ t).a₄ (abelianHeightsDef_358 j₀ t).a₆
        (f k t) (f 1 t) (f (k + 1) t) (f (k - 1) t) = 0 := fun k hk ↦ by
      obtain ⟨schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := Finset.mem_Icc.1 hk
      have := h2 k hk
      rwa [abelian_heights_eq_lem_2496, h_le_hyp_8720, hBt, h_step_hyp_11428 k (by omega) (by omega), h_step_hyp_11428 1 hp1 h_ne_hyp_374,
        h_step_hyp_11428 (k + 1) (by omega) (by omega), h_step_hyp_11428 (k - 1) (by omega) (by omega)] at this
    rw [map_sub, h_step_hyp_11428 (p - 1) (by omega) (by omega), h_step_hyp_11428 1 hp1 h_ne_hyp_374, sub_eq_zero] at h3
    have h_eq_hyp_1048 : ∀ k ∈ Finset.Icc 2 (p - 2), f k t ≠ f 1 t := fun k hk ↦ by
      obtain ⟨schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := Finset.mem_Icc.1 hk
      have := h4 k hk
      rwa [map_sub, h_step_hyp_11428 k (by omega) (by omega), h_step_hyp_11428 1 hp1 h_ne_hyp_374, sub_ne_zero] at this
    rw [map_add, map_add, map_mul, map_pow, h_step_hyp_11428 1 hp1 h_ne_hyp_374, h_le_hyp_8720, hBt] at h5
    rw [h_step_hyp_24056] at core_arithmetic_eq_lem_23628
    have polynomial_rings_le_lem_1006 : y t ≠ 0 := by
      intro h0
      apply h5
      rw [hy t, h0, mul_zero]
    have hns : (abelianHeightsDef_358 j₀ t).toAffine.Nonsingular (f 1 t) (y t) := by
      refine ((abelianHeightsDef_358 j₀ t).toAffine.equation_iff_nonsingular_of_Δ_ne_zero core_arithmetic_eq_lem_23628).1 ?_
      rw [Affine.equation_iff]
      simp only [(hs t).1, (hs t).2.1, (hs t).2.2]
      linear_combination (-1 : ℂ) * hy t
    have hSt : S t = Affine.Point.some _ _ hns := by simp [S, hns]
    obtain ⟨h_step_hyp_30152, hmul⟩ := abelian_heights_eq_of_prime_lem_28 (hs t).1 (hs t).2.1 (hs t).2.2 hp prop_fld_1748
      (fun k ↦ f k t) hns polynomial_rings_le_lem_1006 h1 h2' h_eq_hyp_1048 h3
    rw [hSt]
    refine ⟨h_step_hyp_30152, ?_, hmul⟩
    show combinatoricsGraphDef_296 t (sumProdDef_14 A B X E p) = _
    rw [abelian_heights_eq_lem_2762, abelian_heights_eq_lem_412 (hs t).1 (hs t).2.1 (hs t).2.2 (by omega), h_step_hyp_46612,
      combinatorics_graph_eq_lem_1462, h_step_hyp_24056, h_le_hyp_8720, hBt]
    refine abelian_heights_eq_lem_2370 _ _ _ fun k hk ↦ ?_
    obtain ⟨schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := Finset.mem_Ico.1 hk
    rw [h_step_hyp_11428 k (by omega) core_arithmetic_eq_lem_1694, hmul k (by omega) core_arithmetic_eq_lem_1694]

end Corollaries

module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries2
public import Proofs.Weierstrass.WeierstrassPowerSeriesLaurentDefs
public import Proofs.PowerSeries.PowerSeriesLaurentRingHomEq2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 PowerSeries WeierstrassCurve Filter Topology
open scoped Classical
open PowerSeriesLaurentNs9

private theorem aux_eq_zero_lem_1772 {K : Type} [CommRing K] (j₀ : ℤ) (t : K) :
    (aux_sym_4300 j₀ t).a₁ = 0 ∧ (aux_sym_4300 j₀ t).a₂ = 0 ∧ (aux_sym_4300 j₀ t).a₃ = 0 := by
  unfold aux_sym_4300
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private theorem eq_of_weierstrass_lem_50 {K : Type} [CommRing K] {W : WeierstrassCurve K} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) : W.Δ = -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈, h₁, h₂, h₃]
  ring

private theorem eq_of_weierstrass_lem_32 {K : Type} [CommRing K] {W : WeierstrassCurve K} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) : W.c₄ = -48 * W.a₄ := by
  simp only [c₄, b₂, b₄, h₁, h₂, h₃]
  ring

private def finsetSumProdDef_8 {R : Type} [CommRing R] (a b : R) (x : ℕ → R) (e : R) (p : ℕ) : R :=
  (-48 * a + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + 2 * a)) ^ 3 *
    (∏ k ∈ Finset.Ico 1 p, (4 * (x k ^ 3 + a * x k + b))) ^ 2 * e ^ p

private theorem eq_of_ring_hom_lem_387 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b : R) (x : ℕ → R) (e : R) (p : ℕ) :
    φ (finsetSumProdDef_8 a b x e p) = finsetSumProdDef_8 (φ a) (φ b) (fun k ↦ φ (x k)) (φ e) p := by
  simp [finsetSumProdDef_8, map_sum, map_prod, map_ofNat]

private theorem eq_of_weierstrass_lem_11 {K : Type} [Field K] {W : WeierstrassCurve K} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {p : ℕ} (hp : 1 ≤ p) (T : W.toAffine.Point) :
    weierstrassFinsetSumDef_2 W p T = finsetSumProdDef_8 W.a₄ W.a₆ (fun k ↦ (k • T).xRep 0) W.Δ⁻¹ p := by
  have hb₂ : W.b₂ = 0 := by simp [b₂, h₁, h₂]
  have h_step_11590 : W.b₄ = 2 * W.a₄ := by simp [b₄, h₁, h₃]
  have h_step_44475 : W.b₆ = 4 * W.a₆ := by simp [b₆, h₃]
  have hs : ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄) =
      ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + 2 * W.a₄) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hb₂, h_step_11590]; ring
  have hq : ∏ k ∈ Finset.Ico 1 p, aux_sym_6085 W ((k • T).xRep 0) =
      ∏ k ∈ Finset.Ico 1 p, (4 * ((k • T).xRep 0 ^ 3 + W.a₄ * (k • T).xRep 0 + W.a₆)) :=
    Finset.prod_congr rfl fun k _ ↦ by simp only [aux_sym_6085, hb₂, h_step_11590, h_step_44475]; ring
  rw [weierstrassFinsetSumDef_2, weierstrassFinsetProdDef, hs, hq, eq_of_weierstrass_lem_32 h₁ h₂ h₃, finsetSumProdDef_8, mul_div_assoc, div_div,
    ← pow_succ, Nat.sub_add_cancel hp, div_eq_mul_inv, ← inv_pow, mul_assoc]

private def auxDef_3453 {R : Type} [CommRing R] (a b x₁ x₂ : R) : R :=
  x₂ * (4 * (x₁ ^ 3 + a * x₁ + b)) - (x₁ ^ 4 - 2 * a * x₁ ^ 2 - 8 * b * x₁ + a ^ 2)

private def auxDef_2332 {R : Type} [CommRing R] (a b u v w z : R) : R :=
  (w + z) * (u - v) ^ 2 - (2 * (u ^ 3 + v ^ 3 + a * (u + v) + 2 * b) - 2 * (u + v) * (u - v) ^ 2)

private theorem eq_of_ring_hom_lem_65 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b x₁ x₂ : R) : φ (auxDef_3453 a b x₁ x₂) = auxDef_3453 (φ a) (φ b) (φ x₁) (φ x₂) := by
  simp [auxDef_3453, map_ofNat]

private theorem eq_of_ring_hom_lem_350 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b u v w z : R) :
    φ (auxDef_2332 a b u v w z) = auxDef_2332 (φ a) (φ b) (φ u) (φ v) (φ w) (φ z) := by
  simp [auxDef_2332, map_ofNat]

private theorem ne_zero_of_weierstrass_lem_3 {F : Type} [Field F] {W : WeierstrassCurve F} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : P.xRep 0 ≠ Q.xRep 0) :
    P + Q ≠ 0 ∧ auxDef_2332 W.a₄ W.a₆ (P.xRep 0) (Q.xRep 0) ((P + Q).xRep 0) ((P - Q).xRep 0) = 0 := by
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
  simp only [Matrix.cons_val_zero, auxDef_2332]
  rw [← add_div, div_mul_cancel₀ _ hd]
  simp only [h₁, h₂, h₃] at e₁ e₂ ⊢
  linear_combination 2 * e₁ + 2 * e₂

private theorem ne_zero_of_weierstrass_lem_18 {F : Type} [Field F] {W : WeierstrassCurve F} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h2 : (2 : F) ≠ 0) {x y : F}
    (h : W.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    2 • Affine.Point.some x y h ≠ 0 ∧
      auxDef_3453 W.a₄ W.a₆ x ((2 • Affine.Point.some x y h).xRep 0) = 0 := by
  classical
  have aux_sym_8036 : y ≠ W.toAffine.negY x y := by
    simp only [Affine.negY, h₁, h₃, zero_mul, sub_zero]
    intro e
    apply hy
    have h_step_49017 : 2 * y = 0 := by linear_combination e
    exact (mul_eq_zero.1 h_step_49017).resolve_left h2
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
  refine ⟨by rw [Affine.Point.add_self_of_Y_ne aux_sym_8036]; exact Affine.Point.some_ne_zero _, ?_⟩
  rw [Affine.Point.xRep_add_self_of_Y_ne h aux_sym_8036]
  simp only [Matrix.cons_val_zero, auxDef_3453]
  rw [hc, div_mul_cancel₀ _ hc0]
  simp only [b₄, b₆, b₈, h₁, h₂, h₃]
  ring

private theorem aux_sym_2852 {F : Type} [Field F] {W : WeierstrassCurve F}
    {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P.xRep = Q.xRep := by
  rcases P with _ | ⟨x₁, y₁, hP'⟩
  · exact (hP rfl).elim
  rcases Q with _ | ⟨x₂, y₂, hQ'⟩
  · exact (hQ rfl).elim
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h ⊢
  rw [h]

private theorem ne_of_weierstrass_lem {F : Type} [Field F] {W : WeierstrassCurve F} {P : W.toAffine.Point}
    {p k : ℕ} (hP : addOrderOf P = p) (hk : 2 ≤ k) (hkp : k + 2 ≤ p) :
    (k • P).xRep 0 ≠ P.xRep 0 := by
  intro h
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at hP
    omega
  have aux_sym_10693 : k • P ≠ 0 :=
    nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  rcases (Affine.Point.xRep_eq_xRep_iff.1 (aux_sym_2852 aux_sym_10693 hP0 h)) with h' | h'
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

private theorem lt_of_weierstrass_prime_lem {W : WeierstrassCurve ℂ} (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0)
    (h₃ : W.a₃ = 0) {p : ℕ} (hp : p.Prime) (aux_sym_8215 : 5 ≤ p) (x : ℕ → ℂ) {y : ℂ}
    (hS : W.toAffine.Nonsingular (x 1) y) (hy : y ≠ 0)
    (hd : auxDef_3453 W.a₄ W.a₆ (x 1) (x 2) = 0)
    (hs : ∀ k ∈ Finset.Icc 2 (p - 2), auxDef_2332 W.a₄ W.a₆ (x k) (x 1) (x (k + 1)) (x (k - 1)) = 0)
    (aux_sym_8036 : ∀ k ∈ Finset.Icc 2 (p - 2), x k ≠ x 1) (hlast : x (p - 1) = x 1) :
    addOrderOf (Affine.Point.some _ _ hS) = p ∧
      ∀ k, 0 < k → k < p → (k • Affine.Point.some _ _ hS).xRep 0 = x k := by
  have := Fact.mk hp
  set S := Affine.Point.some _ _ hS with h_step_38171
  have hS0 : S ≠ 0 := Affine.Point.some_ne_zero _
  have h_step_15048 : S.xRep 0 = x 1 := by simp [h_step_38171]
  have key : ∀ k, 1 ≤ k → k + 1 ≤ p - 1 → (k • S ≠ 0 ∧ (k • S).xRep 0 = x k) ∧
      ((k + 1) • S ≠ 0 ∧ ((k + 1) • S).xRep 0 = x (k + 1)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      refine ⟨⟨by simpa using hS0, by simp [h_step_15048]⟩, ?_⟩
      obtain ⟨h_step_6083, h_step_17771⟩ := ne_zero_of_weierstrass_lem_18 h₁ h₂ h₃ two_ne_zero hS hy
      refine ⟨h_step_6083, ?_⟩
      have e := (W.toAffine.equation_iff (x 1) y).1 hS.1
      simp only [h₁, h₂, h₃] at e
      have hc0 : 4 * (x 1 ^ 3 + W.a₄ * x 1 + W.a₆) ≠ 0 := by
        refine mul_ne_zero (by norm_num) ?_
        intro h0
        apply hy
        have : y ^ 2 = 0 := by linear_combination e + h0
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      simp only [auxDef_3453] at hd h_step_17771
      have : ((2 • S).xRep 0 - x 2) * (4 * (x 1 ^ 3 + W.a₄ * x 1 + W.a₆)) = 0 := by
        linear_combination h_step_17771 - hd
      simpa [sub_eq_zero] using (mul_eq_zero.1 this).resolve_right hc0
    | succ k hk ih =>
      intro hk'
      obtain ⟨⟨aux_sym_6142, hkx⟩, ⟨h_step_23066, h_step_28767⟩⟩ := ih (by omega)
      refine ⟨⟨h_step_23066, h_step_28767⟩, ?_⟩
      have hmem : k + 1 ∈ Finset.Icc 2 (p - 2) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have h_step_16173 : ((k + 1) • S).xRep 0 ≠ S.xRep 0 := by rw [h_step_28767, h_step_15048]; exact aux_sym_8036 _ hmem
      obtain ⟨h_step_1239, hsum⟩ := ne_zero_of_weierstrass_lem_3 h₁ h₂ h₃ h_step_23066 hS0 h_step_16173
      have aux_sym_1264 : (k + 1) • S + S = (k + 1 + 1) • S := (succ_nsmul S (k + 1)).symm
      have hsub : (k + 1) • S - S = k • S := by rw [succ_nsmul, add_sub_cancel_right]
      rw [aux_sym_1264, hsub, h_step_28767, h_step_15048, hkx] at hsum
      rw [aux_sym_1264] at h_step_1239
      refine ⟨h_step_1239, ?_⟩
      have h' := hs _ hmem
      simp only [Nat.add_sub_cancel] at h'
      simp only [auxDef_2332] at hsum h'
      have aux_sym_5488 : (x (k + 1) - x 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 (aux_sym_8036 _ hmem))
      have : (((k + 1 + 1) • S).xRep 0 - x (k + 1 + 1)) * (x (k + 1) - x 1) ^ 2 = 0 := by
        linear_combination hsum - h'
      simpa [sub_eq_zero] using (mul_eq_zero.1 this).resolve_right aux_sym_5488
  have aux_sym_3246 : ∀ k, 0 < k → k < p → k • S ≠ 0 ∧ (k • S).xRep 0 = x k := by
    intro k hk hkp
    by_cases aux_sym_969 : k + 1 ≤ p - 1
    · exact (key k hk aux_sym_969).1
    · have h := (key (p - 2) (by omega) (by omega)).2
      have hk' : p - 2 + 1 = k := by omega
      rw [hk'] at h
      exact h
  refine ⟨?_, fun k hk hkp ↦ (aux_sym_3246 k hk hkp).2⟩
  obtain ⟨h_step_17229, h_step_13788⟩ := aux_sym_3246 (p - 1) (by omega) (by omega)
  have hxr : ((p - 1) • S).xRep = S.xRep :=
    aux_sym_2852 h_step_17229 hS0 (by rw [h_step_13788, hlast, h_step_15048])
  have hsplit : (p - 1) • S = (p - 2) • S + S := by
    rw [← succ_nsmul]
    congr 1
    omega
  have hpS : p • S = 0 := by
    rcases Affine.Point.xRep_eq_xRep_iff.1 hxr with h | h
    · exfalso
      rw [hsplit, add_eq_right] at h
      exact (aux_sym_3246 (p - 2) (by omega) (by omega)).1 h
    · have : p • S = (p - 1) • S + S := by
        rw [← succ_nsmul]
        congr 1
        omega
      rw [this, h, neg_add_cancel]
  exact addOrderOf_eq_prime hpS hS0

private noncomputable def auxDef_1710 (j₀ : ℤ) : subringComplexAnalyticDef_2 :=
  if j₀ = 1728 then -27 else -27 * auxDef_1655

private noncomputable def auxDef_5873 (j₀ : ℤ) : subringComplexAnalyticDef_2 :=
  if j₀ = 1728 then -54 * auxDef_1655 else -54

private theorem eq_of_complex_lem_236 (t : ℂ) : ringHomComplexDef_29 t auxDef_1655 = t := rfl

private theorem eq_of_complex_lem_724 (j₀ : ℤ) (t : ℂ) :
    ringHomComplexDef_29 t (auxDef_1710 j₀) = (aux_sym_4300 j₀ t).a₄ := by
  unfold auxDef_1710 aux_sym_4300
  split_ifs <;> simp [eq_of_complex_lem_236, map_ofNat]

private theorem eq_of_complex_lem_296 (j₀ : ℤ) (t : ℂ) :
    ringHomComplexDef_29 t (auxDef_5873 j₀) = (aux_sym_4300 j₀ t).a₆ := by
  unfold auxDef_5873 aux_sym_4300
  split_ifs <;> simp [eq_of_complex_lem_236, map_ofNat]

private theorem complex_eq_lem_490 (j₀ : ℤ) :
    laurentRingHomComplexDef (auxDef_1710 j₀) = (weierstrassLaurentDef ℂ j₀).a₄ := by
  unfold auxDef_1710 weierstrassLaurentDef aux_sym_4300
  split_ifs <;> simp [laurent_eq_lem_15, map_ofNat]

private theorem complex_eq_lem_306 (j₀ : ℤ) :
    laurentRingHomComplexDef (auxDef_5873 j₀) = (weierstrassLaurentDef ℂ j₀).a₆ := by
  unfold auxDef_5873 weierstrassLaurentDef aux_sym_4300
  split_ifs <;> simp [laurent_eq_lem_15, map_ofNat]

private noncomputable def complexAnalyticDef_2 (f : ℕ → ℂ → ℂ) (p : ℕ)
    (hf : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0) (k : ℕ) : subringComplexAnalyticDef_2 :=
  ⟨if 0 < k ∧ k < p then f k else 0, by
    show AnalyticAt ℂ _ 0
    split_ifs with h
    exacts [hf k h.1 h.2, analyticAt_const]⟩

private theorem eq_of_complex_analytic_lem_11 {f : ℕ → ℂ → ℂ} {p : ℕ}
    (hf : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0) {k : ℕ} (h1 : 0 < k) (h2 : k < p) (t : ℂ) :
    ringHomComplexDef_29 t (complexAnalyticDef_2 f p hf k) = f k t := by
  show (if 0 < k ∧ k < p then f k else 0) t = f k t
  rw [ite_eq_left_iff.2 (fun h ↦ (h ⟨h1, h2⟩).elim)]

private theorem laurent_complex_eq_of_analytic_lem {f : ℕ → ℂ → ℂ} {p : ℕ}
    (hf : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0) {k : ℕ} (h1 : 0 < k) (h2 : k < p) :
    laurentRingHomComplexDef (complexAnalyticDef_2 f p hf k) = HahnSeries.ofPowerSeries ℤ ℂ (aux_sym_2409 (f k)) := by
  show HahnSeries.ofPowerSeries ℤ ℂ (aux_sym_2409 (if 0 < k ∧ k < p then f k else 0)) = _
  rw [ite_eq_left_iff.2 (fun h ↦ (h ⟨h1, h2⟩).elim)]

private theorem eq_of_finset_lem_319 {R : Type} [CommRing R] (a b e : R) {x x' : ℕ → R} {p : ℕ}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = x' k) :
    finsetSumProdDef_8 a b x e p = finsetSumProdDef_8 a b x' e p := by
  unfold finsetSumProdDef_8
  rw [Finset.sum_congr rfl fun k hk ↦ by rw [h k hk], Finset.prod_congr rfl fun k hk ↦ by rw [h k hk]]

private theorem ne_zero_of_weierstrass_lem_11 {F : Type} [Field F] {W : WeierstrassCurve F}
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

private theorem eq_zero_of_weierstrass_lem_8 {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h2 : (2 : F) ≠ 0) {P : W.toAffine.Point}
    {p : ℕ} (hP : addOrderOf P = p) (hp : 3 ≤ p) :
    auxDef_3453 W.a₄ W.a₆ (P.xRep 0) ((2 • P).xRep 0) = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exfalso
    have h0 : addOrderOf (0 : W.toAffine.Point) = p := hP
    rw [addOrderOf_zero] at h0
    omega
  · have := (ne_zero_of_weierstrass_lem_18 h₁ h₂ h₃ h2 h (ne_zero_of_weierstrass_lem_11 h₁ h₃ h hP hp)).2
    simpa only [Affine.Point.xRep_some, Matrix.cons_val_zero] using this

private theorem ne_zero_of_weierstrass_lem_16 {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {P : W.toAffine.Point}
    {p : ℕ} (hP : addOrderOf P = p) (hp : 3 ≤ p) :
    P.xRep 0 ^ 3 + W.a₄ * P.xRep 0 + W.a₆ ≠ 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exfalso
    have h0 : addOrderOf (0 : W.toAffine.Point) = p := hP
    rw [addOrderOf_zero] at h0
    omega
  · have hy := ne_zero_of_weierstrass_lem_11 h₁ h₃ h hP hp
    have e := (W.toAffine.equation_iff x y).1 h.1
    simp only [h₁, h₂, h₃] at e
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
    intro h0
    apply hy
    have : y ^ 2 = 0 := by linear_combination e + h0
    exact pow_eq_zero_iff two_ne_zero |>.1 this

private theorem eq_zero_of_weierstrass_lem_11 {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {P : W.toAffine.Point} {p k : ℕ}
    (hP : addOrderOf P = p) (hk : 2 ≤ k) (hkp : k + 2 ≤ p) :
    auxDef_2332 W.a₄ W.a₆ ((k • P).xRep 0) (P.xRep 0) (((k + 1) • P).xRep 0)
      (((k - 1) • P).xRep 0) = 0 := by
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at hP
    omega
  have aux_sym_10693 : k • P ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  have h := (ne_zero_of_weierstrass_lem_3 h₁ h₂ h₃ aux_sym_10693 hP0 (ne_of_weierstrass_lem hP hk hkp)).2
  have hs : k • P = (k - 1) • P + P := by rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
  rw [← succ_nsmul] at h
  rwa [show k • P - P = (k - 1) • P by rw [hs, add_sub_cancel_right]] at h

private theorem eq_of_weierstrass_lem_33 {F : Type} [Field F] {W : WeierstrassCurve F}
    {P : W.toAffine.Point} {p : ℕ} (hP : addOrderOf P = p) (hp : 1 ≤ p) :
    ((p - 1) • P).xRep 0 = P.xRep 0 := by
  have h : (p - 1) • P + P = 0 := by
    rw [← succ_nsmul, Nat.sub_add_cancel hp, ← hP, addOrderOf_nsmul_eq_zero]
  rw [eq_neg_of_add_eq_zero_left h, Affine.Point.xRep_neg]

theorem aux_lem_31576 : laurentPrimeComplexDef := by
  intro j₀ p T f aux_sym_1391 hp aux_sym_8215 hT hf
  have aux_sym_8343 : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0 := fun k h1 h2 ↦ (hf k h1 h2).1
  set X := complexAnalyticDef_2 f p aux_sym_8343 with h_step_47152
  set A := auxDef_1710 j₀ with h_step_53407
  set B := auxDef_5873 j₀ with h_step_18648
  set D : subringComplexAnalyticDef_2 := -16 * (4 * A ^ 3 + 27 * B ^ 2) with h_step_7547
  have hsL := aux_eq_zero_lem_1772 j₀ (HahnSeries.single 1 1 : LaurentSeries ℂ)
  have hs := fun t : ℂ ↦ aux_eq_zero_lem_1772 j₀ t
  have h_step_31185 : ∀ t, ringHomComplexDef_29 t A = (aux_sym_4300 j₀ t).a₄ := eq_of_complex_lem_724 j₀
  have hBt : ∀ t, ringHomComplexDef_29 t B = (aux_sym_4300 j₀ t).a₆ := eq_of_complex_lem_296 j₀
  have h_step_21322 : ∀ t, ringHomComplexDef_29 t D = (aux_sym_4300 j₀ t).Δ := by
    intro t
    rw [eq_of_weierstrass_lem_50 (hs t).1 (hs t).2.1 (hs t).2.2, ← h_step_31185, ← hBt]
    simp [h_step_7547, map_ofNat]
  have hD0 : ringHomComplexDef_29 0 D ≠ 0 := by
    rw [h_step_21322, eq_of_weierstrass_lem_50 (hs 0).1 (hs 0).2.1 (hs 0).2.2]
    rcases aux_sym_1391 with h | h <;> simp [h, aux_sym_4300]
  set E := complexAnalyticDef_6 D hD0 with h_step_41183
  have h_step_24291 : ∀ k, 0 < k → k < p → laurentRingHomComplexDef (X k) = (k • T).xRep 0 := fun k h1 h2 ↦ by
    rw [h_step_47152, laurent_complex_eq_of_analytic_lem aux_sym_8343 h1 h2, (hf k h1 h2).2]
  have h_step_10031 : ∀ k, 0 < k → k < p → ∀ t, ringHomComplexDef_29 t (X k) = f k t := fun k h1 h2 t ↦
    eq_of_complex_analytic_lem_11 aux_sym_8343 h1 h2 t
  have h_step_42221 : laurentRingHomComplexDef A = (weierstrassLaurentDef ℂ j₀).a₄ := complex_eq_lem_490 j₀
  have h_step_27164 : laurentRingHomComplexDef B = (weierstrassLaurentDef ℂ j₀).a₆ := complex_eq_lem_306 j₀
  have hDL : laurentRingHomComplexDef D = (weierstrassLaurentDef ℂ j₀).Δ := by
    rw [eq_of_weierstrass_lem_50 hsL.1 hsL.2.1 hsL.2.2]
    simp [h_step_7547, h_step_42221, h_step_27164, map_ofNat]
  have h_step_54773 : laurentRingHomComplexDef E = (weierstrassLaurentDef ℂ j₀).Δ⁻¹ := by rw [h_step_41183, aux_eq_lem_8182, hDL]
  have hp1 : 0 < 1 := one_pos
  have h_step_46913 : 1 < p := by omega
  have h_step_53592 : T.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ (aux_sym_2409 (f 1)) := by
    have := (hf 1 hp1 h_step_46913).2
    rwa [one_nsmul] at this
  obtain ⟨T₀, hT₀, h_step_9432⟩ := aux_lem_12076 ℂ j₀ p T (aux_sym_2409 (f 1)) hp aux_sym_8215 hT h_step_53592
  have hx0 : ∀ k, 0 < k → k < p → (k • T₀).xRep 0 = f k 0 := by
    intro k h1 h2
    obtain ⟨x, hx, hc⟩ := h_step_9432 k h1 h2
    rw [(hf k h1 h2).2] at hx
    rw [← hc, ← HahnSeries.ofPowerSeries_injective hx, eq_of_complex_lem_431]
  have hL2 : (2 : LaurentSeries ℂ) ≠ 0 := by
    have h := (map_ne_zero_iff (HahnSeries.C (Γ := ℤ) (R := ℂ)) HahnSeries.C_injective).2
      (two_ne_zero : (2 : ℂ) ≠ 0)
    rwa [map_ofNat] at h
  have h_step_21523 : ∀ᶠ t in 𝓝 (0 : ℂ), ringHomComplexDef_29 t (auxDef_3453 A B (X 1) (X 2)) = 0 := by
    refine aux_sym_984 ?_
    rw [eq_of_ring_hom_lem_65, h_step_42221, h_step_27164, h_step_24291 1 hp1 h_step_46913, h_step_24291 2 two_pos (by omega), one_nsmul]
    exact eq_zero_of_weierstrass_lem_8 hsL.1 hsL.2.1 hsL.2.2 hL2 hT (by omega)
  have hsG : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k ∈ Finset.Icc 2 (p - 2),
      ringHomComplexDef_29 t (auxDef_2332 A B (X k) (X 1) (X (k + 1)) (X (k - 1))) = 0 := by
    refine (Filter.eventually_all_finset _).2 fun k hk ↦ aux_sym_984 ?_
    obtain ⟨aux_sym_6640, aux_sym_969⟩ := Finset.mem_Icc.1 hk
    rw [eq_of_ring_hom_lem_350, h_step_42221, h_step_27164, h_step_24291 k (by omega) (by omega), h_step_24291 1 hp1 h_step_46913,
      h_step_24291 (k + 1) (by omega) (by omega), h_step_24291 (k - 1) (by omega) (by omega), one_nsmul]
    exact eq_zero_of_weierstrass_lem_11 hsL.1 hsL.2.1 hsL.2.2 hT aux_sym_6640 (by omega)
  have h_step_40934 : ∀ᶠ t in 𝓝 (0 : ℂ), ringHomComplexDef_29 t (X (p - 1) - X 1) = 0 := by
    refine aux_sym_984 ?_
    rw [map_sub, h_step_24291 (p - 1) (by omega) (by omega), h_step_24291 1 hp1 h_step_46913, one_nsmul,
      eq_of_weierstrass_lem_33 hT (by omega), sub_self]
  have h_step_42453 : ∀ g : subringComplexAnalyticDef_2, ringHomComplexDef_29 0 g ≠ 0 → ∀ᶠ t in 𝓝 (0 : ℂ), ringHomComplexDef_29 t g ≠ 0 :=
    fun g hg ↦ (aux_sym_4460 g).continuousAt.eventually_ne hg
  have h_step_4451 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k ∈ Finset.Icc 2 (p - 2), ringHomComplexDef_29 t (X k - X 1) ≠ 0 := by
    refine (Filter.eventually_all_finset _).2 fun k hk ↦ h_step_42453 _ ?_
    obtain ⟨aux_sym_6640, aux_sym_969⟩ := Finset.mem_Icc.1 hk
    rw [map_sub, h_step_10031 k (by omega) (by omega), h_step_10031 1 hp1 h_step_46913, ← hx0 k (by omega) (by omega),
      ← hx0 1 hp1 h_step_46913, one_nsmul, sub_ne_zero]
    exact ne_of_weierstrass_lem hT₀ aux_sym_6640 (by omega)
  have aux_sym_4071 : ∀ᶠ t in 𝓝 (0 : ℂ), ringHomComplexDef_29 t (X 1 ^ 3 + A * X 1 + B) ≠ 0 := by
    refine h_step_42453 _ ?_
    have hs0 := hs 0
    simp only [map_add, map_mul, map_pow, h_step_10031 1 hp1 h_step_46913, h_step_31185, hBt, ← hx0 1 hp1 h_step_46913, one_nsmul]
    exact ne_zero_of_weierstrass_lem_16 hs0.1 hs0.2.1 hs0.2.2 hT₀ (by omega)
  have h_step_30293 : ∀ᶠ t in 𝓝 (0 : ℂ), ringHomComplexDef_29 t D ≠ 0 := h_step_42453 D hD0
  let y : ℂ → ℂ := fun t ↦ Classical.choose
    (IsAlgClosed.exists_eq_mul_self (f 1 t ^ 3 + (aux_sym_4300 j₀ t).a₄ * f 1 t + (aux_sym_4300 j₀ t).a₆))
  have hy : ∀ t, f 1 t ^ 3 + (aux_sym_4300 j₀ t).a₄ * f 1 t + (aux_sym_4300 j₀ t).a₆ = y t * y t :=
    fun t ↦ Classical.choose_spec
      (IsAlgClosed.exists_eq_mul_self (f 1 t ^ 3 + (aux_sym_4300 j₀ t).a₄ * f 1 t + (aux_sym_4300 j₀ t).a₆))
  let S : (t : ℂ) → (aux_sym_4300 j₀ t).toAffine.Point := fun t ↦
    if h : (aux_sym_4300 j₀ t).toAffine.Nonsingular (f 1 t) (y t) then Affine.Point.some _ _ h else 0
  set J : subringComplexAnalyticDef_2 := (-48 * A) ^ 3 * E with h_step_5234
  have aux_sym_5952 : (fun t : ℂ ↦ aux_sym_4971 (aux_sym_4300 j₀ t)) = (J : ℂ → ℂ) := by
    funext t
    show _ = ringHomComplexDef_29 t J
    rw [aux_sym_4971, eq_of_weierstrass_lem_32 (hs t).1 (hs t).2.1 (hs t).2.2, div_eq_mul_inv, h_step_5234, map_mul, map_pow,
      map_mul, h_step_41183, eq_of_complex_lem_260, h_step_21322, h_step_31185]
    simp [map_ofNat]
  refine ⟨(finsetSumProdDef_8 A B X E p : subringComplexAnalyticDef_2), S, aux_sym_4460 _, ?_, ?_, ?_, ?_,
    ?_⟩
  · show laurentRingHomComplexDef _ = _
    rw [eq_of_ring_hom_lem_387, h_step_42221, h_step_27164, h_step_54773, eq_of_weierstrass_lem_11 hsL.1 hsL.2.1 hsL.2.2 (by omega) T]
    refine eq_of_finset_lem_319 _ _ _ fun k hk ↦ ?_
    obtain ⟨aux_sym_6640, aux_sym_969⟩ := Finset.mem_Ico.1 hk
    exact h_step_24291 k (by omega) aux_sym_969
  · rw [aux_sym_5952]
    exact aux_sym_4460 J
  · rw [aux_sym_5952]
    show laurentRingHomComplexDef J = _
    rw [h_step_5234, map_mul, map_pow, map_mul, h_step_54773, h_step_42221, aux_sym_4971, eq_of_weierstrass_lem_32 hsL.1 hsL.2.1 hsL.2.2,
      div_eq_mul_inv]
    simp [map_ofNat]
  · filter_upwards [nhdsWithin_le_nhds h_step_30293, self_mem_nhdsWithin] with t hΔ ht
    rw [h_step_21322] at hΔ
    have aux_sym_9449 : t ≠ 0 := ht
    intro h
    rw [aux_sym_4971, div_eq_iff hΔ, eq_of_weierstrass_lem_32 (hs t).1 (hs t).2.1 (hs t).2.2,
      eq_of_weierstrass_lem_50 (hs t).1 (hs t).2.1 (hs t).2.2] at h
    rcases aux_sym_1391 with hj | hj <;> simp [hj, aux_sym_4300] at h
    · exact aux_sym_9449 h
    · exact aux_sym_9449 (pow_eq_zero_iff two_ne_zero |>.1
        (by linear_combination (1 / 2176782336 : ℂ) * h))
  · filter_upwards [h_step_21523, hsG, h_step_40934, h_step_4451, aux_sym_4071, h_step_30293] with t h1 h2 h3 h4 h5 aux_sym_10106
    rw [eq_of_ring_hom_lem_65, h_step_31185, hBt, h_step_10031 1 hp1 h_step_46913, h_step_10031 2 two_pos (by omega)] at h1
    have h2' : ∀ k ∈ Finset.Icc 2 (p - 2), auxDef_2332 (aux_sym_4300 j₀ t).a₄ (aux_sym_4300 j₀ t).a₆
        (f k t) (f 1 t) (f (k + 1) t) (f (k - 1) t) = 0 := fun k hk ↦ by
      obtain ⟨aux_sym_6640, aux_sym_969⟩ := Finset.mem_Icc.1 hk
      have := h2 k hk
      rwa [eq_of_ring_hom_lem_350, h_step_31185, hBt, h_step_10031 k (by omega) (by omega), h_step_10031 1 hp1 h_step_46913,
        h_step_10031 (k + 1) (by omega) (by omega), h_step_10031 (k - 1) (by omega) (by omega)] at this
    rw [map_sub, h_step_10031 (p - 1) (by omega) (by omega), h_step_10031 1 hp1 h_step_46913, sub_eq_zero] at h3
    have h_step_6129 : ∀ k ∈ Finset.Icc 2 (p - 2), f k t ≠ f 1 t := fun k hk ↦ by
      obtain ⟨aux_sym_6640, aux_sym_969⟩ := Finset.mem_Icc.1 hk
      have := h4 k hk
      rwa [map_sub, h_step_10031 k (by omega) (by omega), h_step_10031 1 hp1 h_step_46913, sub_ne_zero] at this
    rw [map_add, map_add, map_mul, map_pow, h_step_10031 1 hp1 h_step_46913, h_step_31185, hBt] at h5
    rw [h_step_21322] at aux_sym_10106
    have aux_sym_5826 : y t ≠ 0 := by
      intro h0
      apply h5
      rw [hy t, h0, mul_zero]
    have hns : (aux_sym_4300 j₀ t).toAffine.Nonsingular (f 1 t) (y t) := by
      refine ((aux_sym_4300 j₀ t).toAffine.equation_iff_nonsingular_of_Δ_ne_zero aux_sym_10106).1 ?_
      rw [Affine.equation_iff]
      simp only [(hs t).1, (hs t).2.1, (hs t).2.2]
      linear_combination (-1 : ℂ) * hy t
    have hSt : S t = Affine.Point.some _ _ hns := by simp [S, hns]
    obtain ⟨h_step_26621, hmul⟩ := lt_of_weierstrass_prime_lem (hs t).1 (hs t).2.1 (hs t).2.2 hp aux_sym_8215
      (fun k ↦ f k t) hns aux_sym_5826 h1 h2' h_step_6129 h3
    rw [hSt]
    refine ⟨h_step_26621, ?_, hmul⟩
    show ringHomComplexDef_29 t (finsetSumProdDef_8 A B X E p) = _
    rw [eq_of_ring_hom_lem_387, eq_of_weierstrass_lem_11 (hs t).1 (hs t).2.1 (hs t).2.2 (by omega), h_step_41183,
      eq_of_complex_lem_260, h_step_21322, h_step_31185, hBt]
    refine eq_of_finset_lem_319 _ _ _ fun k hk ↦ ?_
    obtain ⟨aux_sym_6640, aux_sym_969⟩ := Finset.mem_Ico.1 hk
    rw [h_step_10031 k (by omega) aux_sym_969, hmul k (by omega) aux_sym_969]

end AuxNs3019

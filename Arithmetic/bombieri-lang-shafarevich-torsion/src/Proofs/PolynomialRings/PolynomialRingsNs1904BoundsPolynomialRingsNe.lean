module
public import Proofs.CombinatoricsGraph.PolynomialRingsNs1904CombinatoricsGraphStruct28
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRingsEqPart4

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904

open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.MatrixLinearNs88 Arithmetic2.PolynomialRingsNs260 Arithmetic2.AbelianHeights Fintype Complex
open scoped Nat

variable {g M : ℕ}

private theorem polynomial_rings_ne_zero_lem_150 {M : ℕ} (hM : 0 < M) : matrixLinearDef_1310 M ^ (8 * M) = exp (2 * Real.pi * I / M) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [matrixLinearDef_1310, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private theorem polynomial_rings_eq_lem_2406 {M : ℕ} (hM : 0 < M) (n : ℕ) :
    exp (2 * Real.pi * I / M) ^ n = exp (2 * Real.pi * I / M) ^ (n % M) := by
  refine pow_eq_pow_mod n ?_
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [← Complex.exp_nat_mul, show (M : ℂ) * (2 * Real.pi * I / M) = 2 * Real.pi * I by field_simp]
  exact Complex.exp_two_pi_mul_I

private theorem polynomial_rings_eq_lem_2484 (T : PolynomialRingsNs1592 g M) :
    algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 T.root) =
      algebraMap ℂ (CoreArithmeticStruct348 g) (matrixLinearDef_1310 M) := by
  rw [PolynomialRingsNs1592.witt_subspace_eq_of_mvpoly_poly_lem_474, T.prop_fld_2170,
    show algebraMap ℂ (WittSubspaceStruct322 g) (matrixLinearDef_1310 M) =
      algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (algebraMap ℂ (combinatoricsGraphDef_64 g) (matrixLinearDef_1310 M)) from rfl,
    polynomial_rings_eq_lem_6670, AlgHom.commutes]

theorem PolynomialRingsNs1592.polynomial_rings_eq_lem_3476 (T : PolynomialRingsNs1592 g M) (hM : 0 < M) (n : ℕ) :
    algebraMap ℂ (CoreArithmeticStruct348 g) (exp (2 * Real.pi * I / M) ^ n) =
      algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.root ^ (8 * M * (n % M)))) := by
  rw [polynomial_rings_eq_lem_2406 hM, ← polynomial_rings_ne_zero_lem_150 hM, ← pow_mul]
  simp only [map_pow, polynomial_rings_eq_lem_2484]

theorem PolynomialRingsNs1592.polynomial_rings_eq_lem_1250 (T : PolynomialRingsNs1592 g M) (E : Fin g → CoreArithmeticNs3768 g M) :
    algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.D E)) = T.c * injDef_124 g (matrixDetDef_70 M E) := by
  rw [PolynomialRingsNs1592.witt_subspace_eq_of_mvpoly_poly_lem_474, T.prop_fld_230, matrix_linear_eq_lem_6366]

theorem polynomial_rings_prop_lem_1124 (T : PolynomialRingsNs1592 g M) {N : ℕ} {k : Fin T.r}
    (P : SchemesCurvesNs168 (T.WittSubspaceStruct212 N k) (CoreArithmeticNs3768 g M) g (coreArithmeticDef_2682 (g := g) M))
    (hPc : P.val_fld_3646 = coreArithmeticDef_194 M) (h_step_hyp_25710 : P.volume = coreArithmeticDef_1162 g T.c) (E : Fin g → CoreArithmeticNs3768 g M)
    (j : Fin g) (e : CoreArithmeticNs3768 g M) :
    ∑ l, P.mvpolyPolyMvpolyDef_354 E j l * coreArithmeticDef_194 M e l =
      algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.D (Function.update E j e))) := by
  have h := P.sum_eq_lem_2608 E j e
  rw [hPc] at h
  rw [h, P.matrix_det_eq_fld, h_step_hyp_25710, hPc, matrix_det_eq_lem_86, PolynomialRingsNs1592.polynomial_rings_eq_lem_1250]

theorem polynomial_rings_prop_lem_722 (T : PolynomialRingsNs1592 g M) {N : ℕ} {k : Fin T.r}
    (P : SchemesCurvesNs168 (T.WittSubspaceStruct212 N k) (CoreArithmeticNs3768 g M) g (coreArithmeticDef_2682 (g := g) M))
    (h_eq_hyp_4996 : ∀ j f, P.deriv j f = coreArithmeticDef_2636 j f) (E : Fin g → CoreArithmeticNs3768 g M) (j : Fin g)
    (a b : CoreArithmeticNs3768 g M) :
    coreArithmeticDef_2682 M b * P.field E j (coreArithmeticDef_2682 M a) - coreArithmeticDef_2682 M a * P.field E j (coreArithmeticDef_2682 M b) =
      ∑ l, P.mvpolyPolyMvpolyDef_354 E j l * (coreArithmeticDef_2682 M b * coreArithmeticDef_2636 l (coreArithmeticDef_2682 M a) -
        coreArithmeticDef_2682 M a * coreArithmeticDef_2636 l (coreArithmeticDef_2682 M b)) := by
  simp [SchemesCurvesNs168.field, Finset.mul_sum, ← Finset.sum_sub_distrib, h_eq_hyp_4996]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem polynomial_rings_prop_lem_1676 (T : PolynomialRingsNs1592 g M) (hM : 0 < M) (h2 : 2 ∣ M) {N : ℕ} {k : Fin T.r}
    (P : SchemesCurvesNs168 (T.WittSubspaceStruct212 N k) (CoreArithmeticNs3768 g M) g (coreArithmeticDef_2682 (g := g) M))
    (h_eq_hyp_4996 : ∀ j f, P.deriv j f = coreArithmeticDef_2636 j f) (hPc : P.val_fld_3646 = coreArithmeticDef_194 M)
    (h_step_hyp_25710 : P.volume = coreArithmeticDef_1162 g T.c) (E : Fin g → CoreArithmeticNs3768 g M) (j : Fin g) {a b c d : CoreArithmeticNs3768 g M}
    (h : IsCombinatoricsGraphMemPred6 a b c d) :
    ∃ (q : CombinatoricsGraphStruct12 g → CombinatoricsGraphStruct28 g M) (n : CombinatoricsGraphStruct12 g → ℕ),
      (2 : CoreArithmeticStruct348 g) ^ g * injDef_124 g (matrixSumMatrixDef_10 M c) * injDef_124 g (matrixSumMatrixDef_10 M d) *
          (coreArithmeticDef_2682 M b * P.field E j (coreArithmeticDef_2682 M a) -
            coreArithmeticDef_2682 M a * P.field E j (coreArithmeticDef_2682 M b)) =
        ∑ p, algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.root ^ (8 * M * (n p % M)) *
          X (Sum.inl (T.val_fld_4770.symm (q p).2.2.1)) * T.D (Function.update E j (q p).2.2.2))) *
            coreArithmeticDef_2682 M (q p).1 * coreArithmeticDef_2682 M (q p).2.1 := by
  obtain ⟨q, n, hw⟩ := sum_eq_lem_608 hM h2 h
  refine ⟨q, n, ?_⟩
  rw [polynomial_rings_prop_lem_722 T P h_eq_hyp_4996, Finset.mul_sum]
  simp_rw [show ∀ l, (2 : CoreArithmeticStruct348 g) ^ g * injDef_124 g (matrixSumMatrixDef_10 M c) * injDef_124 g (matrixSumMatrixDef_10 M d) *
      (P.mvpolyPolyMvpolyDef_354 E j l * (coreArithmeticDef_2682 M b * coreArithmeticDef_2636 l (coreArithmeticDef_2682 M a) -
        coreArithmeticDef_2682 M a * coreArithmeticDef_2636 l (coreArithmeticDef_2682 M b))) =
      P.mvpolyPolyMvpolyDef_354 E j l * ((2 : CoreArithmeticStruct348 g) ^ g * injDef_124 g (matrixSumMatrixDef_10 M c) * injDef_124 g (matrixSumMatrixDef_10 M d) *
        (coreArithmeticDef_2682 M b * coreArithmeticDef_2636 l (coreArithmeticDef_2682 M a) -
          coreArithmeticDef_2682 M a * coreArithmeticDef_2636 l (coreArithmeticDef_2682 M b))) from fun l => by ring, hw,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs := polynomial_rings_prop_lem_1124 T P hPc h_step_hyp_25710 E j (q p).2.2.2
  simp only [map_mul, PolynomialRingsNs1592.polynomial_rings_eq_lem_2284, ← PolynomialRingsNs1592.polynomial_rings_eq_lem_3476 T hM, ← hs,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

section Bounds

variable {σ : Type}

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_220 {a b : ℕ} {P : MvPolynomial σ ℤ} (hab : a ≤ b) (h : Bounded2 a P) : Bounded2 b P :=
  (combinatorics_graph_eq_lem_6106 σ σ a b P P).1 hab h

private theorem matrix_linear_prop_of_mvpoly_poly_lem_318 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 a P) (hQ : Bounded2 b Q) :
    Bounded2 (a + b) (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ a b P Q).2.2.2.2.2.2.1 hP hQ

private theorem matrix_linear_prop_of_mvpoly_poly_lem_24 {a : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 a P) (e : ℕ) : Bounded2 (e * a) (P ^ e) :=
  (combinatorics_graph_eq_lem_6106 σ σ a a P P).2.2.2.2.2.2.2.1 hP e

private theorem mvpoly_poly_eq_lem_1908 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ 1 1 (X i) (X i)).2.2.1 i

private theorem mvpoly_poly_card_eq_lem_10 (m : ℕ) : Bounded2 m (C (m : ℤ) : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ m m 0 0).2.2.2.1 m (by simpa using (Nat.lt_two_pow_self).le)

private theorem card_sum_mem_of_mvpoly_poly_lem_24 {ι : Type} [Fintype ι] {a : ℕ} (f : ι → MvPolynomial σ ℤ) (h : ∀ i, Bounded2 a (f i)) :
    Bounded2 (a + Fintype.card ι) (∑ i, f i) :=
  ((combinatorics_graph_eq_lem_6106 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ f fun i _ => h i).1

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_172 {a : ℕ} (p : Prop) [Decidable p] {P : MvPolynomial σ ℤ} (h : Bounded2 a P) :
    Bounded2 a (if p then P else 0) := by
  split_ifs
  · exact h
  · exact (combinatorics_graph_eq_lem_6106 σ σ a a P P).2.1

end Bounds

theorem PolynomialRingsBoundsNs2.polynomial_rings_le_lem_1322 {T : PolynomialRingsNs1592 g M} {s : ℕ} (hs : PolynomialRingsBoundsNs2 T s) :
    card (CoreArithmeticNs3768 g M) ≤ s := by
  obtain ⟨τ, _, y, hy, sumDef_588⟩ := hs.sized
  have h := sumDef_588.2.1
  have hc : card (CoreArithmeticNs3768 g M) = card T.cone.θ := (Fintype.card_congr T.val_fld_4770).symm
  simp only [Fintype.card_sum] at h
  omega

private theorem sum_eq_lem_192 {X L A B R : Type} [Fintype X] [Fintype L] [DecidableEq L] [CommRing A]
    [CommRing B] [CommRing R] (h_eventually_hyp_180 : A →+* B) (h_sum_eventually_hyp : B →+* R) (c : X → Prop) [DecidablePred c] (pr : X → L)
    (f : X → A) (w : L → R) :
    ∑ p, h_sum_eventually_hyp (h_eventually_hyp_180 (∑ x, if c x ∧ pr x = p then f x else 0)) * w p =
      ∑ x, if c x then h_sum_eventually_hyp (h_eventually_hyp_180 (f x)) * w (pr x) else 0 := by
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hc : c x
  · simp only [hc, true_and, apply_ite h_eventually_hyp_180, apply_ite h_sum_eventually_hyp, map_zero, ite_mul, zero_mul, ↓reduceIte]
    rw [Finset.sum_ite_eq]
    simp
  · simp [hc]

open scoped Classical in
theorem polynomial_rings_prop_lem_1590 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hA : IsWittSubspaceEqPred448 G) {s : ℕ} {T : PolynomialRingsNs1592 g M}
    (hL : IsWittSubspaceExistsPred62 g M) (hs : PolynomialRingsBoundsNs2 T s) {N : ℕ} (k : Fin T.r)
    (P : SchemesCurvesNs168 (T.WittSubspaceStruct212 N k) (CoreArithmeticNs3768 g M) g (coreArithmeticDef_2682 (g := g) M))
    (h_eq_hyp_4996 : ∀ j f, P.deriv j f = coreArithmeticDef_2636 j f) (hPc : P.val_fld_3646 = coreArithmeticDef_194 M)
    (h_step_hyp_25710 : P.volume = coreArithmeticDef_1162 g T.c) (E : Fin g → CoreArithmeticNs3768 g M) (j : Fin g) (a b : CoreArithmeticNs3768 g M) :
    ∃ Q : CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ,
      (∀ p, Bounded2 (G^[7] s) (Q p)) ∧
      ((2 ^ g * ((G^[2] s)!) ^ 2 : ℕ) : CoreArithmeticStruct348 g) *
          algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.ch k)) ^ 2 *
          (coreArithmeticDef_2682 M b * P.field E j (coreArithmeticDef_2682 M a) -
            coreArithmeticDef_2682 M a * P.field E j (coreArithmeticDef_2682 M b)) =
        ∑ p, algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (Q p)) * coreArithmeticDef_2682 M p.1 *
          coreArithmeticDef_2682 M p.2 := by
  classical
  have hM : 0 < M := hL.2.1
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hL.2.2.1
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  obtain ⟨r₂, hr₂⟩ : ∃ r : CoreArithmeticNs3768 g M, ∀ i, (r.1 i : ℕ) = ((a.1 i : ℕ) + b.1 i + a.1 i) % 2 ∧
      (r.2 i : ℕ) = ((a.2 i : ℕ) + b.2 i + a.2 i) % 2 :=
    ⟨(fun i => ⟨_, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) hM2⟩,
      fun i => ⟨_, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) hM2⟩), fun i => ⟨rfl, rfl⟩⟩
  have hEven : ∀ c d, IsMatrixLinearEqPred618 c a → IsMatrixLinearEqPred618 d r₂ → IsCombinatoricsGraphMemPred6 a b c d := by
    intro c d hc hd i
    obtain ⟨h1, h_eq_hyp_8490⟩ := hc i
    obtain ⟨h3, h_eq_hyp_9622⟩ := hd i
    obtain ⟨h4, h_eq_hyp_1048⟩ := hr₂ i
    constructor <;> rw [Nat.even_iff] <;> omega
  have h_eq_hyp_322 : ∀ c d, ∃ (q : CombinatoricsGraphStruct12 g → CombinatoricsGraphStruct28 g M) (n : CombinatoricsGraphStruct12 g → ℕ),
      IsMatrixLinearEqPred618 c a → IsMatrixLinearEqPred618 d r₂ →
      (2 : CoreArithmeticStruct348 g) ^ g * injDef_124 g (matrixSumMatrixDef_10 M c) * injDef_124 g (matrixSumMatrixDef_10 M d) *
          (coreArithmeticDef_2682 M b * P.field E j (coreArithmeticDef_2682 M a) -
            coreArithmeticDef_2682 M a * P.field E j (coreArithmeticDef_2682 M b)) =
        ∑ p, algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.root ^ (8 * M * (n p % M)) *
          X (Sum.inl (T.val_fld_4770.symm (q p).2.2.1)) * T.D (Function.update E j (q p).2.2.2))) *
            coreArithmeticDef_2682 M (q p).1 * coreArithmeticDef_2682 M (q p).2.1 := by
    intro c d
    by_cases hcd : IsMatrixLinearEqPred618 c a ∧ IsMatrixLinearEqPred618 d r₂
    · obtain ⟨q, n, h⟩ := polynomial_rings_prop_lem_1676 T hM h2 P h_eq_hyp_4996 hPc h_step_hyp_25710 E j (hEven c d hcd.1 hcd.2)
      exact ⟨q, n, fun _ _ => h⟩
    · exact ⟨fun _ => (a, a, a, a), fun _ => 0, fun h1 h3 => absurd ⟨h1, h3⟩ hcd⟩
  choose q n hq using h_eq_hyp_322
  obtain ⟨N₁, U₁, hN₁, h_step_hyp_26290, hU₁, hch₁⟩ := mvpoly_poly_sum_exists_lem_56 hG hA hs k a
  obtain ⟨N₂, U₂, hN₂, h_le_hyp_15194, hU₂, hch₂⟩ := mvpoly_poly_sum_exists_lem_56 hG hA hs k r₂
  obtain ⟨K₁, hK₁⟩ : N₁ ∣ (G^[2] s)! := Nat.dvd_factorial hN₁ h_step_hyp_26290
  obtain ⟨K₂, hK₂⟩ : N₂ ∣ (G^[2] s)! := Nat.dvd_factorial hN₂ h_le_hyp_15194
  set term : CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M × CombinatoricsGraphStruct12 g → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ :=
    fun x => C ((K₁ * K₂ : ℕ) : ℤ) * U₁ x.1 * U₂ x.2.1 * (T.root ^ (8 * M * (n x.1 x.2.1 x.2.2 % M)) *
      X (Sum.inl (T.val_fld_4770.symm (q x.1 x.2.1 x.2.2).2.2.1)) * T.D (Function.update E j (q x.1 x.2.1 x.2.2).2.2.2))
    with h_abs_hyp_36
  refine ⟨fun p => ∑ x, if (IsMatrixLinearEqPred618 x.1 a ∧ IsMatrixLinearEqPred618 x.2.1 r₂) ∧
    ((q x.1 x.2.1 x.2.2).1, (q x.1 x.2.1 x.2.2).2.1) = p then term x else 0, fun p => ?_, ?_⟩
  · have hMs : M ≤ s := by have := hs.level; omega
    have hgs : g ≤ s := by have := hs.level; omega
    have hcc := hs.polynomial_rings_le_lem_1322
    have h5 : ∀ i, i ≤ 5 → G^[i] s ≤ G^[5] s := fun i hi => CoreArithmeticNs3170.core_arithmetic_le_lem_2330 hG hi le_rfl
    have h_step_hyp_54196 : 1000 ≤ G^[2] s := CoreArithmeticNs3170.core_arithmetic_le_lem_2840 hG s
    have val_fld_6084 : (G^[2] s)! ≤ G^[3] s := CoreArithmeticNs3170.core_arithmetic_le_lem_62 hG le_rfl
    have hK : K₁ * K₂ ≤ G^[5] s := by
      have schemes_curves_mem_lem_272 : K₁ ≤ (G^[2] s)! := hK₁ ▸ Nat.le_mul_of_pos_left K₁ hN₁
      have core_arithmetic_eq_lem_1694 : K₂ ≤ (G^[2] s)! := hK₂ ▸ Nat.le_mul_of_pos_left K₂ hN₂
      exact (Nat.mul_le_mul schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694).trans ((CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG val_fld_6084 val_fld_6084).trans (h5 4 (by norm_num)))
    have h_dvd_hyp_98 : 8 * s * s * s ≤ G^[5] s := by
      have a1 : 8 * s ≤ G^[3] s := CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG (by omega) (CoreArithmeticNs3170.core_arithmetic_le_lem_262 hG 2 s)
      have a2 : 8 * s * s ≤ G^[4] s := CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG a1 (CoreArithmeticNs3170.core_arithmetic_le_lem_262 hG 3 s)
      exact CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG a2 (CoreArithmeticNs3170.core_arithmetic_le_lem_262 hG 4 s)
    have h_le_hyp_10968 : s ≤ G^[5] s := CoreArithmeticNs3170.core_arithmetic_le_lem_262 hG 5 s
    have hV : 6 * G^[5] s ≤ G^[6] s := by
      have core_arithmetic_eq_lem_23628 : 6 ≤ G^[5] s := by have := h5 2 (by norm_num); omega
      exact (Nat.mul_le_mul_right _ core_arithmetic_eq_lem_23628).trans (CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG le_rfl le_rfl)
    have h_step_hyp_37876 : ∀ x, Bounded2 (G^[6] s) (term x) := by
      intro x
      have he : 8 * M * (n x.1 x.2.1 x.2.2 % M) * s ≤ G^[5] s := by
        have h_le_hyp_11278 : n x.1 x.2.1 x.2.2 % M ≤ s := (Nat.mod_lt _ hM).le.trans hMs
        refine le_trans ?_ h_dvd_hyp_98
        gcongr
      have hb := matrix_linear_prop_of_mvpoly_poly_lem_318 (matrix_linear_prop_of_mvpoly_poly_lem_318 (matrix_linear_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_card_eq_lem_10 (σ := T.cone.θ ⊕ T.cone.η) (K₁ * K₂))
        (hU₁ x.1)) (hU₂ x.2.1)) (matrix_linear_prop_of_mvpoly_poly_lem_318 (matrix_linear_prop_of_mvpoly_poly_lem_318 (matrix_linear_prop_of_mvpoly_poly_lem_24 hs.forms.2.2.2
          (8 * M * (n x.1 x.2.1 x.2.2 % M))) (mvpoly_poly_eq_lem_1908 (Sum.inl (T.val_fld_4770.symm (q x.1 x.2.1 x.2.2).2.2.1))))
          (hs.forms.2.1 (Function.update E j (q x.1 x.2.1 x.2.2).2.2.2)))
      refine polynomial_rings_prop_of_mvpoly_poly_lem_220 ?_ hb
      have := h5 2 (by norm_num)
      omega
    have hcard : Fintype.card (CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M × CombinatoricsGraphStruct12 g) ≤ G^[6] s := by
      have h_step_hyp_22396 : card (CombinatoricsGraphStruct12 g) = 2 * (2 ^ g * 2 ^ g) := by simp [CombinatoricsGraphStruct12]
      rw [Fintype.card_prod (CoreArithmeticNs3768 g M), Fintype.card_prod (CoreArithmeticNs3768 g M) (CombinatoricsGraphStruct12 g), h_step_hyp_22396]
      have mvpoly_poly_eq_lem_1986 : 2 ^ g ≤ G^[1] s := (pow_le_pow_right₀ (by norm_num) hgs).trans (CoreArithmeticNs3170.core_arithmetic_le_lem_770 hG le_rfl)
      have polynomial_rings_eq_lem_4406 : 2 ^ g * 2 ^ g ≤ G^[2] s := CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG mvpoly_poly_eq_lem_1986 mvpoly_poly_eq_lem_1986
      have polynomial_rings_eq_lem_3516 : 2 * (2 ^ g * 2 ^ g) ≤ G^[3] s := CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG (by omega) polynomial_rings_eq_lem_4406
      have polynomial_rings_exists_lem_690 : card (CoreArithmeticNs3768 g M) * (2 * (2 ^ g * 2 ^ g)) ≤ G^[4] s :=
        CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG (hcc.trans (CoreArithmeticNs3170.core_arithmetic_le_lem_262 hG 3 s)) polynomial_rings_eq_lem_3516
      have core_arithmetic_le_lem_4402 : card (CoreArithmeticNs3768 g M) * (card (CoreArithmeticNs3768 g M) * (2 * (2 ^ g * 2 ^ g))) ≤ G^[5] s :=
        CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG (hcc.trans (CoreArithmeticNs3170.core_arithmetic_le_lem_262 hG 4 s)) polynomial_rings_exists_lem_690
      exact core_arithmetic_le_lem_4402.trans (CoreArithmeticNs3170.core_arithmetic_le_lem_2330 hG (show 5 ≤ 6 by norm_num) le_rfl)
    exact polynomial_rings_prop_of_mvpoly_poly_lem_220 (CoreArithmeticNs3170.log_le_lem_14 hG le_rfl hcard) (card_sum_mem_of_mvpoly_poly_lem_24 _ fun x => polynomial_rings_prop_of_mvpoly_poly_lem_172 _ (h_step_hyp_37876 x))
  · have hF : ((2 ^ g * ((G^[2] s)!) ^ 2 : ℕ) : CoreArithmeticStruct348 g) = ((K₁ * K₂ : ℕ) : CoreArithmeticStruct348 g) * N₁ * N₂ * 2 ^ g := by
      have h : ((G^[2] s)!) ^ 2 = N₁ * K₁ * (N₂ * K₂) := by rw [sq, ← hK₁, ← hK₂]
      rw [h]
      push_cast
      ring
    have hcd : ∀ c d, ((K₁ * K₂ : ℕ) : CoreArithmeticStruct348 g) *
        (algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (U₁ c)) *
          (if IsMatrixLinearEqPred618 c a then injDef_124 g (matrixSumMatrixDef_10 M c) else 0)) *
        (algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (U₂ d)) *
          (if IsMatrixLinearEqPred618 d r₂ then injDef_124 g (matrixSumMatrixDef_10 M d) else 0)) *
        ((2 : CoreArithmeticStruct348 g) ^ g * (coreArithmeticDef_2682 M b * P.field E j (coreArithmeticDef_2682 M a) -
            coreArithmeticDef_2682 M a * P.field E j (coreArithmeticDef_2682 M b))) =
        ∑ i, if IsMatrixLinearEqPred618 c a ∧ IsMatrixLinearEqPred618 d r₂ then
          algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (term (c, d, i))) *
            coreArithmeticDef_2682 M (q c d i).1 * coreArithmeticDef_2682 M (q c d i).2.1 else 0 := by
      intro c d
      by_cases hc : IsMatrixLinearEqPred618 c a
      · by_cases hd : IsMatrixLinearEqPred618 d r₂
        · simp only [hc, hd, and_self, ↓reduceIte]
          have h := hq c d hc hd
          calc _ = ((K₁ * K₂ : ℕ) : CoreArithmeticStruct348 g) *
                algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (U₁ c)) *
                algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (U₂ d)) *
                ((2 : CoreArithmeticStruct348 g) ^ g * injDef_124 g (matrixSumMatrixDef_10 M c) * injDef_124 g (matrixSumMatrixDef_10 M d) *
                  (coreArithmeticDef_2682 M b * P.field E j (coreArithmeticDef_2682 M a) -
                    coreArithmeticDef_2682 M a * P.field E j (coreArithmeticDef_2682 M b))) := by ring
            _ = _ := by
              rw [h, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [h_abs_hyp_36, map_mul, map_natCast]
              ring
        · simp [hd]
      · simp [hc]
    calc _ = ((K₁ * K₂ : ℕ) : CoreArithmeticStruct348 g) *
          ((N₁ : CoreArithmeticStruct348 g) * algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.ch k))) *
          ((N₂ : CoreArithmeticStruct348 g) * algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.ch k))) *
          ((2 : CoreArithmeticStruct348 g) ^ g * (coreArithmeticDef_2682 M b * P.field E j (coreArithmeticDef_2682 M a) -
            coreArithmeticDef_2682 M a * P.field E j (coreArithmeticDef_2682 M b))) := by
          rw [hF]
          ring
      _ = ∑ c, ∑ d, ∑ i, if IsMatrixLinearEqPred618 c a ∧ IsMatrixLinearEqPred618 d r₂ then
          algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (term (c, d, i))) *
            coreArithmeticDef_2682 M (q c d i).1 * coreArithmeticDef_2682 M (q c d i).2.1 else 0 := by
          rw [hch₁, hch₂, mul_assoc ((K₁ * K₂ : ℕ) : CoreArithmeticStruct348 g), Finset.sum_mul_sum, Finset.mul_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← hcd c d]
          ring
      _ = _ := by
          have hl := sum_eq_lem_192 (Ideal.Quotient.mk T.cone.I) (algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g))
            (fun x : CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M × CombinatoricsGraphStruct12 g =>
              IsMatrixLinearEqPred618 x.1 a ∧ IsMatrixLinearEqPred618 x.2.1 r₂)
            (fun x => ((q x.1 x.2.1 x.2.2).1, (q x.1 x.2.1 x.2.2).2.1)) term
            (fun p => coreArithmeticDef_2682 M p.1 * coreArithmeticDef_2682 M p.2)
          beta_reduce at hl
          simp only [mul_assoc] at hl ⊢
          rw [hl, Fintype.sum_prod_type]
          simp only [Fintype.sum_prod_type]

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904

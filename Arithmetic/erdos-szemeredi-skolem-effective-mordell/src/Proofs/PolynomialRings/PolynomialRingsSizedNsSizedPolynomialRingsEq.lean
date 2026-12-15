module
public import Proofs.MatrixLinear.SharpFormCoreArithmeticNs3768

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm.PolynomialRingsSizedNs

theorem polynomial_rings_eq_lem_1754 (a : ℕ) : sumDef_256 a 0 = 1 := by simp [sumDef_256]

theorem polynomial_rings_le_lem_880 (a k : ℕ) : sumDef_256 a (k + 1) = 1000 * (a + 1) * sumDef_256 a k := by
  simp only [sumDef_256, pow_succ']

theorem polynomial_rings_le_lem_1688 (a k : ℕ) : 1 ≤ sumDef_256 a k := Nat.one_le_pow _ _ (by omega)

theorem abelian_heights_le_lem_298 (a k : ℕ) : 0 < sumDef_256 a k := polynomial_rings_le_lem_1688 a k

theorem abelian_heights_le_lem_308 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : sumDef_256 a k ≤ sumDef_256 a k' :=
  Nat.pow_le_pow_right (by omega) h

theorem polynomial_rings_le_lem_1804 {a a' : ℕ} (k : ℕ) (h : a ≤ a') : sumDef_256 a k ≤ sumDef_256 a' k :=
  Nat.pow_le_pow_left (by omega) k

theorem matrix_linear_le_lem_2212 {a a' k k' : ℕ} (ha : a ≤ a') (hk : k ≤ k') : sumDef_256 a k ≤ sumDef_256 a' k' :=
  (polynomial_rings_le_lem_1804 k ha).trans (abelian_heights_le_lem_308 a' hk)

theorem polynomial_rings_le_lem_1240 (a j k : ℕ) : sumDef_256 a (j + k) = sumDef_256 a j * sumDef_256 a k := pow_add _ _ _

theorem polynomial_rings_le_lem_1780 (a k : ℕ) : k ≤ sumDef_256 a k :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) k)

theorem polynomial_rings_le_lem_1914 {a k : ℕ} (hk : 1 ≤ k) : a ≤ sumDef_256 a k := by
  have h1 : a ≤ sumDef_256 a 1 := by simp only [sumDef_256, pow_one]; omega
  exact h1.trans (abelian_heights_le_lem_308 a hk)

theorem polynomial_rings_le_lem_844 (a j k : ℕ) : sumDef_256 a j + sumDef_256 a k ≤ sumDef_256 a (max j k + 1) := by
  have hj := abelian_heights_le_lem_308 a (le_max_left j k)
  have hk := abelian_heights_le_lem_308 a (le_max_right j k)
  rw [polynomial_rings_le_lem_880]
  have : 2 * sumDef_256 a (max j k) ≤ 1000 * (a + 1) * sumDef_256 a (max j k) := Nat.mul_le_mul_right _ (by omega)
  omega

theorem polynomial_rings_le_lem_1326 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem polynomial_rings_le_lem_734 (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)

open MvPolynomial

section Sized
variable {X X' L L' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {f : K}

theorem polynomial_rings_prop_lem_1226 (hX : 1 ≤ X) (h_step_hyp_30444 : X ≤ X') (hL : L ≤ L') (h : Sized2 X L y f) : Sized2 X' L' y f := by
  obtain ⟨P, hP, hS, he⟩ := h
  obtain ⟨hd, hn⟩ := hS
  refine ⟨P, hP, ⟨hd.trans (polynomial_rings_le_lem_1326 hL), hn.trans ?_⟩, he⟩
  exact (Nat.pow_le_pow_left h_step_hyp_30444 _).trans (Nat.pow_le_pow_right (hX.trans h_step_hyp_30444) (polynomial_rings_le_lem_1326 hL))

theorem mvpoly_poly_supp_le_lem_60 (hX : 1 ≤ X) : Sized2 X L y (0 : K) := by
  refine ⟨MvPolynomial.X none, X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [totalDegree_X]
    exact (by norm_num : 1 ≤ 2).trans (polynomial_rings_le_lem_734 L)
  · classical
    simp [Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48, support_X, coeff_X]
    exact Nat.one_le_pow _ _ hX

theorem polynomial_rings_ne_zero_lem_462 (hX : 2 ≤ X) : Sized2 X L y (1 : K) := by
  classical
  have coeff_ne_zero_of_val_lem : (Finsupp.single none 1 : Option σ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  refine ⟨MvPolynomial.X none - 1, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
    simp at this
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    exact (by norm_num : max 1 0 ≤ 2).trans (polynomial_rings_le_lem_734 L)
  · have hs : (MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
      intro m hm
      rw [mem_support_iff, coeff_sub, coeff_X, coeff_one] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hc
      push Not at hc
      simp [Ne.symm hc.1, Ne.symm hc.2] at hm
    calc Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 (MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ)
        ≤ ∑ m ∈ {Finsupp.single none 1, 0}, ((MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ).coeff m).natAbs :=
          Finset.sum_le_sum_of_subset hs
      _ = 2 := by
          rw [Finset.sum_pair coeff_ne_zero_of_val_lem]
          simp [coeff_X, coeff_one, coeff_ne_zero_of_val_lem, coeff_ne_zero_of_val_lem.symm]
      _ ≤ X := hX
      _ ≤ X ^ size L := Nat.le_self_pow (by have := polynomial_rings_le_lem_734 L; omega) X
end Sized

variable {F : Type} [Field F] {𝒢 : Germ F} {X X' L L' a a' : ℕ}

theorem convex_measure_le_lem_4266 (hX : 1 ≤ X) : 𝒢.MatrixLinearNs2330 X L 0 := ⟨𝒢.z.A.zero_mem, mvpoly_poly_supp_le_lem_60 hX⟩

theorem polynomial_rings_le_lem_974 (hX : 2 ≤ X) : 𝒢.MatrixLinearNs2330 X L 1 := ⟨𝒢.z.A.one_mem, polynomial_rings_ne_zero_lem_462 hX⟩

theorem polynomial_rings_le_lem_1544 (hX : 1 ≤ X) (h_step_hyp_30444 : X ≤ X') (hL : L ≤ L') {f : 𝒢.K} (h : 𝒢.MatrixLinearNs2330 X L f) : 𝒢.MatrixLinearNs2330 X' L' f :=
  ⟨h.1, polynomial_rings_prop_lem_1226 hX h_step_hyp_30444 hL h.2⟩

theorem polynomial_rings_prop_lem_1452 (hX : 1 ≤ X) (h_step_hyp_30444 : X ≤ X') (hL : L ≤ L') {κ : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K}
    (h : 𝒢.WittSubspaceNs64 X L v) : 𝒢.WittSubspaceNs64 X' L' v :=
  ⟨h.1, fun b i => polynomial_rings_le_lem_1544 hX h_step_hyp_30444 hL (h.2 b i)⟩

theorem polynomial_rings_prop_of_inj_lem_44 {κ κ' : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (h : 𝒢.WittSubspaceNs64 X L v) (e : κ' → κ)
    (he : Function.Injective e) : 𝒢.WittSubspaceNs64 X L (v ∘ e) :=
  ⟨h.1.comp e he, fun b i => h.2 (e b) i⟩

theorem witt_subspace_eq_lem_12 (hX : 1 ≤ X) (ha : a ≤ a') (h_step_hyp_30444 : X ≤ X') (hL : L ≤ L') {ι : Type} [Fintype ι] {f : ι → 𝒢.K}
    (h : 𝒢.WittSubspaceNs36 a X L f) : 𝒢.WittSubspaceNs36 a' X' L' f :=
  ⟨h.1.trans ha, fun l => ⟨polynomial_rings_le_lem_1544 hX h_step_hyp_30444 hL (h.2 l).1, (h.2 l).2⟩⟩

theorem polynomial_rings_prop_lem_456 {𝒢 : Germ ℚ} (hX : 1 ≤ X) (h_step_hyp_30444 : X ≤ X') (hL : L ≤ L') {J : ℝ} {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (h : 𝒢.CoreArithmeticNs172 a X L J f) : 𝒢.CoreArithmeticNs172 a X' L' J f :=
  ⟨witt_subspace_eq_lem_12 hX le_rfl h_step_hyp_30444 hL h.1, h.2⟩

theorem polynomial_rings_prop_lem_1086 {𝒢 : Germ ℚ} (ha : a ≤ a') {J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (h : 𝒢.CoreArithmeticNs172 a X L J f) : 𝒢.CoreArithmeticNs172 a' X L J f :=
  ⟨⟨h.1.1.trans ha, h.1.2⟩, h.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) matrix_eq_zero_lem_168)⟩

section Laws
variable [CharZero F]

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 (hR : MvpolyPolySumStruct8) (𝒢 : Germ F) (d : Derivation ℚ 𝒢.K 𝒢.K) (h : ∀ i, d (𝒢.T i) = 0) :
    d = 0 := by
  rw [(hR F 𝒢 0 0 0).2.2.1 d]
  simp [h]

theorem polynomial_rings_eq_lem_26 (hR : MvpolyPolySumStruct8) (𝒢 : Germ F) {d d' : Derivation ℚ 𝒢.K 𝒢.K} (h : ∀ i, d (𝒢.T i) = d' (𝒢.T i)) :
    d = d' :=
  sub_eq_zero.1 (polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 hR 𝒢 _ fun i => by simp [h i])

theorem polynomial_rings_eq_zero_lem_134 (hR : MvpolyPolySumStruct8) (𝒢 : Germ F) (i j : Fin 𝒢.s) : ⁅𝒢.D i, 𝒢.D j⁆ = 0 :=
  polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 hR 𝒢 _ fun k => by
    rw [Derivation.commutator_apply, 𝒢.dual, 𝒢.dual]
    split_ifs <;> simp

theorem polynomial_rings_le_lem_1828 (hR : MvpolyPolySumStruct8) (𝒢 : Germ F) (hX : 2 ≤ X) (i : Fin 𝒢.s) : 𝒢.MatrixLinearNs2330 X L (𝒢.T i) :=
  ((hR F 𝒢 0 X L).2.1 hX).2 i

theorem polynomial_rings_eq_lem_6296 (hR : MvpolyPolySumStruct8) (𝒢 : Germ F) (hX : 2 ≤ X) : 𝒢.WittSubspaceNs64 X L 𝒢.D :=
  ((hR F 𝒢 0 X L).2.1 hX).1
end Laws

end Arithmetic2.V.SharpForm.PolynomialRingsSizedNs

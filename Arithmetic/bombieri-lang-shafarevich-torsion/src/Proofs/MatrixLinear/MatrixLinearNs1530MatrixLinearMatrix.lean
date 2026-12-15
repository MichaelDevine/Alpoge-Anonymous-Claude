import Mathlib
import Proofs.PolynomialRings.EMvpolyPoly906
import Proofs.CoreArithmetic.CoreArithmeticNs888ExpNormLt

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.E.MatrixLinearNs1530

open PolynomialRingsNs360

noncomputable section

theorem matrix_linear_prop_of_matrix_det_lem_98 {g : Matrix (Fin 2) (Fin 2) ℤ} {N : ℕ} (hg : PolynomialRingsNs360.J.MatrixLinearNs120 g)
    (hd : g.det = (N : ℤ)) (h2 : 2 ≤ N) : PolynomialRingsNs360.H.IsMatrixMatrixExistsPred10 g := by
  rintro ⟨m, rfl⟩
  have hu : IsUnit m := hg m (fun a b => by
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs <;> simp)
  have diff_det_eq_of_matrix_lem_6 : (Matrix.scalar (Fin 2) m).det = m * m := by
    rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two]
  rw [diff_det_eq_of_matrix_lem_6] at hd
  rcases Int.isUnit_iff.mp hu with rfl | rfl <;> omega

theorem matrix_linear_mem_lem_2010 (matrix_eq_zero_lem_168 : PolynomialRingsNs360.J.IsMatrixDetExistsPred30) {n : ℕ} (P : ArtinGaloisNs1844 n) (i k i' k' : Fin n) (X : ℝ) {u : ℂ}
    (hu : u ∈ R) {N N' : ℕ} (hN : (N : ℝ) ≤ X) (hN' : (N' : ℝ) ≤ X)
    (hr : MatrixLinearNs100 N (artinGaloisDef_534 (P.β u)) i k) (hr' : MatrixLinearNs100 N' (artinGaloisDef_534 (P.β u)) i' k') :
    u ∈ PolynomialRingsNs360.H.IsMatrixDetAbsExistsPred2 P i k i' k' X := by
  have hc : ∀ m, P.β u m ∈ MatrixLinearNs4 := fun m => PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 P (artin_galois_le_lem_3008 hu) m
  obtain ⟨g, hg, hgd, hgm⟩ := matrix_eq_zero_lem_168 N _ _ (hc i) (hc k) hr.1
  obtain ⟨g', hg', h_step_hyp_18534, h_le_hyp_4164⟩ := matrix_eq_zero_lem_168 N' _ _ (hc i') (hc k') hr'.1
  refine ⟨hu, g, g', ?_, ?_, hgm, h_le_hyp_4164, fun h => matrix_linear_prop_of_matrix_det_lem_98 hg hgd (hr.2 h),
    fun h => matrix_linear_prop_of_matrix_det_lem_98 hg' h_step_hyp_18534 (hr'.2 h)⟩
  · rw [hgd]; push_cast; exact hN
  · rw [h_step_hyp_18534]; push_cast; exact hN'

theorem matrix_linear_eq_lem_13750 {n : ℕ} (C : CoreArithmeticNs2430 n) (i k i' k' : Fin n) (X : ℝ) :
    IsAbsExistsPred224 C i k i' k' X = IsAbsExistsPred224 C i' k' i k X := by
  ext x
  constructor
  · rintro ⟨hx, N, N', h1, h2, h3, h4⟩
    exact ⟨hx, N', N, h2, h1, h4, h3⟩
  · rintro ⟨hx, N, N', h1, h2, h3, h4⟩
    exact ⟨hx, N', N, h2, h1, h4, h3⟩

theorem matrix_linear_eq_lem_11884 {n : ℕ} (S : Finset (Fin n)) (i k i' k' : Fin n) :
    PolynomialRingsNs360.H.CoreArithmeticNs38 S i k i' k' = PolynomialRingsNs360.H.CoreArithmeticNs38 S i' k' i k := by
  unfold PolynomialRingsNs360.H.CoreArithmeticNs38
  congr 1
  ext a
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem ncard_le_lem_104 (h_step_hyp_29356 : PolynomialRingsNs360.P.PolynomialRingsNs612) (matrix_eq_zero_lem_168 : PolynomialRingsNs360.J.IsMatrixDetExistsPred30) (h_le_hyp_4884 : PolynomialRingsNs360.H.PolynomialRingsNs128) {n : ℕ} (C : CoreArithmeticNs2430 n)
    (i k i' k' v1 v2 : Fin n)
    (h_step_hyp_26658 : ∀ P : ArtinGaloisNs1844 n, Over P C → Indep P (PolynomialRingsNs360.H.CoreArithmeticNs38 C.S i k i' k'))
    (h_mem_hyp_1638 : v1 ∈ C.S) (hv1 : v1 = i ∨ v1 = k) (h_ne_hyp_280 : v1 ≠ i') (h_ne_hyp_232 : v1 ≠ k')
    (h_mem_hyp_1862 : v2 ∈ C.S) (matrix_linear_eq_lem_4296 : v2 = i' ∨ v2 = k') (ε : ℝ) (hε : 0 < ε) :
    ∃ C0 : ℝ, ∀ X : ℝ, 1 ≤ X →
      (IsAbsExistsPred224 C i k i' k' X).Finite ∧ ((IsAbsExistsPred224 C i k i' k' X).ncard : ℝ) ≤ C0 * X ^ ε := by
  classical
  obtain ⟨B, h_supp_finite_hyp_4, h_step_hyp_1756, matrix_linear_eq_zero_lem_172, hV0, hcov⟩ := h_step_hyp_29356 n C ⟨v1, h_mem_hyp_1638⟩
  have hH : ∀ β ∈ B, ∃ Cb : ℝ, ∀ X : ℝ, 1 ≤ X →
      (PolynomialRingsNs360.H.IsMatrixDetAbsExistsPred2 β i k i' k' X).Finite ∧
        ((PolynomialRingsNs360.H.IsMatrixDetAbsExistsPred2 β i k i' k' X).ncard : ℝ) ≤ Cb * X ^ ε := fun β hβ =>
    h_le_hyp_4884 n β C.S i k i' k' v1 v2 (fun k₀ hk₀ => ((h_step_hyp_1756 β hβ).2.1 k₀ hk₀).2)
      (h_step_hyp_26658 β (h_step_hyp_1756 β hβ)) h_mem_hyp_1638 hv1 h_ne_hyp_280 h_ne_hyp_232 h_mem_hyp_1862 matrix_linear_eq_lem_4296 ε hε
  choose! Cb h_step_hyp_9860 using hH
  set s : Finset (ArtinGaloisNs1844 n) := h_supp_finite_hyp_4.toFinset with hs
  refine ⟨(matrix_linear_eq_zero_lem_172.ncard : ℝ) + ∑ β ∈ s, max (Cb β) 0, fun X hX => ?_⟩
  set W : Set (Fin n → ℂ) :=
    matrix_linear_eq_zero_lem_172 ∪ ⋃ β ∈ s, (fun u => artinGaloisDef_534 (β.β u)) '' PolynomialRingsNs360.H.IsMatrixDetAbsExistsPred2 β i k i' k' X with hW
  have hsub : IsAbsExistsPred224 C i k i' k' X ⊆ W := by
    rintro x ⟨hxV, N, N', hN, hN', hr, hr'⟩
    rcases hcov hxV with hx0 | hx
    · exact Or.inl hx0
    · right
      simp only [Set.mem_iUnion] at hx
      obtain ⟨β, hβ, z, ⟨u, hu, rfl⟩, rfl⟩ := hx
      exact Set.mem_biUnion (h_supp_finite_hyp_4.mem_toFinset.2 hβ) ⟨u, matrix_linear_mem_lem_2010 matrix_eq_zero_lem_168 β i k i' k' X hu hN hN' hr hr', rfl⟩
  have h_mem_hyp_1424 : ∀ β ∈ s, ((fun u => artinGaloisDef_534 (β.β u)) '' PolynomialRingsNs360.H.IsMatrixDetAbsExistsPred2 β i k i' k' X).Finite :=
    fun β hβ => ((h_step_hyp_9860 β (h_supp_finite_hyp_4.mem_toFinset.1 hβ) X hX).1).image _
  have h_mem_hyp_1732 : (⋃ β ∈ s, (fun u => artinGaloisDef_534 (β.β u)) '' PolynomialRingsNs360.H.IsMatrixDetAbsExistsPred2 β i k i' k' X).Finite :=
    Set.Finite.biUnion s.finite_toSet fun β hβ => h_mem_hyp_1424 β hβ
  have h_finite_hyp_196 : W.Finite := hV0.union h_mem_hyp_1732
  refine ⟨h_finite_hyp_196.subset hsub, ?_⟩
  have h1 : (IsAbsExistsPred224 C i k i' k' X).ncard ≤ W.ncard := Set.ncard_le_ncard hsub h_finite_hyp_196
  have h2 : W.ncard ≤ matrix_linear_eq_zero_lem_172.ncard +
      (⋃ β ∈ s, (fun u => artinGaloisDef_534 (β.β u)) '' PolynomialRingsNs360.H.IsMatrixDetAbsExistsPred2 β i k i' k' X).ncard :=
    Set.ncard_union_le _ _
  have h3 := Finset.set_ncard_biUnion_le s
    (fun β => (fun u => artinGaloisDef_534 (β.β u)) '' PolynomialRingsNs360.H.IsMatrixDetAbsExistsPred2 β i k i' k' X)
  have h4 : ∀ β ∈ s, (((fun u => artinGaloisDef_534 (β.β u)) '' PolynomialRingsNs360.H.IsMatrixDetAbsExistsPred2 β i k i' k' X).ncard : ℝ) ≤
      max (Cb β) 0 * X ^ ε := by
    intro β hβ
    have hb := h_step_hyp_9860 β (h_supp_finite_hyp_4.mem_toFinset.1 hβ) X hX
    have hi : ((fun u => artinGaloisDef_534 (β.β u)) '' PolynomialRingsNs360.H.IsMatrixDetAbsExistsPred2 β i k i' k' X).ncard ≤
        (PolynomialRingsNs360.H.IsMatrixDetAbsExistsPred2 β i k i' k' X).ncard := Set.ncard_image_le hb.1
    have hXe : 0 ≤ X ^ ε := Real.rpow_nonneg (by linarith) ε
    calc (((fun u => artinGaloisDef_534 (β.β u)) '' PolynomialRingsNs360.H.IsMatrixDetAbsExistsPred2 β i k i' k' X).ncard : ℝ)
        ≤ (PolynomialRingsNs360.H.IsMatrixDetAbsExistsPred2 β i k i' k' X).ncard := by exact_mod_cast hi
      _ ≤ Cb β * X ^ ε := hb.2
      _ ≤ max (Cb β) 0 * X ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hXe
  have hX1 : (1 : ℝ) ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have h5 : ((IsAbsExistsPred224 C i k i' k' X).ncard : ℝ) ≤ (matrix_linear_eq_zero_lem_172.ncard : ℝ) +
      ∑ β ∈ s, (((fun u => artinGaloisDef_534 (β.β u)) '' PolynomialRingsNs360.H.IsMatrixDetAbsExistsPred2 β i k i' k' X).ncard : ℝ) := by
    have := h1.trans (h2.trans (Nat.add_le_add_left h3 _))
    exact_mod_cast this
  calc ((IsAbsExistsPred224 C i k i' k' X).ncard : ℝ)
      ≤ (matrix_linear_eq_zero_lem_172.ncard : ℝ) +
        ∑ β ∈ s, (((fun u => artinGaloisDef_534 (β.β u)) '' PolynomialRingsNs360.H.IsMatrixDetAbsExistsPred2 β i k i' k' X).ncard : ℝ) := h5
    _ ≤ (matrix_linear_eq_zero_lem_172.ncard : ℝ) * X ^ ε + ∑ β ∈ s, max (Cb β) 0 * X ^ ε := by
        gcongr with β hβ
        · exact le_mul_of_one_le_right (Nat.cast_nonneg _) hX1
        · exact h4 β hβ
    _ = ((matrix_linear_eq_zero_lem_172.ncard : ℝ) + ∑ β ∈ s, max (Cb β) 0) * X ^ ε := by
        rw [add_mul, Finset.sum_mul]

theorem matrix_linear_not_lem_16 (h_step_hyp_55876 : PolynomialRingsNs360.J.IsMatrixLinearIffPred146) {n : ℕ} (C : CoreArithmeticNs2430 n) (T : Fin n → Prop)
    (h_step_hyp_39844 : ∀ a, T a → a ∉ C.S → ¬ IsCM (C.c a))
    (h_lt_hyp_276 : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ IsPolynomialRingsExistsPred266 N (C.c a) (C.c b))
    {x : Fin n → ℂ} (hx : x ∈ C.V) {a b : Fin n} (ha : T a) (hb : T b) (haS : a ∉ C.S)
    (h_le_hyp_6578 : b ∉ C.S) {M : ℕ} (hr : MatrixLinearNs100 M x a b) : False := by
  have hxa : x a = C.c a := C.const a haS x hx
  have hxb : x b = C.c b := C.const b h_le_hyp_6578 x hx
  have hm := hr.1
  rw [hxa, hxb] at hm
  by_cases hab : a = b
  · subst hab
    exact h_step_hyp_39844 a ha haS ((h_step_hyp_55876 _).2 ⟨M, hr.2 rfl, hm⟩)
  · exact h_lt_hyp_276 a b ha hb haS h_le_hyp_6578 hab M hm

theorem matrix_linear_prop_of_matrix_lem (h_mem_hyp_1720 : PolynomialRingsNs360.J.IsMatrixLinearEqPred1368) (h_step_hyp_55876 : PolynomialRingsNs360.J.IsMatrixLinearIffPred146) {n : ℕ} (C : CoreArithmeticNs2430 n) (T : Fin n → Prop)
    (h_step_hyp_39844 : ∀ a, T a → a ∉ C.S → ¬ IsCM (C.c a))
    (h_lt_hyp_276 : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ IsPolynomialRingsExistsPred266 N (C.c a) (C.c b))
    (i k i' k' : Fin n) (hTi : T i) (h_mem_hyp_2734 : T k) (h_step_hyp_40334 : T i') (h_step_hyp_56990 : T k')
    {x : Fin n → ℂ} (hx : x ∈ C.V) {N N' : ℕ} (hr : MatrixLinearNs100 N x i k) (hr' : MatrixLinearNs100 N' x i' k')
    (a v : Fin n) (ha : a = i ∨ a = k) (polynomial_rings_lt_lem_106 : a ≠ i') (matrix_linear_eq_lem_2406 : a ≠ k') (haS : a ∉ C.S)
    (h_mem_hyp_2832 : v ∈ C.S) (core_arithmetic_eq_lem_15176 : v = i ∨ v = k) (hv' : v = i' ∨ v = k')
    (h_step_hyp_16948 : ∀ w ∈ C.S, (w = i' ∨ w = k') → (w = i ∨ w = k)) : False := by
  have h_step_hyp_35408 : T a := by rcases ha with rfl | rfl <;> assumption
  have hav : a ≠ v := fun h => haS (h ▸ h_mem_hyp_2832)
  have hva : IsPolynomialRingsExistsPred266 N (x v) (x a) := by
    rcases ha with rfl | rfl <;> rcases core_arithmetic_eq_lem_15176 with rfl | rfl
    · exact absurd rfl hav
    · exact h_mem_hyp_1720.1 _ _ _ hr.1
    · exact hr.1
    · exact absurd rfl hav
  obtain ⟨a', ha', h_padic_val_le_hyp_4, hrefl⟩ : ∃ a', (a' = i' ∨ a' = k') ∧ IsPolynomialRingsExistsPred266 N' (x v) (x a') ∧
      (v = a' → 2 ≤ N') := by
    rcases hv' with rfl | rfl
    · exact ⟨k', Or.inr rfl, hr'.1, hr'.2⟩
    · exact ⟨i', Or.inl rfl, h_mem_hyp_1720.1 _ _ _ hr'.1, fun h => hr'.2 h.symm⟩
  have h_step_hyp_26632 : T a' := by rcases ha' with rfl | rfl <;> assumption
  have hxa : x a = C.c a := C.const a haS x hx
  by_cases h_eq_hyp_9068 : v = a'
  · have abs_eq_lem_1044 : IsCM (x v) := (h_step_hyp_55876 _).2 ⟨N', hrefl h_eq_hyp_9068, by rw [h_eq_hyp_9068] at h_padic_val_le_hyp_4 ⊢; exact h_padic_val_le_hyp_4⟩
    have h_step_hyp_55020 : IsCM (x a) := (h_mem_hyp_1720.2.2 _ _ _ hva).1 abs_eq_lem_1044
    rw [hxa] at h_step_hyp_55020
    exact h_step_hyp_39844 a h_step_hyp_35408 haS h_step_hyp_55020
  · have h_le_hyp_8612 : a' ∉ C.S := by
      intro h
      have h1 := h_step_hyp_16948 a' h ha'
      have : a' = a := by
        simp only [Fin.ext_iff] at *
        omega
      rw [this] at ha'
      rcases ha' with h | h
      · exact polynomial_rings_lt_lem_106 h
      · exact matrix_linear_eq_lem_2406 h
    have h_le_hyp_15296 : a ≠ a' := by
      intro h
      rw [← h] at ha'
      rcases ha' with h | h
      · exact polynomial_rings_lt_lem_106 h
      · exact matrix_linear_eq_lem_2406 h
    obtain ⟨K, hK⟩ := h_mem_hyp_1720.2.1 _ _ _ _ _ (h_mem_hyp_1720.1 _ _ _ hva) h_padic_val_le_hyp_4
    have h_step_hyp_20434 : x a' = C.c a' := C.const a' h_le_hyp_8612 x hx
    rw [hxa, h_step_hyp_20434] at hK
    exact h_lt_hyp_276 a a' h_step_hyp_35408 h_step_hyp_26632 haS h_le_hyp_8612 h_le_hyp_15296 K hK

theorem matrix_linear_prop_lem_268 (h_mem_hyp_1720 : PolynomialRingsNs360.J.IsMatrixLinearEqPred1368) (h_step_hyp_55876 : PolynomialRingsNs360.J.IsMatrixLinearIffPred146) {n : ℕ} (C : CoreArithmeticNs2430 n) (T : Fin n → Prop)
    (h_step_hyp_39844 : ∀ a, T a → a ∉ C.S → ¬ IsCM (C.c a))
    (h_lt_hyp_276 : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ IsPolynomialRingsExistsPred266 N (C.c a) (C.c b))
    (i k i' k' : Fin n) (hTi : T i) (h_mem_hyp_2734 : T k) (h_step_hyp_40334 : T i') (h_step_hyp_56990 : T k')
    (coeff_ne_zero_of_val_lem : s(i, k) ≠ s(i', k'))
    (h1 : ¬ ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧
      v2 ∈ C.S ∧ (v2 = i' ∨ v2 = k'))
    (h2 : ¬ ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i' ∨ v1 = k') ∧ v1 ≠ i ∧ v1 ≠ k ∧
      v2 ∈ C.S ∧ (v2 = i ∨ v2 = k))
    {x : Fin n → ℂ} (hx : x ∈ C.V) {N N' : ℕ} (hr : MatrixLinearNs100 N x i k) (hr' : MatrixLinearNs100 N' x i' k') :
    False := by
  by_cases hA : ∃ v, v ∈ C.S ∧ (v = i ∨ v = k)
  swap
  · have hi : i ∉ C.S := fun h => hA ⟨i, h, Or.inl rfl⟩
    have hk : k ∉ C.S := fun h => hA ⟨k, h, Or.inr rfl⟩
    exact matrix_linear_not_lem_16 h_step_hyp_55876 C T h_step_hyp_39844 h_lt_hyp_276 hx hTi h_mem_hyp_2734 hi hk hr
  by_cases hB : ∃ v, v ∈ C.S ∧ (v = i' ∨ v = k')
  swap
  · have hi : i' ∉ C.S := fun h => hB ⟨i', h, Or.inl rfl⟩
    have hk : k' ∉ C.S := fun h => hB ⟨k', h, Or.inr rfl⟩
    exact matrix_linear_not_lem_16 h_step_hyp_55876 C T h_step_hyp_39844 h_lt_hyp_276 hx h_step_hyp_40334 h_step_hyp_56990 hi hk hr'
  obtain ⟨v, h_mem_hyp_2832, core_arithmetic_eq_lem_15176⟩ := hA
  obtain ⟨w, h_step_hyp_60128, hw⟩ := hB
  have h_mem_hyp_1448 : ∀ u ∈ C.S, (u = i ∨ u = k) → (u = i' ∨ u = k') := by
    intro u hu hu'
    by_contra hc
    exact h1 ⟨u, w, hu, hu', fun e => hc (Or.inl e), fun e => hc (Or.inr e), h_step_hyp_60128, hw⟩
  have h_mem_hyp_846 : ∀ u ∈ C.S, (u = i' ∨ u = k') → (u = i ∨ u = k) := by
    intro u hu hu'
    by_contra hc
    exact h2 ⟨u, v, hu, hu', fun e => hc (Or.inl e), fun e => hc (Or.inr e), h_mem_hyp_2832, core_arithmetic_eq_lem_15176⟩
  have four : ¬ ((i = i' ∨ i = k') ∧ (k = i' ∨ k = k') ∧ (i' = i ∨ i' = k) ∧
      (k' = i ∨ k' = k)) := by
    intro h
    apply coeff_ne_zero_of_val_lem
    rw [Sym2.eq_iff]
    simp only [Fin.ext_iff] at h ⊢
    omega
  by_cases c1 : i = i' ∨ i = k'
  · by_cases c2 : k = i' ∨ k = k'
    · by_cases matrix_linear_eq_lem_12938 : i' = i ∨ i' = k
      · by_cases combinatoricsGraphDef_634 : k' = i ∨ k' = k
        · exact four ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩
        · replace combinatoricsGraphDef_634 := not_or.1 combinatoricsGraphDef_634
          have hS : k' ∉ C.S := fun h => by
            rcases h_mem_hyp_846 k' h (Or.inr rfl) with h' | h'
            · exact combinatoricsGraphDef_634.1 h'
            · exact combinatoricsGraphDef_634.2 h'
          exact matrix_linear_prop_of_matrix_lem h_mem_hyp_1720 h_step_hyp_55876 C T h_step_hyp_39844 h_lt_hyp_276 i' k' i k h_step_hyp_40334 h_step_hyp_56990 hTi h_mem_hyp_2734 hx hr' hr k' w
            (Or.inr rfl) combinatoricsGraphDef_634.1 combinatoricsGraphDef_634.2 hS h_step_hyp_60128 hw (h_mem_hyp_846 w h_step_hyp_60128 hw) h_mem_hyp_1448
      · replace matrix_linear_eq_lem_12938 := not_or.1 matrix_linear_eq_lem_12938
        have hS : i' ∉ C.S := fun h => by
          rcases h_mem_hyp_846 i' h (Or.inl rfl) with h' | h'
          · exact matrix_linear_eq_lem_12938.1 h'
          · exact matrix_linear_eq_lem_12938.2 h'
        exact matrix_linear_prop_of_matrix_lem h_mem_hyp_1720 h_step_hyp_55876 C T h_step_hyp_39844 h_lt_hyp_276 i' k' i k h_step_hyp_40334 h_step_hyp_56990 hTi h_mem_hyp_2734 hx hr' hr i' w
          (Or.inl rfl) matrix_linear_eq_lem_12938.1 matrix_linear_eq_lem_12938.2 hS h_step_hyp_60128 hw (h_mem_hyp_846 w h_step_hyp_60128 hw) h_mem_hyp_1448
    · replace c2 := not_or.1 c2
      have hS : k ∉ C.S := fun h => by
        rcases h_mem_hyp_1448 k h (Or.inr rfl) with h' | h'
        · exact c2.1 h'
        · exact c2.2 h'
      exact matrix_linear_prop_of_matrix_lem h_mem_hyp_1720 h_step_hyp_55876 C T h_step_hyp_39844 h_lt_hyp_276 i k i' k' hTi h_mem_hyp_2734 h_step_hyp_40334 h_step_hyp_56990 hx hr hr' k v
        (Or.inr rfl) c2.1 c2.2 hS h_mem_hyp_2832 core_arithmetic_eq_lem_15176 (h_mem_hyp_1448 v h_mem_hyp_2832 core_arithmetic_eq_lem_15176) h_mem_hyp_846
  · replace c1 := not_or.1 c1
    have hS : i ∉ C.S := fun h => by
      rcases h_mem_hyp_1448 i h (Or.inl rfl) with h' | h'
      · exact c1.1 h'
      · exact c1.2 h'
    exact matrix_linear_prop_of_matrix_lem h_mem_hyp_1720 h_step_hyp_55876 C T h_step_hyp_39844 h_lt_hyp_276 i k i' k' hTi h_mem_hyp_2734 h_step_hyp_40334 h_step_hyp_56990 hx hr hr' i v
      (Or.inl rfl) c1.1 c1.2 hS h_mem_hyp_2832 core_arithmetic_eq_lem_15176 (h_mem_hyp_1448 v h_mem_hyp_2832 core_arithmetic_eq_lem_15176) h_mem_hyp_846

end

end PolynomialRingsNs360.E.MatrixLinearNs1530

namespace PolynomialRingsNs360.E

open PolynomialRingsNs360

theorem matrix_linear_eq_lem_3500 : IsMvpolyPolyIdealEqPred22 := by
  intro h_step_hyp_29356 h_step_hyp_49998 h_step_hyp_60816 h_step_hyp_32236 h_le_hyp_4884 n C i k i' k' coeff_ne_zero_of_val_lem h_step_hyp_26658 h_step_hyp_39844 h_lt_hyp_276 ε hε
  classical
  let T : Fin n → Prop := fun a => a = i ∨ a = k ∨ a = i' ∨ a = k'
  have hT : ∀ a, T a → a ∈ ({i, k, i', k'} : Finset (Fin n)) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have h_step_hyp_55712 : ∀ a, T a → a ∉ C.S → ¬ IsCM (C.c a) := fun a ha haS => h_step_hyp_39844 a (hT a ha) haS
  have h_ne_hyp_218 : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ,
      ¬ IsPolynomialRingsExistsPred266 N (C.c a) (C.c b) := fun a b ha hb haS h_le_hyp_6578 hab =>
    h_lt_hyp_276 a (hT a ha) b (hT b hb) haS h_le_hyp_6578 hab
  have hTi : T i := Or.inl rfl
  have h_mem_hyp_2734 : T k := Or.inr (Or.inl rfl)
  have h_step_hyp_40334 : T i' := Or.inr (Or.inr (Or.inl rfl))
  have h_step_hyp_56990 : T k' := Or.inr (Or.inr (Or.inr rfl))
  by_cases h1 : ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧
      v2 ∈ C.S ∧ (v2 = i' ∨ v2 = k')
  · obtain ⟨v1, v2, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := h1
    exact MatrixLinearNs1530.ncard_le_lem_104 h_step_hyp_29356 h_step_hyp_49998.2 h_le_hyp_4884 C i k i' k' v1 v2 h_step_hyp_26658 a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 ε hε
  by_cases h2 : ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i' ∨ v1 = k') ∧ v1 ≠ i ∧ v1 ≠ k ∧
      v2 ∈ C.S ∧ (v2 = i ∨ v2 = k)
  · obtain ⟨v1, v2, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := h2
    have h_step_hyp_33310 : ∀ P : ArtinGaloisNs1844 n, Over P C → Indep P (PolynomialRingsNs360.H.CoreArithmeticNs38 C.S i' k' i k) := fun P hP => by
      rw [← MatrixLinearNs1530.matrix_linear_eq_lem_11884]
      exact h_step_hyp_26658 P hP
    obtain ⟨C0, val_fld_5594⟩ :=
      MatrixLinearNs1530.ncard_le_lem_104 h_step_hyp_29356 h_step_hyp_49998.2 h_le_hyp_4884 C i' k' i k v1 v2 h_step_hyp_33310 a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 ε hε
    refine ⟨C0, fun X hX => ?_⟩
    rw [MatrixLinearNs1530.matrix_linear_eq_lem_13750]
    exact val_fld_5594 X hX
  have hempty : ∀ X : ℝ, IsAbsExistsPred224 C i k i' k' X = ∅ := by
    intro X
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx, N, N', -, -, hr, hr'⟩
    exact MatrixLinearNs1530.matrix_linear_prop_lem_268 h_step_hyp_60816 h_step_hyp_32236.2.1 C T h_step_hyp_55712 h_ne_hyp_218 i k i' k' hTi h_mem_hyp_2734 h_step_hyp_40334 h_step_hyp_56990 coeff_ne_zero_of_val_lem h1 h2
      hx hr hr'
  refine ⟨0, fun X _ => ?_⟩
  rw [hempty X]
  simp

end PolynomialRingsNs360.E

import Proofs.MatrixLinear.MatrixLinearNs2298MatrixSumEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs2298
open Matrix OptimalSubvarieties OptimalSubvarieties.MatrixLinearNs748 MatrixLinearNs2372
open OptimalSubvarieties.MatrixLinearNs1842 (PolynomialRingsNs2078)

theorem matrix_linear_eq_lem_11106 (hA : OptimalSubvarieties.MatrixLinearNs748.IsPrimeInjExistsPred) : OptimalSubvarieties.MatrixLinearNs748.ArtinGaloisNs674 := by
  intro g r
  obtain ⟨coreArithmeticDef_2748, h_step_hyp_61688⟩ := hA (Fin r) (Fin r)
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, m₀ = Fintype.card (artinGaloisDef_1040 g) := ⟨_, rfl⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, k₁ = 2 * m₀ * m₀ + 3 + 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (r * r + 3 + 2 + k₁ * coreArithmeticDef_2748) * coreArithmeticDef_2748 + k₁ * coreArithmeticDef_2748 := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro U X hU
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℕ, X₁ = 2 * (m₀ * (m₀ * X * X)) + 1 := ⟨_, rfl⟩
  have h_le_hyp_3264 : 1 ≤ X₁ := by rw [hX₁]; exact Nat.le_add_left 1 _
  let S₀ : Set (Matrix (Fin r) (Fin r) ℤ) := {a | (∃ B B' : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ, B.map (Int.cast : ℤ → ℚ) ∈ U ∧
      B'.map (Int.cast : ℤ → ℚ) ∈ U ∧ (∀ i j, |B i j| ≤ X) ∧ (∀ i j, |B' i j| ≤ X) ∧ a = matrixLinearDef_748 B B') ∨
      ∃ i j, a = sum_eq_lem_62 i j}
  have h_eq_hyp_2056 : ∀ a ∈ S₀, ∀ i j, |a i j| ≤ (X₁ : ℤ) := by
    rintro a (⟨B, B', -, -, hB, hB', rfl⟩ | ⟨i', j', rfl⟩) i j
    · have matrix_eq_zero_lem_168 : ∀ i j, |J (Fin g) ℤ i j| ≤ 1 := matrix_abs_le_lem_28
      have h1 := abelian_heights_le_lem_520 (B'ᵀ * J (Fin g) ℤ) B _ (X : ℤ)
        (abelian_heights_le_lem_520 B'ᵀ (J (Fin g) ℤ) (X : ℤ) 1 (fun i j => hB' j i) matrix_eq_zero_lem_168) hB i j
      have h2 := abelian_heights_le_lem_520 (Bᵀ * J (Fin g) ℤ) B' _ (X : ℤ)
        (abelian_heights_le_lem_520 Bᵀ (J (Fin g) ℤ) (X : ℤ) 1 (fun i j => hB j i) matrix_eq_zero_lem_168) hB' i j
      rw [← hm₀] at h1 h2
      simp only [mul_one] at h1 h2
      have : (X₁ : ℤ) = 2 * ((m₀ : ℤ) * ((m₀ : ℤ) * (X : ℤ) * X)) + 1 := by rw [hX₁]; push_cast; ring
      rw [this, matrixLinearDef_748, Matrix.sub_apply]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · exact matrix_abs_le_lem i' j' i j (by exact_mod_cast h_le_hyp_3264)
  obtain ⟨-, -, W, -, -, -, h_step_hyp_36294, hW, -, -⟩ := h_step_hyp_61688 X₁ S₀ 0 (fun i j => by simp) fun a ha =>
    ⟨h_eq_hyp_2056 a ha, 1, 0, one_pos, h_le_hyp_3264, by simp⟩
  have h_step_hyp_36826 : ∀ χ' : Matrix (Fin r) (Fin r) ℤ, χ'.map (Int.cast : ℤ → ℚ) ∈ W → ConvexMeasureNs724 χ' U := by
    intro χ' hχ'
    rw [hW] at hχ'
    have hsym : χ'.IsSymm := Matrix.IsSymm.ext fun i j => by
      have h := hχ' (sum_eq_lem_62 i j) (Or.inr ⟨i, j, rfl⟩)
      rw [sum_eq_of_matrix_lem_220] at h
      simp only [Matrix.map_apply] at h
      exact_mod_cast (sub_eq_zero.mp h).symm
    refine ⟨hsym, ?_⟩
    have hgen : ∀ w ∈ {A ∈ U | ∃ B : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A},
        ∀ w' ∈ {A ∈ U | ∃ B : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A},
        (χ'.map (Int.cast : ℤ → ℚ) * matrixLinearDef_962 w w').trace = 0 := by
      rintro _ ⟨hw, B, hB, rfl⟩ _ ⟨hw', B', hB', rfl⟩
      rw [← matrix_linear_eq_lem_1156, matrix_eq_lem_1348 _ hsym]
      have h := hχ' (matrixLinearDef_748 B B') (Or.inl ⟨B, B', hw, hw', hB, hB', rfl⟩)
      simp only [Matrix.map_apply] at h ⊢
      exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h
    exact fun w hw w' hw' => submodule_eq_zero_of_matrix_lem _ _ hgen w (hU hw) w' (hU hw')
  obtain ⟨χ, hχ, h_mem_hyp_2074⟩ := lin_indep_exists_lem W h_step_hyp_36294
  have h_step_hyp_14852 : ∀ l, (χ l).IsSymm := fun l => (h_step_hyp_36826 _ (hχ l).1).1
  have h_le_hyp_14646 : (X₁ + 2) ^ coreArithmeticDef_2748 ≤ (X + 2) ^ (k₁ * coreArithmeticDef_2748) := by
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ coreArithmeticDef_2748
    rw [hX₁, hk₁]; exact artin_galois_prop_lem_222 m₀ X
  refine ⟨χ, fun l => ⟨h_step_hyp_36826 _ (hχ l).1, fun i j => ?_⟩, ?_⟩
  · have h1 := (hχ l).2 i j
    have h2 : (X₁ + 2) ^ coreArithmeticDef_2748 ≤ (X + 2) ^ c :=
      h_le_hyp_14646.trans (Nat.pow_le_pow_right (by omega) (by rw [hc]; exact Nat.le_add_left _ _))
    calc |χ l i j| ≤ (((X₁ + 2) ^ coreArithmeticDef_2748 : ℕ) : ℤ) := h1
      _ ≤ (((X + 2) ^ c : ℕ) : ℤ) := by exact_mod_cast h2
      _ = ((X : ℤ) + 2) ^ c := by push_cast; ring
  intro s Y n hn h_le_hyp_15186 hs hXY hsY core_arithmetic_eq_lem_21646
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₁ = (X₁ + 2) ^ coreArithmeticDef_2748 := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ℕ, X₂ = r * r * (Y * N₁) + Y * Y + Y + 1 := ⟨_, rfl⟩
  have h_le_hyp_7882 : 1 ≤ X₂ := by rw [hX₂]; exact Nat.le_add_left 1 _
  have h_le_hyp_6680 : Y ≤ X₂ := by
    rw [hX₂]; exact (Nat.le_add_left Y _).trans (Nat.le_add_right _ 1)
  let S : Set (Matrix (Fin r) (Fin r) ℤ) := {A | (∃ b : Fin (r * r) → ℤ, (∀ j, |(b j : ℝ)| ≤ Y) ∧
      (∃ (e : ℕ) (a : Unit → ℤ), 0 < e ∧ (e : ℝ) ≤ Y ∧
        e • ((replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) *ᵥ fun j => (b j : ℂ)) =
          fun i => (a i : ℂ)) ∧ A = ∑ l, b l • χ l) ∨ ∃ i j, A = sum_eq_lem_62 i j}
  have hS : ∀ A ∈ S, ∀ i j, |A i j| ≤ (X₂ : ℤ) := by
    rintro A (⟨b, hb, -, rfl⟩ | ⟨i', j', rfl⟩) i j
    · have h := abs_sum_le_of_matrix_lem_16 b χ (Y : ℤ) (N₁ : ℤ) (fun l => by exact_mod_cast hb l)
        (fun l i j => by rw [hN₁]; exact_mod_cast (hχ l).2 i j) i j
      have : ((r * r : ℕ) : ℤ) * ((Y : ℤ) * N₁) ≤ X₂ := by
        exact_mod_cast (show r * r * (Y * N₁) ≤ X₂ by
          rw [hX₂]; exact ((Nat.le_add_right _ (Y * Y)).trans (Nat.le_add_right _ Y)).trans (Nat.le_add_right _ 1))
      exact h.trans this
    · exact matrix_abs_le_lem i' j' i j (by exact_mod_cast h_le_hyp_7882)
  have h_sum_hyp_216 : ∀ A ∈ S, ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X₂ ∧ (e : ℂ) * ∑ i, ∑ j, (A i j : ℂ) * s i j = z := by
    rintro A (⟨b, -, ⟨e, a, he, h_ideal_eq_hyp_48, h_dvd_hyp_70⟩, rfl⟩ | ⟨i, j, rfl⟩)
    · refine ⟨e * n, a (), Nat.mul_pos he hn, ?_, ?_⟩
      · have h_le_hyp_10008 : e ≤ Y := by exact_mod_cast h_ideal_eq_hyp_48
        calc e * n ≤ Y * Y := Nat.mul_le_mul h_le_hyp_10008 h_le_hyp_15186
          _ ≤ X₂ := by
            rw [hX₂]; exact ((Nat.le_add_left _ _).trans (Nat.le_add_right _ Y)).trans (Nat.le_add_right _ 1)
      · have h := congrFun h_dvd_hyp_70 ()
        simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply] at h
        rw [sum_mem_lem_1858, ← h]
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [matrix_eq_lem_1348 _ (h_step_hyp_14852 l)]
        ring
    · exact ⟨1, 0, one_pos, h_le_hyp_7882, by rw [sum_eq_of_matrix_lem_220, matrix_sum_eq_lem_12 hs i j]; simp⟩
  obtain ⟨q, z, L, hq, hqb, hzb, h_step_hyp_37308, hL, log_height_finrank_log_le_lem_8, hK⟩ := h_step_hyp_61688 X₂ S s
    (fun i j => (hsY i j).trans (by exact_mod_cast h_le_hyp_6680)) (fun A hA => ⟨hS A hA, h_sum_hyp_216 A hA⟩)
  have h_le_hyp_1354 : (X₂ + 2) ^ coreArithmeticDef_2748 ≤ (Y + 2) ^ c := by
    have hN1 : 1 ≤ N₁ := by rw [hN₁]; exact Nat.one_le_pow _ _ (by omega)
    have h_ideal_eq_hyp_24 : N₁ ≤ (Y + 2) ^ (k₁ * coreArithmeticDef_2748) := by
      rw [hN₁]; exact h_le_hyp_14646.trans (Nat.pow_le_pow_left (by omega) _)
    have h1 : X₂ + 2 ≤ (Y + 2) ^ (r * r + 3 + 2 + k₁ * coreArithmeticDef_2748) := by
      rw [pow_add, hX₂]
      exact (matrix_linear_le_lem_1514 (r * r) Y N₁ hN1).trans (Nat.mul_le_mul le_rfl h_ideal_eq_hyp_24)
    calc (X₂ + 2) ^ coreArithmeticDef_2748 ≤ ((Y + 2) ^ (r * r + 3 + 2 + k₁ * coreArithmeticDef_2748)) ^ coreArithmeticDef_2748 := Nat.pow_le_pow_left h1 coreArithmeticDef_2748
      _ = (Y + 2) ^ ((r * r + 3 + 2 + k₁ * coreArithmeticDef_2748) * coreArithmeticDef_2748) := by rw [← pow_mul]
      _ ≤ (Y + 2) ^ c := Nat.pow_le_pow_right (by omega) (by rw [hc]; exact Nat.le_add_right _ _)
  have polynomial_rings_eq_lem_1442 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h_step_hyp_63042 : ∀ i j, z j i = z i j := by
    intro i j
    have h := log_height_finrank_log_le_lem_8 (sum_eq_lem_62 i j) (Or.inr ⟨i, j, rfl⟩)
    have h' : s i j + (z i j : ℂ) / q - (s j i + (z j i : ℂ) / q) = 0 :=
      (sum_eq_of_matrix_lem_220 (R := ℂ) i j (fun a b => s a b + (z a b : ℂ) / q)).symm.trans h
    rw [matrix_sum_eq_lem_12 hs i j] at h'
    have h'' : (z i j : ℂ) / q = z j i / q := by linear_combination h'
    rw [div_left_inj' polynomial_rings_eq_lem_1442] at h''
    exact_mod_cast h''.symm
  refine ⟨q, z, L, hq, hqb.trans h_le_hyp_1354, fun i j => (hzb i j).trans (by exact_mod_cast h_le_hyp_1354),
    matrix_linear_eq_of_matrix_lem_1150 h_step_hyp_37308 h_le_hyp_1354, ?_, ?_, ?_, ?_, ?_⟩
  · exact Matrix.IsSymm.ext fun i j => by simp only [matrixMatrixDef_222, Matrix.smul_apply, Matrix.map_apply, h_step_hyp_63042 i j]
  · intro S' hS'
    exact Matrix.IsSymm.ext fun i j => by
      have h := (hL S').1 hS' (sum_eq_lem_62 i j) (Or.inr ⟨i, j, rfl⟩)
      rw [sum_eq_of_matrix_lem_220] at h
      exact (sub_eq_zero.mp h).symm
  · intro w hw w' hw'
    refine (hL _).2 ?_
    rintro a (⟨b, -, -, rfl⟩ | ⟨i, j, rfl⟩)
    · rw [sum_mem_lem_1858]
      exact Finset.sum_eq_zero fun l _ => by
        rw [← matrix_eq_lem_1348 _ (h_step_hyp_14852 l), (h_step_hyp_36826 _ (hχ l).1).2 w hw w' hw', mul_zero]
    · rw [sum_eq_of_matrix_lem_220, matrix_sum_eq_lem_12 (matrix_card_abs_le_lem_8 w w') i j, sub_self]
  · have artinGaloisDef_934 : ∀ i j, (s + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q z))) i j = s i j + (z i j : ℂ) / q := fun i j => by
      simp [matrixMatrixDef_14, submoduleMatrixMatrixDef_2, matrixMatrixDef_222, div_eq_inv_mul]
    refine (hK ℂ _).2 fun a ha => ?_
    simp only [artinGaloisDef_934]
    exact log_height_finrank_log_le_lem_8 a ha
  · rintro χ' hP ⟨β, hβ⟩ S' hS'
    have hW' : χ'.map (Int.cast : ℤ → ℚ) ∈ W := by
      rw [hW]
      rintro a (⟨B, B', hw, hw', -, -, rfl⟩ | ⟨i, j, rfl⟩)
      · have := hP.2 _ hw _ hw'
        rw [← matrix_linear_eq_lem_1156, matrix_eq_lem_1348 _ hP.1] at this
        simp only [Matrix.map_apply] at this ⊢
        exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _).trans this
      · rw [sum_eq_of_matrix_lem_220]; simp only [Matrix.map_apply]; rw [matrix_sum_eq_lem_12 hP.1 i j]; simp
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (h_mem_hyp_2074 hW')
    obtain ⟨N, hN, m, hm⟩ := core_arithmetic_exists_lem_770 t
    have h_sum_hyp_340 : ∀ i j, ∑ l, m l * χ l i j = (N : ℤ) * χ' i j := by
      intro i j
      have := congrFun (congrFun ht i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
      have h2 : ((∑ l, m l * χ l i j : ℤ) : ℚ) = ((N * χ' i j : ℤ) : ℚ) := by
        push_cast
        simp only [← hm, mul_assoc, ← Finset.mul_sum, this]
      exact_mod_cast h2
    have h_step_hyp_1538 : ∀ (R : Type) [CommRing R] (i j : Fin r),
        (((∑ l, m l • χ l) i j : ℤ) : R) = (N : R) * (χ' i j : R) := by
      intro R _ i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [h_sum_hyp_340 i j]; push_cast; ring
    have key : ∑ l, (m l : ℂ) * ((χ l).map Int.cast * s).trace = (N : ℂ) * β := by
      have e1 : ∀ l, ((χ l).map (Int.cast : ℤ → ℂ) * s).trace = ∑ i, ∑ j, (χ l i j : ℂ) * s i j :=
        fun l => matrix_eq_lem_1348 _ (h_step_hyp_14852 l) s
      simp only [e1]
      rw [← sum_mem_lem_1858 m χ s, ← hβ, matrix_eq_lem_1348 _ hP.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h_step_hyp_1538 ℂ i j, mul_assoc]
    obtain ⟨q', hq', hmem⟩ := core_arithmetic_eq_lem_21646 m (by
      refine ⟨β.den, fun _ => n * N * β.num, β.den_pos, ?_⟩
      funext u
      simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply]
      have e2 : ∑ x, (n : ℂ) * ((χ x).map Int.cast * s).trace * (m x : ℂ) =
          n * ∑ x, (m x : ℂ) * ((χ x).map Int.cast * s).trace := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      rw [e2, key]
      have hb : ((β * β.den : ℚ) : ℂ) = ((β.num : ℚ) : ℂ) := by rw [Rat.mul_den_eq_num]
      push_cast at hb ⊢
      linear_combination ((n : ℂ) * N) * hb)
    have hz : ∑ l, (((q' • m) l : ℤ) : ℚ) * ∑ i, ∑ j, (χ l i j : ℚ) * S' i j = 0 :=
      Submodule.span_induction (p := fun x _ => ∑ l, ((x l : ℤ) : ℚ) * ∑ i, ∑ j, (χ l i j : ℚ) * S' i j = 0)
        (fun x hx => by
          obtain ⟨hxb, e, a, he, h_ideal_eq_hyp_48, h_dvd_hyp_70⟩ := hx
          rw [← sum_mem_lem_1858 x χ S']
          exact (hL S').1 hS' _ (Or.inl ⟨x, hxb, ⟨e, a, he, h_ideal_eq_hyp_48, h_dvd_hyp_70⟩, rfl⟩))
        (by simp)
        (fun x y _ _ hx hy => by
          simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, hx, hy, add_zero])
        (fun c x _ hx => by
          simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero])
        hmem
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum] at hz
    rw [← sum_mem_lem_1858 m χ S'] at hz
    simp only [h_step_hyp_1538 ℚ] at hz
    rw [matrix_eq_lem_1348 _ hP.1]
    simp only [mul_assoc, ← Finset.mul_sum] at hz
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd (by exact_mod_cast h) hq'
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (by exact_mod_cast h) hN.ne'
    exact h

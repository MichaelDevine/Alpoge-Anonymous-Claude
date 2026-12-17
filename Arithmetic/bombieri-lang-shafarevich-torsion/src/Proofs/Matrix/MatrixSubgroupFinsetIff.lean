import Mathlib
import Proofs.Matrix.MatrixTraceFinrank10

set_option autoImplicit false

namespace aux_sym_9716.P.AuxNs4434
open aux_sym_9716 Matrix
open scoped Kronecker

section
variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem aux_iff_lem_2044 {L : aux_sym_10109 Γ ι} {L' : aux_sym_10109 Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ (aux_sym_364 ℝ a * L.j = L'.j * aux_sym_364 ℝ a ∧ ∀ s ∈ Δ, aux_sym_364 aux_sym_6885 a * L.ρ s = L'.ρ s * aux_sym_364 aux_sym_6885 a) := Iff.rfl

theorem iff_of_matrix_lem_17 {L : aux_sym_10109 Γ ι} {L' : aux_sym_10109 Γ κ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' ⊥ ↔ aux_sym_364 ℝ a * L.j = L'.j * aux_sym_364 ℝ a := by
  rw [aux_iff_lem_2044]
  refine ⟨And.left, fun h => ⟨h, fun s hs => ?_⟩⟩
  rw [Subgroup.mem_bot.1 hs, map_one, map_one, Matrix.mul_one, Matrix.one_mul]

theorem aux_eq_lem_1874 {R : Type} [Ring R] (n : ℕ) (a : Matrix κ ι ℤ) : aux_sym_364 R (n • a) = n • aux_sym_364 R a := by
  ext; simp

theorem aux_eq_lem_14325 {R : Type} [Ring R] : aux_sym_364 R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem aux_lem_12347 (L : aux_sym_10109 Γ ι) (s : Γ) : L.ρ s * L.ρ s⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem eq_of_matrix_lem_633 {m n : Type} (d : ℕ) (hd : 0 < d) (X Y : Matrix m n ℝ) (h : d • X = d • Y) : X = Y := by
  ext i j
  have := congr_fun (congr_fun h i) j
  simp only [Matrix.smul_apply, nsmul_eq_mul] at this
  exact mul_left_cancel₀ (by exact_mod_cast hd.ne') this

theorem eq_of_matrix_lem_96 (aux_sym_2648 : aux_sym_655) {m n : Type} (d : ℕ) (hd : 0 < d) (X Y : Matrix m n aux_sym_6885) (h : d • X = d • Y) :
    X = Y := by
  refine Matrix.ext fun i j => ?_
  have := congr_fun (congr_fun h i) j
  simp only [Matrix.smul_apply] at this
  refine sub_eq_zero.1 (aux_sym_2648.2.1 (d : ℤ) (X i j - Y i j) (by exact_mod_cast hd.ne') ?_)
  rw [smul_sub, Nat.cast_smul_eq_nsmul ℤ, Nat.cast_smul_eq_nsmul ℤ, this, sub_self]

theorem matrix_eq_lem_115 (aux_sym_2648 : aux_sym_655) {m n : Type} (d : ℕ) (a : Matrix m n ℤ) (M : Matrix m n aux_sym_6885) (h : aux_sym_364 aux_sym_6885 a = d • M) :
    ∃ c : Matrix m n ℤ, a = d • c := by
  have hd : ∀ i j, (d : ℤ) ∣ a i j := fun i j => aux_sym_2648.2.2.2.1 d (a i j) (M i j) (by
    have := congr_fun (congr_fun h i) j
    simp only [aux_sym_364, Matrix.map_apply, Matrix.smul_apply] at this
    rw [Nat.cast_smul_eq_nsmul ℤ, ← this])
  choose c hc using hd
  exact ⟨of c, by ext i j; simp [hc i j]⟩

theorem aux_lem_1155 (aux_sym_2648 : aux_sym_655) (L : aux_sym_10109 Γ ι) (L' : aux_sym_10109 Γ κ) (hI : AuxNs4167 L L') (hN : aux_sym_5787 L' L') : aux_sym_5787 L L := by
  obtain ⟨hcard, T, hT, δ, hδ, T', hT'⟩ := hI
  have hTT' : T * T' = δ • 1 := by
    have aux_sym_6035 : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
    have h1 : ((δ : ℚ)⁻¹ • aux_sym_364 ℚ T') * aux_sym_364 ℚ T = 1 := by
      rw [Matrix.smul_mul, ← aux_sym_1428, hT', aux_eq_lem_1874, aux_eq_lem_14325, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        inv_mul_cancel₀ aux_sym_6035, one_smul]
    have h2 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).1 h1
    rw [Matrix.mul_smul, ← aux_sym_1428] at h2
    have h3 : aux_sym_364 ℚ (T * T') = aux_sym_364 ℚ (δ • (1 : Matrix κ κ ℤ)) := by
      rw [aux_eq_lem_1874, aux_eq_lem_14325, ← Nat.cast_smul_eq_nsmul ℚ, ← h2, smul_smul, mul_inv_cancel₀ aux_sym_6035, one_smul]
    ext i j
    have := congr_fun (congr_fun h3 i) j
    exact Int.cast_injective (α := ℚ) (by simpa only [aux_sym_364, Matrix.map_apply] using this)
  have e1 : ∀ (R : Type) [Ring R], aux_sym_364 R T' * aux_sym_364 R T = δ • (1 : Matrix ι ι R) := fun R _ => by
    rw [← aux_sym_1428, hT', aux_eq_lem_1874, aux_eq_lem_14325]
  have e2 : ∀ (R : Type) [Ring R], aux_sym_364 R T * aux_sym_364 R T' = δ • (1 : Matrix κ κ R) := fun R _ => by
    rw [← aux_sym_1428, hTT', aux_eq_lem_1874, aux_eq_lem_14325]
  have aux_sym_9572 : aux_sym_364 ℝ T * L.j = L'.j * aux_sym_364 ℝ T := (aux_iff_lem_2044.1 hT).1
  have aux_sym_10464 : ∀ s, aux_sym_364 aux_sym_6885 T * L.ρ s = L'.ρ s * aux_sym_364 aux_sym_6885 T := fun s => (aux_iff_lem_2044.1 hT).2 s (Subgroup.mem_top s)
  have h_step_50869 : aux_sym_364 ℝ T' * L'.j = L.j * aux_sym_364 ℝ T' := by
    apply eq_of_matrix_lem_633 δ hδ
    calc δ • (aux_sym_364 ℝ T' * L'.j) = aux_sym_364 ℝ T' * L'.j * (aux_sym_364 ℝ T * aux_sym_364 ℝ T') := by
          rw [e2, Matrix.mul_smul, Matrix.mul_one]
      _ = aux_sym_364 ℝ T' * (aux_sym_364 ℝ T * L.j) * aux_sym_364 ℝ T' := by rw [aux_sym_9572]; simp only [Matrix.mul_assoc]
      _ = (aux_sym_364 ℝ T' * aux_sym_364 ℝ T) * L.j * aux_sym_364 ℝ T' := by simp only [Matrix.mul_assoc]
      _ = δ • (L.j * aux_sym_364 ℝ T') := by rw [e1, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  intro s a ha
  rw [iff_of_matrix_lem_17] at ha
  have hb : T * a * T' ∈ Hom L' L' ⊥ := by
    rw [iff_of_matrix_lem_17, aux_sym_1428, aux_sym_1428]
    simp only [Matrix.mul_assoc]
    rw [h_step_50869, ← Matrix.mul_assoc (aux_sym_364 ℝ a), ha]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (aux_sym_364 ℝ T) L.j, aux_sym_9572]
    simp only [Matrix.mul_assoc]
  obtain ⟨b', hb', hbs⟩ := hN s _ hb
  have h_step_52990 := iff_of_matrix_lem_17.1 hb'
  have key : aux_sym_364 aux_sym_6885 (T' * b' * T) * L.ρ s = (δ * δ) • (L.ρ s * aux_sym_364 aux_sym_6885 a) := by
    rw [aux_sym_1428, aux_sym_1428]
    calc aux_sym_364 aux_sym_6885 T' * aux_sym_364 aux_sym_6885 b' * aux_sym_364 aux_sym_6885 T * L.ρ s = aux_sym_364 aux_sym_6885 T' * (aux_sym_364 aux_sym_6885 b' * L'.ρ s) * aux_sym_364 aux_sym_6885 T := by
          simp only [Matrix.mul_assoc, aux_sym_10464]
      _ = aux_sym_364 aux_sym_6885 T' * (L'.ρ s * aux_sym_364 aux_sym_6885 (T * a * T')) * aux_sym_364 aux_sym_6885 T := by rw [hbs]
      _ = (aux_sym_364 aux_sym_6885 T' * (L'.ρ s * aux_sym_364 aux_sym_6885 T)) * aux_sym_364 aux_sym_6885 a * (aux_sym_364 aux_sym_6885 T' * aux_sym_364 aux_sym_6885 T) := by
          rw [aux_sym_1428, aux_sym_1428]; simp only [Matrix.mul_assoc]
      _ = (δ * δ) • (L.ρ s * aux_sym_364 aux_sym_6885 a) := by
          rw [← aux_sym_10464, ← Matrix.mul_assoc (aux_sym_364 aux_sym_6885 T'), e1 aux_sym_6885]
          simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have aux_sym_4295 : aux_sym_364 aux_sym_6885 (T' * b' * T) = (δ * δ) • (L.ρ s * aux_sym_364 aux_sym_6885 a * L.ρ s⁻¹) := by
    calc aux_sym_364 aux_sym_6885 (T' * b' * T) = aux_sym_364 aux_sym_6885 (T' * b' * T) * (L.ρ s * L.ρ s⁻¹) := by rw [aux_lem_12347, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, key, Matrix.smul_mul]
  obtain ⟨c, hc⟩ := matrix_eq_lem_115 aux_sym_2648 (δ * δ) _ _ aux_sym_4295
  have hc0 : aux_sym_364 ℝ (T' * b' * T) * L.j = L.j * aux_sym_364 ℝ (T' * b' * T) := by
    rw [aux_sym_1428, aux_sym_1428]
    simp only [Matrix.mul_assoc]
    rw [aux_sym_9572, ← Matrix.mul_assoc (aux_sym_364 ℝ b'), h_step_52990, Matrix.mul_assoc, ← Matrix.mul_assoc (aux_sym_364 ℝ T'), h_step_50869]
    simp only [Matrix.mul_assoc]
  refine ⟨c, iff_of_matrix_lem_17.2 ?_, ?_⟩
  · apply eq_of_matrix_lem_633 (δ * δ) (Nat.mul_pos hδ hδ)
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← aux_eq_lem_1874, ← hc]
    exact hc0
  · apply eq_of_matrix_lem_96 aux_sym_2648 (δ * δ) (Nat.mul_pos hδ hδ)
    rw [← key, hc, aux_eq_lem_1874, Matrix.smul_mul]

theorem aux_lem_26888 (L : aux_sym_10109 Γ ι) (L' : aux_sym_10109 Γ κ) (h1 : aux_sym_5787 L L) (h2 : aux_sym_5787 L L') (h3 : aux_sym_5787 L' L) (h4 : aux_sym_5787 L' L') :
    aux_sym_5787 (L.aux_sym_39 L') (L.aux_sym_39 L') := by
  intro s a ha
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, a = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks a).symm⟩
  have hj : (L.aux_sym_39 L').j = fromBlocks L.j 0 0 L'.j := rfl
  have hr : (L.aux_sym_39 L').ρ s = fromBlocks (L.ρ s) 0 0 (L'.ρ s) := rfl
  rw [iff_of_matrix_lem_17, hj] at ha
  simp only [aux_sym_364, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add] at ha
  rw [fromBlocks_inj] at ha
  obtain ⟨hA, hB, hC, hD⟩ := ha
  obtain ⟨A', hA', eA⟩ := h1 s A (iff_of_matrix_lem_17.2 hA)
  obtain ⟨B', hB', eB⟩ := h3 s B (iff_of_matrix_lem_17.2 hB)
  obtain ⟨C', hC', aux_sym_2158⟩ := h2 s C (iff_of_matrix_lem_17.2 hC)
  obtain ⟨D', hD', aux_sym_1682⟩ := h4 s D (iff_of_matrix_lem_17.2 hD)
  refine ⟨fromBlocks A' B' C' D', iff_of_matrix_lem_17.2 ?_, ?_⟩
  · rw [hj]
    simp only [aux_sym_364, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    exact fromBlocks_inj.2 ⟨iff_of_matrix_lem_17.1 hA', iff_of_matrix_lem_17.1 hB', iff_of_matrix_lem_17.1 hC', iff_of_matrix_lem_17.1 hD'⟩
  · rw [hr]
    simp only [aux_sym_364, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    exact fromBlocks_inj.2 ⟨eA, eB, aux_sym_2158, aux_sym_1682⟩

section pow
variable {μ : Type} [Fintype μ] [DecidableEq μ]

def aux_sym_7739 {R : Type} (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) : Matrix ι ι R := of fun k k' => X (k, p) (k', q)

theorem eq_of_matrix_lem_833 {R : Type} {X Y : Matrix (ι × μ) (ι × μ) R} (h : ∀ p q, aux_sym_7739 X p q = aux_sym_7739 Y p q) : X = Y := by
  ext ⟨i, p⟩ ⟨i', q⟩
  exact congr_fun (congr_fun (h p q) i) i'

theorem matrix_eq_lem_249 {R : Type} [Semiring R] (B : μ → Matrix ι ι R) (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) :
    aux_sym_7739 (blockDiagonal B * X) p q = B p * aux_sym_7739 X p q := by
  ext i i'
  simp only [aux_sym_7739, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ite_mul]

theorem matrix_eq_lem_37 {R : Type} [Semiring R] (B : μ → Matrix ι ι R) (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) :
    aux_sym_7739 (X * blockDiagonal B) p q = aux_sym_7739 X p q * B q := by
  ext i i'
  simp only [aux_sym_7739, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_ite]

theorem eq_of_matrix_lem_650 {R : Type} [Ring R] (X : Matrix (ι × μ) (ι × μ) ℤ) (p q : μ) :
    aux_sym_7739 (aux_sym_364 R X) p q = aux_sym_364 R (aux_sym_7739 X p q) := by
  ext; rfl

theorem matrix_eq_lem_287 (L : aux_sym_10109 Γ ι) : (L.pow μ).j = blockDiagonal fun _ => L.j := rfl
theorem matrix_eq_lem_82 (L : aux_sym_10109 Γ ι) (s : Γ) : (L.pow μ).ρ s = blockDiagonal fun _ => L.ρ s := rfl

theorem aux_lem_25900 (L : aux_sym_10109 Γ ι) (h : aux_sym_5787 L L) : aux_sym_5787 (L.pow μ) (L.pow μ) := by
  intro s a ha
  rw [iff_of_matrix_lem_17, matrix_eq_lem_287] at ha
  have hb : ∀ p q, ∃ b ∈ Hom L L ⊥, L.ρ s * aux_sym_364 aux_sym_6885 (aux_sym_7739 a p q) = aux_sym_364 aux_sym_6885 b * L.ρ s := by
    intro p q
    refine h s _ (iff_of_matrix_lem_17.2 ?_)
    have := congrArg (fun X => aux_sym_7739 X p q) ha
    simpa only [matrix_eq_lem_37, matrix_eq_lem_249, eq_of_matrix_lem_650] using this
  choose b hb hbs using hb
  let a' : Matrix (ι × μ) (ι × μ) ℤ := fun x y => b x.2 y.2 x.1 y.1
  have h_step_26231 : ∀ p q, aux_sym_7739 a' p q = b p q := fun p q => by ext; rfl
  refine ⟨a', iff_of_matrix_lem_17.2 ?_, ?_⟩
  · rw [matrix_eq_lem_287]
    refine eq_of_matrix_lem_833 fun p q => ?_
    rw [matrix_eq_lem_37, matrix_eq_lem_249, eq_of_matrix_lem_650, h_step_26231]
    exact iff_of_matrix_lem_17.1 (hb p q)
  · rw [matrix_eq_lem_82]
    refine eq_of_matrix_lem_833 fun p q => ?_
    rw [matrix_eq_lem_37, matrix_eq_lem_249, eq_of_matrix_lem_650, eq_of_matrix_lem_650, h_step_26231]
    exact hbs p q

theorem aux_lem_32688 (χ : Γ → aux_sym_6885) (L : aux_sym_10109 Γ ι) (h : aux_sym_7951 χ L) : aux_sym_7951 χ (L.pow μ) := by
  obtain ⟨E, hj, ⟨hE, hpos⟩, hs⟩ := h
  refine ⟨blockDiagonal fun _ => E, ?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · rw [matrix_eq_lem_287, ← blockDiagonal_mul, hj]
    ext ⟨i, p⟩ ⟨i', q⟩
    by_cases hp : p = q <;> by_cases hi : i = i' <;> simp [blockDiagonal_apply, Matrix.one_apply, hp, hi]
  · have h_step_42058 : ∀ i i', E i' i = -E i i' := fun i i' => by
      simpa using congr_fun (congr_fun hE i) i'
    ext ⟨i, p⟩ ⟨i', q⟩
    by_cases hp : p = q
    · subst hp; simpa [blockDiagonal_apply] using h_step_42058 i i'
    · simp [blockDiagonal_apply, hp, Ne.symm hp]
  · have e : (L.pow μ).jᵀ * (blockDiagonal fun _ : μ => E).map (Int.cast : ℤ → ℝ) =
        (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) ⊗ₖ (1 : Matrix μ μ ℝ) := by
      rw [matrix_eq_lem_287, blockDiagonal_transpose, blockDiagonal_map _ _ Int.cast_zero, ← blockDiagonal_mul]
      ext ⟨i, p⟩ ⟨i', q⟩
      by_cases hp : p = q <;> simp [blockDiagonal_apply, kroneckerMap_apply, Matrix.one_apply, hp]
    rw [e]
    exact hpos.kronecker PosDef.one
  · have hm : aux_sym_364 aux_sym_6885 (blockDiagonal fun _ : μ => E) = blockDiagonal fun _ => aux_sym_364 aux_sym_6885 E :=
      blockDiagonal_map _ _ Int.cast_zero
    rw [hm, matrix_eq_lem_82, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_smul]
    congr 1
    funext p
    exact hs s

end pow
end
end aux_sym_9716.P.AuxNs4434

theorem aux_sym_9716.P.aux_sym_720 (aux_sym_2648 : aux_sym_9716.aux_sym_655) (h_step_45250 : aux_sym_9716.aux_sym_8266) : aux_sym_9716.AuxNs4434 := by
  intro Γ ι κ _ _ _ _ _ L L'
  exact ⟨aux_sym_9716.P.AuxNs4434.aux_lem_1155 aux_sym_2648 L L', aux_sym_9716.P.AuxNs4434.aux_lem_26888 L L',
    fun μ _ _ => ⟨aux_sym_9716.P.AuxNs4434.aux_lem_25900 L, fun χ => aux_sym_9716.P.AuxNs4434.aux_lem_32688 χ L⟩⟩

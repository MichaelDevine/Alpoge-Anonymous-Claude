module
public import Proofs.NumberField.NumberFieldPolyRingHom11
public import Proofs.Polynomial.PolyFinrankSubmodule6
public import Proofs.NumberField.NumberFieldPlaceFinrankLt5

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open Polynomial aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3904

variable {F : Type} [Field F]

private def sumDef_150 {k : ℕ} (x : Fin (k + 1) → F) : F[X] := ∑ j, C (x j) * X ^ (j : ℕ)

private theorem poly_le_lem_90 {k : ℕ} (x : Fin (k + 1) → F) :
    (sumDef_150 x).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.2)

private theorem coeff_eq_lem_149 {k : ℕ} (x : Fin (k + 1) → F) (j : Fin (k + 1)) :
    (sumDef_150 x).coeff j = x j := by
  simp [sumDef_150, finsetSum_coeff, Fin.val_inj]

private theorem aux_sym_4676 {k : ℕ} (x : Fin (k + 1) → F) (n : ℕ) :
    (sumDef_150 x).coeff n = 0 ∨ ∃ j, (sumDef_150 x).coeff n = x j := by
  by_cases h : n < k + 1
  · exact Or.inr ⟨⟨n, h⟩, coeff_eq_lem_149 x ⟨n, h⟩⟩
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by have := poly_le_lem_90 x; omega))

private theorem coeff_lem_64 {k : ℕ} {p : F[X]} (hp : p.natDegree ≤ k) :
    sumDef_150 (fun j : Fin (k + 1) ↦ p.coeff j) = p := by
  rw [sumDef_150, Fin.sum_univ_eq_sum_range (fun j ↦ C (p.coeff j) * X ^ j) (k + 1)]
  exact (as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)).symm

private def matrixOptionDef_2 (x y : Fin 20 → F) (j : Fin 11 ⊕ Fin 11) :
    Matrix (Option (Fin 20)) (Fin 11 ⊕ Fin 11) F :=
  fun r ↦ Option.elim r (Pi.single j 1)
    fun i ↦ Sum.elim (fun k ↦ x i * y i ^ (k : ℕ)) fun k ↦ y i ^ (k : ℕ)

private def aux_sym_9792 : Option (Fin 20) → F := fun r ↦ Option.elim r 1 fun _ ↦ 0

private theorem matrix_eq_lem_338 (x y : Fin 20 → F) (j : Fin 11 ⊕ Fin 11)
    (v : Fin 11 ⊕ Fin 11 → F) : (matrixOptionDef_2 x y j).mulVec v none = v j := by
  simp [matrixOptionDef_2, Matrix.mulVec]

private theorem matrix_lem_45 (x y : Fin 20 → F) (j : Fin 11 ⊕ Fin 11)
    (v : Fin 11 ⊕ Fin 11 → F) (i : Fin 20) :
    (matrixOptionDef_2 x y j).mulVec v (some i) =
      aux_sym_9266 (sumDef_150 (v ∘ Sum.inl)) (sumDef_150 (v ∘ Sum.inr)) (x i) (y i) := by
  simp only [matrixOptionDef_2, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Option.elim,
    Sum.elim_inl, Sum.elim_inr, aux_sym_9266, sumDef_150, eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_X, Function.comp_apply, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by ring

section NumberField

variable [NumberField F]

private theorem aux_lem_29236 {k b : ℕ} (x : Fin (k + 1) → F) (hk : k ≤ b)
    (hx : ∀ j, ht (x j) ≤ b) : AuxNs3725 b (sumDef_150 x) := by
  refine ⟨(poly_le_lem_90 x).trans hk, fun n ↦ ?_⟩
  rcases aux_sym_4676 x n with h | ⟨j, h⟩ <;> rw [h]
  · simp
  · exact hx j

private theorem le_of_option_lem_14 {g : ℕ} {x y : Fin 20 → F} (hx : ∀ i, ht (x i) ≤ g)
    (hy : ∀ i, ht (y i) ≤ g) (j : Fin 11 ⊕ Fin 11) (r : Option (Fin 20))
    (k : Fin 11 ⊕ Fin 11) : ht (matrixOptionDef_2 x y j r k) ≤ 11 * g := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have aux_sym_5406 (i : Fin 20) (k : Fin 11) : ht (y i ^ (k : ℕ)) ≤ 10 * g := by
    rw [aux_eq_lem_12976]
    exact mul_le_mul (by exact_mod_cast Nat.lt_succ_iff.1 k.2) (hy i) (aux_sym_6339 _)
      (by norm_num)
  rcases r with _ | i
  · by_cases hk : k = j <;> simp [matrixOptionDef_2, hk, hg]
  · rcases k with k | k
    · exact (aux_sym_8418 _ _).trans (by linarith [hx i, aux_sym_5406 i k])
    · exact (aux_sym_5406 i k).trans (by linarith)

private theorem aux_le_lem_10631 {G : ℕ → ℕ} (h : aux_sym_8606 G) (g : ℕ) :
    184 ^ 21 * (11 * g + 1) ≤ G^[5] g := by
  have h₃ : g + 1000 ≤ G^[3] g := h.aux_sym_266 (h.aux_sym_582 2 g) (h.aux_le_lem_4309 g)
  have h₄ : 184 ^ 21 ≤ G^[4] g := h.aux_sym_32 (le_trans (by omega) h₃) (le_trans (by omega) h₃)
  have h_step_31931 : 11 * g + 1 ≤ G^[4] g := le_trans (by nlinarith) (h.aux_sym_351 h₃ h₃)
  exact h.aux_sym_351 h₄ h_step_31931

theorem aux_lem_21357 : auxDef_6346 := by
  intro G G' hG h_step_23509 g F _ _ x y hx hy
  obtain ⟨A₀, B₀, hAB₀, hA₀, hB₀, h₀⟩ :=
    AuxNs3904.aux_lem_5096 F 20 10 (fun i ↦ (x i, y i)) (by norm_num)
  set v₀ : Fin 11 ⊕ Fin 11 → F := Sum.elim (fun k ↦ A₀.coeff k) fun k ↦ B₀.coeff k
  obtain ⟨j, hj⟩ : ∃ j, v₀ j ≠ 0 := by
    by_contra! aux_sym_6589
    refine hAB₀.elim (fun h ↦ h ?_) fun h ↦ h ?_
    · rw [← coeff_lem_64 hA₀]
      simp [sumDef_150, show ∀ k : Fin 11, A₀.coeff k = 0 from fun k ↦ aux_sym_6589 (Sum.inl k)]
    · rw [← coeff_lem_64 hB₀]
      simp [sumDef_150, show ∀ k : Fin 11, B₀.coeff k = 0 from fun k ↦ aux_sym_6589 (Sum.inr k)]
  obtain ⟨v, aux_sym_6589, hvb⟩ := h_step_23509 F _ _ (matrixOptionDef_2 x y j) aux_sym_9792
    (11 * g) (by positivity) (le_of_option_lem_14 hx hy j) (fun r ↦ by
      rcases r with _ | i <;> simp [aux_sym_9792])
    ⟨(v₀ j)⁻¹ • v₀, funext fun r ↦ by
      rcases r with _ | i
      · simp [matrix_eq_lem_338, hj, aux_sym_9792]
      · rw [Matrix.mulVec_smul, Pi.smul_apply, matrix_lem_45]
        simp only [v₀, Sum.elim_comp_inl, Sum.elim_comp_inr, coeff_lem_64 hA₀,
          coeff_lem_64 hB₀]
        simp [h₀ i, aux_sym_9792]⟩
  have hN := hG.le (aux_le_lem_10631 hG.1 g) (by norm_num)
  have h_step_5714 : 10 ≤ G' g := hG.le (le_trans (by norm_num) (hG.1.aux_le_lem_4309 g)) (by norm_num)
  have hbound (k) : ht (v k) ≤ G' g := by
    refine (hvb k).trans ?_
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    calc (8 * (((11 + 11 : ℕ) : ℝ) + 1)) ^ (20 + 1) * (11 * (g : ℝ) + 1)
        = ((184 ^ 21 * (11 * g + 1) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast hN
  have h_step_20349 : v j = 1 := by
    simpa [matrix_eq_lem_338, aux_sym_9792] using congrFun aux_sym_6589 none
  refine ⟨sumDef_150 (v ∘ Sum.inl), sumDef_150 (v ∘ Sum.inr), ?_, poly_le_lem_90 _,
    poly_le_lem_90 _, aux_lem_29236 _ h_step_5714 fun k ↦ hbound _,
    aux_lem_29236 _ h_step_5714 fun k ↦ hbound _, fun i ↦ ?_⟩
  · rcases j with k | k
    · refine Or.inl fun h ↦ ?_
      simpa [h, h_step_20349] using coeff_eq_lem_149 (v ∘ Sum.inl) k
    · refine Or.inr fun h ↦ ?_
      simpa [h, h_step_20349] using coeff_eq_lem_149 (v ∘ Sum.inr) k
  · rw [← matrix_lem_45 x y j, aux_sym_6589]
    rfl

end NumberField

end AuxNs3019.AuxNs1893

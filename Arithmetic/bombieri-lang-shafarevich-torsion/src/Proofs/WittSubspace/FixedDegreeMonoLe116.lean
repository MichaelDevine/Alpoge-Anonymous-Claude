import Proofs.WittSubspace.FixedDegreeMatrixStruct24

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.AllDegreesForm Arithmetic2.RelativeForm
open AbcStatement (ht)

namespace WittSubspaceNs1190

theorem mono_le_lem_116 : Monotone (coreArithmeticDef_1626 0) := fun a b h => by
  unfold coreArithmeticDef_1626
  exact Nat.pow_le_pow_left (by omega) _

theorem witt_subspace_le_lem_974 (b : ℕ) : b ≤ coreArithmeticDef_1626 0 b := by
  unfold coreArithmeticDef_1626
  exact le_trans (by omega) (Nat.le_self_pow (by norm_num) (0 + b + 2))

theorem combinatorics_graph_le_lem_1586 {i j : ℕ} (b : ℕ) (h : i ≤ j) : (coreArithmeticDef_1626 0)^[i] b ≤ (coreArithmeticDef_1626 0)^[j] b :=
  Monotone.monotone_iterate_of_le_map mono_le_lem_116 (witt_subspace_le_lem_974 b) h

theorem witt_subspace_le_lem_442 (g : ℕ) : (g + 1) ^ 3 ≤ coreArithmeticDef_1626 0 g := by
  unfold coreArithmeticDef_1626
  calc (g + 1) ^ 3 ≤ (0 + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (0 + g + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem witt_subspace_le_lem_874 (g : ℕ) : artinGaloisDef_40 0 1 ((g + 1) ^ 3) ≤ (coreArithmeticDef_1626 0)^[10] g := by
  unfold artinGaloisDef_40
  rw [show (9 : ℕ) ^ 1 = 9 by norm_num, Function.iterate_succ_apply]
  exact mono_le_lem_116.iterate 9 (witt_subspace_le_lem_442 g)

theorem witt_subspace_le_lem_998 (X : ℕ) : X * (X * (X * (X + 1) + 1) + 2) ≤ coreArithmeticDef_1626 0 X := by
  unfold coreArithmeticDef_1626
  calc X * (X * (X * (X + 1) + 1) + 2) ≤ (0 + X + 2) ^ 4 := by ring_nf; nlinarith [Nat.zero_le X]
    _ ≤ (0 + X + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem witt_subspace_le_lem_502 {k N g : ℕ} (hk : k ≤ g) (hN : N ≤ g) :
    k * (N * (artinGaloisDef_40 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2) ≤ artinGaloisDef_40 0 2 g := by
  set X := (coreArithmeticDef_1626 0)^[10] g with hX
  have h_le_hyp_11190 : g ≤ X := combinatorics_graph_le_lem_1586 (i := 0) g (Nat.zero_le 10)
  have h₁ : artinGaloisDef_40 0 1 ((g + 1) ^ 3) ≤ X := witt_subspace_le_lem_874 g
  calc k * (N * (artinGaloisDef_40 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2)
      ≤ X * (X * (X * (X + 1) + 1) + 2) := by gcongr <;> omega
    _ ≤ coreArithmeticDef_1626 0 X := witt_subspace_le_lem_998 X
    _ = (coreArithmeticDef_1626 0)^[11] g := (Function.iterate_succ_apply' _ _ _).symm
    _ ≤ artinGaloisDef_40 0 2 g := combinatorics_graph_le_lem_1586 g (by norm_num)

theorem witt_subspace_le_of_fin_place_lem_16 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (t : 𝓞 F) :
    w (t : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) t

theorem exp_le_of_inf_place_lem_10 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    (t : 𝓞 F) : w (t : F) ≤ Real.exp (WittSubspaceNs70.logHeightFinrankDef_2 t) := by
  unfold WittSubspaceNs70.logHeightFinrankDef_2
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← InfinitePlace.norm_embedding_eq]
  exact le_trans (norm_embedding_le_house _ _) (le_max_right _ _)

theorem log_height_le_lem_150 {F : Type} [Field F] [NumberField F] (a b : F) : ht (a / b) ≤ ht a + ht b := by
  unfold AbcStatement.ht
  rw [← add_div, div_eq_mul_inv a b]
  gcongr
  exact le_trans (Height.logHeight₁_mul_le _ _) (by rw [Height.logHeight₁_inv])

theorem finrank_le_lem_40 (F : Type) [Field F] [NumberField F] : 0 ≤ finrankLogDef_14 F := by
  unfold finrankLogDef_14
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hR : 0 ≤ discrFinrankLogDef_4 F := by
    unfold discrFinrankLogDef_4
    exact div_nonneg (Real.log_nonneg hD) (by positivity)
  linarith [Real.log_nonneg hd]

theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (a : F) : 0 ≤ ht a := by
  unfold AbcStatement.ht
  exact div_nonneg (Height.zero_le_logHeight₁ a) (Nat.cast_nonneg _)

end WittSubspaceNs1190

open WittSubspaceNs1190 in
theorem witt_subspace_le_lem_636 : WittSubspaceNs1190 := by
  intro _ h_step_hyp_3476 h_step_hyp_23118 F _ _ k s r g 𝓛 c x V A J hk hs h_lt_hyp_224 hsr _ hV matrix_eq_zero_lem_168 h_step_hyp_47216
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  apply h_step_hyp_47216
  have primeZmodDef_58 : (k : ℝ) * (((s + r : ℕ) : ℝ) * ((artinGaloisDef_40 0 1 ((g + 1) ^ 3) : ℕ) * ((s + r : ℕ) + 1) + 1)
      + 2) ≤ (artinGaloisDef_40 0 2 g : ℕ) := by exact_mod_cast witt_subspace_le_lem_502 h_lt_hyp_224 hsr
  have h_lt_hyp_2122 : 0 < ((artinGaloisDef_40 0 2 g : ℕ) : ℝ) := by
    have h₁ : 0 < coreArithmeticDef_1626 0 g := by unfold coreArithmeticDef_1626; positivity
    exact_mod_cast lt_of_lt_of_le h₁ (combinatorics_graph_le_lem_1586 (i := 1) g (by norm_num : 1 ≤ 9 ^ 2))
  set G : ℝ := ((artinGaloisDef_40 0 2 g : ℕ) : ℝ) with h_step_hyp_17858
  set G₁ : ℝ := ((artinGaloisDef_40 0 1 ((g + 1) ^ 3) : ℕ) : ℝ) with h_step_hyp_59208
  set N : ℝ := ((s + r : ℕ) : ℝ) with h_step_hyp_57466
  have hG₁ : 0 ≤ G₁ := Nat.cast_nonneg _
  have hN : 0 ≤ N := Nat.cast_nonneg _
  clear_value G G₁ N
  have hfe := finrank_le_lem_40 F
  have h_step_hyp_17194 : 1 ≤ height_2 c := by
    unfold height_2
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => log_height_le_lem_88 (c k)]
  rw [mul_add] at matrix_eq_zero_lem_168
  have h_le_hyp_14016 : G * height_2 c ≤ J := by nlinarith
  have h_le_hyp_770 : G * finrankLogDef_14 F ≤ J := by nlinarith
  have h_lt_hyp_1466 : 0 ≤ J := by nlinarith
  have hS : G * ∑ l, ht (x l) ≤ N * J := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (x l) ≤ ∑ _l : Fin s ⊕ Fin r, J := Finset.sum_le_sum fun l _ => (hcon l).le
      _ = N * J := by simp [h_step_hyp_57466]
  let i₀ : Fin s := ⟨0, hs⟩
  have hVl : ∀ l, ht (V i₀ l) ≤ G₁ * (height_2 c + ∑ l, ht (x l)) := by
    intro l
    have h := h_step_hyp_23118 ((g + 1) ^ 3) F (𝓛.γ ⊕ (Fin s ⊕ Fin r)) (Sum.elim c x) (V i₀ l) (hV i₀ l)
    rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr] at h
    rw [← h_step_hyp_59208] at h
    calc ht (V i₀ l) ≤ _ := h
      _ = G₁ * (height_2 c + ∑ l, ht (x l)) := by unfold height_2; ring
  have artin_galois_eq_lem_3756 : ∀ l, G * ht (V i₀ l / x l) ≤ (G₁ * (N + 1) + 1) * J := by
    intro l
    have h₁ := log_height_le_lem_150 (V i₀ l) (x l)
    have h₂ := hVl l
    have h₃ := (hcon l).le
    calc G * ht (V i₀ l / x l) ≤ G * (G₁ * (height_2 c + ∑ l, ht (x l)) + ht (x l)) := by
          gcongr; linarith
      _ = G₁ * (G * height_2 c + G * ∑ l, ht (x l)) + G * ht (x l) := by ring
      _ ≤ G₁ * (J + N * J) + J := by gcongr
      _ = (G₁ * (N + 1) + 1) * J := by ring
  have hsum : G * ∑ l, ht (V i₀ l / x l) ≤ N * ((G₁ * (N + 1) + 1) * J) := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (V i₀ l / x l) ≤ ∑ _l : Fin s ⊕ Fin r, (G₁ * (N + 1) + 1) * J :=
          Finset.sum_le_sum fun l _ => artin_galois_eq_lem_3756 l
      _ = N * ((G₁ * (N + 1) + 1) * J) := by simp [h_step_hyp_57466]
  have hB : (k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * finrankLogDef_14 F) ≤ J := by
    have h_step_hyp_18880 : G * (∑ l, ht (V i₀ l / x l) + 2 * finrankLogDef_14 F) ≤
        (N * (G₁ * (N + 1) + 1) + 2) * J := by
      calc G * (∑ l, ht (V i₀ l / x l) + 2 * finrankLogDef_14 F)
          = G * ∑ l, ht (V i₀ l / x l) + 2 * (G * finrankLogDef_14 F) := by ring
        _ ≤ N * ((G₁ * (N + 1) + 1) * J) + 2 * J := by gcongr
        _ = (N * (G₁ * (N + 1) + 1) + 2) * J := by ring
    have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    refine le_of_mul_le_mul_left ?_ h_lt_hyp_2122
    calc G * ((k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * finrankLogDef_14 F))
        = k * (G * (∑ l, ht (V i₀ l / x l) + 2 * finrankLogDef_14 F)) := by ring
      _ ≤ k * ((N * (G₁ * (N + 1) + 1) + 2) * J) := by gcongr
      _ = (k * (N * (G₁ * (N + 1) + 1) + 2)) * J := by ring
      _ ≤ G * J := by gcongr
  have h_sum_hyp_130 : ∑ l, ht (V i₀ l / x l) + 2 * finrankLogDef_14 F ≤ J / k := by
    rw [le_div_iff₀ (by exact_mod_cast hk), mul_comm]
    exact hB
  obtain ⟨m, y, hm0, -, hy⟩ := h_step_hyp_3476 F (Fin s ⊕ Fin r) Finset.univ fun l => V i₀ l / x l
  have h_step_hyp_46074 : ∀ l, Matrix.vecMul (Pi.single i₀ (m : F)) V l / x l = (y l : F) := by
    intro l
    rw [Matrix.single_vecMul, (hy l (Finset.mem_univ _)).1]
    simp [Matrix.row, mul_div_assoc]
  refine ⟨Pi.single i₀ (m : F), ?_, ?_, ?_⟩
  · intro h
    apply hm0
    have h' := congr_fun h i₀
    simpa using h'
  · intro w
    refine ⟨0, by simp, fun l => ?_⟩
    rw [h_step_hyp_46074, zero_mul, sub_zero]
    exact witt_subspace_le_of_fin_place_lem_16 w _
  · intro w l
    rw [h_step_hyp_46074]
    exact le_trans (exp_le_of_inf_place_lem_10 w _)
      (Real.exp_le_exp.mpr (le_trans (hy l (Finset.mem_univ _)).2 h_sum_hyp_130))

end Arithmetic2.FixedDegree

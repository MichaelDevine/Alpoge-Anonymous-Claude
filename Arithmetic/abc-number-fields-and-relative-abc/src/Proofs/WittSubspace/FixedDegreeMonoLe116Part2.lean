import Proofs.WittSubspace.FixedDegreeDefsCoreArithmeticDeg
import Proofs.WittSubspace.FixedDegreeHypFinPlaceMatrixPart2
import Proofs.WittSubspace.CoreArithmeticNs2976CoreArithmeticEq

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

end

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Arithmetic2.V.WittSubspaceNs66 Arithmetic2.AllDegreesForm Arithmetic2.RelativeForm
open AbcStatement (ht)

private theorem log_height_le_lem_88 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem sum_le_lem_770 {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ height_2 c := by
  unfold height_2
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => log_height_le_lem_88 (c j)]

private theorem log_le_lem_1510 (K : Type) [Field K] [NumberField K] : 0 ≤ discrFinrankLogDef_4 K := by
  unfold discrFinrankLogDef_4
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg _)

private theorem finrank_le_lem_40 (K : Type) [Field K] [NumberField K] : 0 ≤ finrankLogDef_14 K := by
  unfold finrankLogDef_14
  linarith [Real.log_natCast_nonneg (finrank ℚ K), log_le_lem_1510 K]

private theorem abs_le_lem_2456 (n : ℕ) : n ≤ (n + 1) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Nat.le_succ n).trans (Nat.le_self_pow hn.ne' (n + 1))

private theorem abelian_heights_le_lem_458 (k K s y : ℕ) :
    k ≤ 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
  have hX : 0 < 20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
    have := (s + 2).factorial_pos
    positivity
  calc k = k * 1 := (mul_one k).symm
    _ ≤ k * (20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1)))) :=
        Nat.mul_le_mul_left k hX
    _ = 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by ring

theorem abelian_heights_eq_lem_340 : ArtinGaloisBoundsNs := by
  intro F _ _ K k s r W T y g γ _ c J _ _ hK h_eq_hyp_5894 hKW hT h_nat_deg_le_hyp_114 matrix_eq_zero_lem_168
  refine ⟨(abelian_heights_le_lem_458 k K s y).trans (hT.trans (h_eq_hyp_5894.trans h_nat_deg_le_hyp_114)),
    hK.trans ((abs_le_lem_2456 K).trans (hKW.trans h_nat_deg_le_hyp_114)), ?_⟩
  exact (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (sum_le_lem_770 c) (finrank_le_lem_40 F))).trans matrix_eq_zero_lem_168

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open Matrix

namespace CoreArithmeticNs2782
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem det_ne_zero_of_matrix_lem_26 (d : WittSubspaceFactorsNs F s r) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    (hx : ∀ l, d.x l ≠ 0) (hV : ∀ i j, V i (.inl j) = if i = j then 1 else 0)
    {C : Matrix (Fin s) (Fin s) F} (hC : C.det ≠ 0) (hν : d.ν = matrixMatrixDef_194 d.x V * C) :
    ((d.matrixDef_10 finSumFinEquiv.symm s).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
  have h_step_hyp_9594 : ((d.matrixDef_10 finSumFinEquiv.symm s).submatrix finSumFinEquiv.symm id).submatrix
      finSumFinEquiv finSumFinEquiv = fromBlocks (diagonal (fun i => (d.x (.inl i))⁻¹) * C) 0
        (d.ν.submatrix Sum.inr id) 1 := by
    ext (a | m) (k | m')
    · simp [WittSubspaceFactorsNs.matrixDef_10, hν, matrixMatrixDef_194, Matrix.mul_apply, hV, diagonal_apply, div_eq_inv_mul]
    · simp [WittSubspaceFactorsNs.matrixDef_10]
    · simp [WittSubspaceFactorsNs.matrixDef_10]
    · simp [WittSubspaceFactorsNs.matrixDef_10, one_apply]
  rw [← det_submatrix_equiv_self finSumFinEquiv, h_step_hyp_9594, det_fromBlocks_zero₁₂, det_one, mul_one,
    det_mul, det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hx _)) hC

theorem det_ne_zero_lem_104 (d : WittSubspaceFactorsNs F s r) {j : ℕ} (hj : j < s)
    {π : Fin (s + r) → Fin s ⊕ Fin r}
    (hπ : ((d.matrixDef_10 π (j + 1)).submatrix finSumFinEquiv.symm id).det ≠ 0) :
    ∃ π' : Fin (s + r) → Fin s ⊕ Fin r,
      ((d.matrixDef_10 π' j).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
  set A := (d.matrixDef_10 π (j + 1)).submatrix finSumFinEquiv.symm id with hA
  set k : Fin (s + r) := ⟨j, by omega⟩ with hk
  obtain ⟨i, hi⟩ : ∃ i, A.adjugate k i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have h0 : A.adjugate.det = 0 := det_eq_zero_of_row_eq_zero k h
    rw [det_adjugate] at h0
    exact hπ (pow_eq_zero_iff'.mp h0).1
  refine ⟨Function.update π k (finSumFinEquiv.symm i), ?_⟩
  have hcol : (d.matrixDef_10 (Function.update π k (finSumFinEquiv.symm i)) j).submatrix
      finSumFinEquiv.symm id = A.updateCol k (Pi.single i 1) := by
    ext a c
    by_cases hc : c = k
    · subst hc
      simp [hk, WittSubspaceFactorsNs.matrixDef_10, Pi.single_apply]
    · have hiff : ((c : ℕ) < j ∧ (c : ℕ) < s) ↔ ((c : ℕ) < j + 1 ∧ (c : ℕ) < s) := by
        have : (c : ℕ) ≠ j := fun h => hc (Fin.ext h)
        omega
      simp only [hA, submatrix_apply, WittSubspaceFactorsNs.matrixDef_10, updateCol_ne hc,
        Function.update_of_ne hc, id, hiff]
  rw [hcol, ← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_single_one]
  simpa using hi

end CoreArithmeticNs2782

open CoreArithmeticNs2782 in
theorem det_exists_lem_40 : CoreArithmeticNs2782 := by
  intro F _ _ s r d V hx hV ⟨C, hC, hν⟩
  have key : ∀ t ≤ s, ∃ π : Fin (s + r) → Fin s ⊕ Fin r,
      ((d.matrixDef_10 π (s - t)).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨_, by simpa using det_ne_zero_of_matrix_lem_26 d V hx hV hC hν⟩
    | succ t ih =>
      intro ht
      obtain ⟨π, hπ⟩ := ih (by omega)
      rw [show s - t = s - (t + 1) + 1 by omega] at hπ
      exact det_ne_zero_lem_104 d (by omega) hπ
  choose π hπ using key
  refine ⟨fun j => if h : j ≤ s then π (s - j) (Nat.sub_le s j) else finSumFinEquiv.symm,
    fun j => ?_⟩
  have hj : (j : ℕ) ≤ s := Nat.lt_succ_iff.mp j.isLt
  simp only [hj, ↓reduceDIte]
  have h := hπ (s - j) (Nat.sub_le s j)
  rwa [Nat.sub_sub_self hj] at h

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Arithmetic2.RelativeForm Arithmetic2.RelativeForm.WittSubspaceNs546

namespace WittSubspaceNs910
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

def matrixDef_252 (i₀ : ι) (e : ι → ℤ) (u : F) : Matrix ι ι F :=
  Matrix.updateCol 1 i₀ fun l => if l = i₀ then u / e i₀ else -(e l : F) / e i₀

theorem matrix_eq_lem_2350 (i₀ : ι) (a t : ι → F) (l : ι) :
    (Matrix.updateCol (1 : Matrix ι ι F) i₀ a).mulVec t l =
        (if l = i₀ then 0 else t l) + a l * t i₀ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.updateCol_apply, Matrix.one_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    Finset.sum_congr rfl (g := fun k => if l = k then t k else 0) fun k hk => by
      simp [Finset.ne_of_mem_erase hk], Finset.sum_ite_eq]
  by_cases h : l = i₀ <;> simp [h, add_comm]

theorem matrix_eq_lem_216 {i₀ : ι} {e : ι → ℤ} {u : F} (he : (e i₀ : F) ≠ 0) (hu : u ≠ 0) :
    Matrix.updateCol (1 : Matrix ι ι F) i₀ (fun l => (e l : F) / u) * matrixDef_252 i₀ e u = 1 := by
  ext i j
  change (Matrix.updateCol (1 : Matrix ι ι F) i₀ _).mulVec (fun k => matrixDef_252 i₀ e u k j) i = _
  rw [matrix_eq_lem_2350]
  by_cases hj : j = i₀
  · subst hj
    by_cases hi : i = j
    · subst hi
      simp [matrixDef_252]
      field_simp
    · simp [matrixDef_252, hi]
      field_simp
      ring
  · have hj' : i₀ ≠ j := Ne.symm hj
    by_cases hi : i = i₀ <;> simp [matrixDef_252, hi, hj, hj', Matrix.one_apply]

variable [NumberField F]

theorem witt_subspace_eq_of_fin_place_lem_4 {w : FinitePlace F} {y u : F} {k : ℤ} (hy : y ≠ 0) (hu : u ≠ 0)
    (finrank_le_lem_38 : order w u = 1) (h₁ : w (y * u ^ (-k)) ≤ 1) (h₂ : w (u ^ k / y) ≤ 1) : order w y = k := by
  have hL := prime_spectrum_fin_place_ideal_ne_zero_lem w
  have polynomial_rings_eq_of_mvpoly_poly_lem_1356 : 0 < w y := FinitePlace.pos_iff.2 hy
  have pu : 0 < w u := FinitePlace.pos_iff.2 hu
  rw [map_mul, map_zpow₀] at h₁
  rw [map_div₀, map_zpow₀] at h₂
  have a₁ := Real.log_nonpos (by positivity) h₁
  have a₂ := Real.log_nonpos (by positivity) h₂
  rw [Real.log_mul polynomial_rings_eq_of_mvpoly_poly_lem_1356.ne' (by positivity), Real.log_zpow, ideal_val_ne_zero_of_fin_place_lem w hy, ideal_val_ne_zero_of_fin_place_lem w hu, finrank_le_lem_38] at a₁
  rw [Real.log_div (by positivity) polynomial_rings_eq_of_mvpoly_poly_lem_1356.ne', Real.log_zpow, ideal_val_ne_zero_of_fin_place_lem w hy, ideal_val_ne_zero_of_fin_place_lem w hu, finrank_le_lem_38] at a₂
  push_cast at a₁ a₂
  have b₁ : (k : ℝ) ≤ order w y := le_of_mul_le_mul_right (by linarith) hL
  have b₂ : (order w y : ℝ) ≤ k := le_of_mul_le_mul_right (by linarith) hL
  exact_mod_cast le_antisymm b₂ b₁

theorem ideal_norm_ideal_eq_of_fin_place_lem_24 {w : FinitePlace F} {u : F} (hu : u ≠ 0) (finrank_le_lem_38 : order w u = 1) :
    w u = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)⁻¹ := by
  have pu : 0 < w u := FinitePlace.pos_iff.2 hu
  have matrix_linear_eq_lem_1198 : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) :=
    Nat.cast_pos.2 (lt_trans one_pos (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))
  have h := ideal_val_ne_zero_of_fin_place_lem w hu
  rw [finrank_le_lem_38, Int.cast_one, one_mul, IsFinPlaceIdealNormIdealLtPred, ← Real.log_inv] at h
  exact Real.log_injOn_pos pu (inv_pos.2 matrix_linear_eq_lem_1198) h

end WittSubspaceNs910
open WittSubspaceNs910

theorem witt_subspace_eq_lem_234 : WittSubspaceNs910 := by
  intro F ι _ _ _ _ K D W x J u inf_place_fld_8 κ₁ S hx hK w
  obtain ⟨hu, -, h₁, -⟩ := hK
  obtain ⟨⟨-, -, h_step_hyp_4362⟩, -, hS, huw, matrix_linear_eq_lem_5150, matrix_linear_le_lem_796⟩ := h₁ w
  have h_ne_zero_hyp_810 := (hu false).1
  by_cases hk : (κ₁ w).kind = 1
  · have he : ((κ₁ w).e (κ₁ w).i₀ : F) ≠ 0 := Int.cast_ne_zero.2 (h_step_hyp_4362 hk)
    obtain ⟨finrank_le_lem_38, hwe⟩ := matrix_linear_le_lem_796 hk
    have hM := matrix_eq_lem_216 he h_ne_zero_hyp_810
    show (finPlaceMatrixDef_2 (κ₁ w) (u false)).det ≠ 0 ∧ _
    simp only [finPlaceMatrixDef_2, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM]
    refine ⟨?_, fun i l => ?_, fun hw => absurd (hS hw) (by simp [hk]), fun v core_arithmetic_eq_lem_15176 => ?_⟩
    · exact right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hM, Matrix.det_one])
    · simp only [matrixDef_252, Matrix.updateCol_apply]
      split_ifs with hl hi
      · rw [map_div₀, hwe, div_one]
        exact huw
      · rw [show -((κ₁ w).e i : F) = ((-(κ₁ w).e i : ℤ) :
            F) by push_cast; rfl, map_div₀, hwe, div_one]
        exact fin_place_ne_zero_lem_6 w _
      · rw [Matrix.one_apply]
        split_ifs <;> simp
    · set y : ι → F := fun l => v l / x l
      set t := (matrixDef_252 (κ₁ w).i₀ (κ₁ w).e (u false)).mulVec y
      have hy : ∀ l, y l = (if l = (κ₁ w).i₀ then 0 else t l) + (κ₁ w).e l / u false * t
          (κ₁ w).i₀ := by
        intro l
        rw [← matrix_eq_lem_2350 (κ₁ w).i₀ (fun l => ((κ₁ w).e l : F) / u false) t l]
        simp only [t, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
      refine ⟨t (κ₁ w).i₀ / u false, ?_, fun l => ?_⟩
      · rw [map_div₀, ideal_norm_ideal_eq_of_fin_place_lem_24 h_ne_zero_hyp_810 finrank_le_lem_38, div_inv_eq_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (core_arithmetic_eq_lem_15176 _) (Nat.cast_nonneg _)) (one_mul _).le
      · have ho : order w (x l) = (κ₁ w).e l :=
          witt_subspace_eq_of_fin_place_lem_4 (hx l) h_ne_zero_hyp_810 finrank_le_lem_38 (matrix_linear_eq_lem_5150 l).1 (by simpa [hk] using (matrix_linear_eq_lem_5150 l).2)
        rw [ho]
        change w (y l - _) ≤ 1
        rw [hy l, show ∀ a b c d : F, a + b / c * d - d / c * b = a by intros; ring]
        split_ifs
        · simp
        · exact core_arithmetic_eq_lem_15176 l
  · have h1 : finPlaceMatrixDef_2 (κ₁ w) (u false) = 1 := by simp [finPlaceMatrixDef_2, hk]
    simp only [h1]
    refine ⟨by simp, fun i l => ?_, fun _ => trivial, fun v core_arithmetic_eq_lem_15176 =>
        ⟨0, by simp, fun l => by simpa using core_arithmetic_eq_lem_15176 l⟩⟩
    rw [Matrix.one_apply]
    split_ifs <;> simp

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Arithmetic2.RelativeForm
open AbcStatement (ht)

theorem core_arithmetic_eq_lem_22154 : IsFinrankLePred72 := by
  intro IsTensorLiouvillePropPred10 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_le_hyp_8720, -, -, -, -, hK, -, -, ht₀⟩ := hP
  have h_step_hyp_22504 : ∀ κ, κ.IsLinearRecurrenceEqZeroPred d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ :=
    fun κ hκ τ => (hC.2.1 κ hκ τ).1
  have hsum := IsTensorLiouvillePropPred10 F (Fin s ⊕ Fin r) φ d.K d.D d.W d.x d.J d.u d.inf_place_fld_8 d.κ₁ S ch.shape
    (d.finPlaceInfPlaceDef ch) (d.finPlaceDef_4 ch) ch.l₁ e d.t h_le_hyp_8720.ne_zero hK
    (fun w => h_step_hyp_22504 _ (hK.2.1 w).1 _) (fun w => h_step_hyp_22504 _ (hK.2.2.1 w).1 _)
  have matrix_eq_zero_lem_168 : d.J ≤ (d.t : ℝ) * ht (d.x ch.l₁) := by
    rw [ht₀]; exact hC.2.2.2
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  calc finrank ℚ F * d.J ≤ finrank ℚ F * ((d.t : ℝ) * ht (d.x ch.l₁)) :=
        mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 hd
    _ = finrank ℚ F * d.t * ht (d.x ch.l₁) := by ring
    _ ≤ _ := hsum

end Arithmetic2.FixedDegree

end

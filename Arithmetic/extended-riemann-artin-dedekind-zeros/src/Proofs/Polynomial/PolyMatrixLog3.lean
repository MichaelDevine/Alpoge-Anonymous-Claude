module

public import Proofs.Polynomial.PolyPowerSeriesMatrixEqZero7
public import Proofs.Polynomial.PolyMatrixSubmoduleEq3
public import Proofs.Polynomial.PolyMatrixDetMem3
public import Proofs.Matrix.MatrixLogFinsetEq3
public import Proofs.Matrix.MatrixDetFinsetEq7
public import Proofs.Measure.MeasureRingHomEventually
public import Proofs.Matrix.MatrixFilterLogEq

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

namespace AuxNs5834

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

def finsetProdDef_33 (a : ℕ) (c : Fin k) (n : ℕ) : ℝ :=
  (a : ℝ) ^ (2 * n + 1 - n / k) *
    (∏ m ∈ (Finset.range n).filter (fun m => F.aux_decl_47 c m ≠ F.aux_decl_47 c n),
      |((F.node (F.aux_decl_47 c n) - F.node (F.aux_decl_47 c m) : ℤ) : ℝ)|) *
    ∏ v, |((F.u a (F.aux_decl_47 c n) v : ℤ) : ℝ)| ^ (-((2 * F.aux_sym_7579 : ℕ) : ℤ))

theorem finset_prod_ne_zero_of_matrix_lem {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.aux_sym_7579))) {aux_sym_8813 : Matrix (Fin (2 * F.aux_sym_7579) × Fin k) (Fin (k * (2 * F.aux_sym_7579))) ℚ}
    (hPQ : (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) * aux_sym_8813 = 1) : ∃ lam : ℚ,
      |lam| = (a : ℚ) ^ (2 * (n : ℕ) + 1 - ((n : ℕ) / k)) *
          (∏ m ∈ (Finset.range n).filter (fun m => F.aux_decl_47 c m ≠ F.aux_decl_47 c n),
            |((F.node (F.aux_decl_47 c n) - F.node (F.aux_decl_47 c m) : ℤ) : ℚ)|) *
          ∏ v, |((F.u a (F.aux_decl_47 c n) v : ℤ) : ℚ)| ^ (-((2 * F.aux_sym_7579 : ℕ) : ℤ)) ∧ lam ≠ 0 ∧
      F.matrixDef_137 a c n * aux_sym_8813 *
          polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m) (k * (2 * F.aux_sym_7579) - n) (k * (2 * F.aux_sym_7579)) =
        lam • aux_sym_8762 (F.auxDef_14031 a (F.aux_decl_47 c n)) (k * (2 * F.aux_sym_7579) - n) ∧
      F.matrixDef_142 a c n * aux_sym_8813 *
          polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m) (k * (2 * F.aux_sym_7579) - n) (k * (2 * F.aux_sym_7579)) = 0 := by
  obtain ⟨lam, aux_sym_6910, aux_sym_10077⟩ := F.matrix_finset_eq_zero_lem_2 ha hu c n
  have h_step_41741 : lam ≠ 0 := by
    rw [← abs_pos, aux_sym_6910]
    refine mul_pos (mul_pos (pow_pos (by exact_mod_cast (show 0 < a by omega)) _)
      (Finset.prod_pos fun m hm => ?_))
      (Finset.prod_pos fun v _ => zpow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (hu _ v))) _)
    rw [abs_pos, Int.cast_ne_zero, sub_ne_zero]
    exact fun h => (Finset.mem_filter.mp hm).2 (F.inj h).symm
  refine ⟨lam, aux_sym_6910, h_step_41741, Matrix.ext_iff_mulVec.mpr fun f => ?_, Matrix.ext_iff_mulVec.mpr fun f => ?_⟩
  · have key := aux_sym_10077 f (aux_sym_8813 *ᵥ (polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m) (k * (2 * F.aux_sym_7579) - n)
      (k * (2 * F.aux_sym_7579)) *ᵥ f)) (by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec])
    funext u
    cases u
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, ← key.2]
    rfl
  · have key := aux_sym_10077 f (aux_sym_8813 *ᵥ (polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m) (k * (2 * F.aux_sym_7579) - n)
      (k * (2 * F.aux_sym_7579)) *ᵥ f)) (by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec])
    funext m
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec, Pi.zero_apply]
    by_cases hm : (m : ℕ) < n
    · rw [← key.1 m hm]
      simp only [Matrix.mulVec, dotProduct, AuxNs5834.matrixDef_142, Matrix.of_apply, if_pos hm]
    · simp only [Matrix.mulVec, dotProduct, AuxNs5834.matrixDef_142, Matrix.of_apply, if_neg hm, zero_mul,
        Finset.sum_const_zero]

theorem matrix_finset_eq_lem {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) {n : ℕ}
    (hn : n ≤ k * (2 * F.aux_sym_7579)) :
    ∃ (G : Matrix (Fin (k * (2 * F.aux_sym_7579) - n)) (Fin (k * (2 * F.aux_sym_7579))) ℚ)
      (H : Matrix (Fin (k * (2 * F.aux_sym_7579))) (Fin (k * (2 * F.aux_sym_7579))) ℚ),
      G * polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m) (k * (2 * F.aux_sym_7579) - n) (k * (2 * F.aux_sym_7579)) = 1 ∧
      (1 - polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m) (k * (2 * F.aux_sym_7579) - n) (k * (2 * F.aux_sym_7579)) * G) *
        (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) = H * F.matrixDef_142 a c n := by
  obtain ⟨s, hs⟩ := PolyMatrixNs6.matrix_finset_eq_lem_3 F (a := a) c n (k * (2 * F.aux_sym_7579) - n)
    (k * (2 * F.aux_sym_7579)) (by omega)
  have hG : aux_sym_9362 ℚ s *
      polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m) (k * (2 * F.aux_sym_7579) - n) (k * (2 * F.aux_sym_7579)) = 1 := by
    rw [← PolyMatrixNs6.finset_prod_mem_lem_6, ← AuxNs5324.eq_of_matrix_lem_2, hs, AuxNs5324.matrix_eq_lem_6]
  obtain ⟨H, hH⟩ := PolyMatrixNs6.matrix_eq_lem_111 (F.matrixDef_142 a c n)
    ((1 - polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m) (k * (2 * F.aux_sym_7579) - n) (k * (2 * F.aux_sym_7579)) *
      aux_sym_9362 ℚ s) * (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a)) fun x hx => by
    obtain ⟨f, hf⟩ := F.matrix_finset_mem_lem_3 ha hu c hn x fun m hm => by
      have := congrFun hx m
      simpa [AuxNs5834.matrixDef_142, Matrix.mulVec, dotProduct, hm] using this
    rw [← Matrix.mulVec_mulVec, hf, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, hG, Matrix.mul_one, sub_self, Matrix.zero_mulVec]
  exact ⟨aux_sym_9362 ℚ s, H, hG, hH⟩

theorem finset_prod_le_of_matrix_lem {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) {n : ℕ}
    (hn : n ≤ k * (2 * F.aux_sym_7579)) {aux_sym_8813 : Matrix (Fin (2 * F.aux_sym_7579) × Fin k) (Fin (k * (2 * F.aux_sym_7579))) ℚ}
    (hQP : aux_sym_8813 * (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) = 1) :
    (AuxStruct26.Sub.aux_sym_254 (F.matrixDef_142 a c n) ⊥ : A.M.Sub (Fin (2 * F.aux_sym_7579) × Fin k)) ≤
      AuxStruct26.Sub.map (aux_sym_8813 * polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m) (k * (2 * F.aux_sym_7579) - n)
        (k * (2 * F.aux_sym_7579))) ⊤ := by
  obtain ⟨G, H, -, hH⟩ := matrix_finset_eq_lem F ha hu c hn
  rw [AuxStruct26.Sub.aux_iff_lem_969]
  intro x hx
  rw [AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_sym_334] at hx
  have h1 : aux_sym_47 A.M.W (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) x =
      aux_sym_47 A.M.W (polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m) (k * (2 * F.aux_sym_7579) - n) (k * (2 * F.aux_sym_7579)) * G)
        (aux_sym_47 A.M.W (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) x) := by
    have h2 := congrArg (aux_sym_47 A.M.W H) hx
    rw [map_zero, ← aux_sym_10662, ← hH, aux_sym_10662, eq_of_matrix_lem_242, aux_sym_324] at h2
    exact sub_eq_zero.mp h2
  refine AuxStruct26.Sub.aux_sym_206.mpr ⟨aux_sym_47 A.M.W (G * (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a)) x, AuxStruct26.Sub.aux_lem_554 _, ?_⟩
  rw [aux_sym_10662 aux_sym_8813, aux_sym_10662 G, ← aux_sym_10662 _ G, ← h1, ← aux_sym_10662 aux_sym_8813, hQP, aux_sym_324]

theorem finset_prod_eq_of_matrix_lem {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : Fin (k * (2 * F.aux_sym_7579)))
    {aux_sym_8813 : Matrix (Fin (2 * F.aux_sym_7579) × Fin k) (Fin (k * (2 * F.aux_sym_7579))) ℚ}
    (hQP : aux_sym_8813 * (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) = 1) (hPQ : (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) * aux_sym_8813 = 1) :
    F.aux_sym_1595 a c n = F.S ⊓ AuxStruct26.Sub.map (aux_sym_8813 * polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m)
      (k * (2 * F.aux_sym_7579) - n) (k * (2 * F.aux_sym_7579))) ⊤ := by
  obtain ⟨lam, -, -, -, hb⟩ := finset_prod_ne_zero_of_matrix_lem F ha hu c n hPQ
  unfold AuxNs5834.aux_sym_1595
  congr 1
  refine le_antisymm (finset_prod_le_of_matrix_lem F ha hu c n.2.le hQP) ?_
  rw [AuxStruct26.Sub.iff_of_matrix_lem_7, AuxStruct26.Sub.aux_eq_lem_255, ← Matrix.mul_assoc, hb, AuxStruct26.Sub.matrix_eq_lem]

theorem finset_prod_eq_of_matrix_lem_2 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : Fin (k * (2 * F.aux_sym_7579)))
    {aux_sym_8813 : Matrix (Fin (2 * F.aux_sym_7579) × Fin k) (Fin (k * (2 * F.aux_sym_7579))) ℚ}
    (hQP : aux_sym_8813 * (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) = 1) (hPQ : (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) * aux_sym_8813 = 1) :
    (F.aux_sym_1595 a c n).map (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) = (F.E.aux_decl_973 (k * (2 * F.aux_sym_7579) - n)).map
      (polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m) (k * (2 * F.aux_sym_7579) - n) (k * (2 * F.aux_sym_7579))) := by
  have hn := n.2
  have e1 : (F.S.map (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) : A.M.Sub (Fin (k * (2 * F.aux_sym_7579)))) =
      F.E.aux_decl_973 (k * (2 * F.aux_sym_7579)) := by
    rw [← AuxStruct26.Sub.aux_eq_lem_195, PolyMatrixNs6.aux_eq_lem_13853 F ha, PolyMatrixNs25.aux_eq_lem_1039]
  have e2 : (AuxStruct26.Sub.map (aux_sym_8813 * polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m) (k * (2 * F.aux_sym_7579) - n)
      (k * (2 * F.aux_sym_7579))) ⊤).map (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) = AuxStruct26.Sub.map (polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n,
        F.aux_sym_9993 a c m) (k * (2 * F.aux_sym_7579) - n) (k * (2 * F.aux_sym_7579))) (⊤ : A.M.Sub (Fin (k * (2 * F.aux_sym_7579) - n))) := by
    rw [AuxStruct26.Sub.aux_eq_lem_195, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have aux_sym_7858 := PolyMatrixNs6.finset_prod_eq_lem_23 F ha hu c n (k * (2 * F.aux_sym_7579) - n) (k * (2 * F.aux_sym_7579)) (by omega)
  rw [finset_prod_eq_of_matrix_lem F ha hu c n hQP hPQ, AuxStruct26.Sub.eq_of_matrix_lem_882 hPQ hQP, AuxStruct26.Sub.eq_of_matrix_lem_9,
    ← AuxStruct26.Sub.eq_of_matrix_lem_882 hPQ hQP, ← AuxStruct26.Sub.eq_of_matrix_lem_882 hPQ hQP, e1, e2, ← aux_sym_7858, AuxStruct26.Sub.aux_eq_lem_36,
    inf_comm]

theorem aux_eq_lem_2121 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.aux_sym_7579))) :
    F.aux_sym_1595 a c ((n : ℕ) + 1) = F.aux_sym_1595 a c n ⊓ AuxStruct26.Sub.aux_sym_254 (F.matrixDef_137 a c n) ⊥ := by
  have key : ∀ (j : ℕ) (x : Fin (2 * F.aux_sym_7579) × Fin k → A.M.W), aux_sym_47 A.M.W (F.matrixDef_142 a c j) x = 0 ↔
      ∀ m : Fin (k * (2 * F.aux_sym_7579)), (m : ℕ) < j → aux_sym_47 A.M.W (F.aux_decl_172 a c) x m = 0 := by
    intro j x
    rw [funext_iff]
    refine forall_congr' fun m => ?_
    by_cases hm : (m : ℕ) < j
    · simp only [aux_sym_9294, AuxNs5834.matrixDef_142, Matrix.of_apply, if_pos hm, Pi.zero_apply]
      exact ⟨fun h _ => h, fun h => h hm⟩
    · simp only [aux_sym_9294, AuxNs5834.matrixDef_142, Matrix.of_apply, if_neg hm, zero_smul,
        Finset.sum_const_zero, Pi.zero_apply]
      exact ⟨fun _ h => absurd h hm, fun _ => trivial⟩
  have h_step_11028 : ∀ x : Fin (2 * F.aux_sym_7579) × Fin k → A.M.W,
      aux_sym_47 A.M.W (F.matrixDef_137 a c n) x = 0 ↔ aux_sym_47 A.M.W (F.aux_decl_172 a c) x n = 0 := by
    intro x
    simp only [funext_iff, Unique.forall_iff, Pi.zero_apply, aux_sym_9294, AuxNs5834.matrixDef_137, Matrix.of_apply]
  unfold AuxNs5834.aux_sym_1595
  rw [inf_assoc]
  congr 1
  ext x
  simp only [AuxStruct26.Sub.aux_iff_lem_49, AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_sym_334, key, h_step_11028]
  constructor
  · intro h
    exact ⟨fun m hm => h m (by omega), h n (by omega)⟩
  · rintro ⟨h1, h2⟩ m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
    · exact h1 m hm
    · rw [show m = n from Fin.ext hm]
      exact h2

theorem aux_lem_19015 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) :
    F.E.aux_sym_10349 (aux_sym_154 (F.aux_sym_283 a w)) := by
  have h := PolyMatrixNs6.aux_lem_16534 F ha hu w (s := 1) one_ne_zero
  simpa [aux_sym_154, AuxNs5834.aux_sym_283] using h

theorem aux_lem_26328 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.aux_sym_7579))) :
    ((F.aux_sym_1595 a c n).map (F.matrixDef_137 a c n) : A.M.Sub Unit) =
      (F.E.aux_decl_973 (k * (2 * F.aux_sym_7579) - n)).map (aux_sym_8762 (aux_sym_154 (F.aux_sym_283 a (F.aux_decl_47 c n))) (k * (2 * F.aux_sym_7579) - n)) := by
  obtain ⟨aux_sym_8813, hQP, hPQ⟩ := PolyMatrixNs6.matrix_eq_lem_134 F ha
  obtain ⟨lam, -, h_step_41741, aux_sym_10077, -⟩ := finset_prod_ne_zero_of_matrix_lem F ha hu c n hPQ
  calc ((F.aux_sym_1595 a c n).map (F.matrixDef_137 a c n) : A.M.Sub Unit)
      = (F.E.aux_decl_973 (k * (2 * F.aux_sym_7579) - n)).map (aux_sym_8762 (F.auxDef_14031 a (F.aux_decl_47 c n)) (k * (2 * F.aux_sym_7579) - n)) := by
        rw [show F.matrixDef_137 a c n = F.matrixDef_137 a c n * aux_sym_8813 * (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) by
            rw [Matrix.mul_assoc, hQP, Matrix.mul_one], ← AuxStruct26.Sub.aux_eq_lem_195,
          finset_prod_eq_of_matrix_lem_2 F ha hu c n hQP hPQ, AuxStruct26.Sub.aux_eq_lem_195, aux_sym_10077,
          AuxStruct26.Sub.eq_of_matrix_lem_555 (IsUnit.mk0 lam h_step_41741)]
    _ = _ := rfl

theorem aux_eq_lem_15298 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : Fin (k * (2 * F.aux_sym_7579))) :
    ((F.aux_sym_1595 a c n).map (F.matrixDef_137 a c n) : A.M.Sub Unit) =
        (F.E.aux_sym_347 (aux_sym_154 (F.aux_sym_283 a (F.aux_decl_47 c n)))).step ((F.E.aux_sym_5734 : ℝ) - (((k * (2 * F.aux_sym_7579)) - n - 1 : ℕ) : ℝ)) ∧
      aux_sym_3844.aux_sym_6360 ((F.aux_sym_1595 a c n).map (F.matrixDef_137 a c n) : A.M.Sub Unit) = F.E.aux_sym_7793 ((k * (2 * F.aux_sym_7579)) - n) := by
  have hp := aux_lem_19015 F ha hu (F.aux_decl_47 c n)
  have hidx : F.E.aux_sym_204 ((F.E.aux_sym_5734 : ℝ) - (((k * (2 * F.aux_sym_7579)) - n - 1 : ℕ) : ℝ)) = k * (2 * F.aux_sym_7579) - n := by
    have hn := n.2
    unfold aux_sym_10033.AuxStruct29.aux_sym_204
    rw [show ((F.E.aux_sym_5734 : ℝ) - (((k * (2 * F.aux_sym_7579)) - n - 1 : ℕ) : ℝ)) =
        (((F.E.aux_sym_5734 : ℤ) - ((k * (2 * F.aux_sym_7579) - n - 1 : ℕ) : ℤ) : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  refine ⟨?_, ?_⟩
  · rw [aux_lem_26328 F ha hu c n, F.E.aux_eq_lem_9223 hp, hidx]
  · rw [aux_lem_26328 F ha hu c n, F.E.aux_eq_lem_6395 hp]

theorem log_of_matrix_lem_2 (d : AuxNs273 A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    {aux_sym_8813 : Matrix (Fin (2 * F.aux_sym_7579) × Fin k) (Fin (k * (2 * F.aux_sym_7579))) ℚ}
    (hQP : aux_sym_8813 * (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) = 1) (hPQ : (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) * aux_sym_8813 = 1)
    (n : Fin (k * (2 * F.aux_sym_7579))) :
    tor d (F.aux_sym_1595 a c n) (F.matrixDef_137 a c n) =
      tor d (F.aux_sym_1595 a c n) (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) - tor d (F.aux_sym_1595 a c ((n : ℕ) + 1)) (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) +
        (F.E.aux_sym_7793 ((k * (2 * F.aux_sym_7579)) - n) * Real.log (F.finsetProdDef_33 a c n) +
          A.aux_sym_358 (aux_sym_8762 (F.aux_sym_283 a (F.aux_decl_47 c n)) ((k * (2 * F.aux_sym_7579)) - n)) (F.E.aux_decl_973 ((k * (2 * F.aux_sym_7579)) - n))) := by
  have hn := n.2
  obtain ⟨lam, aux_sym_6910, h_step_41741, aux_sym_10077, -⟩ := finset_prod_ne_zero_of_matrix_lem F ha hu c n hPQ
  have hp : F.E.aux_sym_10349 (F.auxDef_14031 a (F.aux_decl_47 c n)) := aux_lem_19015 F ha hu (F.aux_decl_47 c n)
  have hW : A.AuxNs457 (F.aux_sym_1595 a c n) := aux_lem_2807 (PolyMatrixNs6.aux_lem_7880 F) (of_matrix_lem_107 _ aux_sym_9692)
  have hG : A.AuxNs457 (F.E.aux_decl_973 (k * (2 * F.aux_sym_7579) - n)) := aux_lem_26930 F.E.toAuxStruct29 F.E.fin _
  have t1 := aux_lem_31800 d hW (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) (F.matrixDef_137 a c n * aux_sym_8813)
  rw [show F.matrixDef_137 a c n * aux_sym_8813 * (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) = F.matrixDef_137 a c n by
      rw [Matrix.mul_assoc, hQP, Matrix.mul_one], ← aux_eq_lem_2121 F a c n,
    finset_prod_eq_of_matrix_lem_2 F ha hu c n hQP hPQ] at t1
  have t2 := aux_lem_31800 d hG (polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m) (k * (2 * F.aux_sym_7579) - n)
    (k * (2 * F.aux_sym_7579))) (F.matrixDef_137 a c n * aux_sym_8813)
  have aux_sym_7014 := PolyMatrixNs6.finset_prod_eq_zero_lem F d (a := a) c n (k * (2 * F.aux_sym_7579) - n) (k * (2 * F.aux_sym_7579)) (by omega) hG
  have aux_sym_619 := PolyMatrixNs6.finset_prod_eq_zero_lem F d (a := a) c n (k * (2 * F.aux_sym_7579) - n) (k * (2 * F.aux_sym_7579)) (by omega)
    (aux_lem_2807 hG (of_matrix_lem_107 (F.matrixDef_137 a c n * aux_sym_8813 * polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m)
      (k * (2 * F.aux_sym_7579) - n) (k * (2 * F.aux_sym_7579))) aux_sym_9692))
  have e1 : tor d (F.E.aux_decl_973 (k * (2 * F.aux_sym_7579) - n)) (F.matrixDef_137 a c n * aux_sym_8813 *
      polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m) (k * (2 * F.aux_sym_7579) - n) (k * (2 * F.aux_sym_7579))) =
        tor d (F.E.aux_decl_973 (k * (2 * F.aux_sym_7579) - n)) (aux_sym_8762 (F.auxDef_14031 a (F.aux_decl_47 c n)) (k * (2 * F.aux_sym_7579) - n)) +
          F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) * Real.log |(lam : ℝ)| := by
    rw [aux_sym_10077, PolyMatrixNs6.aux_eq_lem_1892 d hG _ h_step_41741, F.E.aux_eq_lem_6395 hp]
  have e2 : tor d (F.E.aux_decl_973 (k * (2 * F.aux_sym_7579) - n)) (aux_sym_8762 (F.auxDef_14031 a (F.aux_decl_47 c n)) (k * (2 * F.aux_sym_7579) - n)) =
      A.aux_sym_358 (aux_sym_8762 (F.aux_sym_283 a (F.aux_decl_47 c n)) (k * (2 * F.aux_sym_7579) - n)) (F.E.aux_decl_973 (k * (2 * F.aux_sym_7579) - n)) := by
    have h := eq_of_matrix_lem_799 d hG (aux_sym_8762 (F.aux_sym_283 a (F.aux_decl_47 c n)) (k * (2 * F.aux_sym_7579) - n))
    rwa [AuxNs4796.aux_eq_lem_2212] at h
  have aux_sym_7858 : |(lam : ℝ)| = F.finsetProdDef_33 a c n := by
    rw [← Rat.cast_abs, aux_sym_6910, AuxNs5834.finsetProdDef_33]
    push_cast
    ring
  rw [aux_sym_7858] at e1
  linarith

theorem log_sum_eq_lem_19 (d : AuxNs273 A) {a : ℕ} (ha : 1 ≤ a) :
    tor d F.S (F.aux_sym_235 a) = -(Real.log a * ∑ v, ∑ j : Fin (2 * F.aux_sym_7579),
      ((2 * F.aux_sym_7579 - j : ℕ) : ℝ) * aux_sym_3844.aux_sym_6360 ((F.E.z v).step ((F.aux_sym_7579 : ℝ) - j))) := by
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have aux_sym_5181 : F.S ⊓ AuxStruct26.Sub.aux_sym_254 (F.aux_sym_235 a) ⊥ = ⊥ := by
    refine le_antisymm (le_trans inf_le_right ?_) bot_le
    calc AuxStruct26.Sub.aux_sym_254 (F.aux_sym_235 a) ⊥ ≤ AuxStruct26.Sub.aux_sym_254 (F.aux_sym_235 a) (AuxStruct26.Sub.aux_sym_254 (PolyMatrixNs6.matrixDef_220 F a) ⊥) :=
          AuxStruct26.Sub.aux_lem_427 _ bot_le
      _ = ⊥ := by rw [AuxStruct26.Sub.aux_eq_lem_255, PolyMatrixNs6.aux_eq_lem_1565 F ha, AuxStruct26.Sub.aux_lem_27450]
  have h_step_26231 : F.aux_sym_235 a = blockDiagonal fun _ : Fin k =>
      diagonal fun j : Fin (2 * F.aux_sym_7579) => (a : ℚ) ^ (-((2 * F.aux_sym_7579 - j : ℕ) : ℤ)) := by
    ext ⟨j, v⟩ ⟨j', v'⟩
    simp only [AuxNs5834.aux_sym_235, diagonal_apply, blockDiagonal_apply, Prod.mk.injEq]
    by_cases aux_sym_6589 : v = v' <;> by_cases hj : j = j' <;> simp [aux_sym_6589, hj]
  have aux_sym_6589 : ∀ v, d.matrixLogDef_4 (aux_sym_640 (F.E.z v) F.aux_sym_7579)
      (diagonal fun j : Fin (2 * F.aux_sym_7579) => (a : ℚ) ^ (-((2 * F.aux_sym_7579 - j : ℕ) : ℤ))) =
      -(Real.log a * ∑ j : Fin (2 * F.aux_sym_7579),
        ((2 * F.aux_sym_7579 - j : ℕ) : ℝ) * aux_sym_3844.aux_sym_6360 ((F.E.z v).step ((F.aux_sym_7579 : ℝ) - j))) := by
    intro v
    unfold aux_sym_640
    rw [MatrixLogNs.matrix_log_eq_lem d (fun i => (F.E.fin v).2 _) _ (fun j => zpow_ne_zero _ ha0),
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h_step_39571 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    push_cast
    rw [abs_of_pos (zpow_pos h_step_39571 _), Real.log_zpow]
    push_cast
    ring
  have hvol : d.matrixLogDef_4 F.S (F.aux_sym_235 a) = -(Real.log a * ∑ v, ∑ j : Fin (2 * F.aux_sym_7579),
      ((2 * F.aux_sym_7579 - j : ℕ) : ℝ) * aux_sym_3844.aux_sym_6360 ((F.E.z v).step ((F.aux_sym_7579 : ℝ) - j))) := by
    rw [h_step_26231]
    unfold AuxNs5834.S
    rw [AuxNs2728.matrix_sum_eq_lem_9 d (fun v => by unfold aux_sym_640; exact aux_lem_25029 fun i => (F.E.fin v).2 _),
      Finset.sum_congr rfl fun v _ => aux_sym_6589 v, Finset.sum_neg_distrib, Finset.mul_sum]
  unfold tor
  rw [aux_sym_5181, PolyMatrixNs6.aux_eq_lem_13853 F ha, d.aux_lem_32774, hvol]
  ring

theorem log_sum_lem_6 (d : AuxNs273 A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) :
    ∑ n : Fin (k * (2 * F.aux_sym_7579)), tor d (F.aux_sym_1595 a c n) (F.matrixDef_137 a c n) =
      A.aux_sym_358 F.AuxNs51 F.S - Real.log a * ∑ v, ∑ j : Fin (2 * F.aux_sym_7579),
          ((2 * F.aux_sym_7579 - j : ℕ) : ℝ) * aux_sym_3844.aux_sym_6360 ((F.E.z v).step ((F.aux_sym_7579 : ℝ) - j)) +
        ∑ n : Fin (k * (2 * F.aux_sym_7579)), (F.E.aux_sym_7793 ((k * (2 * F.aux_sym_7579)) - n) * Real.log (F.finsetProdDef_33 a c n) +
          A.aux_sym_358 (aux_sym_8762 (F.aux_sym_283 a (F.aux_decl_47 c n)) ((k * (2 * F.aux_sym_7579)) - n)) (F.E.aux_decl_973 ((k * (2 * F.aux_sym_7579)) - n))) := by
  obtain ⟨aux_sym_8813, hQP, hPQ⟩ := PolyMatrixNs6.matrix_eq_lem_134 F ha
  have h_step_24194 := PolyMatrixNs6.aux_lem_7880 F
  have h_step_24092 : ∑ n : Fin (k * (2 * F.aux_sym_7579)), (tor d (F.aux_sym_1595 a c n) (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) -
      tor d (F.aux_sym_1595 a c ((n : ℕ) + 1)) (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a)) =
      tor d (F.aux_sym_1595 a c 0) (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) -
        tor d (F.aux_sym_1595 a c (k * (2 * F.aux_sym_7579))) (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) :=
    (Fin.sum_univ_eq_sum_range (fun j => tor d (F.aux_sym_1595 a c j) (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) -
      tor d (F.aux_sym_1595 a c (j + 1)) (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a)) _).trans (Finset.sum_range_sub' _ _)
  have hS0 : F.aux_sym_1595 a c 0 = F.S := by
    unfold AuxNs5834.aux_sym_1595
    rw [show F.matrixDef_142 a c 0 = 0 by ext m aux_sym_10603; simp [AuxNs5834.matrixDef_142], AuxStruct26.Sub.matrix_eq_lem,
      inf_top_eq]
  have h_step_34918 : F.aux_sym_1595 a c (k * (2 * F.aux_sym_7579)) = ⊥ := by
    refine le_antisymm ?_ bot_le
    haveI : IsEmpty (Fin (k * (2 * F.aux_sym_7579) - k * (2 * F.aux_sym_7579))) := by rw [Nat.sub_self]; infer_instance
    calc F.aux_sym_1595 a c (k * (2 * F.aux_sym_7579)) ≤ AuxStruct26.Sub.aux_sym_254 (F.matrixDef_142 a c (k * (2 * F.aux_sym_7579))) ⊥ := inf_le_right
      _ ≤ AuxStruct26.Sub.map (aux_sym_8813 * polyMatrixCoeffDef_3 (∏ m ∈ Finset.range (k * (2 * F.aux_sym_7579)), F.aux_sym_9993 a c m)
            (k * (2 * F.aux_sym_7579) - k * (2 * F.aux_sym_7579)) (k * (2 * F.aux_sym_7579))) ⊤ :=
          finset_prod_le_of_matrix_lem F ha hu c le_rfl hQP
      _ = ⊥ := by
          rw [AuxStruct26.Sub.aux_eq_lem_13290 (⊤ : A.M.Sub (Fin (k * (2 * F.aux_sym_7579) - k * (2 * F.aux_sym_7579)))) ⊥,
            AuxStruct26.Sub.eq_of_matrix_lem_14]
  have aux_sym_4786 : tor d F.S (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) = A.aux_sym_358 F.AuxNs51 F.S + tor d F.S (F.aux_sym_235 a) := by
    have t0 := aux_lem_31800 d h_step_24194 (F.aux_sym_235 a) (aux_sym_9362 ℚ F.AuxNs51)
    have aux_sym_5181 : F.S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) ⊥ = ⊥ := by
      refine le_antisymm (le_trans inf_le_right ?_) bot_le
      calc AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) ⊥ ≤
            AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a) (AuxStruct26.Sub.aux_sym_254 aux_sym_8813 ⊥) := AuxStruct26.Sub.aux_lem_427 _ bot_le
        _ = ⊥ := by rw [AuxStruct26.Sub.aux_eq_lem_255, hQP, AuxStruct26.Sub.aux_lem_27450]
    rw [aux_sym_5181, PolyMatrixNs6.aux_lem_20259, PolyMatrixNs6.aux_eq_lem_13853 F ha, eq_of_matrix_lem_799 d h_step_24194] at t0
    linarith
  rw [Finset.sum_congr rfl fun n _ => log_of_matrix_lem_2 F d ha hu c hQP hPQ n, Finset.sum_add_distrib,
    h_step_24092, hS0, h_step_34918, PolyMatrixNs6.aux_lem_20259, aux_sym_4786, log_sum_eq_lem_19 F d ha]
  ring

end AuxNs5834

end aux_sym_10207.aux_sym_4778

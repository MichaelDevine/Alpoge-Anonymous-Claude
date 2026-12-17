import Proofs.Metric.CoprimeDistLog2
import Proofs.Polynomial.PolyMatrixSubmoduleEq
import Proofs.Matrix.MatrixDetFinsetEq2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs4466
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 aux_sym_10020 aux_sym_4249.AuxStruct26.Sub aux_sym_4249.aux_sym_223

theorem aux_le_lem_10630 {A : aux_sym_279} {k : ℕ} (E : AuxNs3693 A k) (s : ℤ) (j : ℕ) (hk : 2 ≤ k)
    (hs : E.aux_sym_10349 ((s : ℚ), 1)) :
    E.aux_decl_973 (j + 1) ≤ aux_sym_4418 (aux_sym_10033.matrixDef_277 !![1, -s; 0, 1] (j + 1))
      (aux_sym_10033.aux_sym_3244 fun i : Fin (j + 1) => (E.aux_sym_347 ((s : ℚ),
        1)).step ((E.aux_sym_5734 : ℝ) - j - (i : ℕ) * k)) := by
  set g : Matrix (Fin 2) (Fin 2) ℚ := aux_sym_9362 ℚ !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, aux_sym_9362, Matrix.det_fin_two]
  have pt : aux_sym_1536 g = ((s : ℚ), 1) := by simp [hg, aux_sym_9362, aux_sym_1536]
  have idx : E.aux_sym_204 ((E.aux_sym_5734 : ℝ) - j) = j + 1 := by
    rw [AuxStruct29.aux_sym_204, show ((E.aux_sym_5734 : ℝ) - j : ℝ) = ((E.aux_sym_5734 - j : ℤ) : ℝ) by push_cast; rfl,
      Int.ceil_intCast]
    omega
  have aux_sym_3864 := AuxNs231.le_of_matrix_det_lem_42 E.toAuxStruct29 hk det (pt ▸ hs) ((E.aux_sym_5734 : ℝ) - j) (j + 1)
  rw [pt, E.aux_eq_lem_13012 hs,
    show E.aux_sym_228.step ((E.aux_sym_5734 : ℝ) - j) = E.aux_sym_7152 (j + 1) from congrArg E.aux_sym_7152 idx] at aux_sym_3864
  have one : trunc ℚ (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.aux_decl_973 (j + 1)).aux_sym_254 (matrixDef_277 g (j + 1)) ≤ (E.aux_sym_7152 (j + 1)).aux_sym_3864 g (j + 1) :=
    le_iSup_of_le (j + 1)
      (by rw [one, AuxStruct26.Sub.aux_lem_78]; exact aux_lem_427 _ (E.aux_le_lem_2179 le_rfl))
  have unit := (det_ne_zero_of_matrix_lem_22 det (j + 1)).isUnit
  rw [aux_sym_4418, AuxNs4796.eq_of_matrix_lem_456, ← hg]
  have back : E.aux_decl_973 (j + 1) =
      ((E.aux_decl_973 (j + 1)).aux_sym_254 (matrixDef_277 g (j + 1))).map (matrixDef_277 g (j + 1)) := by
    rw [eq_of_matrix_lem_882 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit),
      aux_eq_lem_255, Matrix.mul_nonsing_inv _ unit, aux_lem_27450]
  refine back.le.trans (aux_lem_91 _ ((low.trans aux_sym_3864).trans (aux_le_lem_1151 fun i => aux_sym_6440.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem aux_le_lem_4517 {A : aux_sym_279} {k : ℕ} (E : AuxNs3693 A k) (ℓ : Nat.Primes) (s u : ℤ)
    (j G : ℕ) (hk : 2 ≤ k) (hs : s ≠ 0) (hu : u ∣ s) (h₀ : E.aux_sym_10349 (0, 1))
      (hs' : E.aux_sym_10349 ((s : ℚ), 1)) :
    (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ ((E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - j)))
        ((A.pl ℓ).T.aux_sym_3054 ((G : ℝ) * padicValInt ℓ u)
          (A.aux_sym_2528 ℓ ((E.aux_sym_347 ((s : ℚ), 1)).step ((E.aux_sym_5734 : ℝ) - j - G * k)))) ≤
      A.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 (j + 1)) (E.aux_decl_973 (j + 1)) := by
  have := Fact.mk ℓ.2
  set T := (A.pl ℓ).T
  set V : Fin (j + 1) → A.M.Sub Unit :=
    fun i => (E.aux_sym_347 ((s : ℚ), 1)).step ((E.aux_sym_5734 : ℝ) - j - (i : ℕ) * k)
  set Z := T.aux_sym_3054 ((G : ℝ) * padicValInt ℓ u)
    (A.aux_sym_2528 ℓ ((E.aux_sym_347 ((s : ℚ), 1)).step ((E.aux_sym_5734 : ℝ) - j - G * k)))
  have e0 : aux_sym_4418 (AuxNs4651.ev 0 (j + 1)) (E.aux_decl_973 (j + 1)) = (E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - j) := by
    have q : aux_sym_154 ((0 : ℤ), (1 : ℤ)) = ((0 : ℚ), 1) := by simp [aux_sym_154]
    have := AuxNs4796.aux_eq_lem_13550 E (p := ((0 : ℤ), (1 : ℤ))) (q ▸ h₀) j
    rw [q] at this
    simpa using this
  have h_step_14172 : (padicValInt ℓ u : ℝ) ≤ padicValInt ℓ s := by
    have h := (padicValInt_dvd_iff (p := ℓ) (padicValInt ℓ u) s).1 ((padicValInt_dvd u).trans hu)
    exact_mod_cast h.resolve_left hs
  have term : ∀ i : Fin (j + 1), T.aux_sym_9569 ((i : ℕ) * padicValInt ℓ s) (A.aux_sym_2528 ℓ (V i)) ≤ Z := by
    intro i
    have hC := (A.fld_288 ℓ (V i)).1
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · refine le_trans ?_ le_sup_left
      have h1 : T.aux_sym_9569 ((i : ℕ) * padicValInt ℓ s) (A.aux_sym_2528 ℓ (V i)) ≤ A.aux_sym_2528 ℓ (V i) := by
        have := aux_sym_9837 (T := T) (mul_nonneg (Nat.cast_nonneg (i : ℕ))
          (Nat.cast_nonneg (padicValInt ℓ s))) hC.1
        rwa [aux_eq_lem_845 hC.1] at this
      refine h1.trans ((A.aux_sym_2528 ℓ).mono (aux_sym_6440.anti _ ?_))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · refine le_trans ?_ le_sup_right
      refine ((aux_sym_4375 _ hC.1 aux_mem_lem_2553).2 hC.2.1).trans (aux_sym_9837 ?_ aux_mem_lem_2553)
      have : (G : ℝ) ≤ (i : ℕ) := by exact_mod_cast hi
      have h0 : (0 : ℝ) ≤ padicValInt ℓ u := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      nlinarith
  have key : (A.aux_sym_2528 ℓ (E.aux_decl_973 (j + 1))).map (AuxNs4651.ev 0 (j + 1)) ≤ Z := by
    have split := AuxNs4796.matrix_eq_of_det_lem_5 (g := !![1, -s; 0, 1])
      (by simp [Matrix.det_fin_two]) (j + 1)
    refine (aux_lem_91 _ ((A.aux_sym_2528 ℓ).mono (aux_le_lem_10630 E s j hk hs'))).trans ?_
    rw [eq_of_matrix_lem_125 ℓ split, AuxStruct26.Sub.aux_eq_lem_195, AuxNs4651.ev, of_matrix_lem_360]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero, mul_one, zero_add]
    rw [← AuxNs4651.ev, finset_lem_87]
    refine AuxNs4651.finset_le_of_matrix_lem _ _ fun i => ?_
    rw [AuxNs4651.aux_eq_lem_10329, A.aux_sym_3447 ℓ _ (A.fld_288 ℓ _).1.1 _ (pow_ne_zero _ (neg_ne_zero.2 hs)),
      AuxNs4651.aux_eq_lem_13016 ℓ, show padicValInt ℓ (-s) = padicValInt ℓ s by simp [padicValInt]]
    exact term i
  calc T.rel (A.aux_sym_2528 ℓ ((E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - j))) Z
      ≤ T.rel (A.aux_sym_2528 ℓ (aux_sym_4418 (AuxNs4651.ev 0 (j + 1)) (E.aux_decl_973 (j + 1))))
          ((A.aux_sym_2528 ℓ (E.aux_decl_973 (j + 1))).map (AuxNs4651.ev 0 (j + 1))) +
        T.rel ((A.aux_sym_2528 ℓ (E.aux_decl_973 (j + 1))).map (AuxNs4651.ev 0 (j + 1))) Z := by
        rw [e0]
        exact AuxStruct318.aux_le_lem_7259 _ _ _ _
    _ = A.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 (j + 1)) (E.aux_decl_973 (j + 1)) := by
        rw [T.aux_sym_7315 key, add_zero]
        rfl

end aux_sym_4781.AuxNs4466

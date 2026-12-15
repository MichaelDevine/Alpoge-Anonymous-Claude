module

public import Proofs.WittSubspace.CoreArithmeticNs1810Matrix852

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial

namespace MatrixLinearNs2170

section h_step_hyp_25920

variable {A : Type} [CommRing A]

theorem poly_eq_lem_104 (a c i j e : ℕ) (h : c + j ≤ i) :
    matrixCoeffDef_6 (Polynomial.X ^ a : A[X]) i e * matrixCoeffDef_6 (Polynomial.X ^ c) j i = matrixCoeffDef_6 (Polynomial.X ^ (a + c)) j e := by
  ext r n
  erw [Matrix.mul_apply]
  simp only [matrixCoeffDef_6, ← pow_add, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single ⟨c + n, by have := n.isLt; omega⟩]
  · simp [add_assoc]
  · intro m _ hm
    have hm' : (m : ℕ) ≠ c + n := fun h' => hm (Fin.ext h')
    simp [hm']
  · simp

theorem poly_eq_zero_lem_10 (b c i j : ℕ) (h : b ≤ c) :
    trunc A b i * matrixCoeffDef_6 (Polynomial.X ^ c : A[X]) j i = 0 := by
  ext r n
  erw [Matrix.mul_apply]
  simp only [trunc, matrixCoeffDef_6, ← pow_add, Polynomial.coeff_X_pow, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hr := r.isLt
  by_cases h1 : (r : ℕ) = m
  · have h2 : ¬ ((m : ℕ) = c + n) := by omega
    simp [h2]
  · simp [h1]

theorem matrix_linear_eq_lem_242 (a i e : ℕ) (h : a + i ≤ e) :
    IsCoreArithmeticExistsPred526 A (fun m : Fin i => (⟨a + m, by have := m.isLt; omega⟩ : Fin e)) * matrixCoeffDef_6 (Polynomial.X ^ a : A[X]) i e = 1 := by
  ext m n
  erw [Matrix.mul_apply]
  simp only [IsCoreArithmeticExistsPred526, matrixCoeffDef_6, ← pow_add, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single ⟨a + m, by have := m.isLt; omega⟩]
  · simp [Matrix.one_apply, Fin.ext_iff]
  · intro r _ hr
    simp [hr]
  · simp

theorem poly_matrix_coeff_le_lem (e : ℕ) : matrixCoeffDef_6 (Polynomial.X ^ 0 : A[X]) e e = 1 := by
  ext r n
  simp [matrixCoeffDef_6, Polynomial.coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

end h_step_hyp_25920

section WittSubspaceLawsNs8

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem poly_eq_lem_212 (a i e : ℕ) (h : a + i ≤ e) :
    ((⊥ : M.Sub (Fin e)).tensorLiouvilleDef_10 (matrixCoeffDef_6 (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin i)) = ⊥ := by
  refine le_antisymm ?_ bot_le
  calc ((⊥ : M.Sub (Fin e)).tensorLiouvilleDef_10 (matrixCoeffDef_6 (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin i))
      ≤ (((⊥ : M.Sub (Fin i)).tensorLiouvilleDef_10
          (IsCoreArithmeticExistsPred526 K (fun m : Fin i => (⟨a + m, by have := m.isLt; omega⟩ : Fin e)))).tensorLiouvilleDef_10
          (matrixCoeffDef_6 (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin i)) := CoreArithmeticNs170.Sub.matrix_le_lem_8 _ bot_le
    _ = ⊥ := by rw [CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, matrix_linear_eq_lem_242 a i e h, CoreArithmeticNs170.Sub.matrix_eq_lem_2506]

theorem poly_eq_lem_160 (a i e : ℕ) (h : a + i ≤ e) (S : M.Sub (Fin i)) :
    ConvexMeasureNs826.matrixLinearDef_900 (S.map (matrixCoeffDef_6 (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin e)) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  have hl := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixCoeffDef_6 (Polynomial.X ^ a : K[X]) i e) S
  rw [poly_eq_lem_212 a i e h, inf_bot_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero] at hl
  exact hl.symm

theorem matrix_linear_eq_of_matrix_lem_822 {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι K}
    (ht : ((⊥ : M.Sub κ).tensorLiouvilleDef_10 t : M.Sub ι) = ⊥) (T : M.Sub κ) (K₀ : M.Sub ι) :
    ((T ⊔ K₀.map t).tensorLiouvilleDef_10 t : M.Sub ι) = T.tensorLiouvilleDef_10 t ⊔ K₀ := by
  have hinj : ∀ S : M.Sub ι, ((S.map t).tensorLiouvilleDef_10 t : M.Sub ι) = S := fun S => by
    rw [CoreArithmeticNs170.Sub.ideal_eq_of_mvpoly_poly_lem, ht, sup_bot_eq]
  calc ((T ⊔ K₀.map t).tensorLiouvilleDef_10 t : M.Sub ι)
      = ((((T ⊔ K₀.map t).tensorLiouvilleDef_10 t : M.Sub ι).map t).tensorLiouvilleDef_10 t : M.Sub ι) := (hinj _).symm
    _ = (((T.tensorLiouvilleDef_10 t ⊔ K₀ : M.Sub ι)).map t).tensorLiouvilleDef_10 t := by
        rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28, CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28,
          (inf_sup_assoc_of_le T (CoreArithmeticNs170.Sub.matrix_le_lem_6 t (le_top : K₀ ≤ ⊤)))]
    _ = T.tensorLiouvilleDef_10 t ⊔ K₀ := hinj _

theorem poly_eq_lem_222 (b i : ℕ) (hb : b ≤ i) :
    ((⊥ : M.Sub (Fin b)).tensorLiouvilleDef_10 (trunc K b i) : M.Sub (Fin i)) =
      (⊤ : M.Sub (Fin (i - b))).map (matrixCoeffDef_6 (Polynomial.X ^ b : K[X]) (i - b) i) := by
  refine le_antisymm ?_ ?_
  · rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro x hx
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot] at hx
    rw [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6]
    refine ⟨fun m => x ⟨m + b, by have := m.isLt; omega⟩, by simp, ?_⟩
    funext r
    rw [matrix_sum_iff_lem_12]
    simp only [matrixCoeffDef_6, ← pow_add, Polynomial.coeff_X_pow]
    by_cases hr : b ≤ (r : ℕ)
    · rw [Finset.sum_eq_single ⟨r - b, by have := r.isLt; omega⟩]
      · rw [ite_eq_left (by dsimp only; omega), one_smul]
        congr 1
        ext
        dsimp only
        omega
      · intro m _ hm
        rw [ite_eq_right, zero_smul]
        intro h'
        apply hm
        ext
        dsimp only
        omega
      · simp
    · rw [Finset.sum_eq_zero fun m _ => by rw [ite_eq_right (by omega), zero_smul]]
      have h0 := congrFun hx ⟨r, by omega⟩
      rw [matrix_sum_iff_lem_12, Finset.sum_eq_single r] at h0
      · simpa [trunc] using h0.symm
      · intro m _ hm
        rw [trunc, ite_eq_right, zero_smul]
        intro h'
        exact hm (Fin.ext h'.symm)
      · simp
  · rw [CoreArithmeticNs170.Sub.matrix_iff_lem_18, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, poly_eq_zero_lem_10 b b i (i - b) le_rfl,
      CoreArithmeticNs170.Sub.matrix_abs_lt_lem]

theorem poly_eq_of_matrix_det_lem (𝔟 : MatrixLinearNs1896 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {q e : ℕ}
    (h : q ≤ e) : (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g e).tensorLiouvilleDef_10 (matrixCoeffDef_6 (Polynomial.X ^ (e - q) : K[X]) q e) = 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  exact 𝔟.convex_measure_le_lem_2844 hg q n

end WittSubspaceLawsNs8

theorem matrix_linear_le_lem_746 {MatrixLinearNs1918 b i : ℕ} (h_step_hyp_29220 : b ∣ 2 * MatrixLinearNs1918) (hi : i ∈ matrixDef_852 MatrixLinearNs1918 b) :
    b ≤ i ∧ i ≤ 2 * MatrixLinearNs1918 := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hi
  rw [Finset.mem_Icc] at ht
  refine ⟨Nat.le_mul_of_pos_left b (by omega), ?_⟩
  calc t * b ≤ 2 * MatrixLinearNs1918 / b * b := Nat.mul_le_mul_right b ht.2
    _ = 2 * MatrixLinearNs1918 := Nat.div_mul_cancel h_step_hyp_29220

theorem matrix_linear_le_lem_1222 {MatrixLinearNs1918 b i j : ℕ} (hj : j ∈ matrixDef_852 MatrixLinearNs1918 b) (hi : i ∈ matrixDef_852 MatrixLinearNs1918 b) (h : j < i) :
    j + b ≤ i := by
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hj
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hi
  have hst : s < t := Nat.lt_of_mul_lt_mul_right h
  calc s * b + b = (s + 1) * b := by ring
    _ ≤ t * b := Nat.mul_le_mul_right b hst

end MatrixLinearNs2170

namespace WittSubspaceNs1028

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

open MatrixLinearNs2170 in
theorem poly_eq_lem_12 {b : ℕ} (hb : 1 ≤ b) (h_step_hyp_29220 : b ∣ 2 * F.MatrixLinearNs1918) {B : ℕ → MatrixLinearNs1896 A.M} (hB : Antitone B)
    (hfin : ∀ i, (B i).ConvexMeasureNs128) (v : Fin k) {i : ℕ} (hi : i ∈ matrixDef_852 F.MatrixLinearNs1918 b) :
    (((F.AbsAbsVariant b B v).tensorLiouvilleDef_10 (matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ (2 * F.MatrixLinearNs1918 - i)) i (2 * F.MatrixLinearNs1918))).map
        (trunc ℚ b i) : A.M.Sub (Fin b)) = (B i).mvpoly_poly_ideal_eq_zero_lem_10 (F.E.g v) b := by
  have hg : (F.E.g v).det ≠ 0 := F.E.det v
  obtain ⟨matrix_linear_eq_lem_7622, h_le_hyp_14212⟩ := matrix_linear_le_lem_746 h_step_hyp_29220 hi
  apply le_antisymm
  · have key : F.AbsAbsVariant b B v ≤ (B i).mvpoly_poly_ideal_eq_zero_lem_10 (F.E.g v) (2 * F.MatrixLinearNs1918) ⊔
        (((⊥ : A.M.Sub (Fin b)).tensorLiouvilleDef_10 (trunc ℚ b i) : A.M.Sub (Fin i)).map
          (matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ (2 * F.MatrixLinearNs1918 - i)) i (2 * F.MatrixLinearNs1918)) : A.M.Sub (Fin (2 * F.MatrixLinearNs1918))) := by
      unfold WittSubspaceNs1028.AbsAbsVariant polyMatrixMatrixDef
      refine iSup₂_le fun j hj => ?_
      obtain ⟨hbj, h_lt_hyp_1456⟩ := matrix_linear_le_lem_746 h_step_hyp_29220 hj
      rcases le_or_gt i j with hij | hji
      · refine le_sup_of_le_left ?_
        rw [CoreArithmeticNs170.Sub.matrix_iff_lem_18, poly_eq_of_matrix_det_lem (B i) hg h_lt_hyp_1456]
        exact MatrixLinearNs1896.matrix_det_tendsto_ne_zero_lem (hB hij) _ _
      · refine le_sup_of_le_right ?_
        have val_fld_2332 := matrix_linear_le_lem_1222 hj hi hji
        calc _ ≤ ((⊤ : A.M.Sub (Fin j)).map (matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ (2 * F.MatrixLinearNs1918 - j)) j (2 * F.MatrixLinearNs1918)) :
                A.M.Sub (Fin (2 * F.MatrixLinearNs1918))) := CoreArithmeticNs170.Sub.matrix_le_lem_6 _ le_top
          _ = (((⊤ : A.M.Sub (Fin j)).map (matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ (i - j)) j i) : A.M.Sub (Fin i)).map
                (matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ (2 * F.MatrixLinearNs1918 - i)) i (2 * F.MatrixLinearNs1918)) : A.M.Sub (Fin (2 * F.MatrixLinearNs1918))) := by
              rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46]
              erw [poly_eq_lem_104 (2 * F.MatrixLinearNs1918 - i) (i - j) i j (2 * F.MatrixLinearNs1918) (by omega)]
              rw [show 2 * F.MatrixLinearNs1918 - i + (i - j) = 2 * F.MatrixLinearNs1918 - j by omega]
          _ ≤ _ := by
              refine CoreArithmeticNs170.Sub.matrix_le_lem_6 _ ?_
              rw [CoreArithmeticNs170.Sub.matrix_iff_lem_18, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem]
              erw [poly_eq_zero_lem_10 b (i - j) i j (by omega)]
              rw [CoreArithmeticNs170.Sub.matrix_abs_lt_lem]
    have hK := matrix_linear_eq_of_matrix_lem_822 (M := A.M)
      (poly_eq_lem_212 (2 * F.MatrixLinearNs1918 - i) i (2 * F.MatrixLinearNs1918) (by omega))
      ((B i).mvpoly_poly_ideal_eq_zero_lem_10 (F.E.g v) (2 * F.MatrixLinearNs1918)) ((⊥ : A.M.Sub (Fin b)).tensorLiouvilleDef_10 (trunc ℚ b i))
    rw [poly_eq_of_matrix_det_lem (B i) hg h_le_hyp_14212] at hK
    calc _ ≤ ((((B i).mvpoly_poly_ideal_eq_zero_lem_10 (F.E.g v) i ⊔ (⊥ : A.M.Sub (Fin b)).tensorLiouvilleDef_10 (trunc ℚ b i))).map
            (trunc ℚ b i) : A.M.Sub (Fin b)) :=
          CoreArithmeticNs170.Sub.matrix_le_lem_6 _ ((CoreArithmeticNs170.Sub.matrix_le_lem_8 _ key).trans hK.le)
      _ ≤ _ := by
          rw [CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2, (B i).convex_measure_eq_lem_1282 hg matrix_linear_eq_lem_7622]
          exact sup_le le_rfl (((CoreArithmeticNs170.Sub.matrix_iff_lem_18 (B := ⊥)).2 le_rfl).trans bot_le)
  · rw [← (B i).convex_measure_eq_lem_1282 hg matrix_linear_eq_lem_7622]
    refine CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 ?_)
    unfold WittSubspaceNs1028.AbsAbsVariant polyMatrixMatrixDef
    exact le_iSup₂_of_le (f := fun j (_ : j ∈ matrixDef_852 F.MatrixLinearNs1918 b) =>
      (((B j).mvpoly_poly_ideal_eq_zero_lem_10 (F.E.g v) j).map (matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ (2 * F.MatrixLinearNs1918 - j)) j (2 * F.MatrixLinearNs1918)) :
        A.M.Sub (Fin (2 * F.MatrixLinearNs1918)))) i hi le_rfl

open MatrixLinearNs2170 in
theorem sum_mem_lem_890 {b : ℕ} (hb : 1 ≤ b) (h_step_hyp_29220 : b ∣ 2 * F.MatrixLinearNs1918) {B : ℕ → MatrixLinearNs1896 A.M} (hB : Antitone B)
    (hfin : ∀ i, (B i).ConvexMeasureNs128) (v : Fin k) :
    ConvexMeasureNs826.matrixLinearDef_900 (F.AbsAbsVariant b B v) = b * ∑ i ∈ matrixDef_852 F.MatrixLinearNs1918 b, (B i).artinGaloisDef_56 := by
  have hg : (F.E.g v).det ≠ 0 := F.E.det v
  have hm : 2 * F.MatrixLinearNs1918 / b * b = 2 * F.MatrixLinearNs1918 := Nat.div_mul_cancel h_step_hyp_29220
  have step : ∀ s, s ≤ 2 * F.MatrixLinearNs1918 / b →
      ConvexMeasureNs826.matrixLinearDef_900 (F.AbsAbsVariant b B v ⊓ ((⊤ : A.M.Sub (Fin (s * b))).map
        (matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ (2 * F.MatrixLinearNs1918 - s * b)) (s * b) (2 * F.MatrixLinearNs1918)) : A.M.Sub (Fin (2 * F.MatrixLinearNs1918))))
        = b * ∑ t ∈ Finset.Icc 1 s, (B (t * b)).artinGaloisDef_56 := by
    intro s
    induction s with
    | zero =>
      intro _
      have val_prod_le_lem_4 : ∀ j, j = 0 →
          ((⊤ : A.M.Sub (Fin j)).map (matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ (2 * F.MatrixLinearNs1918 - j)) j (2 * F.MatrixLinearNs1918)) :
            A.M.Sub (Fin (2 * F.MatrixLinearNs1918))) = ⊥ := by
        rintro j rfl
        have h0 : (⊤ : A.M.Sub (Fin 0)) = ⊥ := by
          ext x
          simp only [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_212, CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_top, Submodule.mem_bot, true_iff]
          exact Subsingleton.elim _ _
        rw [h0, CoreArithmeticNs170.Sub.matrix_eq_lem_58]
      rw [val_prod_le_lem_4 _ (Nat.zero_mul b), inf_bot_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
      simp
    | succ s ih =>
      intro hs
      have e1 : (s + 1) * b = s * b + b := by ring
      have hi : (s + 1) * b ∈ matrixDef_852 F.MatrixLinearNs1918 b :=
        Finset.mem_image.2 ⟨s + 1, Finset.mem_Icc.2 ⟨by omega, hs⟩, rfl⟩
      obtain ⟨matrix_linear_eq_lem_7622, h_le_hyp_14212⟩ := matrix_linear_le_lem_746 h_step_hyp_29220 hi
      have h_mem_hyp_1386 : ∀ j, j = s * b →
          F.AbsAbsVariant b B v ⊓ ((⊤ : A.M.Sub (Fin j)).map (matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ (2 * F.MatrixLinearNs1918 - j)) j (2 * F.MatrixLinearNs1918)) :
            A.M.Sub (Fin (2 * F.MatrixLinearNs1918))) =
          F.AbsAbsVariant b B v ⊓ ((⊤ : A.M.Sub (Fin (s * b))).map
            (matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ (2 * F.MatrixLinearNs1918 - s * b)) (s * b) (2 * F.MatrixLinearNs1918)) : A.M.Sub (Fin (2 * F.MatrixLinearNs1918))) := by
        rintro j rfl
        rfl
      have hC : F.AbsAbsVariant b B v ⊓ ((⊤ : A.M.Sub (Fin ((s + 1) * b))).map
            (matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ (2 * F.MatrixLinearNs1918 - (s + 1) * b)) ((s + 1) * b) (2 * F.MatrixLinearNs1918)) :
              A.M.Sub (Fin (2 * F.MatrixLinearNs1918))) =
          (((F.AbsAbsVariant b B v).tensorLiouvilleDef_10 (matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ (2 * F.MatrixLinearNs1918 - (s + 1) * b)) ((s + 1) * b) (2 * F.MatrixLinearNs1918)) :
            A.M.Sub (Fin ((s + 1) * b))).map
            (matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ (2 * F.MatrixLinearNs1918 - (s + 1) * b)) ((s + 1) * b) (2 * F.MatrixLinearNs1918))) := by
        rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28, inf_comm]
      have e2 : ((((F.AbsAbsVariant b B v).tensorLiouvilleDef_10
            (matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ (2 * F.MatrixLinearNs1918 - (s + 1) * b)) ((s + 1) * b) (2 * F.MatrixLinearNs1918)) :
              A.M.Sub (Fin ((s + 1) * b))) ⊓ (⊥ : A.M.Sub (Fin b)).tensorLiouvilleDef_10 (trunc ℚ b ((s + 1) * b))).map
            (matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ (2 * F.MatrixLinearNs1918 - (s + 1) * b)) ((s + 1) * b) (2 * F.MatrixLinearNs1918)) :
              A.M.Sub (Fin (2 * F.MatrixLinearNs1918))) =
          F.AbsAbsVariant b B v ⊓ ((⊤ : A.M.Sub (Fin (s * b))).map
            (matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ (2 * F.MatrixLinearNs1918 - s * b)) (s * b) (2 * F.MatrixLinearNs1918)) : A.M.Sub (Fin (2 * F.MatrixLinearNs1918))) := by
        rw [poly_eq_lem_222 b _ matrix_linear_eq_lem_7622, inf_comm, CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14, CoreArithmeticNs170.Sub.matrix_eq_lem_46]
        erw [poly_eq_lem_104 (2 * F.MatrixLinearNs1918 - (s + 1) * b) b ((s + 1) * b) ((s + 1) * b - b) (2 * F.MatrixLinearNs1918) (by omega)]
        rw [show 2 * F.MatrixLinearNs1918 - (s + 1) * b + b = 2 * F.MatrixLinearNs1918 - ((s + 1) * b - b) by omega, inf_comm]
        exact h_mem_hyp_1386 _ (by omega)
      rw [hC, poly_eq_lem_160 _ _ _ (by omega), ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (trunc ℚ b ((s + 1) * b)),
        F.poly_eq_lem_12 hb h_step_hyp_29220 hB hfin v hi, (B _).convex_measure_eq_lem_3672 hg b,
        ← poly_eq_lem_160 (M := A.M) (2 * F.MatrixLinearNs1918 - (s + 1) * b) ((s + 1) * b) (2 * F.MatrixLinearNs1918) (by omega) (_ ⊓ _),
        e2, ih (by omega), Finset.sum_Icc_succ_top (by omega : 1 ≤ s + 1)]
      ring
  have h_step_hyp_31388 : ∀ j, j = 2 * F.MatrixLinearNs1918 →
      F.AbsAbsVariant b B v ⊓ ((⊤ : A.M.Sub (Fin j)).map (matrixCoeffDef_6 ((Polynomial.X : ℚ[X]) ^ (2 * F.MatrixLinearNs1918 - j)) j (2 * F.MatrixLinearNs1918)) :
        A.M.Sub (Fin (2 * F.MatrixLinearNs1918))) = F.AbsAbsVariant b B v := by
    rintro j rfl
    rw [Nat.sub_self]
    erw [poly_matrix_coeff_le_lem]
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem, inf_top_eq]
  rw [← h_step_hyp_31388 _ hm, step _ le_rfl, matrixDef_852,
    Finset.sum_image fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hb h]

end WittSubspaceNs1028

end ArtinDedekindLSeries.CoreArithmeticNs1810

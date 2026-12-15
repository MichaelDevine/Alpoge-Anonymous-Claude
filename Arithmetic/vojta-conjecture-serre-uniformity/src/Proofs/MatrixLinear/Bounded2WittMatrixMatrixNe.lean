import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section PolynomialRingsNs1992

variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R]

private def IsMatrixMatrixNePred (s : Finset σ) (g : Matrix σ σ R) : Prop :=
  ∀ i ∉ s, ∀ j, g i j = (1 : Matrix σ σ R) i j

private def IsMatrixMatrixNeZeroPred (o : σ → ℕ) (g : Matrix σ σ R) : Prop := ∀ i j, g i j ≠ 0 → o i ≤ o j

private lemma witt_subspace_prop_of_matrix_lem_16 {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {a b : σ} (hab : a ≠ b) (matrix_eq_of_mvpoly_poly_lem_14 : o a ≤ o b) (c : R)
    {g : Matrix σ σ R} (h : Q (Matrix.transvection a b c * g)) : Q g := by
  have := hmul _ _ (hT a b (-c) hab matrix_eq_of_mvpoly_poly_lem_14) h
  rwa [← Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, neg_add_cancel,
    Matrix.transvection_zero, Matrix.one_mul] at this

private lemma witt_subspace_prop_of_matrix_lem_34 {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {a b : σ} (hab : a ≠ b) (matrix_eq_of_mvpoly_poly_lem_14 : o a ≤ o b) (c : R)
    {g : Matrix σ σ R} (h : Q (g * Matrix.transvection a b c)) : Q g := by
  have := hmul _ _ h (hT a b (-c) hab matrix_eq_of_mvpoly_poly_lem_14)
  rwa [Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, add_neg_cancel,
    Matrix.transvection_zero, Matrix.mul_one] at this

private lemma matrix_prop_lem_12 {s : Finset σ} {g : Matrix σ σ R} (hg : IsMatrixMatrixNePred s g) {a : σ}
    (ha : a ∈ s) (b : σ) (c : R) : IsMatrixMatrixNePred s (Matrix.transvection a b c * g) := by
  intro i hi j
  rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (by rintro rfl; exact hi ha)]
  exact hg i hi j

private lemma matrix_prop_lem_14 {o : σ → ℕ} {g : Matrix σ σ R} (hg : IsMatrixMatrixNeZeroPred o g)
    {a b : σ} (hab : o a ≤ o b) (c : R) : IsMatrixMatrixNeZeroPred o (Matrix.transvection a b c * g) := by
  intro i j h
  by_cases hi : i = a
  · subst hi
    rw [Matrix.transvection_mul_apply_same] at h
    by_cases h0 : g i j = 0
    · rw [h0, zero_add] at h
      exact hab.trans (hg b j (right_ne_zero_of_mul h))
    · exact hg i j h0
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi] at h
    exact hg i j h

private lemma matrix_prop_lem_76 {o : σ → ℕ} {g : Matrix σ σ R} (hg : IsMatrixMatrixNeZeroPred o g)
    {a b : σ} (hab : o a ≤ o b) (c : R) : IsMatrixMatrixNeZeroPred o (g * Matrix.transvection a b c) := by
  intro i j h
  by_cases hj : j = b
  · subst hj
    rw [Matrix.mul_transvection_apply_same] at h
    by_cases h0 : g i j = 0
    · rw [h0, zero_add] at h
      exact (hg i a (right_ne_zero_of_mul h)).trans hab
    · exact hg i j h0
  · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hj] at h
    exact hg i j h

private lemma matrix_det_eq_lem_48 {a b : σ} (hab : a ≠ b) (c : R) (g : Matrix σ σ R) :
    (Matrix.transvection a b c * g).det = g.det := by
  simp [Matrix.det_mul, hab]

private lemma matrix_det_eq_lem_38 {a b : σ} (hab : a ≠ b) (c : R) (g : Matrix σ σ R) :
    (g * Matrix.transvection a b c).det = g.det := by
  simp [Matrix.det_mul, hab]

variable {K : Type*} [Field K]

private lemma witt_subspace_prop_of_matrix_det_lem_18 {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x) {k : σ}
    {s : Finset σ} (hk : k ∈ s) (artin_galois_exists_of_submodule_matrix_lem : ∀ i ∈ s, o k ≤ o i)
    (H : ∀ g : Matrix σ σ R, IsMatrixMatrixNePred s g → IsUnit g.det → IsMatrixMatrixNeZeroPred o g → IsUnit (g k k) → Q g)
    (g : Matrix σ σ R) (hg : IsMatrixMatrixNePred s g) (hd : IsUnit g.det) (ho : IsMatrixMatrixNeZeroPred o g) : Q g := by
  obtain ⟨i, hi⟩ : ∃ i, φ (g i k) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := RingHom.map_det φ g
    rw [Matrix.det_eq_zero_of_column_eq_zero (A := φ.mapMatrix g) k fun i => by simpa using h i]
      at h1
    exact (hd.map φ).ne_zero h1
  by_cases h_le_hyp_916 : φ (g k k) = 0
  · have hik : i ≠ k := fun h => hi (h ▸ h_le_hyp_916)
    have hmem : i ∈ s := by
      by_contra hn
      exact hi (by rw [hg i hn k, Matrix.one_apply_ne hik, map_zero])
    have matrix_eq_of_mvpoly_poly_lem_14 : o k ≤ o i := artin_galois_exists_of_submodule_matrix_lem i hmem
    apply witt_subspace_prop_of_matrix_lem_16 hT hmul (Ne.symm hik) matrix_eq_of_mvpoly_poly_lem_14 1
    refine H _ (matrix_prop_lem_12 hg hk _ _)
      (by rw [matrix_det_eq_lem_48 (Ne.symm hik)]; exact hd)
      (matrix_prop_lem_14 ho matrix_eq_of_mvpoly_poly_lem_14 _) (hφ _ ?_)
    rw [Matrix.transvection_mul_apply_same, map_add, h_le_hyp_916, one_mul, zero_add]
    exact hi
  · exact H g hg hd ho (hφ _ h_le_hyp_916)

omit [Field K] in
private lemma matrix_det_eq_zero_lem_16 {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {k : σ} {s : Finset σ} (hk : k ∈ s) {u : R}
    (hu : IsUnit u)
    (H : ∀ g : Matrix σ σ R, IsMatrixMatrixNePred s g → IsUnit g.det → IsMatrixMatrixNeZeroPred o g → g k k = u →
      (∀ j, j ≠ k → g k j = 0) → Q g)
    (t : Finset σ) : ∀ g : Matrix σ σ R, IsMatrixMatrixNePred s g → IsUnit g.det → IsMatrixMatrixNeZeroPred o g →
      g k k = u → (∀ j, j ≠ k → j ∉ t → g k j = 0) → Q g := by
  induction t using Finset.induction_on with
  | empty =>
    exact fun g hg hd ho h_le_hyp_916 h0 => H g hg hd ho h_le_hyp_916 fun j hj => h0 j hj (Finset.notMem_empty j)
  | insert j t h_step_hyp_17044 ih =>
    intro g hg hd ho h_le_hyp_916 h0
    by_cases hz : j = k ∨ g k j = 0
    · refine ih g hg hd ho h_le_hyp_916 fun l hl hlt => ?_
      by_cases hlj : l = j
      · subst hlj; exact hz.resolve_left hl
      · exact h0 l hl (by simp [hlj, hlt])
    push Not at hz
    have matrix_eq_of_mvpoly_poly_lem_14 : o k ≤ o j := ho k j hz.2
    apply witt_subspace_prop_of_matrix_lem_34 hT hmul (Ne.symm hz.1) matrix_eq_of_mvpoly_poly_lem_14 (-(Ring.inverse u * g k j))
    have hcol : ∀ i b, b ≠ j →
        (g * Matrix.transvection k j (-(Ring.inverse u * g k j))) i b = g i b :=
      fun i b hb => Matrix.mul_transvection_apply_of_ne _ _ _ _ hb _ _
    refine ih _ ?_ (by rw [matrix_det_eq_lem_38 (Ne.symm hz.1)]; exact hd)
      (matrix_prop_lem_76 ho matrix_eq_of_mvpoly_poly_lem_14 _) (by rw [hcol _ _ (Ne.symm hz.1), h_le_hyp_916]) ?_
    · intro i hi b
      have hik : i ≠ k := fun h => hi (h ▸ hk)
      by_cases hb : b = j
      · subst hb
        rw [Matrix.mul_transvection_apply_same, hg i hi k, Matrix.one_apply_ne hik, mul_zero,
          add_zero]
        exact hg i hi _
      · rw [hcol _ _ hb]; exact hg i hi b
    · intro l hl hlt
      by_cases hlj : l = j
      · subst hlj
        rw [Matrix.mul_transvection_apply_same, h_le_hyp_916, neg_mul, mul_right_comm,
          Ring.inverse_mul_cancel _ hu, one_mul, add_neg_cancel]
      · rw [hcol _ _ hlj]; exact h0 l hl (by simp [hlj, hlt])

omit [Field K] in
private lemma matrix_linear_prop_of_matrix_det_lem_18 {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hD : ∀ d : σ → R, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {k : σ} {s : Finset σ}
    (H : ∀ g : Matrix σ σ R, IsMatrixMatrixNePred (s.erase k) g → IsUnit g.det → IsMatrixMatrixNeZeroPred o g → Q g)
    (g : Matrix σ σ R) (hg : IsMatrixMatrixNePred s g) (hd : IsUnit g.det) (ho : IsMatrixMatrixNeZeroPred o g)
    (hu : IsUnit (g k k)) (hr : ∀ j, j ≠ k → g k j = 0) : Q g := by
  set d : σ → R := Function.update 1 k (g k k) with h_abs_hyp_130
  set e : σ → R := Function.update 1 k (Ring.inverse (g k k)) with h_step_hyp_55846
  have hdU : ∀ i, IsUnit (d i) := fun i => by
    by_cases hi : i = k
    · subst hi; simpa [d] using hu
    · simp [d, hi]
  have heU : ∀ i, IsUnit (e i) := fun i => by
    by_cases hi : i = k
    · subst hi; simpa [e] using hu.ringInverse
    · simp [e, hi]
  have hde : (fun i => d i * e i) = fun _ => 1 := by
    funext i
    by_cases hi : i = k
    · subst hi; simp [d, e, Ring.mul_inverse_cancel _ hu]
    · simp [d, e, hi]
  have hrows : IsMatrixMatrixNePred (s.erase k) (Matrix.diagonal e * g) := by
    intro i hi j
    rw [Matrix.diagonal_mul]
    by_cases hik : i = k
    · subst hik
      by_cases hj : j = i
      · subst hj; simp [e, Ring.inverse_mul_cancel _ hu]
      · simp [hr j hj, Matrix.one_apply_ne (Ne.symm hj)]
    · have his : i ∉ s := fun h => hi (Finset.mem_erase.2 ⟨hik, h⟩)
      simp [e, hik, hg i his j]
  have diff_det_eq_of_matrix_lem_6 : IsUnit (Matrix.diagonal e * g).det := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact (IsUnit.prod_univ_iff.2 heU).mul hd
  have h_step_hyp_58974 : IsMatrixMatrixNeZeroPred o (Matrix.diagonal e * g) := by
    intro i j h
    rw [Matrix.diagonal_mul] at h
    exact ho i j (right_ne_zero_of_mul h)
  have := hmul _ _ (hD d hdU) (H _ hrows diff_det_eq_of_matrix_lem_6 h_step_hyp_58974)
  rwa [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, hde, Matrix.diagonal_one, Matrix.one_mul]
    at this

private theorem matrix_linear_prop_of_matrix_det_lem_70 {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hD : ∀ d : σ → R, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x)
    (g : Matrix σ σ R) (hd : IsUnit g.det) (ho : IsMatrixMatrixNeZeroPred o g) : Q g := by
  suffices ∀ s : Finset σ, ∀ g : Matrix σ σ R, IsMatrixMatrixNePred s g → IsUnit g.det → IsMatrixMatrixNeZeroPred o g →
      Q g from
    this Finset.univ g (fun i hi => absurd (Finset.mem_univ i) hi) hd ho
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro g hg hd ho
    rcases s.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
    · have : g = 1 := Matrix.ext fun i j => hg i (Finset.notMem_empty i) j
      subst this
      simpa using hD 1 fun _ => isUnit_one
    obtain ⟨k, hk, artin_galois_exists_of_submodule_matrix_lem⟩ := s.exists_min_image o coeff_ne_zero_of_val_lem
    refine witt_subspace_prop_of_matrix_det_lem_18 hT hmul φ hφ hk artin_galois_exists_of_submodule_matrix_lem (fun g hg hd ho hu => ?_) g hg hd ho
    refine matrix_det_eq_zero_lem_16 hT hmul hk hu (fun g hg hd ho h_le_hyp_916 hr => ?_) Finset.univ g hg hd ho rfl
      fun _ _ h => absurd (Finset.mem_univ _) h
    exact matrix_linear_prop_of_matrix_det_lem_18 hD hmul (ih _ (Finset.erase_ssubset hk)) g hg hd ho (h_le_hyp_916 ▸ hu) hr

end PolynomialRingsNs1992

section Witt

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
private lemma witt_subspace_prop_of_matrix_det_lem_4 {B σ : Type} [Fintype σ] [DecidableEq σ] {G : Matrix σ σ (WittSubspaceNs46 p)}
    (hG : IsUnit G.det) {M : Matrix σ B (WittSubspaceNs46 p)} (hM : IsFrame M) : IsFrame (G * M) := by
  let φ : WittSubspaceNs46 p →+* AlgClosureLoc6 p := WittVector.constantCoeff
  have hc : ∀ x : WittSubspaceNs46 p, x.coeff 0 = φ x := fun _ => rfl
  have h_step_hyp_258 : IsUnit (G.map φ) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hG.map φ
  have h_lin_indep_hyp_14 : LinearIndependent (AlgClosureLoc6 p) (M.map φ).row := hM
  have hinj : LinearMap.ker (Matrix.vecMulLinear (M.map φ)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_iff.2 h_lin_indep_hyp_14)
  have h := (Matrix.linearIndependent_rows_of_isUnit h_step_hyp_258).map' _ hinj
  unfold IsFrame
  convert h using 1
  funext α l
  simp only [hc, Matrix.mul_apply, map_sum, map_mul]
  rfl

private theorem matrix_linear_prop_of_matrix_det_lem_28 {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n} {ξ : MatrixZmodStruct10 W n} {κ : ℝ}
    (hξ : MatrixSumZmodStruct8 ζ ξ κ) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
    (Z : 𝒜 → towerBound → ZMod (p ^ n)) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (a : σ × Fin n → ℝ≥0) (o : σ → ℕ)
    (h_step_hyp_24042 : ∀ α γ, o α ≤ o γ → ∀ m, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) m ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (γ, j)) m)
    (G : Matrix σ σ (WittSubspaceNs46 p)) (hG : IsUnit G.det) (ho : ∀ α β, G α β ≠ 0 → o α ≤ o β)
    (M : Matrix σ 𝒜 (WittSubspaceNs46 p)) (hM : IsFrame M) : ξ Z (G * M) a = ξ Z M a := by
  let Q : Matrix σ σ (WittSubspaceNs46 p) → Prop := fun G =>
    IsUnit G.det ∧ ∀ M : Matrix σ 𝒜 (WittSubspaceNs46 p), IsFrame M → ξ Z (G * M) a = ξ Z M a
  have hT : ∀ b c (x : WittSubspaceNs46 p), b ≠ c → o b ≤ o c → Q (Matrix.transvection b c x) := by
    intro b c x hbc matrix_eq_of_mvpoly_poly_lem_14
    refine ⟨by rw [Matrix.det_transvection_of_ne _ _ hbc]; exact isUnit_one, fun M hM => ?_⟩
    have hM' : Matrix.transvection b c x * M =
        M.updateRow b (M b + ((p : WittSubspaceNs46 p) ^ 0 * x) • M c) := by
      ext i l
      by_cases hi : i = b
      · subst hi; simp [Matrix.transvection_mul_apply_same]
      · simp [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi, hi]
    rw [hM']
    exact hξ.wittSubspaceDef_454 Z M a b c 0 x hbc IsConvexMeasureExistsPred82 hM fun m => h_step_hyp_24042 b c matrix_eq_of_mvpoly_poly_lem_14 m
  have hD : ∀ d : σ → WittSubspaceNs46 p, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d) := by
    intro d hd
    refine ⟨by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.2 hd, fun M hM => ?_⟩
    have hM' : Matrix.diagonal d * M = Matrix.of fun α l => d α * M α l := by
      ext i l
      simp [Matrix.diagonal_mul]
    rw [hM']
    exact hξ.unit Z M a d IsConvexMeasureExistsPred82 hM hd
  have hmul : ∀ g h, Q g → Q h → Q (g * h) := fun g h hg hh =>
    ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun M hM => by
      rw [Matrix.mul_assoc, hg.2 _ (witt_subspace_prop_of_matrix_det_lem_4 hh.1 hM), hh.2 M hM]⟩
  exact (matrix_linear_prop_of_matrix_det_lem_70 hT hD hmul WittVector.constantCoeff
    (fun x hx => WittVector.isUnit_of_coeff_zero_ne_zero x hx) G hG ho).2 M hM

end Witt

theorem matrix_eq_lem_2766 : IsCoreArithmeticEqPred264 := by
  intro h_mem_hyp_940 A n S P 𝒜 σ _ _ _ _ w E o g hP hw hE ho diff_det_eq_of_matrix_lem_6 hg
  have mvpoly_poly_coeff_eq_lem_106 : (Matrix.of fun α l => P.2 ((g * Matrix.of w) α l)) =
      g.map P.2 * Matrix.of fun α l => P.2 (w α l) := by
    ext α l
    simp [Matrix.mul_apply, map_sum]
  have hG : IsUnit (g.map P.2).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact diff_det_eq_of_matrix_lem_6
  have h_ne_zero_hyp_72 : ∀ α β, g.map P.2 α β ≠ 0 → o α ≤ o β := fun α β h =>
    hg α β fun h0 => h (by simp [h0])
  have h_step_hyp_24042 : ∀ α γ, o α ≤ o γ → ∀ m,
      core_arithmetic_eq_of_matrix_lem_476 (fun j : Fin n => coreArithmeticDef_992 o (α, j)) m ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j : Fin n => coreArithmeticDef_992 o (γ, j)) m := by
    intro α γ hαγ m
    rw [(h_mem_hyp_940 S o ho).2.2.1 α m, (h_mem_hyp_940 S o ho).2.2.1 γ m]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hαγ) h2
    · exact zero_le
    · exact le_rfl
  refine ⟨?_, ?_⟩
  · unfold ConvexMeasureNs2250
    rw [mvpoly_poly_coeff_eq_lem_106]
    exact witt_subspace_prop_of_matrix_det_lem_4 hG hw
  · unfold CoreArithmeticNs106.IsConvexMeasureExistsPred2
    rw [mvpoly_poly_coeff_eq_lem_106]
    exact matrix_linear_prop_of_matrix_det_lem_28 (S.cont P hP).IsAbsExistsPred204 E hE (coreArithmeticDef_992 o) o h_step_hyp_24042 _ hG h_ne_zero_hyp_72 _ hw

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

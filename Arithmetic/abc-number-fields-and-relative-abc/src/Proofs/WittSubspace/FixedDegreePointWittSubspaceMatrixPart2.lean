import Proofs.WittSubspace.FixedDegreeHypFinPlaceMatrixPart2
import Proofs.WittSubspace.FixedDegreeDefsCoreArithmeticDeg

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module
open Arithmetic2.One (lead MatrixStruct32)

section FinrankStruct144
variable {R ι : Type} [CommRing R] {n : ℕ}

private lemma witt_subspace_prop_of_matrix_prod_lem (N : Matrix ι (Fin n) R) (D : Fin n → R) (τ : Fin n → ι)
    (i : Fin (n + 1)) :
    lead (N * Matrix.diagonal D) τ i = lead N τ i * ∏ k : Fin i, D (Fin.castLE i.is_le k) := by
  unfold lead
  rw [show (N * Matrix.diagonal D).submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le) =
      N.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le) *
        Matrix.diagonal fun k => D (Fin.castLE i.is_le k) by
    ext a b; simp [Matrix.mul_diagonal]]
  rw [Matrix.det_mul, Matrix.det_diagonal]

private lemma witt_subspace_eq_of_matrix_lem_124 {s : ℕ} (N : Matrix ι (Fin n) R) (ν : Matrix ι (Fin s) R)
    (hsn : s ≤ n) (j : Fin (s + 1))
    (hN : ∀ l (k : Fin n) (hk : (k : ℕ) < j), N l k = ν l ⟨k, by omega⟩) (τ : Fin n → ι) :
    lead N τ ⟨j, by omega⟩ = lead ν (τ ∘ Fin.castLE hsn) j :=
  congrArg Matrix.det (Matrix.ext fun _ q => hN _ _ q.isLt)

private lemma witt_subspace_lt_lem_2 {s : ℕ} (hsn : s ≤ n) (τ' : Fin s → ι) (τ₀ : Fin n → ι) :
    (fun i : Fin n => if h : (i : ℕ) < s then τ' ⟨i, h⟩ else τ₀ i) ∘ Fin.castLE hsn = τ' := by
  funext k; simp [k.isLt]

private lemma sum_mem_lem_1864 (f : Fin n → ℝ) (j : ℕ) (h : j ≤ n) :
    ∑ i, f i = ∑ k : Fin j, f (Fin.castLE h k) + ∑ i : Fin n with j ≤ i.val, f i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => j ≤ i.val),
    add_comm]
  congr 1
  refine (Finset.sum_bij (fun k _ => Fin.castLE h k) (by simp) (fun a _ b _ hab =>
    Fin.castLE_injective h hab) ?_ (by simp)).symm
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
  exact ⟨⟨i, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma witt_subspace_eq_lem_2198 {L : Type} [Field L] (w : AbsoluteValue L ℝ) (u : ℤˣ) (x : L) :
    w (((u : ℤ) : L) * x) = w x := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

private lemma det_eq_of_matrix_lem_20 {L : Type} [Field L] [Fintype ι] [DecidableEq ι]
    (w : AbsoluteValue L ℝ) (M : Matrix ι (Fin n) L) (τ e : Fin n ≃ ι) :
    w (lead M τ (Fin.last n)) = w (M.submatrix e id).det := by
  have h : M.submatrix τ id = (M.submatrix e id).submatrix (τ.trans e.symm) id := by
    ext a b; simp
  change w (M.submatrix τ id).det = _
  rw [h, Matrix.det_permute, witt_subspace_eq_lem_2198]

private lemma log_le_of_matrix_sum_lem {L : Type} [Field L] (w : AbsoluteValue L ℝ) {M : Matrix ι (Fin n) L}
    {τ : Fin n ≃ ι} {Y : Matrix ι (Fin n) L} {B : Matrix (Fin n) (Fin n) L}
    (hF : PolynomialRingsNs46 M τ Y B) (hl : ∀ i, lead M τ i ≠ 0) (j : ℕ) (hj : j ≤ n) :
    ∑ i : Fin n with j ≤ i.val, Real.log (w (B i i)) =
      Real.log (w (lead M τ (Fin.last n))) - Real.log (w (lead M τ ⟨j, by omega⟩)) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun m => Real.log (w (lead M τ ⟨min m n, by omega⟩)) :=
    ⟨_, rfl⟩
  have key : ∀ i : Fin n, Real.log (w (B i i)) = f (i + 1) - f i := by
    intro i
    have h1 : B i i = lead M τ i.succ / lead M τ i.castSucc := by
      rw [eq_div_iff (hl _)]; exact hF.2.2.1 i
    have e1 : (⟨min (i + 1) n, by omega⟩ : Fin (n + 1)) = i.succ := Fin.ext (by simp)
    have e2 : (⟨min i n, by omega⟩ : Fin (n + 1)) = i.castSucc := Fin.ext (by simp)
    simp only [hf, e1, e2, h1, map_div₀]
    exact Real.log_div (w.pos (hl _)).ne' (w.pos (hl _)).ne'
  have matrix_linear_eq_lem_9940 : f n = Real.log (w (lead M τ (Fin.last n))) := by
    have h3 : (⟨min n n, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (min_self n)
    rw [hf]; dsimp only; rw [h3]
  have matrix_linear_eq_lem_662 : f j = Real.log (w (lead M τ ⟨j, by omega⟩)) := by
    have h4 : (⟨min j n, by omega⟩ : Fin (n + 1)) = ⟨j, by omega⟩ := Fin.ext (min_eq_left hj)
    rw [hf]; dsimp only; rw [h4]
  rw [← matrix_linear_eq_lem_9940, ← matrix_linear_eq_lem_662, Finset.sum_filter]
  calc ∑ i : Fin n, (if j ≤ (i : ℕ) then Real.log (w (B i i)) else 0)
      = ∑ i : Fin n, (f (max ((i : ℕ) + 1) j) - f (max (i : ℕ) j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rw [key, max_eq_left (by omega), max_eq_left h]
        · rw [max_eq_right (by omega), max_eq_right (by omega), sub_self]
    _ = f (max n j) - f (max 0 j) := by
        rw [Fin.sum_univ_eq_sum_range (fun m => f (max (m + 1) j) - f (max m j)) n]
        exact Finset.sum_range_sub (fun m => f (max m j)) n
    _ = f n - f j := by rw [max_eq_left hj, max_eq_right (Nat.zero_le _)]
end FinrankStruct144

section Point
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} {φ : Type} (d : WittSubspaceFactorsNs F s r)

omit [NumberField F] in
private lemma det_eq_lem_174 (κ : WittSubspaceNs8 (Fin s ⊕ Fin r)) (u : F) :
    (finPlaceMatrixDef_2 κ u).det = if κ.kind = 1 then ((κ.e κ.i₀ : F) / u)⁻¹ else 1 := by
  unfold finPlaceMatrixDef_2
  split_ifs
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have h := Matrix.det_updateCol_sum (1 : Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) κ.i₀
      fun l => (κ.e l : F) / u
    simp only [Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Matrix.det_one] at h
    rw [h]
  · exact Matrix.det_one

private lemma det_ne_zero_lem_78 {κ : WittSubspaceNs8 (Fin s ⊕ Fin r)} {W : ℕ} (hκ : κ.IsLinearRecurrenceEqZeroPred W) {u : F}
    (hu : u ≠ 0) : (finPlaceMatrixDef_2 κ u).det ≠ 0 := by
  rw [det_eq_lem_174]
  split_ifs with h1
  · exact inv_ne_zero (div_ne_zero (Int.cast_ne_zero.mpr (hκ.2.2 h1)) hu)
  · exact one_ne_zero

private lemma convex_measure_eventually_lem_100 : 0 < d.tensorLiouvilleDef_6 := Nat.ceil_pos.mpr (Real.exp_pos _)

private lemma det_prod_ne_zero_lem_2 (b : Bool) : d.computableDef_40 b ≠ 0 := by
  unfold WittSubspaceFactorsNs.computableDef_40; split_ifs
  · exact inv_ne_zero (Nat.cast_ne_zero.mpr (convex_measure_eventually_lem_100 d).ne')
  · exact one_ne_zero

private lemma det_prod_eq_lem_6 (ch : WittSubspaceStruct172 s r φ) (κ : WittSubspaceNs8 (Fin s ⊕ Fin r)) (j : ℕ) :
    ((d.matrixDef_386 ch κ j).submatrix finSumFinEquiv.symm id).det =
      (finPlaceMatrixDef_2 κ (d.u κ.real)).det *
        ((d.matrixDef_10 (ch.π j) j).submatrix finSumFinEquiv.symm id).det *
        ∏ k, d.computableDef_40 κ.real ^ d.size j k := by
  unfold WittSubspaceFactorsNs.matrixDef_386
  rw [Matrix.submatrix_mul _ _ _ id id Function.bijective_id,
    Matrix.submatrix_mul _ _ _ finSumFinEquiv.symm _ finSumFinEquiv.symm.bijective,
    Matrix.submatrix_id_id, Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self,
    Matrix.det_diagonal]

private lemma witt_subspace_eq_of_matrix_lem_140 (ch : WittSubspaceStruct172 s r φ) (Φ : Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F)
    (j : ℕ) (hjs : j ≤ s) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) (hk : (k : ℕ) < j) :
    (Φ * d.matrixDef_10 (ch.π j) j) l k = (Φ * d.ν) l ⟨k, by omega⟩ := by
  have matrix_linear_exists_of_surj_lem : (k : ℕ) < s := by omega
  simp [Matrix.mul_apply, WittSubspaceFactorsNs.matrixDef_10, hk, matrix_linear_exists_of_surj_lem]

private lemma det_log_sum_eq_lem (ch : WittSubspaceStruct172 s r φ) (w : AbsoluteValue F ℝ)
    (κ : WittSubspaceNs8 (Fin s ⊕ Fin r)) (j : ℕ) (τ : Fin (s + r) ≃ Fin s ⊕ Fin r)
    (h1 : (finPlaceMatrixDef_2 κ (d.u κ.real)).det ≠ 0)
    (h2 : ((d.matrixDef_10 (ch.π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0) :
    Real.log (w (lead (d.matrixDef_386 ch κ j) τ (Fin.last _))) =
      Real.log (w (finPlaceMatrixDef_2 κ (d.u κ.real)).det) +
        Real.log (w ((d.matrixDef_10 (ch.π j) j).submatrix finSumFinEquiv.symm id).det) +
        ∑ k, (d.size j k : ℝ) * Real.log (w (d.computableDef_40 κ.real)) := by
  have hA := (w.pos h1).ne'
  have hB := (w.pos h2).ne'
  have hC : ∀ k, w (d.computableDef_40 κ.real ^ d.size j k) ≠ 0 :=
    fun k => (w.pos (pow_ne_zero _ (det_prod_ne_zero_lem_2 d _))).ne'
  rw [det_eq_of_matrix_lem_20 w _ τ finSumFinEquiv.symm, det_prod_eq_lem_6, map_mul, map_mul, map_prod,
    Real.log_mul (mul_ne_zero hA hB) (Finset.prod_ne_zero_iff.mpr fun k _ => hC k),
    Real.log_mul hA hB, Real.log_prod fun k _ => hC k]
  simp only [map_pow, Real.log_pow]

private lemma witt_subspace_ne_zero_lem_150 (h_step_hyp_53358 : MatrixStruct32) (h_step_hyp_40528 : ArtinGaloisNs58) {g : ℕ}
    {ch : WittSubspaceStruct172 s r φ} (hC : IsFinPlaceDetNeZeroPred d g ch) (w : AbsoluteValue F ℝ)
    {κ : WittSubspaceNs8 (Fin s ⊕ Fin r)} (hκ : κ.IsLinearRecurrenceEqZeroPred d.W) (hu : d.u κ.real ≠ 0) (j : Fin (s + 1)) :
    (∀ i, lead (d.matrixDef_386 ch κ j) (matrixDef_434 w (d.matrixDef_386 ch κ j)) i ≠ 0) ∧
    (∀ i l, w (Arithmetic2.One.mvpolyPolyMvpolyDef (d.matrixDef_386 ch κ j) (matrixDef_434 w (d.matrixDef_386 ch κ j)) i l) ≤
      w (lead (d.matrixDef_386 ch κ j) (matrixDef_434 w (d.matrixDef_386 ch κ j)) i.succ)) ∧
    PolynomialRingsNs46 (d.matrixDef_386 ch κ j) (matrixDef_434 w (d.matrixDef_386 ch κ j))
      (d.matrixDef_744 ch (ch.cls κ fun j => matrixDef_434 w (d.matrixDef_386 ch κ j)) j).1
      (d.matrixDef_744 ch (ch.cls κ fun j => matrixDef_434 w (d.matrixDef_386 ch κ j)) j).2 := by
  set M := d.matrixDef_386 ch κ j with hM
  have diff_det_eq_of_matrix_lem_6 : lead M finSumFinEquiv.symm (Fin.last _) ≠ 0 := by
    change (M.submatrix finSumFinEquiv.symm id).det ≠ 0
    rw [hM, det_prod_eq_lem_6]
    exact mul_ne_zero (mul_ne_zero (det_ne_zero_lem_78 hκ hu) (hC.2.2.1 j))
      (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (det_prod_ne_zero_lem_2 d _))
  obtain ⟨τ, hτ, h_step_hyp_49116⟩ := h_step_hyp_53358 F _ w _ M _ diff_det_eq_of_matrix_lem_6
  have hspec : (∀ i, lead M (matrixDef_434 w M) i ≠ 0) ∧
      ∀ i l, w (Arithmetic2.One.mvpolyPolyMvpolyDef M (matrixDef_434 w M) i l) ≤ w (lead M (matrixDef_434 w M) i.succ) :=
    Classical.epsilon_spec (p := fun τ : Fin (s + r) ≃ Fin s ⊕ Fin r =>
      (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (Arithmetic2.One.mvpolyPolyMvpolyDef M τ i l) ≤ w (lead M τ i.succ))
      ⟨τ, hτ, fun i l => (h_step_hyp_49116 i).1 l⟩
  refine ⟨hspec.1, hspec.2, ?_⟩
  have h_step_hyp_30152 : ch.order (ch.cls κ fun j => matrixDef_434 w (d.matrixDef_386 ch κ j))
      (Fin.ofNat _ (j : ℕ)) = matrixDef_434 w M := by
    rw [(hC.2.1 κ hκ _).2]
    simp [hM]
  unfold WittSubspaceFactorsNs.matrixDef_744
  rw [(hC.2.1 κ hκ _).1, h_step_hyp_30152, ← hM]
  unfold MatrixCardStruct
  rw [ite_eq_left_of_eq_true _ _ (eq_true hspec.1)]
  obtain ⟨Y, B, h_step_hyp_56102⟩ := h_step_hyp_40528 F _ _ M _ hspec.1
  exact Classical.epsilon_spec (p := fun p : _ × _ => PolynomialRingsNs46 M (matrixDef_434 w M) p.1 p.2)
    ⟨(Y, B), h_step_hyp_56102⟩

private lemma inf_place_log_eq_zero_of_fin_place_lem_4 {x : F} (hx : x ≠ 0) (T : Finset (FinitePlace F))
    (hT : ∀ w ∉ T, w x = 1) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w x) + ∑ w ∈ T, Real.log (w x) = 0 := by
  have h := prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset (s := T) _ fun w hw => by
    by_contra h'; exact hw (hT w h')] at h
  have hI : ∀ w : InfinitePlace F, w x ^ w.mult ≠ 0 := fun w => pow_ne_zero _ (w.1.pos hx).ne'
  have hF : ∀ w : FinitePlace F, w x ≠ 0 := fun w => (w.1.pos hx).ne'
  have := congrArg Real.log h
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => hI w)
    (Finset.prod_ne_zero_iff.mpr fun w _ => hF w), Real.log_prod fun w _ => hI w,
    Real.log_prod fun w _ => hF w, Real.log_one] at this
  simpa [Real.log_pow] using this
end Point

theorem witt_subspace_eq_lem_2682 : IsFinrankLogSumLePred := by
  classical
  intro h_step_hyp_53358 h_step_hyp_40528 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC j
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK, hMin, -, -⟩ := hP
  obtain ⟨hu, h_le_hyp_8596, hκ₁, -⟩ := hK
  have hjn : (j : ℕ) ≤ s + r := by omega
  have hjs : (j : ℕ) ≤ s := by omega
  have hδ := hC.2.2.1 j
  have hI := fun w : InfinitePlace F => witt_subspace_ne_zero_lem_150 d h_step_hyp_53358 h_step_hyp_40528 hC w.1 (h_le_hyp_8596 w).1 (hu _).1 j
  have hF := fun w : FinitePlace F => witt_subspace_ne_zero_lem_150 d h_step_hyp_53358 h_step_hyp_40528 hC w.1 (hκ₁ w).1 (hu _).1 j
  obtain ⟨T, hST, hT⟩ : ∃ T : Finset (FinitePlace F), S ⊆ T ∧ ∀ w ∉ T,
      ∀ τ i, lead (d.matrixDef_10 (ch.π j) j) τ i ≠ 0 → w (lead (d.matrixDef_10 (ch.π j) j) τ i) = 1 := by
    have hX : (⋃ p : (Fin (s + r) → Fin s ⊕ Fin r) × Fin (s + r + 1),
        {w : FinitePlace F | lead (d.matrixDef_10 (ch.π j) j) p.1 p.2 ≠ 0 ∧
          w (lead (d.matrixDef_10 (ch.π j) j) p.1 p.2) ≠ 1}).Finite := by
      refine Set.finite_iUnion fun p => ?_
      by_cases h : lead (d.matrixDef_10 (ch.π j) j) p.1 p.2 = 0
      · simp [h]
      · exact (FinitePlace.hasFiniteMulSupport h).subset fun w hw => hw.2
    refine ⟨S ∪ hX.toFinset, Finset.subset_union_left, fun w hw τ i coeff_ne_zero_of_val_lem => ?_⟩
    by_contra h
    exact hw (Finset.mem_union_right _
      (hX.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨(τ, i), coeff_ne_zero_of_val_lem, h⟩)))
  have val_fld_1900 : ∀ w : FinitePlace F, d.matrixDef_386 ch (d.κ₁ w) j =
      finPlaceMatrixDef_2 (d.κ₁ w) (d.u false) * d.matrixDef_10 (ch.π j) j := by
    intro w; simp [WittSubspaceFactorsNs.matrixDef_386, WittSubspaceFactorsNs.computableDef_40, (hκ₁ w).2.1]
  have val_fld_1746 : ∀ w : FinitePlace F, w ∉ S → d.matrixDef_386 ch (d.κ₁ w) j = d.matrixDef_10 (ch.π j) j := by
    intro w hw
    have h0 : (d.κ₁ w).kind ≠ 1 := by rw [(hκ₁ w).2.2.1 hw]; decide
    rw [val_fld_1900, finPlaceMatrixDef_2]; simp [h0]
  have hMI : ∀ w : InfinitePlace F, d.matrixDef_386 ch (d.inf_place_fld_8 w) j =
      (1 : Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) * d.matrixDef_10 (ch.π j) j * Matrix.diagonal fun k =>
          ((d.tensorLiouvilleDef_6 : F)⁻¹) ^ d.size j k := by
    intro w
    have h2 : (d.inf_place_fld_8 w).kind ≠ 1 := by rw [(h_le_hyp_8596 w).2.2.1]; decide
    simp [WittSubspaceFactorsNs.matrixDef_386, finPlaceMatrixDef_2, h2, WittSubspaceFactorsNs.computableDef_40, (h_le_hyp_8596 w).2.1]
  obtain ⟨artinGaloisDef_906, h_step_hyp_28514⟩ : ∃ f : InfinitePlace F → ℝ, f = fun w => Real.log (w (lead
      (d.matrixDef_386 ch (d.inf_place_fld_8 w) j) (matrixDef_434 w.1 (d.matrixDef_386 ch (d.inf_place_fld_8 w) j))
      ⟨j, by omega⟩)) := ⟨_, rfl⟩
  obtain ⟨artinGaloisDef_232, hnI⟩ : ∃ f : InfinitePlace F → ℝ, f = fun w => Real.log (w (lead
      (d.matrixDef_386 ch (d.inf_place_fld_8 w) j) (matrixDef_434 w.1 (d.matrixDef_386 ch (d.inf_place_fld_8 w) j))
      (Fin.last _))) := ⟨_, rfl⟩
  obtain ⟨lF, h_eq_hyp_8118⟩ : ∃ f : FinitePlace F → ℝ, f = fun w => Real.log (w (lead
      (d.matrixDef_386 ch (d.κ₁ w) j) (matrixDef_434 w.1 (d.matrixDef_386 ch (d.κ₁ w) j))
      ⟨j, by omega⟩)) := ⟨_, rfl⟩
  obtain ⟨h_step_hyp_52440, h_ne_zero_hyp_980⟩ : ∃ f : FinitePlace F → ℝ, f = fun w => Real.log (w (lead
      (d.matrixDef_386 ch (d.κ₁ w) j) (matrixDef_434 w.1 (d.matrixDef_386 ch (d.κ₁ w) j))
      (Fin.last _))) := ⟨_, rfl⟩
  have h_eq_hyp_1620 : d.wittSubspaceDef_534 ch j =
      -(∑ w : InfinitePlace F, (w.mult : ℝ) * (artinGaloisDef_232 w - artinGaloisDef_906 w) + ∑ w ∈ T, (h_step_hyp_52440 w - lF w)) := by
    have h_exists_hyp_126 : ∀ w : InfinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.matrixDef_744 ch (d.finPlaceInfPlaceDef ch w) j).2 i i)) = artinGaloisDef_232 w - artinGaloisDef_906 w := by
      intro w; rw [hnI, h_step_hyp_28514]; exact log_le_of_matrix_sum_lem w.1 (hI w).2.2 (hI w).1 j hjn
    have constantH : ∀ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.matrixDef_744 ch (d.finPlaceDef_4 ch w) j).2 i i)) = h_step_hyp_52440 w - lF w := by
      intro w; rw [h_ne_zero_hyp_980, h_eq_hyp_8118]; exact log_le_of_matrix_sum_lem w.1 (hF w).2.2 (hF w).1 j hjn
    have hsupp : ∀ w ∉ T, h_step_hyp_52440 w - lF w = 0 := by
      intro w hw
      have hl := (hF w).1
      rw [val_fld_1746 w fun h => hw (hST h)] at hl
      rw [h_ne_zero_hyp_980, h_eq_hyp_8118]; dsimp only
      rw [val_fld_1746 w fun h => hw (hST h), hT w hw _ _ (hl _), hT w hw _ _ (hl _), Real.log_one,
        sub_self]
    unfold WittSubspaceFactorsNs.wittSubspaceDef_534
    simp_rw [h_exists_hyp_126, constantH]
    rw [finsum_eq_sum_of_support_subset (s := T) _ fun w hw => ?_]
    by_contra h; exact hw (hsupp w h)
  obtain ⟨δ, h_step_hyp_59250⟩ : ∃ x : F, x = ((d.matrixDef_10 (ch.π j) j).submatrix finSumFinEquiv.symm id).det :=
    ⟨_, rfl⟩
  have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_step_hyp_56662 : ∀ w : InfinitePlace F,
      artinGaloisDef_232 w = Real.log (w δ) - ∑ k, (d.size j k : ℝ) * d.logDef_26 := by
    intro w
    have h2 : (d.inf_place_fld_8 w).kind ≠ 1 := by rw [(h_le_hyp_8596 w).2.2.1]; decide
    have hs : w.1 (d.computableDef_40 true) = (d.tensorLiouvilleDef_6 : ℝ)⁻¹ := by
      simp only [WittSubspaceFactorsNs.computableDef_40, ↓reduceIte, map_inv₀]; exact congrArg _ (w.map_natCast _)
    rw [hnI, h_step_hyp_59250]; dsimp only
    refine (det_log_sum_eq_lem d ch w.1 _ _ _ (det_ne_zero_lem_78 (h_le_hyp_8596 w).1 (hu _).1) hδ).trans ?_
    rw [det_eq_lem_174, (h_le_hyp_8596 w).2.1, hs]
    simp [h2, Real.log_inv, WittSubspaceFactorsNs.logDef_26]
    rfl
  have h_step_hyp_2256 : ∀ w : FinitePlace F, h_step_hyp_52440 w =
      (if (d.κ₁ w).kind = 1 then Real.log (w (d.u false)) else 0) + Real.log (w δ) := by
    intro w
    rw [h_ne_zero_hyp_980, h_step_hyp_59250]; dsimp only
    refine (det_log_sum_eq_lem d ch w.1 _ _ _ (det_ne_zero_lem_78 (hκ₁ w).1 (hu _).1) hδ).trans ?_
    rw [det_eq_lem_174, (hκ₁ w).2.1]
    simp only [WittSubspaceFactorsNs.computableDef_40, Bool.false_eq_true, ite_false, map_one, Real.log_one,
      mul_zero, Finset.sum_const_zero, add_zero]
    congr 1
    split_ifs with h1
    · have he : w.1 ((d.κ₁ w).e (d.κ₁ w).i₀ : F) = 1 := ((hκ₁ w).2.2.2.2.2 h1).2
      show Real.log (w.1 _) = Real.log (w.1 _)
      rw [map_inv₀, map_div₀, he, one_div, inv_inv]
    · simp
  have mvpoly_poly_tot_deg_le_lem_206 := inf_place_log_eq_zero_of_fin_place_lem_4 (h_step_hyp_59250 ▸ hδ) T fun w hw => by
    rw [h_step_hyp_59250]; exact hT w hw finSumFinEquiv.symm (Fin.last _) hδ
  have h_integral_hyp_2 : ∑ w ∈ T, (if (d.κ₁ w).kind = 1 then Real.log (w (d.u false)) else 0) =
      -logSumFinPlaceDef d S := by
    unfold logSumFinPlaceDef
    rw [neg_neg, Finset.sum_filter]
    refine (Finset.sum_subset hST fun w _ hw => ?_).symm
    have h0 : (d.κ₁ w).kind ≠ 1 := by rw [(hκ₁ w).2.2.1 hw]; decide
    simp [h0]
  have hN : ∑ w : InfinitePlace F, (w.mult : ℝ) * artinGaloisDef_232 w + ∑ w ∈ T, h_step_hyp_52440 w =
      -(finrank ℚ F * ∑ k, (d.size j k : ℝ) * d.logDef_26) - logSumFinPlaceDef d S := by
    simp only [h_step_hyp_56662, h_step_hyp_2256, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, h_integral_hyp_2]
    rw [← Finset.sum_mul, hm]
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ k : Fin j, (d.size j (Fin.castLE hjn k) : ℝ) := ⟨_, rfl⟩
  have hfin : ∀ w ∈ T, ∀ τ : Fin s → Fin s ⊕ Fin r,
      w (lead (finPlaceMatrixDef_2 (d.κ₁ w) (d.u false) * d.ν) τ j) ≤ Real.exp (lF w) := by
    intro w _ τ
    have hcol : ∀ l (k : Fin (s + r)) (hk : (k : ℕ) < j), d.matrixDef_386 ch (d.κ₁ w) j l k =
        (finPlaceMatrixDef_2 (d.κ₁ w) (d.u false) * d.ν) l ⟨k, by omega⟩ := by
      intro l k hk; rw [val_fld_1900]; exact witt_subspace_eq_of_matrix_lem_140 d ch _ j hjs l k hk
    have hle := ((hF w).2.2.2.2.2.2.2 w.1 (hF w).2.1 1
      (Or.inr ⟨le_rfl, fun a b => map_add_le_max w a b⟩)).2.2
      (fun i : Fin (s + r) => if h : (i : ℕ) < s then τ ⟨i, h⟩ else
        matrixDef_434 w.1 (d.matrixDef_386 ch (d.κ₁ w) j) i) ⟨j, by omega⟩
    rw [witt_subspace_eq_of_matrix_lem_124 _ _ (Nat.le_add_right s r) j hcol, witt_subspace_lt_lem_2, one_mul] at hle
    rw [h_eq_hyp_8118]; dsimp only
    exact hle.trans_eq (Real.exp_log (w.1.pos ((hF w).1 _))).symm
  have hinf : ∀ (w : InfinitePlace F) (τ : Fin s → Fin s ⊕ Fin r), w (lead d.ν τ j) ≤
      Real.exp ((((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 + artinGaloisDef_906 w + Q * d.logDef_26) := by
    intro w τ
    have hcol : ∀ l (k : Fin (s + r)) (hk : (k : ℕ) < j),
        ((1 : Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) * d.matrixDef_10 (ch.π j) j) l k =
          d.ν l ⟨k, by omega⟩ := by
      intro l k hk; rw [witt_subspace_eq_of_matrix_lem_140 d ch 1 j hjs l k hk, Matrix.one_mul]
    have hle := ((hI w).2.2.2.2.2.2.2 w.1 (hI w).2.1 ((2 : ℝ) ^ (s + r) ^ 2)
      (Or.inl le_rfl)).2.2
      (fun i : Fin (s + r) => if h : (i : ℕ) < s then τ ⟨i, h⟩ else
        matrixDef_434 w.1 (d.matrixDef_386 ch (d.inf_place_fld_8 w) j) i) ⟨j, by omega⟩
    have hlead : lead (d.matrixDef_386 ch (d.inf_place_fld_8 w) j)
        (fun i : Fin (s + r) => if h : (i : ℕ) < s then τ ⟨i, h⟩ else
          matrixDef_434 w.1 (d.matrixDef_386 ch (d.inf_place_fld_8 w) j) i) ⟨j, by omega⟩ =
        lead d.ν τ j * ∏ k : Fin j, ((d.tensorLiouvilleDef_6 : F)⁻¹) ^ d.size j (Fin.castLE hjn k) := by
      rw [hMI w, witt_subspace_prop_of_matrix_prod_lem, witt_subspace_eq_of_matrix_lem_124 _ _ (Nat.le_add_right s r) j hcol,
        witt_subspace_lt_lem_2]
    have nat_deg_eq_of_mvpoly_poly_lem_12 : (0 : ℝ) < d.tensorLiouvilleDef_6 := Nat.cast_pos.mpr (convex_measure_eventually_lem_100 d)
    have hP : w.1 (∏ k : Fin j, ((d.tensorLiouvilleDef_6 : F)⁻¹) ^ d.size j (Fin.castLE hjn k)) =
        Real.exp (-(Q * d.logDef_26)) := by
      have hs : w.1 ((d.tensorLiouvilleDef_6 : F)⁻¹) = (d.tensorLiouvilleDef_6 : ℝ)⁻¹ := by
        rw [map_inv₀]; exact congrArg _ (w.map_natCast _)
      rw [map_prod, hQ, Finset.sum_mul, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [map_pow, hs, WittSubspaceFactorsNs.logDef_26, ← mul_neg, ← Real.log_inv, Real.exp_nat_mul,
        Real.exp_log (inv_pos.mpr nat_deg_eq_of_mvpoly_poly_lem_12)]
    rw [hlead, map_mul, hP] at hle
    have hb : Real.exp (artinGaloisDef_906 w) = w.1 (lead (d.matrixDef_386 ch (d.inf_place_fld_8 w) j)
        (matrixDef_434 w.1 (d.matrixDef_386 ch (d.inf_place_fld_8 w) j)) ⟨j, by omega⟩) := by
      rw [h_step_hyp_28514]; exact Real.exp_log (w.1.pos ((hI w).1 _))
    have h2 : Real.exp ((((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2) = 2 ^ (s + r) ^ 2 := by
      rw [Real.exp_nat_mul, Real.exp_log two_pos]
    rw [Real.exp_add, Real.exp_add, h2, hb]
    calc w (lead d.ν τ j)
        = w.1 (lead d.ν τ j) * Real.exp (-(Q * d.logDef_26)) * Real.exp (Q * d.logDef_26) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have h_eq_hyp_6964 := hMin.2.2.2.2 j T lF _ hfin hinf
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at h_eq_hyp_6964
  have matrix_linear_eq_lem_5150 : ∑ w : InfinitePlace F, (w.mult : ℝ) *
      ((((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 + artinGaloisDef_906 w + Q * d.logDef_26) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * artinGaloisDef_906 w +
        finrank ℚ F * ((((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 + Q * d.logDef_26) := by
    rw [← hm, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hsplit := sum_mem_lem_1864 (fun k => (d.size j k : ℝ) * d.logDef_26) j hjn
  have hQs : ∑ k : Fin j, (d.size j (Fin.castLE hjn k) : ℝ) * d.logDef_26 = Q * d.logDef_26 := by
    rw [hQ, Finset.sum_mul]
  rw [hQs] at hsplit
  rw [h_eq_hyp_1620]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [matrix_linear_eq_lem_5150] at h_eq_hyp_6964
  rw [hsplit] at hN
  linarith

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module
open AbcStatement (ht)

namespace WittSubspaceNs464

variable {F : Type} [Field F] [NumberField F]

theorem log_height_log_le_of_fin_place_lem_4 (S : Finset (FinitePlace F)) {y : F} (hy : y ≠ 0) :
    ∑ w ∈ S, |Real.log (w y)| ≤ 2 * Height.logHeight₁ y := by
  have key : ∀ z : F, z ≠ 0 → ∑ w ∈ S, Real.posLog (w z) ≤ Height.logHeight₁ z := by
    intro z hz
    classical
    have hfin : (Function.support fun w : FinitePlace F => Real.posLog (w z)).Finite := by
      refine (FinitePlace.hasFiniteMulSupport hz).subset ?_
      intro w hw
      simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
      intro h1
      exact hw (by rw [h1]; simp)
    have h1 : ∑ w ∈ S, Real.posLog (w z) ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w z) := by
      rw [finsum_eq_sum_of_support_subset _ (s := S ∪ hfin.toFinset) (by
        intro w hw; simpa using Or.inr hw)]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun _ _ _ => Real.posLog_nonneg)
    have h2 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v z) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
    rw [NumberField.logHeight₁_eq]
    linarith
  have e : ∑ w ∈ S, |Real.log (w y)| =
      ∑ w ∈ S, Real.posLog (w y) + ∑ w ∈ S, Real.posLog (w y⁻¹) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.abs_log_eq_posLog_add_posLog_inv, map_inv₀]
  rw [e, two_mul]
  have := key y hy
  have := key y⁻¹ (inv_ne_zero hy)
  rw [Height.logHeight₁_inv] at this
  linarith

theorem log_abs_le_of_fin_place_lem (w : FinitePlace F) {y u : F} (hy : y ≠ 0) (hu : u ≠ 0) {e : ℤ}
    (he : e ≠ 0) (h₁ : w (y * u ^ (-e)) ≤ 1) (h₂ : w (u ^ e / y) ≤ 1) :
    -Real.log (w u) ≤ |Real.log (w y)| := by
  have hy' : 0 < w y := w.pos_iff.mpr hy
  have hu' : 0 < w u := w.pos_iff.mpr hu
  rw [map_mul, map_zpow₀] at h₁
  rw [map_div₀, map_zpow₀] at h₂
  have l₁ := Real.log_le_log (by positivity) h₁
  have l₂ := Real.log_le_log (by positivity) h₂
  rw [Real.log_one, Real.log_mul hy'.ne' (zpow_pos hu' _).ne', Real.log_zpow] at l₁
  rw [Real.log_one, Real.log_div (zpow_pos hu' _).ne' hy'.ne', Real.log_zpow] at l₂
  have diff_on_diff_exists_lem_8 : Real.log (w y) = e * Real.log (w u) := by push_cast at l₁; linarith
  have hE : (1 : ℝ) ≤ |(e : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs he
  rw [diff_on_diff_exists_lem_8, abs_mul]
  calc -Real.log (w u) ≤ |Real.log (w u)| := neg_le_abs _
    _ = 1 * |Real.log (w u)| := (one_mul _).symm
    _ ≤ |(e : ℝ)| * |Real.log (w u)| := mul_le_mul_of_nonneg_right hE (abs_nonneg _)

end WittSubspaceNs464

open WittSubspaceNs464 in
theorem witt_subspace_eq_lem_2212 : WittSubspaceNs464 := by
  intro F ι _ _ _ _ K D W x J u inf_place_fld_8 κ₁ S hx hK
  obtain ⟨hu, -, h1, -⟩ := hK
  have hloc : ∀ w ∈ S.filter (fun w => (κ₁ w).kind = 1),
      -Real.log (w (u false)) ≤ ∑ l, |Real.log (w (x l))| := by
    intro w hw
    have hk := (Finset.mem_filter.mp hw).2
    obtain ⟨⟨-, -, h_step_hyp_4362⟩, -, -, -, hb, -⟩ := h1 w
    obtain ⟨b₁, b₂⟩ := hb (κ₁ w).i₀
    calc -Real.log (w (u false)) ≤ |Real.log (w (x (κ₁ w).i₀))| :=
          log_abs_le_of_fin_place_lem w (hx _) (hu false).1 (h_step_hyp_4362 hk) b₁ (by simpa [hk] using b₂)
      _ ≤ ∑ l, |Real.log (w (x l))| :=
          Finset.single_le_sum (f := fun l => |Real.log (w (x l))|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  calc -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false)))
      = ∑ w ∈ S with (κ₁ w).kind = 1, -Real.log (w (u false)) := by
        rw [Finset.sum_neg_distrib]
    _ ≤ ∑ w ∈ S with (κ₁ w).kind = 1, ∑ l, |Real.log (w (x l))| := Finset.sum_le_sum hloc
    _ ≤ ∑ w ∈ S, ∑ l, |Real.log (w (x l))| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ = ∑ l, ∑ w ∈ S, |Real.log (w (x l))| := Finset.sum_comm
    _ ≤ ∑ l, 2 * Height.logHeight₁ (x l) :=
        Finset.sum_le_sum fun l _ => log_height_log_le_of_fin_place_lem_4 S (hx l)
    _ = 2 * finrank ℚ F * ∑ l, ht (x l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [AbcStatement.ht]
        field_simp

end Arithmetic2.FixedDegree

end

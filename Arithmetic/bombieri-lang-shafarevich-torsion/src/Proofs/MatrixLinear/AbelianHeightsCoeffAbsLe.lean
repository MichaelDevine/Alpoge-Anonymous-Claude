module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyStruct100

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

theorem coeff_abs_le_of_mvpoly_poly_lem_14 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {p : MvPolynomial σ ℤ} {s : ℕ} (h : ∀ a, |p.coeff a| ≤ s) (a : τ →₀ ℕ) :
    |(rename f p).coeff a| ≤ s := by
  classical
  by_cases ha : a ∈ (rename f p).support
  · rw [support_rename_of_injective hf] at ha
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ha
    rw [coeff_rename_mapDomain f hf]
    exact h b
  · rw [mem_support_iff, not_not] at ha
    rw [ha]
    simp

namespace WittSubspaceNs72

variable {α β : Type} [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
theorem matrix_linear_iff_lem_388 (V : WittSubspaceNs72 α) (e : α ≃ β) (b : β) :
    b ∈ V.dependent.map e.toEmbedding ↔ e.symm b ∈ V.dependent :=
  Finset.mem_map_equiv

def matrixLinearDef_1352 (V : WittSubspaceNs72 α) (e : α ≃ β) :
    V.dependent.map e.toEmbedding ≃ V.dependent where
  toFun i := ⟨e.symm i, (V.matrix_linear_iff_lem_388 e i).1 i.2⟩
  invFun j := ⟨e j, (V.matrix_linear_iff_lem_388 e _).2 (by simp)⟩
  left_inv i := by ext; simp
  right_inv j := by ext; simp

def matrixLinearDef_1262 (V : WittSubspaceNs72 α) (e : α ≃ β) : WittSubspaceNs72 β where
  dependent := V.dependent.map e.toEmbedding
  eqn i := rename e (V.eqn (V.matrixLinearDef_1352 e i))
  Δ := rename e V.Δ
  matrix_det_dvd_fld := by
    have hM : (Matrix.of fun i j : V.dependent.map e.toEmbedding =>
        pderiv (j : β) (rename e (V.eqn (V.matrixLinearDef_1352 e i)))) =
        (rename e : MvPolynomial α ℤ →ₐ[ℤ] MvPolynomial β ℤ).mapMatrix
          ((Matrix.of fun i j : V.dependent => pderiv (j : α) (V.eqn i)).submatrix
            (V.matrixLinearDef_1352 e) (V.matrixLinearDef_1352 e)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply]
      conv_lhs => rw [← e.apply_symm_apply (j : β)]
      exact pderiv_rename (R := ℤ) e.injective _ _
    rw [hM, ← AlgHom.map_det, Matrix.det_submatrix_equiv_self]
    exact map_dvd _ V.matrix_det_dvd_fld

theorem matrix_linear_eq_lem_12204 (V : WittSubspaceNs72 α) (e : α ≃ β) (x : V.dependent) :
    (V.matrixLinearDef_1262 e).eqn ⟨e x, (V.matrix_linear_iff_lem_388 e _).2 (by simp)⟩ =
      rename e (V.eqn x) := by
  change (rename e : MvPolynomial α ℤ →ₐ[ℤ] MvPolynomial β ℤ) (V.eqn (V.matrixLinearDef_1352 e _)) = _
  congr 2
  ext
  simp [matrixLinearDef_1352]

theorem ideal_mem_of_mvpoly_poly_lem_54 (V : WittSubspaceNs72 α) (e : α ≃ β) {q : MvPolynomial α ℤ}
    (hq : q ∈ Ideal.span (Set.range V.eqn)) :
    rename e q ∈ Ideal.span (Set.range (V.matrixLinearDef_1262 e).eqn) := by
  have h := Ideal.mem_map_of_mem (rename e : MvPolynomial α ℤ →ₐ[ℤ] MvPolynomial β ℤ).toRingHom hq
  rw [Ideal.map_span] at h
  refine Ideal.span_mono ?_ h
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨_, V.matrix_linear_eq_lem_12204 e x⟩

omit [DecidableEq α] [DecidableEq β] in
private theorem matrix_linear_exists_of_mvpoly_poly_lem_36 (e : α ≃ β) {p : MvPolynomial α ℤ} {v : β}
    (core_arithmetic_eq_lem_15176 : v ∈ (rename e p).vars) : ∃ u ∈ p.vars, e u = v := by
  classical
  simpa using vars_rename (⇑e) p core_arithmetic_eq_lem_15176

theorem matrix_linear_prop_lem_908 (V : WittSubspaceNs72 α) (e : α ≃ β) (hV : V.ArtinGaloisNs92) :
    (V.matrixLinearDef_1262 e).ArtinGaloisNs92 := by
  obtain ⟨d⟩ := hV
  have h_lin_indep_not_hyp : ∀ u, e u ∈ (V.matrixLinearDef_1262 e).dependent ↔ u ∈ V.dependent := fun u => by
    change e u ∈ V.dependent.map e.toEmbedding ↔ _
    simp
  have h_step_hyp_57022 := V.matrix_linear_eq_lem_12204 e ⟨d.tower, d.convex_measure_eventually_lem_12⟩
  refine ⟨{
    tower := e d.tower
    convex_measure_eventually_lem_12 := (h_lin_indep_not_hyp _).2 d.convex_measure_eventually_lem_12
    degree := d.degree
    degree_pos := d.degree_pos
    leading := rename e d.leading
    remainder := rename e d.remainder
    deg_eq_fld := by
      rw [h_step_hyp_57022, d.deg_eq_fld]
      simp
    deg_lt_fld := by
      rw [degreeOf_rename_of_injective e.injective]
      exact d.deg_lt_fld
    prop_fld_638 := by
      intro v core_arithmetic_eq_lem_15176
      rw [h_step_hyp_57022] at core_arithmetic_eq_lem_15176
      obtain ⟨u, hu, rfl⟩ := matrix_linear_exists_of_mvpoly_poly_lem_36 e core_arithmetic_eq_lem_15176
      rcases d.prop_fld_638 u hu with h | h
      · exact Or.inl (by rwa [h_lin_indep_not_hyp])
      · exact Or.inr (by rw [h])
    prop_fld_84 := by
      intro v core_arithmetic_eq_lem_15176
      obtain ⟨u, hu, rfl⟩ := matrix_linear_exists_of_mvpoly_poly_lem_36 e core_arithmetic_eq_lem_15176
      rw [h_lin_indep_not_hyp]
      exact d.prop_fld_84 u hu
    denominator := rename e d.denominator
    prop_fld_316 := by
      intro v core_arithmetic_eq_lem_15176
      obtain ⟨u, hu, rfl⟩ := matrix_linear_exists_of_mvpoly_poly_lem_36 e core_arithmetic_eq_lem_15176
      rw [h_lin_indep_not_hyp]
      exact d.prop_fld_316 u hu
    mvpolyPolyMvpolyDef_170 := fun x => rename e (d.mvpolyPolyMvpolyDef_170 (e.symm x))
    prop_fld_1594 := by
      intro x hx coeff_ne_zero_of_val_lem v core_arithmetic_eq_lem_15176
      obtain ⟨u, hu, rfl⟩ := matrix_linear_exists_of_mvpoly_poly_lem_36 e core_arithmetic_eq_lem_15176
      have hx' : e.symm x ∈ V.dependent := by rwa [← h_lin_indep_not_hyp, e.apply_symm_apply]
      have hne' : e.symm x ≠ d.tower := fun h => coeff_ne_zero_of_val_lem (by rw [← h, e.apply_symm_apply])
      rcases d.prop_fld_1594 _ hx' hne' u hu with h | h
      · exact Or.inl (by rwa [h_lin_indep_not_hyp])
      · exact Or.inr (by rw [h])
    prop_fld_1286 := by
      intro x coeff_ne_zero_of_val_lem
      have hne' : ((V.matrixLinearDef_1352 e x : V.dependent) : α) ≠ d.tower := fun h =>
        coeff_ne_zero_of_val_lem (by rw [← h]; simp [matrixLinearDef_1352])
      change rename e (V.eqn (V.matrixLinearDef_1352 e x)) = _
      rw [d.prop_fld_1286 _ hne']
      simp [matrixLinearDef_1352]
    discriminant := rename e d.discriminant
    discr_mem_fld := by
      intro v core_arithmetic_eq_lem_15176
      obtain ⟨u, hu, rfl⟩ := matrix_linear_exists_of_mvpoly_poly_lem_36 e core_arithmetic_eq_lem_15176
      rw [h_lin_indep_not_hyp]
      exact d.discr_mem_fld u hu
    wittSubspaceDef_508 := rename e d.wittSubspaceDef_508
    IsCoprimeAbsNeZeroPred6 := rename e d.IsCoprimeAbsNeZeroPred6
    artin_galois_eq_lem_1140 := by
      rw [h_step_hyp_57022, pderiv_rename e.injective, ← map_mul, ← map_mul, ← map_add, d.artin_galois_eq_lem_1140]
    val_fld_3820 := map_dvd _ d.val_fld_3820
    val_fld_5818 := map_dvd _ d.val_fld_5818
    discr_dvd_fld := map_dvd _ d.discr_dvd_fld }⟩

theorem matrix_linear_prop_lem_2214 [Fintype α] [Fintype β] (V : WittSubspaceNs72 α) (e : α ≃ β) {s : ℕ}
    (h : V.AbelianHeightsNs38 s) : (V.matrixLinearDef_1262 e).AbelianHeightsNs38 s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨(Fintype.card_congr e).symm ▸ h1, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (totalDegree_rename_le _ _).trans (h2 _).1
  · exact coeff_abs_le_of_mvpoly_poly_lem_14 e.injective (h2 _).2
  · exact (totalDegree_rename_le _ _).trans h3
  · exact coeff_abs_le_of_mvpoly_poly_lem_14 e.injective h4

end WittSubspaceNs72

def WittSubspaceNs72.matrixLinearDef_548 (ι : Type) [DecidableEq ι] : WittSubspaceNs72 (Option ι) where
  dependent := {none}
  eqn _ := X none
  Δ := 0
  matrix_det_dvd_fld := dvd_zero _

theorem WittSubspaceNs72.matrix_linear_prop_lem_1980 (ι : Type) [DecidableEq ι] :
    (WittSubspaceNs72.matrixLinearDef_548 ι).ArtinGaloisNs92 :=
  ⟨{tower := none
    convex_measure_eventually_lem_12 := Finset.mem_singleton_self _
    degree := 1
    degree_pos := one_pos
    leading := 1
    remainder := 0
    deg_eq_fld := by simp [WittSubspaceNs72.matrixLinearDef_548]
    deg_lt_fld := by simp
    prop_fld_638 := by
      intro v core_arithmetic_eq_lem_15176
      right
      simpa [WittSubspaceNs72.matrixLinearDef_548, vars_X] using core_arithmetic_eq_lem_15176
    prop_fld_84 := by simp
    denominator := 1
    prop_fld_316 := by simp
    mvpolyPolyMvpolyDef_170 := fun _ => 0
    prop_fld_1594 := by
      intro x hx coeff_ne_zero_of_val_lem
      exact absurd (Finset.mem_singleton.1 hx) coeff_ne_zero_of_val_lem
    prop_fld_1286 := by
      rintro ⟨x, hx⟩ coeff_ne_zero_of_val_lem
      exact absurd (Finset.mem_singleton.1 hx) coeff_ne_zero_of_val_lem
    discriminant := 1
    discr_mem_fld := by simp
    wittSubspaceDef_508 := 0
    IsCoprimeAbsNeZeroPred6 := 1
    artin_galois_eq_lem_1140 := by simp [WittSubspaceNs72.matrixLinearDef_548]
    val_fld_3820 := dvd_zero _
    val_fld_5818 := dvd_zero _
    discr_dvd_fld := dvd_zero _ }⟩

theorem WittSubspaceNs72.matrix_linear_prop_of_card_lem_8 (ι : Type) [Fintype ι] [DecidableEq ι] {s : ℕ}
    (hcard : Fintype.card ι + 1 ≤ s) : (WittSubspaceNs72.matrixLinearDef_548 ι).AbelianHeightsNs38 s := by
  classical
  refine ⟨by simpa using hcard, fun _ => ⟨?_, fun a => ?_⟩, by simp [WittSubspaceNs72.matrixLinearDef_548],
    fun a => by simp [WittSubspaceNs72.matrixLinearDef_548]⟩
  · simp only [WittSubspaceNs72.matrixLinearDef_548, totalDegree_X]
    omega
  · simp only [WittSubspaceNs72.matrixLinearDef_548, coeff_X]
    split_ifs
    · simp
      omega
    · simp

end Arithmetic2.AbelianHeights

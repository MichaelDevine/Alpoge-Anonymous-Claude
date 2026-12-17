module
public import Proofs.MvPolynomial.MvpolyPrimeComputableDefs

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

theorem coeff_le_of_mvpoly_lem_35 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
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

namespace AuxNs426

variable {α β : Type} [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
theorem aux_iff_lem_654 (V : AuxNs426 α) (e : α ≃ β) (b : β) :
    b ∈ V.dependent.map e.toEmbedding ↔ e.symm b ∈ V.dependent :=
  Finset.mem_map_equiv

def auxDef_11777 (V : AuxNs426 α) (e : α ≃ β) :
    V.dependent.map e.toEmbedding ≃ V.dependent where
  toFun i := ⟨e.symm i, (V.aux_iff_lem_654 e i).1 i.2⟩
  invFun j := ⟨e j, (V.aux_iff_lem_654 e _).2 (by simp)⟩
  left_inv i := by ext; simp
  right_inv j := by ext; simp

def mvpolyMatrixAlgHomDef_4 (V : AuxNs426 α) (e : α ≃ β) : AuxNs426 β where
  dependent := V.dependent.map e.toEmbedding
  eqn i := rename e (V.eqn (V.auxDef_11777 e i))
  Δ := rename e V.Δ
  matrix_fld_6 := by
    have hM : (Matrix.of fun i j : V.dependent.map e.toEmbedding =>
        pderiv (j : β) (rename e (V.eqn (V.auxDef_11777 e i)))) =
        (rename e : MvPolynomial α ℤ →ₐ[ℤ] MvPolynomial β ℤ).mapMatrix
          ((Matrix.of fun i j : V.dependent => pderiv (j : α) (V.eqn i)).submatrix
            (V.auxDef_11777 e) (V.auxDef_11777 e)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply]
      conv_lhs => rw [← e.apply_symm_apply (j : β)]
      exact pderiv_rename (R := ℤ) e.injective _ _
    rw [hM, ← AlgHom.map_det, Matrix.det_submatrix_equiv_self]
    exact map_dvd _ V.matrix_fld_6

theorem aux_lem_28940 (V : AuxNs426 α) (e : α ≃ β) (x : V.dependent) :
    (V.mvpolyMatrixAlgHomDef_4 e).eqn ⟨e x, (V.aux_iff_lem_654 e _).2 (by simp)⟩ =
      rename e (V.eqn x) := by
  change (rename e : MvPolynomial α ℤ →ₐ[ℤ] MvPolynomial β ℤ) (V.eqn (V.auxDef_11777 e _)) = _
  congr 2
  ext
  simp [auxDef_11777]

theorem ideal_mem_of_mvpoly_lem_8 (V : AuxNs426 α) (e : α ≃ β) {q : MvPolynomial α ℤ}
    (hq : q ∈ Ideal.span (Set.range V.eqn)) :
    rename e q ∈ Ideal.span (Set.range (V.mvpolyMatrixAlgHomDef_4 e).eqn) := by
  have h := Ideal.mem_map_of_mem (rename e : MvPolynomial α ℤ →ₐ[ℤ] MvPolynomial β ℤ).toRingHom hq
  rw [Ideal.map_span] at h
  refine Ideal.span_mono ?_ h
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨_, V.aux_lem_28940 e x⟩

omit [DecidableEq α] [DecidableEq β] in
private theorem eq_of_mvpoly_lem_132 (e : α ≃ β) {p : MvPolynomial α ℤ} {v : β}
    (aux_sym_6589 : v ∈ (rename e p).vars) : ∃ u ∈ p.vars, e u = v := by
  classical
  simpa using vars_rename (⇑e) p aux_sym_6589

theorem aux_lem_12746 (V : AuxNs426 α) (e : α ≃ β) (hV : V.AuxNs456) :
    (V.mvpolyMatrixAlgHomDef_4 e).AuxNs456 := by
  obtain ⟨d⟩ := hV
  have h_step_32633 : ∀ u, e u ∈ (V.mvpolyMatrixAlgHomDef_4 e).dependent ↔ u ∈ V.dependent := fun u => by
    change e u ∈ V.dependent.map e.toEmbedding ↔ _
    simp
  have h_step_50472 := V.aux_lem_28940 e ⟨d.aux_sym_8097, d.aux_sym_714⟩
  refine ⟨{
    aux_sym_8097 := e d.aux_sym_8097
    aux_sym_714 := (h_step_32633 _).2 d.aux_sym_714
    degree := d.degree
    degree_pos := d.degree_pos
    leading := rename e d.leading
    remainder := rename e d.remainder
    fld_342 := by
      rw [h_step_50472, d.fld_342]
      simp
    fld_2325 := by
      rw [degreeOf_rename_of_injective e.injective]
      exact d.fld_2325
    aux_sym_3335 := by
      intro v aux_sym_6589
      rw [h_step_50472] at aux_sym_6589
      obtain ⟨u, hu, rfl⟩ := eq_of_mvpoly_lem_132 e aux_sym_6589
      rcases d.aux_sym_3335 u hu with h | h
      · exact Or.inl (by rwa [h_step_32633])
      · exact Or.inr (by rw [h])
    fld_100 := by
      intro v aux_sym_6589
      obtain ⟨u, hu, rfl⟩ := eq_of_mvpoly_lem_132 e aux_sym_6589
      rw [h_step_32633]
      exact d.fld_100 u hu
    denominator := rename e d.denominator
    fld_414 := by
      intro v aux_sym_6589
      obtain ⟨u, hu, rfl⟩ := eq_of_mvpoly_lem_132 e aux_sym_6589
      rw [h_step_32633]
      exact d.fld_414 u hu
    aux_sym_4433 := fun x => rename e (d.aux_sym_4433 (e.symm x))
    aux_sym_7639 := by
      intro x hx aux_sym_8036 v aux_sym_6589
      obtain ⟨u, hu, rfl⟩ := eq_of_mvpoly_lem_132 e aux_sym_6589
      have hx' : e.symm x ∈ V.dependent := by rwa [← h_step_32633, e.apply_symm_apply]
      have hne' : e.symm x ≠ d.aux_sym_8097 := fun h => aux_sym_8036 (by rw [← h, e.apply_symm_apply])
      rcases d.aux_sym_7639 _ hx' hne' u hu with h | h
      · exact Or.inl (by rwa [h_step_32633])
      · exact Or.inr (by rw [h])
    fld_1640 := by
      intro x aux_sym_8036
      have hne' : ((V.auxDef_11777 e x : V.dependent) : α) ≠ d.aux_sym_8097 := fun h =>
        aux_sym_8036 (by rw [← h]; simp [auxDef_11777])
      change rename e (V.eqn (V.auxDef_11777 e x)) = _
      rw [d.fld_1640 _ hne']
      simp [auxDef_11777]
    discriminant := rename e d.discriminant
    fld_214 := by
      intro v aux_sym_6589
      obtain ⟨u, hu, rfl⟩ := eq_of_mvpoly_lem_132 e aux_sym_6589
      rw [h_step_32633]
      exact d.fld_214 u hu
    aux_sym_5131 := rename e d.aux_sym_5131
    aux_sym_6079 := rename e d.aux_sym_6079
    aux_sym_1393 := by
      rw [h_step_50472, pderiv_rename e.injective, ← map_mul, ← map_mul, ← map_add, d.aux_sym_1393]
    fld_1688 := map_dvd _ d.fld_1688
    fld_2572 := map_dvd _ d.fld_2572
    fld_1295 := map_dvd _ d.fld_1295 }⟩

theorem aux_lem_28874 [Fintype α] [Fintype β] (V : AuxNs426 α) (e : α ≃ β) {s : ℕ}
    (h : V.AuxNs597 s) : (V.mvpolyMatrixAlgHomDef_4 e).AuxNs597 s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨(Fintype.card_congr e).symm ▸ h1, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (totalDegree_rename_le _ _).trans (h2 _).1
  · exact coeff_le_of_mvpoly_lem_35 e.injective (h2 _).2
  · exact (totalDegree_rename_le _ _).trans h3
  · exact coeff_le_of_mvpoly_lem_35 e.injective h4

end AuxNs426

def AuxNs426.optionDef_56 (ι : Type) [DecidableEq ι] : AuxNs426 (Option ι) where
  dependent := {none}
  eqn _ := X none
  Δ := 0
  matrix_fld_6 := dvd_zero _

theorem AuxNs426.aux_lem_26102 (ι : Type) [DecidableEq ι] :
    (AuxNs426.optionDef_56 ι).AuxNs456 :=
  ⟨{aux_sym_8097 := none
    aux_sym_714 := Finset.mem_singleton_self _
    degree := 1
    degree_pos := one_pos
    leading := 1
    remainder := 0
    fld_342 := by simp [AuxNs426.optionDef_56]
    fld_2325 := by simp
    aux_sym_3335 := by
      intro v aux_sym_6589
      right
      simpa [AuxNs426.optionDef_56, vars_X] using aux_sym_6589
    fld_100 := by simp
    denominator := 1
    fld_414 := by simp
    aux_sym_4433 := fun _ => 0
    aux_sym_7639 := by
      intro x hx aux_sym_8036
      exact absurd (Finset.mem_singleton.1 hx) aux_sym_8036
    fld_1640 := by
      rintro ⟨x, hx⟩ aux_sym_8036
      exact absurd (Finset.mem_singleton.1 hx) aux_sym_8036
    discriminant := 1
    fld_214 := by simp
    aux_sym_5131 := 0
    aux_sym_6079 := 1
    aux_sym_1393 := by simp [AuxNs426.optionDef_56]
    fld_1688 := dvd_zero _
    fld_2572 := dvd_zero _
    fld_1295 := dvd_zero _ }⟩

theorem AuxNs426.of_card_lem_68 (ι : Type) [Fintype ι] [DecidableEq ι] {s : ℕ}
    (hcard : Fintype.card ι + 1 ≤ s) : (AuxNs426.optionDef_56 ι).AuxNs597 s := by
  classical
  refine ⟨by simpa using hcard, fun _ => ⟨?_, fun a => ?_⟩, by simp [AuxNs426.optionDef_56],
    fun a => by simp [AuxNs426.optionDef_56]⟩
  · simp only [AuxNs426.optionDef_56, totalDegree_X]
    omega
  · simp only [AuxNs426.optionDef_56, coeff_X]
    split_ifs
    · simp
      omega
    · simp

end aux_sym_5167.aux_sym_6953

module

public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureMatrixDetLe7
public import Proofs.Measure.MeasureMatrixFilterLe7
public import Proofs.Matrix.MatrixSubmoduleLinearMapEq23
public import Proofs.Measure.MeasureMatrixEventuallyMem2
public import Proofs.Matrix.MatrixDetSubmoduleEq23

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_1256

section Elements
variable {A : aux_sym_279} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
theorem matrix_eq_lem_148 {S : A.M.Sub ι} {B : A.M.Sub κ} (G : Matrix κ ι ℚ) (hB : B ≤ S.map G) :
    (S.aux_sym_6126 B).map (Matrix.fromCols G 1) = S.map G := by
  apply le_antisymm
  · rw [AuxStruct26.Sub.iff_of_matrix_lem_7, AuxStruct26.Sub.aux_iff_lem_16]
    intro x hx
    rw [AuxStruct26.Sub.aux_iff_lem_1132] at hx
    rw [AuxStruct26.Sub.iff_of_matrix_lem, aux_sym_573, aux_sym_324]
    refine Submodule.add_mem _ (AuxStruct26.Sub.aux_sym_206.2 ⟨_, hx.1, rfl⟩) ?_
    exact (AuxStruct26.Sub.aux_iff_lem_16.1 hB) hx.2
  · rw [AuxStruct26.Sub.iff_of_matrix_lem_7, AuxStruct26.Sub.aux_iff_lem_16]
    intro a ha
    rw [AuxStruct26.Sub.iff_of_matrix_lem]
    refine AuxStruct26.Sub.aux_sym_206.2 ⟨Sum.elim a 0, ?_, ?_⟩
    · rw [AuxStruct26.Sub.aux_iff_lem_1132]
      exact ⟨ha, Submodule.zero_mem _⟩
    · rw [aux_sym_573, aux_sym_324]
      ext k
      simp

theorem matrix_eq_lem_75 (S : A.M.Sub ι) (B : A.M.Sub κ) (G : Matrix κ ι ℚ) :
    S.aux_sym_6126 B ⊓ AuxStruct26.Sub.aux_sym_254 (Matrix.fromCols G 1) ⊥ ⊓
        AuxStruct26.Sub.aux_sym_254 (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) ⊥ = ⊥ := by
  ext x
  simp only [AuxStruct26.Sub.aux_eq_lem_33, AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_inf, AuxStruct26.Sub.iff_of_matrix_lem, Submodule.mem_bot,
    aux_sym_573, aux_sym_324, aux_sym_2933, add_zero]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    rw [h2, map_zero, zero_add] at h1
    funext j
    cases j with
    | inl i => exact congrFun h2 i
    | inr k => exact congrFun h1 k
  · rintro rfl
    refine ⟨⟨Submodule.zero_mem _, ?_⟩, rfl⟩
    show aux_sym_47 A.M.W G 0 + 0 = 0
    simp

theorem matrix_le_lem_11 {S S' : A.M.Sub ι} (hle : S' ≤ S) (G : Matrix κ ι ℚ) :
    S' ≤ (S.aux_sym_6126 (S'.map G) ⊓ AuxStruct26.Sub.aux_sym_254 (Matrix.fromCols G 1) ⊥).map
      (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) := by
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro a ha
  refine AuxStruct26.Sub.aux_sym_206.2 ⟨Sum.elim a (-(aux_sym_47 A.M.W G a)), ?_, ?_⟩
  · simp only [AuxStruct26.Sub.aux_eq_lem_33, Submodule.mem_inf, AuxStruct26.Sub.aux_iff_lem_1132, AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_eq_lem_65,
      Submodule.mem_bot, aux_sym_573, aux_sym_324]
    refine ⟨⟨(AuxStruct26.Sub.aux_iff_lem_16.1 hle) ha, ?_⟩, ?_⟩
    · exact Submodule.neg_mem _ (AuxStruct26.Sub.aux_sym_206.2 ⟨a, ha, rfl⟩)
    · funext k
      simp
  · rw [aux_sym_573, aux_sym_324, aux_sym_2933]
    simp

end Elements

theorem log_card_le_of_matrix_lem_6 {A : aux_sym_279} (d : AuxNs273 A) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {S S' : A.M.Sub ι} (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') (hle : S' ≤ S) (g : Matrix κ ι ℤ)
    (hg : Function.Injective g.mulVec) {N : ℕ} (hN : 1 ≤ N) (h_step_26496 : matrixDef_16 (aux_sym_9362 ℚ g) N) :
    d.deg S - d.deg S' - (aux_sym_3844.aux_sym_6360 S - aux_sym_3844.aux_sym_6360 S') * Real.log N -
        3 * aux_sym_9945 (Fintype.card ι + 2 * Fintype.card κ) ≤
      d.deg (aux_sym_279.aux_sym_4418 g S) - d.deg (aux_sym_279.aux_sym_4418 g S') := by
  classical
  set G : Matrix κ ι ℚ := aux_sym_9362 ℚ g with h_step_15761
  set B : A.M.Sub κ := aux_sym_279.aux_sym_4418 g S' with h_step_18648
  set X : A.M.Sub (ι ⊕ κ) := aux_sym_279.aux_decl_764 S B with h_step_47152
  have hB : A.AuxNs457 B := aux_sym_279.of_matrix_lem_316 _ hS'
  have hX : A.AuxNs457 X := aux_sym_279.aux_lem_33532 hS hB
  have h_step_50523 : B ≤ S.map G := AuxStruct26.Sub.aux_lem_91 _ hle
  have h_step_36203 : aux_sym_3844.aux_sym_6360 B = aux_sym_3844.aux_sym_6360 S' := AuxNs5466.eq_of_matrix_lem_280 hg S'
  have h_step_37247 : aux_sym_3844.aux_sym_6360 (aux_sym_279.aux_sym_4418 g S) = aux_sym_3844.aux_sym_6360 S := AuxNs5466.eq_of_matrix_lem_280 hg S
  have aux_sym_6804 : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have h_step_7190 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have key := d.matrix_log_lem_2 hS hB G (1 : Matrix κ κ ℚ) aux_sym_6804
  set aux_sym_10779 : Matrix κ (ι ⊕ κ) ℚ := Matrix.fromCols G ((N : ℚ) • (1 : Matrix κ κ ℚ)) with h_step_10498
  have hnorm : matrixDef_16 aux_sym_10779 N := by
    intro k j
    cases j with
    | inl i => simpa [h_step_10498] using h_step_26496 k i
    | inr k' =>
      by_cases hk : k = k'
      · subst hk; simp [h_step_10498]
      · simp [h_step_10498, Matrix.one_apply_ne hk]
  have h_step_49432 : X.map aux_sym_10779 ≤ S.map G := by
    rw [AuxStruct26.Sub.iff_of_matrix_lem_7, AuxStruct26.Sub.aux_iff_lem_16]
    intro x hx
    rw [h_step_47152, AuxStruct26.Sub.aux_iff_lem_1132] at hx
    rw [AuxStruct26.Sub.iff_of_matrix_lem, h_step_10498, aux_sym_573, aux_eq_lem_12521, aux_sym_324]
    refine Submodule.add_mem _ (AuxStruct26.Sub.aux_sym_206.2 ⟨_, hx.1, rfl⟩) (Submodule.smul_mem _ _ ?_)
    exact (AuxStruct26.Sub.aux_iff_lem_16.1 h_step_50523) hx.2
  have h_step_5943 : aux_sym_3844.aux_sym_6360 (X.map aux_sym_10779) ≤ aux_sym_3844.aux_sym_6360 S := (aux_sym_3844.aux_le_lem_1915 h_step_49432).trans_eq h_step_37247
  have bN := d.log_card_le_of_matrix_lem_17 hX h_step_7190 hnorm
  have aux_sym_9925 := d.matrix_card_le_lem_11 (X := X ⊓ AuxStruct26.Sub.aux_sym_254 aux_sym_10779 ⊥)
    (aux_sym_279.aux_lem_2807 hX (aux_sym_279.of_matrix_lem_107 _ aux_sym_279.aux_sym_9692))
  set t1 : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols g 1 with aux_sym_799
  set pr : Matrix ι (ι ⊕ κ) ℤ := Matrix.fromCols 1 0 with hpr
  have h_step_20944 : aux_sym_9362 ℚ t1 = Matrix.fromCols G 1 := by rw [aux_sym_799, AuxNs5324.eq_of_matrix_lem_423, AuxNs5324.matrix_eq_lem_6]
  have h_step_9672 : aux_sym_9362 ℚ pr = Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ) := by
    rw [hpr, AuxNs5324.eq_of_matrix_lem_423, AuxNs5324.matrix_eq_lem_6, AuxNs5324.matrix_eq_zero_lem]
  set K : A.M.Sub (ι ⊕ κ) := X ⊓ AuxStruct26.Sub.aux_sym_254 (Matrix.fromCols G 1) ⊥ with h_step_23840
  have hK : A.AuxNs457 K := aux_sym_279.aux_lem_2807 hX (aux_sym_279.of_matrix_lem_107 _ aux_sym_279.aux_sym_9692)
  have v1 : d.matrixLogDef_4 X (Matrix.fromCols G 1) = d.aux_sym_10069 X t1 := by rw [← h_step_20944, d.eq_of_matrix_lem_790 hX]
  have v2 : d.matrixLogDef_4 K (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) = d.aux_sym_10069 K pr := by
    rw [← h_step_9672, d.eq_of_matrix_lem_790 hK]
  have h_step_36779 : aux_sym_279.aux_sym_4418 t1 X = aux_sym_279.aux_sym_4418 g S := by
    show X.map (aux_sym_9362 ℚ t1) = S.map G
    rw [h_step_20944]; exact matrix_eq_lem_148 G h_step_50523
  have h_step_9795 : aux_sym_279.aux_decl_255 t1 X = K := by
    show X ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ t1) ⊥ = K
    rw [h_step_20944]
  have h_step_8287 : aux_sym_279.aux_decl_255 pr K = ⊥ := by
    show K ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ pr) ⊥ = ⊥
    rw [h_step_9672]; exact matrix_eq_lem_75 S B G
  have h_step_47795 : aux_sym_3844.aux_sym_6360 K = aux_sym_3844.aux_sym_6360 S' := by
    have h1 := aux_sym_3844.eq_of_matrix_lem_354 (Matrix.fromCols G 1) X
    rw [matrix_eq_lem_148 G h_step_50523] at h1
    have h2 : aux_sym_3844.aux_sym_6360 X = aux_sym_3844.aux_sym_6360 S + aux_sym_3844.aux_sym_6360 B := aux_sym_3844.aux_eq_lem_431 S B
    have h3 : aux_sym_3844.aux_sym_6360 (S.map G) = aux_sym_3844.aux_sym_6360 S := h_step_37247
    rw [h_step_23840]; linarith
  have h_step_32631 : aux_sym_279.aux_sym_4418 pr K = S' := by
    have hle' : S' ≤ aux_sym_279.aux_sym_4418 pr K := by
      show S' ≤ K.map (aux_sym_9362 ℚ pr)
      rw [h_step_9672]; exact matrix_le_lem_11 hle G
    have h_step_18928 : aux_sym_3844.aux_sym_6360 (aux_sym_279.aux_sym_4418 pr K) ≤ aux_sym_3844.aux_sym_6360 S' := by
      have h1 := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ pr) K
      have h2 : K ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ pr) ⊥ = ⊥ := h_step_8287
      rw [h2, aux_sym_3844.aux_eq_zero_lem_1398] at h1
      show aux_sym_3844.aux_sym_6360 (K.map (aux_sym_9362 ℚ pr)) ≤ aux_sym_3844.aux_sym_6360 S'
      linarith
    exact (aux_sym_3844.aux_eq_lem_8229 hle' h_step_18928).symm
  have h_step_9049 : d.deg X = d.deg S + d.deg B := d.aux_sym_6126 S B hS hB
  have hτ1 := AuxNs5466.aux_le_lem_8962 t1 hX
  have hτ2 := AuxNs5466.aux_le_lem_8962 pr hK
  have e1 : d.aux_sym_10069 X t1 = d.deg S + d.deg B - d.deg K - d.deg (aux_sym_279.aux_sym_4418 g S) + A.aux_sym_358 t1 X := by
    unfold AuxNs273.aux_sym_10069; rw [h_step_9795, h_step_36779, h_step_9049]
  have e2 : d.aux_sym_10069 K pr = d.deg K - d.deg S' + A.aux_sym_358 pr K := by
    unfold AuxNs273.aux_sym_10069; rw [h_step_8287, h_step_32631, AuxNs5324.aux_lem_32774 d]; ring
  have aux_sym_5417 : Real.log |((N : ℚ) : ℝ)| = Real.log N := by
    rw [Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg N)]
  rw [AuxStruct26.Sub.aux_lem_78, h_step_36203, aux_sym_5417, v1, v2, e1, e2] at key
  have hcard : Fintype.card (ι ⊕ κ) = Fintype.card ι + Fintype.card κ := Fintype.card_sum
  rw [hcard] at bN
  have h_step_54672 : aux_sym_9945 (Fintype.card ι + Fintype.card κ) ≤ aux_sym_9945 (Fintype.card ι + 2 * Fintype.card κ) :=
    aux_lem_27594 (by omega)
  have h_step_42642 : aux_sym_9945 (Fintype.card ι + Fintype.card κ + Fintype.card κ) =
      aux_sym_9945 (Fintype.card ι + 2 * Fintype.card κ) := by congr 1; ring
  rw [h_step_42642] at bN
  have h_step_33088 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have h_step_25650 : aux_sym_3844.aux_sym_6360 (X.map aux_sym_10779) * Real.log N ≤ aux_sym_3844.aux_sym_6360 S * Real.log N :=
    mul_le_mul_of_nonneg_right h_step_5943 h_step_33088
  nlinarith [hτ1, hτ2, bN, aux_sym_9925, key, h_step_54672, h_step_25650]

end aux_sym_9833

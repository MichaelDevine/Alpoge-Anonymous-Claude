module

public import Proofs.Matrix.MatrixSubmoduleLinearMap48

@[expose] public section

open scoped BigOperators TensorProduct ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs6263
open AuxStruct26 aux_sym_3844
universe u

variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}

theorem aux_lem_23551 [Algebra.IsAlgebraic K K'] [Finite ι] [Finite κ] (t : Matrix κ ι K')
    (F₀ : IntermediateField K K') [FiniteDimensional K F₀] :
    ∃ (F : IntermediateField K K') (_ : FiniteDimensional K F) (s : Matrix κ ι F),
      F₀ ≤ F ∧ s.map F.val = t := by
  let E := IntermediateField.adjoin K (Set.range fun p : κ × ι => t p.1 p.2)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  refine ⟨F₀ ⊔ E, inferInstance, Matrix.of fun k i => ⟨t k i, (le_sup_right : E ≤ F₀ ⊔ E)
    (IntermediateField.subset_adjoin K _ ⟨(k, i), rfl⟩)⟩, le_sup_left, rfl⟩

def auxDef_6647 (M : AuxStruct26.{u} K) (S : Submodule K' (ι → K' ⊗[K] M.W)) : Prop :=
  ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n)
    (b : Module.Basis n K F) (X : M.Sub (ι × n)), AuxNs6438 b S X

theorem AuxNs6438.aux_sym_3575 {M : AuxStruct26.{u} K} {F : IntermediateField K K'} {n : Type} [Fintype n]
    [DecidableEq n] {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)}
    {X : M.Sub (ι × n)} (h : AuxNs6438 b S X) :
    auxDef_6647 M S := ⟨F, n, inferInstance, inferInstance, b, X, h⟩

variable {M : aux_sym_3844.{u} K} [Fintype ι] [Fintype κ]

theorem card_lem_2 {F n : Type} [Field F] [Algebra K F] [Fintype n] (b : Module.Basis n K F) :
    (0 : ℝ) < Fintype.card n :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr b.index_nonempty)

private theorem card_eq_of_intermediate_field_submodule_lem {S : Submodule K' (ι → K' ⊗[K] M.W)} {F E : IntermediateField K K'}
    {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {b : Module.Basis n K F}
    {c : Module.Basis m K E} {X : M.Sub (ι × n)} {Y : M.Sub (ι × m)} (hX : AuxNs6438 b S X)
    (hY : AuxNs6438 c S Y) : (Fintype.card m : ℝ) * aux_sym_6360 X = Fintype.card n * aux_sym_6360 Y := by
  have := Module.Finite.of_basis b
  have := Module.Finite.of_basis c
  have d := Module.finBasis K ↥(F ⊔ E)
  obtain ⟨Z, aux_sym_5944, e₁⟩ := hX.up (IntermediateField.inclusion le_sup_left) (fun _ => rfl) d
  obtain ⟨Z', hZ', e₂⟩ := hY.up (IntermediateField.inclusion le_sup_right) (fun _ => rfl) d
  cases aux_sym_5944.aux_eq_lem_79 hZ'
  refine mul_left_cancel₀ (card_lem_2 d).ne' ?_
  linear_combination (-(Fintype.card m : ℝ)) * e₁ + (Fintype.card n : ℝ) * e₂

theorem aux_lem_6750 (S : Submodule K' (ι → K' ⊗[K] M.W)) : ∃ r : ℝ,
    ∀ (F : IntermediateField K K') (n : Type) [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
      (X : M.Sub (ι × n)), AuxNs6438 b S X → aux_sym_6360 X = Fintype.card n * r := by
  by_cases hS : auxDef_6647 M.toAuxStruct26 S
  · obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
    refine ⟨aux_sym_6360 X₁ / Fintype.card n₁, fun F n _ _ b X h => ?_⟩
    rw [mul_div_assoc', eq_div_iff (card_lem_2 b₁).ne']
    linear_combination -card_eq_of_intermediate_field_submodule_lem h₁ h
  · exact ⟨0, fun F n _ _ b X h => (hS h.aux_sym_3575).elim⟩

def aux_sym_272 (S : Submodule K' (ι → K' ⊗[K] M.W)) : ℝ := (aux_lem_6750 S).choose

theorem AuxNs6438.aux_sym_9251 {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : AuxNs6438 b S X) :
    aux_sym_6360 X = Fintype.card n * aux_sym_272 S :=
  (aux_lem_6750 S).choose_spec F n b X h

private theorem submodule_lem_6 {M : AuxStruct26.{u} K} : auxDef_6647 M (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) :=
  (AuxNs6438.aux_decl_417 (M := M) (ι := ι) (Module.finBasis K (⊥ : IntermediateField K K'))).aux_sym_3575

variable [Algebra.IsAlgebraic K K']

theorem aux_lem_6477 {S : Submodule K' (ι → K' ⊗[K] M.W)} {T : Submodule K' (κ → K' ⊗[K] M.W)}
    (hS : auxDef_6647 M.toAuxStruct26 S) (hT : auxDef_6647 M.toAuxStruct26 T) (t : Matrix κ ι K') :
    ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n)
      (b : Module.Basis n K F) (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) (s : Matrix κ ι F),
      AuxNs6438 b S X ∧ AuxNs6438 b T Y ∧ s.map (algebraMap F K') = t := by
  obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
  obtain ⟨F₂, n₂, _, _, b₂, Y₁, h₂⟩ := hT
  have := Module.Finite.of_basis b₁
  have := Module.Finite.of_basis b₂
  obtain ⟨F, hF, s, hle, hs⟩ := aux_lem_23551 t (F₁ ⊔ F₂)
  have d := Module.finBasis K F
  obtain ⟨X, hX, -⟩ := h₁.up (IntermediateField.inclusion (le_sup_left.trans hle)) (fun _ => rfl) d
  obtain ⟨Y, hY, -⟩ := h₂.up (IntermediateField.inclusion (le_sup_right.trans hle)) (fun _ => rfl) d
  exact ⟨F, _, inferInstance, inferInstance, d, X, Y, s, hX, hY, hs⟩

omit [Algebra.IsAlgebraic K K'] in
theorem aux_lem_32681 {M : AuxStruct26.{u} K} (A : M.Sub ι) : auxDef_6647 M (aux_sym_10091 K' A.1) :=
  (AuxNs6438.aux_sym_10091 (Module.finBasis K (⊥ : IntermediateField K K')) A).aux_sym_3575

theorem aux_lem_30700 (M : aux_sym_3844.{u} K) : MatrixSubmoduleComapStruct K' (K' ⊗[K] M.W) fun _ => {S | auxDef_6647 M.toAuxStruct26 S} where
  bot_mem _ := submodule_lem_6
  inf_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := aux_lem_6477 (M := M) hA hB (0 : Matrix _ _ K')
    exact (hX.aux_decl_208 hY).aux_sym_3575
  sup_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := aux_lem_6477 (M := M) hA hB (0 : Matrix _ _ K')
    exact (hX.aux_decl_213 hY).aux_sym_3575
  map_mem t _ hA := by
    obtain ⟨F, n, _, _, b, X, Y, s, hX, -, rfl⟩ := aux_lem_6477 (M := M) hA submodule_lem_6 t
    exact (hX.map s).aux_sym_3575
  aux_sym_6550 t _ hB := by
    obtain ⟨F, n, _, _, b, X, Y, s, -, hY, rfl⟩ := aux_lem_6477 (M := M) submodule_lem_6 hB t
    exact (hY.aux_sym_254 s).aux_sym_3575

variable (K') in
def auxDef_9439 (M : aux_sym_3844.{u} K) : AuxStruct26.{u} K' :=
  AuxStruct26.aux_decl_157 (K' ⊗[K] M.W) (fun _ => {S | auxDef_6647 M.toAuxStruct26 S}) (aux_lem_30700 M)

theorem aux_le_lem_2785 {S T : (auxDef_9439 K' M).Sub ι} (h : S ≤ T) : aux_sym_272 (M := M) S.1 ≤ aux_sym_272 (M := M) T.1 := by
  obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := aux_lem_6477 (M := M) S.2 T.2 (0 : Matrix ι ι K')
  have h' := aux_sym_4351.monotone ((hX.aux_sym_85 hY).mp h)
  rw [hX.aux_sym_9251, hY.aux_sym_9251] at h'
  exact le_of_mul_le_mul_left h' (card_lem_2 b)

theorem of_matrix_lem_281 (t : Matrix κ ι K') (S : (auxDef_9439 K' M).Sub ι) (T : (auxDef_9439 K' M).Sub κ) :
    aux_sym_272 (M := M) (S.map t ⊔ T).1 - aux_sym_272 (M := M) T.1 =
      aux_sym_272 (M := M) S.1 - aux_sym_272 (M := M) (S ⊓ T.aux_sym_254 t).1 := by
  obtain ⟨F, n, _, _, b, X, Y, s, hX, hY, rfl⟩ := aux_lem_6477 (M := M) S.2 T.2 t
  have e₁ : aux_sym_6360 (M := M) (X.map (matrixDef_203 b s) ⊔ Y) =
      Fintype.card n * aux_sym_272 (M := M) (S.map (s.map (algebraMap F K')) ⊔ T).1 :=
    ((hX.map s).aux_decl_213 hY).aux_sym_9251
  have e₄ : aux_sym_6360 (M := M) (X ⊓ Y.aux_sym_254 (matrixDef_203 b s)) =
      Fintype.card n * aux_sym_272 (M := M) (S ⊓ T.aux_sym_254 (s.map (algebraMap F K'))).1 :=
    (hX.aux_decl_208 (hY.aux_sym_254 s)).aux_sym_9251
  have key := congrArg ENNReal.toReal (M.rel_map (matrixDef_203 b s) X Y)
  rw [aux_eq_lem_6490, aux_eq_lem_6490] at key
  simp only [AuxStruct315.rel, aux_eq_lem_4150,
    inf_eq_right.mpr (le_sup_right : Y ≤ X.map (matrixDef_203 b s) ⊔ Y)] at key
  refine mul_left_cancel₀ (card_lem_2 b).ne' ?_
  linear_combination -e₁ + hY.aux_sym_9251 + hX.aux_sym_9251 - e₄ + key

theorem ennreal_lem_3 (M : aux_sym_3844.{u} K) : MatrixEnnrealNnrealStruct (auxDef_9439 K' M)
    fun S T => ENNReal.ofReal (aux_sym_272 (M := M) S.1 - aux_sym_272 (M := M) (S ⊓ T).1) where
  aux_sym_7315 h := by simp only [inf_eq_left.mpr h, sub_self, ENNReal.ofReal_zero]
  fld_2898 A B := by simp only [← inf_assoc, inf_idem]
  rel_add hCB hBA := by
    simp only [inf_eq_right.mpr (hCB.trans hBA), inf_eq_right.mpr hBA, inf_eq_right.mpr hCB]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (aux_le_lem_2785 hBA)) (sub_nonneg.mpr (aux_le_lem_2785 hCB))]
    congr 1
    ring
  rel_map t A B := by
    simp only [inf_eq_right.mpr (le_sup_right : B ≤ A.map t ⊔ B)]
    rw [of_matrix_lem_281]

variable (K') in
def ennrealDef_2 (M : aux_sym_3844.{u} K) : AuxStruct318.{u} K' :=
  AuxStruct318.aux_decl_157 (auxDef_9439 K' M) (fun S T => ENNReal.ofReal (aux_sym_272 (M := M) S.1 - aux_sym_272 (M := M) (S ⊓ T).1))
    (ennreal_lem_3 M)

variable (K') in
def auxDef_8979 (M : aux_sym_3844.{u} K) (ι : Type) [Fintype ι] :
    BoundedLatticeHom (M.Sub ι) ((ennrealDef_2 K' M).toAuxStruct26.Sub ι) where
  toFun A := ⟨aux_sym_10091 K' A.1, aux_lem_32681 A⟩
  map_sup' A B := Subtype.ext (aux_eq_lem_7638 A B)
  map_inf' A B := Subtype.ext (aux_eq_lem_8856 A B)
  map_top' := Subtype.ext aux_eq_lem_13184
  map_bot' := Subtype.ext aux_eq_lem_5914

theorem alg_hom_eq_of_matrix_lem_29 (t : Matrix κ ι K) (A : M.Sub ι) :
    auxDef_8979 K' M κ (A.map t) = (auxDef_8979 K' M ι A).map (t.map (algebraMap K K')) :=
  Subtype.ext (alg_hom_eq_of_matrix_lem_2 t A)

theorem alg_hom_eq_of_matrix_lem_14 (t : Matrix κ ι K) (B : M.Sub κ) :
    auxDef_8979 K' M ι (B.aux_sym_254 t) = (auxDef_8979 K' M κ B).aux_sym_254 (t.map (algebraMap K K')) :=
  Subtype.ext (alg_hom_comap_eq_of_matrix_lem t B)

theorem card_eq_of_intermediate_field_lem {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F}
    {S : (ennrealDef_2 K' M).toAuxStruct26.Sub ι} {X : M.Sub (ι × n)} (h : AuxNs6438 b S.1 X) :
    Fintype.card n * ((ennrealDef_2 K' M).rel S ⊥).toReal = aux_sym_6360 X := by
  have d := Module.finBasis K (⊥ : IntermediateField K K')
  have h0 := (AuxNs6438.aux_decl_417 (M := M.toAuxStruct26) (ι := ι) (K' := K') d).aux_sym_9251
  rw [aux_eq_zero_lem_1398, zero_eq_mul] at h0
  replace h0 := h0.resolve_left (card_lem_2 d).ne'
  change _ * (ENNReal.ofReal (_ - aux_sym_272 (M := M) (S ⊓ ⊥).1)).toReal = _
  rw [inf_bot_eq, h.aux_sym_9251, ENNReal.toReal_ofReal] <;> erw [h0]
  · ring
  · exact sub_nonneg.mpr (h0.ge.trans (aux_le_lem_2785 bot_le))

theorem card_of_intermediate_field_matrix_lem {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    (b : Module.Basis n K F)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * ((ennrealDef_2 K' M).rel ((auxDef_8979 K' M ι A).map (t.map F.val)) ⊥).toReal =
      aux_sym_6360 (M := M) ((Sub.aux_decl_151 fun _ : n => A).map (matrixDef_203 b t)) :=
  card_eq_of_intermediate_field_lem ((AuxNs6438.aux_sym_10091 b A).map t)

theorem aux_eq_lem_12891 (A : M.Sub ι) : ((ennrealDef_2 K' M).rel (auxDef_8979 K' M ι A) ⊥).toReal = aux_sym_6360 A := by
  have b := Module.finBasis K (⊥ : IntermediateField K K')
  have h := card_eq_of_intermediate_field_lem (S := auxDef_8979 K' M ι A) (AuxNs6438.aux_sym_10091 b A)
  rw [sum_eq_lem_443, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (card_lem_2 b).ne' h

theorem matrix_eq_lem_55 (S : (ennrealDef_2 K' M).toAuxStruct26.Sub ι) :
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'), S = (auxDef_8979 K' M κ A).map t := by
  classical
  obtain ⟨F, n, _, _, b, X, h⟩ : auxDef_6647 M.toAuxStruct26 S.1 := S.2
  exact ⟨ι × n, inferInstance, X, (matrixDef_107 b ι).map (algebraMap F K'), Subtype.ext h.aux_eq_lem_6078⟩

theorem aux_ne_lem_71 (S T : (ennrealDef_2 K' M).toAuxStruct26.Sub ι) : (ennrealDef_2 K' M).rel S T ≠ ∞ :=
  ENNReal.ofReal_ne_top

end aux_sym_4249.AuxNs6263

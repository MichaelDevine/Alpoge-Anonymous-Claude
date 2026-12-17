module

public import Proofs.Matrix.MatrixSubmoduleLinearMap17

@[expose] public section

open scoped BigOperators TensorProduct ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs6263
open AuxStruct26 aux_sym_3844
universe u

variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}

theorem aux_lem_23551 [Algebra.IsAlgebraic K K'] [Finite ι] [Finite κ] (t : Matrix κ ι K')
    (F₀ : IntermediateField K K') [FiniteDimensional K F₀] :
    ∃ (F : IntermediateField K K') (_ : FiniteDimensional K F) (s : Matrix κ ι F), F₀ ≤ F ∧ s.map F.val = t := by
  let T : Set K' := Set.range fun p : κ × ι => t p.1 p.2
  have : FiniteDimensional K (IntermediateField.adjoin K T) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have mem : ∀ k i, t k i ∈ F₀ ⊔ IntermediateField.adjoin K T := fun k i =>
    (le_sup_right : _ ≤ F₀ ⊔ _) (IntermediateField.subset_adjoin K T ⟨(k, i), rfl⟩)
  exact ⟨F₀ ⊔ .adjoin K T, inferInstance, Matrix.of fun k i => ⟨t k i, mem k i⟩, le_sup_left, rfl⟩

def auxDef_6647 (M : AuxStruct26.{u} K) (S : Submodule K' (ι → K' ⊗[K] M.W)) : Prop :=
  ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n) (b : Module.Basis n K F)
    (X : M.Sub (ι × n)), AuxNs6438 b S X

theorem AuxNs6438.aux_sym_3575 {M : AuxStruct26.{u} K} {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : AuxNs6438 b S X) :
    auxDef_6647 M S := ⟨F, n, _, inferInstance, b, X, h⟩

variable {M : aux_sym_3844.{u} K} [Fintype ι] [Fintype κ]

theorem card_lem_2 {F n : Type} [Field F] [Algebra K F] [Fintype n] (b : Module.Basis n K F) :
    (0 : ℝ) < Fintype.card n := by
  have := b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem aux_lem_6750 (S : Submodule K' (ι → K' ⊗[K] M.W)) : ∃ r : ℝ,
    ∀ (F : IntermediateField K K') (n : Type) [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
      (X : M.Sub (ι × n)), AuxNs6438 b S X → aux_sym_6360 X = Fintype.card n * r := by
  by_cases hS : auxDef_6647 M.toAuxStruct26 S
  swap
  · exact ⟨0, fun _ _ _ _ _ _ h => (hS h.aux_sym_3575).elim⟩
  obtain ⟨F₀, n₀, _, _, b₀, X₀, h₀⟩ := hS
  refine ⟨aux_sym_6360 (M := M) X₀ / Fintype.card n₀, fun F n _ _ b X h => ?_⟩
  have : FiniteDimensional K F₀ := .of_basis b₀
  have : FiniteDimensional K F := .of_basis b
  let c := Module.finBasis K (F₀ ⊔ F : IntermediateField K K')
  obtain ⟨Y₀, k₀, e₀⟩ := h₀.up (IntermediateField.inclusion le_sup_left) (fun _ => rfl) c
  obtain ⟨Y, k, e⟩ := h.up (IntermediateField.inclusion le_sup_right) (fun _ => rfl) c
  cases k₀.aux_eq_lem_79 k
  have := card_lem_2 b₀
  rw [← mul_div_assoc, eq_div_iff this.ne']
  refine mul_left_cancel₀ (card_lem_2 c).ne' ?_
  linear_combination Fintype.card n * e₀ - Fintype.card n₀ * e

def aux_sym_272 (S : Submodule K' (ι → K' ⊗[K] M.W)) : ℝ := (aux_lem_6750 S).choose

theorem AuxNs6438.aux_sym_9251 {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : AuxNs6438 b S X) :
    aux_sym_6360 X = Fintype.card n * aux_sym_272 S := (aux_lem_6750 S).choose_spec F n b X h

variable [Algebra.IsAlgebraic K K']

theorem aux_lem_6477 {S : Submodule K' (ι → K' ⊗[K] M.W)} {T : Submodule K' (κ → K' ⊗[K] M.W)}
    (hS : auxDef_6647 M.toAuxStruct26 S) (hT : auxDef_6647 M.toAuxStruct26 T) (t : Matrix κ ι K') :
    ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n) (b : Module.Basis n K F)
      (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) (s : Matrix κ ι F),
      AuxNs6438 b S X ∧ AuxNs6438 b T Y ∧ s.map (algebraMap F K') = t := by
  obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
  obtain ⟨F₂, n₂, _, _, b₂, X₂, h₂⟩ := hT
  have : FiniteDimensional K F₁ := .of_basis b₁
  have : FiniteDimensional K F₂ := .of_basis b₂
  obtain ⟨F, _, s, le, e⟩ := aux_lem_23551 t (F₁ ⊔ F₂)
  let c := Module.finBasis K F
  obtain ⟨X, hX, -⟩ := h₁.up (IntermediateField.inclusion (le_sup_left.trans le)) (fun _ => rfl) c
  obtain ⟨Y, hY, -⟩ := h₂.up (IntermediateField.inclusion (le_sup_right.trans le)) (fun _ => rfl) c
  exact ⟨F, _, _, inferInstance, c, X, Y, s, hX, hY, e⟩

omit [Algebra.IsAlgebraic K K'] in
theorem aux_lem_32681 {M : AuxStruct26.{u} K} (A : M.Sub ι) : auxDef_6647 M (aux_sym_10091 K' A.1) :=
  (AuxNs6438.aux_sym_10091 (Module.finBasis K (⊥ : IntermediateField K K')) A).aux_sym_3575

theorem aux_lem_30700 (M : aux_sym_3844.{u} K) : MatrixSubmoduleComapStruct K' (K' ⊗[K] M.W) fun _ => {S | auxDef_6647 M.toAuxStruct26 S} where
  bot_mem _ _ := (AuxNs6438.aux_decl_417 (Module.finBasis K (⊥ : IntermediateField K K'))).aux_sym_3575
  inf_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := aux_lem_6477 hA hB 0
    exact (hX.aux_decl_208 hY).aux_sym_3575
  sup_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := aux_lem_6477 hA hB 0
    exact (hX.aux_decl_213 hY).aux_sym_3575
  map_mem t _ hA := by
    obtain ⟨F, n, _, _, b, X, -, s, hX, -, rfl⟩ := aux_lem_6477 hA (aux_lem_32681 ⊥) t
    exact (hX.map s).aux_sym_3575
  aux_sym_6550 t _ hB := by
    obtain ⟨F, n, _, _, b, -, Y, s, -, hY, rfl⟩ := aux_lem_6477 (aux_lem_32681 ⊥) hB t
    exact (hY.aux_sym_254 s).aux_sym_3575

variable (K') in
def auxDef_9439 (M : aux_sym_3844.{u} K) : AuxStruct26.{u} K' := AuxStruct26.aux_decl_157 (K' ⊗[K] M.W) (fun _ => {S | auxDef_6647 M.toAuxStruct26 S}) (aux_lem_30700 M)

theorem aux_le_lem_2785 {S T : (auxDef_9439 K' M).Sub ι} (h : S ≤ T) : aux_sym_272 (M := M) S.1 ≤ aux_sym_272 (M := M) T.1 := by
  obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := aux_lem_6477 S.2 T.2 0
  have := aux_le_lem_1915 ((hX.aux_sym_85 hY).1 h)
  rw [hX.aux_sym_9251, hY.aux_sym_9251] at this
  exact le_of_mul_le_mul_left this (card_lem_2 b)

theorem of_matrix_lem_281 (t : Matrix κ ι K') (S : (auxDef_9439 K' M).Sub ι) (T : (auxDef_9439 K' M).Sub κ) :
    aux_sym_272 (M := M) (S.map t ⊔ T).1 - aux_sym_272 (M := M) T.1 = aux_sym_272 (M := M) S.1 - aux_sym_272 (M := M) (S ⊓ T.aux_sym_254 t).1 := by
  obtain ⟨F, n, _, _, b, X, Y, s, hX, hY, rfl⟩ := aux_lem_6477 S.2 T.2 t
  have e := congrArg ENNReal.toReal (M.rel_map (matrixDef_203 b s) X Y)
  rw [aux_eq_lem_7888 le_sup_right, ← M.fld_2898, aux_eq_lem_7888 inf_le_left, ((hX.map s).aux_decl_213 hY).aux_sym_9251,
    (hX.aux_decl_208 (hY.aux_sym_254 s)).aux_sym_9251, hX.aux_sym_9251, hY.aux_sym_9251, ← mul_sub, ← mul_sub] at e
  exact mul_left_cancel₀ (card_lem_2 b).ne' e

theorem ennreal_lem_3 (M : aux_sym_3844.{u} K) : MatrixEnnrealNnrealStruct (auxDef_9439 K' M)
    fun S T => ENNReal.ofReal (aux_sym_272 (M := M) S.1 - aux_sym_272 (M := M) (S ⊓ T).1) where
  aux_sym_7315 h := by rw [inf_eq_left.2 h, sub_self, ENNReal.ofReal_zero]
  fld_2898 A B := by rw [← inf_assoc, inf_idem]
  rel_add h h' := by
    rw [inf_eq_right.2 h, inf_eq_right.2 h', inf_eq_right.2 (h.trans h'),
      ← ENNReal.ofReal_add (sub_nonneg.2 (aux_le_lem_2785 h')) (sub_nonneg.2 (aux_le_lem_2785 h)), sub_add_sub_cancel]
  rel_map t A B := by rw [inf_eq_right.2 le_sup_right, of_matrix_lem_281]

variable (K') in
def ennrealDef_2 (M : aux_sym_3844.{u} K) : AuxStruct318.{u} K' :=
  AuxStruct318.aux_decl_157 (auxDef_9439 K' M) (fun S T => ENNReal.ofReal (aux_sym_272 (M := M) S.1 - aux_sym_272 (M := M) (S ⊓ T).1)) (ennreal_lem_3 M)

variable (K') in
def auxDef_8979 (M : aux_sym_3844.{u} K) (ι : Type) [Fintype ι] : BoundedLatticeHom (M.Sub ι) ((ennrealDef_2 K' M).toAuxStruct26.Sub ι) where
  toFun A := ⟨aux_sym_10091 K' A.1, aux_lem_32681 A⟩
  map_sup' A B := Subtype.ext (aux_eq_lem_7638 A B)
  map_inf' A B := Subtype.ext (aux_eq_lem_8856 A B)
  map_top' := Subtype.ext (aux_eq_lem_13184 (M := M.toAuxStruct26))
  map_bot' := Subtype.ext (aux_eq_lem_5914 (M := M.toAuxStruct26))

theorem alg_hom_eq_of_matrix_lem_29 (t : Matrix κ ι K) (A : M.Sub ι) :
    auxDef_8979 K' M κ (A.map t) = (auxDef_8979 K' M ι A).map (t.map (algebraMap K K')) := Subtype.ext (alg_hom_eq_of_matrix_lem_2 t A)

theorem alg_hom_eq_of_matrix_lem_14 (t : Matrix κ ι K) (B : M.Sub κ) :
    auxDef_8979 K' M ι (B.aux_sym_254 t) = (auxDef_8979 K' M κ B).aux_sym_254 (t.map (algebraMap K K')) := Subtype.ext (alg_hom_comap_eq_of_matrix_lem t B)

theorem card_eq_of_intermediate_field_lem {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] {b : Module.Basis n K F}
    {S : (ennrealDef_2 K' M).toAuxStruct26.Sub ι} {X : M.Sub (ι × n)} (h : AuxNs6438 b S.1 X) :
    Fintype.card n * ((ennrealDef_2 K' M).rel S ⊥).toReal = aux_sym_6360 X := by
  have h₀ : aux_sym_272 (M := M) (⊥ : (auxDef_9439 K' M).Sub ι).1 = 0 :=
    (mul_eq_zero.1 ((AuxNs6438.aux_decl_417 b).aux_sym_9251.symm.trans aux_eq_zero_lem_1398)).resolve_left (card_lem_2 b).ne'
  have h₁ : aux_sym_272 (M := M) (⊥ : (auxDef_9439 K' M).Sub ι).1 ≤ aux_sym_272 (M := M) S.1 := aux_le_lem_2785 (bot_le (a := S))
  rw [h.aux_sym_9251]
  change _ * (ENNReal.ofReal (aux_sym_272 (M := M) S.1 - aux_sym_272 (M := M) (S ⊓ ⊥).1)).toReal = _
  rw [inf_bot_eq]
  exact congrArg _ ((ENNReal.toReal_ofReal (sub_nonneg.2 h₁)).trans (by rw [h₀, sub_zero]))

theorem card_of_intermediate_field_matrix_lem {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * ((ennrealDef_2 K' M).rel ((auxDef_8979 K' M ι A).map (t.map F.val)) ⊥).toReal =
      aux_sym_6360 (M := M) ((Sub.aux_decl_151 fun _ : n => A).map (matrixDef_203 b t)) := card_eq_of_intermediate_field_lem ((AuxNs6438.aux_sym_10091 b A).map t)

theorem aux_eq_lem_12891 (A : M.Sub ι) : ((ennrealDef_2 K' M).rel (auxDef_8979 K' M ι A) ⊥).toReal = aux_sym_6360 A := by
  let b := Module.finBasis K (⊥ : IntermediateField K K')
  refine mul_left_cancel₀ (card_lem_2 b).ne' ?_
  rw [card_eq_of_intermediate_field_lem (S := auxDef_8979 K' M ι A) (AuxNs6438.aux_sym_10091 b A), sum_eq_lem_443]
  simp

theorem matrix_eq_lem_55 (S : (ennrealDef_2 K' M).toAuxStruct26.Sub ι) :
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'), S = (auxDef_8979 K' M κ A).map t := by
  classical
  obtain ⟨F, n, _, _, b, X, h⟩ := S.2
  exact ⟨ι × n, inferInstance, X, _, Subtype.ext h.aux_eq_lem_6078⟩

theorem aux_ne_lem_71 (S T : (ennrealDef_2 K' M).toAuxStruct26.Sub ι) : (ennrealDef_2 K' M).rel S T ≠ ∞ := ENNReal.ofReal_ne_top

end aux_sym_4249.AuxNs6263

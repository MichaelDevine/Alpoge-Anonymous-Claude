module

public import Proofs.Measure.MeasureMatrixSubmoduleIff

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs467
open AuxStruct26 Function
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

structure AuxNs2811 (M : AuxStruct26.{u} R) (F : Type u) [AddCommGroup F] [Module R F] where
  ψ : ∀ {ι : Type}, M.Sub ι → Submodule R (ι → F)
  fld_1785 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), ψ (A ⊓ B) = ψ A ⊓ ψ B
  matrix_fld_18 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ), ψ (B.aux_sym_254 t) = (ψ B).comap (aux_sym_47 F t)
  matrix_fld_11 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    ψ (A.map t) ≤ (ψ A).map (aux_sym_47 F t) ⊔ ψ (⊥ : M.Sub κ)

namespace AuxNs2811
variable {M : AuxStruct26.{u} R} {F : Type u} [AddCommGroup F] [Module R F] (P : AuxNs2811 M F)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_le_lem_5304 {A B : M.Sub ι} (h : A ≤ B) : P.ψ A ≤ P.ψ B := by
  rw [← inf_eq_left, ← P.fld_1785, inf_eq_left.2 h]

theorem aux_eq_lem_14069 : P.ψ (⊤ : M.Sub ι) = ⊤ := by
  rw [← Sub.matrix_eq_lem (κ := ι) ⊥, P.matrix_fld_18, matrix_eq_zero_lem_16, Submodule.comap_zero]

def aux_decl_255 : Submodule R F := (P.ψ (⊥ : M.Sub Unit)).comap (LinearMap.pi fun _ => LinearMap.id)

theorem aux_iff_lem_1404 {v : ι → F} : v ∈ P.ψ (⊥ : M.Sub ι) ↔ ∀ i, v i ∈ P.aux_decl_255 := by
  rw [← Sub.aux_eq_lem_4696, Sub.aux_lem_486,
    Finset.apply_inf_eq_inf_comp (fun A : M.Sub ι => P.ψ A) P.fld_1785 P.aux_eq_lem_14069, Submodule.mem_finsetInf]
  simp only [Finset.mem_univ, forall_const, comp_apply, P.matrix_fld_18, Submodule.mem_comap, aux_eq_lem_8387]
  rfl

abbrev W : Type u := F ⧸ P.aux_decl_255

def q (α : Type) : (α → F) →ₗ[R] (α → P.W) := P.aux_decl_255.mkQ.compLeft α

theorem aux_surjective_lem_30 (α : Type) : Surjective (P.q α) := fun w => by
  choose v aux_sym_6589 using fun i => P.aux_decl_255.mkQ_surjective (w i)
  exact ⟨v, funext aux_sym_6589⟩

theorem linear_map_eq_lem_5 : LinearMap.ker (P.q ι) = P.ψ (⊥ : M.Sub ι) := by
  ext v
  rw [aux_iff_lem_1404, LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun i => Submodule.Quotient.mk_eq_zero _

theorem aux_eq_lem_6306 (t : Matrix κ ι R) (v : ι → F) : P.q κ (aux_sym_47 F t v) = aux_sym_47 P.W t (P.q ι v) := by
  funext k
  change P.aux_decl_255.mkQ (aux_sym_47 F t v k) = _
  simp only [aux_sym_9294, map_sum, map_smul]
  rfl

def φ {α : Type} (A : M.Sub α) : Submodule R (α → P.W) := (P.ψ A).map (P.q α)

theorem comap_eq_lem_48 (A : M.Sub ι) : (P.φ A).comap (P.q ι) = P.ψ A := by
  rw [φ, Submodule.comap_map_eq, linear_map_eq_lem_5, sup_eq_left.2 (P.aux_le_lem_5304 bot_le)]

theorem aux_iff_lem_401 {A : M.Sub ι} {v : ι → F} : P.q ι v ∈ P.φ A ↔ v ∈ P.ψ A := by
  rw [← comap_eq_lem_48, Submodule.mem_comap]

theorem aux_iff_lem_1357 {A B : M.Sub ι} : P.φ A ≤ P.φ B ↔ P.ψ A ≤ P.ψ B := by
  rw [φ, Submodule.map_le_iff_le_comap, comap_eq_lem_48]

theorem aux_eq_lem_13339 : P.φ (⊥ : M.Sub ι) = ⊥ := by
  rw [φ, ← linear_map_eq_lem_5, eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot]

theorem aux_eq_lem_13535 : P.φ (⊤ : M.Sub ι) = ⊤ := by
  rw [φ, aux_eq_lem_14069, Submodule.map_top, LinearMap.range_eq_top.2 (P.aux_surjective_lem_30 ι)]

theorem aux_sym_6433 (A B : M.Sub ι) : P.φ (A ⊓ B) = P.φ A ⊓ P.φ B := by
  ext w
  obtain ⟨v, rfl⟩ := P.aux_surjective_lem_30 ι w
  simp only [Submodule.mem_inf, aux_iff_lem_401, P.fld_1785]

theorem aux_sym_5067 (t : Matrix κ ι R) (B : M.Sub κ) : P.φ (B.aux_sym_254 t) = (P.φ B).comap (aux_sym_47 P.W t) := by
  ext w
  obtain ⟨v, rfl⟩ := P.aux_surjective_lem_30 ι w
  simp only [Submodule.mem_comap, ← aux_eq_lem_6306, aux_iff_lem_401, P.matrix_fld_18]

theorem aux_sym_7710 (t : Matrix κ ι R) (A : M.Sub ι) : P.φ (A.map t) = (P.φ A).map (aux_sym_47 P.W t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, aux_sym_6589, rfl⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 (P.matrix_fld_11 t A aux_sym_6589)
    rw [← linear_map_eq_lem_5, LinearMap.mem_ker] at hz
    exact ⟨P.q ι a, P.aux_iff_lem_401.2 ha, by rw [map_add, hz, add_zero, aux_eq_lem_6306]⟩
  · rw [Submodule.map_le_iff_le_comap, ← aux_sym_5067, aux_iff_lem_1357]
    exact P.aux_le_lem_5304 (Sub.iff_of_matrix_lem_7.1 le_rfl)

theorem _root_.aux_sym_4249.AuxNs467.matrix_eq_of_submodule_lem {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι]
    (A B : Submodule R (ι → W)) : A ⊔ B = (aux_sym_6126 A B).map (aux_sym_47 W (Matrix.fromCols (1 : Matrix ι ι R) 1)) := by
  ext x
  simp only [Submodule.mem_sup, Submodule.mem_map, aux_sym_573, aux_sym_324, iff_of_submodule_lem_21]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨y, ⟨ha, hb⟩, rfl⟩
    exact ⟨_, ha, _, hb, rfl⟩

theorem aux_sym_9167 (A B : M.Sub ι) : P.φ (A ⊔ B) = P.φ A ⊔ P.φ B := by
  classical
  have e : A ⊔ B = (A.aux_sym_6126 B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) := Subtype.ext (matrix_eq_of_submodule_lem A.1 B.1)
  rw [e, aux_sym_7710, Sub.aux_eq_lem_12568, aux_sym_6433, aux_sym_5067, aux_sym_5067, matrix_eq_of_submodule_lem, linear_map_eq_lem_49, linear_map_eq_lem_49, aux_sym_6126]

theorem aux_lem_21384 : MatrixSubmoduleComapStruct R P.W fun α => Set.range fun A : M.Sub α => P.φ A where
  bot_mem _ _ := ⟨⊥, P.aux_eq_lem_13339⟩
  inf_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊓ B, P.aux_sym_6433 A B⟩
  sup_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊔ B, P.aux_sym_9167 A B⟩
  map_mem := by rintro ι κ _ _ t _ ⟨A, rfl⟩; exact ⟨A.map t, P.aux_sym_7710 t A⟩
  aux_sym_6550 := by rintro ι κ _ _ t _ ⟨B, rfl⟩; exact ⟨B.aux_sym_254 t, P.aux_sym_5067 t B⟩

def aux_decl_200 : AuxStruct26.{u} R := AuxStruct26.aux_decl_157 P.W _ P.aux_lem_21384

def hom : M.Hom P.aux_decl_200 where
  app _ _ :=
    { toFun A := ⟨P.φ A, A, rfl⟩
      map_sup' A B := Subtype.ext (P.aux_sym_9167 A B)
      map_inf' A B := Subtype.ext (P.aux_sym_6433 A B)
      map_top' := Subtype.ext P.aux_eq_lem_13535
      map_bot' := Subtype.ext P.aux_eq_lem_13339 }
  aux_sym_2216 t A := Subtype.ext (P.aux_sym_7710 t A)
  matrix_fld_24 t B := Subtype.ext (P.aux_sym_5067 t B)

theorem aux_surjective_lem_3 : Surjective (P.hom.app ι) := fun ⟨_, A, e⟩ => ⟨A, Subtype.ext e⟩

theorem aux_iff_lem_1811 {A B : M.Sub ι} : P.hom.app ι A ≤ P.hom.app ι B ↔ P.ψ A ≤ P.ψ B := P.aux_iff_lem_1357

end AuxNs2811
end aux_sym_4249.AuxNs467

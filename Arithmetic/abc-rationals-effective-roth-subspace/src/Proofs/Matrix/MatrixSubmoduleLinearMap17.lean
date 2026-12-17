module

public import Proofs.Matrix.MatrixSubmoduleLinearMap12

@[expose] public section

open scoped BigOperators TensorProduct
noncomputable section
namespace aux_sym_4249.AuxNs6263
open AuxStruct26
universe u
set_option linter.unusedSectionVars false

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F] [Algebra F K']
  [IsScalarTower K F K'] {n ι κ : Type} [Fintype n] [DecidableEq n] [Fintype ι] [Fintype κ]

def aux_sym_10091 (K' : Type) [Field K'] [Algebra K K'] {W : Type u} [AddCommGroup W] [Module K W]
    (A : Submodule K (ι → W)) : Submodule K' (ι → K' ⊗[K] W) where
  carrier := {y | ∀ l : K' →ₗ[K] K, (fun i => aux_sym_271 l (y i)) ∈ A}
  add_mem' ha hb l := by simp only [Pi.add_apply, map_add]; exact A.add_mem (ha l) (hb l)
  zero_mem' l := by simp only [Pi.zero_apply, map_zero]; exact A.zero_mem
  smul_mem' c y hy l := by simpa only [Pi.smul_apply, aux_eq_lem_9751] using hy _

omit [Fintype ι] in
theorem mem_of_submodule_lem_57 {W : Type u} [AddCommGroup W] [Module K W] {A : Submodule K (ι → W)} {x : ι → W} (hx : x ∈ A) :
    aux_sym_62 K' x ∈ aux_sym_10091 K' A := fun l => by simp only [aux_sym_62, eq_of_linear_map_lem_6]; exact A.smul_mem (l 1) hx

structure AuxNs6438 {M : AuxStruct26.{u} K} (b : Module.Basis n K F) (S : Submodule K' (ι → K' ⊗[K] M.W))
    (X : M.Sub (ι × n)) : Prop where
  aux_sym_443 : ∀ x ∈ X.1, inj K' b x ∈ S
  ret_mem : ∀ y ∈ S, ∀ π : K' →ₗ[F] F, aux_sym_2932 b π y ∈ X.1

namespace AuxNs6438
section PP
variable {M : AuxStruct26.{u} K} {b : Module.Basis n K F} {S S' : Submodule K' (ι → K' ⊗[K] M.W)} {X X' : M.Sub (ι × n)}
  {T : Submodule K' (κ → K' ⊗[K] M.W)} {Y : M.Sub (κ × n)}

theorem aux_sym_85 (h : AuxNs6438 b S X) (h' : AuxNs6438 b S' X') : S ≤ S' ↔ X ≤ X' := by
  refine ⟨fun l x hx => ?_, fun l y hy => mem_of_submodule_linear_map_lem b fun π => h'.aux_sym_443 _ (l (h.ret_mem y hy π))⟩
  obtain ⟨π, hπ⟩ := linear_map_eq_lem_33 F K'
  rw [← aux_eq_lem_16561 b π hπ x]
  exact h'.ret_mem _ (l (h.aux_sym_443 x hx)) π

theorem aux_eq_lem_228 (h : AuxNs6438 b S X) (h' : AuxNs6438 b S' X) : S = S' :=
  le_antisymm ((h.aux_sym_85 h').2 le_rfl) ((h'.aux_sym_85 h).2 le_rfl)

theorem aux_eq_lem_79 (h : AuxNs6438 b S X) (h' : AuxNs6438 b S X') : X = X' :=
  le_antisymm ((h.aux_sym_85 h').1 le_rfl) ((h'.aux_sym_85 h).1 le_rfl)

theorem aux_decl_417 (b : Module.Basis n K F) : AuxNs6438 b (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) ⊥ :=
  ⟨fun x hx => by rw [Sub.aux_sym_334.1 hx, aux_eq_zero_lem_450]; exact zero_mem _,
    fun y hy π => by rw [(Submodule.mem_bot _).1 hy, aux_eq_zero_lem_1301]; exact zero_mem _⟩

theorem aux_decl_208 (h : AuxNs6438 b S X) (h' : AuxNs6438 b S' X') : AuxNs6438 b (S ⊓ S') (X ⊓ X') :=
  ⟨fun x hx => ⟨h.aux_sym_443 x hx.1, h'.aux_sym_443 x hx.2⟩, fun y hy π => ⟨h.ret_mem y hy.1 π, h'.ret_mem y hy.2 π⟩⟩

theorem aux_decl_213 (h : AuxNs6438 b S X) (h' : AuxNs6438 b S' X') : AuxNs6438 b (S ⊔ S') (X ⊔ X') := by
  refine ⟨fun x hx => ?_, fun y hy π => ?_⟩
  · obtain ⟨a, ha, a', ha', rfl⟩ := Sub.aux_iff_lem_4.1 hx
    rw [aux_lem_18421]
    exact Submodule.add_mem_sup (h.aux_sym_443 a ha) (h'.aux_sym_443 a' ha')
  · obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hy
    rw [aux_eq_lem_6036]
    exact Submodule.add_mem_sup (h.ret_mem a ha π) (h'.ret_mem a' ha' π)

theorem map (h : AuxNs6438 b S X) (t : Matrix κ ι F) :
    AuxNs6438 b (S.map (aux_sym_47 _ (t.map (algebraMap F K')))) (X.map (matrixDef_203 b t)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, h.aux_sym_443 x hx, (alg_hom_eq_of_matrix_lem_21 b t x).symm⟩
  · rintro _ ⟨y, hy, rfl⟩ π
    exact ⟨_, h.ret_mem y hy π, (alg_hom_eq_of_matrix_lem_9 b π t y).symm⟩

theorem aux_sym_254 (h : AuxNs6438 b T Y) (t : Matrix κ ι F) :
    AuxNs6438 b (T.comap (aux_sym_47 _ (t.map (algebraMap F K')))) (Y.aux_sym_254 (matrixDef_203 b t)) :=
  ⟨fun x hx => by rw [Submodule.mem_comap, ← alg_hom_eq_of_matrix_lem_21]; exact h.aux_sym_443 _ hx,
    fun y hy π => by rw [Sub.iff_of_matrix_lem, ← alg_hom_eq_of_matrix_lem_9]; exact h.ret_mem _ hy π⟩

theorem aux_sym_10091 (b : Module.Basis n K F) (A : M.Sub ι) : AuxNs6438 b (aux_sym_10091 K' A.1) (Sub.aux_decl_151 fun _ : n => A) := by
  refine ⟨fun x hx => ?_, fun y hy π => Sub.aux_sym_46.2 fun l => hy (aux_sym_198 b π l)⟩
  rw [alg_hom_sum_eq_lem_3]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (mem_of_submodule_lem_57 (Sub.aux_sym_46.1 hx l))

theorem aux_eq_lem_6078 [DecidableEq ι] (h : AuxNs6438 b S X) :
    S = (AuxNs6263.aux_sym_10091 K' X.1).map (aux_sym_47 _ ((matrixDef_107 b ι).map (algebraMap F K'))) := by
  refine le_antisymm (fun y hy => mem_of_submodule_linear_map_lem b fun π => ?_) ?_
  · exact Submodule.mem_map.2 ⟨_, mem_of_submodule_lem_57 (h.ret_mem y hy π), alg_hom_eq_lem_368 b _⟩
  · rw [Submodule.map_le_iff_le_comap]
    refine fun y hy => mem_of_submodule_linear_map_lem b fun π => ?_
    rw [alg_hom_sum_eq_lem_3]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [Submodule.mem_comap, alg_hom_eq_lem_368]
    exact h.aux_sym_443 _ (hy (aux_sym_198 b π l))
end PP

theorem up {M : aux_sym_3844.{u} K} {E m : Type} [Field E] [Algebra K E] [Algebra E K'] [IsScalarTower K E K'] [Fintype m]
    [DecidableEq m] {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)}
    (h : AuxNs6438 b S X) (φ : F →ₐ[K] E) (hφ : ∀ s, algebraMap E K' (φ s) = algebraMap F K' s)
    (c : Module.Basis m K E) :
    ∃ Y : M.Sub (ι × m), AuxNs6438 c S Y ∧ Fintype.card n * aux_sym_3844.aux_sym_6360 Y = Fintype.card m * aux_sym_3844.aux_sym_6360 X := by
  classical
  have hX : (Sub.aux_decl_151 fun _ : n => X).map (matrixDef_203 b (matrixDef_107 b ι)) = X :=
    ((aux_sym_10091 b X).map (matrixDef_107 b ι)).aux_eq_lem_79 (by rwa [← h.aux_eq_lem_6078])
  have e : ((matrixDef_107 b ι).map φ).map (algebraMap E K') = (matrixDef_107 b ι).map (algebraMap F K') :=
    Matrix.ext fun _ _ => hφ _
  have hY := (aux_sym_10091 (K' := K') c X).map ((matrixDef_107 b ι).map φ)
  rw [e, ← h.aux_eq_lem_6078] at hY
  exact ⟨_, hY, by rw [card_of_matrix_alg_hom_lem φ b c, hX]⟩
end AuxNs6438

section aux_sym_7990
variable {M : AuxStruct26.{u} K}

theorem aux_eq_lem_8856 (A B : M.Sub ι) : aux_sym_10091 K' (A ⊓ B).1 = aux_sym_10091 K' A.1 ⊓ aux_sym_10091 K' B.1 :=
  Submodule.ext fun _ => forall_and

theorem aux_eq_lem_13184 : aux_sym_10091 K' (⊤ : M.Sub ι).1 = ⊤ := top_unique fun _ _ _ => trivial

theorem aux_eq_lem_5914 : aux_sym_10091 K' (⊥ : M.Sub ι).1 = ⊥ := by
  have h := AuxNs6438.aux_sym_10091 (K' := K') (.singleton Unit K) (⊥ : M.Sub ι)
  rw [Sub.aux_eq_lem_14133] at h
  exact h.aux_eq_lem_228 (.aux_decl_417 _)

theorem aux_eq_lem_7638 (A B : M.Sub ι) : aux_sym_10091 K' (A ⊔ B).1 = aux_sym_10091 K' A.1 ⊔ aux_sym_10091 K' B.1 := by
  have h := AuxNs6438.aux_sym_10091 (K' := K') (.singleton Unit K) (A ⊔ B)
  rw [Sub.aux_eq_lem_14642] at h
  exact h.aux_eq_lem_228 ((AuxNs6438.aux_sym_10091 _ A).aux_decl_213 (.aux_sym_10091 _ B))

theorem alg_hom_eq_of_matrix_lem_2 (t : Matrix κ ι K) (A : M.Sub ι) :
    aux_sym_10091 K' (A.map t).1 = (aux_sym_10091 K' A.1).map (aux_sym_47 _ (t.map (algebraMap K K'))) := by
  have h := (AuxNs6438.aux_sym_10091 (K' := K') (.singleton Unit K) A).map (t.map (algebraMap K K))
  rw [matrix_alg_hom_eq_lem, aux_eq_lem_1473] at h
  exact (AuxNs6438.aux_sym_10091 _ _).aux_eq_lem_228 h

theorem alg_hom_comap_eq_of_matrix_lem (t : Matrix κ ι K) (B : M.Sub κ) :
    aux_sym_10091 K' (B.aux_sym_254 t).1 = (aux_sym_10091 K' B.1).comap (aux_sym_47 _ (t.map (algebraMap K K'))) := by
  refine Submodule.ext fun y => forall_congr' fun l => iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_))
  simp [aux_sym_9294]
end aux_sym_7990

end aux_sym_4249.AuxNs6263

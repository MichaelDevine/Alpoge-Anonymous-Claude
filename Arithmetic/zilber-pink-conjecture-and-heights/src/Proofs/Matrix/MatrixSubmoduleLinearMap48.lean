module

public import Proofs.Matrix.MatrixSubmoduleLinearMap46

@[expose] public section

open scoped BigOperators TensorProduct
noncomputable section
namespace aux_sym_4249.AuxNs6263
open AuxStruct26
universe u

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F]
  [Algebra F K'] [IsScalarTower K F K'] {n ι κ : Type} [Fintype n] [DecidableEq n] [Fintype ι]
  [Fintype κ]

def aux_sym_10091 (K' : Type) [Field K'] [Algebra K K'] {W : Type u} [AddCommGroup W] [Module K W]
    (A : Submodule K (ι → W)) : Submodule K' (ι → K' ⊗[K] W) where
  carrier := {y | ∀ l : K' →ₗ[K] K, (fun i => aux_sym_271 l (y i)) ∈ A}
  add_mem' ha hb l := by simpa only [Pi.add_def, map_add] using A.add_mem (ha l) (hb l)
  zero_mem' l := by simpa only [Pi.zero_def, map_zero] using A.zero_mem
  smul_mem' c y hy l := by
    simpa only [Pi.smul_apply, aux_eq_lem_9751] using hy (l ∘ₗ LinearMap.mulLeft K c)

omit [Fintype ι] in
theorem mem_of_submodule_lem_57 {W : Type u} [AddCommGroup W] [Module K W] {A : Submodule K (ι → W)}
    {x : ι → W} (hx : x ∈ A) :
    aux_sym_62 K' x ∈ aux_sym_10091 K' A := fun l => by simpa [aux_sym_62, Pi.smul_def] using A.smul_mem (l 1) hx

section Helpers
variable {W : Type u} [AddCommGroup W] [Module K W]

private theorem alg_hom_eq_of_matrix_lem_4 (t : Matrix κ ι K) (x : ι → W) :
    aux_sym_62 K' (aux_sym_47 W t x) = aux_sym_47 (K' ⊗[K] W) (t.map (algebraMap K K')) (aux_sym_62 K' x) := by
  funext k
  simp [aux_sym_62, aux_sym_9294, TensorProduct.tmul_sum, TensorProduct.tmul_smul, algebraMap_smul]

private theorem alg_hom_eq_of_matrix_linear_map_lem (l : K' →ₗ[K] K) (t : Matrix κ ι K) (z : ι → K' ⊗[K] W) :
    (fun k => aux_sym_271 l (aux_sym_47 _ (t.map (algebraMap K K')) z k)) = aux_sym_47 W t fun i => aux_sym_271 l (z i) := by
  funext k
  simp [aux_sym_9294, map_sum, algebraMap_smul]

private theorem mem_of_submodule_linear_map_lem_7 {S : Submodule K' (ι → K' ⊗[K] W)} {y : ι → K' ⊗[K] W}
    (h : ∀ l : K' →ₗ[K] K, aux_sym_62 K' (fun i => aux_sym_271 l (y i)) ∈ S) : y ∈ S := by
  refine mem_of_submodule_linear_map_lem (Module.Basis.singleton Unit K) fun π => ?_
  convert h (aux_sym_198 (Module.Basis.singleton Unit K) π ()) using 1
  funext i
  simp [inj, aux_sym_62, aux_sym_2932]

private theorem aux_iff_lem_948 {M : AuxStruct26.{u} K} {J ι₀ : Type} [Fintype J] [Fintype ι₀] {A : J → M.Sub ι₀}
    {x : ι₀ × J → M.W} : x ∈ (Sub.aux_decl_151 A).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (A j).1 := by
  simp only [Sub.aux_decl_151, Submodule.mem_iInf, Submodule.mem_comap]
  rfl
end Helpers

structure AuxNs6438 {M : AuxStruct26.{u} K} (b : Module.Basis n K F) (S : Submodule K' (ι → K' ⊗[K] M.W))
    (X : M.Sub (ι × n)) : Prop where
  aux_sym_443 : ∀ x ∈ X.1, inj K' b x ∈ S
  ret_mem : ∀ y ∈ S, ∀ π : K' →ₗ[F] F, aux_sym_2932 b π y ∈ X.1

namespace AuxNs6438
section PP
variable {M : AuxStruct26.{u} K} {b : Module.Basis n K F} {S S' : Submodule K' (ι → K' ⊗[K] M.W)}
  {X X' : M.Sub (ι × n)} {T : Submodule K' (κ → K' ⊗[K] M.W)} {Y : M.Sub (κ × n)}

theorem aux_sym_85 (h : AuxNs6438 b S X) (h' : AuxNs6438 b S' X') : S ≤ S' ↔ X ≤ X' := by
  obtain ⟨π, hπ⟩ := linear_map_eq_lem_33 F K'
  exact ⟨fun hS x hx => aux_eq_lem_16561 b π hπ x ▸ h'.ret_mem _ (hS (h.aux_sym_443 x hx)) π,
    fun hX y hy => mem_of_submodule_linear_map_lem b fun π => h'.aux_sym_443 _ (hX (h.ret_mem y hy π))⟩

theorem aux_eq_lem_228 (h : AuxNs6438 b S X) (h' : AuxNs6438 b S' X) : S = S' :=
  le_antisymm ((h.aux_sym_85 h').2 le_rfl) ((h'.aux_sym_85 h).2 le_rfl)

theorem aux_eq_lem_79 (h : AuxNs6438 b S X) (h' : AuxNs6438 b S X') : X = X' :=
  le_antisymm ((h.aux_sym_85 h').1 le_rfl) ((h'.aux_sym_85 h).1 le_rfl)

theorem aux_decl_417 (b : Module.Basis n K F) : AuxNs6438 b (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) ⊥ :=
  ⟨fun x hx => by simp [(Submodule.mem_bot K).1 hx, aux_eq_zero_lem_450],
   fun y hy π => by simp [(Submodule.mem_bot K').1 hy, aux_eq_zero_lem_1301]⟩

theorem aux_decl_208 (h : AuxNs6438 b S X) (h' : AuxNs6438 b S' X') : AuxNs6438 b (S ⊓ S') (X ⊓ X') :=
  ⟨fun x hx => ⟨h.aux_sym_443 x hx.1, h'.aux_sym_443 x hx.2⟩,
   fun y hy π => ⟨h.ret_mem y hy.1 π, h'.ret_mem y hy.2 π⟩⟩

theorem aux_decl_213 (h : AuxNs6438 b S X) (h' : AuxNs6438 b S' X') : AuxNs6438 b (S ⊔ S') (X ⊔ X') :=
  ⟨fun x hx => by
    obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hx
    exact aux_lem_18421 (K' := K') b a a' ▸ Submodule.add_mem_sup (h.aux_sym_443 a ha) (h'.aux_sym_443 a' ha'),
   fun y hy π => by
    obtain ⟨s, hs, s', hs', rfl⟩ := Submodule.mem_sup.1 hy
    exact aux_eq_lem_6036 b π s s' ▸ Submodule.add_mem_sup (h.ret_mem s hs π) (h'.ret_mem s' hs' π)⟩

theorem map (h : AuxNs6438 b S X) (t : Matrix κ ι F) :
    AuxNs6438 b (S.map (aux_sym_47 _ (t.map (algebraMap F K')))) (X.map (matrixDef_203 b t)) :=
  ⟨fun x hx => by
    obtain ⟨x₀, hx₀, rfl⟩ := Submodule.mem_map.1 hx
    exact alg_hom_eq_of_matrix_lem_21 (K' := K') b t x₀ ▸ Submodule.mem_map_of_mem (h.aux_sym_443 x₀ hx₀),
   fun y hy π => by
    obtain ⟨y₀, hy₀, rfl⟩ := Submodule.mem_map.1 hy
    exact alg_hom_eq_of_matrix_lem_9 b π t y₀ ▸ Submodule.mem_map_of_mem (h.ret_mem y₀ hy₀ π)⟩

theorem aux_sym_254 (h : AuxNs6438 b T Y) (t : Matrix κ ι F) :
    AuxNs6438 b (T.comap (aux_sym_47 _ (t.map (algebraMap F K')))) (Y.aux_sym_254 (matrixDef_203 b t)) :=
  ⟨fun x hx => (alg_hom_eq_of_matrix_lem_21 (K' := K') b t x ▸ h.aux_sym_443 _ (Submodule.mem_comap.1 hx) :),
   fun y hy π => (alg_hom_eq_of_matrix_lem_9 b π t y ▸ h.ret_mem _ (Submodule.mem_comap.1 hy) π :)⟩

theorem aux_sym_10091 (b : Module.Basis n K F) (A : M.Sub ι) :
    AuxNs6438 b (aux_sym_10091 K' A.1) (Sub.aux_decl_151 fun _ : n => A) :=
  ⟨fun x hx l => by
    simpa [inj, map_sum, Finset.sum_fn] using
      A.1.sum_mem (t := Finset.univ) fun m _ => A.1.smul_mem (l (algebraMap F K' (b m)))
        (aux_iff_lem_948.1 hx m),
   fun y hy π => aux_iff_lem_948.2 fun j => hy (aux_sym_198 b π j)⟩

theorem aux_eq_lem_6078 [DecidableEq ι] (h : AuxNs6438 b S X) :
    S = (AuxNs6263.aux_sym_10091 K' X.1).map (aux_sym_47 _ ((matrixDef_107 b ι).map (algebraMap F K'))) := by
  refine le_antisymm (fun y hy => mem_of_submodule_linear_map_lem b fun π => alg_hom_eq_lem_368 (K' := K') b
    (aux_sym_2932 b π y) ▸ Submodule.mem_map_of_mem (mem_of_submodule_lem_57 (h.ret_mem y hy π))) ?_
  rintro _ ⟨z, hz, rfl⟩
  refine mem_of_submodule_linear_map_lem b fun π => ?_
  rw [alg_hom_eq_of_matrix_lem_9, alg_hom_eq_of_matrix_lem_21, alg_hom_sum_eq_lem_3, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul, alg_hom_eq_lem_368]
  exact S.smul_mem _ (h.aux_sym_443 _ (aux_iff_lem_948.1 ((AuxNs6438.aux_sym_10091 b X).ret_mem z hz π) l))
end PP

theorem up {M : aux_sym_3844.{u} K} {E m : Type} [Field E] [Algebra K E] [Algebra E K']
    [IsScalarTower K E K'] [Fintype m] [DecidableEq m] {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)}
    (h : AuxNs6438 b S X) (φ : F →ₐ[K] E) (hφ : ∀ s, algebraMap E K' (φ s) = algebraMap F K' s)
    (c : Module.Basis m K E) :
    ∃ Y : M.Sub (ι × m), AuxNs6438 c S Y ∧
      Fintype.card n * aux_sym_3844.aux_sym_6360 Y = Fintype.card m * aux_sym_3844.aux_sym_6360 X := by
  classical
  have hX := h.aux_eq_lem_79 (h.aux_eq_lem_6078 ▸ (AuxNs6438.aux_sym_10091 (K' := K') b X).map (matrixDef_107 b ι))
  refine ⟨(Sub.aux_decl_151 fun _ : m => X).map (matrixDef_203 c ((matrixDef_107 b ι).map φ)), ?_, ?_⟩
  · simpa [Matrix.map_map, Function.comp_def, hφ, ← h.aux_eq_lem_6078] using
      (AuxNs6438.aux_sym_10091 (K' := K') c X).map ((matrixDef_107 b ι).map φ)
  · rw [card_of_matrix_alg_hom_lem φ b c (matrixDef_107 b ι) X, ← hX]
end AuxNs6438

section aux_sym_7990
variable {M : AuxStruct26.{u} K}

theorem aux_eq_lem_8856 (A B : M.Sub ι) : aux_sym_10091 K' (A ⊓ B).1 = aux_sym_10091 K' A.1 ⊓ aux_sym_10091 K' B.1 :=
  SetLike.ext fun _ => forall_and

theorem aux_eq_lem_13184 : aux_sym_10091 K' (⊤ : M.Sub ι).1 = ⊤ :=
  eq_top_iff.2 fun _ _ _ => Submodule.mem_top

theorem aux_eq_lem_5914 : aux_sym_10091 K' (⊥ : M.Sub ι).1 = ⊥ :=
  eq_bot_iff.2 fun y hy => mem_of_submodule_linear_map_lem_7 fun l => by
    rw [(Submodule.mem_bot K).1 (hy l)]; simp [funext_iff, aux_sym_62]

theorem aux_eq_lem_7638 (A B : M.Sub ι) : aux_sym_10091 K' (A ⊔ B).1 = aux_sym_10091 K' A.1 ⊔ aux_sym_10091 K' B.1 := by
  refine le_antisymm (fun y hy => mem_of_submodule_linear_map_lem_7 fun l => ?_)
    (sup_le (fun _ hy l => Submodule.mem_sup_left (hy l))
      fun _ hy l => Submodule.mem_sup_right (hy l))
  obtain ⟨a, ha, a', ha', he⟩ := Submodule.mem_sup.1 (hy l)
  rw [← he, show aux_sym_62 K' (a + a') = _ from funext fun _ => TensorProduct.tmul_add _ _ _]
  exact Submodule.add_mem_sup (mem_of_submodule_lem_57 ha) (mem_of_submodule_lem_57 ha')

theorem alg_hom_eq_of_matrix_lem_2 (t : Matrix κ ι K) (A : M.Sub ι) :
    aux_sym_10091 K' (A.map t).1 = (aux_sym_10091 K' A.1).map (aux_sym_47 _ (t.map (algebraMap K K'))) := by
  refine le_antisymm (fun y hy => mem_of_submodule_linear_map_lem_7 fun l => ?_) ?_
  · obtain ⟨a, ha, he⟩ := Submodule.mem_map.1 (hy l)
    exact he ▸ alg_hom_eq_of_matrix_lem_4 (K' := K') t a ▸ Submodule.mem_map_of_mem (mem_of_submodule_lem_57 ha)
  · rintro _ ⟨z, hz, rfl⟩ l
    exact alg_hom_eq_of_matrix_linear_map_lem l t z ▸ Submodule.mem_map_of_mem (hz l)

theorem alg_hom_comap_eq_of_matrix_lem (t : Matrix κ ι K) (B : M.Sub κ) :
    aux_sym_10091 K' (B.aux_sym_254 t).1 = (aux_sym_10091 K' B.1).comap (aux_sym_47 _ (t.map (algebraMap K K'))) :=
  SetLike.ext fun _ => forall_congr' fun l => by rw [alg_hom_eq_of_matrix_linear_map_lem]; rfl
end aux_sym_7990

end aux_sym_4249.AuxNs6263

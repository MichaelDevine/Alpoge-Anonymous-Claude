module

public import Proofs.Matrix.MatrixNnrealFinsetLe

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs2187
open AuxStruct26 AuxStruct26.Sub
universe u

section Span
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem aux_eq_lem_11818 [DecidableEq ρ] (V : M.Sub Unit) : aux_decl_369 (1 : Matrix ρ ρ R) (fun _ => V) = V.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ x hx => ?_) fun x hx => ?_
  · obtain ⟨w, hw, rfl⟩ := aux_iff_lem_2056.1 hx
    exact aux_lem_614.2 fun j => V.1.smul_mem _ hw
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine Finset.le_sup (f := fun i => aux_sym_139 (fun j => (1 : Matrix ρ ρ R) j i) V) (Finset.mem_univ i) ?_
    refine aux_iff_lem_2056.2 ⟨x i, aux_lem_614.1 hx i, funext fun j => ?_⟩
    simp [Pi.single_apply, Matrix.one_apply]

theorem matrix_eq_lem_165 [DecidableEq ρ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (V : M.Sub Unit) :
    aux_decl_369 (Matrix.fromCols v (1 : Matrix ρ ρ R)) (Sum.elim U fun _ => V) = aux_decl_369 v U ⊔ V.pow ρ := by
  rw [← aux_eq_lem_11818, aux_decl_369, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem eq_of_matrix_lem_703 {N : AuxStruct26.{u} R} (ψ : M.Hom N) (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    ψ.app ρ (aux_decl_369 v U) = aux_decl_369 v fun i => ψ.app Unit (U i) := by
  simp only [aux_decl_369, map_finset_sup, Function.comp_def, ψ.aux_eq_lem_5192]

variable {I : Type} {N : I → AuxStruct26.{u} R}

private theorem aux_eq_lem_12719 {A : (aux_decl_151 N).Sub ρ} {S : ∀ p, (N p).Sub ρ}
    (h : ∀ p (π : (aux_decl_151 N).Hom (N p)), (∀ ι [Fintype ι] S, π.app ι (submoduleLinearMapComapDef_3 S) = S p) → π.app ρ A = S p) :
    A = submoduleLinearMapComapDef_3 S := by
  obtain ⟨S', rfl⟩ := aux_bijective_lem_43.2 A
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨π, hπ⟩ := aux_eq_lem_1444 (N := N) p
  rw [← h p π hπ, hπ]

theorem eq_of_matrix_lem_639 (v : Matrix ρ κ R) (U : ∀ p, κ → (N p).Sub Unit) :
    aux_decl_369 v (fun i => submoduleLinearMapComapDef_3 fun p => U p i) = submoduleLinearMapComapDef_3 fun p => aux_decl_369 v (U p) :=
  aux_eq_lem_12719 fun p π hπ => by simp only [eq_of_matrix_lem_703, hπ]

theorem aux_eq_lem_1971 (V : ∀ p, (N p).Sub Unit) : (submoduleLinearMapComapDef_3 V).pow ρ = submoduleLinearMapComapDef_3 fun p => (V p).pow ρ :=
  aux_eq_lem_12719 fun p π hπ => by simp only [π.aux_eq_lem_1114, hπ]
end Span

variable {T : Type} [Preorder T] (τ : AuxNs5589 T)

theorem aux_lem_8729 (𝓛 : Finset T) (n : ℝ) : ∃ (M : aux_sym_3844.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), 𝓛.Nonempty → (∀ i, AuxNs1162 𝓛 (l i)) →
      aux_sym_3844.aux_sym_6360 (M := M) (aux_decl_369 v fun i => U (l i)) = τ.r n v l := by
  obtain ⟨M, U, mono, -, h⟩ := (auxDef_215 τ 𝓛 n).aux_lem_6750
  refine ⟨M, fun l => U l, mono.comp WithTop.coe_mono, fun v l h_step_52938 hl => ?_⟩
  rw [← eq_of_matrix_lem_26 τ 𝓛 n h_step_52938 hl v]
  refine Eq.trans (congrArg _ (Subtype.ext ?_)) (h (fun i => (l i : WithTop T)) v)
  rw [aux_sym_3844.i_sup_eq_lem_2, aux_decl_369, eq_of_finset_lem_355, Finset.sup_univ_eq_iSup]

theorem matrix_ennreal_le_of_finset_lem (𝓛 : Finset T) (n : ℝ) : ∃ (M : aux_sym_3844.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ φ ≤ n, ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), τ.sh (-φ) τ.o ∈ 𝓛 →
      (∀ i, l i ∈ 𝓛) →
      M.rel (aux_decl_369 v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l) := by
  classical
  obtain ⟨M, U, mono, h⟩ := aux_lem_8729 τ 𝓛 n
  refine ⟨M, U, mono, fun φ hφ ρ κ _ _ v l ho hl => ?_⟩
  have aux_sym_6851 : ∀ {κ : Type} [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), (∀ i, l i ∈ 𝓛) →
      aux_sym_3844.aux_sym_6360 (M := M) (aux_decl_369 v (fun i => U (l i)) ⊔ (U (τ.sh (-φ) τ.o)).pow ρ) =
        τ.r φ v l + Fintype.card ρ * (n - φ) := fun v l hl => by
    rw [← matrix_eq_lem_165, ← τ.aux_sym_9589 φ n hφ, ← h _ _ ⟨_, ho⟩]
    · congr 2
      ext1 (i | j) <;> rfl
    · rintro (i | j)
      exacts [⟨⟨_, hl i⟩, le_rfl⟩, ⟨⟨_, ho⟩, le_rfl⟩]
  have empty := aux_sym_6851 (0 : Matrix ρ Empty ℤ) Empty.elim fun i => i.elim
  rw [aux_decl_369, Finset.univ_eq_empty, Finset.sup_empty, bot_sup_eq, τ.aux_sym_5478, zero_add] at empty
  rw [aux_sym_3844.ennreal_eq_lem_27, AuxStruct315.aux_eq_lem_12754, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150, empty]
  exact congrArg _ (sub_eq_of_eq_add (aux_sym_6851 v l hl))

end aux_sym_4249.AuxNs2187

module
public import Proofs.Matrix.MatrixNnrealFinsetLe2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs2187
open AuxStruct26 AuxStruct26.Sub
universe u

section Span
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

private theorem aux_iff_lem_2056 {v : ρ → R} {U : M.Sub Unit} {x : ρ → M.W} :
    x ∈ (aux_sym_139 v U).1 ↔ ∃ y ∈ U.1, (fun k => v k • y ()) = x := by
  simp [aux_sym_139, Sub.map, funext_iff, aux_sym_9294]

theorem aux_eq_lem_11818 [DecidableEq ρ] (V : M.Sub Unit) : aux_decl_369 (1 : Matrix ρ ρ R) (fun _ => V) = V.pow ρ := by
  have aux_sym_5406 : ∀ x : ρ → M.W, x ∈ (V.pow ρ).1 ↔ ∀ k, (fun _ : Unit => x k) ∈ V.1 := fun x => by
    simp only [Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
    rfl
  apply le_antisymm
  · refine Finset.sup_le fun i _ x hx => ?_
    obtain ⟨y, hy, rfl⟩ := aux_iff_lem_2056.1 hx
    exact (aux_sym_5406 _).2 fun k => V.1.smul_mem ((1 : Matrix ρ ρ R) k i) hy
  · intro x hx
    rw [show x = ∑ k, fun j => (1 : Matrix ρ ρ R) j k • x k by
      funext j
      simp [Finset.sum_apply, Matrix.one_apply]]
    refine Submodule.sum_mem _ fun k _ => ?_
    exact Finset.le_sup (f := fun i => aux_sym_139 (fun j => (1 : Matrix ρ ρ R) j i) V) (Finset.mem_univ k)
      (aux_iff_lem_2056.2 ⟨_, (aux_sym_5406 x).1 hx k, rfl⟩)

theorem matrix_eq_lem_165 [DecidableEq ρ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (V : M.Sub Unit) :
    aux_decl_369 (Matrix.fromCols v (1 : Matrix ρ ρ R)) (Sum.elim U fun _ => V) = aux_decl_369 v U ⊔ V.pow ρ := by
  rw [← aux_eq_lem_11818]
  simp only [aux_decl_369, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem eq_of_matrix_lem_703 {N : AuxStruct26.{u} R} (ψ : M.Hom N) (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    ψ.app ρ (aux_decl_369 v U) = aux_decl_369 v fun i => ψ.app Unit (U i) := by
  simp only [aux_decl_369, Hom.eq_of_finset_lem_314, Hom.aux_eq_lem_5192]

variable {I : Type} {N : I → AuxStruct26.{u} R}

theorem eq_of_matrix_lem_639 (v : Matrix ρ κ R) (U : ∀ p, κ → (N p).Sub Unit) :
    aux_decl_369 v (fun i => submoduleLinearMapComapDef_3 fun p => U p i) = submoduleLinearMapComapDef_3 fun p => aux_decl_369 v (U p) := by
  simp only [aux_decl_369, aux_sym_139, ← eq_of_matrix_lem_442]
  exact (map_finset_sup (⟨⟨submoduleLinearMapComapDef_3, aux_eq_lem_9237⟩, aux_eq_lem_5646⟩ : SupBotHom (∀ p, (N p).Sub ρ) _) _ _).symm.trans
    (congrArg submoduleLinearMapComapDef_3 (funext fun p => Finset.sup_apply _ _ p))

theorem aux_eq_lem_1971 (V : ∀ p, (N p).Sub Unit) : (submoduleLinearMapComapDef_3 V).pow ρ = submoduleLinearMapComapDef_3 fun p => (V p).pow ρ := by
  simp only [aux_lem_486, ← eq_of_matrix_lem_751]
  exact (map_finset_inf (⟨⟨submoduleLinearMapComapDef_3, aux_eq_lem_10084⟩, aux_eq_lem_5286⟩ : InfTopHom (∀ p, (N p).Sub ρ) _) _ _).symm.trans
    (congrArg submoduleLinearMapComapDef_3 (funext fun p => Finset.inf_apply _ _ p))
end Span

variable {T : Type} [Preorder T] (τ : AuxNs5589 T)

theorem aux_lem_8729 (𝓛 : Finset T) (n : ℝ) : ∃ (M : aux_sym_3844.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), 𝓛.Nonempty → (∀ i, AuxNs1162 𝓛 (l i)) →
      aux_sym_3844.aux_sym_6360 (M := M) (aux_decl_369 v fun i => U (l i)) = τ.r n v l := by
  obtain ⟨M, U, hU, -, hlg⟩ := (auxDef_215 τ 𝓛 n).aux_lem_6750
  refine ⟨M, fun l => U l, hU.comp WithTop.coe_mono, fun v l h_step_52938 hl => ?_⟩
  have h := hlg (fun i => (l i : WithTop T)) v
  rw [← Finset.sup_univ_eq_iSup] at h
  rw [aux_decl_369, h, ← eq_of_matrix_lem_26 τ 𝓛 n h_step_52938 hl v]
  rfl

theorem matrix_ennreal_le_of_finset_lem (𝓛 : Finset T) (n : ℝ) : ∃ (M : aux_sym_3844.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ φ ≤ n, ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), τ.sh (-φ) τ.o ∈ 𝓛 →
      (∀ i, l i ∈ 𝓛) →
      M.rel (aux_decl_369 v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l) := by
  obtain ⟨M, U, hU, hlg⟩ := aux_lem_8729 τ 𝓛 n
  refine ⟨M, U, hU, fun φ hφ ρ κ _ _ v l hw hl => ?_⟩
  classical
  set w := τ.sh (-φ) τ.o
  have key : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → T),
      (∀ i, l i ∈ 𝓛) → aux_sym_3844.aux_sym_6360 (M := M) (aux_decl_369 v (fun i => U (l i)) ⊔ (U w).pow ρ) =
        τ.r φ v l + Fintype.card ρ * (n - φ) := by
    intro ρ κ _ _ _ v l hl
    rw [← matrix_eq_lem_165, ← τ.aux_sym_9589 φ n hφ v l, ← hlg _ _ ⟨w, hw⟩]
    · congr 2
      funext i
      cases i <;> rfl
    · rintro (i | i)
      exacts [⟨⟨_, hl i⟩, le_rfl⟩, ⟨⟨_, hw⟩, le_rfl⟩]
  have hw1 : aux_sym_3844.aux_sym_6360 (M := M) (U w) = n - φ := by
    have h := key (ρ := Unit) (κ := Empty) (fun _ e => e.elim) (fun e => e.elim) (fun e => e.elim)
    have hr := τ.aux_sym_5478 φ (fun (_ : Unit) (e : Empty) => (e.elim : ℤ)) fun e => (e.elim : T)
    simpa [aux_decl_369, hr, aux_sym_3844.aux_lem_27474] using h
  rw [aux_sym_3844.ennreal_eq_lem_27, AuxStruct315.aux_eq_lem_12754, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150, key v l hl, aux_sym_3844.aux_lem_27474, hw1,
    add_sub_cancel_right]

end aux_sym_4249.AuxNs2187

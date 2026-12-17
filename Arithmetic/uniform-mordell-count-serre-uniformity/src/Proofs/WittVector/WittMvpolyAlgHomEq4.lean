import Proofs.MvPolynomial.MvpolySubmoduleRingHom2
import Proofs.WittVector.WittMvpolyAlgHom5

noncomputable section
namespace aux_sym_5167.aux_sym_6479
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270 (aux_decl_674 aux_lem_6972 witt_alg_hom_lem aux_mem_lem_1915)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

omit [Fact p.Prime] in
private theorem aux_eq_lem_2946 :
    auxDef_5853 p K r m = rename (aux_decl_674 (Sum.inl : Fin 2 → auxDef_13443 r)
      (h_step_5712 := auxDef_2553 2 (m + 1)) (dep := fun _ : auxDef_13443 r => m + 1) fun _ => rfl) :=
  aux_lem_6972 (p := p) _

private theorem witt_lem_39 (i : Fin 2) :
    WittVector.map (auxDef_5853 p K r m).toRingHom (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K i) =
      aux_sym_3790 p (fun _ : auxDef_13443 r => m + 1) K (.inl i) := by
  rw [aux_eq_lem_2946]
  exact witt_alg_hom_lem _ i

private theorem eq_of_mvpoly_lem_179 (f : MvPolynomial (Fin 2) K) :
    auxDef_5853 p K r m (aux_sym_2528 p _ K f) = aux_sym_2528 p _ K (rename Sum.inl f) := by
  have key : (auxDef_5853 p K r m).comp (aux_sym_2528 p (auxDef_2553 2 (m + 1)) K) =
      (aux_sym_2528 p (fun _ : auxDef_13443 r => m + 1) K).comp (rename Sum.inl) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, aux_sym_2528, aux_sym_2528, aeval_X, aeval_X, map_pow,
      ← witt_lem_39 p K r m i, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

omit [Fact p.Prime] in
private theorem aux_mem_lem_2518 (τ : auxDef_13443 r → ℝ) (γ : ℝ) (P : AuxStruct4 K (auxDef_2553 2 (m + 1)))
    (hP : P ∈ submoduleDef_45 p _ K (fun i => τ (.inl i)) γ) : auxDef_5853 p K r m P ∈ submoduleDef_45 p _ K τ γ := by
  rw [aux_eq_lem_2946]
  exact aux_mem_lem_1915 (ω := τ) _ hP

end

theorem aux_lem_15108 : mvpolyPrimeDef_29 := fun p _ K _ r m =>
  ⟨aux_mem_lem_2518 p K r m, eq_of_mvpoly_lem_179 p K r m⟩

end aux_sym_5167.aux_sym_6479
